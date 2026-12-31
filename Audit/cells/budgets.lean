import Audit.Common.Prog
import Audit.Common.Float
import NSOrbit.Proofs.Rnd201Main
import NSOrbit.Proofs.Rnd204Main
import NSOrbit.Proofs.LapRnd219Aux1

/-!
# `cells/budgets.py`: the budgets of a mode

Page: `budgets.md`. Here: `UP`, `DOWN`, `raise_`, `lower_difference`, `tail_budgets` and `band_weights` (the last two
with the hypothesis that no product, quotient or square underflows or overflows: the rerun, a later test).

`M` is the rounded arithmetic. A decimal in the program text is `lit M q`, the nearest 64-bit number.
`raise_` rests on the supporting theorem `RND-204` (`NSOrbit.rnd_204`), the constant `UP` on `RND-201`.
`lower_difference` is proved here directly: the supporting theorem `RND-205` asks that the rounded product be in the
normal range, and the page does not ask this.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a Common

namespace cells.budgets

/-! ### Rounding that can only run over at the top, or only at the bottom -/

/-- A real number `≥ -Ω` is rounded to `+∞` or to a finite number. -/
lemma rn_or_top (M : ArithModel) {x : ℝ} (h : -omegaMax ≤ x) :
    roundRNVal M.rn M.rn_mem x = .posInf ∨
      ((roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x) := by
  by_cases hx : |M.rn x| ≤ omegaMax
  · have hf := (roundRNVal_isFin_iff M).2 hx
    exact Or.inr ⟨hf, roundRNVal_val M hf⟩
  · left
    have h1 : -omegaMax ≤ M.rn x := le_rn_of_le M (isFloat64Unbounded_neg isFloat64Unbounded_omegaMax) h
    have h2 : 0 < x := by
      by_contra hc
      exact hx (abs_le.2 ⟨h1, (rn_nonpos M (not_lt.1 hc)).trans omegaMax_nonneg⟩)
    unfold roundRNVal
    rw [dif_neg hx, if_pos h2]

/-- A real number `≤ Ω` is rounded to `-∞` or to a finite number. -/
lemma rn_or_bot (M : ArithModel) {x : ℝ} (h : x ≤ omegaMax) :
    roundRNVal M.rn M.rn_mem x = .negInf ∨
      ((roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x) := by
  by_cases hx : |M.rn x| ≤ omegaMax
  · have hf := (roundRNVal_isFin_iff M).2 hx
    exact Or.inr ⟨hf, roundRNVal_val M hf⟩
  · left
    have h1 : M.rn x ≤ omegaMax := rn_le_of_le M isFloat64Unbounded_omegaMax h
    have h2 : ¬ 0 < x := fun hc => hx (abs_le.2 ⟨by linarith [rn_nonneg M hc.le, omegaMax_nonneg], h1⟩)
    unfold roundRNVal
    rw [dif_neg hx, if_neg h2]

/-! ### Sums and products with `+∞` -/

lemma add_top_right (M : ArithModel) {a : Float64Val} (ha : a.IsFin ∨ a = .posInf) :
    M.add_rn a .posInf = .posInf := by
  rw [M.add_rn_eq]
  rcases a with ⟨x, hx⟩ | _ | _ | _ <;> first | rfl | simp [Float64Val.IsFin] at ha

lemma add_top_left (M : ArithModel) {b : Float64Val} (hb : b.IsFin ∨ b = .posInf) :
    M.add_rn .posInf b = .posInf := by
  rw [M.add_rn_eq]
  rcases b with ⟨x, hx⟩ | _ | _ | _ <;> first | rfl | simp [Float64Val.IsFin] at hb

lemma mul_pos_top (M : ArithModel) {c : Float64Val} (hc : c.IsFin) (h0 : 0 < c.val) :
    M.mul_rn c .posInf = .posInf := by
  rw [M.mul_rn_eq]
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin hc
  have h0' : (0 : ℝ) < x := h0
  simp [ieeeMul, h0'.ne', h0']

/-! ### Constants -/

/-- A constant between `0` and `2`: finite, and rounded once. -/
lemma lit_small (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M (by rw [abs_of_nonneg h0]; exact h2.trans two_le_omegaMax)

lemma tiny_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 := by
  have h : (10 : ℝ) ^ 300 ≤ 2 ^ 1022 := by
    calc (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = 2 ^ 1000 := by rw [← pow_mul]
      _ ≤ 2 ^ 1022 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by rw [zpow_neg, one_div]; norm_cast]
  exact one_div_le_one_div_of_le (by positivity) h

lemma tiny_le' : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 250 :=
  tiny_le.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-! ### Large constants below the largest 64-bit number -/

private lemma omegaMax_split : omegaMax = ((2 : ℝ) ^ 256) ^ 4 - ((2 : ℝ) ^ 200) ^ 4 * 2 ^ 171 := by
  unfold omegaMax
  rw [show (1024 : ℤ) = ((256 * 4 : ℕ) : ℤ) by norm_num, show (971 : ℤ) = ((200 * 4 + 171 : ℕ) : ℤ) by norm_num,
    zpow_natCast, zpow_natCast, pow_add, pow_mul, pow_mul]

lemma big_le_omegaMax : (17971 : ℝ) * 10 ^ 304 ≤ omegaMax := by
  rw [omegaMax_split, show (304 : ℕ) = 152 * 2 from rfl, pow_mul]
  norm_num

lemma ten_pow_le_omegaMax {n : ℕ} (h : n ≤ 304) : (10 : ℝ) ^ n ≤ omegaMax :=
  (pow_le_pow_right₀ (by norm_num) h).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans big_le_omegaMax)

/-- A constant of the program in the normal range: finite, at least `(1 - u)` times its decimal, and positive. -/
lemma lit_pos (M : ArithModel) {x : ℝ} (h1 : 1 / 10 ^ 300 ≤ x) (h2 : x ≤ 1) :
    (lit M x).IsFin ∧ (1 - u) * x ≤ (lit M x).val ∧ (lit M x).val ≤ (1 + u) * x ∧ 0 < (lit M x).val := by
  have hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := tiny_le.trans h1
  have h0 : 0 < x := lt_of_lt_of_le (by positivity) h1
  obtain ⟨hf, hv⟩ := lit_small M h0.le (h2.trans (by norm_num))
  rw [hv]
  have a := rn_ge_of_normal M hx
  exact ⟨hf, a, rn_le_of_normal M hx, lt_of_lt_of_le (mul_pos one_sub_u_pos h0) a⟩

/-- `UP` of the program (`cells/leaf_setup.py:21`, `cells/budgets.py:14`; `RAISE` of `cells/charges.py:25` is the
same number): the rounded sum of 1 and `1e-12`. -/
noncomputable def UP (M : ArithModel) : Float64Val := M.add_rn (lit M 1) (lit M (1 / 10 ^ 12))

lemma old_UP (M : ArithModel) (L : ArithLibsV5) : NSOrbit.Rnd3a.UP.eval M L = UP M := by
  have h12 : ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ) = 1 / 10 ^ 12 := by norm_num
  change M.add_rn (toFloat M ((1 : ℕ) : ℝ)) (toFloat M ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ)) = _
  rw [h12, Nat.cast_one]
  rfl

/-- `UP` is exactly `1 + 9008 u` (old `RND-201`). -/
lemma UP_val (M : ArithModel) : (UP M).IsFin ∧ (UP M).val = 1 + 9008 * u := by
  have h := (rnd_201 M (OutsideFactsV5.witnessLibsV5 M)).2.2.2.2.1
  change (NSOrbit.Rnd3a.UP.eval M _).IsFin ∧ (NSOrbit.Rnd3a.UP.eval M _).val = 1 + 9008 * u at h
  rwa [old_UP] at h

/-! ### `raise_` -/

/-- `raise_`, lines 18-20. -/
noncomputable def raise_ (M : ArithModel) (v : Float64Val) : Float64Val :=
  M.add_rn (M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs)) (lit M (1 / 10 ^ 300))

/-- The definition is the formula of the supporting theorem. -/
lemma old_raise (M : ArithModel) (L : ArithLibsV5) (v : Float64Val) : (raiseUp (.held v)).eval M L = raise_ M v := by
  have h12 : ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ) = 1 / 10 ^ 12 := by norm_num
  have h300 : ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ) = 1 / 10 ^ 300 := by
    rw [Rat.cast_ofScientific, Lean.Grind.LawfulOfScientific.ofScientific_def]
    simp
  change M.add_rn (M.add_rn v (M.mul_rn (toFloat M ((OfScientific.ofScientific 1 true 12 : ℚ) : ℝ)) v.abs))
    (toFloat M ((OfScientific.ofScientific 1 true 300 : ℚ) : ℝ)) = _
  rw [h12, h300]
  rfl

theorem raise_.contract (M : ArithModel) (v : Float64Val) :
    (v.IsFin → raise_ M v = .posInf ∨
      ((raise_ M v).IsFin ∧ v.val + 8990 * u * |v.val| + 1 / 10 ^ 301 ≤ (raise_ M v).val)) ∧
    (v = .posInf → raise_ M v = .posInf) ∧
    (v = .negInf ∨ v = .nan → raise_ M v = .nan) := by
  obtain ⟨cf, -, -, c0⟩ := lit_pos M (x := 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  obtain ⟨df, dlo, -, d0⟩ := lit_pos M (x := 1 / 10 ^ 300) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
  · -- finite input: the result is `+∞` or finite
    have hfin : raise_ M v = .posInf ∨ (raise_ M v).IsFin := by
      unfold raise_
      have va := abs_val_le_omegaMax hv
      have av : v.abs.IsFin := isFin_abs_iff.2 hv
      have p : M.mul_rn (lit M (1 / 10 ^ 12)) v.abs = .posInf ∨
          ((M.mul_rn (lit M (1 / 10 ^ 12)) v.abs).IsFin ∧ 0 ≤ (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs).val) := by
        have x0 : 0 ≤ (lit M (1 / 10 ^ 12)).val * v.abs.val := by
          rw [val_abs]; exact mul_nonneg c0.le (abs_nonneg _)
        rw [mul_rn_finite M cf av]
        rcases rn_or_top M (le_trans (neg_nonpos.2 omegaMax_nonneg) x0) with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2 ▸ rn_nonneg M x0⟩
      rcases p with p | ⟨pf, p0⟩
      · left
        rw [p, add_top_right M (Or.inl hv), add_top_left M (Or.inl df)]
      · have q : M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs) = .posInf ∨
            ((M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs)).IsFin ∧
              -omegaMax ≤ (M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs)).val) := by
          have x0 : v.val ≤ v.val + (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs).val := le_add_of_nonneg_right p0
          have x1 : -omegaMax ≤ v.val := (abs_le.1 va).1
          rw [add_rn_finite M hv pf]
          rcases rn_or_top M (x1.trans x0) with h | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, h2 ▸ le_rn_of_le M (isFloat64Unbounded_neg isFloat64Unbounded_omegaMax) (x1.trans x0)⟩
        rcases q with q | ⟨qf, q0⟩
        · left
          rw [q, add_top_left M (Or.inl df)]
        · rw [add_rn_finite M qf df]
          rcases rn_or_top M (q0.trans (le_add_of_nonneg_right d0.le)) with h | ⟨h1, -⟩
          · exact Or.inl h
          · exact Or.inr h1
    refine hfin.imp_right fun hr => ⟨hr, ?_⟩
    have old := NSOrbit.rnd_204 M (OutsideFactsV5.witnessLibsV5 M) v hv (by rw [old_raise]; exact hr)
    unfold FloatExpr.num at old
    rw [old_raise] at old
    have h : (1 : ℝ) / 10 ^ 301 ≤ (toFloat M (1 / 10 ^ 300)).val / 2 := by
      have e : (toFloat M (1 / 10 ^ 300)).val = (lit M (1 / 10 ^ 300)).val := rfl
      have s : (1 : ℝ) / 10 ^ 301 = (1 / 10) * (1 / 10 ^ 300) := by
        rw [one_div_mul_one_div, ← pow_succ']
      have t : (1 : ℝ) / 5 ≤ 1 - u := by unfold u; norm_num
      have p : (0 : ℝ) ≤ 1 / 10 ^ 300 := by positivity
      rw [e, s]
      nlinarith [mul_le_mul_of_nonneg_right t p]
    linarith
  · subst hv
    unfold raise_
    rw [show Float64Val.posInf.abs = .posInf from rfl, mul_pos_top M cf c0, add_top_left M (Or.inr rfl),
      add_top_left M (Or.inl df)]
  · unfold raise_
    have h : M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs) = .nan := by
      rcases hv with rfl | rfl
      · rw [show Float64Val.negInf.abs = .posInf from rfl, mul_pos_top M cf c0, M.add_rn_eq]
        rfl
      · exact add_rn_nan_left M
    rw [h]
    exact add_rn_nan_left M

/-! ### `lower_difference` -/

/-- `lower_difference`, lines 35-37. -/
noncomputable def lower_difference (M : ArithModel) (a b : Float64Val) : Float64Val :=
  M.sub_rn (M.sub_rn a b) (M.mul_rn (lit M (1 / 10 ^ 11)) (M.add_rn a.abs b.abs))

/-- Subtracting `+∞` never gives a finite number or `+∞`. -/
lemma sub_top (M : ArithModel) (d : Float64Val) : M.sub_rn d .posInf = .negInf ∨ M.sub_rn d .posInf = .nan := by
  rw [M.sub_rn_eq]
  rcases d with ⟨x, hx⟩ | _ | _ | _ <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem lower_difference.contract (M : ArithModel) (a b : Float64Val) :
    lower_difference M a b ≠ .posInf ∧
    ((lower_difference M a b).IsFin → a.IsFin ∧ b.IsFin ∧ (lower_difference M a b).val ≤ a.val - b.val ∧
      (2 ^ (-1022 : ℤ) ≤ |a.val| + |b.val| →
        (lower_difference M a b).val ≤ a.val - b.val - 90000 * u * (|a.val| + |b.val|))) ∧
    (a = .nan ∨ b = .nan → lower_difference M a b = .nan) := by
  obtain ⟨cf, clo, chi, c0⟩ := lit_pos M (x := 1 / 10 ^ 11)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  -- the two cases in which the result is not finite and not `+∞`
  have top : M.mul_rn (lit M (1 / 10 ^ 11)) (M.add_rn a.abs b.abs) = .posInf →
      lower_difference M a b ≠ .posInf ∧ ¬ (lower_difference M a b).IsFin := by
    intro h
    unfold lower_difference
    rw [h]
    rcases sub_top M (M.sub_rn a b) with e | e <;> rw [e] <;> exact ⟨by simp, fun h => h.elim⟩
  have nanCase : a = .nan ∨ b = .nan → lower_difference M a b = .nan := by
    intro h
    have e : M.sub_rn a b = .nan := by
      rw [M.sub_rn_eq]
      rcases h with rfl | rfl
      · rcases b with ⟨x, hx⟩ | _ | _ | _ <;> rfl
      · rcases a with ⟨x, hx⟩ | _ | _ | _ <;> rfl
    unfold lower_difference
    rw [e, M.sub_rn_eq]
    rfl
  by_cases hfin : a.IsFin ∧ b.IsFin
  swap
  · have nf : lower_difference M a b ≠ .posInf ∧ ¬ (lower_difference M a b).IsFin := by
      by_cases hn : a = .nan ∨ b = .nan
      · rw [nanCase hn]; exact ⟨by simp, fun h => h.elim⟩
      refine top ?_
      have s : M.add_rn a.abs b.abs = .posInf := by
        have ab : ∀ c : Float64Val, c ≠ .nan → c.abs.IsFin ∨ c.abs = .posInf := by
          intro c hc
          rcases c with ⟨x, hx⟩ | _ | _ | _
          · exact Or.inl trivial
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact absurd rfl hc
        have inf : ∀ c : Float64Val, c ≠ .nan → ¬ c.IsFin → c.abs = .posInf := fun c hc h =>
          (ab c hc).resolve_left (fun h' => h (isFin_abs_iff.1 h'))
        have na : a ≠ .nan := fun h => hn (Or.inl h)
        have nb : b ≠ .nan := fun h => hn (Or.inr h)
        by_cases ha : a.IsFin
        · rw [inf b nb (fun h => hfin ⟨ha, h⟩), add_top_right M (ab a na)]
        · rw [inf a na ha, add_top_left M (ab b nb)]
      rw [s, mul_pos_top M cf c0]
    exact ⟨nf.1, fun h => absurd h nf.2, nanCase⟩
  obtain ⟨ha, hb⟩ := hfin
  have notNan : ¬ (a = .nan ∨ b = .nan) := by
    rintro (rfl | rfl)
    · exact ha.elim
    · exact hb.elim
  suffices h : lower_difference M a b ≠ .posInf ∧ ((lower_difference M a b).IsFin →
      (lower_difference M a b).val ≤ a.val - b.val ∧ (2 ^ (-1022 : ℤ) ≤ |a.val| + |b.val| →
        (lower_difference M a b).val ≤ a.val - b.val - 90000 * u * (|a.val| + |b.val|))) from
    ⟨h.1, fun f => ⟨ha, hb, h.2 f⟩, fun n => absurd n notNan⟩
  have aa : a.abs.IsFin := isFin_abs_iff.2 ha
  have ab : b.abs.IsFin := isFin_abs_iff.2 hb
  have S0 : 0 ≤ |a.val| + |b.val| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have sx : M.add_rn a.abs b.abs = roundRNVal M.rn M.rn_mem (|a.val| + |b.val|) := by
    rw [add_rn_finite M aa ab, val_abs, val_abs]
  rcases rn_or_top M (le_trans (neg_nonpos.2 omegaMax_nonneg) S0) with s | ⟨sf, sv⟩
  · have t := top (by rw [sx, s, mul_pos_top M cf c0])
    exact ⟨t.1, fun h => absurd h t.2⟩
  rw [← sx] at sf sv
  have A := isFloat64Unbounded_val ha
  have B := isFloat64Unbounded_neg (isFloat64Unbounded_val hb)
  have Aa := isFloat64Unbounded_abs A
  have Ba := isFloat64Unbounded_abs (isFloat64Unbounded_val hb)
  have T0 : 0 ≤ M.rn (|a.val| + |b.val|) := rn_nonneg M S0
  have Tom : M.rn (|a.val| + |b.val|) ≤ omegaMax := sv ▸ (abs_le.1 (abs_val_le_omegaMax sf)).2
  have absd : |a.val - b.val| ≤ |a.val| + |b.val| := abs_sub _ _
  -- the difference
  have Dle : |M.rn (a.val - b.val)| ≤ M.rn (|a.val| + |b.val|) := by
    rw [← rn_abs]; exact rn_mono M absd
  have dfin : (M.sub_rn a b).IsFin := (sub_rn_isFin_iff M).2 ⟨ha, hb, Dle.trans Tom⟩
  have dv : (M.sub_rn a b).val = M.rn (a.val - b.val) := sub_rn_val M dfin
  -- the product
  set c := lit M (1 / 10 ^ 11) with hc
  have c1 : c.val ≤ 1 := by
    refine chi.trans ?_
    unfold u
    norm_num
  have cT : c.val * M.rn (|a.val| + |b.val|) ≤ M.rn (|a.val| + |b.val|) := mul_le_of_le_one_left T0 c1
  have cT0 : 0 ≤ c.val * M.rn (|a.val| + |b.val|) := mul_nonneg c0.le T0
  have Pom : M.rn (c.val * M.rn (|a.val| + |b.val|)) ≤ omegaMax :=
    rn_le_of_le M isFloat64Unbounded_omegaMax (cT.trans Tom)
  have P0 : 0 ≤ M.rn (c.val * M.rn (|a.val| + |b.val|)) := rn_nonneg M cT0
  have pfin : (M.mul_rn c (M.add_rn a.abs b.abs)).IsFin :=
    (mul_rn_isFin_iff M).2 ⟨cf, sf, by rw [sv, abs_of_nonneg P0]; exact Pom⟩
  have pv : (M.mul_rn c (M.add_rn a.abs b.abs)).val = M.rn (c.val * M.rn (|a.val| + |b.val|)) := by
    rw [mul_rn_val M pfin, sv]
  -- the last difference
  have rx : lower_difference M a b = roundRNVal M.rn M.rn_mem
      (M.rn (a.val - b.val) - M.rn (c.val * M.rn (|a.val| + |b.val|))) := by
    unfold lower_difference
    rw [← hc, sub_rn_finite M dfin pfin, dv, pv]
  have Dom : M.rn (a.val - b.val) ≤ omegaMax := (le_abs_self _).trans (Dle.trans Tom)
  rcases rn_or_bot M (show M.rn (a.val - b.val) - M.rn (c.val * M.rn (|a.val| + |b.val|)) ≤ omegaMax by linarith)
    with r | ⟨rf, rv⟩
  · rw [rx, r]
    exact ⟨by simp, fun h => h.elim⟩
  rw [rx]
  refine ⟨fun h => by rw [h] at rf; exact rf.elim, fun _ => ?_⟩
  rw [rv]
  set D := M.rn (a.val - b.val) with hD
  set T := M.rn (|a.val| + |b.val|) with hT
  set P := M.rn (c.val * T) with hP
  set S := |a.val| + |b.val| with hS
  have strong : 2 ^ (-1022 : ℤ) ≤ S → M.rn (D - P) ≤ a.val - b.val - 90000 * u * S := by
    intro big
    have hu := u_nonneg
    have u1 : u ≤ 1 / 10 ^ 15 := u_le
    have e1 : |D - (a.val - b.val)| ≤ u * S := by
      have h := rn_add_err M A B
      rw [← sub_eq_add_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left absd hu)
    have e2 : (1 - u) * S ≤ T := rn_add_ge M Aa Ba S0
    have e3 : (1 - u) * (c.val * T) - etaMin / 2 ≤ P := rn_ge M cT0
    have e4 : etaMin / 2 ≤ u * S := by
      rw [etaMin_half_eq_u_mul]; exact mul_le_mul_of_nonneg_left big hu
    have e5 : |M.rn (D - P) - (D - P)| ≤ u * |D - P| := by
      have h := rn_add_err M (M.rn_mem (a.val - b.val)) (isFloat64Unbounded_neg (M.rn_mem (c.val * T)))
      rwa [← sub_eq_add_neg] at h
    have e6 : |D| ≤ (1 + u) * S := by
      have h := abs_sub_abs_le_abs_sub D (a.val - b.val)
      linarith
    have e7 : |D - P| ≤ |D| + P := by
      have h := abs_sub D P
      rwa [abs_of_nonneg P0] at h
    have cl : 90071 * u ≤ c.val := by
      refine le_trans ?_ clo
      unfold u
      norm_num
    have e8 : 90071 * u * ((1 - u) * S) ≤ c.val * T :=
      mul_le_mul cl e2 (mul_nonneg one_sub_u_nonneg S0) c0.le
    have e9 : 90060 * u * S ≤ (1 - u) * P := by
      have h1 : (1 - u) * (90071 * u * ((1 - u) * S)) - u * S ≤ P := by
        have := mul_le_mul_of_nonneg_left e8 one_sub_u_nonneg
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
      have k : 90060 ≤ (1 - u) * ((1 - u) * ((1 - u) * 90071) - 1) := by
        unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_right k (mul_nonneg hu S0)
      nlinarith
    have h5 := (abs_le.1 e5).2
    have h1 := (abs_le.1 e1).2
    have h7 : u * |D - P| ≤ u * ((1 + u) * S) + u * P := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hu
    have h8 : u * ((1 + u) * S) ≤ 2 * (u * S) := by
      have : (1 + u) ≤ 2 := by linarith
      nlinarith [mul_nonneg hu S0]
    nlinarith [mul_nonneg hu S0]
  refine ⟨?_, strong⟩
  by_cases big : 2 ^ (-1022 : ℤ) ≤ S
  · refine le_trans (strong big) ?_
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 90000 by norm_num) u_nonneg) S0
    linarith
  · have ex : D = a.val - b.val := by
      have h := isFloat64Unbounded_add_of_small A B (by
        rw [← sub_eq_add_neg]
        exact lt_of_le_of_lt absd (not_le.1 big))
      rw [← sub_eq_add_neg] at h
      exact rn_of_unbounded M h
    rw [← ex]
    exact rn_le_of_le M (M.rn_mem _) (by linarith)

end cells.budgets

namespace cells.budgets

/-! ### Single roundings

`Kept x z`: a product or quotient with exact value `x` and stored result `z` neither runs over nor underflows. -/

def Kept (x : ℝ) (z : Float64Val) : Prop := z.IsFin ∧ (x = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |x|)

/-- The product `a * b` neither runs over nor underflows. -/
def KMul (M : ArithModel) (a b : Float64Val) : Prop := Kept (a.val * b.val) (M.mul_rn a b)

/-- The quotient `a / b` neither runs over nor underflows. -/
def KDiv (M : ArithModel) (a b : Float64Val) : Prop := Kept (a.val / b.val) (M.div_rn a b)

lemma rn_err (M : ArithModel) {x : ℝ} (h : x = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |x|) : |M.rn x - x| ≤ u * |x| := by
  rcases h with rfl | h
  · simp [rn_zero]
  have pos : ∀ y : ℝ, 2 ^ (-1022 : ℤ) ≤ y → |M.rn y - y| ≤ u * y := by
    intro y hy
    have a := rn_ge_of_normal M hy
    have b := rn_le_of_normal M hy
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_total 0 x with s | s
  · rw [abs_of_nonneg s] at h ⊢; exact pos x h
  · rw [abs_of_nonpos s] at h ⊢
    have := pos (-x) h
    rw [rn_neg, show -M.rn x - -x = -(M.rn x - x) by ring, abs_neg] at this
    exact this

lemma KMul.spec {M : ArithModel} {a b : Float64Val} (h : KMul M a b) :
    a.IsFin ∧ b.IsFin ∧ (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) ∧
      |(M.mul_rn a b).val - a.val * b.val| ≤ u * |a.val * b.val| := by
  obtain ⟨f, c⟩ := h
  obtain ⟨fa, fb⟩ := mul_rn_isFin_args M f
  have v := mul_rn_val M f
  exact ⟨fa, fb, f, v, v ▸ rn_err M c⟩

lemma KDiv.spec {M : ArithModel} {a b : Float64Val} (h : KDiv M a b) (fb : b.IsFin) :
    a.IsFin ∧ b.val ≠ 0 ∧ (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) ∧
      |(M.div_rn a b).val - a.val / b.val| ≤ u * |a.val / b.val| := by
  obtain ⟨f, c⟩ := h
  have fa := div_rn_isFin_left M f
  have v := div_rn_val M fa fb f
  exact ⟨fa, div_rn_ne_zero M fa fb f, f, v, v ▸ rn_err M c⟩

/-- Bounds of a number that is near `x ≥ 0`. -/
lemma near_bounds {x z : ℝ} (hx : 0 ≤ x) (h : |z - x| ≤ u * |x|) : (1 - u) * x ≤ z ∧ z ≤ (1 + u) * x := by
  rw [abs_of_nonneg hx] at h
  obtain ⟨a, b⟩ := abs_le.1 h
  exact ⟨by linarith, by linarith⟩

lemma add_spec (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) ∧
      |(M.add_rn a b).val - (a.val + b.val)| ≤ u * |a.val + b.val| := by
  obtain ⟨fa, fb⟩ := add_rn_isFin_args M h
  have v := add_rn_val M h
  exact ⟨fa, fb, v, v ▸ rn_add_err M (isFloat64Unbounded_val fa) (isFloat64Unbounded_val fb)⟩

lemma sub_spec (M : ArithModel) {a b : Float64Val} (h : (M.sub_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) ∧
      |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  obtain ⟨fa, fb⟩ := sub_rn_isFin_args M h
  have v := sub_rn_val M h
  have e := rn_add_err M (isFloat64Unbounded_val fa) (isFloat64Unbounded_neg (isFloat64Unbounded_val fb))
  rw [← sub_eq_add_neg] at e
  exact ⟨fa, fb, v, v ▸ e⟩

/-- A sum with a term `≥ 0` does not fall below the other term. -/
lemma add_ge_left (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) (b0 : 0 ≤ b.val) :
    a.val ≤ (M.add_rn a b).val := by
  obtain ⟨fa, -, v, -⟩ := add_spec M h
  rw [v]
  exact le_rn_of_le M (isFloat64Unbounded_val fa) (le_add_of_nonneg_right b0)

/-- A sum that only grows: it is finite or `+∞`. -/
lemma add_up (M : ArithModel) {a b : Float64Val} (ha : a.IsFin ∨ a = .posInf) (hb : b.IsFin ∨ b = .posInf)
    (b0 : b.IsFin → 0 ≤ b.val) : (M.add_rn a b).IsFin ∨ M.add_rn a b = .posInf := by
  rcases ha with ha | rfl
  swap
  · exact Or.inr (add_top_left M hb)
  rcases hb with hb | rfl
  swap
  · exact Or.inr (add_top_right M (Or.inl ha))
  rw [add_rn_finite M ha hb]
  have x : -omegaMax ≤ a.val + b.val :=
    le_trans (abs_le.1 (abs_val_le_omegaMax ha)).1 (le_add_of_nonneg_right (b0 hb))
  rcases rn_or_top M x with h | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

lemma pyMax_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMax a b).IsFin ∧ (pyMax a b).val = max a.val b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  unfold pyMax
  by_cases h : x < y
  · rw [if_pos (show flt (.finite x hx) (.finite y hy) from h)]
    exact ⟨trivial, (max_eq_right h.le).symm⟩
  · rw [if_neg (show ¬ flt (.finite x hx) (.finite y hy) from h)]
    exact ⟨trivial, (max_eq_left (not_lt.1 h)).symm⟩

lemma pyMin_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMin a b).IsFin ∧ (pyMin a b).val = min a.val b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  unfold pyMin
  by_cases h : y < x
  · rw [if_pos (show flt (.finite y hy) (.finite x hx) from h)]
    exact ⟨trivial, (min_eq_right h.le).symm⟩
  · rw [if_neg (show ¬ flt (.finite y hy) (.finite x hx) from h)]
    exact ⟨trivial, (min_eq_left (not_lt.1 h)).symm⟩

lemma pos_of_flt_zero {v : Float64Val} (h : flt float64Zero v) (f : v.IsFin) : 0 < v.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin f
  exact h

/-- `a <= b` with a finite right side and a left side that is finite or `+∞`. -/
lemma le_of_fle {a b : Float64Val} (h : fle a b) (hb : b.IsFin) (ha : a.IsFin ∨ a = .posInf) :
    a.IsFin ∧ a.val ≤ b.val := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rcases ha with ha | rfl
  · obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
    refine ⟨trivial, ?_⟩
    rcases h with h | ⟨e, -⟩
    · exact le_of_lt (show x < y from h)
    · injection e with e
      exact e.le
  · rcases h with h | ⟨e, -⟩
    · exact False.elim h
    · cases e

lemma raise_arg (M : ArithModel) {v : Float64Val} (h : (raise_ M v).IsFin) : v.IsFin := by
  obtain ⟨-, b, c⟩ := raise_.contract M v
  rcases v with ⟨x, hx⟩ | _ | _ | _
  · trivial
  · rw [b rfl] at h; exact h.elim
  · rw [c (Or.inl rfl)] at h; exact h.elim
  · rw [c (Or.inr rfl)] at h; exact h.elim

lemma raise_ne_negInf (M : ArithModel) (v : Float64Val) : raise_ M v ≠ .negInf := by
  obtain ⟨a, b, c⟩ := raise_.contract M v
  rcases v with ⟨x, hx⟩ | _ | _ | _
  · rcases a trivial with h | ⟨h, -⟩
    · rw [h]; simp
    · intro e; rw [e] at h; exact h
  · rw [b rfl]; simp
  · rw [c (Or.inl rfl)]; simp
  · rw [c (Or.inr rfl)]; simp

lemma etaMin_tiny : etaMin ≤ 1 / 10 ^ 310 := by
  have h : etaMin = (2 : ℝ) ^ (-1022 : ℤ) * (1 / 2 ^ 52) := by
    rw [etaMin_eq, show (-1074 : ℤ) = -1022 + -52 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_neg (2 : ℝ) 52, one_div]
    norm_cast
  rw [h]
  have a : (1 : ℝ) / 2 ^ 52 ≤ 1 / 10 ^ 10 := by norm_num
  refine (mul_le_mul tiny_le a (by positivity) (by positivity)).trans_eq ?_
  rw [one_div_mul_one_div, ← pow_add]

/-- `raise_` adds at least `9003 u` of the size (more than the `8990 u` of its contract). -/
lemma raise_ge (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (rf : (raise_ M v).IsFin) :
    v.val + 9003 * u * |v.val| ≤ (raise_ M v).val := by
  obtain ⟨cf, clo, -, c0⟩ := lit_pos M (x := 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  obtain ⟨df, dlo, -, d0⟩ := lit_pos M (x := 1 / 10 ^ 300) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  unfold raise_ at rf ⊢
  obtain ⟨sf, -, -, re⟩ := add_spec M rf
  obtain ⟨-, pf, -, se⟩ := add_spec M sf
  have pv := mul_rn_val M pf
  rw [val_abs] at pv
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  set c := (lit M (1 / 10 ^ 12)).val with hc
  set d := (lit M (1 / 10 ^ 300)).val with hd
  set p := (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs).val with hp
  set s := (M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs)).val with hs
  set r := (M.add_rn (M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs)) (lit M (1 / 10 ^ 300))).val with hr
  set a := |v.val| with ha
  have a0 : 0 ≤ a := abs_nonneg _
  have p0 : 0 ≤ p := pv ▸ rn_nonneg M (mul_nonneg c0.le a0)
  have p1 : (1 - u) * (c * a) - etaMin / 2 ≤ p := pv ▸ rn_ge M (mul_nonneg c0.le a0)
  have cl : 9006 * u ≤ (1 - u) * c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left clo one_sub_u_nonneg)
    unfold u; norm_num
  have p2 : 9006 * u * a - etaMin / 2 ≤ p := by
    have := mul_le_mul_of_nonneg_right cl a0
    nlinarith
  have va : |v.val + p| ≤ a + p := (abs_add_le _ _).trans (by rw [abs_of_nonneg p0])
  have s1 : |s - (v.val + p)| ≤ u * (a + p) := se.trans (mul_le_mul_of_nonneg_left va hu)
  have s2 : |s| ≤ (1 + u) * (a + p) := by
    have h := abs_sub_abs_le_abs_sub s (v.val + p)
    linarith
  have r1 : |r - (s + d)| ≤ u * ((1 + u) * (a + p) + d) := by
    refine re.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hu)
    rw [abs_of_pos d0]
    linarith
  have eta : etaMin / 2 ≤ (1 - u) * d := by
    have h1 : (1 - u) * ((1 - u) * (1 / 10 ^ 300)) ≤ (1 - u) * d :=
      mul_le_mul_of_nonneg_left dlo one_sub_u_nonneg
    have h2 : etaMin ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 300)) := by
      refine etaMin_tiny.trans ?_
      have e : (1 : ℝ) / 10 ^ 310 = 1 / 10 ^ 10 * (1 / 10 ^ 300) := by
        rw [one_div_mul_one_div, ← pow_add]
      have k : (1 : ℝ) / 10 ^ 10 ≤ (1 - u) * (1 - u) := by unfold u; norm_num
      rw [e, ← mul_assoc (1 - u)]
      exact mul_le_mul_of_nonneg_right k (by positivity)
    have h3 := etaMin_pos
    linarith
  have e1 := (abs_le.1 s1).1
  have e2 := (abs_le.1 r1).1
  have key : 9003 * u * a ≤ p * (1 - 3 * u) - (2 * u + u * u) * a + etaMin / 2 := by
    have h1 := mul_le_mul_of_nonneg_right p2 (show 0 ≤ 1 - 3 * u by linarith)
    have h2 : 9003 ≤ 9006 * (1 - 3 * u) - (2 + u) := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hu a0)
    have h4 : 0 ≤ etaMin * (3 * u) := mul_nonneg etaMin_pos.le (by linarith)
    nlinarith
  have q : p * (1 - 3 * u) ≤ p * (1 - 2 * u - u * u) := by
    refine mul_le_mul_of_nonneg_left ?_ p0
    have : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu
    linarith
  nlinarith

/-! ### Small real lemmas -/

lemma mono_add_abs {c x y : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : x ≤ y) : x + c * |x| ≤ y + c * |y| := by
  have a : |x| - |y| ≤ y - x := by
    have := abs_sub_abs_le_abs_sub x y
    rwa [abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)] at this
  have b := mul_le_mul_of_nonneg_left a c0
  have d := mul_le_mul_of_nonneg_right c1 (by linarith : 0 ≤ y - x)
  nlinarith

lemma mono_sub_abs {c x y : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : x ≤ y) : x - c * |x| ≤ y - c * |y| := by
  have a : |y| - |x| ≤ y - x := by
    have := abs_sub_abs_le_abs_sub y x
    rwa [abs_of_nonneg (by linarith : 0 ≤ y - x)] at this
  have b := mul_le_mul_of_nonneg_left a c0
  have d := mul_le_mul_of_nonneg_right c1 (by linarith : 0 ≤ y - x)
  nlinarith

/-- One more rounding on top of a relative error `ε`. -/
lemma compose {x y z ε : ℝ} (h1 : |y - x| ≤ ε * |x|) (h2 : |z - y| ≤ u * |y|) :
    |z - x| ≤ (ε + u * (1 + ε)) * |x| := by
  have a : |y| ≤ (1 + ε) * |x| := by
    have := abs_sub_abs_le_abs_sub y x
    linarith
  have b := abs_sub_le z y x
  have c := mul_le_mul_of_nonneg_left a u_nonneg
  nlinarith

lemma times_exact {x y ε w : ℝ} (h : |y - x| ≤ ε * |x|) : |y * w - x * w| ≤ ε * |x * w| := by
  rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- The product `(κ/2) * (g0 + g1)` after its three roundings, times or divided by the length. -/
lemma t_err {κ G hh g p t w : ℝ} (h1 : |hh - κ| ≤ u * |κ|) (h2 : |g - G| ≤ u * |G|)
    (h3 : |p - hh * g| ≤ u * |hh * g|) (h4 : |t - p * w| ≤ u * |p * w|) :
    |t - κ * G * w| ≤ 5 * u * |κ * G * w| := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have a : |hh * g - κ * G| ≤ (2 * u + u * u) * |κ * G| := by
    have e : hh * g - κ * G = (hh - κ) * G + κ * (g - G) + (hh - κ) * (g - G) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have x := mul_le_mul_of_nonneg_right h1 (abs_nonneg G)
    have y := mul_le_mul_of_nonneg_left h2 (abs_nonneg κ)
    have z := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hu (abs_nonneg _))
    nlinarith
  have b := compose a h3
  have c := compose (times_exact (w := w) b) h4
  refine c.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  unfold u; norm_num

/-- The error of `c = t - a` when `t` carries `5 u`. -/
lemma c_err {T t a c : ℝ} (ht : |t - T| ≤ 5 * u * |T|) (hc : |c - (t - a)| ≤ u * |t - a|) :
    |c - (T - a)| ≤ 7 * u * |T - a| + 6 * u * |a| := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have a0 := abs_nonneg a
  have c0 := abs_nonneg (T - a)
  have h1 : |T| ≤ |T - a| + |a| := by
    have := abs_sub_abs_le_abs_sub T a
    linarith
  have h2 : |t - T| ≤ 5 * u * (|T - a| + |a|) := ht.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h3 : |t - a| ≤ |T - a| + 5 * u * (|T - a| + |a|) := by
    have h := abs_sub_le t T a
    linarith
  have h4 := abs_sub_le c (t - a) (T - a)
  rw [show t - a - (T - a) = t - T by ring] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 hu
  have h6 : u * u ≤ u * (1 / 10) := mul_le_mul_of_nonneg_left (by linarith) hu
  have h7 := mul_le_mul_of_nonneg_right h6 (add_nonneg c0 a0)
  nlinarith

/-- One of `A_omega`, `A_s`, `A_v`: the stored number `A` stands above `max (rlo c) (rhi c)`, with the margin. -/
lemma above_real {rlo rhi c a ch P1 P2 R δ A : ℝ} (h0 : 0 ≤ rlo) (h1 : rlo ≤ rhi)
    (hc : |ch - c| ≤ 7 * u * |c| + 6 * u * |a|) (h2 : |P1 - rlo * ch| ≤ u * |rlo * ch|)
    (h3 : |P2 - rhi * ch| ≤ u * |rhi * ch|) (hR : max P1 P2 + 9003 * u * |max P1 P2| ≤ R)
    (hδ : 890 * u * (rhi * |a|) ≤ δ) (hA : |A - (R + δ)| ≤ u * |R + δ|) :
    max (rlo * c) (rhi * c) + 8990 * u * |max (rlo * c) (rhi * c)| ≤ A := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have h0' : 0 ≤ rhi := h0.trans h1
  have low : ∀ r P : ℝ, 0 ≤ r → |P - r * ch| ≤ u * |r * ch| → r * c - (9 * u * (r * |c|) + 8 * u * (r * |a|)) ≤ P := by
    intro r P r0 h
    have c0 := abs_nonneg c
    have a0 := abs_nonneg a
    have ch1 : |ch| ≤ |c| + (7 * u * |c| + 6 * u * |a|) := by
      have := abs_sub_abs_le_abs_sub ch c
      linarith
    rw [abs_mul, abs_of_nonneg r0] at h
    have p1 := (abs_le.1 h).1
    have p2 := (abs_le.1 hc).1
    have p3 := mul_le_mul_of_nonneg_left p2 r0
    have p4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ch1 r0) hu
    have u2 : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
    have p5 := mul_le_mul_of_nonneg_right u2 (mul_nonneg r0 c0)
    have p6 := mul_le_mul_of_nonneg_right u2 (mul_nonneg r0 a0)
    nlinarith [mul_nonneg hu (mul_nonneg r0 c0), mul_nonneg hu (mul_nonneg r0 a0)]
  set m := max (rlo * c) (rhi * c) with hm
  have a0 := abs_nonneg a
  have w0 : 0 ≤ rhi * |a| := mul_nonneg h0' a0
  set w := rhi * |a| with hw
  have pick : m - (9 * u * |m| + 8 * u * w) ≤ max P1 P2 := by
    have one : ∀ r P : ℝ, 0 ≤ r → r ≤ rhi → m = r * c → |P - r * ch| ≤ u * |r * ch| →
        m - (9 * u * |m| + 8 * u * w) ≤ P := by
      intro r P r0 r1 e h
      have x := low r P r0 h
      have am : |m| = r * |c| := by rw [e, abs_mul, abs_of_nonneg r0]
      have y : r * |a| ≤ w := mul_le_mul_of_nonneg_right r1 a0
      have z := mul_le_mul_of_nonneg_left y (show 0 ≤ 8 * u by linarith)
      rw [am, e]
      linarith
    rcases max_choice (rlo * c) (rhi * c) with e | e
    · exact (one rlo P1 h0 h1 (hm.trans e) h2).trans (le_max_left _ _)
    · exact (one rhi P2 h0' le_rfl (hm.trans e) h3).trans (le_max_right _ _)
  have am := abs_nonneg m
  set l := m - (9 * u * |m| + 8 * u * w) with hl
  have l1 : |m| - (9 * u * |m| + 8 * u * w) ≤ |l| := by
    have := abs_sub_abs_le_abs_sub m l
    rw [show m - l = 9 * u * |m| + 8 * u * w by rw [hl]; ring,
      abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) am) (mul_nonneg (by linarith) w0))] at this
    linarith
  have um := mul_nonneg hu am
  have uw := mul_nonneg hu w0
  have u2 : u * u ≤ u * (1 / 1000000) := mul_le_mul_of_nonneg_left (by linarith) hu
  have um2 := mul_le_mul_of_nonneg_right u2 am
  have uw2 := mul_le_mul_of_nonneg_right u2 w0
  have R1 : m + 8993 * u * |m| - 9 * u * w ≤ R := by
    refine le_trans ?_ (le_trans (mono_add_abs (c := 9003 * u) (by linarith) (by linarith) pick) hR)
    have := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 9003 * u by linarith)
    nlinarith
  have g := mono_sub_abs (c := u) hu (by linarith) R1
  have l2 : |m + 8993 * u * |m| - 9 * u * w| ≤ |m| + 8993 * u * |m| + 9 * u * w := by
    refine abs_le.2 ⟨?_, ?_⟩
    · have := neg_abs_le m
      nlinarith
    · have := le_abs_self m
      nlinarith
  have l3 := mul_le_mul_of_nonneg_left l2 hu
  have d0 : 0 ≤ δ := le_trans (mul_nonneg (by linarith) w0) hδ
  have A1 : R - u * |R| + (1 - u) * δ ≤ A := by
    have h := (abs_le.1 hA).1
    have t : |R + δ| ≤ |R| + δ := (abs_add_le _ _).trans (by rw [abs_of_nonneg d0])
    have := mul_le_mul_of_nonneg_left t hu
    nlinarith
  have δ1 : (1 - u) * (890 * u * w) ≤ (1 - u) * δ := mul_le_mul_of_nonneg_left hδ (by linarith)
  nlinarith

/-- From a passed test `room > 0`: a negative `alpha_s` is not larger in size than the room allows. -/
lemma room_real {E α qr w1 D f R : ℝ} (hE : 0 ≤ E) (q0 : 0 ≤ qr) (f1 : 1 / 2 ≤ f) (f2 : f ≤ 1)
    (h1 : |w1 - (E - α)| ≤ u * |E - α|) (h2 : |D - (w1 - qr)| ≤ u * |w1 - qr|)
    (h3 : |R - D * f| ≤ u * |D * f|) (R0 : 0 < R) : -α ≤ 5 * R + 2 * qr := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have sign : ∀ x y : ℝ, |y - x| ≤ u * |x| → 0 < y → 0 < x := by
    intro x y h hy
    by_contra c
    rw [abs_of_nonpos (not_lt.1 c)] at h
    have a := (abs_le.1 h).2
    have b := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - u by linarith) (not_lt.1 c)
    nlinarith
  have Df := sign _ _ h3 R0
  have D0 : 0 < D := pos_of_mul_pos_left Df (by linarith)
  have wq := sign _ _ h2 D0
  have Ea := sign _ _ h1 (by linarith)
  have R1 := (near_bounds Df.le h3).1
  have D1 := (near_bounds wq.le h2).1
  have w2 := (near_bounds Ea.le h1).1
  have k : 1 / 3 ≤ (1 - u) * (1 / 2) := by linarith
  have a : D * (1 / 3) ≤ R := by
    have x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 D0.le) (show 0 ≤ 1 - u by linarith)
    have y := mul_le_mul_of_nonneg_left k D0.le
    nlinarith
  have b : (w1 - qr) * (3 / 4) ≤ D := by
    have := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 4 ≤ 1 - u by linarith) wq.le
    linarith
  have c : (E - α) * (9 / 10) ≤ w1 := by
    have := mul_le_mul_of_nonneg_right (show (9 : ℝ) / 10 ≤ 1 - u by linarith) Ea.le
    linarith
  linarith

/-- One rounded addition of a term `≥ 0` to a sum that already has a relative error `ε`. -/
lemma sum_step {y Y S z x ε : ℝ} (hy : |y - Y| ≤ ε * S) (hY : |Y| ≤ S) (z0 : 0 ≤ z)
    (e0 : 0 ≤ ε) (hx : |x - (y + z)| ≤ u * |y + z|) :
    |x - (Y + z)| ≤ (ε + u * (1 + ε)) * (S + z) ∧ |Y + z| ≤ S + z := by
  have hu := u_nonneg
  have S0 : 0 ≤ S := (abs_nonneg _).trans hY
  have a : |Y + z| ≤ S + z := (abs_add_le _ _).trans (by rw [abs_of_nonneg z0]; linarith)
  have b : |y + z - (Y + z)| ≤ ε * (S + z) := by
    rw [show y + z - (Y + z) = y - Y by ring]
    exact hy.trans (mul_le_mul_of_nonneg_left (by linarith) e0)
  have c : |y + z| ≤ (1 + ε) * (S + z) := by
    have := abs_sub_abs_le_abs_sub (y + z) (Y + z)
    linarith
  refine ⟨?_, a⟩
  have d := abs_sub_le x (y + z) (Y + z)
  have e := mul_le_mul_of_nonneg_left c hu
  nlinarith

/-- The test of lines 115-117 gives the budget inequality with margin. -/
lemma test_real {E α β l γ q m R x1 x2 x3 x4 x5 : ℝ} (β0 : 0 ≤ β) (l0 : 0 ≤ l) (γ0 : 0 ≤ γ) (q0 : 0 ≤ q)
    (m0 : 0 ≤ m) (E0 : 0 ≤ E) (h1 : |x1 - (α + β)| ≤ u * |α + β|) (h2 : |x2 - (x1 + l)| ≤ u * |x1 + l|)
    (h3 : |x3 - (x2 + γ)| ≤ u * |x2 + γ|) (h4 : |x4 - (x3 + q)| ≤ u * |x3 + q|)
    (h5 : |x5 - (x4 + m)| ≤ u * |x4 + m|) (test : x5 ≤ E) (mR : 90000 * u * R ≤ m) (R0 : 0 ≤ R)
    (neg : -α ≤ 5 * R + 2 * q) :
    α + β + l + γ + (1 - 7898 * u) * q ≤ (1 + 7898 * u) * E := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have s0 : |α - α| ≤ 0 * |α| := by simp
  obtain ⟨a1, b1⟩ := sum_step s0 (le_refl |α|) β0 le_rfl h1
  obtain ⟨a2, b2⟩ := sum_step a1 b1 l0 (by positivity) h2
  obtain ⟨a3, b3⟩ := sum_step a2 b2 γ0 (by positivity) h3
  obtain ⟨a4, b4⟩ := sum_step a3 b3 q0 (by positivity) h4
  obtain ⟨a5, -⟩ := sum_step a4 b4 m0 (by positivity) h5
  have S0 : 0 ≤ |α| + β + l + γ + q + m := by positivity
  have six : |x5 - (α + β + l + γ + q + m)| ≤ 6 * u * (|α| + β + l + γ + q + m) := by
    refine a5.trans (mul_le_mul_of_nonneg_right ?_ S0)
    unfold u; norm_num
  have main : α + β + l + γ + q + m - 6 * u * (|α| + β + l + γ + q + m) ≤ E := by
    have := (abs_le.1 six).1
    linarith
  have um := mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 / 100 by linarith) m0
  have uE := mul_nonneg hu E0
  have uq := mul_nonneg hu q0
  have uR := mul_nonneg hu R0
  rcases le_total 0 α with s | s
  · rw [abs_of_nonneg s] at main
    have big : α + β + l + γ ≤ 2 * E := by
      have k := mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 / 2 by linarith)
        (show 0 ≤ α + β + l + γ + q + m by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left big (show 0 ≤ 6 * u by linarith)
    linarith only [main, this, um, uE, uq, m0]
  · rw [abs_of_nonpos s] at main
    have big : β + l + γ ≤ 2 * E + 10 * R + 4 * q := by
      have k := mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 / 100 by linarith)
        (show 0 ≤ -α + β + l + γ + q + m by linarith)
      linarith
    have tot : -α + β + l + γ + q ≤ 15 * R + 7 * q + 2 * E := by linarith
    have := mul_le_mul_of_nonneg_left tot (show 0 ≤ 6 * u by linarith)
    have um90 : 90 * u * R ≤ m - 6 * u * m := by linarith only [um, mR, uR, m0]
    linarith only [main, this, um90, uE, uq]

/-! ### `tail_budgets` -/

/-- `DOWN`, line 15: `1 / UP`, rounded. -/
noncomputable def DOWN (M : ArithModel) : Float64Val := M.div_rn (lit M 1) (UP M)

/-- The arguments of `tail_budgets`. `box` is `(r1, r2, z1, z2)`, `C` the dictionary of the field constants, of which
`lambda_prime` is kept apart. `shares` are the six shares, `extra` the two extras. -/
structure TailInput where
  box : CellBox
  k : ℤ
  Q : ℕ
  e : Float64Val
  e_omega : Float64Val
  a_omega : Float64Val
  a_s : Float64Val
  a_v : Float64Val
  C : FieldConstants
  lambda_prime : Float64Val
  ell : Option Float64Val
  shares : Fin 6 → Float64Val
  extra : Float64Val × Float64Val

/-- The table that `tail_budgets` returns, lines 94-112: 18 numbers. -/
structure TailTable where
  A_omega : Float64Val
  A_s : Float64Val
  A_v : Float64Val
  alpha_s : Float64Val
  alpha_v : Float64Val
  a_own_s : Float64Val
  a_own_v : Float64Val
  beta_s : Float64Val
  lambda_s : Float64Val
  beta_v : Float64Val
  lambda_v : Float64Val
  gamma_s : Float64Val
  gamma_v : Float64Val
  Lambda : Float64Val
  Lambda_v : Float64Val
  ell : Float64Val
  room : Float64Val
  a_v_K : Float64Val

/-- `x ** 2`: the power function of the C library. -/
noncomputable def sqr (M : ArithModel) (L : ArithLibsV5) (d : Float64Val) : Float64Val :=
  (FloatExpr.sq (.held d)).eval M L

namespace TailInput

variable (M : ArithModel) (L : ArithLibsV5) (p : TailInput)

/-- `_radial_factors`, lines 40-43. -/
noncomputable def r_near : Float64Val := (radialFactors p.box).1
noncomputable def r_far : Float64Val := (radialFactors p.box).2
noncomputable def dr : Float64Val := M.sub_rn p.box.r2 p.box.r1
noncomputable def dz : Float64Val := M.sub_rn p.box.z2 p.box.z1
/-- `j * (j + 1 + s) * 4`, a whole number (line 50). -/
noncomputable def num_r (j : ℕ) : Float64Val :=
  haveI := Classical.propDecidable (truthy p.box.r1)
  lit M ((j * (j + 1 + if truthy p.box.r1 then 0 else 1) * 4 : ℕ) : ℝ)
/-- `j * (j + 1) * 4` (line 56). -/
noncomputable def num_z (j : ℕ) : Float64Val := lit M ((j * (j + 1) * 4 : ℕ) : ℝ)
noncomputable def eig_r (j : ℕ) : Float64Val := M.div_rn (p.num_r M j) (sqr M L (p.dr M))
noncomputable def eig_z (j : ℕ) : Float64Val := M.div_rn (num_z M j) (sqr M L (p.dz M))
noncomputable def low_next : Float64Val := pyMin (p.eig_r M L (p.Q + 1)) (p.eig_z M L (p.Q + 1))
noncomputable def low_own : Float64Val := pyMin (p.eig_r M L p.Q) (p.eig_z M L p.Q)
/-- `mu`, line 74. -/
noncomputable def mu : Float64Val := M.mul_rn p.r_near (p.low_next M L)
/-- `max(abs(k) - d, 0) ** 2`, a whole number. -/
noncomputable def num_k (d : ℤ) : Float64Val := lit M (((max ((p.k.natAbs : ℤ) - d) 0) ^ 2 : ℤ) : ℝ)
noncomputable def k_term (d : ℤ) : Float64Val := M.div_rn (p.num_k M d) p.box.r2
/-- Lines 75, 76, 77. -/
noncomputable def Lambda : Float64Val := M.mul_rn (M.add_rn (p.mu M L) (p.k_term M 2)) (DOWN M)
noncomputable def Lambda_omega : Float64Val := M.mul_rn (M.add_rn (p.mu M L) (p.k_term M 1)) (DOWN M)
noncomputable def Lambda_v : Float64Val := M.mul_rn (p.low_own M L) (DOWN M)
/-- `Lambda_v ** -.5`, line 78. -/
noncomputable def ell_default : Float64Val := (FloatExpr.pow (.held (p.Lambda_v M L)) (-(1 / 2))).eval M L
/-- `ell or Lambda_v ** -.5`, line 78. -/
noncomputable def length : Float64Val :=
  haveI := Classical.propDecidable
  match p.ell with
  | some v => if truthy v then v else p.ell_default M L
  | none => p.ell_default M L
noncomputable def g_total : Float64Val := M.add_rn p.C.g0 p.C.gPrime
/-- The sum of the four moduli in line 82. -/
noncomputable def moduli : Float64Val :=
  M.add_rn (M.add_rn (M.add_rn p.a_s.abs p.a_v.abs) p.a_omega.abs) p.C.lam.abs
noncomputable def allowance : Float64Val := M.mul_rn (M.mul_rn p.r_far (p.moduli M)) (lit M (1 / 10 ^ 13))
noncomputable def half_kappa : Float64Val := M.mul_rn (lit M (1 / 2)) p.C.kappa
noncomputable def kg : Float64Val := M.mul_rn (p.half_kappa M) (p.g_total M)
noncomputable def t_v : Float64Val := M.div_rn (p.kg M) (p.length M L)
noncomputable def t_s : Float64Val := M.mul_rn (p.kg M) (p.length M L)
/-- The factors of `r` in lines 83, 84, 85. -/
noncomputable def c_v : Float64Val := M.sub_rn (p.t_v M L) p.a_v
noncomputable def c_om : Float64Val := M.sub_rn p.C.lam p.a_omega
noncomputable def c_s : Float64Val := M.sub_rn p.a_s (p.t_s M L)
noncomputable def A_v : Float64Val :=
  M.add_rn (raise_ M (pyMax (M.mul_rn p.r_near (p.c_v M L)) (M.mul_rn p.r_far (p.c_v M L)))) (p.allowance M)
noncomputable def A_omega : Float64Val :=
  M.add_rn (raise_ M (pyMax (M.mul_rn p.r_near (p.c_om M)) (M.mul_rn p.r_far (p.c_om M)))) (p.allowance M)
noncomputable def A_s : Float64Val :=
  M.add_rn (raise_ M (pyMax (M.mul_rn p.r_near.neg (p.c_s M L)) (M.mul_rn p.r_far.neg (p.c_s M L)))) (p.allowance M)
noncomputable def q_om : Float64Val := M.mul_rn p.e_omega (p.Lambda_omega M L)
noncomputable def T_arg : Float64Val := M.sub_rn (p.A_omega M) (p.q_om M L)
/-- `top(0., ...)`, line 86. -/
noncomputable def T : Float64Val := pyMax float64Zero (p.T_arg M L)
noncomputable def two_T : Float64Val := M.mul_rn (lit M 2) (p.T M L)
noncomputable def alpha_s : Float64Val := raise_ M (M.add_rn (M.add_rn (p.A_s M L) (p.two_T M L)) p.extra.1)
noncomputable def alpha_v : Float64Val := raise_ M (M.add_rn (p.A_v M L) p.extra.2)
noncomputable def E : Float64Val := M.mul_rn p.e (p.Lambda M L)
noncomputable def q_room : Float64Val := M.div_rn (pyMax (p.alpha_v M L) float64Zero) (p.Lambda_v M L)
noncomputable def D : Float64Val := M.sub_rn (M.sub_rn (p.E M L) (p.alpha_s M L)) (p.q_room M L)
noncomputable def shrink : Float64Val := M.sub_rn (lit M 1) (lit M (1 / 10 ^ 9))
/-- `room`, line 88. -/
noncomputable def room : Float64Val := M.mul_rn (p.D M L) (shrink M)
noncomputable def neg_half : Float64Val := M.div_rn (pyMax (p.alpha_v M L).neg float64Zero) (lit M 2)
/-- `positive_part`, line 92. -/
noncomputable def positive_part : Float64Val := M.mul_rn (p.neg_half M L) (DOWN M)
/-- `shares[i] * room`. -/
noncomputable def share (i : Fin 6) : Float64Val := M.mul_rn (p.shares i) (p.room M L)
noncomputable def share_v (i : Fin 6) : Float64Val := M.mul_rn (p.share M L i) (p.Lambda_v M L)
noncomputable def beta_v : Float64Val := M.add_rn (p.share_v M L 2) (p.positive_part M L)
noncomputable def lambda_v : Float64Val := M.add_rn (p.share_v M L 3) (p.positive_part M L)
noncomputable def v_sum : Float64Val :=
  M.add_rn (M.add_rn (M.add_rn (p.alpha_v M L) (p.beta_v M L)) (p.lambda_v M L)) (p.share_v M L 5)
/-- `a_v_K`, lines 113-114. -/
noncomputable def a_v_K : Float64Val := raise_ M (pyMax (p.v_sum M L) float64Zero)
noncomputable def q_av : Float64Val := M.div_rn (p.a_v_K M L) (p.Lambda_v M L)
noncomputable def margin : Float64Val := M.mul_rn (lit M (1 / 10 ^ 11)) (p.room M L)
/-- The right side of the test of lines 115-117. -/
noncomputable def rhs : Float64Val :=
  M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (p.alpha_s M L) (p.share M L 0)) (p.share M L 1))
    (p.share M L 4)) (p.q_av M L)) (p.margin M L)
/-- `sum(shares)`, line 89: Python's `sum`, compensated (`cs`) or not. -/
noncomputable def share_sum (cs : Bool) : Float64Val :=
  (pySum cs ((List.ofFn p.shares).map FloatExpr.held)).eval M L

noncomputable def table : TailTable where
  A_omega := p.A_omega M
  A_s := p.A_s M L
  A_v := p.A_v M L
  alpha_s := p.alpha_s M L
  alpha_v := p.alpha_v M L
  a_own_s := raise_ M (M.mul_rn p.r_far (M.add_rn (M.mul_rn (lit M 2) p.lambda_prime)
    (M.mul_rn (M.mul_rn (p.half_kappa M) p.C.gPrime) (p.length M L))))
  a_own_v := raise_ M (M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (lit M (1 / 2)) p.r_far) p.C.kappa) p.C.gPrime)
    (p.length M L))
  beta_s := p.share M L 0
  lambda_s := p.share M L 1
  beta_v := p.beta_v M L
  lambda_v := p.lambda_v M L
  gamma_s := p.share M L 4
  gamma_v := p.share_v M L 5
  Lambda := p.Lambda M L
  Lambda_v := p.Lambda_v M L
  ell := p.length M L
  room := p.room M L
  a_v_K := p.a_v_K M L

/-- No product, quotient or square of the call underflows or overflows (the squares are in the hypothesis `square`
of the contract). Supplier: the rerun, `checks/underflow.py:152, 166`, whose results `checks/side_conditions.py:616-622`
holds between `10^-100` and `10^100`. -/
structure NoLoss : Prop where
  eig : ∀ j ∈ [p.Q + 1, p.Q], KDiv M (p.num_r M j) (sqr M L (p.dr M)) ∧ KDiv M (num_z M j) (sqr M L (p.dz M))
  mu : KMul M p.r_near (p.low_next M L)
  k_term : ∀ d ∈ ([2, 1] : List ℤ), KDiv M (p.num_k M d) p.box.r2
  Lambda : KMul M (M.add_rn (p.mu M L) (p.k_term M 2)) (DOWN M) ∧
    KMul M (M.add_rn (p.mu M L) (p.k_term M 1)) (DOWN M) ∧ KMul M (p.low_own M L) (DOWN M)
  kappa : KMul M (lit M (1 / 2)) p.C.kappa ∧ KMul M (p.half_kappa M) (p.g_total M) ∧
    KDiv M (p.kg M) (p.length M L) ∧ KMul M (p.kg M) (p.length M L)
  rc : (KMul M p.r_near (p.c_v M L) ∧ KMul M p.r_far (p.c_v M L)) ∧
    (KMul M p.r_near (p.c_om M) ∧ KMul M p.r_far (p.c_om M)) ∧
    (KMul M p.r_near.neg (p.c_s M L) ∧ KMul M p.r_far.neg (p.c_s M L))
  allow : KMul M p.r_far (p.moduli M) ∧ KMul M (M.mul_rn p.r_far (p.moduli M)) (lit M (1 / 10 ^ 13))
  weights : KMul M p.e_omega (p.Lambda_omega M L) ∧ KMul M (lit M 2) (p.T M L) ∧ KMul M p.e (p.Lambda M L)
  room : KDiv M (pyMax (p.alpha_v M L) float64Zero) (p.Lambda_v M L) ∧ KMul M (p.D M L) (shrink M)
  positive : KDiv M (pyMax (p.alpha_v M L).neg float64Zero) (lit M 2) ∧ KMul M (p.neg_half M L) (DOWN M)
  share : ∀ i, KMul M (p.shares i) (p.room M L)
  share_v : ∀ i ∈ ([2, 3, 5] : List (Fin 6)), KMul M (p.share M L i) (p.Lambda_v M L)
  test : KDiv M (p.a_v_K M L) (p.Lambda_v M L) ∧ KMul M (lit M (1 / 10 ^ 11)) (p.room M L)

end TailInput

open Classical in
/-- `tail_budgets`, lines 59-118. The result `none` is Python's `None`. The four tests are those of `low` (lines 31,
74, 77), `top` (lines 25, 86), line 89 and lines 115-117. -/
noncomputable def tail_budgets (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (p : TailInput) :
    Prog (Option TailTable) := do
  Prog.require (∀ j ∈ [p.Q + 1, p.Q], p.eig_r M L j ≠ .nan ∧ p.eig_z M L j ≠ .nan)
  Prog.require (p.T_arg M L ≠ .nan)
  Prog.require (fle (p.share_sum M L cs) (M.add_rn (lit M 1) (lit M (1 / 10 ^ 15))))
  if flt float64Zero (p.room M L) then do
    Prog.require (fle (p.rhs M L) (p.E M L))
    pure (some (p.table M L))
  else pure none

/-! ### The constants and the eigenvalues -/

lemma DOWN_bounds (M : ArithModel) :
    (DOWN M).IsFin ∧ 1 - 9009 * u ≤ (DOWN M).val ∧ (DOWN M).val ≤ 1 - 9006 * u := by
  obtain ⟨Uf, Uv⟩ := UP_val M
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨of, ov⟩ := lit_small M (x := 1) zero_le_one one_le_two
  rw [rn_one] at ov
  have den : (0 : ℝ) < 1 + 9008 * u := by positivity
  have U0 : (UP M).val ≠ 0 := by rw [Uv]; exact den.ne'
  have q0 : (0 : ℝ) ≤ 1 / (1 + 9008 * u) := by positivity
  have q1 : 1 / (1 + 9008 * u) ≤ 1 := div_le_one_of_le₀ (by linarith) den.le
  have f : (DOWN M).IsFin := by
    unfold DOWN
    rw [div_rn_finite M of Uf U0, ov, Uv]
    refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
    rw [abs_of_nonneg q0]
    exact q1.trans one_le_omegaMax
  have v : (DOWN M).val = M.rn (1 / (1 + 9008 * u)) := by
    have h := div_rn_val M of Uf (show (M.div_rn (lit M 1) (UP M)).IsFin from f)
    rw [ov, Uv] at h
    exact h
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / (1 + 9008 * u) := by
    refine le_trans (zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (-1022 : ℤ) ≤ -1 by norm_num)) ?_
    unfold u; norm_num
  have a := rn_ge_of_normal M n
  have b := rn_le_of_normal M n
  rw [v]
  refine ⟨f, le_trans ?_ a, b.trans ?_⟩
  · unfold u; norm_num
  · unfold u; norm_num

/-- A whole number `≥ 0` as a stored number. -/
lemma nat_bounds (M : ArithModel) {N : ℕ} (h : (lit M (N : ℝ)).IsFin) :
    (1 - u) * N ≤ (lit M (N : ℝ)).val ∧ (lit M (N : ℝ)).val ≤ (1 + u) * N ∧ (lit M (N : ℝ)).val = M.rn N := by
  have v : (lit M (N : ℝ)).val = M.rn N := roundRNVal_val M h
  rw [v]
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · simp [rn_zero]
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ (N : ℝ) := by
    refine le_trans (zpow_le_one_of_nonpos₀ (one_le_two : (1 : ℝ) ≤ 2) (by norm_num)) ?_
    exact_mod_cast pos
  exact ⟨rn_ge_of_normal M n, rn_le_of_normal M n, rfl⟩

/-- A stored eigenvalue `N / d^2`: `N` a whole number, `dh` the rounded difference of the two sides, `s` its square. -/
lemma eig_bounds (M : ArithModel) {N : ℕ} {s : Float64Val} {d dh : ℝ} (h : KDiv M (lit M (N : ℝ)) s) (sf : s.IsFin)
    (square : |s.val - dh ^ 2| ≤ 1000 * u * dh ^ 2) (d0 : 0 < d) (dd : |dh - d| ≤ u * d) :
    0 ≤ (M.div_rn (lit M (N : ℝ)) s).val ∧ (M.div_rn (lit M (N : ℝ)) s).val ≤ (1 + 1007 * u) * (N / d ^ 2) ∧
      (0 < N → 0 < (M.div_rn (lit M (N : ℝ)) s).val) := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨nf, -, -, qv, qe⟩ := h.spec sf
  obtain ⟨-, nhi, nv⟩ := nat_bounds M nf
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have nh0 : 0 ≤ (lit M (N : ℝ)).val := nv ▸ rn_nonneg M N0
  have dh1 : (1 - u) * d ≤ dh := by
    have := (abs_le.1 dd).1
    linarith
  have dh0 : 0 < dh := lt_of_lt_of_le (mul_pos one_sub_u_pos d0) dh1
  have s1 : (1 - 1000 * u) * ((1 - u) ^ 2 * d ^ 2) ≤ s.val := by
    have a : (1 - 1000 * u) * dh ^ 2 ≤ s.val := by
      have := (abs_le.1 square).1
      linarith
    have b : ((1 - u) * d) ^ 2 ≤ dh ^ 2 := pow_le_pow_left₀ (mul_nonneg one_sub_u_nonneg d0.le) dh1 2
    rw [mul_pow] at b
    exact le_trans (mul_le_mul_of_nonneg_left b (by linarith)) a
  set κ := (1 - 1000 * u) * (1 - u) ^ 2 with hκ
  have κ0 : 0 < κ := mul_pos (by linarith) (pow_pos one_sub_u_pos 2)
  have s2 : κ * d ^ 2 ≤ s.val := by rw [hκ, mul_assoc]; exact s1
  have d2 : 0 < d ^ 2 := pow_pos d0 2
  have s0 : 0 < s.val := lt_of_lt_of_le (mul_pos κ0 d2) s2
  set nh := (lit M (N : ℝ)).val with hnh
  have q0 : 0 ≤ nh / s.val := div_nonneg nh0 s0.le
  obtain ⟨qlo, qhi⟩ := near_bounds q0 qe
  have z0 : 0 ≤ (M.div_rn (lit M (N : ℝ)) s).val := le_trans (mul_nonneg one_sub_u_nonneg q0) qlo
  refine ⟨z0, ?_, fun pos => ?_⟩
  · have a : nh / s.val * (κ * d ^ 2) ≤ (1 + u) * N := by
      refine le_trans (mul_le_mul_of_nonneg_left s2 q0) ?_
      rw [div_mul_cancel₀ _ s0.ne']
      exact nhi
    have b : (M.div_rn (lit M (N : ℝ)) s).val * (κ * d ^ 2) ≤ (1 + u) * ((1 + u) * N) := by
      refine le_trans (mul_le_mul_of_nonneg_right qhi (mul_nonneg κ0.le d2.le)) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left a one_add_u_pos.le
    have c : (1 + u) * (1 + u) ≤ (1 + 1007 * u) * κ := by rw [hκ]; unfold u; norm_num
    have e : (M.div_rn (lit M (N : ℝ)) s).val * d ^ 2 ≤ (1 + 1007 * u) * N := by
      have f := mul_le_mul_of_nonneg_right c N0
      have g : (M.div_rn (lit M (N : ℝ)) s).val * d ^ 2 * κ ≤ (1 + 1007 * u) * N * κ := by nlinarith
      exact le_of_mul_le_mul_right g κ0
    rw [mul_div_assoc', le_div_iff₀ d2]
    exact e
  · have N1 : (1 : ℝ) ≤ N := by exact_mod_cast pos
    have nh1 : 0 < nh := by
      have h1 : (1 : ℝ) ≤ M.rn N := le_rn_of_le M isFloat64Unbounded_one N1
      rw [nv]; linarith
    exact lt_of_lt_of_le (mul_pos one_sub_u_pos (div_pos nh1 s0)) qlo

/-! ### The parts of the proof -/

open TailInput in
/-- The radial factors `rlo`, `rhi` of lines 40-43. -/
lemma radial_spec (M : ArithModel) (p : TailInput) (box_fin : p.box.r1.IsFin ∧ p.box.r2.IsFin)
    (box_order : 0 ≤ p.box.r1.val ∧ p.box.r1.val < p.box.r2.val ∧ p.box.z1.val < p.box.z2.val) :
    p.r_near.IsFin ∧ p.r_far.IsFin ∧ 0 < p.r_near.val ∧ p.r_near.val ≤ p.r_far.val ∧
      p.r_near.val = (if p.box.r1.val = 0 then 1 else p.box.r1.val) := by
  let rlo := p.r_near.val
  let rhi := p.r_far.val
  have radial : p.r_near.IsFin ∧ p.r_far.IsFin ∧ 0 < rlo ∧ rlo ≤ rhi ∧
      rlo = (if p.box.r1.val = 0 then 1 else p.box.r1.val) := by
    have h : truthy p.box.r1 ↔ p.box.r1.val ≠ 0 := NSOrbit.LapRnd219Aux1.truthy_iff_ne_zero box_fin.1
    by_cases z : p.box.r1.val = 0
    · have nt : ¬ truthy p.box.r1 := fun c => h.1 c z
      have e : radialFactors p.box = (float64One, float64One) := by
        unfold radialFactors; rw [if_neg nt]
      have a : p.r_near = float64One := by unfold TailInput.r_near; rw [e]
      have b : p.r_far = float64One := by unfold TailInput.r_far; rw [e]
      have v : float64One.val = 1 := rfl
      refine ⟨a ▸ trivial, b ▸ trivial, ?_, ?_, ?_⟩
      · change 0 < p.r_near.val; rw [a, v]; exact one_pos
      · change p.r_near.val ≤ p.r_far.val; rw [a, b]
      · change p.r_near.val = _; rw [a, v, if_pos z]
    · have tr : truthy p.box.r1 := h.2 z
      have e : radialFactors p.box = (p.box.r1, p.box.r2) := by
        unfold radialFactors; rw [if_pos tr]
      have a : p.r_near = p.box.r1 := by unfold TailInput.r_near; rw [e]
      have b : p.r_far = p.box.r2 := by unfold TailInput.r_far; rw [e]
      refine ⟨a ▸ box_fin.1, b ▸ box_fin.2, ?_, ?_, ?_⟩
      · change 0 < p.r_near.val; rw [a]; exact lt_of_le_of_ne box_order.1 (Ne.symm z)
      · change p.r_near.val ≤ p.r_far.val; rw [a, b]; exact box_order.2.1.le
      · change p.r_near.val = _; rw [a, if_neg z]
  exact radial

open TailInput in
/-- The allowance of line 82 is finite and pays `890 u` of `rhi |a|` for each of the weights. -/
lemma allow_spec (M : ArithModel) (L : ArithLibsV5) (p : TailInput) (no_loss : p.NoLoss M L)
    (rhi0 : 0 ≤ p.r_far.val) :
    (p.allowance M).IsFin ∧ 0 ≤ (p.allowance M).val ∧ |p.a_s.val| ≤ (p.moduli M).val ∧
      |p.a_v.val| ≤ (p.moduli M).val ∧ |p.a_omega.val| ≤ (p.moduli M).val ∧
      ∀ a : ℝ, |a| ≤ (p.moduli M).val → 890 * u * (p.r_far.val * |a|) ≤ (p.allowance M).val := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  let rhi := p.r_far.val
  -- the sum of the moduli and the allowance
  obtain ⟨-, -, P1f, P1v, P1e⟩ := no_loss.allow.1.spec
  obtain ⟨-, c13f, allf, allv, alle⟩ := no_loss.allow.2.spec
  have modf : (p.moduli M).IsFin := no_loss.allow.1.spec.2.1
  have mods : (0 ≤ (p.moduli M).val) ∧ |p.a_s.val| ≤ (p.moduli M).val ∧ |p.a_v.val| ≤ (p.moduli M).val ∧
      |p.a_omega.val| ≤ (p.moduli M).val := by
    have f3 := modf
    unfold TailInput.moduli at f3 ⊢
    obtain ⟨f2, fl, -, -⟩ := add_spec M f3
    obtain ⟨f1, fo, -, -⟩ := add_spec M f2
    obtain ⟨fs, fv, v1, -⟩ := add_spec M f1
    have l0 : 0 ≤ p.C.lam.abs.val := by rw [val_abs]; exact abs_nonneg _
    have o0 : 0 ≤ p.a_omega.abs.val := by rw [val_abs]; exact abs_nonneg _
    have v0 : 0 ≤ p.a_v.abs.val := by rw [val_abs]; exact abs_nonneg _
    have s0 : 0 ≤ p.a_s.abs.val := by rw [val_abs]; exact abs_nonneg _
    have g1 := add_ge_left M f1 v0
    have g1' : p.a_v.abs.val ≤ (M.add_rn p.a_s.abs p.a_v.abs).val := by
      rw [v1]
      exact le_rn_of_le M (isFloat64Unbounded_val fv) (le_add_of_nonneg_left s0)
    have g2 := add_ge_left M f2 o0
    have g2' : p.a_omega.abs.val ≤ (M.add_rn (M.add_rn p.a_s.abs p.a_v.abs) p.a_omega.abs).val := by
      rw [(add_spec M f2).2.2.1]
      exact le_rn_of_le M (isFloat64Unbounded_val fo) (le_add_of_nonneg_left (s0.trans g1))
    have g3 := add_ge_left M f3 l0
    rw [val_abs] at g1 g1' g2' s0
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact s0.trans (g1.trans (g2.trans g3))
    · exact g1.trans (g2.trans g3)
    · exact g1'.trans (g2.trans g3)
    · exact g2'.trans g3
  obtain ⟨S0, Sas, Sav, Sao⟩ := mods
  have P10 : 0 ≤ p.r_far.val * (p.moduli M).val := mul_nonneg rhi0 S0
  have c13 : 900 * u ≤ (lit M (1 / 10 ^ 13)).val := by
    obtain ⟨-, lo, -, -⟩ := lit_pos M (x := 1 / 10 ^ 13)
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    exact le_trans (by unfold u; norm_num) lo
  have c130 : 0 ≤ (lit M (1 / 10 ^ 13)).val := le_trans (by linarith) c13
  have P1b := (near_bounds P10 P1e).1
  have P1n : 0 ≤ (M.mul_rn p.r_far (p.moduli M)).val := le_trans (mul_nonneg one_sub_u_nonneg P10) P1b
  have allb := (near_bounds (mul_nonneg P1n c130) alle).1
  have alln : 0 ≤ (p.allowance M).val := le_trans (mul_nonneg one_sub_u_nonneg (mul_nonneg P1n c130)) allb
  have allow : ∀ a : ℝ, |a| ≤ (p.moduli M).val → 890 * u * (rhi * |a|) ≤ (p.allowance M).val := by
    intro a ha
    refine le_trans ?_ allb
    have h1 : (1 - u) * (rhi * |a|) ≤ (M.mul_rn p.r_far (p.moduli M)).val :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha rhi0) one_sub_u_nonneg) P1b
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul h1 c13 (by linarith) P1n) (one_sub_u_nonneg)
    refine le_trans ?_ h2
    have k : 890 ≤ (1 - u) * ((1 - u) * 900) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right k (mul_nonneg hu (mul_nonneg rhi0 (abs_nonneg a)))
    nlinarith
  exact ⟨allf, alln, Sas, Sav, Sao, allow⟩

open TailInput in
/-- Lines 46-77: the stored `Λ`, `Λ_ω`, `Λ_v` lie below the exact ones by a factor `1 - 7900 u`. -/
lemma Lambda_spec (M : ArithModel) (L : ArithLibsV5) (p : TailInput)
    (box_fin : p.box.r1.IsFin ∧ p.box.r2.IsFin)
    (box_order : 0 ≤ p.box.r1.val ∧ p.box.r1.val < p.box.r2.val ∧ p.box.z1.val < p.box.z2.val)
    (degree : 2 ≤ p.Q)
    (square : ∀ d ∈ [p.dr M, p.dz M], (sqr M L d).IsFin ∧ |(sqr M L d).val - d.val ^ 2| ≤ 1000 * u * d.val ^ 2)
    (no_loss : p.NoLoss M L) :
    0 ≤ (p.Lambda M L).val ∧ (p.Lambda M L).val ≤ (1 - 7900 * u) * tailLambda p.k p.Q p.box ∧
    0 ≤ (p.Lambda_omega M L).val ∧
    (p.Lambda_omega M L).val ≤ (1 - 7900 * u) * tailLambdaOmega p.k p.Q p.box ∧
    0 ≤ tailLambda p.k p.Q p.box ∧ 0 ≤ tailLambdaOmega p.k p.Q p.box ∧
    0 < (p.Lambda_v M L).val ∧ (p.Lambda_v M L).val ≤ (1 - 7900 * u) * tailLambdaV p.Q p.box ∧
    0 < tailLambdaV p.Q p.box := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨-, -, rlo0, -, rloe⟩ := radial_spec M p box_fin box_order
  let rlo := p.r_near.val
  let Λ := tailLambda p.k p.Q p.box
  let Λω := tailLambdaOmega p.k p.Q p.box
  let Λv := tailLambdaV p.Q p.box
  change 0 < rlo at rlo0
  change rlo = _ at rloe
  -- the eigenvalues
  have dside : ∀ (a b : Float64Val) (d : Float64Val), d = M.sub_rn a b → (sqr M L d).IsFin → b.val < a.val →
      |d.val - (a.val - b.val)| ≤ u * (a.val - b.val) := by
    intro a b d e sf lt
    have df : d.IsFin := by
      rcases d with ⟨x, hx⟩ | _ | _ | _
      · trivial
      all_goals exact sf.elim
    rw [e] at df ⊢
    obtain ⟨-, -, -, de⟩ := sub_spec M df
    rwa [abs_of_pos (sub_pos.2 lt)] at de
  have sqr_r := square (p.dr M) (by simp)
  have sqr_z := square (p.dz M) (by simp)
  have dr := dside p.box.r2 p.box.r1 (p.dr M) rfl sqr_r.1 box_order.2.1
  have dz := dside p.box.z2 p.box.z1 (p.dz M) rfl sqr_z.1 box_order.2.2
  have dr0 : 0 < p.box.r2.val - p.box.r1.val := sub_pos.2 box_order.2.1
  have dz0 : 0 < p.box.z2.val - p.box.z1.val := sub_pos.2 box_order.2.2
  have eig : ∀ j ∈ [p.Q + 1, p.Q], 1 ≤ j →
      ((p.eig_r M L j).IsFin ∧ 0 < (p.eig_r M L j).val ∧
        (p.eig_r M L j).val ≤ (1 + 1007 * u) * eigenvalueRadial j p.box) ∧
      ((p.eig_z M L j).IsFin ∧ 0 < (p.eig_z M L j).val ∧
        (p.eig_z M L j).val ≤ (1 + 1007 * u) * eigenvalueVertical j p.box) := by
    intro j hj j1
    obtain ⟨kr, kz⟩ := no_loss.eig j hj
    have h : truthy p.box.r1 ↔ p.box.r1.val ≠ 0 := NSOrbit.LapRnd219Aux1.truthy_iff_ne_zero box_fin.1
    haveI := Classical.propDecidable (truthy p.box.r1)
    set s : ℕ := if truthy p.box.r1 then 0 else 1 with hs
    have nr : p.num_r M j = lit M ((j * (j + 1 + s) * 4 : ℕ) : ℝ) := by
      unfold TailInput.num_r
      rw [hs]
      split_ifs <;> rfl
    have er : eigenvalueRadial j p.box = ((j * (j + 1 + s) * 4 : ℕ) : ℝ) / (p.box.r2.val - p.box.r1.val) ^ 2 := by
      have e : ((s : ℕ) : ℝ) = if p.box.r1.val = 0 then 1 else 0 := by
        rw [hs]
        by_cases z : p.box.r1.val = 0
        · rw [if_neg (fun c => h.1 c z), if_pos z, Nat.cast_one]
        · rw [if_pos (h.2 z), if_neg z, Nat.cast_zero]
      unfold eigenvalueRadial
      rw [← e]
      push_cast
      ring
    have ez : eigenvalueVertical j p.box = ((j * (j + 1) * 4 : ℕ) : ℝ) / (p.box.z2.val - p.box.z1.val) ^ 2 := by
      unfold eigenvalueVertical
      push_cast
      ring
    have npos : 0 < j * (j + 1 + s) * 4 := by
      have : 0 < j + 1 + s := by omega
      exact Nat.mul_pos (Nat.mul_pos j1 this) (by norm_num)
    have mpos : 0 < j * (j + 1) * 4 := Nat.mul_pos (Nat.mul_pos j1 (by omega)) (by norm_num)
    rw [nr] at kr
    obtain ⟨-, br, pr⟩ := eig_bounds M kr sqr_r.1 sqr_r.2 dr0 dr
    obtain ⟨-, bz, pz⟩ := eig_bounds M (N := j * (j + 1) * 4) kz sqr_z.1 sqr_z.2 dz0 dz
    refine ⟨⟨?_, ?_, ?_⟩, ⟨kz.1, pz mpos, ?_⟩⟩
    · unfold TailInput.eig_r; rw [nr]; exact kr.1
    · unfold TailInput.eig_r; rw [nr]; exact pr npos
    · unfold TailInput.eig_r; rw [nr, er]; exact br
    · rw [ez]; exact bz
  have low : ∀ j ∈ [p.Q + 1, p.Q], 1 ≤ j →
      (pyMin (p.eig_r M L j) (p.eig_z M L j)).IsFin ∧ 0 < (pyMin (p.eig_r M L j) (p.eig_z M L j)).val ∧
      (pyMin (p.eig_r M L j) (p.eig_z M L j)).val ≤
        (1 + 1007 * u) * min (eigenvalueRadial j p.box) (eigenvalueVertical j p.box) := by
    intro j hj j1
    obtain ⟨⟨rf, r0, rb⟩, ⟨zf, z0, zb⟩⟩ := eig j hj j1
    obtain ⟨f, v⟩ := pyMin_fin rf zf
    rw [v]
    refine ⟨f, lt_min r0 z0, ?_⟩
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact min_le_min rb zb
  -- `Λ`, `Λ_ω`, `Λ_v`
  obtain ⟨Wf, Wlo, Whi⟩ := DOWN_bounds M
  have W0 : 0 ≤ (DOWN M).val := le_trans (by unfold u; norm_num) Wlo
  have Wpos : 0 < (DOWN M).val := lt_of_lt_of_le (by unfold u; norm_num) Wlo
  obtain ⟨lnf, ln0, lnb⟩ := low (p.Q + 1) (by simp) (by omega)
  obtain ⟨lof, lo0, lob⟩ := low p.Q (by simp) (by omega)
  obtain ⟨-, -, muf, -, mue⟩ := no_loss.mu.spec
  have mu0 : 0 ≤ p.r_near.val * (p.low_next M L).val := mul_nonneg rlo0.le ln0.le
  obtain ⟨mulo, muhi⟩ := near_bounds mu0 mue
  have mun : 0 ≤ (p.mu M L).val := le_trans (mul_nonneg one_sub_u_nonneg mu0) mulo
  have mub : (p.mu M L).val ≤ (1 + u) * ((1 + 1007 * u) * tailMu p.Q p.box) := by
    refine muhi.trans (mul_le_mul_of_nonneg_left ?_ one_add_u_pos.le)
    have e : tailMu p.Q p.box = rlo * min (eigenvalueRadial (p.Q + 1) p.box) (eigenvalueVertical (p.Q + 1) p.box) := by
      unfold tailMu; rw [rloe]
    rw [e, mul_left_comm]
    exact mul_le_mul_of_nonneg_left lnb rlo0.le
  have r2 : 0 < p.box.r2.val := lt_of_le_of_lt box_order.1 box_order.2.1
  have Lam : ∀ d ∈ ([2, 1] : List ℤ), KMul M (M.add_rn (p.mu M L) (p.k_term M d)) (DOWN M) →
      0 ≤ (M.mul_rn (M.add_rn (p.mu M L) (p.k_term M d)) (DOWN M)).val ∧
      (M.mul_rn (M.add_rn (p.mu M L) (p.k_term M d)) (DOWN M)).val ≤
        (1 - 7900 * u) * (tailMu p.Q p.box + ((max (|p.k| - d) 0 : ℤ) : ℝ) ^ 2 / p.box.r2.val) := by
    intro d hd kl
    obtain ⟨sf, -, -, -, le⟩ := kl.spec
    obtain ⟨-, tf, -, se⟩ := add_spec M sf
    obtain ⟨nf, -, -, -, te⟩ := (no_loss.k_term d hd).spec box_fin.2
    set K : ℕ := (max ((p.k.natAbs : ℤ) - d) 0).toNat with hK
    have Kz : ((K : ℕ) : ℤ) = max ((p.k.natAbs : ℤ) - d) 0 := Int.toNat_of_nonneg (le_max_right _ _)
    have Ke : (((max ((p.k.natAbs : ℤ) - d) 0) ^ 2 : ℤ) : ℝ) = ((K ^ 2 : ℕ) : ℝ) := by
      rw [← Kz]; push_cast; ring
    have Ke' : ((max (|p.k| - d) 0 : ℤ) : ℝ) ^ 2 = ((K ^ 2 : ℕ) : ℝ) := by
      have a : |p.k| = (p.k.natAbs : ℤ) := Int.abs_eq_natAbs p.k
      rw [a, ← Kz]; push_cast; ring
    have nk : p.num_k M d = lit M ((K ^ 2 : ℕ) : ℝ) := by unfold TailInput.num_k; rw [Ke]
    rw [nk] at nf te
    obtain ⟨-, nhi, nv⟩ := nat_bounds M nf
    have n0 : 0 ≤ (lit M ((K ^ 2 : ℕ) : ℝ)).val := nv ▸ rn_nonneg M (Nat.cast_nonneg _)
    have q0 : 0 ≤ (lit M ((K ^ 2 : ℕ) : ℝ)).val / p.box.r2.val := div_nonneg n0 r2.le
    obtain ⟨tlo, thi⟩ := near_bounds q0 te
    have kt : p.k_term M d = M.div_rn (lit M ((K ^ 2 : ℕ) : ℝ)) p.box.r2 := by
      unfold TailInput.k_term; rw [nk]
    rw [← kt] at tlo thi
    have tn : 0 ≤ (p.k_term M d).val := le_trans (mul_nonneg one_sub_u_nonneg q0) tlo
    set τ := ((K ^ 2 : ℕ) : ℝ) / p.box.r2.val with hτ
    have τ0 : 0 ≤ τ := div_nonneg (Nat.cast_nonneg _) r2.le
    have tb : (p.k_term M d).val ≤ (1 + u) * ((1 + u) * τ) := by
      refine thi.trans (mul_le_mul_of_nonneg_left ?_ one_add_u_pos.le)
      rw [hτ, mul_div_assoc']
      exact div_le_div_of_nonneg_right nhi r2.le
    have s0 : 0 ≤ (p.mu M L).val + (p.k_term M d).val := add_nonneg mun tn
    obtain ⟨slo, shi⟩ := near_bounds s0 se
    have sn : 0 ≤ (M.add_rn (p.mu M L) (p.k_term M d)).val := le_trans (mul_nonneg one_sub_u_nonneg s0) slo
    have p0 : 0 ≤ (M.add_rn (p.mu M L) (p.k_term M d)).val * (DOWN M).val := mul_nonneg sn W0
    obtain ⟨llo, lhi⟩ := near_bounds p0 le
    refine ⟨le_trans (mul_nonneg one_sub_u_nonneg p0) llo, ?_⟩
    have mu0' : 0 ≤ tailMu p.Q p.box := by
      have e : tailMu p.Q p.box = rlo * min (eigenvalueRadial (p.Q + 1) p.box) (eigenvalueVertical (p.Q + 1) p.box) := by
        unfold tailMu; rw [rloe]
      have h := ln0.le.trans lnb
      have h' : 0 ≤ min (eigenvalueRadial (p.Q + 1) p.box) (eigenvalueVertical (p.Q + 1) p.box) :=
        nonneg_of_mul_nonneg_right h (by positivity)
      rw [e]; exact mul_nonneg rlo0.le h'
    rw [Ke', ← hτ]
    set μ := tailMu p.Q p.box with hμ
    have sb : (M.add_rn (p.mu M L) (p.k_term M d)).val ≤ (1 + u) * ((1 + u) * ((1 + 1007 * u) * (μ + τ))) := by
      refine shi.trans (mul_le_mul_of_nonneg_left ?_ one_add_u_pos.le)
      have a : (p.k_term M d).val ≤ (1 + u) * ((1 + 1007 * u) * τ) := by
        refine tb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ τ0) one_add_u_pos.le)
        linarith
      exact le_trans (add_le_add mub a) (le_of_eq (by ring))
    have z0 : 0 ≤ μ + τ := add_nonneg mu0' τ0
    have k0 : 0 ≤ (1 + u) * ((1 + u) * ((1 + 1007 * u) * (μ + τ))) :=
      mul_nonneg one_add_u_pos.le (mul_nonneg one_add_u_pos.le (mul_nonneg (by positivity) z0))
    refine lhi.trans (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul sb Whi W0 k0) one_add_u_pos.le) ?_)
    have c : (1 + u) * ((1 + u) * ((1 + u) * (1 + 1007 * u)) * (1 - 9006 * u)) ≤ 1 - 7900 * u := by
      unfold u; norm_num
    have := mul_le_mul_of_nonneg_right c z0
    exact le_trans (le_of_eq (by ring)) this
  obtain ⟨L0, Lb⟩ := Lam 2 (by simp) no_loss.Lambda.1
  obtain ⟨Lω0, Lωb⟩ := Lam 1 (by simp) no_loss.Lambda.2.1
  change 0 ≤ (p.Lambda M L).val at L0
  change (p.Lambda M L).val ≤ (1 - 7900 * u) * Λ at Lb
  change 0 ≤ (p.Lambda_omega M L).val at Lω0
  change (p.Lambda_omega M L).val ≤ (1 - 7900 * u) * Λω at Lωb
  have U0 : (0 : ℝ) < 1 - 7900 * u := by unfold u; norm_num
  have Λ0 : 0 ≤ Λ := nonneg_of_mul_nonneg_right (L0.trans Lb) U0
  have Λω0 : 0 ≤ Λω := nonneg_of_mul_nonneg_right (Lω0.trans Lωb) U0
  obtain ⟨-, -, -, -, lve⟩ := no_loss.Lambda.2.2.spec
  have lp0 : 0 < (p.low_own M L).val * (DOWN M).val := mul_pos lo0 Wpos
  obtain ⟨vlo, vhi⟩ := near_bounds lp0.le lve
  have Lvpos : 0 < (p.Lambda_v M L).val := lt_of_lt_of_le (mul_pos one_sub_u_pos lp0) vlo
  have Lvb : (p.Lambda_v M L).val ≤ (1 - 7900 * u) * Λv := by
    have a0 : 0 ≤ Λv := by
      have h := lo0.le.trans lob
      exact nonneg_of_mul_nonneg_right h (by positivity)
    refine vhi.trans (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul lob Whi W0 (mul_nonneg (by positivity) a0))
      one_add_u_pos.le) ?_)
    have c : (1 + u) * ((1 + 1007 * u) * (1 - 9006 * u)) ≤ 1 - 7900 * u := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right c a0
    change (1 + u) * (((1 + 1007 * u) * Λv) * (1 - 9006 * u)) ≤ _
    exact le_trans (le_of_eq (by ring)) this
  have Λv0 : 0 < Λv := pos_of_mul_pos_right (lt_of_lt_of_le Lvpos Lvb) U0.le
  exact ⟨L0, Lb, Lω0, Lωb, Λ0, Λω0, Lvpos, Lvb, Λv0⟩

open TailInput in
/-- The test of lines 115-117: passing it bounds `alpha_s`, the three shares and `a_v_K / Λ_v` by `e Λ`, for
numbers `Λ`, `Λ_v` that the stored ones lie below. -/
lemma test_spec (M : ArithModel) (L : ArithLibsV5) (p : TailInput) (no_loss : p.NoLoss M L)
    (test : fle (p.rhs M L) (p.E M L)) (room0 : 0 < (p.room M L).val) (e0 : 0 ≤ p.e.val)
    (avf : (p.alpha_v M L).IsFin) (vsum : (p.v_sum M L).IsFin)
    (sh0 : (p.share M L 0).IsFin ∧ 0 ≤ (p.share M L 0).val)
    (sh1 : (p.share M L 1).IsFin ∧ 0 ≤ (p.share M L 1).val)
    (sh4 : (p.share M L 4).IsFin ∧ 0 ≤ (p.share M L 4).val)
    (bvn : 0 ≤ (p.beta_v M L).val) (lvn : 0 ≤ (p.lambda_v M L).val) (gvn : 0 ≤ (p.share_v M L 5).val)
    (aK0 : 0 ≤ (p.a_v_K M L).val) (aKm : max (p.v_sum M L).val 0 ≤ (p.a_v_K M L).val) {Λ Λv : ℝ}
    (L0 : 0 ≤ (p.Lambda M L).val) (Lb : (p.Lambda M L).val ≤ (1 - 7900 * u) * Λ) (Λ0 : 0 ≤ Λ)
    (Lvpos : 0 < (p.Lambda_v M L).val) (Lvb : (p.Lambda_v M L).val ≤ (1 - 7900 * u) * Λv) (Λv0 : 0 < Λv) :
    (p.alpha_s M L).val + (p.share M L 0).val + (p.share M L 1).val + (p.share M L 4).val
      + (p.a_v_K M L).val / Λv ≤ p.e.val * Λ := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨Df, -, roomf, roomv, roome⟩ := no_loss.room.2.spec
  obtain ⟨w1f, qrf, Dv, De⟩ := sub_spec M Df
  obtain ⟨Ef, asf, w1v, w1e⟩ := sub_spec M w1f
  have Lvf : (p.Lambda_v M L).IsFin := no_loss.Lambda.2.2.spec.2.2.1
  obtain ⟨pavf, Lv0, -, qrv, -⟩ := no_loss.room.1.spec Lvf
  obtain ⟨s2f, -, -, -⟩ := add_spec M (show (M.add_rn (M.add_rn (M.add_rn (p.alpha_v M L) (p.beta_v M L))
    (p.lambda_v M L)) (p.share_v M L 5)).IsFin from vsum)
  obtain ⟨s1f, -, -, -⟩ := add_spec M s2f
  obtain ⟨-, -, -, Ev, Ee⟩ := no_loss.weights.2.2.spec
  have E0' : 0 ≤ p.e.val * (p.Lambda M L).val := mul_nonneg e0 L0
  obtain ⟨Elo, Ehi⟩ := near_bounds E0' Ee
  have E0 : 0 ≤ (p.E M L).val := le_trans (mul_nonneg one_sub_u_nonneg E0') Elo
  have Eb : (1 + 7898 * u) * (p.E M L).val ≤ p.e.val * Λ := by
    have eL : 0 ≤ p.e.val * Λ := mul_nonneg e0 Λ0
    have a : (p.E M L).val ≤ (1 - 7898 * u) * (p.e.val * Λ) := by
      refine Ehi.trans ?_
      have x := mul_le_mul_of_nonneg_left Lb e0
      have y := mul_le_mul_of_nonneg_left x one_add_u_pos.le
      have c : (1 + u) * (1 - 7900 * u) ≤ 1 - 7898 * u := by unfold u; norm_num
      have d := mul_le_mul_of_nonneg_right c eL
      linarith
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + 7898 * u by positivity)
    have c : (1 + 7898 * u) * (1 - 7898 * u) ≤ 1 := by unfold u; norm_num
    have d := mul_le_mul_of_nonneg_right c eL
    linarith
  obtain ⟨-, -, qf, qv, qe⟩ := no_loss.test.1.spec Lvf
  obtain ⟨-, -, mf, mv, me⟩ := no_loss.test.2.spec
  have q0' : 0 ≤ (p.a_v_K M L).val / (p.Lambda_v M L).val := div_nonneg aK0 Lvpos.le
  obtain ⟨qlo, -⟩ := near_bounds q0' qe
  have q0 : 0 ≤ (p.q_av M L).val := le_trans (mul_nonneg one_sub_u_nonneg q0') qlo
  have c11 : 90071 * u ≤ (lit M (1 / 10 ^ 11)).val := by
    obtain ⟨-, lo, -, -⟩ := lit_pos M (x := 1 / 10 ^ 11)
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    exact le_trans (by unfold u; norm_num) lo
  have c110 : 0 ≤ (lit M (1 / 10 ^ 11)).val := le_trans (by positivity) c11
  have mg0 : 0 ≤ (lit M (1 / 10 ^ 11)).val * (p.room M L).val := mul_nonneg c110 room0.le
  obtain ⟨mlo, -⟩ := near_bounds mg0 me
  have mn : 0 ≤ (p.margin M L).val := le_trans (mul_nonneg one_sub_u_nonneg mg0) mlo
  have mR : 90000 * u * (p.room M L).val ≤ (p.margin M L).val := by
    refine le_trans ?_ mlo
    have a := mul_le_mul_of_nonneg_right c11 room0.le
    have b := mul_le_mul_of_nonneg_left a one_sub_u_nonneg
    have k : 90000 ≤ (1 - u) * 90071 := by unfold u; norm_num
    have d := mul_le_mul_of_nonneg_right k (mul_nonneg hu room0.le)
    linarith
  -- the sums of the test are finite
  have rhsf : (p.rhs M L).IsFin ∧ (p.rhs M L).val ≤ (p.E M L).val := by
    have x1 := add_up M (b := p.share M L 0) (Or.inl (show (p.alpha_s M L).IsFin from asf))
      (Or.inl sh0.1) (fun _ => sh0.2)
    have x2 := add_up M (b := p.share M L 1) x1 (Or.inl sh1.1) (fun _ => sh1.2)
    have x3 := add_up M (b := p.share M L 4) x2 (Or.inl sh4.1) (fun _ => sh4.2)
    have x4 := add_up M (b := p.q_av M L) x3 (Or.inl qf) (fun _ => q0)
    have x5 := add_up M (b := p.margin M L) x4 (Or.inl mf) (fun _ => mn)
    exact le_of_fle test Ef x5
  obtain ⟨y4f, -, -, y5e⟩ := add_spec M rhsf.1
  obtain ⟨y3f, -, -, y4e⟩ := add_spec M y4f
  obtain ⟨y2f, -, -, y3e⟩ := add_spec M y3f
  obtain ⟨y1f, -, -, y2e⟩ := add_spec M y2f
  obtain ⟨-, -, -, y1e⟩ := add_spec M y1f
  -- the bound for a negative `alpha_s`
  have qr0 : 0 ≤ (p.q_room M L).val ∧ (p.q_room M L).val ≤ (p.q_av M L).val := by
    have pv : (pyMax (p.alpha_v M L) float64Zero).val = max (p.alpha_v M L).val 0 := by
      rw [(pyMax_fin avf isFin_float64Zero).2, val_float64Zero]
    have h : (p.q_room M L).val = M.rn (max (p.alpha_v M L).val 0 / (p.Lambda_v M L).val) := by
      have h := qrv
      rw [pv] at h
      exact h
    have le1 : (p.alpha_v M L).val ≤ (p.v_sum M L).val := by
      have c := add_ge_left M (show (M.add_rn (p.alpha_v M L) (p.beta_v M L)).IsFin from s1f) bvn
      have d := add_ge_left M (show (M.add_rn (M.add_rn (M.add_rn (p.alpha_v M L) (p.beta_v M L)) (p.lambda_v M L))
        (p.share_v M L 5)).IsFin from vsum) gvn
      have f : (M.add_rn (p.alpha_v M L) (p.beta_v M L)).val ≤
          (M.add_rn (M.add_rn (p.alpha_v M L) (p.beta_v M L)) (p.lambda_v M L)).val := add_ge_left M s2f lvn
      exact c.trans (f.trans d)
    have le2 : max (p.alpha_v M L).val 0 ≤ (p.a_v_K M L).val := le_trans (max_le_max le1 le_rfl) aKm
    have h0 : 0 ≤ max (p.alpha_v M L).val 0 / (p.Lambda_v M L).val := div_nonneg (le_max_right _ _) Lvpos.le
    refine ⟨h ▸ rn_nonneg M h0, ?_⟩
    have g : (p.q_av M L).val = M.rn ((p.a_v_K M L).val / (p.Lambda_v M L).val) := qv
    rw [h, g]
    exact rn_mono M (div_le_div_of_nonneg_right le2 Lvpos.le)
  have shr : (TailInput.shrink M).IsFin ∧ 1 / 2 ≤ (TailInput.shrink M).val ∧ (TailInput.shrink M).val ≤ 1 := by
    have f : (TailInput.shrink M).IsFin := no_loss.room.2.spec.2.1
    refine ⟨f, ?_⟩
    obtain ⟨of, nf, sv, -⟩ := sub_spec M (show (M.sub_rn (lit M 1) (lit M (1 / 10 ^ 9))).IsFin from f)
    have one : (lit M 1).val = 1 := (roundRNVal_val M of).trans (rn_one M)
    have half : IsFloat64Unbounded (1 / 2 : ℝ) := NSOrbit.LapRnd219Aux1.isFloat64_half.1
    have small0 : 0 ≤ (lit M (1 / 10 ^ 9)).val := by
      rw [show (lit M (1 / 10 ^ 9)).val = M.rn (1 / 10 ^ 9) from roundRNVal_val M nf]
      exact rn_nonneg M (by positivity)
    have small1 : (lit M (1 / 10 ^ 9)).val ≤ 1 / 2 := by
      rw [show (lit M (1 / 10 ^ 9)).val = M.rn (1 / 10 ^ 9) from roundRNVal_val M nf]
      exact rn_le_of_le M half (by norm_num)
    have e : (TailInput.shrink M).val = M.rn ((lit M 1).val - (lit M (1 / 10 ^ 9)).val) := sv
    rw [e, one]
    exact ⟨le_rn_of_le M half (by linarith), rn_le_of_le M isFloat64Unbounded_one (by linarith)⟩
  have negα : -(p.alpha_s M L).val ≤ 5 * (p.room M L).val + 2 * (p.q_av M L).val := by
    have h := room_real (E := (p.E M L).val) (α := (p.alpha_s M L).val) (qr := (p.q_room M L).val)
      (w1 := (M.sub_rn (p.E M L) (p.alpha_s M L)).val) (D := (p.D M L).val) (f := (TailInput.shrink M).val)
      (R := (p.room M L).val) E0 qr0.1 shr.2.1 shr.2.2 w1e De roome room0
    linarith [qr0.2]
  have final := test_real (R := (p.room M L).val) sh0.2 sh1.2 sh4.2 q0 mn E0
    y1e y2e y3e y4e y5e rhsf.2 mR room0.le negα
  have aKdiv : (p.a_v_K M L).val / Λv ≤ (1 - 7898 * u) * (p.q_av M L).val := by
    have a : (p.a_v_K M L).val / Λv ≤ (1 - 7900 * u) * ((p.a_v_K M L).val / (p.Lambda_v M L).val) := by
      rw [mul_div_assoc', div_le_div_iff₀ Λv0 Lvpos]
      have := mul_le_mul_of_nonneg_left Lvb aK0
      linarith
    refine a.trans ?_
    have c : (1 - 7900 * u) ≤ (1 - 7898 * u) * (1 - u) := by unfold u; norm_num
    have d := mul_le_mul_of_nonneg_right c q0'
    have e := mul_le_mul_of_nonneg_left qlo (show 0 ≤ 1 - 7898 * u by unfold u; norm_num)
    have f : (p.q_av M L) = M.div_rn (p.a_v_K M L) (p.Lambda_v M L) := rfl
    rw [← f] at e
    linarith
  linarith only [final, aKdiv, Eb]

/-! ### The contract -/

open TailInput in
/-- `budgets.md`, section `tail_budgets`. `rlo`, `rhi` are the radial factors, `M c = max (rlo c) (rhi c)`,
`tailLambda`, `tailLambdaOmega`, `tailLambdaV` the exact `Λ`, `Λ_ω`, `Λ_v` of the page. Conclusions 1 and 4 are stated
for every `c` below the exact one: so they stay true for larger weights and smaller constants. -/
theorem tail_budgets.contract (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (p : TailInput)
    -- data check: the box of a cell of the quadtree
    (box_fin : p.box.r1.IsFin ∧ p.box.r2.IsFin)
    (box_order : 0 ≤ p.box.r1.val ∧ p.box.r1.val < p.box.r2.val ∧ p.box.z1.val < p.box.z2.val)
    -- test, `cells/cell_geometry.py:299`
    (degree : 2 ≤ p.Q)
    -- data check, `checks/mode_rule.py:50-52, 58`
    (energies : 0 ≤ p.e.val ∧ 0 ≤ p.e_omega.val)
    -- callers: `cells/charges.py:315`, `cells/leaf_data.py:332`
    (given : ∃ v, p.ell = some v ∧ v.IsFin ∧ 0 < v.val)
    -- data check, `checks/mode_rule.py:22-24, 60`
    (shares_nonneg : ∀ i, 0 ≤ (p.shares i).val)
    -- caller, `cells/charges.py:341`
    (extras : p.extra = (float64Zero, float64Zero))
    -- `Assumptions.md`, section 5: the square of the C library; `z1 < z2` side as well
    (square : ∀ d ∈ [p.dr M, p.dz M], (sqr M L d).IsFin ∧ |(sqr M L d).val - d.val ^ 2| ≤ 1000 * u * d.val ^ 2)
    -- the rerun
    (no_loss : p.NoLoss M L)
    {t : TailTable} (ht : some t ∈ tail_budgets M L cs p) :
    let rlo := p.r_near.val
    let rhi := p.r_far.val
    let m : ℝ → ℝ := fun c => max (rlo * c) (rhi * c)
    let cω := p.C.lam.val - p.a_omega.val
    let cs' := 1 / 2 * p.C.kappa.val * (p.C.g0.val + p.C.gPrime.val) * t.ell.val - p.a_s.val
    let cv := 1 / 2 * p.C.kappa.val * (p.C.g0.val + p.C.gPrime.val) / t.ell.val - p.a_v.val
    let Λ := tailLambda p.k p.Q p.box
    let Λω := tailLambdaOmega p.k p.Q p.box
    let Λv := tailLambdaV p.Q p.box
    (p.ell = some t.ell) ∧
    (t.A_omega.IsFin ∧ t.A_s.IsFin ∧ t.A_v.IsFin ∧ t.a_v_K.IsFin ∧ t.beta_s.IsFin ∧ t.lambda_s.IsFin ∧
      t.beta_v.IsFin ∧ t.lambda_v.IsFin ∧ t.gamma_s.IsFin ∧ t.gamma_v.IsFin) ∧
    (∀ c ≤ cω, m c + 8990 * u * |m c| ≤ t.A_omega.val) ∧
    (∀ c ≤ cs', m c + 8990 * u * |m c| ≤ t.A_s.val) ∧
    (∀ c ≤ cv, m c + 8990 * u * |m c| ≤ t.A_v.val) ∧
    max 0 (t.A_v.val + t.beta_v.val + t.lambda_v.val + t.gamma_v.val) ≤ t.a_v_K.val ∧
    (0 ≤ t.beta_s.val ∧ 0 ≤ t.lambda_s.val ∧ 0 ≤ t.beta_v.val ∧ 0 ≤ t.lambda_v.val ∧ 0 ≤ t.gamma_s.val ∧
      0 ≤ t.gamma_v.val) ∧
    ((0 < (p.shares 0).val → 0 < t.beta_s.val) ∧ (0 < (p.shares 1).val → 0 < t.lambda_s.val) ∧
      (0 < (p.shares 2).val → 0 < t.beta_v.val) ∧ (0 < (p.shares 3).val → 0 < t.lambda_v.val) ∧
      (0 < (p.shares 4).val → 0 < t.gamma_s.val) ∧ (0 < (p.shares 5).val → 0 < t.gamma_v.val)) ∧
    0 < Λv ∧
    (∀ c ≤ cω, ∀ e' eω : ℝ, p.e.val ≤ e' → p.e_omega.val ≤ eω →
      t.A_s.val + 2 * max 0 (m c - eω * Λω) + t.beta_s.val + t.lambda_s.val + t.gamma_s.val
        + t.a_v_K.val / Λv ≤ e' * Λ) := by
  intro rlo rhi m cω cs' cv Λ Λω Λv
  -- what the returned table says about the tests
  obtain ⟨_, low_test, _, top_test, _, -, ht⟩ := ht
  have roomPos : flt float64Zero (p.room M L) := by
    by_contra c
    rw [if_neg c] at ht
    exact absurd (Prog.mem_pure.1 ht) (by simp)
  rw [if_pos roomPos] at ht
  obtain ⟨_, test, ht⟩ := ht
  have ht' : t = p.table M L := Option.some.inj (Prog.mem_pure.1 ht)
  replace low_test : ∀ j ∈ [p.Q + 1, p.Q], p.eig_r M L j ≠ .nan ∧ p.eig_z M L j ≠ .nan := low_test
  replace top_test : p.T_arg M L ≠ .nan := top_test
  replace test : fle (p.rhs M L) (p.E M L) := test
  subst ht'
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have ex0 : p.extra.1 = float64Zero := by rw [extras]
  have ex1 : p.extra.2 = float64Zero := by rw [extras]
  obtain ⟨rnf, rff, rlo0, rlohi, rloe⟩ := radial_spec M p box_fin box_order
  change 0 < rlo at rlo0
  change rlo ≤ rhi at rlohi
  change rlo = _ at rloe
  -- the finiteness of the outputs, from `room > 0`
  obtain ⟨Df, -, roomf, roomv, roome⟩ := no_loss.room.2.spec
  have room0 : 0 < (p.room M L).val := pos_of_flt_zero roomPos roomf
  obtain ⟨w1f, qrf, Dv, De⟩ := sub_spec M Df
  obtain ⟨Ef, asf, w1v, w1e⟩ := sub_spec M w1f
  have Lvf : (p.Lambda_v M L).IsFin := no_loss.Lambda.2.2.spec.2.2.1
  obtain ⟨pavf, Lv0, -, qrv, -⟩ := no_loss.room.1.spec Lvf
  have avf : (p.alpha_v M L).IsFin := by
    have h : raise_ M (M.add_rn (p.A_v M L) p.extra.2) ≠ .negInf := raise_ne_negInf M _
    change p.alpha_v M L ≠ .negInf at h
    rcases e : p.alpha_v M L with ⟨x, hx⟩ | _ | _ | _
    · trivial
    · have h' : pyMax .posInf float64Zero = .posInf := by unfold pyMax; exact if_neg (fun c => c)
      rw [e, h'] at pavf; exact False.elim pavf
    · exact absurd e h
    · have h' : pyMax .nan float64Zero = .nan := by unfold pyMax; exact if_neg (fun c => c)
      rw [e, h'] at pavf; exact False.elim pavf
  have asin : (M.add_rn (M.add_rn (p.A_s M L) (p.two_T M L)) p.extra.1).IsFin := raise_arg M asf
  have avin : (M.add_rn (p.A_v M L) p.extra.2).IsFin := raise_arg M avf
  obtain ⟨sin, -, sinv, -⟩ := add_spec M asin
  obtain ⟨Asf, T2f, sinv', sine⟩ := add_spec M sin
  have Avf : (p.A_v M L).IsFin := (add_rn_isFin_args M avin).1
  obtain ⟨-, Tf, -, T2v, -⟩ := no_loss.weights.2.1.spec
  have rhi0 : 0 ≤ rhi := rlo0.le.trans rlohi
  obtain ⟨allf, alln, Sas, Sav, Sao, allow⟩ := allow_spec M L p no_loss rhi0
  change ∀ a : ℝ, |a| ≤ (p.moduli M).val → 890 * u * (rhi * |a|) ≤ (p.allowance M).val at allow
  -- `A_omega` is finite
  have qomf : (p.q_om M L).IsFin := no_loss.weights.1.spec.2.2.1
  have Aof : (p.A_omega M).IsFin := by
    have nn : p.A_omega M ≠ .negInf := by
      have h := raise_ne_negInf M (pyMax (M.mul_rn p.r_near (p.c_om M)) (M.mul_rn p.r_far (p.c_om M)))
      unfold TailInput.A_omega
      generalize raise_ M (pyMax (M.mul_rn p.r_near (p.c_om M)) (M.mul_rn p.r_far (p.c_om M))) = R at h ⊢
      have up : (R.IsFin ∨ R = .posInf) → M.add_rn R (p.allowance M) ≠ .negInf := by
        intro hR e
        rcases add_up M hR (Or.inl allf) (fun _ => alln) with f | f
        · have f' : (M.add_rn R (p.allowance M)).IsFin := f
          rw [e] at f'; exact f'
        · have f' : M.add_rn R (p.allowance M) = .posInf := f
          rw [e] at f'; cases f'
      rcases R with ⟨x, hx⟩ | _ | _ | _
      · exact up (Or.inl trivial)
      · exact up (Or.inr rfl)
      · exact absurd rfl h
      · rw [add_rn_nan_left M]; simp
    have T_top : p.T_arg M L ≠ .posInf := by
      intro e
      have h : p.T M L = .posInf := by
        unfold TailInput.T pyMax
        rw [e, if_pos (show flt float64Zero .posInf from trivial)]
      rw [h] at Tf; exact Tf
    obtain ⟨y, hy, qe⟩ := exists_finite_of_isFin qomf
    rcases e : p.A_omega M with ⟨x, hx⟩ | _ | _ | _
    · trivial
    · refine absurd ?_ T_top
      unfold TailInput.T_arg
      rw [e, qe, M.sub_rn_eq]
      rfl
    · exact absurd e nn
    · refine absurd ?_ top_test
      unfold TailInput.T_arg
      rw [e, qe, M.sub_rn_eq]
      rfl
  -- the length
  obtain ⟨v, ve, vf, v0⟩ := given
  have len : p.length M L = v := by
    have t : truthy v := (NSOrbit.LapRnd219Aux1.truthy_iff_ne_zero vf).2 v0.ne'
    unfold TailInput.length
    rw [ve]
    exact if_pos t
  -- `κ (g0 + g1) / 2`, times and divided by the length
  obtain ⟨halff, kapf, hf, hv, he⟩ := no_loss.kappa.1.spec
  have half : (lit M (1 / 2)).val = 1 / 2 := by
    have h : IsFloat64 (1 / 2 : ℝ) := NSOrbit.LapRnd219Aux1.isFloat64_half
    exact (roundRNVal_val M halff).trans (rn_of_isFloat64 M h)
  rw [half] at he
  obtain ⟨-, gtf, kgf, -, kge⟩ := no_loss.kappa.2.1.spec
  obtain ⟨-, -, -, ge⟩ := add_spec M gtf
  have lenf : (p.length M L).IsFin := by rw [len]; exact vf
  obtain ⟨-, -, tvf, -, tve⟩ := no_loss.kappa.2.2.1.spec lenf
  obtain ⟨-, -, tsf, -, tse⟩ := no_loss.kappa.2.2.2.spec
  have G : (1 / 2 * p.C.kappa.val) = p.C.kappa.val * (1 / 2) := by ring
  have he' : |(p.half_kappa M).val - p.C.kappa.val * (1 / 2)| ≤ u * |p.C.kappa.val * (1 / 2)| := by
    rw [mul_comm p.C.kappa.val]
    exact he
  have tvn : |(p.t_v M L).val - p.C.kappa.val * (1 / 2) * (p.C.g0.val + p.C.gPrime.val) * (1 / v.val)| ≤
      5 * u * |p.C.kappa.val * (1 / 2) * (p.C.g0.val + p.C.gPrime.val) * (1 / v.val)| := by
    refine t_err he' ge kge ?_
    have h := tve
    rw [len, ← mul_one_div] at h
    unfold TailInput.t_v
    rw [len]
    exact h
  have tsn : |(p.t_s M L).val - p.C.kappa.val * (1 / 2) * (p.C.g0.val + p.C.gPrime.val) * v.val| ≤
      5 * u * |p.C.kappa.val * (1 / 2) * (p.C.g0.val + p.C.gPrime.val) * v.val| := by
    refine t_err he' ge kge ?_
    have h := tse
    rw [len] at h
    unfold TailInput.t_s
    rw [len]
    exact h
  -- one of the three numbers `A`
  have mono : ∀ c c' : ℝ, c ≤ c' → m c + 8990 * u * |m c| ≤ m c' + 8990 * u * |m c'| := by
    intro c c' h
    refine mono_add_abs (by positivity) (by unfold u; norm_num) ?_
    exact max_le_max (mul_le_mul_of_nonneg_left h rlo0.le) (mul_le_mul_of_nonneg_left h rhi0)
  have Aabove : ∀ (c a : ℝ) (ch P1 P2 A : Float64Val), P1.IsFin → P2.IsFin →
      A = M.add_rn (raise_ M (pyMax P1 P2)) (p.allowance M) → A.IsFin →
      |ch.val - c| ≤ 7 * u * |c| + 6 * u * |a| → |P1.val - rlo * ch.val| ≤ u * |rlo * ch.val| →
      |P2.val - rhi * ch.val| ≤ u * |rhi * ch.val| → |a| ≤ (p.moduli M).val →
      m c + 8990 * u * |m c| ≤ A.val := by
    intro c a ch P1 P2 A f1 f2 e Af hc h1 h2 ha
    rw [e] at Af ⊢
    obtain ⟨Rf, -, -, Ae⟩ := add_spec M Af
    have inf := raise_arg M Rf
    have R := raise_ge M inf Rf
    rw [(pyMax_fin f1 f2).2] at R
    exact above_real rlo0.le rlohi hc h1 h2 R (allow a ha) Ae
  have concl1ω : ∀ c ≤ cω, m c + 8990 * u * |m c| ≤ (p.A_omega M).val := by
    intro c hc
    refine (mono c cω hc).trans ?_
    obtain ⟨-, cf, P1f', P1v', P1e'⟩ := no_loss.rc.2.1.1.spec
    obtain ⟨-, -, P2f', P2v', P2e'⟩ := no_loss.rc.2.1.2.spec
    obtain ⟨-, -, -, ce⟩ := sub_spec M cf
    refine Aabove cω p.a_omega.val (p.c_om M) _ _ _ P1f' P2f' rfl Aof ?_ P1e' P2e' Sao
    refine le_trans ce ?_
    have a := mul_nonneg hu (abs_nonneg p.a_omega.val)
    have b := mul_nonneg hu (abs_nonneg cω)
    change u * |cω| ≤ _
    linarith
  have concl1v : ∀ c ≤ cv, m c + 8990 * u * |m c| ≤ (p.A_v M L).val := by
    intro c hc
    refine (mono c cv hc).trans ?_
    obtain ⟨-, cf, P1f', P1v', P1e'⟩ := no_loss.rc.1.1.spec
    obtain ⟨-, -, P2f', P2v', P2e'⟩ := no_loss.rc.1.2.spec
    obtain ⟨-, -, -, ce⟩ := sub_spec M cf
    have e : cv = p.C.kappa.val * (1 / 2) * (p.C.g0.val + p.C.gPrime.val) * (1 / v.val) - p.a_v.val := by
      change 1 / 2 * p.C.kappa.val * (p.C.g0.val + p.C.gPrime.val) / (p.length M L).val - p.a_v.val = _
      rw [len]; ring
    refine Aabove cv p.a_v.val (p.c_v M L) _ _ _ P1f' P2f' rfl Avf ?_ P1e' P2e' Sav
    rw [e]
    exact c_err tvn ce
  have concl1s : ∀ c ≤ cs', m c + 8990 * u * |m c| ≤ (p.A_s M L).val := by
    intro c hc
    refine (mono c cs' hc).trans ?_
    obtain ⟨-, cf, P1f', P1v', P1e'⟩ := no_loss.rc.2.2.1.spec
    obtain ⟨-, -, P2f', P2v', P2e'⟩ := no_loss.rc.2.2.2.spec
    obtain ⟨-, -, -, ce⟩ := sub_spec M cf
    have e : cs' = p.C.kappa.val * (1 / 2) * (p.C.g0.val + p.C.gPrime.val) * v.val - p.a_s.val := by
      change 1 / 2 * p.C.kappa.val * (p.C.g0.val + p.C.gPrime.val) * (p.length M L).val - p.a_s.val = _
      rw [len]; ring
    have ch : |(-(p.c_s M L).val) - cs'| ≤ 7 * u * |cs'| + 6 * u * |p.a_s.val| := by
      rw [e]
      refine c_err tsn ?_
      have h : |(p.c_s M L).val - (p.a_s.val - (p.t_s M L).val)| ≤ u * |p.a_s.val - (p.t_s M L).val| := ce
      rw [show -(p.c_s M L).val - ((p.t_s M L).val - p.a_s.val) =
        -((p.c_s M L).val - (p.a_s.val - (p.t_s M L).val)) by ring, abs_neg,
        abs_sub_comm (p.t_s M L).val]
      exact h
    have flip : ∀ r : Float64Val, r.neg.val * (p.c_s M L).val = r.val * (p.c_s M L).neg.val := by
      intro r; rw [val_neg, val_neg]; ring
    rw [flip] at P1e' P2e'
    refine Aabove cs' p.a_s.val (p.c_s M L).neg _ _ _ P1f' P2f' rfl Asf ?_ P1e' P2e' Sas
    rw [val_neg]
    exact ch
  -- the eigenvalues, `Λ`, `Λ_ω`, `Λ_v`
  obtain ⟨L0, Lb, Lω0, Lωb, Λ0, Λω0, Lvpos, Lvb, Λv0⟩ := Lambda_spec M L p box_fin box_order degree square no_loss
  change (p.Lambda M L).val ≤ (1 - 7900 * u) * Λ at Lb
  change (p.Lambda_omega M L).val ≤ (1 - 7900 * u) * Λω at Lωb
  change (p.Lambda_v M L).val ≤ (1 - 7900 * u) * Λv at Lvb
  change 0 ≤ Λ at Λ0
  change 0 ≤ Λω at Λω0
  change 0 < Λv at Λv0
  obtain ⟨-, Wlo, -⟩ := DOWN_bounds M
  have W0 : 0 ≤ (DOWN M).val := le_trans (by unfold u; norm_num) Wlo
  have Wpos : 0 < (DOWN M).val := lt_of_lt_of_le (by unfold u; norm_num) Wlo
  -- the room and the shares
  have share0 : ∀ i, (p.share M L i).IsFin ∧ 0 ≤ (p.share M L i).val ∧ (0 < (p.shares i).val → 0 < (p.share M L i).val) := by
    intro i
    obtain ⟨-, -, f, -, e⟩ := (no_loss.share i).spec
    have h0 : 0 ≤ (p.shares i).val * (p.room M L).val := mul_nonneg (shares_nonneg i) room0.le
    obtain ⟨lo, -⟩ := near_bounds h0 e
    exact ⟨f, le_trans (mul_nonneg one_sub_u_nonneg h0) lo,
      fun h => lt_of_lt_of_le (mul_pos one_sub_u_pos (mul_pos h room0)) lo⟩
  have sharev : ∀ i ∈ ([2, 3, 5] : List (Fin 6)), (p.share_v M L i).IsFin ∧ 0 ≤ (p.share_v M L i).val ∧
      (0 < (p.shares i).val → 0 < (p.share_v M L i).val) := by
    intro i hi
    obtain ⟨-, -, f, -, e⟩ := (no_loss.share_v i hi).spec
    have h0 : 0 ≤ (p.share M L i).val * (p.Lambda_v M L).val := mul_nonneg (share0 i).2.1 Lvpos.le
    obtain ⟨lo, -⟩ := near_bounds h0 e
    exact ⟨f, le_trans (mul_nonneg one_sub_u_nonneg h0) lo,
      fun h => lt_of_lt_of_le (mul_pos one_sub_u_pos (mul_pos ((share0 i).2.2 h) Lvpos)) lo⟩
  have two : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
    obtain ⟨f, v⟩ := lit_small M (x := 2) zero_le_two le_rfl
    exact ⟨f, v.trans (rn_of_isFloat64 M NSOrbit.LapRnd219Aux1.isFloat64_two)⟩
  have pp : (p.positive_part M L).IsFin ∧ 0 ≤ (p.positive_part M L).val := by
    have nf := no_loss.positive.1.spec two.1
    obtain ⟨af, -, hf', hv', he''⟩ := nf
    have a0 : 0 ≤ (pyMax (p.alpha_v M L).neg float64Zero).val := by
      rw [(pyMax_fin (isFin_neg_iff.2 avf) isFin_float64Zero).2, val_float64Zero]
      exact le_max_right _ _
    have h0 : 0 ≤ (pyMax (p.alpha_v M L).neg float64Zero).val / (lit M 2).val := by
      rw [two.2]; exact div_nonneg a0 zero_le_two
    have n0 : 0 ≤ (p.neg_half M L).val := le_trans (mul_nonneg one_sub_u_nonneg h0) (near_bounds h0 he'').1
    obtain ⟨-, -, f, -, e⟩ := no_loss.positive.2.spec
    have m0 := mul_nonneg n0 W0
    exact ⟨f, le_trans (mul_nonneg one_sub_u_nonneg m0) (near_bounds m0 e).1⟩
  -- the velocity budgets
  have bvne : ∀ i : Fin 6, i ∈ ([2, 3] : List (Fin 6)) →
      ((M.add_rn (p.share_v M L i) (p.positive_part M L)).IsFin ∨
        M.add_rn (p.share_v M L i) (p.positive_part M L) = .posInf) := by
    intro i hi
    have hi' : i ∈ ([2, 3, 5] : List (Fin 6)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    exact add_up M (Or.inl (sharev i hi').1) (Or.inl pp.1) (fun _ => pp.2)
  have bv0 : ∀ i : Fin 6, i ∈ ([2, 3] : List (Fin 6)) →
      (M.add_rn (p.share_v M L i) (p.positive_part M L)).IsFin →
      0 ≤ (M.add_rn (p.share_v M L i) (p.positive_part M L)).val ∧
      (p.share_v M L i).val ≤ (M.add_rn (p.share_v M L i) (p.positive_part M L)).val := by
    intro i hi f
    have hi' : i ∈ ([2, 3, 5] : List (Fin 6)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    have h := add_ge_left M f pp.2
    exact ⟨(sharev i hi').2.1.trans h, h⟩
  have aKf : (p.a_v_K M L).IsFin := (no_loss.test.1.spec Lvf).1
  have vsum : (p.v_sum M L).IsFin := by
    have inf : (pyMax (p.v_sum M L) float64Zero).IsFin := raise_arg M aKf
    have s1 := add_up M (a := p.alpha_v M L) (b := p.beta_v M L) (Or.inl avf) (bvne 2 (by simp))
      (fun f => (bv0 2 (by simp) f).1)
    have s2 := add_up M (b := p.lambda_v M L) s1 (bvne 3 (by simp)) (fun f => (bv0 3 (by simp) f).1)
    have s3 := add_up M (b := p.share_v M L 5) s2 (Or.inl (sharev 5 (by simp)).1) (fun _ => (sharev 5 (by simp)).2.1)
    rcases s3 with s | s
    · exact s
    · have e : p.v_sum M L = .posInf := s
      have h : pyMax (p.v_sum M L) float64Zero = .posInf := by
        rw [e]
        unfold pyMax
        exact if_neg (fun c => c)
      rw [h] at inf
      exact inf.elim
  obtain ⟨s2f, gvf, s3v, s3e⟩ := add_spec M (show (M.add_rn (M.add_rn (M.add_rn (p.alpha_v M L) (p.beta_v M L))
    (p.lambda_v M L)) (p.share_v M L 5)).IsFin from vsum)
  obtain ⟨s1f, lvf, s2v, s2e⟩ := add_spec M s2f
  obtain ⟨-, bvf, s1v, s1e⟩ := add_spec M s1f
  have bvn := bv0 2 (by simp) bvf
  have lvn := bv0 3 (by simp) lvf
  change 0 ≤ (p.beta_v M L).val ∧ (p.share_v M L 2).val ≤ (p.beta_v M L).val at bvn
  change 0 ≤ (p.lambda_v M L).val ∧ (p.share_v M L 3).val ≤ (p.lambda_v M L).val at lvn
  have gvn := (sharev 5 (by simp)).2.1
  -- `a_v_K`
  have inf : (pyMax (p.v_sum M L) float64Zero).IsFin := raise_arg M aKf
  have aK := raise_ge M inf aKf
  change _ ≤ (p.a_v_K M L).val at aK
  rw [(pyMax_fin vsum isFin_float64Zero).2, val_float64Zero,
    abs_of_nonneg (le_max_right (p.v_sum M L).val 0)] at aK
  have m0 : 0 ≤ max (p.v_sum M L).val 0 := le_max_right _ _
  have aK0 : 0 ≤ (p.a_v_K M L).val := le_trans (add_nonneg m0 (mul_nonneg (by positivity) m0)) aK
  have aKm : max (p.v_sum M L).val 0 ≤ (p.a_v_K M L).val :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) m0)) aK
  -- `alpha_v` stands above `A_v`
  have av : (p.A_v M L).val + 9003 * u * |(p.A_v M L).val| ≤ (p.alpha_v M L).val := by
    have h := raise_ge M avin avf
    have e : (M.add_rn (p.A_v M L) p.extra.2).val = (p.A_v M L).val := by
      rw [add_rn_val M avin, ex1, val_float64Zero, add_zero]
      exact rn_of_unbounded M (isFloat64Unbounded_val Avf)
    rwa [e] at h
  have concl2 : max 0 ((p.A_v M L).val + (p.beta_v M L).val + (p.lambda_v M L).val + (p.share_v M L 5).val) ≤
      (p.a_v_K M L).val := by
    refine max_le aK0 ?_
    set A := (p.A_v M L).val with hA
    set B := (p.beta_v M L).val + (p.lambda_v M L).val + (p.share_v M L 5).val with hB
    have B0 : 0 ≤ B := add_nonneg (add_nonneg bvn.1 lvn.1) gvn
    rw [show A + (p.beta_v M L).val + (p.lambda_v M L).val + (p.share_v M L 5).val = A + B by rw [hB]; ring]
    by_cases pos : A + B ≤ 0
    · exact pos.trans aK0
    rw [not_le] at pos
    set α := (p.alpha_v M L).val with hα
    -- three rounded additions lose at most `4 u`
    have s4 : α + B - 4 * u * (|α| + B) ≤ (p.v_sum M L).val := by
      have z : |α - α| ≤ 0 * |α| := by simp
      have s1e' : |(M.add_rn (p.alpha_v M L) (p.beta_v M L)).val - (α + (p.beta_v M L).val)| ≤
          u * |α + (p.beta_v M L).val| := s1e
      obtain ⟨a1, b1⟩ := sum_step z (le_refl |α|) bvn.1 le_rfl s1e'
      obtain ⟨a2, b2⟩ := sum_step a1 b1 lvn.1 (by positivity) s2e
      obtain ⟨a3, -⟩ := sum_step a2 b2 gvn (by positivity) s3e
      have S0 : 0 ≤ |α| + (p.beta_v M L).val + (p.lambda_v M L).val + (p.share_v M L 5).val :=
        add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) bvn.1) lvn.1) gvn
      have four : |(p.v_sum M L).val - (α + (p.beta_v M L).val + (p.lambda_v M L).val + (p.share_v M L 5).val)| ≤
          4 * u * (|α| + (p.beta_v M L).val + (p.lambda_v M L).val + (p.share_v M L 5).val) := by
        refine a3.trans (mul_le_mul_of_nonneg_right ?_ S0)
        unfold u; norm_num
      have h := (abs_le.1 four).1
      rw [hB]
      linarith
    set α0 := A + 9003 * u * |A| with hα0
    have inc : α0 + B - 4 * u * (|α0| + B) ≤ α + B - 4 * u * (|α| + B) := by
      have h := mono_sub_abs (c := 4 * u) (by positivity) (by unfold u; norm_num) av
      linarith
    have aA := abs_nonneg A
    have aα0 : |α0| ≤ |A| + 9003 * u * |A| := by
      rw [hα0]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 9003 * u) aA)]
    have X : (1 - 4 * u) * (A + B) ≤ α0 + B - 4 * u * (|α0| + B) := by
      have uA : 0 ≤ u * |A| := mul_nonneg hu aA
      have a1 : 4 * u * |α0| ≤ 4 * u * (|A| + 9003 * u * |A|) :=
        mul_le_mul_of_nonneg_left aα0 (by positivity)
      have a3 : 4 * u * (-|A|) ≤ 4 * u * A := mul_le_mul_of_nonneg_left (neg_le.1 (neg_le_abs A)) (by positivity)
      have a4 : 36012 * u * (u * |A|) ≤ 1 * (u * |A|) :=
        mul_le_mul_of_nonneg_right (by unfold u; norm_num) uA
      have e1 : (1 - 4 * u) * (A + B) = A + B - 4 * u * A - 4 * u * B := by ring
      have e2 : α0 + B - 4 * u * (|α0| + B) = A + 9003 * (u * |A|) + B - 4 * u * |α0| - 4 * u * B := by
        rw [hα0]; ring
      have e3 : 4 * u * (|A| + 9003 * u * |A|) = 4 * (u * |A|) + 36012 * u * (u * |A|) := by ring
      have e4 : 4 * u * (-|A|) = -(4 * (u * |A|)) := by ring
      rw [e1, e2]
      linarith
    have s5 : (1 - 4 * u) * (A + B) ≤ (p.v_sum M L).val := X.trans (inc.trans s4)
    have s6 : (1 - 4 * u) * (A + B) ≤ max (p.v_sum M L).val 0 := s5.trans (le_max_left _ _)
    have k : 1 ≤ (1 + 9003 * u) * (1 - 4 * u) := by unfold u; norm_num
    have a := mul_le_mul_of_nonneg_right k pos.le
    have b := mul_le_mul_of_nonneg_left s6 (show 0 ≤ 1 + 9003 * u by positivity)
    rw [one_mul, mul_assoc] at a
    exact (a.trans b).trans (le_trans (le_of_eq (by ring)) aK)
  -- `alpha_s` stands above `A_s + 2 T`
  have T0 : 0 ≤ (p.T M L).val ∧ ((p.T_arg M L).IsFin → (p.T_arg M L).val ≤ (p.T M L).val) := by
    constructor
    · unfold TailInput.T pyMax
      split_ifs with h
      · have f : (p.T_arg M L).IsFin := by
          have e : p.T M L = p.T_arg M L := by unfold TailInput.T pyMax; rw [if_pos h]
          rw [← e]; exact Tf
        exact (pos_of_flt_zero h f).le
      · exact val_float64Zero.ge
    · intro f
      unfold TailInput.T
      rw [(pyMax_fin isFin_float64Zero f).2]
      exact le_max_right _ _
  have as1 : (p.A_s M L).val + 2 * (p.T M L).val ≤ (p.alpha_s M L).val := by
    have T2 : (p.two_T M L).val = 2 * (p.T M L).val := by
      have h : (p.two_T M L).val = M.rn ((lit M 2).val * (p.T M L).val) := T2v
      rw [h, two.2]
      refine rn_of_unbounded M ?_
      obtain ⟨mt, et, hm, he2, e⟩ := isFloat64Unbounded_val Tf
      exact ⟨mt, et + 1, hm, by omega, by rw [e, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring⟩
    have h := raise_ge M asin asf
    change _ ≤ (p.alpha_s M L).val at h
    set Z := (p.A_s M L).val + 2 * (p.T M L).val with hZ
    have w : Z - u * |Z| ≤ (M.add_rn (M.add_rn (p.A_s M L) (p.two_T M L)) p.extra.1).val := by
      have e : (M.add_rn (M.add_rn (p.A_s M L) (p.two_T M L)) p.extra.1).val =
          (M.add_rn (p.A_s M L) (p.two_T M L)).val := by
        rw [sinv, ex0, val_float64Zero, add_zero]
        exact rn_of_unbounded M (isFloat64Unbounded_val sin)
      rw [e]
      have a := (abs_le.1 sine).1
      rw [T2] at a
      rw [hZ]
      linarith
    refine le_trans ?_ h
    refine le_trans ?_ (mono_add_abs (c := 9003 * u) (by positivity) (by unfold u; norm_num) w)
    have aZ := abs_nonneg Z
    have b : |Z| - u * |Z| ≤ abs (Z - u * |Z|) := by
      have x := abs_sub_abs_le_abs_sub Z (Z - u * |Z|)
      rw [show Z - (Z - u * |Z|) = u * |Z| by ring, abs_of_nonneg (mul_nonneg hu aZ)] at x
      linarith
    have c := mul_le_mul_of_nonneg_left b (show 0 ≤ 9003 * u by positivity)
    have uu : u * u ≤ u * (1 / 100000) := mul_le_mul_of_nonneg_left (by linarith) hu
    have d := mul_le_mul_of_nonneg_right uu aZ
    have e := mul_nonneg hu aZ
    linarith
  -- `T` stands above the exact one
  have TT : max 0 (m cω - p.e_omega.val * Λω) ≤ (p.T M L).val := by
    refine max_le T0.1 ?_
    by_cases neg : m cω - p.e_omega.val * Λω ≤ 0
    · exact neg.trans T0.1
    rw [not_le] at neg
    have A := concl1ω cω le_rfl
    have eL : 0 ≤ p.e_omega.val * Λω := mul_nonneg energies.2 Λω0
    have m0' : 0 < m cω := by linarith
    rw [abs_of_pos m0'] at A
    obtain ⟨-, -, -, qv, qe⟩ := no_loss.weights.1.spec
    have q0 : 0 ≤ p.e_omega.val * (p.Lambda_omega M L).val := mul_nonneg energies.2 Lω0
    obtain ⟨-, qhi⟩ := near_bounds q0 qe
    have qb : (p.q_om M L).val ≤ p.e_omega.val * Λω := by
      refine qhi.trans ?_
      have a := mul_le_mul_of_nonneg_left Lωb energies.2
      have b := mul_le_mul_of_nonneg_left a one_add_u_pos.le
      have c : (1 + u) * (1 - 7900 * u) ≤ 1 := by unfold u; norm_num
      have d := mul_le_mul_of_nonneg_right c eL
      linarith
    have pos : 0 < (p.A_omega M).val - (p.q_om M L).val := by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8990) hu) m0'.le
      linarith
    have Targf : (p.T_arg M L).IsFin := by
      unfold TailInput.T_arg
      rw [sub_rn_finite M Aof qomf]
      refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
      rw [abs_of_pos pos]
      have q1 : 0 ≤ (p.q_om M L).val := by
        have h : (p.q_om M L).val = M.rn (p.e_omega.val * (p.Lambda_omega M L).val) := qv
        rw [h]; exact rn_nonneg M q0
      exact le_trans (by linarith) (le_trans (le_abs_self _) (abs_val_le_omegaMax Aof))
    refine le_trans ?_ (T0.2 Targf)
    obtain ⟨-, -, -, te⟩ := sub_spec M (show (M.sub_rn (p.A_omega M) (p.q_om M L)).IsFin from Targf)
    have lo : (1 - u) * ((p.A_omega M).val - (p.q_om M L).val) ≤ (p.T_arg M L).val :=
      (near_bounds pos.le te).1
    refine le_trans ?_ lo
    have a : (1 + 8990 * u) * m cω - p.e_omega.val * Λω ≤ (p.A_omega M).val - (p.q_om M L).val := by
      linarith only [A, qb, mul_nonneg hu m0'.le]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a one_sub_u_nonneg)
    have k : 1 ≤ (1 - u) * (1 + 8990 * u) := by unfold u; norm_num
    have b := mul_le_mul_of_nonneg_right k m0'.le
    have c := mul_nonneg hu eL
    linarith
  -- the test
  have tst := test_spec M L p no_loss test room0 energies.1 avf vsum ⟨(share0 0).1, (share0 0).2.1⟩
    ⟨(share0 1).1, (share0 1).2.1⟩ ⟨(share0 4).1, (share0 4).2.1⟩ bvn.1 lvn.1 gvn aK0 aKm L0 Lb Λ0 Lvpos Lvb Λv0
  -- assembly
  refine ⟨?_, ⟨Aof, Asf, Avf, aKf, (share0 0).1, (share0 1).1, bvf, lvf, (share0 4).1, gvf⟩, concl1ω, concl1s,
    concl1v, concl2, ⟨(share0 0).2.1, (share0 1).2.1, bvn.1, lvn.1, (share0 4).2.1, gvn⟩,
    ⟨(share0 0).2.2, (share0 1).2.2, fun h => lt_of_lt_of_le ((sharev 2 (by simp)).2.2 h) bvn.2,
      fun h => lt_of_lt_of_le ((sharev 3 (by simp)).2.2 h) lvn.2, (share0 4).2.2, (sharev 5 (by simp)).2.2⟩,
    Λv0, fun c hc e' eω he heω => ?_⟩
  · change p.ell = some (p.length M L)
    rw [len]
    exact ve
  · have T1 : max 0 (m c - p.e_omega.val * Λω) ≤ (p.T M L).val := by
      refine le_trans (max_le_max le_rfl (sub_le_sub_right ?_ _)) TT
      exact max_le_max (mul_le_mul_of_nonneg_left hc rlo0.le) (mul_le_mul_of_nonneg_left hc rhi0)
    have T2 : max 0 (m c - eω * Λω) ≤ (p.T M L).val :=
      le_trans (max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right heω Λω0) _)) T1
    have E' := mul_le_mul_of_nonneg_right he Λ0
    change (p.A_s M L).val + 2 * max 0 (m c - eω * Λω) + (p.share M L 0).val + (p.share M L 1).val
      + (p.share M L 4).val + (p.a_v_K M L).val / Λv ≤ e' * Λ
    linarith only [T2, tst, as1, E']

end cells.budgets

/-! ### `band_weights` -/

namespace cells.budgets

/-- The arguments of `band_weights`; `ell` is given by every call, `add` are the three added charges. -/
structure BandInput where
  box : CellBox
  k : ℤ
  e : Float64Val
  e_omega : Float64Val
  a_omega : Float64Val
  a_s : Float64Val
  a_v : Float64Val
  C : FieldConstants
  ell : Float64Val
  add : Float64Val × Float64Val × Float64Val

namespace BandInput

variable (M : ArithModel) (L : ArithLibsV5) (p : BandInput)

/-- `abs(k)`, line 130. -/
def n : ℕ := p.k.natAbs
/-- Line 131. -/
noncomputable def kap : Float64Val := M.mul_rn p.C.kappa (UP M)
/-- Lines 133-135. -/
noncomputable def a_om' : Float64Val := lower_difference M p.a_omega p.add.1
noncomputable def a_s' : Float64Val := lower_difference M p.a_s p.add.2.1
noncomputable def a_v' : Float64Val := lower_difference M p.a_v p.add.2.2
/-- `r2 ** 2`. -/
noncomputable def r2sq : Float64Val := sqr M L p.box.r2
/-- `e * j / r2 ** 2 / UP` for a whole number `j` (lines 138, 139). -/
noncomputable def sq_term (e : Float64Val) (j : ℕ) : Float64Val :=
  M.div_rn (M.div_rn (M.mul_rn e (lit M (j : ℝ))) (p.r2sq M L)) (UP M)
noncomputable def gain : Float64Val := M.add_rn (p.sq_term M L p.e ((p.n - 2) ^ 2)) (p.a_s' M)
noncomputable def inner : Float64Val := M.add_rn (p.a_om' M) (p.sq_term M L p.e_omega ((p.n - 1) ^ 2))
/-- `vorticity`, line 139. -/
noncomputable def vort : Float64Val := (lower_difference M (p.inner M L) p.C.lam).neg
noncomputable def half : Float64Val := M.mul_rn (lit M (1 / 2)) (p.kap M)
/-- `.5 * kappa * g_prime`. -/
noncomputable def hg : Float64Val := M.mul_rn (p.half M) p.C.gPrime
/-- `velocity`, line 140. -/
noncomputable def vel : Float64Val := (lower_difference M (p.a_v' M) (M.div_rn (p.hg M) p.ell)).neg
/-- The four terms of `cost`, lines 141-143. -/
noncomputable def c1 : Float64Val := M.mul_rn (p.hg M) p.ell
noncomputable def c2 : Float64Val := M.mul_rn (lit M 2) (pyMax float64Zero (p.vort M L))
noncomputable def c3 : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn (p.kap M) p.C.g0) p.box.r2) (lit M ((p.n - 1 : ℕ) : ℝ))
noncomputable def c4 : Float64Val :=
  M.mul_rn (M.div_rn (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L)) (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ))) (UP M)
noncomputable def cost : Float64Val :=
  M.add_rn (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M)) (p.c4 M L)
noncomputable def lam_s : Float64Val := lower_difference M (p.gain M L) (p.cost M L)
/-- Lines 146-150, the branch `|k| < 2`. -/
noncomputable def g_total : Float64Val := M.add_rn p.C.g0 p.C.gPrime
noncomputable def htot : Float64Val := M.mul_rn (p.half M) (p.g_total M)
noncomputable def vort_low : Float64Val := (lower_difference M (p.a_om' M) p.C.lam).neg
noncomputable def low_s : Float64Val := lower_difference M (p.a_s' M)
  (M.add_rn (M.mul_rn (p.htot M) p.ell) (M.mul_rn (lit M 2) (pyMax float64Zero (p.vort_low M))))
noncomputable def low_v : Float64Val := lower_difference M (p.a_v' M) (M.div_rn (p.htot M) p.ell)

/-- The product that the last `lower_difference` subtracts (line 144): `10^-11 * (|gain| + |cost|)`. -/
noncomputable def size_p : Float64Val :=
  M.mul_rn (lit M (1 / 10 ^ 11)) (M.add_rn (p.gain M L).abs (p.cost M L).abs)

end BandInput

open BandInput in
open Classical in
/-- `band_weights`, lines 121-151. `none` is Python's `None`; a pair `(Lambda_s, None)` is `(x, none)`. The three
conversions of the whole numbers `(k-2)^2`, `(k-1)^2`, `k-1` raise `OverflowError` when too large; the tests are those
of `top` (lines 25) and of `low` (line 31). -/
noncomputable def band_weights (M : ArithModel) (L : ArithLibsV5) (p : BandInput) :
    Prog (Option (Float64Val × Option Float64Val)) := do
  if 2 ≤ p.n then do
    Prog.require ((lit M (((p.n - 2) ^ 2 : ℕ) : ℝ)).IsFin ∧ (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ)).IsFin ∧
      (lit M ((p.n - 1 : ℕ) : ℝ)).IsFin)
    Prog.require (p.vort M L ≠ .nan)
    Prog.require (p.vel M ≠ .nan)
    pure (if flt float64Zero (p.lam_s M L) then some (p.lam_s M L, none) else none)
  else do
    Prog.require (p.vort_low M ≠ .nan)
    Prog.require (p.low_s M ≠ .nan ∧ p.low_v M ≠ .nan)
    pure (if flt float64Zero (pyMin (p.low_s M) (p.low_v M)) then some (p.low_s M, some (p.low_v M)) else none)

/-- No underflow and no overflow in the products, quotients and squares of the branch `|k| >= 2`. Supplier: the
rerun, `checks/underflow.py:170`, with the same arguments. -/
structure BandNoLoss (M : ArithModel) (L : ArithLibsV5) (p : BandInput) : Prop where
  gain : KMul M p.e (lit M (((p.n - 2) ^ 2 : ℕ) : ℝ)) ∧
    KDiv M (M.mul_rn p.e (lit M (((p.n - 2) ^ 2 : ℕ) : ℝ))) (p.r2sq M L) ∧
    KDiv M (M.div_rn (M.mul_rn p.e (lit M (((p.n - 2) ^ 2 : ℕ) : ℝ))) (p.r2sq M L)) (UP M)
  omega : KMul M p.e_omega (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ)) ∧
    KDiv M (M.mul_rn p.e_omega (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ))) (p.r2sq M L) ∧
    KDiv M (M.div_rn (M.mul_rn p.e_omega (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ))) (p.r2sq M L)) (UP M)
  kappa : KMul M p.C.kappa (UP M) ∧ KMul M (lit M (1 / 2)) (p.kap M) ∧ KMul M (p.half M) p.C.gPrime ∧
    KDiv M (p.hg M) p.ell ∧ KMul M (p.hg M) p.ell
  swirl : KMul M (p.kap M) p.C.g0 ∧ KMul M (M.mul_rn (p.kap M) p.C.g0) p.box.r2 ∧
    KDiv M (M.mul_rn (M.mul_rn (p.kap M) p.C.g0) p.box.r2) (lit M ((p.n - 1 : ℕ) : ℝ))
  vel : KMul M (pyMax float64Zero (p.vel M)) (p.r2sq M L) ∧
    KDiv M (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L)) (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ)) ∧
    KMul M (M.div_rn (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L)) (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ))) (UP M)
  size : KMul M (lit M (1 / 10 ^ 11)) (M.add_rn (p.gain M L).abs (p.cost M L).abs)

/-! ### Lemmas -/

lemma two_zpow (M : ArithModel) {j : ℤ} (h : -1074 ≤ j) : M.rn ((2 : ℝ) ^ j) = (2 : ℝ) ^ j := by
  refine rn_of_unbounded M ⟨1, j, ?_, h, by simp⟩
  norm_num

/-- Above a normal 64-bit number `b` the next one is farther than `u b`. -/
lemma gap_above {a b : ℝ} (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (bn : (2 : ℝ) ^ (-1022 : ℤ) ≤ b) (h : b < a) : ∃ j : ℤ, -1074 ≤ j ∧ (2 : ℝ) ^ j ≤ a - b ∧ u * b < (2 : ℝ) ^ j := by
  obtain ⟨m, e, hm, he, eb⟩ := hb
  obtain ⟨m', e', hm', -, ea⟩ := ha
  have two : (0 : ℝ) < 2 := two_pos
  have b0 : 0 < b := lt_of_lt_of_le (zpow_pos two _) bn
  have m0 : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := by
      rw [eb] at b0
      exact pos_of_mul_pos_left b0 (zpow_pos two _).le
    exact_mod_cast this
  -- the normalised form of `b`
  have norm : ∃ (n : ℕ) (f : ℤ), 2 ^ 52 ≤ n ∧ n < 2 ^ 53 ∧ b = (n : ℝ) * (2 : ℝ) ^ f := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le m0.le
    have n0 : n ≠ 0 := by omega
    have n53 : n < 2 ^ 53 := by
      have h1 : (n : ℤ) ≤ 2 ^ 53 - 1 := le_trans (le_abs_self _) hm
      omega
    have lg : n.log2 ≤ 52 := by
      have := (Nat.log2_lt n0).2 n53
      omega
    set t := 52 - n.log2 with ht
    refine ⟨n * 2 ^ t, e - t, ?_, ?_, ?_⟩
    · have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le n0
      calc 2 ^ 52 = 2 ^ n.log2 * 2 ^ t := by rw [← pow_add]; congr 1; omega
        _ ≤ n * 2 ^ t := Nat.mul_le_mul_right _ h1
    · have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      calc n * 2 ^ t < 2 ^ (n.log2 + 1) * 2 ^ t := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ 53 := by rw [← pow_add]; congr 1; omega
    · rw [eb, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_sub₀ two.ne', zpow_natCast]
      push_cast
      field_simp
  obtain ⟨n, f, n52, n53, bf⟩ := norm
  have F : (0 : ℝ) < (2 : ℝ) ^ f := zpow_pos two _
  have nr : (n : ℝ) < 2 ^ 53 := by exact_mod_cast n53
  have nr' : (2 : ℝ) ^ 52 ≤ (n : ℝ) := by exact_mod_cast n52
  have f1 : -1074 ≤ f := by
    by_contra c
    have c' : f ≤ -1075 := by omega
    have h1 : b < (2 : ℝ) ^ 53 * (2 : ℝ) ^ (-1075 : ℤ) := by
      rw [bf]
      exact mul_lt_mul nr (zpow_le_zpow_right₀ one_le_two c') F (by positivity)
    have h2 : (2 : ℝ) ^ 53 * (2 : ℝ) ^ (-1075 : ℤ) = (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ two.ne']
      congr 1
    linarith
  refine ⟨f, f1, ?_, ?_⟩
  · have ef : f ≤ e' := by
      by_contra c
      have c' : e' + 1 ≤ f := by omega
      have h1 : a ≤ (2 : ℝ) ^ 53 * (2 : ℝ) ^ e' := by
        rw [ea]
        refine mul_le_mul_of_nonneg_right ?_ (zpow_pos two _).le
        have h2 : m' ≤ 2 ^ 53 := le_trans (le_abs_self _) (le_trans hm' (by norm_num))
        exact_mod_cast h2
      have h3 : (2 : ℝ) ^ 53 * (2 : ℝ) ^ e' ≤ (2 : ℝ) ^ 52 * (2 : ℝ) ^ f := by
        have h4 : (2 : ℝ) ^ (e' + 1) ≤ (2 : ℝ) ^ f := zpow_le_zpow_right₀ one_le_two c'
        rw [zpow_add_one₀ two.ne'] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
        refine le_trans (le_of_eq ?_) h5
        rw [pow_succ]
        ring
      have h6 : (2 : ℝ) ^ 52 * (2 : ℝ) ^ f ≤ b := by rw [bf]; exact mul_le_mul_of_nonneg_right nr' F.le
      linarith
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e' - f by omega)
    have e'e : e' = f + d := by omega
    have az : a = ((m' * 2 ^ d : ℤ) : ℝ) * (2 : ℝ) ^ f := by
      rw [ea, e'e, zpow_add₀ two.ne', zpow_natCast]
      push_cast
      ring
    have lt : (n : ℤ) < m' * 2 ^ d := by
      have h1 : (n : ℝ) * (2 : ℝ) ^ f < ((m' * 2 ^ d : ℤ) : ℝ) * (2 : ℝ) ^ f := by rw [← bf, ← az]; exact h
      have h2 := lt_of_mul_lt_mul_right h1 F.le
      exact_mod_cast h2
    have h1 : (n : ℝ) + 1 ≤ ((m' * 2 ^ d : ℤ) : ℝ) := by
      have : (n : ℤ) + 1 ≤ m' * 2 ^ d := lt
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_right h1 F.le
    rw [← az, add_mul, one_mul, ← bf] at h2
    linarith
  · have h1 : b < (2 : ℝ) ^ 53 * (2 : ℝ) ^ f := by rw [bf]; exact mul_lt_mul_of_pos_right nr F
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < u from by unfold u; positivity)
    refine lt_of_lt_of_eq h2 ?_
    rw [← mul_assoc, show u * (2 : ℝ) ^ 53 = 1 by unfold u; norm_num, one_mul]

/-- A rounded sum below the normal range is exact. -/
lemma small_exact (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin)
    (s : |(M.add_rn a b).val| < (2 : ℝ) ^ (-1022 : ℤ)) : (M.add_rn a b).val = a.val + b.val := by
  obtain ⟨fa, fb, v, -⟩ := add_spec M h
  have small : |a.val + b.val| < (2 : ℝ) ^ (-1022 : ℤ) := by
    by_contra c
    rw [not_lt] at c
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn |a.val + b.val| := by
      have h2 := rn_mono M c
      rwa [two_zpow M (by norm_num)] at h2
    rw [rn_abs, ← v] at h1
    exact absurd s (not_lt.2 h1)
  rw [v]
  exact rn_of_unbounded M (isFloat64Unbounded_add_of_small (isFloat64Unbounded_val fa)
    (isFloat64Unbounded_val fb) small)

/-- `lower_difference` of a rounded sum stays below the exact difference. -/
lemma sum_minus (M : ArithModel) {a t lam : Float64Val} (h : (M.add_rn a t).IsFin)
    (r : (lower_difference M (M.add_rn a t) lam).IsFin) :
    (lower_difference M (M.add_rn a t) lam).val ≤ a.val + t.val - lam.val := by
  obtain ⟨-, c, -⟩ := lower_difference.contract M (M.add_rn a t) lam
  obtain ⟨-, -, c1, c2⟩ := c r
  obtain ⟨-, -, v, e⟩ := add_spec M h
  by_cases s : |a.val + t.val| < (2 : ℝ) ^ (-1022 : ℤ)
  · have s' : |(M.add_rn a t).val| < (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [v]
      have h2 := rn_of_unbounded M (isFloat64Unbounded_add_of_small (isFloat64Unbounded_val
        (add_rn_isFin_args M h).1) (isFloat64Unbounded_val (add_rn_isFin_args M h).2) s)
      rwa [h2]
    rw [small_exact M h s'] at c1
    linarith
  · rw [not_lt] at s
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(M.add_rn a t).val| := by
      have h2 := rn_mono M s
      rw [two_zpow M (by norm_num), rn_abs, ← v] at h2
      exact h2
    have h3 := c2 (le_trans big (le_add_of_nonneg_right (abs_nonneg _)))
    have l0 := abs_nonneg lam.val
    have hu := u_nonneg
    have u1 : u ≤ 1 / 10 ^ 15 := u_le
    set S := a.val + t.val with hS
    set x := (M.add_rn a t).val with hx
    have S0 := abs_nonneg S
    have xl : (1 - u) * |S| ≤ |x| := by
      have h4 := abs_sub_abs_le_abs_sub S x
      rw [abs_sub_comm] at h4
      linarith
    have k : u * |S| ≤ 90000 * u * |x| := by
      have h5 := mul_le_mul_of_nonneg_left xl (show 0 ≤ 90000 * u by positivity)
      have h6 : 1 ≤ 90000 * (1 - u) := by unfold u; norm_num
      have h7 := mul_le_mul_of_nonneg_right h6 (mul_nonneg hu S0)
      nlinarith
    have h8 := (abs_le.1 e).2
    have h9 := mul_nonneg (show 0 ≤ 90000 * u by positivity) l0
    nlinarith

lemma fin_of_flt_zero {v : Float64Val} (h : flt float64Zero v) (n : v ≠ .posInf) : v.IsFin ∧ 0 < v.val := by
  rcases v with ⟨x, hx⟩ | _ | _ | _
  · exact ⟨trivial, h⟩
  · exact absurd rfl n
  · exact False.elim h
  · exact False.elim h

/-- `top(0., v)` is finite only if `v` is finite (it is never `-oo` here). -/
lemma top_zero_fin {v : Float64Val} (h : (pyMax float64Zero v).IsFin) (n1 : v ≠ .nan) (n2 : v ≠ .negInf) :
    v.IsFin ∧ (pyMax float64Zero v).val = max 0 v.val := by
  have f : v.IsFin := by
    rcases v with ⟨x, hx⟩ | _ | _ | _
    · trivial
    · have e : pyMax float64Zero .posInf = .posInf := by
        unfold pyMax; exact if_pos (show flt float64Zero .posInf from trivial)
      rw [e] at h; exact False.elim h
    · exact absurd rfl n2
    · exact absurd rfl n1
  refine ⟨f, ?_⟩
  rw [(pyMax_fin isFin_float64Zero f).2, val_float64Zero]

lemma neg_lower_ne_negInf (M : ArithModel) (a b : Float64Val) : (lower_difference M a b).neg ≠ .negInf := by
  intro e
  have h := (lower_difference.contract M a b).1
  rcases d : lower_difference M a b with ⟨x, hx⟩ | _ | _ | _
  · rw [d] at e; cases e
  · exact h d
  · rw [d] at e; cases e
  · rw [d] at e; cases e

/-- The stored `e j / r^2 / UP` is at most the exact `e j / r^2`. -/
lemma sq_term_le (M : ArithModel) {e s : Float64Val} {j : ℕ} {r : ℝ} (e0 : 0 ≤ e.val) (r0 : 0 < r) (sf : s.IsFin)
    (square : |s.val - r ^ 2| ≤ 1000 * u * r ^ 2) (k1 : KMul M e (lit M (j : ℝ)))
    (k2 : KDiv M (M.mul_rn e (lit M (j : ℝ))) s) (k3 : KDiv M (M.div_rn (M.mul_rn e (lit M (j : ℝ))) s) (UP M)) :
    (M.div_rn (M.div_rn (M.mul_rn e (lit M (j : ℝ))) s) (UP M)).val ≤ e.val * j / r ^ 2 := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨-, jf, -, -, ae⟩ := k1.spec
  obtain ⟨-, -, -, -, be⟩ := k2.spec sf
  obtain ⟨Uf, Uv⟩ := UP_val M
  obtain ⟨-, -, -, -, te⟩ := k3.spec Uf
  obtain ⟨-, jhi, jv⟩ := nat_bounds M jf
  have J0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have jh0 : 0 ≤ (lit M (j : ℝ)).val := jv ▸ rn_nonneg M J0
  have p0 := mul_nonneg e0 jh0
  obtain ⟨alo, ahi⟩ := near_bounds p0 ae
  have a0 := le_trans (mul_nonneg one_sub_u_nonneg p0) alo
  have r2 : 0 < r ^ 2 := pow_pos r0 2
  have slo : (1 - 1000 * u) * r ^ 2 ≤ s.val := by
    have := (abs_le.1 square).1
    linarith
  have s0 : 0 < s.val := lt_of_lt_of_le (mul_pos (by unfold u; norm_num) r2) slo
  have q0 := div_nonneg a0 s0.le
  obtain ⟨blo, bhi⟩ := near_bounds q0 be
  have b0 := le_trans (mul_nonneg one_sub_u_nonneg q0) blo
  have U0 : 0 < (UP M).val := by rw [Uv]; positivity
  have q1 := div_nonneg b0 U0.le
  obtain ⟨-, thi⟩ := near_bounds q1 te
  set a := (M.mul_rn e (lit M (j : ℝ))).val with ha
  set b := (M.div_rn (M.mul_rn e (lit M (j : ℝ))) s).val with hb
  set t := (M.div_rn (M.div_rn (M.mul_rn e (lit M (j : ℝ))) s) (UP M)).val with ht
  have A : a ≤ (1 + u) * ((1 + u) * (e.val * j)) := by
    refine ahi.trans (mul_le_mul_of_nonneg_left ?_ one_add_u_pos.le)
    refine le_trans (mul_le_mul_of_nonneg_left jhi e0) (le_of_eq ?_)
    ring
  have B : b * s.val ≤ (1 + u) * a := by
    refine le_trans (mul_le_mul_of_nonneg_right bhi s0.le) (le_of_eq ?_)
    rw [mul_assoc, div_mul_cancel₀ _ s0.ne']
  have T : t * (UP M).val ≤ (1 + u) * b := by
    refine le_trans (mul_le_mul_of_nonneg_right thi U0.le) (le_of_eq ?_)
    rw [mul_assoc, div_mul_cancel₀ _ U0.ne']
  rw [le_div_iff₀ r2]
  rcases le_or_gt t 0 with t0 | t0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg t0 r2.le) (mul_nonneg e0 J0)
  have c : (1 + u) * ((1 + u) * ((1 + u) * (1 + u))) ≤ (UP M).val * (1 - 1000 * u) := by
    rw [Uv]; unfold u; norm_num
  have ej := mul_nonneg e0 J0
  have X : t * (UP M).val * s.val ≤ (1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * (e.val * j)))) := by
    refine le_trans (mul_le_mul_of_nonneg_right T s0.le) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans B (mul_le_mul_of_nonneg_left A one_add_u_pos.le)) one_add_u_pos.le
  have Y : t * r ^ 2 * ((UP M).val * (1 - 1000 * u)) ≤ t * (UP M).val * s.val := by
    have h := mul_le_mul_of_nonneg_left slo (mul_nonneg t0.le U0.le)
    refine le_trans (le_of_eq ?_) h
    ring
  have Z := mul_le_mul_of_nonneg_right c ej
  have W : t * r ^ 2 * ((UP M).val * (1 - 1000 * u)) ≤ e.val * j * ((UP M).val * (1 - 1000 * u)) := by
    refine Y.trans (X.trans (le_trans (le_of_eq ?_) (Z.trans (le_of_eq (mul_comm _ _)))))
    ring
  exact le_of_mul_le_mul_right W (mul_pos U0 (by unfold u; norm_num))

/-- `W` grows with the five weights and falls when a constant grows. -/
lemma band_mono {k : ℕ} (k2 : 2 ≤ k) {r2 e ew aw as av kc lam g0 g1 ell e' ew' aw' as' av' kc' lam' g0' g1' : ℝ}
    (r0 : 0 < r2) (l0 : 0 < ell) (he : e ≤ e') (hew : ew ≤ ew') (haw : aw ≤ aw') (has : as ≤ as') (hav : av ≤ av')
    (kc0 : 0 ≤ kc') (hkc : kc' ≤ kc) (hlam : lam' ≤ lam) (g00 : 0 ≤ g0') (hg0 : g0' ≤ g0) (g10 : 0 ≤ g1')
    (hg1 : g1' ≤ g1) :
    cellBandLambdaS k r2 e ew aw as av kc lam g0 g1 ell ≤
      cellBandLambdaS k r2 e' ew' aw' as' av' kc' lam' g0' g1' ell := by
  have K : (2 : ℝ) ≤ k := by exact_mod_cast k2
  have k1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have kg1 : kc' * g1' ≤ kc * g1 := mul_le_mul hkc hg1 g10 (kc0.trans hkc)
  have kg0 : kc' * g0' ≤ kc * g0 := mul_le_mul hkc hg0 g00 (kc0.trans hkc)
  have t1 : e * ((k : ℝ) - 2) ^ 2 / r2 ^ 2 ≤ e' * ((k : ℝ) - 2) ^ 2 / r2 ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (sq_nonneg _)
  have t2 : 1 / 2 * kc' * g1' * ell ≤ 1 / 2 * kc * g1 * ell := by
    have h := mul_le_mul_of_nonneg_right kg1 l0.le
    nlinarith
  have t3 : max 0 (lam' - aw' - ew' * ((k : ℝ) - 1) ^ 2 / r2 ^ 2) ≤
      max 0 (lam - aw - ew * ((k : ℝ) - 1) ^ 2 / r2 ^ 2) := by
    refine max_le_max le_rfl ?_
    have h : ew * ((k : ℝ) - 1) ^ 2 / r2 ^ 2 ≤ ew' * ((k : ℝ) - 1) ^ 2 / r2 ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hew (sq_nonneg _)) (sq_nonneg _)
    linarith
  have t4 : kc' * g0' * r2 / ((k : ℝ) - 1) ≤ kc * g0 * r2 / ((k : ℝ) - 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right kg0 r0.le) k1.le
  have t5 : max 0 (1 / 2 * kc' * g1' / ell - av') * r2 ^ 2 / ((k : ℝ) - 1) ^ 2 ≤
      max 0 (1 / 2 * kc * g1 / ell - av) * r2 ^ 2 / ((k : ℝ) - 1) ^ 2 := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le_max le_rfl ?_) (sq_nonneg _)) (sq_nonneg _)
    have h : 1 / 2 * kc' * g1' / ell ≤ 1 / 2 * kc * g1 / ell := by
      refine div_le_div_of_nonneg_right ?_ l0.le
      nlinarith
    linarith
  unfold cellBandLambdaS
  linarith

/-! ### The contract -/

open BandInput in
open BandInput in
/-- Line 145: the last difference lies below the exact one of the first term and the four stored costs. -/
private lemma band_sum (M : ArithModel) (L : ArithLibsV5) (p : BandInput) (gf : (p.gain M L).IsFin)
    (cf : (p.cost M L).IsFin) (Λf : (p.lam_s M L).IsFin) (n1' : 0 ≤ (p.c1 M).val) (n2' : 0 ≤ (p.c2 M L).val)
    (n3' : 0 ≤ (p.c3 M).val) (n4' : 0 ≤ (p.c4 M L).val) :
    (p.lam_s M L).val ≤ (p.sq_term M L p.e ((p.n - 2) ^ 2)).val + (p.a_s' M).val
      - ((p.c1 M).val + (p.c2 M L).val + (p.c3 M).val + (p.c4 M L).val) := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have o0 := one_sub_u_nonneg
  set n2 := (p.n - 2) ^ 2 with hn2
  obtain ⟨-, ld, -⟩ := lower_difference.contract M (p.gain M L) (p.cost M L)
  obtain ⟨s2f, c4f, costv, coste⟩ := add_spec M (show (M.add_rn (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M))
    (p.c4 M L)).IsFin from cf)
  obtain ⟨s1f, c3f, s2v, s2e⟩ := add_spec M s2f
  obtain ⟨c1f, c2f, s1v, s1e⟩ := add_spec M s1f
  obtain ⟨-, asf, gv, ge⟩ := add_spec M (show (M.add_rn (p.sq_term M L p.e n2) (p.a_s' M)).IsFin from gf)
  have down : ∀ (a b : Float64Val), (M.add_rn a b).IsFin → 0 ≤ a.val → 0 ≤ b.val →
      (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧ 0 ≤ (M.add_rn a b).val := by
    intro a b f a0 b0
    obtain ⟨-, -, -, e⟩ := add_spec M f
    have h := (near_bounds (add_nonneg a0 b0) e).1
    exact ⟨h, le_trans (mul_nonneg o0 (add_nonneg a0 b0)) h⟩
  obtain ⟨d1, m1⟩ := down _ _ s1f n1' n2'
  obtain ⟨d2, m2⟩ := down _ _ s2f m1 n3'
  obtain ⟨d3, m3⟩ := down (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M)) (p.c4 M L) cf m2 n4'
  change _ ≤ (p.cost M L).val at d3
  change 0 ≤ (p.cost M L).val at m3
  set S := (p.c1 M).val + (p.c2 M L).val + (p.c3 M).val + (p.c4 M L).val with hS
  have Sle : (1 - u) ^ 3 * S ≤ (p.cost M L).val := by
    refine le_trans ?_ d3
    have a := mul_le_mul_of_nonneg_left d1 o0
    have b := mul_le_mul_of_nonneg_left (show (1 - u) * ((1 - u) * ((p.c1 M).val + (p.c2 M L).val) + (p.c3 M).val) ≤
      (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M)).val from
        le_trans (mul_le_mul_of_nonneg_left (by linarith) o0) d2) o0
    have o1 : 1 - u ≤ 1 := by linarith
    have c3s : (1 - u) * (p.c3 M).val ≤ (p.c3 M).val := mul_le_of_le_one_left n3' o1
    have h3 : (1 - u) ^ 2 * (p.c3 M).val ≤ (1 - u) * (p.c3 M).val := by
      rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left c3s o0
    have h4 : (1 - u) ^ 3 * (p.c4 M L).val ≤ (1 - u) * (p.c4 M L).val := by
      refine mul_le_mul_of_nonneg_right ?_ n4'
      exact pow_le_of_le_one o0 o1 (by norm_num)
    have h5 : (1 - u) ^ 3 * (p.c3 M).val ≤ (1 - u) ^ 2 * (p.c3 M).val := by
      refine mul_le_mul_of_nonneg_right ?_ n3'
      exact pow_le_pow_of_le_one o0 o1 (by norm_num)
    have e : (1 - u) * ((1 - u) * ((1 - u) * ((p.c1 M).val + (p.c2 M L).val) + (p.c3 M).val) + (p.c4 M L).val) =
        (1 - u) ^ 3 * ((p.c1 M).val + (p.c2 M L).val) + (1 - u) ^ 2 * (p.c3 M).val + (1 - u) * (p.c4 M L).val := by
      ring
    refine le_trans ?_ (le_trans (le_of_eq e.symm) ?_)
    · rw [hS]
      have : (1 - u) ^ 3 * ((p.c1 M).val + (p.c2 M L).val + (p.c3 M).val + (p.c4 M L).val) =
          (1 - u) ^ 3 * ((p.c1 M).val + (p.c2 M L).val) + (1 - u) ^ 3 * (p.c3 M).val +
            (1 - u) ^ 3 * (p.c4 M L).val := by ring
      rw [this]
      linarith
    · have h6 := mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (add_le_add_left d1 (p.c3 M).val) o0 |>.trans d2) (p.c4 M L).val) o0
      exact le_trans (le_of_eq (by ring)) (le_trans h6 le_rfl)
  have S0 : 0 ≤ S := add_nonneg (add_nonneg (add_nonneg n1' n2') n3') n4'
  have Sc : S ≤ (1 + 4 * u) * (p.cost M L).val := by
    have k : 1 ≤ (1 + 4 * u) * (1 - u) ^ 3 := by unfold u; norm_num
    have a := mul_le_mul_of_nonneg_right k S0
    have b := mul_le_mul_of_nonneg_left Sle (show 0 ≤ 1 + 4 * u by positivity)
    linarith
  -- the last difference
  have main : (p.lam_s M L).val ≤ (p.sq_term M L p.e n2).val + (p.a_s' M).val - S := by
    obtain ⟨-, -, l1, l2⟩ := ld Λf
    change (p.lam_s M L).val ≤ _ at l1
    change _ → (p.lam_s M L).val ≤ _ at l2
    have gv' : (p.gain M L).val = M.rn ((p.sq_term M L p.e n2).val + (p.a_s' M).val) := gv
    have ge' : |(p.gain M L).val - ((p.sq_term M L p.e n2).val + (p.a_s' M).val)| ≤
        u * |(p.sq_term M L p.e n2).val + (p.a_s' M).val| := ge
    set E := (p.sq_term M L p.e n2).val + (p.a_s' M).val with hE
    have cabs : |(p.cost M L).val| = (p.cost M L).val := abs_of_nonneg m3
    by_cases big2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(p.gain M L).val| + |(p.cost M L).val|
    · have h := l2 big2
      rw [cabs] at h
      have ga := abs_nonneg (p.gain M L).val
      have Eb : |E| ≤ 2 * |(p.gain M L).val| := by
        have h4 := abs_sub_abs_le_abs_sub E (p.gain M L).val
        rw [abs_sub_comm] at h4
        have h5 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) (abs_nonneg E)
        linarith
      have h6 := (abs_le.1 ge').2
      have h7 := mul_le_mul_of_nonneg_left Eb hu
      have h8 := mul_nonneg hu ga
      have h9 := mul_nonneg hu m3
      linarith
    · rw [not_le] at big2
      rw [cabs] at big2
      have gs : |(p.gain M L).val| < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_le_of_lt (le_add_of_nonneg_right m3) big2
      have cs : (p.cost M L).val < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) big2
      have ex3 : (p.cost M L).val = (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M)).val + (p.c4 M L).val :=
        small_exact M cf (by exact lt_of_eq_of_lt (abs_of_nonneg m3) cs)
      have s2s : (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M)).val < (2 : ℝ) ^ (-1022 : ℤ) := by linarith
      have ex2 := small_exact M s2f (by exact lt_of_eq_of_lt (abs_of_nonneg m2) s2s)
      have s1s : (M.add_rn (p.c1 M) (p.c2 M L)).val < (2 : ℝ) ^ (-1022 : ℤ) := by linarith
      have ex1 := small_exact M s1f (by exact lt_of_eq_of_lt (abs_of_nonneg m1) s1s)
      have cS : (p.cost M L).val = S := by rw [ex3, ex2, ex1]
      have gex : (p.gain M L).val = E :=
        small_exact M (show (M.add_rn (p.sq_term M L p.e n2) (p.a_s' M)).IsFin from gf) gs
      rw [gex, cS] at l1
      exact l1
  exact main

open BandInput in
/-- The size of the result of `band_weights` against the number `p` of line 144. -/
private lemma band_size (M : ArithModel) (L : ArithLibsV5) (p : BandInput) (no_loss : BandNoLoss M L p)
    (gf : (p.gain M L).IsFin) (cf : (p.cost M L).IsFin) (Λf : (p.lam_s M L).IsFin) (Λ0 : 0 < (p.lam_s M L).val) :
    u * (p.size_p M L).val < (p.lam_s M L).val ∧
      (p.lam_s M L).val ≤ 101 / 100 * 10 ^ 11 * (p.size_p M L).val := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨qf, c11v⟩ := And.intro no_loss.size.1 (lit_pos M (x := 1 / 10 ^ 11)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)))
  obtain ⟨-, clo, -, c0⟩ := c11v
  obtain ⟨-, sf, -, -, qe⟩ := no_loss.size.spec
  obtain ⟨-, -, sv, -⟩ := add_spec M sf
  rw [val_abs, val_abs] at sv
  set g := (p.gain M L).val with hg'
  set c := (p.cost M L).val with hc'
  set c11 := (lit M (1 / 10 ^ 11)).val with hc11
  set s := (M.add_rn (p.gain M L).abs (p.cost M L).abs).val with hs
  have gc0 : 0 ≤ |g| + |c| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have s0 : 0 ≤ s := sv ▸ rn_nonneg M gc0
  have gs : |g| ≤ s := by
    rw [sv]
    exact le_rn_of_le M (isFloat64Unbounded_abs (isFloat64Unbounded_val gf)) (le_add_of_nonneg_right (abs_nonneg _))
  have cs : |c| ≤ s := by
    rw [sv]
    exact le_rn_of_le M (isFloat64Unbounded_abs (isFloat64Unbounded_val cf)) (le_add_of_nonneg_left (abs_nonneg _))
  have Dfq : (M.sub_rn (p.gain M L) (p.cost M L)).IsFin ∧ (p.size_p M L).IsFin :=
    sub_rn_isFin_args M (show (M.sub_rn (M.sub_rn (p.gain M L) (p.cost M L)) (p.size_p M L)).IsFin from Λf)
  obtain ⟨Df, pf⟩ := Dfq
  have Dv := sub_rn_val M Df
  have Λv : (p.lam_s M L).val = M.rn ((M.sub_rn (p.gain M L) (p.cost M L)).val - (p.size_p M L).val) :=
    sub_rn_val M (show (M.sub_rn (M.sub_rn (p.gain M L) (p.cost M L)) (p.size_p M L)).IsFin from Λf)
  set D := (M.sub_rn (p.gain M L) (p.cost M L)).val with hD
  set q := (p.size_p M L).val with hq
  have Dgt : q < D := by
    by_contra cc
    rw [not_lt] at cc
    have h1 := rn_mono M (show D - q ≤ 0 by linarith)
    rw [rn_zero, ← Λv] at h1
    exact absurd Λ0 (not_lt.2 h1)
  have prod : (2 : ℝ) ^ (-1022 : ℤ) ≤ |c11 * s| := by
    rcases no_loss.size.2 with z | n
    swap
    · exact n
    exfalso
    have z' : c11 * s = 0 := z
    have s00 : s = 0 := (mul_eq_zero.1 z').resolve_left c0.ne'
    have g00' : g = 0 := abs_nonpos_iff.1 (s00 ▸ gs)
    have c00 : c = 0 := abs_nonpos_iff.1 (s00 ▸ cs)
    have D00 : D = 0 := by
        rw [Dv]; change M.rn (g - c) = 0; rw [g00', c00, sub_zero, rn_zero]
    have q0' : q = 0 := by
      have h1 : q = M.rn (c11 * s) := mul_rn_val M pf
      rw [h1, z', rn_zero]
    linarith
  have qv : q = M.rn (c11 * s) := mul_rn_val M pf
  have cs0 : 0 ≤ c11 * s := mul_nonneg c0.le s0
  rw [abs_of_nonneg cs0] at prod
  have qn : (2 : ℝ) ^ (-1022 : ℤ) ≤ q := by
    have h1 := rn_mono M prod
    rwa [two_zpow M (by norm_num), ← qv] at h1
  have Du : IsFloat64Unbounded D := isFloat64Unbounded_val Df
  have qu : IsFloat64Unbounded q := isFloat64Unbounded_val pf
  obtain ⟨j, j1, j2, j3⟩ := gap_above Du qu qn Dgt
  constructor
  · refine lt_of_lt_of_le j3 ?_
    have h1 := rn_mono M j2
    rwa [two_zpow M j1, ← Λv] at h1
  · have q0' : 0 ≤ q := le_trans (zpow_pos two_pos _).le qn
    have ΛD : (p.lam_s M L).val ≤ D := by
      rw [Λv]
      exact rn_le_of_le M Du (by linarith)
    have Ds : D ≤ s := by
      rw [Dv, sv]
      change M.rn (g - c) ≤ M.rn (|g| + |c|)
      refine rn_mono M ?_
      have a := le_abs_self g
      have b := neg_le_abs c
      linarith
    have q1 : (1 - u) * (c11 * s) ≤ q := (near_bounds cs0 qe).1
    have q2 : (1 - u) * ((1 - u) * (1 / 10 ^ 11) * s) ≤ q :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right clo s0) one_sub_u_nonneg) q1
    have k : 1 ≤ 101 / 100 * 10 ^ 11 * ((1 - u) * ((1 - u) * (1 / 10 ^ 11))) := by unfold u; norm_num
    have a := mul_le_mul_of_nonneg_right k s0
    have b := mul_le_mul_of_nonneg_left q2 (show (0 : ℝ) ≤ 101 / 100 * 10 ^ 11 by positivity)
    refine ΛD.trans (Ds.trans ?_)
    linarith

/-- `budgets.md`, section `band_weights`. `cellBandLambdaS` is the number `W` of the page. -/
theorem band_weights.contract (M : ArithModel) (L : ArithLibsV5) (p : BandInput)
    -- data check of the box
    (radius : p.box.r2.IsFin ∧ 0 < p.box.r2.val)
    -- caller, `cells/leaf_data.py:271`
    (mode : 2 ≤ p.n)
    -- data check, `checks/mode_rule.py:50-52, 58`
    (energies : 0 ≤ p.e.val ∧ 0 ≤ p.e_omega.val)
    -- caller: `field_constants`
    (consts : 0 ≤ p.C.kappa.val ∧ 0 ≤ p.C.g0.val ∧ 0 ≤ p.C.gPrime.val)
    -- caller: the ell of the cell
    (length : p.ell.IsFin ∧ 0 < p.ell.val)
    -- `Assumptions.md`, section 5
    (square : (p.r2sq M L).IsFin ∧ |(p.r2sq M L).val - p.box.r2.val ^ 2| ≤ 1000 * u * p.box.r2.val ^ 2)
    -- the rerun
    (no_loss : BandNoLoss M L p)
    {pair : Float64Val × Option Float64Val} (h : some pair ∈ band_weights M L p) :
    ∃ Λ : Float64Val, pair = (Λ, none) ∧ Λ.IsFin ∧ 0 < Λ.val ∧
      (p.a_omega.IsFin ∧ p.a_s.IsFin ∧ p.a_v.IsFin ∧ p.add.1.IsFin ∧ p.add.2.1.IsFin ∧ p.add.2.2.IsFin) ∧
      (∀ e eω aω aS aV κ lam g0 g1 : ℝ, p.e.val ≤ e → p.e_omega.val ≤ eω →
        p.a_omega.val - p.add.1.val ≤ aω → p.a_s.val - p.add.2.1.val ≤ aS → p.a_v.val - p.add.2.2.val ≤ aV →
        0 ≤ κ → κ ≤ p.C.kappa.val → lam ≤ p.C.lam.val → 0 ≤ g0 → g0 ≤ p.C.g0.val → 0 ≤ g1 → g1 ≤ p.C.gPrime.val →
        Λ.val ≤ cellBandLambdaS p.n p.box.r2.val e eω aω aS aV κ lam g0 g1 p.ell.val) ∧
      (u * (p.size_p M L).val < Λ.val ∧ Λ.val ≤ 101 / 100 * 10 ^ 11 * (p.size_p M L).val ∧
        (1 / 10 ^ 100 ≤ (p.size_p M L).val → (p.size_p M L).val ≤ 10 ^ 100 →
          1 / 10 ^ 116 < Λ.val ∧ Λ.val < 10 ^ 112)) := by
  unfold band_weights at h
  rw [if_pos mode] at h
  obtain ⟨_, ⟨n2f, n1f, n3f⟩, _, vortn, _, veln, h⟩ := h
  have h' := Prog.mem_pure.1 h
  have pos : flt float64Zero (p.lam_s M L) := by
    by_contra c
    rw [if_neg c] at h'
    cases h'
  rw [if_pos pos] at h'
  have pe : pair = (p.lam_s M L, none) := Option.some.inj h'
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨r2f, r0⟩ := radius
  obtain ⟨κ0, g00, g10⟩ := consts
  obtain ⟨lf, l0⟩ := length
  obtain ⟨Uf, Uv⟩ := UP_val M
  have U0 : 0 < (UP M).val := by rw [Uv]; positivity
  set r := p.box.r2.val with hr
  have r2 : 0 < r ^ 2 := pow_pos r0 2
  -- the result is finite and positive
  obtain ⟨notTop, ld, -⟩ := lower_difference.contract M (p.gain M L) (p.cost M L)
  obtain ⟨Λf, Λ0⟩ := fin_of_flt_zero pos (show p.lam_s M L ≠ .posInf from notTop)
  obtain ⟨gf, cf, -, -⟩ := ld Λf
  -- the sums
  obtain ⟨s2f, c4f, costv, coste⟩ := add_spec M (show (M.add_rn (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M))
    (p.c4 M L)).IsFin from cf)
  obtain ⟨s1f, c3f, s2v, s2e⟩ := add_spec M s2f
  obtain ⟨c1f, c2f, s1v, s1e⟩ := add_spec M s1f
  obtain ⟨-, asf, gv, ge⟩ := add_spec M (show (M.add_rn (p.sq_term M L p.e ((p.n - 2) ^ 2)) (p.a_s' M)).IsFin from gf)
  -- vorticity and velocity are finite
  have top2 : (pyMax float64Zero (p.vort M L)).IsFin := (mul_rn_isFin_args M c2f).2
  obtain ⟨vof, vov⟩ := top_zero_fin top2 vortn (neg_lower_ne_negInf M _ _)
  have mvel : (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L)).IsFin :=
    div_rn_isFin_left M no_loss.vel.2.1.1
  have topv : (pyMax float64Zero (p.vel M)).IsFin := (mul_rn_isFin_args M mvel).1
  obtain ⟨vef, vev⟩ := top_zero_fin topv veln (neg_lower_ne_negInf M _ _)
  have ldω : (lower_difference M (p.inner M L) p.C.lam).IsFin := isFin_neg_iff.1 vof
  have ldv : (lower_difference M (p.a_v' M) (M.div_rn (p.hg M) p.ell)).IsFin := isFin_neg_iff.1 vef
  obtain ⟨innf, lamf, -, -⟩ := (lower_difference.contract M _ _).2.1 ldω
  obtain ⟨avf, tvf, avle, -⟩ := (lower_difference.contract M _ _).2.1 ldv
  obtain ⟨aωf, t1f, -, -⟩ := add_spec M (show (M.add_rn (p.a_om' M) (p.sq_term M L p.e_omega ((p.n - 1) ^ 2))).IsFin
    from innf)
  obtain ⟨aωf0, d0f, aωle, -⟩ := (lower_difference.contract M p.a_omega p.add.1).2.1 aωf
  obtain ⟨asf0, d1f, asle, -⟩ := (lower_difference.contract M p.a_s p.add.2.1).2.1 asf
  obtain ⟨avf0, d2f, avle0, -⟩ := (lower_difference.contract M p.a_v p.add.2.2).2.1 avf
  change (p.a_om' M).val ≤ p.a_omega.val - p.add.1.val at aωle
  change (p.a_s' M).val ≤ p.a_s.val - p.add.2.1.val at asle
  change (p.a_v' M).val ≤ p.a_v.val - p.add.2.2.val at avle0
  -- the whole numbers
  set n1 := (p.n - 1) ^ 2 with hn1
  set n2 := (p.n - 2) ^ 2 with hn2
  have n10 : 1 ≤ n1 := Nat.one_le_pow _ _ (by omega)
  have n1r : ((n1 : ℕ) : ℝ) = ((p.n : ℝ) - 1) ^ 2 := by
    rw [hn1, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p.n), Nat.cast_one]
  have n2r : ((n2 : ℕ) : ℝ) = ((p.n : ℝ) - 2) ^ 2 := by
    rw [hn2, Nat.cast_pow, Nat.cast_sub mode, Nat.cast_ofNat]
  have n3r : (((p.n - 1 : ℕ)) : ℝ) = (p.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p.n), Nat.cast_one]
  have K : (2 : ℝ) ≤ p.n := by exact_mod_cast mode
  have k1 : (0 : ℝ) < (p.n : ℝ) - 1 := by linarith
  -- the two terms with the energies
  have G : (p.sq_term M L p.e n2).val ≤ p.e.val * ((p.n : ℝ) - 2) ^ 2 / r ^ 2 := by
    rw [← n2r]
    exact sq_term_le M energies.1 r0 square.1 square.2 no_loss.gain.1 no_loss.gain.2.1 no_loss.gain.2.2
  have Gω : (p.sq_term M L p.e_omega n1).val ≤ p.e_omega.val * ((p.n : ℝ) - 1) ^ 2 / r ^ 2 := by
    rw [← n1r]
    exact sq_term_le M energies.2 r0 square.1 square.2 no_loss.omega.1 no_loss.omega.2.1 no_loss.omega.2.2
  -- `x_omega`
  have Vω : p.C.lam.val - (p.a_omega.val - p.add.1.val) - p.e_omega.val * ((p.n : ℝ) - 1) ^ 2 / r ^ 2 ≤
      (p.vort M L).val := by
    have h1 := sum_minus M (show (M.add_rn (p.a_om' M) (p.sq_term M L p.e_omega n1)).IsFin from innf) ldω
    have h2 : (p.vort M L).val = -(lower_difference M (p.inner M L) p.C.lam).val := val_neg _
    change (lower_difference M (p.inner M L) p.C.lam).val ≤ _ at h1
    rw [h2]
    linarith
  -- the constants
  obtain ⟨-, -, -, -, kape⟩ := no_loss.kappa.1.spec
  obtain ⟨halff, -, -, -, halfe⟩ := no_loss.kappa.2.1.spec
  obtain ⟨-, -, -, -, hge⟩ := no_loss.kappa.2.2.1.spec
  obtain ⟨-, -, -, -, tve⟩ := no_loss.kappa.2.2.2.1.spec lf
  obtain ⟨-, -, -, -, c1e⟩ := no_loss.kappa.2.2.2.2.spec
  have half : (lit M (1 / 2)).val = 1 / 2 := by
    have h : IsFloat64 (1 / 2 : ℝ) := NSOrbit.LapRnd219Aux1.isFloat64_half
    exact (roundRNVal_val M halff).trans (rn_of_isFloat64 M h)
  have κU : 0 ≤ p.C.kappa.val * (UP M).val := mul_nonneg κ0 U0.le
  have kap1 : (1 - u) * (p.C.kappa.val * (UP M).val) ≤ (p.kap M).val := (near_bounds κU kape).1
  have kap0 : 0 ≤ (p.kap M).val := le_trans (mul_nonneg one_sub_u_nonneg κU) kap1
  have hk0 : 0 ≤ (lit M (1 / 2)).val * (p.kap M).val := by rw [half]; positivity
  have half1 : (1 - u) * (1 / 2 * (p.kap M).val) ≤ (p.half M).val := by
    have h := (near_bounds hk0 halfe).1
    rwa [half] at h
  have half0 : 0 ≤ (p.half M).val := le_trans (mul_nonneg one_sub_u_nonneg (by positivity)) half1
  have hg0' := mul_nonneg half0 g10
  have hg1 : (1 - u) * ((p.half M).val * p.C.gPrime.val) ≤ (p.hg M).val := (near_bounds hg0' hge).1
  have hg0 : 0 ≤ (p.hg M).val := le_trans (mul_nonneg one_sub_u_nonneg hg0') hg1
  have o0 := one_sub_u_nonneg
  have hgL : (1 - u) ^ 3 * (UP M).val * (1 / 2 * p.C.kappa.val * p.C.gPrime.val) ≤ (p.hg M).val := by
    refine le_trans ?_ hg1
    have a := mul_le_mul_of_nonneg_left kap1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have b := mul_le_mul_of_nonneg_left a o0
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (b.trans half1) g10) o0
    refine le_trans (le_of_eq ?_) c
    ring
  have big : 1 ≤ (1 - u) ^ 4 * (UP M).val := by rw [Uv]; unfold u; norm_num
  have C1 : 1 / 2 * p.C.kappa.val * p.C.gPrime.val * p.ell.val ≤ (p.c1 M).val := by
    have h0 := mul_nonneg hg0 l0.le
    have h1 : (1 - u) * ((p.hg M).val * p.ell.val) ≤ (p.c1 M).val := (near_bounds h0 c1e).1
    refine le_trans ?_ h1
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgL l0.le) o0
    refine le_trans ?_ a
    have b := mul_le_mul_of_nonneg_right big
      (show 0 ≤ 1 / 2 * p.C.kappa.val * p.C.gPrime.val * p.ell.val by positivity)
    rw [one_mul] at b
    refine b.trans (le_of_eq ?_)
    ring
  have Tv : 1 / 2 * p.C.kappa.val * p.C.gPrime.val / p.ell.val ≤ (M.div_rn (p.hg M) p.ell).val := by
    have h0 := div_nonneg hg0 l0.le
    have h1 := (near_bounds h0 tve).1
    refine le_trans ?_ h1
    have a := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgL l0.le) o0
    refine le_trans ?_ a
    have b := mul_le_mul_of_nonneg_right big
      (show 0 ≤ 1 / 2 * p.C.kappa.val * p.C.gPrime.val / p.ell.val by positivity)
    rw [one_mul] at b
    refine b.trans (le_of_eq ?_)
    ring
  have Vv : max 0 (1 / 2 * p.C.kappa.val * p.C.gPrime.val / p.ell.val - (p.a_v.val - p.add.2.2.val)) ≤
      (pyMax float64Zero (p.vel M)).val := by
    rw [vev]
    refine max_le_max le_rfl ?_
    have h2 : (p.vel M).val = -(lower_difference M (p.a_v' M) (M.div_rn (p.hg M) p.ell)).val := val_neg _
    rw [h2]
    linarith
  -- the second term
  have C2 : 2 * max 0 (p.C.lam.val - (p.a_omega.val - p.add.1.val) - p.e_omega.val * ((p.n : ℝ) - 1) ^ 2 / r ^ 2) ≤
      (p.c2 M L).val := by
    have two : (lit M 2).val = 2 := by
      obtain ⟨-, v⟩ := lit_small M (x := 2) zero_le_two le_rfl
      exact v.trans (rn_of_isFloat64 M NSOrbit.LapRnd219Aux1.isFloat64_two)
    have h1 : (p.c2 M L).val = M.rn (2 * (pyMax float64Zero (p.vort M L)).val) := by
      have h := mul_rn_val M c2f
      rwa [two] at h
    have h2 : M.rn (2 * (pyMax float64Zero (p.vort M L)).val) = 2 * (pyMax float64Zero (p.vort M L)).val := by
      refine rn_of_unbounded M ?_
      obtain ⟨mt, et, hm, he2, e⟩ := isFloat64Unbounded_val top2
      exact ⟨mt, et + 1, hm, by omega, by rw [e, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring⟩
    rw [h1, h2, vov]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl Vω) zero_le_two
  -- the third term
  have C3 : p.C.kappa.val * p.C.g0.val * r / ((p.n : ℝ) - 1) ≤ (p.c3 M).val := by
    obtain ⟨-, -, -, -, ae⟩ := no_loss.swirl.1.spec
    obtain ⟨-, -, -, -, be⟩ := no_loss.swirl.2.1.spec
    obtain ⟨-, -, -, -, ce⟩ := no_loss.swirl.2.2.spec n3f
    obtain ⟨-, nhi, -⟩ := nat_bounds M n3f
    obtain ⟨nlo, -, -⟩ := nat_bounds M n3f
    have a0 := mul_nonneg kap0 g00
    have a1 := (near_bounds a0 ae).1
    have an := le_trans (mul_nonneg o0 a0) a1
    have b0 : 0 ≤ (M.mul_rn (p.kap M) p.C.g0).val * p.box.r2.val := mul_nonneg an r0.le
    have b1 := (near_bounds b0 be).1
    have bn := le_trans (mul_nonneg o0 b0) b1
    have nh : 0 < (lit M ((p.n - 1 : ℕ) : ℝ)).val :=
      lt_of_lt_of_le (mul_pos one_sub_u_pos (n3r ▸ k1 : (0 : ℝ) < ((p.n - 1 : ℕ) : ℝ))) nlo
    have q0 := div_nonneg bn nh.le
    have c1' : (1 - u) * ((M.mul_rn (M.mul_rn (p.kap M) p.C.g0) p.box.r2).val /
        (lit M ((p.n - 1 : ℕ) : ℝ)).val) ≤ (p.c3 M).val := (near_bounds q0 ce).1
    have c0 := le_trans (mul_nonneg o0 q0) c1'
    set a := (M.mul_rn (p.kap M) p.C.g0).val with ha
    set b := (M.mul_rn (M.mul_rn (p.kap M) p.C.g0) p.box.r2).val with hb
    set N := (lit M ((p.n - 1 : ℕ) : ℝ)).val with hN
    set c := (p.c3 M).val with hc
    have X : (1 - u) * b ≤ c * N := by
      have h := mul_le_mul_of_nonneg_right c1' nh.le
      refine le_trans (le_of_eq ?_) h
      rw [mul_assoc, div_mul_cancel₀ _ nh.ne']
    have Y : (1 - u) ^ 4 * (UP M).val * (p.C.kappa.val * p.C.g0.val * r) ≤ c * N := by
      refine le_trans ?_ X
      have s1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kap1 g00) o0
      have s2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (s1.trans a1) r0.le) o0
      have s3 := mul_le_mul_of_nonneg_left (s2.trans b1) o0
      refine le_trans (le_of_eq ?_) s3
      ring
    have Z : c * N ≤ c * ((1 + u) * ((p.n : ℝ) - 1)) := by
      rw [← n3r]; exact mul_le_mul_of_nonneg_left nhi c0
    have big' : 1 + u ≤ (1 - u) ^ 4 * (UP M).val := by rw [Uv]; unfold u; norm_num
    have t0 : 0 ≤ p.C.kappa.val * p.C.g0.val * r := mul_nonneg (mul_nonneg κ0 g00) r0.le
    have W : (1 + u) * (p.C.kappa.val * p.C.g0.val * r) ≤ (1 + u) * (c * ((p.n : ℝ) - 1)) := by
      refine (mul_le_mul_of_nonneg_right big' t0).trans (Y.trans (Z.trans (le_of_eq ?_)))
      ring
    rw [div_le_iff₀ k1]
    exact le_of_mul_le_mul_left W one_add_u_pos
  -- the fourth term
  have C4 : max 0 (1 / 2 * p.C.kappa.val * p.C.gPrime.val / p.ell.val - (p.a_v.val - p.add.2.2.val)) * r ^ 2 /
      ((p.n : ℝ) - 1) ^ 2 ≤ (p.c4 M L).val := by
    obtain ⟨-, -, -, -, ae⟩ := no_loss.vel.1.spec
    obtain ⟨-, -, -, -, be⟩ := no_loss.vel.2.1.spec n1f
    obtain ⟨-, -, -, -, ce⟩ := no_loss.vel.2.2.spec
    obtain ⟨nlo, nhi, -⟩ := nat_bounds M n1f
    set X := max 0 (1 / 2 * p.C.kappa.val * p.C.gPrime.val / p.ell.val - (p.a_v.val - p.add.2.2.val)) with hX
    have X0 : 0 ≤ X := le_max_left _ _
    set V := (pyMax float64Zero (p.vel M)).val with hV
    have V0 : 0 ≤ V := X0.trans Vv
    have slo : (1 - 1000 * u) * r ^ 2 ≤ (p.r2sq M L).val := by
      have := (abs_le.1 square.2).1
      linarith
    have s0 : 0 ≤ (p.r2sq M L).val := le_trans (mul_nonneg (by unfold u; norm_num) r2.le) slo
    have a0 := mul_nonneg V0 s0
    have a1 := (near_bounds a0 ae).1
    have an := le_trans (mul_nonneg o0 a0) a1
    have k2 : (0 : ℝ) < ((p.n : ℝ) - 1) ^ 2 := pow_pos k1 2
    have nh : 0 < (lit M ((n1 : ℕ) : ℝ)).val := lt_of_lt_of_le (mul_pos one_sub_u_pos (n1r ▸ k2 : (0 : ℝ) < ((n1 : ℕ) : ℝ))) nlo
    have q0 := div_nonneg an nh.le
    have d1 := (near_bounds q0 be).1
    have dn := le_trans (mul_nonneg o0 q0) d1
    have e0' := mul_nonneg dn U0.le
    have c1' := (near_bounds e0' ce).1
    have c0 := le_trans (mul_nonneg o0 e0') c1'
    set a := (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L)).val with ha
    set d := (M.div_rn (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L)) (lit M ((n1 : ℕ) : ℝ))).val with hd
    set N := (lit M ((n1 : ℕ) : ℝ)).val with hN
    have c0' : 0 ≤ (p.c4 M L).val := c0
    have D : (1 - u) * a ≤ d * N := by
      have h := mul_le_mul_of_nonneg_right d1 nh.le
      refine le_trans (le_of_eq ?_) h
      rw [mul_assoc, div_mul_cancel₀ _ nh.ne']
    have Y : (1 - u) ^ 3 * (UP M).val * (1 - 1000 * u) * (X * r ^ 2) ≤ (p.c4 M L).val * N := by
      have s1 : X * ((1 - 1000 * u) * r ^ 2) ≤ V * (p.r2sq M L).val :=
        mul_le_mul Vv slo (mul_nonneg (by unfold u; norm_num) r2.le) V0
      have s2 := (mul_le_mul_of_nonneg_left s1 o0).trans a1
      have s3 := (mul_le_mul_of_nonneg_left s2 o0).trans D
      have s4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s3 U0.le) o0
      have s5 := mul_le_mul_of_nonneg_right c1' nh.le
      refine le_trans (le_of_eq ?_) (s4.trans (le_trans (le_of_eq ?_) s5))
      · ring
      · ring
    have Z : (p.c4 M L).val * N ≤ (p.c4 M L).val * ((1 + u) * ((p.n : ℝ) - 1) ^ 2) := by
      rw [← n1r]; exact mul_le_mul_of_nonneg_left nhi c0'
    have big' : 1 + u ≤ (1 - u) ^ 3 * (UP M).val * (1 - 1000 * u) := by rw [Uv]; unfold u; norm_num
    have t0 : 0 ≤ X * r ^ 2 := mul_nonneg X0 r2.le
    have W : (1 + u) * (X * r ^ 2) ≤ (1 + u) * ((p.c4 M L).val * ((p.n : ℝ) - 1) ^ 2) := by
      refine (mul_le_mul_of_nonneg_right big' t0).trans (Y.trans (Z.trans (le_of_eq ?_)))
      ring
    rw [div_le_iff₀ k2]
    exact le_of_mul_le_mul_left W one_add_u_pos
  -- the terms and the sum
  have n1' : 0 ≤ (p.c1 M).val := le_trans (by positivity) C1
  have n2' : 0 ≤ (p.c2 M L).val := le_trans (mul_nonneg zero_le_two (le_max_left _ _)) C2
  have n3' : 0 ≤ (p.c3 M).val := le_trans (div_nonneg (mul_nonneg (mul_nonneg κ0 g00) r0.le) k1.le) C3
  have n4' : 0 ≤ (p.c4 M L).val :=
    le_trans (div_nonneg (mul_nonneg (le_max_left _ _) r2.le) (sq_nonneg _)) C4
  have main := band_sum M L p gf cf Λf n1' n2' n3' n4'
  -- assembly
  have W : (p.lam_s M L).val ≤ cellBandLambdaS p.n r p.e.val p.e_omega.val (p.a_omega.val - p.add.1.val)
      (p.a_s.val - p.add.2.1.val) (p.a_v.val - p.add.2.2.val) p.C.kappa.val p.C.lam.val p.C.g0.val p.C.gPrime.val
      p.ell.val := by
    unfold cellBandLambdaS
    linarith
  -- size
  have size := band_size M L p no_loss gf cf Λf Λ0
  have sharp : 1 / 10 ^ 100 ≤ (p.size_p M L).val → (p.size_p M L).val ≤ 10 ^ 100 →
      1 / 10 ^ 116 < (p.lam_s M L).val ∧ (p.lam_s M L).val < 10 ^ 112 := by
    intro lo hi
    constructor
    · refine lt_of_le_of_lt ?_ size.1
      have h1 := mul_le_mul_of_nonneg_left lo hu
      refine le_trans ?_ h1
      have e : (1 : ℝ) / 10 ^ 116 = 1 / 10 ^ 16 * (1 / 10 ^ 100) := by rw [one_div_mul_one_div, ← pow_add]
      rw [e]
      exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
    · refine lt_of_le_of_lt size.2 ?_
      have h1 := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ 101 / 100 * 10 ^ 11 by positivity)
      refine lt_of_le_of_lt h1 ?_
      have e : (10 : ℝ) ^ 112 = 10 ^ 12 * 10 ^ 100 := by rw [← pow_add]
      rw [e]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  refine ⟨p.lam_s M L, pe, Λf, Λ0, ⟨aωf0, asf0, avf0, d0f, d1f, d2f⟩, ?_, size.1, size.2, sharp⟩
  intro e eω aω aS aV κ lam g0 g1 he heω haω haS haV κ0' hκ hlam g00' hg0 g10' hg1
  exact W.trans (band_mono mode r0 l0 he heω haω haS haV κ0' hκ hlam g00' hg0 g10' hg1)

/-! ### The assumptions can hold together

For each of `tail_budgets` and `band_weights` one call, for every arithmetic `M`: all assumptions of the contract hold
and the call returns a result. The library is the example from the supporting files; its square is exact before rounding. -/

/-- `v` is a finite number between `lo` and `hi`. -/
private def Btw (v : Float64Val) (lo hi : ℝ) : Prop := v.IsFin ∧ lo ≤ v.val ∧ v.val ≤ hi

/-- A multiple of `1/8` of moderate size is a 64-bit number. -/
private lemma fq {x : ℝ} (k : ℕ) (h : x = (k : ℝ) / 8) (hk : k ≤ 8000) : IsFloat64 x := by
  have d := isFloat64_dyadic (m := (k : ℤ)) (e := -3) (by rw [Nat.abs_cast]; omega) (by norm_num) (by norm_num)
  have e : x = ((k : ℤ) : ℝ) * (2 : ℝ) ^ (-3 : ℤ) := by rw [h, zpow_neg, Int.cast_natCast]; norm_num [div_eq_mul_inv]
  rw [e]; exact d

private lemma b_rn (M : ArithModel) {x lo hi : ℝ} (hlo : IsFloat64 lo) (hhi : IsFloat64 hi) (h1 : lo ≤ x)
    (h2 : x ≤ hi) : Btw (roundRNVal M.rn M.rn_mem x) lo hi := by
  have a := le_rn_of_le M hlo.1 h1
  have b := rn_le_of_le M hhi.1 h2
  have f : (roundRNVal M.rn M.rn_mem x).IsFin :=
    (roundRNVal_isFin_iff M).2 (abs_le.2 ⟨(abs_le.1 hlo.2).1.trans a, b.trans (abs_le.1 hhi.2).2⟩)
  have v := roundRNVal_val M f
  exact ⟨f, v.symm ▸ a, v.symm ▸ b⟩

private lemma b_weaken {v : Float64Val} {lo hi lo' hi' : ℝ} (h : Btw v lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    Btw v lo' hi' := ⟨h.1, h1.trans h.2.1, h.2.2.trans h2⟩

private lemma b_add (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh)
    (hlo : IsFloat64 lo) (hhi : IsFloat64 hi) (h1 : lo ≤ al + bl) (h2 : ah + bh ≤ hi) : Btw (M.add_rn a b) lo hi := by
  rw [add_rn_finite M ha.1 hb.1]
  exact b_rn M hlo hhi (by linarith [ha.2.1, hb.2.1]) (by linarith [ha.2.2, hb.2.2])

private lemma b_sub (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh)
    (hlo : IsFloat64 lo) (hhi : IsFloat64 hi) (h1 : lo ≤ al - bh) (h2 : ah - bl ≤ hi) : Btw (M.sub_rn a b) lo hi := by
  rw [sub_rn_finite M ha.1 hb.1]
  exact b_rn M hlo hhi (by linarith [ha.2.1, hb.2.2]) (by linarith [ha.2.2, hb.2.1])

private lemma b_mul (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh)
    (hlo : IsFloat64 lo) (hhi : IsFloat64 hi) (a0 : 0 ≤ al) (b0 : 0 ≤ bl) (h1 : lo ≤ al * bl) (h2 : ah * bh ≤ hi) :
    Btw (M.mul_rn a b) lo hi := by
  rw [mul_rn_finite M ha.1 hb.1]
  refine b_rn M hlo hhi (h1.trans ?_) (le_trans ?_ h2)
  · exact mul_le_mul ha.2.1 hb.2.1 b0 (a0.trans ha.2.1)
  · exact mul_le_mul ha.2.2 hb.2.2 (b0.trans hb.2.1) ((a0.trans ha.2.1).trans ha.2.2)

private lemma b_div (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh)
    (hlo : IsFloat64 lo) (hhi : IsFloat64 hi) (a0 : 0 ≤ al) (b0 : 0 < bl) (h1 : lo ≤ al / bh) (h2 : ah / bl ≤ hi) :
    Btw (M.div_rn a b) lo hi := by
  have bp : 0 < b.val := b0.trans_le hb.2.1
  rw [div_rn_finite M ha.1 hb.1 bp.ne']
  refine b_rn M hlo hhi (h1.trans ?_) (le_trans ?_ h2)
  · exact div_le_div₀ (a0.trans ha.2.1) ha.2.1 bp hb.2.2
  · exact div_le_div₀ ((a0.trans ha.2.1).trans ha.2.2) ha.2.2 b0 hb.2.1

/-- A product with the factor 0. -/
private lemma b_mul0 (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : Btw b 0 0) : Btw (M.mul_rn a b) 0 0 := by
  rw [mul_rn_finite M ha hb.1, le_antisymm hb.2.2 hb.2.1, mul_zero]
  exact b_rn M isFloat64_zero isFloat64_zero le_rfl le_rfl

private lemma b_0mul (M : ArithModel) {a b : Float64Val} (ha : Btw a 0 0) (hb : b.IsFin) : Btw (M.mul_rn a b) 0 0 := by
  rw [mul_rn_finite M ha.1 hb, le_antisymm ha.2.2 ha.2.1, zero_mul]
  exact b_rn M isFloat64_zero isFloat64_zero le_rfl le_rfl

private lemma b_max {a b : Float64Val} {al ah bl bh : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh) :
    Btw (pyMax a b) (max al bl) (max ah bh) := by
  obtain ⟨f, v⟩ := pyMax_fin ha.1 hb.1
  exact ⟨f, v.symm ▸ max_le_max ha.2.1 hb.2.1, v.symm ▸ max_le_max ha.2.2 hb.2.2⟩

private lemma b_min {a b : Float64Val} {al ah bl bh : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh) :
    Btw (pyMin a b) (min al bl) (min ah bh) := by
  obtain ⟨f, v⟩ := pyMin_fin ha.1 hb.1
  exact ⟨f, v.symm ▸ min_le_min ha.2.1 hb.2.1, v.symm ▸ min_le_min ha.2.2 hb.2.2⟩

private lemma b_neg {a : Float64Val} {lo hi : ℝ} (ha : Btw a lo hi) : Btw a.neg (-hi) (-lo) :=
  ⟨isFin_neg_iff.2 ha.1, by rw [val_neg]; exact neg_le_neg ha.2.2, by rw [val_neg]; exact neg_le_neg ha.2.1⟩

private lemma b_abs {a : Float64Val} {lo hi : ℝ} (ha : Btw a lo hi) (h : 0 ≤ lo) : Btw a.abs lo hi := by
  have e : a.abs.val = a.val := by rw [val_abs, abs_of_nonneg (h.trans ha.2.1)]
  exact ⟨isFin_abs_iff.2 ha.1, e.symm ▸ ha.2.1, e.symm ▸ ha.2.2⟩

private lemma b_ne_nan {a : Float64Val} (h : a.IsFin) : a ≠ .nan := by
  intro e; rw [e] at h; exact h

private lemma b_flt {a : Float64Val} (h : a.IsFin) (p : 0 < a.val) : flt float64Zero a := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin h
  exact p

private lemma b_fle {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val ≤ b.val) : fle a b := by
  rcases lt_or_eq_of_le h with h' | h'
  · left
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
    exact h'
  · exact Or.inr ⟨eq_of_isFin_val ha hb h', b_ne_nan ha⟩

private lemma tiny305 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 305 := by
  have h : (10 : ℝ) ^ 305 ≤ 2 ^ 1022 := by
    calc (10 : ℝ) ^ 305 ≤ 10 ^ 306 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (10 ^ 3) ^ 102 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 102 := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ = 2 ^ 1020 := by rw [← pow_mul]
      _ ≤ 2 ^ 1022 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by rw [zpow_neg, one_div]; norm_cast]
  exact one_div_le_one_div_of_le (by positivity) h

private lemma small305 {n : ℕ} (h : n ≤ 305) : (1 : ℝ) / 10 ^ 305 ≤ 1 / 10 ^ n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private lemma k_mul {M : ArithModel} {a b : Float64Val} (f : (M.mul_rn a b).IsFin)
    (h : a.val * b.val = 0 ∨ 1 / 10 ^ 305 ≤ a.val * b.val) : KMul M a b :=
  ⟨f, h.imp_right fun h => tiny305.trans (h.trans (le_abs_self _))⟩

private lemma k_div {M : ArithModel} {a b : Float64Val} (f : (M.div_rn a b).IsFin)
    (h : a.val / b.val = 0 ∨ 1 / 10 ^ 305 ≤ a.val / b.val) : KDiv M a b :=
  ⟨f, h.imp_right fun h => tiny305.trans (h.trans (le_abs_self _))⟩

/-- A product of two numbers that are not small. -/
private lemma k_mul' {M : ArithModel} {a b : Float64Val} {al ah bl bh : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh)
    (f : (M.mul_rn a b).IsFin) (a0 : 0 ≤ al) (b0 : 0 ≤ bl) (h : 1 / 10 ^ 305 ≤ al * bl) : KMul M a b :=
  k_mul f (Or.inr (h.trans (mul_le_mul ha.2.1 hb.2.1 b0 (a0.trans ha.2.1))))

private lemma k_div' {M : ArithModel} {a b : Float64Val} {al ah bl bh : ℝ} (ha : Btw a al ah) (hb : Btw b bl bh)
    (f : (M.div_rn a b).IsFin) (a0 : 0 ≤ al) (b0 : 0 < bl) (h : 1 / 10 ^ 305 ≤ al / bh) : KDiv M a b :=
  k_div f (Or.inr (h.trans (div_le_div₀ (a0.trans ha.2.1) ha.2.1 (b0.trans_le hb.2.1) hb.2.2)))

private lemma b_square_one (M : ArithModel) : Btw (sqr M (OutsideFactsV5.witnessLibsV5 M) float64One) 1 1 := by
  change Btw (roundRNVal M.rn M.rn_mem ((1 : ℝ) ^ (2 : ℤ))) 1 1
  exact b_rn M isFloat64_one isFloat64_one (by norm_num) (by norm_num)

/-- `raise_` of a number between 0 and 1000. -/
private lemma b_raise (M : ArithModel) {v : Float64Val} {lo hi : ℝ} (hv : Btw v lo hi) (Flo : IsFloat64 lo)
    (lo0 : 0 ≤ lo) (n : ℕ) (hn : n ≤ 997) (hhi : hi ≤ n) : Btw (raise_ M v) lo (n + 2) := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨cf, -, chi, c0⟩ := lit_pos M (x := 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have F1 : IsFloat64 ((n : ℝ) + 1) := fq (8 * (n + 1)) (by push_cast; ring) (by omega)
  have F2 : IsFloat64 ((n : ℝ) + 2) := fq (8 * (n + 2)) (by push_cast; ring) (by omega)
  have c : Btw (lit M (1 / 10 ^ 12)) 0 (lit M (1 / 10 ^ 12)).val := ⟨cf, c0.le, le_rfl⟩
  have d : Btw (lit M (1 / 10 ^ 300)) 0 1 := by
    exact b_rn M isFloat64_zero isFloat64_one (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have nr : (n : ℝ) ≤ 997 := by exact_mod_cast hn
  have p : Btw (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs) 0 1 := by
    refine b_mul M c (b_abs hv lo0) isFloat64_zero isFloat64_one le_rfl lo0 (by simp) ?_
    have h1 : (lit M (1 / 10 ^ 12)).val ≤ 1 / 1000 := by
      refine chi.trans ?_
      unfold u; norm_num
    have h2 : hi ≤ 1000 := by linarith
    have h3 : 0 ≤ hi := lo0.trans (hv.2.1.trans hv.2.2)
    exact (mul_le_mul h1 h2 h3 (by norm_num)).trans (by norm_num)
  have s : Btw (M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs)) lo (n + 1) :=
    b_add M hv p Flo F1 (by linarith) (by linarith)
  exact b_add M s d Flo F2 (by linarith) (by linarith)

/-- `raise_` of 0 is the constant `1e-300`. -/
private lemma b_raise_zero (M : ArithModel) {v : Float64Val} (hv : Btw v 0 0) :
    Btw (raise_ M v) (lit M (1 / 10 ^ 300)).val (lit M (1 / 10 ^ 300)).val := by
  obtain ⟨cf, -, -, -⟩ := lit_pos M (x := 1 / 10 ^ 12)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  obtain ⟨df, -, -, -⟩ := lit_pos M (x := 1 / 10 ^ 300) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have F : IsFloat64 (lit M (1 / 10 ^ 300)).val := by
    obtain ⟨y, hy, e⟩ := exists_finite_of_isFin df
    rw [e]; exact hy
  have av : Btw v.abs 0 0 := b_abs hv le_rfl
  have p := b_mul0 M cf av
  have s : Btw (M.add_rn v (M.mul_rn (lit M (1 / 10 ^ 12)) v.abs)) 0 0 :=
    b_add M hv p isFloat64_zero isFloat64_zero (by simp) (by simp)
  exact b_add M s (show Btw (lit M (1 / 10 ^ 300)) (lit M (1 / 10 ^ 300)).val (lit M (1 / 10 ^ 300)).val from
    ⟨df, le_rfl, le_rfl⟩) F F (by simp) (by simp)

/-- All assumptions of `tail_budgets.contract` hold together and the call returns a table. The call: the cell
`[1, 2] × [0, 1]`, `k = 0`, `Q = 2`, `e = e_omega = ell = 1`, weights and field constants 0, shares
`1/4, 1/4, 1/8, 1/8, 0, 0`. -/
theorem tail_budgets.exists_example (M : ArithModel) :
    ∃ (L : ArithLibsV5) (cs : Bool) (p : TailInput) (t : TailTable),
      (p.box.r1.IsFin ∧ p.box.r2.IsFin) ∧
      (0 ≤ p.box.r1.val ∧ p.box.r1.val < p.box.r2.val ∧ p.box.z1.val < p.box.z2.val) ∧
      2 ≤ p.Q ∧ (0 ≤ p.e.val ∧ 0 ≤ p.e_omega.val) ∧
      (∃ v, p.ell = some v ∧ v.IsFin ∧ 0 < v.val) ∧
      (∀ i, 0 ≤ (p.shares i).val) ∧ p.extra = (float64Zero, float64Zero) ∧
      (∀ d ∈ [p.dr M, p.dz M], (sqr M L d).IsFin ∧ |(sqr M L d).val - d.val ^ 2| ≤ 1000 * u * d.val ^ 2) ∧
      p.NoLoss M L ∧ some t ∈ tail_budgets M L cs p := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have F0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have F1 : IsFloat64 (1 : ℝ) := isFloat64_one
  have F2 : IsFloat64 (2 : ℝ) := isFloat64_two
  have Fh : IsFloat64 (1 / 2 : ℝ) := fq 4 (by norm_num) (by norm_num)
  have Fn : ∀ n : ℕ, n ≤ 1000 → IsFloat64 (n : ℝ) := fun n hn => fq (8 * n) (by push_cast; ring) (by omega)
  have F3 : IsFloat64 (3 : ℝ) := by exact_mod_cast Fn 3 (by norm_num)
  have F5 : IsFloat64 (5 : ℝ) := by exact_mod_cast Fn 5 (by norm_num)
  have F6 : IsFloat64 (6 : ℝ) := by exact_mod_cast Fn 6 (by norm_num)
  have F12 : IsFloat64 (12 : ℝ) := by exact_mod_cast Fn 12 (by norm_num)
  have F13 : IsFloat64 (13 : ℝ) := by exact_mod_cast Fn 13 (by norm_num)
  have F15 : IsFloat64 (15 : ℝ) := by exact_mod_cast Fn 15 (by norm_num)
  have F21 : IsFloat64 (21 : ℝ) := by exact_mod_cast Fn 21 (by norm_num)
  have F23 : IsFloat64 (23 : ℝ) := by exact_mod_cast Fn 23 (by norm_num)
  have F24 : IsFloat64 (24 : ℝ) := by exact_mod_cast Fn 24 (by norm_num)
  have F27 : IsFloat64 (27 : ℝ) := by exact_mod_cast Fn 27 (by norm_num)
  have F40 : IsFloat64 (40 : ℝ) := by exact_mod_cast Fn 40 (by norm_num)
  have F41 : IsFloat64 (41 : ℝ) := by exact_mod_cast Fn 41 (by norm_num)
  have F43 : IsFloat64 (43 : ℝ) := by exact_mod_cast Fn 43 (by norm_num)
  have F44 : IsFloat64 (44 : ℝ) := by exact_mod_cast Fn 44 (by norm_num)
  have F46 : IsFloat64 (46 : ℝ) := by exact_mod_cast Fn 46 (by norm_num)
  have F47 : IsFloat64 (47 : ℝ) := by exact_mod_cast Fn 47 (by norm_num)
  have F48 : IsFloat64 (48 : ℝ) := by exact_mod_cast Fn 48 (by norm_num)
  have F92 : IsFloat64 (92 : ℝ) := by exact_mod_cast Fn 92 (by norm_num)
  have F144 : IsFloat64 (144 : ℝ) := by exact_mod_cast Fn 144 (by norm_num)
  have F147 : IsFloat64 (147 : ℝ) := by exact_mod_cast Fn 147 (by norm_num)
  have F291 : IsFloat64 (291 : ℝ) := by exact_mod_cast Fn 291 (by norm_num)
  have z : Btw float64Zero 0 0 := ⟨trivial, le_rfl, le_rfl⟩
  have o : Btw float64One 1 1 := ⟨isFin_float64One, le_rfl, le_rfl⟩
  have tw : Btw float64Two 2 2 := ⟨isFin_float64Two, le_rfl, le_rfl⟩
  -- the call
  let S : Fin 6 → ℕ := ![2, 2, 1, 1, 0, 0]
  have S2 : ∀ i, S i ≤ 2 := by decide
  let sh : Fin 6 → Float64Val := fun i =>
    .finite ((S i : ℝ) / 8) (fq (S i) rfl ((S2 i).trans (by norm_num)))
  let p : TailInput :=
    { box := ⟨float64One, float64Two, float64Zero, float64One⟩, k := 0, Q := 2, e := float64One,
      e_omega := float64One, a_omega := float64Zero, a_s := float64Zero, a_v := float64Zero,
      C := ⟨float64Zero, float64Zero, float64Zero, float64Zero⟩, lambda_prime := float64Zero,
      ell := some float64One, shares := sh, extra := (float64Zero, float64Zero) }
  let L := OutsideFactsV5.witnessLibsV5 M
  have shv : ∀ i, Btw (p.shares i) ((S i : ℝ) / 8) ((S i : ℝ) / 8) := fun i => ⟨trivial, le_rfl, le_rfl⟩
  -- the box
  have tr : truthy p.box.r1 := show (1 : ℝ) ≠ 0 from one_ne_zero
  have rad : radialFactors p.box = (float64One, float64Two) := by
    unfold radialFactors; rw [if_pos tr]
  have rn : Btw p.r_near 1 1 := by unfold TailInput.r_near; rw [rad]; exact o
  have rf : Btw p.r_far 2 2 := by unfold TailInput.r_far; rw [rad]; exact tw
  have dr : Btw (p.dr M) 1 1 := b_sub M tw o F1 F1 (by norm_num) (by norm_num)
  have dz : Btw (p.dz M) 1 1 := b_sub M o z F1 F1 (by norm_num) (by norm_num)
  have dre : p.dr M = float64One := eq_of_isFin_val dr.1 isFin_float64One (le_antisymm dr.2.2 dr.2.1)
  have dze : p.dz M = float64One := eq_of_isFin_val dz.1 isFin_float64One (le_antisymm dz.2.2 dz.2.1)
  have sr : Btw (sqr M L (p.dr M)) 1 1 := by rw [dre]; exact b_square_one M
  have sz : Btw (sqr M L (p.dz M)) 1 1 := by rw [dze]; exact b_square_one M
  -- the eigenvalues
  have nr : ∀ j N : ℕ, j * (j + 1 + 0) * 4 = N → IsFloat64 (N : ℝ) → Btw (p.num_r M j) N N := by
    intro j N h F
    unfold TailInput.num_r
    rw [if_pos tr, h]
    exact b_rn M F F le_rfl le_rfl
  have nz : ∀ j N : ℕ, j * (j + 1) * 4 = N → IsFloat64 (N : ℝ) → Btw (TailInput.num_z M j) N N := by
    intro j N h F
    unfold TailInput.num_z
    rw [h]
    exact b_rn M F F le_rfl le_rfl
  have n48 : IsFloat64 ((48 : ℕ) : ℝ) := Fn 48 (by norm_num)
  have n24 : IsFloat64 ((24 : ℕ) : ℝ) := Fn 24 (by norm_num)
  have er3 : Btw (p.eig_r M L 3) 48 48 := b_div M (nr 3 48 rfl n48) sr F48 F48 (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have ez3 : Btw (p.eig_z M L 3) 48 48 := b_div M (nz 3 48 rfl n48) sz F48 F48 (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have er2 : Btw (p.eig_r M L 2) 24 24 := b_div M (nr 2 24 rfl n24) sr F24 F24 (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have ez2 : Btw (p.eig_z M L 2) 24 24 := b_div M (nz 2 24 rfl n24) sz F24 F24 (by norm_num) one_pos
    (by norm_num) (by norm_num)
  have low3 : Btw (p.low_next M L) 48 48 := b_weaken (b_min er3 ez3) (by norm_num) (by norm_num)
  have low2 : Btw (p.low_own M L) 24 24 := b_weaken (b_min er2 ez2) (by norm_num) (by norm_num)
  have mu : Btw (p.mu M L) 48 48 := b_mul M rn low3 F48 F48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have nk : ∀ d ∈ ([2, 1] : List ℤ), Btw (p.num_k M d) 0 0 := by
    intro d hd
    have e : (max ((p.k.natAbs : ℤ) - d) 0) ^ 2 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl
    unfold TailInput.num_k
    rw [e]
    exact b_rn M F0 F0 (by simp) (by simp)
  have kt : ∀ d ∈ ([2, 1] : List ℤ), Btw (p.k_term M d) 0 0 := fun d hd =>
    b_div M (nk d hd) tw F0 F0 le_rfl two_pos (by simp) (by simp)
  have dw : Btw (DOWN M) (1 - 9009 * u) (1 - 9006 * u) := DOWN_bounds M
  have a2 : Btw (M.add_rn (p.mu M L) (p.k_term M 2)) 48 48 :=
    b_add M mu (kt 2 (by simp)) F48 F48 (by norm_num) (by norm_num)
  have a1 : Btw (M.add_rn (p.mu M L) (p.k_term M 1)) 48 48 :=
    b_add M mu (kt 1 (by simp)) F48 F48 (by norm_num) (by norm_num)
  have Lam : Btw (p.Lambda M L) 47 48 :=
    b_mul M a2 dw F47 F48 (by norm_num) (by linarith) (by linarith) (by linarith)
  have Lom : Btw (p.Lambda_omega M L) 47 48 :=
    b_mul M a1 dw F47 F48 (by norm_num) (by linarith) (by linarith) (by linarith)
  have Lv : Btw (p.Lambda_v M L) 23 24 :=
    b_mul M low2 dw F23 F24 (by norm_num) (by linarith) (by linarith) (by linarith)
  -- the field
  have lene : p.length M L = float64One := by
    unfold TailInput.length
    exact if_pos (show truthy float64One from one_ne_zero)
  have len : Btw (p.length M L) 1 1 := by rw [lene]; exact o
  have gt : Btw (p.g_total M) 0 0 := b_add M z z F0 F0 (by simp) (by simp)
  have lh : Btw (lit M (1 / 2)) (1 / 2) (1 / 2) := b_rn M Fh Fh le_rfl le_rfl
  have hk : Btw (p.half_kappa M) 0 0 := b_mul0 M lh.1 z
  have kg : Btw (p.kg M) 0 0 := b_0mul M hk gt.1
  have tv : Btw (p.t_v M L) 0 0 := b_div M kg len F0 F0 le_rfl one_pos (by simp) (by simp)
  have ts : Btw (p.t_s M L) 0 0 := b_0mul M kg len.1
  have cv : Btw (p.c_v M L) 0 0 := b_sub M tv z F0 F0 (by simp) (by simp)
  have com : Btw (p.c_om M) 0 0 := b_sub M z z F0 F0 (by simp) (by simp)
  have cs : Btw (p.c_s M L) 0 0 := b_sub M z ts F0 F0 (by simp) (by simp)
  have mx : ∀ {a b : Float64Val}, Btw a 0 0 → Btw b 0 0 → Btw (pyMax a b) 0 0 := fun ha hb =>
    b_weaken (b_max ha hb) (by simp) (by simp)
  have md : Btw (p.moduli M) 0 0 := by
    have za : Btw float64Zero.abs 0 0 := b_abs z le_rfl
    have s1 : Btw (M.add_rn float64Zero.abs float64Zero.abs) 0 0 := b_add M za za F0 F0 (by simp) (by simp)
    have s2 : Btw (M.add_rn (M.add_rn float64Zero.abs float64Zero.abs) float64Zero.abs) 0 0 :=
      b_add M s1 za F0 F0 (by simp) (by simp)
    exact b_add M s2 za F0 F0 (by simp) (by simp)
  have al : Btw (p.allowance M) 0 0 := b_0mul M (b_mul0 M rf.1 md)
    (b_rn M F0 F1 (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) :
      Btw (lit M (1 / 10 ^ 13)) 0 1).1
  -- the three `A`
  obtain ⟨df, dlo, dhi, d0⟩ := lit_pos M (x := 1 / 10 ^ 300) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have FD : IsFloat64 (lit M (1 / 10 ^ 300)).val := by
    obtain ⟨y, hy, e⟩ := exists_finite_of_isFin df
    rw [e]; exact hy
  set D0 := (lit M (1 / 10 ^ 300)).val with hD0
  have D1 : D0 ≤ 1 := by
    have h1 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 2 := by
      refine le_trans (one_div_le_one_div_of_le (by norm_num)
        (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (300 : ℕ) ≠ 0))) (by norm_num)
    refine dhi.trans ((mul_le_mul (show 1 + u ≤ 2 by linarith) h1 (by positivity) (by norm_num)).trans (by norm_num))
  have Av : Btw (p.A_v M L) D0 D0 :=
    b_add M (b_raise_zero M (mx (b_mul0 M rn.1 cv) (b_mul0 M rf.1 cv))) al FD FD (by simp [hD0]) (by simp [hD0])
  have Aom : Btw (p.A_omega M) D0 D0 :=
    b_add M (b_raise_zero M (mx (b_mul0 M rn.1 com) (b_mul0 M rf.1 com))) al FD FD (by simp [hD0]) (by simp [hD0])
  have As : Btw (p.A_s M L) D0 D0 :=
    b_add M (b_raise_zero M (mx (b_mul0 M (isFin_neg_iff.2 rn.1) cs) (b_mul0 M (isFin_neg_iff.2 rf.1) cs))) al FD FD
      (by simp [hD0]) (by simp [hD0])
  -- `alpha`
  have qom : Btw (p.q_om M L) 47 48 := b_mul M o Lom F47 F48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Ta : Btw (p.T_arg M L) (-48) (-46) :=
    b_sub M Aom qom (isFloat64_neg F48) (isFloat64_neg F46) (by linarith) (by linarith)
  have T : Btw (p.T M L) 0 0 := b_weaken (b_max z Ta) (by norm_num) (by norm_num)
  have l2 : Btw (lit M 2) 2 2 := b_rn M F2 F2 le_rfl le_rfl
  have T2 : Btw (p.two_T M L) 0 0 := b_mul0 M l2.1 T
  have s1 : Btw (M.add_rn (p.A_s M L) (p.two_T M L)) D0 D0 := b_add M As T2 FD FD (by simp) (by simp)
  have s2 : Btw (M.add_rn (M.add_rn (p.A_s M L) (p.two_T M L)) p.extra.1) D0 D0 :=
    b_add M s1 z FD FD (by simp) (by simp)
  have s3 : Btw (M.add_rn (p.A_v M L) p.extra.2) D0 D0 := b_add M Av z FD FD (by simp) (by simp)
  have als : Btw (p.alpha_s M L) D0 3 :=
    b_weaken (b_raise M s2 FD d0.le 1 (by norm_num) (by simpa using D1)) le_rfl (by norm_num)
  have alv : Btw (p.alpha_v M L) D0 3 :=
    b_weaken (b_raise M s3 FD d0.le 1 (by norm_num) (by simpa using D1)) le_rfl (by norm_num)
  -- the room
  have E : Btw (p.E M L) 47 48 := b_mul M o Lam F47 F48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pm : Btw (pyMax (p.alpha_v M L) float64Zero) D0 3 :=
    b_weaken (b_max alv z) (le_max_left _ _) (by norm_num)
  have qr : Btw (p.q_room M L) 0 1 := b_div M pm Lv F0 F1 d0.le (by norm_num)
    (div_nonneg d0.le (by norm_num)) (by norm_num)
  have w1 : Btw (M.sub_rn (p.E M L) (p.alpha_s M L)) 44 48 :=
    b_sub M E als F44 F48 (by norm_num) (by linarith [d0])
  have Dd : Btw (p.D M L) 43 48 := b_sub M w1 qr F43 F48 (by norm_num) (by norm_num)
  have l9 : Btw (lit M (1 / 10 ^ 9)) 0 (1 / 2) := b_rn M F0 Fh (by positivity) (by norm_num)
  have l1 : Btw (lit M 1) 1 1 := b_rn M F1 F1 le_rfl le_rfl
  have shr : Btw (TailInput.shrink M) (1 / 2) 1 := b_sub M l1 l9 Fh F1 (by norm_num) (by norm_num)
  have room : Btw (p.room M L) 21 48 :=
    b_mul M Dd shr F21 F48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the shares
  have s28 : ∀ i, S i = 2 → Btw (p.shares i) (1 / 4) (1 / 4) := fun i h =>
    b_weaken (shv i) (by rw [h]; norm_num) (by rw [h]; norm_num)
  have s18 : ∀ i, S i = 1 → Btw (p.shares i) (1 / 8) (1 / 8) := fun i h =>
    b_weaken (shv i) (by rw [h]; norm_num) (by rw [h]; norm_num)
  have s08 : ∀ i, S i = 0 → Btw (p.shares i) 0 0 := fun i h =>
    b_weaken (shv i) (by rw [h]; norm_num) (by rw [h]; norm_num)
  have sh0 : Btw (p.share M L 0) 5 12 :=
    b_mul M (s28 0 rfl) room F5 F12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sh1 : Btw (p.share M L 1) 5 12 :=
    b_mul M (s28 1 rfl) room F5 F12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sh2 : Btw (p.share M L 2) 2 6 :=
    b_mul M (s18 2 rfl) room F2 F6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sh3 : Btw (p.share M L 3) 2 6 :=
    b_mul M (s18 3 rfl) room F2 F6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have sh4 : Btw (p.share M L 4) 0 0 := b_0mul M (s08 4 rfl) room.1
  have sh5 : Btw (p.share M L 5) 0 0 := b_0mul M (s08 5 rfl) room.1
  have v2 : Btw (p.share_v M L 2) 46 144 :=
    b_mul M sh2 Lv F46 F144 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3 : Btw (p.share_v M L 3) 46 144 :=
    b_mul M sh3 Lv F46 F144 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v5 : Btw (p.share_v M L 5) 0 0 := b_0mul M sh5 Lv.1
  have pmn : Btw (pyMax (p.alpha_v M L).neg float64Zero) 0 0 :=
    b_weaken (b_max (b_neg alv) z) (le_max_right _ _) (max_le (by linarith [d0]) le_rfl)
  have nh : Btw (p.neg_half M L) 0 0 := b_div M pmn l2 F0 F0 le_rfl two_pos (by simp) (by simp)
  have pp : Btw (p.positive_part M L) 0 0 := b_0mul M nh (DOWN_bounds M).1
  have bv : Btw (p.beta_v M L) 46 144 := b_add M v2 pp F46 F144 (by norm_num) (by norm_num)
  have lv : Btw (p.lambda_v M L) 46 144 := b_add M v3 pp F46 F144 (by norm_num) (by norm_num)
  have t1 : Btw (M.add_rn (p.alpha_v M L) (p.beta_v M L)) 46 147 :=
    b_add M alv bv F46 F147 (by linarith [d0]) (by norm_num)
  have t2 : Btw (M.add_rn (M.add_rn (p.alpha_v M L) (p.beta_v M L)) (p.lambda_v M L)) 92 291 :=
    b_add M t1 lv F92 F291 (by norm_num) (by norm_num)
  have vs : Btw (p.v_sum M L) 92 291 := b_add M t2 v5 F92 F291 (by norm_num) (by norm_num)
  have pmv : Btw (pyMax (p.v_sum M L) float64Zero) 92 291 :=
    b_weaken (b_max vs z) (le_max_left _ _) (by norm_num)
  have avK : Btw (p.a_v_K M L) 92 293 :=
    b_weaken (b_raise M pmv F92 (by norm_num) 291 (by norm_num) (by norm_num)) le_rfl (by norm_num)
  have qav : Btw (p.q_av M L) 0 13 := b_div M avK Lv F0 F13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- the test of lines 115-117
  obtain ⟨cf, clo, chi, c0⟩ := lit_pos M (x := 1 / 10 ^ 11)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have c11 : Btw (lit M (1 / 10 ^ 11)) 0 (lit M (1 / 10 ^ 11)).val := ⟨cf, c0.le, le_rfl⟩
  have mg : Btw (p.margin M L) 0 1 := by
    refine b_mul M c11 room F0 F1 le_rfl (by norm_num) (by simp) ?_
    have h1 : (lit M (1 / 10 ^ 11)).val ≤ 1 / 48 := by
      refine chi.trans ?_
      unfold u; norm_num
    exact (mul_le_mul_of_nonneg_right h1 (by norm_num)).trans (by norm_num)
  have r1 : Btw (M.add_rn (p.alpha_s M L) (p.share M L 0)) 0 15 :=
    b_add M als sh0 F0 F15 (by linarith [d0]) (by norm_num)
  have r2 := b_add M (lo := 0) (hi := 27) r1 sh1 F0 F27 (by norm_num) (by norm_num)
  have r3 := b_add M (lo := 0) (hi := 27) r2 sh4 F0 F27 (by norm_num) (by norm_num)
  have r4 := b_add M (lo := 0) (hi := 40) r3 qav F0 F40 (by norm_num) (by norm_num)
  have rhs : Btw (p.rhs M L) 0 41 := b_add M r4 mg F0 F41 (by norm_num) (by norm_num)
  -- the sum of the shares, line 89
  have sum : Btw (p.share_sum M L false) (3 / 4) (3 / 4) := by
    have e : p.share_sum M L false = M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn
        (roundRNVal M.rn M.rn_mem ((0 : ℕ) : ℝ)) (p.shares 0)) (p.shares 1)) (p.shares 2)) (p.shares 3))
        (p.shares 4)) (p.shares 5) := by
      unfold TailInput.share_sum
      simp only [pySum, sumPlain, Bool.false_eq_true, if_false, List.ofFn_succ, List.ofFn_zero, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil]
      rfl
    have q : ∀ (k : ℕ), k ≤ 8 → IsFloat64 ((k : ℝ) / 8) := fun k hk => fq k rfl (hk.trans (by norm_num))
    have Q2 : IsFloat64 (1 / 4 : ℝ) := fq 2 (by norm_num) (by norm_num)
    have Q4 : IsFloat64 (1 / 2 : ℝ) := Fh
    have Q5 : IsFloat64 (5 / 8 : ℝ) := fq 5 (by norm_num) (by norm_num)
    have Q6 : IsFloat64 (3 / 4 : ℝ) := fq 6 (by norm_num) (by norm_num)
    have x0 : Btw (roundRNVal M.rn M.rn_mem ((0 : ℕ) : ℝ)) 0 0 := b_rn M F0 F0 (by simp) (by simp)
    have x1 := b_add M (lo := 1 / 4) (hi := 1 / 4) x0 (s28 0 rfl) Q2 Q2 (by norm_num) (by norm_num)
    have x2 := b_add M (lo := 1 / 2) (hi := 1 / 2) x1 (s28 1 rfl) Q4 Q4 (by norm_num) (by norm_num)
    have x3 := b_add M (lo := 5 / 8) (hi := 5 / 8) x2 (s18 2 rfl) Q5 Q5 (by norm_num) (by norm_num)
    have x4 := b_add M (lo := 3 / 4) (hi := 3 / 4) x3 (s18 3 rfl) Q6 Q6 (by norm_num) (by norm_num)
    have x5 := b_add M (lo := 3 / 4) (hi := 3 / 4) x4 (s08 4 rfl) Q6 Q6 (by norm_num) (by norm_num)
    have x6 := b_add M (lo := 3 / 4) (hi := 3 / 4) x5 (s08 5 rfl) Q6 Q6 (by norm_num) (by norm_num)
    rw [e]; exact x6
  have l15 : Btw (lit M (1 / 10 ^ 15)) 0 1 :=
    b_rn M F0 F1 (by positivity) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have lim : Btw (M.add_rn (lit M 1) (lit M (1 / 10 ^ 15))) 1 2 := b_add M l1 l15 F1 F2 (by norm_num) (by norm_num)
  refine ⟨L, false, p, p.table M L, ⟨isFin_float64One, isFin_float64Two⟩, ?_, le_rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1
    norm_num
  · change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1
    norm_num
  · exact ⟨float64One, rfl, isFin_float64One, show (0 : ℝ) < 1 from one_pos⟩
  · exact fun i => le_trans (by positivity) (shv i).2.1
  · intro d hd
    have e : d = float64One := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with h | h
      · rw [h, dre]
      · rw [h, dze]
    subst e
    have s := b_square_one M
    have v : (sqr M L float64One).val = 1 := le_antisymm s.2.2 s.2.1
    refine ⟨s.1, ?_⟩
    rw [v, val_float64One]
    have e0 : |(1 : ℝ) - 1 ^ 2| = 0 := by norm_num
    rw [e0]
    exact mul_nonneg (mul_nonneg (by norm_num) hu) (by positivity)
  · -- no product or quotient underflows or runs over
    have t300 : (1 : ℝ) / 10 ^ 305 ≤ D0 / 24 := by
      have h1 : 1 / 2 * (1 / 10 ^ 300) ≤ (1 - u) * (1 / 10 ^ 300 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (1 : ℝ) / 10 ^ 305 * 24 ≤ 1 / 2 * (1 / 10 ^ 300) := by
        have e : (1 : ℝ) / 10 ^ 305 = 1 / 10 ^ 5 * (1 / 10 ^ 300) := by rw [one_div_mul_one_div, ← pow_add]
        rw [e, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 24)]
      exact h2.trans (h1.trans dlo)
    have small : (1 : ℝ) / 10 ^ 305 ≤ 1 / 8 := (small305 (n := 1) (by norm_num)).trans (by norm_num)
    have big : ∀ x : ℝ, 1 / 8 ≤ x → 1 / 10 ^ 305 ≤ x := fun x h => small.trans h
    refine
      { eig := ?_, mu := ?_, k_term := ?_, Lambda := ?_, kappa := ?_, rc := ?_, allow := ?_, weights := ?_,
        room := ?_, positive := ?_, share := ?_, share_v := ?_, test := ?_ }
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨k_div' (nr 3 48 rfl n48) sr er3.1 (by norm_num) one_pos (big _ (by norm_num)),
          k_div' (nz 3 48 rfl n48) sz ez3.1 (by norm_num) one_pos (big _ (by norm_num))⟩
      · exact ⟨k_div' (nr 2 24 rfl n24) sr er2.1 (by norm_num) one_pos (big _ (by norm_num)),
          k_div' (nz 2 24 rfl n24) sz ez2.1 (by norm_num) one_pos (big _ (by norm_num))⟩
    · exact k_mul' rn low3 mu.1 (by norm_num) (by norm_num) (big _ (by norm_num))
    · intro d hd
      refine k_div (kt d hd).1 (Or.inl ?_)
      rw [le_antisymm (nk d hd).2.2 (nk d hd).2.1, zero_div]
    · exact ⟨k_mul' a2 dw Lam.1 (by norm_num) (by linarith) (big _ (by linarith)),
        k_mul' a1 dw Lom.1 (by norm_num) (by linarith) (big _ (by linarith)),
        k_mul' low2 dw Lv.1 (by norm_num) (by linarith) (big _ (by linarith))⟩
    · have z0 : ∀ {a : Float64Val}, Btw a 0 0 → a.val = 0 := fun h => le_antisymm h.2.2 h.2.1
      refine ⟨k_mul hk.1 (Or.inl ?_), k_mul kg.1 (Or.inl ?_), k_div tv.1 (Or.inl ?_), k_mul ts.1 (Or.inl ?_)⟩
      · change _ * float64Zero.val = 0; rw [z0 z, mul_zero]
      · rw [z0 hk, zero_mul]
      · rw [z0 kg, zero_div]
      · rw [z0 kg, zero_mul]
    · have z0 : ∀ {a : Float64Val}, Btw a 0 0 → a.val = 0 := fun h => le_antisymm h.2.2 h.2.1
      have m : ∀ {a b : Float64Val}, a.IsFin → Btw b 0 0 → KMul M a b := fun ha hb =>
        k_mul (b_mul0 M ha hb).1 (Or.inl (by rw [z0 hb, mul_zero]))
      exact ⟨⟨m rn.1 cv, m rf.1 cv⟩, ⟨m rn.1 com, m rf.1 com⟩,
        ⟨m (isFin_neg_iff.2 rn.1) cs, m (isFin_neg_iff.2 rf.1) cs⟩⟩
    · have z0 : ∀ {a : Float64Val}, Btw a 0 0 → a.val = 0 := fun h => le_antisymm h.2.2 h.2.1
      refine ⟨k_mul (b_mul0 M rf.1 md).1 (Or.inl (by rw [z0 md, mul_zero])),
        k_mul al.1 (Or.inl (by rw [z0 (b_mul0 M rf.1 md), zero_mul]))⟩
    · refine ⟨k_mul' o Lom qom.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
        k_mul T2.1 (Or.inl ?_), k_mul' o Lam E.1 (by norm_num) (by norm_num) (big _ (by norm_num))⟩
      rw [le_antisymm T.2.2 T.2.1, mul_zero]
    · exact ⟨k_div' pm Lv qr.1 d0.le (by norm_num) t300,
        k_mul' Dd shr room.1 (by norm_num) (by norm_num) (big _ (by norm_num))⟩
    · refine ⟨k_div nh.1 (Or.inl ?_), k_mul pp.1 (Or.inl ?_)⟩
      · rw [le_antisymm pmn.2.2 pmn.2.1, zero_div]
      · rw [le_antisymm nh.2.2 nh.2.1, zero_mul]
    · intro i
      have c2 : ((S i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast S2 i
      have s0 : (0 : ℝ) ≤ (S i : ℝ) / 8 := by positivity
      have m : Btw (p.share M L i) 0 12 :=
        b_mul M (shv i) room F0 F12 s0 (by norm_num) (mul_nonneg s0 (by norm_num)) (by linarith)
      rcases Nat.eq_zero_or_pos (S i) with h | h
      · refine k_mul m.1 (Or.inl ?_)
        rw [le_antisymm (s08 i h).2.2 (s08 i h).2.1, zero_mul]
      · have c1 : (1 : ℝ) ≤ (S i : ℝ) := by exact_mod_cast h
        exact k_mul' (shv i) room m.1 s0 (by norm_num) (big _ (by linarith))
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact k_mul' sh2 Lv v2.1 (by norm_num) (by norm_num) (big _ (by norm_num))
      · exact k_mul' sh3 Lv v3.1 (by norm_num) (by norm_num) (big _ (by norm_num))
      · refine k_mul v5.1 (Or.inl ?_)
        rw [le_antisymm sh5.2.2 sh5.2.1, zero_mul]
    · refine ⟨k_div' avK Lv qav.1 (by norm_num) (by norm_num) (big _ (by norm_num)), k_mul mg.1 (Or.inr ?_)⟩
      have h1 : (1 : ℝ) / 10 ^ 12 ≤ (lit M (1 / 10 ^ 11)).val := by
        refine le_trans ?_ clo
        unfold u; norm_num
      have h2 : (1 : ℝ) / 10 ^ 305 ≤ 1 / 10 ^ 12 * 21 :=
        (small305 (n := 12) (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (by norm_num))
      exact h2.trans (mul_le_mul h1 room.2.1 (by norm_num) c0.le)
  · -- the call returns the table
    unfold tail_budgets
    simp only [Prog.mem_bind, Prog.mem_require]
    refine ⟨(), ?_, (), b_ne_nan Ta.1, (), b_fle sum.1 lim.1 (by linarith [sum.2.2, lim.2.1]), ?_⟩
    · intro j hj
      change j ∈ ([3, 2] : List ℕ) at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨b_ne_nan er3.1, b_ne_nan ez3.1⟩
      · exact ⟨b_ne_nan er2.1, b_ne_nan ez2.1⟩
    rw [if_pos (b_flt room.1 (by linarith [room.2.1]))]
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
    exact ⟨(), b_fle rhs.1 E.1 (by linarith [rhs.2.2, E.2.1]), by trivial⟩

/-- All assumptions of `band_weights.contract` hold together and the call returns a pair. The call: `r2 = 1`, `k = 3`,
`e = 8`, `e_omega = a_s = ell = 1`, `a_omega = a_v = 0`, `kappa = g0 = g_prime = 1`, `lambda = 0`, charges 0. -/
theorem band_weights.exists_example (M : ArithModel) :
    ∃ (L : ArithLibsV5) (p : BandInput) (pair : Float64Val × Option Float64Val),
      (p.box.r2.IsFin ∧ 0 < p.box.r2.val) ∧ 2 ≤ p.n ∧ (0 ≤ p.e.val ∧ 0 ≤ p.e_omega.val) ∧
      (0 ≤ p.C.kappa.val ∧ 0 ≤ p.C.g0.val ∧ 0 ≤ p.C.gPrime.val) ∧ (p.ell.IsFin ∧ 0 < p.ell.val) ∧
      ((p.r2sq M L).IsFin ∧ |(p.r2sq M L).val - p.box.r2.val ^ 2| ≤ 1000 * u * p.box.r2.val ^ 2) ∧
      BandNoLoss M L p ∧ some pair ∈ band_weights M L p := by
  have hu := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have F0 : IsFloat64 (0 : ℝ) := isFloat64_zero
  have F1 : IsFloat64 (1 : ℝ) := isFloat64_one
  have F2 : IsFloat64 (2 : ℝ) := isFloat64_two
  have Fn : ∀ n : ℕ, n ≤ 1000 → IsFloat64 (n : ℝ) := fun n hn => fq (8 * n) (by push_cast; ring) (by omega)
  have F3 : IsFloat64 (3 : ℝ) := by exact_mod_cast Fn 3 (by norm_num)
  have F4 : IsFloat64 (4 : ℝ) := by exact_mod_cast Fn 4 (by norm_num)
  have F7 : IsFloat64 (7 : ℝ) := by exact_mod_cast Fn 7 (by norm_num)
  have F8 : IsFloat64 (8 : ℝ) := by exact_mod_cast Fn 8 (by norm_num)
  have F9 : IsFloat64 (9 : ℝ) := by exact_mod_cast Fn 9 (by norm_num)
  have F1000 : IsFloat64 (1000 : ℝ) := by exact_mod_cast Fn 1000 (by norm_num)
  have Fh : IsFloat64 (1 / 2 : ℝ) := fq 4 (by norm_num) (by norm_num)
  have Fe : IsFloat64 (1 / 8 : ℝ) := fq 1 (by norm_num) (by norm_num)
  have F98 : IsFloat64 (9 / 8 : ℝ) := fq 9 (by norm_num) (by norm_num)
  have z : Btw float64Zero 0 0 := ⟨trivial, le_rfl, le_rfl⟩
  have o : Btw float64One 1 1 := ⟨isFin_float64One, le_rfl, le_rfl⟩
  let eight : Float64Val := .finite 8 F8
  have e8 : Btw eight 8 8 := ⟨trivial, le_rfl, le_rfl⟩
  let p : BandInput :=
    { box := ⟨float64Zero, float64One, float64Zero, float64One⟩, k := 3, e := eight, e_omega := float64One,
      a_omega := float64Zero, a_s := float64One, a_v := float64Zero,
      C := ⟨float64One, float64Zero, float64One, float64One⟩, ell := float64One,
      add := (float64Zero, float64Zero, float64Zero) }
  let L := OutsideFactsV5.witnessLibsV5 M
  -- constants
  have sq : Btw (p.r2sq M L) 1 1 := b_square_one M
  have n2 : Btw (lit M (((p.n - 2) ^ 2 : ℕ) : ℝ)) 1 1 := by
    rw [show (p.n - 2) ^ 2 = 1 from rfl, Nat.cast_one]; exact b_rn M F1 F1 le_rfl le_rfl
  have n1 : Btw (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ)) 4 4 := by
    rw [show (p.n - 1) ^ 2 = 4 from rfl, Nat.cast_ofNat]; exact b_rn M F4 F4 le_rfl le_rfl
  have n3 : Btw (lit M ((p.n - 1 : ℕ) : ℝ)) 2 2 := by
    rw [show p.n - 1 = 2 from rfl, Nat.cast_ofNat]; exact b_rn M F2 F2 le_rfl le_rfl
  have up : Btw (UP M) 1 (9 / 8) := by
    obtain ⟨f, v⟩ := UP_val M
    refine ⟨f, ?_, ?_⟩ <;> rw [v] <;> linarith
  have l2 : Btw (lit M 2) 2 2 := b_rn M F2 F2 le_rfl le_rfl
  have lh : Btw (lit M (1 / 2)) (1 / 2) (1 / 2) := b_rn M Fh Fh le_rfl le_rfl
  -- `lower_difference`
  obtain ⟨cf, clo, chi, c0⟩ := lit_pos M (x := 1 / 10 ^ 11)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have c11 : Btw (lit M (1 / 10 ^ 11)) 0 (lit M (1 / 10 ^ 11)).val := ⟨cf, c0.le, le_rfl⟩
  have ld : ∀ (a b : Float64Val) (x y lo hi : ℝ), a.IsFin → b.IsFin → |a.val| + |b.val| ≤ 1000 → IsFloat64 x →
      IsFloat64 y → x ≤ a.val - b.val → a.val - b.val ≤ y → IsFloat64 lo → IsFloat64 hi → lo ≤ x - 1 / 2 → y ≤ hi →
      Btw (lower_difference M a b) lo hi := by
    intro a b x y lo hi ha hb hs Fx Fy hx hy Flo Fhi h1 h2
    have D : Btw (M.sub_rn a b) x y := by
      rw [sub_rn_finite M ha hb]; exact b_rn M Fx Fy hx hy
    have A : Btw (M.add_rn a.abs b.abs) 0 1000 := by
      rw [add_rn_finite M (isFin_abs_iff.2 ha) (isFin_abs_iff.2 hb), val_abs, val_abs]
      exact b_rn M F0 F1000 (add_nonneg (abs_nonneg _) (abs_nonneg _)) hs
    have P : Btw (M.mul_rn (lit M (1 / 10 ^ 11)) (M.add_rn a.abs b.abs)) 0 (1 / 2) := by
      refine b_mul M c11 A F0 Fh le_rfl le_rfl (by simp) ?_
      have h : (lit M (1 / 10 ^ 11)).val ≤ 1 / 2000 := by
        refine chi.trans ?_
        unfold u; norm_num
      exact (mul_le_mul_of_nonneg_right h (by norm_num)).trans (by norm_num)
    exact b_sub M D P Flo Fhi h1 (by linarith)
  have ld0 : ∀ a b : Float64Val, Btw a 0 0 → Btw b 0 0 → Btw (lower_difference M a b) 0 0 := by
    intro a b ha hb
    have D : Btw (M.sub_rn a b) 0 0 := b_sub M ha hb F0 F0 (by simp) (by simp)
    have A : Btw (M.add_rn a.abs b.abs) 0 0 :=
      b_add M (b_abs ha le_rfl) (b_abs hb le_rfl) F0 F0 (by simp) (by simp)
    exact b_sub M D (b_mul0 M cf A) F0 F0 (by simp) (by simp)
  have val1 : ∀ {a : Float64Val} {x : ℝ}, Btw a x x → a.val = x := fun h => le_antisymm h.2.2 h.2.1
  -- the steps of the call
  have kap : Btw (p.kap M) 1 (9 / 8) := b_mul M o up F1 F98 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have half : Btw (p.half M) (1 / 2) 1 :=
    b_mul M lh kap Fh F1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg : Btw (p.hg M) (1 / 2) 1 := b_mul M half o Fh F1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g1 : Btw (M.mul_rn p.e (lit M (((p.n - 2) ^ 2 : ℕ) : ℝ))) 8 8 :=
    b_mul M e8 n2 F8 F8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g2 : Btw (M.div_rn (M.mul_rn p.e (lit M (((p.n - 2) ^ 2 : ℕ) : ℝ))) (p.r2sq M L)) 8 8 :=
    b_div M g1 sq F8 F8 (by norm_num) one_pos (by norm_num) (by norm_num)
  have g3 : Btw (p.sq_term M L p.e ((p.n - 2) ^ 2)) 7 8 :=
    b_div M g2 up F7 F8 (by norm_num) one_pos (by norm_num) (by norm_num)
  have w1 : Btw (M.mul_rn p.e_omega (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ))) 4 4 :=
    b_mul M o n1 F4 F4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w2 : Btw (M.div_rn (M.mul_rn p.e_omega (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ))) (p.r2sq M L)) 4 4 :=
    b_div M w1 sq F4 F4 (by norm_num) one_pos (by norm_num) (by norm_num)
  have w3 : Btw (p.sq_term M L p.e_omega ((p.n - 1) ^ 2)) 3 4 :=
    b_div M w2 up F3 F4 (by norm_num) one_pos (by norm_num) (by norm_num)
  have aom : Btw (p.a_om' M) 0 0 := ld0 _ _ z z
  have av : Btw (p.a_v' M) 0 0 := ld0 _ _ z z
  have as' : Btw (p.a_s' M) (1 / 2) 1 := by
    have e : float64One.val - float64Zero.val = 1 := by rw [val_float64One, val_float64Zero, sub_zero]
    refine ld float64One float64Zero 1 1 _ _ o.1 z.1 ?_ F1 F1 e.ge e.le Fh F1 (by norm_num) le_rfl
    rw [val_float64One, val_float64Zero, abs_one, abs_zero]; norm_num
  have gain : Btw (p.gain M L) 7 9 := b_add M g3 as' F7 F9 (by norm_num) (by norm_num)
  have inner : Btw (p.inner M L) 3 4 := b_add M aom w3 F3 F4 (by norm_num) (by norm_num)
  have ldi : Btw (lower_difference M (p.inner M L) p.C.lam) 2 4 := by
    have lam : p.C.lam.val = 0 := rfl
    refine ld _ _ 3 4 _ _ inner.1 z.1 ?_ F3 F4 ?_ ?_ F2 F4 (by norm_num) le_rfl
    · rw [lam, abs_zero, add_zero, abs_of_nonneg (le_trans (by norm_num) inner.2.1)]
      exact inner.2.2.trans (by norm_num)
    · rw [lam, sub_zero]; exact inner.2.1
    · rw [lam, sub_zero]; exact inner.2.2
  have vort : Btw (p.vort M L) (-4) (-2) := b_neg ldi
  have pm0 : Btw (pyMax float64Zero (p.vort M L)) 0 0 :=
    b_weaken (b_max z vort) (le_max_left _ _) (max_le le_rfl (by norm_num))
  have c2 : Btw (p.c2 M L) 0 0 := b_mul0 M l2.1 pm0
  have tv : Btw (M.div_rn (p.hg M) p.ell) (1 / 2) 1 :=
    b_div M hg o Fh F1 (by norm_num) one_pos (by norm_num) (by norm_num)
  have ldv : Btw (lower_difference M (p.a_v' M) (M.div_rn (p.hg M) p.ell)) (-2) (-(1 / 2)) := by
    have v0 := val1 av
    refine ld _ _ (-1) (-(1 / 2)) _ _ av.1 tv.1 ?_ (isFloat64_neg F1) (isFloat64_neg Fh) ?_ ?_ (isFloat64_neg F2)
      (isFloat64_neg Fh) (by norm_num) le_rfl
    · rw [v0, abs_zero, zero_add, abs_of_nonneg (le_trans (by norm_num) tv.2.1)]
      exact tv.2.2.trans (by norm_num)
    · rw [v0]; linarith [tv.2.2]
    · rw [v0]; linarith [tv.2.1]
  have vel : Btw (p.vel M) (1 / 2) 2 := by
    have h := b_neg ldv
    rw [neg_neg, neg_neg] at h
    exact h
  have pmv : Btw (pyMax float64Zero (p.vel M)) (1 / 2) 2 :=
    b_weaken (b_max z vel) (le_max_right _ _) (max_le (by norm_num) le_rfl)
  have c1 : Btw (p.c1 M) (1 / 2) 1 := b_mul M hg o Fh F1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k1 : Btw (M.mul_rn (p.kap M) p.C.g0) 1 (9 / 8) :=
    b_mul M kap o F1 F98 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k2 : Btw (M.mul_rn (M.mul_rn (p.kap M) p.C.g0) p.box.r2) 1 (9 / 8) :=
    b_mul M k1 o F1 F98 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3 : Btw (p.c3 M) (1 / 2) 1 := b_div M k2 n3 Fh F1 (by norm_num) two_pos (by norm_num) (by norm_num)
  have q1 : Btw (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L)) (1 / 2) 2 :=
    b_mul M pmv sq Fh F2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q2 : Btw (M.div_rn (M.mul_rn (pyMax float64Zero (p.vel M)) (p.r2sq M L))
      (lit M (((p.n - 1) ^ 2 : ℕ) : ℝ))) (1 / 8) (1 / 2) :=
    b_div M q1 n1 Fe Fh (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c4 : Btw (p.c4 M L) 0 2 := b_mul M q2 up F0 F2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s1 : Btw (M.add_rn (p.c1 M) (p.c2 M L)) (1 / 2) 1 := b_add M c1 c2 Fh F1 (by norm_num) (by norm_num)
  have s2 : Btw (M.add_rn (M.add_rn (p.c1 M) (p.c2 M L)) (p.c3 M)) 1 2 :=
    b_add M s1 c3 F1 F2 (by norm_num) (by norm_num)
  have cost : Btw (p.cost M L) 1 4 := b_add M s2 c4 F1 F4 (by norm_num) (by norm_num)
  have ga : |(p.gain M L).val| = (p.gain M L).val := abs_of_nonneg (le_trans (by norm_num) gain.2.1)
  have ca : |(p.cost M L).val| = (p.cost M L).val := abs_of_nonneg (le_trans (by norm_num) cost.2.1)
  have lam : Btw (p.lam_s M L) 2 8 := by
    refine ld _ _ 3 8 _ _ gain.1 cost.1 ?_ F3 F8 ?_ ?_ F2 F8 (by norm_num) le_rfl
    · rw [ga, ca]; linarith [gain.2.2, cost.2.2]
    · linarith [gain.2.1, cost.2.2]
    · linarith [gain.2.2, cost.2.1]
  have sum : Btw (M.add_rn (p.gain M L).abs (p.cost M L).abs) 8 1000 :=
    b_add M (b_abs gain (by norm_num)) (b_abs cost (by norm_num)) F8 F1000 (by norm_num) (by norm_num)
  have size : (M.mul_rn (lit M (1 / 10 ^ 11)) (M.add_rn (p.gain M L).abs (p.cost M L).abs)).IsFin := by
    refine (b_mul M (lo := 0) (hi := 1000) c11 sum F0 F1000 le_rfl (by norm_num) (by simp) ?_).1
    have h : (lit M (1 / 10 ^ 11)).val ≤ 1 := by
      refine chi.trans ?_
      unfold u; norm_num
    exact (mul_le_mul_of_nonneg_right h (by norm_num)).trans (by norm_num)
  have small : (1 : ℝ) / 10 ^ 305 ≤ 1 / 8 := (small305 (n := 1) (by norm_num)).trans (by norm_num)
  have big : ∀ x : ℝ, 1 / 8 ≤ x → 1 / 10 ^ 305 ≤ x := fun x h => small.trans h
  refine ⟨L, p, (p.lam_s M L, none), ⟨isFin_float64One, show (0 : ℝ) < 1 from one_pos⟩, show 2 ≤ 3 by norm_num,
    ?_, ?_, ⟨isFin_float64One, show (0 : ℝ) < 1 from one_pos⟩, ⟨sq.1, ?_⟩, ?_, ?_⟩
  · change (0 : ℝ) ≤ 8 ∧ (0 : ℝ) ≤ 1
    norm_num
  · change (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1
    norm_num
  · have r : p.box.r2.val = 1 := rfl
    rw [val1 sq, r]
    have e0 : |(1 : ℝ) - 1 ^ 2| = 0 := by norm_num
    rw [e0]
    exact mul_nonneg (mul_nonneg (by norm_num) hu) (by positivity)
  · refine
      { gain := ⟨k_mul' e8 n2 g1.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_div' g1 sq g2.1 (by norm_num) one_pos (big _ (by norm_num)),
          k_div' g2 up g3.1 (by norm_num) one_pos (big _ (by norm_num))⟩
        omega := ⟨k_mul' o n1 w1.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_div' w1 sq w2.1 (by norm_num) one_pos (big _ (by norm_num)),
          k_div' w2 up w3.1 (by norm_num) one_pos (big _ (by norm_num))⟩
        kappa := ⟨k_mul' o up kap.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_mul' lh kap half.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_mul' half o hg.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_div' hg o tv.1 (by norm_num) one_pos (big _ (by norm_num)),
          k_mul' hg o c1.1 (by norm_num) (by norm_num) (big _ (by norm_num))⟩
        swirl := ⟨k_mul' kap o k1.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_mul' k1 o k2.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_div' k2 n3 c3.1 (by norm_num) two_pos (big _ (by norm_num))⟩
        vel := ⟨k_mul' pmv sq q1.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_div' q1 n1 q2.1 (by norm_num) (by norm_num) (big _ (by norm_num)),
          k_mul' q2 up c4.1 (by norm_num) (by norm_num) (big _ (by norm_num))⟩
        size := k_mul size (Or.inr ?_) }
    have h1 : (1 : ℝ) / 10 ^ 12 ≤ (lit M (1 / 10 ^ 11)).val := by
      refine le_trans ?_ clo
      unfold u; norm_num
    have h2 : (1 : ℝ) / 10 ^ 305 ≤ 1 / 10 ^ 12 * 8 :=
      (small305 (n := 12) (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    exact h2.trans (mul_le_mul h1 sum.2.1 (by norm_num) c0.le)
  · unfold band_weights
    rw [if_pos (show 2 ≤ p.n from show 2 ≤ 3 by norm_num)]
    simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
    refine ⟨(), ⟨n2.1, n1.1, n3.1⟩, (), b_ne_nan vort.1, (), b_ne_nan vel.1, ?_⟩
    rw [if_pos (b_flt lam.1 (by linarith [lam.2.1]))]

end cells.budgets
