import Audit.Common.FunctionCheck.Kernel

/-!
# The rows of the table: from Theorems E and SC to claim (V)

Each theorem `row_...` proves the proposition `Row...` of `Kernel.lean` for the case of `fc_eval`, from the propositions
`TheoremE` and `TheoremSC`, taken as hypotheses. `need_of_claim` (in `Kernel.lean`) turns `Claim` into an error of at
most `k u` for the pass rule `v ≤ min(k u (1 - 2^-10), 2^-45)`.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

variable {M : ArithModel}

/-! ### Numbers -/

/- `linarith` does not get on with `(2 : ℝ) ^ (n : ℤ)` at a literal exponent. `zlin` hides such powers behind a name
first. -/
noncomputable def tp (n : ℤ) : ℝ := (2 : ℝ) ^ n
lemma tp_eq (n : ℤ) : (2 : ℝ) ^ n = tp n := rfl

syntax "zlin" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| zlin) => `(tactic| ((try simp only [tp_eq] at *); linarith))
  | `(tactic| zlin [$ts,*]) => `(tactic| ($[have := $ts]*; (try simp only [tp_eq] at *); linarith))

lemma le2 {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := zpow_le_zpow_right₀ (by norm_num) h
lemma pos2 (a : ℤ) : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
lemma mul2 (a b : ℤ) : (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm
lemma abs2 (a : ℤ) : |(2 : ℝ) ^ a| = (2 : ℝ) ^ a := abs_of_pos (pos2 a)

lemma tri_sub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
lemma tri_diff (x y : ℝ) : |x| ≤ |x - y| + |y| := by simpa using abs_add_le (x - y) y

lemma u_small : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num
lemma u_umul {x : ℝ} (hx : 0 ≤ x) : u * x ≤ x / 10 ^ 15 := by
  have := mul_le_mul_of_nonneg_right u_small hx
  zlin

lemma eta_tiny : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := le2 (by norm_num)

/-! ### The two parts of a pair -/

lemma h_le {p : Pr} (s : |p.l.val| ≤ u * |p.h.val|) : |p.h.val| ≤ (1 + 2 * u) * |p.val| := by
  have h1 := tri_diff p.h.val p.val
  have e : p.h.val - p.val = -p.l.val := by unfold Pr.val; ring
  rw [e, abs_neg] at h1
  have h0 := abs_nonneg p.h.val
  have a1 : (1 - u) * |p.h.val| ≤ |p.val| := by zlin
  have a2 := mul_le_mul_of_nonneg_left a1 (show (0 : ℝ) ≤ 1 + 2 * u by have := u_nonneg; zlin)
  have a3 : |p.h.val| ≤ (1 + 2 * u) * ((1 - u) * |p.h.val|) := by
    have : 0 ≤ u * (1 - 2 * u) := mul_nonneg u_nonneg (by have := u_small; zlin)
    have := mul_nonneg this h0
    zlin
  zlin

lemma val_le {p : Pr} (s : |p.l.val| ≤ u * |p.h.val|) : |p.val| ≤ (1 + u) * |p.h.val| := by
  have := abs_add_le p.h.val p.l.val
  unfold Pr.val; zlin

lemma h_sub_val {p : Pr} (s : |p.l.val| ≤ u * |p.h.val|) : |p.h.val - p.val| ≤ u * |p.h.val| := by
  have e : p.h.val - p.val = -p.l.val := by unfold Pr.val; ring
  rw [e, abs_neg]; exact s

/-- A pair with a number between `1/2` and `8`. -/
lemma h_range {p : Pr} (s : |p.l.val| ≤ u * |p.h.val|) {a b : ℝ} (lo : a ≤ |p.val|) (hi : |p.val| ≤ b) :
    a / 2 ≤ |p.h.val| ∧ |p.h.val| ≤ 2 * b := by
  have h1 := h_le s
  have h2 := val_le s
  have h3 := u_umul (abs_nonneg p.h.val)
  have h4 := u_umul (abs_nonneg p.val)
  have := abs_nonneg p.h.val
  have := abs_nonneg p.val
  constructor <;> zlin

/-! ### Comparisons -/

lemma lt_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.lt b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

lemma le_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.le b ↔ a.val ≤ b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

lemma between {a h b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h1 : a.le h) (h2 : h.le b) : h.IsFin := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  cases h with
  | finite z hz => trivial
  | posInf => simp [Float64Val.le] at h2
  | negInf => simp [Float64Val.le] at h1
  | nan => simp [Float64Val.le] at h1

lemma not_posInf_le {b : Float64Val} (hb : b.IsFin) : ¬ Float64Val.posInf.le b := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  simp [Float64Val.le]

lemma abs_le_fin {y b : Float64Val} (hb : b.IsFin) (h : y.abs.le b) : y.IsFin ∧ |y.val| ≤ b.val := by
  cases y with
  | finite z hz =>
    refine ⟨trivial, ?_⟩
    have := (le_fin (a := (Float64Val.finite z hz).abs) (isFin_abs_iff.2 trivial) hb).1 h
    rwa [val_abs] at this
  | posInf => exact absurd h (not_posInf_le hb)
  | negInf => exact absurd h (not_posInf_le hb)
  | nan =>
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
    simp [Float64Val.abs, Float64Val.le] at h

lemma feq_fin {a b : Float64Val} (hb : b.IsFin) (h : feq a b) : a.IsFin ∧ a.val = b.val := by
  have ha : a.IsFin := between hb hb h.2 h.1
  exact ⟨ha, le_antisymm ((le_fin ha hb).1 h.1) ((le_fin hb ha).1 h.2)⟩

lemma feq_of {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val = b.val) : feq a b :=
  ⟨(le_fin ha hb).2 h.le, (le_fin hb ha).2 h.ge⟩

/-! ### Numbers in the text -/

lemma lit_n (M : ArithModel) (x : ℝ) (n : ℤ) (e : x = (n : ℝ)) (h : |n| ≤ 2 ^ 53 - 1) :
    (lit M x).IsFin ∧ (lit M x).val = x := by subst e; exact lit_int h

lemma lit_p (M : ArithModel) (x : ℝ) (n : ℤ) (e : x = (2 : ℝ) ^ n) (lo : -1074 ≤ n) (hi : n ≤ 1023) :
    (lit M x).IsFin ∧ (lit M x).val = x := by subst e; exact lit_exact (isFloat64_zpow lo hi)

lemma isFin_posInf : ¬ Float64Val.posInf.IsFin := fun h => h

/-! ### Codes -/

lemma judge_code (v lim : Float64Val) : (judge v lim).code = .pass ∨ (judge v lim).code = .fail := by
  unfold judge; dsimp only; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | simp [em]

lemma judge_not_nf {v lim : Float64Val} : (judge v lim).code ≠ .notFinite := by
  intro h'; rcases judge_code v lim with h | h <;> rw [h] at h' <;> cases h'

lemma judge_not_loss {v lim : Float64Val} : (judge v lim).code ≠ .byLoss := by
  intro h'; rcases judge_code v lim with h | h <;> rw [h] at h' <;> cases h'

lemma judge_v {v lim : Float64Val} (hl : lim.IsFin) (h : (judge v lim).code = .pass) :
    v.le lim ∧ (judge v lim).v = v := judge_pass hl h

lemma judge_ite {c : Prop} {_ : Decidable c} {a lim : Float64Val} (hl : lim.IsFin)
    (h : (judge (if c then a else .posInf) lim).code = .pass) : c := by
  by_contra hc
  rw [if_neg hc] at h
  exact not_posInf_le hl (judge_pass hl h).1

lemma accept_nf {ok : Prop} (h : (accept M ok).code = .notFinite) : ok := by
  unfold accept at h; split_ifs at h with c
  exact c

lemma accept_not_pass {ok : Prop} : (accept M ok).code ≠ .pass := by
  unfold accept; split_ifs <;> exact fun h => by cases h

lemma accept_not_loss {ok : Prop} : (accept M ok).code ≠ .byLoss := by
  unfold accept; split_ifs <;> exact fun h => by cases h

lemma exactly_pass {ok : Prop} (h : (exactly ok).code = .pass) : ok ∧ (exactly ok).v = float64Zero := by
  unfold exactly at h ⊢; split_ifs at h ⊢ with c
  exact ⟨c, rfl⟩

lemma exactly_not_nf {ok : Prop} : (exactly ok).code ≠ .notFinite := by
  unfold exactly; split_ifs <;> exact fun h => by cases h

lemma exactly_not_loss {ok : Prop} : (exactly ok).code ≠ .byLoss := by
  unfold exactly; split_ifs <;> exact fun h => by cases h

/-! ### Claims -/

lemma mkClaim {v lim : Float64Val} {d T a b : ℝ} (hv : v.IsFin) (v0 : 0 ≤ v.val) (vl : v.val ≤ lim.val)
    (hd : d ≤ (v.val * (1 + a) + b) * T) (hT : 0 ≤ T) (ha : a ≤ (2 : ℝ) ^ (-30 : ℤ)) (hb : b ≤ (2 : ℝ) ^ (-64 : ℤ)) :
    Claim v lim d T := by
  refine ⟨hv, v0, vl, hd.trans (mul_le_mul_of_nonneg_right ?_ hT)⟩
  have := mul_le_mul_of_nonneg_left (show 1 + a ≤ 1 + (2 : ℝ) ^ (-30 : ℤ) by zlin) v0
  zlin

lemma claim_zero {lim : Float64Val} {d T : ℝ} (hl : Lim lim) (hd : d = 0) (hT : 0 ≤ T) :
    Claim float64Zero lim d T := by
  refine ⟨isFin_float64Zero, le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; exact hl.nonneg, ?_⟩
  rw [hd, val_float64Zero]
  exact mul_nonneg (by positivity) hT

/-- A passed quotient: everything is finite, and the numerator is at most `(v + η)(1 + 2u)` times the divisor. -/
lemma vq {n d lim : Float64Val} (hl : Lim lim) (hn : NonNegOrInf n) (hd : d.IsFin) (d0 : 0 < d.val)
    (h : (judge (M.div_rn n d) lim).code = .pass) :
    n.IsFin ∧ (judge (M.div_rn n d) lim).v = M.div_rn n d ∧ (M.div_rn n d).IsFin ∧ 0 ≤ (M.div_rn n d).val ∧
      (M.div_rn n d).val ≤ lim.val ∧ 0 ≤ n.val ∧ n.val ≤ ((M.div_rn n d).val + etaMin) * (1 + 2 * u) * d.val := by
  obtain ⟨le, ev⟩ := judge_pass hl.fin h
  obtain ⟨fn, fv, v0, vl, err⟩ := quotient_of_le (M := M) hn hd d0 hl.fin le
  have n0 := hn.2 fn
  have q0 : 0 ≤ n.val / d.val := div_nonneg n0 d0.le
  refine ⟨fn, ev, fv, v0, vl, n0, ?_⟩
  have h1 := (abs_le.1 err).1
  set v := (M.div_rn n d).val
  set q := n.val / d.val with hq
  have h2 : (1 - u) * q ≤ v + etaMin / 2 := by zlin
  have h3 : q ≤ (v + etaMin) * (1 + 2 * u) := by
    have a1 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 2 * u by have := u_nonneg; zlin)
    have a2 : q ≤ (1 + 2 * u) * ((1 - u) * q) := by
      have : 0 ≤ u * (1 - 2 * u) := mul_nonneg u_nonneg (by have := u_small; zlin)
      have := mul_nonneg this q0
      zlin
    have a3 : (1 + 2 * u) * (v + etaMin / 2) ≤ (v + etaMin) * (1 + 2 * u) := by
      have : 0 ≤ etaMin / 2 * (1 + 2 * u) := by
        have := u_nonneg; have := etaMin_pos; positivity
      zlin
    zlin
  have h4 : n.val = q * d.val := by rw [hq, div_mul_cancel₀ _ d0.ne']
  rw [h4]; exact mul_le_mul_of_nonneg_right h3 d0.le

/-! ### `fc_ldexp` -/

lemma unb_up {x : ℝ} (hx : IsFloat64Unbounded x) {j : ℤ} (hj : 0 ≤ j) : IsFloat64Unbounded (x * (2 : ℝ) ^ j) := by
  obtain ⟨m, e, hm, he, rfl⟩ := hx
  exact ⟨m, e + j, hm, by omega, by rw [mul_assoc, mul2]⟩

lemma unb_up' {y : ℝ} {a b : ℤ} (h : IsFloat64Unbounded (y * (2 : ℝ) ^ a)) (hab : a ≤ b) :
    IsFloat64Unbounded (y * (2 : ℝ) ^ b) := by
  have := unb_up h (j := b - a) (by omega)
  rwa [mul_assoc, mul2, show a + (b - a) = b by ring] at this

lemma unb_scale {y : ℝ} (hy : IsFloat64Unbounded y) {n : ℤ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |y * (2 : ℝ) ^ n|) :
    IsFloat64Unbounded (y * (2 : ℝ) ^ n) := by
  obtain ⟨m, e, hm, he, rfl⟩ := hy
  refine ⟨m, e + n, hm, ?_, by rw [mul_assoc, mul2]⟩
  rw [mul_assoc, mul2, abs_mul, abs2] at h
  have h1 : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have h2 : |m| ≤ 2 ^ 53 - 1 := hm
    have h3 : ((|m| : ℤ) : ℝ) ≤ ((2 ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast h2
    rw [Int.cast_abs] at h3
    refine lt_of_le_of_lt h3 (by norm_num)
  have h4 := lt_of_le_of_lt h (mul_lt_mul_of_pos_right h1 (pos2 (e + n)))
  rw [mul2] at h4
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h4
  omega

lemma unb_eta {x : ℝ} (hx : IsFloat64Unbounded x) (h : |x| < etaMin) : x = 0 := by
  obtain ⟨n, rfl⟩ := exists_int_mul_etaMin hx
  rw [abs_mul, abs_of_pos etaMin_pos] at h
  have h1 : |(n : ℝ)| < 1 := by
    by_contra c
    push Not at c
    have := mul_le_mul_of_nonneg_right c etaMin_pos.le
    zlin
  have h2 : |n| < 1 := by exact_mod_cast h1
  have : n = 0 := by
    have := abs_lt.1 h2
    omega
  simp [this]

lemma rn_small_err (M : ArithModel) {x : ℝ} (h : |x| ≤ (2 : ℝ) ^ (-1022 : ℤ)) : |M.rn x - x| ≤ etaMin := by
  have h1 := abs_rn_sub_le M x
  have h2 := mul_le_mul_of_nonneg_left h u_nonneg
  rw [← etaMin_half_eq_u_mul] at h2
  zlin

lemma rn_err_self (M : ArithModel) (x : ℝ) : |M.rn x - x| ≤ |x| := by
  have := M.rn_nearest x 0 isFloat64Unbounded_zero
  simpa using this

lemma step1 (M : ArithModel) {y : ℝ} (hy : IsFloat64Unbounded y) (c : ℤ) :
    (IsFloat64Unbounded (y * (2 : ℝ) ^ c) → M.rn (y * (2 : ℝ) ^ c) = y * (2 : ℝ) ^ c) ∧
      |M.rn (y * (2 : ℝ) ^ c) - y * (2 : ℝ) ^ c| ≤ etaMin := by
  refine ⟨fun h => rn_of_unbounded M h, ?_⟩
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |y * (2 : ℝ) ^ c|
  · rw [rn_of_unbounded M (unb_scale hy h), sub_self, abs_zero]; exact etaMin_nonneg
  · exact rn_small_err M (le_of_lt (not_le.1 h))

lemma step2 (M : ArithModel) {y z : ℝ} (hy : IsFloat64Unbounded y) {a c : ℤ} (hc : c ≤ -54) (ha : a ≤ 0)
    (h1 : IsFloat64Unbounded (y * (2 : ℝ) ^ a) → z = y * (2 : ℝ) ^ a) (h2 : |z - y * (2 : ℝ) ^ a| ≤ etaMin) :
    (IsFloat64Unbounded (y * (2 : ℝ) ^ (a + c)) → M.rn (z * (2 : ℝ) ^ c) = y * (2 : ℝ) ^ (a + c)) ∧
      |M.rn (z * (2 : ℝ) ^ c) - y * (2 : ℝ) ^ (a + c)| ≤ etaMin := by
  have e : y * (2 : ℝ) ^ a * (2 : ℝ) ^ c = y * (2 : ℝ) ^ (a + c) := by rw [mul_assoc, mul2]
  constructor
  · intro h
    rw [h1 (unb_up' h (by omega)), e]
    exact rn_of_unbounded M h
  by_cases h : IsFloat64Unbounded (y * (2 : ℝ) ^ a)
  · rw [h1 h, e]; exact (step1 M hy (a + c)).2
  have s : |y * (2 : ℝ) ^ a| ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
    by_contra c1
    exact h (unb_scale hy (le_of_lt (not_le.1 c1)))
  have zs : |z| ≤ (2 : ℝ) ^ (-1021 : ℤ) := by
    have h3 := tri_diff z (y * (2 : ℝ) ^ a)
    have h4 : etaMin ≤ (2 : ℝ) ^ (-1022 : ℤ) := le2 (by norm_num)
    have h5 : (2 : ℝ) ^ (-1021 : ℤ) = 2 * (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [show (-1021 : ℤ) = 1 + -1022 by norm_num, ← mul2, zpow_one]
    zlin
  have c54 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (-54 : ℤ) := le2 hc
  have zc : |z * (2 : ℝ) ^ c| ≤ etaMin / 2 := by
    rw [abs_mul, abs2]
    have h3 := mul_le_mul zs c54 (pos2 c).le (pos2 _).le
    have h4 : (2 : ℝ) ^ (-1021 : ℤ) * (2 : ℝ) ^ (-54 : ℤ) = etaMin / 2 := by
      rw [etaMin_half_eq, mul2]; norm_num
    zlin
  have d : |z * (2 : ℝ) ^ c - y * (2 : ℝ) ^ (a + c)| ≤ etaMin / 4 := by
    rw [← e, ← sub_mul, abs_mul, abs2]
    have h3 := mul_le_mul h2 (c54.trans (le2 (show (-54 : ℤ) ≤ -2 by norm_num))) (pos2 c).le etaMin_nonneg
    have h4 : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [h4] at h3; zlin
  have t := abs_sub_le (M.rn (z * (2 : ℝ) ^ c)) (z * (2 : ℝ) ^ c) (y * (2 : ℝ) ^ (a + c))
  have r := rn_err_self M (z * (2 : ℝ) ^ c)
  have := etaMin_nonneg
  zlin

lemma mp_fin {y : Float64Val} {c : ℤ} (lo : -1074 ≤ c) (hi : c ≤ 1023) (h : (M.mul_rn y (fc_pow2 M c)).IsFin) :
    y.IsFin ∧ (M.mul_rn y (fc_pow2 M c)).val = M.rn (y.val * (2 : ℝ) ^ c) :=
  ⟨(mul_rn_isFin_args M h).1, by rw [mul_rn_val M h, (fc_pow2_exact (M := M) lo hi).2]⟩

lemma mp_ok {y : Float64Val} {c : ℤ} (lo : -1074 ≤ c) (hi : c ≤ 1023) (hy : y.IsFin)
    (h : |y.val * (2 : ℝ) ^ c| ≤ (2 : ℝ) ^ (1001 : ℤ)) : (M.mul_rn y (fc_pow2 M c)).IsFin := by
  obtain ⟨f, v⟩ := fc_pow2_exact (M := M) lo hi
  refine mul_fin hy f ?_
  rw [v]; exact h.trans (two_zpow_le_omegaMax (by norm_num))

lemma mp_down {y : Float64Val} {c : ℤ} (lo : -1074 ≤ c) (hi : c ≤ 0) (hy : y.IsFin) :
    (M.mul_rn y (fc_pow2 M c)).IsFin := by
  obtain ⟨f, v⟩ := fc_pow2_exact (M := M) lo (by omega)
  refine mul_fin hy f ?_
  rw [v, abs_mul, abs2]
  have h1 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (0 : ℤ) := le2 hi
  rw [zpow_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg y.val)
  have h3 := abs_val_le_omegaMax hy
  zlin

/-- A finite result of `fc_ldexp`: the argument is finite, the value is `y 2^n` up to `η`, and exactly if that
number is a double. -/
lemma ldexp_fin {y : Float64Val} {n : ℤ} (lo : -3200 ≤ n) (hi : n ≤ 3000) (h : (fc_ldexp M y n).IsFin) :
    y.IsFin ∧ (IsFloat64Unbounded (y.val * (2 : ℝ) ^ n) → (fc_ldexp M y n).val = y.val * (2 : ℝ) ^ n) ∧
      |(fc_ldexp M y n).val - y.val * (2 : ℝ) ^ n| ≤ etaMin := by
  unfold fc_ldexp at h ⊢
  dsimp only at h ⊢
  by_cases c1 : 1023 < n
  · -- upwards all steps are exact
    rw [if_pos c1] at h ⊢
    have up : ∀ z : Float64Val, ∀ c : ℤ, 0 ≤ c → c ≤ 1023 → (M.mul_rn z (fc_pow2 M c)).IsFin →
        z.IsFin ∧ (M.mul_rn z (fc_pow2 M c)).val = z.val * (2 : ℝ) ^ c := by
      intro z c c0 c2 f
      obtain ⟨fz, v⟩ := mp_fin (by omega) c2 f
      exact ⟨fz, by rw [v, rn_of_unbounded M (unb_up (isFloat64Unbounded_val fz) c0)]⟩
    have out : ∀ w : ℝ, w = y.val * (2 : ℝ) ^ n → ∀ r : Float64Val, r.val = w → y.IsFin →
        y.IsFin ∧ (IsFloat64Unbounded (y.val * (2 : ℝ) ^ n) → r.val = y.val * (2 : ℝ) ^ n) ∧
          |r.val - y.val * (2 : ℝ) ^ n| ≤ etaMin := by
      intro w hw r hr fy
      rw [hr, hw]
      exact ⟨fy, fun _ => rfl, by rw [sub_self, abs_zero]; exact etaMin_nonneg⟩
    by_cases c2 : 1023 < n - 1023
    · rw [if_pos c2] at h ⊢
      have c3 : ¬ 1023 < n - 1023 - 1023 := by omega
      rw [if_neg c3] at h ⊢
      obtain ⟨f2, v3⟩ := up _ _ (by omega) (by omega) h
      obtain ⟨f1, v2⟩ := up _ _ (by omega) (by omega) f2
      obtain ⟨f0, v1⟩ := up _ _ (by omega) (by omega) f1
      refine out _ ?_ _ rfl f0
      rw [v3, v2, v1, mul_assoc, mul_assoc, mul2, mul2]
      congr 2; ring
    · rw [if_neg c2] at h ⊢
      obtain ⟨f1, v2⟩ := up _ _ (by omega) (by omega) h
      obtain ⟨f0, v1⟩ := up _ _ (by omega) (by omega) f1
      refine out _ ?_ _ rfl f0
      rw [v2, v1, mul_assoc, mul2]
      congr 2; ring
  rw [if_neg c1] at h ⊢
  by_cases c2 : n < -1022
  · rw [if_pos c2] at h ⊢
    by_cases c3 : n + 969 < -1022
    · rw [if_pos c3] at h ⊢
      obtain ⟨f2, v3⟩ := mp_fin (by split_ifs <;> omega) (by split_ifs <;> omega) h
      obtain ⟨f1, v2⟩ := mp_fin (by omega) (by omega) f2
      obtain ⟨f0, v1⟩ := mp_fin (by omega) (by omega) f1
      have hy := isFloat64Unbounded_val f0
      have s1 := step1 M hy (-969)
      rw [← v1] at s1
      have s2 := step2 M hy (c := -969) (by norm_num) (by norm_num) s1.1 s1.2
      rw [← v2, show (-969 : ℤ) + -969 = -1938 by norm_num] at s2
      by_cases c4 : n + 969 + 969 < -1022
      · rw [if_pos c4] at h v3 ⊢
        have small : ∀ e : ℤ, e ≤ -1938 → |y.val * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (-914 : ℤ) := by
          intro e he
          have h1 : |y.val| ≤ (2 : ℝ) ^ (1024 : ℤ) :=
            (abs_val_le_omegaMax f0).trans (le_of_lt omegaMax_lt_two_zpow)
          rw [abs_mul, abs2]
          have h2 := mul_le_mul h1 (le2 he) (pos2 _).le (pos2 _).le
          rw [mul2, show (1024 : ℤ) + -1938 = -914 by norm_num] at h2
          exact h2
        set y2 := M.mul_rn (M.mul_rn y (fc_pow2 M (-969))) (fc_pow2 M (-969)) with hy2
        have b2 : |y2.val| ≤ (2 : ℝ) ^ (-913 : ℤ) := by
          have h1 := tri_diff y2.val (y.val * (2 : ℝ) ^ (-1938 : ℤ))
          have h2 := s2.2
          have h3 := small (-1938) le_rfl
          have h4 : etaMin ≤ (2 : ℝ) ^ (-914 : ℤ) := le2 (by norm_num)
          have h5 : (2 : ℝ) ^ (-913 : ℤ) = 2 * (2 : ℝ) ^ (-914 : ℤ) := by
            rw [show (-913 : ℤ) = 1 + -914 by norm_num, ← mul2, zpow_one]
          zlin
        have x3 : |y2.val * (2 : ℝ) ^ (-1022 : ℤ)| ≤ (2 : ℝ) ^ (-1935 : ℤ) := by
          rw [abs_mul, abs2]
          have := mul_le_mul_of_nonneg_right b2 (pos2 (-1022)).le
          rwa [mul2, show (-913 : ℤ) + -1022 = -1935 by norm_num] at this
        have n2 : n ≤ -2961 := by omega
        have tn : |y.val * (2 : ℝ) ^ n| ≤ (2 : ℝ) ^ (-1935 : ℤ) := by
          have h1 : |y.val| ≤ (2 : ℝ) ^ (1024 : ℤ) :=
            (abs_val_le_omegaMax f0).trans (le_of_lt omegaMax_lt_two_zpow)
          rw [abs_mul, abs2]
          have h2 := mul_le_mul h1 (le2 (show n ≤ -2961 from n2)) (pos2 _).le (pos2 _).le
          rw [mul2] at h2
          exact h2.trans (le2 (by norm_num))
        refine ⟨f0, ?_, ?_⟩
        · intro hu
          have z : y.val * (2 : ℝ) ^ n = 0 :=
            unb_eta hu (lt_of_le_of_lt tn (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
          have y0 : y.val = 0 := (mul_eq_zero.1 z).resolve_right (pos2 n).ne'
          have z2 : y2.val = 0 := by
            have := s2.1 (by rw [y0, zero_mul]; exact isFloat64Unbounded_zero)
            rw [this, y0, zero_mul]
          rw [v3, z2, y0, zero_mul, zero_mul, rn_zero]
        · rw [v3]
          have r := rn_err_self M (y2.val * (2 : ℝ) ^ (-1022 : ℤ))
          have r2 := tri_diff (M.rn (y2.val * (2 : ℝ) ^ (-1022 : ℤ))) (y2.val * (2 : ℝ) ^ (-1022 : ℤ))
          have t := tri_sub (M.rn (y2.val * (2 : ℝ) ^ (-1022 : ℤ))) (y.val * (2 : ℝ) ^ n)
          have h4 : 4 * (2 : ℝ) ^ (-1935 : ℤ) ≤ etaMin := by
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
            rw [this, mul2]; exact le2 (by norm_num)
          have := (pos2 (-1935)).le
          zlin
      · rw [if_neg c4] at h v3 ⊢
        have s3 := step2 M hy (c := n + 969 + 969) (a := -1938) (by omega) (by norm_num) s2.1 s2.2
        rw [← v3, show -1938 + (n + 969 + 969) = n by ring] at s3
        exact ⟨f0, s3.1, s3.2⟩
    · rw [if_neg c3] at h ⊢
      obtain ⟨f1, v2⟩ := mp_fin (by omega) (by omega) h
      obtain ⟨f0, v1⟩ := mp_fin (by omega) (by omega) f1
      have hy := isFloat64Unbounded_val f0
      have s1 := step1 M hy (-969)
      rw [← v1] at s1
      have s2 := step2 M hy (c := n + 969) (by omega) (by norm_num) s1.1 s1.2
      rw [← v2, show -969 + (n + 969) = n by ring] at s2
      exact ⟨f0, s2.1, s2.2⟩
  · rw [if_neg c2] at h ⊢
    obtain ⟨f0, v1⟩ := mp_fin (by omega) (by omega) h
    have s1 := step1 M (isFloat64Unbounded_val f0) n
    rw [← v1] at s1
    exact ⟨f0, s1.1, s1.2⟩

lemma ldexp_ok {y : Float64Val} {n : ℤ} (lo : -3200 ≤ n) (hi : n ≤ 3000) (hy : y.IsFin)
    (h : |y.val * (2 : ℝ) ^ n| ≤ (2 : ℝ) ^ (1000 : ℤ)) : (fc_ldexp M y n).IsFin := by
  have b : ∀ e : ℤ, e ≤ n → |y.val * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    intro e he
    refine le_trans ?_ h
    rw [abs_mul, abs_mul, abs2, abs2]
    exact mul_le_mul_of_nonneg_left (le2 he) (abs_nonneg _)
  have up : ∀ z : Float64Val, ∀ c : ℤ, 0 ≤ c → c ≤ 1023 → z.IsFin → |z.val * (2 : ℝ) ^ c| ≤ (2 : ℝ) ^ (1000 : ℤ) →
      (M.mul_rn z (fc_pow2 M c)).IsFin ∧ (M.mul_rn z (fc_pow2 M c)).val = z.val * (2 : ℝ) ^ c := by
    intro z c c0 c2 fz s
    have f := mp_ok (M := M) (y := z) (c := c) (by omega) c2 fz (s.trans (le2 (by norm_num)))
    exact ⟨f, by rw [(mp_fin (by omega) c2 f).2, rn_of_unbounded M (unb_up (isFloat64Unbounded_val fz) c0)]⟩
  unfold fc_ldexp
  dsimp only
  by_cases c1 : 1023 < n
  · rw [if_pos c1]
    obtain ⟨f1, v1⟩ := up y 1023 (by norm_num) le_rfl hy (b 1023 (by omega))
    by_cases c2 : 1023 < n - 1023
    · rw [if_pos c2, if_neg (show ¬ 1023 < n - 1023 - 1023 by omega)]
      obtain ⟨f2, v2⟩ := up _ 1023 (by norm_num) le_rfl f1 (by
        rw [v1, mul_assoc, mul2]; exact b _ (by omega))
      refine (up _ _ (by omega) (by omega) f2 ?_).1
      rw [v2, v1, mul_assoc, mul_assoc, mul2, mul2]; exact b _ (by omega)
    · rw [if_neg c2]
      refine (up _ _ (by omega) (by omega) f1 ?_).1
      rw [v1, mul_assoc, mul2]; exact b _ (by omega)
  rw [if_neg c1]
  by_cases c2 : n < -1022
  · rw [if_pos c2]
    have f1 := mp_down (M := M) (y := y) (c := -969) (by norm_num) (by norm_num) hy
    by_cases c3 : n + 969 < -1022
    · rw [if_pos c3]
      have f2 := mp_down (M := M) (c := -969) (by norm_num) (by norm_num) f1
      refine mp_down (by split_ifs <;> omega) (by split_ifs <;> omega) f2
    · rw [if_neg c3]
      exact mp_down (by omega) (by omega) f1
  · rw [if_neg c2]
    by_cases c3 : n ≤ 0
    · exact mp_down (by omega) c3 hy
    · exact (up y n (by omega) (by omega) hy h).1

/-- A bound that is itself a double survives the scaling. -/
lemma ldexp_le {y : Float64Val} {n : ℤ} {B : ℝ} (lo : -2900 ≤ n) (hi : n ≤ 1023) (h : (fc_ldexp M y n).IsFin)
    (hB : IsFloat64Unbounded B) (s : |y.val * (2 : ℝ) ^ n| ≤ B) : |(fc_ldexp M y n).val| ≤ B := by
  unfold fc_ldexp at h ⊢
  dsimp only at h ⊢
  rw [if_neg (show ¬ 1023 < n by omega)] at h ⊢
  have B0 : 0 ≤ B := (abs_nonneg _).trans s
  have scale : ∀ e : ℤ, 0 ≤ e - n → |y.val * (2 : ℝ) ^ e| ≤ B * (2 : ℝ) ^ (e - n) := by
    intro e _
    have h1 := mul_le_mul_of_nonneg_right s (pos2 (e - n)).le
    have h2 : |y.val * (2 : ℝ) ^ n| * (2 : ℝ) ^ (e - n) = |y.val * (2 : ℝ) ^ e| := by
      rw [abs_mul, abs_mul, abs2, abs2, mul_assoc, mul2, show n + (e - n) = e by ring]
    zlin
  by_cases c2 : n < -1022
  · rw [if_pos c2] at h ⊢
    by_cases c3 : n + 969 < -1022
    · rw [if_pos c3] at h ⊢
      have c4 : ¬ n + 969 + 969 < -1022 := by omega
      rw [if_neg c4] at h ⊢
      obtain ⟨f2, v3⟩ := mp_fin (by omega) (by omega) h
      obtain ⟨f1, v2⟩ := mp_fin (by omega) (by omega) f2
      obtain ⟨f0, v1⟩ := mp_fin (by omega) (by omega) f1
      have s1 : |(M.mul_rn y (fc_pow2 M (-969))).val| ≤ B * (2 : ℝ) ^ (-969 - n) := by
        rw [v1]
        exact abs_rn_le_of_abs_le M (unb_up hB (by omega)) (scale _ (by omega))
      have s2 : |(M.mul_rn (M.mul_rn y (fc_pow2 M (-969))) (fc_pow2 M (-969))).val| ≤ B * (2 : ℝ) ^ (-1938 - n) := by
        rw [v2]
        refine abs_rn_le_of_abs_le M (unb_up hB (by omega)) ?_
        rw [abs_mul, abs2]
        have h1 := mul_le_mul_of_nonneg_right s1 (pos2 (-969)).le
        rwa [mul_assoc, mul2, show -969 - n + -969 = -1938 - n by ring] at h1
      rw [v3]
      refine abs_rn_le_of_abs_le M hB ?_
      rw [abs_mul, abs2]
      have h1 := mul_le_mul_of_nonneg_right s2 (pos2 (n + 969 + 969)).le
      rwa [mul_assoc, mul2, show -1938 - n + (n + 969 + 969) = 0 by ring, zpow_zero, mul_one] at h1
    · rw [if_neg c3] at h ⊢
      obtain ⟨f1, v2⟩ := mp_fin (by omega) (by omega) h
      obtain ⟨f0, v1⟩ := mp_fin (by omega) (by omega) f1
      have s1 : |(M.mul_rn y (fc_pow2 M (-969))).val| ≤ B * (2 : ℝ) ^ (-969 - n) := by
        rw [v1]
        exact abs_rn_le_of_abs_le M (unb_up hB (by omega)) (scale _ (by omega))
      rw [v2]
      refine abs_rn_le_of_abs_le M hB ?_
      rw [abs_mul, abs2]
      have h1 := mul_le_mul_of_nonneg_right s1 (pos2 (n + 969)).le
      rwa [mul_assoc, mul2, show -969 - n + (n + 969) = 0 by ring, zpow_zero, mul_one] at h1
  · rw [if_neg c2] at h ⊢
    obtain ⟨f0, v1⟩ := mp_fin (by omega) (by omega) h
    rw [v1]
    exact abs_rn_le_of_abs_le M hB s

/-- A pair scaled into the normal range. -/
lemma pscale_ok {a : Pr} {n : ℤ} (ha : a.Ok) (lo : -2900 ≤ n) (hi : n ≤ 1023)
    (sl : (2 : ℝ) ^ (-900 : ℤ) ≤ |a.h.val * (2 : ℝ) ^ n|) (sh : |a.h.val * (2 : ℝ) ^ n| ≤ (2 : ℝ) ^ (999 : ℤ)) :
    (pscale M a n).Ok ∧ (pscale M a n).h.val = a.h.val * (2 : ℝ) ^ n ∧
      |(pscale M a n).val - a.val * (2 : ℝ) ^ n| ≤ etaMin := by
  have big1 : |a.h.val * (2 : ℝ) ^ n| ≤ (2 : ℝ) ^ (1000 : ℤ) := sh.trans (le2 (by norm_num))
  have fh := ldexp_ok (M := M) (y := a.h) (n := n) (by omega) (by omega) ha.fh big1
  have ls : |a.l.val * (2 : ℝ) ^ n| ≤ |a.h.val * (2 : ℝ) ^ n| * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [abs_mul, abs_mul, abs2]
    have h1 := mul_le_mul_of_nonneg_right ha.small (pos2 n).le
    rw [u_eq] at h1
    zlin
  have fl : (fc_ldexp M a.l n).IsFin := by
    refine ldexp_ok (by omega) (by omega) ha.fl (ls.trans ?_)
    have h1 := mul_le_mul big1 (le2 (show (-53 : ℤ) ≤ 0 by norm_num)) (pos2 _).le (pos2 _).le
    rwa [zpow_zero, mul_one] at h1
  have hv : (fc_ldexp M a.h n).val = a.h.val * (2 : ℝ) ^ n :=
    (ldexp_fin (by omega) (by omega) fh).2.1 (unb_scale (isFloat64Unbounded_val ha.fh)
      (le_trans (le2 (by norm_num)) sl))
  have lv := (ldexp_fin (by omega) (by omega) fl).2.2
  have small : |(fc_ldexp M a.l n).val| ≤ u * |(fc_ldexp M a.h n).val| := by
    rw [hv, u_eq, mul_comm]
    refine ldexp_le lo hi fl ?_ ls
    have h1 : IsFloat64Unbounded (a.h.val * (2 : ℝ) ^ (n + -53)) := by
      refine unb_scale (isFloat64Unbounded_val ha.fh) ?_
      have e : a.h.val * (2 : ℝ) ^ (n + -53) = a.h.val * (2 : ℝ) ^ n * (2 : ℝ) ^ (-53 : ℤ) := by
        rw [mul_assoc, mul2]
      rw [e, abs_mul, abs2]
      have h2 := mul_le_mul_of_nonneg_right sl (pos2 (-53)).le
      rw [mul2] at h2
      exact le_trans (le2 (by norm_num)) h2
    have h2 := isFloat64Unbounded_abs h1
    rwa [← mul2, ← mul_assoc, abs_mul _ ((2 : ℝ) ^ (-53 : ℤ)), abs2] at h2
  refine ⟨⟨fh, fl, small⟩, hv, ?_⟩
  change |(fc_ldexp M a.h n).val + (fc_ldexp M a.l n).val - (a.h.val + a.l.val) * (2 : ℝ) ^ n| ≤ etaMin
  have e : (fc_ldexp M a.h n).val + (fc_ldexp M a.l n).val - (a.h.val + a.l.val) * (2 : ℝ) ^ n
      = (fc_ldexp M a.l n).val - a.l.val * (2 : ℝ) ^ n := by rw [hv]; ring
  rw [e]; exact lv

/-! ### The forward rows -/

/-- `fc_forward` against the pair. No range test is needed: one more rounding costs `u²`. -/
lemma fwd {y lim : Float64Val} {R : Pr} (hl : Lim lim) (Rf : R.IsFin) (small : |R.l.val| ≤ u * |R.h.val|)
    (R0 : R.h.val ≠ 0) (h : (judge (fc_forward M y R) lim).code = .pass) :
    y.IsFin ∧ (judge (fc_forward M y R) lim).v.IsFin ∧ 0 ≤ (judge (fc_forward M y R) lim).v.val ∧
      (judge (fc_forward M y R) lim).v.val ≤ lim.val ∧
      |y.val - R.val| ≤ ((judge (fc_forward M y R) lim).v.val * (1 + 5 * u) + 5 * u ^ 2) * |R.h.val| := by
  unfold fc_forward at h ⊢
  dsimp only at h ⊢
  have c := judge_ite hl.fin h
  rw [if_pos c] at h ⊢
  set e := M.sub_rn (M.sub_rn y R.h) R.l with he
  have hd : R.h.abs.IsFin := isFin_abs_iff.2 Rf.1
  have d0 : 0 < R.h.abs.val := by rw [val_abs]; exact abs_pos.2 R0
  obtain ⟨fe, ev, fv, v0, vl, -, q⟩ := vq hl (nonNegOrInf_abs _) hd d0 h
  rw [ev]
  set v := (M.div_rn e.abs R.h.abs).val
  have fe' : e.IsFin := isFin_abs_iff.1 fe
  obtain ⟨fw, fl⟩ := (show (M.sub_rn y R.h).IsFin ∧ R.l.IsFin from
    ⟨(sub_rn_isFin_args M fe').1, (sub_rn_isFin_args M fe').2⟩)
  have fy := (sub_rn_isFin_args M fw).1
  refine ⟨fy, fv, v0, vl, ?_⟩
  have e1 := sub_rn_rel_err M fe'
  have e2 := sub_rn_rel_err M fw
  rw [← he] at e1
  set w := (M.sub_rn y R.h).val
  rw [val_abs, val_abs] at q
  set H := |R.h.val| with hH
  set D := |y.val - R.val| with hD
  have H0 : 0 ≤ H := abs_nonneg _
  have D0 : 0 ≤ D := abs_nonneg _
  have uH := u_umul H0
  have uD := u_umul D0
  have u0 := u_nonneg
  have yh : |y.val - R.h.val| ≤ D + u * H := by
    have e3 : y.val - R.h.val = (y.val - R.val) + R.l.val := by unfold Pr.val; ring
    rw [e3]; exact (abs_add_le _ _).trans (by zlin)
  have de : |e.val - (y.val - R.val)| ≤ u * |w - R.l.val| + u * |y.val - R.h.val| := by
    have e3 : e.val - (y.val - R.val) = (e.val - (w - R.l.val)) + (w - (y.val - R.h.val)) := by
      unfold Pr.val; ring
    rw [e3]; exact (abs_add_le _ _).trans (add_le_add e1 e2)
  have wl : |w - R.l.val| ≤ (1 + u) * |y.val - R.h.val| + u * H := by
    have h1 := tri_sub w R.l.val
    have h2 := tri_diff w (y.val - R.h.val)
    zlin
  have de2 : |e.val - (y.val - R.val)| ≤ 2.001 * (u * D) + 3.01 * (u * (u * H)) := by
    have h1 := mul_le_mul_of_nonneg_left wl u0
    have h2 := mul_le_mul_of_nonneg_left yh u0
    have h3 := mul_le_mul_of_nonneg_left h2 u0
    have h4 := u_umul (mul_nonneg u0 D0)
    have h5 := u_umul (mul_nonneg u0 (mul_nonneg u0 H0))
    have h6 : 0 ≤ u * (u * H) := mul_nonneg u0 (mul_nonneg u0 H0)
    have h7 : 0 ≤ u * D := mul_nonneg u0 D0
    zlin
  have D1 : D ≤ |e.val| + 2.001 * (u * D) + 3.01 * (u * (u * H)) := by
    have h1 := tri_diff (y.val - R.val) e.val
    rw [abs_sub_comm (y.val - R.val)] at h1
    zlin
  have eta : etaMin ≤ u ^ 2 / 100 := by
    refine le_trans eta_tiny ?_
    have h1 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := le2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-113 : ℤ) = (2 : ℝ) ^ (-106 : ℤ) / 128 := by
      rw [show (-113 : ℤ) = -106 + -7 by norm_num, ← mul2]; norm_num
    have := (pos2 (-106)).le
    rw [h1]; zlin
  have e4 : |e.val| ≤ (v + u ^ 2 / 100) * (1 + 2 * u) * H := by
    refine q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by zlin) (by zlin)) H0)
  have vH : 0 ≤ v * H := mul_nonneg v0 H0
  have uvH := u_umul vH
  have uvH0 : 0 ≤ u * (v * H) := mul_nonneg u0 vH
  have uuH : 0 ≤ u * (u * H) := mul_nonneg u0 (mul_nonneg u0 H0)
  have h7 := u_umul uuH
  have D2 : D * (1 - 2.001 * u) ≤ v * H * (1 + 2 * u) + 3.03 * (u * (u * H)) := by
    have e5 : (v + u ^ 2 / 100) * (1 + 2 * u) * H
        = v * H * (1 + 2 * u) + (u * (u * H)) / 100 + 2 * (u * (u * (u * H))) / 100 := by ring
    rw [e5] at e4
    zlin
  have goal : D ≤ v * H * (1 + 5 * u) + 5 * (u * (u * H)) := by
    have pos : (0 : ℝ) < 1 - 2.001 * u := by have := u_small; zlin
    refine le_of_mul_le_mul_right (D2.trans ?_) pos
    have h9 := u_umul uvH0
    have h10 := u_umul uuH
    have e7 : (v * H * (1 + 5 * u) + 5 * (u * (u * H))) * (1 - 2.001 * u)
        = v * H + 2.999 * (u * (v * H)) - 10.005 * (u * (u * (v * H))) + 5 * (u * (u * H))
          - 10.005 * (u * (u * (u * H))) := by ring
    have e8 : v * H * (1 + 2 * u) = v * H + 2 * (u * (v * H)) := by ring
    rw [e7, e8]; zlin
  have e6 : (v * (1 + 5 * u) + 5 * u ^ 2) * H = v * H * (1 + 5 * u) + 5 * (u * (u * H)) := by ring
  rw [e6]; exact goal

/-- `fc_forward` against a true number `t` that the pair has up to `2^-68`. -/
lemma fwd_ref {y lim : Float64Val} {R : Pr} {t : ℝ} (hl : Lim lim) (Rf : R.IsFin)
    (small : |R.l.val| ≤ u * |R.h.val|) (ht : |R.val - t| ≤ (2 : ℝ) ^ (-68 : ℤ) * |t|) (t0 : t ≠ 0)
    (h : (judge (fc_forward M y R) lim).code = .pass) :
    y.IsFin ∧ (judge (fc_forward M y R) lim).v.IsFin ∧ 0 ≤ (judge (fc_forward M y R) lim).v.val ∧
      (judge (fc_forward M y R) lim).v.val ≤ lim.val ∧
      |y.val - t| ≤ ((judge (fc_forward M y R) lim).v.val * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-67 : ℤ)) * |t| := by
  have at0 : 0 < |t| := abs_pos.2 t0
  have e68 : (2 : ℝ) ^ (-68 : ℤ) ≤ u / 1000 := by unfold u; norm_num
  have u0 := u_nonneg
  have us := u_small
  have R0 : R.h.val ≠ 0 := by
    intro c
    have h1 := val_le small
    rw [c, abs_zero, mul_zero] at h1
    have h2 : R.val = 0 := abs_nonpos_iff.1 h1
    rw [h2, zero_sub, abs_neg] at ht
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-68 : ℤ) ≤ 1 / 2 by norm_num) at0.le
    zlin
  obtain ⟨fy, fv, v0, vl, d⟩ := fwd hl Rf small R0 h
  refine ⟨fy, fv, v0, vl, ?_⟩
  set v := (judge (fc_forward M y R) lim).v.val
  have Rv : |R.val| ≤ (1 + u / 1000) * |t| := by
    have h1 := tri_diff R.val t
    have h2 := mul_le_mul_of_nonneg_right e68 at0.le
    zlin
  have Rh : |R.h.val| ≤ (1 + 3 * u) * |t| := by
    refine (h_le small).trans ?_
    refine (mul_le_mul_of_nonneg_left Rv (by zlin)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ at0.le
    have := u_umul u0
    zlin
  have h1 := abs_sub_le y.val R.val t
  have c0 : 0 ≤ v * (1 + 5 * u) + 5 * u ^ 2 := by
    have := mul_nonneg v0 (show (0 : ℝ) ≤ 1 + 5 * u by zlin)
    have := sq_nonneg u
    zlin
  have h2 := d.trans (mul_le_mul_of_nonneg_left Rh c0)
  have h3 : (v * (1 + 5 * u) + 5 * u ^ 2) * ((1 + 3 * u) * |t|) + (2 : ℝ) ^ (-68 : ℤ) * |t|
      ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-67 : ℤ)) * |t| := by
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ at0.le
    have c1 : (1 + 5 * u) * (1 + 3 * u) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) := by unfold u; norm_num
    have c2 : 5 * u ^ 2 * (1 + 3 * u) + (2 : ℝ) ^ (-68 : ℤ) ≤ (2 : ℝ) ^ (-67 : ℤ) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left c1 v0
    zlin
  zlin

/-- The forward rows that scale by `2^-k`: `exp`, `cosh`, `pow`. -/
lemma against_pass {y lim : Float64Val} {R : Pr} {k : ℤ} {t : ℝ} (hl : Lim lim) (Rf : R.IsFin)
    (small : |R.l.val| ≤ u * |R.h.val|) (hk : |k| ≤ 2900)
    (ht : |R.val - t * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-68 : ℤ) * |t * (2 : ℝ) ^ (-k)|)
    (tlo : (2 : ℝ) ^ (-900 : ℤ) ≤ |t * (2 : ℝ) ^ (-k)|) (h : (against M y k R lim).code = .pass) :
    y.IsFin ∧ Claim (against M y k R lim).v lim |y.val - t| |t| := by
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  unfold against at h ⊢
  by_cases c : ¬ y.IsFin
  · rw [if_pos c] at h; exact absurd h accept_not_pass
  rw [if_neg c] at h ⊢
  push Not at c
  refine ⟨c, ?_⟩
  set t' := t * (2 : ℝ) ^ (-k) with ht'
  have t0 : t' ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at tlo; exact absurd tlo (not_le.2 (pos2 _))
  obtain ⟨fy', fv, v0, vl, d⟩ := fwd_ref hl Rf small ht t0 h
  set v := (judge (fc_forward M (fc_ldexp M y (-k)) R) lim).v with hv
  have ye := (ldexp_fin (M := M) (y := y) (n := -k) (by omega) (by omega) fy').2.2
  set y' := (fc_ldexp M y (-k)).val
  have eta : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) * |t'| := by
    have h1 := mul_le_mul_of_nonneg_left tlo (pos2 (-100)).le
    rw [mul2] at h1
    exact le_trans (le2 (by norm_num)) h1
  have d2 : |y.val * (2 : ℝ) ^ (-k) - t'|
      ≤ (v.val * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-66 : ℤ)) * |t'| := by
    have h1 := abs_sub_le (y.val * (2 : ℝ) ^ (-k)) y' t'
    rw [abs_sub_comm (y.val * (2 : ℝ) ^ (-k)) y'] at h1
    have h2 : (2 : ℝ) ^ (-67 : ℤ) + (2 : ℝ) ^ (-100 : ℤ) ≤ (2 : ℝ) ^ (-66 : ℤ) := by norm_num
    have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg t')
    zlin
  have d3 : |y.val - t| ≤ (v.val * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-66 : ℤ)) * |t| := by
    have e1 : y.val - t = (y.val * (2 : ℝ) ^ (-k) - t') * (2 : ℝ) ^ k := by
      rw [ht', ← sub_mul, mul_assoc, mul2, show -k + k = 0 by ring, zpow_zero, mul_one]
    have e2 : |t| = |t'| * (2 : ℝ) ^ k := by
      rw [ht', abs_mul, abs2, mul_assoc, mul2, show -k + k = 0 by ring, zpow_zero, mul_one]
    rw [e1, e2, abs_mul, abs2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right d2 (pos2 k).le
  exact mkClaim fv v0 vl d3 (abs_nonneg _) (le2 (by norm_num)) (le2 (by norm_num))

/-- What `above` says of a number of moderate size. -/
lemma above_huge {h : Float64Val} {k : ℤ} (ha : above M h k) (hf : h.IsFin) (h0 : 0 ≤ h.val)
    (h1 : h.val ≤ 1000) (hk : k ≤ 2900) : (2 : ℝ) ^ (1024 : ℤ) * (1 - (2 : ℝ) ^ (-60 : ℤ)) ≤ h.val * (2 : ℝ) ^ k := by
  obtain ⟨k0, c⟩ := ha
  have split : h.val * (2 : ℝ) ^ k = h.val * (2 : ℝ) ^ (k - 1023) * (2 : ℝ) ^ (1023 : ℤ) := by
    rw [mul_assoc, mul2, show k - 1023 + 1023 = k by ring]
  have e1024 : (2 : ℝ) ^ (1024 : ℤ) = 2 * (2 : ℝ) ^ (1023 : ℤ) := by
    rw [show (1024 : ℤ) = 1 + 1023 by norm_num, ← mul2, zpow_one]
  have key : 2 - etaMin ≤ h.val * (2 : ℝ) ^ (k - 1023) := by
    by_cases f : (fc_ldexp M h (k - 1023)).IsFin
    · have h2 := (le_fin isFin_float64Two f).1 c
      rw [val_float64Two] at h2
      have h3 := (abs_le.1 (ldexp_fin (M := M) (by omega) (by omega) f).2.2).2
      zlin
    · have big : (2 : ℝ) ^ (1000 : ℤ) < |h.val * (2 : ℝ) ^ (k - 1023)| := by
        by_contra c2
        exact f (ldexp_ok (by omega) (by omega) hf (not_lt.1 c2))
      rw [abs_of_nonneg (mul_nonneg h0 (pos2 _).le)] at big
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (1000 : ℤ) := by
        have := le2 (show (1 : ℤ) ≤ 1000 by norm_num); rwa [zpow_one] at this
      have := etaMin_pos
      zlin
  have m := mul_le_mul_of_nonneg_right key (pos2 1023).le
  rw [split, e1024]
  have t : etaMin * (2 : ℝ) ^ (1023 : ℤ) ≤ 2 * (2 : ℝ) ^ (1023 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) := by
    have a1 : etaMin * (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (-51 : ℤ) := by
      rw [etaMin_eq, mul2]; norm_num only
    have a2 : 2 * (2 : ℝ) ^ (1023 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) = (2 : ℝ) ^ (964 : ℤ) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) by rw [zpow_one], mul2, mul2]
      norm_num only
    rw [a1, a2]; exact le2 (by norm_num)
  zlin

lemma huge_of {t : ℝ} (h : (2 : ℝ) ^ (1024 : ℤ) * (1 - (2 : ℝ) ^ (-40 : ℤ)) ≤ t) : Huge t := h

lemma huge_le {t : ℝ} (h : (2 : ℝ) ^ (1024 : ℤ) ≤ t) : Huge t := by
  have := mul_nonneg (pos2 1024).le (pos2 (-40)).le
  unfold Huge; zlin

/-- From a number that is huge up to `2^-60` and a true value that it has up to `2^-45`. -/
lemma huge_from {r w t : ℝ} {k : ℤ} (h : (2 : ℝ) ^ (1024 : ℤ) * (1 - (2 : ℝ) ^ (-60 : ℤ)) ≤ r * (2 : ℝ) ^ k)
    (hr : r ≤ w * (1 + (2 : ℝ) ^ (-45 : ℤ))) (ht : t = w * (2 : ℝ) ^ k) : Huge t := by
  refine huge_of ?_
  have h1 := mul_le_mul_of_nonneg_right hr (pos2 k).le
  have e : w * (1 + (2 : ℝ) ^ (-45 : ℤ)) * (2 : ℝ) ^ k = t * (1 + (2 : ℝ) ^ (-45 : ℤ)) := by rw [ht]; ring
  rw [e] at h1
  have h2 := h.trans h1
  have c : (1 - (2 : ℝ) ^ (-40 : ℤ)) * (1 + (2 : ℝ) ^ (-45 : ℤ)) ≤ 1 - (2 : ℝ) ^ (-60 : ℤ) := by norm_num
  have h3 := mul_le_mul_of_nonneg_left c (pos2 1024).le
  rw [← mul_assoc] at h3
  exact le_of_mul_le_mul_right (h3.trans h2) (by positivity)

lemma against_nf {y lim : Float64Val} {R : Pr} {k : ℤ} (h : (against M y k R lim).code = .notFinite) :
    ¬ y.IsFin ∧ y.abs = .posInf ∧ (float64Zero.lt y ↔ float64Zero.lt R.h) ∧ above M R.h.abs k := by
  unfold against at h
  by_cases c : ¬ y.IsFin
  · rw [if_pos c] at h; exact ⟨c, accept_nf h⟩
  · rw [if_neg c] at h; exact absurd h judge_not_nf

lemma posInf_of {y : Float64Val} (h1 : y.abs = .posInf) (h2 : float64Zero.lt y) : y = .posInf := by
  cases y with
  | finite z hz => exact absurd h1 (by simp [Float64Val.abs])
  | posInf => rfl
  | negInf => exact absurd h2 (by simp [float64Zero, Float64Val.lt])
  | nan => exact absurd h1 (by simp [Float64Val.abs])

lemma negInf_of {y : Float64Val} (h1 : y.abs = .posInf) (h2 : ¬ float64Zero.lt y) : y = .negInf := by
  cases y with
  | finite z hz => exact absurd h1 (by simp [Float64Val.abs])
  | posInf => exact absurd trivial (show ¬ True from fun _ => h2 (by simp [float64Zero, Float64Val.lt]))
  | negInf => rfl
  | nan => exact absurd h1 (by simp [Float64Val.abs])

/-! ### `e^x` -/

lemma log2_lo : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; zlin
lemma log2_hi : Real.log 2 < 0.694 := by have := Real.log_two_lt_d9; zlin

lemma two_zpow_exp (n : ℤ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [← Real.log_zpow, Real.exp_log (pos2 n)]

lemma huge_exp {a : ℝ} (h : 720 ≤ a) : (2 : ℝ) ^ (1025 : ℤ) ≤ Real.exp a := by
  rw [two_zpow_exp]
  refine Real.exp_le_exp.2 ?_
  have := log2_hi
  push_cast; zlin

/-- Theorem E in the form in which the rows use it. -/
lemma E_facts (hE : TheoremE M) {x : Pr} (hx : x.Ok) (s : |x.h.val| ≤ 746) :
    (onePlus M (fc_E M x).2).Ok ∧ |(fc_E M x).1| ≤ 1077 ∧
    |(onePlus M (fc_E M x).2).val - Real.exp x.val * (2 : ℝ) ^ (-(fc_E M x).1)| ≤ (2 : ℝ) ^ (-94 : ℤ) ∧
    6 / 10 ≤ Real.exp x.val * (2 : ℝ) ^ (-(fc_E M x).1) ∧ Real.exp x.val * (2 : ℝ) ^ (-(fc_E M x).1) ≤ 16 / 10 := by
  obtain ⟨mok, hk, e1, -, e3, -⟩ := hE x hx s
  set k := (fc_E M x).1
  set m := (fc_E M x).2
  set t := Real.exp x.val * (2 : ℝ) ^ (-k) with ht
  have te : t = Real.exp (x.val - k * Real.log 2) := by
    rw [ht, two_zpow_exp, ← Real.exp_add]; push_cast; ring_nf
  obtain ⟨a1, a2⟩ := abs_le.1 e3
  have lo : 65 / 100 ≤ t := by
    rw [te]
    have := Real.add_one_le_exp (x.val - k * Real.log 2)
    zlin
  have hi : t ≤ 155 / 100 := by
    have h1 := Real.add_one_le_exp (-(x.val - k * Real.log 2))
    have h2 : t * Real.exp (-(x.val - k * Real.log 2)) = 1 := by
      rw [te, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left (show (65 : ℝ) / 100 ≤ Real.exp (-(x.val - k * Real.log 2)) by zlin)
      (show 0 ≤ t by zlin)
    zlin
  have e96 : (2 : ℝ) ^ (-96 : ℤ) ≤ 1 / 100 := by norm_num
  have mv : |m.val| ≤ 1 := by
    obtain ⟨b1, b2⟩ := abs_le.1 e1
    rw [abs_le]; constructor <;> zlin
  have mh : |m.h.val| ≤ big := by
    have h1 := h_le mok.small
    have h2 : |m.h.val| ≤ 2 := by
      have := mul_le_mul (show 1 + 2 * u ≤ 2 by have := u_small; zlin) mv (abs_nonneg _) (by norm_num)
      zlin
    have : (2 : ℝ) ≤ big := by
      have := le2 (show (1 : ℤ) ≤ 1000 by norm_num); rwa [zpow_one] at this
    zlin
  have one : |(Pr.of float64One).h.val| ≤ big := by
    change |float64One.val| ≤ big
    rw [val_float64One, abs_one]; exact one_le_big
  obtain ⟨ok, err⟩ := padd_ok (M := M) (Pr.ok_of isFin_float64One) mok one mh
  refine ⟨ok, hk, ?_, by zlin, by zlin⟩
  unfold onePlus
  set P := padd M (Pr.of float64One) m
  rw [Pr.val_of, val_float64One, abs_one] at err
  have h1 := abs_sub_le P.val (1 + m.val) t
  have h2 : 4 * u ^ 2 * (1 + |m.val|) ≤ 8 * u ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show 1 + |m.val| ≤ 2 by zlin) (show 0 ≤ 4 * u ^ 2 by positivity)
    zlin
  have h3 : 8 * u ^ 2 + (2 : ℝ) ^ (-96 : ℤ) ≤ (2 : ℝ) ^ (-94 : ℤ) := by unfold u; norm_num
  zlin

lemma rel68 {r t a : ℝ} (h : |r - t| ≤ a) (ta : a ≤ (2 : ℝ) ^ (-68 : ℤ) * (3 / 10)) (tl : 3 / 10 ≤ t) :
    |r - t| ≤ (2 : ℝ) ^ (-68 : ℤ) * |t| ∧ (2 : ℝ) ^ (-900 : ℤ) ≤ |t| := by
  have t0 : |t| = t := abs_of_nonneg (by zlin)
  refine ⟨?_, ?_⟩
  · rw [t0]; exact h.trans (ta.trans (mul_le_mul_of_nonneg_left tl (pos2 _).le))
  · rw [t0]
    exact le_trans (le_trans (le2 (show (-900 : ℤ) ≤ -2 by norm_num)) (by norm_num)) tl

theorem row_exp (hE : TheoremE M) : RowExp M := by
  intro x y lim hl
  have L746 := lit_n M 746 746 (by norm_num) (by norm_num)
  have L746' := lit_n M (-746) (-746) (by norm_num) (by norm_num)
  have facts : x.IsFin → ¬ (lit M 746).lt x → ¬ x.lt (lit M (-746)) →
      (onePlus M (fc_E M (Pr.of x)).2).Ok ∧ |(fc_E M (Pr.of x)).1| ≤ 1077 ∧
      |(onePlus M (fc_E M (Pr.of x)).2).val - Real.exp x.val * (2 : ℝ) ^ (-(fc_E M (Pr.of x)).1)|
        ≤ (2 : ℝ) ^ (-94 : ℤ) ∧
      6 / 10 ≤ Real.exp x.val * (2 : ℝ) ^ (-(fc_E M (Pr.of x)).1) ∧
      Real.exp x.val * (2 : ℝ) ^ (-(fc_E M (Pr.of x)).1) ≤ 16 / 10 := by
    intro fx c1 c2
    rw [lt_fin L746.1 fx, L746.2] at c1
    rw [lt_fin fx L746'.1, L746'.2] at c2
    have h1 := E_facts hE (Pr.ok_of fx) (show |x.val| ≤ 746 by rw [abs_le]; constructor <;> zlin)
    simpa only [Pr.val_of] using h1
  unfold o_exp
  by_cases c0 : x = .nan
  · simp only [if_pos c0]
    exact ⟨fun h => absurd h accept_not_pass, fun _ fx => by rw [c0] at fx; exact fx.elim⟩
  simp only [if_neg c0]
  by_cases c1 : ¬ x.IsFin
  · simp only [if_pos c1]
    exact ⟨fun h => absurd h accept_not_pass, fun _ fx => absurd fx c1⟩
  simp only [if_neg c1]
  push Not at c1
  by_cases c2 : (lit M 746).lt x
  · simp only [if_pos c2]
    refine ⟨fun h => absurd h accept_not_pass, fun h _ => ⟨accept_nf h, huge_le ?_⟩⟩
    rw [lt_fin L746.1 c1, L746.2] at c2
    exact (le2 (by norm_num)).trans (huge_exp (by zlin))
  simp only [if_neg c2]
  by_cases c3 : x.lt (lit M (-746))
  · simp only [if_pos c3]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c3]
  obtain ⟨ok, hk, e, lo, hi⟩ := facts c1 c2 c3
  set k := (fc_E M (Pr.of x)).1 with hk'
  set P := onePlus M (fc_E M (Pr.of x)).2
  refine ⟨fun h => ?_, fun h _ => ?_⟩
  · have r := rel68 e (by norm_num) (le_trans (by norm_num) lo)
    have res := against_pass (M := M) (y := y) (t := Real.exp x.val) hl ok.isFin ok.small (hk.trans (by norm_num))
      r.1 r.2 h
    rw [abs_of_pos (Real.exp_pos _)] at res
    exact ⟨c1, res⟩
  · obtain ⟨-, a1, a2, a3⟩ := against_nf h
    have e94 : (2 : ℝ) ^ (-94 : ℤ) ≤ 1 / 100 := by norm_num
    obtain ⟨b1, b2⟩ := abs_le.1 e
    have Pv : 1 / 2 ≤ P.val := by zlin
    have Pa : |P.val| = P.val := abs_of_pos (by zlin)
    have Ph : 0 < P.h.val := by
      have h1 := (abs_le.1 (h_sub_val ok.small)).1
      have h2 := u_umul (abs_nonneg P.h.val)
      by_contra c
      push Not at c
      rw [abs_of_nonpos c] at h1 h2
      zlin
    have y0 : float64Zero.lt y := a2.2 ((lt_fin isFin_float64Zero ok.fh).2 (by rwa [val_float64Zero]))
    refine ⟨posInf_of a1 y0, ?_⟩
    have ha : P.h.abs.val = P.h.val := by rw [val_abs, abs_of_pos Ph]
    have Ph2 : P.h.val ≤ 2 := by
      have := h_le ok.small
      rw [abs_of_pos Ph, Pa] at this
      have := mul_le_mul (show 1 + 2 * u ≤ 11 / 10 by have := u_small; zlin)
        (show P.val ≤ 17 / 10 by zlin) (by zlin) (by norm_num)
      zlin
    have H := above_huge a3 (isFin_abs_iff.2 ok.fh) (by rw [ha]; exact Ph.le) (by rw [ha]; zlin)
      (le_trans (le_abs_self k) (hk.trans (by norm_num)))
    rw [ha] at H
    refine huge_from (w := Real.exp x.val * (2 : ℝ) ^ (-k)) (k := k) H ?_ ?_
    · set w := Real.exp x.val * (2 : ℝ) ^ (-k)
      have h1 := h_le ok.small
      rw [abs_of_pos Ph, Pa] at h1
      have h2 : P.val ≤ w * (1 + (2 : ℝ) ^ (-90 : ℤ)) := by
        have : (2 : ℝ) ^ (-94 : ℤ) ≤ 1 / 2 * (2 : ℝ) ^ (-90 : ℤ) := by norm_num
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ w by zlin) (pos2 (-90)).le
        zlin
      have h3 : (1 + 2 * u) * (1 + (2 : ℝ) ^ (-90 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 2 * u by have := u_nonneg; zlin)
      have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ w by zlin)
      zlin
    · rw [mul_assoc, mul2, show -k + k = 0 by ring, zpow_zero, mul_one]

/-! ### `cosh` -/

lemma cosh_facts (hE : TheoremE M) {x : Float64Val} (hx : x.IsFin) (s : |x.val| ≤ 746) :
    (ref_cosh M x).2.Ok ∧ |(ref_cosh M x).1| ≤ 1077 ∧
    |(ref_cosh M x).2.val - Real.cosh x.val * (2 : ℝ) ^ (-(ref_cosh M x).1)| ≤ (2 : ℝ) ^ (-90 : ℤ) ∧
    3 / 10 ≤ Real.cosh x.val * (2 : ℝ) ^ (-(ref_cosh M x).1) ∧
    Real.cosh x.val * (2 : ℝ) ^ (-(ref_cosh M x).1) ≤ 2 := by
  have fa : x.abs.IsFin := isFin_abs_iff.2 hx
  have va : x.abs.val = |x.val| := val_abs x
  have o1 : (Pr.of x.abs).Ok := Pr.ok_of fa
  have o2 : (Pr.of x.abs.neg).Ok := Pr.ok_of (isFin_neg_iff.2 fa)
  have h1 : |(Pr.of x.abs).h.val| ≤ 746 := by
    change |x.abs.val| ≤ 746
    rw [va, abs_abs]; exact s
  have h2 : |(Pr.of x.abs.neg).h.val| ≤ 746 := by
    change |x.abs.neg.val| ≤ 746
    rw [val_neg, abs_neg, va, abs_abs]; exact s
  have n := fc_E_neg_fst (M := M) fa (by rw [va, abs_abs]; exact s)
  have F1 := E_facts hE o1 h1
  have F2 := E_facts hE o2 h2
  rw [Pr.val_of, va] at F1
  rw [Pr.val_of, val_neg, va, n] at F2
  have k0 : 0 ≤ (fc_E M (Pr.of x.abs)).1 := by
    obtain ⟨-, -, -, -, e3, -⟩ := hE _ o1 h1
    rw [Pr.val_of, va] at e3
    by_contra c
    have c' : (fc_E M (Pr.of x.abs)).1 ≤ -1 := by omega
    have c2 : (((fc_E M (Pr.of x.abs)).1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast c'
    have l := log2_lo
    have := mul_le_mul_of_nonneg_right c2 (show 0 ≤ Real.log 2 by zlin)
    have := (abs_le.1 e3).2
    have := abs_nonneg x.val
    zlin
  unfold ref_cosh
  dsimp only
  set k := (fc_E M (Pr.of x.abs)).1 with hk
  set P1 := padd M (Pr.of float64One) (fc_E M (Pr.of x.abs)).2 with hP1
  set Q := padd M (Pr.of float64One) (fc_E M (Pr.of x.abs.neg)).2 with hQ
  change P1.Ok ∧ |k| ≤ 1077 ∧ _ at F1
  change Q.Ok ∧ |-k| ≤ 1077 ∧ _ at F2
  obtain ⟨ok1, hk1, e1, lo1, hi1⟩ := F1
  obtain ⟨ok2, -, e2, lo2, hi2⟩ := F2
  rw [neg_neg] at e2 lo2 hi2
  change |P1.val - _| ≤ _ at e1
  change |Q.val - _| ≤ _ at e2
  set t1 := Real.exp |x.val| * (2 : ℝ) ^ (-k) with ht1
  set t2 := Real.exp (-|x.val|) * (2 : ℝ) ^ (-k) with ht2
  have cosh_t : Real.cosh x.val * (2 : ℝ) ^ (-k) = (t1 + t2) / 2 := by
    rw [← Real.cosh_abs, Real.cosh_eq, ht1, ht2]; ring
  have t20 : 0 ≤ t2 := mul_nonneg (Real.exp_pos _).le (pos2 _).le
  have t2t1 : t2 ≤ t1 := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (pos2 _).le
    have := abs_nonneg x.val; zlin
  have e94 : (2 : ℝ) ^ (-94 : ℤ) ≤ 1 / 100 := by norm_num
  have v1 : 1 / 2 ≤ |P1.val| ∧ |P1.val| ≤ 2 := by
    obtain ⟨b1, b2⟩ := abs_le.1 e1
    rw [abs_of_pos (by zlin : 0 < P1.val)]; constructor <;> zlin
  have r1 := h_range ok1.small v1.1 v1.2
  have big4 : (4 : ℝ) ≤ big := by
    have := le2 (show (2 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at this; exact this
  set P := (if k ≤ 100 then padd M P1 (pscale M Q (-2 * k)) else P1) with hP
  have main : P.Ok ∧ |P.val - (t1 + t2)| ≤ (2 : ℝ) ^ (-92 : ℤ) := by
    by_cases c : k ≤ 100
    · rw [hP, if_pos c]
      have v2 : 1 / 2 ≤ |Q.val| ∧ |Q.val| ≤ 2 := by
        obtain ⟨b1, b2⟩ := abs_le.1 e2
        rw [abs_of_pos (by zlin : 0 < Q.val)]; constructor <;> zlin
      have r2 := h_range ok2.small v2.1 v2.2
      have p1 : (2 : ℝ) ^ (-2 * k) ≤ 1 := by
        have := le2 (show -2 * k ≤ 0 by omega); rwa [zpow_zero] at this
      have p2 : (2 : ℝ) ^ (-200 : ℤ) ≤ (2 : ℝ) ^ (-2 * k) := le2 (by omega)
      have s1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Q.h.val * (2 : ℝ) ^ (-2 * k)| := by
        rw [abs_mul, abs2]
        have := mul_le_mul (show (2 : ℝ) ^ (-2 : ℤ) ≤ |Q.h.val| by
          rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 2 / 2 by norm_num]; exact r2.1) p2 (pos2 _).le (abs_nonneg _)
        rw [mul2] at this
        exact le_trans (le2 (by norm_num)) this
      have s2 : |Q.h.val * (2 : ℝ) ^ (-2 * k)| ≤ (2 : ℝ) ^ (999 : ℤ) := by
        rw [abs_mul, abs2]
        have := mul_le_mul r2.2 p1 (pos2 _).le (by norm_num)
        refine this.trans (le_trans ?_ (le2 (show (2 : ℤ) ≤ 999 by norm_num)))
        norm_num
      obtain ⟨sok, shv, serr⟩ := pscale_ok (M := M) ok2 (n := -2 * k) (by omega) (by omega) s1 s2
      set S := pscale M Q (-2 * k)
      have Sh : |S.h.val| ≤ 4 := by
        rw [shv, abs_mul, abs2]
        have := mul_le_mul r2.2 p1 (pos2 _).le (by norm_num)
        zlin
      obtain ⟨ok, err⟩ := padd_ok (M := M) ok1 sok (le_trans r1.2 (by zlin)) (Sh.trans big4)
      refine ⟨ok, ?_⟩
      have t2e : Real.exp (-|x.val|) * (2 : ℝ) ^ k * (2 : ℝ) ^ (-2 * k) = t2 := by
        rw [mul_assoc, mul2, ht2, show k + -2 * k = -k by ring]
      have S2 : |S.val - t2| ≤ etaMin + (2 : ℝ) ^ (-94 : ℤ) := by
        have h3 := abs_sub_le S.val (Q.val * (2 : ℝ) ^ (-2 * k)) t2
        have h4 : |Q.val * (2 : ℝ) ^ (-2 * k) - t2| ≤ (2 : ℝ) ^ (-94 : ℤ) := by
          rw [← t2e, ← sub_mul, abs_mul, abs2]
          have := mul_le_mul e2 p1 (pos2 _).le (pos2 _).le
          zlin
        zlin
      have Sv : |S.val| ≤ 3 := by
        have h3 := tri_diff S.val t2
        have h4 : etaMin ≤ 1 / 100 := le_trans eta_tiny (by
          exact le_trans (le2 (show (-1000 : ℤ) ≤ -7 by norm_num)) (by norm_num))
        rw [abs_of_nonneg t20] at h3
        zlin
      have h5 := abs_sub_le (padd M P1 S).val (P1.val + S.val) (t1 + t2)
      have h6 : |P1.val + S.val - (t1 + t2)| ≤ (2 : ℝ) ^ (-94 : ℤ) + (etaMin + (2 : ℝ) ^ (-94 : ℤ)) := by
        have e : P1.val + S.val - (t1 + t2) = (P1.val - t1) + (S.val - t2) := by ring
        rw [e]; exact (abs_add_le _ _).trans (add_le_add e1 S2)
      have h7 : 4 * u ^ 2 * (|P1.val| + |S.val|) ≤ 20 * u ^ 2 := by
        have := mul_le_mul_of_nonneg_left (show |P1.val| + |S.val| ≤ 5 by zlin [v1.2])
          (show 0 ≤ 4 * u ^ 2 by positivity)
        zlin
      have h8 : 20 * u ^ 2 + (2 : ℝ) ^ (-94 : ℤ) + (2 : ℝ) ^ (-94 : ℤ) + (2 : ℝ) ^ (-1000 : ℤ)
          ≤ (2 : ℝ) ^ (-92 : ℤ) := by
        have a1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-101 : ℤ) := le2 (by norm_num)
        have a2 : 20 * u ^ 2 + (2 : ℝ) ^ (-94 : ℤ) + (2 : ℝ) ^ (-94 : ℤ) + (2 : ℝ) ^ (-101 : ℤ)
            ≤ (2 : ℝ) ^ (-92 : ℤ) := by unfold u; norm_num
        zlin
      have := eta_tiny
      zlin
    · rw [hP, if_neg c]
      refine ⟨ok1, ?_⟩
      have t2s : t2 ≤ (2 : ℝ) ^ (-100 : ℤ) := by
        have a1 : Real.exp (-|x.val|) ≤ 1 := by
          have := Real.exp_le_exp.2 (show -|x.val| ≤ 0 by have := abs_nonneg x.val; zlin)
          rwa [Real.exp_zero] at this
        have := mul_le_mul a1 (le2 (show -k ≤ -100 by omega)) (pos2 _).le zero_le_one
        rwa [one_mul] at this
      have e : P1.val - (t1 + t2) = (P1.val - t1) + -t2 := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg t20]
      have : (2 : ℝ) ^ (-94 : ℤ) + (2 : ℝ) ^ (-100 : ℤ) ≤ (2 : ℝ) ^ (-92 : ℤ) := by norm_num
      zlin
  obtain ⟨Pok, Perr⟩ := main
  have T1 : 6 / 10 ≤ t1 + t2 ∧ t1 + t2 ≤ 32 / 10 := ⟨by zlin, by zlin⟩
  have e92 : (2 : ℝ) ^ (-92 : ℤ) ≤ 1 / 100 := by norm_num
  have v3 : 1 / 2 ≤ |P.val| ∧ |P.val| ≤ 4 := by
    obtain ⟨b1, b2⟩ := abs_le.1 Perr
    rw [abs_of_pos (by zlin : 0 < P.val)]; constructor <;> zlin
  have r3 := h_range Pok.small v3.1 v3.2
  have half : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  have s1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |P.h.val * (2 : ℝ) ^ (-1 : ℤ)| := by
    rw [abs_mul, abs2, half]
    refine le_trans (le2 (show (-900 : ℤ) ≤ -3 by norm_num)) ?_
    rw [show (2 : ℝ) ^ (-3 : ℤ) = 1 / 2 / 2 * (1 / 2) by norm_num]
    zlin [r3.1]
  have s2 : |P.h.val * (2 : ℝ) ^ (-1 : ℤ)| ≤ (2 : ℝ) ^ (999 : ℤ) := by
    rw [abs_mul, abs2, half]
    refine le_trans ?_ (le2 (show (2 : ℤ) ≤ 999 by norm_num))
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
    zlin [r3.2]
  obtain ⟨rok, -, rerr⟩ := pscale_ok (M := M) Pok (n := -1) (by norm_num) (by norm_num) s1 s2
  rw [cosh_t]
  refine ⟨rok, hk1, ?_, by zlin, by zlin⟩
  set R := pscale M P (-1)
  have h3 := abs_sub_le R.val (P.val * (2 : ℝ) ^ (-1 : ℤ)) ((t1 + t2) / 2)
  have h4 : |P.val * (2 : ℝ) ^ (-1 : ℤ) - (t1 + t2) / 2| ≤ (2 : ℝ) ^ (-92 : ℤ) := by
    rw [half, show P.val * (1 / 2) - (t1 + t2) / 2 = (P.val - (t1 + t2)) * (1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    zlin [abs_nonneg (P.val - (t1 + t2))]
  have h5 : (2 : ℝ) ^ (-92 : ℤ) + (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := by
    have a1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-92 : ℤ) := le2 (by norm_num)
    have a2 : (2 : ℝ) ^ (-92 : ℤ) + (2 : ℝ) ^ (-92 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := by norm_num
    zlin
  have := eta_tiny
  zlin

theorem row_cosh (hE : TheoremE M) : RowCosh M := by
  intro x y lim hl
  have L746 := lit_n M 746 746 (by norm_num) (by norm_num)
  unfold o_cosh
  by_cases c0 : x = .nan
  · simp only [if_pos c0]
    exact ⟨fun h => absurd h accept_not_pass, fun _ fx => by rw [c0] at fx; exact fx.elim⟩
  simp only [if_neg c0]
  by_cases c1 : ¬ x.abs.le (lit M 746)
  · simp only [if_pos c1]
    refine ⟨fun h => absurd h accept_not_pass, fun h fx => ⟨accept_nf h, huge_le ?_⟩⟩
    rw [le_fin (isFin_abs_iff.2 fx) L746.1, val_abs, L746.2] at c1
    have h1 := huge_exp (a := |x.val|) (by zlin [not_le.1 c1])
    have h2 : (2 : ℝ) ^ (1025 : ℤ) = 2 * (2 : ℝ) ^ (1024 : ℤ) := by
      rw [show (1025 : ℤ) = 1 + 1024 by norm_num, ← mul2, zpow_one]
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|x.val|)
    zlin
  simp only [if_neg c1]
  push Not at c1
  obtain ⟨fa, s⟩ := abs_le_fin L746.1 c1
  rw [L746.2] at s
  obtain ⟨ok, hk, e, lo, hi⟩ := cosh_facts hE fa s
  set k := (ref_cosh M x).1
  set R := (ref_cosh M x).2
  refine ⟨fun h => ?_, fun h _ => ?_⟩
  · have r := rel68 e (by norm_num) lo
    have res := against_pass (M := M) (y := y) (t := Real.cosh x.val) hl ok.isFin ok.small (hk.trans (by norm_num))
      r.1 r.2 h
    rw [abs_of_pos (Real.cosh_pos _)] at res
    exact ⟨fa, res⟩
  · obtain ⟨-, a1, a2, a3⟩ := against_nf h
    have e90 : (2 : ℝ) ^ (-90 : ℤ) ≤ 1 / 100 := by norm_num
    obtain ⟨b1, b2⟩ := abs_le.1 e
    have Pv : 1 / 4 ≤ R.val := by zlin
    have Pa : |R.val| = R.val := abs_of_pos (by zlin)
    have Ph : 0 < R.h.val := by
      have h1 := (abs_le.1 (h_sub_val ok.small)).1
      have h2 := u_umul (abs_nonneg R.h.val)
      by_contra c
      push Not at c
      rw [abs_of_nonpos c] at h1 h2
      zlin
    have y0 : float64Zero.lt y := a2.2 ((lt_fin isFin_float64Zero ok.fh).2 (by rwa [val_float64Zero]))
    refine ⟨posInf_of a1 y0, ?_⟩
    have ha : R.h.abs.val = R.h.val := by rw [val_abs, abs_of_pos Ph]
    have Ph2 : R.h.val ≤ 3 := by
      have := h_le ok.small
      rw [abs_of_pos Ph, Pa] at this
      have := mul_le_mul (show 1 + 2 * u ≤ 11 / 10 by have := u_small; zlin)
        (show R.val ≤ 21 / 10 by zlin) (by zlin) (by norm_num)
      zlin
    have H := above_huge a3 (isFin_abs_iff.2 ok.fh) (by rw [ha]; exact Ph.le) (by rw [ha]; zlin)
      (le_trans (le_abs_self k) (hk.trans (by norm_num)))
    rw [ha] at H
    refine huge_from (w := Real.cosh x.val * (2 : ℝ) ^ (-k)) (k := k) H ?_ ?_
    · set w := Real.cosh x.val * (2 : ℝ) ^ (-k)
      have h1 := h_le ok.small
      rw [abs_of_pos Ph, Pa] at h1
      have h2 : R.val ≤ w * (1 + (2 : ℝ) ^ (-80 : ℤ)) := by
        have : (2 : ℝ) ^ (-90 : ℤ) ≤ 3 / 10 * (2 : ℝ) ^ (-80 : ℤ) := by norm_num
        have := mul_le_mul_of_nonneg_right (show 3 / 10 ≤ w by zlin) (pos2 (-80)).le
        zlin
      have h3 : (1 + 2 * u) * (1 + (2 : ℝ) ^ (-80 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 2 * u by have := u_nonneg; zlin)
      have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ w by zlin)
      zlin
    · rw [mul_assoc, mul2, show -k + k = 0 by ring, zpow_zero, mul_one]

/-! ### `log2` -/

lemma ex_spec {v : ℝ} (hv : v ≠ 0) :
    (2 : ℝ) ^ (Int.log 2 |v|) ≤ |v| ∧ |v| < (2 : ℝ) ^ (Int.log 2 |v| + 1) := by
  have h1 := Int.zpow_log_le_self (b := 2) (R := ℝ) (r := |v|) (by norm_num) (abs_pos.2 hv)
  have h2 := Int.lt_zpow_succ_log_self (b := 2) (R := ℝ) (by norm_num) |v|
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- The exponent of a double that is not 0. -/
lemma ex_range {x : Float64Val} (hx : x.IsFin) (h0 : x.val ≠ 0) :
    -1074 ≤ Int.log 2 |x.val| ∧ Int.log 2 |x.val| ≤ 1023 := by
  obtain ⟨h1, h2⟩ := ex_spec h0
  constructor
  · have h3 : (2 : ℝ) ^ (-1074 : ℤ) ≤ |x.val| := by
      by_contra c
      exact h0 (unb_eta (isFloat64Unbounded_val hx) (not_le.1 c))
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_le_of_lt h3 h2)
    omega
  · have h3 := lt_of_le_of_lt (h1.trans (abs_val_le_omegaMax hx)) omegaMax_lt_two_zpow
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega

lemma nan_not_lt (b : Float64Val) : ¬ Float64Val.nan.lt b := by cases b <;> exact fun h => h

/-- What the first tests of the three logarithms give. -/
lemma log_first {x : Float64Val} (c1 : ¬ (x = .nan ∨ x.lt float64Zero)) (c2 : ¬ feq x float64Zero)
    (c3 : x.IsFin) : 0 < x.val := by
  push Not at c1
  have h1 : ¬ x.val < 0 := fun h => c1.2 ((lt_fin c3 isFin_float64Zero).2 (by rwa [val_float64Zero]))
  have h2 : x.val ≠ 0 := fun h => c2 (feq_of c3 isFin_float64Zero (by rwa [val_float64Zero]))
  exact lt_of_le_of_ne (not_lt.1 h1) h2.symm

lemma log_nf {x y : Float64Val} (c1 : ¬ (x = .nan ∨ x.lt float64Zero)) (h : ¬ y.IsFin ∧ y.lt float64Zero)
    (c2 : feq x float64Zero) : (x.val = 0 ∧ y = .negInf) ∨ (x.val < 0 ∧ y = .nan) := by
  left
  refine ⟨by rw [(feq_fin isFin_float64Zero c2).2, val_float64Zero], ?_⟩
  obtain ⟨h1, h2⟩ := h
  cases y with
  | finite z hz => exact absurd trivial h1
  | posInf => exact absurd h2 (by simp [float64Zero, Float64Val.lt])
  | negInf => rfl
  | nan => exact absurd h2 (nan_not_lt _)

lemma neg_arg {x : Float64Val} (c : x = .nan ∨ x.lt float64Zero) (fx : x.IsFin) : x.val < 0 := by
  rcases c with c | c
  · rw [c] at fx; exact fx.elim
  · have := (lt_fin fx isFin_float64Zero).1 c
    rwa [val_float64Zero] at this

/-- The two ends of the interval are formed without an error: `n ± 2^-20` is a double. -/
lemma log2_end {n : ℤ} (h : |n| ≤ 2000) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    (s = -1 → (M.sub_rn (lit M (n : ℝ)) (fc_pow2 M (-20))).IsFin ∧
      (M.sub_rn (lit M (n : ℝ)) (fc_pow2 M (-20))).val = n - (2 : ℝ) ^ (-20 : ℤ)) ∧
    (s = 1 → (M.add_rn (lit M (n : ℝ)) (fc_pow2 M (-20))).IsFin ∧
      (M.add_rn (lit M (n : ℝ)) (fc_pow2 M (-20))).val = n + (2 : ℝ) ^ (-20 : ℤ)) := by
  have hn := abs_le.1 h
  obtain ⟨fl, vl⟩ := lit_n M (n : ℝ) n rfl (h.trans (by norm_num))
  obtain ⟨fp, vp⟩ := fc_pow2_exact (M := M) (n := -20) (by norm_num) (by norm_num)
  have d : IsFloat64 ((n * 2 ^ 20 + s : ℤ) * (2 : ℝ) ^ (-20 : ℤ)) :=
    isFloat64_dyadic (by rw [abs_le]; rcases hs with rfl | rfl <;> constructor <;> omega) (by norm_num) (by norm_num)
  have e : ((n * 2 ^ 20 + s : ℤ) : ℝ) * (2 : ℝ) ^ (-20 : ℤ) = n + s * (2 : ℝ) ^ (-20 : ℤ) := by
    push_cast; rw [add_mul, mul_assoc]; norm_num
  rw [e] at d
  constructor
  · rintro rfl
    have e' : (n : ℝ) + ((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (-20 : ℤ) = n - (2 : ℝ) ^ (-20 : ℤ) := by push_cast; ring
    rw [e'] at d
    have f := sub_fin (M := M) fl fp (by rw [vl, vp]; exact d.2)
    exact ⟨f, by rw [sub_rn_val M f, vl, vp]; exact rn_of_isFloat64 M d⟩
  · rintro rfl
    have e' : (n : ℝ) + ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-20 : ℤ) = n + (2 : ℝ) ^ (-20 : ℤ) := by push_cast; ring
    rw [e'] at d
    have f := add_fin (M := M) fl fp (by rw [vl, vp]; exact d.2)
    exact ⟨f, by rw [add_rn_val M f, vl, vp]; exact rn_of_isFloat64 M d⟩

theorem row_log2 : RowLog2 M := by
  intro x y
  unfold o_log2
  by_cases c1 : x = .nan ∨ x.lt float64Zero
  · simp only [if_pos c1]
    exact ⟨fun h => absurd h accept_not_pass, fun h fx => Or.inr ⟨neg_arg c1 fx, accept_nf h⟩⟩
  simp only [if_neg c1]
  by_cases c2 : feq x float64Zero
  · simp only [if_pos c2]
    exact ⟨fun h => absurd h accept_not_pass, fun h _ => log_nf c1 (accept_nf h) c2⟩
  simp only [if_neg c2]
  by_cases c3 : ¬ x.IsFin
  · simp only [if_pos c3]
    exact ⟨fun h => absurd h accept_not_pass, fun _ fx => absurd fx c3⟩
  simp only [if_neg c3]
  push Not at c3
  refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
  have x0 := log_first c1 c2 c3
  obtain ⟨⟨a, b⟩, -⟩ := exactly_pass h
  have ex : fc_ex x = Int.log 2 |x.val| := by unfold fc_ex; rw [if_neg x0.ne']
  have r := ex_range c3 x0.ne'
  obtain ⟨s1, s2⟩ := ex_spec x0.ne'
  rw [← ex, abs_of_pos x0] at s1 s2
  rw [← ex] at r
  set e := fc_ex x
  have l1 := log2_end (M := M) (n := e + 1 - 1) (by rw [abs_le]; constructor <;> omega) (-1) (Or.inl rfl)
  have l2 := log2_end (M := M) (n := e + 1) (by rw [abs_le]; constructor <;> omega) 1 (Or.inr rfl)
  have l1 := l1.1 rfl
  have l2 := l2.2 rfl
  have fy : y.IsFin := between l1.1 l2.1 a b
  rw [le_fin l1.1 fy, l1.2] at a
  rw [le_fin fy l2.1, l2.2] at b
  push_cast at a b
  refine ⟨c3, x0, fy, ?_⟩
  have L : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have m1 := Real.log_le_log (pos2 e) s1
  have m2 := Real.log_le_log x0 s2.le
  rw [Real.log_zpow] at m1 m2
  push_cast at m2
  have q1 : (e : ℝ) ≤ Real.logb 2 x.val := by
    unfold Real.logb; rw [le_div_iff₀ L]; exact m1
  have q2 : Real.logb 2 x.val ≤ (e : ℝ) + 1 := by
    unfold Real.logb; rw [div_le_iff₀ L]; exact m2
  rw [abs_le]; constructor <;> zlin

/-! ### `sin`, `cos` -/

lemma fwd_plain {y lim : Float64Val} {R : Pr} {t : ℝ} (hl : Lim lim) (ok : R.Ok)
    (ht : |R.val - t| ≤ (2 : ℝ) ^ (-68 : ℤ) * |t|) (t0 : t ≠ 0) (h : (judge (fc_forward M y R) lim).code = .pass) :
    y.IsFin ∧ Claim (judge (fc_forward M y R) lim).v lim |y.val - t| |t| := by
  obtain ⟨fy, fv, v0, vl, d⟩ := fwd_ref hl ok.isFin ok.small ht t0 h
  exact ⟨fy, mkClaim fv v0 vl d (abs_nonneg _) (le2 (by norm_num)) (le2 (by norm_num))⟩

lemma big20 : (lit M 1048576).IsFin ∧ (lit M 1048576).val = 1048576 :=
  lit_n M 1048576 1048576 (by norm_num) (by norm_num)

lemma small20 {x : Float64Val} (fx : x.IsFin) (c : ¬ (lit M 1048576).lt x.abs) : |x.val| ≤ 2 ^ 20 := by
  rw [lt_fin big20.1 (isFin_abs_iff.2 fx), big20.2, val_abs] at c
  exact (not_lt.1 c).trans (by norm_num)

theorem row_sin (hS : TheoremSC M) : RowSin M := by
  intro x y lim hl
  unfold o_sin
  by_cases c1 : ¬ x.IsFin
  · simp only [if_pos c1]
    exact ⟨fun h => absurd h accept_not_pass, fun _ => c1⟩
  simp only [if_neg c1]
  push Not at c1
  by_cases c2 : (lit M 1048576).lt x.abs
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  have s := small20 c1 c2
  by_cases c3 : feq x float64Zero
  · simp only [if_pos c3]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨a, b⟩ := exactly_pass h
    obtain ⟨fy, vy⟩ := feq_fin isFin_float64Zero a
    have x0 := (feq_fin isFin_float64Zero c3).2
    rw [val_float64Zero] at vy x0
    refine ⟨c1, fy, ?_⟩
    rw [b]
    exact claim_zero hl (by rw [vy, x0, Real.sin_zero, sub_self, abs_zero]) (abs_nonneg _)
  simp only [if_neg c3]
  by_cases c4 : ¬ y.IsFin
  · simp only [if_pos c4]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c4]
  cases e : fc_SC M x with
  | none => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | some p =>
    obtain ⟨S, C⟩ := p
    dsimp only
    refine ⟨fun h => ?_, fun h => absurd h judge_not_nf⟩
    obtain ⟨sok, -, -, -, rs, -, -, nz, -, -⟩ := hS x c1 s S C e
    have x0 : x.val ≠ 0 := fun h0 => c3 (feq_of c1 isFin_float64Zero (by rwa [val_float64Zero]))
    obtain ⟨fy, cl⟩ := fwd_plain hl sok rs (nz x0) h
    exact ⟨c1, fy, cl⟩

theorem row_cos (hS : TheoremSC M) : RowCos M := by
  intro x y lim hl
  unfold o_cos
  by_cases c1 : ¬ x.IsFin
  · simp only [if_pos c1]
    exact ⟨fun h => absurd h accept_not_pass, fun _ => c1⟩
  simp only [if_neg c1]
  push Not at c1
  by_cases c2 : (lit M 1048576).lt x.abs
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  have s := small20 c1 c2
  by_cases c4 : ¬ y.IsFin
  · simp only [if_pos c4]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c4]
  cases e : fc_SC M x with
  | none => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | some p =>
    obtain ⟨S, C⟩ := p
    dsimp only
    refine ⟨fun h => ?_, fun h => absurd h judge_not_nf⟩
    obtain ⟨-, cok, -, -, -, rc, -, -, nz, -⟩ := hS x c1 s S C e
    obtain ⟨fy, cl⟩ := fwd_plain hl cok rc nz h
    exact ⟨c1, fy, cl⟩

/-! ### A lower bound for the sine pair, from the kernel's formulas and its test (T)

`TheoremSC` gives only relative errors. The row `tan` uses Lemma M, which has an absolute part `2 η`; so it needs that
`sin x` is not of that size. This follows from the series and the test (T), without any constant `π`. -/

/-- A pair of literals with a number of size at most `κ`. -/
private lemma lit_pair (M : ArithModel) (a b : ℤ × ℤ) {κ : ℝ} (a1 : |a.1| ≤ 2 ^ 53 - 1) (a2 : -1074 ≤ a.2)
    (a3 : a.2 ≤ 971) (b1 : |b.1| ≤ 2 ^ 53 - 1) (b2 : -1074 ≤ b.2) (b3 : b.2 ≤ 971)
    (sm : |(b.1 : ℝ) * (2 : ℝ) ^ b.2| ≤ u * |(a.1 : ℝ) * (2 : ℝ) ^ a.2|)
    (k : |(a.1 : ℝ) * (2 : ℝ) ^ a.2 + (b.1 : ℝ) * (2 : ℝ) ^ b.2| ≤ κ) :
    (⟨dbl M a, dbl M b⟩ : Pr).Ok ∧ |(⟨dbl M a, dbl M b⟩ : Pr).val| ≤ κ := by
  obtain ⟨f1, v1⟩ := dbl_exact (M := M) a1 a2 a3
  obtain ⟨f2, v2⟩ := dbl_exact (M := M) b1 b2 b3
  refine ⟨⟨f1, f2, ?_⟩, ?_⟩
  · change |(dbl M b).val| ≤ u * |(dbl M a).val|
    rw [v1, v2]; exact sm
  · change |(dbl M a).val + (dbl M b).val| ≤ κ
    rw [v1, v2]; exact k

/-- `horner` with coefficients at most `κ`, at an argument below `0.67`: at most `4 κ`. -/
private lemma horner_le {κ : ℝ} {z : Pr} (κ0 : 1 / 100 ≤ κ) (κ1 : κ ≤ 1) (hz : z.Ok) (zv : |z.val| ≤ 67 / 100) :
    ∀ cs : List Pr, (∀ c ∈ cs, c.Ok ∧ |c.val| ≤ κ) → (horner M cs z).Ok ∧ |(horner M cs z).val| ≤ 4 * κ := by
  have big10 : (10 : ℝ) ≤ big := by
    have := le2 (show (4 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at this
    exact le_trans (by norm_num) this
  have zh : |z.h.val| ≤ 68 / 100 := by
    have h1 := h_le hz.small
    have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by have := u_small; zlin) zv (abs_nonneg _) (by norm_num)
    zlin
  have ch : ∀ c : Pr, c.Ok → |c.val| ≤ 4 → |c.h.val| ≤ 5 := by
    intro c ok h
    have h1 := h_le ok.small
    have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by have := u_small; zlin) h (abs_nonneg _) (by norm_num)
    zlin
  intro cs
  induction cs with
  | nil =>
    intro _
    refine ⟨Pr.ok_of isFin_float64Zero, ?_⟩
    change |float64Zero.val + float64Zero.val| ≤ 4 * κ
    rw [val_float64Zero, add_zero, abs_zero]; zlin
  | cons c cs ih =>
    intro h
    have hc := h c (List.mem_cons_self ..)
    cases cs with
    | nil => exact ⟨hc.1, hc.2.trans (by zlin)⟩
    | cons c' cs' =>
      obtain ⟨qok, qv⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      change (padd M c (pmul M z (horner M (c' :: cs') z))).Ok ∧
        |(padd M c (pmul M z (horner M (c' :: cs') z))).val| ≤ 4 * κ
      set q := horner M (c' :: cs') z
      have qh := ch q qok (qv.trans (by zlin))
      obtain ⟨mok, merr⟩ := pmul_ok (M := M) hz qok (by
        rw [abs_mul]
        have := mul_le_mul zh qh (abs_nonneg _) (by norm_num)
        zlin)
      set m := pmul M z q
      have zq : |z.val * q.val| ≤ 67 / 100 * (4 * κ) := by
        rw [abs_mul]; exact mul_le_mul zv qv (abs_nonneg _) (by norm_num)
      have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
      have eta : etaMin ≤ 1 / 10 ^ 7 := by
        refine le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -30 by norm_num)) (by norm_num))
      have mv : |m.val| ≤ 2.7 * κ := by
        have h1 := tri_diff m.val (z.val * q.val)
        have h2 := mul_le_mul u2 (zq.trans (show 67 / 100 * (4 * κ) ≤ 3 by zlin)) (abs_nonneg _) (by norm_num)
        zlin
      obtain ⟨ok, err⟩ := padd_ok (M := M) hc.1 mok ((ch c hc.1 (hc.2.trans (by zlin))).trans (by zlin))
        ((ch m mok (mv.trans (by zlin))).trans (by zlin))
      refine ⟨ok, ?_⟩
      have h1 := tri_diff (padd M c m).val (c.val + m.val)
      have h2 := abs_add_le c.val m.val
      have h3 : |c.val| + |m.val| ≤ 3.7 * κ := by zlin [hc.2]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * u ^ 2 by positivity)
      have h5 := mul_le_mul_of_nonneg_right u2 (show 0 ≤ κ by zlin)
      have := sq_nonneg u
      zlin

private lemma sin_coefs (M : ArithModel) : ∃ c0 cs, coefs M cSin = c0 :: cs ∧ c0.Ok ∧ c0.val = 1 ∧
    cs ≠ [] ∧ ∀ c ∈ cs, c.Ok ∧ |c.val| ≤ 17 / 100 := by
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩
  · exact (lit_pair M (1, 0) (0, 0) (κ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simp [u_nonneg]) (by norm_num)).1
  · change (dbl M (1, 0)).val + (dbl M (0, 0)).val = 1
    rw [(dbl_exact (M := M) (q := (1, 0)) (by norm_num) (by norm_num) (by norm_num)).2,
      (dbl_exact (M := M) (q := (0, 0)) (by norm_num) (by norm_num) (by norm_num)).2]
    norm_num
  · simp
  · intro c hc
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact lit_pair M _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold u; norm_num [abs_of_pos, abs_of_neg]) (by norm_num [abs_of_pos, abs_of_neg])

private lemma cos_coefs (M : ArithModel) : ∃ c0 c1 cs, coefs M cCos = c0 :: c1 :: cs ∧ c0.Ok ∧ c0.val = 1 ∧
    c1.Ok ∧ |c1.val| ≤ 1 / 2 ∧ cs ≠ [] ∧ ∀ c ∈ cs, c.Ok ∧ |c.val| ≤ 42 / 1000 := by
  refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lit_pair M (1, 0) (0, 0) (κ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simp [u_nonneg]) (by norm_num)).1
  · change (dbl M (1, 0)).val + (dbl M (0, 0)).val = 1
    rw [(dbl_exact (M := M) (q := (1, 0)) (by norm_num) (by norm_num) (by norm_num)).2,
      (dbl_exact (M := M) (q := (0, 0)) (by norm_num) (by norm_num) (by norm_num)).2]
    norm_num
  · exact (lit_pair M (-1, -1) (0, 0) (κ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by unfold u; norm_num) (by norm_num)).1
  · exact (lit_pair M (-1, -1) (0, 0) (κ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by unfold u; norm_num) (by norm_num)).2
  · simp
  · intro c hc
    simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact lit_pair M _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by unfold u; norm_num [abs_of_pos, abs_of_neg]) (by norm_num [abs_of_pos, abs_of_neg])

/-- Both series at a small argument that is not very small: the sine pair is at least `2^-905`, and the cosine pair
too. -/
private lemma series_both {r : Pr} (hr : r.Ok) (lo : (2 : ℝ) ^ (-900 : ℤ) ≤ |r.h.val|) (hi : |r.h.val| ≤ 81 / 100) :
    (2 : ℝ) ^ (-905 : ℤ) ≤ |(pmul M r (horner M (coefs M cSin) (pmul M r r))).val| ∧
    (2 : ℝ) ^ (-905 : ℤ) ≤ |(horner M (coefs M cCos) (pmul M r r)).val| := by
  have big10 : (10 : ℝ) ≤ big := by
    have := le2 (show (4 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at this
    exact le_trans (by norm_num) this
  have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
  have eta : etaMin ≤ 1 / 10 ^ 7 :=
    le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -30 by norm_num)) (by norm_num))
  have rv : |r.val| ≤ 811 / 1000 := by
    have h1 := val_le hr.small
    have := mul_le_mul (show 1 + u ≤ 1001 / 1000 by have := u_small; zlin) hi (abs_nonneg _) (by norm_num)
    zlin
  obtain ⟨zok, zerr⟩ := pmul_ok (M := M) hr hr (by
    rw [abs_mul]
    have := mul_le_mul hi hi (abs_nonneg _) (by norm_num)
    zlin)
  set z := pmul M r r
  have zv : |z.val| ≤ 67 / 100 := by
    have h1 := tri_diff z.val (r.val * r.val)
    have h2 : |r.val * r.val| ≤ 66 / 100 := by
      rw [abs_mul]
      have := mul_le_mul rv rv (abs_nonneg _) (by norm_num)
      zlin
    have h3 := mul_le_mul u2 h2 (abs_nonneg _) (by norm_num)
    zlin
  -- the sine series
  have vs : ∀ q : Pr, q.Ok → 1 / 2 ≤ q.val → q.val ≤ 3 →
      (2 : ℝ) ^ (-905 : ℤ) ≤ |(pmul M r q).val| := by
    intro q qok q1 q2
    have qa : |q.val| = q.val := abs_of_pos (by zlin)
    have qh : |q.h.val| ≤ 4 := by
      have h1 := h_le qok.small
      rw [qa] at h1
      have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by have := u_small; zlin) q2 (by zlin) (by norm_num)
      zlin
    obtain ⟨-, serr⟩ := pmul_ok (M := M) hr qok (by
      rw [abs_mul]
      have := mul_le_mul hi qh (abs_nonneg _) (by norm_num)
      zlin)
    have rl : (2 : ℝ) ^ (-901 : ℤ) ≤ |r.val| := by
      have h1 := h_le hr.small
      have h2 : |r.h.val| ≤ 2 * |r.val| :=
        h1.trans (mul_le_mul_of_nonneg_right (by have := u_small; zlin) (abs_nonneg _))
      have h3 : (2 : ℝ) ^ (-900 : ℤ) = 2 * (2 : ℝ) ^ (-901 : ℤ) := by
        rw [show (-900 : ℤ) = 1 + -901 by norm_num, ← mul2, zpow_one]
      zlin
    have pl : |r.val| / 2 ≤ |r.val * q.val| := by
      rw [abs_mul, qa]
      have := mul_le_mul_of_nonneg_left q1 (abs_nonneg r.val)
      zlin
    have h4 := tri_diff (r.val * q.val) (pmul M r q).val
    rw [abs_sub_comm] at h4
    have h5 := mul_le_mul_of_nonneg_right u2 (abs_nonneg (r.val * q.val))
    have e2 : 2 * etaMin ≤ (2 : ℝ) ^ (-905 : ℤ) := by
      have : (2 : ℝ) * etaMin = (2 : ℝ) ^ (-1073 : ℤ) := by
        rw [etaMin_eq, show (-1073 : ℤ) = 1 + -1074 by norm_num, ← mul2, zpow_one]
      rw [this]; exact le2 (by norm_num)
    have e3 : (2 : ℝ) ^ (-901 : ℤ) = 16 * (2 : ℝ) ^ (-905 : ℤ) := by
      rw [show (-901 : ℤ) = 4 + -905 by norm_num, ← mul2, show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num]
    have := (pos2 (-905)).le
    have := abs_nonneg (r.val * q.val)
    zlin
  constructor
  · obtain ⟨c0, cs, e, c0ok, c0v, ne, h⟩ := sin_coefs M
    rw [e]
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨qok, qv⟩ := horner_le (M := M) (κ := 17 / 100) (by norm_num) (by norm_num) zok zv (d :: ds) h
    change _ ≤ |(pmul M r (padd M c0 (pmul M z (horner M (d :: ds) z)))).val|
    set q := horner M (d :: ds) z
    have qh : |q.h.val| ≤ 1 := by
      have h1 := h_le qok.small
      have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by have := u_small; zlin) qv (abs_nonneg _) (by norm_num)
      zlin
    obtain ⟨mok, merr⟩ := pmul_ok (M := M) zok qok (by
      rw [abs_mul]
      have zh : |z.h.val| ≤ 1 := by
        have h1 := h_le zok.small
        have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by have := u_small; zlin) zv (abs_nonneg _) (by norm_num)
        zlin
      have := mul_le_mul zh qh (abs_nonneg _) (by norm_num)
      zlin)
    set m := pmul M z q
    have mv : |m.val| ≤ 46 / 100 := by
      have h1 := tri_diff m.val (z.val * q.val)
      have h2 : |z.val * q.val| ≤ 67 / 100 * (68 / 100) := by
        rw [abs_mul]; exact mul_le_mul zv (qv.trans (by norm_num)) (abs_nonneg _) (by norm_num)
      have h3 := mul_le_mul u2 (h2.trans (show (67 : ℝ) / 100 * (68 / 100) ≤ 1 by norm_num)) (abs_nonneg _)
        (by norm_num)
      zlin
    have ch : |c0.h.val| ≤ 2 := by
      have h1 := h_le c0ok.small
      rw [c0v, abs_one, mul_one] at h1
      have := u_small; zlin
    have mh : |m.h.val| ≤ 1 := by
      have h1 := h_le mok.small
      have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by have := u_small; zlin) mv (abs_nonneg _) (by norm_num)
      zlin
    obtain ⟨ok, err⟩ := padd_ok (M := M) c0ok mok (ch.trans (by zlin)) (mh.trans (by zlin))
    rw [c0v, abs_one] at err
    have h1 := (abs_le.1 err).1
    have h2 := (abs_le.1 err).2
    have h3 := (abs_le.1 mv).1
    have h4 := (abs_le.1 mv).2
    have h5 := mul_le_mul_of_nonneg_left (show 1 + |m.val| ≤ 2 by zlin) (show 0 ≤ 4 * u ^ 2 by positivity)
    exact vs _ ok (by zlin) (by zlin)
  · obtain ⟨c0, c1, cs, e, c0ok, c0v, c1ok, c1v, ne, h⟩ := cos_coefs M
    rw [e]
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil ne
    have h2' : ∀ c ∈ c1 :: d :: ds, c.Ok ∧ |c.val| ≤ 1 / 2 := by
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨c1ok, c1v⟩
      · exact ⟨(h c hc).1, (h c hc).2.trans (by norm_num)⟩
    obtain ⟨qok, qv⟩ := horner_le (M := M) (κ := 42 / 1000) (by norm_num) (by norm_num) zok zv (d :: ds) h
    change _ ≤ |(padd M c0 (pmul M z (padd M c1 (pmul M z (horner M (d :: ds) z))))).val|
    set q := horner M (d :: ds) z
    have hh : ∀ p : Pr, p.Ok → |p.val| ≤ 1 → |p.h.val| ≤ 2 := by
      intro p ok h
      have h1 := h_le ok.small
      have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by have := u_small; zlin) h (abs_nonneg _) (by norm_num)
      zlin
    have step : ∀ (c p : Pr) (b : ℝ), c.Ok → |c.val| ≤ 1 → p.Ok → |p.val| ≤ b → b ≤ 1 →
        (padd M c (pmul M z p)).Ok ∧ |(padd M c (pmul M z p)).val - c.val| ≤ 67 / 100 * b + 1 / 10 ^ 5 := by
      intro c p b cok cv pok pv b1
      have b0 : 0 ≤ b := (abs_nonneg _).trans pv
      obtain ⟨mok, merr⟩ := pmul_ok (M := M) zok pok (by
        rw [abs_mul]
        have := mul_le_mul (hh z zok (zv.trans (by norm_num))) (hh p pok (pv.trans b1)) (abs_nonneg _) (by norm_num)
        zlin)
      set m := pmul M z p
      have zp : |z.val * p.val| ≤ 67 / 100 * b := by
        rw [abs_mul]; exact mul_le_mul zv pv (abs_nonneg _) (by norm_num)
      have mv : |m.val| ≤ 67 / 100 * b + 1 / 10 ^ 6 := by
        have h1 := tri_diff m.val (z.val * p.val)
        have h3 := mul_le_mul u2 (zp.trans (show 67 / 100 * b ≤ 1 by zlin)) (abs_nonneg _) (by norm_num)
        zlin
      obtain ⟨ok, err⟩ := padd_ok (M := M) cok mok ((hh c cok cv).trans (by zlin))
        ((hh m mok (mv.trans (by zlin))).trans (by zlin))
      refine ⟨ok, ?_⟩
      have h1 := abs_sub_le (padd M c m).val (c.val + m.val) c.val
      rw [add_sub_cancel_left] at h1
      have h5 := mul_le_mul_of_nonneg_left (show |c.val| + |m.val| ≤ 3 by zlin)
        (show 0 ≤ 4 * u ^ 2 by positivity)
      zlin
    obtain ⟨ok1, e1⟩ := step c1 q (4 * (42 / 1000)) c1ok (c1v.trans (by norm_num)) qok qv (by norm_num)
    set q1 := padd M c1 (pmul M z q)
    have q1v : |q1.val| ≤ 62 / 100 := by
      have := tri_diff q1.val c1.val
      zlin
    obtain ⟨-, e0⟩ := step c0 q1 (62 / 100) c0ok (by rw [c0v, abs_one]) ok1 q1v (by norm_num)
    rw [c0v] at e0
    have := (abs_le.1 e0).1
    refine le_trans (le_trans (le2 (show (-905 : ℤ) ≤ -2 by norm_num)) (show (2 : ℝ) ^ (-2 : ℤ) ≤ 1 / 4 by norm_num)) (le_trans ?_ (le_abs_self _))
    zlin

private lemma rint_small (M : ArithModel) {x : Float64Val} (hx : x.IsFin) (h : |x.val| ≤ 2 ^ 20) :
    (M.mul_rn x (dbl M INV_PIO2)).IsFin ∧ (rint M (M.mul_rn x (dbl M INV_PIO2))).IsFin ∧
    |(rint M (M.mul_rn x (dbl M INV_PIO2))).val - x.val * (dbl M INV_PIO2).val| ≤ 5001 / 10000 ∧
    |(rint M (M.mul_rn x (dbl M INV_PIO2))).val| ≤ 2 ^ 20 := by
  obtain ⟨fc, vc⟩ := dbl_exact (M := M) (q := INV_PIO2) (by norm_num [INV_PIO2]) (by norm_num [INV_PIO2])
    (by norm_num [INV_PIO2])
  have c : (dbl M INV_PIO2).val = 5734161139222659 / 2 ^ 53 := by
    rw [vc]; norm_num [INV_PIO2]
  have c0 : 0 ≤ (dbl M INV_PIO2).val := by rw [c]; positivity
  have c1 : (dbl M INV_PIO2).val ≤ 64 / 100 := by rw [c]; norm_num
  have p : |x.val * (dbl M INV_PIO2).val| ≤ 2 ^ 20 * (64 / 100) := by
    rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul h c1 c0 (by positivity)
  have fm : (M.mul_rn x (dbl M INV_PIO2)).IsFin :=
    mul_fin hx fc (p.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))
  have em := mul_rn_abs_err M fm
  set m := M.mul_rn x (dbl M INV_PIO2)
  have e1 : |m.val - x.val * (dbl M INV_PIO2).val| ≤ 1 / 10000 := by
    have h1 := mul_le_mul u_small p (abs_nonneg _) (by norm_num)
    have h2 := eta_le_one
    have h3 : etaMin ≤ 1 / 100000 :=
      le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -20 by norm_num)) (by norm_num))
    have h4 : (1 : ℝ) / 10 ^ 15 * (2 ^ 20 * (64 / 100)) ≤ 1 / 100000 := by norm_num
    zlin
  have mb : |m.val| ≤ 2 ^ 52 := by
    have := tri_diff m.val (x.val * (dbl M INV_PIO2).val)
    zlin
  obtain ⟨fn, vn, rn_, near⟩ := rint_spec (M := M) fm mb
  have d : |(rint M m).val - x.val * (dbl M INV_PIO2).val| ≤ 5001 / 10000 := by
    rw [vn]
    have h1 := abs_sub_le ((toInt (rint M m) : ℤ) : ℝ) m.val (x.val * (dbl M INV_PIO2).val)
    rw [abs_sub_comm _ m.val] at h1
    zlin
  refine ⟨fm, fn, d, ?_⟩
  -- a whole number
  have h1 := tri_diff (rint M m).val (x.val * (dbl M INV_PIO2).val)
  have h2 : |(rint M m).val| < 2 ^ 20 := by zlin
  exact h2.le

/-- The pair `r` of the reduction is at most `0.81`. -/
private lemma red_small (M : ArithModel) {x n : Float64Val} (hx : x.IsFin) (xs : |x.val| ≤ 2 ^ 20) (hn : n.IsFin)
    (near : |n.val - x.val * (dbl M INV_PIO2).val| ≤ 5001 / 10000) (ns : |n.val| ≤ 2 ^ 20) :
    let s1 := M.sub_rn x (M.mul_rn n (dbl M PIO2_1))
    let a := fc_sum M s1 (M.mul_rn n (dbl M PIO2_2)).neg
    let b := fc_sum M a.h (M.mul_rn n (dbl M PIO2_3)).neg
    let r := fc_sum M b.h (M.sub_rn (M.add_rn a.l b.l) (M.mul_rn n (dbl M PIO2_4)))
    r.Ok ∧ |r.h.val| ≤ 81 / 100 := by
  intro s1 a b r
  have cst : ∀ q : ℤ × ℤ, |q.1| ≤ 2 ^ 53 - 1 → -1074 ≤ q.2 → q.2 ≤ 971 → 0 ≤ (q.1 : ℝ) * (2 : ℝ) ^ q.2 →
      (q.1 : ℝ) * (2 : ℝ) ^ q.2 ≤ 2 →
      (M.mul_rn n (dbl M q)).IsFin ∧ |(M.mul_rn n (dbl M q)).val - n.val * ((q.1 : ℝ) * (2 : ℝ) ^ q.2)| ≤ 1 / 10 ^ 8 ∧
      |(M.mul_rn n (dbl M q)).val| ≤ 2 ^ 22 := by
    intro q a1 a2 a3 q0 q2
    obtain ⟨fc, vc⟩ := dbl_exact (M := M) a1 a2 a3
    have p : |n.val * ((q.1 : ℝ) * (2 : ℝ) ^ q.2)| ≤ 2 ^ 20 * 2 := by
      rw [abs_mul, abs_of_nonneg q0]; exact mul_le_mul ns q2 q0 (by positivity)
    have fm : (M.mul_rn n (dbl M q)).IsFin :=
      mul_fin hn fc (by rw [vc]; exact p.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))
    have em := mul_rn_abs_err M fm
    rw [vc] at em
    have e1 : |(M.mul_rn n (dbl M q)).val - n.val * ((q.1 : ℝ) * (2 : ℝ) ^ q.2)| ≤ 1 / 10 ^ 8 := by
      have h1 := mul_le_mul u_small p (abs_nonneg _) (by norm_num)
      have h3 : etaMin ≤ 1 / 10 ^ 10 :=
        le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -40 by norm_num)) (by norm_num))
      have h4 : (1 : ℝ) / 10 ^ 15 * (2 ^ 20 * 2) ≤ 1 / 10 ^ 8 - 1 / 10 ^ 9 := by norm_num
      zlin
    refine ⟨fm, e1, ?_⟩
    have := tri_diff (M.mul_rn n (dbl M q)).val (n.val * ((q.1 : ℝ) * (2 : ℝ) ^ q.2))
    zlin
  obtain ⟨f1, e1, b1⟩ := cst PIO2_1 (by norm_num [PIO2_1]) (by norm_num [PIO2_1]) (by norm_num [PIO2_1])
    (by norm_num [PIO2_1]) (by norm_num [PIO2_1])
  obtain ⟨f2, e2, b2⟩ := cst PIO2_2 (by norm_num [PIO2_2]) (by norm_num [PIO2_2]) (by norm_num [PIO2_2])
    (by norm_num [PIO2_2]) (by norm_num [PIO2_2])
  obtain ⟨f3, e3, b3⟩ := cst PIO2_3 (by norm_num [PIO2_3]) (by norm_num [PIO2_3]) (by norm_num [PIO2_3])
    (by norm_num [PIO2_3]) (by norm_num [PIO2_3])
  obtain ⟨f4, e4, b4⟩ := cst PIO2_4 (by norm_num [PIO2_4]) (by norm_num [PIO2_4]) (by norm_num [PIO2_4])
    (by norm_num [PIO2_4]) (by norm_num [PIO2_4])
  have big30 : (2 : ℝ) ^ 30 ≤ omegaMax := le_trans (by norm_num) ten_pow_100_le_omegaMax
  have om : (2 : ℝ) ^ 30 < omegaMax := lt_of_lt_of_le (by norm_num) ten_pow_100_le_omegaMax
  set m1 := M.mul_rn n (dbl M PIO2_1) with hm1
  set m2 := M.mul_rn n (dbl M PIO2_2) with hm2
  set m3 := M.mul_rn n (dbl M PIO2_3) with hm3
  set m4 := M.mul_rn n (dbl M PIO2_4) with hm4
  -- sizes of the constants
  set P1 := (PIO2_1.1 : ℝ) * (2 : ℝ) ^ PIO2_1.2 with hP1
  set P2 := (PIO2_2.1 : ℝ) * (2 : ℝ) ^ PIO2_2.2 with hP2
  set P3 := (PIO2_3.1 : ℝ) * (2 : ℝ) ^ PIO2_3.2 with hP3
  set P4 := (PIO2_4.1 : ℝ) * (2 : ℝ) ^ PIO2_4.2 with hP4
  have P2b : |P2| ≤ 1 / 10 ^ 9 := by rw [hP2]; norm_num [PIO2_2, abs_of_pos]
  have P3b : |P3| ≤ 1 / 10 ^ 9 := by rw [hP3]; norm_num [PIO2_3, abs_of_pos]
  have P4b : |P4| ≤ 1 / 10 ^ 9 := by rw [hP4]; norm_num [PIO2_4, abs_of_pos]
  have nP : ∀ P : ℝ, |P| ≤ 1 / 10 ^ 9 → |n.val * P| ≤ 2 / 1000 := by
    intro P hP
    rw [abs_mul]
    refine (mul_le_mul ns hP (abs_nonneg _) (by positivity)).trans (by norm_num)
  have m2s : |m2.val| ≤ 3 / 1000 := by
    have := tri_diff m2.val (n.val * P2); have := nP P2 P2b; zlin
  have m3s : |m3.val| ≤ 3 / 1000 := by
    have := tri_diff m3.val (n.val * P3); have := nP P3 P3b; zlin
  have m4s : |m4.val| ≤ 3 / 1000 := by
    have := tri_diff m4.val (n.val * P4); have := nP P4 P4b; zlin
  have xs' : |x.val| ≤ 1048576 := xs.trans (by norm_num)
  have fs1 : s1.IsFin := sub_fin hx f1 (by
    have h1 := tri_sub x.val m1.val
    refine h1.trans (le_trans ?_ big30)
    norm_num at b1 xs' ⊢; zlin)
  have es1 := sub_rn_rel_err M fs1
  -- `x - n P1` is below `0.79`
  have d1 : |x.val - n.val * P1| ≤ 787 / 1000 := by
    have c : (dbl M INV_PIO2).val = (INV_PIO2.1 : ℝ) * (2 : ℝ) ^ INV_PIO2.2 :=
      (dbl_exact (M := M) (q := INV_PIO2) (by norm_num [INV_PIO2]) (by norm_num [INV_PIO2])
        (by norm_num [INV_PIO2])).2
    set c0 := (dbl M INV_PIO2).val
    have k1 : |1 - c0 * P1| ≤ 1 / 10 ^ 9 := by
      rw [c, hP1, abs_le]; norm_num [INV_PIO2, PIO2_1]
    have k2 : |P1| ≤ 15708 / 10000 := by rw [hP1]; norm_num [PIO2_1, abs_of_pos]
    have e : x.val - n.val * P1 = x.val * (1 - c0 * P1) - (n.val - x.val * c0) * P1 := by ring
    rw [e]
    refine (tri_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul xs' k1 (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul near k2 (abs_nonneg _) (by norm_num)
    have h3 : (1048576 : ℝ) * (1 / 10 ^ 9) + 5001 / 10000 * (15708 / 10000) ≤ 787 / 1000 := by norm_num
    zlin
  have d1' : |x.val - m1.val| ≤ 788 / 1000 := by
    have h1 := abs_sub_le x.val (n.val * P1) m1.val
    rw [abs_sub_comm (n.val * P1)] at h1
    zlin
  have s1s : |s1.val| ≤ 789 / 1000 := by
    have h1 := tri_diff s1.val (x.val - m1.val)
    have h2 := mul_le_mul u_small (d1'.trans (show (788 : ℝ) / 1000 ≤ 1 by norm_num)) (abs_nonneg _) (by norm_num)
    norm_num at h2
    zlin
  have vn2 : m2.neg.val = -m2.val := val_neg _
  have vn3 : m3.neg.val = -m3.val := val_neg _
  have le1 : (1 : ℝ) ≤ omegaMax := one_le_omegaMax
  have lt2 : (2 : ℝ) ^ 29 < omegaMax := lt_of_lt_of_le (by norm_num) ten_pow_100_le_omegaMax
  have sm : ∀ t : ℝ, t ≤ 2 → t ≤ omegaMax := fun t h => h.trans two_le_omegaMax
  have sm' : ∀ t : ℝ, t ≤ 2 → t < omegaMax := fun t h => lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) ten_pow_100_le_omegaMax)
  obtain ⟨aok, av⟩ := fc_sum_ok (M := M) fs1 (isFin_neg_iff.2 f2)
    (sm _ (by rw [vn2]; have := abs_add_le s1.val (-m2.val); rw [abs_neg] at this; zlin))
    (sm' _ (by rw [vn2, abs_neg]; zlin))
  change a.Ok at aok
  change a.val = s1.val + m2.neg.val at av
  rw [vn2] at av
  have av' : |a.val| ≤ 793 / 1000 := by
    rw [av]; have := abs_add_le s1.val (-m2.val); rw [abs_neg] at this; zlin
  have ah : |a.h.val| ≤ 794 / 1000 := by
    have h1 := h_le aok.small
    have := mul_le_mul (show 1 + 2 * u ≤ 10001 / 10000 by have := u_small; zlin) av' (abs_nonneg _) (by norm_num)
    zlin
  have al : |a.l.val| ≤ 1 / 1000 := by
    refine aok.small.trans ?_
    have := mul_le_mul u_small (ah.trans (show (794 : ℝ) / 1000 ≤ 1 by norm_num)) (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; zlin
  obtain ⟨bok, bv⟩ := fc_sum_ok (M := M) aok.fh (isFin_neg_iff.2 f3)
    (sm _ (by rw [vn3]; have := abs_add_le a.h.val (-m3.val); rw [abs_neg] at this; zlin))
    (sm' _ (by rw [vn3, abs_neg]; zlin))
  change b.Ok at bok
  change b.val = a.h.val + m3.neg.val at bv
  rw [vn3] at bv
  have bv' : |b.val| ≤ 798 / 1000 := by
    rw [bv]; have := abs_add_le a.h.val (-m3.val); rw [abs_neg] at this; zlin
  have bh : |b.h.val| ≤ 799 / 1000 := by
    have h1 := h_le bok.small
    have := mul_le_mul (show 1 + 2 * u ≤ 10001 / 10000 by have := u_small; zlin) bv' (abs_nonneg _) (by norm_num)
    zlin
  have bl : |b.l.val| ≤ 1 / 1000 := by
    refine bok.small.trans ?_
    have := mul_le_mul u_small (bh.trans (show (799 : ℝ) / 1000 ≤ 1 by norm_num)) (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; zlin
  have alb : |a.l.val + b.l.val| ≤ 2 / 1000 := (abs_add_le _ _).trans (by zlin)
  have ft : (M.add_rn a.l b.l).IsFin := add_fin aok.fl bok.fl (sm _ (by zlin))
  have et := add_rn_rel_err M ft
  set t := M.add_rn a.l b.l
  have ts : |t.val| ≤ 3 / 1000 := by
    have h1 := tri_diff t.val (a.l.val + b.l.val)
    have h2 := mul_le_mul u_small (alb.trans (show (2 : ℝ) / 1000 ≤ 1 by norm_num)) (abs_nonneg _) (by norm_num)
    norm_num at h2
    zlin
  have tm : |t.val - m4.val| ≤ 6 / 1000 := (tri_sub _ _).trans (by zlin)
  have fw : (M.sub_rn t m4).IsFin := sub_fin ft f4 (sm _ (by zlin))
  have ew := sub_rn_rel_err M fw
  set w := M.sub_rn t m4
  have ws : |w.val| ≤ 7 / 1000 := by
    have h1 := tri_diff w.val (t.val - m4.val)
    have h2 := mul_le_mul u_small (tm.trans (show (6 : ℝ) / 1000 ≤ 1 by norm_num)) (abs_nonneg _) (by norm_num)
    norm_num at h2
    zlin
  obtain ⟨rok, rv⟩ := fc_sum_ok (M := M) bok.fh fw
    (sm _ (by have := abs_add_le b.h.val w.val; zlin)) (sm' _ (by zlin))
  refine ⟨rok, ?_⟩
  change r.Ok at rok
  change r.val = b.h.val + w.val at rv
  have rv' : |r.val| ≤ 806 / 1000 := by rw [rv]; have := abs_add_le b.h.val w.val; zlin
  have h1 := h_le rok.small
  have := mul_le_mul (show 1 + 2 * u ≤ 10001 / 10000 by have := u_small; zlin) rv' (abs_nonneg _) (by norm_num)
  zlin

/-- For `|x| ≥ 2^-900` the sine pair is not tiny. -/
private lemma S_lower (M : ArithModel) {x : Float64Val} (hx : x.IsFin) (xs : |x.val| ≤ 2 ^ 20)
    (lo : (2 : ℝ) ^ (-900 : ℤ) ≤ |x.val|) {S C : Pr} (h : fc_SC M x = some (S, C)) :
    (2 : ℝ) ^ (-905 : ℤ) ≤ |S.val| := by
  unfold fc_SC at h
  have w32 := fc_pow2_exact (M := M) (n := -32) (by norm_num) (by norm_num)
  by_cases c1 : x.abs.lt (fc_pow2 M (-32))
  · rw [if_pos c1] at h
    dsimp only at h
    rw [lt_fin (isFin_abs_iff.2 hx) w32.1, val_abs, w32.2] at c1
    have x1 : |x.val| ≤ 1 / 10 ^ 9 := c1.le.trans (by norm_num)
    replace h := Option.some.inj h
    have hS := congrArg Prod.fst h
    dsimp only at hS
    set q := M.mul_rn x x with hq
    set e := M.div_rn (M.mul_rn q x).neg (lit M 6) with he
    -- the second term is small beside `x`
    have l6 := lit_n M 6 6 (by norm_num) (by norm_num)
    have big2 := two_le_omegaMax
    have eta : etaMin ≤ 1 / 10 ^ 9 :=
      le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -30 by norm_num)) (by norm_num))
    have x0 := abs_nonneg x.val
    have fq : q.IsFin := mul_fin hx hx (by
      rw [abs_mul]; have := mul_le_mul x1 x1 x0 (by norm_num); zlin)
    have qs : |q.val| ≤ 1 / 10 ^ 8 := by
      have em := mul_rn_abs_err M fq
      rw [← hq] at em
      have h1 : |x.val * x.val| ≤ 1 / 10 ^ 18 := by
        rw [abs_mul]; have := mul_le_mul x1 x1 x0 (by norm_num); zlin
      have h2 := tri_diff q.val (x.val * x.val)
      have h3 := mul_le_mul u_small h1 (abs_nonneg _) (by norm_num)
      zlin
    have qx : |q.val * x.val| ≤ |x.val| / 10 ^ 8 := by
      rw [abs_mul]; have := mul_le_mul_of_nonneg_right qs x0; zlin
    have fqx : (M.mul_rn q x).IsFin := mul_fin fq hx (qx.trans (by norm_num at x1; zlin))
    have qxs : |(M.mul_rn q x).val| ≤ |x.val| / 10 ^ 7 := by
      have em := mul_rn_abs_err M fqx
      have h2 := tri_diff (M.mul_rn q x).val (q.val * x.val)
      have h3 := mul_le_mul_of_nonneg_left qx u_nonneg
      have h4 := u_umul x0
      have h5 : etaMin ≤ |x.val| / 10 ^ 9 := by
        have a1 : etaMin ≤ (2 : ℝ) ^ (-900 : ℤ) / 10 ^ 9 := by
          have b1 : etaMin ≤ (2 : ℝ) ^ (-930 : ℤ) := le2 (by norm_num)
          have b2 : (2 : ℝ) ^ (-930 : ℤ) = (2 : ℝ) ^ (-900 : ℤ) * (2 : ℝ) ^ (-30 : ℤ) := by
            rw [mul2]; norm_num only
          have b3 : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
          have b4 := mul_le_mul_of_nonneg_left b3 (pos2 (-900)).le
          zlin
        zlin
      zlin
    have v6 : (lit M 6).val = 6 := l6.2
    have dd : |(M.mul_rn q x).neg.val / (lit M 6).val| ≤ |x.val| / 10 ^ 7 := by
      rw [val_neg, v6, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)]
      zlin
    have fe : e.IsFin := div_fin (isFin_neg_iff.2 fqx) l6.1 (by rw [v6]; norm_num)
      (dd.trans (by norm_num at x1; zlin))
    have es : |e.val| ≤ |x.val| / 10 ^ 6 := by
      have em := div_err (isFin_neg_iff.2 fqx) l6.1 fe
      rw [← he] at em
      have h2 := tri_diff e.val ((M.mul_rn q x).neg.val / (lit M 6).val)
      have h3 := mul_le_mul_of_nonneg_left dd u_nonneg
      have h4 := u_umul x0
      have h5 : etaMin ≤ |x.val| / 10 ^ 9 := by
        have a1 : etaMin ≤ (2 : ℝ) ^ (-900 : ℤ) / 10 ^ 9 := by
          have b1 : etaMin ≤ (2 : ℝ) ^ (-930 : ℤ) := le2 (by norm_num)
          have b2 : (2 : ℝ) ^ (-930 : ℤ) = (2 : ℝ) ^ (-900 : ℤ) * (2 : ℝ) ^ (-30 : ℤ) := by
            rw [mul2]; norm_num only
          have b3 : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
          have b4 := mul_le_mul_of_nonneg_left b3 (pos2 (-900)).le
          zlin
        zlin
      zlin
    obtain ⟨-, sv⟩ := fc_sum_ok (M := M) hx fe
      (by have := abs_add_le x.val e.val; norm_num at x1; zlin)
      (by have := omegaMax_pos; norm_num at x1; zlin)
    rw [← hS, sv]
    have h1 := tri_diff x.val (x.val + e.val)
    rw [show x.val - (x.val + e.val) = -e.val by ring, abs_neg] at h1
    have h2 : (2 : ℝ) ^ (-900 : ℤ) = 32 * (2 : ℝ) ^ (-905 : ℤ) := by
      rw [show (-900 : ℤ) = 5 + -905 by norm_num, ← mul2, show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
    have := (pos2 (-905)).le
    zlin
  rw [if_neg c1] at h
  dsimp only at h
  obtain ⟨-, fn, near, ns⟩ := rint_small M hx xs
  set n := rint M (M.mul_rn x (dbl M INV_PIO2)) with hn
  by_cases c2 : feq n float64Zero
  · rw [if_pos c2] at h
    have n0 := (feq_fin isFin_float64Zero c2).2
    rw [val_float64Zero] at n0
    have t0 : toInt n = 0 := by unfold toInt; rw [n0, Int.floor_zero]
    rw [t0] at h
    replace h := Option.some.inj h
    have hS := congrArg Prod.fst h
    have q0 : ((0 : ℤ) % 4 + 4) % 4 = 0 := by norm_num
    unfold fc_SC_series at hS
    simp only [q0, ↓reduceIte] at hS
    have xs1 : |x.val| ≤ 81 / 100 := by
      rw [n0, zero_sub, abs_neg, abs_mul] at near
      have c : (dbl M INV_PIO2).val = 5734161139222659 / 2 ^ 53 := by
        rw [(dbl_exact (M := M) (q := INV_PIO2) (by norm_num [INV_PIO2]) (by norm_num [INV_PIO2])
          (by norm_num [INV_PIO2])).2]
        norm_num [INV_PIO2]
      rw [c, abs_of_nonneg (show (0 : ℝ) ≤ 5734161139222659 / 2 ^ 53 by positivity)] at near
      have : (63 : ℝ) / 100 ≤ 5734161139222659 / 2 ^ 53 := by norm_num
      have := mul_le_mul_of_nonneg_left this (abs_nonneg x.val)
      zlin
    rw [← hS]
    exact (series_both (M := M) (Pr.ok_of hx) lo xs1).1
  · rw [if_neg c2] at h
    have red := red_small M hx xs fn near ns
    dsimp only at red
    set r := fc_sum M (fc_sum M (fc_sum M (M.sub_rn x (M.mul_rn n (dbl M PIO2_1)))
      (M.mul_rn n (dbl M PIO2_2)).neg).h (M.mul_rn n (dbl M PIO2_3)).neg).h
      (M.sub_rn (M.add_rn (fc_sum M (M.sub_rn x (M.mul_rn n (dbl M PIO2_1))) (M.mul_rn n (dbl M PIO2_2)).neg).l
        (fc_sum M (fc_sum M (M.sub_rn x (M.mul_rn n (dbl M PIO2_1))) (M.mul_rn n (dbl M PIO2_2)).neg).h
          (M.mul_rn n (dbl M PIO2_3)).neg).l) (M.mul_rn n (dbl M PIO2_4))) with hr
    obtain ⟨rok, rs⟩ := red
    by_cases c3 : r.h.abs.lt (fc_pow2 M (-61))
    · rw [if_pos c3] at h; cases h
    rw [if_neg c3] at h
    replace h := Option.some.inj h
    have w61 := fc_pow2_exact (M := M) (n := -61) (by norm_num) (by norm_num)
    rw [lt_fin (isFin_abs_iff.2 rok.fh) w61.1, val_abs, w61.2, not_lt] at c3
    have rl : (2 : ℝ) ^ (-900 : ℤ) ≤ |r.h.val| := le_trans (le2 (by norm_num)) c3
    obtain ⟨sl, cl⟩ := series_both (M := M) rok rl rs
    have hS := congrArg Prod.fst h
    unfold fc_SC_series at hS
    dsimp only at hS
    split_ifs at hS <;> rw [← hS] <;> simp only [pneg_val, abs_neg] <;> assumption

/-! ### `tan` -/

lemma pmul_one (M : ArithModel) {y : Float64Val} (h : (pmul M (Pr.of y) (Pr.of float64One)).h.IsFin)
    (hy : y.IsFin) :
    (pmul M (Pr.of y) (Pr.of float64One)).Ok ∧ (pmul M (Pr.of y) (Pr.of float64One)).val = y.val := by
  have om := abs_val_le_omegaMax hy
  have m1 : M.mul_rn y float64One = y := by
    have e : y.val * float64One.val = y.val := by rw [val_float64One, mul_one]
    rw [mul_rn_of_exact M hy isFin_float64One (by rw [e]; exact isFloat64_val hy)]
    exact eq_of_isFin_val (by trivial) hy (by rw [val_finite, e])
  have m0 : (M.mul_rn y float64Zero).IsFin ∧ (M.mul_rn y float64Zero).val = 0 := by
    have f : (M.mul_rn y float64Zero).IsFin := mul_fin hy isFin_float64Zero
      (by rw [val_float64Zero, mul_zero, abs_zero]; exact omegaMax_nonneg)
    exact ⟨f, by rw [mul_rn_val M f, val_float64Zero, mul_zero, rn_zero]⟩
  obtain ⟨-, -, pex⟩ := fc_prod_ok (M := M) (a := y) (b := float64One) hy isFin_float64One
    (by rw [val_float64One, mul_one]; exact om)
  have ph : (fc_prod M y float64One).h = y := by rw [fc_prod_h, m1]
  have pl : (fc_prod M y float64One).l.IsFin ∧ (fc_prod M y float64One).l.val = 0 := by
    have pok := (fc_prod_ok (M := M) (a := y) (b := float64One) hy isFin_float64One
      (by rw [val_float64One, mul_one]; exact om)).1
    have e : (fc_prod M y float64One).l = M.fma_rn y float64One (M.mul_rn y float64One).neg := by
      change (arith.kernels.exact_arith.prod_exact M y float64One).2 = _
      rw [arith.kernels.exact_arith.prod_exact_def]
    refine ⟨pok.fl, ?_⟩
    have f := pok.fl
    rw [e] at f ⊢
    rw [fma_rn_val M f, val_neg, m1, val_float64One, mul_one, add_neg_cancel, rn_zero]
  have fm : (M.fma_rn float64Zero float64One (M.mul_rn y float64Zero)).IsFin := by
    refine fma_fin isFin_float64Zero isFin_float64One m0.1 ?_
    rw [val_float64Zero, m0.2, zero_mul, add_zero, abs_zero]; exact omegaMax_nonneg
  have vm : (M.fma_rn float64Zero float64One (M.mul_rn y float64Zero)).val = 0 := by
    rw [fma_rn_val M fm, val_float64Zero, m0.2, zero_mul, add_zero, rn_zero]
  have fa : (M.add_rn (fc_prod M y float64One).l
      (M.fma_rn float64Zero float64One (M.mul_rn y float64Zero))).IsFin := by
    refine add_fin pl.1 fm ?_
    rw [pl.2, vm, add_zero, abs_zero]; exact omegaMax_nonneg
  have va : (M.add_rn (fc_prod M y float64One).l
      (M.fma_rn float64Zero float64One (M.mul_rn y float64Zero))).val = 0 := by
    rw [add_rn_val M fa, pl.2, vm, add_zero, rn_zero]
  have e : pmul M (Pr.of y) (Pr.of float64One) = fc_sum M (fc_prod M y float64One).h
      (M.add_rn (fc_prod M y float64One).l (M.fma_rn float64Zero float64One (M.mul_rn y float64Zero))) := rfl
  rw [e]
  obtain ⟨ok, val⟩ := fc_sum_ok (M := M) (a := (fc_prod M y float64One).h) (by rw [ph]; exact hy) fa
    (by rw [ph, va, add_zero]; exact om) (by rw [va, abs_zero]; exact omegaMax_pos)
  exact ⟨ok, by rw [val, ph, va, add_zero]⟩

theorem row_tan (hS : TheoremSC M) : RowTan M := by
  intro x y lim hl
  unfold o_tan
  by_cases c1 : ¬ x.IsFin
  · simp only [if_pos c1]
    exact ⟨fun h => absurd h accept_not_pass, fun _ => c1⟩
  simp only [if_neg c1]
  push Not at c1
  by_cases c2 : (lit M 1048576).lt x.abs
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  have s := small20 c1 c2
  by_cases c3 : feq x float64Zero
  · simp only [if_pos c3]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨a, b⟩ := exactly_pass h
    obtain ⟨fy, vy⟩ := feq_fin isFin_float64Zero a
    have x0 := (feq_fin isFin_float64Zero c3).2
    rw [val_float64Zero] at vy x0
    refine ⟨c1, fy, ?_⟩
    rw [b]
    exact claim_zero hl (by rw [vy, x0, Real.tan_zero, sub_self, abs_zero]) (abs_nonneg _)
  simp only [if_neg c3]
  by_cases c4 : ¬ y.IsFin
  · simp only [if_pos c4]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c4]
  push Not at c4
  cases e : fc_SC M x with
  | none => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | some p =>
    obtain ⟨S, C⟩ := p
    dsimp only
    refine ⟨fun h => ?_, fun h => absurd h judge_not_nf⟩
    refine ⟨c1, c4, ?_⟩
    obtain ⟨sok, cok, -, -, rs, rc, -, nzs, nzc, tiny⟩ := hS x c1 s S C e
    have x0 : x.val ≠ 0 := fun h0 => c3 (feq_of c1 isFin_float64Zero (by rwa [val_float64Zero]))
    have S00 : Real.sin x.val ≠ 0 := nzs x0
    set S0 := Real.sin x.val with hS0
    set C0 := Real.cos x.val with hC0
    have aS0 : 0 < |S0| := abs_pos.2 S00
    have e68 : (2 : ℝ) ^ (-68 : ℤ) ≤ u / 1000 := by unfold u; norm_num
    have u0 := u_nonneg
    have us := u_small
    have SvS : |S.val| ≤ (1 + u / 1000) * |S0| := by
      have h1 := tri_diff S.val S0
      have h2 := mul_le_mul_of_nonneg_right e68 aS0.le
      zlin
    have SvS' : |S0| ≤ (1 + u) * |S.val| := by
      have h1 := tri_diff S0 S.val
      rw [abs_sub_comm] at h1
      have h2 := mul_le_mul_of_nonneg_right e68 aS0.le
      have h3 : |S0| * (1 - u / 1000) ≤ |S.val| := by zlin
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + u by zlin)
      have h5 : |S0| ≤ (1 + u) * (|S0| * (1 - u / 1000)) := by
        have : 0 ≤ u * (999 - u) := mul_nonneg u0 (by zlin)
        have := mul_nonneg this aS0.le
        zlin
      zlin
    have Sv0 : 0 < |S.val| := by
      by_contra c
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 + u by zlin) (not_lt.1 c)
      zlin
    have Sh0 : 0 < |S.h.val| := by
      have h1 := val_le sok.small
      by_contra c
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 + u by zlin) (not_lt.1 c)
      zlin
    obtain ⟨fN, ev, fv, v0, vl, -, q⟩ := vq hl (nonNegOrInf_abs _) (isFin_abs_iff.2 sok.fh)
      (by rw [val_abs]; exact Sh0) h
    rw [ev]
    set v := (M.div_rn (padd M (pmul M (Pr.of y) C) (pneg S)).h.abs S.h.abs).val
    rw [val_abs, val_abs] at q
    have fN' := isFin_abs_iff.1 fN
    have nsmall : |(pneg S).l.val| ≤ u * |(pneg S).h.val| := pneg_small sok.small
    -- the product is finite
    have mfin : (pmul M (Pr.of y) C).h.IsFin := by
      have hf := fN'
      rw [padd_eq, fc_sum_h] at hf
      obtain ⟨-, fx⟩ := add_rn_isFin_args M hf
      obtain ⟨fe, -⟩ := add_rn_isFin_args M fx
      exact (fc_sum_of_l fe).1
    obtain ⟨-, -, mok, merr0⟩ := pmul_of_fin (M := M) (Pr.ok_of c4).small cok.small mfin
    set m := pmul M (Pr.of y) C with hm
    obtain ⟨-, -, Nok, Nerr⟩ := padd_of_fin (M := M) mok.small nsmall fN'
    set N := padd M m (pneg S)
    rw [pneg_val] at Nerr
    rw [Pr.val_of] at merr0
    -- the absolute part of the product is small beside the sine
    obtain ⟨em, merr, emS⟩ : ∃ em : ℝ, |m.val - y.val * C.val| ≤ 8 * u ^ 2 * |y.val * C.val| + em ∧
        (0 ≤ em ∧ em ≤ u ^ 2 * |S.val|) := by
      by_cases cx : |x.val| < (2 : ℝ) ^ (-900 : ℤ)
      · obtain ⟨-, hC⟩ := tiny cx
        refine ⟨0, ?_, le_rfl, mul_nonneg (sq_nonneg u) (abs_nonneg _)⟩
        have mf' := mfin
        rw [hm, hC] at mf'
        obtain ⟨-, mv⟩ := pmul_one M mf' c4
        rw [hm, hC, mv, Pr.val_of, val_float64One, mul_one, sub_self, abs_zero, add_zero]
        positivity
      · refine ⟨2 * etaMin, merr0, by have := etaMin_pos; zlin, ?_⟩
        have l := S_lower M c1 s (not_lt.1 cx) e
        have u2 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
        have h1 := mul_le_mul_of_nonneg_left l (pos2 (-106)).le
        rw [mul2] at h1
        have h2 : (2 : ℝ) * etaMin = (2 : ℝ) ^ (-1073 : ℤ) := by
          rw [etaMin_eq, show (-1073 : ℤ) = 1 + -1074 by norm_num, ← mul2, zpow_one]
        rw [u2, h2]
        exact le_trans (le2 (by norm_num)) h1
    obtain ⟨em0, em1⟩ := emS
    -- the numerator
    have eta : etaMin ≤ u ^ 2 / 100 := by
      refine le_trans eta_tiny ?_
      have h1 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
      have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := le2 (by norm_num)
      have h3 : (2 : ℝ) ^ (-113 : ℤ) = (2 : ℝ) ^ (-106 : ℤ) / 128 := by
        rw [show (-113 : ℤ) = -106 + -7 by norm_num, ← mul2]; norm_num
      have := (pos2 (-106)).le
      rw [h1]; zlin
    set A := |S.val| with hA
    set D := |y.val * C.val - S.val| with hD
    have A0 : 0 ≤ A := abs_nonneg _
    have D0 : 0 ≤ D := abs_nonneg _
    have yC : |y.val * C.val| ≤ D + A := by
      have := tri_diff (y.val * C.val) S.val; zlin
    have Sh : |S.h.val| ≤ (1 + 2 * u) * A := h_le sok.small
    have Nh : |N.val| ≤ (1 + u) * |N.h.val| := val_le Nok.small
    have q' : |N.val| ≤ (v + u ^ 2 / 100) * (1 + 6 * u) * A := by
      have h1 : |N.h.val| ≤ (v + u ^ 2 / 100) * (1 + 2 * u) * ((1 + 2 * u) * A) := by
        refine q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by zlin) (by zlin)) Sh (abs_nonneg _) ?_)
        have : 0 ≤ u ^ 2 / 100 := by positivity
        have : 0 ≤ v + u ^ 2 / 100 := by zlin
        exact mul_nonneg this (by zlin)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by zlin)
      have c5 : (1 + u) * ((1 + 2 * u) * (1 + 2 * u)) ≤ 1 + 6 * u := by unfold u; norm_num
      have w0 : 0 ≤ v + u ^ 2 / 100 := by have := sq_nonneg u; zlin
      have h3 := mul_le_mul_of_nonneg_left c5 (mul_nonneg w0 A0)
      zlin
    have DN : D ≤ (v * (1 + (2 : ℝ) ^ (-45 : ℤ)) + 20 * u ^ 2) * A := by
      have mA : |m.val| ≤ (1 + u) * (D + A) + u ^ 2 * A := by
        have h1 := tri_diff m.val (y.val * C.val)
        have h2 := mul_le_mul (show 8 * u ^ 2 ≤ u by
          have := mul_le_mul_of_nonneg_left (show 8 * u ≤ 1 by zlin) u0; zlin) yC (abs_nonneg _) u0
        zlin
      have h1 : |m.val - S.val| ≤ |N.val| + 4 * u ^ 2 * (|m.val| + A) := by
        have h2 := tri_diff (m.val - S.val) N.val
        rw [abs_sub_comm (m.val - S.val)] at h2
        rw [abs_neg, ← hA] at Nerr
        rw [show m.val + -S.val = m.val - S.val by ring] at Nerr
        zlin
      have h3 : D ≤ |m.val - S.val| + 8 * u ^ 2 * (D + A) + u ^ 2 * A := by
        have h4 := abs_sub_le (y.val * C.val) m.val S.val
        rw [abs_sub_comm (y.val * C.val) m.val] at h4
        have h5 := mul_le_mul_of_nonneg_left yC (show 0 ≤ 8 * u ^ 2 by positivity)
        zlin
      have h6 : D * (1 - 13 * u ^ 2) ≤ (v * (1 + 6 * u) + 19 * u ^ 2) * A := by
        have h7 := mul_le_mul_of_nonneg_left mA (show 0 ≤ 4 * u ^ 2 by positivity)
        have h8 : (v + u ^ 2 / 100) * (1 + 6 * u) * A
            = v * (1 + 6 * u) * A + u ^ 2 * A / 100 * (1 + 6 * u) := by ring
        rw [h8] at q'
        have h9 := mul_le_mul_of_nonneg_left (show 1 + 6 * u ≤ 2 by zlin)
          (show 0 ≤ u ^ 2 * A / 100 by positivity)
        have h10 : 0 ≤ u ^ 2 * D := mul_nonneg (sq_nonneg u) D0
        have h11 : 0 ≤ u ^ 2 * A := mul_nonneg (sq_nonneg u) A0
        have h12 := u_umul h10
        have h13 := u_umul h11
        have h14 := mul_le_mul_of_nonneg_right (show u ^ 2 ≤ 1 / 10 ^ 7 by unfold u; norm_num) h11
        zlin
      have pos : (0 : ℝ) < 1 - 13 * u ^ 2 := by unfold u; norm_num
      refine le_of_mul_le_mul_right (h6.trans ?_) pos
      have c5 : v * (1 + 6 * u) ≤ v * (1 + (2 : ℝ) ^ (-45 : ℤ)) * (1 - 13 * u ^ 2) := by
        have : 1 + 6 * u ≤ (1 + (2 : ℝ) ^ (-45 : ℤ)) * (1 - 13 * u ^ 2) := by unfold u; norm_num
        have := mul_le_mul_of_nonneg_left this v0
        zlin
      have c6 : 19 * u ^ 2 ≤ 20 * u ^ 2 * (1 - 13 * u ^ 2) := by unfold u; norm_num
      have h14 := mul_le_mul_of_nonneg_right (add_le_add c5 c6) A0
      zlin
    -- against the true sine and cosine
    set D1 := |y.val * C0 - S0| with hD1
    have true_ : D1 ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-66 : ℤ)) * |S0| := by
      have B0 : 0 ≤ |S0| := abs_nonneg _
      have D10 : 0 ≤ D1 := abs_nonneg _
      set k := (2 : ℝ) ^ (-68 : ℤ) with hk
      have k0 : 0 ≤ k := (pos2 _).le
      have eC : |y.val * C0 - y.val * C.val| ≤ k * |y.val * C0| := by
        rw [← mul_sub, abs_mul, abs_mul, abs_sub_comm]
        have := mul_le_mul_of_nonneg_left rc (abs_nonneg y.val)
        zlin
      have yC0 : |y.val * C0| ≤ D1 + |S0| := by
        have := tri_diff (y.val * C0) S0; zlin
      have h1 : D1 ≤ k * (D1 + |S0|) + D + k * |S0| := by
        have h2 := abs_sub_le (y.val * C0) (y.val * C.val) S0
        have h3 := abs_sub_le (y.val * C.val) S.val S0
        have h4 := mul_le_mul_of_nonneg_left yC0 k0
        zlin
      have DA : D ≤ (v * (1 + (2 : ℝ) ^ (-45 : ℤ)) + 20 * u ^ 2) * ((1 + u / 1000) * |S0|) := by
        refine DN.trans (mul_le_mul_of_nonneg_left SvS ?_)
        have := mul_nonneg v0 (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) by positivity)
        have := sq_nonneg u
        zlin
      have h5 : D1 * (1 - k) ≤ (v * ((1 + (2 : ℝ) ^ (-45 : ℤ)) * (1 + u / 1000))
          + (20 * u ^ 2 * (1 + u / 1000) + 2 * k)) * |S0| := by
        have e5 : (v * (1 + (2 : ℝ) ^ (-45 : ℤ)) + 20 * u ^ 2) * ((1 + u / 1000) * |S0|)
            = (v * ((1 + (2 : ℝ) ^ (-45 : ℤ)) * (1 + u / 1000)) + 20 * u ^ 2 * (1 + u / 1000)) * |S0| := by ring
        rw [e5] at DA
        linear_combination h1 + DA
      have pos : (0 : ℝ) < 1 - k := by rw [hk]; norm_num
      refine le_of_mul_le_mul_right (h5.trans ?_) pos
      have c5 : (1 + (2 : ℝ) ^ (-45 : ℤ)) * (1 + u / 1000) ≤ (1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 - k) := by
        rw [hk]; unfold u; norm_num
      have c6 : 20 * u ^ 2 * (1 + u / 1000) + 2 * k ≤ (2 : ℝ) ^ (-66 : ℤ) * (1 - k) := by
        rw [hk]; unfold u; norm_num
      have h6 := mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left c5 v0) c6) B0
      zlin
    have aC0 : 0 < |C0| := abs_pos.2 nzc
    have et : |y.val - Real.tan x.val| = D1 / |C0| := by
      rw [hD1, ← abs_div, Real.tan_eq_sin_div_cos, ← hS0, ← hC0, sub_div, mul_div_cancel_right₀ _ nzc]
    have at_ : |Real.tan x.val| = |S0| / |C0| := by
      rw [Real.tan_eq_sin_div_cos, abs_div]
    refine mkClaim fv v0 vl (a := (2 : ℝ) ^ (-40 : ℤ)) (b := (2 : ℝ) ^ (-66 : ℤ)) ?_ (abs_nonneg _)
      (le2 (by norm_num)) (le2 (by norm_num))
    rw [et, at_, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right true_ aC0.le

/-! ### Sizes, scaling of a point, moduli -/

lemma nni_sqrt (a : Float64Val) : NonNegOrInf (M.sqrt_rn a) := by
  rw [M.sqrt_rn_eq]
  cases a with
  | finite x hx =>
    dsimp only
    split_ifs with c
    · unfold roundRNVal
      split_ifs with h1 h2
      · exact nonNegOrInf_of_fin trivial (rn_nonneg M (Real.sqrt_nonneg x))
      · exact ⟨fun h => (by cases h), fun h => h.elim⟩
      · have z : Real.sqrt x = 0 := le_antisymm (not_lt.1 h2) (Real.sqrt_nonneg x)
        rw [z, rn_zero, abs_zero] at h1
        exact absurd omegaMax_nonneg h1
    · exact ⟨fun h => (by cases h), fun h => h.elim⟩
  | posInf => exact ⟨fun h => (by cases h), fun h => h.elim⟩
  | negInf => exact ⟨fun h => (by cases h), fun h => h.elim⟩
  | nan => exact ⟨fun h => (by cases h), fun h => h.elim⟩

/-- `size_of`: the modulus up to `4 u`, besides an absolute error that is nothing. -/
lemma size_spec {a b : Float64Val} (h : (size_of M a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ 0 ≤ (size_of M a b).val ∧
      |(size_of M a b).val - Real.sqrt (a.val ^ 2 + b.val ^ 2)|
        ≤ 4 * u * Real.sqrt (a.val ^ 2 + b.val ^ 2) + (2 : ℝ) ^ (-500 : ℤ) := by
  unfold size_of at h ⊢
  have fs := (sqrt_rn_isFin_args M h).1
  obtain ⟨fA, fB⟩ := add_rn_isFin_args M fs
  have fa := (mul_rn_isFin_args M fA).1
  have fb := (mul_rn_isFin_args M fB).1
  have eA := mul_rn_abs_err M fA
  have eB := mul_rn_abs_err M fB
  have A0 : 0 ≤ (M.mul_rn a a).val := by
    rw [mul_rn_val M fA]; exact rn_nonneg M (mul_self_nonneg _)
  have B0 : 0 ≤ (M.mul_rn b b).val := by
    rw [mul_rn_val M fB]; exact rn_nonneg M (mul_self_nonneg _)
  have es := add_rn_rel_err M fs
  set A := (M.mul_rn a a).val
  set B := (M.mul_rn b b).val
  set s := M.add_rn (M.mul_rn a a) (M.mul_rn b b) with hs
  have s0 : 0 ≤ s.val := by
    rw [hs, add_rn_val M (by rw [← hs]; exact fs)]; exact rn_nonneg M (add_nonneg A0 B0)
  have er := sqrt_rn_val M h
  have r0 : 0 ≤ (M.sqrt_rn s).val := by rw [er]; exact rn_nonneg M (Real.sqrt_nonneg _)
  refine ⟨fa, fb, r0, ?_⟩
  have e2 : |(M.sqrt_rn s).val - Real.sqrt s.val| ≤ u * Real.sqrt s.val + etaMin / 2 := by
    rw [er]; exact abs_rn_sub_le_of_nonneg M (Real.sqrt_nonneg _)
  set N := Real.sqrt (a.val ^ 2 + b.val ^ 2) with hN
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have NN : N * N = a.val * a.val + b.val * b.val := by
    rw [hN, Real.mul_self_sqrt (by positivity)]; ring
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_pos
  rw [abs_of_nonneg (mul_self_nonneg a.val)] at eA
  rw [abs_of_nonneg (mul_self_nonneg b.val)] at eB
  rw [abs_of_nonneg (add_nonneg A0 B0)] at es
  have sN : |s.val - N * N| ≤ 3 * u * (N * N) + 2 * etaMin := by
    have h1 := abs_sub_le s.val (A + B) (N * N)
    have h2 : |A + B - N * N| ≤ u * (N * N) + etaMin := by
      have e : A + B - N * N = (A - a.val * a.val) + (B - b.val * b.val) := by rw [NN]; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have := mul_add u (a.val * a.val) (b.val * b.val)
      rw [NN]; zlin
    have h3 : A + B ≤ (1 + u) * (N * N) + etaMin := by
      have := (abs_le.1 h2).2; zlin
    have h4 := mul_le_mul_of_nonneg_left h3 u0
    have h5 : 0 ≤ N * N := mul_self_nonneg N
    have h6 := u_umul (mul_nonneg u0 h5)
    have h7 := u_umul η0.le
    have h8 := u_umul h5
    have h9 := mul_nonneg u0 h5
    zlin
  set q := Real.sqrt s.val with hq
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have qq : q * q = s.val := Real.mul_self_sqrt s0
  set t := (2 : ℝ) ^ (-520 : ℤ) with ht
  have t0 : 0 < t := pos2 _
  have tt : 4 * etaMin ≤ t * t := by
    rw [ht, mul2, etaMin_eq, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, mul2]
    exact le2 (by norm_num)
  have qN : |q - N| ≤ 2 * u * N + t := by
    obtain ⟨c1, c2⟩ := abs_le.1 sN
    have h4 : 0 ≤ u * (N * N) := mul_nonneg u0 (mul_self_nonneg N)
    have h3 : 4 * (u * u) * (N * N) ≤ u * (N * N) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg N)
      have := mul_le_mul_of_nonneg_right (show 4 * u ≤ 1 by zlin) u0
      zlin
    have h5 : 0 ≤ 4 * (u * u) * (N * N) := by
      have := mul_self_nonneg N; positivity
    have hi : q ≤ (1 + 2 * u) * N + t := by
      refine le_of_not_gt fun c => ?_
      have h1 := mul_lt_mul'' c c (by positivity) (by positivity)
      have h2 : 0 ≤ 2 * ((1 + 2 * u) * N) * t := by positivity
      zlin
    have lo : N ≤ q + 2 * u * N + t := by
      refine le_of_not_gt fun c => ?_
      have c' : q + t < (1 - 2 * u) * N := by zlin
      have h1 := mul_lt_mul'' c' c' (by positivity) (by positivity)
      have h2 : 0 ≤ 2 * q * t := by positivity
      zlin
    rw [abs_le]; constructor <;> zlin
  have h1 := abs_sub_le (M.sqrt_rn s).val q N
  have h2 : q ≤ 2 * N + t := by
    have := (abs_le.1 qN).2
    have := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 by zlin) N0
    zlin
  have h2' : q ≤ (1 + 2 * u) * N + t := by
    have := (abs_le.1 qN).2; zlin
  have h3 := mul_le_mul_of_nonneg_left h2' u0
  have h8 := u_umul (mul_nonneg u0 N0)
  have h4 := u_umul t0.le
  have h5 : etaMin ≤ t := by rw [ht]; exact le2 (by norm_num)
  have h6 : (2 : ℝ) ^ (-500 : ℤ) = 1048576 * t := by
    rw [ht, show (-500 : ℤ) = 20 + -520 by norm_num, ← mul2, show (2 : ℝ) ^ (20 : ℤ) = 1048576 by norm_num]
  have h7 : u * N ≥ 0 := mul_nonneg u0 N0
  zlin

/-- `fc_left`: the distance of a pair of pairs from two numbers. -/
lemma left_spec {a b : Pr} {w0 w1 : Float64Val} (sa : |a.l.val| ≤ u * |a.h.val|)
    (sb : |b.l.val| ≤ u * |b.h.val|) (h : (fc_left M a b w0 w1).IsFin) :
    a.IsFin ∧ b.IsFin ∧ w0.IsFin ∧ w1.IsFin ∧ 0 ≤ (fc_left M a b w0 w1).val ∧
      ‖(⟨a.val - w0.val, b.val - w1.val⟩ : ℂ)‖ ≤ (fc_left M a b w0 w1).val * (1 + (2 : ℝ) ^ (-44 : ℤ))
        + (2 : ℝ) ^ (-497 : ℤ) + (2 : ℝ) ^ (-100 : ℤ) * (|a.val| + |b.val|) := by
  unfold fc_left at h ⊢
  obtain ⟨f1, f2, s0, se⟩ := size_spec h
  have small : ∀ w : Float64Val, |(Pr.of w.neg).l.val| ≤ u * |(Pr.of w.neg).h.val| := by
    intro w
    change |float64Zero.val| ≤ _
    rw [val_float64Zero, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)
  obtain ⟨a1, b1, ok1, e1⟩ := padd_of_fin (M := M) sa (small w0) f1
  obtain ⟨a2, b2, ok2, e2⟩ := padd_of_fin (M := M) sb (small w1) f2
  have fw0 : w0.IsFin := isFin_neg_iff.1 b1.1
  have fw1 : w1.IsFin := isFin_neg_iff.1 b2.1
  refine ⟨a1, a2, fw0, fw1, s0, ?_⟩
  rw [Pr.val_of, val_neg, abs_neg, ← sub_eq_add_neg] at e1 e2
  set G1 := padd M a (Pr.of w0.neg)
  set G2 := padd M b (Pr.of w1.neg)
  set L := (size_of M G1.h G2.h).val
  set N := Real.sqrt (G1.h.val ^ 2 + G2.h.val ^ 2) with hN
  set D := ‖(⟨a.val - w0.val, b.val - w1.val⟩ : ℂ)‖ with hD
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have D0 : 0 ≤ D := norm_nonneg _
  have u0 := u_nonneg
  have us := u_small
  have g1 : |G1.h.val| ≤ N := Real.abs_le_sqrt (by zlin [sq_nonneg G2.h.val])
  have g2 : |G2.h.val| ≤ N := Real.abs_le_sqrt (by zlin [sq_nonneg G1.h.val])
  have p1 : |(a.val - w0.val) - G1.h.val| ≤ u * N + 4 * u ^ 2 * (|a.val| + |w0.val|) := by
    have h1 := abs_sub_le (a.val - w0.val) G1.val G1.h.val
    rw [abs_sub_comm (a.val - w0.val) G1.val, abs_sub_comm G1.val G1.h.val] at h1
    have h2 := h_sub_val ok1.small
    have h3 := mul_le_mul_of_nonneg_left g1 u0
    zlin
  have p2 : |(b.val - w1.val) - G2.h.val| ≤ u * N + 4 * u ^ 2 * (|b.val| + |w1.val|) := by
    have h1 := abs_sub_le (b.val - w1.val) G2.val G2.h.val
    rw [abs_sub_comm (b.val - w1.val) G2.val, abs_sub_comm G2.val G2.h.val] at h1
    have h2 := h_sub_val ok2.small
    have h3 := mul_le_mul_of_nonneg_left g2 u0
    zlin
  -- the triangle inequality in the plane
  have tri : D ≤ N + (|(a.val - w0.val) - G1.h.val| + |(b.val - w1.val) - G2.h.val|) := by
    have nn : ‖(⟨G1.h.val, G2.h.val⟩ : ℂ)‖ = N := by
      rw [hN, Complex.norm_eq_sqrt_sq_add_sq]
    have h1 := norm_le_insert' (⟨a.val - w0.val, b.val - w1.val⟩ : ℂ) ⟨G1.h.val, G2.h.val⟩
    have h2 := Complex.norm_le_abs_re_add_abs_im
      ((⟨a.val - w0.val, b.val - w1.val⟩ : ℂ) - ⟨G1.h.val, G2.h.val⟩)
    simp only [Complex.sub_re, Complex.sub_im] at h2
    rw [nn] at h1
    zlin
  set A := |a.val| + |b.val| with hA
  have A0 : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have W : |w0.val| + |w1.val| ≤ A + 2 * D := by
    have r : |a.val - w0.val| ≤ D := Complex.abs_re_le_norm (⟨a.val - w0.val, b.val - w1.val⟩ : ℂ)
    have i : |b.val - w1.val| ≤ D := Complex.abs_im_le_norm (⟨a.val - w0.val, b.val - w1.val⟩ : ℂ)
    have h1 := tri_diff w0.val a.val
    have h2 := tri_diff w1.val b.val
    rw [abs_sub_comm] at h1 h2
    zlin
  have D1 : D * (1 - 16 * u ^ 2) ≤ N * (1 + 2 * u) + 8 * u ^ 2 * A := by
    have h1 := mul_le_mul_of_nonneg_left W (show 0 ≤ 4 * u ^ 2 by positivity)
    have h2 : 0 ≤ u ^ 2 * D := mul_nonneg (sq_nonneg u) D0
    zlin
  have NL : N * (1 - 4 * u) ≤ L + (2 : ℝ) ^ (-500 : ℤ) := by
    have := (abs_le.1 se).1; zlin
  set t := (2 : ℝ) ^ (-500 : ℤ) with ht
  have t0 : 0 < t := pos2 _
  have e497 : (2 : ℝ) ^ (-497 : ℤ) = 8 * t := by
    rw [ht, show (-497 : ℤ) = 3 + -500 by norm_num, ← mul2, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  have pos : (0 : ℝ) < 1 - 4 * u := by zlin
  have pos2' : (0 : ℝ) < 1 - 16 * u ^ 2 := by unfold u; norm_num
  have N2 : N ≤ (L + t) * (1 + 5 * u) := by
    refine le_of_mul_le_mul_right (NL.trans ?_) pos
    have c : 1 ≤ (1 + 5 * u) * (1 - 4 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left c (add_nonneg s0 t0.le)
    zlin
  rw [e497]
  refine le_of_mul_le_mul_right (D1.trans ?_) pos2'
  have h3 := mul_le_mul_of_nonneg_right N2 (show (0 : ℝ) ≤ 1 + 2 * u by zlin)
  have c1 : (1 + 5 * u) * (1 + 2 * u) ≤ (1 + (2 : ℝ) ^ (-44 : ℤ)) * (1 - 16 * u ^ 2) := by unfold u; norm_num
  have c2 : (1 + 5 * u) * (1 + 2 * u) ≤ 8 * (1 - 16 * u ^ 2) := by unfold u; norm_num
  have c3 : 8 * u ^ 2 ≤ (2 : ℝ) ^ (-100 : ℤ) * (1 - 16 * u ^ 2) := by unfold u; norm_num
  have h4 := mul_le_mul_of_nonneg_left c1 s0
  have h5 := mul_le_mul_of_nonneg_left c2 t0.le
  have h6 := mul_le_mul_of_nonneg_right c3 A0
  zlin

/-- Scaling a point by the exponent of its larger part. -/
lemma scaled {p q : Float64Val} (fp : p.IsFin) (fq : q.IsFin) (h0 : p.val ≠ 0 ∨ q.val ≠ 0) :
    ∃ e : ℤ, fc_ex (fc_max p.abs q.abs) = e ∧ -1074 ≤ e ∧ e ≤ 1023 ∧
      (fc_ldexp M p (-e)).IsFin ∧ (fc_ldexp M q (-e)).IsFin ∧
      |(fc_ldexp M p (-e)).val - p.val * (2 : ℝ) ^ (-e)| ≤ etaMin ∧
      |(fc_ldexp M q (-e)).val - q.val * (2 : ℝ) ^ (-e)| ≤ etaMin ∧
      |p.val * (2 : ℝ) ^ (-e)| ≤ 2 ∧ |q.val * (2 : ℝ) ^ (-e)| ≤ 2 ∧
      (1 ≤ |p.val * (2 : ℝ) ^ (-e)| ∨ 1 ≤ |q.val * (2 : ℝ) ^ (-e)|) := by
  have fpa : p.abs.IsFin := isFin_abs_iff.2 fp
  have fqa : q.abs.IsFin := isFin_abs_iff.2 fq
  have mx : (fc_max p.abs q.abs).IsFin ∧ (fc_max p.abs q.abs).val = max |p.val| |q.val| := by
    unfold fc_max
    by_cases c : q.abs.lt p.abs
    · rw [if_pos c]
      rw [lt_fin fqa fpa, val_abs, val_abs] at c
      exact ⟨fpa, by rw [val_abs, max_eq_left c.le]⟩
    · rw [if_neg c]
      rw [lt_fin fqa fpa, val_abs, val_abs] at c
      exact ⟨fqa, by rw [val_abs, max_eq_right (not_lt.1 c)]⟩
  set m := max |p.val| |q.val| with hm
  have m0 : 0 < m := by
    rcases h0 with h | h
    · exact lt_of_lt_of_le (abs_pos.2 h) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.2 h) (le_max_right _ _)
  have mabs : |(fc_max p.abs q.abs).val| = m := by rw [mx.2, abs_of_pos m0]
  have mne : (fc_max p.abs q.abs).val ≠ 0 := by rw [mx.2]; exact m0.ne'
  have r := ex_range mx.1 mne
  obtain ⟨s1, s2⟩ := ex_spec mne
  rw [mabs] at r s1 s2
  set e := Int.log 2 m with he
  have ee : fc_ex (fc_max p.abs q.abs) = e := by unfold fc_ex; rw [if_neg mne, mabs]
  have big2 : (2 : ℝ) ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have := le2 (show (1 : ℤ) ≤ 1000 by norm_num); rwa [zpow_one] at this
  have bound : ∀ v : ℝ, |v| ≤ m → |v * (2 : ℝ) ^ (-e)| ≤ 2 := by
    intro v hv
    rw [abs_mul, abs2]
    have h1 := mul_le_mul_of_nonneg_right (hv.trans s2.le) (pos2 (-e)).le
    rw [mul2, show e + 1 + -e = 1 by ring, zpow_one] at h1
    exact h1
  have bp := bound p.val (le_max_left _ _)
  have bq := bound q.val (le_max_right _ _)
  have lp := ldexp_ok (M := M) (y := p) (n := -e) (by omega) (by omega) fp (bp.trans big2)
  have lq := ldexp_ok (M := M) (y := q) (n := -e) (by omega) (by omega) fq (bq.trans big2)
  refine ⟨e, ee, r.1, r.2, lp, lq, (ldexp_fin (by omega) (by omega) lp).2.2,
    (ldexp_fin (by omega) (by omega) lq).2.2, bp, bq, ?_⟩
  have one : 1 ≤ m * (2 : ℝ) ^ (-e) := by
    have h1 := mul_le_mul_of_nonneg_right s1 (pos2 (-e)).le
    rwa [mul2, add_neg_cancel, zpow_zero] at h1
  rcases max_cases |p.val| |q.val| with ⟨h, -⟩ | ⟨h, -⟩
  · left; rw [abs_mul, abs2, ← h]; exact one
  · right; rw [abs_mul, abs2, ← h]; exact one

lemma hypot_scale (p q : ℝ) (e : ℤ) :
    Real.sqrt (p ^ 2 + q ^ 2) = Real.sqrt ((p * (2 : ℝ) ^ (-e)) ^ 2 + (q * (2 : ℝ) ^ (-e)) ^ 2) * (2 : ℝ) ^ e := by
  have one : (2 : ℝ) ^ (-e) * (2 : ℝ) ^ e = 1 := by rw [mul2, neg_add_cancel, zpow_zero]
  have h : p ^ 2 + q ^ 2
      = ((p * (2 : ℝ) ^ (-e)) ^ 2 + (q * (2 : ℝ) ^ (-e)) ^ 2) * ((2 : ℝ) ^ e) ^ 2 := by
    linear_combination (-(p ^ 2 + q ^ 2) * ((2 : ℝ) ^ (-e) * (2 : ℝ) ^ e + 1)) * one
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (pos2 e).le]

/-! ### `abs` of a complex number, `hypot` -/

/-- The pair `A = a² + b²` of the scaled point. -/
private lemma modA {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) {a0 b0 : ℝ}
    (ea : |a.val - a0| ≤ etaMin) (eb : |b.val - b0| ≤ etaMin) (ha : |a0| ≤ 2) (hb : |b0| ≤ 2)
    (one : 1 ≤ |a0| ∨ 1 ≤ |b0|) :
    (padd M (fc_prod M a a) (fc_prod M b b)).Ok ∧
    |(padd M (fc_prod M a a) (fc_prod M b b)).val - (a0 ^ 2 + b0 ^ 2)| ≤ 100 * u ^ 2 ∧
    1 ≤ a0 ^ 2 + b0 ^ 2 ∧ a0 ^ 2 + b0 ^ 2 ≤ 8 := by
  have eta1 : etaMin ≤ u ^ 2 / 100 := by
    refine le_trans eta_tiny ?_
    have h1 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := le2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-113 : ℤ) = (2 : ℝ) ^ (-106 : ℤ) / 128 := by
      rw [show (-113 : ℤ) = -106 + -7 by norm_num, ← mul2]; norm_num
    have := (pos2 (-106)).le
    rw [h1]; zlin
  have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
  have sq : ∀ (c : Float64Val) (c0 : ℝ), c.IsFin → |c.val - c0| ≤ etaMin → |c0| ≤ 2 →
      (fc_prod M c c).Ok ∧ |(fc_prod M c c).val - c0 ^ 2| ≤ 6 * etaMin ∧ |(fc_prod M c c).val| ≤ 5 := by
    intro c c0 fc e h
    have cv : |c.val| ≤ 2 + etaMin := by
      have := tri_diff c.val c0; zlin
    have c3 : |c.val * c.val| ≤ 45 / 10 := by
      rw [abs_mul]
      have := mul_le_mul (show |c.val| ≤ 21 / 10 by zlin) (show |c.val| ≤ 21 / 10 by zlin)
        (abs_nonneg _) (by norm_num)
      zlin
    obtain ⟨ok, pe, -⟩ := fc_prod_ok (M := M) fc fc
      (c3.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))
    have d : |c.val * c.val - c0 ^ 2| ≤ 5 * etaMin := by
      rw [show c.val * c.val - c0 ^ 2 = (c.val - c0) * (c.val + c0) by ring, abs_mul]
      have h2 : |c.val + c0| ≤ 5 := by
        have := abs_add_le c.val c0; zlin
      have := mul_le_mul e h2 (abs_nonneg _) etaMin_nonneg
      zlin
    have d2 : |(fc_prod M c c).val - c0 ^ 2| ≤ 6 * etaMin := by
      have := abs_sub_le (fc_prod M c c).val (c.val * c.val) (c0 ^ 2)
      have := etaMin_pos
      zlin
    refine ⟨ok, d2, ?_⟩
    have h1 := tri_diff (fc_prod M c c).val (c.val * c.val)
    have := eta_le_one
    zlin
  obtain ⟨o1, e1, s1⟩ := sq a a0 fa ea ha
  obtain ⟨o2, e2, s2⟩ := sq b b0 fb eb hb
  have big11 : (11 : ℝ) ≤ big := by
    have := le2 (show (4 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at this
    exact le_trans (by norm_num) this
  have hh : ∀ p : Pr, p.Ok → |p.val| ≤ 5 → |p.h.val| ≤ 11 := by
    intro p ok h
    have h1 := h_le ok.small
    have := mul_le_mul (show 1 + 2 * u ≤ 2 by have := u_small; zlin) h (abs_nonneg _) (by norm_num)
    zlin
  obtain ⟨ok, err⟩ := padd_ok (M := M) o1 o2 ((hh _ o1 s1).trans big11) ((hh _ o2 s2).trans big11)
  have lo : 1 ≤ a0 ^ 2 + b0 ^ 2 := by
    rcases one with h | h
    · have := mul_le_mul h h zero_le_one (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      have := sq_nonneg b0
      zlin
    · have := mul_le_mul h h zero_le_one (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      have := sq_nonneg a0
      zlin
  have hi : a0 ^ 2 + b0 ^ 2 ≤ 8 := by
    have h1 := mul_le_mul ha ha (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul hb hb (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h1 h2
    zlin
  refine ⟨ok, ?_, lo, hi⟩
  set A := padd M (fc_prod M a a) (fc_prod M b b)
  have h1 := abs_sub_le A.val ((fc_prod M a a).val + (fc_prod M b b).val) (a0 ^ 2 + b0 ^ 2)
  have h2 : |(fc_prod M a a).val + (fc_prod M b b).val - (a0 ^ 2 + b0 ^ 2)| ≤ 12 * etaMin := by
    have e : (fc_prod M a a).val + (fc_prod M b b).val - (a0 ^ 2 + b0 ^ 2)
        = ((fc_prod M a a).val - a0 ^ 2) + ((fc_prod M b b).val - b0 ^ 2) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by zlin)
  have h3 := mul_le_mul_of_nonneg_left (show |(fc_prod M a a).val| + |(fc_prod M b b).val| ≤ 10 by zlin)
    (show 0 ≤ 4 * u ^ 2 by positivity)
  have := sq_nonneg u
  zlin

private lemma modA_facts {a0 b0 : ℝ} {A : Pr} (Aok : A.Ok) (Aerr : |A.val - (a0 ^ 2 + b0 ^ 2)| ≤ 100 * u ^ 2)
    (Alo : 1 ≤ a0 ^ 2 + b0 ^ 2) (Ahi : a0 ^ 2 + b0 ^ 2 ≤ 8) :
    (99 / 100 ≤ A.val ∧ A.val ≤ 9) ∧ |A.val| = A.val ∧
    (9 / 10 ≤ A.h.val ∧ A.h.val ≤ 10 ∧ A.h.val ≤ (1 + 3 * u) * (Real.sqrt (a0 ^ 2 + b0 ^ 2) * Real.sqrt (a0 ^ 2 + b0 ^ 2))) ∧
    (1 ≤ Real.sqrt (a0 ^ 2 + b0 ^ 2) ∧ Real.sqrt (a0 ^ 2 + b0 ^ 2) ≤ 3) ∧ (M.sqrt_rn A.h).IsFin ∧
    (M.sqrt_rn A.h).val ≤ (1 + 5 * u) * Real.sqrt (a0 ^ 2 + b0 ^ 2) ∧ 8 / 10 ≤ (M.sqrt_rn A.h).val := by
  set N := Real.sqrt (a0 ^ 2 + b0 ^ 2) with hN
  have NN : N * N = a0 ^ 2 + b0 ^ 2 := Real.mul_self_sqrt (by positivity)
  have N1 : 1 ≤ N := Real.le_sqrt_of_sq_le (by zlin)
  have N3 : N ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by zlin⟩
  have u0 := u_nonneg
  have us := u_small
  have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
  have eta1 : etaMin ≤ u ^ 2 / 100 := by
    refine le_trans eta_tiny ?_
    have h1 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := le2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-113 : ℤ) = (2 : ℝ) ^ (-106 : ℤ) / 128 := by
      rw [show (-113 : ℤ) = -106 + -7 by norm_num, ← mul2]; norm_num
    have := (pos2 (-106)).le
    rw [h1]; zlin
  have Aval : 99 / 100 ≤ A.val ∧ A.val ≤ 9 := by
    have := abs_le.1 Aerr
    constructor <;> zlin [this.1, this.2]
  have Aa : |A.val| = A.val := abs_of_pos (by zlin [Aval.1])
  have Ah : 9 / 10 ≤ A.h.val ∧ A.h.val ≤ 10 ∧ A.h.val ≤ (1 + 3 * u) * (N * N) := by
    have h1 := (abs_le.1 (h_sub_val Aok.small))
    have h2 := h_le Aok.small
    rw [Aa] at h2
    have h3 : |A.h.val| ≤ 10 := by
      have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by zlin) Aval.2 (by zlin [Aval.1]) (by norm_num)
      zlin
    have h4 := mul_le_mul_of_nonneg_left h3 u0
    have h5 : A.h.val ≤ 10 := (le_abs_self _).trans h3
    have h6 : 9 / 10 ≤ A.h.val := by zlin [h1.1, h1.2, Aval.1]
    refine ⟨h6, h5, ?_⟩
    rw [abs_of_pos (by zlin : 0 < A.h.val)] at h2
    have h7 : A.val ≤ (1 + 100 * u ^ 2) * (N * N) := by
      have h8 := (abs_le.1 Aerr).2
      have h9 := mul_le_mul_of_nonneg_left (show 1 ≤ N * N by rw [NN]; exact Alo)
        (show 0 ≤ 100 * u ^ 2 by positivity)
      zlin [NN]
    have h10 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 1 + 2 * u by zlin)
    have c : (1 + 2 * u) * (1 + 100 * u ^ 2) ≤ 1 + 3 * u := by unfold u; norm_num
    have h11 := mul_le_mul_of_nonneg_right c (mul_self_nonneg N)
    zlin
  -- the rounded root
  have rhoF : (M.sqrt_rn A.h).IsFin := by
    rw [sqrt_rn_finite M Aok.fh (by zlin [Ah.1]), roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have : Real.sqrt A.h.val ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by zlin [Ah.2.1]⟩
    exact this.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have rhov := sqrt_rn_val M rhoF
  have sq_lo : 9 / 10 ≤ Real.sqrt A.h.val := Real.le_sqrt_of_sq_le (by zlin [Ah.1])
  have sq_hi : Real.sqrt A.h.val ≤ (1 + 3 * u) * N := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by zlin) (by zlin), ?_⟩
    refine Ah.2.2.trans ?_
    have : 1 + 3 * u ≤ (1 + 3 * u) * (1 + 3 * u) :=
      le_mul_of_one_le_right (by zlin) (by zlin)
    have := mul_le_mul_of_nonneg_right this (mul_self_nonneg N)
    zlin
  have rho_hi : (M.sqrt_rn A.h).val ≤ (1 + 5 * u) * N := by
    rw [rhov]
    have h1 := rn_le_of_normal M (x := Real.sqrt A.h.val)
      (le_trans (le_trans (le2 (show (-1022 : ℤ) ≤ -1 by norm_num)) (by norm_num)) sq_lo)
    have h2 := mul_le_mul_of_nonneg_left sq_hi (show (0 : ℝ) ≤ 1 + u by zlin)
    have c : (1 + u) * (1 + 3 * u) ≤ 1 + 5 * u := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right c (show 0 ≤ N by zlin)
    zlin
  have rho_lo : 8 / 10 ≤ (M.sqrt_rn A.h).val := by
    rw [rhov]
    have h1 := rn_ge_of_normal M (x := Real.sqrt A.h.val)
      (le_trans (le_trans (le2 (show (-1022 : ℤ) ≤ -1 by norm_num)) (by norm_num)) sq_lo)
    have h2 := mul_le_mul (show (99 : ℝ) / 100 ≤ 1 - u by zlin) sq_lo (by norm_num) (by zlin)
    zlin
  exact ⟨Aval, Aa, Ah, ⟨N1, N3⟩, rhoF, rho_hi, rho_lo⟩

open Classical in
private lemma mod_pass {y lim : Float64Val} (hl : Lim lim) {a0 b0 : ℝ} {A : Pr} (Aok : A.Ok)
  (Aerr : |A.val - (a0 ^ 2 + b0 ^ 2)| ≤ 100 * u ^ 2) (Alo : 1 ≤ a0 ^ 2 + b0 ^ 2) (Ahi : a0 ^ 2 + b0 ^ 2 ≤ 8)
  {e : ℤ} (elo : -1074 ≤ e) (ehi : e ≤ 1023)
  (rpass : (judge (if (lit M (1 / 2)).le (fc_ldexp M y (-e)) ∧ (fc_ldexp M y (-e)).le (lit M 4)
    then M.div_rn (padd M (fc_prod M (fc_ldexp M y (-e)) (fc_ldexp M y (-e))) (pneg A)).h.abs (M.mul_rn float64Two A.h) else .posInf) lim).code = .pass) :
  y.IsFin ∧ Claim (judge (if (lit M (1 / 2)).le (fc_ldexp M y (-e)) ∧ (fc_ldexp M y (-e)).le (lit M 4)
    then M.div_rn (padd M (fc_prod M (fc_ldexp M y (-e)) (fc_ldexp M y (-e))) (pneg A)).h.abs (M.mul_rn float64Two A.h) else .posInf) lim).v lim
    |y.val - Real.sqrt (a0 ^ 2 + b0 ^ 2) * (2 : ℝ) ^ e| (Real.sqrt (a0 ^ 2 + b0 ^ 2) * (2 : ℝ) ^ e) := by
  set N := Real.sqrt (a0 ^ 2 + b0 ^ 2) with hN
  have NN : N * N = a0 ^ 2 + b0 ^ 2 := Real.mul_self_sqrt (by positivity)
  obtain ⟨Aval, Aa, Ah, ⟨N1, N3⟩, rhoF, rho_hi, rho_lo⟩ := modA_facts (M := M) Aok Aerr Alo Ahi
  rw [← hN] at Ah N1 N3 rho_hi
  have u0 := u_nonneg
  have us := u_small
  have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
  have eta1 : etaMin ≤ u ^ 2 / 100 := by
    refine le_trans eta_tiny ?_
    have h1 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := le2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-113 : ℤ) = (2 : ℝ) ^ (-106 : ℤ) / 128 := by
      rw [show (-113 : ℤ) = -106 + -7 by norm_num, ← mul2]; norm_num
    have := (pos2 (-106)).le
    rw [h1]; zlin
  set h := fc_ldexp M y (-e) with hh
  set G := padd M (fc_prod M h h) (pneg A) with hG
  have cnd := judge_ite hl.fin rpass
  rw [if_pos cnd] at rpass ⊢
  have half := lit_p M (1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num)
  have four := lit_n M 4 4 (by norm_num) (by norm_num)
  have fh : h.IsFin := between half.1 four.1 cnd.1 cnd.2
  have h1 := (le_fin half.1 fh).1 cnd.1
  have h2 := (le_fin fh four.1).1 cnd.2
  rw [half.2] at h1
  rw [four.2] at h2
  obtain ⟨fy, hex, herr⟩ := ldexp_fin (M := M) (y := y) (n := -e) (by omega) (by omega) fh
  rw [← hh] at hex herr
  have hv : h.val = y.val * (2 : ℝ) ^ (-e) := by
    refine hex (unb_scale (isFloat64Unbounded_val fy) ?_)
    by_contra c
    have c' := (not_le.1 c).le
    have h3 := tri_diff h.val (y.val * (2 : ℝ) ^ (-e))
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 :=
      le_trans (le2 (show (-1022 : ℤ) ≤ -3 by norm_num)) (by norm_num)
    have h5 := le_abs_self h.val
    have h6 : etaMin ≤ 1 / 8 := le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -3 by norm_num)) (by norm_num))
    zlin
  have ha : h.abs.IsFin := isFin_abs_iff.2 fh
  have two_e : IsFloat64 (float64Two.val * A.h.val) := by
    rw [val_float64Two]
    obtain ⟨⟨m, k, hm, hk, hmk⟩, -⟩ := isFloat64_val Aok.fh
    refine ⟨⟨m, k + 1, hm, by omega, ?_⟩, ?_⟩
    · rw [hmk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    · rw [abs_of_pos (by zlin [Ah.1])]
      exact le_trans (by zlin [Ah.2.1] : (2 : ℝ) * A.h.val ≤ 20) (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have m2 : (M.mul_rn float64Two A.h).IsFin ∧ (M.mul_rn float64Two A.h).val = 2 * A.h.val := by
    rw [mul_rn_of_exact M isFin_float64Two Aok.fh two_e]
    exact ⟨trivial, by rw [val_finite, val_float64Two]⟩
  obtain ⟨fG, ev, fv, v0, vl, -, qq⟩ := vq hl (nonNegOrInf_abs _) m2.1 (by rw [m2.2]; zlin [Ah.1]) rpass
  rw [ev]
  set v := (M.div_rn G.h.abs (M.mul_rn float64Two A.h)).val
  rw [val_abs, m2.2] at qq
  have fG' := isFin_abs_iff.1 fG
  have sm1 : |(pneg A).l.val| ≤ u * |(pneg A).h.val| := pneg_small Aok.small
  have pfin : (fc_prod M h h).l.IsFin := by
    have hf := fG'
    rw [hG, padd_eq, fc_sum_h] at hf
    obtain ⟨-, fx⟩ := add_rn_isFin_args M hf
    obtain ⟨-, ft⟩ := add_rn_isFin_args M fx
    exact (add_rn_isFin_args M ft).1
  obtain ⟨-, -, pok, perr, -⟩ := fc_prod_of_fin (M := M) (fc_prod_h_of_l pfin)
  obtain ⟨-, -, Gok, Gerr⟩ := padd_of_fin (M := M) pok.small sm1 (by rw [← hG]; exact fG')
  rw [← hG, pneg_val, abs_neg, Aa, ← sub_eq_add_neg] at Gerr
  refine ⟨fy, ?_⟩
  have h25 : |h.val| ≤ 4 := by rw [abs_of_nonneg (by zlin)]; exact h2
  have hsq : h.val * h.val ≤ 16 := by
    have := mul_le_mul h2 h2 (by zlin) (by norm_num); zlin
  have ps : |(fc_prod M h h).val| ≤ 17 := by
    have h3 := tri_diff (fc_prod M h h).val (h.val * h.val)
    rw [abs_of_nonneg (mul_self_nonneg h.val)] at h3
    have := eta_le_one
    zlin
  -- `G` against `h² - N²`
  have Gr : |G.val - (h.val ^ 2 - N * N)| ≤ 220 * u ^ 2 := by
    have h3 := abs_sub_le G.val ((fc_prod M h h).val - A.val) (h.val ^ 2 - N * N)
    have h4 : |(fc_prod M h h).val - A.val - (h.val ^ 2 - N * N)| ≤ etaMin / 2 + 100 * u ^ 2 := by
      have e3 : (fc_prod M h h).val - A.val - (h.val ^ 2 - N * N)
          = ((fc_prod M h h).val - h.val * h.val) + -(A.val - (a0 ^ 2 + b0 ^ 2)) := by rw [NN]; ring
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]; zlin
    have h5 := mul_le_mul_of_nonneg_left (show |(fc_prod M h h).val| + A.val ≤ 26 by zlin [Aval.2])
      (show 0 ≤ 4 * u ^ 2 by positivity)
    have := sq_nonneg u
    zlin
  have key : |h.val ^ 2 - N * N| ≤ 2 * (N * N) * (v * (1 + 8 * u) + 120 * u ^ 2) := by
    have h3 : |G.h.val| ≤ (v + u ^ 2 / 100) * (1 + 2 * u) * (2 * ((1 + 3 * u) * (N * N))) := by
      refine qq.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by zlin) (by zlin)) ?_
        (by zlin [Ah.1]) ?_)
      · exact mul_le_mul_of_nonneg_left Ah.2.2 (by norm_num)
      · have : 0 ≤ u ^ 2 / 100 := by positivity
        exact mul_nonneg (by zlin) (by zlin)
    have h4 : |G.val| ≤ (1 + u) * |G.h.val| := val_le Gok.small
    have h5 := h4.trans (mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + u by zlin))
    have w0 : 0 ≤ v + u ^ 2 / 100 := by have := sq_nonneg u; zlin
    have c : (1 + u) * ((1 + 2 * u) * (1 + 3 * u)) ≤ 1 + 8 * u := by unfold u; norm_num
    have h6 : (1 + u) * ((v + u ^ 2 / 100) * (1 + 2 * u) * (2 * ((1 + 3 * u) * (N * N))))
        ≤ 2 * (N * N) * ((v + u ^ 2 / 100) * (1 + 8 * u)) := by
      have := mul_le_mul_of_nonneg_left c (mul_nonneg w0 (show 0 ≤ 2 * (N * N) by positivity))
      zlin
    have h7 : (v + u ^ 2 / 100) * (1 + 8 * u) ≤ v * (1 + 8 * u) + u ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show 1 + 8 * u ≤ 100 by zlin) (show 0 ≤ u ^ 2 / 100 by positivity)
      zlin
    have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 2 * (N * N) by positivity)
    have h9 : |h.val ^ 2 - N * N| ≤ |G.val| + 220 * u ^ 2 := by
      have := tri_diff (h.val ^ 2 - N * N) G.val
      rw [abs_sub_comm (h.val ^ 2 - N * N)] at this
      zlin
    have h10 := mul_le_mul_of_nonneg_left (show 1 ≤ N * N by rw [NN]; exact Alo)
      (show 0 ≤ 220 * u ^ 2 by positivity)
    have := sq_nonneg u
    zlin
  set w := v * (1 + 8 * u) + 120 * u ^ 2 with hw
  have w0 : 0 ≤ w := by
    have := mul_nonneg v0 (show (0 : ℝ) ≤ 1 + 8 * u by zlin)
    have := sq_nonneg u
    zlin
  have ws : w ≤ 1 / 10 ^ 9 := by
    have h3 : v ≤ (2 : ℝ) ^ (-45 : ℤ) := vl.trans hl.near
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 + 8 * u by zlin)
    have c : (2 : ℝ) ^ (-45 : ℤ) * (1 + 8 * u) + 120 * u ^ 2 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
    zlin
  have d1 : |h.val - N| ≤ N * w * (1 + 2 * w) := by
    have hpos : 0 < h.val + N := by zlin
    have h3 : |h.val - N| * (h.val + N) ≤ 2 * (N * N) * w := by
      rw [← abs_of_pos hpos, ← abs_mul, show (h.val - N) * (h.val + N) = h.val ^ 2 - N * N by ring]
      exact key
    have h4 : |h.val - N| ≤ 2 * N * w := by
      refine le_of_mul_le_mul_right ?_ hpos
      refine h3.trans ?_
      have h5 : N ≤ h.val + N := by zlin
      have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * N * w by
        have := mul_nonneg (show 0 ≤ N by zlin) w0; zlin)
      zlin
    have h5 : 2 * N * (1 - w) ≤ h.val + N := by
      have := (abs_le.1 h4).1; zlin
    have h6 : |h.val - N| * (1 - w) ≤ N * w := by
      have h7 := (mul_le_mul_of_nonneg_left h5 (abs_nonneg (h.val - N))).trans h3
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * N by zlin)
      zlin
    refine le_of_mul_le_mul_right (h6.trans ?_) (show (0 : ℝ) < 1 - w by zlin)
    have c : 1 ≤ (1 + 2 * w) * (1 - w) := by
      have := mul_le_mul_of_nonneg_left (show w ≤ 1 / 2 by zlin) w0
      zlin
    have := mul_le_mul_of_nonneg_left c (mul_nonneg (show 0 ≤ N by zlin) w0)
    zlin
  have d2 : |h.val - N| ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) * N := by
    refine d1.trans ?_
    have h3 : w * (1 + 2 * w) ≤ v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ) := by
      have h4 : v ≤ (2 : ℝ) ^ (-45 : ℤ) := vl.trans hl.near
      have h5 : w ≤ (2 : ℝ) ^ (-44 : ℤ) := by
        have h6 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 1 + 8 * u by zlin)
        have c : (2 : ℝ) ^ (-45 : ℤ) * (1 + 8 * u) + 120 * u ^ 2 ≤ (2 : ℝ) ^ (-44 : ℤ) := by
          unfold u; norm_num
        zlin
      have h7 := mul_le_mul_of_nonneg_left (show 1 + 2 * w ≤ 1 + 2 * (2 : ℝ) ^ (-44 : ℤ) by zlin) w0
      have c1 : (1 + 8 * u) * (1 + 2 * (2 : ℝ) ^ (-44 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) := by unfold u; norm_num
      have c2 : 120 * u ^ 2 * (1 + 2 * (2 : ℝ) ^ (-44 : ℤ)) ≤ (2 : ℝ) ^ (-90 : ℤ) := by unfold u; norm_num
      have h8 := mul_le_mul_of_nonneg_left c1 v0
      have e9 : w * (1 + 2 * (2 : ℝ) ^ (-44 : ℤ))
          = v * ((1 + 8 * u) * (1 + 2 * (2 : ℝ) ^ (-44 : ℤ))) + 120 * u ^ 2 * (1 + 2 * (2 : ℝ) ^ (-44 : ℤ)) := by
        rw [hw]; ring
      zlin
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ N by zlin)
    zlin
  have d3 : |y.val - N * (2 : ℝ) ^ e|
      ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) * (N * (2 : ℝ) ^ e) := by
    rw [← mul_assoc]
    have e3 : y.val - N * (2 : ℝ) ^ e = (h.val - N) * (2 : ℝ) ^ e := by
      rw [hv, sub_mul, mul_assoc, mul2, neg_add_cancel, zpow_zero, mul_one]
    rw [e3, abs_mul, abs2]
    exact mul_le_mul_of_nonneg_right d2 (pos2 e).le
  exact mkClaim fv v0 vl d3 (mul_nonneg (Real.sqrt_nonneg _) (pos2 e).le) (le2 (by norm_num)) (le2 (by norm_num))

lemma loss_facts {loss : Float64Val} (floss : loss.IsFin) (l1 : 1 ≤ loss.val ∧ loss.val ≤ 16) {e : ℤ}
    (elo : -1074 ≤ e) (ehi : e ≤ -1022) :
    (fc_loss M loss e).IsFin ∧ (fc_loss M loss e).val = loss.val * (2 : ℝ) ^ (-1074 - e) ∧
    (2 : ℝ) ^ (-52 : ℤ) ≤ (fc_loss M loss e).val ∧ (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10)))).IsFin ∧
    (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10)))).val ≤ (1 + 2 * u) * ((fc_loss M loss e).val * (1 - (2 : ℝ) ^ (-10 : ℤ))) := by
  have u0 := u_nonneg
  have us := u_small
  set L := fc_loss M loss e with hL
  have big16 : (16 : ℝ) ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have := le2 (show (4 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at this; exact this
  have lossm : |loss.val| ≤ 16 := by rw [abs_of_nonneg (by zlin)]; exact l1.2
  have p2 : (2 : ℝ) ^ (-1074 - e) ≤ 1 := by
    have := le2 (show -1074 - e ≤ 0 by omega); rwa [zpow_zero] at this
  have fL : L.IsFin := by
    refine ldexp_ok (by omega) (by omega) floss (le_trans ?_ big16)
    rw [abs_mul, abs2]
    have := mul_le_mul lossm p2 (pos2 _).le (by norm_num)
    zlin
  have Lv : L.val = loss.val * (2 : ℝ) ^ (-1074 - e) := by
    refine (ldexp_fin (M := M) (by omega) (by omega) fL).2.1 ?_
    obtain ⟨m, k, hm, hk, hmk⟩ := isFloat64Unbounded_val floss
    by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ |loss.val * (2 : ℝ) ^ (-1074 - e)|
    · exact unb_scale (isFloat64Unbounded_val floss) c
    · exfalso
      apply c
      rw [abs_mul, abs2, abs_of_nonneg (show 0 ≤ loss.val by zlin)]
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1074 - e) := le2 (by omega)
      have := mul_le_mul l1.1 h1 (pos2 _).le (by zlin)
      zlin
  have L52 : (2 : ℝ) ^ (-52 : ℤ) ≤ L.val := by
    rw [Lv]
    have h1 : (2 : ℝ) ^ (-52 : ℤ) ≤ (2 : ℝ) ^ (-1074 - e) := le2 (by omega)
    have := mul_le_mul l1.1 h1 (pos2 _).le (by zlin)
    zlin
  have L16 : L.val ≤ 16 := by
    rw [Lv]
    have := mul_le_mul l1.2 p2 (pos2 _).le (by norm_num)
    zlin
  have w10 := fc_pow2_exact (M := M) (n := -10) (by norm_num) (by norm_num)
  have s10 : (M.sub_rn float64One (fc_pow2 M (-10))).IsFin ∧
      (M.sub_rn float64One (fc_pow2 M (-10))).val = 1 - (2 : ℝ) ^ (-10 : ℤ) := by
    have un : IsFloat64Unbounded (float64One.val - (fc_pow2 M (-10)).val) := by
      rw [val_float64One, w10.2]
      have e1 : (1 : ℝ) - (2 : ℝ) ^ (-10 : ℤ) = ((1023 : ℤ) : ℝ) * (2 : ℝ) ^ (-10 : ℤ) := by norm_num
      rw [e1]; exact isFloat64Unbounded_dyadic (by norm_num) (by norm_num)
    have b1 : |float64One.val - (fc_pow2 M (-10)).val| ≤ 1 := by
      rw [val_float64One, w10.2]; norm_num [abs_of_pos]
    have f : (M.sub_rn float64One (fc_pow2 M (-10))).IsFin :=
      sub_fin isFin_float64One w10.1 (b1.trans one_le_omegaMax)
    exact ⟨f, by rw [sub_rn_val M f, rn_of_unbounded M un, val_float64One, w10.2]⟩
  have c10 : (0 : ℝ) < 1 - (2 : ℝ) ^ (-10 : ℤ) ∧ 1 - (2 : ℝ) ^ (-10 : ℤ) ≤ 1 := by norm_num
  have Lc : L.val * (1 - (2 : ℝ) ^ (-10 : ℤ)) ≤ 16 := by
    have := mul_le_mul L16 c10.2 c10.1.le (by norm_num); zlin
  have fm : (M.mul_rn L (M.sub_rn float64One (fc_pow2 M (-10)))).IsFin := by
    refine mul_fin fL s10.1 ?_
    rw [s10.2, abs_of_nonneg (mul_nonneg (le_trans (pos2 _).le L52) c10.1.le)]
    exact Lc.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have mv : (M.mul_rn L (M.sub_rn float64One (fc_pow2 M (-10)))).val
      ≤ (1 + 2 * u) * (L.val * (1 - (2 : ℝ) ^ (-10 : ℤ))) := by
    rw [mul_rn_val M fm, s10.2]
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ L.val * (1 - (2 : ℝ) ^ (-10 : ℤ)) := by
      have := mul_le_mul L52 (show (1 : ℝ) / 2 ≤ 1 - (2 : ℝ) ^ (-10 : ℤ) by norm_num) (by norm_num)
        (le_trans (pos2 _).le L52)
      have e1 : (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-52 : ℤ) * (1 / 2) := by norm_num
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-53 : ℤ) := le2 (by norm_num)
      zlin
    have h2 := rn_le_of_normal M h1
    have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 2 * u by zlin)
      (mul_nonneg (le_trans (pos2 _).le L52) c10.1.le)
    zlin
  exact ⟨fL, Lv, L52, fm, mv⟩

private lemma mod_dist {h N Av Gv Gh P d r L Lv1 : ℝ} (h00 : 0 ≤ h) (N1 : 1 ≤ N) (N3 : N ≤ 3)
    (Aerr : |Av - N * N| ≤ 100 * u ^ 2) (Av9 : Av ≤ 9) (Gok : |Gv| ≤ (1 + u) * |Gh|)
    (Gerr : |Gv - (P - Av)| ≤ 4 * u ^ 2 * (|P| + Av)) (perr : |P - h * h| ≤ etaMin / 2)
    (hG1 : |Gh| ≤ (Lv1 * (1 + 6 * u) + 2 * etaMin) * d) (Lv10 : 0 ≤ Lv1)
    (hLv1 : Lv1 = L * (1 - (2 : ℝ) ^ (-10 : ℤ))) (dle : d ≤ (1 + u) * (h + r)) (rho_hi : r ≤ (1 + 5 * u) * N)
    (L52 : (2 : ℝ) ^ (-52 : ℤ) ≤ L) : |h - N| ≤ L := by
  have u0 := u_nonneg
  have us := u_small
  have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
  have eta1 : etaMin ≤ u ^ 2 / 100 := by
    refine le_trans eta_tiny ?_
    have h1 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := le2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-113 : ℤ) = (2 : ℝ) ^ (-106 : ℤ) / 128 := by
      rw [show (-113 : ℤ) = -106 + -7 by norm_num, ← mul2]; norm_num
    have := (pos2 (-106)).le
    rw [h1]; zlin
  have hN : |h ^ 2 - N * N| ≤ |Gv| + 4 * u ^ 2 * h ^ 2 + 150 * u ^ 2 := by
    have hh0 : 0 ≤ h * h := mul_self_nonneg _
    have Pa : |P| ≤ h * h + etaMin / 2 := by
      have := tri_diff P (h * h)
      rw [abs_of_nonneg hh0] at this
      zlin
    have Gr : |Gv - (h ^ 2 - N * N)| ≤ etaMin / 2 + 100 * u ^ 2 + 4 * u ^ 2 * (h ^ 2 + etaMin / 2 + 9) := by
      have h3 := abs_sub_le Gv (P - Av) (h ^ 2 - N * N)
      have h4 : |P - Av - (h ^ 2 - N * N)| ≤ etaMin / 2 + 100 * u ^ 2 := by
        have e3 : P - Av - (h ^ 2 - N * N)
            = (P - h * h) + -(Av - N * N) := by ring
        rw [e3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]; zlin
      have h5 := mul_le_mul_of_nonneg_left (show |P| + Av ≤ h ^ 2 + etaMin / 2 + 9 by
        have := Av9; rw [sq]; zlin) (show 0 ≤ 4 * u ^ 2 by positivity)
      zlin
    have h6 := tri_diff (h ^ 2 - N * N) Gv
    rw [abs_sub_comm (h ^ 2 - N * N)] at h6
    have s1 : etaMin / 2 + 4 * u ^ 2 * (etaMin / 2) ≤ u ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show 4 * u ^ 2 ≤ 1 by zlin) (show 0 ≤ etaMin / 2 by
        have := etaMin_nonneg; zlin)
      have := sq_nonneg u
      zlin
    have := sq_nonneg u
    zlin
  set L' := Lv1 * (1 + 6 * u) + 2 * etaMin with hL'
  have L'0 : 0 ≤ L' := by
    have := mul_nonneg Lv10 (show (0 : ℝ) ≤ 1 + 6 * u by zlin)
    have := etaMin_nonneg
    zlin
  have dist : |h - N| * (1 - 4 * u ^ 2) ≤ L' * (1 + 10 * u) + 8 * u ^ 2 * N + 150 * u ^ 2 := by
    set s := h + N with hs
    have s1 : 1 ≤ s := by zlin
    set D := |h - N| with hD
    have D0 : 0 ≤ D := abs_nonneg _
    have h1 : D * s = |h ^ 2 - N * N| := by
      rw [hD, ← abs_of_nonneg (show 0 ≤ s by zlin), ← abs_mul]; congr 1; rw [hs]; ring
    have h2 : |Gv| ≤ L' * (1 + 10 * u) * s := by
      have e1 : |Gv| ≤ (1 + u) * |Gh| := Gok
      have e2 : h + r ≤ (1 + 5 * u) * s := by
        have := mul_nonneg (show 0 ≤ 5 * u by zlin) h00
        rw [hs]; zlin
      have e3 : d ≤ (1 + u) * ((1 + 5 * u) * s) :=
        dle.trans (mul_le_mul_of_nonneg_left e2 (by zlin))
      have e4 := hG1.trans (mul_le_mul_of_nonneg_left e3 L'0)
      have e5 := e1.trans (mul_le_mul_of_nonneg_left e4 (show (0 : ℝ) ≤ 1 + u by zlin))
      have c : (1 + u) * ((1 + u) * (1 + 5 * u)) ≤ 1 + 10 * u := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_right c (mul_nonneg L'0 (show 0 ≤ s by zlin))
      zlin
    have h3 : h ^ 2 ≤ s * s := by
      rw [sq]; exact mul_le_mul (by zlin) (by zlin) h00 (by zlin)
    have h4 : D * s ≤ (L' * (1 + 10 * u) + 4 * u ^ 2 * s + 150 * u ^ 2) * s := by
      rw [h1]
      refine hN.trans ?_
      have e1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * u ^ 2 by positivity)
      have e2 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 150 * u ^ 2 by positivity)
      zlin
    have h5 : D ≤ L' * (1 + 10 * u) + 4 * u ^ 2 * s + 150 * u ^ 2 :=
      le_of_mul_le_mul_right h4 (by zlin)
    have h6 : s ≤ 2 * N + D := by
      have := (abs_le.1 (le_of_eq hD.symm)).2
      rw [hs]; zlin
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 4 * u ^ 2 by positivity)
    zlin
  have fin_ : |h - N| ≤ L := by
    have pos : (0 : ℝ) < 1 - 4 * u ^ 2 := by unfold u; norm_num
    refine le_of_mul_le_mul_right (dist.trans ?_) pos
    have h1 := mul_le_mul_of_nonneg_left N3 (show 0 ≤ 8 * u ^ 2 by positivity)
    have e1 : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := le_trans eta_tiny (le2 (by norm_num))
    have h2 : L' * (1 + 10 * u)
        ≤ L * ((1 - (2 : ℝ) ^ (-10 : ℤ)) * (1 + 6 * u) * (1 + 10 * u)) + (2 : ℝ) ^ (-190 : ℤ) := by
      have h3 := mul_le_mul_of_nonneg_right (show 2 * etaMin * (1 + 10 * u) ≤ (2 : ℝ) ^ (-190 : ℤ) by
        have h4 := mul_le_mul e1 (show 2 * (1 + 10 * u) ≤ 4 by zlin) (by zlin) (pos2 _).le
        have h5 : (2 : ℝ) ^ (-200 : ℤ) * 4 ≤ (2 : ℝ) ^ (-190 : ℤ) := by norm_num
        zlin) (le_of_lt one_pos)
      rw [mul_one] at h3
      rw [hL', hLv1]; zlin
    have L0 : 0 ≤ L := le_trans (pos2 _).le L52
    have c : (1 - (2 : ℝ) ^ (-10 : ℤ)) * (1 + 6 * u) * (1 + 10 * u)
        ≤ 1 - 4 * u ^ 2 - (2 : ℝ) ^ (-11 : ℤ) := by unfold u; norm_num
    have h6 := mul_le_mul_of_nonneg_left c L0
    have h7 : (2 : ℝ) ^ (-190 : ℤ) + 24 * u ^ 2 + 150 * u ^ 2 ≤ L * (2 : ℝ) ^ (-11 : ℤ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right L52 (pos2 _).le)
      unfold u; norm_num
    zlin
  exact fin_

private lemma mod_loss {y loss : Float64Val} (floss : loss.IsFin) (l1 : 1 ≤ loss.val ∧ loss.val ≤ 16)
  (c4 : y.IsFin) (y0 : 0 ≤ y.val) {a0 b0 : ℝ} {A : Pr} (Aok : A.Ok)
  (Aerr : |A.val - (a0 ^ 2 + b0 ^ 2)| ≤ 100 * u ^ 2) (Alo : 1 ≤ a0 ^ 2 + b0 ^ 2) (Ahi : a0 ^ 2 + b0 ^ 2 ≤ 8)
  {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (ea : |a.val - a0| ≤ etaMin) (eb : |b.val - b0| ≤ etaMin)
  (hAdef : A = padd M (fc_prod M a a) (fc_prod M b b)) (ba : |a0| ≤ 2) (bb : |b0| ≤ 2)
  {e : ℤ} (elo : -1074 ≤ e) (ehi : e ≤ 1023)
  (c5 : (M.sqrt_rn A.h).lt (fc_ldexp M float64One (-1022 - e)))
  (c8 : (M.div_rn (padd M (fc_prod M (fc_ldexp M y (-e)) (fc_ldexp M y (-e))) (pneg A)).h.abs (M.add_rn (fc_ldexp M y (-e)) (M.sqrt_rn A.h))).le (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10))))) :
  |y.val - Real.sqrt (a0 ^ 2 + b0 ^ 2) * (2 : ℝ) ^ e| ≤ loss.val * etaMin ∧
    Real.sqrt (a0 ^ 2 + b0 ^ 2) * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1022 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)) := by
  set N := Real.sqrt (a0 ^ 2 + b0 ^ 2) with hN
  have NN : N * N = a0 ^ 2 + b0 ^ 2 := Real.mul_self_sqrt (by positivity)
  obtain ⟨Aval, Aa, Ah, ⟨N1, N3⟩, rhoF, rho_hi, rho_lo⟩ := modA_facts (M := M) Aok Aerr Alo Ahi
  rw [← hN] at Ah N1 N3 rho_hi
  have u0 := u_nonneg
  have us := u_small
  have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
  have eta1 : etaMin ≤ u ^ 2 / 100 := by
    refine le_trans eta_tiny ?_
    have h1 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := le2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-113 : ℤ) = (2 : ℝ) ^ (-106 : ℤ) / 128 := by
      rw [show (-113 : ℤ) = -106 + -7 by norm_num, ← mul2]; norm_num
    have := (pos2 (-106)).le
    rw [h1]; zlin
  set h := fc_ldexp M y (-e) with hh
  set G := padd M (fc_prod M h h) (pneg A) with hG
  have rhov := sqrt_rn_val M rhoF
  set rho := M.sqrt_rn A.h with hrho
  set off := M.div_rn G.h.abs (M.add_rn h rho) with hoff
  have one1 : (fc_ldexp M float64One (-1022 - e)).IsFin := by
    refine ldexp_ok (by omega) (by omega) isFin_float64One ?_
    rw [val_float64One, one_mul, abs2]; exact le2 (by omega)
  have c5' := (lt_fin rhoF one1).1 c5
  have l2 := ldexp_fin (M := M) (y := float64One) (n := -1022 - e) (by omega) (by omega) one1
  rw [val_float64One, one_mul] at l2
  have n0 : 0 ≤ -1022 - e := by
    by_contra c
    have h1 : (2 : ℝ) ^ (-1022 - e) ≤ (2 : ℝ) ^ (-1 : ℤ) := le2 (by omega)
    have h2 := (abs_le.1 l2.2.2).2
    have h3 : etaMin ≤ 1 / 10 := le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -4 by norm_num)) (by norm_num))
    rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h1
    zlin
  have l3 : (fc_ldexp M float64One (-1022 - e)).val = (2 : ℝ) ^ (-1022 - e) :=
    l2.2.1 (isFloat64Unbounded_zpow (by omega))
  rw [l3] at c5'
  set n := -1022 - e with hn
  have sq2 : Real.sqrt A.h.val < (2 : ℝ) ^ n := by
    by_contra c
    rw [not_lt] at c
    have := le_rn_of_le M (isFloat64Unbounded_zpow (show -1074 ≤ n by omega)) c
    rw [← rhov] at this
    zlin
  have Ah4 : A.h.val < (2 : ℝ) ^ (n + n) := by
    have h1 := mul_lt_mul'' sq2 sq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by zlin [Ah.1]), mul2] at h1
  have Av4 : A.val < (2 : ℝ) ^ (n + n) := by
    by_contra c
    rw [not_lt] at c
    have h1 := le_rn_of_le M (isFloat64Unbounded_zpow (show -1074 ≤ n + n by omega)) c
    have Ahr : A.h.val = M.rn A.val := by
      have hf : (padd M (fc_prod M a a) (fc_prod M b b)).h.IsFin := by rw [← hAdef]; exact Aok.fh
      have e2 : A.h = M.add_rn (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).h
          (M.add_rn (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l
            (M.add_rn (fc_prod M a a).l (fc_prod M b b).l)) := by
        rw [hAdef, padd_eq, fc_sum_h]
      have f2 := Aok.fh
      rw [e2] at f2
      have v2 := add_rn_val M f2
      rw [← e2] at v2
      rw [v2]
      congr 1
      have hb : |(M.add_rn (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l
          (M.add_rn (fc_prod M a a).l (fc_prod M b b).l)).val| < omegaMax := by
        by_contra c2
        have f3 := (add_rn_isFin_args M f2).2
        have f4 : (fc_sum M (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).h
            (M.add_rn (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l
              (M.add_rn (fc_prod M a a).l (fc_prod M b b).l))).h.IsFin := by rw [fc_sum_h]; exact f2
        have f5 := (add_rn_isFin_args M f2).1
        rw [fc_sum_h] at f5
        have big1 : |(M.add_rn (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l
            (M.add_rn (fc_prod M a a).l (fc_prod M b b).l)).val| ≤ 1 := by
          obtain ⟨fe, ft⟩ := add_rn_isFin_args M f3
          obtain ⟨fx, fz⟩ := add_rn_isFin_args M ft
          obtain ⟨-, -, sok, sv⟩ := fc_sum_of_l fe
          obtain ⟨o1, -, s1⟩ : (fc_prod M a a).Ok ∧ True ∧ |(fc_prod M a a).h.val| ≤ 6 := by
            have cv : |a.val| ≤ 21 / 10 := by
              have := tri_diff a.val a0
              have := eta_le_one
              have h3 : etaMin ≤ 1 / 10 :=
                le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -4 by norm_num)) (by norm_num))
              zlin
            have c3 : |a.val * a.val| ≤ 45 / 10 := by
              rw [abs_mul]; have := mul_le_mul cv cv (abs_nonneg _) (by norm_num); zlin
            obtain ⟨ok, -, -⟩ := fc_prod_ok (M := M) fa fa (c3.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))
            refine ⟨ok, trivial, ?_⟩
            rw [fc_prod_h, mul_rn_val M (by rw [← fc_prod_h]; exact ok.fh)]
            exact abs_rn_le_of_abs_le M (by simpa using isFloat64Unbounded_int (n := 6) (by norm_num))
              (c3.trans (by norm_num))
          obtain ⟨o2, -, s2⟩ : (fc_prod M b b).Ok ∧ True ∧ |(fc_prod M b b).h.val| ≤ 6 := by
            have cv : |b.val| ≤ 21 / 10 := by
              have := tri_diff b.val b0
              have h3 : etaMin ≤ 1 / 10 :=
                le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -4 by norm_num)) (by norm_num))
              zlin
            have c3 : |b.val * b.val| ≤ 45 / 10 := by
              rw [abs_mul]; have := mul_le_mul cv cv (abs_nonneg _) (by norm_num); zlin
            obtain ⟨ok, -, -⟩ := fc_prod_ok (M := M) fb fb (c3.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))
            refine ⟨ok, trivial, ?_⟩
            rw [fc_prod_h, mul_rn_val M (by rw [← fc_prod_h]; exact ok.fh)]
            exact abs_rn_le_of_abs_le M (by simpa using isFloat64Unbounded_int (n := 6) (by norm_num))
              (c3.trans (by norm_num))
          have sh : |(fc_sum M (fc_prod M a a).h (fc_prod M b b).h).h.val| ≤ 13 := by
            have h1 := h_le sok.small
            rw [sv] at h1
            have h2 := abs_add_le (fc_prod M a a).h.val (fc_prod M b b).h.val
            have := mul_le_mul (show 1 + 2 * u ≤ 101 / 100 by zlin)
              (show |(fc_prod M a a).h.val + (fc_prod M b b).h.val| ≤ 12 by zlin) (abs_nonneg _) (by norm_num)
            zlin
          have el : |(fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l.val| ≤ 1 / 100 := by
            refine sok.small.trans ?_
            have := mul_le_mul us sh (abs_nonneg _) (by norm_num)
            norm_num at this ⊢; zlin
          have xl : |(fc_prod M a a).l.val| ≤ 1 / 100 := by
            refine o1.small.trans ?_
            have := mul_le_mul us s1 (abs_nonneg _) (by norm_num)
            norm_num at this ⊢; zlin
          have zl : |(fc_prod M b b).l.val| ≤ 1 / 100 := by
            refine o2.small.trans ?_
            have := mul_le_mul us s2 (abs_nonneg _) (by norm_num)
            norm_num at this ⊢; zlin
          have tl : |(M.add_rn (fc_prod M a a).l (fc_prod M b b).l).val| ≤ 1 / 10 := by
            have h1 := add_rn_rel_err M ft
            have h2 := tri_diff (M.add_rn (fc_prod M a a).l (fc_prod M b b).l).val
              ((fc_prod M a a).l.val + (fc_prod M b b).l.val)
            have h3 := abs_add_le (fc_prod M a a).l.val (fc_prod M b b).l.val
            have := mul_le_mul us (show |(fc_prod M a a).l.val + (fc_prod M b b).l.val| ≤ 1 / 10 by zlin)
              (abs_nonneg _) (by norm_num)
            norm_num at this h2 ⊢; zlin
          have h1 := add_rn_rel_err M f3
          have h2 := tri_diff (M.add_rn (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l
              (M.add_rn (fc_prod M a a).l (fc_prod M b b).l)).val
            ((fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l.val
              + (M.add_rn (fc_prod M a a).l (fc_prod M b b).l).val)
          have h3 := abs_add_le (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l.val
            (M.add_rn (fc_prod M a a).l (fc_prod M b b).l).val
          have := mul_le_mul us (show |(fc_sum M (fc_prod M a a).h (fc_prod M b b).h).l.val
              + (M.add_rn (fc_prod M a a).l (fc_prod M b b).l).val| ≤ 1 / 5 by zlin)
            (abs_nonneg _) (by norm_num)
          norm_num at this h2 ⊢; zlin
        exact c2 (lt_of_le_of_lt big1 (lt_of_lt_of_le (by norm_num) ten_pow_100_le_omegaMax))
      have val2 := (fc_sum_of_fin (M := M) (a := (fc_sum M (fc_prod M a a).h (fc_prod M b b).h).h)
        (by rw [fc_sum_h]; exact f2) hb).2.2.2
      rw [← padd_eq, ← hAdef] at val2
      rw [val2]
    rw [← Ahr] at h1
    zlin
  have N4 : N ≤ (2 : ℝ) ^ n * (1 + (2 : ℝ) ^ (-60 : ℤ)) := by
    have h1 := (abs_le.1 Aerr).1
    have h2 : N * N * (1 - 100 * u ^ 2) < (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [mul2]
      have h3 := mul_le_mul_of_nonneg_left (show 1 ≤ N * N by rw [NN]; exact Alo)
        (show 0 ≤ 100 * u ^ 2 by positivity)
      zlin [NN]
    refine le_of_not_gt fun c => ?_
    have p := pos2 n
    have h3 := mul_lt_mul'' c c (mul_nonneg p.le (by positivity)) (mul_nonneg p.le (by positivity))
    have cc : 1 ≤ (1 + (2 : ℝ) ^ (-60 : ℤ)) * (1 + (2 : ℝ) ^ (-60 : ℤ)) * (1 - 100 * u ^ 2) := by
      unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_left cc (mul_self_nonneg ((2 : ℝ) ^ n))
    have pos : (0 : ℝ) < 1 - 100 * u ^ 2 := by unfold u; norm_num
    have h5 := mul_lt_mul_of_pos_right h3 pos
    zlin
  -- the loss
  obtain ⟨fL, Lv, L52, fm, mv⟩ := loss_facts (M := M) floss l1 elo (show e ≤ -1022 by omega)
  set L := fc_loss M loss e with hL
  have c10 : (0 : ℝ) < 1 - (2 : ℝ) ^ (-10 : ℤ) ∧ 1 - (2 : ℝ) ^ (-10 : ℤ) ≤ 1 := by norm_num
  -- the value of the card is finite after scaling
  have nny : NonNegOrInf y := nonNegOrInf_of_fin c4 y0
  have nnh : NonNegOrInf h := by
    have np : ∀ k : ℤ, -1074 ≤ k → k ≤ 1023 → NonNegOrInf (fc_pow2 M k) := by
      intro k k1 k2
      have := fc_pow2_exact (M := M) k1 k2
      exact nonNegOrInf_of_fin this.1 (by rw [this.2]; exact (pos2 k).le)
    rw [hh]
    unfold fc_ldexp
    dsimp only
    split_ifs <;> repeat' first
      | exact nny
      | apply nonNegOrInf_mul_rn
      | (apply np <;> omega)
  have off_le := c8
  have fh : h.IsFin := by
    by_contra nf
    have pn : (fc_prod M h h).l.IsFin → False := by
      intro f
      exact nf (fc_prod_of_fin (M := M) (fc_prod_h_of_l f)).1
    have Gn : ¬ G.h.IsFin := by
      intro f
      rw [hG, padd_eq, fc_sum_h] at f
      obtain ⟨-, fx⟩ := add_rn_isFin_args M f
      obtain ⟨-, ft⟩ := add_rn_isFin_args M fx
      exact pn (add_rn_isFin_args M ft).1
    have Gabs : G.h.abs = .posInf ∨ G.h.abs = .nan := by
      cases g : G.h with
      | finite z hz => exact absurd (by rw [g]; trivial) Gn
      | posInf => exact Or.inl rfl
      | negInf => exact Or.inl rfl
      | nan => exact Or.inr rfl
    have dv : M.add_rn h rho = .posInf ∨ M.add_rn h rho = .nan := by
      obtain ⟨r, hr, er⟩ := exists_finite_of_isFin rhoF
      rw [M.add_rn_eq, er]
      cases g : h with
      | finite z hz => exact absurd (by rw [g]; trivial) nf
      | posInf => exact Or.inl rfl
      | negInf => exact absurd g nnh.1
      | nan => exact Or.inr rfl
    have on : off = .nan := by
      rw [hoff]
      rcases Gabs with g | g
      · rcases dv with d | d
        · rw [g, d, M.div_rn_posInf_posInf]
        · rw [d, M.div_rn_nan_right]
      · rw [g, M.div_rn_nan_left]
    rw [on] at off_le
    obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin fm
    rw [ez] at off_le
    simp [Float64Val.le] at off_le
  obtain ⟨-, hex, -⟩ := ldexp_fin (M := M) (y := y) (n := -e) (by omega) (by omega) fh
  rw [← hh] at hex
  have hv : h.val = y.val * (2 : ℝ) ^ (-e) := by
    refine hex ?_
    have := unb_up (isFloat64Unbounded_val c4) (j := -e) (by omega)
    exact this
  have h00 : 0 ≤ h.val := by rw [hv]; exact mul_nonneg y0 (pos2 _).le
  have rho0 : 0 < rho.val := by zlin
  have rho0 : 0 < rho.val := by zlin
  have rho10 : rho.val ≤ 10 := by
    have := mul_le_mul (show 1 + 5 * u ≤ 2 by zlin) N3 (by zlin) (by norm_num)
    zlin
  -- the divisor of `off` is a positive number or `+inf`
  have dcase : M.add_rn h rho = .posInf ∨ ((M.add_rn h rho).IsFin ∧ 0 < (M.add_rn h rho).val) := by
    rw [add_rn_finite M fh rhoF]
    have hp : rho.val ≤ M.rn (h.val + rho.val) :=
      le_rn_of_le M (isFloat64Unbounded_val rhoF) (by zlin)
    unfold roundRNVal
    split_ifs with s1 s2
    · refine Or.inr ⟨trivial, ?_⟩
      change 0 < M.rn (h.val + rho.val)
      zlin
    · exact Or.inl rfl
    · exact absurd (show (0 : ℝ) < h.val + rho.val by zlin) s2
  have mF := fm
  set m := M.mul_rn L (M.sub_rn float64One (fc_pow2 M (-10))) with hm
  have fG : G.h.IsFin := by
    by_contra nf
    have Gabs : G.h.abs = .posInf ∨ G.h.abs = .nan := by
      cases g : G.h with
      | finite z hz => exact absurd (by rw [g]; trivial) nf
      | posInf => exact Or.inl rfl
      | negInf => exact Or.inl rfl
      | nan => exact Or.inr rfl
    have on : off = .posInf ∨ off = .nan := by
      rw [hoff]
      rcases Gabs with g | g
      · rcases dcase with d | ⟨d, d0⟩
        · right; rw [g, d, M.div_rn_posInf_posInf]
        · left
          obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin d
          rw [ez, val_finite] at d0
          rw [g, ez, M.div_rn_posInf_fin_ne z hz d0.ne', if_pos d0]
      · right; rw [g, M.div_rn_nan_left]
    rcases on with o | o <;> rw [o] at off_le
    · exact not_posInf_le mF off_le
    · obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin mF
      rw [ez] at off_le
      simp [Float64Val.le] at off_le
  have pfin : (fc_prod M h h).l.IsFin := by
    have hf := fG
    rw [hG, padd_eq, fc_sum_h] at hf
    obtain ⟨-, fx⟩ := add_rn_isFin_args M hf
    obtain ⟨-, ft⟩ := add_rn_isFin_args M fx
    exact (add_rn_isFin_args M ft).1
  obtain ⟨-, -, pok, perr, -⟩ := fc_prod_of_fin (M := M) (fc_prod_h_of_l pfin)
  have fhh : (M.mul_rn h h).IsFin := by rw [← fc_prod_h]; exact pok.fh
  have hbig : h.val ≤ (2 : ℝ) ^ (600 : ℤ) := by
    by_contra c
    rw [not_le] at c
    have h1 := mul_lt_mul'' c c (pos2 600).le (pos2 600).le
    rw [mul2] at h1
    have h2 := rn_mono M h1.le
    rw [rn_of_unbounded M (isFloat64Unbounded_zpow (show (-1074 : ℤ) ≤ 600 + 600 by norm_num)),
      ← mul_rn_val M fhh] at h2
    have h3 := le_trans (le_abs_self _) (abs_val_le_omegaMax fhh)
    have h4 := omegaMax_lt_two_zpow
    have h5 : (2 : ℝ) ^ (1024 : ℤ) ≤ (2 : ℝ) ^ (600 + 600 : ℤ) := le2 (by norm_num)
    zlin
  have fd : (M.add_rn h rho).IsFin ∧ 0 < (M.add_rn h rho).val := by
    rcases dcase with d | d
    · exfalso
      have f : (M.add_rn h rho).IsFin := by
        rw [add_rn_finite M fh rhoF, roundRNVal_isFin_iff]
        refine abs_rn_le_omegaMax M ?_
        rw [abs_of_nonneg (by zlin)]
        have h1 : (2 : ℝ) ^ (600 : ℤ) + 10 ≤ (2 : ℝ) ^ (700 : ℤ) := by
          have e1 : (10 : ℝ) ≤ (2 : ℝ) ^ (600 : ℤ) :=
            le_trans (show (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℤ) by norm_num) (le2 (by norm_num))
          have e2 : (2 : ℝ) * (2 : ℝ) ^ (600 : ℤ) = (2 : ℝ) ^ (601 : ℤ) := by
            rw [show (601 : ℤ) = 1 + 600 by norm_num, ← mul2, zpow_one]
          have e3 : (2 : ℝ) ^ (601 : ℤ) ≤ (2 : ℝ) ^ (700 : ℤ) := le2 (by norm_num)
          zlin
        have h2 := two_zpow_le_omegaMax (e := 700) (by norm_num)
        zlin
      rw [d] at f
      exact f
    · exact d
  have Ga : G.h.abs.IsFin := isFin_abs_iff.2 fG
  have q := quotient_of_le (M := M) (n := G.h.abs) (d := M.add_rn h rho) (lim := m) (nonNegOrInf_abs _)
    fd.1 fd.2 mF off_le
  obtain ⟨-, -, q0, ql, qe⟩ := q
  rw [val_abs] at qe
  obtain ⟨-, -, Gok, Gerr⟩ := padd_of_fin (M := M) pok.small (pneg_small Aok.small) (by rw [← hG]; exact fG)
  rw [← hG, pneg_val, abs_neg, Aa, ← sub_eq_add_neg] at Gerr
  set d := (M.add_rn h rho).val with hd
  set ov := (M.div_rn G.h.abs (M.add_rn h rho)).val with hov
  set P := (fc_prod M h h).val
  set Lv1 := L.val * (1 - (2 : ℝ) ^ (-10 : ℤ)) with hLv1
  have Lv10 : 0 ≤ Lv1 := mul_nonneg (le_trans (pos2 _).le L52) c10.1.le
  have hG1 : |G.h.val| ≤ (Lv1 * (1 + 6 * u) + 2 * etaMin) * d := by
    have h1 := (abs_le.1 qe).1
    have h2 : (1 - u) * (|G.h.val| / d) ≤ ov + etaMin / 2 := by zlin
    have h3 : ov ≤ (1 + 2 * u) * Lv1 := ql.trans mv
    have h4 : |G.h.val| / d ≤ Lv1 * (1 + 6 * u) + 2 * etaMin := by
      have pos : (0 : ℝ) < 1 - u := by zlin
      refine le_of_mul_le_mul_left ?_ pos
      refine h2.trans ?_
      have c : (1 + 2 * u) ≤ (1 - u) * (1 + 6 * u) := by unfold u; norm_num
      have := mul_le_mul_of_nonneg_right c Lv10
      have c2 : (1 : ℝ) ≤ (1 - u) * 2 := by zlin
      have := mul_le_mul_of_nonneg_right c2 etaMin_nonneg
      have := etaMin_nonneg
      zlin
    exact (div_le_iff₀ fd.2).1 h4
  have dle : d ≤ (1 + u) * (h.val + rho.val) := by
    have h1 := add_rn_rel_err M fd.1
    rw [abs_of_nonneg (show 0 ≤ h.val + rho.val by zlin)] at h1
    have := (abs_le.1 h1).2
    zlin
  have fin_ : |h.val - N| ≤ L.val := by
    refine mod_dist (Av := A.val) (Gv := G.val) (Gh := G.h.val) (P := P) (d := d) (r := rho.val) h00 N1 N3 ?_
      Aval.2 (val_le Gok.small) (by simpa [Aa] using Gerr) perr hG1 Lv10 rfl dle rho_hi L52
    rw [NN]; exact Aerr
  refine ⟨?_, ?_⟩
  · have e3 : y.val - N * (2 : ℝ) ^ e = (h.val - N) * (2 : ℝ) ^ e := by
      rw [hv, sub_mul, mul_assoc, mul2, neg_add_cancel, zpow_zero, mul_one]
    rw [e3, abs_mul, abs2]
    have := mul_le_mul_of_nonneg_right fin_ (pos2 e).le
    rw [Lv, mul_assoc, mul2, show -1074 - e + e = -1074 by ring, ← etaMin_eq] at this
    exact this
  · have h1 := mul_le_mul_of_nonneg_right N4 (pos2 e).le
    have e2 : (2 : ℝ) ^ n * (2 : ℝ) ^ e = (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [mul2, hn, show -1022 - e + e = -1022 by ring]
    rw [mul_right_comm, e2] at h1
    exact h1

open Classical in
theorem row_modulus : RowModulus M := by
  intro p q y lim loss hl hloss
  obtain ⟨floss, vloss⟩ := hloss
  unfold o_modulus
  by_cases c1 : p.abs = .posInf ∨ q.abs = .posInf
  · simp only [if_pos c1]
    refine ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss, fun _ fp fq => ?_⟩
    have no : ∀ z : Float64Val, z.IsFin → z.abs ≠ .posInf := fun z fz h => by
      have := isFin_abs_iff.2 fz; rw [h] at this; exact this.elim
    rcases c1 with c | c
    · exact absurd c (no p fp)
    · exact absurd c (no q fq)
  simp only [if_neg c1]
  by_cases c2 : p = .nan ∨ q = .nan
  · simp only [if_pos c2]
    refine ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss, fun _ fp fq => ?_⟩
    rcases c2 with c | c
    · rw [c] at fp; exact fp.elim
    · rw [c] at fq; exact fq.elim
  simp only [if_neg c2]
  have fin : ∀ z : Float64Val, z.abs ≠ .posInf → z ≠ .nan → z.IsFin := by
    intro z h1 h2
    cases z with
    | finite x hx => trivial
    | posInf => exact absurd rfl h1
    | negInf => exact absurd rfl h1
    | nan => exact absurd rfl h2
  push Not at c1 c2
  have fp := fin p c1.1 c2.1
  have fq := fin q c1.2 c2.2
  by_cases c3 : feq p float64Zero ∧ feq q float64Zero
  · simp only [if_pos c3]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_loss, fun h => absurd h exactly_not_nf⟩
    obtain ⟨a, b⟩ := exactly_pass h
    obtain ⟨fy, vy⟩ := feq_fin isFin_float64Zero a
    have p0 := (feq_fin isFin_float64Zero c3.1).2
    have q0 := (feq_fin isFin_float64Zero c3.2).2
    rw [val_float64Zero] at vy p0 q0
    refine ⟨fp, fq, fy, ?_⟩
    rw [b]
    have z : Real.sqrt (p.val ^ 2 + q.val ^ 2) = 0 := by rw [p0, q0]; norm_num
    exact claim_zero hl (by rw [vy, z, sub_self, abs_zero]) (Real.sqrt_nonneg _)
  simp only [if_neg c3]
  have h0 : p.val ≠ 0 ∨ q.val ≠ 0 := by
    by_contra c
    push Not at c
    exact c3 ⟨feq_of fp isFin_float64Zero (by rw [val_float64Zero]; exact c.1),
      feq_of fq isFin_float64Zero (by rw [val_float64Zero]; exact c.2)⟩
  obtain ⟨e, ee, elo, ehi, fa, fb, ea, eb, ba, bb, one⟩ := scaled (M := M) fp fq h0
  rw [ee]
  try dsimp only
  set a := fc_ldexp M p (-e)
  set b := fc_ldexp M q (-e)
  set a0 := p.val * (2 : ℝ) ^ (-e) with ha0
  set b0 := q.val * (2 : ℝ) ^ (-e) with hb0
  obtain ⟨Aok, Aerr, Alo, Ahi⟩ := modA (M := M) fa fb ea eb ba bb one
  set A := padd M (fc_prod M a a) (fc_prod M b b) with hAdef
  have rho_eq : Real.sqrt (p.val ^ 2 + q.val ^ 2) = Real.sqrt (a0 ^ 2 + b0 ^ 2) * (2 : ℝ) ^ e :=
    hypot_scale p.val q.val e
  obtain ⟨-, -, -, ⟨N1, N3⟩, rhoF, rho_hi, rho_lo⟩ := modA_facts (M := M) Aok Aerr Alo Ahi
  set N := Real.sqrt (a0 ^ 2 + b0 ^ 2) with hN
  by_cases c4 : ¬ y.IsFin
  · simp only [if_pos c4]
    refine ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss, fun h _ _ => ?_⟩
    obtain ⟨a1, a2⟩ := accept_nf h
    refine ⟨a1, ?_⟩
    have us := u_small
    have H := above_huge a2 rhoF (by zlin)
      (by
        have := mul_le_mul (show 1 + 5 * u ≤ 2 by zlin) N3 (by zlin) (by norm_num)
        zlin) (by omega)
    refine huge_from (w := N) (k := e) H ?_ rho_eq
    have c : 1 + 5 * u ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left c (show 0 ≤ N by zlin)
    zlin
  simp only [if_neg c4]
  push Not at c4
  set h := fc_ldexp M y (-e) with hh
  set G := padd M (fc_prod M h h) (pneg A) with hG
  set rr := judge (if (lit M (1 / 2)).le h ∧ h.le (lit M 4) then M.div_rn G.h.abs (M.mul_rn float64Two A.h)
    else .posInf) lim with hrr
  set rho := M.sqrt_rn A.h with hrho
  set off := M.div_rn G.h.abs (M.add_rn h rho) with hoff
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  -- passed
  · have rp : rr.code = .pass ∧ (if rr.code = .fail ∧ rho.lt (fc_ldexp M float64One (-1022 - e)) ∧
        float64Zero.lt loss ∧ float64Zero.le y ∧
        off.le (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10))))
        then (⟨rr.v, .byLoss⟩ : Res) else rr) = rr := by
      by_cases c : rr.code = .fail ∧ rho.lt (fc_ldexp M float64One (-1022 - e)) ∧ float64Zero.lt loss ∧
          float64Zero.le y ∧ off.le (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10))))
      · rw [if_pos c] at hp; cases hp
      · rw [if_neg c] at hp ⊢; exact ⟨hp, rfl⟩
    rw [rp.2]
    have rpass := rp.1
    rw [hrr] at rpass ⊢
    obtain ⟨fy, cl⟩ := mod_pass (M := M) (y := y) hl Aok Aerr Alo Ahi elo ehi rpass
    rw [← rho_eq] at cl
    exact ⟨fp, fq, fy, cl⟩
  -- passed by the loss near 0
  · have cond : rr.code = .fail ∧ rho.lt (fc_ldexp M float64One (-1022 - e)) ∧ float64Zero.lt loss ∧
        float64Zero.le y ∧ off.le (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10)))) := by
      by_cases c : rr.code = .fail ∧ rho.lt (fc_ldexp M float64One (-1022 - e)) ∧ float64Zero.lt loss ∧
          float64Zero.le y ∧ off.le (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10))))
      · exact c
      · rw [if_neg c] at hp
        exact absurd hp (by rw [hrr]; exact judge_not_loss)
    obtain ⟨-, c5, c6, c7, c8⟩ := cond
    have l1 : 1 ≤ loss.val ∧ loss.val ≤ 16 := by
      have h1 := (lt_fin isFin_float64Zero floss).1 c6
      rw [val_float64Zero] at h1
      rcases vloss with h | h
      · exact absurd h h1.ne'
      · exact h
    have y0 : 0 ≤ y.val := by
      have := (le_fin isFin_float64Zero c4).1 c7
      rwa [val_float64Zero] at this
    have res := mod_loss (M := M) floss l1 c4 y0 Aok Aerr Alo Ahi fa fb ea eb hAdef ba bb elo ehi c5 c8
    rw [← rho_eq] at res
    exact ⟨fp, fq, c4, res⟩
  -- not finite
  · exfalso
    by_cases c : rr.code = .fail ∧ rho.lt (fc_ldexp M float64One (-1022 - e)) ∧ float64Zero.lt loss ∧
        float64Zero.le y ∧ off.le (M.mul_rn (fc_loss M loss e) (M.sub_rn float64One (fc_pow2 M (-10))))
    · rw [if_pos c] at hp; cases hp
    · rw [if_neg c] at hp
      exact absurd hp (by rw [hrr]; exact judge_not_nf)

/-! ### `log` -/

/-- A double of at least `1/2` is a whole number of `2^-53`. -/
lemma dyad53 {y : ℝ} (hy : IsFloat64Unbounded y) (h : 1 / 2 ≤ y) : ∃ n : ℤ, y = (n : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
  obtain ⟨m, k, hm, -, hmk⟩ := hy
  have m53 : (m : ℝ) < (2 : ℝ) ^ (53 : ℤ) := by
    have h1 : m ≤ 2 ^ 53 - 1 := (le_abs_self m).trans hm
    have h2 : (m : ℝ) ≤ 2 ^ 53 - 1 := by exact_mod_cast h1
    rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num]
    zlin
  have kge : -53 ≤ k := by
    by_contra c
    have c' : k ≤ -54 := by omega
    have h1 : y < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-54 : ℤ) := by
      rw [hmk]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right m53 (pos2 k))
        (mul_le_mul_of_nonneg_left (le2 c') (pos2 53).le)
    rw [mul2, show (53 : ℤ) + -54 = -1 by norm_num, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h1
    exact absurd h (not_le.2 h1)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (j : ℤ) + -53 := ⟨(k + 53).toNat, by omega⟩
  refine ⟨m * 2 ^ j, ?_⟩
  rw [hmk, hj, ← mul2, zpow_natCast]
  push_cast
  ring

/-- Sterbenz: for `y` between `1/2` and `2` the number `1 - y` is a double. -/
lemma one_sub_repr {y : ℝ} (hy : IsFloat64Unbounded y) (lo : 1 / 2 ≤ y) (hi : y ≤ 2) :
    IsFloat64Unbounded (1 - y) := by
  have one53 : (1 : ℝ) = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
    rw [mul2, show (53 : ℤ) + -53 = 0 by norm_num, zpow_zero]
  have p := pos2 (-53)
  have e53 : (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) := by push_cast; norm_num
  by_cases c : y ≤ 1
  · obtain ⟨n, hn⟩ := dyad53 hy lo
    have h1 : (0 : ℝ) ≤ n := by
      by_contra c0
      have := mul_neg_of_neg_of_pos (not_le.1 c0) p
      zlin
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
      refine le_of_mul_le_mul_right ?_ p
      rw [← hn, ← one53]; exact c
    have h3 : ((2 ^ 52 : ℤ) : ℝ) ≤ (n : ℝ) := by
      have a : (1 : ℝ) / 2 = ((2 ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
        have b : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
        rw [b]; push_cast; norm_num
      refine le_of_mul_le_mul_right ?_ p
      rw [← hn, ← a]; exact lo
    rw [e53] at h2
    have i1 : (2 : ℤ) ^ 52 ≤ n := by exact_mod_cast h3
    have i2 : n ≤ (2 : ℤ) ^ 53 := by exact_mod_cast h2
    have e : 1 - y = (((2 : ℤ) ^ 53 - n : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
      rw [hn]; push_cast
      rw [sub_mul, show (9007199254740992 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) = 1 by norm_num]
    rw [e]
    exact isFloat64Unbounded_dyadic (by rw [abs_le]; omega) (by norm_num)
  · have c1 : 1 < y := not_le.1 c
    have half : IsFloat64Unbounded (y * (2 : ℝ) ^ (-1 : ℤ)) := by
      refine unb_scale hy ?_
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-1 : ℤ) := le2 (by norm_num)
      have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      rw [h2] at h1 ⊢
      rw [abs_of_pos (by zlin)]
      zlin
    have h2 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
    rw [h2] at half
    obtain ⟨n, hn⟩ := dyad53 half (by zlin)
    have a1 : (n : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) := by
      refine le_of_mul_le_mul_right ?_ p
      rw [← hn, ← one53]; zlin
    have a2 : ((2 ^ 52 : ℤ) : ℝ) ≤ (n : ℝ) := by
      have a : (1 : ℝ) / 2 = ((2 ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
        have b : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
        rw [b]; push_cast; norm_num
      refine le_of_mul_le_mul_right ?_ p
      rw [← hn, ← a]; zlin
    rw [e53] at a1
    have i1 : (2 : ℤ) ^ 52 ≤ n := by exact_mod_cast a2
    have i2 : n ≤ (2 : ℤ) ^ 53 := by exact_mod_cast a1
    have e : 1 - y = (((2 : ℤ) ^ 52 - n : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) := by
      have q : (2 : ℝ) ^ (-52 : ℤ) = 2 * (2 : ℝ) ^ (-53 : ℤ) := by
        rw [show (-52 : ℤ) = 1 + -53 by norm_num, ← mul2, zpow_one]
      have r : ((2 ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ (-52 : ℤ) = 1 := by
        have b : (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
        rw [b]; push_cast; norm_num
      rw [Int.cast_sub, sub_mul, r, q]
      have : y = 2 * ((n : ℝ) * (2 : ℝ) ^ (-53 : ℤ)) := by rw [← hn]; ring
      rw [this]; ring
    rw [e]
    exact isFloat64Unbounded_dyadic (by rw [abs_le]; omega) (by norm_num)

/-- `delta_log`: a finite `d` is near `e^y0 / x - 1`. -/
lemma delta_spec (M : ArithModel) (hE : TheoremE M) {x y0 : Float64Val} (hx : x.IsFin) (x0 : 0 < x.val)
    (fy : y0.IsFin) (s : |y0.val| ≤ 746) (h : (delta_log M x y0).IsFin) :
    ∃ δ : ℝ, y0.val - Real.log x.val = Real.log (1 + δ) ∧
      |(delta_log M x y0).val - δ| ≤ 4 * u * |(delta_log M x y0).val| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * |y0.val| := by
  unfold delta_log at h ⊢
  dsimp only at h ⊢
  have oky := Pr.ok_of fy
  have syy : |(Pr.of y0).h.val| ≤ 746 := s
  obtain ⟨mok, hk, e1, e2, e3, e4⟩ := hE (Pr.of y0) oky syy
  rw [Pr.val_of] at e1 e2 e3 e4
  set k := (fc_E M (Pr.of y0)).1 with hkk
  set m := (fc_E M (Pr.of y0)).2 with hmm
  set xs := fc_ldexp M x (-k) with hxs
  by_cases c : (lit M (1 / 2)).le xs ∧ xs.le float64Two
  swap
  · rw [if_pos c] at h; exact h.elim
  rw [if_neg (not_not.2 c)] at h ⊢
  have half := lit_p M (1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num)
  have fxs : xs.IsFin := between half.1 isFin_float64Two c.1 c.2
  have lo := (le_fin half.1 fxs).1 c.1
  have hi := (le_fin fxs isFin_float64Two).1 c.2
  rw [half.2] at lo
  rw [val_float64Two] at hi
  have k1 := abs_le.1 hk
  obtain ⟨-, hex, herr⟩ := ldexp_fin (M := M) (y := x) (n := -k) (by omega) (by omega) fxs
  rw [← hxs] at hex herr
  have eta : etaMin ≤ 1 / 1000 :=
    le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -10 by norm_num)) (by norm_num))
  have xv : xs.val = x.val * (2 : ℝ) ^ (-k) := by
    refine hex (unb_scale (isFloat64Unbounded_val hx) ?_)
    have h1 := (abs_le.1 herr).2
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 8 :=
      le_trans (le2 (show (-1022 : ℤ) ≤ -3 by norm_num)) (by norm_num)
    have h3 := le_abs_self (x.val * (2 : ℝ) ^ (-k))
    zlin
  have fN := div_rn_isFin_left M h
  have xs0 : 0 < xs.val := by zlin
  have dv := div_rn_val M fN fxs h
  obtain ⟨-, fw⟩ := sub_rn_isFin_args M (show (M.sub_rn float64One xs).IsFin from by
    have hf := fN
    rw [padd_eq, fc_sum_h] at hf
    obtain ⟨fa, -⟩ := add_rn_isFin_args M hf
    rw [fc_sum_h] at fa
    exact (add_rn_isFin_args M fa).2)
  have fsub : (M.sub_rn float64One xs).IsFin := by
    have hf := fN
    rw [padd_eq, fc_sum_h] at hf
    obtain ⟨fa, -⟩ := add_rn_isFin_args M hf
    rw [fc_sum_h] at fa
    exact (add_rn_isFin_args M fa).2
  have wv : (M.sub_rn float64One xs).val = 1 - xs.val := by
    rw [sub_rn_val M fsub, val_float64One]
    exact rn_of_unbounded M (one_sub_repr (isFloat64Unbounded_val fxs) lo hi)
  have sw : |(Pr.of (M.sub_rn float64One xs)).l.val| ≤ u * |(Pr.of (M.sub_rn float64One xs)).h.val| := by
    change |float64Zero.val| ≤ _
    rw [val_float64Zero, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)
  obtain ⟨-, -, Nok, Nerr⟩ := padd_of_fin (M := M) mok.small sw fN
  rw [Pr.val_of, wv] at Nerr
  set N := padd M m (Pr.of (M.sub_rn float64One xs))
  set d := (M.div_rn N.h xs).val with hd
  set ee := Real.exp y0.val * (2 : ℝ) ^ (-k) with hee
  refine ⟨(ee - xs.val) / xs.val, ?_, ?_⟩
  · have q : 1 + (ee - xs.val) / xs.val = Real.exp y0.val / x.val := by
      rw [sub_div, div_self xs0.ne', add_sub_cancel, hee, xv, mul_div_mul_right _ _ (pos2 (-k)).ne']
    rw [q, Real.log_div (Real.exp_pos _).ne' x0.ne', Real.log_exp]
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have Y0 := abs_nonneg y0.val
  set q := N.h.val / xs.val with hq
  set Q := |q| with hQ
  have Q0 : 0 ≤ Q := abs_nonneg _
  have Nh : |N.h.val| = Q * xs.val := by
    rw [hQ, hq, abs_div, abs_of_pos xs0, div_mul_cancel₀ _ xs0.ne']
  have Nv : |N.val| ≤ (1 + u) * (Q * xs.val) := Nh ▸ val_le Nok.small
  -- the error of the numerator
  set εE := |1 + m.val - ee| with hεE
  have εN : |N.val - (ee - xs.val)| ≤ (2 : ℝ) ^ (-92 : ℤ) * |y0.val| + 3 * etaMin + 6 * u ^ 2 * |N.val| := by
    have tri : |N.val - (ee - xs.val)| ≤ 4 * u ^ 2 * (|m.val| + |1 - xs.val|) + |1 + m.val - ee| := by
      have h1 := abs_sub_le N.val (m.val + (1 - xs.val)) (ee - xs.val)
      have e5 : m.val + (1 - xs.val) - (ee - xs.val) = 1 + m.val - ee := by ring
      rw [e5] at h1
      zlin
    have w1 : |1 - xs.val| ≤ |m.val| + |m.val + (1 - xs.val)| := by
      have := tri_diff (1 - xs.val) (-m.val)
      rw [abs_neg, show 1 - xs.val - -m.val = m.val + (1 - xs.val) by ring] at this
      zlin
    have w2 : |m.val + (1 - xs.val)| ≤ |N.val| + 4 * u ^ 2 * (|m.val| + |1 - xs.val|) := by
      have := tri_diff (m.val + (1 - xs.val)) N.val
      rw [abs_sub_comm (m.val + (1 - xs.val))] at this
      zlin
    have u2 : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
    have m0 := abs_nonneg m.val
    have w0 := abs_nonneg (1 - xs.val)
    have N0 := abs_nonneg N.val
    have S : 4 * u ^ 2 * (|m.val| + |1 - xs.val|) ≤ 9 * u ^ 2 * |m.val| + 5 * u ^ 2 * |N.val| := by
      have h1 : |1 - xs.val| * (1 - 4 * u ^ 2) ≤ |m.val| * (1 + 4 * u ^ 2) + |N.val| := by zlin
      have pos : (0 : ℝ) < 1 - 4 * u ^ 2 := by zlin
      have h2 : |1 - xs.val| ≤ |m.val| * (1 + 10 * u ^ 2) + |N.val| * (1 + 5 * u ^ 2) := by
        refine le_of_mul_le_mul_right (h1.trans ?_) pos
        have c1 : 1 + 4 * u ^ 2 ≤ (1 + 10 * u ^ 2) * (1 - 4 * u ^ 2) := by unfold u; norm_num
        have c2 : (1 : ℝ) ≤ (1 + 5 * u ^ 2) * (1 - 4 * u ^ 2) := by unfold u; norm_num
        have := mul_le_mul_of_nonneg_left c1 m0
        have := mul_le_mul_of_nonneg_left c2 N0
        zlin
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * u ^ 2 by positivity)
      have h4 := mul_le_mul_of_nonneg_right (show 4 * u ^ 2 * (2 + 10 * u ^ 2) ≤ 9 * u ^ 2 by
        unfold u; norm_num) m0
      have h5 := mul_le_mul_of_nonneg_right (show 4 * u ^ 2 * (1 + 5 * u ^ 2) ≤ 5 * u ^ 2 by
        unfold u; norm_num) N0
      zlin
    have E : εE + 9 * u ^ 2 * |m.val| ≤ (2 : ℝ) ^ (-92 : ℤ) * |y0.val| + 3 * etaMin + u ^ 2 * |N.val| := by
      by_cases c0 : k = 0
      · have m1 := e2 c0
        have small : |y0.val| ≤ 1 := by
          rw [c0] at e3
          simp only [Int.cast_zero, zero_mul, sub_zero] at e3
          zlin
        have ex := Real.abs_exp_sub_one_le small
        have ee0 : ee = Real.exp y0.val := by rw [hee, c0, neg_zero, zpow_zero, mul_one]
        have εm : εE = |m.val - (Real.exp y0.val - 1)| := by rw [hεE, ee0]; congr 1; ring
        set z := |Real.exp y0.val - 1| with hz
        have z0 : 0 ≤ z := abs_nonneg _
        have mz : |m.val| ≤ z * (1 + (2 : ℝ) ^ (-95 : ℤ)) + 2 * etaMin := by
          have := tri_diff m.val (Real.exp y0.val - 1)
          zlin
        have h1 := mul_le_mul_of_nonneg_left mz (show 0 ≤ 9 * u ^ 2 by positivity)
        have h2 : εE + 9 * u ^ 2 * |m.val| ≤ z * ((2 : ℝ) ^ (-95 : ℤ) + 9 * u ^ 2 * (1 + (2 : ℝ) ^ (-95 : ℤ)))
            + 2 * etaMin * (1 + 9 * u ^ 2) := by rw [εm]; zlin
        have h3 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ (-95 : ℤ) + 9 * u ^ 2 * (1 + (2 : ℝ) ^ (-95 : ℤ))
            ≤ (2 : ℝ) ^ (-95 : ℤ) * 2 ^ 1 + (2 : ℝ) ^ (-103 : ℤ) by unfold u; norm_num) z0
        have h4 := mul_le_mul_of_nonneg_right ex (show (0 : ℝ) ≤ (2 : ℝ) ^ (-95 : ℤ) * 2 ^ 1 + (2 : ℝ) ^ (-103 : ℤ)
          by positivity)
        have h5 := mul_le_mul_of_nonneg_left (show 2 * ((2 : ℝ) ^ (-95 : ℤ) * 2 ^ 1 + (2 : ℝ) ^ (-103 : ℤ))
          ≤ (2 : ℝ) ^ (-92 : ℤ) by norm_num) Y0
        have h6 := mul_le_mul_of_nonneg_left (show 2 * (1 + 9 * u ^ 2) ≤ 3 by unfold u; norm_num) η0
        have h7 := mul_nonneg (sq_nonneg u) (abs_nonneg N.val)
        zlin
      · have big34 := e4 c0
        have h1 := e1
        have mb : |m.val| ≤ 1 := by
          have e6 : ee = Real.exp (y0.val - k * Real.log 2) := by
            rw [hee, two_zpow_exp, ← Real.exp_add]; push_cast; ring_nf
          obtain ⟨b1, b2⟩ := abs_le.1 e3
          have l1 : 65 / 100 ≤ ee := by
            rw [e6]; have := Real.add_one_le_exp (y0.val - k * Real.log 2); zlin
          have l2 : ee ≤ 155 / 100 := by
            have small : |y0.val - k * Real.log 2| ≤ 1 := by zlin
            have ex := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le small)).2
            rw [← e6] at ex
            have sq : (y0.val - k * Real.log 2) ^ 2 ≤ (35 / 100) ^ 2 := by
              refine sq_le_sq' b1 b2
            zlin
          have e96 : (2 : ℝ) ^ (-96 : ℤ) ≤ 1 / 100 := by norm_num
          obtain ⟨c1, c2⟩ := abs_le.1 e1
          rw [abs_le]; constructor <;> zlin
        have h2 := mul_le_mul_of_nonneg_left mb (show 0 ≤ 9 * u ^ 2 by positivity)
        have h3 : (2 : ℝ) ^ (-96 : ℤ) + 9 * u ^ 2 * 1 ≤ (2 : ℝ) ^ (-92 : ℤ) * (34 / 100) := by
          unfold u; norm_num
        have h4 := mul_le_mul_of_nonneg_left big34 (pos2 (-92)).le
        have := mul_nonneg (sq_nonneg u) (abs_nonneg N.val)
        zlin
    zlin
  -- the quotient
  have qd : |d - q| ≤ u * Q + etaMin / 2 := by
    rw [show d = M.rn q from dv]; exact abs_rn_sub_le M q
  have Qd : Q ≤ (|d| + etaMin) * (1 + 2 * u) := by
    have h1 := tri_diff q d
    rw [abs_sub_comm q] at h1
    have h2 : (1 - u) * Q ≤ |d| + etaMin / 2 := by zlin
    have pos : (0 : ℝ) < 1 - u := by zlin
    refine le_of_mul_le_mul_left ?_ pos
    refine h2.trans ?_
    have c1 : (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left c1 (add_nonneg (abs_nonneg d) η0)
    zlin
  have εq : |q - (ee - xs.val) / xs.val| ≤ u * Q + (2 : ℝ) ^ (-91 : ℤ) * |y0.val| + 6 * etaMin
      + 7 * u ^ 2 * Q := by
    have e7 : q - (ee - xs.val) / xs.val = ((N.h.val - N.val) + (N.val - (ee - xs.val))) / xs.val := by
      rw [hq]; ring
    rw [e7, abs_div, abs_of_pos xs0, div_le_iff₀ xs0]
    have h1 := h_sub_val Nok.small
    rw [Nh] at h1
    have h2 := abs_add_le (N.h.val - N.val) (N.val - (ee - xs.val))
    have h3 := mul_le_mul_of_nonneg_left Nv (show 0 ≤ 6 * u ^ 2 by positivity)
    have h4 : (2 : ℝ) ^ (-92 : ℤ) * |y0.val| + 3 * etaMin
        ≤ ((2 : ℝ) ^ (-91 : ℤ) * |y0.val| + 6 * etaMin) * xs.val := by
      have h5 : (2 : ℝ) ^ (-92 : ℤ) = (2 : ℝ) ^ (-91 : ℤ) * (1 / 2) := by norm_num
      have h6 := mul_le_mul_of_nonneg_left lo (show (0 : ℝ) ≤ (2 : ℝ) ^ (-91 : ℤ) * |y0.val| + 6 * etaMin by
        have := mul_nonneg (pos2 (-91)).le Y0; zlin)
      rw [h5]; zlin
    have h7 := mul_le_mul_of_nonneg_right (show 6 * u ^ 2 * (1 + u) ≤ 7 * u ^ 2 by unfold u; norm_num)
      (mul_nonneg Q0 xs0.le)
    zlin
  have fin_ := abs_sub_le d q ((ee - xs.val) / xs.val)
  have h1 := mul_le_mul_of_nonneg_left Qd (show 0 ≤ 2 * u + 7 * u ^ 2 by positivity)
  have c1 : (2 * u + 7 * u ^ 2) * (1 + 2 * u) ≤ 4 * u := by unfold u; norm_num
  have h2 := mul_le_mul_of_nonneg_right c1 (abs_nonneg d)
  have h3 := mul_le_mul_of_nonneg_right (show (2 * u + 7 * u ^ 2) * (1 + 2 * u) ≤ 1 by unfold u; norm_num) η0
  have h4 : (2 : ℝ) ^ (-91 : ℤ) * |y0.val| ≤ (2 : ℝ) ^ (-88 : ℤ) * |y0.val| :=
    mul_le_mul_of_nonneg_right (le2 (by norm_num)) Y0
  zlin

/-- The logarithm of a double other than 1 is not tiny. -/
lemma log_away {x : ℝ} (hx : IsFloat64Unbounded x) (x0 : 0 < x) (x1 : x ≠ 1) :
    (2 : ℝ) ^ (-54 : ℤ) ≤ |Real.log x| := by
  have c54 : (2 : ℝ) ^ (-54 : ℤ) ≤ 1 / 4 :=
    le_trans (le2 (show (-54 : ℤ) ≤ -2 by norm_num)) (by norm_num)
  have c53 : (2 : ℝ) ^ (-53 : ℤ) = 2 * (2 : ℝ) ^ (-54 : ℤ) := by
    rw [show (-53 : ℤ) = 1 + -54 by norm_num, ← mul2, zpow_one]
  have up := Real.log_le_sub_one_of_pos x0
  by_cases c : x < 1 / 2
  · rw [abs_of_neg (by zlin)]; zlin
  obtain ⟨n, hn⟩ := dyad53 hx (not_lt.1 c)
  have one53 : (1 : ℝ) = ((2 ^ 53 : ℤ) : ℝ) * (2 : ℝ) ^ (-53 : ℤ) := by
    have b : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [b]; push_cast; norm_num
  have p := pos2 (-53)
  rcases lt_trichotomy n (2 ^ 53) with h | h | h
  · have h' : (n : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) - 1 := by
      have : n ≤ 2 ^ 53 - 1 := by omega
      exact_mod_cast this
    have h1 := mul_le_mul_of_nonneg_right h' p.le
    rw [← hn, sub_mul, ← one53, one_mul] at h1
    have p54 := (pos2 (-54)).le
    rw [abs_of_neg (by zlin)]; zlin
  · exact absurd (by rw [hn, h, ← one53]) x1
  · have h' : ((2 ^ 53 : ℤ) : ℝ) + 1 ≤ (n : ℝ) := by
      have : (2 ^ 53 : ℤ) + 1 ≤ n := by omega
      exact_mod_cast this
    have h1 := mul_le_mul_of_nonneg_right h' p.le
    rw [← hn, add_mul, ← one53, one_mul] at h1
    have low := Real.one_sub_inv_le_log_of_pos x0
    have h2 : (2 : ℝ) ^ (-54 : ℤ) ≤ 1 - x⁻¹ := by
      rw [show 1 - x⁻¹ = (x - 1) / x by rw [sub_div, div_self x0.ne', one_div], le_div_iff₀ x0]
      have p54 := pos2 (-54)
      by_cases c2 : x ≤ 2
      · have := mul_le_mul_of_nonneg_left c2 p54.le
        zlin
      · have := mul_le_mul_of_nonneg_right (le_trans c54 (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num))
          (show 0 ≤ x by zlin)
        zlin
    have p54 := (pos2 (-54)).le
    rw [abs_of_nonneg (by zlin)]; zlin

lemma log1p_bound {δ : ℝ} (h : |δ| ≤ 1 / 2) : |Real.log (1 + δ)| ≤ |δ| * (1 + 2 * |δ|) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have pos : 0 < 1 + δ := by zlin
  have up := Real.log_le_sub_one_of_pos pos
  have low := Real.one_sub_inv_le_log_of_pos pos
  have e : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by
    rw [eq_div_iff pos.ne', sub_mul, inv_mul_cancel₀ pos.ne']; ring
  rw [e] at low
  have d0 := abs_nonneg δ
  have key : -(|δ| * (1 + 2 * |δ|)) ≤ δ / (1 + δ) := by
    rw [le_div_iff₀ pos]
    have a1 := neg_abs_le δ
    have a2 : 1 - |δ| ≤ 1 + δ := by zlin
    have a3 : |δ| ≤ |δ| * (1 + 2 * |δ|) * (1 - |δ|) := by
      have : 0 ≤ |δ| * (|δ| * (1 - 2 * |δ|)) := mul_nonneg d0 (mul_nonneg d0 (by zlin))
      zlin
    have a4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ |δ| * (1 + 2 * |δ|) by positivity)
    zlin
  rw [abs_le]
  refine ⟨key.trans low, up.trans ?_⟩
  have := le_abs_self δ
  have := mul_nonneg d0 (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) d0)
  zlin

/-- From the quotient to the claim. -/
lemma log_end {v d Y L δ : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ (2 : ℝ) ^ (-45 : ℤ))
    (dd : |d| ≤ (v + etaMin) * (1 + 2 * u) * |Y|) (Y7 : |Y| ≤ 746) (e : Y - L = Real.log (1 + δ))
    (de : |d - δ| ≤ 4 * u * |d| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * |Y|) (L54 : (2 : ℝ) ^ (-54 : ℤ) ≤ |L|) :
    |Y - L| ≤ (v * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * |L| := by
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have η : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := le_trans eta_tiny (le2 (by norm_num))
  set t := |Y| with ht
  set a := |d| with ha
  have t0 : 0 ≤ t := abs_nonneg _
  have a0 : 0 ≤ a := abs_nonneg _
  have c44 : (v + etaMin) * (1 + 2 * u) ≤ (2 : ℝ) ^ (-44 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_right (add_le_add v1 η) (show (0 : ℝ) ≤ 1 + 2 * u by zlin)
    have c : ((2 : ℝ) ^ (-45 : ℤ) + (2 : ℝ) ^ (-200 : ℤ)) * (1 + 2 * u) ≤ (2 : ℝ) ^ (-44 : ℤ) := by
      unfold u; norm_num
    zlin
  have a44 : a ≤ (2 : ℝ) ^ (-44 : ℤ) * t := dd.trans (mul_le_mul_of_nonneg_right c44 t0)
  have δa : |δ| ≤ a * (1 + 4 * u) + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * t := by
    have := tri_diff δ d
    rw [abs_sub_comm δ] at this
    zlin
  have δ43 : |δ| ≤ (2 : ℝ) ^ (-43 : ℤ) * t + 8 * etaMin := by
    have h1 := mul_le_mul_of_nonneg_right a44 (show (0 : ℝ) ≤ 1 + 4 * u by zlin)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-44 : ℤ) * (1 + 4 * u) + (2 : ℝ) ^ (-88 : ℤ)
      ≤ (2 : ℝ) ^ (-43 : ℤ) by unfold u; norm_num) t0
    zlin
  have δs : |δ| ≤ (2 : ℝ) ^ (-33 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_left Y7 (pos2 (-43)).le
    have c : (2 : ℝ) ^ (-43 : ℤ) * 746 + 8 * (2 : ℝ) ^ (-200 : ℤ) ≤ (2 : ℝ) ^ (-33 : ℤ) := by norm_num
    zlin
  have half : |δ| ≤ 1 / 2 := δs.trans (le_trans (le2 (show (-33 : ℤ) ≤ -1 by norm_num)) (by norm_num))
  have lb := log1p_bound half
  rw [← e] at lb
  set D := |Y - L| with hD
  have D0 : 0 ≤ D := abs_nonneg _
  have D1 : D ≤ |δ| * (1 + (2 : ℝ) ^ (-32 : ℤ)) := by
    refine lb.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have : (2 : ℝ) * (2 : ℝ) ^ (-33 : ℤ) = (2 : ℝ) ^ (-32 : ℤ) := by norm_num
    zlin
  have LY : |L| ≤ t + D := by
    have := tri_diff L Y
    rw [abs_sub_comm L] at this
    zlin
  -- so `Y` is not tiny, and `η` is nothing beside it
  have t55 : (2 : ℝ) ^ (-55 : ℤ) ≤ t := by
    have h1 : D ≤ (2 : ℝ) ^ (-42 : ℤ) * t + 16 * etaMin := by
      have h2 := D1.trans (mul_le_mul_of_nonneg_right δ43 (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-32 : ℤ) by positivity))
      have h3 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-43 : ℤ) * (1 + (2 : ℝ) ^ (-32 : ℤ))
        ≤ (2 : ℝ) ^ (-42 : ℤ) by norm_num) t0
      have h4 := mul_le_mul_of_nonneg_right (show (8 : ℝ) * (1 + (2 : ℝ) ^ (-32 : ℤ)) ≤ 16 by norm_num) η0
      zlin
    by_contra c
    have c' := (not_le.1 c).le
    have h5 := mul_le_mul_of_nonneg_left c' (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-42 : ℤ) by positivity)
    have h6 : (1 + (2 : ℝ) ^ (-42 : ℤ)) * (2 : ℝ) ^ (-55 : ℤ) + 16 * (2 : ℝ) ^ (-200 : ℤ)
        < (2 : ℝ) ^ (-54 : ℤ) := by norm_num
    zlin
  have ηt : 8 * etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) * t := by
    have h1 := mul_le_mul_of_nonneg_left t55 (pos2 (-100)).le
    have c : 8 * (2 : ℝ) ^ (-200 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ) * (2 : ℝ) ^ (-55 : ℤ) := by norm_num
    zlin
  have ηv : etaMin * t ≤ (2 : ℝ) ^ (-200 : ℤ) * t := mul_le_mul_of_nonneg_right η t0
  set c := v * (1 + (2 : ℝ) ^ (-31 : ℤ)) + (2 : ℝ) ^ (-85 : ℤ) with hc
  have c0 : 0 ≤ c := by
    have := mul_nonneg v0 (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-31 : ℤ) by positivity)
    have := (pos2 (-85)).le
    zlin
  have Dc : D ≤ c * t := by
    have h1 : |δ| ≤ (v * ((1 + 2 * u) * (1 + 4 * u)) + (2 : ℝ) ^ (-86 : ℤ)) * t := by
      have h2 := mul_le_mul_of_nonneg_right dd (show (0 : ℝ) ≤ 1 + 4 * u by zlin)
      have h3 := mul_le_mul_of_nonneg_right ηv (show (0 : ℝ) ≤ (1 + 2 * u) * (1 + 4 * u) by positivity)
      have h4 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-200 : ℤ) * ((1 + 2 * u) * (1 + 4 * u))
        + (2 : ℝ) ^ (-100 : ℤ) + (2 : ℝ) ^ (-88 : ℤ) ≤ (2 : ℝ) ^ (-86 : ℤ) by unfold u; norm_num) t0
      zlin
    have h5 := D1.trans (mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-32 : ℤ) by positivity))
    have c1 : (1 + 2 * u) * (1 + 4 * u) * (1 + (2 : ℝ) ^ (-32 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-31 : ℤ) := by
      unfold u; norm_num
    have c2 : (2 : ℝ) ^ (-86 : ℤ) * (1 + (2 : ℝ) ^ (-32 : ℤ)) ≤ (2 : ℝ) ^ (-85 : ℤ) := by norm_num
    have h6 := mul_le_mul_of_nonneg_left c1 v0
    have h7 := mul_le_mul_of_nonneg_right (add_le_add h6 c2) t0
    rw [hc]; zlin
  have c44' : c ≤ (2 : ℝ) ^ (-44 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_right v1 (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-31 : ℤ) by positivity)
    have c1 : (2 : ℝ) ^ (-45 : ℤ) * (1 + (2 : ℝ) ^ (-31 : ℤ)) + (2 : ℝ) ^ (-85 : ℤ) ≤ (2 : ℝ) ^ (-44 : ℤ) := by
      norm_num
    zlin
  have pos : (0 : ℝ) < 1 - c := by
    have : (2 : ℝ) ^ (-44 : ℤ) < 1 := by norm_num
    zlin
  have D2 : D * (1 - c) ≤ c * |L| := by
    have h1 := mul_le_mul_of_nonneg_right Dc pos.le
    have h2 : t * (1 - c) ≤ |L| := by
      have h3 := tri_diff Y L
      zlin
    have h4 := mul_le_mul_of_nonneg_left h2 c0
    zlin
  refine le_of_mul_le_mul_right (D2.trans ?_) pos
  have L0 := abs_nonneg L
  have h1 : c ≤ (v * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * (1 - c) := by
    have h2 := mul_le_mul_of_nonneg_left c44' (show 0 ≤ v * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ) by
      have := mul_nonneg v0 (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-30 : ℤ) by positivity)
      have := (pos2 (-64)).le
      zlin)
    have h3 := mul_le_mul_of_nonneg_left (show (1 + (2 : ℝ) ^ (-31 : ℤ))
      ≤ (1 + (2 : ℝ) ^ (-30 : ℤ)) * (1 - (2 : ℝ) ^ (-44 : ℤ)) by norm_num) v0
    have h4 : (2 : ℝ) ^ (-85 : ℤ) ≤ (2 : ℝ) ^ (-64 : ℤ) * (1 - (2 : ℝ) ^ (-44 : ℤ)) := by norm_num
    rw [hc] at h2 ⊢; zlin
  have := mul_le_mul_of_nonneg_right h1 L0
  zlin

theorem row_log (hE : TheoremE M) : RowLog M := by
  intro x y lim hl
  unfold o_log
  by_cases c1 : x = .nan ∨ x.lt float64Zero
  · simp only [if_pos c1]
    exact ⟨fun h => absurd h accept_not_pass, fun h fx => Or.inr ⟨neg_arg c1 fx, accept_nf h⟩⟩
  simp only [if_neg c1]
  by_cases c2 : feq x float64Zero
  · simp only [if_pos c2]
    exact ⟨fun h => absurd h accept_not_pass, fun h _ => log_nf c1 (accept_nf h) c2⟩
  simp only [if_neg c2]
  by_cases c3 : ¬ x.IsFin
  · simp only [if_pos c3]
    exact ⟨fun h => absurd h accept_not_pass, fun _ fx => absurd fx c3⟩
  simp only [if_neg c3]
  push Not at c3
  by_cases c4 : ¬ y.IsFin
  · simp only [if_pos c4]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c4]
  push Not at c4
  have x0 := log_first c1 c2 c3
  have one := lit_n M 1 1 (by norm_num) (by norm_num)
  by_cases c5 : feq y float64Zero ∨ feq x float64One
  · simp only [if_pos c5]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨⟨a, b⟩, v⟩ := exactly_pass h
    have y0 := (feq_fin isFin_float64Zero a).2
    have x1 := (feq_fin isFin_float64One b).2
    rw [val_float64Zero] at y0
    rw [val_float64One] at x1
    refine ⟨c3, x0, c4, ?_⟩
    rw [v]
    exact claim_zero hl (by rw [y0, x1, Real.log_one, sub_self, abs_zero]) (abs_nonneg _)
  simp only [if_neg c5]
  have L746 := lit_n M 746 746 (by norm_num) (by norm_num)
  by_cases c6 : ¬ y.abs.le (lit M 746)
  · simp only [if_pos c6]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c6]
  push Not at c6
  refine ⟨fun h => ?_, fun h => absurd h judge_not_nf⟩
  have yb : |y.val| ≤ 746 := by
    have := (abs_le_fin L746.1 c6).2
    rwa [L746.2] at this
  have y0 : y.val ≠ 0 := fun h0 => c5 (Or.inl (feq_of c4 isFin_float64Zero (by rwa [val_float64Zero])))
  have x1 : x.val ≠ 1 := fun h0 => c5 (Or.inr (feq_of c3 isFin_float64One (by rwa [val_float64One])))
  obtain ⟨fn, ev, fv, v0, vl, -, q⟩ := vq hl (nonNegOrInf_abs _) (isFin_abs_iff.2 c4)
    (by rw [val_abs]; exact abs_pos.2 y0) h
  rw [val_abs, val_abs] at q
  have fd := isFin_abs_iff.1 fn
  obtain ⟨δ, e, de⟩ := delta_spec M hE c3 x0 c4 yb fd
  have L54 := log_away (isFloat64Unbounded_val c3) x0 x1
  refine ⟨c3, x0, c4, ?_, ?_, ?_, ?_⟩
  · rw [ev]; exact fv
  · rw [ev]; exact v0
  · rw [ev]; exact vl
  · rw [ev]; exact log_end v0 (vl.trans hl.near) q yb e de L54

end Common.FunctionCheck
