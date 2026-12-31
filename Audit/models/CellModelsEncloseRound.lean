import Audit.models.CellModelsEncloseStmt

/-!
# Rounding helpers for the step of `enclose` (`models/cell_models.py`)
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-! ### Rounding, with an absolute part -/

/-- Half of the smallest positive number. -/
noncomputable def eta : ℝ := etaMin / 2

lemma eta_nonneg : 0 ≤ eta := by unfold eta; linarith [etaMin_pos]

/-! ### Large powers

The elaborator does not evaluate powers with an exponent above 256, so these are compared through their
exponents. -/

lemma two_le_ten {b a : ℕ} (k r s : ℕ) (hb : b ≤ 93 * k + r) (ha : 28 * k + s ≤ a)
    (h : (2 : ℝ) ^ r ≤ 10 ^ s) : (2 : ℝ) ^ b ≤ 10 ^ a :=
  calc (2 : ℝ) ^ b ≤ 2 ^ (93 * k + r) := pow_le_pow_right₀ one_le_two hb
    _ = (2 ^ 93) ^ k * 2 ^ r := by rw [pow_add, pow_mul]
    _ ≤ (10 ^ 28) ^ k * 10 ^ s :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) k) h (by positivity) (by positivity)
    _ = 10 ^ (28 * k + s) := by rw [pow_add, pow_mul]
    _ ≤ 10 ^ a := pow_le_pow_right₀ (by norm_num) ha

lemma ten_le_two {a b : ℕ} (k r s : ℕ) (ha : a ≤ 59 * k + s) (hb : 196 * k + r ≤ b)
    (h : (10 : ℝ) ^ s ≤ 2 ^ r) : (10 : ℝ) ^ a ≤ 2 ^ b :=
  calc (10 : ℝ) ^ a ≤ 10 ^ (59 * k + s) := pow_le_pow_right₀ (by norm_num) ha
    _ = (10 ^ 59) ^ k * 10 ^ s := by rw [pow_add, pow_mul]
    _ ≤ (2 ^ 196) ^ k * 2 ^ r :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) k) h (by positivity) (by positivity)
    _ = 2 ^ (196 * k + r) := by rw [pow_add, pow_mul]
    _ ≤ 2 ^ b := pow_le_pow_right₀ one_le_two hb

lemma ten_inv {a b : ℕ} (h : b ≤ a) : (1 : ℝ) / 10 ^ a ≤ 1 / 10 ^ b :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma ten_mul {c : ℝ} {a b d : ℕ} (h : a = b + d) (hc : c ≤ 10 ^ d) : c * (1 / 10 ^ a) ≤ 1 / 10 ^ b := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, h, pow_add, mul_comm (10 ^ b : ℝ)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma quarter : (1 : ℝ) / 10 ^ 300 ≤ (1 / 2) * (1 / 2) :=
  (ten_inv (show 1 ≤ 300 by norm_num)).trans (by norm_num)

lemma two_neg (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = 1 / 2 ^ n := by rw [zpow_neg, zpow_natCast, one_div]

lemma etaMin_small : etaMin ≤ 1 / 10 ^ 320 := by
  unfold etaMin
  rw [show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, two_neg]
  exact one_div_le_one_div_of_le (by positivity)
    (ten_le_two 5 84 25 (by norm_num) (by norm_num) (by norm_num))

lemma eta_small : eta ≤ 1 / 10 ^ 320 := by
  unfold eta; linarith [etaMin_small, etaMin_pos]

lemma eta_323 : eta ≤ 1 / 10 ^ 323 := by
  have e : eta = (2 : ℝ) ^ (-1075 : ℤ) := by
    unfold eta etaMin
    rw [show (-1075 : ℤ) = -1074 + -1 by norm_num, zpow_add₀ (two_ne_zero), zpow_neg_one, div_eq_mul_inv]
  rw [e, show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, two_neg]
  exact one_div_le_one_div_of_le (by positivity)
    (ten_le_two 5 94 28 (by norm_num) (by norm_num) (by norm_num))

lemma two_pow_999 : (2 : ℝ) ^ (-999 : ℤ) ≤ 1 / 10 ^ 300 := by
  rw [show (-999 : ℤ) = -((999 : ℕ) : ℤ) by norm_num, two_neg]
  exact one_div_le_one_div_of_le (by positivity)
    (ten_le_two 5 17 5 (by norm_num) (by norm_num) (by norm_num))

lemma two_pow_1000 : (1 : ℝ) / 10 ^ 302 ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
  rw [show (-1000 : ℤ) = -((1000 : ℕ) : ℤ) by norm_num, two_neg]
  exact one_div_le_one_div_of_le (by positivity)
    (two_le_ten 10 70 22 (by norm_num) (by norm_num) (by norm_num))

lemma rn_low (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : (1 - u) * x - eta ≤ M.rn x := by
  have h := abs_le.1 (abs_rn_sub_le M x)
  rw [abs_of_nonneg hx] at h
  have e : (1 - u) * x = x - u * x := by ring
  unfold eta
  linarith [h.1]

lemma mul_low (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (h : (M.mul_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ 0 ≤ a.val ∧ 0 ≤ b.val ∧ (1 - u) * (a.val * b.val) - eta ≤ (M.mul_rn a b).val := by
  have args := mul_rn_isFin_args M h
  have a0 := ha.2 args.1
  have b0 := hb.2 args.2
  refine ⟨args.1, args.2, a0, b0, ?_⟩
  rw [mul_rn_val M h]
  exact rn_low M (mul_nonneg a0 b0)

lemma add_low (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (h : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ 0 ≤ a.val ∧ 0 ≤ b.val ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  have args := add_rn_isFin_args M h
  have a0 := ha.2 args.1
  have b0 := hb.2 args.2
  refine ⟨args.1, args.2, a0, b0, ?_⟩
  rw [add_rn_val M h]
  exact rn_add_ge M (isFloat64Unbounded_val args.1) (isFloat64Unbounded_val args.2) (by linarith)

lemma sqrt_nni (M : ArithModel) {s : Float64Val} (hs : NonNegOrInf s) : NonNegOrInf (M.sqrt_rn s) := by
  rw [M.sqrt_rn_eq]
  cases e : s with
  | finite x hx =>
    have x0 : 0 ≤ x := by have := hs.2 (e ▸ trivial); rw [e] at this; exact this
    change NonNegOrInf (if 0 ≤ x then roundRNVal M.rn M.rn_mem (Real.sqrt x) else .nan)
    rw [if_pos x0]
    exact nonNegOrInf_round M (Real.sqrt_nonneg _)
  | posInf => exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact absurd e hs.1
  | nan => exact ⟨by simp, fun h => h.elim⟩

lemma lit_nni (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (lit M x) := nonNegOrInf_round M hx

/-! ### Constants -/

lemma one_plus_nni (M : ArithModel) {e : ℝ} (he : 0 ≤ e) : NonNegOrInf (one_plus M e) :=
  nonNegOrInf_add_rn M nonNegOrInf_one (lit_nni M he)

/-- `1 + 1e-10` as it is held. -/
lemma one_plus_ten (M : ArithModel) : (one_plus M (1 / 10 ^ 10)).IsFin ∧
    1 + 1 / 10 ^ 10 - 3 * u ≤ (one_plus M (1 / 10 ^ 10)).val ∧
    (one_plus M (1 / 10 ^ 10)).val ≤ 1 + 1 / 10 ^ 10 + 3 * u := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have c := lit_dec M (x := 1 / 10 ^ 10) (ten_pow_ge (by norm_num)) (by norm_num)
  set w := (lit M (1 / 10 ^ 10)).val with hw
  have uw : u * (1 / 10 ^ 10) ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by norm_num) hu
  have w1 : 1 / 10 ^ 10 - u / 1000 ≤ w := by
    refine le_trans ?_ c.2.1
    rw [show (1 - u) * (1 / 10 ^ 10) = 1 / 10 ^ 10 - u * (1 / 10 ^ 10) by ring]
    linarith
  have w2 : w ≤ 1 / 10 ^ 10 + u / 1000 := by
    refine c.2.2.trans ?_
    rw [show (1 + u) * (1 / 10 ^ 10) = 1 / 10 ^ 10 + u * (1 / 10 ^ 10) by ring]
    linarith
  have w0 : 0 ≤ w := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) c.2.1
  have w3 : w ≤ 1 / 1000 := by linarith
  have sum : |float64One.val + (lit M (1 / 10 ^ 10)).val| ≤ 2 ^ (1000 : ℤ) := by
    rw [val_float64One, ← hw, abs_of_nonneg (by linarith)]
    refine le_trans (show 1 + w ≤ 2 ^ (1 : ℤ) by rw [zpow_one]; linarith) ?_
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have a := holds.fields.add_ok M isFin_float64One c.1 sum
  rw [val_float64One, ← hw, abs_of_nonneg (show (0 : ℝ) ≤ 1 + w by linarith)] at a
  have b := abs_le.1 a.2
  have uw1 : u * (1 + w) ≤ u * (1001 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
  refine ⟨a.1, ?_, ?_⟩
  · unfold one_plus
    linarith [b.1]
  · unfold one_plus
    linarith [b.2]

/-- The last raise of a bound, `(..) (1 + 1e-12)`: it pays a loss of `5000 u`. -/
lemma raise12 (M : ArithModel) {s : Float64Val} {T a : ℝ} (hs : NonNegOrInf s)
    (h : (M.mul_rn s (one_plus M (1 / 10 ^ 12))).IsFin) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (low : s.IsFin → (1 - 5000 * u) * T - a ≤ s.val) :
    s.IsFin ∧ T - (2 * a + eta) ≤ (M.mul_rn s (one_plus M (1 / 10 ^ 12))).val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have f := one_plus_twelve M
  obtain ⟨sf, -, s0, f0, m⟩ := mul_low M hs (one_plus_nni M (by norm_num)) h
  refine ⟨sf, ?_⟩
  set F := (one_plus M (1 / 10 ^ 12)).val with hF
  have l := low sf
  set c := (1 - u) * F with hc
  have c0 : 0 ≤ c := mul_nonneg one_sub_u_pos.le f0
  have c2 : c ≤ 2 := by
    have : c ≤ 1 * F := mul_le_mul_of_nonneg_right (by linarith) f0
    linarith [f.2.2]
  have c1 : 1 ≤ c * (1 - 5000 * u) := by
    have h1 : (1 - u) * (1 + 9000 * u) ≤ c := mul_le_mul_of_nonneg_left f.2.1 one_sub_u_pos.le
    have h2 : (1 - u) * (1 + 9000 * u) * (1 - 5000 * u) ≤ c * (1 - 5000 * u) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    refine le_trans ?_ h2
    have e : (1 - u) * (1 + 9000 * u) * (1 - 5000 * u)
        = 1 + u * (3999 - 45004000 * u + 45000000 * u ^ 2) := by ring
    have : 0 ≤ u * (3999 - 45004000 * u + 45000000 * u ^ 2) :=
      mul_nonneg hu (by linarith [sq_nonneg u])
    linarith
  have k1 : c * ((1 - 5000 * u) * T - a) ≤ c * s.val := mul_le_mul_of_nonneg_left l c0
  have k2 : T ≤ c * (1 - 5000 * u) * T := le_mul_of_one_le_left hT c1
  have k3 : c * a ≤ 2 * a := mul_le_mul_of_nonneg_right c2 ha
  have e : (1 - u) * (s.val * F) = c * s.val := by rw [hc]; ring
  have e2 : c * ((1 - 5000 * u) * T - a) = c * (1 - 5000 * u) * T - c * a := by ring
  rw [e] at m
  linarith

end models.cell_models
