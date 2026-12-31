import Audit.models.CellModelsEncloseNode

/-!
# `models/cell_models.py`, `majorants` (lines 455-516): the rounded entry

Proof of `majorants.rounding` of `CellModelsEncloseStmt.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-! ### Lower bounds -/

lemma one_sub_pow (n : ℕ) : 1 - n * u ≤ (1 - u) ^ n := by
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have h := one_add_mul_le_pow (a := -u) (by linarith) n
  rwa [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h

/-- A number that is `0` or not below `2^-1022`. -/
lemma normal_of_ge {x : ℝ} (h : 1 / 10 ^ 300 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  refine le_trans ?_ h
  exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -999)).trans two_pow_999

lemma div_low (M : ArithModel) {a b : Float64Val} {p q : ℝ} (ha : AtLeast a p) (bf : b.IsFin) (b0 : 0 < b.val)
    (bq : b.val ≤ q) (hp : 0 ≤ p) (hn : p / q = 0 ∨ 2 ^ (-1022 : ℤ) ≤ p / q) (h : (M.div_rn a b).IsFin) :
    a.IsFin ∧ 0 ≤ (M.div_rn a b).val ∧ (1 - u) * (p / q) ≤ (M.div_rn a b).val := by
  have af := div_rn_isFin_left M h
  have a0 := ha.1.2 af
  have pa := ha.2 af
  have le : p / q ≤ a.val / b.val := by
    have q0 : 0 < q := b0.trans_le bq
    rw [div_le_div_iff₀ q0 b0]
    exact mul_le_mul pa bq b0.le a0
  refine ⟨af, ?_, ?_⟩
  · rw [div_rn_val M af bf h]; exact rn_nonneg M (div_nonneg a0 b0.le)
  · rw [div_rn_val M af bf h]
    rcases hn with h0 | hn
    · rw [h0, mul_zero]; exact rn_nonneg M (div_nonneg a0 b0.le)
    · exact (rn_ge_of_normal M hn).trans (rn_mono M le)

lemma torch_pow_low {x r : Float64Val} {k : ℕ} (h : r ∈ torch_pow x k) (xf : x.IsFin) (x1 : 1 ≤ x.val) :
    AtLeast r ((1 - 26 / 5 * u) * x.val ^ k) := by
  have a := h xf
  refine ⟨a.1, fun rf => ?_⟩
  have b := (abs_le.1 (a.2 rf)).1
  have p1 : 1 ≤ x.val ^ k := one_le_pow₀ x1
  rw [abs_of_nonneg (by linarith)] at b
  have hu : (2 : ℝ) ^ (-1000 : ℤ) ≤ u / 10 * 1 := by
    rw [mul_one]
    refine (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -57)).trans ?_
    unfold u; norm_num
  have h2 : u / 10 * 1 ≤ u / 10 * x.val ^ k :=
    mul_le_mul_of_nonneg_left p1 (div_nonneg u_nonneg (by norm_num))
  have e : (1 - 26 / 5 * u) * x.val ^ k = x.val ^ k - 51 / 10 * u * x.val ^ k - u / 10 * x.val ^ k := by ring
  linarith

/-! ### The logarithms and the exponent -/

/-- A number between `10^-301` and the largest double has a logarithm of size at most `710`. -/
lemma log_size_710 {x : ℝ} (lo : 1 / 10 ^ 301 ≤ x) (hi : x ≤ omegaMax) : |Real.log x| ≤ 710 := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) lo
  have l2 := Real.log_two_lt_d9
  have l20 := Real.log_two_gt_d9
  rw [abs_le]
  constructor
  · have h1 : (1 : ℝ) / 2 ^ 1000 ≤ x := by
      refine le_trans ?_ lo
      exact one_div_le_one_div_of_le (by positivity)
        (ten_le_two 5 20 6 (by norm_num) (by norm_num) (by norm_num))
    have h2 := Real.log_le_log (by positivity) h1
    rw [one_div, Real.log_inv, Real.log_pow] at h2
    push_cast at h2
    linarith
  · have h1 : x ≤ (2 : ℝ) ^ (1024 : ℤ) := by
      refine hi.trans ?_
      unfold omegaMax
      exact sub_le_self _ (zpow_nonneg (by norm_num) _)
    have h2 := Real.log_le_log x0 h1
    rw [Real.log_zpow] at h2
    push_cast at h2
    linarith

/-- One term `p * log` of the exponent. -/
lemma expo_term (M : ArithModel) {p l : Float64Val} {P lam : ℝ} (pf : p.IsFin) (pv : p.val = P) (P0 : 0 ≤ P)
    (P1 : P ≤ 147) (lf : l.IsFin) (le : |l.val - lam| ≤ 4 * u * |lam|) (lb : |lam| ≤ 710) :
    (M.mul_rn p l).IsFin ∧ |(M.mul_rn p l).val - P * lam| ≤ 3600 * u * P + etaMin ∧
      |(M.mul_rn p l).val| ≤ 711 * P + 1 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have l710 : |l.val| ≤ 711 := by
    have h1 := abs_sub_abs_le_abs_sub l.val lam
    have h2 : 4 * u * |lam| ≤ 4 * (1 / 10 ^ 15) * 710 :=
      mul_le_mul (by linarith) lb (abs_nonneg _) (by norm_num)
    linarith
  have pl : |p.val * l.val| ≤ 711 * P := by
    rw [pv, abs_mul, abs_of_nonneg P0, mul_comm (711 : ℝ)]
    exact mul_le_mul_of_nonneg_left l710 P0
  have big : (2 : ℝ) ^ (20 : ℤ) ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have k := holds.fields.mul_ok M pf lf (le_trans pl (le_trans (show 711 * P ≤ 2 ^ (20 : ℤ) by
    have : (2 : ℝ) ^ (20 : ℤ) = 1048576 := by norm_num
    linarith) big))
  have d1 : |(M.mul_rn p l).val - p.val * l.val| ≤ 711 * u * P + etaMin := by
    refine k.2.trans ?_
    have := mul_le_mul_of_nonneg_left pl hu
    have e : u * (711 * P) = 711 * u * P := by ring
    linarith
  have d2 : |p.val * l.val - P * lam| ≤ 2840 * u * P := by
    rw [pv, ← mul_sub, abs_mul, abs_of_nonneg P0]
    have h1 : 4 * u * |lam| ≤ 4 * u * 710 := mul_le_mul_of_nonneg_left lb (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (le.trans h1) P0
    have e : P * (4 * u * 710) = 2840 * u * P := by ring
    linarith
  have em := etaMin_small
  have d3 := abs_sub_le (M.mul_rn p l).val (p.val * l.val) (P * lam)
  refine ⟨k.1, ?_, ?_⟩
  · have e : 3600 * u * P = 711 * u * P + 2840 * u * P + 49 * (u * P) := by ring
    have := mul_nonneg hu P0
    linarith
  · have h1 := abs_sub_abs_le_abs_sub (M.mul_rn p l).val (p.val * l.val)
    have h2 : 711 * u * P ≤ 711 * (1 / 10 ^ 15) * 147 :=
      mul_le_mul (by linarith) P1 P0 (by norm_num)
    have h3 : (711 : ℝ) * (1 / 10 ^ 15) * 147 + 1 / 10 ^ 320 ≤ 1 := by
      have k1 := ten_inv (show 100 ≤ 320 by norm_num)
      have k : (711 : ℝ) * (1 / 10 ^ 15) * 147 + 1 / 10 ^ 100 ≤ 1 := by norm_num
      linarith
    linarith

/-- One rounded sum of the exponent. -/
lemma expo_add (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin)
    (ha : |a.val| ≤ 120000) (hb : |b.val| ≤ 120000) (hab : |a.val + b.val| ≤ 104600) :
    (M.add_rn a b).IsFin ∧ |(M.add_rn a b).val - (a.val + b.val)| ≤ u * 104600 ∧ |(M.add_rn a b).val| ≤ 104601 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have big : (240000 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    le_trans (show (240000 : ℝ) ≤ 2 ^ (20 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have k := holds.fields.add_ok M af bf (le_trans hab (le_trans (by norm_num) big))
  have d : |(M.add_rn a b).val - (a.val + b.val)| ≤ u * 104600 :=
    k.2.trans (mul_le_mul_of_nonneg_left hab hu)
  refine ⟨k.1, d, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub (M.add_rn a b).val (a.val + b.val)
  have h2 : u * 104600 ≤ 1 / 10 ^ 15 * 104600 := mul_le_mul_of_nonneg_right hu1 (by norm_num)
  have h3 : (1 : ℝ) / 10 ^ 15 * 104600 ≤ 1 := by norm_num
  linarith

/-- The exponent of lines 450-452 and 492-494, from four terms whose exact values add up to at most `147 * 710`. -/
lemma expo_sum (M : ArithModel) {t1 t2 t3 t4 : Float64Val} {e1 e2 e3 e4 P1 P2 P3 P4 : ℝ}
    (f1 : t1.IsFin) (f2 : t2.IsFin) (f3 : t3.IsFin) (f4 : t4.IsFin)
    (d1 : |t1.val - e1| ≤ 3600 * u * P1 + etaMin) (d2 : |t2.val - e2| ≤ 3600 * u * P2 + etaMin)
    (d3 : |t3.val - e3| ≤ 3600 * u * P3 + etaMin) (d4 : |t4.val - e4| ≤ 3600 * u * P4 + etaMin)
    (b1 : |e1| ≤ 710 * P1) (b2 : |e2| ≤ 710 * P2) (b3 : |e3| ≤ 710 * P3) (b4 : |e4| ≤ 710 * P4)
    (p1 : 0 ≤ P1) (p2 : 0 ≤ P2) (p3 : 0 ≤ P3) (p4 : 0 ≤ P4) (sum : P1 + P2 + P3 + P4 ≤ 147) :
    (M.add_rn (M.add_rn (M.add_rn t1 t2) t3) t4).IsFin ∧
      e1 + e2 + e3 + e4 - 94 / 10 ^ 12 ≤ (M.add_rn (M.add_rn (M.add_rn t1 t2) t3) t4).val ∧
      (M.add_rn (M.add_rn (M.add_rn t1 t2) t3) t4).val ≤ 104601 := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have em := etaMin_small
  have em0 := etaMin_pos
  -- each term is close to its exact value
  have small : ∀ P : ℝ, 0 ≤ P → P ≤ 147 → 3600 * u * P + etaMin ≤ 1 / 10 := by
    intro P P0 P1'
    have h1 : 3600 * u * P ≤ 3600 * (1 / 10 ^ 15) * 147 := mul_le_mul (by linarith) P1' P0 (by norm_num)
    have h2 : (3600 : ℝ) * (1 / 10 ^ 15) * 147 + 1 / 10 ^ 320 ≤ 1 / 10 := by
      have k1 := ten_inv (show 100 ≤ 320 by norm_num)
      have k : (3600 : ℝ) * (1 / 10 ^ 15) * 147 + 1 / 10 ^ 100 ≤ 1 / 10 := by norm_num
      linarith
    linarith
  have s1 := small P1 p1 (by linarith)
  have s2 := small P2 p2 (by linarith)
  have s3 := small P3 p3 (by linarith)
  have s4 := small P4 p4 (by linarith)
  have abs_t : ∀ (t e P : ℝ), |t - e| ≤ 1 / 10 → |e| ≤ 710 * P → |t| ≤ 710 * P + 1 / 10 := by
    intro t e P h1 h2
    have := abs_sub_abs_le_abs_sub t e
    linarith
  have a1 := abs_t _ _ _ (d1.trans s1) b1
  have a2 := abs_t _ _ _ (d2.trans s2) b2
  have a3 := abs_t _ _ _ (d3.trans s3) b3
  have a4 := abs_t _ _ _ (d4.trans s4) b4
  have A := expo_add M f1 f2 (by linarith) (by linarith)
    ((abs_add_le _ _).trans (by linarith))
  have A2 : |(M.add_rn t1 t2).val| ≤ 710 * (P1 + P2) + 3 / 10 := by
    have h1 := abs_sub_abs_le_abs_sub (M.add_rn t1 t2).val (t1.val + t2.val)
    have h2 := abs_add_le t1.val t2.val
    have h3 : u * 104600 ≤ 1 / 10 := by
      have : u * 104600 ≤ 1 / 10 ^ 15 * 104600 := mul_le_mul_of_nonneg_right hu1 (by norm_num)
      linarith
    linarith [A.2.1]
  have B := expo_add M A.1 f3 (by linarith) (by linarith)
    ((abs_add_le _ _).trans (by linarith))
  have B2 : |(M.add_rn (M.add_rn t1 t2) t3).val| ≤ 710 * (P1 + P2 + P3) + 5 / 10 := by
    have h1 := abs_sub_abs_le_abs_sub (M.add_rn (M.add_rn t1 t2) t3).val ((M.add_rn t1 t2).val + t3.val)
    have h2 := abs_add_le (M.add_rn t1 t2).val t3.val
    have h3 : u * 104600 ≤ 1 / 10 := by
      have : u * 104600 ≤ 1 / 10 ^ 15 * 104600 := mul_le_mul_of_nonneg_right hu1 (by norm_num)
      linarith
    linarith [B.2.1]
  have C := expo_add M B.1 f4 (by linarith) (by linarith)
    ((abs_add_le _ _).trans (by linarith))
  refine ⟨C.1, ?_, (le_abs_self _).trans C.2.2⟩
  have k1 := (abs_le.1 A.2.1).1
  have k2 := (abs_le.1 B.2.1).1
  have k3 := (abs_le.1 C.2.1).1
  have l1 := (abs_le.1 d1).1
  have l2' := (abs_le.1 d2).1
  have l3 := (abs_le.1 d3).1
  have l4 := (abs_le.1 d4).1
  have tot : 3600 * u * (P1 + P2 + P3 + P4) ≤ 3600 * u * 147 := mul_le_mul_of_nonneg_left sum (by linarith)
  have num : (3600 : ℝ) * u * 147 + 3 * (u * 104600) + 4 * (1 / 10 ^ 320) ≤ 94 / 10 ^ 12 := by
    have k1 := ten_inv (show 100 ≤ 320 by norm_num)
    have k : (3600 : ℝ) * u * 147 + 3 * (u * 104600) + 4 * (1 / 10 ^ 100) ≤ 94 / 10 ^ 12 := by unfold u; norm_num
    linarith
  have e : 3600 * u * (P1 + P2 + P3 + P4)
      = 3600 * u * P1 + 3600 * u * P2 + 3600 * u * P3 + 3600 * u * P4 := by ring
  linarith

/-! ### The amplitude of one component (lines 484-495) -/

/-- What the logarithms of lines 466-467 give: `L j` is the logarithm of a base `b j`. -/
def LogsOk (L : Fin 6 → Float64Val) (b : Fin 6 → ℝ) : Prop :=
  ∀ j, (L j).IsFin ∧ |(L j).val - Real.log (b j)| ≤ 4 * u * |Real.log (b j)| ∧
    1 / 10 ^ 301 ≤ b j ∧ b j ≤ omegaMax

/-- The signed term: `p * up` or `(-p) * down`. -/
lemma power_term (M : ArithModel) {p up down : Float64Val} {pt : ℤ} {bu bd : ℝ} (pf : p.IsFin) (pv : p.val = pt)
    (pb : |(pt : ℝ)| ≤ 147) (uf : up.IsFin) (ue : |up.val - Real.log bu| ≤ 4 * u * |Real.log bu|)
    (ub : |Real.log bu| ≤ 710) (df : down.IsFin) (de : |down.val - Real.log bd| ≤ 4 * u * |Real.log bd|)
    (db : |Real.log bd| ≤ 710) :
    let t := open Classical in if Float64Val.lt p float64Zero then M.mul_rn p.neg down else M.mul_rn p up
    let e := if 0 ≤ pt then (pt.toNat : ℝ) * Real.log bu else ((-pt).toNat : ℝ) * Real.log bd
    t.IsFin ∧ |t.val - e| ≤ 3600 * u * |(pt : ℝ)| + etaMin ∧ |e| ≤ 710 * |(pt : ℝ)| := by
  intro t e
  have lt_iff : Float64Val.lt p float64Zero ↔ pt < 0 := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin pf
    change v < 0 ↔ pt < 0
    have : v = (pt : ℝ) := pv
    rw [this]; exact_mod_cast Iff.rfl
  by_cases h : 0 ≤ pt
  · have nlt : ¬ Float64Val.lt p float64Zero := by rw [lt_iff]; omega
    have te : t = M.mul_rn p up := by simp only [t, if_neg nlt]
    have ee : e = (pt.toNat : ℝ) * Real.log bu := by simp only [e, if_pos h]
    have cast : (pt.toNat : ℝ) = (pt : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    have P0 : (0 : ℝ) ≤ pt := by exact_mod_cast h
    rw [abs_of_nonneg P0] at pb ⊢
    have k := expo_term M pf pv P0 pb uf ue ub
    rw [te, ee, cast]
    refine ⟨k.1, k.2.1, ?_⟩
    rw [abs_mul, abs_of_nonneg P0, mul_comm (710 : ℝ)]
    exact mul_le_mul_of_nonneg_left ub P0
  · have lt : Float64Val.lt p float64Zero := by rw [lt_iff]; omega
    have te : t = M.mul_rn p.neg down := by simp only [t, if_pos lt]
    have ee : e = ((-pt).toNat : ℝ) * Real.log bd := by simp only [e, if_neg h]
    have cast : ((-pt).toNat : ℝ) = -(pt : ℝ) := by
      have : (((-pt).toNat : ℕ) : ℤ) = -pt := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have P0 : (0 : ℝ) ≤ -(pt : ℝ) := by
      have : (pt : ℝ) < 0 := by exact_mod_cast (not_le.1 h)
      linarith
    have ab : |(pt : ℝ)| = -(pt : ℝ) := by rw [← abs_neg, abs_of_nonneg P0]
    rw [ab] at pb ⊢
    have k := expo_term M (isFin_neg_iff.2 pf) (show p.neg.val = -(pt : ℝ) by rw [val_neg, pv]) P0 pb df de db
    rw [te, ee, cast]
    refine ⟨k.1, k.2.1, ?_⟩
    rw [abs_mul, abs_of_nonneg P0, mul_comm (710 : ℝ)]
    exact mul_le_mul_of_nonneg_left db P0

/-- The exponential on the card, from below. -/
lemma exp_card_low {g : Float64Val} {a E : ℝ} (g0 : |g.val - Real.exp a| ≤ 4 * u * Real.exp a + 2 ^ (-1000 : ℤ))
    (h1' : E - 94 / 10 ^ 12 ≤ a) (lo : -231 ≤ a) :
    (1 - 95 / 10 ^ 12) * Real.exp E ≤ g.val ∧ (2 : ℝ) ^ (-463 : ℤ) ≤ g.val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have h2' : (1 - 94 / 10 ^ 12) * Real.exp E ≤ Real.exp a := by
    have h3' : 1 - 94 / 10 ^ 12 ≤ Real.exp (-(94 / 10 ^ 12)) := by
      have := Real.add_one_le_exp (-(94 / 10 ^ 12 : ℝ))
      linarith
    have h4' := mul_le_mul_of_nonneg_right h3' (Real.exp_pos E).le
    rw [← Real.exp_add] at h4'
    exact h4'.trans (Real.exp_le_exp.2 (by linarith))
  have big : (2 : ℝ) ^ (-462 : ℤ) ≤ Real.exp a := by
    have h3' : Real.exp 231 ≤ 2 ^ (462 : ℤ) := by
      have h4' : Real.exp 1 ≤ 4 := by
        have := Real.exp_one_lt_d9
        linarith
      have h5' := pow_le_pow_left₀ (Real.exp_pos 1).le h4' 231
      rw [← Real.exp_nat_mul] at h5'
      have e : ((231 : ℕ) : ℝ) * 1 = 231 := by norm_num
      rw [e] at h5'
      refine h5'.trans (le_of_eq ?_)
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
      all_goals rfl
    have h6' : (2 : ℝ) ^ (-462 : ℤ) ≤ Real.exp (-231) := by
      rw [Real.exp_neg, zpow_neg]
      exact inv_anti₀ (Real.exp_pos _) h3'
    exact h6'.trans (Real.exp_le_exp.2 lo)
  have h7' := (abs_le.1 g0).1
  have h8' : (2 : ℝ) ^ (-1000 : ℤ) ≤ u * 2 ^ (-462 : ℤ) := by
    unfold u
    rw [← zpow_add₀ (two_ne_zero)]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have h9' := mul_le_mul_of_nonneg_left big hu
  have ea : (1 - 5 * u) * Real.exp a ≤ g.val := by
    rw [show (1 - 5 * u) * Real.exp a = Real.exp a - 4 * u * Real.exp a - u * Real.exp a by ring]
    linarith
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ ea
    have h10 := mul_le_mul_of_nonneg_left h2' (show (0 : ℝ) ≤ 1 - 5 * u by linarith)
    refine le_trans ?_ h10
    have h11 : 1 - 95 / 10 ^ 12 ≤ (1 - 5 * u) * (1 - 94 / 10 ^ 12) := by unfold u; norm_num
    have h12 := mul_le_mul_of_nonneg_right h11 (Real.exp_pos E).le
    rw [mul_assoc] at h12
    exact h12
  · refine le_trans ?_ ea
    have h10 := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - 5 * u by linarith) big (by positivity) (by linarith)
    refine le_trans (le_of_eq ?_) h10
    rw [show (-463 : ℤ) = -1 + -462 by norm_num, zpow_add₀ (two_ne_zero), zpow_neg_one, one_div]

/-! ### The product of the card, from below, for numbers that are not below 0 -/

/-- `card_dot` of numbers that are never below 0: never below 0, and if finite, not below the exact value
less the error of the check (`Checked.bounds`). -/
lemma card_low (M : ArithModel) {n : ℕ} {a b : Fin n → Float64Val} {r : Float64Val} (h : r ∈ card_dot M a b)
    (ha : ∀ i, NonNegOrInf (a i)) (hb : ∀ i, NonNegOrInf (b i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (a i).IsFin ∧ (b i).IsFin) ∧
      (∑ i, (a i).val * (b i).val)
        - (((n : ℝ) + 1 / 20) * u * (∑ i, (a i).val * (b i).val) + n * etaMin * (1 + u) ^ n) ≤ r.val) := by
  have c : CheckedSigned a b r := Prog.mem_any.1 h
  refine ⟨c.nni ha hb, fun rf => ?_⟩
  have f := c.checked.finite rf
  exact ⟨f, (c.checked.bounds rf (fun i => (ha i).2 (f i).1) fun i => (hb i).2 (f i).2).1⟩

/-- The bound of the sum of the terms (lines 484-491). -/
lemma base_low (M : ArithModel) {nt nx : ℕ} {N0 N1 : Float64Val} {pk : Fin nt → Float64Val}
    {pl : Fin nx → Float64Val} {A : Fin nt → Fin nx → Float64Val} (h0 : 1 ≤ N0.val) (h1 : 1 ≤ N1.val)
    (size : nt * nx ≤ 2500) (hA : ∀ k l, NonNegOrInf (A k l))
    (pkl : ∀ k : Fin nt, AtLeast (pk k) ((1 - 26 / 5 * u) * N0.val ^ k.val))
    (pll : ∀ l : Fin nx, AtLeast (pl l) ((1 - 26 / 5 * u) * N1.val ^ l.val)) {supR base : Float64Val}
    (hsup : supR ∈ card_dot M
      (fun m : Fin (nt * nx) => M.mul_rn (pk (finProdFinEquiv.symm m).1) (pl (finProdFinEquiv.symm m).2))
      (fun m => A (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2))
    (sf : supR.IsFin) (supge : (1 - u) * supR.val ≤ base.val) (floor : (1 - u) * (1 / 10 ^ 150) ≤ base.val)
    (A0 : ∀ k l, 0 ≤ (A k l).val) :
    (1 - 2600 * u) * (∑ k : Fin nt, ∑ l : Fin nx, N0.val ^ k.val * N1.val ^ l.val * (A k l).val) ≤ base.val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  set f : Fin (nt * nx) → Float64Val := fun m =>
    M.mul_rn (pk (finProdFinEquiv.symm m).1) (pl (finProdFinEquiv.symm m).2) with hf
  set g : Fin (nt * nx) → Float64Val := fun m => A (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 with hg
  have fnn : ∀ m, NonNegOrInf (f m) := fun m => nonNegOrInf_mul_rn M (pkl _).1 (pll _).1
  have gnn : ∀ m, NonNegOrInf (g m) := fun m => hA _ _
  have low := card_low M hsup fnn gnn
  obtain ⟨all, all2⟩ := low.2 sf
  set P := ∑ k : Fin nt, ∑ l : Fin nx, N0.val ^ k.val * N1.val ^ l.val * (A k l).val with hP
  have N00 : (0 : ℝ) ≤ N0.val := by linarith
  have N10 : (0 : ℝ) ≤ N1.val := by linarith
  have P0 : 0 ≤ P := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (pow_nonneg N00 _) (pow_nonneg N10 _)) (A0 k l)
  have tlow : ∀ m, (1 - 13 * u) * (N0.val ^ (finProdFinEquiv.symm m).1.val * N1.val ^ (finProdFinEquiv.symm m).2.val
      * (A (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2).val) ≤ (f m).val * (g m).val := by
    intro m
    set k := (finProdFinEquiv.symm m).1 with hk
    set l := (finProdFinEquiv.symm m).2 with hl
    have ef : f m = M.mul_rn (pk k) (pl l) := rfl
    have eg : g m = A k l := rfl
    have args : (M.mul_rn (pk k) (pl l)).IsFin ∧ (A k l).IsFin := by rw [← ef, ← eg]; exact all m
    have args2 := mul_rn_isFin_args M args.1
    rw [ef, eg]
    have pkv := (pkl k).2 args2.1
    have plv := (pll l).2 args2.2
    have x1 : 1 ≤ N0.val ^ k.val := one_le_pow₀ h0
    have y1 : 1 ≤ N1.val ^ l.val := one_le_pow₀ h1
    have h5 : (0 : ℝ) ≤ 1 - 26 / 5 * u := by linarith
    have xy1 : 1 ≤ N0.val ^ k.val * N1.val ^ l.val := by
      have := mul_le_mul x1 y1 zero_le_one (le_trans zero_le_one x1)
      rwa [one_mul] at this
    have inner := atLeast_mul M (pkl k) (pll l) (mul_nonneg h5 (le_trans zero_le_one x1))
      (mul_nonneg h5 (le_trans zero_le_one y1)) (Or.inr (by
        refine normal_of_ge (le_trans quarter ?_)
        have half : (1 : ℝ) / 2 ≤ 1 - 26 / 5 * u := by linarith
        have a1' := mul_le_mul half x1 zero_le_one h5
        have a2' := mul_le_mul half y1 zero_le_one h5
        rw [mul_one] at a1' a2'
        exact mul_le_mul a1' a2' (by norm_num) (mul_nonneg h5 (le_trans zero_le_one x1))))
    have iv := inner.2 args.1
    have h13 : (1 - 13 * u) * (N0.val ^ k.val * N1.val ^ l.val) ≤
        (M.mul_rn (pk k) (pl l)).val := by
      refine le_trans ?_ iv
      have h14 : 1 - 13 * u ≤ (1 - u) * ((1 - 26 / 5 * u) * (1 - 26 / 5 * u)) := by
        have e : (1 - u) * ((1 - 26 / 5 * u) * (1 - 26 / 5 * u)) = 1 - 57 / 5 * u + u * u * (936 / 25 - 676 / 25 * u) := by ring
        have := mul_nonneg (mul_nonneg hu hu) (show (0 : ℝ) ≤ 936 / 25 - 676 / 25 * u by linarith)
        linarith
      have h15 := mul_le_mul_of_nonneg_right h14 (le_trans zero_le_one xy1)
      have e : (1 - u) * ((1 - 26 / 5 * u) * N0.val ^ k.val * ((1 - 26 / 5 * u) * N1.val ^ l.val))
          = (1 - u) * ((1 - 26 / 5 * u) * (1 - 26 / 5 * u)) * (N0.val ^ k.val * N1.val ^ l.val) := by ring
      linarith
    have h16 := mul_le_mul_of_nonneg_right h13 (A0 k l)
    have e : (1 - 13 * u) * (N0.val ^ k.val * N1.val ^ l.val) * (A k l).val
        = (1 - 13 * u) * (N0.val ^ k.val * N1.val ^ l.val * (A k l).val) := by ring
    linarith
  have reindex : ∑ m : Fin (nt * nx), N0.val ^ (finProdFinEquiv.symm m).1.val * N1.val ^ (finProdFinEquiv.symm m).2.val
      * (A (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2).val = P := by
    rw [hP, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  have tsum : (1 - 13 * u) * P ≤ ∑ m, (f m).val * (g m).val := by
    have k := Finset.sum_le_sum (s := Finset.univ) fun m _ => tlow m
    rwa [← Finset.mul_sum, reindex] at k
  have S0 : 0 ≤ ∑ m, (f m).val * (g m).val :=
    Finset.sum_nonneg fun m _ => mul_nonneg ((fnn m).2 (all m).1) ((gnn m).2 (all m).2)
  have big : (1 - 2515 * u) * P - 5000 * etaMin ≤ base.val := by
    have etaMin0 := etaMin_pos.le
    have g1 : (((nt * nx : ℕ) : ℝ) + 1 / 20) * u ≤ 2501 * u := by
      have n1 : ((nt * nx : ℕ) : ℝ) ≤ 2500 := by exact_mod_cast size
      exact mul_le_mul_of_nonneg_right (by linarith) hu
    have g2 := (growth_10201 (N := nt * nx) (by omega)).2
    set S := ∑ m, (f m).val * (g m).val with hS
    have e1 := mul_le_mul_of_nonneg_right g1 S0
    have e2 : ((nt * nx : ℕ) : ℝ) * etaMin * (1 + u) ^ (nt * nx) ≤ 5000 * etaMin := by
      have n1 : ((nt * nx : ℕ) : ℝ) ≤ 2500 := by exact_mod_cast size
      have h1' := mul_le_mul (mul_le_mul_of_nonneg_right n1 etaMin0) g2
        (pow_nonneg (by linarith) _) (mul_nonneg (by norm_num) etaMin0)
      linarith
    have h3' : (1 - 2501 * u) * S - 5000 * etaMin ≤ supR.val := by
      have e : (1 - 2501 * u) * S = S - 2501 * u * S := by ring
      linarith
    have q2 : (0 : ℝ) ≤ 1 - 2501 * u := by linarith
    have h4' := mul_le_mul_of_nonneg_left h3' q0
    have h5' := mul_le_mul_of_nonneg_left tsum (mul_nonneg q0 q2)
    have h7' : 1 - 2515 * u ≤ (1 - u) * (1 - 2501 * u) * (1 - 13 * u) := by
      have e : (1 - u) * (1 - 2501 * u) * (1 - 13 * u)
          = 1 - 2515 * u + u * u * (35027 - 32513 * u) := by ring
      have := mul_nonneg (mul_nonneg hu hu) (show (0 : ℝ) ≤ 35027 - 32513 * u by linarith)
      linarith
    have h8' := mul_le_mul_of_nonneg_right h7' P0
    have h9' : (1 - u) * (5000 * etaMin) ≤ 1 * (5000 * etaMin) :=
      mul_le_mul_of_nonneg_right q1 (by linarith)
    have e1' : (1 - u) * (1 - 2501 * u) * ((1 - 13 * u) * P)
        = (1 - u) * (1 - 2501 * u) * (1 - 13 * u) * P := by ring
    have e2' : (1 - u) * ((1 - 2501 * u) * S - 5000 * etaMin)
        = (1 - u) * (1 - 2501 * u) * S - (1 - u) * (5000 * etaMin) := by ring
    linarith
  by_cases hP0 : 1 / 10 ^ 160 ≤ P
  · have h1' : 5000 * etaMin ≤ 80 * u * P := by
      have h2' : 5000 * etaMin ≤ 80 * u * (1 / 10 ^ 160) := by
        have h3' : (5000 : ℝ) * (1 / 10 ^ 320) ≤ 80 * u * (1 / 10 ^ 160) := by
          have k1 := ten_inv (show 200 ≤ 320 by norm_num)
          have k : (5000 : ℝ) * (1 / 10 ^ 200) ≤ 80 * u * (1 / 10 ^ 160) := by unfold u; norm_num
          linarith
        linarith [etaMin_small]
      exact h2'.trans (mul_le_mul_of_nonneg_left hP0 (by linarith))
    have e : (1 - 2600 * u) * P = (1 - 2515 * u) * P - 80 * u * P - 5 * (u * P) := by ring
    have := mul_nonneg hu P0
    linarith
  · have h1' : P ≤ (1 - u) * (1 / 10 ^ 150) := by
      have h2' : (1 : ℝ) / 10 ^ 160 ≤ (1 - 1 / 10 ^ 15) * (1 / 10 ^ 150) := by norm_num
      have h3' : (1 - 1 / 10 ^ 15) * (1 / 10 ^ 150 : ℝ) ≤ (1 - u) * (1 / 10 ^ 150) :=
        mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      linarith [not_le.1 hP0]
    have h4' : (1 - 2600 * u) * P ≤ 1 * P := mul_le_mul_of_nonneg_right (by linarith) P0
    linarith

end models.cell_models
