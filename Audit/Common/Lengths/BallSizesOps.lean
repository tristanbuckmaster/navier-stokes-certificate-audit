import Audit.Common.Lengths.BallSizesRound
import Audit.arith.kernels.balls

/-!
# How the size of a ball grows: sum, product, product with a number, sign, conjugate, parts, `i`, inverse

`Common/Lengths.md`, section 3, proved from the definitions of `Audit/arith/kernels/balls.lean` with their
roundings. Finiteness of the result is derived, not assumed.

The absolute terms are `2^-990` here. The product has `2^-990 (1 + A + B)`: the bound of the page, with a constant
alone, is false (`Audit/Common/Lengths/BallSizes.lean`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

/-- The absolute term of the bounds below. -/
noncomputable def tiny : ℝ := 2 ^ (-990 : ℤ)

/-- The relative factor of the bounds below, that of the page. -/
noncomputable def grow : ℝ := 1 + 2 ^ (-40 : ℤ)

lemma tiny_pos : 0 < tiny := by unfold tiny; positivity

lemma grow_pos : 0 < grow := by unfold grow; positivity

lemma eta_tiny : 2 ^ (20 : ℕ) * etaMin ≤ tiny := by
  unfold etaMin tiny
  rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

lemma u_grow {k : ℝ} (hk : k ≤ 1000) : 1 + k * u ≤ grow := by
  unfold grow
  have h : (1000 : ℝ) * u ≤ 2 ^ (-40 : ℤ) := by unfold u; norm_num
  have := mul_le_mul_of_nonneg_right hk u_pos'
  linarith

/-! ### The building blocks on pairs -/

/-- `sum_exact`: both words. -/
lemma sum_exact_le (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Le a A) (hb : Le b B) (h : A + B ≤ big) :
    (arith.kernels.exact_arith.sum_exact M a b).1.IsFin ∧ (arith.kernels.exact_arith.sum_exact M a b).2.IsFin ∧
      |(arith.kernels.exact_arith.sum_exact M a b).1.val| ≤ (1 + u) * (A + B) ∧
      |(arith.kernels.exact_arith.sum_exact M a b).2.val| ≤
        u * |(arith.kernels.exact_arith.sum_exact M a b).1.val| := by
  rcases out : arith.kernels.exact_arith.sum_exact M a b with ⟨s, e⟩
  obtain ⟨hs, -, he, -, hfin⟩ := arith.kernels.exact_arith.sum_exact.contract M out
  obtain ⟨sb, -⟩ := add_rn_le M ha hb h
  rw [← hs] at sb
  have hB : |b.val| < omegaMax := by
    have hA := ha.nonneg
    have lt : big < 2 ^ (1001 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have o := two_zpow_le_omegaMax (e := 1001) (by norm_num)
    have le : |b.val| ≤ big := hb.2.trans (by linarith only [h, hA])
    exact le.trans_lt (lt.trans_le o)
  have ef := hfin sb.1 hB
  exact ⟨sb.1, ef, sb.2, (he ef).2.2⟩

lemma pair_sum_le (M : ArithModel) {ah al bh bl : Float64Val} {Ah Al Bh Bl : ℝ} (h1 : Le ah Ah) (h2 : Le al Al)
    (h3 : Le bh Bh) (h4 : Le bl Bl) (h : Ah + Al + Bh + Bl ≤ P990) :
    (pair_sum M ah al bh bl).1.IsFin ∧ (pair_sum M ah al bh bl).2.IsFin ∧
      |(pair_sum M ah al bh bl).1.val| + |(pair_sum M ah al bh bl).2.val| ≤ (1 + 8 * u) * (Ah + Al + Bh + Bl) := by
  have n1 := h1.nonneg
  have n2 := h2.nonneg
  have n3 := h3.nonneg
  have n4 := h4.nonneg
  have u0 := u_pos'
  have u1 := u_tiny
  have S0 : 0 ≤ Ah + Al + Bh + Bl := by positivity
  have h4big := mul_P990_le_big
  have p990 := P990_pos
  obtain ⟨s_fin, e_fin, sv, ev⟩ := sum_exact_le M h1 h3 (by linarith)
  rw [pair_sum_def]
  rcases out : arith.kernels.exact_arith.sum_exact M ah bh with ⟨s, e⟩
  rw [out] at s_fin e_fin sv ev
  dsimp only at s_fin e_fin sv ev ⊢
  have sL : Le s ((1 + u) * (Ah + Bh)) := ⟨s_fin, sv⟩
  have eL : Le e (u * ((1 + u) * (Ah + Bh))) := ⟨e_fin, ev.trans (mul_le_mul_of_nonneg_left sv u0)⟩
  have c1 : (1 + u) * (Al + Bl) ≤ 2 * P990 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have c2 : u * ((1 + u) * (Ah + Bh)) ≤ P990 := by
    have : u * (1 + u) * (Ah + Bh) ≤ 1 * P990 :=
      mul_le_mul (by nlinarith only [u0, u1]) (by linarith) (by positivity) (by norm_num)
    linarith only [this, mul_assoc u (1 + u) (Ah + Bh)]
  obtain ⟨t, -⟩ := add_rn_le M h2 h4 (by linarith only [h, n1, n3, h4big, p990])
  obtain ⟨w, -⟩ := add_rn_le M eL t (by linarith only [c1, c2, h4big, p990])
  set e' := M.add_rn e (M.add_rn al bl) with he'
  have c3 : (1 + u) * (Ah + Bh) ≤ 2 * P990 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have c4 : (1 + u) * (u * ((1 + u) * (Ah + Bh)) + (1 + u) * (Al + Bl)) ≤ 2 * (3 * P990) :=
    mul_le_mul (by linarith) (by linarith only [c1, c2]) (by positivity) (by norm_num)
  have big10 := mul_P990_le_big
  obtain ⟨f1, f2, fv, lv⟩ := sum_exact_le M sL w (by linarith only [c3, c4, big10, p990])
  refine ⟨f1, f2, ?_⟩
  have total := add_le_add fv (lv.trans (mul_le_mul_of_nonneg_left fv u0))
  refine total.trans ?_
  set X := Ah + Bh with hX
  set Y := Al + Bl with hY
  have X0 : 0 ≤ X := by positivity
  have Y0 : 0 ≤ Y := by positivity
  rw [show Ah + Al + Bh + Bl = X + Y by rw [hX, hY]; ring]
  have k1 : (1 + u) * (1 + u) * ((1 + u) + (1 + u) * (u * (1 + u))) ≤ 1 + 8 * u := by
    nlinarith only [u0, u1, mul_nonneg u0 u0, pow_le_pow_left₀ u0 u1 2, pow_le_pow_left₀ u0 u1 3,
      pow_le_pow_left₀ u0 u1 4]
  have k2 : (1 + u) * (1 + u) * ((1 + u) * (1 + u)) ≤ 1 + 8 * u := by
    nlinarith only [u0, u1, mul_nonneg u0 u0, pow_le_pow_left₀ u0 u1 2, pow_le_pow_left₀ u0 u1 3,
      pow_le_pow_left₀ u0 u1 4]
  calc (1 + u) * ((1 + u) * X + (1 + u) * (u * ((1 + u) * X) + (1 + u) * Y))
        + u * ((1 + u) * ((1 + u) * X + (1 + u) * (u * ((1 + u) * X) + (1 + u) * Y)))
      = (1 + u) * (1 + u) * ((1 + u) + (1 + u) * (u * (1 + u))) * X
        + (1 + u) * (1 + u) * ((1 + u) * (1 + u)) * Y := by ring
    _ ≤ (1 + 8 * u) * X + (1 + 8 * u) * Y :=
        add_le_add (mul_le_mul_of_nonneg_right k1 X0) (mul_le_mul_of_nonneg_right k2 Y0)
    _ = _ := by ring

lemma pair_prod_le (M : ArithModel) {ah al bh bl : Float64Val} {Ah Al Bh Bl : ℝ} (h1 : Le ah Ah) (h2 : Le al Al)
    (h3 : Le bh Bh) (h4 : Le bl Bl) (h : (Ah + Al) * (Bh + Bl) ≤ P900) :
    (pair_prod M ah al bh bl).1.IsFin ∧ (pair_prod M ah al bh bl).2.IsFin ∧
      |(pair_prod M ah al bh bl).1.val| + |(pair_prod M ah al bh bl).2.val| ≤
        (1 + 8 * u) * ((Ah + Al) * (Bh + Bl)) + 10 * etaMin := by
  have n1 := h1.nonneg
  have n2 := h2.nonneg
  have n3 := h3.nonneg
  have n4 := h4.nonneg
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p900 := P900_pos
  have η1 : etaMin ≤ P900 := by linarith only [mul_eta_le_P900, η0]
  have big900 : 100 * P900 ≤ big := by
    linarith only [mul_P900_le_P990, P990_le_big, p900]
  have s1 : Ah * Bh + Al * Bh + Ah * Bl ≤ (Ah + Al) * (Bh + Bl) := by
    have := mul_nonneg n2 n4
    linarith only [this, show (Ah + Al) * (Bh + Bl) = Ah * Bh + Al * Bh + Ah * Bl + Al * Bl by ring]
  have hh0 : 0 ≤ Ah * Bh := mul_nonneg n1 n3
  have lh0 : 0 ≤ Al * Bh := mul_nonneg n2 n3
  have hl0 : 0 ≤ Ah * Bl := mul_nonneg n1 n4
  have top := mul_rn_le M h1 h3 (by linarith only [s1, h, lh0, hl0, big900, p900])
  have err : Le (M.fma_rn ah bh (M.mul_rn ah bh).neg) ((1 + u) * (u * (Ah * Bh) + etaMin) + etaMin) := by
    have prod : |ah.val * bh.val| ≤ Ah * Bh := by
      rw [abs_mul]; exact mul_le_mul h1.2 h3.2 (abs_nonneg _) n1
    have tv : (M.mul_rn ah bh).val = M.rn (ah.val * bh.val) := by
      have fin := top.1
      rw [mul_rn_finite M h1.1 h3.1] at fin ⊢
      exact roundRNVal_val M fin
    have dist : |ah.val * bh.val + (M.mul_rn ah bh).neg.val| ≤ u * (Ah * Bh) + etaMin := by
      rw [val_neg, tv, ← sub_eq_add_neg, abs_sub_comm]
      refine (abs_rn_sub_le M _).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left prod u0) (by linarith only [η0])
    have nf : (M.mul_rn ah bh).neg.IsFin := isFin_neg_iff.2 top.1
    have small : u * (Ah * Bh) + etaMin ≤ 2 * P900 := by
      have : u * (Ah * Bh) ≤ 1 * P900 :=
        mul_le_mul (by linarith only [u1]) (by linarith only [s1, h, lh0, hl0]) hh0 (by norm_num)
      linarith only [this, η1]
    obtain ⟨fin, v⟩ := rn_fin M (dist.trans (small.trans (by linarith only [big900, p900])))
    rw [← fma_rn_finite M h1.1 h3.1 nf] at fin v
    refine ⟨fin, ?_⟩
    rw [v]
    exact (rn_abs_le M _).trans (add_le_add (mul_le_mul_of_nonneg_left dist (by linarith only [u0])) le_rfl)
  set E := (1 + u) * (u * (Ah * Bh) + etaMin) + etaMin with hE
  have P : (Ah * Bh) ≤ P900 ∧ Al * Bh ≤ P900 ∧ Ah * Bl ≤ P900 :=
    ⟨by linarith only [s1, h, lh0, hl0], by linarith only [s1, h, hh0, hl0], by linarith only [s1, h, lh0, hh0]⟩
  have E1 : E ≤ 6 * P900 := by
    have a : u * (Ah * Bh) ≤ 1 * P900 := mul_le_mul (by linarith only [u1]) P.1 hh0 (by norm_num)
    have b : (1 + u) * (u * (Ah * Bh) + etaMin) ≤ 2 * (2 * P900) :=
      mul_le_mul (by linarith only [u1]) (by linarith only [a, η1]) (add_nonneg (mul_nonneg u0 hh0) η0.le)
        (by norm_num)
    linarith only [hE, b, η1, p900]
  have cross := fma_rn_le M h2 h3 err (by linarith only [P.2.1, E1, big900, p900])
  set C := (1 + u) * (Al * Bh + E) + etaMin with hC
  have C1 : C ≤ 16 * P900 := by
    have E0 : 0 ≤ E := err.nonneg
    have b : (1 + u) * (Al * Bh + E) ≤ 2 * (7 * P900) :=
      mul_le_mul (by linarith only [u1]) (by linarith only [P.2.1, E1]) (add_nonneg lh0 E0) (by norm_num)
    linarith only [hC, b, η1, p900]
  have last := fma_rn_le M h1 h4 cross (by linarith only [P.2.2, C1, big900, p900])
  rw [pair_prod_def]
  dsimp only
  refine ⟨top.1, last.1, (add_le_add top.2 last.2).trans ?_⟩
  have k1 : (1 + u) + (1 + u) * ((1 + u) * ((1 + u) * u)) ≤ 1 + 8 * u := by
    nlinarith only [u0, u1, mul_nonneg u0 u0, pow_le_pow_left₀ u0 u1 2, pow_le_pow_left₀ u0 u1 3,
      pow_le_pow_left₀ u0 u1 4]
  have k2 : (1 + u) * (1 + u) ≤ 1 + 8 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
  have k3 : (1 + u) ≤ 1 + 8 * u := by linarith only [u0]
  have k4 : 1 + (1 + u) * ((1 + u) * ((1 + u) + 1) + 1) + 1 ≤ 10 := by
    nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2, pow_le_pow_left₀ u0 u1 3]
  have expand : (1 + u) * (Ah * Bh) + etaMin + ((1 + u) * (Ah * Bl + C) + etaMin)
      = ((1 + u) + (1 + u) * ((1 + u) * ((1 + u) * u))) * (Ah * Bh) + ((1 + u) * (1 + u)) * (Al * Bh)
        + (1 + u) * (Ah * Bl) + (1 + (1 + u) * ((1 + u) * ((1 + u) + 1) + 1) + 1) * etaMin := by
    rw [hC, hE]; ring
  rw [expand]
  have t := add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right k1 hh0)
    (mul_le_mul_of_nonneg_right k2 lh0)) (mul_le_mul_of_nonneg_right k3 hl0))
    (mul_le_mul_of_nonneg_right k4 η0.le)
  refine t.trans (add_le_add ?_ le_rfl)
  have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 1 + 8 * u by linarith only [u0])
  linarith only [this]

lemma sum_exact_ordered_le (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Le a A) (hb : Le b B)
    (h : A + B ≤ P990) :
    (arith.kernels.exact_arith.sum_exact_ordered M a b).1.IsFin ∧
      (arith.kernels.exact_arith.sum_exact_ordered M a b).2.IsFin ∧
      |(arith.kernels.exact_arith.sum_exact_ordered M a b).1.val| +
        |(arith.kernels.exact_arith.sum_exact_ordered M a b).2.val| ≤ (1 + 4 * u) * (A + B) := by
  have n1 := ha.nonneg
  have n2 := hb.nonneg
  have u0 := u_pos'
  have u1 := u_tiny
  have p990 := P990_pos
  have big990 := mul_P990_le_big
  have S0 : 0 ≤ A + B := add_nonneg n1 n2
  obtain ⟨s, sv⟩ := add_rn_le M ha hb (by linarith only [h, big990, p990])
  have s2 : (1 + u) * (A + B) ≤ 2 * P990 := mul_le_mul (by linarith only [u1]) h S0 (by norm_num)
  obtain ⟨t, tv⟩ := sub_rn_le M s ha (by linarith only [s2, h, n2, big990, p990])
  have t2 : (1 + u) * ((1 + u) * (A + B) + A) ≤ 2 * (3 * P990) :=
    mul_le_mul (by linarith only [u1]) (by linarith only [s2, h, n2]) (add_nonneg (mul_nonneg (by linarith only [u0]) S0) n1)
      (by norm_num)
  obtain ⟨w, wv⟩ := sub_rn_le M hb t (by linarith only [t2, h, n1, big990, p990])
  rw [arith.kernels.exact_arith.sum_exact_ordered_def]
  dsimp only
  refine ⟨s.1, w.1, ?_⟩
  set sum := M.add_rn a b with hsum
  set d := M.sub_rn sum a with hd
  have ab : |a.val + b.val| ≤ A + B := (abs_add_le _ _).trans (add_le_add ha.2 hb.2)
  have e1 : |sum.val - (a.val + b.val)| ≤ u * (A + B) := by
    have fin := s.1
    rw [hsum, add_rn_finite M ha.1 hb.1] at fin ⊢
    rw [roundRNVal_val M fin]
    exact (rn_add_err M (isFloat64Unbounded_val ha.1) (isFloat64Unbounded_val hb.1)).trans
      (mul_le_mul_of_nonneg_left ab u0)
  have e2 : |sum.val - a.val| ≤ u * (A + B) + B := by
    have e : sum.val - a.val = (sum.val - (a.val + b.val)) + b.val := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add e1 hb.2)
  have e3 : |d.val - (sum.val - a.val)| ≤ u * (u * (A + B) + B) := by
    have sf : sum.IsFin := s.1
    have fin : (M.sub_rn sum a).IsFin := t.1
    rw [hd, sub_rn_finite M sf ha.1] at *
    rw [roundRNVal_val M fin]
    have := rn_add_err M (isFloat64Unbounded_val sf) (isFloat64Unbounded_val (isFin_neg_iff.2 ha.1))
    rw [val_neg, ← sub_eq_add_neg] at this
    exact this.trans (mul_le_mul_of_nonneg_left e2 u0)
  have e4 : |b.val - d.val| ≤ u * (A + B) + u * (u * (A + B) + B) := by
    have e : b.val - d.val = -(sum.val - (a.val + b.val)) - (d.val - (sum.val - a.val)) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ e3)
    rw [abs_neg]; exact e1
  have e5 : |(M.sub_rn b d).val| ≤ 3 * u * (A + B) := by
    refine wv.trans ?_
    have e6 : u * (A + B) + u * (u * (A + B) + B) ≤ u * (2 + u) * (A + B) := by
      have : u * B ≤ u * (A + B) := mul_le_mul_of_nonneg_left (by linarith only [n1]) u0
      nlinarith only [this, u0, S0]
    have k : (1 + u) * (u * (2 + u)) ≤ 3 * u := by
      nlinarith only [u0, u1, mul_nonneg u0 u0, pow_le_pow_left₀ u0 u1 2,
        mul_le_mul_of_nonneg_left u1 (mul_nonneg u0 u0)]
    calc (1 + u) * |b.val - d.val| ≤ (1 + u) * (u * (2 + u) * (A + B)) :=
          mul_le_mul_of_nonneg_left (e4.trans e6) (by linarith only [u0])
      _ = ((1 + u) * (u * (2 + u))) * (A + B) := by ring
      _ ≤ 3 * u * (A + B) := mul_le_mul_of_nonneg_right k S0
  have := add_le_add s.2 e5
  linarith only [this]

/-! ### Sum -/

private lemma two_le_990 {x : ℝ} (h : x ≤ P900) : 4 * x ≤ P990 := by
  linarith only [h, mul_P900_le_P990, P900_pos]

/-- The radius of a sum: `fma_ru m 2^-104 (add_ru ra rb)` with `m = |a.hi| + |b.hi|` rounded up. -/
lemma add_radius_le (M : ArithModel) {m ra rb : Float64Val} {Mm Ra Rb : ℝ} (hm : Up m Mm) (ha : Up ra Ra)
    (hb : Up rb Rb) (h : Mm + Ra + Rb ≤ P990) :
    Up (M.fma_ru m float64Pow2Neg104 (M.add_ru ra rb))
      ((1 + 8 * u) * (Ra + Rb) + 2 ^ (-100 : ℤ) * Mm + 8 * etaMin) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have m0 := hm.nonneg
  have a0 := ha.nonneg
  have b0 := hb.nonneg
  have p990 := P990_pos
  have big990 := mul_P990_le_big
  have c : Up float64Pow2Neg104 (2 ^ (-104 : ℤ)) := ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-104 : ℤ) by positivity, le_rfl⟩
  obtain ⟨s, -⟩ := add_ru_up M ha hb (by linarith only [h, m0, big990, p990])
  set S := (1 + 2 * u) * (Ra + Rb) + etaMin with hS
  have η1 : etaMin ≤ P990 := by linarith only [mul_eta_le_P900, mul_P900_le_P990, P900_pos, η0]
  have S1 : S ≤ 3 * P990 := by
    have : (1 + 2 * u) * (Ra + Rb) ≤ 2 * P990 :=
      mul_le_mul (by linarith only [u1]) (by linarith only [h, m0]) (add_nonneg a0 b0) (by norm_num)
    linarith only [hS, this, η1]
  have c1 : Mm * 2 ^ (-104 : ℤ) ≤ P990 := by
    have : Mm * 2 ^ (-104 : ℤ) ≤ P990 * 1 :=
      mul_le_mul (by linarith only [h, a0, b0])
        (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (by positivity) p990.le
    linarith only [this]
  obtain ⟨t, -⟩ := fma_ru_up M hm c s (by linarith only [S1, c1, big990, p990])
  refine t.mono ?_
  have q : (2 : ℝ) ^ (-104 : ℤ) * (1 + 2 * u) ≤ 2 ^ (-100 : ℤ) := by
    have e : (2 : ℝ) ^ (-100 : ℤ) = 16 * 2 ^ (-104 : ℤ) := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
    rw [e, mul_comm (16 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [u1]) (by positivity)
  have k1 : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 8 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
  have k2 : (1 + 2 * u) * etaMin + etaMin ≤ 8 * etaMin := by
    have : (1 + 2 * u) * etaMin ≤ 2 * etaMin := mul_le_mul_of_nonneg_right (by linarith only [u1]) η0.le
    linarith only [this, η0]
  have e : (1 + 2 * u) * (Mm * 2 ^ (-104 : ℤ) + S) + etaMin
      = (1 + 2 * u) * (1 + 2 * u) * (Ra + Rb) + (2 ^ (-104 : ℤ) * (1 + 2 * u)) * Mm
        + ((1 + 2 * u) * etaMin + etaMin) := by rw [hS]; ring
  rw [e]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right k1 (add_nonneg a0 b0))
    (mul_le_mul_of_nonneg_right q m0)) k2

/-- The last step of all sums: midpoint and radius together. -/
private lemma sum_total {Pa Pb Ma Mb ra rb A B mid rad : ℝ} (hA : Pa + ra ≤ A) (hB : Pb + rb ≤ B)
    (ha : Ma ≤ (1 + 2 * u) * Pa + etaMin) (hb : Mb ≤ (1 + 2 * u) * Pb + etaMin) (Pa0 : 0 ≤ Pa) (Pb0 : 0 ≤ Pb)
    (ra0 : 0 ≤ ra) (rb0 : 0 ≤ rb) (hmid : mid ≤ (1 + 20 * u) * (Pa + Pb))
    (hrad : rad ≤ (1 + 8 * u) * (ra + rb) + 2 ^ (-100 : ℤ) * (Ma + Mb) + 8 * etaMin) :
    mid + rad ≤ grow * (A + B) + tiny := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have q : (2 : ℝ) ^ (-100 : ℤ) ≤ u := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have m1 : 2 ^ (-100 : ℤ) * (Ma + Mb) ≤ 2 * u * (Pa + Pb) + 2 * etaMin := by
    have h1 : Ma + Mb ≤ 2 * (Pa + Pb) + 2 * etaMin := by
      have x : (1 + 2 * u) * Pa ≤ 2 * Pa := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pa0
      have y : (1 + 2 * u) * Pb ≤ 2 * Pb := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pb0
      linarith only [ha, hb, x, y]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have x : (2 : ℝ) ^ (-100 : ℤ) * (Pa + Pb) ≤ u * (Pa + Pb) :=
      mul_le_mul_of_nonneg_right q (add_nonneg Pa0 Pb0)
    have y : (2 : ℝ) ^ (-100 : ℤ) * etaMin ≤ 1 * etaMin :=
      mul_le_mul_of_nonneg_right (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) η0.le
    linarith only [x, y]
  have r1 : (1 + 8 * u) * (ra + rb) ≤ (1 + 22 * u) * (ra + rb) :=
    mul_le_mul_of_nonneg_right (by linarith only [u0]) (add_nonneg ra0 rb0)
  have g := u_grow (k := 22) (by norm_num)
  have s : (1 + 22 * u) * ((Pa + Pb) + (ra + rb)) ≤ grow * (A + B) :=
    mul_le_mul g (by linarith only [hA, hB]) (by positivity) grow_pos.le
  have e := eta_tiny
  linarith only [hmid, hrad, m1, r1, s, e, η0]

private lemma hi_abs_up (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Le a A) (hb : Le b B)
    (h : A + B ≤ P990) : Up (M.add_ru a.abs b.abs) ((1 + 2 * u) * (A + B) + etaMin) :=
  (add_ru_up M (up_abs ha) (up_abs hb) (h.trans P990_le_big)).1

lemma add_RR_size (M : ArithModel) {a b : RealBall} {A B : ℝ} (ha : BoundR a A) (hb : BoundR b B)
    (h : A + B ≤ P900) : BoundR (ball_add_RR M a b) (grow * (A + B) + tiny) := by
  have hA0 := ha.nonneg
  have hB0 := hb.nonneg
  obtain ⟨f1, f2, f3, r0, hs⟩ := ha
  obtain ⟨g1, g2, g3, s0, ht⟩ := hb
  unfold sizeR at hs ht
  have u0 := u_pos'
  have u1 := u_tiny
  have big4 := two_le_990 h
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg b.hi.val
  have n4 := abs_nonneg b.lo.val
  have p990 := P990_pos
  obtain ⟨h1, h2, hv⟩ := pair_sum_le M (le_self f1) (le_self f2) (le_self g1) (le_self g2)
    (by linarith only [hs, ht, r0, s0, big4, hA0, hB0])
  have mm := hi_abs_up M (le_self f1) (le_self g1) (by linarith only [hs, ht, r0, s0, big4, hA0, hB0, n2, n4])
  have mmle : (1 + 2 * u) * (|a.hi.val| + |b.hi.val|) + etaMin ≤ 2 * P900 := by
    have x : (1 + 2 * u) * (|a.hi.val| + |b.hi.val|) ≤ (3 / 2) * P900 :=
      mul_le_mul (by linarith only [u1]) (by linarith only [h, hs, ht, r0, s0, n2, n4]) (add_nonneg n1 n3)
        (by norm_num)
    have y : etaMin ≤ (1 / 2) * P900 := by linarith only [mul_eta_le_P900, eta_pos']
    linarith only [x, y]
  have rr := add_radius_le M mm (up_self f3 r0) (up_self g3 s0)
    (by linarith only [mmle, hs, ht, n1, n2, n3, n4, h, mul_P900_le_P990, P900_pos])
  have hdef : ball_add_RR M a b = ⟨(pair_sum M a.hi a.lo b.hi b.lo).1, (pair_sum M a.hi a.lo b.hi b.lo).2,
      M.fma_ru (M.add_ru a.hi.abs b.hi.abs) float64Pow2Neg104 (M.add_ru a.rad b.rad)⟩ := by
    rw [ball_add_RR_def, mag_R_def, mag_R_def]
  rw [hdef]
  refine ⟨h1, h2, rr.1, rr.2.1, ?_⟩
  unfold sizeR
  refine sum_total (Pa := |a.hi.val| + |a.lo.val|) (Pb := |b.hi.val| + |b.lo.val|)
    (Ma := (1 + 2 * u) * |a.hi.val| + etaMin) (Mb := (1 + 2 * u) * |b.hi.val|)
    (ra := a.rad.val) (rb := b.rad.val) hs ht ?_ ?_ (add_nonneg n1 n2) (add_nonneg n3 n4) r0 s0 (hv.trans ?_) ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [n2]) (by linarith only [u0])) le_rfl
  · have := mul_le_mul_of_nonneg_left (show |b.hi.val| ≤ |b.hi.val| + |b.lo.val| by linarith only [n4])
      (show 0 ≤ 1 + 2 * u by linarith only [u0])
    linarith only [this, eta_pos']
  · have e : |a.hi.val| + |a.lo.val| + |b.hi.val| + |b.lo.val|
        = |a.hi.val| + |a.lo.val| + (|b.hi.val| + |b.lo.val|) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith only [u0]) (by positivity)
  · refine rr.2.2.trans (le_of_eq ?_)
    ring

end Common.Lengths
