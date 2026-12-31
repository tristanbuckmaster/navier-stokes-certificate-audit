import Audit.Common.FunctionCheck.Rows

/-!
# The rows of the complex product and of the complex quotient (with `1/c`)

`row_cmul` and `row_cdiv` prove `RowCmul` and `RowCdiv` of `Kernel.lean`: the pass, the loss near 0 in each part, and
the values that are not finite.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

set_option exponentiation.threshold 3000

variable {M : ArithModel}

/-! ### Constants of the doubles -/

private lemma om_three : 3 * (2 : ℝ) ^ (1022 : ℤ) ≤ omegaMax := by
  have h1 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1022 : ℤ) := le2 (by norm_num)
  have h2 : (2 : ℝ) ^ (1024 : ℤ) = 4 * (2 : ℝ) ^ (1022 : ℤ) := by
    rw [show (1024 : ℤ) = 2 + 1022 by norm_num, ← mul2, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  unfold omegaMax
  zlin

private lemma om_big : (1000 : ℝ) ≤ omegaMax := by
  have := big_le; have := one_le_big; zlin

/-! ### Finiteness backward through pairs -/

private lemma padd_args_fin {a b : Pr} (h : (padd M a b).h.IsFin) : a.h.IsFin ∧ b.h.IsFin := by
  unfold padd at h
  dsimp only at h
  rw [fc_sum_h] at h
  have h1 := (add_rn_isFin_args M h).1
  rw [fc_sum_h] at h1
  exact add_rn_isFin_args M h1

private lemma small_of (w : Float64Val) : |(Pr.of w).l.val| ≤ u * |(Pr.of w).h.val| := by
  change |float64Zero.val| ≤ _
  rw [val_float64Zero, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)

/-! ### The two parts of a product of complex numbers -/

/-- Where the two pairs of `times` are finite, all is finite and each part errs little. -/
private lemma times_back {z0 z1 w0 w1 : Float64Val} (h1 : (times M z0 z1 w0 w1).1.h.IsFin)
    (h2 : (times M z0 z1 w0 w1).2.h.IsFin) :
    z0.IsFin ∧ z1.IsFin ∧ w0.IsFin ∧ w1.IsFin ∧ (times M z0 z1 w0 w1).1.Ok ∧ (times M z0 z1 w0 w1).2.Ok ∧
      |(times M z0 z1 w0 w1).1.val - (z0.val * w0.val - z1.val * w1.val)|
        ≤ 4 * u ^ 2 * (|z0.val * w0.val| + |z1.val * w1.val| + etaMin) + 2 * etaMin ∧
      |(times M z0 z1 w0 w1).2.val - (z0.val * w1.val + z1.val * w0.val)|
        ≤ 4 * u ^ 2 * (|z0.val * w1.val| + |z1.val * w0.val| + etaMin) + 2 * etaMin := by
  have u0 := u_nonneg
  have η0 := etaMin_pos
  unfold times at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  obtain ⟨p1, p2⟩ := padd_args_fin h1
  obtain ⟨p3, p4⟩ := padd_args_fin h2
  have p2' : (fc_prod M z1 w1).h.IsFin := isFin_neg_iff.1 p2
  obtain ⟨fz0, fw0, ok1, e1, -⟩ := fc_prod_of_fin p1
  obtain ⟨fz1, fw1, ok2, e2, -⟩ := fc_prod_of_fin p2'
  obtain ⟨-, -, ok3, e3, -⟩ := fc_prod_of_fin p3
  obtain ⟨-, -, ok4, e4, -⟩ := fc_prod_of_fin p4
  obtain ⟨-, -, k1, d1⟩ := padd_of_fin (M := M) ok1.small (pneg_ok ok2).small h1
  obtain ⟨-, -, k2, d2⟩ := padd_of_fin (M := M) ok3.small ok4.small h2
  rw [pneg_val, abs_neg] at d1
  have u1 : 4 * u ^ 2 ≤ 1 := by unfold u; norm_num
  have part : ∀ (S p q P Q : ℝ), |S - (p + q)| ≤ 4 * u ^ 2 * (|p| + |q|) → |p - P| ≤ etaMin / 2 →
      |q - Q| ≤ etaMin / 2 → |S - (P + Q)| ≤ 4 * u ^ 2 * (|P| + |Q| + etaMin) + 2 * etaMin := by
    intro S p q P Q hS hp hq
    have a1 : |p| ≤ |P| + etaMin / 2 := by zlin [tri_diff p P]
    have a2 : |q| ≤ |Q| + etaMin / 2 := by zlin [tri_diff q Q]
    have h3 := abs_sub_le S (p + q) (P + Q)
    have h4 : |p + q - (P + Q)| ≤ etaMin := by
      have e : p + q - (P + Q) = (p - P) + (q - Q) := by ring
      rw [e]; exact (abs_add_le _ _).trans (by zlin)
    have h5 := mul_le_mul_of_nonneg_left (show |p| + |q| ≤ |P| + |Q| + etaMin by zlin)
      (show 0 ≤ 4 * u ^ 2 by positivity)
    zlin
  refine ⟨fz0, fz1, fw0, fw1, k1, k2, ?_, ?_⟩
  · have h := part _ _ (-(fc_prod M z1 w1).val) (z0.val * w0.val) (-(z1.val * w1.val))
      (by rw [abs_neg]; exact d1) e1 (by rw [neg_sub_neg, abs_sub_comm]; exact e2)
    rwa [abs_neg, ← sub_eq_add_neg] at h
  · exact part _ _ _ _ _ d2 e3 e4

/-- For moderate parts `times` is finite. -/
private lemma times_near {z0 z1 w0 w1 : Float64Val} (fz0 : z0.IsFin) (fz1 : z1.IsFin) (fw0 : w0.IsFin) (fw1 : w1.IsFin)
    (a0 : |z0.val| ≤ 3) (a1 : |z1.val| ≤ 3) (b0 : |w0.val| ≤ 3) (b1 : |w1.val| ≤ 3) :
    (times M z0 z1 w0 w1).1.Ok ∧ (times M z0 z1 w0 w1).2.Ok ∧
      |(times M z0 z1 w0 w1).1.val - (z0.val * w0.val - z1.val * w1.val)| ≤ (2 : ℝ) ^ (-98 : ℤ) ∧
      |(times M z0 z1 w0 w1).2.val - (z0.val * w1.val + z1.val * w0.val)| ≤ (2 : ℝ) ^ (-98 : ℤ) := by
  have om := om_big
  have u0 := u_nonneg
  have η0 := etaMin_pos
  have η1 := eta_tiny
  have big100 : (100 : ℝ) ≤ big := by
    unfold big
    exact le_trans (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℤ)) (le2 (by norm_num))
  have prod : ∀ x y : Float64Val, x.IsFin → y.IsFin → |x.val| ≤ 3 → |y.val| ≤ 3 →
      (fc_prod M x y).Ok ∧ |(fc_prod M x y).h.val| ≤ 10 := by
    intro x y fx fy hx hy
    have h : |x.val * y.val| ≤ 9 := by
      rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have ok := (fc_prod_ok (M := M) fx fy (by zlin)).1
    have f := ok.fh
    rw [fc_prod_h] at f
    refine ⟨ok, ?_⟩
    rw [fc_prod_h, mul_rn_val M f]
    have h1 := abs_rn_sub_le M (x.val * y.val)
    have h2 := tri_diff (M.rn (x.val * y.val)) (x.val * y.val)
    have h3 : u * |x.val * y.val| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left h u0
      have := u_small
      zlin
    have h4 : etaMin ≤ 1 := η1.trans (by
      have := le2 (show (-1000 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this)
    zlin
  obtain ⟨p1, s1⟩ := prod z0 w0 fz0 fw0 a0 b0
  obtain ⟨p2, s2⟩ := prod z1 w1 fz1 fw1 a1 b1
  obtain ⟨p3, s3⟩ := prod z0 w1 fz0 fw1 a0 b1
  obtain ⟨p4, s4⟩ := prod z1 w0 fz1 fw0 a1 b0
  have f1 : (times M z0 z1 w0 w1).1.h.IsFin := by
    refine (padd_ok (M := M) p1 (pneg_ok p2) (by zlin) ?_).1.fh
    change |(fc_prod M z1 w1).h.neg.val| ≤ big
    rw [val_neg, abs_neg]; zlin
  have f2 : (times M z0 z1 w0 w1).2.h.IsFin := (padd_ok (M := M) p3 p4 (by zlin) (by zlin)).1.fh
  obtain ⟨-, -, -, -, k1, k2, d1, d2⟩ := times_back f1 f2
  have fin : ∀ x y : ℝ, |x| ≤ 9 → |y| ≤ 9 →
      4 * u ^ 2 * (|x| + |y| + etaMin) + 2 * etaMin ≤ (2 : ℝ) ^ (-98 : ℤ) := by
    intro x y hx hy
    have h4 : etaMin ≤ 1 := η1.trans (by
      have := le2 (show (-1000 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this)
    have h1 := mul_le_mul_of_nonneg_left (show |x| + |y| + etaMin ≤ 19 by zlin)
      (show 0 ≤ 4 * u ^ 2 by positivity)
    have h2 : 4 * u ^ 2 * 19 + 2 * (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-98 : ℤ) := by
      have h3 := le2 (show (-1000 : ℤ) ≤ -110 by norm_num)
      have h5 : 4 * u ^ 2 * 19 + 2 * (2 : ℝ) ^ (-110 : ℤ) ≤ (2 : ℝ) ^ (-98 : ℤ) := by unfold u; norm_num
      zlin
    zlin
  have m : ∀ x y : ℝ, |x| ≤ 3 → |y| ≤ 3 → |x * y| ≤ 9 := by
    intro x y hx hy
    rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact ⟨k1, k2, d1.trans (fin _ _ (m _ _ a0 b0) (m _ _ a1 b1)), d2.trans (fin _ _ (m _ _ a0 b1) (m _ _ a1 b0))⟩

/-! ### A complex number scaled by the exponent of its larger part, and its size -/

private lemma norm_le2 (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im ⟨x, y⟩

private lemma re_le2 (x y : ℝ) : |x| ≤ ‖(⟨x, y⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨x, y⟩

private lemma im_le2 (x y : ℝ) : |y| ≤ ‖(⟨x, y⟩ : ℂ)‖ := Complex.abs_im_le_norm ⟨x, y⟩

private lemma cscale (x y s : ℝ) : (⟨x * s, y * s⟩ : ℂ) = (s : ℂ) * ⟨x, y⟩ := by
  apply Complex.ext <;> simp [mul_comm]

private lemma cnorm_scale (x y : ℝ) (k : ℤ) :
    ‖(⟨x * (2 : ℝ) ^ k, y * (2 : ℝ) ^ k⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ * (2 : ℝ) ^ k := by
  rw [cscale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs2, mul_comm]

private lemma scaledC (a : ComplexF) (ha : a.IsFin) (h0 : ¬ (feq a.1 float64Zero ∧ feq a.2 float64Zero)) :
    ∃ (e : ℤ) (x y : ℝ), fc_ex (fc_max a.1.abs a.2.abs) = e ∧ -1074 ≤ e ∧ e ≤ 1023 ∧
      a.1.val = x * (2 : ℝ) ^ e ∧ a.2.val = y * (2 : ℝ) ^ e ∧
      (fc_ldexp M a.1 (-e)).IsFin ∧ (fc_ldexp M a.2 (-e)).IsFin ∧
      |(fc_ldexp M a.1 (-e)).val - x| ≤ etaMin ∧ |(fc_ldexp M a.2 (-e)).val - y| ≤ etaMin ∧
      |x| ≤ 2 ∧ |y| ≤ 2 ∧ (1 ≤ |x| ∨ 1 ≤ |y|) := by
  have ne : a.1.val ≠ 0 ∨ a.2.val ≠ 0 := by
    by_contra c
    rw [not_or, not_not, not_not] at c
    exact h0 ⟨feq_of ha.1 isFin_float64Zero (by rw [val_float64Zero]; exact c.1),
      feq_of ha.2 isFin_float64Zero (by rw [val_float64Zero]; exact c.2)⟩
  obtain ⟨e, ee, lo, hi, f1, f2, d1, d2, b1, b2, one⟩ := scaled (M := M) ha.1 ha.2 ne
  have back : ∀ v : ℝ, v = v * (2 : ℝ) ^ (-e) * (2 : ℝ) ^ e := by
    intro v; rw [mul_assoc, mul2, neg_add_cancel, zpow_zero, mul_one]
  exact ⟨e, _, _, ee, lo, hi, back _, back _, f1, f2, d1, d2, b1, b2, one⟩

private lemma norm_range {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (one : 1 ≤ |x| ∨ 1 ≤ |y|) :
    1 ≤ ‖(⟨x, y⟩ : ℂ)‖ ∧ ‖(⟨x, y⟩ : ℂ)‖ ≤ 4 := by
  refine ⟨?_, (norm_le2 x y).trans (by zlin)⟩
  rcases one with h | h
  · exact h.trans (re_le2 x y)
  · exact h.trans (im_le2 x y)

private lemma part3 {f x : ℝ} (d : |f - x| ≤ etaMin) (b : |x| ≤ 2) : |f| ≤ 3 := by
  have h1 : etaMin ≤ 1 := eta_tiny.trans (by
    have := le2 (show (-1000 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this)
  zlin [tri_diff f x]

private lemma eta_pow (k : ℤ) (h : -1000 ≤ k) : etaMin ≤ (2 : ℝ) ^ k := eta_tiny.trans (le2 h)

private lemma size_near {z0 z1 : Float64Val} {x y : ℝ} (f0 : z0.IsFin) (f1 : z1.IsFin)
    (d0 : |z0.val - x| ≤ etaMin) (d1 : |z1.val - y| ≤ etaMin) (hx : |x| ≤ 2) (hy : |y| ≤ 2)
    (one : 1 ≤ ‖(⟨x, y⟩ : ℂ)‖) :
    (size_of M z0 z1).IsFin ∧ |(size_of M z0 z1).val - ‖(⟨x, y⟩ : ℂ)‖| ≤ 6 * u * ‖(⟨x, y⟩ : ℂ)‖ := by
  have om := om_big
  have u0 := u_nonneg
  have us := u_small
  have a0 := part3 d0 hx
  have a1 := part3 d1 hy
  have sq : ∀ z : Float64Val, z.IsFin → |z.val| ≤ 3 → (M.mul_rn z z).IsFin ∧ |(M.mul_rn z z).val| ≤ 20 := by
    intro z fz hz
    have h : |z.val * z.val| ≤ 9 := by
      rw [abs_mul]; exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have f : (M.mul_rn z z).IsFin := mul_fin fz fz (by zlin)
    refine ⟨f, ?_⟩
    rw [mul_rn_val M f]
    have h1 := abs_rn_sub_le M (z.val * z.val)
    have h2 := tri_diff (M.rn (z.val * z.val)) (z.val * z.val)
    have h3 : u * |z.val * z.val| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h u0
      zlin
    have h4 : etaMin ≤ 1 := by
      have := eta_pow 0 (by norm_num); rwa [zpow_zero] at this
    zlin
  obtain ⟨fA, bA⟩ := sq z0 f0 a0
  obtain ⟨fB, bB⟩ := sq z1 f1 a1
  have fs : (M.add_rn (M.mul_rn z0 z0) (M.mul_rn z1 z1)).IsFin :=
    add_fin fA fB ((abs_add_le _ _).trans (by zlin))
  have f : (size_of M z0 z1).IsFin := by
    unfold size_of
    have s0 : 0 ≤ (M.add_rn (M.mul_rn z0 z0) (M.mul_rn z1 z1)).val := by
      rw [add_rn_val M fs]
      refine rn_nonneg M (add_nonneg ?_ ?_)
      · rw [mul_rn_val M fA]; exact rn_nonneg M (mul_self_nonneg _)
      · rw [mul_rn_val M fB]; exact rn_nonneg M (mul_self_nonneg _)
    have sb : |(M.add_rn (M.mul_rn z0 z0) (M.mul_rn z1 z1)).val| ≤ 100 := by
      rw [add_rn_val M fs]
      have h : |(M.mul_rn z0 z0).val + (M.mul_rn z1 z1).val| ≤ 40 := (abs_add_le _ _).trans (by zlin)
      have h1 := abs_rn_sub_le M ((M.mul_rn z0 z0).val + (M.mul_rn z1 z1).val)
      have h2 := tri_diff (M.rn ((M.mul_rn z0 z0).val + (M.mul_rn z1 z1).val))
        ((M.mul_rn z0 z0).val + (M.mul_rn z1 z1).val)
      have h3 := mul_le_mul_of_nonneg_left h u0
      have h4 : etaMin ≤ 1 := by
        have := eta_pow 0 (by norm_num); rwa [zpow_zero] at this
      zlin
    rw [sqrt_rn_finite M fs s0, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have : Real.sqrt (M.add_rn (M.mul_rn z0 z0) (M.mul_rn z1 z1)).val ≤ 10 := by
      rw [Real.sqrt_le_left (by norm_num)]
      exact (le_abs_self _).trans (sb.trans (by norm_num))
    zlin
  refine ⟨f, ?_⟩
  obtain ⟨-, -, -, se⟩ := size_spec f
  set N := Real.sqrt (z0.val ^ 2 + z1.val ^ 2) with hN
  set Z := ‖(⟨x, y⟩ : ℂ)‖ with hZ
  have NZ : |N - Z| ≤ 2 * etaMin := by
    have e : N = ‖(⟨z0.val, z1.val⟩ : ℂ)‖ := by rw [hN, Complex.norm_eq_sqrt_sq_add_sq]
    rw [e, hZ]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    zlin
  have η1 := eta_pow (-600) (by norm_num)
  have t : 2 * (2 : ℝ) ^ (-600 : ℤ) * (1 + 4 * u) + (2 : ℝ) ^ (-500 : ℤ) ≤ u := by
    have h1 := le2 (show (-600 : ℤ) ≤ -500 by norm_num)
    have h2 : 2 * (2 : ℝ) ^ (-500 : ℤ) * (1 + 4 * u) + (2 : ℝ) ^ (-500 : ℤ) ≤ u := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * (1 + 4 * u) by zlin)
    zlin
  have h1 := abs_sub_le (size_of M z0 z1).val N Z
  have h2 : N ≤ Z + 2 * etaMin := by have := (abs_le.1 NZ).2; zlin
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * u by zlin)
  have h4 := mul_le_mul_of_nonneg_left one (show 0 ≤ u from u0)
  have h5 := mul_le_mul_of_nonneg_right η1 (show 0 ≤ 2 * (1 + 4 * u) by zlin)
  zlin

/-! ### The loss near 0 -/

/-- One part of `fc_within`: the pair `p` is the loss and the part beyond it, up to `u²`. -/
private lemma beyond_part {p : Pr} (ok : p.Ok) {L : Float64Val} (Lf : L.IsFin) (L0 : 0 < L.val)
    (Lb : L.val ≤ 9 / 8 * (2 : ℝ) ^ (1023 : ℤ)) (bf : (beyond M p L).IsFin) :
    0 ≤ (beyond M p L).val ∧ |p.val| ≤ L.val * (1 + 9 * u ^ 2) + (beyond M p L).val * (1 + 2 * u) := by
  classical
  have u0 := u_nonneg
  have us := u_small
  set q : Pr := if p.h.lt float64Zero then pneg p else p with hq
  have qfact : q.Ok ∧ 0 ≤ q.h.val ∧ |q.val| = |p.val| := by
    rw [hq]
    split_ifs with c
    · rw [lt_fin ok.fh isFin_float64Zero, val_float64Zero] at c
      refine ⟨pneg_ok ok, ?_, by rw [pneg_val, abs_neg]⟩
      change 0 ≤ p.h.neg.val
      rw [val_neg]; zlin
    · rw [lt_fin ok.fh isFin_float64Zero, val_float64Zero] at c
      exact ⟨ok, not_lt.1 c, rfl⟩
  obtain ⟨qok, q0, qa⟩ := qfact
  have om := om_three
  have om1 := om_big
  have W : (2 : ℝ) ^ (1023 : ℤ) = 2 * (2 : ℝ) ^ (1022 : ℤ) := by
    rw [show (1023 : ℤ) = 1 + 1022 by norm_num, ← mul2, zpow_one]
  have Lom : L.val < omegaMax := by
    have := pos2 1022
    rw [W] at Lb; zlin
  have qom : q.h.val ≤ omegaMax := by
    have := abs_val_le_omegaMax qok.fh
    exact (le_abs_self _).trans this
  have nL : (L.neg).IsFin := isFin_neg_iff.2 Lf
  have nLv : L.neg.val = -L.val := val_neg _
  have sum_le : |q.h.val + L.neg.val| ≤ omegaMax := by
    rw [nLv, abs_le]; constructor <;> zlin
  obtain ⟨sok, sval⟩ := fc_sum_ok (M := M) qok.fh nL sum_le (by rw [nLv, abs_neg, abs_of_pos L0]; exact Lom)
  set s := fc_sum M q.h L.neg with hs
  have uom : u * omegaMax ≤ omegaMax / 10 ^ 15 := u_umul omegaMax_nonneg
  have qhl : |q.l.val| ≤ omegaMax / 10 ^ 15 := by
    refine qok.small.trans (le_trans (mul_le_mul_of_nonneg_left ?_ u0) uom)
    rw [abs_of_nonneg q0]; exact qom
  have om0 := omegaMax_nonneg
  have fa : (M.add_rn q.l float64Zero).IsFin :=
    add_fin qok.fl isFin_float64Zero (by rw [val_float64Zero, add_zero]; zlin)
  have av : |(M.add_rn q.l float64Zero).val| ≤ omegaMax / 10 ^ 14 := by
    have h1 := add_rn_rel_err M fa
    rw [val_float64Zero, add_zero] at h1
    have h2 := tri_diff (M.add_rn q.l float64Zero).val q.l.val
    have h3 := mul_le_mul_of_nonneg_left qhl u0
    have h4 := u_umul (show 0 ≤ omegaMax / 10 ^ 15 by positivity)
    zlin
  have sh : |s.h.val| ≤ 2 * omegaMax := by
    have h1 := h_le (p := s) sok.small
    have h2 : |s.val| ≤ omegaMax := by rw [sval]; exact sum_le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 2 * u by zlin)
    have h4 := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 2 by zlin) om0
    zlin
  have sl : |s.l.val| ≤ omegaMax / 10 ^ 14 := by
    refine sok.small.trans (le_trans (mul_le_mul_of_nonneg_left sh u0) ?_)
    have e : u * (2 * omegaMax) = 2 * (u * omegaMax) := by ring
    zlin
  have ft : (M.add_rn s.l (M.add_rn q.l float64Zero)).IsFin :=
    add_fin sok.fl fa ((abs_add_le _ _).trans (by zlin))
  have tv : |(M.add_rn s.l (M.add_rn q.l float64Zero)).val| ≤ omegaMax / 10 ^ 12 := by
    have h1 := add_rn_rel_err M ft
    have h2 := tri_diff (M.add_rn s.l (M.add_rn q.l float64Zero)).val (s.l.val + (M.add_rn q.l float64Zero).val)
    have h3 : |s.l.val + (M.add_rn q.l float64Zero).val| ≤ omegaMax / 10 ^ 13 :=
      (abs_add_le _ _).trans (by zlin)
    have h4 := mul_le_mul_of_nonneg_left h3 u0
    have h5 := u_umul (show 0 ≤ omegaMax / 10 ^ 13 by positivity)
    zlin
  set t := M.add_rn s.l (M.add_rn q.l float64Zero) with ht
  have dh : (padd M q (Pr.of L.neg)).h = M.add_rn s.h t := by
    unfold padd
    dsimp only
    rw [fc_sum_h]
    rfl
  have shlow : -L.val ≤ s.h.val := by
    have f := sok.fh
    rw [hs, fc_sum_h] at f ⊢
    rw [add_rn_val M f, nLv]
    by_cases c : q.h.val + -L.val ≤ 0
    · have h1 : |q.h.val + -L.val| ≤ L.val := by
        rw [abs_of_nonpos c]; zlin
      exact (abs_le.1 (abs_rn_le_of_abs_le M (isFloat64Unbounded_val Lf) h1)).1
    · have := rn_nonneg M (le_of_lt (not_le.1 c))
      zlin
  have dfin : (M.add_rn s.h t).IsFin ∨ M.add_rn s.h t = .posInf := by
    rw [add_rn_finite M sok.fh ft]
    unfold roundRNVal
    split_ifs with h1 h2
    · exact Or.inl trivial
    · exact Or.inr rfl
    · exfalso
      refine h1 (abs_rn_le_omegaMax M ?_)
      have h3 := (abs_le.1 tv).1
      have Ls : L.val ≤ 3 / 4 * omegaMax := by
        have := pos2 1022
        rw [W] at Lb; zlin
      rw [abs_of_nonpos (not_lt.1 h2)]; zlin
  have bdef : beyond M p L = if float64Zero.lt (M.add_rn s.h t) then M.add_rn s.h t else float64Zero := by
    unfold beyond
    dsimp only
    rw [← hq, dh]
  have df : (padd M q (Pr.of L.neg)).h.IsFin := by
    rw [dh]
    rcases dfin with h | h
    · exact h
    · have c : float64Zero.lt (M.add_rn s.h t) := by rw [h]; exact trivial
      rw [bdef, if_pos c, h] at bf
      exact absurd bf isFin_posInf
  obtain ⟨-, -, dok, derr⟩ := padd_of_fin (M := M) qok.small (small_of L.neg) df
  rw [Pr.val_of, nLv, abs_neg, abs_of_pos L0, ← sub_eq_add_neg] at derr
  set D := padd M q (Pr.of L.neg) with hD
  have B : 0 ≤ (beyond M p L).val ∧ D.val ≤ (beyond M p L).val * (1 + u) := by
    have dhf : (M.add_rn s.h t).IsFin := by rw [← dh]; exact df
    rw [bdef, ← dh]
    split_ifs with c
    · rw [lt_fin isFin_float64Zero df, val_float64Zero] at c
      refine ⟨c.le, (le_abs_self _).trans ((val_le dok.small).trans ?_)⟩
      rw [abs_of_pos c, mul_comm]
    · rw [lt_fin isFin_float64Zero df, val_float64Zero] at c
      have c' := not_lt.1 c
      refine ⟨le_of_eq val_float64Zero.symm, ?_⟩
      rw [val_float64Zero, zero_mul]
      have h1 := (abs_le.1 (h_sub_val dok.small)).1
      rw [abs_of_nonpos c'] at h1
      have h2 := mul_le_mul_of_nonpos_right (show u ≤ 1 by zlin) c'
      zlin
  obtain ⟨b0, bD⟩ := B
  refine ⟨b0, ?_⟩
  set b := (beyond M p L).val
  rw [← qa]
  have h1 := (abs_le.1 derr).1
  have h2 : |q.val| * (1 - 4 * u ^ 2) ≤ L.val * (1 + 4 * u ^ 2) + b * (1 + u) := by
    have h3 : |q.val| - L.val ≤ b * (1 + u) + 4 * u ^ 2 * (|q.val| + L.val) := by
      have h4 : q.val - L.val ≤ b * (1 + u) + 4 * u ^ 2 * (|q.val| + L.val) := by zlin
      have h5 : 0 ≤ q.val := by
        have h6 := (abs_le.1 (h_sub_val qok.small)).2
        rw [abs_of_nonneg q0] at h6
        have h7 := mul_le_mul_of_nonneg_right (show u ≤ 1 by zlin) q0
        zlin
      rw [abs_of_nonneg h5] at h4 ⊢; exact h4
    zlin
  have pos : (0 : ℝ) < 1 - 4 * u ^ 2 := by unfold u; norm_num
  refine le_of_mul_le_mul_right (h2.trans ?_) pos
  have c1 : 1 + 4 * u ^ 2 ≤ (1 + 9 * u ^ 2) * (1 - 4 * u ^ 2) := by unfold u; norm_num
  have c2 : 1 + u ≤ (1 + 2 * u) * (1 - 4 * u ^ 2) := by unfold u; norm_num
  have h8 := mul_le_mul_of_nonneg_left c1 L0.le
  have h9 := mul_le_mul_of_nonneg_left c2 b0
  zlin

/-- `fc_within`, for a finite loss and a finite room. -/
private lemma within_bound {a b : Pr} {w0 w1 L room : Float64Val} (aok : a.Ok) (bok : b.Ok) (Lf : L.IsFin)
    (Lb : L.val ≤ 9 / 8 * (2 : ℝ) ^ (1023 : ℤ)) (rf : room.IsFin) (w : fc_within M a b w0 w1 L room) :
    0 < L.val ∧ w0.IsFin ∧ w1.IsFin ∧ ∃ B0 B1 : ℝ, 0 ≤ B0 ∧ 0 ≤ B1 ∧
      |a.val - w0.val| ≤ L.val * (1 + 9 * u ^ 2) + B0 * (1 + 2 * u) + 4 * u ^ 2 * (|a.val| + |w0.val|) ∧
      |b.val - w1.val| ≤ L.val * (1 + 9 * u ^ 2) + B1 * (1 + 2 * u) + 4 * u ^ 2 * (|b.val| + |w1.val|) ∧
      ‖(⟨B0, B1⟩ : ℂ)‖ ≤ (room.val + (2 : ℝ) ^ (-500 : ℤ)) * (1 + 5 * u) := by
  unfold fc_within at w
  dsimp only at w
  obtain ⟨⟨c0, pf, qf⟩, c⟩ := w
  have L0 : 0 < L.val := by
    rw [lt_fin isFin_float64Zero Lf, val_float64Zero] at c0; exact c0
  rcases c with c | c
  · exact absurd Lf c
  obtain ⟨-, fw0, pok, pe⟩ := padd_of_fin (M := M) aok.small (small_of w0.neg) pf
  obtain ⟨-, fw1, qok, qe⟩ := padd_of_fin (M := M) bok.small (small_of w1.neg) qf
  have f0 : w0.IsFin := isFin_neg_iff.1 fw0.1
  have f1 : w1.IsFin := isFin_neg_iff.1 fw1.1
  rw [Pr.val_of, val_neg, abs_neg, ← sub_eq_add_neg] at pe qe
  set P := padd M a (Pr.of w0.neg) with hP
  set Q := padd M b (Pr.of w1.neg) with hQ
  have sf : (size_of M (beyond M P L) (beyond M Q L)).IsFin := by
    have n : NonNegOrInf (size_of M (beyond M P L) (beyond M Q L)) := nni_sqrt _
    revert c n
    generalize size_of M (beyond M P L) (beyond M Q L) = s
    intro c n
    cases s with
    | finite x hx => trivial
    | posInf => exact absurd c (not_posInf_le rf)
    | negInf => exact absurd rfl n.1
    | nan =>
      obtain ⟨r, hr, rfl⟩ := exists_finite_of_isFin rf
      exact c.elim
  obtain ⟨g0, g1, s0, se⟩ := size_spec sf
  have sr : (size_of M (beyond M P L) (beyond M Q L)).val ≤ room.val := (le_fin sf rf).1 c
  obtain ⟨n0, e0⟩ := beyond_part (M := M) pok Lf L0 Lb g0
  obtain ⟨n1, e1⟩ := beyond_part (M := M) qok Lf L0 Lb g1
  refine ⟨L0, f0, f1, _, _, n0, n1, ?_, ?_, ?_⟩
  · have := abs_sub_le (a.val - w0.val) P.val 0
    rw [sub_zero, sub_zero, abs_sub_comm (a.val - w0.val) P.val] at this
    zlin
  · have := abs_sub_le (b.val - w1.val) Q.val 0
    rw [sub_zero, sub_zero, abs_sub_comm (b.val - w1.val) Q.val] at this
    zlin
  · have e : Real.sqrt ((beyond M P L).val ^ 2 + (beyond M Q L).val ^ 2)
        = ‖(⟨(beyond M P L).val, (beyond M Q L).val⟩ : ℂ)‖ := by rw [Complex.norm_eq_sqrt_sq_add_sq]
    rw [e] at se
    set N := ‖(⟨(beyond M P L).val, (beyond M Q L).val⟩ : ℂ)‖
    have N0 : 0 ≤ N := norm_nonneg _
    have u0 := u_nonneg
    have us := u_small
    have h1 : N * (1 - 4 * u) ≤ room.val + (2 : ℝ) ^ (-500 : ℤ) := by
      have := (abs_le.1 se).1; zlin
    have pos : (0 : ℝ) < 1 - 4 * u := by zlin
    refine le_of_mul_le_mul_right (h1.trans ?_) pos
    have c1 : 1 ≤ (1 + 5 * u) * (1 - 4 * u) := by unfold u; norm_num
    have r0 : 0 ≤ room.val + (2 : ℝ) ^ (-500 : ℤ) := add_nonneg (s0.trans sr) (pos2 _).le
    have := mul_le_mul_of_nonneg_left c1 r0
    zlin

/-- The difference of two numbers of which one is moderate, without the pairs' own rounding. -/
private lemma excess {g w D L B : ℝ} (hD : D = |g - w|) (m : |g| ≤ 20 ∨ |w| ≤ 20) (L0 : 0 ≤ L) (B0 : 0 ≤ B)
    (h : D ≤ L * (1 + 9 * u ^ 2) + B * (1 + 2 * u) + 4 * u ^ 2 * (|g| + |w|)) :
    D ≤ L * (1 + 18 * u ^ 2) + B * (1 + 3 * u) + 200 * u ^ 2 := by
  have u0 := u_nonneg
  have D0 : 0 ≤ D := by rw [hD]; exact abs_nonneg _
  have s : |g| + |w| ≤ D + 40 := by
    rcases m with m | m
    · have h1 := tri_diff w g
      rw [abs_sub_comm, ← hD] at h1
      zlin
    · have h1 := tri_diff g w
      rw [← hD] at h1
      zlin
  have h1 := mul_le_mul_of_nonneg_left s (show 0 ≤ 4 * u ^ 2 by positivity)
  have h2 : D * (1 - 4 * u ^ 2) ≤ L * (1 + 9 * u ^ 2) + B * (1 + 2 * u) + 160 * u ^ 2 := by zlin
  have pos : (0 : ℝ) < 1 - 4 * u ^ 2 := by unfold u; norm_num
  refine le_of_mul_le_mul_right (h2.trans ?_) pos
  have c1 : 1 + 9 * u ^ 2 ≤ (1 + 18 * u ^ 2) * (1 - 4 * u ^ 2) := by unfold u; norm_num
  have c2 : 1 + 2 * u ≤ (1 + 3 * u) * (1 - 4 * u ^ 2) := by unfold u; norm_num
  have c3 : 160 * u ^ 2 ≤ 200 * u ^ 2 * (1 - 4 * u ^ 2) := by unfold u; norm_num
  have h3 := mul_le_mul_of_nonneg_left c1 L0
  have h4 := mul_le_mul_of_nonneg_left c2 B0
  zlin

/-- Cutting a part of size at most `m` out of each part of `x`. -/
private lemma clamp {x m B : ℝ} (m0 : 0 ≤ m) (B0 : 0 ≤ B) (h : |x| ≤ m + B) : ∃ d : ℝ, |d| ≤ m ∧ |x - d| ≤ B := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total x (-m) with c | c
  · exact ⟨-m, by rw [abs_neg, abs_of_nonneg m0], by rw [abs_le]; constructor <;> zlin⟩
  rcases le_total m x with c' | c'
  · exact ⟨m, by rw [abs_of_nonneg m0], by rw [abs_le]; constructor <;> zlin⟩
  · exact ⟨x, abs_le.2 ⟨c, c'⟩, by rw [sub_self, abs_zero]; exact B0⟩

private lemma cut {x y m B0 B1 c t : ℝ} (m0 : 0 ≤ m) (n0 : 0 ≤ B0) (n1 : 0 ≤ B1) (c0 : 0 ≤ c) (t0 : 0 ≤ t)
    (hx : |x| ≤ m + (B0 * c + t)) (hy : |y| ≤ m + (B1 * c + t)) :
    ∃ d : ℂ, |d.re| ≤ m ∧ |d.im| ≤ m ∧ ‖(⟨x, y⟩ : ℂ) - d‖ ≤ ‖(⟨B0, B1⟩ : ℂ)‖ * c + 2 * t := by
  obtain ⟨d0, a0, b0⟩ := clamp m0 (add_nonneg (mul_nonneg n0 c0) t0) hx
  obtain ⟨d1, a1, b1⟩ := clamp m0 (add_nonneg (mul_nonneg n1 c0) t0) hy
  refine ⟨⟨d0, d1⟩, a0, a1, ?_⟩
  have e : (⟨x, y⟩ : ℂ) - ⟨d0, d1⟩ = ⟨x - d0, y - d1⟩ := by
    apply Complex.ext <;> simp
  rw [e]
  have h1 : ‖(⟨x - d0, y - d1⟩ : ℂ)‖ ≤ ‖(⟨B0 * c + t, B1 * c + t⟩ : ℂ)‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact sq_le_sq' (abs_le.1 b0).1 (abs_le.1 b0).2
    · exact sq_le_sq' (abs_le.1 b1).1 (abs_le.1 b1).2
  have h2 : (⟨B0 * c + t, B1 * c + t⟩ : ℂ) = (c : ℂ) * ⟨B0, B1⟩ + ⟨t, t⟩ := by
    apply Complex.ext <;> simp [mul_comm]
  rw [h2] at h1
  refine h1.trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0, mul_comm]
  have := norm_le2 t t
  rw [abs_of_nonneg t0] at this
  zlin

/-- The rest beyond the loss against the limit. -/
private lemma rest_num {r N room lim s Z t : ℝ} (hr : r ≤ N * (1 + 4 * u) + 2 * t)
    (hN : N ≤ (room + (2 : ℝ) ^ (-500 : ℤ)) * (1 + 5 * u)) (hroom : room ≤ lim * s * (1 + u) + etaMin)
    (l0 : 0 ≤ lim) (hs : s ≤ Z * (1 + 14 * u)) (Z1 : 1 ≤ Z) (ht : t ≤ (2 : ℝ) ^ (-87 : ℤ)) :
    r ≤ (lim * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * Z := by
  have u0 := u_nonneg
  have η1 := eta_pow (-600) (by norm_num)
  set a := (2 : ℝ) ^ (-500 : ℤ) with ha
  set b := (2 : ℝ) ^ (-600 : ℤ) with hb
  set c := (2 : ℝ) ^ (-87 : ℤ) with hc
  have h1 : room ≤ lim * Z * ((1 + 14 * u) * (1 + u)) + b := by
    have h2 := mul_le_mul_of_nonneg_left hs l0
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + u by zlin)
    zlin
  have c45 : (0 : ℝ) ≤ (1 + 4 * u) * (1 + 5 * u) := by positivity
  have h4 : N * (1 + 4 * u) ≤ (lim * Z * ((1 + 14 * u) * (1 + u)) + b + a) * ((1 + 5 * u) * (1 + 4 * u)) := by
    have h5 := mul_le_mul_of_nonneg_right (show room + a ≤ lim * Z * ((1 + 14 * u) * (1 + u)) + b + a by zlin)
      (show 0 ≤ 1 + 5 * u by zlin)
    have h6 := mul_le_mul_of_nonneg_right (hN.trans h5) (show 0 ≤ 1 + 4 * u by zlin)
    zlin
  have k1 : (1 + 14 * u) * (1 + u) * ((1 + 5 * u) * (1 + 4 * u)) ≤ 1 + (2 : ℝ) ^ (-30 : ℤ) := by unfold u; norm_num
  have k2 : (b + a) * ((1 + 5 * u) * (1 + 4 * u)) + 2 * c ≤ (2 : ℝ) ^ (-64 : ℤ) := by
    rw [ha, hb, hc]; unfold u; norm_num
  have h7 := mul_le_mul_of_nonneg_left k1 (mul_nonneg l0 (le_trans zero_le_one Z1))
  have h8 := mul_le_mul_of_nonneg_left Z1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (-64 : ℤ) from (pos2 _).le)
  zlin

/-- `lim * s` in doubles. -/
private lemma room_ok {lim s : Float64Val} (hl : Lim lim) (sf : s.IsFin) (s0 : 0 ≤ s.val) (s1 : s.val ≤ 100) :
    (M.mul_rn lim s).IsFin ∧ (M.mul_rn lim s).val ≤ lim.val * s.val * (1 + u) + etaMin := by
  have om := om_big
  have u0 := u_nonneg
  have l1 : lim.val ≤ 1 := hl.near.trans (by
    have := le2 (show (-45 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this)
  have p0 : 0 ≤ lim.val * s.val := mul_nonneg hl.nonneg s0
  have p1 : lim.val * s.val ≤ 100 := (mul_le_mul l1 s1 s0 (by norm_num)).trans (by norm_num)
  have f : (M.mul_rn lim s).IsFin := mul_fin hl.fin sf (by rw [abs_of_nonneg p0]; zlin)
  refine ⟨f, ?_⟩
  rw [mul_rn_val M f]
  have h := (abs_le.1 (abs_rn_sub_le M (lim.val * s.val))).2
  rw [abs_of_nonneg p0] at h
  have := etaMin_pos
  zlin

/-- The loss of the script, scaled: finite up to the exponent 1023. -/
private lemma loss_scaled {loss : Float64Val} (fl : loss.IsFin) (l0 : 0 ≤ loss.val) (l1 : loss.val ≤ 1) {n : ℤ}
    (lo : -3200 ≤ n) (hi : n ≤ 1023) :
    (fc_ldexp M loss n).IsFin ∧ |(fc_ldexp M loss n).val - loss.val * (2 : ℝ) ^ n| ≤ etaMin := by
  have f : (fc_ldexp M loss n).IsFin := by
    by_cases c : n ≤ 1000
    · refine ldexp_ok lo (by omega) fl ?_
      rw [abs_mul, abs2, abs_of_nonneg l0]
      exact (mul_le_of_le_one_left (pos2 n).le l1).trans (le2 c)
    · unfold fc_ldexp
      dsimp only
      rw [if_neg (show ¬ 1023 < n by omega), if_neg (show ¬ n < -1022 by omega)]
      obtain ⟨pf, pv⟩ := fc_pow2_exact (M := M) (n := n) (by omega) hi
      refine mul_fin fl pf ?_
      rw [pv, abs_mul, abs2, abs_of_nonneg l0]
      exact (mul_le_of_le_one_left (pos2 n).le l1).trans (two_zpow_le_omegaMax hi)
  exact ⟨f, (ldexp_fin lo (by omega) f).2.2⟩

/-- A loss that passes the test `0 < loss` after scaling is not 0. -/
private lemma loss_zero {loss : Float64Val} (fl : loss.IsFin) (l0 : loss.val = 0) {n : ℤ} (lo : -3200 ≤ n)
    (hi : n ≤ 1023) : (fc_ldexp M loss n).IsFin ∧ (fc_ldexp M loss n).val = 0 := by
  have z : loss.val * (2 : ℝ) ^ n = 0 := by rw [l0, zero_mul]
  have f : (fc_ldexp M loss n).IsFin := ldexp_ok lo (by omega) fl (by rw [z, abs_zero]; exact (pos2 _).le)
  have un : IsFloat64Unbounded (loss.val * (2 : ℝ) ^ n) := by
    have := isFloat64Unbounded_val fl
    rw [l0] at this
    rwa [z]
  exact ⟨f, ((ldexp_fin lo (by omega) f).2.1 un).trans z⟩

private lemma eta_scale {n : ℤ} {s : ℝ} (hs : s * (2 : ℝ) ^ n = etaMin) (l : ℝ) : s * (l * (2 : ℝ) ^ n) = l * etaMin := by
  rw [← hs]; ring

/-- `WithLoss` from a cut of the scaled error. -/
private lemma withLoss_of {loss lim S m T : ℝ} {y t x d : ℂ} (S0 : 0 < S) (e : y - t = (S : ℂ) * x)
    (a : |d.re| ≤ m) (b : |d.im| ≤ m) (hm : S * m ≤ loss * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)))
    (h : ‖x - d‖ ≤ (lim * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * T) :
    WithLoss loss lim y t (T * S) := by
  refine ⟨(S : ℂ) * d, ?_, ?_, ?_⟩
  · rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos S0]
    exact (mul_le_mul_of_nonneg_left a S0.le).trans hm
  · rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos S0]
    exact (mul_le_mul_of_nonneg_left b S0.le).trans hm
  · rw [e, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S0]
    have := mul_le_mul_of_nonneg_left h S0.le
    zlin

/-- `WithLoss` where the true value is far below the loss. -/
private lemma withLoss_tiny {loss lim T : ℝ} {y t : ℂ} (l1 : loss = 1 ∨ loss = 1 / 2) (hl : 0 ≤ lim) (T0 : 0 ≤ T)
    (yr : |y.re - t.re| ≤ loss * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)))
    (yi : |y.im - t.im| ≤ loss * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ))) : WithLoss loss lim y t T := by
  refine ⟨y - t, by rwa [Complex.sub_re], by rwa [Complex.sub_im], ?_⟩
  rw [sub_self, norm_zero]
  have := pos2 (-30)
  have := pos2 (-64)
  exact mul_nonneg (add_nonneg (mul_nonneg hl (by zlin)) (by zlin)) T0

private lemma small_loss {loss : Float64Val} (h : SmallLoss loss) : loss.IsFin ∧ 0 ≤ loss.val ∧ loss.val ≤ 1 := by
  obtain ⟨f, h | h | h⟩ := h <;> refine ⟨f, ?_, ?_⟩ <;> rw [h] <;> norm_num

/-! ### The complex product -/

theorem row_cmul : RowCmul M := by
  intro acx bcx a b Y lim limReal loss hl hlr hloss r used
  have hu : Lim used := by
    change Lim (if acx = false ∨ bcx = false then limReal else lim)
    split_ifs <;> assumption
  have er : r = o_cmul M acx bcx a b Y lim limReal loss := rfl
  unfold o_cmul at er
  dsimp only at er
  rw [show (if acx = false ∨ bcx = false then limReal else lim) = used from rfl] at er
  clear_value used r
  by_cases c1 : ¬ a.IsFin ∨ ¬ b.IsFin
  · rw [if_pos c1] at er
    subst er
    refine ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss, fun _ fa fb => ?_⟩
    rcases c1 with c | c
    · exact absurd fa c
    · exact absurd fb c
  rw [if_neg c1] at er
  rw [not_or, not_not, not_not] at c1
  obtain ⟨fa, fb⟩ := c1
  by_cases c2 : (feq a.1 float64Zero ∧ feq a.2 float64Zero) ∨ (feq b.1 float64Zero ∧ feq b.2 float64Zero)
  · rw [if_pos c2] at er
    subst er
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_loss, fun h => absurd h exactly_not_nf⟩
    obtain ⟨⟨y1, y2⟩, ev⟩ := exactly_pass h
    have g1 := feq_fin isFin_float64Zero y1
    have g2 := feq_fin isFin_float64Zero y2
    rw [val_float64Zero] at g1 g2
    have zero : ∀ c : ComplexF, feq c.1 float64Zero ∧ feq c.2 float64Zero → c.val = 0 := by
      intro c hc
      have h1 := (feq_fin isFin_float64Zero hc.1).2
      have h2 := (feq_fin isFin_float64Zero hc.2).2
      rw [val_float64Zero] at h1 h2
      exact Complex.ext h1 h2
    have Y0 : Y.val = 0 := Complex.ext g1.2 g2.2
    have ab : a.val * b.val = 0 := by
      rcases c2 with c | c
      · rw [zero a c, zero_mul]
      · rw [zero b c, mul_zero]
    refine ⟨fa, fb, ⟨g1.1, g2.1⟩, ?_⟩
    rw [ev]
    exact claim_zero hu (by rw [Y0, ab, sub_zero, norm_zero]) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [if_neg c2] at er
  rw [not_or] at c2
  obtain ⟨e, x0, x1, ee, elo, ehi, ax, ay, fz0, fz1, dz0, dz1, bx0, bx1, one⟩ := scaledC (M := M) a fa c2.1
  obtain ⟨f, s0, s1, fe, flo, fhi, bx, by_, fw0, fw1, dw0, dw1, by0, by1, onew⟩ := scaledC (M := M) b fb c2.2
  rw [ee, fe] at er
  set z0 := fc_ldexp M a.1 (-e) with hz0
  set z1 := fc_ldexp M a.2 (-e) with hz1
  set w0 := fc_ldexp M b.1 (-f) with hw0
  set w1 := fc_ldexp M b.2 (-f) with hw1
  have az0 := part3 dz0 bx0
  have az1 := part3 dz1 bx1
  have aw0 := part3 dw0 by0
  have aw1 := part3 dw1 by1
  obtain ⟨ok1, ok2, t1, t2⟩ := times_near (M := M) fz0 fz1 fw0 fw1 az0 az1 aw0 aw1
  set pq := times M z0 z1 w0 w1 with hpq
  set k := e + f with hk
  set Z1 := ‖(⟨x0, x1⟩ : ℂ)‖ with hZ1
  set Z2 := ‖(⟨s0, s1⟩ : ℂ)‖ with hZ2
  set P : ℂ := ⟨x0, x1⟩ * ⟨s0, s1⟩ with hP
  have nZ1 := (norm_range bx0 bx1 one).1
  have nZ2 := (norm_range by0 by1 onew).1
  have nZ1' := (norm_range bx0 bx1 one).2
  have nZ2' := (norm_range by0 by1 onew).2
  rw [← hZ1] at nZ1 nZ1'
  rw [← hZ2] at nZ2 nZ2'
  have PZ : ‖P‖ = Z1 * Z2 := by rw [hP, norm_mul]
  have P1 : 1 ≤ ‖P‖ := by rw [PZ]; exact one_le_mul_of_one_le_of_one_le nZ1 nZ2
  have P16 : ‖P‖ ≤ 16 := by
    rw [PZ]; exact (mul_le_mul nZ1' nZ2' (by zlin) (by norm_num)).trans (by norm_num)
  have aval : a.val = ((2 : ℝ) ^ e : ℂ) * ⟨x0, x1⟩ := by
    have h : a.val = ⟨x0 * (2 : ℝ) ^ e, x1 * (2 : ℝ) ^ e⟩ := Complex.ext ax ay
    rw [h, cscale]; push_cast; rfl
  have bval : b.val = ((2 : ℝ) ^ f : ℂ) * ⟨s0, s1⟩ := by
    have h : b.val = ⟨s0 * (2 : ℝ) ^ f, s1 * (2 : ℝ) ^ f⟩ := Complex.ext bx by_
    rw [h, cscale]; push_cast; rfl
  set S := (2 : ℝ) ^ k with hS
  have S0 : 0 < S := pos2 k
  have abval : a.val * b.val = (S : ℂ) * P := by
    rw [aval, bval, hP, hS, hk, ← mul2]; push_cast; ring
  have nab : ‖a.val‖ * ‖b.val‖ = ‖P‖ * S := by
    rw [← norm_mul, abval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S0, mul_comm]
  have prodnear : ∀ {f g x y : ℝ}, |f - x| ≤ etaMin → |g - y| ≤ etaMin → |f| ≤ 3 → |y| ≤ 2 →
      |f * g - x * y| ≤ 5 * etaMin := by
    intro f g x y d1 d2 a1 a2
    have e : f * g - x * y = f * (g - y) + y * (f - x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul a1 d2 (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul a2 d1 (abs_nonneg _) (by norm_num)
    zlin
  have η1 := eta_pow (-600) (by norm_num)
  have c97 : (2 : ℝ) ^ (-98 : ℤ) + 10 * (2 : ℝ) ^ (-600 : ℤ) ≤ (2 : ℝ) ^ (-97 : ℤ) := by norm_num
  have Pre : P.re = x0 * s0 - x1 * s1 := by rw [hP]; simp [Complex.mul_re]
  have Pim : P.im = x0 * s1 + x1 * s0 := by rw [hP]; simp [Complex.mul_im]
  have q1 : |pq.1.val - P.re| ≤ (2 : ℝ) ^ (-97 : ℤ) := by
    have h1 := abs_sub_le pq.1.val (z0.val * w0.val - z1.val * w1.val) P.re
    have h2 : |z0.val * w0.val - z1.val * w1.val - P.re| ≤ 10 * etaMin := by
      have e : z0.val * w0.val - z1.val * w1.val - P.re
          = (z0.val * w0.val - x0 * s0) - (z1.val * w1.val - x1 * s1) := by rw [Pre]; ring
      rw [e]
      exact (tri_sub _ _).trans (by zlin [prodnear dz0 dw0 az0 by0, prodnear dz1 dw1 az1 by1])
    zlin
  have q2 : |pq.2.val - P.im| ≤ (2 : ℝ) ^ (-97 : ℤ) := by
    have h1 := abs_sub_le pq.2.val (z0.val * w1.val + z1.val * w0.val) P.im
    have h2 : |z0.val * w1.val + z1.val * w0.val - P.im| ≤ 10 * etaMin := by
      have e : z0.val * w1.val + z1.val * w0.val - P.im
          = (z0.val * w1.val - x0 * s1) + (z1.val * w0.val - x1 * s0) := by rw [Pim]; ring
      rw [e]
      exact (abs_add_le _ _).trans (by zlin [prodnear dz0 dw1 az0 by1, prodnear dz1 dw0 az1 by0])
    zlin
  have c97' : (2 : ℝ) ^ (-97 : ℤ) ≤ 1 := by
    have := le2 (show (-97 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this
  have pq1b : |pq.1.val| ≤ 20 := by
    have h1 : |P.re| ≤ 16 := (Complex.abs_re_le_norm P).trans P16
    zlin [tri_diff pq.1.val P.re]
  have pq2b : |pq.2.val| ≤ 20 := by
    have h1 : |P.im| ≤ 16 := (Complex.abs_im_le_norm P).trans P16
    zlin [tri_diff pq.2.val P.im]
  by_cases c3 : ¬ Y.IsFin
  · rw [if_pos c3] at er
    subst er
    refine ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss, fun h _ _ => ?_⟩
    have huge : ∀ (q : Pr) (t : ℝ), q.Ok → |q.val - t| ≤ (2 : ℝ) ^ (-97 : ℤ) → |q.val| ≤ 20 →
        above M q.h.abs k → Huge (|t * S| + (2 : ℝ) ^ (-64 : ℤ) * (‖P‖ * S)) := by
      intro q t qok qt qb ab
      have hh := h_le (p := q) qok.small
      have u0 := u_nonneg
      have h1000 : |q.h.val| ≤ 1000 := by
        have h1 := mul_le_mul_of_nonneg_left qb (show 0 ≤ 1 + 2 * u by zlin)
        have := u_small
        zlin
      have h0 := above_huge (M := M) ab (isFin_abs_iff.2 qok.fh) (by rw [val_abs]; exact abs_nonneg _)
        (by rw [val_abs]; exact h1000) (by omega)
      rw [val_abs] at h0
      refine huge_from (w := |t| + (2 : ℝ) ^ (-64 : ℤ) * ‖P‖) h0 ?_ (by rw [abs_mul, abs_of_pos S0]; ring)
      have h1 : |q.val| ≤ |t| + (2 : ℝ) ^ (-97 : ℤ) := by zlin [tri_diff q.val t]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 2 * u by zlin)
      have c4 : (1 + 2 * u) ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_right c4 (abs_nonneg t)
      have c5 : (1 + 2 * u) * (2 : ℝ) ^ (-97 : ℤ) ≤ (2 : ℝ) ^ (-64 : ℤ) := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_left P1 (pos2 (-64)).le
      have h5 : 0 ≤ (2 : ℝ) ^ (-64 : ℤ) * ‖P‖ * (2 : ℝ) ^ (-45 : ℤ) :=
        mul_nonneg (mul_nonneg (pos2 _).le (norm_nonneg _)) (pos2 _).le
      zlin
    have re : (a.val * b.val).re = P.re * S := by rw [abval, Complex.re_ofReal_mul, mul_comm]
    have im : (a.val * b.val).im = P.im * S := by rw [abval, Complex.im_ofReal_mul, mul_comm]
    rw [nab, re, im]
    rcases accept_nf h with ⟨n, ab⟩ | ⟨n, ab⟩
    · exact Or.inl ⟨n, huge pq.1 P.re ok1 q1 pq1b ab⟩
    · exact Or.inr ⟨n, huge pq.2 P.im ok2 q2 pq2b ab⟩
  rw [if_neg c3] at er
  rw [not_not] at c3
  -- the value is finite
  have zfix : ∀ v : ℝ, v * (2 : ℝ) ^ (-k) * S = v := by
    intro v; rw [hS, mul_assoc, mul2, neg_add_cancel, zpow_zero, mul_one]
  set X0 := Y.1.val * (2 : ℝ) ^ (-k) with hX0
  set X1 := Y.2.val * (2 : ℝ) ^ (-k) with hX1
  have Ydiff : Y.val - a.val * b.val = (S : ℂ) * (⟨X0 - P.re, X1 - P.im⟩ : ℂ) := by
    rw [abval]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      change Y.1.val - S * P.re = S * (X0 - P.re)
      rw [mul_sub, mul_comm S X0, zfix]
    · rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      change Y.2.val - S * P.im = S * (X1 - P.im)
      rw [mul_sub, mul_comm S X1, zfix]
  set y0 := fc_ldexp M Y.1 (-k) with hy0
  set y1 := fc_ldexp M Y.2 (-k) with hy1
  have yd : ∀ (v : Float64Val), (fc_ldexp M v (-k)).IsFin →
      |(fc_ldexp M v (-k)).val - v.val * (2 : ℝ) ^ (-k)| ≤ etaMin :=
    fun v h => (ldexp_fin (by omega) (by omega) h).2.2
  obtain ⟨sf0, sv0⟩ := size_near (M := M) fz0 fz1 dz0 dz1 bx0 bx1 nZ1
  obtain ⟨sf1, sv1⟩ := size_near (M := M) fw0 fw1 dw0 dw1 by0 by1 nZ2
  rw [← hZ1] at sv0
  rw [← hZ2] at sv1
  set A := size_of M z0 z1 with hA
  set B := size_of M w0 w1 with hB
  set s := M.mul_rn A B with hs
  have u0 := u_nonneg
  have us := u_small
  have om := om_big
  have Ab : Z1 * (1 - 6 * u) ≤ A.val ∧ A.val ≤ Z1 * (1 + 6 * u) := by
    obtain ⟨h1, h2⟩ := abs_le.1 sv0
    constructor <;> zlin
  have Bb : Z2 * (1 - 6 * u) ≤ B.val ∧ B.val ≤ Z2 * (1 + 6 * u) := by
    obtain ⟨h1, h2⟩ := abs_le.1 sv1
    constructor <;> zlin
  have half : ∀ Z V : ℝ, 1 ≤ Z → Z * (1 - 6 * u) ≤ V → 1 / 2 ≤ V := by
    intro Z V hZ h
    have h1 := mul_le_mul_of_nonneg_right hZ (show 0 ≤ 1 - 6 * u by zlin)
    zlin
  have Ah := half _ _ nZ1 Ab.1
  have Bh := half _ _ nZ2 Bb.1
  have five : ∀ Z V : ℝ, Z ≤ 4 → V ≤ Z * (1 + 6 * u) → V ≤ 5 := by
    intro Z V hZ h
    have h1 := mul_le_mul_of_nonneg_right hZ (show 0 ≤ 1 + 6 * u by zlin)
    zlin
  have A5 := five _ _ nZ1' Ab.2
  have B5 := five _ _ nZ2' Bb.2
  have AB0 : 1 / 4 ≤ A.val * B.val := by
    have := mul_le_mul Ah Bh (by norm_num) (by zlin)
    zlin
  have AB1 : A.val * B.val ≤ 25 := (mul_le_mul A5 B5 (by zlin) (by norm_num)).trans (by norm_num)
  have sf : s.IsFin := mul_fin sf0 sf1 (by rw [abs_of_nonneg (by zlin)]; zlin)
  have sv : s.val = M.rn (A.val * B.val) := mul_rn_val M sf
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ A.val * B.val := by
    have h1 := le2 (show (-1022 : ℤ) ≤ -2 by norm_num)
    rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num] at h1
    zlin
  have sup : s.val ≤ ‖P‖ * (1 + 14 * u) := by
    rw [sv, PZ]
    refine (rn_le_of_normal M normal).trans ?_
    have h1 := mul_le_mul Ab.2 Bb.2 (by zlin) (mul_nonneg (by zlin) (by zlin))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + u by zlin)
    have c : (1 + u) * ((1 + 6 * u) * (1 + 6 * u)) ≤ 1 + 14 * u := by unfold u; norm_num
    have h3 := mul_le_mul_of_nonneg_left c (show 0 ≤ Z1 * Z2 from mul_nonneg (by zlin) (by zlin))
    zlin
  have spos : 0 < s.val := by
    rw [sv]
    have h1 := (abs_le.1 (abs_rn_sub_le M (A.val * B.val))).1
    rw [abs_of_nonneg (show 0 ≤ A.val * B.val by zlin)] at h1
    have h2 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 4 by zlin) (show 0 ≤ A.val * B.val by zlin)
    have h3 := eta_pow (-600) (by norm_num)
    have h4 := le2 (show (-600 : ℤ) ≤ -6 by norm_num)
    rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num] at h4
    zlin
  have s100 : s.val ≤ 100 := by
    have h1 := mul_le_mul_of_nonneg_right P16 (show 0 ≤ 1 + 14 * u by zlin)
    zlin
  set n := fc_left M pq.1 pq.2 y0 y1 with hn
  set r0 := judge (M.div_rn n s) used with hr0
  set L := fc_loss M loss k with hL
  by_cases c4 : r0.code = .fail ∧ fc_within M pq.1 pq.2 y0 y1 L (M.mul_rn used s)
  swap
  · rw [if_neg c4] at er
    subst er
    refine ⟨fun h => ?_, fun h => absurd h judge_not_loss, fun h => absurd h judge_not_nf⟩
    have nn : NonNegOrInf n := by rw [hn]; exact nni_sqrt _
    obtain ⟨nf, ev, fv, v0, vl, n0, nle⟩ := vq hu nn sf spos h
    obtain ⟨-, -, fy0, fy1, -, dist⟩ := left_spec (M := M) ok1.small ok2.small nf
    rw [← hn] at dist
    refine ⟨fa, fb, c3, ?_⟩
    rw [show r0.v = M.div_rn n s from ev]
    set v := (M.div_rn n s).val with hv
    clear_value v n s A B
    have d0 := yd Y.1 fy0
    have d1 := yd Y.2 fy1
    rw [← hX0, ← hy0] at d0
    rw [← hX1, ← hy1] at d1
    have X : ‖(⟨X0 - P.re, X1 - P.im⟩ : ℂ)‖ ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-66 : ℤ)) * ‖P‖ := by
      have e : (⟨X0 - P.re, X1 - P.im⟩ : ℂ)
          = ⟨X0 - y0.val, X1 - y1.val⟩ + -⟨pq.1.val - y0.val, pq.2.val - y1.val⟩
            + ⟨pq.1.val - P.re, pq.2.val - P.im⟩ := by
        apply Complex.ext <;> simp <;> ring
      have tri : ‖(⟨X0 - P.re, X1 - P.im⟩ : ℂ)‖
          ≤ 2 * etaMin + ‖(⟨pq.1.val - y0.val, pq.2.val - y1.val⟩ : ℂ)‖ + 2 * (2 : ℝ) ^ (-97 : ℤ) := by
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · refine (norm_le2 _ _).trans ?_
          rw [abs_sub_comm] at d0 d1
          zlin
        · rw [norm_neg]
        · exact (norm_le2 _ _).trans (by zlin)
      have n1 : n.val * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ (v + etaMin) * (1 + (2 : ℝ) ^ (-43 : ℤ)) * ‖P‖ := by
        have h1 := mul_le_mul_of_nonneg_left sup
          (mul_nonneg (add_nonneg v0 etaMin_pos.le) (show 0 ≤ 1 + 2 * u by zlin))
        have h2 := mul_le_mul_of_nonneg_right (nle.trans h1)
          (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-44 : ℤ) from by positivity)
        have c : (1 + 2 * u) * (1 + 14 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-43 : ℤ) := by
          unfold u; norm_num
        have h3 := mul_le_mul_of_nonneg_left c
          (mul_nonneg (add_nonneg v0 etaMin_pos.le) (norm_nonneg P))
        zlin
      have vs : v ≤ (2 : ℝ) ^ (-45 : ℤ) := vl.trans hu.near
      have ηs : etaMin ≤ (2 : ℝ) ^ (-600 : ℤ) := eta_pow _ (by norm_num)
      have n2 : (v + etaMin) * (1 + (2 : ℝ) ^ (-43 : ℤ)) ≤ v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + 2 * (2 : ℝ) ^ (-600 : ℤ) := by
        have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) + (2 : ℝ) ^ (-43 : ℤ) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) by norm_num) v0
        have h2 := mul_le_mul ηs (show (1 : ℝ) + (2 : ℝ) ^ (-43 : ℤ) ≤ 2 by norm_num) (by positivity) (pos2 _).le
        zlin
      have n3 := mul_le_mul_of_nonneg_right n2 (norm_nonneg P)
      have c5 : 2 * (2 : ℝ) ^ (-600 : ℤ) * 16 + 2 * (2 : ℝ) ^ (-600 : ℤ) + (2 : ℝ) ^ (-497 : ℤ)
          + (2 : ℝ) ^ (-100 : ℤ) * 40 + 2 * (2 : ℝ) ^ (-97 : ℤ) ≤ (2 : ℝ) ^ (-66 : ℤ) := by norm_num
      have h6 := mul_le_mul_of_nonneg_left (show |pq.1.val| + |pq.2.val| ≤ 40 by zlin)
        (pos2 (-100)).le
      have h7 := mul_le_mul_of_nonneg_left P16 (show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (-600 : ℤ) by positivity)
      have h8 := mul_le_mul_of_nonneg_left P1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (-66 : ℤ) from (pos2 _).le)
      zlin
    have res : ‖Y.val - a.val * b.val‖ ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-66 : ℤ)) * (‖a.val‖ * ‖b.val‖) := by
      rw [Ydiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S0, nab]
      have := mul_le_mul_of_nonneg_left X S0.le
      zlin
    rw [hv] at res v0 vl
    exact mkClaim fv v0 vl (a := (2 : ℝ) ^ (-40 : ℤ)) (b := (2 : ℝ) ^ (-66 : ℤ)) res
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le2 (by norm_num)) (le2 (by norm_num))
  · rw [if_pos c4] at er
    subst er
    refine ⟨fun h => (by cases h), fun _ => ?_, fun h => (by cases h)⟩
    obtain ⟨-, w⟩ := c4
    refine ⟨fa, fb, c3, ?_⟩
    obtain ⟨lf, l0, l1⟩ := small_loss hloss
    set m := -1074 - k with hm
    have Lm : L = fc_ldexp M loss m := rfl
    have mlo : -3200 ≤ m := by omega
    have wc := w
    unfold fc_within at wc
    dsimp only at wc
    obtain ⟨⟨wL, pf, qf⟩, -⟩ := wc
    have fy0 : y0.IsFin := isFin_neg_iff.1 (padd_args_fin pf).2
    have fy1 : y1.IsFin := isFin_neg_iff.1 (padd_args_fin qf).2
    have d0 := yd Y.1 fy0
    have d1 := yd Y.2 fy1
    rw [← hX0, ← hy0] at d0
    rw [← hX1, ← hy1] at d1
    have l12 : loss.val = 1 ∨ loss.val = 1 / 2 := by
      rcases hloss.2 with h | h | h
      · exfalso
        have zz : ∃ j : ℤ, -3200 ≤ j ∧ j ≤ 1023 ∧ (m ≤ 1023 → j = m) := by
          by_cases c : m ≤ 1023
          · exact ⟨m, mlo, c, fun _ => rfl⟩
          · exact ⟨0, by norm_num, by norm_num, fun h => absurd h c⟩
        by_cases c : m ≤ 1023
        · obtain ⟨g, gv⟩ := loss_zero (M := M) lf h mlo c
          rw [Lm, lt_fin isFin_float64Zero g, val_float64Zero, gv] at wL
          exact lt_irrefl _ wL
        · have g : (fc_ldexp M loss m).IsFin := by
            refine ldexp_ok mlo (by omega) lf ?_
            rw [h, zero_mul, abs_zero]; exact (pos2 _).le
          have un : IsFloat64Unbounded (loss.val * (2 : ℝ) ^ m) := by
            have := isFloat64Unbounded_val lf
            rw [h] at this ⊢
            rwa [zero_mul]
          have gv := (ldexp_fin (M := M) mlo (by omega) g).2.1 un
          rw [Lm, lt_fin isFin_float64Zero g, val_float64Zero, gv, h, zero_mul] at wL
          exact lt_irrefl _ wL
      · exact Or.inr h
      · exact Or.inl h
    have lhalf : 1 / 2 ≤ loss.val := by rcases l12 with h | h <;> rw [h]; norm_num
    have Se : S * (2 : ℝ) ^ m = etaMin := by
      rw [hS, mul2, etaMin_eq]; congr 1; omega
    rw [nab]
    by_cases cm : m ≤ 1023
    swap
    · -- the loss is beyond the doubles: the value is 0 and the true value is far below the loss
      have mk : 2098 ≤ -k := by omega
      have zeroY : ∀ (v y : Float64Val), v.IsFin → y.IsFin → |y.val - v.val * (2 : ℝ) ^ (-k)| ≤ etaMin → v.val = 0 := by
        intro v y fv fy d
        by_contra c
        have h1 : etaMin ≤ |v.val| := by
          by_contra c2
          exact c (unb_eta (isFloat64Unbounded_val fv) (not_le.1 c2))
        have h2 := mul_le_mul h1 (le2 mk) (pos2 _).le (abs_nonneg _)
        rw [etaMin_eq, mul2, show -1074 + 2098 = (1024 : ℤ) by norm_num] at h2
        have h3 : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (970 : ℤ) := by
          unfold omegaMax; norm_num
        have h4 := (abs_val_le_omegaMax fy).trans h3
        have h5 := tri_diff (v.val * (2 : ℝ) ^ (-k)) y.val
        rw [abs_sub_comm (v.val * (2 : ℝ) ^ (-k)) y.val, abs_mul, abs2] at h5
        have h6 := eta_pow 0 (by norm_num)
        have h7 : (1 : ℝ) < (2 : ℝ) ^ (970 : ℤ) := by
          have := le2 (show (1 : ℤ) ≤ 970 by norm_num)
          rw [zpow_one] at this; zlin
        rw [zpow_zero] at h6
        zlin
      have v0 := zeroY Y.1 y0 c3.1 fy0 d0
      have v1 := zeroY Y.2 y1 c3.2 fy1 d1
      have tiny : ‖a.val * b.val‖ ≤ loss.val * etaMin := by
        rw [abval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S0]
        have h1 : S ≤ (2 : ℝ) ^ (-2098 : ℤ) := by rw [hS]; exact le2 (by omega)
        have h2 := mul_le_mul h1 P16 (norm_nonneg _) (pos2 _).le
        have h3 : (2 : ℝ) ^ (-2098 : ℤ) * 16 ≤ 1 / 2 * etaMin := by
          rw [etaMin_eq]; norm_num
        have h4 := mul_le_mul_of_nonneg_right lhalf etaMin_pos.le
        zlin
      have c100 : loss.val * etaMin ≤ loss.val * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)) :=
        le_mul_of_one_le_right (mul_nonneg l0 etaMin_pos.le) (by have := pos2 (-100); zlin)
      refine withLoss_tiny l12 hu.nonneg (mul_nonneg (norm_nonneg _) S0.le) ?_ ?_
      · change |Y.1.val - _| ≤ _
        rw [v0, zero_sub, abs_neg]
        exact ((Complex.abs_re_le_norm _).trans tiny).trans c100
      · change |Y.2.val - _| ≤ _
        rw [v1, zero_sub, abs_neg]
        exact ((Complex.abs_im_le_norm _).trans tiny).trans c100
    obtain ⟨Lf, Lv⟩ := loss_scaled (M := M) lf l0 l1 mlo cm
    rw [← Lm] at Lf Lv
    obtain ⟨rf, rv⟩ := room_ok (M := M) hu sf spos.le s100
    have Lr0 : 0 ≤ loss.val * (2 : ℝ) ^ m := mul_nonneg l0 (pos2 _).le
    have ηs : etaMin ≤ (2 : ℝ) ^ (-600 : ℤ) := eta_pow _ (by norm_num)
    have Lup : L.val ≤ 9 / 8 * (2 : ℝ) ^ (1023 : ℤ) := by
      have h1 := (abs_le.1 Lv).2
      have h2 := mul_le_mul l1 (le2 cm) (pos2 _).le (by norm_num)
      have h3 : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 8 * (2 : ℝ) ^ (1023 : ℤ) := by norm_num
      zlin
    obtain ⟨L0, -, -, B0, B1, n0, n1, h0, h1, hN⟩ := within_bound (M := M) ok1 ok2 Lf Lup rf w
    have part : ∀ (q y X p B : ℝ), |q| ≤ 20 → 0 ≤ B →
        |q - y| ≤ L.val * (1 + 9 * u ^ 2) + B * (1 + 2 * u) + 4 * u ^ 2 * (|q| + |y|) →
        |y - X| ≤ etaMin → |q - p| ≤ (2 : ℝ) ^ (-97 : ℤ) →
        |X - p| ≤ loss.val * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ (-100 : ℤ)) + (B * (1 + 4 * u) + (2 : ℝ) ^ (-95 : ℤ)) := by
      intro q y X p B hq hB h hy hp
      have e := excess (g := q) (w := y) rfl (Or.inl hq) L0.le hB h
      have t1 := abs_sub_le X y p
      have t2 := abs_sub_le y q p
      rw [abs_sub_comm X y, abs_sub_comm y q] at *
      have Lle : L.val ≤ loss.val * (2 : ℝ) ^ m + (2 : ℝ) ^ (-600 : ℤ) := by
        have := (abs_le.1 Lv).2; zlin
      have h2 := mul_le_mul_of_nonneg_right Lle (show (0 : ℝ) ≤ 1 + 18 * u ^ 2 by positivity)
      have c1 : 1 + 18 * u ^ 2 ≤ 1 + (2 : ℝ) ^ (-100 : ℤ) := by unfold u; norm_num
      have h3 := mul_le_mul_of_nonneg_left c1 Lr0
      have h4 := mul_le_mul_of_nonneg_left (show 1 + 3 * u ≤ 1 + 4 * u by zlin) hB
      have c2 : (2 : ℝ) ^ (-600 : ℤ) * (1 + 18 * u ^ 2) + 200 * u ^ 2 + (2 : ℝ) ^ (-600 : ℤ)
          + (2 : ℝ) ^ (-97 : ℤ) ≤ (2 : ℝ) ^ (-95 : ℤ) := by unfold u; norm_num
      zlin
    have p0 := part _ _ X0 P.re B0 pq1b n0 h0 d0 q1
    have p1 := part _ _ X1 P.im B1 pq2b n1 h1 d1 q2
    have mm0 : 0 ≤ loss.val * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ (-100 : ℤ)) := mul_nonneg Lr0 (by positivity)
    obtain ⟨d, da, db, dn⟩ := cut mm0 n0 n1 (show (0 : ℝ) ≤ 1 + 4 * u by zlin) (pos2 (-95)).le p0 p1
    refine withLoss_of S0 Ydiff da db (le_of_eq ?_)
      (rest_num dn hN rv hu.nonneg sup P1 (le2 (by norm_num)))
    rw [← Se]; ring

/-! ### The complex quotient and `1/c` -/

private lemma den_near {w0 w1 : Float64Val} {s t : ℝ} (f0 : w0.IsFin) (f1 : w1.IsFin) (d0 : |w0.val - s| ≤ etaMin)
    (d1 : |w1.val - t| ≤ etaMin) (hs : |s| ≤ 2) (ht : |t| ≤ 2) (one : 1 ≤ s ^ 2 + t ^ 2) :
    (M.add_rn (M.mul_rn w0 w0) (M.mul_rn w1 w1)).IsFin ∧
      (s ^ 2 + t ^ 2) * (1 - 4 * u) ≤ (M.add_rn (M.mul_rn w0 w0) (M.mul_rn w1 w1)).val := by
  have om := om_big
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_pos
  have η1 := eta_pow (-600) (by norm_num)
  have c600 : (2 : ℝ) ^ (-600 : ℤ) ≤ u / 1000 := by
    have h1 := le2 (show (-600 : ℤ) ≤ -100 by norm_num)
    have h2 : (2 : ℝ) ^ (-100 : ℤ) ≤ u / 1000 := by unfold u; norm_num
    zlin
  have sq : ∀ (w : Float64Val) (x : ℝ), w.IsFin → |w.val - x| ≤ etaMin → |x| ≤ 2 →
      (M.mul_rn w w).IsFin ∧ 0 ≤ (M.mul_rn w w).val ∧ (M.mul_rn w w).val ≤ 10 ∧
      x ^ 2 * (1 - u) - 10 * etaMin ≤ (M.mul_rn w w).val := by
    intro w x fw d hx
    have a3 := part3 d hx
    have h : |w.val * w.val| ≤ 9 := by
      rw [abs_mul]; exact (mul_le_mul a3 a3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have f : (M.mul_rn w w).IsFin := mul_fin fw fw (by zlin)
    have n0 : 0 ≤ w.val * w.val := mul_self_nonneg _
    rw [abs_of_nonneg n0] at h
    have er := abs_le.1 (abs_rn_sub_le M (w.val * w.val))
    rw [abs_of_nonneg n0] at er
    have near : |w.val * w.val - x ^ 2| ≤ 5 * etaMin := by
      have e : w.val * w.val - x ^ 2 = (w.val - x) * (w.val + x) := by ring
      rw [e, abs_mul]
      have h5 : |w.val + x| ≤ 5 := (abs_add_le _ _).trans (by zlin)
      have := mul_le_mul d h5 (abs_nonneg _) η0.le
      zlin
    obtain ⟨n1, n2⟩ := abs_le.1 near
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [mul_rn_val M f]; exact rn_nonneg M n0
    · rw [mul_rn_val M f]
      have h1 := mul_le_mul_of_nonneg_left h u0
      have := er.2
      zlin
    · rw [mul_rn_val M f]
      have h1 := mul_le_mul_of_nonneg_right (show x ^ 2 - 5 * etaMin ≤ w.val * w.val by zlin)
        (show 0 ≤ 1 - u by zlin)
      have h2 := mul_nonneg u0 η0.le
      have := er.1
      zlin
  obtain ⟨fA, A0, A1, Al⟩ := sq w0 s f0 d0 hs
  obtain ⟨fB, B0, B1, Bl⟩ := sq w1 t f1 d1 ht
  have fs : (M.add_rn (M.mul_rn w0 w0) (M.mul_rn w1 w1)).IsFin :=
    add_fin fA fB (by rw [abs_of_nonneg (add_nonneg A0 B0)]; zlin)
  refine ⟨fs, ?_⟩
  have er := (abs_le.1 (add_rn_rel_err M fs)).1
  rw [abs_of_nonneg (add_nonneg A0 B0)] at er
  have h1 := mul_le_mul_of_nonneg_right (add_le_add Al Bl) (show 0 ≤ 1 - u by zlin)
  have h2 := mul_le_mul_of_nonneg_left one u0
  have h3 : 0 ≤ (s ^ 2 + t ^ 2) * u ^ 2 := by positivity
  have h4 := mul_nonneg u0 η0.le
  zlin

/-- The pass of a quotient: `n (1 + 2^-44)` against the limit. -/
private lemma pass_num {v n s Z : ℝ} (v0 : 0 ≤ v) (vs : v ≤ (2 : ℝ) ^ (-45 : ℤ)) (nle : n ≤ (v + etaMin) * (1 + 2 * u) * s)
    (sle : s ≤ Z * (1 + 14 * u)) (Z1 : 1 ≤ Z) (Z4 : Z ≤ 16) :
    n * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ v * (1 + (2 : ℝ) ^ (-40 : ℤ)) * Z + (2 : ℝ) ^ (-590 : ℤ) := by
  have u0 := u_nonneg
  have Z0 : 0 ≤ Z := le_trans zero_le_one Z1
  have h1 := mul_le_mul_of_nonneg_left sle
    (mul_nonneg (add_nonneg v0 etaMin_pos.le) (show 0 ≤ 1 + 2 * u by zlin))
  have h2 := mul_le_mul_of_nonneg_right (nle.trans h1)
    (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-44 : ℤ) from by positivity)
  have c : (1 + 2 * u) * (1 + 14 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-43 : ℤ) := by
    unfold u; norm_num
  have h3 := mul_le_mul_of_nonneg_left c (mul_nonneg (add_nonneg v0 etaMin_pos.le) Z0)
  have ηs : etaMin ≤ (2 : ℝ) ^ (-600 : ℤ) := eta_pow _ (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left (show (1 : ℝ) + (2 : ℝ) ^ (-43 : ℤ) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) by norm_num)
    (mul_nonneg v0 Z0)
  have h5 := mul_le_mul ηs (show (1 : ℝ) + (2 : ℝ) ^ (-43 : ℤ) ≤ 2 by norm_num) (by positivity) (pos2 _).le
  have h6 := mul_le_mul h5 Z4 Z0 (by positivity)
  have c2 : (2 : ℝ) ^ (-600 : ℤ) * 2 * 16 ≤ (2 : ℝ) ^ (-590 : ℤ) := by norm_num
  zlin

/-- A double below `2 η` is at most `η`. -/
private lemma tiny_double {y : ℝ} (hy : IsFloat64Unbounded y) (h : |y| < 2 * etaMin) : |y| ≤ etaMin := by
  obtain ⟨m, e, -, he, rfl⟩ := hy
  have e1 : (2 : ℝ) ^ e = ((2 ^ (e + 1074).toNat : ℤ) : ℝ) * etaMin := by
    push_cast
    rw [etaMin_eq, ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul2]
    congr 1; omega
  rw [e1, ← mul_assoc, ← Int.cast_mul, abs_mul, abs_of_pos etaMin_pos, ← Int.cast_abs] at h ⊢
  set k := |m * 2 ^ (e + 1074).toNat| with hk
  have k2 : (k : ℝ) < 2 := by
    by_contra c
    exact not_lt.2 (mul_le_mul_of_nonneg_right (not_lt.1 c) etaMin_pos.le) h
  have k1 : k ≤ 1 := by
    have : k < 2 := by exact_mod_cast k2
    omega
  have k1' : (k : ℝ) ≤ 1 := by exact_mod_cast k1
  exact mul_le_of_le_one_left etaMin_pos.le k1'

set_option maxHeartbeats 1000000 in
open Classical in
theorem row_cdiv : RowCdiv M := by
  intro recip bcx a b Y lim limReal limB0 loss hl hlr hlb hloss r z used
  have hu : Lim used := by
    change Lim (if z.2.val = 0 ∧ b.2.val = 0 then limB0 else if recip = false ∧ bcx = false then limReal else lim)
    split_ifs <;> assumption
  have er : r = o_cdiv M recip bcx a b Y lim limReal limB0 loss := rfl
  unfold o_cdiv at er
  dsimp only at er
  rw [show (if recip = true then ((float64One, float64Zero) : ComplexF) else a) = z from rfl] at er
  have uz : used = if z.2.val = 0 ∧ b.2.val = 0 then limB0 else if recip = false ∧ bcx = false then limReal else lim :=
    rfl
  clear_value used r z
  by_cases c1 : ¬ z.IsFin ∨ ¬ b.IsFin
  · rw [if_pos c1] at er
    subst er
    refine ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss, fun _ fz fb => ?_⟩
    rcases c1 with c | c
    · exact absurd fz c
    · exact absurd fb c
  rw [if_neg c1] at er
  rw [not_or, not_not, not_not] at c1
  obtain ⟨fz, fb⟩ := c1
  have zero : ∀ c : ComplexF, feq c.1 float64Zero ∧ feq c.2 float64Zero → c.val = 0 := by
    intro c hc
    have h1 := (feq_fin isFin_float64Zero hc.1).2
    have h2 := (feq_fin isFin_float64Zero hc.2).2
    rw [val_float64Zero] at h1 h2
    exact Complex.ext h1 h2
  by_cases c2 : feq b.1 float64Zero ∧ feq b.2 float64Zero
  · rw [if_pos c2] at er
    subst er
    exact ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss,
      fun h _ _ => ⟨accept_nf h, Or.inl (zero b c2)⟩⟩
  rw [if_neg c2] at er
  obtain ⟨f, s0, s1, fe, flo, fhi, bx, by_, fw0, fw1, dw0, dw1, by0, by1, onew⟩ := scaledC (M := M) b fb c2
  have nW := norm_range by0 by1 onew
  set W := ‖(⟨s0, s1⟩ : ℂ)‖ with hW
  have bval : b.val = ((2 : ℝ) ^ f : ℂ) * ⟨s0, s1⟩ := by
    have h : b.val = ⟨s0 * (2 : ℝ) ^ f, s1 * (2 : ℝ) ^ f⟩ := Complex.ext bx by_
    rw [h, cscale]; push_cast; rfl
  have w'0 : (⟨s0, s1⟩ : ℂ) ≠ 0 := by
    intro c
    rw [hW, c, norm_zero] at nW
    exact absurd nW.1 (by norm_num)
  have b0 : b.val ≠ 0 := by
    rw [bval]
    exact mul_ne_zero (by exact_mod_cast (pos2 f).ne') w'0
  by_cases c3 : feq z.1 float64Zero ∧ feq z.2 float64Zero
  · rw [if_pos c3] at er
    subst er
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_loss, fun h => absurd h exactly_not_nf⟩
    obtain ⟨⟨y1, y2⟩, ev⟩ := exactly_pass h
    have g1 := feq_fin isFin_float64Zero y1
    have g2 := feq_fin isFin_float64Zero y2
    rw [val_float64Zero] at g1 g2
    have Y0 : Y.val = 0 := Complex.ext g1.2 g2.2
    refine ⟨fz, fb, b0, ⟨g1.1, g2.1⟩, fun _ _ => g2.2, ?_⟩
    rw [ev]
    exact claim_zero hu (by rw [Y0, zero z c3, zero_div, sub_zero, norm_zero]) (norm_nonneg _)
  rw [if_neg c3] at er
  obtain ⟨e, x0, x1, ee, elo, ehi, ax, ay, fz0, fz1, dz0, dz1, bx0, bx1, one⟩ := scaledC (M := M) z fz c3
  rw [ee, fe] at er
  set z0 := fc_ldexp M z.1 (-e) with hz0
  set z1 := fc_ldexp M z.2 (-e) with hz1
  set w0 := fc_ldexp M b.1 (-f) with hw0
  set w1 := fc_ldexp M b.2 (-f) with hw1
  have az0 := part3 dz0 bx0
  have az1 := part3 dz1 bx1
  have aw0 := part3 dw0 by0
  have aw1 := part3 dw1 by1
  have nZ := norm_range bx0 bx1 one
  set Z := ‖(⟨x0, x1⟩ : ℂ)‖ with hZ
  set k := e - f with hk
  set S := (2 : ℝ) ^ k with hS
  have S0 : 0 < S := pos2 k
  set Q : ℂ := ⟨x0, x1⟩ / ⟨s0, s1⟩ with hQ
  have zval : z.val = ((2 : ℝ) ^ e : ℂ) * ⟨x0, x1⟩ := by
    have h : z.val = ⟨x0 * (2 : ℝ) ^ e, x1 * (2 : ℝ) ^ e⟩ := Complex.ext ax ay
    rw [h, cscale]; push_cast; rfl
  have zb : z.val / b.val = (S : ℂ) * Q := by
    have e1 : (2 : ℝ) ^ e = S * (2 : ℝ) ^ f := by
      rw [hS, mul2]; congr 1; omega
    have e2 : ((2 : ℝ) ^ e : ℂ) = (S : ℂ) * ((2 : ℝ) ^ f : ℂ) := by exact_mod_cast e1
    have f0 : ((2 : ℝ) ^ f : ℂ) ≠ 0 := by exact_mod_cast (pos2 f).ne'
    rw [zval, bval, hQ, e2]; field_simp
  have nQ : ‖Q‖ = Z / W := by rw [hQ, norm_div]
  have nzb : ‖z.val / b.val‖ = ‖Q‖ * S := by
    rw [zb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S0, mul_comm]
  have W0 : 0 < W := lt_of_lt_of_le one_pos nW.1
  have ηs : etaMin ≤ (2 : ℝ) ^ (-600 : ℤ) := eta_pow _ (by norm_num)
  have η0 := etaMin_pos
  have u0 := u_nonneg
  have us := u_small
  have W2 : W ^ 2 = s0 ^ 2 + s1 ^ 2 := by
    rw [hW, Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity)]
  by_cases c4 : ¬ Y.IsFin
  · rw [if_pos c4] at er
    subst er
    refine ⟨fun h => absurd h accept_not_pass, fun h => absurd h accept_not_loss, fun h _ _ => ?_⟩
    refine ⟨c4, Or.inr ?_⟩
    have nfw1 : (w1.neg).IsFin := isFin_neg_iff.2 fw1
    obtain ⟨ok1, ok2, t1, t2⟩ := times_near (M := M) fz0 fz1 fw0 nfw1 az0 az1 aw0 (by rwa [val_neg, abs_neg])
    rw [val_neg] at t1 t2
    set pq := times M z0 z1 w0 w1.neg with hpq
    have one2 : 1 ≤ s0 ^ 2 + s1 ^ 2 := by rw [← W2]; exact one_le_pow₀ nW.1
    obtain ⟨df, dl⟩ := den_near (M := M) fw0 fw1 dw0 dw1 by0 by1 one2
    set den := M.add_rn (M.mul_rn w0 w0) (M.mul_rn w1 w1) with hden
    rw [← W2] at dl one2
    have dpos : 1 / 2 ≤ den.val := by
      have h1 := mul_le_mul_of_nonneg_right one2 (show 0 ≤ 1 - 4 * u by zlin)
      zlin
    have prodnear : ∀ {f g x y : ℝ}, |f - x| ≤ etaMin → |g - y| ≤ etaMin → |f| ≤ 3 → |y| ≤ 2 →
        |f * g - x * y| ≤ 5 * etaMin := by
      intro f g x y d1 d2 a1 a2
      have e : f * g - x * y = f * (g - y) + y * (f - x) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul a1 d2 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul a2 d1 (abs_nonneg _) (by norm_num)
      zlin
    have c96 : (2 : ℝ) ^ (-98 : ℤ) + 10 * (2 : ℝ) ^ (-600 : ℤ) ≤ (2 : ℝ) ^ (-97 : ℤ) := by norm_num
    have q1 : |pq.1.val - (x0 * s0 + x1 * s1)| ≤ (2 : ℝ) ^ (-97 : ℤ) := by
      have h1 := abs_sub_le pq.1.val (z0.val * w0.val - z1.val * -w1.val) (x0 * s0 + x1 * s1)
      have h2 : |z0.val * w0.val - z1.val * -w1.val - (x0 * s0 + x1 * s1)| ≤ 10 * etaMin := by
        have e : z0.val * w0.val - z1.val * -w1.val - (x0 * s0 + x1 * s1)
            = (z0.val * w0.val - x0 * s0) + (z1.val * w1.val - x1 * s1) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (by zlin [prodnear dz0 dw0 az0 by0, prodnear dz1 dw1 az1 by1])
      zlin
    have q2 : |pq.2.val - (x1 * s0 - x0 * s1)| ≤ (2 : ℝ) ^ (-97 : ℤ) := by
      have h1 := abs_sub_le pq.2.val (z0.val * -w1.val + z1.val * w0.val) (x1 * s0 - x0 * s1)
      have h2 : |z0.val * -w1.val + z1.val * w0.val - (x1 * s0 - x0 * s1)| ≤ 10 * etaMin := by
        have e : z0.val * -w1.val + z1.val * w0.val - (x1 * s0 - x0 * s1)
            = (z1.val * w0.val - x1 * s0) - (z0.val * w1.val - x0 * s1) := by ring
        rw [e]
        exact (tri_sub _ _).trans (by zlin [prodnear dz0 dw1 az0 by1, prodnear dz1 dw0 az1 by0])
      zlin
    have Qlo : 1 / 4 ≤ ‖Q‖ := by
      rw [nQ, le_div_iff₀ W0]; zlin [nZ.1, nW.2]
    have huge : ∀ (q : Pr) (T : ℝ), q.Ok → |q.val - T| ≤ (2 : ℝ) ^ (-97 : ℤ) → |T| ≤ 16 →
        above M (M.div_rn q.h.abs den) k → Huge (|T / W ^ 2 * S| + (2 : ℝ) ^ (-64 : ℤ) * (‖Q‖ * S)) := by
      intro q T qok qT Tb ab
      have c97 : (2 : ℝ) ^ (-97 : ℤ) ≤ 1 := by
        have := le2 (show (-97 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this
      have qb : |q.val| ≤ 17 := by zlin [tri_diff q.val T]
      have hh : |q.h.val| ≤ (1 + 2 * u) * |q.val| := h_le (p := q) qok.small
      have qh : |q.h.val| ≤ 20 := by
        have h1 := mul_le_mul_of_nonneg_left qb (show 0 ≤ 1 + 2 * u by zlin)
        zlin
      have fa : q.h.abs.IsFin := isFin_abs_iff.2 qok.fh
      have q0 : 0 ≤ |q.h.val| / den.val := div_nonneg (abs_nonneg _) (by zlin)
      have q40 : |q.h.val| / den.val ≤ 40 := by
        rw [div_le_iff₀ (by zlin)]; zlin
      have om := om_big
      have hf : (M.div_rn q.h.abs den).IsFin := by
        refine div_fin fa df (by zlin) ?_
        rw [val_abs, abs_of_nonneg q0]; zlin
      have hv : (M.div_rn q.h.abs den).val = M.rn (|q.h.val| / den.val) := by
        rw [div_rn_val M fa df hf, val_abs]
      have h0 : 0 ≤ (M.div_rn q.h.abs den).val := by rw [hv]; exact rn_nonneg M q0
      have er2 := (abs_le.1 (abs_rn_sub_le M (|q.h.val| / den.val))).2
      rw [abs_of_nonneg q0, ← hv] at er2
      have h1000 : (M.div_rn q.h.abs den).val ≤ 1000 := by
        have h1 := mul_le_mul_of_nonneg_left q40 u0
        have c : etaMin ≤ 1 := ηs.trans (by
          have := le2 (show (-600 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this)
        zlin
      have hu1 := above_huge (M := M) ab hf h0 h1000 (by omega)
      have W20 : 0 < W ^ 2 := by positivity
      refine huge_from (w := |T / W ^ 2| + (2 : ℝ) ^ (-64 : ℤ) * ‖Q‖) hu1 ?_
        (by rw [abs_mul (T / W ^ 2), abs_of_pos S0]; ring)
      set t := |T / W ^ 2| with ht
      have t0 : 0 ≤ t := abs_nonneg _
      have tT : |T| = t * W ^ 2 := by
        rw [ht, abs_div, abs_of_pos W20, div_mul_cancel₀ _ W20.ne']
      have main : |q.h.val| / den.val ≤ (t + (2 : ℝ) ^ (-97 : ℤ)) * (1 + 7 * u) := by
        rw [div_le_iff₀ (by zlin)]
        have h1 : |q.val| ≤ (t + (2 : ℝ) ^ (-97 : ℤ)) * W ^ 2 := by
          have h2 := mul_le_mul_of_nonneg_left one2 (pos2 (-97)).le
          zlin [tri_diff q.val T]
        have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 2 * u by zlin)
        have c : 1 + 2 * u ≤ (1 + 7 * u) * (1 - 4 * u) := by unfold u; norm_num
        have h4 := mul_le_mul_of_nonneg_left c
          (mul_nonneg (add_nonneg t0 (pos2 (-97)).le) W20.le)
        have h5 := mul_le_mul_of_nonneg_left dl
          (mul_nonneg (add_nonneg t0 (pos2 (-97)).le) (show 0 ≤ 1 + 7 * u by zlin))
        zlin
      have h6 := mul_le_mul_of_nonneg_left main (show 0 ≤ 1 + u by zlin)
      have h7 : (M.div_rn q.h.abs den).val ≤ (t + (2 : ℝ) ^ (-97 : ℤ)) * ((1 + 7 * u) * (1 + u)) + etaMin := by zlin
      have c1 : (1 + 7 * u) * (1 + u) ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) := by unfold u; norm_num
      have h8 := mul_le_mul_of_nonneg_left c1 (add_nonneg t0 (pos2 (-97)).le)
      have c2 : (2 : ℝ) ^ (-97 : ℤ) * (1 + (2 : ℝ) ^ (-45 : ℤ)) + (2 : ℝ) ^ (-600 : ℤ)
          ≤ (2 : ℝ) ^ (-64 : ℤ) * (1 / 4) := by norm_num
      have h9 := mul_le_mul_of_nonneg_left Qlo (pos2 (-64)).le
      have h10 : 0 ≤ (2 : ℝ) ^ (-64 : ℤ) * ‖Q‖ * (2 : ℝ) ^ (-45 : ℤ) :=
        mul_nonneg (mul_nonneg (pos2 _).le (norm_nonneg _)) (pos2 _).le
      zlin
    have normSq : Complex.normSq ⟨s0, s1⟩ = W ^ 2 := by rw [W2, Complex.normSq_mk]; ring
    have Qre : Q.re = (x0 * s0 + x1 * s1) / W ^ 2 := by
      rw [hQ, Complex.div_re, normSq, add_div]
    have Qim : Q.im = (x1 * s0 - x0 * s1) / W ^ 2 := by
      rw [hQ, Complex.div_im, normSq, sub_div]
    have re : (z.val / b.val).re = Q.re * S := by rw [zb, Complex.re_ofReal_mul, mul_comm]
    have im : (z.val / b.val).im = Q.im * S := by rw [zb, Complex.im_ofReal_mul, mul_comm]
    have part : ∀ x y x' y' : ℝ, |x| ≤ 2 → |y| ≤ 2 → |x'| ≤ 2 → |y'| ≤ 2 → |x * y| + |x' * y'| ≤ 16 := by
      intro x y x' y' a1 a2 a3 a4
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul a3 a4 (abs_nonneg _) (by norm_num)
      zlin
    unfold HugePart
    rw [nzb, re, im, Qre, Qim]
    rcases accept_nf h with ab | ab
    · exact Or.inl (huge pq.1 _ ok1 q1 ((abs_add_le _ _).trans (part _ _ _ _ bx0 by0 bx1 by1)) ab)
    · exact Or.inr (huge pq.2 _ ok2 q2 ((tri_sub _ _).trans (part _ _ _ _ bx1 by0 bx0 by1)) ab)
  rw [if_neg c4] at er
  rw [not_not] at c4
  have flat_iff : (feq z.2 float64Zero ∧ feq b.2 float64Zero) ↔ (z.2.val = 0 ∧ b.2.val = 0) := by
    constructor
    · intro h
      exact ⟨(feq_fin isFin_float64Zero h.1).2.trans val_float64Zero,
        (feq_fin isFin_float64Zero h.2).2.trans val_float64Zero⟩
    · intro h
      exact ⟨feq_of fz.2 isFin_float64Zero (h.1.trans val_float64Zero.symm),
        feq_of fb.2 isFin_float64Zero (h.2.trans val_float64Zero.symm)⟩
  by_cases c5 : (feq z.2 float64Zero ∧ feq b.2 float64Zero) ∧ ¬ feq Y.2 float64Zero
  · rw [if_pos c5] at er
    subst er
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
  rw [if_neg c5] at er
  have flatY : z.2.val = 0 → b.2.val = 0 → Y.2.val = 0 := by
    intro h1 h2
    have fl := flat_iff.2 ⟨h1, h2⟩
    by_contra c
    apply c5
    refine ⟨fl, fun h => c ?_⟩
    exact (feq_fin isFin_float64Zero h).2.trans val_float64Zero
  have limeq : (if feq z.2 float64Zero ∧ feq b.2 float64Zero then limB0
      else if recip = false ∧ bcx = false then limReal else lim) = used := by
    rw [uz]
    exact if_congr flat_iff rfl rfl
  rw [limeq, show f - e = -k by omega] at er
  have zfix : ∀ v : ℝ, S * (v * (2 : ℝ) ^ (-k)) = v := by
    intro v; rw [hS, mul_comm, mul_assoc, mul2, neg_add_cancel, zpow_zero, mul_one]
  set X0 := Y.1.val * (2 : ℝ) ^ (-k) with hX0
  set X1 := Y.2.val * (2 : ℝ) ^ (-k) with hX1
  have Ydiff : Y.val - z.val / b.val = (S : ℂ) * ((⟨X0, X1⟩ : ℂ) - Q) := by
    have h : Y.val = (S : ℂ) * ⟨X0, X1⟩ := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]; exact (zfix _).symm
      · rw [Complex.im_ofReal_mul]; exact (zfix _).symm
    rw [h, zb, mul_sub]
  have kr : -2200 ≤ k ∧ k ≤ 2200 := by omega
  set y0 := fc_ldexp M Y.1 (-k) with hy0
  set y1 := fc_ldexp M Y.2 (-k) with hy1
  have yd : ∀ (v : Float64Val), (fc_ldexp M v (-k)).IsFin →
      |(fc_ldexp M v (-k)).val - v.val * (2 : ℝ) ^ (-k)| ≤ etaMin :=
    fun v h => (ldexp_fin (by omega) (by omega) h).2.2
  obtain ⟨sf, sv0⟩ := size_near (M := M) fz0 fz1 dz0 dz1 bx0 bx1 nZ.1
  rw [← hZ] at sv0
  set sz := size_of M z0 z1 with hsz
  have sup : sz.val ≤ Z * (1 + 14 * u) := by
    have h1 := (abs_le.1 sv0).2
    have h2 := mul_nonneg u0 (le_trans zero_le_one nZ.1)
    zlin
  have spos : 0 < sz.val := by
    have h1 := (abs_le.1 sv0).1
    have h2 := mul_le_mul_of_nonneg_right (show 6 * u ≤ 1 / 2 by zlin) (le_trans zero_le_one nZ.1)
    zlin [nZ.1]
  have s100 : sz.val ≤ 100 := by
    have h1 := mul_le_mul nZ.2 (show 1 + 14 * u ≤ 2 by zlin) (by zlin) (by norm_num)
    zlin
  set pq := times M y0 y1 w0 w1 with hpq
  set n := fc_left M pq.1 pq.2 z0 z1 with hn
  set r0 := judge (M.div_rn n sz) used with hr0
  set L := M.mul_rn (fc_loss M loss k) w0.abs with hL
  by_cases c6 : r0.code = .fail ∧ feq b.2 float64Zero ∧ fc_within M pq.1 pq.2 z0 z1 L (M.mul_rn used sz)
  swap
  · rw [if_neg c6] at er
    subst er
    refine ⟨fun h => ?_, fun h => absurd h judge_not_loss, fun h => absurd h judge_not_nf⟩
    have nn : NonNegOrInf n := by rw [hn]; exact nni_sqrt _
    obtain ⟨nf, ev, fv, v0, vl, n0, nle⟩ := vq hu nn sf spos h
    have nf' := nf
    rw [hn] at nf'
    unfold fc_left at nf'
    obtain ⟨g1, g2, -, -⟩ := size_spec nf'
    have p1 := (padd_args_fin g1).1
    have p2 := (padd_args_fin g2).1
    obtain ⟨fy0, fy1, -, -, ok1, ok2, t1, t2⟩ := times_back (M := M) (by rw [← hpq]; exact p1) (by rw [← hpq]; exact p2)
    rw [← hpq] at t1 t2 ok1 ok2
    obtain ⟨-, -, -, -, -, dist⟩ := left_spec (M := M) ok1.small ok2.small nf
    rw [← hn] at dist
    refine ⟨fz, fb, b0, c4, flatY, ?_⟩
    rw [show r0.v = M.div_rn n sz from ev]
    set v := (M.div_rn n sz).val with hv
    clear_value v n sz
    have d0 := yd Y.1 fy0
    have d1 := yd Y.2 fy1
    rw [← hX0, ← hy0] at d0
    rw [← hX1, ← hy1] at d1
    set yc : ℂ := ⟨y0.val, y1.val⟩ with hyc
    set wc : ℂ := ⟨w0.val, w1.val⟩ with hwc
    set pc : ℂ := ⟨pq.1.val, pq.2.val⟩ with hpc
    set N := ‖yc‖ with hN
    have N0 : 0 ≤ N := norm_nonneg _
    have gy0 : |y0.val| ≤ N := re_le2 _ _
    have gy1 : |y1.val| ≤ N := im_le2 _ _
    have wcb : ‖wc‖ ≤ 6 := (norm_le2 _ _).trans (by zlin)
    have c100 : 48 * u ^ 2 ≤ (2 : ℝ) ^ (-100 : ℤ) := by unfold u; norm_num
    have small1 : 4 * u ^ 2 ≤ 1 := by unfold u; norm_num
    have part : ∀ a b : ℝ, |a| ≤ N * 3 → |b| ≤ N * 3 →
        4 * u ^ 2 * (|a| + |b| + etaMin) + 2 * etaMin ≤ 24 * u ^ 2 * N + 3 * etaMin := by
      intro a b ha hb
      have h1 := mul_le_mul_of_nonneg_left (add_le_add ha hb) (show 0 ≤ 4 * u ^ 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_right small1 η0.le
      zlin
    have m3 : ∀ a b : ℝ, |a| ≤ N → |b| ≤ 3 → |a * b| ≤ N * 3 := by
      intro a b ha hb
      rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) N0
    have e1 : ‖pc - yc * wc‖ ≤ (2 : ℝ) ^ (-100 : ℤ) * N + 6 * etaMin := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have re : (pc - yc * wc).re = pq.1.val - (y0.val * w0.val - y1.val * w1.val) := by
        simp [hpc, hyc, hwc, Complex.mul_re]
      have im : (pc - yc * wc).im = pq.2.val - (y0.val * w1.val + y1.val * w0.val) := by
        simp [hpc, hyc, hwc, Complex.mul_im]
      rw [re, im]
      have h1 := t1.trans (part _ _ (m3 _ _ gy0 aw0) (m3 _ _ gy1 aw1))
      have h2 := t2.trans (part _ _ (m3 _ _ gy0 aw1) (m3 _ _ gy1 aw0))
      have h3 := mul_le_mul_of_nonneg_right c100 N0
      zlin
    have e2 : ‖wc - (⟨s0, s1⟩ : ℂ)‖ ≤ 2 * etaMin := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [hwc, Complex.sub_re, Complex.sub_im]
      zlin
    have e3 : ‖(⟨z0.val, z1.val⟩ : ℂ) - ⟨x0, x1⟩‖ ≤ 2 * etaMin := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im]
      zlin
    have e4 : ‖pc - ⟨z0.val, z1.val⟩‖ ≤ n.val * (1 + (2 : ℝ) ^ (-44 : ℤ)) + (2 : ℝ) ^ (-497 : ℤ)
        + (2 : ℝ) ^ (-100 : ℤ) * (|pq.1.val| + |pq.2.val|) := by
      have e : pc - ⟨z0.val, z1.val⟩ = ⟨pq.1.val - z0.val, pq.2.val - z1.val⟩ := by
        apply Complex.ext <;> simp [hpc]
      rw [e]; exact dist
    have c1' : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 := by
      have := le2 (show (-100 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this
    have pcb : ‖pc‖ ≤ 7 * N + 6 * etaMin := by
      have h1 := norm_le_insert' pc (yc * wc)
      rw [norm_mul, ← hN] at h1
      have h2 := mul_le_mul_of_nonneg_left wcb N0
      have h3 := mul_le_mul_of_nonneg_right c1' N0
      zlin
    have pqs : |pq.1.val| + |pq.2.val| ≤ 14 * N + 12 * etaMin := by
      have h1 : |pq.1.val| ≤ ‖pc‖ := re_le2 _ _
      have h2 : |pq.2.val| ≤ ‖pc‖ := im_le2 _ _
      zlin
    have E : ‖yc * (⟨s0, s1⟩ : ℂ) - ⟨x0, x1⟩‖
        ≤ n.val * (1 + (2 : ℝ) ^ (-44 : ℤ)) + (2 : ℝ) ^ (-496 : ℤ) + (2 : ℝ) ^ (-95 : ℤ) * N := by
      have split : yc * (⟨s0, s1⟩ : ℂ) - ⟨x0, x1⟩
          = yc * ((⟨s0, s1⟩ : ℂ) - wc) + -(pc - yc * wc) + (pc - ⟨z0.val, z1.val⟩)
            + ((⟨z0.val, z1.val⟩ : ℂ) - ⟨x0, x1⟩) := by ring
      have h1 : ‖yc * ((⟨s0, s1⟩ : ℂ) - wc)‖ ≤ N * (2 * etaMin) := by
        rw [norm_mul, ← hN, norm_sub_rev]; exact mul_le_mul_of_nonneg_left e2 N0
      have h2 : ‖yc * (⟨s0, s1⟩ : ℂ) - ⟨x0, x1⟩‖ ≤ N * (2 * etaMin) + ((2 : ℝ) ^ (-100 : ℤ) * N + 6 * etaMin)
          + ‖pc - ⟨z0.val, z1.val⟩‖ + 2 * etaMin := by
        rw [split]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add h1 ?_)) le_rfl)) e3)
        rw [norm_neg]; exact e1
      have h3 := mul_le_mul_of_nonneg_left pqs (pos2 (-100)).le
      have h4 := mul_le_mul_of_nonneg_right ηs N0
      have c2 : 2 * (2 : ℝ) ^ (-600 : ℤ) + (2 : ℝ) ^ (-100 : ℤ) + 14 * (2 : ℝ) ^ (-100 : ℤ)
          ≤ (2 : ℝ) ^ (-95 : ℤ) := by norm_num
      have h5 := mul_le_mul_of_nonneg_right c2 N0
      have c3 : (6 : ℝ) * (2 : ℝ) ^ (-600 : ℤ) + 2 * (2 : ℝ) ^ (-600 : ℤ)
          + (2 : ℝ) ^ (-100 : ℤ) * (12 * (2 : ℝ) ^ (-600 : ℤ)) + (2 : ℝ) ^ (-497 : ℤ) ≤ (2 : ℝ) ^ (-496 : ℤ) := by
        norm_num
      have h6 := mul_le_mul_of_nonneg_left (show 12 * etaMin ≤ 12 * (2 : ℝ) ^ (-600 : ℤ) by zlin)
        (pos2 (-100)).le
      zlin
    have nb : n.val * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ v * (1 + (2 : ℝ) ^ (-40 : ℤ)) * Z + (2 : ℝ) ^ (-590 : ℤ) :=
      pass_num v0 (vl.trans hu.near) nle sup nZ.1 (nZ.2.trans (by norm_num))
    have nsmall : n.val * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right (show v ≤ (2 : ℝ) ^ (-45 : ℤ) from vl.trans hu.near)
        (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) by positivity)
      have h2 := mul_le_mul h1 nZ.2 (le_trans zero_le_one nZ.1) (by positivity)
      have c : (2 : ℝ) ^ (-45 : ℤ) * (1 + (2 : ℝ) ^ (-40 : ℤ)) * 4 + (2 : ℝ) ^ (-590 : ℤ) ≤ 1 := by norm_num
      zlin
    have N8 : N ≤ 8 := by
      have h1 := norm_le_insert' (yc * (⟨s0, s1⟩ : ℂ)) ⟨x0, x1⟩
      rw [norm_mul, ← hN, ← hW, ← hZ] at h1
      have h2 := mul_le_mul_of_nonneg_left nW.1 N0
      have h3 := mul_le_mul_of_nonneg_right
        (show (2 : ℝ) ^ (-95 : ℤ) ≤ 1 / 100 by
          have := le2 (show (-95 : ℤ) ≤ -7 by norm_num)
          rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num] at this; zlin) N0
      have h4 : (2 : ℝ) ^ (-496 : ℤ) ≤ 1 := by
        have := le2 (show (-496 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this
      zlin [nZ.2]
    have X : ‖(⟨X0, X1⟩ : ℂ) * ⟨s0, s1⟩ - ⟨x0, x1⟩‖
        ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) * Z := by
      have d : ‖(⟨X0, X1⟩ : ℂ) - yc‖ ≤ 2 * etaMin := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [hyc, Complex.sub_re, Complex.sub_im]
        rw [abs_sub_comm] at d0 d1
        zlin
      have split : (⟨X0, X1⟩ : ℂ) * ⟨s0, s1⟩ - ⟨x0, x1⟩
          = ((⟨X0, X1⟩ : ℂ) - yc) * ⟨s0, s1⟩ + (yc * ⟨s0, s1⟩ - ⟨x0, x1⟩) := by ring
      have h1 : ‖((⟨X0, X1⟩ : ℂ) - yc) * ⟨s0, s1⟩‖ ≤ 2 * etaMin * 4 := by
        rw [norm_mul, ← hW]
        exact mul_le_mul d nW.2 (norm_nonneg _) (show 0 ≤ 2 * etaMin by zlin)
      have h2 := norm_add_le (((⟨X0, X1⟩ : ℂ) - yc) * ⟨s0, s1⟩) (yc * ⟨s0, s1⟩ - ⟨x0, x1⟩)
      rw [← split] at h2
      have h3 := mul_le_mul_of_nonneg_left N8 (pos2 (-95)).le
      have c : 8 * (2 : ℝ) ^ (-600 : ℤ) + (2 : ℝ) ^ (-590 : ℤ) + (2 : ℝ) ^ (-496 : ℤ) + (2 : ℝ) ^ (-95 : ℤ) * 8
          ≤ (2 : ℝ) ^ (-90 : ℤ) := by norm_num
      have h4 := mul_le_mul_of_nonneg_left nZ.1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (-90 : ℤ) from (pos2 _).le)
      zlin
    have XQ : ‖(⟨X0, X1⟩ : ℂ) - Q‖ ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) * ‖Q‖ := by
      have e : (⟨X0, X1⟩ : ℂ) - Q = ((⟨X0, X1⟩ : ℂ) * ⟨s0, s1⟩ - ⟨x0, x1⟩) / ⟨s0, s1⟩ := by
        rw [hQ]; field_simp
      rw [e, norm_div, ← hW, nQ, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right X W0.le
    have res : ‖Y.val - z.val / b.val‖
        ≤ (v * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) * ‖z.val / b.val‖ := by
      rw [Ydiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos S0, nzb]
      have := mul_le_mul_of_nonneg_left XQ S0.le
      zlin
    rw [hv] at res v0 vl
    exact mkClaim fv v0 vl (a := (2 : ℝ) ^ (-40 : ℤ)) (b := (2 : ℝ) ^ (-90 : ℤ)) res (norm_nonneg _)
      (le2 (by norm_num)) (le2 (by norm_num))
  · rw [if_pos c6] at er
    subst er
    refine ⟨fun h => (by cases h), fun _ => ?_, fun h => (by cases h)⟩
    obtain ⟨-, fb2, w⟩ := c6
    have b20 : b.2.val = 0 := (feq_fin isFin_float64Zero fb2).2.trans val_float64Zero
    refine ⟨fz, fb, b0, b20, c4, fun h => flatY h b20, ?_⟩
    obtain ⟨lf, l0, l1⟩ := small_loss hloss
    set m := -1074 - k with hm
    have mlo : -3200 ≤ m := by omega
    have mhi : m ≤ 1023 := by omega
    have s10 : s1 = 0 := by
      rw [by_] at b20
      exact (mul_eq_zero.1 b20).resolve_right (pos2 f).ne'
    have Ws : W = |s0| := by
      rw [hW, s10, Complex.norm_eq_sqrt_sq_add_sq]
      change Real.sqrt (s0 ^ 2 + 0 ^ 2) = |s0|
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
    have w10 : w1.val = 0 := by
      have z : b.2.val * (2 : ℝ) ^ (-f) = 0 := by rw [b20, zero_mul]
      have un : IsFloat64Unbounded (b.2.val * (2 : ℝ) ^ (-f)) := by
        have := isFloat64Unbounded_val fb.2
        rw [b20] at this
        rwa [z]
      exact ((ldexp_fin (M := M) (by omega) (by omega) fw1).2.1 un).trans z
    have bs : b.1.val * (2 : ℝ) ^ (-f) = s0 := by
      rw [bx, mul_assoc, mul2, add_neg_cancel, zpow_zero, mul_one]
    have s01 : 1 ≤ |s0| := Ws ▸ nW.1
    have small_big : ∀ j : ℤ, -1022 ≤ j → (2 : ℝ) ^ (-1022 : ℤ) ≤ |s0 * (2 : ℝ) ^ j| := by
      intro j hj
      rw [abs_mul, abs2]
      have h1 := mul_le_mul s01 (le2 hj) (pos2 _).le (abs_nonneg _)
      rwa [one_mul] at h1
    have s0un : IsFloat64Unbounded s0 := by
      have h := unb_scale (isFloat64Unbounded_val fb.1) (n := -f) (by
        rw [bs]
        have := small_big 0 (by norm_num)
        rwa [zpow_zero, mul_one] at this)
      rwa [bs] at h
    have w00 : w0.val = s0 := by
      have un : IsFloat64Unbounded (b.1.val * (2 : ℝ) ^ (-f)) := by rw [bs]; exact s0un
      exact ((ldexp_fin (M := M) (by omega) (by omega) fw0).2.1 un).trans bs
    have wc := w
    unfold fc_within at wc
    dsimp only at wc
    obtain ⟨⟨wL, pf, qf⟩, -⟩ := wc
    have p1 := (padd_args_fin pf).1
    have p2 := (padd_args_fin qf).1
    have Lfin_of : ∀ x : Float64Val, float64Zero.lt x → x.IsFin → 0 < x.val := by
      intro x h fx
      rwa [lt_fin isFin_float64Zero fx, val_float64Zero] at h
    have Lm : fc_loss M loss k = fc_ldexp M loss m := rfl
    have l12 : loss.val = 1 ∨ loss.val = 1 / 2 := by
      rcases hloss.2 with h | h | h
      · exfalso
        obtain ⟨g, gv⟩ := loss_zero (M := M) lf h mlo mhi
        rw [← Lm] at g gv
        have a0 : w0.abs.IsFin := isFin_abs_iff.2 fw0
        have f0 : L.IsFin := mul_fin g a0 (by rw [gv, zero_mul, abs_zero]; exact omegaMax_nonneg)
        have v0 : L.val = 0 := by
          rw [mul_rn_val M f0, gv, zero_mul, rn_zero]
        have := Lfin_of _ wL f0
        rw [v0] at this
        exact lt_irrefl _ this
      · exact Or.inr h
      · exact Or.inl h
    have lhalf : 1 / 2 ≤ loss.val := by rcases l12 with h | h <;> rw [h]; norm_num
    have Se : S * (2 : ℝ) ^ m = etaMin := by
      rw [hS, mul2, etaMin_eq]; congr 1; omega
    obtain ⟨fy0, fy1, -, -, ok1, ok2, t1, t2⟩ := times_back (M := M) (by rw [← hpq]; exact p1) (by rw [← hpq]; exact p2)
    rw [← hpq] at t1 t2 ok1 ok2
    simp only [w00, w10, mul_zero, abs_zero, add_zero, sub_zero] at t1
    simp only [w00, w10, mul_zero, abs_zero, zero_add] at t2
    have d0 := yd Y.1 fy0
    have d1 := yd Y.2 fy1
    rw [← hX0, ← hy0] at d0
    rw [← hX1, ← hy1] at d1
    rw [nzb]
    by_cases edge : m = 1023 ∧ loss.val = 1
    · -- the loss is near the largest number: the value and the true value are far below it
      have kv : -k = 2097 := by omega
      have c100 : loss.val * etaMin ≤ loss.val * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)) :=
        le_mul_of_one_le_right (mul_nonneg l0 η0.le) (by have := pos2 (-100); zlin)
      have Yb : ∀ (v y : Float64Val), v.IsFin → y.IsFin → |y.val - v.val * (2 : ℝ) ^ (-k)| ≤ etaMin →
          |v.val| ≤ etaMin := by
        intro v y fv fy d
        refine tiny_double (isFloat64Unbounded_val fv) ?_
        by_contra c
        have h2 := mul_le_mul (not_lt.1 c) (le2 (show (2097 : ℤ) ≤ -k by omega)) (pos2 _).le (abs_nonneg _)
        have e2 : 2 * etaMin * (2 : ℝ) ^ (2097 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
          rw [etaMin_eq, mul_assoc, mul2, show (1024 : ℤ) = 1 + (-1074 + 2097) by norm_num,
            ← mul2 1 (-1074 + 2097), zpow_one]
        rw [e2] at h2
        have h3 : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (970 : ℤ) := by
          unfold omegaMax
          have := le2 (show (970 : ℤ) ≤ 971 by norm_num)
          zlin
        have h4 := (abs_val_le_omegaMax fy).trans h3
        have h5 := tri_diff (v.val * (2 : ℝ) ^ (-k)) y.val
        rw [abs_sub_comm (v.val * (2 : ℝ) ^ (-k)) y.val, abs_mul, abs2] at h5
        have h7 : (1 : ℝ) < (2 : ℝ) ^ (970 : ℤ) := by
          have := le2 (show (1 : ℤ) ≤ 970 by norm_num)
          rw [zpow_one] at this; zlin
        have h6 : etaMin ≤ 1 := ηs.trans (by
          have := le2 (show (-600 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this)
        zlin
      have tiny : ‖z.val / b.val‖ ≤ (2 : ℝ) ^ (-2000 : ℤ) := by
        rw [nzb]
        have Q4 : ‖Q‖ ≤ 4 := by
          rw [nQ, div_le_iff₀ W0]; zlin [nZ.2, nW.1]
        have h1 : S ≤ (2 : ℝ) ^ (-2097 : ℤ) := by rw [hS]; exact le2 (by omega)
        have h2 := mul_le_mul Q4 h1 S0.le (by norm_num)
        have c : 4 * (2 : ℝ) ^ (-2097 : ℤ) ≤ (2 : ℝ) ^ (-2000 : ℤ) := by norm_num
        zlin
      have one : loss.val = 1 := edge.2
      have fin : ∀ y t : ℝ, |y| ≤ etaMin → |t| ≤ ‖z.val / b.val‖ →
          |y - t| ≤ loss.val * etaMin * (1 + (2 : ℝ) ^ (-100 : ℤ)) := by
        intro y t hy ht
        have c : (2 : ℝ) ^ (-2000 : ℤ) ≤ etaMin * (2 : ℝ) ^ (-100 : ℤ) := by
          rw [etaMin_eq, mul2]; exact le2 (by norm_num)
        have := tri_sub y t
        rw [one, one_mul, mul_add, mul_one]
        zlin
      rw [← nzb]
      refine withLoss_tiny l12 hu.nonneg (norm_nonneg _) ?_ ?_
      · exact fin _ _ (Yb Y.1 y0 c4.1 fy0 d0) (Complex.abs_re_le_norm _)
      · exact fin _ _ (Yb Y.2 y1 c4.2 fy1 d1) (Complex.abs_im_le_norm _)
    have Lr : loss.val * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (1022 : ℤ) := by
      by_cases c : m ≤ 1022
      · have h1 := mul_le_mul l1 (le2 c) (pos2 _).le (by norm_num)
        rwa [one_mul] at h1
      · have m3 : m = 1023 := by omega
        have half : loss.val = 1 / 2 := by
          rcases l12 with h | h
          · exact absurd ⟨m3, h⟩ edge
          · exact h
        rw [half, m3, show (1023 : ℤ) = 1 + 1022 by norm_num, ← mul2, zpow_one]
        exact le_of_eq (by ring)
    have Lr0 : 0 ≤ loss.val * (2 : ℝ) ^ m := mul_nonneg l0 (pos2 _).le
    obtain ⟨gf, gv⟩ := loss_scaled (M := M) lf l0 l1 mlo mhi
    rw [← Lm] at gf gv
    have a0 : w0.abs.IsFin := isFin_abs_iff.2 fw0
    have av : w0.abs.val = |s0| := by rw [val_abs, w00]
    have s02 : |s0| ≤ 2 := by0
    have prod : abs ((fc_loss M loss k).val * |s0| - loss.val * (2 : ℝ) ^ m * |s0|) ≤ 2 * etaMin := by
      rw [← sub_mul, abs_mul, abs_abs]
      have h1 := mul_le_mul gv s02 (abs_nonneg _) η0.le
      zlin
    have W1022 : (2 : ℝ) ^ (1023 : ℤ) = 2 * (2 : ℝ) ^ (1022 : ℤ) := by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, ← mul2, zpow_one]
    have big4 : (4 : ℝ) ≤ (2 : ℝ) ^ (1022 : ℤ) := by
      have := le2 (show (2 : ℤ) ≤ 1022 by norm_num)
      rwa [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at this
    have pabs : abs ((fc_loss M loss k).val * |s0|) ≤ (2 : ℝ) ^ (1023 : ℤ) + 2 * etaMin := by
      have h1 := tri_diff ((fc_loss M loss k).val * |s0|) (loss.val * (2 : ℝ) ^ m * |s0|)
      have h2 : abs (loss.val * (2 : ℝ) ^ m * |s0|) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
        rw [abs_mul, abs_abs, abs_of_nonneg Lr0, W1022, mul_comm 2]
        exact mul_le_mul Lr s02 (abs_nonneg _) (pos2 _).le
      zlin
    have η1' : etaMin ≤ 1 := ηs.trans (by
      have := le2 (show (-600 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this)
    have Lf : L.IsFin := by
      refine mul_fin gf a0 ?_
      rw [av]
      have om := om_three
      zlin
    have Lv : L.val = M.rn ((fc_loss M loss k).val * |s0|) := by rw [mul_rn_val M Lf, av]
    have Lnear : abs (L.val - loss.val * (2 : ℝ) ^ m * |s0|) ≤ (2 : ℝ) ^ (-590 : ℤ) := by
      have c600 : 6 * (2 : ℝ) ^ (-600 : ℤ) ≤ (2 : ℝ) ^ (-590 : ℤ) := by norm_num
      by_cases c : -600 ≤ m
      · have ex : (fc_loss M loss k).val = loss.val * (2 : ℝ) ^ m := by
          rw [Lm]
          refine (ldexp_fin (M := M) mlo (by omega) (by rw [← Lm]; exact gf)).2.1
            (unb_scale (isFloat64Unbounded_val lf) ?_)
          rw [abs_mul, abs2, abs_of_nonneg l0]
          have h1 := mul_le_mul lhalf (le2 c) (pos2 _).le l0
          have c2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * (2 : ℝ) ^ (-600 : ℤ) := by norm_num
          zlin
        have un : IsFloat64Unbounded ((fc_loss M loss k).val * |s0|) := by
          have key : ∀ j : ℤ, -1022 ≤ j → IsFloat64Unbounded (|s0| * (2 : ℝ) ^ j) := by
            intro j hj
            refine unb_scale (isFloat64Unbounded_abs s0un) ?_
            have := small_big j hj
            rwa [abs_mul, abs_abs, ← abs_mul]
          rw [ex]
          rcases l12 with h | h
          · rw [h, one_mul, mul_comm]; exact key m (by omega)
          · have e : 1 / 2 * (2 : ℝ) ^ m * |s0| = |s0| * (2 : ℝ) ^ (-1 + m) := by
              rw [← mul2, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; ring
            rw [h, e]; exact key _ (by omega)
        rw [Lv, rn_of_unbounded M un, ex, sub_self, abs_zero]; exact (pos2 _).le
      · have gb : abs ((fc_loss M loss k).val * |s0|) ≤ 4 * (2 : ℝ) ^ (-600 : ℤ) := by
          have h1 := tri_diff ((fc_loss M loss k).val * |s0|) (loss.val * (2 : ℝ) ^ m * |s0|)
          have h2 : abs (loss.val * (2 : ℝ) ^ m * |s0|) ≤ (2 : ℝ) ^ (-600 : ℤ) * 2 := by
            rw [abs_mul, abs_abs, abs_of_nonneg Lr0]
            have h3 := mul_le_mul l1 (le2 (show m ≤ -600 by omega)) (pos2 _).le (by norm_num)
            rw [one_mul] at h3
            exact mul_le_mul h3 s02 (abs_nonneg _) (pos2 _).le
          zlin
        have h1 := rn_err_self M ((fc_loss M loss k).val * |s0|)
        rw [← Lv] at h1
        have h2 := abs_sub_le L.val ((fc_loss M loss k).val * |s0|) (loss.val * (2 : ℝ) ^ m * |s0|)
        zlin
    have Lup : L.val ≤ 9 / 8 * (2 : ℝ) ^ (1023 : ℤ) := by
      have h1 := (abs_le.1 Lnear).2
      have h2 : loss.val * (2 : ℝ) ^ m * |s0| ≤ (2 : ℝ) ^ (1023 : ℤ) := by
        rw [W1022, mul_comm 2]
        exact mul_le_mul Lr s02 (abs_nonneg _) (pos2 _).le
      have h3 : (2 : ℝ) ^ (-590 : ℤ) ≤ 1 := by
        have := le2 (show (-590 : ℤ) ≤ 0 by norm_num); rwa [zpow_zero] at this
      zlin
    obtain ⟨rf, rv⟩ := room_ok (M := M) hu sf spos.le s100
    obtain ⟨L0, -, -, B0, B1, n0, n1, h0, h1, hN⟩ := within_bound (M := M) ok1 ok2 Lf Lup rf w
    have part : ∀ (q y X zf t B : ℝ), |zf| ≤ 3 → 0 ≤ B →
        |q - zf| ≤ L.val * (1 + 9 * u ^ 2) + B * (1 + 2 * u) + 4 * u ^ 2 * (|q| + |zf|) →
        |q - y * s0| ≤ 4 * u ^ 2 * (|y * s0| + etaMin) + 2 * etaMin → |zf - t| ≤ etaMin → |y - X| ≤ etaMin →
        |X * s0 - t| ≤ loss.val * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ (-100 : ℤ)) * |s0|
          + (B * (1 + 4 * u) + (2 : ℝ) ^ (-89 : ℤ)) := by
      intro q y X zf t B hzf hB h hq ht hy
      have D := excess (g := q) (w := zf) rfl (Or.inr (hzf.trans (by norm_num))) L0.le hB h
      set D' := |q - zf| with hD
      have D0 : 0 ≤ D' := abs_nonneg _
      set E := |q - y * s0| with hE
      have E0 : 0 ≤ E := abs_nonneg _
      have qb : |q| ≤ D' + 3 := by zlin [tri_diff q zf]
      have ysb : |y * s0| ≤ D' + 3 + E := by
        have := tri_diff (y * s0) q
        rw [abs_sub_comm (y * s0) q, ← hE] at this
        zlin
      have Eb : E ≤ 8 * u ^ 2 * (D' + 4) + 4 * etaMin := by
        have h2 := mul_le_mul_of_nonneg_left (show |y * s0| + etaMin ≤ D' + 4 + E by zlin)
          (show 0 ≤ 4 * u ^ 2 by positivity)
        have h3 := mul_le_mul_of_nonneg_right (show 4 * u ^ 2 ≤ 1 / 2 by unfold u; norm_num) E0
        zlin
      have t1 : |X * s0 - t| ≤ 2 * etaMin + E + D' + etaMin := by
        have h2 : |X * s0 - y * s0| ≤ 2 * etaMin := by
          rw [← sub_mul, abs_mul, abs_sub_comm]
          have := mul_le_mul hy s02 (abs_nonneg _) η0.le
          zlin
        have h3 := abs_sub_le (X * s0) (y * s0) t
        have h4 := abs_sub_le (y * s0) q t
        have h5 := abs_sub_le q zf t
        rw [abs_sub_comm (y * s0) q, ← hE] at h4
        rw [← hD] at h5
        zlin
      have t2 : |X * s0 - t| ≤ D' * (1 + 8 * u ^ 2) + 32 * u ^ 2 + 7 * etaMin := by zlin
      have Lle : L.val ≤ loss.val * (2 : ℝ) ^ m * |s0| + (2 : ℝ) ^ (-590 : ℤ) := by
        have := (abs_le.1 Lnear).2; zlin
      have h6 := mul_le_mul_of_nonneg_right D (show (0 : ℝ) ≤ 1 + 8 * u ^ 2 by positivity)
      have c1 : (1 + 18 * u ^ 2) * (1 + 8 * u ^ 2) ≤ 1 + 28 * u ^ 2 := by unfold u; norm_num
      have c2 : (1 + 3 * u) * (1 + 8 * u ^ 2) ≤ 1 + 4 * u := by unfold u; norm_num
      have h7 := mul_le_mul_of_nonneg_left c1 L0.le
      have h8 := mul_le_mul_of_nonneg_left c2 hB
      have h9 := mul_le_mul_of_nonneg_right Lle (show (0 : ℝ) ≤ 1 + 28 * u ^ 2 by positivity)
      have c3 : 1 + 28 * u ^ 2 ≤ 1 + (2 : ℝ) ^ (-100 : ℤ) := by unfold u; norm_num
      have h10 := mul_le_mul_of_nonneg_left c3 (mul_nonneg Lr0 (abs_nonneg s0))
      have c4 : (2 : ℝ) ^ (-590 : ℤ) * (1 + 28 * u ^ 2) + 200 * u ^ 2 * (1 + 8 * u ^ 2) + 32 * u ^ 2
          + 7 * (2 : ℝ) ^ (-600 : ℤ) ≤ (2 : ℝ) ^ (-89 : ℤ) := by unfold u; norm_num
      zlin
    have z03 : |z0.val| ≤ 3 := az0
    have p0 := part _ _ X0 _ x0 B0 az0 n0 h0 t1 dz0 d0
    have p1' := part _ _ X1 _ x1 B1 az1 n1 h1 t2 dz1 d1
    have s00 : s0 ≠ 0 := by
      intro c; rw [c, abs_zero] at s01; exact absurd s01 (by norm_num)
    set m' := loss.val * (2 : ℝ) ^ m * (1 + (2 : ℝ) ^ (-100 : ℤ)) with hm'
    have mm0 : 0 ≤ m' := mul_nonneg Lr0 (by positivity)
    have div : ∀ X t B : ℝ, |X * s0 - t| ≤ m' * |s0| + (B * (1 + 4 * u) + (2 : ℝ) ^ (-89 : ℤ)) →
        |X - t / s0| ≤ m' + (B / W * (1 + 4 * u) + (2 : ℝ) ^ (-89 : ℤ) / W) := by
      intro X t B h
      have e : X - t / s0 = (X * s0 - t) / s0 := by field_simp
      rw [e, abs_div, ← Ws, div_le_iff₀ W0]
      rw [← Ws] at h
      have e2 : (m' + (B / W * (1 + 4 * u) + (2 : ℝ) ^ (-89 : ℤ) / W)) * W
          = m' * W + (B * (1 + 4 * u) + (2 : ℝ) ^ (-89 : ℤ)) := by field_simp
      rw [e2]; exact h
    have Qs : Q = ⟨x0 / s0, x1 / s0⟩ := by
      have e : (⟨s0, s1⟩ : ℂ) = (s0 : ℂ) := by rw [s10]; rfl
      rw [hQ, e]
      apply Complex.ext
      · rw [Complex.div_ofReal_re]
      · rw [Complex.div_ofReal_im]
    have XQ : (⟨X0, X1⟩ : ℂ) - Q = ⟨X0 - x0 / s0, X1 - x1 / s0⟩ := by
      rw [Qs]; apply Complex.ext <;> simp
    obtain ⟨d, da, db, dn⟩ := cut mm0 (div_nonneg n0 W0.le) (div_nonneg n1 W0.le)
      (show (0 : ℝ) ≤ 1 + 4 * u by zlin) (div_nonneg (pos2 (-89)).le W0.le) (div _ _ _ p0) (div _ _ _ p1')
    rw [← XQ] at dn
    have nB : ‖(⟨B0 / W, B1 / W⟩ : ℂ)‖ = ‖(⟨B0, B1⟩ : ℂ)‖ / W := by
      have e : (⟨B0 / W, B1 / W⟩ : ℂ) = (⟨B0, B1⟩ : ℂ) / (W : ℂ) := by
        apply Complex.ext
        · rw [Complex.div_ofReal_re]
        · rw [Complex.div_ofReal_im]
      rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos W0]
    rw [nB] at dn
    have rW : W * ‖(⟨X0, X1⟩ : ℂ) - Q - d‖ ≤ ‖(⟨B0, B1⟩ : ℂ)‖ * (1 + 4 * u) + 2 * (2 : ℝ) ^ (-89 : ℤ) := by
      have h := mul_le_mul_of_nonneg_left dn W0.le
      have e : W * (‖(⟨B0, B1⟩ : ℂ)‖ / W * (1 + 4 * u) + 2 * ((2 : ℝ) ^ (-89 : ℤ) / W))
          = ‖(⟨B0, B1⟩ : ℂ)‖ * (1 + 4 * u) + 2 * (2 : ℝ) ^ (-89 : ℤ) := by field_simp
      rwa [e] at h
    have rest := rest_num rW hN rv hu.nonneg sup nZ.1 (le2 (by norm_num))
    have rest' : ‖(⟨X0, X1⟩ : ℂ) - Q - d‖
        ≤ (used.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * ‖Q‖ := by
      rw [nQ, ← mul_div_assoc, le_div_iff₀ W0, mul_comm]; exact rest
    refine withLoss_of S0 Ydiff da db (le_of_eq ?_) rest'
    rw [hm', ← Se]; ring

end Common.FunctionCheck
