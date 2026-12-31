import Audit.Common.FunctionCheck.Rows

/-!
# The rows `log1p` and `pow` of claim (V)

`row_log1p : TheoremE M → RowLog1p M` and `row_pow : TheoremE M → RowPow M`. The tools are those of `Rows.lean`.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

variable {M : ArithModel}

/-! ### `log1p`: the sum `1 + x` and its scaling -/

/-- No double lies just above the largest one. -/
private lemma unb_top {r : ℝ} (hr : IsFloat64Unbounded r) (h : r ≤ omegaMax + 2) : r ≤ omegaMax := by
  by_contra c
  push Not at c
  obtain ⟨m, k, hm, -, hmk⟩ := hr
  have om : omegaMax = ((2 ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) := by
    have e : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [mul2]; norm_num only
    have e2 : (2 : ℝ) ^ (53 : ℤ) = 9007199254740992 := by norm_num
    unfold omegaMax
    rw [e, e2]; push_cast; ring
  have m1 : (m : ℝ) ≤ ((2 ^ 53 - 1 : ℤ) : ℝ) := by exact_mod_cast (le_abs_self m).trans hm
  have p := pos2 971
  have k1 : 971 ≤ k := by
    by_contra c1
    have h1 : r ≤ omegaMax := by
      rw [hmk, om]
      refine (mul_le_mul_of_nonneg_right m1 (pos2 k).le).trans ?_
      exact mul_le_mul_of_nonneg_left (le2 (by omega)) (by norm_num)
    exact absurd h1 (not_le.2 c)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (j : ℤ) + 971 := ⟨(k - 971).toNat, by omega⟩
  have rn' : r = ((m * 2 ^ j : ℤ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) := by
    rw [hmk, hj, ← mul2, zpow_natCast]; push_cast; ring
  rw [rn', om] at c
  have h2 : (2 ^ 53 - 1 : ℤ) < m * 2 ^ j := by exact_mod_cast lt_of_mul_lt_mul_right c p.le
  have h3 : ((2 ^ 53 - 1 : ℤ) : ℝ) + 1 ≤ ((m * 2 ^ j : ℤ) : ℝ) := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_right h3 p.le
  rw [← rn', add_mul, ← om, one_mul] at h4
  have h5 : (4 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
    le_trans (by norm_num) (le2 (show (2 : ℤ) ≤ 971 by norm_num))
  zlin

/-- `1 + x` never overflows. -/
lemma one_add_fin (M : ArithModel) {x : Float64Val} (hx : x.IsFin) : (M.add_rn float64One x).IsFin := by
  rw [add_rn_isFin_iff]
  refine ⟨isFin_float64One, hx, ?_⟩
  rw [val_float64One]
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_val_le_omegaMax hx)
  by_cases c : 1 + x.val ≤ omegaMax
  · exact abs_rn_le_omegaMax M (abs_le.2 ⟨by zlin, c⟩)
  push Not at c
  have n := M.rn_nearest (1 + x.val) omegaMax isFloat64_omegaMax.1
  rw [abs_of_neg (show omegaMax - (1 + x.val) < 0 by zlin)] at n
  obtain ⟨n1, n2⟩ := abs_le.1 n
  have o := omegaMax_nonneg
  rw [abs_le]
  exact ⟨by zlin, unb_top (M.rn_mem _) (by zlin)⟩

/-- A finite scaled pair: either next to nothing, or a pair with the scaled number. -/
lemma pscale_cases {s : Pr} (hs : s.Ok) {n : ℤ} (lo : -2900 ≤ n) (hi : n ≤ 2900)
    (fh : (pscale M s n).h.IsFin) (fl : (pscale M s n).l.IsFin) :
    (|(pscale M s n).h.val| ≤ (2 : ℝ) ^ (-899 : ℤ) ∧ |(pscale M s n).l.val| ≤ (2 : ℝ) ^ (-899 : ℤ)) ∨
    (|(pscale M s n).l.val| ≤ u * |(pscale M s n).h.val| ∧
      |(pscale M s n).val - s.val * (2 : ℝ) ^ n| ≤ etaMin) := by
  obtain ⟨-, h1, h2⟩ := ldexp_fin (M := M) (y := s.h) (n := n) (by omega) (by omega) fh
  obtain ⟨-, l1, l2⟩ := ldexp_fin (M := M) (y := s.l) (n := n) (by omega) (by omega) fl
  have ls : |s.l.val * (2 : ℝ) ^ n| ≤ u * |s.h.val * (2 : ℝ) ^ n| := by
    rw [abs_mul, abs_mul, abs2]
    have h1 := mul_le_mul_of_nonneg_right hs.small (pos2 n).le
    zlin
  change (|(fc_ldexp M s.h n).val| ≤ _ ∧ |(fc_ldexp M s.l n).val| ≤ _) ∨
    (|(fc_ldexp M s.l n).val| ≤ u * |(fc_ldexp M s.h n).val| ∧
      |(fc_ldexp M s.h n).val + (fc_ldexp M s.l n).val - (s.h.val + s.l.val) * (2 : ℝ) ^ n| ≤ etaMin)
  by_cases c0 : 0 ≤ n
  · right
    rw [h1 (unb_up (isFloat64Unbounded_val hs.fh) c0), l1 (unb_up (isFloat64Unbounded_val hs.fl) c0)]
    refine ⟨ls, ?_⟩
    rw [show s.h.val * (2 : ℝ) ^ n + s.l.val * (2 : ℝ) ^ n - (s.h.val + s.l.val) * (2 : ℝ) ^ n = 0 by ring, abs_zero]
    exact etaMin_nonneg
  by_cases c : (2 : ℝ) ^ (-900 : ℤ) ≤ |s.h.val * (2 : ℝ) ^ n|
  · right
    have hv := h1 (unb_scale (isFloat64Unbounded_val hs.fh) (le_trans (le2 (by norm_num)) c))
    constructor
    · rw [hv]
      refine ldexp_le lo (by omega) fl ?_ ls
      have e : s.h.val * (2 : ℝ) ^ (n + -53) = s.h.val * (2 : ℝ) ^ n * (2 : ℝ) ^ (-53 : ℤ) := by
        rw [mul_assoc, mul2]
      have a1 : IsFloat64Unbounded (s.h.val * (2 : ℝ) ^ (n + -53)) := by
        refine unb_scale (isFloat64Unbounded_val hs.fh) ?_
        rw [e, abs_mul, abs2]
        have h2 := mul_le_mul_of_nonneg_right c (pos2 (-53)).le
        rw [mul2] at h2
        exact le_trans (le2 (by norm_num)) h2
      have a2 := isFloat64Unbounded_abs a1
      rwa [e, abs_mul _ ((2 : ℝ) ^ (-53 : ℤ)), abs2, mul_comm, ← u_eq] at a2
    · rw [hv, show s.h.val * (2 : ℝ) ^ n + (fc_ldexp M s.l n).val - (s.h.val + s.l.val) * (2 : ℝ) ^ n
        = (fc_ldexp M s.l n).val - s.l.val * (2 : ℝ) ^ n by ring]
      exact l2
  · left
    push Not at c
    have e : (2 : ℝ) ^ (-899 : ℤ) = 2 * (2 : ℝ) ^ (-900 : ℤ) := by
      rw [show (-899 : ℤ) = 1 + -900 by norm_num, ← mul2, zpow_one]
    have e2 : etaMin ≤ (2 : ℝ) ^ (-900 : ℤ) := le2 (by norm_num)
    have a1 := tri_diff (fc_ldexp M s.h n).val (s.h.val * (2 : ℝ) ^ n)
    have a2 := tri_diff (fc_ldexp M s.l n).val (s.l.val * (2 : ℝ) ^ n)
    have a3 := u_umul (abs_nonneg (s.h.val * (2 : ℝ) ^ n))
    have a4 := abs_nonneg (s.h.val * (2 : ℝ) ^ n)
    rw [e]
    constructor <;> zlin

private lemma crude_real {p l a b Sh Sl w t H : ℝ} (P1 : 1 / 2 ≤ p + l) (P2 : p + l ≤ 2) (hl : |l| ≤ |p| / 1000)
    (ha : |a| ≤ 1 / 1000) (hb : |b| ≤ 1 / 1000) (hS : Sh + Sl = p - a) (hSl : |Sl| ≤ |Sh| / 1000)
    (hw : |w - (l - b)| ≤ |l - b| / 1000) (ht : |t - (Sl + w)| ≤ |Sl + w| / 1000)
    (hH : |H - (Sh + t)| ≤ |Sh + t| / 1000) : 1 / 4 ≤ H := by
  have p1 : |p| ≤ 3 := by have := tri_diff p (-l); rw [abs_neg, sub_neg_eq_add, abs_of_nonneg (by linarith : 0 ≤ p + l)] at this; linarith
  have l1 := abs_le.1 (hl.trans (by linarith : |p| / 1000 ≤ 3 / 1000))
  have a1 := abs_le.1 ha
  have b1 := abs_le.1 hb
  have S1 : |Sh| ≤ 4 := by
    have h1 := tri_sub (p - a) Sl
    have h2 := tri_sub p a
    rw [← hS, show Sh + Sl - Sl = Sh by ring, hS] at h1
    linarith
  have s1 := abs_le.1 (hSl.trans (by linarith : |Sh| / 1000 ≤ 4 / 1000))
  have w0 : |l - b| ≤ 4 / 1000 := by rw [abs_le]; constructor <;> linarith
  have w1 := abs_le.1 (hw.trans (by linarith : |l - b| / 1000 ≤ 4 / 1000))
  have w2 := abs_le.1 w0
  have t0 : |Sl + w| ≤ 12 / 1000 := by rw [abs_le]; constructor <;> linarith
  have t1 := abs_le.1 (ht.trans (by linarith : |Sl + w| / 1000 ≤ 12 / 1000))
  have t2 := abs_le.1 t0
  have S2 := abs_le.1 S1
  have H0 : |Sh + t| ≤ 5 := by rw [abs_le]; constructor <;> linarith
  have H1 := abs_le.1 (hH.trans (by linarith : |Sh + t| / 1000 ≤ 5 / 1000))
  linarith

/-- The difference to next to nothing is not small. -/
private lemma padd_crude {P X : Pr} (hP : P.Ok) (P1 : 1 / 2 ≤ P.val) (P2 : P.val ≤ 2)
    (xh : |X.h.val| ≤ (2 : ℝ) ^ (-899 : ℤ)) (xl : |X.l.val| ≤ (2 : ℝ) ^ (-899 : ℤ))
    (f : (padd M P (pneg X)).h.IsFin) : 1 / 4 ≤ (padd M P (pneg X)).h.val := by
  have s : (2 : ℝ) ^ (-899 : ℤ) ≤ 1 / 1000 :=
    le_trans (le2 (show (-899 : ℤ) ≤ -10 by norm_num)) (by norm_num)
  rw [padd_eq, fc_sum_h] at f ⊢
  have e1 := add_rn_rel_err M f
  obtain ⟨fS, ft⟩ := add_rn_isFin_args M f
  have e2 := add_rn_rel_err M ft
  obtain ⟨-, fw⟩ := add_rn_isFin_args M ft
  have e3 := add_rn_rel_err M fw
  have om : (1 : ℝ) < omegaMax := by
    have := big_le; have := one_le_big; linarith
  have xh' : |(pneg X).h.val| < omegaMax := by
    change |X.h.neg.val| < _
    rw [val_neg, abs_neg]; linarith
  obtain ⟨-, -, Sok, Sv⟩ := fc_sum_of_fin (M := M) fS xh'
  have nl : (pneg X).l.val = -X.l.val := val_neg _
  have nh : (pneg X).h.val = -X.h.val := val_neg _
  rw [nl] at e3
  rw [nh] at Sv
  have U : ∀ x : ℝ, u * |x| ≤ |x| / 1000 := fun x => by
    have := u_umul (abs_nonneg x); have := abs_nonneg x; linarith
  exact crude_real (p := P.h.val) (l := P.l.val) (a := X.h.val) (b := X.l.val) P1 P2 (hP.small.trans (U _))
    (xh.trans s) (xl.trans s) (by rw [sub_eq_add_neg]; exact Sv) (Sok.small.trans (U _))
    (by rw [sub_eq_add_neg P.l.val]; exact e3.trans (U _)) (e2.trans (U _)) (e1.trans (U _))

/-! ### `log1p`: the quotient -/

/-- The quotient `d` of the kernel against `δ = (ee - w) / w`. -/
private lemma quot_core {Nv Nh Xh w ee d Y : ℝ} (Y0 : 0 ≤ Y) (wl : 2 / 5 ≤ w) (h1 : |Nh - Nv| ≤ u * |Nh|)
    (h2 : |Xh - w| ≤ 101 / 100 * u * w)
    (h3 : |Nv - (ee - w)| ≤ (2 : ℝ) ^ (-91 : ℤ) * Y + 5 / 2 * etaMin + 9 * u ^ 2 * |Nv|)
    (h4 : |d - Nh / Xh| ≤ u * |Nh / Xh| + etaMin / 2) :
    |d - (ee - w) / w| ≤ 4 * u * |d| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * Y := by
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have w0 : 0 < w := by linarith
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have uw := u_umul w0.le
  have X0 : 0 < Xh := by linarith
  have Xw : Xh ≤ (1 + 2 * u) * w := by have := mul_nonneg u0 w0.le; linarith
  set q := Nh / Xh with hq
  set Q := |q| with hQ
  have Q0 : 0 ≤ Q := abs_nonneg _
  have Nq : Nh = q * Xh := by rw [hq, div_mul_cancel₀ _ X0.ne']
  have NQ : |Nh| = Q * Xh := by rw [Nq, abs_mul, abs_of_pos X0]
  have QX : Q * Xh ≤ (1 + 2 * u) * (Q * w) := by
    have := mul_le_mul_of_nonneg_left Xw Q0; linarith
  have Qw := mul_nonneg Q0 w0.le
  have NV : |Nv| ≤ (1 + u) * (Q * Xh) := by
    have := tri_diff Nv Nh
    rw [abs_sub_comm Nv] at this
    rw [NQ] at this h1; linarith
  have key : |q - (ee - w) / w| ≤ (101 / 100 * u + u * (1 + 2 * u) + 9 * u ^ 2 * ((1 + u) * (1 + 2 * u))) * Q
      + 5 / 2 * ((2 : ℝ) ^ (-91 : ℤ) * Y + 5 / 2 * etaMin) := by
    have e : q - (ee - w) / w = (q * (w - Xh) + (Nh - Nv) + (Nv - (ee - w))) / w := by
      rw [eq_div_iff w0.ne', sub_mul, div_mul_cancel₀ _ w0.ne', Nq]; ring
    rw [e, abs_div, abs_of_pos w0, div_le_iff₀ w0]
    have b1 := abs_add_le (q * (w - Xh) + (Nh - Nv)) (Nv - (ee - w))
    have b2 := abs_add_le (q * (w - Xh)) (Nh - Nv)
    have b3 : |q * (w - Xh)| ≤ Q * (101 / 100 * u * w) := by
      rw [abs_mul, abs_sub_comm w]; exact mul_le_mul_of_nonneg_left h2 Q0
    have b4 : u * |Nh| ≤ u * ((1 + 2 * u) * (Q * w)) := by
      rw [NQ]; exact mul_le_mul_of_nonneg_left QX u0
    have b5 : 9 * u ^ 2 * |Nv| ≤ 9 * u ^ 2 * ((1 + u) * ((1 + 2 * u) * (Q * w))) := by
      refine mul_le_mul_of_nonneg_left (NV.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left QX (by linarith)
    have r0 : 0 ≤ (2 : ℝ) ^ (-91 : ℤ) * Y + 5 / 2 * etaMin := by positivity
    have b6 := mul_le_mul_of_nonneg_left wl r0
    generalize (2 : ℝ) ^ (-91 : ℤ) * Y + 5 / 2 * etaMin = r at *
    have e2 : ((101 / 100 * u + u * (1 + 2 * u) + 9 * u ^ 2 * ((1 + u) * (1 + 2 * u))) * Q + 5 / 2 * r) * w
      = Q * (101 / 100 * u * w) + u * ((1 + 2 * u) * (Q * w)) + 9 * u ^ 2 * ((1 + u) * ((1 + 2 * u) * (Q * w)))
        + 5 / 2 * (r * w) := by ring
    rw [e2]; linarith
  have Qd : Q ≤ (|d| + etaMin) * (1 + 2 * u) := by
    have h5 := tri_diff q d
    rw [abs_sub_comm q] at h5
    have h6 : (1 - u) * Q ≤ |d| + etaMin / 2 := by linarith
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 - u by linarith)
    refine h6.trans ?_
    have c1 : (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_left c1 (add_nonneg (abs_nonneg d) η0)
    linarith
  have t := abs_sub_le d q ((ee - w) / w)
  set c := u + (101 / 100 * u + u * (1 + 2 * u) + 9 * u ^ 2 * ((1 + u) * (1 + 2 * u))) with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c * (1 + 2 * u) ≤ 4 * u := by rw [hc]; unfold u; norm_num
  have g1 := mul_le_mul_of_nonneg_left Qd c0
  have g2 := mul_le_mul_of_nonneg_right c1 (add_nonneg (abs_nonneg d) η0)
  have g3 := u_umul η0
  have g4 : 5 / 2 * ((2 : ℝ) ^ (-91 : ℤ) * Y) ≤ (2 : ℝ) ^ (-88 : ℤ) * Y := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) Y0
  have g5 : u * Q + (101 / 100 * u + u * (1 + 2 * u) + 9 * u ^ 2 * ((1 + u) * (1 + 2 * u))) * Q = c * Q := by
    rw [hc]; ring
  generalize (2 : ℝ) ^ (-88 : ℤ) * Y = A at *
  generalize (2 : ℝ) ^ (-91 : ℤ) * Y = B at *
  linarith

/-- From `|d| < 1/4` to the range of the divisor. -/
private lemma range_core {Nv Nh Xh Xv P d : ℝ} (P1 : 59 / 100 ≤ P) (P2 : P ≤ 17 / 10) (Xp : 0 ≤ Xh) (Xne : Xh ≠ 0)
    (h1 : |Nh - Nv| ≤ u * |Nh|) (h2 : |Xh - Xv| ≤ 1 / 1000 * Xh) (h3 : |Nv - (P - Xv)| ≤ (|P| + |Xv| + 4) / 10 ^ 6)
    (h4 : |d - Nh / Xh| ≤ u * |Nh / Xh| + etaMin / 2) (hd : |d| < 1 / 4) : 9 / 20 ≤ Xv ∧ Xv ≤ 5 / 2 := by
  have X0 : 0 < Xh := lt_of_le_of_ne Xp Xne.symm
  have η : etaMin ≤ 1 / 1000 :=
    le_trans eta_tiny (le_trans (le2 (show (-1000 : ℤ) ≤ -10 by norm_num)) (by norm_num))
  have q1 : |Nh / Xh| ≤ 26 / 100 := by
    have := tri_diff (Nh / Xh) d
    rw [abs_sub_comm (Nh / Xh)] at this
    have := u_umul (abs_nonneg (Nh / Xh))
    have := abs_nonneg (Nh / Xh)
    linarith
  have N1 : |Nh| ≤ 26 / 100 * Xh := by
    rw [abs_div, abs_of_pos X0, div_le_iff₀ X0] at q1; exact q1
  have N2 := u_umul (abs_nonneg Nh)
  have a1 := abs_le.1 N1
  have a2 := abs_le.1 (h1.trans (N2.trans (by linarith : |Nh| / 10 ^ 15 ≤ Xh / 1000)))
  have a3 := abs_le.1 h2
  have Xv0 : 0 ≤ Xv := by linarith
  rw [abs_of_nonneg Xv0, abs_of_nonneg (by linarith : 0 ≤ P)] at h3
  have a4 := abs_le.1 h3
  constructor <;> linarith

/-- `log_end` for a logarithm of at least `2^-66` (there: `2^-54`). -/
lemma log_end66 {v d Y L δ : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ (2 : ℝ) ^ (-45 : ℤ))
    (dd : |d| ≤ (v + etaMin) * (1 + 2 * u) * |Y|) (Y7 : |Y| ≤ 746) (e : Y - L = Real.log (1 + δ))
    (de : |d - δ| ≤ 4 * u * |d| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * |Y|) (L66 : (2 : ℝ) ^ (-66 : ℤ) ≤ |L|) :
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
  have t67 : (2 : ℝ) ^ (-67 : ℤ) ≤ t := by
    have h1 : D ≤ (2 : ℝ) ^ (-42 : ℤ) * t + 16 * etaMin := by
      have h2 := D1.trans (mul_le_mul_of_nonneg_right δ43 (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-32 : ℤ) by positivity))
      have h3 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-43 : ℤ) * (1 + (2 : ℝ) ^ (-32 : ℤ))
        ≤ (2 : ℝ) ^ (-42 : ℤ) by norm_num) t0
      have h4 := mul_le_mul_of_nonneg_right (show (8 : ℝ) * (1 + (2 : ℝ) ^ (-32 : ℤ)) ≤ 16 by norm_num) η0
      zlin
    by_contra c
    have c' := (not_le.1 c).le
    have h5 := mul_le_mul_of_nonneg_left c' (show (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-42 : ℤ) by positivity)
    have h6 : (1 + (2 : ℝ) ^ (-42 : ℤ)) * (2 : ℝ) ^ (-67 : ℤ) + 16 * (2 : ℝ) ^ (-200 : ℤ)
        < (2 : ℝ) ^ (-66 : ℤ) := by norm_num
    zlin
  have ηt : 8 * etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) * t := by
    have h1 := mul_le_mul_of_nonneg_left t67 (pos2 (-100)).le
    have c : 8 * (2 : ℝ) ^ (-200 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ) * (2 : ℝ) ^ (-67 : ℤ) := by norm_num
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

/-- Here `log (1 + x)` is not tiny. -/
lemma log66 {x : ℝ} (x1 : -1 < x) (h : (2 : ℝ) ^ (-64 : ℤ) ≤ |x|) : (2 : ℝ) ^ (-66 : ℤ) ≤ |Real.log (1 + x)| := by
  have pos : 0 < 1 + x := by linarith
  have e : (2 : ℝ) ^ (-64 : ℤ) = 4 * (2 : ℝ) ^ (-66 : ℤ) := by
    rw [show (-64 : ℤ) = 2 + -66 by norm_num, ← mul2]; norm_num only
  have e4 : (2 : ℝ) ^ (-66 : ℤ) ≤ 1 / 4 := le_trans (le2 (show (-66 : ℤ) ≤ -2 by norm_num)) (by norm_num)
  have p := pos2 (-66)
  rw [e] at h
  generalize (2 : ℝ) ^ (-66 : ℤ) = r at *
  by_cases c : 0 ≤ x
  · rw [abs_of_nonneg c] at h
    have low := Real.one_sub_inv_le_log_of_pos pos
    refine le_trans ?_ (le_abs_self _)
    refine le_trans ?_ low
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp; ring, le_div_iff₀ pos]
    have := mul_le_mul_of_nonneg_right e4 c
    linarith
  · push Not at c
    rw [abs_of_neg c] at h
    have up := Real.log_le_sub_one_of_pos pos
    refine le_trans ?_ (neg_le_abs _)
    linarith

/-- `log (1 + x)` against `x` for a tiny `x`. -/
private lemma log1p_near {x : ℝ} (h : |x| ≤ (2 : ℝ) ^ (-64 : ℤ)) :
    |Real.log (1 + x) - x| ≤ (2 : ℝ) ^ (-65 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)) * |x| := by
  have h1 : (2 : ℝ) ^ (-64 : ℤ) ≤ 1 / 2 := by norm_num
  have x0 := abs_nonneg x
  have b := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; zlin) 2
  rw [abs_neg, sub_neg_eq_add] at b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at b
  norm_num at b
  have c : |x| ^ 3 / (1 - |x|) ≤ 2 * (2 : ℝ) ^ (-64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) * |x| := by
    rw [div_le_iff₀ (by zlin)]
    have a1 : |x| ^ 2 ≤ (2 : ℝ) ^ (-64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) := by
      rw [sq]; exact mul_le_mul h h x0 (pos2 _).le
    have a2 := mul_le_mul_of_nonneg_right a1 x0
    have a3 : (2 : ℝ) ^ (-64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) * |x| * 1
        ≤ (2 : ℝ) ^ (-64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) * |x| * (2 * (1 - |x|)) :=
      mul_le_mul_of_nonneg_left (by zlin) (by positivity)
    calc |x| ^ 3 = |x| ^ 2 * |x| := by ring
      _ ≤ _ := by zlin
  have d : x ^ 2 / 2 ≤ (2 : ℝ) ^ (-65 : ℤ) * |x| := by
    have a1 := mul_le_mul_of_nonneg_right h x0
    have a2 : x ^ 2 = |x| * |x| := by rw [← sq, sq_abs]
    have a3 : (2 : ℝ) ^ (-64 : ℤ) = 2 * (2 : ℝ) ^ (-65 : ℤ) := by norm_num
    rw [a3] at a1
    rw [a2]; zlin
  have t := abs_add_le (-x + x ^ 2 / 2 + Real.log (1 + x)) (-(x ^ 2 / 2))
  rw [show -x + x ^ 2 / 2 + Real.log (1 + x) + -(x ^ 2 / 2) = Real.log (1 + x) - x by ring, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at t
  have f : 2 * (2 : ℝ) ^ (-64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) = (2 : ℝ) ^ (-65 : ℤ) * (2 : ℝ) ^ (-62 : ℤ) := by norm_num
  rw [f] at c
  have g : (2 : ℝ) ^ (-65 : ℤ) * (2 : ℝ) ^ (-62 : ℤ) ≤ (2 : ℝ) ^ (-65 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) := by norm_num
  have g' := mul_le_mul_of_nonneg_right g x0
  zlin

/-- The branch `|x| < 2^-64`: the kernel takes `x` for `log (1 + x)`. -/
private lemma log1p_tiny {v e y x : ℝ} (v0 : 0 ≤ v) (h : |x| ≤ (2 : ℝ) ^ (-64 : ℤ))
    (h1 : |e| ≤ (v + etaMin) * (1 + 2 * u) * |x|) (h2 : |e - (y - x)| ≤ u * |y - x|) :
    |y - Real.log (1 + x)| ≤ (v * (1 + (2 : ℝ) ^ (-30 : ℤ)) + (2 : ℝ) ^ (-64 : ℤ)) * |Real.log (1 + x)| := by
  have near := log1p_near h
  set L := Real.log (1 + x)
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have η : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := le_trans eta_tiny (le2 (by norm_num))
  have x0 := abs_nonneg x
  have L0 := abs_nonneg L
  have a1 : |y - x| ≤ (1 + 2 * u) * |e| := by
    have t := tri_diff (y - x) e
    rw [abs_sub_comm (y - x)] at t
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 - u by linarith)
    have c1 : (1 : ℝ) ≤ (1 - u) * (1 + 2 * u) := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right c1 (abs_nonneg e)
    linarith
  have a2 : |x| ≤ (1 + (2 : ℝ) ^ (-63 : ℤ)) * |L| := by
    have t := tri_diff x L
    rw [abs_sub_comm x] at t
    have c0 : (2 : ℝ) ^ (-65 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)) ≤ (2 : ℝ) ^ (-64 : ℤ) := by norm_num
    have c1 := mul_le_mul_of_nonneg_right c0 x0
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 - (2 : ℝ) ^ (-64 : ℤ) by norm_num)
    have c2 : (1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-64 : ℤ)) * (1 + (2 : ℝ) ^ (-63 : ℤ)) := by norm_num
    have c3 := mul_le_mul_of_nonneg_right c2 L0
    zlin
  have t := abs_sub_le y x L
  rw [abs_sub_comm x L] at t
  have b1 := a1.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  set c := v * ((1 + 2 * u) * (1 + 2 * u)) + (2 : ℝ) ^ (-200 : ℤ) * ((1 + 2 * u) * (1 + 2 * u))
    + (2 : ℝ) ^ (-65 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)) with hc
  have c0 : 0 ≤ c := by positivity
  have b2 : |y - L| ≤ c * |x| := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right η
      (show 0 ≤ (1 + 2 * u) * (1 + 2 * u) by positivity)) x0
    rw [hc]
    refine t.trans ((add_le_add b1 near).trans ?_)
    calc _ = v * ((1 + 2 * u) * (1 + 2 * u)) * |x| + etaMin * ((1 + 2 * u) * (1 + 2 * u)) * |x|
          + (2 : ℝ) ^ (-65 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)) * |x| := by ring
      _ ≤ v * ((1 + 2 * u) * (1 + 2 * u)) * |x| + (2 : ℝ) ^ (-200 : ℤ) * ((1 + 2 * u) * (1 + 2 * u)) * |x|
          + (2 : ℝ) ^ (-65 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)) * |x| := by gcongr
      _ = _ := by ring
  refine b2.trans ((mul_le_mul_of_nonneg_left a2 c0).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ L0
  have d1 := mul_le_mul_of_nonneg_left (show (1 + 2 * u) * (1 + 2 * u) * (1 + (2 : ℝ) ^ (-63 : ℤ))
    ≤ 1 + (2 : ℝ) ^ (-30 : ℤ) by unfold u; norm_num) v0
  have d2 : ((2 : ℝ) ^ (-200 : ℤ) * ((1 + 2 * u) * (1 + 2 * u)) + (2 : ℝ) ^ (-65 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)))
    * (1 + (2 : ℝ) ^ (-63 : ℤ)) ≤ (2 : ℝ) ^ (-64 : ℤ) := by unfold u; norm_num
  rw [hc]
  calc _ = v * ((1 + 2 * u) * (1 + 2 * u) * (1 + (2 : ℝ) ^ (-63 : ℤ)))
        + ((2 : ℝ) ^ (-200 : ℤ) * ((1 + 2 * u) * (1 + 2 * u)) + (2 : ℝ) ^ (-65 : ℤ) * (1 + (2 : ℝ) ^ (-60 : ℤ)))
          * (1 + (2 : ℝ) ^ (-63 : ℤ)) := by ring
    _ ≤ _ := add_le_add d1 d2

private lemma eta_small : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := le_trans eta_tiny (le2 (by norm_num))

/-- `k ≠ 0`: `1 + x` is scaled by `2^-k`. -/
private lemma log1p_scaled (hE : TheoremE M) {x y : Float64Val} (x1 : -1 < x.val) (fy : y.IsFin)
    (s : |y.val| ≤ 746) (k0 : (fc_E M (Pr.of y)).1 ≠ 0) {d : Float64Val}
    (hd : d = M.div_rn (padd M (onePlus M (fc_E M (Pr.of y)).2)
      (pneg (pscale M (fc_sum M float64One x) (-(fc_E M (Pr.of y)).1)))).h
        (pscale M (fc_sum M float64One x) (-(fc_E M (Pr.of y)).1)).h)
    (fd : d.IsFin) (small : |d.val| < 1 / 4) :
    ∃ δ : ℝ, y.val - Real.log (1 + x.val) = Real.log (1 + δ) ∧
      |d.val - δ| ≤ 4 * u * |d.val| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * |y.val| := by
  obtain ⟨Pok, hk, eP, elo, ehi⟩ := E_facts hE (Pr.ok_of fy) (show |(Pr.of y).h.val| ≤ 746 from s)
  obtain ⟨-, -, -, -, -, e4⟩ := hE (Pr.of y) (Pr.ok_of fy) s
  have y34 := e4 k0
  rw [Pr.val_of] at eP elo ehi y34
  set k := (fc_E M (Pr.of y)).1 with hkk
  set P := onePlus M (fc_E M (Pr.of y)).2
  set X := pscale M (fc_sum M float64One x) (-k) with hX
  set ee := Real.exp y.val * (2 : ℝ) ^ (-k) with hee
  have k1 := abs_le.1 hk
  subst hd
  -- all numbers are finite
  have fN := div_rn_isFin_left M fd
  have fXl : X.l.IsFin := by
    have hf := fN
    rw [padd_eq, fc_sum_h] at hf
    exact isFin_neg_iff.1 (add_rn_isFin_args M (add_rn_isFin_args M (add_rn_isFin_args M hf).2).2).2
  have fXh : X.h.IsFin := by
    have hf := fN
    rw [padd_eq, fc_sum_h] at hf
    have h1 := (add_rn_isFin_args M hf).1
    rw [fc_sum_h] at h1
    exact isFin_neg_iff.1 (add_rn_isFin_args M h1).2
  have fsl : (fc_sum M float64One x).l.IsFin := (ldexp_fin (M := M) (by omega) (by omega) fXl).1
  obtain ⟨-, -, sok, sv⟩ := fc_sum_of_l (M := M) fsl
  rw [val_float64One] at sv
  have Xne := div_rn_ne_zero M fN fXh fd
  have dv := div_rn_val M fN fXh fd
  have dq := abs_rn_sub_le M ((padd M P (pneg X)).h.val / X.h.val)
  rw [← dv] at dq
  have η := eta_small
  have e200 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have e94 : (2 : ℝ) ^ (-94 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have eP' := abs_le.1 eP
  have us := u_small
  have η0 := etaMin_nonneg
  have P1 : 59 / 100 ≤ P.val := by zlin
  have P2 : P.val ≤ 17 / 10 := by zlin
  rcases pscale_cases (M := M) sok (n := -k) (by omega) (by omega) fXh fXl with ⟨c1, c2⟩ | ⟨c1, c2⟩
  · -- next to nothing: then the quotient is large
    exfalso
    have big := padd_crude Pok (by linarith) (by linarith) c1 c2 fN
    set N := (padd M P (pneg X)).h.val
    have X1 : |X.h.val| ≤ 1 / 1000 :=
      c1.trans (le_trans (le2 (show (-899 : ℤ) ≤ -10 by norm_num)) (by norm_num))
    have X0 : 0 < |X.h.val| := abs_pos.2 Xne
    have q1 : 100 ≤ |N / X.h.val| := by
      rw [abs_div, le_div_iff₀ X0]
      have := le_abs_self N; linarith
    have q2 := tri_diff (N / X.h.val) (M.div_rn (padd M P (pneg X)).h X.h).val
    rw [abs_sub_comm (N / X.h.val)] at q2
    have q3 := u_umul (abs_nonneg (N / X.h.val))
    zlin
  change |X.l.val| ≤ u * |X.h.val| at c1
  change |X.val - (fc_sum M float64One x).val * (2 : ℝ) ^ (-k)| ≤ etaMin at c2
  rw [sv] at c2
  set w := (1 + x.val) * (2 : ℝ) ^ (-k) with hw
  have w0 : 0 < w := mul_pos (by linarith) (pos2 _)
  have Xh0 : 0 ≤ X.h.val := by
    have s0 : 0 ≤ (fc_sum M float64One x).h.val := by
      by_contra c
      push Not at c
      have := h_sub_val sok.small
      have a := u_umul (abs_nonneg (fc_sum M float64One x).h.val)
      rw [abs_of_neg c] at this a
      have := (abs_le.1 this).1
      rw [sv] at this
      linarith
    have h1 := (ldexp_fin (M := M) (y := (fc_sum M float64One x).h) (n := -k) (by omega) (by omega) fXh).2.2
    change |X.h.val - _| ≤ _ at h1
    by_contra c
    push Not at c
    have h2 : 0 ≤ (fc_sum M float64One x).h.val * (2 : ℝ) ^ (-k) := mul_nonneg s0 (pos2 _).le
    have h3 := (abs_le.1 h1).1
    have h4 : X.h.val = 0 := unb_eta (isFloat64Unbounded_val fXh) (by
      rw [abs_of_neg c]
      refine lt_of_le_of_ne (by linarith) fun h5 => ?_
      -- `X.h = -η` would need a scaled number that is exactly 0
      have h6 : (fc_sum M float64One x).h.val * (2 : ℝ) ^ (-k) = 0 := by linarith
      have h7 := (ldexp_fin (M := M) (y := (fc_sum M float64One x).h) (n := -k) (by omega) (by omega) fXh).2.1
        (by rw [h6]; exact isFloat64Unbounded_zero)
      change X.h.val = _ at h7
      rw [h6] at h7; linarith)
    linarith
  obtain ⟨-, -, Nok, Nerr⟩ := padd_of_fin (M := M) Pok.small (pneg_small c1) fN
  rw [pneg_val, abs_neg, ← sub_eq_add_neg] at Nerr
  set N := padd M P (pneg X)
  set d := (M.div_rn N.h X.h).val
  have h1 := h_sub_val Nok.small
  have hx := h_sub_val c1
  have u2 : 4 * u ^ 2 ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have r3 : |N.val - (P.val - X.val)| ≤ (|P.val| + |X.val| + 4) / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_right u2 (add_nonneg (abs_nonneg P.val) (abs_nonneg X.val))
    linarith
  obtain ⟨X1, X2⟩ := range_core P1 P2 Xh0 Xne h1
    (by have := u_umul (abs_nonneg X.h.val); rw [abs_of_nonneg Xh0] at this hx; linarith) r3 dq small
  have c2' := abs_le.1 c2
  have w1 : 2 / 5 ≤ w := by zlin
  have w2 : w ≤ 26 / 10 := by zlin
  have Xw : |X.h.val - w| ≤ 101 / 100 * u * w := by
    have t := abs_sub_le X.h.val X.val w
    have a1 := h_le c1
    have b1 : |X.h.val| ≤ (1 + 3 * u) * w := by
      rw [abs_of_nonneg (by linarith : 0 ≤ X.val)] at a1
      have b2 : etaMin ≤ u / 1000 * w := by
        have := mul_le_mul_of_nonneg_left w1 (show 0 ≤ u / 1000 by have := u_nonneg; positivity)
        have : (2 : ℝ) ^ (-200 : ℤ) ≤ u / 1000 * (2 / 5) := by unfold u; norm_num
        zlin
      have b3 := mul_le_mul_of_nonneg_left (show X.val ≤ (1 + u / 1000) * w by linarith)
        (show 0 ≤ 1 + 2 * u by have := u_nonneg; linarith)
      have b4 := mul_le_mul_of_nonneg_right (show (1 + 2 * u) * (1 + u / 1000) ≤ 1 + 3 * u by unfold u; norm_num) w0.le
      linarith
    have b5 := mul_le_mul_of_nonneg_left b1 u_nonneg
    have b6 : u * (1 + 3 * u) + u / 1000 ≤ 101 / 100 * u := by unfold u; norm_num
    have b7 := mul_le_mul_of_nonneg_right b6 w0.le
    have b2 : etaMin ≤ u / 1000 * w := by
      have := mul_le_mul_of_nonneg_left w1 (show 0 ≤ u / 1000 by have := u_nonneg; positivity)
      have : (2 : ℝ) ^ (-200 : ℤ) ≤ u / 1000 * (2 / 5) := by unfold u; norm_num
      zlin
    linarith
  have main : |N.val - (ee - w)| ≤ (2 : ℝ) ^ (-91 : ℤ) * |y.val| + 5 / 2 * etaMin + 9 * u ^ 2 * |N.val| := by
    have t1 := abs_add_le (N.val - (P.val - X.val)) ((P.val - ee) - (X.val - w))
    rw [show N.val - (P.val - X.val) + ((P.val - ee) - (X.val - w)) = N.val - (ee - w) by ring] at t1
    have t2 := tri_sub (P.val - ee) (X.val - w)
    rw [abs_of_nonneg (by linarith : 0 ≤ P.val), abs_of_nonneg (by linarith : 0 ≤ X.val)] at Nerr
    have a1 := mul_le_mul_of_nonneg_left (show P.val + X.val ≤ 5 by linarith) (show 0 ≤ 4 * u ^ 2 by positivity)
    have a2 := mul_le_mul_of_nonneg_left y34 (pos2 (-91)).le
    have a3 : 4 * u ^ 2 * 5 + (2 : ℝ) ^ (-94 : ℤ) ≤ (2 : ℝ) ^ (-91 : ℤ) * (34 / 100) := by unfold u; norm_num
    have a4 : 0 ≤ 9 * u ^ 2 * |N.val| := by positivity
    zlin
  refine ⟨(ee - w) / w, ?_, quot_core (abs_nonneg _) w1 h1 Xw main dq⟩
  have q : 1 + (ee - w) / w = Real.exp y.val / (1 + x.val) := by
    rw [sub_div, div_self w0.ne', add_sub_cancel, hee, hw, mul_div_mul_right _ _ (pos2 (-k)).ne']
  rw [q, Real.log_div (Real.exp_pos _).ne' (by linarith), Real.log_exp]

/-- `k = 0`: the numerator is `m - x`, without the 1. -/
private lemma log1p_plain (hE : TheoremE M) {x y : Float64Val} (fx : x.IsFin) (x1 : -1 < x.val) (fy : y.IsFin)
    (s : |y.val| ≤ 746) (k0 : (fc_E M (Pr.of y)).1 = 0) {d : Float64Val}
    (hd : d = M.div_rn (padd M (fc_E M (Pr.of y)).2 (Pr.of x.neg)).h (fc_sum M float64One x).h)
    (fd : d.IsFin) (small : |d.val| < 1 / 4) :
    ∃ δ : ℝ, y.val - Real.log (1 + x.val) = Real.log (1 + δ) ∧
      |d.val - δ| ≤ 4 * u * |d.val| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * |y.val| := by
  obtain ⟨mok, -, -, e2, e3, -⟩ := hE (Pr.of y) (Pr.ok_of fy) s
  have m1 := e2 k0
  rw [k0, Pr.val_of] at e3
  rw [Pr.val_of] at m1
  simp only [Int.cast_zero, zero_mul, sub_zero] at e3
  set m := (fc_E M (Pr.of y)).2
  subst hd
  rw [fc_sum_h] at fd small ⊢
  have fX := one_add_fin M fx
  have Xe := add_rn_rel_err M fX
  rw [val_float64One] at Xe
  have fN := div_rn_isFin_left M fd
  have Xne := div_rn_ne_zero M fN fX fd
  have dv := div_rn_val M fN fX fd
  have dq := abs_rn_sub_le M ((padd M m (Pr.of x.neg)).h.val / (M.add_rn float64One x).val)
  rw [← dv] at dq
  obtain ⟨-, -, Nok, Nerr⟩ := padd_of_fin (M := M) mok.small (Pr.ok_of (isFin_neg_iff.2 fx)).small fN
  rw [Pr.val_of, val_neg, abs_neg, ← sub_eq_add_neg] at Nerr
  set N := padd M m (Pr.of x.neg)
  set d := (M.div_rn N.h (M.add_rn float64One x)).val
  set Xh := (M.add_rn float64One x).val
  set w := 1 + x.val with hw
  set ee := Real.exp y.val with hee
  have w0 : 0 < w := by linarith
  have h1 := h_sub_val Nok.small
  have us := u_small
  have u0 := u_nonneg
  have η0 := etaMin_nonneg
  have η := eta_small
  have e200 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have e95 : (2 : ℝ) ^ (-95 : ℤ) ≤ 1 / 10 ^ 9 := by norm_num
  have uw := u_umul w0.le
  rw [abs_of_pos w0] at Xe
  have Xe' := abs_le.1 Xe
  have z2 : |ee - 1| ≤ 2 * |y.val| := Real.abs_exp_sub_one_le (by linarith)
  have y3 := abs_le.1 e3
  have elo : 65 / 100 ≤ ee := by have := Real.add_one_le_exp y.val; linarith
  have ehi : ee ≤ 16 / 10 := by
    have ex := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (show |y.val| ≤ 1 by linarith))).2
    have sq : y.val ^ 2 ≤ (35 / 100) ^ 2 := sq_le_sq' y3.1 y3.2
    linarith
  have z0 := abs_nonneg (ee - 1)
  have m2 : |m.val - (ee - 1)| ≤ 1 / 100 := by
    have h2 : |ee - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h3 := mul_le_mul_of_nonneg_right e95 z0
    zlin
  have m3 := abs_le.1 m2
  have u2 : 4 * u ^ 2 ≤ 1 / 10 ^ 6 := by unfold u; norm_num
  have r3 : |N.val - ((1 + m.val) - w)| ≤ (|1 + m.val| + |w| + 4) / 10 ^ 6 := by
    rw [show 1 + m.val - w = m.val - x.val by rw [hw]; ring]
    have a0 := mul_le_mul_of_nonneg_right u2 (add_nonneg (abs_nonneg m.val) (abs_nonneg x.val))
    have a1 := tri_sub (1 + m.val) 1
    have a2 := tri_sub w 1
    rw [show 1 + m.val - 1 = m.val by ring, abs_one] at a1
    rw [show w - 1 = x.val by rw [hw]; ring, abs_one] at a2
    linarith
  obtain ⟨w1, -⟩ := range_core (by linarith) (by linarith) (by linarith) Xne h1
    (by linarith : |Xh - w| ≤ 1 / 1000 * Xh) r3 dq small
  have main : |N.val - (ee - w)| ≤ (2 : ℝ) ^ (-91 : ℤ) * |y.val| + 5 / 2 * etaMin + 9 * u ^ 2 * |N.val| := by
    have t1 := abs_sub_le N.val (m.val - x.val) (ee - w)
    rw [show m.val - x.val - (ee - w) = m.val - (ee - 1) by rw [hw]; ring] at t1
    have a1 := tri_diff x.val m.val
    rw [abs_sub_comm x.val] at a1
    have a2 := tri_diff (m.val - x.val) N.val
    rw [abs_sub_comm (m.val - x.val)] at a2
    have M1 : |m.val| ≤ (1 + (2 : ℝ) ^ (-95 : ℤ)) * |ee - 1| + 2 * etaMin := by
      have := tri_diff m.val (ee - 1); linarith
    set S := |m.val| + |x.val| with hS
    have S0 : 0 ≤ S := by positivity
    have S1 : S ≤ 2 * |m.val| + |N.val| + 4 * u ^ 2 * S := by linarith
    have S2 : S ≤ (1 + 1 / 1000) * (2 * |m.val| + |N.val|) := by
      have := mul_le_mul_of_nonneg_right u2 S0; linarith
    have N0 := abs_nonneg N.val
    have b1 := mul_le_mul_of_nonneg_left S2 (show 0 ≤ 4 * u ^ 2 by positivity)
    have b2 : 0 ≤ u ^ 2 * |N.val| := by positivity
    have b3 := mul_le_mul_of_nonneg_left M1 (show 0 ≤ 9 * u ^ 2 by positivity)
    have b3' : 0 ≤ u ^ 2 * |m.val| := by positivity
    have b4 := mul_le_mul_of_nonneg_right (show 9 * u ^ 2 * (1 + (2 : ℝ) ^ (-95 : ℤ)) + (2 : ℝ) ^ (-95 : ℤ)
      ≤ (2 : ℝ) ^ (-92 : ℤ) by unfold u; norm_num) z0
    have b5 := mul_le_mul_of_nonneg_left z2 (pos2 (-92)).le
    have b6 : (2 : ℝ) ^ (-92 : ℤ) * (2 * |y.val|) = (2 : ℝ) ^ (-91 : ℤ) * |y.val| := by
      rw [← mul_assoc]; congr 1; norm_num
    rw [b6] at b5
    have b7 := mul_le_mul_of_nonneg_right (show 18 * u ^ 2 ≤ 1 / 2 by unfold u; norm_num) η0
    generalize (2 : ℝ) ^ (-95 : ℤ) = r95 at *
    generalize (2 : ℝ) ^ (-92 : ℤ) = r92 at *
    generalize (2 : ℝ) ^ (-91 : ℤ) * |y.val| = rY at *
    linarith
  refine ⟨(ee - w) / w, ?_, quot_core (abs_nonneg _) (by linarith) h1 ?_ main dq⟩
  · have q : 1 + (ee - w) / w = Real.exp y.val / (1 + x.val) := by
      rw [sub_div, div_self w0.ne', add_sub_cancel]
    rw [q, Real.log_div (Real.exp_pos _).ne' w0.ne', Real.log_exp]
  · have := mul_nonneg u0 w0.le; linarith

lemma negInf_of_lt {y : Float64Val} (h : ¬ y.IsFin ∧ y.lt float64Zero) : y = .negInf := by
  obtain ⟨h1, h2⟩ := h
  cases y with
  | finite z hz => exact absurd trivial h1
  | posInf => exact absurd h2 (by simp [Float64Val.lt])
  | negInf => rfl
  | nan => exact absurd h2 (nan_not_lt _)

theorem row_log1p (hE : TheoremE M) : RowLog1p M := by
  classical
  intro x y lim hl
  have mone := lit_n M (-1) (-1) (by norm_num) (by norm_num)
  unfold o_log1p
  by_cases c1 : x = .nan ∨ x.lt (lit M (-1))
  · simp only [if_pos c1]
    refine ⟨fun h => absurd h accept_not_pass, fun h fx => Or.inr ⟨?_, accept_nf h⟩⟩
    rcases c1 with c | c
    · rw [c] at fx; exact fx.elim
    · have := (lt_fin fx mone.1).1 c
      rwa [mone.2] at this
  simp only [if_neg c1]
  by_cases c2 : feq x (lit M (-1))
  · simp only [if_pos c2]
    refine ⟨fun h => absurd h accept_not_pass, fun h _ => Or.inl ⟨?_, negInf_of_lt (accept_nf h)⟩⟩
    rw [(feq_fin mone.1 c2).2, mone.2]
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
  have x1 : -1 < x.val := by
    push Not at c1
    have h1 : ¬ x.val < -1 := fun h => c1.2 ((lt_fin c3 mone.1).2 (by rwa [mone.2]))
    have h2 : x.val ≠ -1 := fun h => c2 (feq_of c3 mone.1 (by rw [mone.2, h]))
    exact lt_of_le_of_ne (not_lt.1 h1) h2.symm
  have p64 := fc_pow2_exact (M := M) (n := -64) (by norm_num) (by norm_num)
  by_cases c5 : x.abs.lt (fc_pow2 M (-64))
  · simp only [if_pos c5]
    rw [lt_fin (isFin_abs_iff.2 c3) p64.1, val_abs, p64.2] at c5
    by_cases c6 : feq x float64Zero
    · simp only [if_pos c6]
      refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
      obtain ⟨a, v⟩ := exactly_pass h
      have x0 := (feq_fin isFin_float64Zero c6).2
      have y0 := (feq_fin isFin_float64Zero a).2
      rw [val_float64Zero] at x0 y0
      refine ⟨c3, x1, c4, ?_⟩
      rw [v]
      exact claim_zero hl (by rw [y0, x0, add_zero, Real.log_one, sub_self, abs_zero]) (abs_nonneg _)
    simp only [if_neg c6]
    refine ⟨fun h => ?_, fun h => absurd h judge_not_nf⟩
    have x0 : x.val ≠ 0 := fun h0 => c6 (feq_of c3 isFin_float64Zero (by rwa [val_float64Zero]))
    obtain ⟨fn, ev, fv, v0, vl, -, q⟩ := vq hl (nonNegOrInf_abs _) (isFin_abs_iff.2 c3)
      (by rw [val_abs]; exact abs_pos.2 x0) h
    rw [val_abs, val_abs] at q
    refine ⟨c3, x1, c4, ?_⟩
    rw [ev]
    exact ⟨fv, v0, vl, log1p_tiny v0 c5.le q (sub_rn_rel_err M (isFin_abs_iff.1 fn))⟩
  simp only [if_neg c5]
  have x64 : (2 : ℝ) ^ (-64 : ℤ) ≤ |x.val| := by
    rw [lt_fin (isFin_abs_iff.2 c3) p64.1, val_abs, p64.2] at c5
    exact not_lt.1 c5
  have L746 := lit_n M 746 746 (by norm_num) (by norm_num)
  by_cases c6 : feq y float64Zero ∨ ¬ y.abs.le (lit M 746)
  · simp only [if_pos c6]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c6]
  push Not at c6
  refine ⟨fun h => ?_, fun h => absurd h judge_not_nf⟩
  have yb : |y.val| ≤ 746 := by
    have := (abs_le_fin L746.1 c6.2).2
    rwa [L746.2] at this
  have y0 : y.val ≠ 0 := fun h0 => c6.1 (feq_of c4 isFin_float64Zero (by rwa [val_float64Zero]))
  have quarter := lit_p M (1 / 4) (-2) (by norm_num) (by norm_num) (by norm_num)
  have fin_ : ∀ d : Float64Val, (d.IsFin → |d.val| < 1 / 4 → ∃ δ : ℝ, y.val - Real.log (1 + x.val) = Real.log (1 + δ) ∧
      |d.val - δ| ≤ 4 * u * |d.val| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * |y.val|) →
      ∀ _ : (judge (if d.abs.lt (lit M (1 / 4)) then M.div_rn d.abs y.abs else .posInf) lim).code = .pass,
      Claim (judge (if d.abs.lt (lit M (1 / 4)) then M.div_rn d.abs y.abs else .posInf) lim).v lim
        |y.val - Real.log (1 + x.val)| |Real.log (1 + x.val)| := by
    intro d hd h
    have c := judge_ite hl.fin h
    rw [if_pos c] at h ⊢
    obtain ⟨fn, ev, fv, v0, vl, -, q⟩ := vq hl (nonNegOrInf_abs _) (isFin_abs_iff.2 c4)
      (by rw [val_abs]; exact abs_pos.2 y0) h
    rw [val_abs, val_abs] at q
    rw [lt_fin fn quarter.1, val_abs, quarter.2] at c
    obtain ⟨δ, e, de⟩ := hd (isFin_abs_iff.1 fn) c
    rw [ev]
    exact ⟨fv, v0, vl, log_end66 v0 (vl.trans hl.near) q yb e de (log66 x1 x64)⟩
  refine ⟨c3, x1, c4, ?_⟩
  by_cases k0 : (fc_E M (Pr.of y)).1 = 0
  · simp only [if_pos k0] at h ⊢
    exact fin_ _ (fun fd sm => log1p_plain hE c3 x1 c4 yb k0 rfl fd sm) h
  · simp only [if_neg k0] at h ⊢
    exact fin_ _ (fun fd sm => log1p_scaled hE x1 c4 yb k0 rfl fd sm) h

/-! ### `pow`: the guess `y0` -/

private lemma padd_h_args {a b : Pr} (h : (padd M a b).h.IsFin) : a.h.IsFin ∧ b.h.IsFin := by
  rw [padd_eq, fc_sum_h] at h
  have h1 := (add_rn_isFin_args M h).1
  rw [fc_sum_h] at h1
  exact add_rn_isFin_args M h1

lemma pmul_h_args {a b : Pr} (h : (pmul M a b).h.IsFin) : a.h.IsFin ∧ b.h.IsFin := by
  rw [pmul_eq, fc_sum_h] at h
  have h1 := (add_rn_isFin_args M h).1
  rw [fc_prod_h] at h1
  exact mul_rn_isFin_args M h1

/-- From a finite result of `fc_E` back to its argument and to `kd`. -/
lemma E_back {x : Pr} (h : (fc_E M x).2.h.IsFin) :
    x.h.IsFin ∧ (rint M (M.mul_rn x.h (dbl M INV_LN2))).IsFin := by
  have h1 := (padd_h_args (padd_h_args (pmul_h_args h).1).1).1
  rw [fc_sum_h] at h1
  obtain ⟨f1, f2⟩ := add_rn_isFin_args M h1
  exact ⟨f1, (mul_rn_isFin_args M (isFin_neg_iff.1 f2)).1⟩

private lemma mp_bd {y : Float64Val} {a b c : ℤ} (fy : y.IsFin) (lo : -1022 ≤ c) (hi : c ≤ 0)
    (h : |y.val| ≤ (2 : ℝ) ^ a) (e : a + c ≤ b) (hb : -1074 ≤ b) :
    (M.mul_rn y (fc_pow2 M c)).IsFin ∧ |(M.mul_rn y (fc_pow2 M c)).val| ≤ (2 : ℝ) ^ b := by
  have f := mp_down (M := M) (by omega) hi fy
  refine ⟨f, ?_⟩
  rw [(mp_fin (by omega) (by omega) f).2]
  refine abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow hb) ?_
  rw [abs_mul, abs2]
  refine (mul_le_mul_of_nonneg_right h (pos2 c).le).trans ?_
  rw [mul2]; exact le2 e

/-- Scaling far down gives next to nothing, for every `n`. -/
private lemma ldexp_low {y : Float64Val} (fy : y.IsFin) {n : ℤ} (hn : n ≤ -1030) :
    |(fc_ldexp M y n).val| ≤ 1 / 4 := by
  have q : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
  have y0 : |y.val| ≤ (2 : ℝ) ^ (1024 : ℤ) := (abs_val_le_omegaMax fy).trans omegaMax_lt_two_zpow.le
  obtain ⟨f1, b1⟩ := mp_bd (M := M) (b := 55) (c := -969) fy (by norm_num) (by norm_num) y0 (by norm_num) (by norm_num)
  rw [← q]
  unfold fc_ldexp
  dsimp only
  rw [if_neg (show ¬ 1023 < n by omega), if_pos (show n < -1022 by omega)]
  by_cases c : n + 969 < -1022
  · rw [if_pos c]
    obtain ⟨f2, b2⟩ := mp_bd (M := M) (b := -2) (c := -969) f1 (by norm_num) (by norm_num) b1 (by norm_num) (by norm_num)
    exact (mp_bd (M := M) f2 (by split_ifs <;> omega) (by split_ifs <;> omega) b2 (by split_ifs <;> omega)
      (by norm_num)).2
  · rw [if_neg c]
    exact (mp_bd (M := M) f1 (by omega) (by omega) b1 (by omega) (by norm_num)).2

private lemma mp_up {y : Float64Val} {a b c : ℤ} (lo : 0 ≤ c) (hi : c ≤ 1023) (h : (2 : ℝ) ^ a ≤ y.val) (e : b ≤ a + c)
    (hb : -1074 ≤ b) (f : (M.mul_rn y (fc_pow2 M c)).IsFin) :
    (2 : ℝ) ^ b ≤ (M.mul_rn y (fc_pow2 M c)).val := by
  rw [(mp_fin (by omega) hi f).2, ← rn_of_unbounded M (isFloat64Unbounded_zpow hb)]
  refine rn_mono M ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (pos2 c).le)
  rw [mul2]; exact le2 e

/-- Scaling far up gives a large number, for every `n`. -/
private lemma ldexp_high {y : Float64Val} (h : (2 : ℝ) ^ (-1074 : ℤ) ≤ y.val) {n : ℤ} (hn : 1076 ≤ n)
    (f : (fc_ldexp M y n).IsFin) : 4 ≤ (fc_ldexp M y n).val := by
  have q : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  rw [← q]
  unfold fc_ldexp at f ⊢
  dsimp only at f ⊢
  rw [if_pos (show 1023 < n by omega)] at f ⊢
  by_cases c : 1023 < n - 1023
  · rw [if_pos c] at f ⊢
    have f2 := (mul_rn_isFin_args M f).1
    have f1 := (mul_rn_isFin_args M f2).1
    have b1 := mp_up (M := M) (b := -51) (by norm_num) (by norm_num) h (by norm_num) (by norm_num) f1
    have b2 := mp_up (M := M) (b := 2) (by norm_num) (by norm_num) b1 (by norm_num) (by norm_num) f2
    exact mp_up (by split_ifs <;> omega) (by split_ifs <;> omega) b2 (by split_ifs <;> omega) (by norm_num) f
  · rw [if_neg c] at f ⊢
    have f1 := (mul_rn_isFin_args M f).1
    have b1 := mp_up (M := M) (b := -51) (by norm_num) (by norm_num) h (by norm_num) (by norm_num) f1
    exact mp_up (by omega) (by omega) b1 (by omega) (by norm_num) f

private lemma inv_ln2 (M : ArithModel) : (dbl M INV_LN2).IsFin ∧ 14426 / 10000 ≤ (dbl M INV_LN2).val := by
  obtain ⟨f, v⟩ := dbl_exact (M := M) (q := INV_LN2) (by norm_num [INV_LN2]) (by norm_num [INV_LN2])
    (by norm_num [INV_LN2])
  refine ⟨f, ?_⟩
  rw [v]; norm_num [INV_LN2]

/-- `kd` for a guess beyond 746. -/
private lemma kd_large {y0 : Float64Val} (fk : (rint M (M.mul_rn y0 (dbl M INV_LN2))).IsFin) :
    (746 ≤ y0.val → 1076 ≤ toInt (rint M (M.mul_rn y0 (dbl M INV_LN2)))) ∧
    (y0.val ≤ -746 → toInt (rint M (M.mul_rn y0 (dbl M INV_LN2))) ≤ -1076) := by
  obtain ⟨-, c⟩ := inv_ln2 M
  have fq : (M.mul_rn y0 (dbl M INV_LN2)).IsFin := by
    cases h : M.mul_rn y0 (dbl M INV_LN2) with
    | finite v hv => trivial
    | posInf => rw [h] at fk; exact fk
    | negInf => rw [h] at fk; exact fk
    | nan => rw [h] at fk; exact fk
  have qv := mul_rn_val M fq
  obtain ⟨v, hv, e⟩ := exists_finite_of_isFin fq
  rw [e] at fk qv ⊢
  change v = _ at qv
  change (lit M (rintZ v : ℝ)).IsFin at fk
  have kv : (lit M (rintZ v : ℝ)).val = M.rn (rintZ v : ℝ) := roundRNVal_val M fk
  have near := abs_le.1 (abs_sub_rintZ_le v)
  have i1 := rn_of_unbounded M (isFloat64Unbounded_int (n := 1076) (by norm_num))
  have i2 := rn_of_unbounded M (isFloat64Unbounded_int (n := -1076) (by norm_num))
  change (746 ≤ y0.val → 1076 ≤ ⌊(lit M (rintZ v : ℝ)).val⌋) ∧ (y0.val ≤ -746 → ⌊(lit M (rintZ v : ℝ)).val⌋ ≤ -1076)
  rw [kv]
  constructor
  · intro h
    have h1 : ((1076 : ℤ) : ℝ) ≤ v := by
      rw [qv, ← i1]; refine rn_mono M ?_
      push_cast; nlinarith
    have h2 : (1075 : ℝ) < (rintZ v : ℝ) := by push_cast at h1; linarith
    have h3 : (1076 : ℤ) ≤ rintZ v := by
      have : (1075 : ℤ) < rintZ v := by exact_mod_cast h2
      omega
    rw [Int.le_floor, ← i1]
    exact rn_mono M (by exact_mod_cast h3)
  · intro h
    have h1 : v ≤ ((-1076 : ℤ) : ℝ) := by
      rw [qv, ← i2]; refine rn_mono M ?_
      push_cast; nlinarith
    have h2 : (rintZ v : ℝ) < (-1075 : ℝ) := by push_cast at h1; linarith
    have h3 : rintZ v ≤ (-1076 : ℤ) := by
      have : rintZ v < (-1075 : ℤ) := by exact_mod_cast h2
      omega
    have h4 : M.rn (rintZ v : ℝ) ≤ ((-1076 : ℤ) : ℝ) := by
      rw [← i2]; exact rn_mono M (by exact_mod_cast h3)
    have h5 := (Int.floor_le (M.rn (rintZ v : ℝ))).trans h4
    exact_mod_cast h5

/-- What a finite `delta_log` says: the guess is finite and below 746, for otherwise `xs` is not in `[1/2, 2]`. -/
lemma guess_range {x y0 : Float64Val} (fx : x.IsFin) (x0 : 0 < x.val) (h : (delta_log M x y0).IsFin) :
    y0.IsFin ∧ |y0.val| ≤ 746 := by
  unfold delta_log at h
  dsimp only at h
  by_cases c : (lit M (1 / 2)).le (fc_ldexp M x (-(fc_E M (Pr.of y0)).1)) ∧
      (fc_ldexp M x (-(fc_E M (Pr.of y0)).1)).le float64Two
  swap
  · rw [if_pos c] at h; exact h.elim
  rw [if_neg (not_not.2 c)] at h
  have half := lit_p M (1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num)
  have fxs := between half.1 isFin_float64Two c.1 c.2
  have lo := (le_fin half.1 fxs).1 c.1
  have hi := (le_fin fxs isFin_float64Two).1 c.2
  rw [half.2] at lo
  rw [val_float64Two] at hi
  obtain ⟨fy, fk⟩ := E_back (padd_h_args (div_rn_isFin_left M h)).1
  change y0.IsFin at fy
  obtain ⟨k1, k2⟩ := kd_large (M := M) (y0 := y0) fk
  change 746 ≤ y0.val → 1076 ≤ (fc_E M (Pr.of y0)).1 at k1
  change y0.val ≤ -746 → (fc_E M (Pr.of y0)).1 ≤ -1076 at k2
  refine ⟨fy, abs_le.2 ⟨?_, ?_⟩⟩
  · by_contra c1
    have := k2 (by linarith)
    have x1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ x.val := by
      by_contra c2
      exact x0.ne' (unb_eta (isFloat64Unbounded_val fx) (by rw [abs_of_pos x0]; exact not_le.1 c2))
    have := ldexp_high (M := M) x1 (by omega : 1076 ≤ -(fc_E M (Pr.of y0)).1) fxs
    linarith
  · by_contra c1
    have := k1 (by linarith)
    have := (abs_le.1 (ldexp_low (M := M) fx (by omega : -(fc_E M (Pr.of y0)).1 ≤ -1030))).2
    linarith

/-! ### `pow`: the corrected guess -/

private lemma log1p_cubic {δ : ℝ} (h : |δ| ≤ 1 / 2) : |Real.log (1 + δ) - (δ - δ ^ 2 / 2)| ≤ 2 * |δ| ^ 3 := by
  have b := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith) 2
  rw [abs_neg, sub_neg_eq_add] at b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at b
  norm_num at b
  rw [show Real.log (1 + δ) - (δ - δ ^ 2 / 2) = -δ + δ ^ 2 / 2 + Real.log (1 + δ) by ring]
  refine b.trans ?_
  have p := pow_nonneg (abs_nonneg δ) 3
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - |δ|) by linarith) p
  linarith

/-- `y0 - e` with `e` near `d - d²/2` is near the logarithm. `Y = |y0|`. -/
private lemma guess_real {y l δ d p h e : ℝ} (Y7 : |y| ≤ 746) (l54 : (2 : ℝ) ^ (-54 : ℤ) ≤ |l|)
    (hd : |d| ≤ (2 : ℝ) ^ (-44 : ℤ) * |y| + etaMin) (hδ : y - l = Real.log (1 + δ))
    (dδ : |d - δ| ≤ 4 * u * |d| + 8 * etaMin + (2 : ℝ) ^ (-88 : ℤ) * |y|)
    (hp : |p - d * d| ≤ u * |d * d| + etaMin / 2) (hh : |h - p / 2| ≤ u * |p / 2| + etaMin / 2)
    (he : |e - (d - h)| ≤ u * |d - h|) :
    |y - e - l| ≤ (2 : ℝ) ^ (-84 : ℤ) * |l| ∧ |l| ≤ 747 := by
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have η : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := le_trans eta_tiny (le2 (by norm_num))
  have e200 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 10 ^ 60 := by norm_num
  have e44 : (2 : ℝ) ^ (-44 : ℤ) ≤ 1 / 10 ^ 13 := by norm_num
  have e88 : (2 : ℝ) ^ (-88 : ℤ) ≤ 4 / 10 ^ 27 := by norm_num
  have η' := η.trans e200
  set Y := |y| with hY
  have Y0 : 0 ≤ Y := abs_nonneg _
  set D := |d| with hD
  have D0 : 0 ≤ D := abs_nonneg _
  have E0 := abs_nonneg (d - δ)
  have DY : D ≤ Y / 10 ^ 13 + etaMin := hd.trans (by have := mul_le_mul_of_nonneg_right e44 Y0; linarith)
  have Dn : D ≤ 1 / 10 ^ 10 := by linarith
  have eY := mul_le_mul_of_nonneg_right e88 Y0
  have uD := u_umul D0
  have En : |d - δ| ≤ D / 10 ^ 14 + 8 * etaMin + 4 * Y / 10 ^ 27 := by zlin
  have δD : |δ| ≤ D + |d - δ| := by have := tri_diff δ d; rw [abs_sub_comm δ] at this; linarith
  have δn : |δ| ≤ 1 / 10 ^ 9 := by linarith
  have cub := log1p_cubic (δ := δ) (by linarith)
  rw [← hδ] at cub
  -- the cubic term
  have c3 : 2 * |δ| ^ 3 ≤ 2 / 10 ^ 18 * |δ| := by
    have a1 : |δ| ^ 2 ≤ (1 / 10 ^ 9) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) δn 2
    have := mul_le_mul_of_nonneg_right a1 (abs_nonneg δ)
    calc 2 * |δ| ^ 3 = 2 * (|δ| ^ 2 * |δ|) := by ring
      _ ≤ _ := by linarith
  -- the square term
  have t2 : |(δ - δ ^ 2 / 2) - (d - d * d / 2)| ≤ 2 * |d - δ| := by
    rw [show (δ - δ ^ 2 / 2) - (d - d * d / 2) = -((d - δ) * (1 - (δ + d) / 2)) by ring, abs_neg, abs_mul]
    have a1 : |1 - (δ + d) / 2| ≤ 2 := by
      have b1 := abs_le.1 δn
      have b2 := abs_le.1 (show |d| ≤ 1 / 10 ^ 10 from Dn)
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left a1 E0
    linarith
  have dd : |d * d| ≤ D := by
    rw [abs_mul, ← hD]
    have := mul_le_mul_of_nonneg_left Dn D0
    linarith
  have dd0 := abs_nonneg (d * d)
  have udd := u_umul dd0
  have p1 : |p| ≤ 2 * D + etaMin := by have := tri_diff p (d * d); linarith
  have p2 : |p / 2| = |p| / 2 := by rw [abs_div, abs_two]
  rw [p2] at hh
  have p0 := abs_nonneg p
  have up := u_umul (show 0 ≤ |p| / 2 by linarith)
  have h1 : |h| ≤ 2 * D + 2 * etaMin := by have := tri_diff h (p / 2); rw [p2] at this; linarith
  have t3 : |d * d / 2 - h| ≤ 2 * D / 10 ^ 15 + 2 * etaMin := by
    have a1 := abs_sub_le (d * d / 2) (p / 2) h
    rw [abs_sub_comm (p / 2) h, show d * d / 2 - p / 2 = -((p - d * d) / 2) by ring, abs_neg, abs_div, abs_two] at a1
    linarith
  have t4 : |d - h - e| ≤ 3 * D / 10 ^ 15 + 2 * etaMin := by
    rw [abs_sub_comm]
    have a1 := tri_sub d h
    have a2 := u_umul (abs_nonneg (d - h))
    linarith
  have total : |(y - l) - e| ≤ 2 / 10 ^ 18 * |δ| + 2 * |d - δ| + 5 * D / 10 ^ 15 + 4 * etaMin := by
    have a2 := abs_add_le ((y - l) - (δ - δ ^ 2 / 2)) ((δ - δ ^ 2 / 2) - (d - d * d / 2))
    have a3 := abs_add_le (-(d * d / 2 - h)) (d - h - e)
    have a4 := abs_add_le (((y - l) - (δ - δ ^ 2 / 2)) + ((δ - δ ^ 2 / 2) - (d - d * d / 2)))
      (-(d * d / 2 - h) + (d - h - e))
    rw [abs_neg] at a3
    rw [show ((y - l) - (δ - δ ^ 2 / 2)) + ((δ - δ ^ 2 / 2) - (d - d * d / 2)) + (-(d * d / 2 - h) + (d - h - e))
      = (y - l) - e by ring] at a4
    linarith
  have yl : |y - l| ≤ 2 * |δ| := by
    have a1 := tri_diff (y - l) (δ - δ ^ 2 / 2)
    have a2 := tri_sub δ (δ ^ 2 / 2)
    have a3 : |δ ^ 2 / 2| ≤ |δ| / 10 ^ 9 := by
      rw [abs_div, abs_two, abs_pow, sq]
      have := mul_le_mul_of_nonneg_left δn (abs_nonneg δ)
      have := abs_nonneg δ
      linarith
    have := abs_nonneg δ
    linarith
  have L17 : (1 : ℝ) / 10 ^ 17 ≤ |l| := le_trans (by norm_num) l54
  have ηl : etaMin ≤ |l| / 10 ^ 43 := by linarith
  have YL : Y ≤ |l| + |y - l| := by have := tri_diff y l; linarith
  have e84 : (5 : ℝ) / 10 ^ 26 ≤ (2 : ℝ) ^ (-84 : ℤ) := by norm_num
  have L0 := abs_nonneg l
  have m84 := mul_le_mul_of_nonneg_right e84 L0
  constructor
  · rw [show y - e - l = (y - l) - e by ring]
    zlin
  · have := tri_diff l y
    rw [abs_sub_comm l] at this
    linarith

/-- The correction of a passed guess: `L` is near `log x`. -/
private lemma guess_ok (hE : TheoremE M) {x y0 : Float64Val} (fx : x.IsFin) (x0 : 0 < x.val) (x1 : x.val ≠ 1)
    (fy : y0.IsFin) (t : (delta_log M x y0).abs.le (M.mul_rn (fc_pow2 M (-45)) y0.abs)) :
    (fc_sum M y0 (M.sub_rn (delta_log M x y0)
      (M.div_rn (M.mul_rn (delta_log M x y0) (delta_log M x y0)) float64Two)).neg).Ok ∧
    |(fc_sum M y0 (M.sub_rn (delta_log M x y0)
      (M.div_rn (M.mul_rn (delta_log M x y0) (delta_log M x y0)) float64Two)).neg).val - Real.log x.val|
      ≤ (2 : ℝ) ^ (-84 : ℤ) * |Real.log x.val| ∧ |Real.log x.val| ≤ 747 := by
  have p45 := fc_pow2_exact (M := M) (n := -45) (by norm_num) (by norm_num)
  have fa : y0.abs.IsFin := isFin_abs_iff.2 fy
  have Y0 := abs_nonneg y0.val
  have e45 : (2 : ℝ) ^ (-45 : ℤ) ≤ 1 := by norm_num
  have fr : (M.mul_rn (fc_pow2 M (-45)) y0.abs).IsFin := by
    refine mul_fin p45.1 fa ?_
    rw [p45.2, val_abs, abs_mul, abs2, abs_abs]
    have := mul_le_mul_of_nonneg_right e45 Y0
    linarith [abs_val_le_omegaMax fy]
  obtain ⟨fd, db⟩ := abs_le_fin fr t
  obtain ⟨-, Y7⟩ := guess_range fx x0 fd
  obtain ⟨δ, e, de⟩ := delta_spec M hE fx x0 fy Y7 fd
  set d := delta_log M x y0
  have L54 := log_away (isFloat64Unbounded_val fx) x0 x1
  have hd : |d.val| ≤ (2 : ℝ) ^ (-44 : ℤ) * |y0.val| + etaMin := by
    have a1 := (abs_le.1 (mul_rn_abs_err M fr)).2
    rw [p45.2, val_abs, abs_of_nonneg (mul_nonneg (pos2 _).le Y0)] at a1
    have a2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-45 : ℤ) + u * (2 : ℝ) ^ (-45 : ℤ) ≤ (2 : ℝ) ^ (-44 : ℤ) by
      unfold u; norm_num) Y0
    have := etaMin_nonneg
    zlin
  have η0 := etaMin_nonneg
  have η1 := eta_le_one
  have us := u_small
  have u0 := u_nonneg
  have D1 : |d.val| ≤ 2 := by
    have := mul_le_mul_of_nonneg_left Y7 (pos2 (-44)).le
    have : (2 : ℝ) ^ (-44 : ℤ) * 746 ≤ 1 := by norm_num
    zlin
  have om : (1000 : ℝ) ≤ omegaMax := by have := big_le; have := one_le_big; linarith
  have dd : |d.val * d.val| ≤ 4 := by
    rw [abs_mul]; have := mul_le_mul D1 D1 (abs_nonneg _) (by norm_num); linarith
  have fp : (M.mul_rn d d).IsFin := mul_fin fd fd (by linarith)
  have pe := mul_rn_abs_err M fp
  have p5 : |(M.mul_rn d d).val| ≤ 6 := by
    have := tri_diff (M.mul_rn d d).val (d.val * d.val)
    have := u_umul (abs_nonneg (d.val * d.val))
    linarith
  have h3 : |(M.mul_rn d d).val / 2| ≤ 3 := by rw [abs_div, abs_two]; linarith
  have fh : (M.div_rn (M.mul_rn d d) float64Two).IsFin :=
    div_fin fp isFin_float64Two (by rw [val_float64Two]; norm_num) (by rw [val_float64Two]; linarith)
  have he := div_err (M := M) fp isFin_float64Two fh
  rw [val_float64Two] at he
  have h5 : |(M.div_rn (M.mul_rn d d) float64Two).val| ≤ 5 := by
    have := tri_diff (M.div_rn (M.mul_rn d d) float64Two).val ((M.mul_rn d d).val / 2)
    have := u_umul (abs_nonneg ((M.mul_rn d d).val / 2))
    linarith
  have s7 := tri_sub d.val (M.div_rn (M.mul_rn d d) float64Two).val
  have fe : (M.sub_rn d (M.div_rn (M.mul_rn d d) float64Two)).IsFin := sub_fin fd fh (by linarith)
  have ee := sub_rn_rel_err M fe
  have e8 : |(M.sub_rn d (M.div_rn (M.mul_rn d d) float64Two)).val| ≤ 8 := by
    have := tri_diff (M.sub_rn d (M.div_rn (M.mul_rn d d) float64Two)).val
      (d.val - (M.div_rn (M.mul_rn d d) float64Two).val)
    have := u_umul (abs_nonneg (d.val - (M.div_rn (M.mul_rn d d) float64Two).val))
    linarith
  obtain ⟨r1, r2⟩ := guess_real Y7 L54 hd e de pe he ee
  have s9 := tri_sub y0.val (M.sub_rn d (M.div_rn (M.mul_rn d d) float64Two)).val
  obtain ⟨ok, v⟩ := fc_sum_ok (M := M) fy (isFin_neg_iff.2 fe) (by rw [val_neg, ← sub_eq_add_neg]; linarith)
    (by rw [val_neg, abs_neg]; linarith)
  refine ⟨ok, ?_, r2⟩
  rw [v, val_neg, ← sub_eq_add_neg]
  exact r1

/-! ### `pow`: a guess that is not finite -/

private lemma padd_nan {a b : Pr} (h : a.h = .nan) : (padd M a b).h = .nan := by
  rw [padd_eq, fc_sum_h, fc_sum_h, h, add_rn_nan_left, add_rn_nan_left]

private lemma pmul_nan {a b : Pr} (h : a.h = .nan) : (pmul M a b).h = .nan := by
  rw [pmul_eq, fc_sum_h, fc_prod_h, h]
  have e : M.mul_rn .nan b.h = .nan := by rw [M.mul_rn_eq]; cases b.h <;> rfl
  rw [e, add_rn_nan_left]

private lemma inf_mul {c : Float64Val} (fc : c.IsFin) (c0 : 0 < c.val) :
    M.mul_rn .posInf c = .posInf ∧ M.mul_rn .negInf c = .negInf ∧ M.mul_rn .nan c = .nan := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fc
  change 0 < v at c0
  simp only [M.mul_rn_eq]
  refine ⟨?_, ?_, rfl⟩
  · change (if v = 0 then _ else if 0 < v then _ else _) = _
    rw [if_neg c0.ne', if_pos c0]
  · change (if v = 0 then _ else if 0 < v then _ else _) = _
    rw [if_neg c0.ne', if_pos c0]

/-- `fc_E` of a number that is not finite is not a number. -/
private lemma E_nan {y0 : Float64Val} (h : ¬ y0.IsFin) : (fc_E M (Pr.of y0)).2.h = .nan := by
  refine pmul_nan (padd_nan (padd_nan ?_))
  obtain ⟨f1, c1⟩ := inv_ln2 M
  obtain ⟨f2, v2⟩ := dbl_exact (M := M) (q := LN2_1) (by norm_num [LN2_1]) (by norm_num [LN2_1])
    (by norm_num [LN2_1])
  have c2 : 0 < (dbl M LN2_1).val := by rw [v2]; norm_num [LN2_1]
  obtain ⟨a1, a2, a3⟩ := inf_mul (M := M) f1 (by linarith)
  obtain ⟨b1, b2, b3⟩ := inf_mul (M := M) f2 c2
  rw [fc_sum_h]
  change M.add_rn y0 (M.mul_rn (rint M (M.mul_rn y0 (dbl M INV_LN2))) (dbl M LN2_1)).neg = .nan
  cases y0 with
  | finite v hv => exact absurd trivial h
  | posInf =>
    rw [a1]; change M.add_rn .posInf (M.mul_rn .posInf (dbl M LN2_1)).neg = .nan
    rw [b1, M.add_rn_eq]; rfl
  | negInf =>
    rw [a2]; change M.add_rn .negInf (M.mul_rn .negInf (dbl M LN2_1)).neg = .nan
    rw [b2, M.add_rn_eq]; rfl
  | nan => exact add_rn_nan_left M

/-- A guess that is not finite gives a logarithm that is not a number (or fails the test on `d`). -/
private lemma guess_nan {x y0 : Float64Val} (fx : x.IsFin) (x0 : 0 < x.val) (h : ¬ y0.IsFin) {r : Float64Val}
    (t : (delta_log M x y0).abs.le r) :
    (fc_sum M y0 (M.sub_rn (delta_log M x y0)
      (M.div_rn (M.mul_rn (delta_log M x y0) (delta_log M x y0)) float64Two)).neg).h = .nan := by
  have nf : ¬ (delta_log M x y0).IsFin := fun f => h (guess_range fx x0 f).1
  have cases_ : delta_log M x y0 = .posInf ∨ delta_log M x y0 = .nan := by
    unfold delta_log
    dsimp only
    split_ifs with c
    · right
      rw [padd_nan (E_nan h), M.div_rn_nan_left]
    · exact Or.inl rfl
  rcases cases_ with e | e
  · rw [e, fc_sum_h]
    have two : (0 : ℝ) < 2 := by norm_num
    have e1 : M.mul_rn .posInf .posInf = .posInf := by rw [M.mul_rn_eq]; rfl
    have e2 : M.div_rn .posInf float64Two = .posInf := by
      have := M.div_rn_posInf_fin_ne 2 isFloat64_two two.ne'
      rw [if_pos two] at this
      exact this
    have e3 : M.sub_rn .posInf .posInf = .nan := by rw [M.sub_rn_eq]; rfl
    rw [e1, e2, e3]
    exact add_rn_nan_right M
  · rw [e] at t
    cases r <;> exact t.elim

/-! ### `pow`: the product with the exponent -/

/-- A product `≤ 0` is not above 745, also if it overflows. -/
private lemma pmul_nonpos {L : Pr} {p : Float64Val} (ok : L.Ok) (fp : p.IsFin) (h : L.h.val * p.val ≤ 0)
    (t : (lit M 745).lt (pmul M L (Pr.of p)).h) : False := by
  have l745 := lit_n M 745 745 (by norm_num) (by norm_num)
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have η1 := eta_le_one
  have po := Pr.ok_of fp
  by_cases f : (pmul M L (Pr.of p)).h.IsFin
  · obtain ⟨-, -, zok, ze⟩ := pmul_of_fin (M := M) ok.small po.small f
    rw [lt_fin l745.1 f, l745.2] at t
    rw [Pr.val_of] at ze
    have a1 : L.val * p.val ≤ 0 := by
      have b1 : L.val * p.val = L.h.val * p.val + L.l.val * p.val := by unfold Pr.val; ring
      have b2 := mul_le_mul_of_nonneg_right ok.small (abs_nonneg p.val)
      rw [← abs_mul, mul_assoc, ← abs_mul, abs_of_nonpos h] at b2
      have b3 := le_abs_self (L.l.val * p.val)
      have b4 := u_umul (show 0 ≤ -(L.h.val * p.val) by linarith)
      linarith
    rw [abs_of_nonpos a1] at ze
    have a2 := (abs_le.1 ze).2
    have a3 := mul_le_mul_of_nonneg_right (show 8 * u ^ 2 ≤ 1 by unfold u; norm_num)
      (show 0 ≤ -(L.val * p.val) by linarith)
    have a4 := (abs_le.1 (h_sub_val zok.small)).2
    have a5 := u_umul (abs_nonneg (pmul M L (Pr.of p)).h.val)
    rw [abs_of_pos (by linarith)] at a4 a5
    linarith
  · rw [pmul_eq, fc_sum_h] at f t
    set ph := (fc_prod M L.h (Pr.of p).h).h with hph
    have e0 : ph = roundRNVal M.rn M.rn_mem (L.h.val * p.val) := by
      rw [hph, fc_prod_h]; exact mul_rn_finite M ok.fh fp
    by_cases fph : ph.IsFin
    · -- the second summand is finite, and the sum cannot overflow upwards
      obtain ⟨-, -, Pok, Pe, -⟩ := fc_prod_of_fin (M := M) fph
      have o1 := abs_val_le_omegaMax fph
      have om : (1000 : ℝ) ≤ omegaMax := by have := big_le; have := one_le_big; linarith
      have pv := mul_rn_abs_err M (show (M.mul_rn L.h p).IsFin by rw [hph, fc_prod_h] at fph; exact fph)
      have pv' : |ph.val - L.h.val * p.val| ≤ u * |L.h.val * p.val| + etaMin / 2 := by
        rw [hph, fc_prod_h]; exact pv
      have W0 := abs_nonneg (L.h.val * p.val)
      have W1 : |L.h.val * p.val| ≤ 2 * omegaMax := by
        have := tri_diff (L.h.val * p.val) ph.val
        rw [abs_sub_comm (L.h.val * p.val)] at this
        have := u_umul W0
        linarith
      have m0 : M.mul_rn L.h (Pr.of p).l = float64Zero := mul_rn_zero_right M ok.fh
      have lp : |L.l.val * p.val| ≤ omegaMax / 1000 := by
        have b2 := mul_le_mul_of_nonneg_right ok.small (abs_nonneg p.val)
        rw [← abs_mul, mul_assoc, ← abs_mul] at b2
        have := u_umul W0
        linarith
      have ff : (M.fma_rn L.l (Pr.of p).h (M.mul_rn L.h (Pr.of p).l)).IsFin := by
        rw [m0]
        refine fma_fin ok.fl fp isFin_float64Zero ?_
        change |L.l.val * p.val + float64Zero.val| ≤ _
        rw [val_float64Zero, add_zero]; linarith
      have fe := fma_err (M := M) ff
      rw [m0, val_float64Zero, add_zero] at fe
      change |_ - L.l.val * p.val| ≤ u * |L.l.val * p.val| + _ at fe
      rw [m0] at ff f t
      have fb := tri_diff (M.fma_rn L.l (Pr.of p).h float64Zero).val (L.l.val * p.val)
      have a6 := u_umul (abs_nonneg (L.l.val * p.val))
      have a7 := Pok.small
      have a8 := u_umul (abs_nonneg ph.val)
      change |(fc_prod M L.h (Pr.of p).h).l.val| ≤ u * |ph.val| at a7
      have ft : (M.add_rn (fc_prod M L.h (Pr.of p).h).l (M.fma_rn L.l (Pr.of p).h float64Zero)).IsFin := by
        refine add_fin Pok.fl ff ?_
        have := abs_add_le (fc_prod M L.h (Pr.of p).h).l.val (M.fma_rn L.l (Pr.of p).h float64Zero).val
        linarith
      set tt := M.add_rn (fc_prod M L.h (Pr.of p).h).l (M.fma_rn L.l (Pr.of p).h float64Zero)
      have ph0 : ph.val ≤ 0 := by
        rw [e0, roundRNVal_val M (by rw [← e0]; exact fph)]
        have := rn_mono M h
        rwa [rn_zero] at this
      rw [add_rn_finite M fph ft] at f t
      unfold roundRNVal at f t
      split_ifs at f t with c1 c2
      · exact f trivial
      · refine c1 (abs_rn_le_omegaMax M ?_)
        rw [abs_of_pos c2]
        linarith [le_abs_self tt.val, abs_val_le_omegaMax ft]
      · obtain ⟨v, hv, e⟩ := exists_finite_of_isFin l745.1
        rw [e] at t; exact t
    · have e1 : ph = .negInf := by
        rw [e0] at fph ⊢
        unfold roundRNVal at fph ⊢
        split_ifs at fph ⊢ with c1 c2
        · exact absurd trivial fph
        · linarith
        · rfl
      rw [e1, M.add_rn_eq] at t
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin l745.1
      rw [e] at t
      revert t
      generalize M.add_rn _ _ = w
      cases w <;> exact fun t => t

/-- A product above 745 comes from a large true product. -/
private lemma pow_over {L : Pr} {p : Float64Val} {l : ℝ} (ok : L.Ok) (hL : |L.val - l| ≤ (2 : ℝ) ^ (-84 : ℤ) * |l|)
    (fp : p.IsFin) (t : (lit M 745).lt (pmul M L (Pr.of p)).h) : 720 ≤ l * p.val := by
  have l745 := lit_n M 745 745 (by norm_num) (by norm_num)
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have η1 := eta_le_one
  have pos : 0 < L.h.val * p.val := by
    by_contra c
    exact pmul_nonpos ok fp (not_lt.1 c) t
  have a1 : |L.val * p.val - L.h.val * p.val| ≤ L.h.val * p.val / 10 ^ 15 := by
    have b1 : L.val * p.val - L.h.val * p.val = L.l.val * p.val := by unfold Pr.val; ring
    have b2 := mul_le_mul_of_nonneg_right ok.small (abs_nonneg p.val)
    rw [← abs_mul, mul_assoc, ← abs_mul, abs_of_pos pos] at b2
    rw [b1]; exact b2.trans (u_umul pos.le)
  have a1' := abs_le.1 a1
  have big740 : 740 ≤ L.val * p.val := by
    by_cases c : |L.h.val * p.val| ≤ big
    · obtain ⟨zok, ze⟩ := pmul_ok (M := M) ok (Pr.ok_of fp) c
      rw [lt_fin l745.1 zok.fh, l745.2] at t
      rw [Pr.val_of, abs_of_pos (by linarith : 0 < L.val * p.val)] at ze
      have a4 := (abs_le.1 (h_sub_val zok.small)).2
      have a5 := u_umul (abs_nonneg (pmul M L (Pr.of p)).h.val)
      rw [abs_of_pos (by linarith)] at a4 a5
      have a6 := (abs_le.1 ze).2
      have a7 := mul_le_mul_of_nonneg_right (show 8 * u ^ 2 ≤ 1 / 10 ^ 6 by unfold u; norm_num)
        (show 0 ≤ L.val * p.val by linarith)
      by_contra c2
      linarith
    · rw [abs_of_pos pos] at c
      have : (2 : ℝ) ^ (10 : ℤ) ≤ big := le2 (by norm_num)
      have : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
      linarith
  have b := mul_le_mul_of_nonneg_right hL (abs_nonneg p.val)
  rw [← abs_mul, mul_assoc, ← abs_mul, sub_mul] at b
  have b2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-84 : ℤ) ≤ 1 / 1000 by norm_num) (abs_nonneg (l * p.val))
  have b3 := abs_le.1 (b.trans b2)
  by_contra c
  by_cases c3 : 0 ≤ l * p.val
  · rw [abs_of_nonneg c3] at b3; linarith
  · rw [abs_of_neg (not_le.1 c3)] at b3; linarith

/-- The reference of `pow` for a product of at most 745. -/
private lemma pow_facts (hE : TheoremE M) {L : Pr} {p : Float64Val} {l : ℝ} (ok : L.Ok)
    (hL : |L.val - l| ≤ (2 : ℝ) ^ (-84 : ℤ) * |l|) (c : (pmul M L (Pr.of p)).h.abs.le (lit M 745)) :
    (onePlus M (fc_E M (pmul M L (Pr.of p))).2).Ok ∧ |(fc_E M (pmul M L (Pr.of p))).1| ≤ 1077 ∧
    |(onePlus M (fc_E M (pmul M L (Pr.of p))).2).val
      - Real.exp (l * p.val) * (2 : ℝ) ^ (-(fc_E M (pmul M L (Pr.of p))).1)| ≤ (2 : ℝ) ^ (-71 : ℤ) ∧
    59 / 100 ≤ Real.exp (l * p.val) * (2 : ℝ) ^ (-(fc_E M (pmul M L (Pr.of p))).1) ∧
    Real.exp (l * p.val) * (2 : ℝ) ^ (-(fc_E M (pmul M L (Pr.of p))).1) ≤ 17 / 10 := by
  have l745 := lit_n M 745 745 (by norm_num) (by norm_num)
  obtain ⟨fz, zb⟩ := abs_le_fin l745.1 c
  rw [l745.2] at zb
  obtain ⟨-, pof, zok, ze⟩ := pmul_of_fin (M := M) ok.small (by
    change |float64Zero.val| ≤ _
    rw [val_float64Zero, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)) fz
  rw [Pr.val_of] at ze
  obtain ⟨Pok, hk, e, lo, hi⟩ := E_facts hE zok (by linarith)
  set z := pmul M L (Pr.of p)
  set k := (fc_E M z).1
  set P := onePlus M (fc_E M z).2
  have us := u_small
  have η : etaMin ≤ (2 : ℝ) ^ (-200 : ℤ) := le_trans eta_tiny (le2 (by norm_num))
  have η1 := eta_le_one
  have zv : |z.val| ≤ 746 := by
    have := val_le zok.small
    have := u_umul (abs_nonneg z.h.val)
    linarith
  have W0 := abs_nonneg (L.val * p.val)
  have W : |L.val * p.val| ≤ 750 := by
    have a1 := tri_diff (L.val * p.val) z.val
    rw [abs_sub_comm (L.val * p.val)] at a1
    have a7 := mul_le_mul_of_nonneg_right (show 8 * u ^ 2 ≤ 1 / 10 ^ 6 by unfold u; norm_num) W0
    linarith
  have b := mul_le_mul_of_nonneg_right hL (abs_nonneg p.val)
  rw [← abs_mul, mul_assoc, ← abs_mul, sub_mul] at b
  have V0 := abs_nonneg (l * p.val)
  have V : |l * p.val| ≤ 760 := by
    have a1 := tri_diff (l * p.val) (L.val * p.val)
    rw [abs_sub_comm (l * p.val)] at a1
    have b2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-84 : ℤ) ≤ 1 / 1000 by norm_num) V0
    zlin
  have ε : |l * p.val - z.val| ≤ (2 : ℝ) ^ (-73 : ℤ) := by
    have a1 := abs_sub_le z.val (L.val * p.val) (l * p.val)
    rw [abs_sub_comm (l * p.val)]
    have a2 := mul_le_mul_of_nonneg_left W (show 0 ≤ 8 * u ^ 2 by positivity)
    have a3 := mul_le_mul_of_nonneg_left V (pos2 (-84)).le
    have a4 : 8 * u ^ 2 * 750 + (2 : ℝ) ^ (-84 : ℤ) * 760 + 2 * (2 : ℝ) ^ (-200 : ℤ) ≤ (2 : ℝ) ^ (-73 : ℤ) := by
      unfold u; norm_num
    zlin
  set r := l * p.val - z.val with hr
  have e73 : (2 : ℝ) ^ (-73 : ℤ) ≤ 1 / 1000 := by norm_num
  have x1 := Real.abs_exp_sub_one_le (x := r) (by zlin)
  set a := Real.exp z.val * (2 : ℝ) ^ (-k) with ha
  have eb : Real.exp (l * p.val) * (2 : ℝ) ^ (-k) = a * Real.exp r := by
    rw [ha, show l * p.val = z.val + r by rw [hr]; ring, Real.exp_add]; ring
  rw [eb]
  have a0 : 0 ≤ a := by linarith
  have d1 : |a - a * Real.exp r| ≤ 16 / 10 * (2 * (2 : ℝ) ^ (-73 : ℤ)) := by
    rw [show a - a * Real.exp r = -(a * (Real.exp r - 1)) by ring, abs_neg, abs_mul, abs_of_nonneg a0]
    exact mul_le_mul hi (x1.trans (by linarith)) (abs_nonneg _) (by norm_num)
  have n1 : 16 / 10 * (2 * (2 : ℝ) ^ (-73 : ℤ)) + (2 : ℝ) ^ (-94 : ℤ) ≤ (2 : ℝ) ^ (-71 : ℤ) := by norm_num
  have n2 : 16 / 10 * (2 * (2 : ℝ) ^ (-73 : ℤ)) ≤ 1 / 100 := by norm_num
  have d2 := abs_le.1 (d1.trans n2)
  refine ⟨Pok, hk, ?_, by linarith, by linarith⟩
  have := abs_sub_le P.val a (a * Real.exp r)
  zlin

/-! ### `pow`: the sign -/

private lemma isFloat64_int53 {n : ℤ} (h : |n| ≤ 2 ^ 53) : IsFloat64 (n : ℝ) := by
  by_cases c : |n| ≤ 2 ^ 53 - 1
  · exact isFloat64_int c
  have e : |n| = 2 ^ 53 := by omega
  have p := isFloat64_zpow (e := 53) (by norm_num) (by norm_num)
  have q : (2 : ℝ) ^ (53 : ℤ) = ((2 ^ 53 : ℤ) : ℝ) := by push_cast; norm_num
  rw [q] at p
  rcases (abs_eq (by norm_num)).1 e with e | e
  · rw [e]; exact p
  · rw [e, Int.cast_neg]; exact isFloat64_neg p

/-- The test on the exponent of a negative `x`: it is a whole number below `2^53`. -/
private lemma exponent_int {p : Float64Val} (fp : p.IsFin) (h : feq p (rint M p)) (b : |p.val| < (2 : ℝ) ^ (53 : ℤ)) :
    ∃ n : ℤ, p.val = n ∧ |n| ≤ 2 ^ 53 - 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fp
  have h2 := (feq_fin fp (show feq (rint M (.finite v hv)) (.finite v hv) from ⟨h.2, h.1⟩)).2
  change (lit M (rintZ v : ℝ)).val = v at h2
  change |v| < _ at b
  change ∃ n : ℤ, v = n ∧ _
  have near := abs_sub_rintZ_le v
  have e53 : (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 := by norm_num
  rw [e53] at b
  have i1 : |rintZ v| ≤ 2 ^ 53 := by
    have h1 : |(rintZ v : ℝ)| < 2 ^ 53 + 1 := by
      have := tri_diff (rintZ v : ℝ) v
      rw [abs_sub_comm] at this; linarith
    have h2 : |rintZ v| < 2 ^ 53 + 1 := by exact_mod_cast h1
    omega
  rw [(lit_exact (M := M) (isFloat64_int53 i1)).2] at h2
  refine ⟨rintZ v, h2.symm, ?_⟩
  rw [← h2] at b
  have : |rintZ v| < 2 ^ 53 := by exact_mod_cast b
  omega

/-- The kernel's test for an odd exponent. -/
private lemma odd_test {p : Float64Val} (fp : p.IsFin) {n : ℤ} (hn : p.val = n) (b : |n| ≤ 2 ^ 53 - 1) :
    feq (M.sub_rn p (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2)))))) float64Zero ↔ Even n := by
  have half := lit_p M (1 / 2) (-1) (by norm_num) (by norm_num) (by norm_num)
  have e1 : p.val * (lit M (1 / 2)).val = (n : ℝ) * (2 : ℝ) ^ (-1 : ℤ) := by rw [hn, half.2]; norm_num
  have f1 : IsFloat64 (p.val * (lit M (1 / 2)).val) := by
    rw [e1]; exact isFloat64_dyadic b (by norm_num) (by norm_num)
  have m1 := mul_rn_of_exact M fp half.1 f1
  have fh : (M.mul_rn p (lit M (1 / 2))).IsFin := by rw [m1]; trivial
  have hv : (M.mul_rn p (lit M (1 / 2))).val = (n : ℝ) / 2 := by
    rw [m1]; change p.val * (lit M (1 / 2)).val = _
    rw [hn, half.2]; ring
  have nr : |(n : ℝ)| ≤ 2 ^ 53 - 1 := by exact_mod_cast b
  obtain ⟨fr, rv, -, near⟩ := rint_spec (M := M) fh (by rw [hv, abs_div, abs_two]; linarith)
  set j := toInt (rint M (M.mul_rn p (lit M (1 / 2))))
  rw [hv] at near
  have n1 := abs_le.1 near
  have jr : |(j : ℝ)| ≤ 2 ^ 52 := by
    have := abs_le.1 nr
    rw [abs_le]; constructor <;> linarith
  have jb : |j| ≤ 2 ^ 52 := by exact_mod_cast jr
  have e2 : float64Two.val * (rint M (M.mul_rn p (lit M (1 / 2)))).val = (j : ℝ) * (2 : ℝ) ^ (1 : ℤ) := by
    rw [rv, val_float64Two]; norm_num; ring
  have f2 : IsFloat64 (float64Two.val * (rint M (M.mul_rn p (lit M (1 / 2)))).val) := by
    rw [e2]; exact isFloat64_dyadic (by omega) (by norm_num) (by norm_num)
  have m2 := mul_rn_of_exact M isFin_float64Two fr f2
  have ft : (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2))))).IsFin := by rw [m2]; trivial
  have tv : (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2))))).val = ((2 * j : ℤ) : ℝ) := by
    rw [m2]; change float64Two.val * _ = _
    rw [rv, val_float64Two]; push_cast; ring
  have d1 : |n - 2 * j| ≤ 1 := by
    have : |((n - 2 * j : ℤ) : ℝ)| ≤ 1 := by push_cast; rw [abs_le]; constructor <;> linarith
    exact_mod_cast this
  have dv : p.val - (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2))))).val = ((n - 2 * j : ℤ) : ℝ) := by
    rw [tv, hn]; push_cast; ring
  have F : IsFloat64 ((n - 2 * j : ℤ) : ℝ) := isFloat64_int (by omega)
  have fs : (M.sub_rn p (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2)))))).IsFin :=
    sub_fin fp ft (by rw [dv]; exact F.2)
  have sv : (M.sub_rn p (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2)))))).val = ((n - 2 * j : ℤ) : ℝ) := by
    rw [sub_rn_val M fs, dv, rn_of_isFloat64 M F]
  rw [feq_zero_iff]
  constructor
  · rintro ⟨-, h⟩
    rw [sv] at h
    have : n - 2 * j = 0 := by exact_mod_cast h
    exact ⟨j, by omega⟩
  · rintro ⟨i, hi⟩
    refine ⟨fs, ?_⟩
    rw [sv]
    have := abs_le.1 d1
    have : n - 2 * j = 0 := by omega
    rw [this, Int.cast_zero]

/-- A product with `1` or `-1`. -/
private lemma mul_sign {y s : Float64Val} (fs : s.IsFin) (h : s.val = 1 ∨ s.val = -1) :
    ((M.mul_rn y s).IsFin → y.IsFin ∧ (M.mul_rn y s).val = s.val * y.val) ∧
    (M.mul_rn y s = .posInf → (s.val = 1 → y = .posInf) ∧ (s.val = -1 → y = .negInf)) := by
  have ex : y.IsFin → IsFloat64 (y.val * s.val) := by
    intro fy
    rcases h with h | h
    · rw [h, mul_one]; exact isFloat64_val fy
    · rw [h, mul_neg_one]; exact isFloat64_neg (isFloat64_val fy)
  refine ⟨fun f => ?_, fun e => ?_⟩
  · have fy := (mul_rn_isFin_args M f).1
    refine ⟨fy, ?_⟩
    rw [mul_rn_of_exact M fy fs (ex fy)]
    change y.val * s.val = _
    ring
  · by_cases fy : y.IsFin
    · rw [mul_rn_of_exact M fy fs (ex fy)] at e; cases e
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fs
    change (v = 1 → _) ∧ (v = -1 → _)
    change v = 1 ∨ v = -1 at h
    rw [M.mul_rn_eq] at e
    cases y with
    | finite z hz => exact absurd trivial fy
    | nan => cases e
    | posInf =>
      refine ⟨fun _ => rfl, fun h1 => ?_⟩
      subst h1
      change (if (-1 : ℝ) = 0 then _ else if (0 : ℝ) < -1 then _ else _) = _ at e
      rw [if_neg (by norm_num), if_neg (by norm_num)] at e; cases e
    | negInf =>
      refine ⟨fun h1 => ?_, fun _ => rfl⟩
      subst h1
      change (if (1 : ℝ) = 0 then _ else if (0 : ℝ) < 1 then _ else _) = _ at e
      rw [if_neg (by norm_num), if_pos (by norm_num)] at e; cases e

/-! ### `pow`: the row -/

open Classical in
/-- Everything after the choice of `ax` and `sign`: `x^p = sign * ax^p`. -/
private lemma pow_main (hE : TheoremE M) {ax p y y0 lim sg : Float64Val} (hl : Lim lim) (fx : ax.IsFin) (x0 : 0 < ax.val)
    (fp : p.IsFin) (fs : sg.IsFin) (hs : sg.val = 1 ∨ sg.val = -1) {L : Pr}
    (hL : L = if feq ax float64One then ⟨float64Zero, float64Zero⟩ else
      fc_sum M y0 (M.sub_rn (delta_log M ax y0)
        (M.div_rn (M.mul_rn (delta_log M ax y0) (delta_log M ax y0)) float64Two)).neg)
    (g : ¬ (¬ feq ax float64One ∧ ¬ (delta_log M ax y0).abs.le (M.mul_rn (fc_pow2 M (-45)) y0.abs)))
    {T : ℝ} (hT : T = sg.val * ax.val ^ p.val) {r : Res}
    (hr : r = if ¬ (pmul M L (Pr.of p)).h.abs.le (lit M 745) then
        (if (lit M 745).lt (pmul M L (Pr.of p)).h ∧ M.mul_rn y sg = .posInf then accept M True else open_)
      else against M (M.mul_rn y sg) (fc_E M (pmul M L (Pr.of p))).1
        (onePlus M (fc_E M (pmul M L (Pr.of p))).2) lim) :
    (r.code = .pass → y.IsFin ∧ Claim r.v lim |y.val - T| |T|) ∧
    (r.code = .notFinite → y.abs = .posInf ∧
      (Huge |T| ∧ (0 < T → y = .posInf) ∧ (T < 0 → y = .negInf))) := by
  -- the logarithm, or a pair that is not a number
  have key : (L.Ok ∧ |L.val - Real.log ax.val| ≤ (2 : ℝ) ^ (-84 : ℤ) * |Real.log ax.val|) ∨ L.h = .nan := by
    by_cases c : feq ax float64One
    · left
      rw [if_pos c] at hL
      have x1 := (feq_fin isFin_float64One c).2
      rw [val_float64One] at x1
      have v0 : L.val = 0 := by rw [hL]; change float64Zero.val + float64Zero.val = 0; rw [val_float64Zero]; ring
      refine ⟨by rw [hL]; exact Pr.ok_of isFin_float64Zero, ?_⟩
      rw [v0, x1, Real.log_one]; norm_num
    · rw [if_neg c] at hL
      have t : (delta_log M ax y0).abs.le (M.mul_rn (fc_pow2 M (-45)) y0.abs) := by
        by_contra c2; exact g ⟨c, c2⟩
      have x1 : ax.val ≠ 1 := fun h => c (feq_of fx isFin_float64One (by rwa [val_float64One]))
      by_cases fy : y0.IsFin
      · obtain ⟨a, b, -⟩ := guess_ok hE fx x0 x1 fy t
        left; rw [hL]; exact ⟨a, b⟩
      · right; rw [hL]; exact guess_nan fx x0 fy t
  set t := ax.val ^ p.val with ht
  have te : t = Real.exp (Real.log ax.val * p.val) := by rw [ht, Real.rpow_def_of_pos x0]
  have t0 : 0 < t := by rw [te]; exact Real.exp_pos _
  have Ta : |T| = t := by
    rw [hT, abs_mul, abs_of_pos t0]
    rcases hs with h | h <;> rw [h] <;> norm_num
  -- what a value `+∞` of `y * sign` says
  have inf_ : M.mul_rn y sg = .posInf → y.abs = .posInf ∧ (0 < T → y = .posInf) ∧ (T < 0 → y = .negInf) := by
    intro e
    obtain ⟨a, b⟩ := (mul_sign (M := M) fs hs).2 e
    rcases hs with h | h
    · have hy := a h
      refine ⟨by rw [hy]; rfl, fun _ => hy, fun c => ?_⟩
      rw [hT, h, one_mul] at c; exact absurd c (not_lt.2 t0.le)
    · have hy := b h
      refine ⟨by rw [hy]; rfl, fun c => ?_, fun _ => hy⟩
      rw [hT, h] at c; linarith
  have nan1 : ∀ w : Float64Val, ¬ w.lt .nan := by intro w; cases w <;> exact fun h => h
  by_cases c : ¬ (pmul M L (Pr.of p)).h.abs.le (lit M 745)
  · rw [if_pos c] at hr
    by_cases c2 : (lit M 745).lt (pmul M L (Pr.of p)).h ∧ M.mul_rn y sg = .posInf
    · rw [if_pos c2] at hr
      refine ⟨fun h => by rw [hr] at h; exact absurd h accept_not_pass, fun _ => ?_⟩
      obtain ⟨i1, i2, i3⟩ := inf_ c2.2
      refine ⟨i1, ?_, i2, i3⟩
      rcases key with ⟨ok, e⟩ | e
      · have := pow_over ok e fp c2.1
        rw [Ta, te]
        exact huge_le ((le2 (by norm_num)).trans (huge_exp this))
      · have h := c2.1
        rw [pmul_nan e] at h
        exact absurd h (nan1 _)
    · rw [if_neg c2] at hr
      exact ⟨fun h => (by rw [hr] at h; cases h), fun h => (by rw [hr] at h; cases h)⟩
  rw [if_neg c] at hr
  push Not at c
  rcases key with ⟨ok, e⟩ | e
  swap
  · rw [pmul_nan e] at c
    exfalso
    revert c
    generalize lit M 745 = w
    cases w <;> exact fun h => h
  obtain ⟨Pok, hk, eP, lo, hi⟩ := pow_facts hE ok e c
  rw [← te] at eP lo hi
  set k := (fc_E M (pmul M L (Pr.of p))).1
  set P := onePlus M (fc_E M (pmul M L (Pr.of p))).2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hr] at h ⊢
    have rr := rel68 eP (by norm_num) (le_trans (by norm_num) lo)
    obtain ⟨f, cl⟩ := against_pass (M := M) (t := t) hl Pok.isFin Pok.small (hk.trans (by norm_num)) rr.1 rr.2 h
    obtain ⟨fy, v⟩ := (mul_sign (M := M) fs hs).1 f
    refine ⟨fy, ?_⟩
    have d : |y.val - T| = |(M.mul_rn y sg).val - t| := by
      rw [v, hT]
      rcases hs with h | h <;> rw [h]
      · rw [one_mul, one_mul]
      · rw [← abs_neg]; congr 1; ring
    rw [d, Ta]
    rwa [abs_of_pos t0] at cl
  · rw [hr] at h
    obtain ⟨-, a1, a2, a3⟩ := against_nf h
    have e71 : (2 : ℝ) ^ (-71 : ℤ) ≤ 1 / 100 := by norm_num
    obtain ⟨b1, b2⟩ := abs_le.1 eP
    set w := t * (2 : ℝ) ^ (-k) with hw
    have Pv : 1 / 2 ≤ P.val := by zlin
    have Pa : |P.val| = P.val := abs_of_pos (by linarith)
    have us := u_small
    have Ph : 0 < P.h.val := by
      have h1 := (abs_le.1 (h_sub_val Pok.small)).1
      have h2 := u_umul (abs_nonneg P.h.val)
      by_contra c
      push Not at c
      rw [abs_of_nonpos c] at h1 h2
      linarith
    have s0 := posInf_of a1 (a2.2 ((lt_fin isFin_float64Zero Pok.fh).2 (by rwa [val_float64Zero])))
    obtain ⟨i1, i2, i3⟩ := inf_ s0
    refine ⟨i1, ?_, i2, i3⟩
    rw [Ta]
    have ha : P.h.abs.val = P.h.val := by rw [val_abs, abs_of_pos Ph]
    have h1 := h_le Pok.small
    rw [abs_of_pos Ph, Pa] at h1
    have Ph2 : P.h.val ≤ 3 := by
      have := u_umul (show 0 ≤ P.val by linarith)
      zlin
    have H := above_huge a3 (isFin_abs_iff.2 Pok.fh) (by rw [ha]; exact Ph.le) (by rw [ha]; linarith)
      (le_trans (le_abs_self k) (hk.trans (by norm_num)))
    rw [ha] at H
    refine huge_from (w := w) (k := k) H ?_ ?_
    · have h2 : P.val ≤ w * (1 + (2 : ℝ) ^ (-70 : ℤ)) := by
        have a1 : (2 : ℝ) ^ (-71 : ℤ) = 1 / 2 * (2 : ℝ) ^ (-70 : ℤ) := by norm_num
        have a2 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ w by linarith) (pos2 (-70)).le
        zlin
      have h3 : (1 + 2 * u) * (1 + (2 : ℝ) ^ (-70 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 2 * u by have := u_nonneg; linarith)
      have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ w by linarith)
      zlin
    · rw [hw, mul_assoc, mul2, show -k + k = 0 by ring, zpow_zero, mul_one]

theorem row_pow (hE : TheoremE M) : RowPow M := by
  classical
  intro x p y y0 lim hl
  have one_ : ∀ {v : Float64Val}, feq v float64One → v.val = 1 := fun h => by
    rw [(feq_fin isFin_float64One h).2, val_float64One]
  have zero_ : ∀ {v : Float64Val}, feq v float64Zero → v.val = 0 := fun h => (feq_zero_iff.1 h).2
  unfold o_pow
  by_cases c1 : feq p float64Zero ∨ feq x float64One
  · simp only [if_pos c1]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨a, v⟩ := exactly_pass h
    have T1 : x.val ^ p.val = 1 := by
      rcases c1 with c | c
      · rw [zero_ c, Real.rpow_zero]
      · rw [one_ c, Real.one_rpow]
    refine ⟨(feq_fin isFin_float64One a).1, fun hx => ?_, ?_⟩
    · rcases c1 with c | c
      · exact ⟨0, by rw [zero_ c, Int.cast_zero]⟩
      · rw [one_ c] at hx; norm_num at hx
    · rw [v]
      exact claim_zero hl (by rw [T1, one_ a, sub_self, abs_zero]) (abs_nonneg _)
  simp only [if_neg c1]
  push Not at c1
  by_cases c2 : x = .nan ∨ p = .nan
  · simp only [if_pos c2]
    refine ⟨fun h => absurd h accept_not_pass, fun _ fx fp => ?_⟩
    rcases c2 with c | c
    · rw [c] at fx; exact fx.elim
    · rw [c] at fp; exact fp.elim
  simp only [if_neg c2]
  by_cases c3 : ¬ x.IsFin ∨ ¬ p.IsFin
  · simp only [if_pos c3]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c3]
  push Not at c3
  obtain ⟨fx, fp⟩ := c3
  have p0 : p.val ≠ 0 := fun h => c1.1 (feq_zero_iff.2 ⟨fp, h⟩)
  by_cases c4 : feq x float64Zero
  · simp only [if_pos c4]
    have x0 := zero_ c4
    by_cases c5 : float64Zero.lt p
    · simp only [if_pos c5]
      refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
      obtain ⟨a, v⟩ := exactly_pass h
      refine ⟨(feq_zero_iff.1 a).1, fun hx => absurd hx (by rw [x0]; exact lt_irrefl _), ?_⟩
      rw [v]
      exact claim_zero hl (by rw [x0, zero_ a, Real.zero_rpow p0, sub_self, abs_zero]) (abs_nonneg _)
    · simp only [if_neg c5]
      refine ⟨fun h => absurd h accept_not_pass, fun h _ _ => ?_⟩
      obtain ⟨a1, a2⟩ := accept_nf h
      rw [lt_fin isFin_float64Zero fp, val_float64Zero] at c5
      refine ⟨?_, Or.inl ⟨x0, lt_of_le_of_ne (not_lt.1 c5) p0⟩⟩
      cases y with
      | finite z hz => exact absurd trivial a1
      | posInf => rfl
      | negInf => rfl
      | nan => exact absurd rfl a2
  simp only [if_neg c4]
  have x0 : x.val ≠ 0 := fun h => c4 (feq_zero_iff.2 ⟨fx, h⟩)
  have one := lit_n M (-1) (-1) (by norm_num) (by norm_num)
  have p53 := fc_pow2_exact (M := M) (n := 53) (by norm_num) (by norm_num)
  have neg_ : x.lt float64Zero ↔ x.val < 0 := by rw [lt_fin fx isFin_float64Zero, val_float64Zero]
  by_cases c5 : x.lt float64Zero ∧ ¬ (feq p (rint M p) ∧ p.abs.lt (fc_pow2 M 53))
  · simp only [if_pos c5]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c5]
  by_cases neg : x.lt float64Zero
  · -- a negative argument
    have c6 : feq p (rint M p) ∧ p.abs.lt (fc_pow2 M 53) := by
      by_contra c; exact c5 ⟨neg, c⟩
    have xn := neg_.1 neg
    obtain ⟨n, hn, nb⟩ := exponent_int fp c6.1 (by
      have := c6.2
      rwa [lt_fin (isFin_abs_iff.2 fp) p53.1, val_abs, p53.2] at this)
    have odd_ := odd_test (M := M) fp hn nb
    have pw : ∀ a : ℝ, a ^ p.val = a ^ n := fun a => by rw [hn, Real.rpow_intCast]
    simp only [if_pos neg]
    set sg := if x.lt float64Zero ∧
        ¬ feq (M.sub_rn p (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2)))))) float64Zero
      then lit M (-1) else float64One with hsg
    have sF : sg.IsFin ∧ (sg.val = 1 ∨ sg.val = -1) ∧ x.val ^ p.val = sg.val * x.neg.val ^ p.val := by
      rw [pw, pw, val_neg, hsg]
      by_cases e : Even n
      · rw [if_neg (fun h => h.2 (odd_.2 e))]
        exact ⟨isFin_float64One, Or.inl val_float64One, by rw [val_float64One, one_mul, e.neg_zpow]⟩
      · rw [if_pos ⟨neg, fun h => e (odd_.1 h)⟩]
        exact ⟨one.1, Or.inr one.2, by rw [one.2, (Int.not_even_iff_odd.1 e).neg_zpow]; ring⟩
    obtain ⟨fs, hs, hT⟩ := sF
    by_cases g : ¬ feq x.neg float64One ∧ ¬ (delta_log M x.neg y0).abs.le (M.mul_rn (fc_pow2 M (-45)) y0.abs)
    · simp only [if_pos g]
      exact ⟨fun h => (by cases h), fun h => by cases h⟩
    simp only [if_neg g]
    obtain ⟨r1, r2⟩ := pow_main (y := y) hE hl (isFin_neg_iff.2 fx) (by rw [val_neg]; linarith) fp fs hs rfl g hT rfl
    exact ⟨fun h => ⟨(r1 h).1, fun _ => ⟨n, hn⟩, (r1 h).2⟩, fun h _ _ => ⟨(r2 h).1, Or.inr (r2 h).2⟩⟩
  · have xp : 0 < x.val := lt_of_le_of_ne (not_lt.1 (fun h => neg (neg_.2 h))) x0.symm
    have sg0 : ¬ (x.lt float64Zero ∧
        ¬ feq (M.sub_rn p (M.mul_rn float64Two (rint M (M.mul_rn p (lit M (1 / 2)))))) float64Zero) :=
      fun h => neg h.1
    simp only [if_neg neg, if_neg sg0]
    by_cases g : ¬ feq x float64One ∧ ¬ (delta_log M x y0).abs.le (M.mul_rn (fc_pow2 M (-45)) y0.abs)
    · simp only [if_pos g]
      exact ⟨fun h => (by cases h), fun h => by cases h⟩
    simp only [if_neg g]
    obtain ⟨r1, r2⟩ := pow_main (y := y) hE hl fx xp fp isFin_float64One (Or.inl val_float64One) rfl g
      (T := x.val ^ p.val) (by rw [val_float64One, one_mul]) rfl
    exact ⟨fun h => ⟨(r1 h).1, fun hx => absurd hx (not_lt.2 xp.le), (r1 h).2⟩,
      fun h _ _ => ⟨(r2 h).1, Or.inr (r2 h).2⟩⟩

end Common.FunctionCheck

#print axioms Common.FunctionCheck.row_log1p
#print axioms Common.FunctionCheck.row_pow
