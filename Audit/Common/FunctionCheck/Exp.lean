import Audit.Common.FunctionCheck.Kernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Theorem E: the reference `fc_E` for the exponential function

`fc_E x` returns a whole number `k` and a pair `m`, so that `e^x = 2^k (1 + m)`. The proof has four steps.

1. `ln2_const`: the three constants of the script add up to `ln 2` up to `2^-138` (45 terms of a series, as fractions).
2. `red_spec`, `red_zero`: the reduced argument `r` is `x - k ln 2` up to `3 u²`; for `k = 0` it is `x` without error.
3. `coef_exp`, `exp_rest`: the stored coefficients are `1/(i+1)!` up to `u²`, and the terms left out are small.
4. `series_spec`: `m` is `e^r - 1` up to `1330 u² |r| + 2 η`. Most of this comes from the terms left out.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

/-! ### The constant `ln 2` -/

/-- The three constants of the script add up to `ln 2` up to `2^-138`. -/
theorem ln2_const : |(LN2_1.1 : ℝ) * (2 : ℝ) ^ LN2_1.2 + (LN2_2.1 : ℝ) * (2 : ℝ) ^ LN2_2.2
    + (LN2_3.1 : ℝ) * (2 : ℝ) ^ LN2_3.2 - Real.log 2| ≤ (2 : ℝ) ^ (-138 : ℤ) := by
  have lo := Real.sum_range_le_log_div (x := 1 / 3) (by norm_num) (by norm_num) 45
  have hi := Real.log_div_le_sum_range_add (x := 1 / 3) (by norm_num) (by norm_num) 45
  rw [show (1 + 1 / 3 : ℝ) / (1 - 1 / 3) = 2 by norm_num] at lo hi
  generalize Real.log 2 = L at lo hi ⊢
  norm_num [Finset.sum_range_succ] at lo hi
  rw [abs_le]
  norm_num [LN2_1, LN2_2, LN2_3]
  constructor <;> linarith

variable {M : ArithModel}

/-! ### Steps without rounding -/

private lemma tsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private lemma lt_omega {x : ℝ} (h : |x| ≤ 10 ^ 10) : |x| < omegaMax :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) ten_pow_100_le_omegaMax)

private lemma le_big {x : ℝ} (h : |x| ≤ 1000) : |x| ≤ big := by
  have h1 : (2 : ℝ) ^ (10 : ℤ) ≤ big := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [show (2 : ℝ) ^ (10 : ℤ) = 1024 by norm_num] at h1
  linarith

/-- `η` is nothing beside `u²`. -/
private lemma eta_uu : etaMin ≤ u ^ 2 / 10 ^ 6 := by
  have h1 : (2 : ℝ) ^ (-460 : ℤ) ≤ (2 : ℝ) ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 10 ^ 6 := by norm_num
  have := mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg u)
  linarith [eta_le]

private lemma fc_sum_zero {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h0 : b.val = 0) :
    (fc_sum M a b).Ok ∧ (fc_sum M a b).h.val = a.val ∧ (fc_sum M a b).l.val = 0 := by
  obtain ⟨ok, val⟩ := fc_sum_ok (M := M) ha hb (by rw [h0, add_zero]; exact abs_val_le_omegaMax ha)
    (by rw [h0, abs_zero]; exact omegaMax_pos)
  have h : (fc_sum M a b).h.val = a.val := by
    have f := ok.fh
    rw [fc_sum_h] at f ⊢
    rw [add_rn_val M f, h0, add_zero, rn_of_isFloat64 M (isFloat64_val ha)]
  refine ⟨ok, h, ?_⟩
  have e : (fc_sum M a b).h.val + (fc_sum M a b).l.val = a.val + b.val := val
  linarith

/-- A rounded sum with 0 is exact. -/
private lemma add_zero_exact {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h0 : b.val = 0) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = a.val := by
  obtain ⟨ok, h, -⟩ := fc_sum_zero (M := M) ha hb h0
  have f := ok.fh
  rw [fc_sum_h] at f h
  exact ⟨f, h⟩

/-- `padd (a, 0) (0, 0)` is `(a, 0)`. -/
private lemma padd_zero {a b : Pr} (fa : a.IsFin) (fb : b.IsFin) (la : a.l.val = 0) (hb : b.h.val = 0)
    (lb : b.l.val = 0) :
    (padd M a b).Ok ∧ (padd M a b).h.val = a.h.val ∧ (padd M a b).l.val = 0 := by
  obtain ⟨sok, sh, sl⟩ := fc_sum_zero (M := M) fa.1 fb.1 hb
  obtain ⟨ft, vt⟩ := add_zero_exact (M := M) fa.2 fb.2 lb
  obtain ⟨fx, vx⟩ := add_zero_exact (M := M) sok.fl ft (vt.trans la)
  obtain ⟨ok, h, l⟩ := fc_sum_zero (M := M) sok.fh fx (vx.trans sl)
  rw [padd_eq]
  exact ⟨ok, h.trans sh, l⟩

/-- `padd (a, 0) (b, 0)` is `a + b` without error. -/
private lemma padd_exact {a b : Pr} (fa : a.IsFin) (fb : b.IsFin) (la : a.l.val = 0) (lb : b.l.val = 0)
    (sa : |a.h.val| ≤ 1000) (sb : |b.h.val| ≤ 1000) :
    (padd M a b).val = a.h.val + b.h.val := by
  have s := abs_add_le a.h.val b.h.val
  obtain ⟨sok, sval⟩ := fc_sum_ok (M := M) fa.1 fb.1 (lt_omega (by linarith)).le (lt_omega (by linarith))
  obtain ⟨ft, vt⟩ := add_zero_exact (M := M) fa.2 fb.2 lb
  obtain ⟨fx, vx⟩ := add_zero_exact (M := M) sok.fl ft (vt.trans la)
  have e : (fc_sum M a.h b.h).h.val + (fc_sum M a.h b.h).l.val = a.h.val + b.h.val := sval
  have h1 := Pr.abs_h_le_val sok.small
  rw [sval] at h1
  have h2 := sok.small
  have h3 := mul_le_mul_of_nonneg_right (show u ≤ 1 by unfold u; norm_num) (abs_nonneg (fc_sum M a.h b.h).h.val)
  obtain ⟨-, val⟩ := fc_sum_ok (M := M) sok.fh fx (by rw [vx, e]; exact (lt_omega (by linarith)).le)
    (by rw [vx]; exact lt_omega (by linarith))
  rw [padd_eq, val, vx, e]

/-- The product of a small whole number and a constant is exact if the digits fit. -/
private lemma mul_dbl {kd : Float64Val} {k : ℤ} {q : ℤ × ℤ} (fk : kd.IsFin) (vk : kd.val = k)
    (hq : |q.1| ≤ 2 ^ 53 - 1) (hkq : |k * q.1| ≤ 2 ^ 53 - 1) (lo : -1074 ≤ q.2) (hi : q.2 ≤ 971) :
    (M.mul_rn kd (dbl M q)).IsFin ∧ (M.mul_rn kd (dbl M q)).val = k * ((q.1 : ℝ) * (2 : ℝ) ^ q.2) := by
  obtain ⟨fd, vd⟩ := dbl_exact (M := M) hq lo hi
  have e : kd.val * (dbl M q).val = ((k * q.1 : ℤ) : ℝ) * (2 : ℝ) ^ q.2 := by rw [vk, vd]; push_cast; ring
  have h : IsFloat64 (kd.val * (dbl M q).val) := by rw [e]; exact isFloat64_dyadic hkq lo hi
  rw [mul_rn_of_exact M fk fd h]
  exact ⟨trivial, by rw [val_finite, vk, vd]⟩

/-! ### The whole number `k` -/

variable (M) in
/-- `kd` of `fc_E`. -/
private noncomputable def kOf (x : Float64Val) : Float64Val := rint M (M.mul_rn x (dbl M INV_LN2))

private lemma k_core {x c p k L : ℝ} (hx : |x| ≤ 746) (c1 : 1.4426950408 ≤ c) (c2 : c ≤ 1.4426950409)
    (L1 : 0.6931471803 < L) (L2 : L < 0.6931471808) (hp : |p - x * c| ≤ 1 / 10 ^ 10) (hk : |p - k| ≤ 1 / 2) :
    |k| ≤ 1076.9 ∧ |x - k * L| ≤ 0.3466 ∧ (1 ≤ |k| → 0.3465 ≤ |x|) := by
  have xc : |x * c| ≤ |x| * 1.4426950409 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < c)]
    exact mul_le_mul_of_nonneg_left c2 (abs_nonneg x)
  have d : |x * c - k| ≤ 1 / 2 + 1 / 10 ^ 10 := by
    have := abs_sub_le (x * c) p k
    rw [abs_sub_comm (x * c) p] at this; linarith
  have k1 : |k| ≤ |x * c| + (1 / 2 + 1 / 10 ^ 10) := by
    have := abs_sub_abs_le_abs_sub k (x * c)
    rw [abs_sub_comm] at this; linarith
  have k2 : |k| - |x * c| ≤ 1 / 2 + 1 / 10 ^ 10 := by linarith
  refine ⟨by linarith, ?_, fun h => by linarith⟩
  have e : x - k * L = L * (x * c - k) + x * (1 - c * L) := by ring
  have a1 := mul_le_mul c1 L1.le (by norm_num) (by linarith)
  have a2 := mul_le_mul c2 L2.le (by linarith) (by norm_num)
  have a3 : |1 - c * L| ≤ 1 / 10 ^ 9 := by rw [abs_le]; constructor <;> linarith
  have a4 := abs_add_le (L * (x * c - k)) (x * (1 - c * L))
  rw [abs_mul, abs_mul x, abs_of_pos (by linarith : 0 < L)] at a4
  have a5 := mul_le_mul L2.le d (abs_nonneg _) (by norm_num)
  have a6 := mul_le_mul hx a3 (abs_nonneg _) (by norm_num)
  rw [e]; linarith

private lemma kOf_spec {x : Float64Val} (hx : x.IsFin) (h : |x.val| ≤ 746) :
    (kOf M x).IsFin ∧ (kOf M x).val = toInt (kOf M x) ∧ |toInt (kOf M x)| ≤ 1076 ∧
      |x.val - toInt (kOf M x) * Real.log 2| ≤ 0.3466 ∧ (toInt (kOf M x) ≠ 0 → 0.3465 ≤ |x.val|) := by
  obtain ⟨fc, vc⟩ := dbl_exact (M := M) (q := INV_LN2) (by norm_num [INV_LN2]) (by norm_num [INV_LN2])
    (by norm_num [INV_LN2])
  have c1 : 1.4426950408 ≤ (dbl M INV_LN2).val := by rw [vc]; norm_num [INV_LN2]
  have c2 : (dbl M INV_LN2).val ≤ 1.4426950409 := by rw [vc]; norm_num [INV_LN2]
  have p : |x.val * (dbl M INV_LN2).val| ≤ 1100 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < (dbl M INV_LN2).val)]
    have := mul_le_mul h c2 (by linarith) (by norm_num)
    linarith
  have fm : (M.mul_rn x (dbl M INV_LN2)).IsFin := mul_fin hx fc (lt_omega (by linarith)).le
  have em := mul_rn_abs_err M fm
  have em' : |(M.mul_rn x (dbl M INV_LN2)).val - x.val * (dbl M INV_LN2).val| ≤ 1 / 10 ^ 10 := by
    have b1 := mul_le_mul_of_nonneg_left p u_nonneg
    have b2 : u * 1100 ≤ 1 / 10 ^ 11 := by unfold u; norm_num
    have b3 : u ^ 2 ≤ 1 / 10 ^ 11 := by unfold u; norm_num
    linarith [eta_uu]
  have size : |(M.mul_rn x (dbl M INV_LN2)).val| ≤ 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (M.mul_rn x (dbl M INV_LN2)).val (x.val * (dbl M INV_LN2).val)
    linarith
  obtain ⟨fk, vk, -, near⟩ := rint_spec (M := M) fm size
  obtain ⟨k1, k2, k3⟩ := k_core h c1 c2 Real.log_two_gt_d9 Real.log_two_lt_d9 em' near
  refine ⟨fk, vk, ?_, k2, fun h0 => k3 ?_⟩
  · have : |toInt (kOf M x)| < 1077 := by
      have h1 : ((|toInt (kOf M x)| : ℤ) : ℝ) < ((1077 : ℤ) : ℝ) := by
        rw [Int.cast_abs]; push_cast; exact lt_of_le_of_lt k1 (by norm_num)
      exact_mod_cast h1
    omega
  · have h1 : ((1 : ℤ) : ℝ) ≤ ((|toInt (kOf M x)| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs h0
    rw [Int.cast_abs] at h1; push_cast at h1; exact h1

/-! ### The reduced argument `r` -/

variable (M) in
/-- `r` of `fc_E`. -/
private noncomputable def rOf (x : Pr) : Pr :=
  padd M (padd M (fc_sum M x.h (M.mul_rn (kOf M x.h) (dbl M LN2_1)).neg)
    (Pr.of (M.mul_rn (kOf M x.h) (dbl M LN2_2)).neg)) (fc_sum M x.l (M.mul_rn (kOf M x.h) (dbl M LN2_3)).neg)

private lemma fc_E_eq (x : Pr) :
    fc_E M x = (toInt (kOf M x.h), pmul M (rOf M x) (horner M (coefs M cExp) (rOf M x))) := rfl

/-- The three products with `k`. -/
private lemma products {kd : Float64Val} {k : ℤ} (fk : kd.IsFin) (vk : kd.val = k) (hk : |k| ≤ 1076) :
    ((M.mul_rn kd (dbl M LN2_1)).IsFin ∧
      (M.mul_rn kd (dbl M LN2_1)).val = k * ((LN2_1.1 : ℝ) * (2 : ℝ) ^ LN2_1.2)) ∧
    ((M.mul_rn kd (dbl M LN2_2)).IsFin ∧
      (M.mul_rn kd (dbl M LN2_2)).val = k * ((LN2_2.1 : ℝ) * (2 : ℝ) ^ LN2_2.2)) ∧
    ((M.mul_rn kd (dbl M LN2_3)).IsFin ∧
      |(M.mul_rn kd (dbl M LN2_3)).val - k * ((LN2_3.1 : ℝ) * (2 : ℝ) ^ LN2_3.2)| ≤ u ^ 2 / 1000) := by
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  refine ⟨mul_dbl fk vk (by norm_num [LN2_1]) ?_ (by norm_num [LN2_1]) (by norm_num [LN2_1]),
    mul_dbl fk vk (by norm_num [LN2_2]) ?_ (by norm_num [LN2_2]) (by norm_num [LN2_2]), ?_⟩
  · rw [abs_le]; norm_num [LN2_1]; constructor <;> omega
  · rw [abs_le]; norm_num [LN2_2]; constructor <;> omega
  · obtain ⟨f3, v3⟩ := dbl_exact (M := M) (q := LN2_3) (by norm_num [LN2_3]) (by norm_num [LN2_3])
      (by norm_num [LN2_3])
    have kr : |(k : ℝ)| ≤ 1076 := by
      have : ((|k| : ℤ) : ℝ) ≤ ((1076 : ℤ) : ℝ) := by exact_mod_cast hk
      rw [Int.cast_abs] at this; push_cast at this; exact this
    have c0 : 0 < (dbl M LN2_3).val := by rw [v3]; norm_num [LN2_3]
    have c1 : (dbl M LN2_3).val ≤ 1 / 10 ^ 25 := by rw [v3]; norm_num [LN2_3]
    have p : |kd.val * (dbl M LN2_3).val| ≤ 1076 * (1 / 10 ^ 25) := by
      rw [abs_mul, vk, abs_of_pos c0]; exact mul_le_mul kr c1 c0.le (by norm_num)
    have fm : (M.mul_rn kd (dbl M LN2_3)).IsFin := mul_fin fk f3 (lt_omega (p.trans (by norm_num))).le
    refine ⟨fm, ?_⟩
    have em := mul_rn_abs_err M fm
    rw [← v3, ← vk]
    have b1 := mul_le_mul_of_nonneg_left p u_nonneg
    have b2 : u * (1076 * (1 / 10 ^ 25)) ≤ u ^ 2 / 2000 := by unfold u; norm_num
    linarith [eta_uu, sq_nonneg u]

/-- **The reduction for `k = 0`** has no error. -/
private lemma red_zero {x : Pr} (hx : x.Ok) (h : |x.h.val| ≤ 746) (k0 : toInt (kOf M x.h) = 0) :
    (rOf M x).val = x.val := by
  obtain ⟨fk, vk, hk, -, -⟩ := kOf_spec (M := M) hx.fh h
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, -⟩ := products (M := M) fk vk hk
  obtain ⟨f3, v3⟩ := dbl_exact (M := M) (q := LN2_3) (by norm_num [LN2_3]) (by norm_num [LN2_3])
    (by norm_num [LN2_3])
  obtain ⟨g3, w3⟩ : (M.mul_rn (kOf M x.h) (dbl M LN2_3)).IsFin ∧
      (M.mul_rn (kOf M x.h) (dbl M LN2_3)).val = 0 := by
    have z : (kOf M x.h).val * (dbl M LN2_3).val = 0 := by rw [vk, k0]; simp
    have fm : (M.mul_rn (kOf M x.h) (dbl M LN2_3)).IsFin :=
      mul_fin fk f3 (by rw [z, abs_zero]; exact omegaMax_pos.le)
    exact ⟨fm, by rw [mul_rn_val M fm, z, rn_zero]⟩
  rw [k0, Int.cast_zero, zero_mul] at v1 v2
  obtain ⟨ok1, h1, l1⟩ := fc_sum_zero (M := M) hx.fh (isFin_neg_iff.2 f1) (by rw [val_neg, v1, neg_zero])
  have ok2 := Pr.ok_of (isFin_neg_iff.2 f2)
  obtain ⟨ok3, h3, l3⟩ := padd_zero (M := M) ok1.isFin ok2.isFin l1
    (by change (M.mul_rn (kOf M x.h) (dbl M LN2_2)).neg.val = 0; rw [val_neg, v2, neg_zero]) val_float64Zero
  obtain ⟨ok4, h4, l4⟩ := fc_sum_zero (M := M) hx.fl (isFin_neg_iff.2 g3) (by rw [val_neg, w3, neg_zero])
  have sl : |x.l.val| ≤ 1000 := by
    have b1 := mul_le_mul_of_nonneg_left h u_nonneg
    have b2 : u * 746 ≤ 1 := by unfold u; norm_num
    linarith [hx.small]
  have e := padd_exact (M := M) ok3.isFin ok4.isFin l3 l4 (by rw [h3, h1]; linarith) (by rw [h4]; exact sl)
  change (padd M _ _).val = _
  rw [e, h3, h1, h4]; rfl

/-- **The reduction**: `r` is `x - k ln 2` up to `3 u²`. -/
private lemma red_spec {x : Pr} (hx : x.Ok) (h : |x.h.val| ≤ 746) :
    (rOf M x).Ok ∧ |(rOf M x).val - (x.val - toInt (kOf M x.h) * Real.log 2)| ≤ 3 * u ^ 2 ∧
      |x.val - toInt (kOf M x.h) * Real.log 2| ≤ 0.3467 := by
  obtain ⟨fk, vk, hk, near, -⟩ := kOf_spec (M := M) hx.fh h
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, e3⟩⟩ := products (M := M) fk vk hk
  have cst := ln2_const
  have kr : |(toInt (kOf M x.h) : ℝ)| ≤ 1076 := by
    have : ((|toInt (kOf M x.h)| : ℤ) : ℝ) ≤ ((1076 : ℤ) : ℝ) := by exact_mod_cast hk
    rw [Int.cast_abs] at this; push_cast at this; exact this
  have c2 : |(LN2_2.1 : ℝ) * (2 : ℝ) ^ LN2_2.2| ≤ 1 / 10 ^ 13 := by
    rw [abs_le]; norm_num [LN2_2]
  have c3 : |(LN2_3.1 : ℝ) * (2 : ℝ) ^ LN2_3.2| ≤ 1 / 10 ^ 25 := by
    rw [abs_le]; norm_num [LN2_3]
  unfold rOf
  set k : ℝ := (toInt (kOf M x.h) : ℝ)
  set A := (LN2_1.1 : ℝ) * (2 : ℝ) ^ LN2_1.2
  set B := (LN2_2.1 : ℝ) * (2 : ℝ) ^ LN2_2.2
  set C := (LN2_3.1 : ℝ) * (2 : ℝ) ^ LN2_3.2
  set m1 := M.mul_rn (kOf M x.h) (dbl M LN2_1)
  set m2 := M.mul_rn (kOf M x.h) (dbl M LN2_2)
  set m3 := M.mul_rn (kOf M x.h) (dbl M LN2_3)
  set L := Real.log 2
  have U0 : 0 ≤ u ^ 2 := sq_nonneg u
  have U1 : u ^ 2 ≤ 1 / 10 ^ 30 := by unfold u; norm_num
  -- the rest of the constant, times `k`
  have cst' : |k * (A + B + C - L)| ≤ u ^ 2 / 1000 := by
    rw [abs_mul]
    have b1 := mul_le_mul kr cst (abs_nonneg _) (by norm_num)
    have b2 : (1076 : ℝ) * (2 : ℝ) ^ (-138 : ℤ) ≤ u ^ 2 / 1000 := by unfold u; norm_num
    exact b1.trans b2
  have kB : |k * B| ≤ 1 / 10 ^ 9 := by
    rw [abs_mul]
    have := mul_le_mul kr c2 (abs_nonneg _) (by norm_num); linarith
  have kC : |k * C| ≤ 1 / 10 ^ 9 := by
    rw [abs_mul]
    have := mul_le_mul kr c3 (abs_nonneg _) (by norm_num); linarith
  have hl : |x.l.val| ≤ 1 / 10 ^ 9 := by
    have b1 := mul_le_mul_of_nonneg_left h u_nonneg
    have b2 : u * 746 ≤ 1 / 10 ^ 9 := by unfold u; norm_num
    linarith [hx.small]
  -- the four pairs
  have s0 : |x.h.val - k * A| ≤ 0.34661 := by
    have e : x.h.val - k * A = (x.h.val - k * L) - k * (A + B + C - L) + k * B + k * C := by ring
    rw [e]
    have t1 := abs_add_le ((x.h.val - k * L) - k * (A + B + C - L) + k * B) (k * C)
    have t2 := abs_add_le ((x.h.val - k * L) - k * (A + B + C - L)) (k * B)
    have t3 := tsub (x.h.val - k * L) (k * (A + B + C - L))
    linarith
  obtain ⟨ok1, w1⟩ := fc_sum_ok (M := M) hx.fh (isFin_neg_iff.2 f1)
    (by rw [val_neg, v1, ← sub_eq_add_neg]; exact (lt_omega (by linarith)).le)
    (by
      rw [val_neg, v1, abs_neg]
      have := abs_sub_abs_le_abs_sub (k * A) x.h.val
      rw [abs_sub_comm] at this
      exact lt_omega (by linarith))
  rw [val_neg, v1, ← sub_eq_add_neg] at w1
  have ok2 := Pr.ok_of (isFin_neg_iff.2 f2)
  have w2 : (Pr.of m2.neg).val = -(k * B) := by rw [Pr.val_of, val_neg, v2]
  have sh2 : |(Pr.of m2.neg).h.val| ≤ 1000 := by
    change |m2.neg.val| ≤ _
    rw [val_neg, v2, abs_neg]; linarith
  have sh1 := Pr.abs_h_le_val ok1.small
  rw [w1] at sh1
  obtain ⟨ok3, w3⟩ := padd_ok (M := M) ok1 ok2 (le_big (by linarith)) (le_big sh2)
  rw [w1, w2, abs_neg] at w3
  have m3s : |m3.val| ≤ 1 / 10 ^ 8 := by
    have := abs_sub_abs_le_abs_sub m3.val (k * C)
    linarith
  have sl3 : |x.l.val - m3.val| ≤ 1 / 10 ^ 7 := by
    have := tsub x.l.val m3.val
    linarith
  obtain ⟨ok4, w4⟩ := fc_sum_ok (M := M) hx.fl (isFin_neg_iff.2 f3)
    (by rw [val_neg, ← sub_eq_add_neg]; exact (lt_omega (by linarith)).le)
    (by rw [val_neg, abs_neg]; exact lt_omega (by linarith))
  rw [val_neg, ← sub_eq_add_neg] at w4
  set p1 := fc_sum M x.h m1.neg
  set p3 := padd M p1 (Pr.of m2.neg)
  set p4 := fc_sum M x.l m3.neg
  have e1 : 4 * u ^ 2 * (|x.h.val - k * A| + |k * B|) ≤ 4 * u ^ 2 * 0.34662 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have s3 : |p3.val| ≤ 0.34663 := by
    have t1 := abs_sub_abs_le_abs_sub p3.val (x.h.val - k * A + -(k * B))
    have t2 := abs_add_le (x.h.val - k * A) (-(k * B))
    rw [abs_neg] at t2
    linarith
  have sh3 := Pr.abs_h_le_val ok3.small
  have sh4 := Pr.abs_h_le_val ok4.small
  rw [w4] at sh4
  obtain ⟨ok5, w5⟩ := padd_ok (M := M) ok3 ok4 (le_big (by linarith)) (le_big (by linarith))
  rw [w4] at w5
  have e2 : 4 * u ^ 2 * (|p3.val| + |x.l.val - m3.val|) ≤ 4 * u ^ 2 * 0.34664 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨ok5, ?_, ?_⟩
  · have e : (padd M p3 p4).val - (x.val - k * L) = ((padd M p3 p4).val - (p3.val + (x.l.val - m3.val)))
        + (p3.val - (x.h.val - k * A + -(k * B))) - (m3.val - k * C) - k * (A + B + C - L) := by
      unfold Pr.val; ring
    rw [e]
    have t1 := tsub (((padd M p3 p4).val - (p3.val + (x.l.val - m3.val)))
        + (p3.val - (x.h.val - k * A + -(k * B))) - (m3.val - k * C)) (k * (A + B + C - L))
    have t2 := tsub (((padd M p3 p4).val - (p3.val + (x.l.val - m3.val)))
        + (p3.val - (x.h.val - k * A + -(k * B)))) (m3.val - k * C)
    have t3 := abs_add_le ((padd M p3 p4).val - (p3.val + (x.l.val - m3.val)))
      (p3.val - (x.h.val - k * A + -(k * B)))
    linarith
  · have e : x.val - k * L = (x.h.val - k * L) + x.l.val := by unfold Pr.val; ring
    rw [e]
    have := abs_add_le (x.h.val - k * L) x.l.val
    linarith

/-! ### The coefficients and the rest of the series -/

/-- `1/(i+1)!`, `i = 0..19`. -/
private noncomputable def gExp : List ℝ := [1, 1 / 2, 1 / 6, 1 / 24, 1 / 120, 1 / 720, 1 / 5040, 1 / 40320, 1 / 362880,
  1 / 3628800, 1 / 39916800, 1 / 479001600, 1 / 6227020800, 1 / 87178291200, 1 / 1307674368000, 1 / 20922789888000,
  1 / 355687428096000, 1 / 6402373705728000, 1 / 121645100408832000, 1 / 2432902008176640000]

/-- A positive stored coefficient is near its exact value; all conditions are inequalities between fractions. -/
private lemma near_dbl {a b : ℤ × ℤ} {g : ℝ} (a1 : |a.1| ≤ 2 ^ 53 - 1) (a2 : -1074 ≤ a.2) (a3 : a.2 ≤ 971)
    (b1 : |b.1| ≤ 2 ^ 53 - 1) (b2 : -1074 ≤ b.2) (b3 : b.2 ≤ 971) (pos : 0 < (a.1 : ℝ) * (2 : ℝ) ^ a.2)
    (s1 : -(u * ((a.1 : ℝ) * (2 : ℝ) ^ a.2)) ≤ (b.1 : ℝ) * (2 : ℝ) ^ b.2)
    (s2 : (b.1 : ℝ) * (2 : ℝ) ^ b.2 ≤ u * ((a.1 : ℝ) * (2 : ℝ) ^ a.2))
    (g0 : (2 : ℝ) ^ (-200 : ℤ) ≤ g) (g1 : g ≤ 1)
    (e1 : -(u ^ 2 * g) ≤ (a.1 : ℝ) * (2 : ℝ) ^ a.2 + (b.1 : ℝ) * (2 : ℝ) ^ b.2 - g)
    (e2 : (a.1 : ℝ) * (2 : ℝ) ^ a.2 + (b.1 : ℝ) * (2 : ℝ) ^ b.2 - g ≤ u ^ 2 * g) :
    Near ⟨dbl M a, dbl M b⟩ g := by
  obtain ⟨fa, va⟩ := dbl_exact (M := M) a1 a2 a3
  obtain ⟨fb, vb⟩ := dbl_exact (M := M) b1 b2 b3
  have gpos : 0 < g := lt_of_lt_of_le (by positivity) g0
  refine ⟨⟨fa, fb, ?_⟩, ?_, ?_, ?_⟩
  · change |(dbl M b).val| ≤ u * |(dbl M a).val|
    rw [va, vb, abs_of_pos pos]; exact abs_le.2 ⟨s1, s2⟩
  · change |(dbl M a).val + (dbl M b).val - g| ≤ u ^ 2 * |g|
    rw [va, vb, abs_of_pos gpos]; exact abs_le.2 ⟨e1, e2⟩
  · rw [abs_of_pos gpos]; exact g0
  · rw [abs_of_pos gpos]; exact g1

private lemma ratio {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ ρ * b) : |a| ≤ ρ * |b| := by
  rw [abs_of_pos ha, abs_of_pos hb]; exact h

/-- The stored coefficients are `1/(i+1)!` up to a relative `u²`. -/
private lemma coef_exp : Coef (1 / 2) (coefs M cExp) gExp := by
  unfold coefs cExp gExp
  simp only [List.map_cons, List.map_nil]
  iterate 19
    refine Coef.cons (near_dbl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [u]) (by norm_num [u]) (by norm_num) (by norm_num) (by norm_num [u])
      (by norm_num [u])) (ratio (by norm_num) (by norm_num) (by norm_num)) ?_
  exact Coef.last (near_dbl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [u]) (by norm_num [u]) (by norm_num) (by norm_num) (by norm_num [u])
      (by norm_num [u]))

private lemma poly_exp (r : ℝ) :
    r * poly gExp r = ∑ m ∈ Finset.range 21, r ^ m / (m.factorial : ℝ) - 1 := by
  simp only [gExp, poly, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- **The terms left out.** -/
private lemma exp_rest {r : ℝ} (h : |r| ≤ 0.35) :
    |r * poly gExp r - (Real.exp r - 1)| ≤ 1300 * u ^ 2 * |r| := by
  have b := Real.exp_bound (x := r) (by linarith) (n := 21) (by norm_num)
  rw [poly_exp, abs_sub_comm, show Real.exp r - 1 - (∑ m ∈ Finset.range 21, r ^ m / (m.factorial : ℝ) - 1)
    = Real.exp r - ∑ m ∈ Finset.range 21, r ^ m / (m.factorial : ℝ) by ring]
  refine b.trans ?_
  have p : |r| ^ 20 ≤ 0.35 ^ 20 := pow_le_pow_left₀ (abs_nonneg r) h 20
  have c : (0.35 : ℝ) ^ 20 * (((21 : ℕ).succ : ℝ) / (((21 : ℕ).factorial : ℝ) * ((21 : ℕ) : ℝ))) ≤ 1300 * u ^ 2 := by
    norm_num [u, Nat.factorial]
  have q0 : (0 : ℝ) ≤ ((21 : ℕ).succ : ℝ) / (((21 : ℕ).factorial : ℝ) * ((21 : ℕ) : ℝ)) := by positivity
  have c' := (mul_le_mul_of_nonneg_right p q0).trans c
  have := mul_le_mul_of_nonneg_right c' (abs_nonneg r)
  rw [pow_succ]
  linarith

/-- `|e^r - 1|` is not much smaller than `|r|`. -/
private lemma exp_sub_one_ge {r : ℝ} (h : |r| ≤ 0.35) : 0.74 * |r| ≤ |Real.exp r - 1| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total 0 r with h0 | h0
  · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [Real.add_one_le_exp r])]
    linarith [Real.add_one_le_exp r]
  · have a1 := Real.add_one_le_exp (-r)
    have a2 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have a3 := mul_le_mul_of_nonneg_left a1 (Real.exp_pos r).le
    rw [a2] at a3
    have a4 : Real.exp r ≤ 1 + 0.74 * r := by
      have b1 : 1 ≤ (1 + 0.74 * r) * (-r + 1) := by
        nlinarith [mul_nonneg (neg_nonneg.2 h0) (by linarith : 0 ≤ r + 0.35)]
      exact le_of_mul_le_mul_right (a3.trans b1) (by linarith)
    rw [abs_of_nonpos h0, abs_of_nonpos (by linarith)]
    linarith

/-! ### The series -/

/-- **The value of the series** at a pair `r`. -/
private lemma series_spec {r : Pr} (hr : r.Ok) (h : |r.val| ≤ 0.35) :
    (pmul M r (horner M (coefs M cExp) r)).Ok ∧
      |(pmul M r (horner M (coefs M cExp) r)).val - (Real.exp r.val - 1)| ≤ 1330 * u ^ 2 * |r.val| + 2 * etaMin := by
  have hc := coef_exp (M := M)
  have head : |gExp.headI| = 1 := by simp [gExp]
  obtain ⟨qok, qerr⟩ := horner_ok (M := M) (ρ := 1 / 2) (Z := 0.35) (G := 1.22) (K := 9.6) hc hr h (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have pb := abs_poly_le (ρ := 1 / 2) (Z := 0.35) (G := 1.22) hc (by norm_num) (by norm_num) h (by norm_num)
    (by norm_num)
  rw [head, mul_one] at qerr pb
  have rest := exp_rest h
  set q := horner M (coefs M cExp) r
  set P := poly gExp r.val
  have U0 : 0 ≤ u ^ 2 := sq_nonneg u
  have U1 : u ^ 2 ≤ 1 / 10 ^ 30 := by unfold u; norm_num
  have r0 := abs_nonneg r.val
  have Ur : 0 ≤ u ^ 2 * |r.val| := mul_nonneg U0 r0
  have qs : |q.val| ≤ 1.221 := by
    have := abs_sub_abs_le_abs_sub q.val P; linarith
  have sr := Pr.abs_h_le_val hr.small
  have sq := Pr.abs_h_le_val qok.small
  obtain ⟨ok, err⟩ := pmul_ok (M := M) hr qok (le_big (by
    rw [abs_mul]
    have := mul_le_mul (by linarith : |r.h.val| ≤ 1) (by linarith : |q.h.val| ≤ 2) (abs_nonneg _) (by norm_num)
    linarith))
  refine ⟨ok, ?_⟩
  have e : (pmul M r q).val - (Real.exp r.val - 1) = ((pmul M r q).val - r.val * q.val) + r.val * (q.val - P)
      + (r.val * P - (Real.exp r.val - 1)) := by ring
  rw [e]
  have t1 := abs_add_le (((pmul M r q).val - r.val * q.val) + r.val * (q.val - P))
    (r.val * P - (Real.exp r.val - 1))
  have t2 := abs_add_le ((pmul M r q).val - r.val * q.val) (r.val * (q.val - P))
  rw [abs_mul r.val (q.val - P)] at t2
  rw [abs_mul] at err
  have a1 := mul_le_mul_of_nonneg_left qerr r0
  have a2 := mul_le_mul_of_nonneg_left qs Ur
  linarith

/-! ### Theorem E -/

private lemma exp_reduced (x : ℝ) (k : ℤ) :
    Real.exp x * (2 : ℝ) ^ (-k) = Real.exp (x - k * Real.log 2) := by
  rw [Real.exp_sub, ← Real.log_zpow, Real.exp_log (by positivity), zpow_neg, div_eq_mul_inv]

/-- **Theorem E.** -/
theorem theoremE (M : ArithModel) : TheoremE M := by
  intro x hx h
  obtain ⟨-, -, hk, -, far⟩ := kOf_spec (M := M) hx.fh h
  obtain ⟨rok, rerr, near⟩ := red_spec (M := M) hx h
  have r0 := red_zero (M := M) hx h
  have U0 : 0 ≤ u ^ 2 := sq_nonneg u
  have U1 : u ^ 2 ≤ 1 / 10 ^ 30 := by unfold u; norm_num
  have rs : |(rOf M x).val| ≤ 0.35 := by
    have := abs_sub_abs_le_abs_sub (rOf M x).val (x.val - toInt (kOf M x.h) * Real.log 2)
    linarith
  obtain ⟨mok, merr⟩ := series_spec (M := M) rok rs
  rw [fc_E_eq]
  change (pmul M (rOf M x) (horner M (coefs M cExp) (rOf M x))).Ok ∧ |toInt (kOf M x.h)| ≤ 1077 ∧
    |1 + (pmul M (rOf M x) (horner M (coefs M cExp) (rOf M x))).val
      - Real.exp x.val * (2 : ℝ) ^ (-toInt (kOf M x.h))| ≤ (2 : ℝ) ^ (-96 : ℤ) ∧
    (toInt (kOf M x.h) = 0 → |(pmul M (rOf M x) (horner M (coefs M cExp) (rOf M x))).val - (Real.exp x.val - 1)|
      ≤ (2 : ℝ) ^ (-95 : ℤ) * |Real.exp x.val - 1| + 2 * etaMin) ∧
    |x.val - toInt (kOf M x.h) * Real.log 2| ≤ 35 / 100 ∧ (toInt (kOf M x.h) ≠ 0 → 34 / 100 ≤ |x.val|)
  rw [exp_reduced]
  set m := pmul M (rOf M x) (horner M (coefs M cExp) (rOf M x))
  set k := toInt (kOf M x.h)
  set r := (rOf M x).val
  set s := x.val - k * Real.log 2
  have p96 : (2 : ℝ) ^ (-96 : ℤ) = 1024 * u ^ 2 := by unfold u; norm_num
  have p95 : (2 : ℝ) ^ (-95 : ℤ) = 2048 * u ^ 2 := by unfold u; norm_num
  refine ⟨mok, by omega, ?_, ?_, by linarith, ?_⟩
  · -- the error of `r` counts at most six times
    have d1 := Real.abs_exp_sub_one_le (x := r - s) (by linarith)
    have es : Real.exp s ≤ 3 := by
      have := Real.exp_le_exp.2 (show s ≤ 1 by linarith [(abs_le.1 near).2])
      linarith [Real.exp_one_lt_d9]
    have d2 : Real.exp r - Real.exp s = Real.exp s * (Real.exp (r - s) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    have d3 : |Real.exp r - Real.exp s| ≤ 3 * (2 * (3 * u ^ 2)) := by
      rw [d2, abs_mul, abs_of_pos (Real.exp_pos s)]
      exact mul_le_mul es (by linarith) (abs_nonneg _) (by norm_num)
    have e : 1 + m.val - Real.exp s = (m.val - (Real.exp r - 1)) + (Real.exp r - Real.exp s) := by ring
    rw [e, p96]
    have t := abs_add_le (m.val - (Real.exp r - 1)) (Real.exp r - Real.exp s)
    have a := mul_le_mul_of_nonneg_left rs U0
    linarith [eta_uu]
  · intro k0
    have rx : r = x.val := r0 k0
    rw [← rx, p95]
    have a := mul_le_mul_of_nonneg_left (exp_sub_one_ge rs) U0
    have b := mul_nonneg U0 (abs_nonneg r)
    linarith
  · intro k0
    have a := far k0
    have b := Pr.abs_h_le_val hx.small
    linarith

end Common.FunctionCheck

#print axioms Common.FunctionCheck.ln2_const
#print axioms Common.FunctionCheck.theoremE
