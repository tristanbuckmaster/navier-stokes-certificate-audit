import Audit.arith.kernels.exact_arith

/-!
# Pairs of doubles: `padd`, `pmul`, `proot`, `horner` of the function check

The kernel of `functions_checked.py` computes with pairs `(h, l)`, which stand for `h + l`. The definitions here follow
its text step by step (translated by reading). `M` is the rounded arithmetic of the card, and `sum_exact`, `prod_exact`
are the two exact steps of `Audit/arith/kernels/exact_arith.lean`.

Each operation has two theorems. `..._of_fin` starts from a finite result: then the arguments are finite and the bound
holds. `..._ok` starts from finite arguments of moderate size: then the result is finite too.

* `padd`: error at most `4 u² (|a| + |b|)`, also if the terms cancel, and also near 0.
* `pmul`: error at most `8 u² |a b| + 2 η`.
* `proot`: error at most `10 u² √a` for `2^-900 ≤ a.h ≤ 2^1000`.
* `horner`: relative to the first coefficient, from the ratio of the coefficients and the size of the argument.
-/

open NSOrbit NSOrbit.KitFloat
open arith.kernels.exact_arith (sum_exact prod_exact)

namespace Common.FunctionCheck

/-- `struct Pr`: a pair of doubles. -/
structure Pr where
  h : Float64Val
  l : Float64Val

namespace Pr

/-- Both numbers are finite. -/
def IsFin (a : Pr) : Prop := a.h.IsFin ∧ a.l.IsFin

/-- The number for which the pair stands. -/
noncomputable def val (a : Pr) : ℝ := a.h.val + a.l.val

/-- Both numbers are finite, and the second is small beside the first. -/
structure Ok (a : Pr) : Prop where
  fh : a.h.IsFin
  fl : a.l.IsFin
  small : |a.l.val| ≤ u * |a.h.val|

/-- `P_(x, 0.0)`. -/
noncomputable def of (x : Float64Val) : Pr := ⟨x, float64Zero⟩

end Pr

variable (M : ArithModel)

/-- `fc_sum`, by the program's own `sum_exact`. -/
noncomputable def fc_sum (a b : Float64Val) : Pr := ⟨(sum_exact M a b).1, (sum_exact M a b).2⟩

/-- `fc_prod`, by the program's own `prod_exact`. -/
noncomputable def fc_prod (a b : Float64Val) : Pr := ⟨(prod_exact M a b).1, (prod_exact M a b).2⟩

/-- `padd`. -/
noncomputable def padd (a b : Pr) : Pr :=
  let s := fc_sum M a.h b.h
  fc_sum M s.h (M.add_rn s.l (M.add_rn a.l b.l))

/-- `pmul`. -/
noncomputable def pmul (a b : Pr) : Pr :=
  let p := fc_prod M a.h b.h
  fc_sum M p.h (M.add_rn p.l (M.fma_rn a.l b.h (M.mul_rn a.h b.l)))

/-- `pneg`. -/
def pneg (a : Pr) : Pr := ⟨a.h.neg, a.l.neg⟩

open Classical in
/-- `proot`. -/
noncomputable def proot (a : Pr) : Pr :=
  if a.h.IsFin ∧ a.h.val = 0 then ⟨float64Zero, float64Zero⟩ else
  let s := M.sqrt_rn a.h
  let p := fc_prod M s s
  fc_sum M s (M.div_rn (M.add_rn (M.sub_rn (M.sub_rn a.h p.h) p.l) a.l) (M.mul_rn float64Two s))

/-- `horner(c, n, z)`: `q = c_(n-1)`, then `q = padd(c_i, pmul(z, q))` for `i = n-2, ..., 0`. The list is
`c_0, ..., c_(n-1)`. -/
noncomputable def horner : List Pr → Pr → Pr
  | [], _ => ⟨float64Zero, float64Zero⟩
  | [c], _ => c
  | c :: c' :: cs, z => padd M c (pmul M z (horner (c' :: cs) z))

/-! ### Small tools -/

private lemma u_small : u ≤ 1 / 2000 := by unfold u; norm_num

private lemma tsub (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private lemma tdiff (x y : ℝ) : |x| ≤ |x - y| + |y| := by simpa using abs_add_le (x - y) y

/-- `x ≤ y + u x` gives `x ≤ 1.001 y`. -/
private lemma absorb {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y + u * x) : x ≤ 1.001 * y := by
  have := mul_le_mul_of_nonneg_right u_small hx
  linarith

/-- `u x ≤ x / 2000`. -/
private lemma u_mul {x : ℝ} (hx : 0 ≤ x) : u * x ≤ x / 2000 := by
  have := mul_le_mul_of_nonneg_right u_small hx
  linarith

private lemma u_mono {x y : ℝ} (h : x ≤ y) : u * x ≤ u * y := mul_le_mul_of_nonneg_left h u_nonneg

/-- The size up to which nothing overflows: `2^1000`. -/
noncomputable def big : ℝ := (2 : ℝ) ^ (1000 : ℤ)

lemma one_le_big : 1 ≤ big := one_le_zpow₀ (by norm_num) (by norm_num)
lemma big_le : 1000 * big ≤ omegaMax := by
  have h := two_zpow_le_omegaMax (e := 1010) (by norm_num)
  rw [show (1010 : ℤ) = 10 + 1000 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
  have h1 : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
  have h2 : (2 : ℝ) ^ (1000 : ℤ) = big := rfl
  rw [h1, h2] at h
  clear h1 h2
  have := one_le_big
  linarith

/-- `η ≤ u² 2^-460`. -/
lemma eta_le : etaMin ≤ u ^ 2 * (2 : ℝ) ^ (-460 : ℤ) := by
  have h : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by unfold u; norm_num
  rw [h, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

lemma eta_le_one : etaMin ≤ 1 := by
  have h : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  simpa [etaMin] using h

variable {M} {a b c : Float64Val}

lemma add_fin (ha : a.IsFin) (hb : b.IsFin) (h : |a.val + b.val| ≤ omegaMax) : (M.add_rn a b).IsFin :=
  (add_rn_isFin_iff M).2 ⟨ha, hb, abs_rn_le_omegaMax M h⟩
lemma sub_fin (ha : a.IsFin) (hb : b.IsFin) (h : |a.val - b.val| ≤ omegaMax) : (M.sub_rn a b).IsFin :=
  (sub_rn_isFin_iff M).2 ⟨ha, hb, abs_rn_le_omegaMax M h⟩
lemma mul_fin (ha : a.IsFin) (hb : b.IsFin) (h : |a.val * b.val| ≤ omegaMax) : (M.mul_rn a b).IsFin :=
  (mul_rn_isFin_iff M).2 ⟨ha, hb, abs_rn_le_omegaMax M h⟩
lemma fma_fin (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin) (h : |a.val * b.val + c.val| ≤ omegaMax) :
    (M.fma_rn a b c).IsFin := by
  rw [fma_rn_finite M ha hb hc, roundRNVal_isFin_iff]; exact abs_rn_le_omegaMax M h
lemma div_fin (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0) (h : |a.val / b.val| ≤ omegaMax) :
    (M.div_rn a b).IsFin := by
  rw [div_rn_finite M ha hb hb0, roundRNVal_isFin_iff]; exact abs_rn_le_omegaMax M h
lemma fma_err (h : (M.fma_rn a b c).IsFin) :
    |(M.fma_rn a b c).val - (a.val * b.val + c.val)| ≤ u * |a.val * b.val + c.val| + etaMin / 2 := by
  rw [fma_rn_val M h]; exact abs_rn_sub_le M _
lemma div_err (ha : a.IsFin) (hb : b.IsFin) (h : (M.div_rn a b).IsFin) :
    |(M.div_rn a b).val - a.val / b.val| ≤ u * |a.val / b.val| + etaMin / 2 := by
  rw [div_rn_val M ha hb h]; exact abs_rn_sub_le M _

/-! ### The two parts of a pair -/

namespace Pr

lemma ok_of {x : Float64Val} (hx : x.IsFin) : (of x).Ok :=
  ⟨hx, isFin_float64Zero, by
    change |float64Zero.val| ≤ _
    rw [val_float64Zero, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _)⟩

@[simp] lemma val_of (x : Float64Val) : (of x).val = x.val := by
  change x.val + float64Zero.val = x.val
  rw [val_float64Zero, add_zero]

variable {p : Pr}

lemma abs_val_le_h (small : |p.l.val| ≤ u * |p.h.val|) : |p.val| ≤ 1.001 * |p.h.val| := by
  have h1 := abs_add_le p.h.val p.l.val
  have h2 := u_mul (abs_nonneg p.h.val)
  unfold val; linarith [abs_nonneg p.h.val]

lemma abs_h_le_val (small : |p.l.val| ≤ u * |p.h.val|) : |p.h.val| ≤ 1.001 * |p.val| := by
  refine absorb (abs_nonneg _) ?_
  have h1 := tsub p.val p.l.val
  have e : p.val - p.l.val = p.h.val := by unfold val; ring
  rw [e] at h1; linarith

/-- The first number is within `1.001 u |a|` of the pair. -/
lemma abs_h_sub_val (small : |p.l.val| ≤ u * |p.h.val|) : |p.h.val - p.val| ≤ 1.001 * u * |p.val| := by
  have e : p.h.val - p.val = -p.l.val := by unfold val; ring
  rw [e, abs_neg]
  have := u_mono (abs_h_le_val small)
  linarith

lemma Ok.isFin (h : p.Ok) : p.IsFin := ⟨h.fh, h.fl⟩

end Pr

/-! ### `fc_sum`, `fc_prod`, `pneg` -/

lemma fc_sum_h : (fc_sum M a b).h = M.add_rn a b :=
  (arith.kernels.exact_arith.sum_exact.contract M (a := a) (b := b) (s := (sum_exact M a b).1) (e := (sum_exact M a b).2) rfl).1

/-- If the error is finite, all is finite, and the pair is the sum without error. -/
theorem fc_sum_of_l (h : (fc_sum M a b).l.IsFin) :
    a.IsFin ∧ b.IsFin ∧ (fc_sum M a b).Ok ∧ (fc_sum M a b).val = a.val + b.val := by
  obtain ⟨-, h1, h2, -, -⟩ :=
    arith.kernels.exact_arith.sum_exact.contract M (a := a) (b := b) (s := (sum_exact M a b).1) (e := (sum_exact M a b).2) rfl
  obtain ⟨hs, e, small⟩ := h2 h
  exact ⟨(h1 hs).1, (h1 hs).2.1, ⟨hs, h, small⟩, e⟩

/-- If the rounded sum is finite and `b` is not the largest number, then the pair is the sum without error. -/
theorem fc_sum_of_fin (h : (fc_sum M a b).h.IsFin) (hb : |b.val| < omegaMax) :
    a.IsFin ∧ b.IsFin ∧ (fc_sum M a b).Ok ∧ (fc_sum M a b).val = a.val + b.val := by
  obtain ⟨-, -, -, -, h3⟩ :=
    arith.kernels.exact_arith.sum_exact.contract M (a := a) (b := b) (s := (sum_exact M a b).1) (e := (sum_exact M a b).2) rfl
  exact fc_sum_of_l (h3 h hb)

theorem fc_sum_ok (ha : a.IsFin) (hb : b.IsFin) (hs : |a.val + b.val| ≤ omegaMax) (h : |b.val| < omegaMax) :
    (fc_sum M a b).Ok ∧ (fc_sum M a b).val = a.val + b.val :=
  (fc_sum_of_fin (by rw [fc_sum_h]; exact add_fin ha hb hs) h).2.2

lemma fc_prod_h : (fc_prod M a b).h = M.mul_rn a b :=
  (arith.kernels.exact_arith.prod_exact.contract M (a := a) (b := b) (p := (prod_exact M a b).1) (e := (prod_exact M a b).2) rfl).1

/-- The pair is the product up to `η/2`, and exactly if the product is 0 or not very small. -/
theorem fc_prod_of_fin (h : (fc_prod M a b).h.IsFin) :
    a.IsFin ∧ b.IsFin ∧ (fc_prod M a b).Ok ∧ |(fc_prod M a b).val - a.val * b.val| ≤ etaMin / 2 ∧
    (a.val * b.val = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |a.val * b.val| → (fc_prod M a b).val = a.val * b.val) := by
  obtain ⟨-, h1, h2⟩ :=
    arith.kernels.exact_arith.prod_exact.contract M (a := a) (b := b) (p := (prod_exact M a b).1) (e := (prod_exact M a b).2) rfl
  obtain ⟨fa, fb, -, near, exact_, -, small⟩ := h2 h
  refine ⟨fa, fb, ⟨h, h1.2 h, small⟩, ?_, exact_⟩
  rw [abs_sub_comm]
  have e : a.val * b.val - (fc_prod M a b).val
      = a.val * b.val - (prod_exact M a b).1.val - (prod_exact M a b).2.val := by
    change a.val * b.val - ((prod_exact M a b).1.val + (prod_exact M a b).2.val) = _
    ring
  rw [e]; exact near

lemma fc_prod_h_of_l (h : (fc_prod M a b).l.IsFin) : (fc_prod M a b).h.IsFin :=
  (arith.kernels.exact_arith.prod_exact.contract M (a := a) (b := b) (p := (prod_exact M a b).1) (e := (prod_exact M a b).2) rfl).2.1.1 h

theorem fc_prod_ok (ha : a.IsFin) (hb : b.IsFin) (hs : |a.val * b.val| ≤ omegaMax) :
    (fc_prod M a b).Ok ∧ |(fc_prod M a b).val - a.val * b.val| ≤ etaMin / 2 ∧
    (a.val * b.val = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |a.val * b.val| → (fc_prod M a b).val = a.val * b.val) :=
  (fc_prod_of_fin (by rw [fc_prod_h]; exact mul_fin ha hb hs)).2.2

@[simp] lemma pneg_val (p : Pr) : (pneg p).val = -p.val := by
  unfold pneg Pr.val; simp only [val_neg]; ring

lemma pneg_ok {p : Pr} (h : p.Ok) : (pneg p).Ok :=
  ⟨isFin_neg_iff.2 h.fh, isFin_neg_iff.2 h.fl, by
    change |p.l.neg.val| ≤ u * |p.h.neg.val|
    rw [val_neg, val_neg, abs_neg, abs_neg]; exact h.small⟩

lemma pneg_small {p : Pr} (h : |p.l.val| ≤ u * |p.h.val|) : |(pneg p).l.val| ≤ u * |(pneg p).h.val| := by
  change |p.l.neg.val| ≤ u * |p.h.neg.val|
  rw [val_neg, val_neg, abs_neg, abs_neg]; exact h

lemma pneg_isFin {p : Pr} : (pneg p).IsFin ↔ p.IsFin := and_congr isFin_neg_iff isFin_neg_iff

/-! ### Lemma A: `padd` -/

lemma padd_eq (a b : Pr) : padd M a b =
    fc_sum M (fc_sum M a.h b.h).h (M.add_rn (fc_sum M a.h b.h).l (M.add_rn a.l b.l)) := rfl

/-- The sizes before the last sum. -/
private lemma add_core {ah al bh bl s e t : ℝ} (exact_ : s + e = ah + bh) (he : |e| ≤ u * |s|)
    (ha : |al| ≤ u * |ah|) (hb : |bl| ≤ u * |bh|) (ht : |t - (al + bl)| ≤ u * |al + bl|) :
    |s| ≤ 1.001 * (|ah| + |bh|) ∧ |t - (al + bl)| ≤ u * (u * (|ah| + |bh|)) ∧
    |e + t| ≤ 2.003 * (u * (|ah| + |bh|)) := by
  have W0 : 0 ≤ |ah| + |bh| := by positivity
  have w0 : 0 ≤ u * (|ah| + |bh|) := mul_nonneg u_nonneg W0
  have hs : |s| ≤ 1.001 * (|ah| + |bh|) := by
    refine absorb (abs_nonneg _) ?_
    have h1 := tsub (ah + bh) e
    rw [show ah + bh - e = s by linarith] at h1
    linarith [abs_add_le ah bh]
  have e1 := u_mono hs
  have l1 : |al + bl| ≤ u * (|ah| + |bh|) := by linarith [abs_add_le al bl]
  have t0 := u_mono l1
  have t1 := tdiff t (al + bl)
  have t2 := u_mul w0
  have et := abs_add_le e t
  exact ⟨hs, by linarith, by linarith⟩

/-- **Lemma A**, from a finite result. -/
theorem padd_of_fin {a b : Pr} (ha : |a.l.val| ≤ u * |a.h.val|) (hb : |b.l.val| ≤ u * |b.h.val|)
    (hf : (padd M a b).h.IsFin) :
    a.IsFin ∧ b.IsFin ∧ (padd M a b).Ok ∧
      |(padd M a b).val - (a.val + b.val)| ≤ 4 * u ^ 2 * (|a.val| + |b.val|) := by
  rw [padd_eq] at hf ⊢
  have hf' := hf
  rw [fc_sum_h] at hf'
  obtain ⟨-, fx⟩ := add_rn_isFin_args M hf'
  obtain ⟨fe, ft⟩ := add_rn_isFin_args M fx
  obtain ⟨fal, fbl⟩ := add_rn_isFin_args M ft
  obtain ⟨fah, fbh, sok, sval⟩ := fc_sum_of_l fe
  obtain ⟨-, k2, k3⟩ := add_core sval sok.small ha hb (add_rn_rel_err M ft)
  have hx := add_rn_rel_err M fx
  have wa := Pr.abs_h_le_val ha
  have wb := Pr.abs_h_le_val hb
  set W := |a.h.val| + |b.h.val| with hW
  set e := (fc_sum M a.h b.h).l
  set t := M.add_rn a.l b.l
  set x := M.add_rn e t
  have W0 : 0 ≤ W := by positivity
  have w0 : 0 ≤ u * W := mul_nonneg u_nonneg W0
  have xerr := hx.trans (u_mono k3)
  have small : |x.val| < omegaMax := by
    have h1 := tdiff x.val (e.val + t.val)
    have h2 := u_mul w0
    have h3 := u_mul W0
    have h4 := abs_val_le_omegaMax fah
    have h5 := abs_val_le_omegaMax fbh
    have h6 := omegaMax_pos
    linarith
  obtain ⟨-, -, ok, val⟩ := fc_sum_of_fin hf small
  refine ⟨⟨fah, fal⟩, ⟨fbh, fbl⟩, ok, ?_⟩
  rw [val]
  have split : (fc_sum M a.h b.h).h.val + x.val - (a.val + b.val)
      = (x.val - (e.val + t.val)) + (t.val - (a.l.val + b.l.val)) := by
    have : (fc_sum M a.h b.h).h.val + e.val = a.h.val + b.h.val := sval
    unfold Pr.val; linarith
  rw [split]
  have h1 := abs_add_le (x.val - (e.val + t.val)) (t.val - (a.l.val + b.l.val))
  have h2 : W ≤ 1.001 * (|a.val| + |b.val|) := by linarith
  have h3 := u_mono (u_mono h2)
  have h4 : 0 ≤ u * (u * (|a.val| + |b.val|)) := by have := u_nonneg; positivity
  have h5 : 4 * u ^ 2 * (|a.val| + |b.val|) = 4 * (u * (u * (|a.val| + |b.val|))) := by ring
  rw [h5]; linarith

/-- **Lemma A** for finite arguments of moderate size. -/
theorem padd_ok {a b : Pr} (ha : a.Ok) (hb : b.Ok) (sa : |a.h.val| ≤ big) (sb : |b.h.val| ≤ big) :
    (padd M a b).Ok ∧ |(padd M a b).val - (a.val + b.val)| ≤ 4 * u ^ 2 * (|a.val| + |b.val|) := by
  refine (padd_of_fin ha.small hb.small ?_).2.2
  have B := big_le
  have B1 := one_le_big
  have ua := u_mul (abs_nonneg a.h.val)
  have ub := u_mul (abs_nonneg b.h.val)
  have la := ha.small
  have lb := hb.small
  obtain ⟨sok, sval⟩ := fc_sum_ok (M := M) ha.fh hb.fh
    (by linarith [abs_add_le a.h.val b.h.val]) (by linarith)
  have ft : (M.add_rn a.l b.l).IsFin := add_fin ha.fl hb.fl (by linarith [abs_add_le a.l.val b.l.val])
  obtain ⟨k1, -, k3⟩ := add_core sval sok.small la lb (add_rn_rel_err M ft)
  have w := u_mul (x := |a.h.val| + |b.h.val|) (by positivity)
  have w0 : 0 ≤ u * (|a.h.val| + |b.h.val|) := by have := u_nonneg; positivity
  have fx := add_fin (M := M) sok.fl ft (by linarith)
  have hx := add_rn_rel_err M fx
  have hx' := u_mul (abs_nonneg ((fc_sum M a.h b.h).l.val + (M.add_rn a.l b.l).val))
  rw [padd_eq, fc_sum_h]
  refine add_fin sok.fh fx ?_
  have h1 := tdiff (M.add_rn (fc_sum M a.h b.h).l (M.add_rn a.l b.l)).val
    ((fc_sum M a.h b.h).l.val + (M.add_rn a.l b.l).val)
  have h2 := abs_add_le (fc_sum M a.h b.h).h.val (M.add_rn (fc_sum M a.h b.h).l (M.add_rn a.l b.l)).val
  linarith

/-! ### Lemma M: `pmul` -/

lemma pmul_eq (a b : Pr) : pmul M a b = fc_sum M (fc_prod M a.h b.h).h
    (M.add_rn (fc_prod M a.h b.h).l (M.fma_rn a.l b.h (M.mul_rn a.h b.l))) := rfl

/-- The sizes before the last sum. `W = |ah bh|`. -/
private lemma mul_core {ah al bh bl p e m f : ℝ} (near : |p + e - ah * bh| ≤ etaMin / 2) (he : |e| ≤ u * |p|)
    (ha : |al| ≤ u * |ah|) (hb : |bl| ≤ u * |bh|) (hm : |m - ah * bl| ≤ u * |ah * bl| + etaMin / 2)
    (hf : |f - (al * bh + m)| ≤ u * |al * bh + m| + etaMin / 2) :
    |p| ≤ 1.001 * |ah * bh| + etaMin ∧ |al * bh + m| ≤ 2.002 * (u * |ah * bh|) + etaMin ∧
    |e + f| ≤ 3.007 * (u * |ah * bh|) + 1.02 * etaMin ∧
    |p + (e + f) - (ah + al) * (bh + bl)| ≤ 4.01 * (u * (u * |ah * bh|)) + 1.501 * etaMin := by
  have η0 := etaMin_pos
  have u0 := u_nonneg
  have W0 : 0 ≤ |ah * bh| := abs_nonneg _
  have w0 : 0 ≤ u * |ah * bh| := mul_nonneg u0 W0
  have w1 := u_mul W0
  have w2 := u_mul w0
  have η1 := u_mul η0.le
  have c1 : |al * bh| ≤ u * |ah * bh| := by
    rw [abs_mul, abs_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have c2 : |ah * bl| ≤ u * |ah * bh| := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg ah)
    linarith
  have c3 : |al * bl| ≤ u * (u * |ah * bh|) := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul ha hb (abs_nonneg _) (mul_nonneg u0 (abs_nonneg _))
    linarith
  have hp : |p| ≤ 1.001 * (|ah * bh| + etaMin / 2) := by
    refine absorb (abs_nonneg _) ?_
    have h1 := tsub (p + e - ah * bh + ah * bh) e
    rw [show p + e - ah * bh + ah * bh - e = p by ring] at h1
    have h2 := abs_add_le (p + e - ah * bh) (ah * bh)
    linarith
  have e1 := u_mono hp
  have m1 := u_mono c2
  have m2 := tdiff m (ah * bl)
  have g : |al * bh + m| ≤ 2.0006 * (u * |ah * bh|) + etaMin / 2 := by
    have := abs_add_le (al * bh) m; linarith
  have g1 := u_mono g
  have f2 := tdiff f (al * bh + m)
  have ef := abs_add_le e f
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have split : p + (e + f) - (ah + al) * (bh + bl)
      = (p + e - ah * bh) + (f - (al * bh + m)) + (m - ah * bl) - al * bl := by ring
  rw [split]
  have t1 := tsub ((p + e - ah * bh) + (f - (al * bh + m)) + (m - ah * bl)) (al * bl)
  have t2 := abs_add_le ((p + e - ah * bh) + (f - (al * bh + m))) (m - ah * bl)
  have t3 := abs_add_le (p + e - ah * bh) (f - (al * bh + m))
  have w3 : 0 ≤ u * (u * |ah * bh|) := mul_nonneg u0 w0
  linarith

/-- **Lemma M**, from a finite result. -/
theorem pmul_of_fin {a b : Pr} (ha : |a.l.val| ≤ u * |a.h.val|) (hb : |b.l.val| ≤ u * |b.h.val|)
    (hf : (pmul M a b).h.IsFin) :
    a.IsFin ∧ b.IsFin ∧ (pmul M a b).Ok ∧
      |(pmul M a b).val - a.val * b.val| ≤ 8 * u ^ 2 * |a.val * b.val| + 2 * etaMin := by
  rw [pmul_eq] at hf ⊢
  have hf' := hf
  rw [fc_sum_h] at hf'
  obtain ⟨-, fx⟩ := add_rn_isFin_args M hf'
  obtain ⟨fe, ff⟩ := add_rn_isFin_args M fx
  obtain ⟨fal, -, fm⟩ := fma_rn_isFin_args M ff
  obtain ⟨-, fbl⟩ := mul_rn_isFin_args M fm
  obtain ⟨fah, fbh, pok, near, -⟩ := fc_prod_of_fin (fc_prod_h_of_l fe)
  obtain ⟨-, -, k3, k4⟩ := mul_core near pok.small ha hb (mul_rn_abs_err M fm) (fma_err ff)
  have hx := add_rn_rel_err M fx
  have wa := Pr.abs_h_le_val ha
  have wb := Pr.abs_h_le_val hb
  set p := (fc_prod M a.h b.h).h
  set e := (fc_prod M a.h b.h).l
  set f := M.fma_rn a.l b.h (M.mul_rn a.h b.l)
  set x := M.add_rn e f
  set W := |a.h.val * b.h.val| with hW
  have η0 := etaMin_pos
  have W0 : 0 ≤ W := abs_nonneg _
  have w0 : 0 ≤ u * W := mul_nonneg u_nonneg W0
  have w1 := u_mul W0
  have w2 := u_mul w0
  have η1 := u_mul η0.le
  have xerr := hx.trans (u_mono k3)
  have small : |x.val| < omegaMax := by
    have h1 := tdiff x.val (e.val + f.val)
    have h4 : |p.val| ≤ omegaMax := abs_val_le_omegaMax pok.fh
    have h5 : |p.val + e.val - a.h.val * b.h.val| ≤ etaMin / 2 := near
    have h6 := tsub (p.val + e.val) (p.val + e.val - a.h.val * b.h.val)
    rw [sub_sub_cancel] at h6
    have h7 := abs_add_le p.val e.val
    have h8 : |e.val| ≤ u * |p.val| := pok.small
    have h9 := u_mul (abs_nonneg p.val)
    linarith [two_le_omegaMax, eta_le_one]
  obtain ⟨-, -, ok, val⟩ := fc_sum_of_fin hf small
  refine ⟨⟨fah, fal⟩, ⟨fbh, fbl⟩, ok, ?_⟩
  rw [val]
  have split : p.val + x.val - a.val * b.val
      = (x.val - (e.val + f.val)) + (p.val + (e.val + f.val) - (a.h.val + a.l.val) * (b.h.val + b.l.val)) := by
    unfold Pr.val; ring
  rw [split]
  have h1 := abs_add_le (x.val - (e.val + f.val))
    (p.val + (e.val + f.val) - (a.h.val + a.l.val) * (b.h.val + b.l.val))
  have h2 : W ≤ 1.003 * |a.val * b.val| := by
    rw [hW, abs_mul, abs_mul]
    have := mul_le_mul wa wb (abs_nonneg _) (by positivity)
    have := mul_nonneg (abs_nonneg a.val) (abs_nonneg b.val)
    linarith
  have h3 := u_mono (u_mono h2)
  have h4 : 0 ≤ u * (u * |a.val * b.val|) := by have := u_nonneg; positivity
  have h5 : 8 * u ^ 2 * |a.val * b.val| = 8 * (u * (u * |a.val * b.val|)) := by ring
  rw [h5]; linarith

/-- **Lemma M** for finite arguments with a product of moderate size. -/
theorem pmul_ok {a b : Pr} (ha : a.Ok) (hb : b.Ok) (s : |a.h.val * b.h.val| ≤ big) :
    (pmul M a b).Ok ∧ |(pmul M a b).val - a.val * b.val| ≤ 8 * u ^ 2 * |a.val * b.val| + 2 * etaMin := by
  refine (pmul_of_fin ha.small hb.small ?_).2.2
  have B := big_le
  have B1 := one_le_big
  have η1 := eta_le_one
  have η0 := etaMin_pos
  have w := u_mul (abs_nonneg (a.h.val * b.h.val))
  have w0 : 0 ≤ u * |a.h.val * b.h.val| := mul_nonneg u_nonneg (abs_nonneg _)
  obtain ⟨pok, near, -⟩ := fc_prod_ok (M := M) ha.fh hb.fh (by linarith)
  have fm : (M.mul_rn a.h b.l).IsFin := mul_fin ha.fh hb.fl (by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hb.small (abs_nonneg a.h.val)
    have h2 : |a.h.val| * (u * |b.h.val|) = u * |a.h.val * b.h.val| := by rw [abs_mul]; ring
    linarith)
  have hm := mul_rn_abs_err M fm
  -- the argument of `fma` is bounded with a stand-in for its result
  have k2 := (mul_core (f := a.l.val * b.h.val + (M.mul_rn a.h b.l).val) near pok.small ha.small hb.small hm
    (by rw [sub_self, abs_zero]; have := u_nonneg; positivity)).2.1
  have ff : (M.fma_rn a.l b.h (M.mul_rn a.h b.l)).IsFin := fma_fin ha.fl hb.fh fm (by linarith)
  obtain ⟨k1, -, k3, -⟩ := mul_core near pok.small ha.small hb.small hm (fma_err ff)
  have fx := add_fin (M := M) pok.fl ff (by linarith)
  have hx := add_rn_rel_err M fx
  have hx' := u_mul (abs_nonneg ((fc_prod M a.h b.h).l.val + (M.fma_rn a.l b.h (M.mul_rn a.h b.l)).val))
  rw [pmul_eq, fc_sum_h]
  refine add_fin pok.fh fx ?_
  have h1 := tdiff (M.add_rn (fc_prod M a.h b.h).l (M.fma_rn a.l b.h (M.mul_rn a.h b.l))).val
    ((fc_prod M a.h b.h).l.val + (M.fma_rn a.l b.h (M.mul_rn a.h b.l)).val)
  have h2 := abs_add_le (fc_prod M a.h b.h).h.val
    (M.add_rn (fc_prod M a.h b.h).l (M.fma_rn a.l b.h (M.mul_rn a.h b.l))).val
  linarith

/-! ### Lemma R: `proot` -/

/-- `H = R0²` is the first number, `s` its rounded root, `d` the exact rest `H + al - s²`. -/
private lemma root_core {R0 al s p e r1 r2 r3 : ℝ} (R0pos : 0 < R0) (hs : |s - R0| ≤ u * R0)
    (hp : p + e = s * s) (he : |p - s * s| ≤ u * (s * s)) (hal : |al| ≤ u * (R0 * R0))
    (h1 : |r1 - (R0 * R0 - p)| ≤ u * |R0 * R0 - p|) (h2 : |r2 - (r1 - e)| ≤ u * |r1 - e|)
    (h3 : |r3 - (r2 + al)| ≤ u * |r2 + al|) :
    0 < s ∧ R0 ≤ 1.001 * s ∧ |R0 * R0 + al - s * s| ≤ 3.007 * (u * (s * s)) ∧
    |r3 - (R0 * R0 + al - s * s)| ≤ 8.1 * (u * (u * (s * s))) ∧ |r3| ≤ 3.05 * (u * (s * s)) ∧
    |R0 * R0 - p| ≤ 3.007 * (u * (s * s)) ∧ |r1 - e| ≤ 2.01 * (u * (s * s)) ∧
    |r2 + al| ≤ 3.03 * (u * (s * s)) := by
  have u0 := u_nonneg
  have uR := u_mul R0pos.le
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have spos : 0 < s := by linarith
  have R1 : R0 ≤ 1.0006 * s := by linarith
  have q0 : 0 ≤ u * (s * s) := by positivity
  have q1 := u_mul q0
  have q2 := u_mul (mul_nonneg u0 q0)
  -- the first number against `s²`
  have HQ : |R0 * R0 - s * s| ≤ 2.003 * (u * (s * s)) := by
    have e1 : R0 * R0 - s * s = -(s - R0) * (s + R0) := by ring
    rw [e1, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < s + R0)]
    have a1 : |s - R0| ≤ 1.0006 * (u * s) := by have := u_mono R1; linarith
    have a2 : s + R0 ≤ 2.0006 * s := by linarith
    have a3 := mul_le_mul a1 a2 (by linarith) (by positivity)
    have a4 : 1.0006 * (u * s) * (2.0006 * s) = 1.0006 * 2.0006 * (u * (s * s)) := by ring
    rw [a4] at a3; linarith
  have H1 : R0 * R0 ≤ 1.0021 * (s * s) := by
    have := mul_le_mul R1 R1 R0pos.le (by positivity)
    have : 0 < s * s := by positivity
    linarith
  have al1 : |al| ≤ 1.0021 * (u * (s * s)) := by have := u_mono H1; linarith
  have Hp : |R0 * R0 - p| ≤ 3.004 * (u * (s * s)) := by
    have := abs_sub_le (R0 * R0) (s * s) p
    rw [abs_sub_comm (s * s) p] at this; linarith
  have g1 := h1.trans (u_mono Hp)
  have E1 : r1 - e = (r1 - (R0 * R0 - p)) + (R0 * R0 - s * s) := by linarith
  have G1 : |r1 - e| ≤ 2.006 * (u * (s * s)) := by
    rw [E1]; have := abs_add_le (r1 - (R0 * R0 - p)) (R0 * R0 - s * s); linarith
  have g2 := h2.trans (u_mono G1)
  have D : |R0 * R0 + al - s * s| ≤ 3.0061 * (u * (s * s)) := by
    have := abs_add_le (R0 * R0 - s * s) al
    rw [show R0 * R0 - s * s + al = R0 * R0 + al - s * s by ring] at this; linarith
  have E2 : r2 + al - (R0 * R0 + al - s * s) = (r2 - (r1 - e)) + (r1 - (R0 * R0 - p)) := by linarith
  have G2 : |r2 + al - (R0 * R0 + al - s * s)| ≤ 5.01 * (u * (u * (s * s))) := by
    rw [E2]; have := abs_add_le (r2 - (r1 - e)) (r1 - (R0 * R0 - p)); linarith
  have G3 : |r2 + al| ≤ 3.02 * (u * (s * s)) := by
    have := tdiff (r2 + al) (R0 * R0 + al - s * s); linarith
  have g3 := h3.trans (u_mono G3)
  have G4 : |r3 - (R0 * R0 + al - s * s)| ≤ 8.1 * (u * (u * (s * s))) := by
    have := abs_sub_le r3 (r2 + al) (R0 * R0 + al - s * s)
    have : 0 ≤ u * (u * (s * s)) := mul_nonneg u0 q0
    linarith
  have G5 : |r3| ≤ 3.05 * (u * (s * s)) := by have := tdiff r3 (r2 + al); linarith
  exact ⟨spos, by linarith, by linarith, G4, G5, by linarith, by linarith, by linarith⟩

/-- From the quotient `q` to the root `R` of `a = s² + d`. -/
private lemma root_last {s d r3 q R : ℝ} (spos : 0 < s) (tiny : etaMin ≤ u ^ 2 * s / 10)
    (hd : |d| ≤ 3.007 * (u * (s * s))) (h3 : |r3 - d| ≤ 8.1 * (u * (u * (s * s))))
    (h3' : |r3| ≤ 3.05 * (u * (s * s))) (hq : |q - r3 / (2 * s)| ≤ u * |r3 / (2 * s)| + etaMin / 2)
    (Rpos : 0 ≤ R) (hR : R * R = s * s + d) :
    |s + q - R| ≤ 10 * u ^ 2 * R ∧ |q| ≤ 2 * (u * s) := by
  have u0 := u_nonneg
  have us0 : 0 ≤ u * s := by positivity
  have uus0 : 0 ≤ u * (u * s) := by positivity
  have us1 := u_mul spos.le
  have us2 := u_mul us0
  have two : (0 : ℝ) < 2 * s := by linarith
  -- a quotient by `2 s` of a number of size `k s s`
  have quot : ∀ {x k : ℝ}, |x| ≤ k * (s * s) → |x / (2 * s)| ≤ k / 2 * s := by
    intro x k h
    rw [abs_div, abs_of_pos two, div_le_iff₀ two]
    linarith
  have g1 : |r3 / (2 * s)| ≤ 1.525 * (u * s) := by
    have := quot (x := r3) (k := 3.05 * u) (by linarith); linarith
  have g2 : |(r3 - d) / (2 * s)| ≤ 4.05 * (u * (u * s)) := by
    have := quot (x := r3 - d) (k := 8.1 * (u * u)) (by linarith); linarith
  set D := d / (2 * s) with hD
  have g3 : |D| ≤ 1.504 * (u * s) := by
    have := quot (x := d) (k := 3.007 * u) (by linarith); linarith
  have D2 : D * (2 * s) = d := div_mul_cancel₀ d two.ne'
  have DD : D * D ≤ 2.27 * (u * s) * (u * s) := by
    have := mul_le_mul g3 g3 (abs_nonneg _) (by positivity)
    rw [abs_mul_abs_self] at this
    have : 0 ≤ (u * s) * (u * s) := by positivity
    linarith
  obtain ⟨D3, D4⟩ := abs_le.1 g3
  have Rs : 0.99 * s ≤ R := by
    by_contra h
    push Not at h
    have a1 := mul_le_mul h.le h.le Rpos (by positivity)
    have a2 := (abs_le.1 hd).1
    have a3 := u_mul (x := s * s) (by positivity)
    have a4 : 0 < s * s := by positivity
    linarith
  have key : |s + D - R| * (s + D + R) = D * D := by
    have pos : 0 ≤ s + D + R := by linarith
    have e : (s + D - R) * (s + D + R) = D * D := by linear_combination D2 - hR
    rw [← abs_of_nonneg pos, ← abs_mul, e, abs_mul_self]
  have last : |s + D - R| ≤ 1.2 * (u * (u * s)) := by
    have a1 : |s + D - R| * (1.95 * s) ≤ |s + D - R| * (s + D + R) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have a2 : 2.27 * (u * s) * (u * s) ≤ 1.2 * (u * (u * s)) * (1.95 * s) := by
      have : 0 ≤ u * (u * s) * s := by positivity
      linarith
    exact le_of_mul_le_mul_right (by linarith) (by positivity : (0 : ℝ) < 1.95 * s)
  have q1 := u_mono g1
  have η : etaMin ≤ u * (u * s) / 10 := by linarith
  constructor
  · have split : s + q - R = (q - r3 / (2 * s)) + (r3 - d) / (2 * s) + (s + D - R) := by
      rw [hD, sub_div]; ring
    rw [split]
    have t1 := abs_add_le ((q - r3 / (2 * s)) + (r3 - d) / (2 * s)) (s + D - R)
    have t2 := abs_add_le (q - r3 / (2 * s)) ((r3 - d) / (2 * s))
    have t3 := u_mono (u_mono Rs)
    have : 10 * u ^ 2 * R = 10 * (u * (u * R)) := by ring
    rw [this]; linarith
  · have := tdiff q (r3 / (2 * s)); linarith

/-- **Lemma R.** Below `2^-900` the kernel never comes: the only call is `cofactor`, where `a` is 0 or at least about
`2^-53`. The upper limit is not in the design; without it `s * s` can overflow. -/
theorem proot_ok {a : Pr} (ha : a.Ok) (lo : (2 : ℝ) ^ (-900 : ℤ) ≤ a.h.val) (hi : a.h.val ≤ big) :
    (proot M a).Ok ∧ |(proot M a).val - Real.sqrt a.val| ≤ 10 * u ^ 2 * Real.sqrt a.val := by
  have B := big_le
  have B1 := one_le_big
  have H0 : 0 < a.h.val := lt_of_lt_of_le (by positivity) lo
  have ne : ¬ (a.h.IsFin ∧ a.h.val = 0) := fun h => H0.ne' h.2
  set R0 := Real.sqrt a.h.val with hR0
  have R0pos : 0 < R0 := Real.sqrt_pos.2 H0
  have RR : R0 * R0 = a.h.val := Real.mul_self_sqrt H0.le
  have R0lo : (2 : ℝ) ^ (-450 : ℤ) ≤ R0 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (-450 : ℤ) + -450 = -900 by norm_num]; exact lo
  have R0hi : R0 ≤ big := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left B1 (by linarith : 0 ≤ big)
    rw [sq]; linarith
  -- the rounded root
  have fs : (M.sqrt_rn a.h).IsFin := by
    rw [sqrt_rn_finite M ha.fh H0.le, roundRNVal_isFin_iff]
    exact abs_rn_le_omegaMax M (by rw [abs_of_pos R0pos]; linarith)
  have sv := sqrt_rn_val M fs
  rw [← hR0] at sv
  set s := M.sqrt_rn a.h with hs
  have serr : |s.val - R0| ≤ u * R0 := by
    rw [sv]
    exact rn_rel_err_pos M (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) R0lo)
  have uR := u_mul R0pos.le
  obtain ⟨s1, s2⟩ := abs_le.1 serr
  have spos : 0 < s.val := by linarith
  have ssH : s.val * s.val ≤ 1.01 * a.h.val := by
    have : s.val ≤ 1.0005 * R0 := by linarith
    have := mul_le_mul this this spos.le (by positivity)
    rw [← RR]; have : 0 < R0 * R0 := by positivity
    linarith
  have ss0 : 0 < s.val * s.val := by positivity
  -- its square without error
  obtain ⟨pok, -, pex⟩ := fc_prod_ok (M := M) fs fs (by rw [abs_of_pos ss0]; linarith)
  have pval := pex (Or.inr (by
    rw [abs_of_pos ss0]
    have a1 : (2 : ℝ) ^ (-451 : ℤ) ≤ s.val := by
      have : (2 : ℝ) ^ (-450 : ℤ) = 2 * (2 : ℝ) ^ (-451 : ℤ) := by
        rw [show (-450 : ℤ) = 1 + -451 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      have : 0 < (2 : ℝ) ^ (-451 : ℤ) := by positivity
      linarith
    have a2 := mul_le_mul a1 a1 (by positivity) spos.le
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at a2
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) a2))
  have perr : |(fc_prod M s s).h.val - s.val * s.val| ≤ u * (s.val * s.val) := by
    rw [fc_prod_h, mul_rn_val M (by rw [← fc_prod_h]; exact pok.fh)]
    have lo2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ s.val * s.val := by
      have a1 : (2 : ℝ) ^ (-451 : ℤ) ≤ s.val := by
        have : (2 : ℝ) ^ (-450 : ℤ) = 2 * (2 : ℝ) ^ (-451 : ℤ) := by
          rw [show (-450 : ℤ) = 1 + -451 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        have : 0 < (2 : ℝ) ^ (-451 : ℤ) := by positivity
        linarith
      have a2 := mul_le_mul a1 a1 (by positivity) spos.le
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at a2
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) a2
    exact rn_rel_err_pos M lo2
  set p := (fc_prod M s s).h with hp
  set e := (fc_prod M s s).l with he
  have pe : p.val + e.val = s.val * s.val := pval
  have hal : |a.l.val| ≤ u * (R0 * R0) := by
    have := ha.small; rwa [abs_of_pos H0, ← RR] at this
  have uss := u_mul ss0.le
  have uss0 : 0 ≤ u * (s.val * s.val) := by have := u_nonneg; positivity
  have uuss := u_mul uss0
  -- the four rounded steps are finite, one after the other
  have c1 := root_core (r1 := R0 * R0 - p.val) (r2 := R0 * R0 - p.val - e.val)
    (r3 := R0 * R0 - p.val - e.val + a.l.val) R0pos serr pe perr hal
    (by rw [sub_self, abs_zero]; have := u_nonneg; positivity)
    (by rw [sub_self, abs_zero]; have := u_nonneg; positivity)
    (by rw [sub_self, abs_zero]; have := u_nonneg; positivity)
  have f1 : (M.sub_rn a.h p).IsFin := sub_fin ha.fh pok.fh (by rw [← RR]; linarith [c1.2.2.2.2.2.1])
  have e1 := sub_rn_rel_err M f1
  rw [← RR] at e1
  have c2 := root_core (r1 := (M.sub_rn a.h p).val) (r2 := (M.sub_rn a.h p).val - e.val)
    (r3 := (M.sub_rn a.h p).val - e.val + a.l.val) R0pos serr pe perr hal e1
    (by rw [sub_self, abs_zero]; have := u_nonneg; positivity)
    (by rw [sub_self, abs_zero]; have := u_nonneg; positivity)
  have f2 : (M.sub_rn (M.sub_rn a.h p) e).IsFin := sub_fin f1 pok.fl (by linarith [c2.2.2.2.2.2.2.1])
  have e2 := sub_rn_rel_err M f2
  have c3 := root_core (r2 := (M.sub_rn (M.sub_rn a.h p) e).val)
    (r3 := (M.sub_rn (M.sub_rn a.h p) e).val + a.l.val) R0pos serr pe perr hal e1 e2
    (by rw [sub_self, abs_zero]; have := u_nonneg; positivity)
  have f3 : (M.add_rn (M.sub_rn (M.sub_rn a.h p) e) a.l).IsFin :=
    add_fin f2 ha.fl (by linarith [c3.2.2.2.2.2.2.2])
  have e3 := add_rn_rel_err M f3
  obtain ⟨-, R0s, hd, g4, g5, -, -, -⟩ := root_core R0pos serr pe perr hal e1 e2 e3
  set r3 := M.add_rn (M.sub_rn (M.sub_rn a.h p) e) a.l with hr3
  -- `2 s` is exact
  have two : IsFloat64 (float64Two.val * s.val) := by
    rw [val_float64Two]
    obtain ⟨m, k, hm, hk, h⟩ := isFloat64Unbounded_val fs
    refine ⟨⟨m, k + 1, hm, by omega, ?_⟩, ?_⟩
    · rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    · rw [abs_of_pos (by linarith)]; linarith
  have ft : (M.mul_rn float64Two s).IsFin ∧ (M.mul_rn float64Two s).val = 2 * s.val := by
    rw [mul_rn_of_exact M isFin_float64Two fs two]
    exact ⟨trivial, by rw [val_finite, val_float64Two]⟩
  have quot : |r3.val / (2 * s.val)| ≤ s.val := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * s.val), div_le_iff₀ (by linarith)]
    linarith
  have fq : (M.div_rn r3 (M.mul_rn float64Two s)).IsFin :=
    div_fin f3 ft.1 (by rw [ft.2]; exact (by linarith : (0 : ℝ) < 2 * s.val).ne') (by rw [ft.2]; linarith)
  have eq := div_err f3 ft.1 fq
  rw [ft.2] at eq
  have aval : a.val = s.val * s.val + (R0 * R0 + a.l.val - s.val * s.val) := by unfold Pr.val; rw [RR]; ring
  have apos : 0 ≤ a.val := by
    rw [aval]; linarith [(abs_le.1 hd).1]
  have tiny : etaMin ≤ u ^ 2 * s.val / 10 := by
    have a1 : (2 : ℝ) ^ (-460 : ℤ) ≤ s.val / 10 := by
      have : (2 : ℝ) ^ (-450 : ℤ) = 1024 * (2 : ℝ) ^ (-460 : ℤ) := by
        rw [show (-450 : ℤ) = 10 + -460 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          show (2 : ℝ) ^ (10 : ℤ) = 1024 by norm_num]
      have : 0 < (2 : ℝ) ^ (-460 : ℤ) := by positivity
      linarith
    have a2 := mul_le_mul_of_nonneg_left a1 (sq_nonneg u)
    linarith [eta_le]
  obtain ⟨err, qs⟩ := root_last spos tiny hd g4 g5 eq (Real.sqrt_nonneg a.val)
    (by rw [Real.mul_self_sqrt apos]; exact aval)
  have us := u_mul spos.le
  have out : proot M a = fc_sum M s (M.div_rn r3 (M.mul_rn float64Two s)) := by
    unfold proot; rw [if_neg ne]
  obtain ⟨ok, val⟩ := fc_sum_ok (M := M) fs fq
    (by have := abs_add_le s.val (M.div_rn r3 (M.mul_rn float64Two s)).val
        rw [abs_of_pos spos] at this; linarith)
    (by linarith)
  rw [out, val]
  exact ⟨ok, err⟩

lemma proot_zero {a : Pr} (hf : a.h.IsFin) (h0 : a.h.val = 0) : proot M a = ⟨float64Zero, float64Zero⟩ := by
  unfold proot; rw [if_pos ⟨hf, h0⟩]

/-! ### Horner -/

/-- The polynomial with coefficients `g_0, g_1, ...`. -/
def poly : List ℝ → ℝ → ℝ
  | [], _ => 0
  | g :: gs, z => g + z * poly gs z

/-- The pair `c` is the coefficient `g` with a relative error of at most `u² = 2^-106`. -/
structure Near (c : Pr) (g : ℝ) : Prop where
  ok : c.Ok
  err : |c.val - g| ≤ u ^ 2 * |g|
  lo : (2 : ℝ) ^ (-200 : ℤ) ≤ |g|
  hi : |g| ≤ 1

/-- The pairs `cs` are the coefficients `gs`, and each coefficient is at most `ρ` times the one before. -/
inductive Coef (ρ : ℝ) : List Pr → List ℝ → Prop
  | last {c : Pr} {g : ℝ} (h : Near c g) : Coef ρ [c] [g]
  | cons {c c' : Pr} {cs : List Pr} {g g' : ℝ} {gs : List ℝ} (h : Near c g) (r : |g'| ≤ ρ * |g|)
      (t : Coef ρ (c' :: cs) (g' :: gs)) : Coef ρ (c :: c' :: cs) (g :: g' :: gs)

/-- The exact polynomial is at most `G` times its first coefficient. -/
theorem abs_poly_le {ρ Z G x : ℝ} {cs : List Pr} {gs : List ℝ} (hc : Coef ρ cs gs) (Z0 : 0 ≤ Z) (G0 : 0 ≤ G)
    (hx : |x| ≤ Z) (hG : 1 + ρ * Z * G ≤ G) (hρ : 0 ≤ ρ) : |poly gs x| ≤ G * |gs.headI| := by
  induction hc with
  | @last c g h =>
    have : 0 ≤ ρ * Z * G := by positivity
    simp only [poly, mul_zero, add_zero, List.headI]
    exact le_mul_of_one_le_left (abs_nonneg g) (by linarith)
  | @cons c c' cs g g' gs h r t ih =>
    simp only [List.headI] at ih ⊢
    change |g + x * poly (g' :: gs) x| ≤ G * |g|
    have a1 := abs_add_le g (x * poly (g' :: gs) x)
    rw [abs_mul] at a1
    have a2 := mul_le_mul hx ih (abs_nonneg _) Z0
    have a3 := mul_le_mul_of_nonneg_left r (mul_nonneg Z0 G0)
    have a4 := mul_le_mul_of_nonneg_right hG (abs_nonneg g)
    linarith

/-- Two arguments: the exact polynomial changes by at most `L |x - y|` times its first coefficient. -/
theorem abs_poly_sub_le {ρ Z G L x y : ℝ} {cs : List Pr} {gs : List ℝ} (hc : Coef ρ cs gs) (Z0 : 0 ≤ Z) (G0 : 0 ≤ G)
    (L0 : 0 ≤ L) (hx : |x| ≤ Z) (hy : |y| ≤ Z) (hG : 1 + ρ * Z * G ≤ G) (hL : ρ * G + ρ * Z * L ≤ L) (hρ : 0 ≤ ρ) :
    |poly gs x - poly gs y| ≤ L * |x - y| * |gs.headI| := by
  induction hc with
  | @last c g h =>
    simp only [poly, mul_zero, add_zero, List.headI, sub_self, abs_zero]
    positivity
  | @cons c c' cs g g' gs h r t ih =>
    have ip := abs_poly_le t Z0 G0 hy hG hρ
    simp only [List.headI] at ih ip ⊢
    change |g + x * poly (g' :: gs) x - (g + y * poly (g' :: gs) y)| ≤ L * |x - y| * |g|
    have e : g + x * poly (g' :: gs) x - (g + y * poly (g' :: gs) y)
        = x * (poly (g' :: gs) x - poly (g' :: gs) y) + (x - y) * poly (g' :: gs) y := by ring
    rw [e]
    have a1 := abs_add_le (x * (poly (g' :: gs) x - poly (g' :: gs) y)) ((x - y) * poly (g' :: gs) y)
    rw [abs_mul, abs_mul (x - y)] at a1
    have a2 := mul_le_mul hx ih (abs_nonneg _) Z0
    have a3 := mul_le_mul_of_nonneg_left ip (abs_nonneg (x - y))
    have a4 := mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ Z * (L * |x - y|) + |x - y| * G)
    have a5 := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ |x - y| * |g|)
    linarith

/-- **Horner.** Let `|z| ≤ Z ≤ 1`, and let `G` and `K` satisfy the two inequalities `hG` (then `|p(z)| ≤ G |g_0|`) and
`hK`. Then `horner` errs by at most `K u² |g_0|` against the exact polynomial at the number of the pair `z`. -/
theorem horner_ok {ρ Z G K : ℝ} {cs : List Pr} {gs : List ℝ} {z : Pr} (hc : Coef ρ cs gs) (hz : z.Ok)
    (hZ : |z.val| ≤ Z) (Z1 : Z ≤ 1) (hρ : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (G0 : 0 ≤ G) (G2 : G ≤ 4) (K0 : 0 ≤ K) (K1 : K ≤ 1000)
    (hG : 1 + ρ * Z * G ≤ G) (hK : 5.1 + 12.1 * (ρ * Z * G) + ρ * Z * K ≤ K) :
    (horner M cs z).Ok ∧ |(horner M cs z).val - poly gs z.val| ≤ K * u ^ 2 * |gs.headI| := by
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hZ
  have u0 := u_nonneg
  have B := one_le_big
  have B10 : 10 ≤ big := by
    have h : (2 : ℝ) ^ (10 : ℤ) ≤ big := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (10 : ℤ) = 1024 by norm_num] at h
    linarith
  have uu : u ^ 2 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
  have uu0 : 0 ≤ u ^ 2 := sq_nonneg u
  have τ0 : 0 ≤ ρ * Z := mul_nonneg hρ Z0
  have τ1 : ρ * Z ≤ 1 := by simpa using mul_le_mul ρ1 Z1 Z0 zero_le_one
  have τG0 : 0 ≤ ρ * Z * G := mul_nonneg τ0 G0
  induction hc with
  | @last c g h =>
    refine ⟨h.ok, ?_⟩
    simp only [horner, poly, mul_zero, add_zero, List.headI]
    have := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg τ0 K0] : 1 ≤ K) (mul_nonneg uu0 (abs_nonneg g))
    linarith [h.err]
  | @cons c c' cs g g' gs h r t ih =>
    obtain ⟨qok, qerr⟩ := ih
    have pb := abs_poly_le t Z0 G0 hZ hG hρ
    simp only [List.headI] at qerr pb ⊢
    change (padd M c (pmul M z (horner M (c' :: cs) z))).Ok ∧
      |(padd M c (pmul M z (horner M (c' :: cs) z))).val - (g + z.val * poly (g' :: gs) z.val)| ≤ K * u ^ 2 * |g|
    set q := horner M (c' :: cs) z
    set P := poly (g' :: gs) z.val
    have g0 : 0 ≤ |g| := abs_nonneg g
    have g0' : 0 ≤ |g'| := abs_nonneg g'
    have g1' : |g'| ≤ 1 := by
      have := mul_le_mul ρ1 h.hi g0 zero_le_one; linarith
    have Ku : K * u ^ 2 ≤ 1 / 10 ^ 4 := by
      have := mul_le_mul K1 uu uu0 (by norm_num); linarith
    -- the size of the last value and of the product
    have qs : |q.val| ≤ (G + 1 / 10 ^ 4) * |g'| := by
      have a1 := tdiff q.val P
      have a2 := mul_le_mul_of_nonneg_right Ku g0'
      linarith
    have Zg : Z * |g'| ≤ ρ * Z * |g| := by
      have := mul_le_mul_of_nonneg_left r Z0; linarith
    have τg : ρ * Z * |g| ≤ |g| := by
      have := mul_le_mul_of_nonneg_right τ1 g0; linarith
    have zq : |z.val * q.val| ≤ (ρ * Z * G + 1 / 10 ^ 4) * |g| := by
      rw [abs_mul]
      have a1 := mul_le_mul hZ qs (abs_nonneg _) Z0
      have a2 := mul_le_mul_of_nonneg_left Zg (by linarith : 0 ≤ G + 1 / 10 ^ 4)
      linarith
    have sz := Pr.abs_h_le_val hz.small
    have sq := Pr.abs_h_le_val qok.small
    have q5 : |q.val| ≤ 5 := by
      have := mul_le_mul (by linarith : G + 1 / 10 ^ 4 ≤ 4.5) g1' g0' (by norm_num); linarith
    obtain ⟨mok, merr⟩ := pmul_ok (M := M) hz qok (by
      rw [abs_mul]
      have := mul_le_mul (by linarith : |z.h.val| ≤ 1.001) (by linarith : |q.h.val| ≤ 5.1) (abs_nonneg _)
        (by norm_num)
      linarith)
    set m := pmul M z q
    have η : 2 * etaMin ≤ u ^ 2 * |g| / 1000 := by
      have a1 : (2 : ℝ) ^ (-460 : ℤ) ≤ |g| / 2000 := by
        have e : (2 : ℝ) ^ (-200 : ℤ) = 2 ^ 20 * (2 : ℝ) ^ (-220 : ℤ) := by
          rw [show (-200 : ℤ) = 20 + -220 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            show (2 : ℝ) ^ (20 : ℤ) = 2 ^ 20 by norm_num]
        have e2 : (2 : ℝ) ^ (-460 : ℤ) ≤ (2 : ℝ) ^ (-220 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have e3 : 0 < (2 : ℝ) ^ (-220 : ℤ) := by positivity
        linarith [h.lo]
      have a2 := mul_le_mul_of_nonneg_left a1 uu0
      linarith [eta_le]
    have ug0 : 0 ≤ u ^ 2 * |g| := mul_nonneg uu0 g0
    have zq' := mul_le_mul_of_nonneg_left zq uu0
    have τGu : 0 ≤ ρ * Z * G * (u ^ 2 * |g|) := mul_nonneg τG0 ug0
    have G4 : ρ * Z * G ≤ 4 := by linarith
    have merr' : |m.val - z.val * q.val| ≤ 8 * (ρ * Z * G) * (u ^ 2 * |g|) + 0.002 * (u ^ 2 * |g|) := by linarith
    have ug1 : u ^ 2 * |g| ≤ |g| / 10 ^ 7 := by
      have := mul_le_mul_of_nonneg_right uu g0; linarith
    have ms : |m.val| ≤ (ρ * Z * G + 0.001) * |g| := by
      have a1 := tdiff m.val (z.val * q.val)
      have a2 := mul_le_mul_of_nonneg_right G4 ug0
      linarith
    have cs' : |c.val| ≤ 1.001 * |g| := by
      have := tdiff c.val g; linarith [h.err]
    have sc := Pr.abs_h_le_val h.ok.small
    have sm := Pr.abs_h_le_val mok.small
    have gh := h.hi
    have m5 : |m.val| ≤ 5 := by
      have := mul_le_mul (by linarith : ρ * Z * G + 0.001 ≤ 4.5) gh g0 (by norm_num); linarith
    obtain ⟨ok, err⟩ := padd_ok (M := M) h.ok mok (by linarith) (by linarith)
    refine ⟨ok, ?_⟩
    have split : (padd M c m).val - (g + z.val * P)
        = ((padd M c m).val - (c.val + m.val)) + (c.val - g) + (m.val - z.val * q.val) + z.val * (q.val - P) := by ring
    rw [split]
    have t1 := abs_add_le (((padd M c m).val - (c.val + m.val)) + (c.val - g) + (m.val - z.val * q.val))
      (z.val * (q.val - P))
    have t2 := abs_add_le (((padd M c m).val - (c.val + m.val)) + (c.val - g)) (m.val - z.val * q.val)
    have t3 := abs_add_le ((padd M c m).val - (c.val + m.val)) (c.val - g)
    have t4 : |z.val * (q.val - P)| ≤ ρ * Z * K * (u ^ 2 * |g|) := by
      rw [abs_mul]
      have a1 := mul_le_mul hZ qerr (abs_nonneg _) Z0
      have a2 := mul_le_mul_of_nonneg_left Zg (mul_nonneg K0 uu0)
      linarith
    have t5 := mul_le_mul_of_nonneg_left (add_le_add cs' ms) (by positivity : 0 ≤ 4 * u ^ 2)
    have t6 := mul_le_mul_of_nonneg_right hK ug0
    linarith [h.err]

end Common.FunctionCheck

#print axioms Common.FunctionCheck.padd_of_fin
#print axioms Common.FunctionCheck.padd_ok
#print axioms Common.FunctionCheck.pmul_of_fin
#print axioms Common.FunctionCheck.pmul_ok
#print axioms Common.FunctionCheck.proot_ok
#print axioms Common.FunctionCheck.horner_ok
#print axioms Common.FunctionCheck.abs_poly_sub_le
