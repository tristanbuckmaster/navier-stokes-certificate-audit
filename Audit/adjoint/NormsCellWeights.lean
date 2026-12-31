import Audit.adjoint.NormsCellNorms

/-!
# `cell_norms`: weights and factors (lines 204-211)

Helpers for `NormsCellTests.lean` and `NormsCellGrad.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus)
open adjoint.norms_stage (UP)
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

/-- `10^-324 ≤ 2^-1074`. -/
lemma eta_big : (1 : ℝ) / 10 ^ 250 / 10 ^ 74 ≤ etaMin := by
  have h : (2 : ℝ) ^ 1074 ≤ 10 ^ 250 * 10 ^ 74 := by
    calc (2 : ℝ) ^ 1074 = (2 ^ 93) ^ 11 * 2 ^ 51 := by rw [← pow_mul, ← pow_add]
      _ ≤ (10 ^ 28) ^ 11 * 10 ^ 16 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num) (by positivity) (by positivity)
      _ = 10 ^ 250 * 10 ^ 74 := by rw [← pow_mul, ← pow_add, ← pow_add]
  rw [etaMin_eq, show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, div_div, one_div]
  exact inv_anti₀ (pow_pos two_pos _) h

/-- `η` itself, between two powers of ten that `norm_num` can compare. -/
lemma eta_le : etaMin ≤ 1 / 10 ^ 250 / 10 ^ 73 := by
  have h := eta_small
  rwa [e323, show (10 : ℝ) ^ (323 / 2) * 10 ^ (323 - 323 / 2) = 10 ^ 250 * 10 ^ 73 by
    rw [← pow_add, ← pow_add], ← div_div] at h

/-- A number `≥ 0` below `2^400` rounds to a finite one. -/
lemma rn_fits (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (h : x ≤ (2 : ℝ) ^ (400 : ℤ)) : |M.rn x| ≤ omegaMax := by
  rw [abs_of_nonneg (rn_nonneg M x0)]
  have a := rn_mono M h
  rw [rn_of_unbounded M (isFloat64Unbounded_zpow (show (-1074 : ℤ) ≤ 400 by norm_num))] at a
  exact a.trans (two_zpow_le_omegaMax (by norm_num))

lemma small400 {x : ℝ} (h : x ≤ 10 ^ 100) : x ≤ (2 : ℝ) ^ (400 : ℤ) := h.trans big400

lemma add_fits (M : ArithModel) {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val)
    (h : a.val + b.val ≤ 10 ^ 100) : (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have f : (M.add_rn a b).IsFin :=
    (add_rn_isFin_iff M).2 ⟨fa, fb, rn_fits M (add_nonneg a0 b0) (small400 h)⟩
  exact ⟨f, add_rn_val M f⟩

lemma mul_fits (M : ArithModel) {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val)
    (h : a.val * b.val ≤ 10 ^ 100) : (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have f : (M.mul_rn a b).IsFin :=
    (mul_rn_isFin_iff M).2 ⟨fa, fb, rn_fits M (mul_nonneg a0 b0) (small400 h)⟩
  exact ⟨f, mul_rn_val M f⟩

/-- Upper bound of one rounding. -/
lemma rn_up (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) : M.rn x ≤ (1 + u) * x + etaMin / 2 := by
  have a := rn_le M x0
  linarith

lemma UP_up (M : ArithModel) : (UP M).val ≤ 1 + 2 / 10 ^ 9 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 100 := eta_le.trans (by norm_num)
  obtain ⟨fin, -⟩ := UP_low M
  have big : ∀ x : ℝ, x ≤ 10 → x ≤ (2 : ℝ) ^ (400 : ℤ) := fun x h => small400 (h.trans (by norm_num))
  obtain ⟨f1, v1⟩ := lit_small M zero_le_one (big 1 (by norm_num))
  obtain ⟨f2, v2⟩ := lit_small M (x := 1 / 10 ^ 9) (by norm_num) (big _ (by norm_num))
  rw [rn_one] at v1
  have a := rn_up M (x := 1 / 10 ^ 9) (by norm_num)
  have n := rn_nonneg M (x := 1 / 10 ^ 9) (by norm_num)
  have v : (UP M).val = M.rn ((lit M 1).val + (lit M (1 / 10 ^ 9)).val) := add_rn_val M fin
  rw [v, v1, v2]
  have b := rn_up M (x := 1 + M.rn (1 / 10 ^ 9)) (add_nonneg zero_le_one n)
  have c : (1 + u) * (1 + M.rn (1 / 10 ^ 9)) ≤ (1 + u) * (1 + ((1 + u) * (1 / 10 ^ 9) + etaMin / 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have d : (1 + u) * (1 + ((1 + u) * (1 / 10 ^ 9) + 1 / 10 ^ 100 / 2)) + 1 / 10 ^ 100 / 2 ≤ 1 + 2 / 10 ^ 9 := by
    rw [hu]; norm_num
  have g : (1 + u) * (1 + ((1 + u) * (1 / 10 ^ 9) + etaMin / 2)) ≤
      (1 + u) * (1 + ((1 + u) * (1 / 10 ^ 9) + 1 / 10 ^ 100 / 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

lemma UP_nni (M : ArithModel) : NonNegOrInf (UP M) :=
  nonNegOrInf_of_fin (UP_low M).1 (le_trans (by norm_num) (UP_low M).2)

lemma UP_fin (M : ArithModel) : (UP M).IsFin ∧ 1 + 9 / 10 ^ 10 ≤ (UP M).val ∧ (UP M).val ≤ 1 + 2 / 10 ^ 9 :=
  ⟨(UP_low M).1, (UP_low M).2, UP_up M⟩

/-! ## Weights -/

lemma fabs_fin {a : Float64Val} (f : a.IsFin) : (fabs a).IsFin ∧ (fabs a).val = |a.val| := by
  have e : fabs a = open Classical in if a.val < 0 then a.neg else a := by
    cases a with
    | negInf => exact f.elim
    | _ => rfl
  rw [e]
  split_ifs with h
  · exact ⟨isFin_neg_iff.2 f, by rw [val_neg, abs_of_neg h]⟩
  · exact ⟨f, by rw [abs_of_nonneg (not_lt.1 h)]⟩

/-! ## The floor of an exact weight, from the data check `defect/ranges.py:236` -/

/-- One factor ball `(h, l, r)` and one node. The program forms `RN(RN(h - |l|) - r)`, takes the least of these numbers
and divides by `FACTOR` (lines 188-195 there; `FACTOR` is the same double as `UP`). So the least number `low` is at most
`RN(RN(RN(h - |l|) - r) / FACTOR)` at every node. If it is positive, it is at most four times the exact lower end. No
smallness of `l` or `r` is used. -/
lemma factor_floor (M : ArithModel) {h l r low : ℝ} (hr : IsFloat64Unbounded r) (low0 : 0 < low)
    (hlow : low ≤ M.rn (M.rn (M.rn (h - |l|) - r) / (UP M).val)) : low ≤ 4 * (h - |l| - r) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have G := (UP_fin M).2.1
  set U := (UP M).val with hU
  set x := h - |l| with hx
  set d := M.rn x with hd
  set c := M.rn (d - r) with hc
  have U0 : 0 < U := lt_of_lt_of_le (by norm_num) G
  have zero : M.rn 0 = 0 := by
    have a := M.rn_nearest 0 0 ⟨0, 0, by norm_num, by norm_num, by simp⟩
    simpa using a
  have c0 : 0 < c := by
    by_contra hn
    have a := rn_mono M (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) U0.le)
    rw [zero] at a
    linarith
  have dr : 0 < d - r := by
    by_contra hn
    have a := rn_mono M (not_lt.1 hn)
    rw [zero, ← hc] at a
    linarith
  -- two different doubles differ by at least `η`
  have big : etaMin ≤ d - r := by
    obtain ⟨n, hn⟩ := exists_int_mul_etaMin (M.rn_mem x)
    obtain ⟨m, hm⟩ := exists_int_mul_etaMin hr
    have e : d - r = ((n - m : ℤ) : ℝ) * etaMin := by
      push_cast
      rw [hd, hn, hm]
      ring
    rw [e] at dr ⊢
    have k : (0 : ℝ) < ((n - m : ℤ) : ℝ) := pos_of_mul_pos_left dr e0
    have k' : (1 : ℤ) ≤ n - m := by exact_mod_cast k
    exact le_mul_of_one_le_left e0 (by exact_mod_cast k')
  -- `d` is a nearest double to `x`, and `r` is a double below `d`
  have half : d - r ≤ 2 * (x - r) := by
    have a : |d - x| ≤ |r - x| := M.rn_nearest x r hr
    rcases le_or_gt d x with hx' | hx'
    · linarith
    · have b := (le_abs_self (d - x)).trans a
      rcases abs_cases (r - x) with ⟨q, _⟩ | ⟨q, _⟩
      · linarith
      · linarith
  have cup : c ≤ (1 + u) * (d - r) + etaMin / 2 := rn_up M dr.le
  have lup : low ≤ (1 + u) * (c / U) + etaMin / 2 := hlow.trans (rn_up M (div_nonneg c0.le U0.le))
  have k : (1 + u) * (c / U) ≤ (d - r) + etaMin / 2 := by
    rw [mul_div_assoc', div_le_iff₀ U0]
    have a := mul_le_mul_of_nonneg_left cup (show 0 ≤ 1 + u by linarith)
    have b : (1 + u) * (1 + u) ≤ U := le_trans (by rw [hu]; norm_num) G
    have g := mul_le_mul_of_nonneg_right b dr.le
    have i : (1 + u) * (etaMin / 2) ≤ U * (etaMin / 2) :=
      mul_le_mul_of_nonneg_right (le_trans (by rw [hu]; norm_num) G) (by linarith)
    linarith
  linarith

/-- The check `1e-30 <= radial_min * angular_min / FACTOR` gives `10⁻³²` for the product of two exact weights, each in
its factor ball. -/
theorem weight_floor (M : ArithModel) {h l r h' l' r' low low' W W' : ℝ} (hr : IsFloat64Unbounded r)
    (hr' : IsFloat64Unbounded r') (low0 : 0 < low) (low0' : 0 < low')
    (hlow : low ≤ M.rn (M.rn (M.rn (h - |l|) - r) / (UP M).val))
    (hlow' : low' ≤ M.rn (M.rn (M.rn (h' - |l'|) - r') / (UP M).val))
    (test : 1 / 10 ^ 30 ≤ M.rn (M.rn (low * low') / (UP M).val))
    (encl : h + l - r ≤ W) (encl' : h' + l' - r' ≤ W') : 1 / 10 ^ 32 ≤ W * W' := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 250 := eta_le.trans (by norm_num)
  have G := (UP_fin M).2.1
  have a := factor_floor M hr low0 hlow
  have a' := factor_floor M hr' low0' hlow'
  set U := (UP M).val with hU
  have U0 : 0 < U := lt_of_lt_of_le (by norm_num) G
  have p0 : 0 ≤ low * low' := (mul_pos low0 low0').le
  have q0 := rn_nonneg M p0
  have t := test.trans (rn_up M (div_nonneg q0 U0.le))
  have k : (1 + u) * (M.rn (low * low') / U) ≤ low * low' + etaMin / 2 := by
    rw [mul_div_assoc', div_le_iff₀ U0]
    have c := mul_le_mul_of_nonneg_left (rn_up M p0) (show 0 ≤ 1 + u by linarith)
    have b : (1 + u) * (1 + u) ≤ U := le_trans (by rw [hu]; norm_num) G
    have g := mul_le_mul_of_nonneg_right b p0
    have i : (1 + u) * (etaMin / 2) ≤ U * (etaMin / 2) :=
      mul_le_mul_of_nonneg_right (le_trans (by rw [hu]; norm_num) G) (by linarith)
    linarith
  have big : 5 / 10 ^ 31 ≤ low * low' := by
    have n : (5 : ℝ) / 10 ^ 31 + 1 / 10 ^ 250 ≤ 1 / 10 ^ 30 := by norm_num
    linarith
  have lo1 := le_abs_self l
  have lo2 := neg_abs_le l
  have lo1' := le_abs_self l'
  have lo2' := neg_abs_le l'
  have x : low ≤ 4 * W := a.trans (by linarith)
  have x' : low' ≤ 4 * W' := a'.trans (by linarith)
  have m := mul_le_mul x x' low0'.le (le_trans low0.le x)
  have n : (16 : ℝ) * (1 / 10 ^ 32) ≤ 5 / 10 ^ 31 := by norm_num
  linarith

/-- The computed weight, and what it is for every weight in the ball. -/
lemma weight_ok (M : ArithModel) {n : ℕ} {b : Ball n} (d : b.Data M) (nd : Fin n) :
    (weight M b nd).IsFin ∧ 1 / 10 ^ 30 ≤ (weight M b nd).val ∧ (weight M b nd).val ≤ 11 * 10 ^ 59 ∧
    ∀ W : Fin n → ℝ, b.Encl W → 1 / 10 ^ 32 ≤ W nd ∧ (1 + 8 / 10 ^ 10) * W nd ≤ (weight M b nd).val ∧
      W nd ≤ 10 ^ 60 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 100 := eta_le.trans (by norm_num)
  have es' : etaMin ≤ 1 / 10 ^ 250 := eta_le.trans (by norm_num)
  obtain ⟨f1, f2, f3⟩ := d.fin nd
  have h0 := d.hi0 nd
  have r0 := d.rad0 nd
  have held := d.floor nd
  have up := d.up nd
  obtain ⟨fl, vl⟩ := fabs_fin f2
  set h := (b.hi nd).val with hh
  set l := |(b.lo nd).val| with hl
  set r := (b.rad nd).val with hr
  have l0 : 0 ≤ l := abs_nonneg _
  have T100 : (10 : ℝ) ^ 60 ≤ 10 ^ 99 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have T99 : (10 : ℝ) ^ 99 * 10 ≤ 10 ^ 100 := by rw [← pow_succ]
  have T1 : (1 : ℝ) ≤ 10 ^ 99 := one_le_pow₀ (by norm_num)
  obtain ⟨fs, vs⟩ := add_fits M f1 fl h0 (by rw [vl]; exact l0) (by rw [vl]; linarith)
  rw [vl] at vs
  set s := (M.add_rn (b.hi nd) (fabs (b.lo nd))).val with hs
  have s0 : 0 ≤ s := by rw [vs]; exact rn_nonneg M (add_nonneg h0 l0)
  have sup : s ≤ (1 + u) * (h + l) + etaMin / 2 := by rw [vs]; exact rn_up M (add_nonneg h0 l0)
  have slow : (1 - u) * (h + l) ≤ s := by
    have := (fin_add_low M fs h0 (by rw [vl]; exact l0)).1
    rwa [vl] at this
  have uu : u ≤ 1 / 10 := by rw [hu]; norm_num
  have sb : s + r ≤ 2 * 10 ^ 60 := by
    have a : (1 + u) * (h + l) ≤ (1 + u) * (10 ^ 60 - r) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have c : u * (10 ^ 60 - r) ≤ 1 / 10 * 10 ^ 60 := by
      refine mul_le_mul uu (by linarith) (by linarith) (by norm_num)
    have d' : etaMin ≤ 1 := es.trans (by norm_num)
    have g : (1 : ℝ) ≤ 10 ^ 60 / 2 := by norm_num
    linarith
  obtain ⟨ft, vt⟩ := add_fits M fs f3 s0 r0 (by
    have : (2 : ℝ) * 10 ^ 60 ≤ 10 ^ 100 := by norm_num
    linarith)
  set t := (M.add_rn (M.add_rn (b.hi nd) (fabs (b.lo nd))) (b.rad nd)).val with ht
  have t0 : 0 ≤ t := by rw [vt]; exact rn_nonneg M (add_nonneg s0 r0)
  have tup : t ≤ (1 + u) * (s + r) + etaMin / 2 := by rw [vt]; exact rn_up M (add_nonneg s0 r0)
  have tlow : (1 - u) * (s + r) ≤ t := (fin_add_low M ft s0 r0).1
  set S := h + l + r with hS
  have S0 : 0 ≤ S := by rw [hS]; linarith
  have tS : t ≤ (1 + 3 * u) * S + etaMin * 2 := by
    have a : s + r ≤ (1 + u) * S + etaMin / 2 := by
      have c : 0 ≤ u * r := mul_nonneg u0 r0
      rw [hS]; linarith
    have c := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + u by linarith)
    have d' : (1 + u) * (1 + u) ≤ 1 + 3 * u := by rw [hu]; norm_num
    have g := mul_le_mul_of_nonneg_right d' S0
    have i : (1 + u) * (etaMin / 2) ≤ etaMin := by
      have : (1 + u) * (etaMin / 2) ≤ 2 * (etaMin / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    linarith
  have Sl : (1 - 2 * u) * S ≤ t := by
    have a : (1 - u) * S ≤ s + r := by
      have c : 0 ≤ u * r := mul_nonneg u0 r0
      rw [hS]; linarith
    have c := mul_le_mul_of_nonneg_left a one_sub_u_nonneg
    have d' : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
      have : 0 ≤ u * u := mul_nonneg u0 u0
      linarith
    have g := mul_le_mul_of_nonneg_right d' S0
    linarith
  obtain ⟨fu, ulow, uup⟩ := UP_fin M
  set U := (UP M).val with hU
  have U0 : 0 ≤ U := le_trans (by norm_num) ulow
  have S60 : S ≤ 10 ^ 60 := up
  have tU : t * U ≤ (1 + 3 / 10 ^ 9) * S + etaMin * 5 := by
    have a := mul_le_mul tS uup U0 (add_nonneg (mul_nonneg (by linarith) S0) (mul_nonneg e0 (by norm_num)))
    have c : (1 + 3 * u) * (1 + 2 / 10 ^ 9) ≤ (1 + 3 / 10 ^ 9 : ℝ) := by rw [hu]; norm_num
    have d' := mul_le_mul_of_nonneg_right c S0
    linarith
  obtain ⟨fw, vw⟩ := mul_fits M ft fu t0 U0 (by
    have a : (1 + 3 / 10 ^ 9) * S ≤ 2 * 10 ^ 60 := mul_le_mul (by norm_num) S60 S0 (by norm_num)
    have c : etaMin * 5 ≤ 1 := by
      have : etaMin ≤ 1 / 10 := es.trans (by norm_num)
      linarith
    have d' : (2 : ℝ) * 10 ^ 60 + 1 ≤ 10 ^ 100 := by norm_num
    linarith)
  have wv : (weight M b nd).val = M.rn (t * U) := vw
  have wlow : (1 + 85 / 10 ^ 11) * S - etaMin ≤ (weight M b nd).val := by
    rw [wv]
    have a := rn_low M (mul_nonneg (mul_nonneg (show 0 ≤ 1 - 2 * u by rw [hu]; norm_num) S0) (by norm_num))
      (mul_le_mul Sl ulow (by norm_num) t0)
    have c : (1 + 85 / 10 ^ 11 : ℝ) ≤ (1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10)) := by rw [hu]; norm_num
    have d' := mul_le_mul_of_nonneg_right c S0
    linarith
  have S31 : 1 / 10 ^ 31 ≤ S := by
    have a := rn_up M (mul_nonneg t0 U0)
    rw [← wv] at a
    have c : (1 + u) * (t * U) ≤ (1 + u) * ((1 + 3 / 10 ^ 9) * S + etaMin * 5) :=
      mul_le_mul_of_nonneg_left tU (by linarith)
    have d' : (1 + u) * (1 + 3 / 10 ^ 9) ≤ (2 : ℝ) := by rw [hu]; norm_num
    have g := mul_le_mul_of_nonneg_right d' S0
    have i : (1 + u) * (etaMin * 5) ≤ 2 * (etaMin * 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have j : etaMin ≤ 1 / 10 ^ 250 := es'.trans (by norm_num)
    have k : (11 : ℝ) * (1 / 10 ^ 250) + 2 * (1 / 10 ^ 31) ≤ 1 / 10 ^ 30 := by norm_num
    linarith
  have wge : (1 + 8 / 10 ^ 10) * S ≤ (weight M b nd).val := by
    have a : (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 31) ≤ 5 / 10 ^ 11 * S := mul_le_mul_of_nonneg_left S31 (by norm_num)
    have c : etaMin ≤ (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 31) := es'.trans (by norm_num)
    linarith
  refine ⟨fw, held, ?_, fun W enc => ?_⟩
  · rw [wv]
    have a := rn_up M (mul_nonneg t0 U0)
    have c : (1 + u) * (t * U) ≤ (1 + u) * ((1 + 3 / 10 ^ 9) * S + etaMin * 5) :=
      mul_le_mul_of_nonneg_left tU (by linarith)
    have d' : (1 + u) * ((1 + 3 / 10 ^ 9) * S) ≤ (1 + 4 / 10 ^ 9) * 10 ^ 60 := by
      rw [← mul_assoc]
      exact mul_le_mul (by rw [hu]; norm_num) S60 S0 (by norm_num)
    have g : (1 + u) * (etaMin * 5) ≤ 1 := by
      have a : etaMin * 5 ≤ 1 / 10 := by
        have : etaMin ≤ 1 / 100 := es.trans (by norm_num)
        linarith
      have := mul_le_mul (show 1 + u ≤ 2 by linarith) a (mul_nonneg e0 (by norm_num)) (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have i : etaMin / 2 ≤ 1 := by
      have : etaMin ≤ 1 := es.trans (by norm_num)
      linarith
    have j : (1 + 4 / 10 ^ 9 : ℝ) * 10 ^ 60 + 2 ≤ 11 * 10 ^ 59 := by norm_num
    linarith
  · obtain ⟨a, c, floor⟩ := enc nd
    have lo1 := neg_abs_le (b.lo nd).val
    have lo2 := le_abs_self (b.lo nd).val
    have WS : W nd ≤ S := by rw [hS]; linarith
    refine ⟨floor, le_trans (mul_le_mul_of_nonneg_left WS (by norm_num)) wge, WS.trans S60⟩

/-! ## The factors of the components -/

/-- A computed factor `≥` its exact value, and at most `K`. -/
def FactorOK (v : Float64Val) (c K : ℝ) : Prop := v.IsFin ∧ 0 ≤ c ∧ (1 + 8 / 10 ^ 10) * c ≤ v.val ∧ v.val ≤ K

lemma cw3_ok (M : ArithModel) {n : ℕ} {qh : Fin n → Float64Val} {q : Fin n → ℝ}
    (q1 : ∀ nd, 1 / 10 ^ 8 ≤ q nd ∧ q nd ≤ 1) (hq : ∀ nd, |(qh nd).val - q nd| ≤ 101 / 100 * u * q nd)
    (c : Fin 3) (nd : Fin n) : FactorOK (cw3 M qh c nd) (c3 q c nd) 2 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 100 := eta_le.trans (by norm_num)
  obtain ⟨fu, ulow, uup⟩ := UP_fin M
  set U := (UP M).val with hU
  have U0 : 0 ≤ U := le_trans (by norm_num) ulow
  -- the number that is multiplied, `a`, and its exact value `e`
  have gen : ∀ (a : Float64Val) (e : ℝ), a.IsFin → 1 / 10 ^ 8 ≤ e → e ≤ 1 → |a.val - e| ≤ 101 / 100 * u * e →
      FactorOK (M.mul_rn a (UP M)) e 2 := by
    intro a e fa e8 e1 near
    have e00 : 0 ≤ e := le_trans (by norm_num) e8
    obtain ⟨n1, n2⟩ := abs_le.1 near
    have alow : (1 - 2 * u) * e ≤ a.val := by
      have : 0 ≤ u * e := mul_nonneg u0 e00
      linarith
    have aup : a.val ≤ (1 + 2 * u) * e := by
      have : 0 ≤ u * e := mul_nonneg u0 e00
      linarith
    have a0 : 0 ≤ a.val := le_trans (mul_nonneg (by rw [hu]; norm_num) e00) alow
    have p : a.val * U ≤ (1 + 2 * u) * (1 + 2 / 10 ^ 9) := by
      have b : a.val ≤ 1 + 2 * u := aup.trans (mul_le_of_le_one_right (by linarith) e1)
      exact mul_le_mul b uup U0 (by linarith)
    have p2 : (1 + 2 * u) * (1 + 2 / 10 ^ 9) ≤ (1 + 3 / 10 ^ 9 : ℝ) := by rw [hu]; norm_num
    obtain ⟨f, v⟩ := mul_fits M fa fu a0 U0 (by
      have : (1 + 3 / 10 ^ 9 : ℝ) ≤ 10 ^ 100 := by norm_num
      linarith)
    refine ⟨f, e00, ?_, ?_⟩
    · rw [v]
      have l := rn_low M (mul_nonneg (mul_nonneg (show 0 ≤ 1 - 2 * u by rw [hu]; norm_num) e00) (by norm_num))
        (mul_le_mul alow ulow (by norm_num) a0)
      have k : (1 + 85 / 10 ^ 11 : ℝ) ≤ (1 - u) * ((1 - 2 * u) * (1 + 9 / 10 ^ 10)) := by rw [hu]; norm_num
      have m := mul_le_mul_of_nonneg_right k e00
      have s : etaMin ≤ (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 8) := es.trans (by norm_num)
      have t : (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 8) ≤ 5 / 10 ^ 11 * e := mul_le_mul_of_nonneg_left e8 (by norm_num)
      linarith
    · rw [v]
      have l := rn_up M (mul_nonneg a0 U0)
      have m := mul_le_mul_of_nonneg_left (p.trans p2) (show 0 ≤ 1 + u by linarith)
      have k : (1 + u) * (1 + 3 / 10 ^ 9) ≤ (3 / 2 : ℝ) := by rw [hu]; norm_num
      have s : etaMin ≤ 1 / 10 := es.trans (by norm_num)
      linarith
  unfold cw3 c3
  split_ifs with h
  · have one := lit_nat M (n := 1) (by norm_num)
    refine gen _ 1 one.1 (by norm_num) le_rfl ?_
    rw [one.2]
    simp only [Nat.cast_one, sub_self, abs_zero]
    linarith
  · have e8 := (q1 nd).1
    have pos : 0 < (qh nd).val := by
      have a := (abs_le.1 (hq nd)).1
      have q0 : 0 < q nd := lt_of_lt_of_le (by norm_num) e8
      have b : 101 / 100 * u * q nd < q nd := by
        have : 101 / 100 * u < 1 := by rw [hu]; norm_num
        exact mul_lt_of_lt_one_left q0 this
      linarith
    have fin : (qh nd).IsFin := by
      revert pos
      cases qh nd <;> intro pos <;> first | trivial | simp [Float64Val.val] at pos
    exact gen _ _ fin e8 (q1 nd).2 (hq nd)

/-- A float with a positive value is finite. -/
lemma fin_of_pos {x : Float64Val} (p : 0 < x.val) : x.IsFin := by
  revert p
  cases x <;> intro p <;> first | trivial | simp [Float64Val.val] at p

lemma cw9_ok (M : ArithModel) {n : ℕ} {qh rh : Fin n → Float64Val} {q R : Fin n → ℝ}
    (q1 : ∀ nd, 1 / 10 ^ 8 ≤ q nd ∧ q nd ≤ 1) (hq : ∀ nd, |(qh nd).val - q nd| ≤ 101 / 100 * u * q nd)
    (R1 : ∀ nd, 1 / 10 ^ 4 ≤ R nd ∧ R nd ≤ 10 ^ 14) (hr : ∀ nd, |(rh nd).val - R nd| ≤ 101 / 100 * u * R nd)
    (c : Fin 9) (nd : Fin n) : FactorOK (cw9 M qh rh c nd) (c9 q R c nd) (10 ^ 9) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu := u_val
  have es : etaMin ≤ 1 / 10 ^ 100 := eta_le.trans (by norm_num)
  obtain ⟨fu, ulow, uup⟩ := UP_fin M
  set U := (UP M).val with hU
  have U0 : 0 ≤ U := le_trans (by norm_num) ulow
  set r := R nd with hrd
  have r4 := (R1 nd).1
  have r14 := (R1 nd).2
  rw [← hrd] at r4 r14
  have r0 : 0 < r := lt_of_lt_of_le (by norm_num) r4
  obtain ⟨n1, n2⟩ := abs_le.1 (hr nd)
  rw [← hrd] at n1 n2
  have ur : 0 ≤ u * r := mul_nonneg u0 r0.le
  have rlow : (1 - 2 * u) * r ≤ (rh nd).val := by linarith
  have rup : (rh nd).val ≤ (1 + 2 * u) * r := by linarith
  have rh0 : 0 < (rh nd).val := lt_of_lt_of_le (mul_pos (by rw [hu]; norm_num) r0) rlow
  have frh := fin_of_pos rh0
  have r2 : 1 / 10 ^ 8 ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) r4 2
    refine le_trans (le_of_eq ?_) this
    norm_num
  have r28 : r ^ 2 ≤ 10 ^ 28 := by
    have := pow_le_pow_left₀ r0.le r14 2
    refine this.trans (le_of_eq ?_)
    norm_num
  have sqlow : (1 - 4 * u) * r ^ 2 ≤ (rh nd).val * (rh nd).val := by
    have a := mul_le_mul rlow rlow (mul_nonneg (by rw [hu]; norm_num) r0.le) rh0.le
    have k : 1 - 4 * u ≤ (1 - 2 * u) * (1 - 2 * u) := by
      have : 0 ≤ u * u := mul_nonneg u0 u0
      linarith
    have b := mul_le_mul_of_nonneg_right k (sq_nonneg r)
    have e : (1 - 2 * u) * r * ((1 - 2 * u) * r) = (1 - 2 * u) * (1 - 2 * u) * r ^ 2 := by ring
    linarith
  have squp : (rh nd).val * (rh nd).val ≤ (1 + 5 * u) * r ^ 2 := by
    have a := mul_le_mul rup rup rh0.le (mul_nonneg (by linarith) r0.le)
    have k : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 5 * u := by rw [hu]; norm_num
    have b := mul_le_mul_of_nonneg_right k (sq_nonneg r)
    have e : (1 + 2 * u) * r * ((1 + 2 * u) * r) = (1 + 2 * u) * (1 + 2 * u) * r ^ 2 := by ring
    linarith
  obtain ⟨f2, v2⟩ := mul_fits M frh frh rh0.le rh0.le (by
    have a : (1 + 5 * u) * r ^ 2 ≤ 2 * 10 ^ 28 :=
      mul_le_mul (by rw [hu]; norm_num) r28 (sq_nonneg r) (by norm_num)
    have b : (2 : ℝ) * 10 ^ 28 ≤ 10 ^ 100 := by norm_num
    linarith)
  set s := (M.mul_rn (rh nd) (rh nd)).val with hs
  have slow : (1 - 6 * u) * r ^ 2 ≤ s := by
    have a := rn_low M (mul_nonneg (show 0 ≤ 1 - 4 * u by rw [hu]; norm_num) (sq_nonneg r)) sqlow
    rw [← v2] at a
    have k : (1 - 6 * u) + u ≤ (1 - u) * (1 - 4 * u) := by
      have : 0 ≤ u * u := mul_nonneg u0 u0
      linarith
    have b := mul_le_mul_of_nonneg_right k (sq_nonneg r)
    have t : etaMin ≤ u * (1 / 10 ^ 8) := es.trans (by rw [hu]; norm_num)
    have w : u * (1 / 10 ^ 8) ≤ u * r ^ 2 := mul_le_mul_of_nonneg_left r2 u0
    linarith
  have sup : s ≤ (1 + 7 * u) * r ^ 2 := by
    rw [v2]
    have a := rn_up M (mul_nonneg rh0.le rh0.le)
    have b := mul_le_mul_of_nonneg_left squp (show 0 ≤ 1 + u by linarith)
    have k : (1 + u) * (1 + 5 * u) + u / 2 ≤ 1 + 7 * u := by rw [hu]; norm_num
    have l := mul_le_mul_of_nonneg_right k (sq_nonneg r)
    have t : etaMin ≤ u * (1 / 10 ^ 8) := es.trans (by rw [hu]; norm_num)
    have w : u * (1 / 10 ^ 8) ≤ u * r ^ 2 := mul_le_mul_of_nonneg_left r2 u0
    linarith
  have s0 : 0 < s := lt_of_lt_of_le (mul_pos (by rw [hu]; norm_num) (pow_pos r0 2)) slow
  have gen : ∀ (a : Float64Val) (e : ℝ), a.IsFin → 1 / 10 ^ 8 ≤ e → e ≤ 1 → |a.val - e| ≤ 101 / 100 * u * e →
      FactorOK (M.mul_rn (M.div_rn a (M.mul_rn (rh nd) (rh nd))) (UP M)) (e / r ^ 2) (10 ^ 9) := by
    intro a e fa e8 e1 near
    have e00 : 0 < e := lt_of_lt_of_le (by norm_num) e8
    obtain ⟨m1, m2⟩ := abs_le.1 near
    have ue : 0 ≤ u * e := mul_nonneg u0 e00.le
    have alow : (1 - 2 * u) * e ≤ a.val := by linarith
    have aup : a.val ≤ (1 + 2 * u) * e := by linarith
    have a0 : 0 ≤ a.val := le_trans (mul_nonneg (by rw [hu]; norm_num) e00.le) alow
    set c := e / r ^ 2 with hc
    have c0 : 0 < c := div_pos e00 (pow_pos r0 2)
    have c36 : 1 / 10 ^ 36 ≤ c := by
      rw [hc, le_div_iff₀ (pow_pos r0 2)]
      have := mul_le_mul_of_nonneg_left r28 (show (0 : ℝ) ≤ 1 / 10 ^ 36 by norm_num)
      refine this.trans (le_trans ?_ e8)
      norm_num
    have c8 : c ≤ 10 ^ 8 := by
      rw [hc, div_le_iff₀ (pow_pos r0 2)]
      have := mul_le_mul_of_nonneg_left r2 (show (0 : ℝ) ≤ 10 ^ 8 by norm_num)
      refine e1.trans (le_trans ?_ this)
      norm_num
    have ec : e = c * r ^ 2 := by rw [hc, div_mul_cancel₀ _ (pow_pos r0 2).ne']
    have qlow : (1 - 10 * u) * c ≤ a.val / s := by
      rw [le_div_iff₀ s0]
      have b := mul_le_mul_of_nonneg_left sup (mul_nonneg (show 0 ≤ 1 - 10 * u by rw [hu]; norm_num) c0.le)
      have k : (1 - 10 * u) * (1 + 7 * u) ≤ 1 - 2 * u := by
        have : 0 ≤ u * u := mul_nonneg u0 u0
        linarith
      have d := mul_le_mul_of_nonneg_right k e00.le
      have g : (1 - 10 * u) * c * ((1 + 7 * u) * r ^ 2) = (1 - 10 * u) * (1 + 7 * u) * e := by rw [ec]; ring
      linarith
    have qup : a.val / s ≤ (1 + 10 * u) * c := by
      rw [div_le_iff₀ s0]
      have b := mul_le_mul_of_nonneg_left slow (mul_nonneg (show 0 ≤ 1 + 10 * u by linarith) c0.le)
      have k : 1 + 2 * u ≤ (1 + 10 * u) * (1 - 6 * u) := by rw [hu]; norm_num
      have d := mul_le_mul_of_nonneg_right k e00.le
      have g : (1 + 10 * u) * c * ((1 - 6 * u) * r ^ 2) = (1 + 10 * u) * (1 - 6 * u) * e := by rw [ec]; ring
      linarith
    have q0 : 0 ≤ a.val / s := div_nonneg a0 s0.le
    have q9 : a.val / s ≤ 2 * 10 ^ 8 := qup.trans (mul_le_mul (by rw [hu]; norm_num) c8 c0.le (by norm_num))
    have fd : (M.div_rn a (M.mul_rn (rh nd) (rh nd))).IsFin := by
      rw [div_rn_finite M fa f2 (ne_of_gt s0), roundRNVal_isFin_iff]
      exact rn_fits M q0 (small400 (q9.trans (by norm_num)))
    have vd := div_rn_val M fa f2 fd
    rw [← hs] at vd
    set d := (M.div_rn a (M.mul_rn (rh nd) (rh nd))).val with hd
    have d0 : 0 ≤ d := by rw [vd]; exact rn_nonneg M q0
    have dlow : (1 - 12 * u) * c ≤ d := by
      have l := rn_low M (mul_nonneg (show 0 ≤ 1 - 10 * u by rw [hu]; norm_num) c0.le) qlow
      rw [← vd] at l
      have k : (1 - 12 * u) + u ≤ (1 - u) * (1 - 10 * u) := by
        have : 0 ≤ u * u := mul_nonneg u0 u0
        linarith
      have m := mul_le_mul_of_nonneg_right k c0.le
      have t : etaMin ≤ u * (1 / 10 ^ 36) := es.trans (by rw [hu]; norm_num)
      have w : u * (1 / 10 ^ 36) ≤ u * c := mul_le_mul_of_nonneg_left c36 u0
      linarith
    have dup : d ≤ 3 * 10 ^ 8 := by
      rw [vd]
      have l := rn_up M q0
      have m := mul_le_mul (show 1 + u ≤ 11 / 10 by rw [hu]; norm_num) q9 q0 (by norm_num)
      have t : etaMin ≤ 1 := es.trans (by norm_num)
      have k : (11 / 10 : ℝ) * (2 * 10 ^ 8) + 1 ≤ 3 * 10 ^ 8 := by norm_num
      linarith
    have dU : d * U ≤ 3 * 10 ^ 8 * (1 + 2 / 10 ^ 9) := mul_le_mul dup uup U0 (by norm_num)
    obtain ⟨f, v⟩ := mul_fits M fd fu d0 U0 (by
      have : (3 : ℝ) * 10 ^ 8 * (1 + 2 / 10 ^ 9) ≤ 10 ^ 100 := by norm_num
      linarith)
    refine ⟨f, c0.le, ?_, ?_⟩
    · rw [v, ← hd]
      have l := rn_low M (mul_nonneg (mul_nonneg (show 0 ≤ 1 - 12 * u by rw [hu]; norm_num) c0.le) (by norm_num))
        (mul_le_mul dlow ulow (by norm_num) d0)
      have k : (1 + 85 / 10 ^ 11 : ℝ) ≤ (1 - u) * ((1 - 12 * u) * (1 + 9 / 10 ^ 10)) := by rw [hu]; norm_num
      have m := mul_le_mul_of_nonneg_right k c0.le
      have t : etaMin ≤ (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 36) := es.trans (by norm_num)
      have w : (5 / 10 ^ 11 : ℝ) * (1 / 10 ^ 36) ≤ 5 / 10 ^ 11 * c := mul_le_mul_of_nonneg_left c36 (by norm_num)
      linarith
    · rw [v, ← hd]
      have l := rn_up M (mul_nonneg d0 U0)
      have m := mul_le_mul (show 1 + u ≤ 11 / 10 by rw [hu]; norm_num) dU (mul_nonneg d0 U0) (by norm_num)
      have t : etaMin ≤ 1 := es.trans (by norm_num)
      have k : (11 / 10 : ℝ) * (3 * 10 ^ 8 * (1 + 2 / 10 ^ 9)) + 1 ≤ 10 ^ 9 := by norm_num
      linarith
  unfold cw9 c9
  rw [← hrd]
  split_ifs with h
  · have one := lit_nat M (n := 1) (by norm_num)
    refine gen _ 1 one.1 (by norm_num) le_rfl ?_
    rw [one.2]
    simp only [Nat.cast_one, sub_self, abs_zero]
    linarith
  · have e8 := (q1 nd).1
    have pos : 0 < (qh nd).val := by
      have a := (abs_le.1 (hq nd)).1
      have q0 : 0 < q nd := lt_of_lt_of_le (by norm_num) e8
      have b : 101 / 100 * u * q nd < q nd := by
        have : 101 / 100 * u < 1 := by rw [hu]; norm_num
        exact mul_lt_of_lt_one_left q0 this
      linarith
    exact gen _ _ (fin_of_pos pos) e8 (q1 nd).2 (hq nd)

end NC

end adjoint.norms
