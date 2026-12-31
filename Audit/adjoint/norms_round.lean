import Audit.adjoint.norms_stage

/-!
# Sums, scalings and roots of rounded numbers, for `prepare`, `evaluate` and `norm_bounds` of `norms.py`

Nothing here is a function of the program.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.norms

open adjoint.norms_stage (npPow UP)

/-- `2^-800 ≤ 10^-200`, without computing the powers. -/
lemma two800 : (2 : ℝ) ^ (-800 : ℤ) ≤ 1 / 10 ^ 200 := by
  have e : (2 : ℝ) ^ (-800 : ℤ) = ((2 : ℝ) ^ (-4 : ℤ)) ^ (200 : ℕ) := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [e, ← one_div_pow]
  exact pow_le_pow_left₀ (zpow_nonneg zero_le_two _) (by norm_num) _

/-- `10^100 ≤ 2^400`, without computing the powers. -/
lemma big400 : (10 : ℝ) ^ 100 ≤ (2 : ℝ) ^ (400 : ℤ) := by
  have e : (2 : ℝ) ^ (400 : ℤ) = ((2 : ℝ) ^ (4 : ℤ)) ^ (100 : ℕ) := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [e]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma etaMin_le_small : etaMin ≤ (2 : ℝ) ^ (-1070 : ℤ) := by
  rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)

/-- A positive double is at least the smallest positive one. -/
lemma pos_float {x : Float64Val} (f : x.IsFin) (p : 0 < x.val) : (2 : ℝ) ^ (-1074 : ℤ) ≤ x.val := by
  obtain ⟨m, e, -, he, eq⟩ := (isFloat64_val f).1
  have two : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have m0 : (0 : ℝ) < (m : ℝ) := by
    rw [eq] at p
    exact pos_of_mul_pos_left p two.le
  have m1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : 0 < m := by exact_mod_cast m0
    exact_mod_cast this
  rw [eq]
  exact (zpow_le_zpow_right₀ one_le_two he).trans (le_mul_of_one_le_left two.le m1)

/-- A power with an exponent that is only near `q`, of a number in the range of the doubles. -/
lemma rpow_near {S e q : ℝ} (lo : S = 0 ∨ (2 : ℝ) ^ (-1074 : ℤ) ≤ S) (hi : S ≤ (2 : ℝ) ^ (1024 : ℤ))
    (q0 : 1 / 100 ≤ q) (eq : |e - q| ≤ u) : S ^ q * (1 - 1 / 10 ^ 12) ≤ S ^ e := by
  have uu : u ≤ 1 / 10 ^ 15 := by rw [u_eq]; norm_num
  have e0 : 0 < e := by
    have := (abs_le.1 eq).1
    have : (1 : ℝ) / 10 ^ 15 < 1 / 100 := by norm_num
    linarith
  rcases lo with h | h
  · rw [h, Real.zero_rpow e0.ne', Real.zero_rpow (by linarith), zero_mul]
  have S0 : 0 < S := lt_of_lt_of_le (zpow_pos two_pos _) h
  have l2 := Real.log_two_lt_d9
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have lg : |Real.log S| ≤ 750 := by
    have a := Real.log_le_log (zpow_pos two_pos _) h
    have b := Real.log_le_log S0 hi
    rw [Real.log_zpow] at a b
    push_cast at a b
    rw [abs_le]
    constructor <;> nlinarith
  have small : |Real.log S * (e - q)| ≤ 1 / 10 ^ 12 := by
    rw [abs_mul]
    refine le_trans (mul_le_mul lg (eq.trans uu) (abs_nonneg _) (by norm_num)) (by norm_num)
  have split : S ^ e = S ^ q * Real.exp (Real.log S * (e - q)) := by
    rw [Real.rpow_def_of_pos S0, Real.rpow_def_of_pos S0, ← Real.exp_add]
    congr 1; ring
  rw [split]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg S0.le _)
  have a := Real.add_one_le_exp (Real.log S * (e - q))
  have b := (abs_le.1 small).1
  linarith

/-- The power of the card or of the C library, from below, against the exact exponent. -/
lemma npPow_low {f x : Float64Val} {e q : ℝ} (h : f ∈ npPow x e) (fin : f.IsFin) (x0 : x.IsFin → 0 ≤ x.val)
    (q0 : 1 / 100 ≤ q) (eq : |e - q| ≤ u) :
    x.IsFin ∧ 0 ≤ x.val ∧ x.val ^ q * (1 - 2 / 10 ^ 8) - (2 : ℝ) ^ (-1021 : ℤ) ≤ f.val ∧
      0 ≤ x.val ^ q := by
  obtain ⟨fx, near⟩ := h.2 fin
  have h0 := x0 fx
  refine ⟨fx, h0, ?_, Real.rpow_nonneg h0 _⟩
  have lo : x.val = 0 ∨ (2 : ℝ) ^ (-1074 : ℤ) ≤ x.val := by
    rcases h0.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (pos_float fx h1)
  have hi : x.val ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    refine (le_abs_self _).trans ((abs_val_le_omegaMax fx).trans ?_)
    unfold omegaMax
    exact sub_le_self _ (zpow_nonneg zero_le_two _)
  have a := rpow_near lo hi q0 eq
  have b := (abs_le.1 (near h0)).1
  have pq : 0 ≤ x.val ^ q := Real.rpow_nonneg h0 _
  have c := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 8 by norm_num)
  have d : x.val ^ q * (1 - 2 / 10 ^ 8) ≤ (1 - 1 / 10 ^ 8) * (x.val ^ q * (1 - 1 / 10 ^ 12)) := by
    have k : (1 : ℝ) - 2 / 10 ^ 8 ≤ (1 - 1 / 10 ^ 8) * (1 - 1 / 10 ^ 12) := by norm_num
    have := mul_le_mul_of_nonneg_left k pq
    have ex : (1 - 1 / 10 ^ 8) * (x.val ^ q * (1 - 1 / 10 ^ 12)) =
        x.val ^ q * ((1 - 1 / 10 ^ 8) * (1 - 1 / 10 ^ 12)) := by ring
    linarith
  have ex : (1 - 1 / 10 ^ 8) * x.val ^ e = x.val ^ e - x.val ^ e / 10 ^ 8 := by ring
  linarith

/-- A root of a number that is held with a spare factor. -/
lemma root_held {X S d q : ℝ} (X0 : 0 ≤ X) (S0 : 0 ≤ S) (d0 : 0 ≤ d) (q0 : 1 / 4 ≤ q) (q1 : q ≤ 1)
    (h : X * (1 + 9 / 10 ^ 7) ≤ S + d) : X ^ q * (1 + 2 / 10 ^ 7) ≤ S ^ q + d ^ q := by
  have qp : 0 ≤ q := le_trans (by norm_num) q0
  have a := Real.rpow_le_rpow (mul_nonneg X0 (by norm_num)) h qp
  have b := Real.rpow_add_le_add_rpow S0 d0 qp q1
  rw [Real.mul_rpow X0 (by norm_num)] at a
  have c : (1 : ℝ) + 2 / 10 ^ 7 ≤ (1 + 9 / 10 ^ 7) ^ q := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) q0)
    have p : ((1 : ℝ) + 2 / 10 ^ 7) ^ (4 : ℕ) ≤ 1 + 9 / 10 ^ 7 := by norm_num
    have r := Real.rpow_le_rpow (pow_nonneg (by norm_num) _) p (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have s := Real.pow_rpow_inv_natCast (x := (1 : ℝ) + 2 / 10 ^ 7) (by norm_num) (n := 4) (by norm_num)
    rw [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num] at r ⊢
    rwa [s] at r
  have d' := mul_le_mul_of_nonneg_left c (Real.rpow_nonneg X0 q)
  linarith

/-- The small number that a rounding near 0 can cost, after the root. -/
lemma tiny_root {d q : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ (2 : ℝ) ^ (-1060 : ℤ)) (q0 : 1 / 4 ≤ q) :
    d ^ q ≤ (2 : ℝ) ^ (-265 : ℤ) := by
  have qp : 0 ≤ q := le_trans (by norm_num) q0
  refine (Real.rpow_le_rpow d0 d1 qp).trans ?_
  have b0 : (0 : ℝ) < 2 ^ (-1060 : ℤ) := zpow_pos two_pos _
  have b1 : (2 : ℝ) ^ (-1060 : ℤ) ≤ 1 := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (-1060 : ℤ) ≤ 0 by norm_num)
    rwa [zpow_zero] at this
  refine (Real.rpow_le_rpow_of_exponent_ge b0 b1 q0).trans (le_of_eq ?_)
  have e : (2 : ℝ) ^ (-1060 : ℤ) = ((2 : ℝ) ^ (-265 : ℤ)) ^ (4 : ℕ) := by
    rw [← zpow_natCast, ← zpow_mul]; rfl
  rw [e, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (zpow_nonneg zero_le_two _) (by norm_num)]

/-- `lit` of a number of size at most 10^100. -/
lemma lit_small (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (h : x ≤ (2 : ℝ) ^ (400 : ℤ)) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M (by
    rw [abs_of_nonneg x0]
    exact h.trans (two_zpow_le_omegaMax (by norm_num)))

/-- A rounded number `≥ 0` with its relative and absolute loss, as one inequality. -/
lemma rn_low (M : ArithModel) {x y : ℝ} (y0 : 0 ≤ y) (h : y ≤ x) : (1 - u) * y - etaMin / 2 ≤ M.rn x :=
  le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h one_sub_u_nonneg) _) (rn_ge M (y0.trans h))

lemma fin_mul_low (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) {x y : ℝ} (x0 : 0 ≤ x)
    (y0 : 0 ≤ y) (ha : x ≤ a.val) (hb : y ≤ b.val) :
    (1 - u) * (x * y) - etaMin / 2 ≤ (M.mul_rn a b).val ∧ 0 ≤ (M.mul_rn a b).val := by
  rw [mul_rn_val M f]
  have p : x * y ≤ a.val * b.val := mul_le_mul ha hb y0 (x0.trans ha)
  exact ⟨rn_low M (mul_nonneg x0 y0) p, rn_nonneg M ((mul_nonneg x0 y0).trans p)⟩

lemma fin_add_low (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) : (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧ 0 ≤ (M.add_rn a b).val := by
  have s := one_sub_mul_le_add_rn M f (add_nonneg a0 b0)
  exact ⟨s, le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg a0 b0)) s⟩

lemma UP_low (M : ArithModel) : (UP M).IsFin ∧ 1 + 9 / 10 ^ 10 ≤ (UP M).val := by
  have u0 := u_nonneg
  have two : (2 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (1 : ℤ) ≤ 400 by norm_num)
    rwa [zpow_one] at this
  obtain ⟨f1, v1⟩ := lit_small M zero_le_one (one_le_two.trans two)
  obtain ⟨f2, v2⟩ := lit_small M (x := 1 / 10 ^ 9) (by norm_num) (le_trans (by norm_num) two)
  rw [rn_one] at v1
  have low : 99 / 10 ^ 11 ≤ M.rn (1 / 10 ^ 9) := by
    have h := rn_ge M (x := 1 / 10 ^ 9) (by norm_num)
    have e : etaMin ≤ 1 / 10 ^ 30 := by
      have a : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := by
        rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact a.trans (by norm_num)
    have k : 99 / 10 ^ 11 + 1 / 10 ^ 30 ≤ (1 - u) * (1 / 10 ^ 9) := by rw [u_eq]; norm_num
    have e0 := etaMin_nonneg
    linarith
  have hi : M.rn (1 / 10 ^ 9) ≤ 1 := by
    have h := rn_mono M (show (1 : ℝ) / 10 ^ 9 ≤ 1 by norm_num)
    rwa [rn_one] at h
  have fin : (UP M).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨f1, f2, ?_⟩
    rw [v1, v2]
    have n : 0 ≤ 1 + M.rn (1 / 10 ^ 9) := by linarith
    have le : |1 + M.rn (1 / 10 ^ 9)| ≤ 2 := by rw [abs_of_nonneg n]; linarith
    have h2 : IsFloat64Unbounded (2 : ℝ) := by
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at this
    exact (abs_rn_le_of_abs_le M h2 le).trans two_le_omegaMax
  refine ⟨fin, ?_⟩
  have s := one_sub_mul_le_add_rn M fin (by rw [v1, v2]; linarith)
  rw [v1, v2] at s
  have k : 1 + 9 / 10 ^ 10 ≤ (1 - u) * (1 + 99 / 10 ^ 11) := by rw [u_eq]; norm_num
  have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) + 99 / 10 ^ 11 ≤ 1 + M.rn (1 / 10 ^ 9) by linarith)
    one_sub_u_nonneg
  exact k.trans (m.trans s)

/-- `4 * math.pi * total * (1 + 1e-6)` of line 355, for a `total` that is a sum of at most 16 parts. -/
lemma scaled_low (M : ArithModel) {P : ℕ} (hP : P ≤ 16) {x : Fin P → Float64Val} {total : Float64Val}
    (ht : total ∈ Assume.torch.sum M x) (hx : ∀ p, (x p).IsFin ∧ 0 ≤ (x p).val)
    (fin : (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) total)
      (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6)))).IsFin) :
    4 * Real.pi * (∑ p, (x p).val) * (1 + 98 / 10 ^ 8) ≤
      (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) total)
        (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6)))).val + 4 * etaMin ∧
    0 ≤ (M.mul_rn (M.mul_rn (M.mul_rn (lit M 4) (lit M Real.pi)) total)
      (M.add_rn (lit M 1) (lit M (1 / 10 ^ 6)))).val := by
  have u0 := u_nonneg
  have u1 := one_sub_u_nonneg
  have e0 := etaMin_nonneg
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  obtain ⟨fm, fd⟩ := mul_rn_isFin_args M fin
  obtain ⟨fc, ft⟩ := mul_rn_isFin_args M fm
  obtain ⟨f4, fpi⟩ := mul_rn_isFin_args M fc
  have big : (8 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (3 : ℤ) ≤ 400 by norm_num)
    exact le_trans (by norm_num) this
  obtain ⟨-, v4⟩ := lit_small M (x := 4) (by norm_num) (le_trans (by norm_num) big)
  have h4 : M.rn 4 = 4 := by
    have h := isFloat64Unbounded_zpow (e := 2) (by norm_num)
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at h
    exact rn_of_unbounded M h
  rw [h4] at v4
  obtain ⟨-, vpi⟩ := lit_small M Real.pi_pos.le (le_trans (by linarith) big)
  have e20 : etaMin ≤ 1 / 10 ^ 30 := by
    have a : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact a.trans (by norm_num)
  -- `4 π`
  have pil : (1 - 2 * u) * Real.pi ≤ M.rn Real.pi := by
    have h := rn_ge M Real.pi_pos.le
    have a : etaMin / 2 ≤ u * Real.pi := by
      have b : (1 : ℝ) / 10 ^ 30 ≤ u * 3 := by rw [u_eq]; norm_num
      have c := mul_le_mul_of_nonneg_left p3.le u0
      linarith
    linarith
  have u2 : (0 : ℝ) ≤ 1 - 2 * u := by rw [u_eq]; norm_num
  have c := fin_mul_low M fc (x := 4) (y := (1 - 2 * u) * Real.pi) (by norm_num)
    (mul_nonneg u2 Real.pi_pos.le) (le_of_eq v4.symm) (by rw [vpi]; exact pil)
  set cpi := M.mul_rn (lit M 4) (lit M Real.pi) with hc
  have cl : 4 * Real.pi * (1 - 4 * u) ≤ cpi.val := by
    have a : etaMin / 2 ≤ u * (4 * Real.pi) / 2 := by
      have b : (1 : ℝ) / 10 ^ 30 ≤ u * 12 := by rw [u_eq]; norm_num
      have d := mul_le_mul_of_nonneg_left p3.le u0
      linarith
    have k : 1 - 7 / 2 * u ≤ (1 - u) * (1 - 2 * u) := by
      have ex : (1 - u) * (1 - 2 * u) = 1 - 3 * u + 2 * u ^ 2 := by ring
      have := sq_nonneg u
      linarith
    have m := mul_le_mul_of_nonneg_left k (show 0 ≤ 4 * Real.pi by linarith)
    have ex : (1 - u) * (4 * ((1 - 2 * u) * Real.pi)) = 4 * Real.pi * ((1 - u) * (1 - 2 * u)) := by ring
    have := c.1
    have ex2 : 4 * Real.pi * (1 - 4 * u) = 4 * Real.pi * (1 - 7 / 2 * u) - u * (4 * Real.pi) / 2 := by ring
    linarith
  -- `total`
  obtain ⟨-, low⟩ := Assume.torch.sum_lower M ht (fun p => nonNegOrInf_of_fin (hx p).1 (hx p).2)
  obtain ⟨-, low⟩ := low ft
  set X := ∑ p, (x p).val with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun p _ => (hx p).2
  have shrink : 1 - 16 * u ≤ (1 - u) ^ (P - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have h : ((P - 1 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast le_trans (Nat.sub_le _ _) hP
    have := mul_le_mul_of_nonneg_right h u0
    linarith
  have tl : (1 - 16 * u) * X ≤ total.val := (mul_le_mul_of_nonneg_right shrink X0).trans low
  -- `1 + 1e-6`
  obtain ⟨f1, f6⟩ := add_rn_isFin_args M fd
  obtain ⟨-, v1⟩ := lit_small M zero_le_one (le_trans (by norm_num) big)
  obtain ⟨-, v6⟩ := lit_small M (x := 1 / 10 ^ 6) (by norm_num) (le_trans (by norm_num) big)
  rw [rn_one] at v1
  have six : 99999 / 10 ^ 11 ≤ M.rn (1 / 10 ^ 6) := by
    have h := rn_ge M (x := 1 / 10 ^ 6) (by norm_num)
    have k : 99999 / 10 ^ 11 + 1 / 10 ^ 30 ≤ (1 - u) * (1 / 10 ^ 6) := by rw [u_eq]; norm_num
    linarith
  have six0 : 0 ≤ M.rn (1 / 10 ^ 6) := le_trans (by norm_num) six
  have dl := (fin_add_low M fd (by rw [v1]; exact zero_le_one) (by rw [v6]; exact six0)).1
  rw [v1, v6] at dl
  set d := M.add_rn (lit M 1) (lit M (1 / 10 ^ 6)) with hd
  have d1 : 1 + 99998 / 10 ^ 11 ≤ d.val := by
    have k : 1 + 99998 / 10 ^ 11 ≤ (1 - u) * (1 + 99999 / 10 ^ 11) := by rw [u_eq]; norm_num
    have m := mul_le_mul_of_nonneg_left (show (1 : ℝ) + 99999 / 10 ^ 11 ≤ 1 + M.rn (1 / 10 ^ 6) by linarith) u1
    linarith
  have d2 : d.val ≤ 2 := by
    have h1 : M.rn (1 / 10 ^ 6) ≤ 2 ^ (-19 : ℤ) := by
      have h := rn_mono M (show (1 : ℝ) / 10 ^ 6 ≤ 2 ^ (-19 : ℤ) by norm_num)
      rwa [rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))] at h
    have s : d.val = M.rn (1 + M.rn (1 / 10 ^ 6)) := by rw [hd, add_rn_val M fd, v1, v6]
    have le : 1 + M.rn (1 / 10 ^ 6) ≤ 2 := by
      have : (2 : ℝ) ^ (-19 : ℤ) ≤ 1 := by norm_num
      linarith
    have h2 : IsFloat64Unbounded (2 : ℝ) := by
      have := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at this
    have h := rn_mono M le
    rw [rn_of_unbounded M h2] at h
    rw [s]; exact h
  -- the two products
  have cl0 : 0 ≤ 4 * Real.pi * (1 - 4 * u) := by
    have : (0 : ℝ) ≤ 1 - 4 * u := by rw [u_eq]; norm_num
    exact mul_nonneg (by linarith) this
  have tl0 : 0 ≤ (1 - 16 * u) * X := by
    have : (0 : ℝ) ≤ 1 - 16 * u := by rw [u_eq]; norm_num
    exact mul_nonneg this X0
  have m := fin_mul_low M fm cl0 tl0 cl tl
  set A := 4 * Real.pi * (1 - 4 * u) * ((1 - 16 * u) * X) with hA
  have A0 : 0 ≤ A := mul_nonneg cl0 tl0
  set mm := M.mul_rn cpi total with hmm
  rw [mul_rn_val M fin]
  have mm0 := m.2
  have dn : 0 ≤ d.val := le_trans (by norm_num) d1
  have S0 : 0 ≤ M.rn (mm.val * d.val) := rn_nonneg M (mul_nonneg mm0 dn)
  refine ⟨?_, S0⟩
  have last := rn_ge M (mul_nonneg mm0 dn)
  have s1 : ((1 - u) * A - etaMin / 2) * d.val ≤ mm.val * d.val := mul_le_mul_of_nonneg_right m.1 dn
  have s2 := mul_le_mul_of_nonneg_left s1 u1
  have s3 : (1 - u) * (etaMin / 2 * d.val) ≤ etaMin := by
    have a : etaMin / 2 * d.val ≤ etaMin := by
      have := mul_le_mul_of_nonneg_left d2 (show 0 ≤ etaMin / 2 by linarith)
      linarith
    exact (mul_le_of_le_one_left (mul_nonneg (by linarith) dn) one_sub_u_le_one).trans a
  have s4 : A * (1 + 99997 / 10 ^ 11) ≤ (1 - u) * ((1 - u) * A * d.val) := by
    have k : (1 : ℝ) + 99997 / 10 ^ 11 ≤ (1 - u) * (1 - u) * (1 + 99998 / 10 ^ 11) := by rw [u_eq]; norm_num
    have a := mul_le_mul_of_nonneg_left k A0
    have b := mul_le_mul_of_nonneg_left d1 (mul_nonneg (mul_nonneg u1 u1) A0)
    have ex : A * ((1 - u) * (1 - u) * (1 + 99998 / 10 ^ 11)) = (1 - u) * (1 - u) * A * (1 + 99998 / 10 ^ 11) := by
      ring
    have ex2 : (1 - u) * ((1 - u) * A * d.val) = (1 - u) * (1 - u) * A * d.val := by ring
    linarith
  have s5 : 4 * Real.pi * X * (1 + 98 / 10 ^ 8) ≤ A * (1 + 99997 / 10 ^ 11) := by
    have k : (1 : ℝ) + 98 / 10 ^ 8 ≤ (1 - 4 * u) * (1 - 16 * u) * (1 + 99997 / 10 ^ 11) := by rw [u_eq]; norm_num
    have a := mul_le_mul_of_nonneg_left k (show 0 ≤ 4 * Real.pi * X from mul_nonneg (by linarith) X0)
    have ex : A * (1 + 99997 / 10 ^ 11) =
        4 * Real.pi * X * ((1 - 4 * u) * (1 - 16 * u) * (1 + 99997 / 10 ^ 11)) := by rw [hA]; ring
    linarith
  have ex : (1 - u) * (((1 - u) * A - etaMin / 2) * d.val) =
      (1 - u) * ((1 - u) * A * d.val) - (1 - u) * (etaMin / 2 * d.val) := by ring
  linarith

/-- `4 * math.pi`, in double: from below. -/
lemma fourPi_low (M : ArithModel) (f : (M.mul_rn (lit M 4) (lit M Real.pi)).IsFin) :
    4 * Real.pi * (1 - 4 * u) ≤ (M.mul_rn (lit M 4) (lit M Real.pi)).val ∧
      (M.mul_rn (lit M 4) (lit M Real.pi)).val ≤ 16 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have big : (16 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (4 : ℤ) ≤ 400 by norm_num)
    exact le_trans (by norm_num) this
  obtain ⟨-, v4⟩ := lit_small M (x := 4) (by norm_num) (le_trans (by norm_num) big)
  have h4 : M.rn 4 = 4 := by
    have h := isFloat64Unbounded_zpow (e := 2) (by norm_num)
    rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at h
    exact rn_of_unbounded M h
  have h16 : IsFloat64Unbounded (16 : ℝ) := by
    have h := isFloat64Unbounded_zpow (e := 4) (by norm_num)
    rwa [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at h
  rw [h4] at v4
  obtain ⟨-, vpi⟩ := lit_small M Real.pi_pos.le (le_trans (by linarith) big)
  have pi4 : M.rn Real.pi ≤ 4 := by
    have h := rn_mono M p4
    rwa [h4] at h
  have pi0 : 0 ≤ M.rn Real.pi := rn_nonneg M Real.pi_pos.le
  have e20 : etaMin ≤ 1 / 10 ^ 30 := by
    have a : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact a.trans (by norm_num)
  have pil : (1 - 2 * u) * Real.pi ≤ M.rn Real.pi := by
    have h := rn_ge M Real.pi_pos.le
    have a : etaMin / 2 ≤ u * Real.pi := by
      have b : (1 : ℝ) / 10 ^ 30 ≤ u * 3 := by rw [u_eq]; norm_num
      have c := mul_le_mul_of_nonneg_left p3.le u0
      linarith
    linarith
  have u2 : (0 : ℝ) ≤ 1 - 2 * u := by rw [u_eq]; norm_num
  have c := fin_mul_low M f (x := 4) (y := (1 - 2 * u) * Real.pi) (by norm_num)
    (mul_nonneg u2 Real.pi_pos.le) (le_of_eq v4.symm) (by rw [vpi]; exact pil)
  refine ⟨?_, ?_⟩
  · have a : etaMin / 2 ≤ u * (4 * Real.pi) / 2 := by
      have b : (1 : ℝ) / 10 ^ 30 ≤ u * 12 := by rw [u_eq]; norm_num
      have d := mul_le_mul_of_nonneg_left p3.le u0
      linarith
    have k : 1 - 7 / 2 * u ≤ (1 - u) * (1 - 2 * u) := by
      have ex : (1 - u) * (1 - 2 * u) = 1 - 3 * u + 2 * u ^ 2 := by ring
      have := sq_nonneg u
      linarith
    have m := mul_le_mul_of_nonneg_left k (show 0 ≤ 4 * Real.pi by linarith)
    have ex : (1 - u) * (4 * ((1 - 2 * u) * Real.pi)) = 4 * Real.pi * ((1 - u) * (1 - 2 * u)) := by ring
    have := c.1
    have ex2 : 4 * Real.pi * (1 - 4 * u) = 4 * Real.pi * (1 - 7 / 2 * u) - u * (4 * Real.pi) / 2 := by ring
    linarith
  · rw [mul_rn_val M f, v4, vpi]
    have h := rn_mono M (show 4 * M.rn Real.pi ≤ 16 by linarith)
    rwa [rn_of_unbounded M h16] at h

/-- A whole number below `2^53` is a double. -/
lemma lit_nat (M : ArithModel) {n : ℕ} (h : n ≤ 1000000000) : (lit M n).IsFin ∧ (lit M n).val = n := by
  have u : IsFloat64Unbounded (n : ℝ) := by
    refine ⟨n, 0, ?_, by norm_num, by simp⟩
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : (n : ℤ) ≤ 1000000000 := by exact_mod_cast h
    exact this.trans (by norm_num)
  have le : (n : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have a : (n : ℝ) ≤ 2 ^ (30 : ℤ) := by
      have : (n : ℝ) ≤ 1000000000 := by exact_mod_cast h
      exact this.trans (by norm_num)
    exact a.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))
  obtain ⟨f, v⟩ := lit_small M (Nat.cast_nonneg n) le
  exact ⟨f, by rw [v]; exact rn_of_unbounded M u⟩

/-- An exact value is one of the results of a power. -/
lemma npPow_exact {x f : Float64Val} {p : ℝ} (hx : x.IsFin) (f0 : f.IsFin) (h0 : 0 ≤ f.val)
    (v : 0 ≤ x.val → f.val = x.val ^ p) : f ∈ npPow x p := by
  refine ⟨fun _ => nonNegOrInf_of_fin f0 h0, fun _ => ⟨hx, fun h => ?_⟩⟩
  rw [← v h, sub_self, abs_zero]
  exact add_nonneg (div_nonneg h0 (by positivity)) (zpow_nonneg zero_le_two _)

/-- A quotient of a number `≥ 0` or `+∞` by a finite number `> 0` is `≥ 0` or `+∞`. -/
lemma nonNegOrInf_div (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : b.IsFin) (bp : 0 < b.val) :
    NonNegOrInf (M.div_rn a b) := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  have y0 : 0 < y := bp
  cases a with
  | finite x hx =>
    have x0 : 0 ≤ x := ha.2 trivial
    have q : 0 ≤ x / y := div_nonneg x0 y0.le
    rw [M.div_rn_fin x hx y hy y0.ne']
    unfold roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M q⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have z : x / y = 0 := le_antisymm (le_of_not_gt h2) q
      rw [z, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  | posInf =>
    rw [M.div_rn_posInf_fin_ne y hy y0.ne', if_pos y0]
    exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact absurd rfl ha.1
  | nan =>
    rw [M.div_rn_nan_left]
    exact ⟨by simp, fun h => h.elim⟩

/-- The power `x ^ e` of a number that holds `X`, with `e` near a root `q` of order at most 4. -/
lemma pow_out {x f : Float64Val} {e q X d : ℝ} (h : f ∈ npPow x e) (nn : NonNegOrInf x) (fin : f.IsFin)
    (X0 : 0 ≤ X) (d0 : 0 ≤ d) (d1 : d ≤ (2 : ℝ) ^ (-1060 : ℤ)) (q0 : 1 / 4 ≤ q) (q1 : q ≤ 1)
    (eq : |e - q| ≤ u) (hold : x.IsFin → X * (1 + 9 / 10 ^ 7) ≤ x.val + d) :
    X ^ q * (1 + 17 / 10 ^ 8) ≤ f.val + (2 : ℝ) ^ (-264 : ℤ) ∧ 0 ≤ f.val := by
  have f0 : 0 ≤ f.val := (h.1 nn).2 fin
  obtain ⟨fx, x0, low, pq⟩ := npPow_low h fin (fun c => nn.2 c) (le_trans (by norm_num) q0) eq
  refine ⟨?_, f0⟩
  have a := root_held X0 x0 d0 q0 q1 (hold fx)
  have b := tiny_root d0 d1 q0
  have Xq : 0 ≤ X ^ q := Real.rpow_nonneg X0 _
  have c := mul_le_mul_of_nonneg_right (show X ^ q * (1 + 2 / 10 ^ 7) - (2 : ℝ) ^ (-265 : ℤ) ≤ x.val ^ q by
    linarith) (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 8 by norm_num)
  have e2 : (2 : ℝ) ^ (-264 : ℤ) = 2 ^ (-265 : ℤ) + 2 ^ (-265 : ℤ) := by
    rw [show (-264 : ℤ) = -265 + 1 by norm_num, zpow_add₀ (two_ne_zero' ℝ), zpow_one]; ring
  have small : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-265 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have t0 : (0 : ℝ) ≤ 2 ^ (-265 : ℤ) := zpow_nonneg zero_le_two _
  have k : (1 : ℝ) + 17 / 10 ^ 8 ≤ (1 + 2 / 10 ^ 7) * (1 - 2 / 10 ^ 8) := by norm_num
  have d' := mul_le_mul_of_nonneg_left k Xq
  have ex : (X ^ q * (1 + 2 / 10 ^ 7) - (2 : ℝ) ^ (-265 : ℤ)) * (1 - 2 / 10 ^ 8) =
      X ^ q * ((1 + 2 / 10 ^ 7) * (1 - 2 / 10 ^ 8)) - (1 - 2 / 10 ^ 8) * (2 : ℝ) ^ (-265 : ℤ) := by ring
  have s : (1 - 2 / 10 ^ 8) * (2 : ℝ) ^ (-265 : ℤ) ≤ 2 ^ (-265 : ℤ) := mul_le_of_le_one_left t0 (by norm_num)
  linarith

lemma two264 : (2 : ℝ) ^ (-264 : ℤ) ≤ 1 / 10 ^ 70 := by
  have h : (10 : ℝ) ^ 70 ≤ 2 ^ 264 := by
    calc (10 : ℝ) ^ 70 ≤ 10 ^ 78 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = (10 ^ 3) ^ 26 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 26 := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ 2 ^ 264 := by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)
  rw [show (-264 : ℤ) = -((264 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ (pow_pos (by norm_num) _) h

/-- A rounded square root of a number that holds `X`. -/
lemma sqrt_out (M : ArithModel) {s : Float64Val} {X d : ℝ} (sf : s.IsFin) (s0 : 0 ≤ s.val) (X0 : 0 ≤ X)
    (d0 : 0 ≤ d) (d1 : d ≤ (2 : ℝ) ^ (-1060 : ℤ)) (hold : X * (1 + 9 / 10 ^ 7) ≤ s.val + d)
    (fin : (M.sqrt_rn s).IsFin) : Real.sqrt X ≤ (M.sqrt_rn s).val + 1 / 10 ^ 21 := by
  have v : (M.sqrt_rn s).val = M.rn (Real.sqrt s.val) := by
    rw [sqrt_rn_finite M sf s0] at fin ⊢
    exact roundRNVal_val M fin
  have a := root_held (q := 1 / 2) X0 s0 d0 (by norm_num) (by norm_num) hold
  have b := tiny_root (q := 1 / 2) d0 d1 (by norm_num)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at a
  have rq : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have r := rn_ge M (Real.sqrt_nonneg s.val)
  rw [← v] at r
  have m := mul_le_mul_of_nonneg_left (show Real.sqrt X * (1 + 2 / 10 ^ 7) - (2 : ℝ) ^ (-265 : ℤ) ≤
    Real.sqrt s.val by linarith) one_sub_u_nonneg
  have k : (1 : ℝ) ≤ (1 - u) * (1 + 2 / 10 ^ 7) := by rw [u_eq]; norm_num
  have c := mul_le_mul_of_nonneg_left k rq
  have t0 : (0 : ℝ) ≤ 2 ^ (-265 : ℤ) := zpow_nonneg zero_le_two _
  have t1 : (2 : ℝ) ^ (-265 : ℤ) ≤ 1 / 10 ^ 70 :=
    le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) two264
  have e : etaMin ≤ 1 / 10 ^ 70 := by
    have a : etaMin ≤ (2 : ℝ) ^ (-264 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact a.trans two264
  have mu : (1 - u) * (2 : ℝ) ^ (-265 : ℤ) ≤ 2 ^ (-265 : ℤ) := mul_le_of_le_one_left t0 one_sub_u_le_one
  have ex : (1 - u) * (Real.sqrt X * (1 + 2 / 10 ^ 7) - (2 : ℝ) ^ (-265 : ℤ)) =
      Real.sqrt X * ((1 - u) * (1 + 2 / 10 ^ 7)) - (1 - u) * (2 : ℝ) ^ (-265 : ℤ) := by ring
  have last : (1 : ℝ) / 10 ^ 70 + 1 / 10 ^ 70 ≤ 1 / 10 ^ 21 := by norm_num
  have e0 := etaMin_nonneg
  linarith

/-- A rounded product with `UP` does not lose, up to `etaMin`. -/
lemma up_out (M : ArithModel) {f : Float64Val} (f0 : 0 ≤ f.val) (fin : (M.mul_rn f (UP M)).IsFin) :
    f.val - etaMin ≤ (M.mul_rn f (UP M)).val := by
  obtain ⟨-, hU⟩ := UP_low M
  have m := (fin_mul_low M fin (x := f.val) (y := 1 + 9 / 10 ^ 10) f0 (by norm_num) le_rfl hU).1
  have k : (1 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [u_eq]; norm_num
  have c := mul_le_mul_of_nonneg_left k f0
  have ex : (1 - u) * (f.val * (1 + 9 / 10 ^ 10)) = f.val * ((1 - u) * (1 + 9 / 10 ^ 10)) := by ring
  have e0 := etaMin_nonneg
  linarith

/-- `math.sqrt` of the sum over at most 1000 forces. -/
lemma beta_low (M : ArithModel) {nb : ℕ} (hb : nb ≤ 1000) {Qs : Fin nb → ℝ} {S : Fin nb → Float64Val}
    (Q0 : ∀ l, 0 ≤ Qs l) (Sf : ∀ l, (S l).IsFin ∧ 0 ≤ (S l).val)
    (held : ∀ l, Qs l * (1 + 98 / 10 ^ 8) ≤ (S l).val + 4 * etaMin) {forces : Float64Val}
    (hf : forces ∈ Assume.torch.sum M S) (fin : (M.sqrt_rn forces).IsFin) :
    Real.sqrt (∑ l, Qs l) ≤ (M.sqrt_rn forces).val + 1 / 10 ^ 21 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  obtain ⟨ff, f0⟩ := sqrt_rn_isFin_args M fin
  obtain ⟨-, sl⟩ := Assume.torch.sum_lower M hf (fun l => nonNegOrInf_of_fin (Sf l).1 (Sf l).2)
  obtain ⟨-, sl⟩ := sl ff
  set Y := ∑ l, Qs l with hY
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun l _ => Q0 _
  set Z := ∑ l, (S l).val with hZ
  have Z0 : 0 ≤ Z := Finset.sum_nonneg fun l _ => (Sf _).2
  have a : Y * (1 + 98 / 10 ^ 8) ≤ Z + 4000 * etaMin := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => held l
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have : (nb : ℝ) * (4 * etaMin) ≤ 1000 * (4 * etaMin) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)
    linarith
  have shrink : 1 - 1000 * u ≤ (1 - u) ^ (nb - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have h : ((nb - 1 : ℕ) : ℝ) ≤ 1000 := by exact_mod_cast le_trans (Nat.sub_le _ _) hb
    have := mul_le_mul_of_nonneg_right h u0
    linarith
  have b : (1 - 1000 * u) * Z ≤ forces.val := (mul_le_mul_of_nonneg_right shrink Z0).trans sl
  have n1 : (0 : ℝ) ≤ 1 - 1000 * u := by rw [u_eq]; norm_num
  have k : (1 : ℝ) + 9 / 10 ^ 7 ≤ (1 - 1000 * u) * (1 + 98 / 10 ^ 8) := by rw [u_eq]; norm_num
  have c1 := mul_le_mul_of_nonneg_left k Y0
  have c2 := mul_le_mul_of_nonneg_left a n1
  have c3 : (1 - 1000 * u) * (4000 * etaMin) ≤ 4000 * etaMin :=
    mul_le_of_le_one_left (by linarith) (by linarith)
  have hold : Y * (1 + 9 / 10 ^ 7) ≤ forces.val + 4000 * etaMin := by
    have ex : (1 - 1000 * u) * (Y * (1 + 98 / 10 ^ 8)) = Y * ((1 - 1000 * u) * (1 + 98 / 10 ^ 8)) := by ring
    have ex2 : (1 - 1000 * u) * (Z + 4000 * etaMin) =
        (1 - 1000 * u) * Z + (1 - 1000 * u) * (4000 * etaMin) := by ring
    linarith
  have d : 4000 * etaMin ≤ (2 : ℝ) ^ (-1060 : ℤ) := by
    have h : (2 : ℝ) ^ (-1062 : ℤ) = 4096 * etaMin := by
      rw [etaMin_eq, show (-1062 : ℤ) = 12 + -1074 by norm_num, zpow_add₀ (two_ne_zero' ℝ),
        show (2 : ℝ) ^ (12 : ℤ) = 4096 by norm_num]
    have : (2 : ℝ) ^ (-1062 : ℤ) ≤ 2 ^ (-1060 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    linarith
  exact sqrt_out M ff f0 Y0 (mul_nonneg (by norm_num) etaMin_nonneg) d hold fin

/-- The mean of two held sums, line 368. -/
lemma avg_hold (M : ArithModel) {a b two : Float64Val} {Qa Qb : ℝ} (af : a.IsFin ∧ 0 ≤ a.val)
    (bf : b.IsFin ∧ 0 ≤ b.val) (tf : two.IsFin) (tv : two.val = 2) (Qa0 : 0 ≤ Qa) (Qb0 : 0 ≤ Qb)
    (h1 : Qa * (1 + 98 / 10 ^ 8) ≤ a.val + 4 * etaMin) (h2 : Qb * (1 + 98 / 10 ^ 8) ≤ b.val + 4 * etaMin) :
    NonNegOrInf (M.div_rn (M.add_rn a b) two) ∧ ((M.div_rn (M.add_rn a b) two).IsFin →
      (Qa + Qb) / 2 * (1 + 9 / 10 ^ 7) ≤ (M.div_rn (M.add_rn a b) two).val + 8 * etaMin) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  set s := M.add_rn a b with hs
  have sn : NonNegOrInf s := nonNegOrInf_add_rn M (nonNegOrInf_of_fin af.1 af.2) (nonNegOrInf_of_fin bf.1 bf.2)
  refine ⟨nonNegOrInf_div M sn tf (by rw [tv]; norm_num), fun fw => ?_⟩
  have fa := div_rn_isFin_left M fw
  have a0 := fin_add_low M fa af.2 bf.2
  have wv : (M.div_rn s two).val = M.rn (s.val / 2) := by
    rw [div_rn_val M fa tf fw, tv]
  have r := rn_ge M (show 0 ≤ s.val / 2 from div_nonneg a0.2 zero_le_two)
  rw [← wv] at r
  set Y := (Qa + Qb) / 2 with hY
  have Y0 : 0 ≤ Y := div_nonneg (add_nonneg Qa0 Qb0) zero_le_two
  set Z := a.val + b.val with hZ
  have Z0 : 0 ≤ Z := add_nonneg af.2 bf.2
  have yz : Y * (1 + 98 / 10 ^ 8) ≤ Z / 2 + 4 * etaMin := by
    have ex : Y * (1 + 98 / 10 ^ 8) = (Qa * (1 + 98 / 10 ^ 8) + Qb * (1 + 98 / 10 ^ 8)) / 2 := by rw [hY]; ring
    linarith
  have m1 := mul_le_mul_of_nonneg_left (show (1 - u) * Z / 2 ≤ s.val / 2 by
    have := a0.1; linarith) one_sub_u_nonneg
  have k1 : (1 : ℝ) + 9 / 10 ^ 7 ≤ (1 - u) * (1 - u) * (1 + 98 / 10 ^ 8) := by rw [u_eq]; norm_num
  have c1 := mul_le_mul_of_nonneg_left k1 Y0
  have c2 := mul_le_mul_of_nonneg_left yz (mul_nonneg one_sub_u_nonneg one_sub_u_nonneg)
  have uu : (1 - u) * (1 - u) ≤ 1 :=
    (mul_le_of_le_one_left one_sub_u_nonneg one_sub_u_le_one).trans one_sub_u_le_one
  have c3 : (1 - u) * (1 - u) * (4 * etaMin) ≤ 4 * etaMin := mul_le_of_le_one_left (by linarith) uu
  have ex : (1 - u) * (1 - u) * (Y * (1 + 98 / 10 ^ 8)) = Y * ((1 - u) * (1 - u) * (1 + 98 / 10 ^ 8)) := by
    ring
  have ex2 : (1 - u) * (1 - u) * (Z / 2 + 4 * etaMin) =
      (1 - u) * ((1 - u) * Z / 2) + (1 - u) * (1 - u) * (4 * etaMin) := by ring
  linarith

/-- `far`, line 373: `kb * weights.sum() * UP`, for terms `E k` that the weights hold with a spare factor. -/
lemma far_low (M : ArithModel) {K : ℕ} (hK : K ≤ 2000) {w : Fin K → Float64Val} {E : Fin K → ℝ}
    (wn : ∀ k, NonNegOrInf (w k)) (E0 : ∀ k, 0 ≤ E k)
    (one : ∀ k, (w k).IsFin → E k * (1 + 1 / 10 ^ 8) ≤ (w k).val + 1 / 10 ^ 60)
    {kb total : Float64Val} (kb0 : 0 ≤ kb.val) (kb1 : kb.val ≤ 1) (ht : total ∈ Assume.torch.sum M w)
    (fin : (M.mul_rn (M.mul_rn kb total) (UP M)).IsFin) :
    kb.val * ∑ k, E k ≤ (M.mul_rn (M.mul_rn kb total) (UP M)).val + 1 / 10 ^ 50 ∧
      0 ≤ (M.mul_rn (M.mul_rn kb total) (UP M)).val := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have eta : etaMin ≤ 1 / 10 ^ 200 := by
    have a : etaMin ≤ (2 : ℝ) ^ (-800 : ℤ) := by
      rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact a.trans two800
  have fkt := (mul_rn_isFin_args M fin).1
  have ftot := (mul_rn_isFin_args M fkt).2
  obtain ⟨tn, sl⟩ := Assume.torch.sum_lower M ht wn
  obtain ⟨fw, sl⟩ := sl ftot
  set Z := ∑ k, (w k).val with hZ
  have Z0 : 0 ≤ Z := Finset.sum_nonneg fun k _ => (wn k).2 (fw k)
  have sumE : (∑ k, E k) * (1 + 1 / 10 ^ 8) ≤ Z + 2000 * (1 / 10 ^ 60) := by
    have h := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => one k (fw k)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have : (K : ℝ) * (1 / 10 ^ 60) ≤ 2000 * (1 / 10 ^ 60) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
    linarith
  have shrink : 1 - 2000 * u ≤ (1 - u) ^ (K - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u _)
    have h : ((K - 1 : ℕ) : ℝ) ≤ 2000 := by exact_mod_cast le_trans (Nat.sub_le _ _) hK
    have := mul_le_mul_of_nonneg_right h u0
    linarith
  have tl : (1 - 2000 * u) * Z ≤ total.val := (mul_le_mul_of_nonneg_right shrink Z0).trans sl
  have S0 : 0 ≤ ∑ k, E k := Finset.sum_nonneg fun k _ => E0 k
  have m1 := fin_mul_low M fkt (x := kb.val) (y := (1 - 2000 * u) * Z) kb0
    (mul_nonneg (by rw [u_eq]; norm_num) Z0) le_rfl tl
  obtain ⟨-, hU⟩ := UP_low M
  have m2 := fin_mul_low M fin (x := (M.mul_rn kb total).val) (y := 1 + 9 / 10 ^ 10) m1.2 (by norm_num) le_rfl hU
  refine ⟨?_, m2.2⟩
  have up : (M.mul_rn kb total).val - etaMin / 2 ≤ (M.mul_rn (M.mul_rn kb total) (UP M)).val := by
    have k : (1 : ℝ) ≤ (1 - u) * (1 + 9 / 10 ^ 10) := by rw [u_eq]; norm_num
    have c' := mul_le_mul_of_nonneg_left k m1.2
    have ex : (1 - u) * ((M.mul_rn kb total).val * (1 + 9 / 10 ^ 10)) =
        (M.mul_rn kb total).val * ((1 - u) * (1 + 9 / 10 ^ 10)) := by ring
    linarith [m2.1]
  have main : (∑ k, E k) - 2000 * (1 / 10 ^ 60) ≤ (1 - u) * ((1 - 2000 * u) * Z) := by
    have k : (1 : ℝ) ≤ (1 - u) * (1 - 2000 * u) * (1 + 1 / 10 ^ 8) := by rw [u_eq]; norm_num
    have c1 := mul_le_mul_of_nonneg_left k S0
    have n1 : (0 : ℝ) ≤ (1 - u) * (1 - 2000 * u) := mul_nonneg one_sub_u_nonneg (by rw [u_eq]; norm_num)
    have c2 := mul_le_mul_of_nonneg_left sumE n1
    have n2 : (1 - u) * (1 - 2000 * u) ≤ 1 := by
      have a : 1 - 2000 * u ≤ 1 := by linarith
      have b : (0 : ℝ) ≤ 1 - 2000 * u := by rw [u_eq]; norm_num
      exact (mul_le_of_le_one_left b one_sub_u_le_one).trans a
    have c3 : (1 - u) * (1 - 2000 * u) * (2000 * (1 / 10 ^ 60)) ≤ 2000 * (1 / 10 ^ 60) :=
      mul_le_of_le_one_left (by positivity) n2
    have ex : (1 - u) * (1 - 2000 * u) * ((∑ k, E k) * (1 + 1 / 10 ^ 8)) =
        (∑ k, E k) * ((1 - u) * (1 - 2000 * u) * (1 + 1 / 10 ^ 8)) := by ring
    have ex2 : (1 - u) * (1 - 2000 * u) * (Z + 2000 * (1 / 10 ^ 60)) =
        (1 - u) * ((1 - 2000 * u) * Z) + (1 - u) * (1 - 2000 * u) * (2000 * (1 / 10 ^ 60)) := by ring
    linarith
  have kbE : kb.val * (∑ k, E k) - 2000 * (1 / 10 ^ 60) ≤ kb.val * ((1 - u) * ((1 - 2000 * u) * Z)) := by
    have a := mul_le_mul_of_nonneg_left main kb0
    have b : kb.val * (2000 * (1 / 10 ^ 60)) ≤ 2000 * (1 / 10 ^ 60) := mul_le_of_le_one_left (by positivity) kb1
    have ex : kb.val * ((∑ k, E k) - 2000 * (1 / 10 ^ 60)) =
        kb.val * (∑ k, E k) - kb.val * (2000 * (1 / 10 ^ 60)) := by ring
    linarith
  have last : (2000 : ℝ) * (1 / 10 ^ 60) + 1 / 10 ^ 200 ≤ 1 / 10 ^ 50 := by norm_num
  have ex : (1 - u) * (kb.val * ((1 - 2000 * u) * Z)) = kb.val * ((1 - u) * ((1 - 2000 * u) * Z)) := by ring
  linarith [m1.1]

end adjoint.norms
