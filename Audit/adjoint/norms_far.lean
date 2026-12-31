import Audit.adjoint.norms_round

/-!
# `H₀`, `H₁` and one term of `far`, for `norm_bounds` of `norms.py`
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.norms

open adjoint.norms_stage (npPow UP)

/-- `H₀` and `H₁` of the page. -/
noncomputable def H0_exact (R : ℝ) : ℝ := (4 * Real.pi / (3 * R ^ 3)) ^ (1 / 12 : ℝ)

noncomputable def H1_exact (R : ℝ) : ℝ := H0_exact R * ((479001600 : ℝ) / 3 ^ 12) ^ (1 / 12 : ℝ)

lemma e200 : etaMin ≤ 1 / 10 ^ 200 := by
  have a : etaMin ≤ (2 : ℝ) ^ (-800 : ℤ) := by
    rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  exact a.trans two800

lemma t200 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 / 10 ^ 200 := by
  have a : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-800 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  exact a.trans two800

/-- A quotient of finite numbers that stays far below the largest double. -/
lemma div_fin (M : ArithModel) {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (b0 : 0 < b.val)
    (r0 : 0 ≤ a.val / b.val) (r1 : a.val / b.val ≤ 2 ^ (400 : ℤ)) :
    (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
  have fin : (M.div_rn a b).IsFin := by
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin fa
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin fb
    have y0 : y ≠ 0 := by rw [ey] at b0; exact b0.ne'
    have eq : M.div_rn a b = roundRNVal M.rn M.rn_mem (a.val / b.val) := by
      rw [ex, ey]; exact M.div_rn_fin x hx y hy y0
    have le : |M.rn (a.val / b.val)| ≤ omegaMax :=
      (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (e := 400) (by norm_num))
        (by rwa [abs_of_nonneg r0])).trans (two_zpow_le_omegaMax (by norm_num))
    rw [eq]
    unfold roundRNVal
    rw [dif_pos le]
    trivial
  exact ⟨fin, div_rn_val M fa fb fin⟩

/-- `3 * R_m ** 3`. -/
private lemma triple (M : ArithModel) {p3 : Float64Val} {R : ℝ} (R3l : (1 : ℝ) / 10 ^ 6 ≤ R ^ 3)
    (R3h : R ^ 3 ≤ 10 ^ 90) (f3 : p3.IsFin)
    (p3b : R ^ 3 * (1 - 11 / 10 ^ 9) ≤ p3.val ∧ p3.val ≤ R ^ 3 * (1 + 11 / 10 ^ 9)) :
    (M.mul_rn (lit M 3) p3).IsFin ∧ 3 * R ^ 3 * (1 - 12 / 10 ^ 9) ≤ (M.mul_rn (lit M 3) p3).val ∧
      (M.mul_rn (lit M 3) p3).val ≤ 3 * R ^ 3 * (1 + 12 / 10 ^ 9) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have R30 : 0 < R ^ 3 := lt_of_lt_of_le (by norm_num) R3l
  have p30 : 0 < p3.val := lt_of_lt_of_le (mul_pos R30 (by norm_num)) p3b.1
  obtain ⟨l3f, l3v⟩ := lit_nat M (n := 3) (by norm_num)
  simp only [Nat.cast_ofNat] at l3f l3v
  have mfin : (M.mul_rn (lit M 3) p3).IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨l3f, f3, ?_⟩
    rw [l3v]
    have a : 3 * p3.val ≤ 2 ^ (400 : ℤ) := by
      have k : (3 : ℝ) * (10 ^ 90 * (1 + 11 / 10 ^ 9)) ≤ 2 ^ (400 : ℤ) :=
        le_trans (by norm_num) big400
      have := mul_le_mul_of_nonneg_right R3h (show (0 : ℝ) ≤ 1 + 11 / 10 ^ 9 by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left (p3b.2.trans this) (by norm_num)) k
    have n : 0 ≤ 3 * p3.val := mul_nonneg (by norm_num) p30.le
    have h400 := isFloat64Unbounded_zpow (e := 400) (by norm_num)
    exact (abs_rn_le_of_abs_le M h400 (by rwa [abs_of_nonneg n])).trans (two_zpow_le_omegaMax (by norm_num))
  set m := M.mul_rn (lit M 3) p3 with hm
  have mv : m.val = M.rn (3 * p3.val) := by rw [hm, mul_rn_val M mfin, l3v]
  have mb : 3 * R ^ 3 * (1 - 12 / 10 ^ 9) ≤ m.val ∧ m.val ≤ 3 * R ^ 3 * (1 + 12 / 10 ^ 9) := by
    have n : (0 : ℝ) ≤ 3 * p3.val := by linarith
    have a := rn_ge M n
    have b := rn_le M n
    rw [← mv] at a b
    have t : etaMin ≤ R ^ 3 / 10 ^ 12 := by
      have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 6 / 10 ^ 12 := by norm_num
      exact e200.trans (a.trans (div_le_div_of_nonneg_right R3l (by norm_num)))
    constructor
    · have k : (1 : ℝ) - 115 / 10 ^ 10 ≤ (1 - u) * (1 - 11 / 10 ^ 9) := by rw [u_eq]; norm_num
      have c := mul_le_mul_of_nonneg_left k (show 0 ≤ 3 * R ^ 3 by linarith)
      have d := mul_le_mul_of_nonneg_left (show 3 * (R ^ 3 * (1 - 11 / 10 ^ 9)) ≤ 3 * p3.val by linarith [p3b.1])
        one_sub_u_nonneg
      have ex : (1 - u) * (3 * (R ^ 3 * (1 - 11 / 10 ^ 9))) = 3 * R ^ 3 * ((1 - u) * (1 - 11 / 10 ^ 9)) := by ring
      linarith
    · have k : (1 + u) * (1 + 11 / 10 ^ 9) ≤ 1 + 115 / 10 ^ 10 := by rw [u_eq]; norm_num
      have c := mul_le_mul_of_nonneg_left k (show 0 ≤ 3 * R ^ 3 by linarith)
      have d := mul_le_mul_of_nonneg_left (show 3 * p3.val ≤ 3 * (R ^ 3 * (1 + 11 / 10 ^ 9)) by linarith [p3b.2])
        (show (0 : ℝ) ≤ 1 + u by linarith)
      have ex : (1 + u) * (3 * (R ^ 3 * (1 + 11 / 10 ^ 9))) = 3 * R ^ 3 * ((1 + u) * (1 + 11 / 10 ^ 9)) := by ring
      linarith
  have m0 : 0 < m.val := lt_of_lt_of_le (mul_pos (by linarith) (by norm_num)) mb.1
  exact ⟨mfin, mb⟩

/-- `4 * math.pi`: finite. -/
lemma fourPi_fin (M : ArithModel) : (M.mul_rn (lit M 4) (lit M Real.pi)).IsFin := by
  have p3' := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have big : (16 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (4 : ℤ) ≤ 400 by norm_num)
    exact le_trans (by norm_num) this
  have h16 : IsFloat64Unbounded (16 : ℝ) := by
    have h := isFloat64Unbounded_zpow (e := 4) (by norm_num)
    rwa [show (2 : ℝ) ^ (4 : ℤ) = 16 by norm_num] at h
  have fpfin : (M.mul_rn (lit M 4) (lit M Real.pi)).IsFin := by
    obtain ⟨f4, v4⟩ := lit_small M (x := 4) (by norm_num) (le_trans (by norm_num) big)
    obtain ⟨fpi, vpi⟩ := lit_small M Real.pi_pos.le (le_trans (by linarith) big)
    have h4 : M.rn 4 = 4 := by
      have h := isFloat64Unbounded_zpow (e := 2) (by norm_num)
      rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num] at h
      exact rn_of_unbounded M h
    have pi4 : M.rn Real.pi ≤ 4 := by
      have h := rn_mono M p4
      rwa [h4] at h
    have pi0 : 0 ≤ M.rn Real.pi := rn_nonneg M Real.pi_pos.le
    refine (mul_rn_isFin_iff M).2 ⟨f4, fpi, ?_⟩
    rw [v4, vpi, h4]
    have n : 0 ≤ 4 * M.rn Real.pi := by linarith
    have a := abs_rn_le_of_abs_le M h16 (x := 4 * M.rn Real.pi) (by rw [abs_of_nonneg n]; linarith)
    refine a.trans (le_trans (le_trans ?_ (two_zpow_le_omegaMax (e := 4) (by norm_num))) le_rfl)
    norm_num
  exact fpfin

/-- The quotient `4 π / (3 R^3)` of line 361. -/
private lemma quotient (M : ArithModel) {m : Float64Val} {R : ℝ} (R3l : (1 : ℝ) / 10 ^ 6 ≤ R ^ 3)
    (R3h : R ^ 3 ≤ 10 ^ 90) (mfin : m.IsFin)
    (mb : 3 * R ^ 3 * (1 - 12 / 10 ^ 9) ≤ m.val ∧ m.val ≤ 3 * R ^ 3 * (1 + 12 / 10 ^ 9)) :
    let q := M.div_rn (M.mul_rn (lit M 4) (lit M Real.pi)) m
    q.IsFin ∧ 4 * Real.pi / (3 * R ^ 3) * (1 - 15 / 10 ^ 9) ≤ q.val ∧ 0 ≤ q.val := by
  intro q
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have p3' := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have R30 : 0 < R ^ 3 := lt_of_lt_of_le (by norm_num) R3l
  have m0 : 0 < m.val := lt_of_lt_of_le (mul_pos (by linarith) (by norm_num)) mb.1
  have fpfin := fourPi_fin M
  obtain ⟨fpl, fph⟩ := fourPi_low M fpfin
  set fp := M.mul_rn (lit M 4) (lit M Real.pi) with hfp
  have fp0 : 0 ≤ fp.val := by
    have : (0 : ℝ) ≤ 1 - 4 * u := by rw [u_eq]; norm_num
    exact le_trans (mul_nonneg (by linarith) this) fpl
  set Q0 := 4 * Real.pi / (3 * R ^ 3) with hQ
  have Q00 : 0 < Q0 := div_pos (by linarith) (by linarith)
  have Q0l : 1 / 10 ^ 96 ≤ Q0 := by
    rw [hQ, le_div_iff₀ (by linarith)]
    have a := mul_le_mul_of_nonneg_left R3h (show (0 : ℝ) ≤ 3 / 10 ^ 96 by norm_num)
    have b : (3 : ℝ) / 10 ^ 96 * 10 ^ 90 ≤ 12 := by norm_num
    have ex : (1 : ℝ) / 10 ^ 96 * (3 * R ^ 3) = 3 / 10 ^ 96 * R ^ 3 := by ring
    linarith
  have ratio : Q0 * (1 - 13 / 10 ^ 9) ≤ fp.val / m.val := by
    rw [le_div_iff₀ m0]
    have a := mul_le_mul_of_nonneg_left mb.2 (mul_nonneg Q00.le (show (0 : ℝ) ≤ 1 - 13 / 10 ^ 9 by norm_num))
    have e : Q0 * (3 * R ^ 3) = 4 * Real.pi := by
      rw [hQ]; exact div_mul_cancel₀ _ (by linarith : (0 : ℝ) < 3 * R ^ 3).ne'
    have k : (1 - 13 / 10 ^ 9) * (1 + 12 / 10 ^ 9) ≤ 1 - 4 * u := by rw [u_eq]; norm_num
    have c := mul_le_mul_of_nonneg_left k (show 0 ≤ 4 * Real.pi by linarith)
    have ex : Q0 * (1 - 13 / 10 ^ 9) * (3 * R ^ 3 * (1 + 12 / 10 ^ 9)) =
        Q0 * (3 * R ^ 3) * ((1 - 13 / 10 ^ 9) * (1 + 12 / 10 ^ 9)) := by ring
    rw [ex, e] at a
    linarith
  have ratio0 : 0 ≤ fp.val / m.val := div_nonneg fp0 m0.le
  have ratio1 : fp.val / m.val ≤ 2 ^ (400 : ℤ) := by
    rw [div_le_iff₀ m0]
    have a : 3 * (1 / 10 ^ 6) * (1 - 12 / 10 ^ 9) ≤ m.val :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) mb.1
    have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 2 ^ (400 : ℤ) from zpow_nonneg zero_le_two _)
    have k : (16 : ℝ) ≤ 2 ^ (400 : ℤ) * (3 * (1 / 10 ^ 6) * (1 - 12 / 10 ^ 9)) := by
      have k' : (16 : ℝ) ≤ 10 ^ 100 * (3 * (1 / 10 ^ 6) * (1 - 12 / 10 ^ 9)) := by norm_num
      exact k'.trans (mul_le_mul_of_nonneg_right big400 (by norm_num))
    exact fph.trans (k.trans b)
  obtain ⟨qfin, qv⟩ := div_fin M fpfin mfin m0 ratio0 ratio1
  change q.IsFin at qfin
  change q.val = M.rn (fp.val / m.val) at qv
  have qb : Q0 * (1 - 15 / 10 ^ 9) ≤ q.val ∧ 0 ≤ q.val := by
    have a := rn_ge M ratio0
    rw [← qv] at a
    refine ⟨?_, by rw [qv]; exact rn_nonneg M ratio0⟩
    have b := mul_le_mul_of_nonneg_left ratio one_sub_u_nonneg
    have k : (1 : ℝ) - 14 / 10 ^ 9 ≤ (1 - u) * (1 - 13 / 10 ^ 9) := by rw [u_eq]; norm_num
    have c := mul_le_mul_of_nonneg_left k Q00.le
    have t : etaMin ≤ Q0 / 10 ^ 9 := by
      have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 96 / 10 ^ 9 := by norm_num
      exact e200.trans (a.trans (div_le_div_of_nonneg_right Q0l (by norm_num)))
    have ex : (1 - u) * (Q0 * (1 - 13 / 10 ^ 9)) = Q0 * ((1 - u) * (1 - 13 / 10 ^ 9)) := by ring
    linarith
  exact ⟨qfin, qb⟩

/-- `math.factorial(12) / 3.0 ** 12` of line 362. -/
private lemma quotient12 (M : ArithModel) {p12 : Float64Val} (f12 : p12.IsFin)
    (p12b : 3 ^ 12 * (1 - 11 / 10 ^ 9) ≤ p12.val ∧ p12.val ≤ 3 ^ 12 * (1 + 11 / 10 ^ 9)) :
    let r := M.div_rn (lit M (479001600 : ℕ)) p12
    r.IsFin ∧ (479001600 : ℝ) / 3 ^ 12 * (1 - 15 / 10 ^ 9) ≤ r.val ∧ 0 ≤ r.val := by
  intro r
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have p120 : 0 < p12.val := lt_of_lt_of_le (by norm_num) p12b.1
  obtain ⟨ff, fv⟩ := lit_nat M (n := 479001600) (by norm_num)
  set C12 : ℝ := 479001600 / 3 ^ 12 with hC
  have C1 : 1 ≤ C12 := by rw [hC]; norm_num
  have r12 : C12 * (1 - 13 / 10 ^ 9) ≤ (lit M (479001600 : ℕ)).val / p12.val := by
    rw [fv, le_div_iff₀ p120]
    have a := mul_le_mul_of_nonneg_left p12b.2
      (mul_nonneg (le_trans zero_le_one C1) (show (0 : ℝ) ≤ 1 - 13 / 10 ^ 9 by norm_num))
    have e : C12 * 3 ^ 12 = ((479001600 : ℕ) : ℝ) := by rw [hC]; norm_num
    have k : (1 - 13 / 10 ^ 9) * (1 + 11 / 10 ^ 9) ≤ (1 : ℝ) := by norm_num
    have c := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ ((479001600 : ℕ) : ℝ) from Nat.cast_nonneg _)
    have ex : C12 * (1 - 13 / 10 ^ 9) * (3 ^ 12 * (1 + 11 / 10 ^ 9)) =
        C12 * 3 ^ 12 * ((1 - 13 / 10 ^ 9) * (1 + 11 / 10 ^ 9)) := by ring
    rw [ex, e] at a
    linarith
  have r120 : 0 ≤ (lit M (479001600 : ℕ)).val / p12.val := div_nonneg (by rw [fv]; exact Nat.cast_nonneg _) p120.le
  have r121 : (lit M (479001600 : ℕ)).val / p12.val ≤ 2 ^ (400 : ℤ) := by
    rw [fv, div_le_iff₀ p120]
    have a : (1 : ℝ) ≤ p12.val := le_trans (by norm_num) p12b.1
    have b := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 2 ^ (400 : ℤ) from zpow_nonneg zero_le_two _)
    have k : ((479001600 : ℕ) : ℝ) ≤ 2 ^ (400 : ℤ) * 1 := by
      rw [mul_one]
      exact le_trans (by norm_num) big400
    exact k.trans b
  obtain ⟨rfin, rv⟩ := div_fin M ff f12 p120 r120 r121
  change r.IsFin at rfin
  change r.val = M.rn ((lit M (479001600 : ℕ)).val / p12.val) at rv
  have rb : C12 * (1 - 15 / 10 ^ 9) ≤ r.val ∧ 0 ≤ r.val := by
    have a := rn_ge M r120
    rw [← rv] at a
    refine ⟨?_, by rw [rv]; exact rn_nonneg M r120⟩
    have b := mul_le_mul_of_nonneg_left r12 one_sub_u_nonneg
    have k : (1 : ℝ) - 14 / 10 ^ 9 ≤ (1 - u) * (1 - 13 / 10 ^ 9) := by rw [u_eq]; norm_num
    have c := mul_le_mul_of_nonneg_left k (le_trans zero_le_one C1)
    have t : etaMin ≤ C12 / 10 ^ 9 := by
      have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 9 := by norm_num
      exact e200.trans (a.trans (div_le_div_of_nonneg_right C1 (by norm_num)))
    have ex : (1 - u) * (C12 * (1 - 13 / 10 ^ 9)) = C12 * ((1 - u) * (1 - 13 / 10 ^ 9)) := by ring
    linarith
  exact ⟨rfin, rb⟩

/-- A power with the exponent `1 / 12` in double, from below. -/
private lemma root12 (M : ArithModel) {y f : Float64Val} {Y : ℝ} (yn : NonNegOrInf y) (Y0 : 0 ≤ Y)
    (le : Y * (1 - 15 / 10 ^ 9) ≤ y.val) (hf : f ∈ npPow y (lit M (1 / 12)).val) (ff' : f.IsFin) :
    Y ^ (1 / 12 : ℝ) * (1 - 36 / 10 ^ 9) - (2 : ℝ) ^ (-1021 : ℤ) ≤ f.val := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have big : (1 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (0 : ℤ) ≤ 400 by norm_num)
    rwa [zpow_zero] at this
  have e12 : |(lit M (1 / 12)).val - 1 / 12| ≤ u := by
    obtain ⟨-, v⟩ := lit_small M (x := 1 / 12) (by norm_num) (le_trans (by norm_num) big)
    rw [v]
    have a := abs_rn_sub_le_of_nonneg M (x := 1 / 12) (by norm_num)
    have b : etaMin / 2 ≤ u / 2 := by
      have k : (1 : ℝ) / 10 ^ 200 ≤ u := by rw [u_eq]; norm_num
      have := e200
      linarith
    linarith
  obtain ⟨fy, y0, low', -⟩ := npPow_low hf ff' (fun h => yn.2 h) (q := 1 / 12) (by norm_num) e12
  refine le_trans (sub_le_sub_right ?_ _) low'
  have a := Real.rpow_le_rpow (mul_nonneg Y0 (by norm_num)) le (show (0 : ℝ) ≤ 1 / 12 by norm_num)
  rw [Real.mul_rpow Y0 (by norm_num)] at a
  have b : (1 : ℝ) - 15 / 10 ^ 9 ≤ (1 - 15 / 10 ^ 9) ^ (1 / 12 : ℝ) :=
    Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have Yr : 0 ≤ Y ^ (1 / 12 : ℝ) := Real.rpow_nonneg Y0 _
  have c' := mul_le_mul_of_nonneg_left b Yr
  have d := mul_le_mul_of_nonneg_right (c'.trans a) (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 8 by norm_num)
  have k : (1 : ℝ) - 36 / 10 ^ 9 ≤ (1 - 15 / 10 ^ 9) * (1 - 2 / 10 ^ 8) := by norm_num
  have g := mul_le_mul_of_nonneg_left k Yr
  have ex : Y ^ (1 / 12 : ℝ) * (1 - 15 / 10 ^ 9) * (1 - 2 / 10 ^ 8) =
      Y ^ (1 / 12 : ℝ) * ((1 - 15 / 10 ^ 9) * (1 - 2 / 10 ^ 8)) := by ring
  linarith

/-- The exact numbers `H₀`, `H₁` and their sizes. -/
private lemma H_sizes {R : ℝ} (R0 : 0 < R) (R3l : (1 : ℝ) / 10 ^ 6 ≤ R ^ 3) (R3h : R ^ 3 ≤ 10 ^ 90) :
    1 / 10 ^ 8 ≤ H0_exact R ∧ H0_exact R ≤ 4 ∧ 1 / 10 ^ 8 ≤ H1_exact R ∧ H1_exact R ≤ 8 ∧
      1 ≤ ((479001600 : ℝ) / 3 ^ 12) ^ (1 / 12 : ℝ) := by
  have p3' := Real.pi_gt_three
  have p4 := Real.pi_le_four
  have R30 : 0 < R ^ 3 := pow_pos R0 _
  set C12 : ℝ := 479001600 / 3 ^ 12 with hC
  have C1 : 1 ≤ C12 := by rw [hC]; norm_num
  have C2 : C12 ≤ 2 ^ 12 := by rw [hC]; norm_num
  set Q0 := 4 * Real.pi / (3 * R ^ 3) with hQ
  have Q00 : 0 < Q0 := div_pos (by linarith) (by linarith)
  have Q0l : 1 / 10 ^ 96 ≤ Q0 := by
    rw [hQ, le_div_iff₀ (by linarith)]
    have a := mul_le_mul_of_nonneg_left R3h (show (0 : ℝ) ≤ 3 / 10 ^ 96 by norm_num)
    have b : (3 : ℝ) / 10 ^ 96 * 10 ^ 90 ≤ 12 := by norm_num
    have ex : (1 : ℝ) / 10 ^ 96 * (3 * R ^ 3) = 3 / 10 ^ 96 * R ^ 3 := by ring
    linarith
  have Q0h : Q0 ≤ 4 ^ 12 := by
    rw [hQ, div_le_iff₀ (by linarith)]
    have a := mul_le_mul_of_nonneg_left R3l (show (0 : ℝ) ≤ 3 * 4 ^ 12 by norm_num)
    have b : (16 : ℝ) ≤ 3 * 4 ^ 12 * (1 / 10 ^ 6) := by norm_num
    have ex : (4 : ℝ) ^ 12 * (3 * R ^ 3) = 3 * 4 ^ 12 * R ^ 3 := by ring
    linarith
  have H0e : H0_exact R = Q0 ^ (1 / 12 : ℝ) := rfl
  have H1e : H1_exact R = H0_exact R * C12 ^ (1 / 12 : ℝ) := rfl
  set C := C12 ^ (1 / 12 : ℝ) with hCd
  have pw : ∀ a : ℝ, 0 ≤ a → (a ^ 12) ^ (1 / 12 : ℝ) = a := fun a a0 => by
    rw [show (1 : ℝ) / 12 = ((12 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast a0 (by norm_num)
  have H0l : 1 / 10 ^ 8 ≤ H0_exact R := by
    have a := Real.rpow_le_rpow (by positivity) (show ((1 : ℝ) / 10 ^ 8) ^ 12 ≤ Q0 by
      refine le_trans (le_of_eq ?_) Q0l
      rw [div_pow, one_pow, ← pow_mul]) (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rwa [pw _ (by positivity), ← H0e] at a
  have H0h : H0_exact R ≤ 4 := by
    have a := Real.rpow_le_rpow Q00.le Q0h (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rwa [pw _ (by norm_num), ← H0e] at a
  have Cl : 1 ≤ C := by
    have a := Real.rpow_le_rpow zero_le_one C1 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rwa [Real.one_rpow] at a
  have Ch : C ≤ 2 := by
    have a := Real.rpow_le_rpow (le_trans zero_le_one C1) C2 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    rwa [pw _ zero_le_two] at a
  have H1l : 1 / 10 ^ 8 ≤ H1_exact R := by
    rw [H1e]; exact H0l.trans (le_mul_of_one_le_right (le_trans (by norm_num) H0l) Cl)
  have H1h : H1_exact R ≤ 8 := by
    rw [H1e]
    exact (mul_le_mul H0h Ch (le_trans zero_le_one Cl) (by norm_num)).trans (by norm_num)
  exact ⟨H0l, H0h, H1l, H1h, Cl⟩

/-- `H₀`, `H₁` of lines 361-362, from below. -/
lemma H_low (M : ArithModel) {R_m p3 H0 p12 c : Float64Val} (low : (1 : ℝ) / 100 ≤ R_m.val)
    (high : R_m.val ≤ 10 ^ 30) (h3 : p3 ∈ npPow R_m 3) (f3 : p3.IsFin)
    (hH : H0 ∈ npPow (M.div_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (M.mul_rn (lit M 3) p3)) (lit M (1 / 12)).val)
    (h12 : p12 ∈ npPow (lit M 3) 12) (f12 : p12.IsFin)
    (hc : c ∈ npPow (M.div_rn (lit M (479001600 : ℕ)) p12) (lit M (1 / 12)).val) :
    (NonNegOrInf H0 ∧ NonNegOrInf c) ∧ (H0.IsFin → (M.mul_rn H0 c).IsFin →
      (H0_exact R_m.val * (1 - 5 / 10 ^ 8) ≤ H0.val ∧ H1_exact R_m.val * (1 - 1 / 10 ^ 7) ≤ (M.mul_rn H0 c).val) ∧
      (1 / 10 ^ 8 ≤ H0_exact R_m.val ∧ H0_exact R_m.val ≤ 4 ∧
        1 / 10 ^ 8 ≤ H1_exact R_m.val ∧ H1_exact R_m.val ≤ 8)) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have p3' := Real.pi_gt_three
  have p4 := Real.pi_le_four
  set R := R_m.val with hR
  have R0 : 0 < R := lt_of_lt_of_le (by norm_num) low
  have R3l : (1 : ℝ) / 10 ^ 6 ≤ R ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) low 3
    exact le_trans (by norm_num) this
  have R3h : R ^ 3 ≤ 10 ^ 90 := by
    have := pow_le_pow_left₀ R0.le high 3
    exact this.trans (le_of_eq (by rw [← pow_mul]))
  have R30 : 0 < R ^ 3 := pow_pos R0 _
  -- `R_m ** 3`
  obtain ⟨-, n3⟩ := h3.2 f3
  have n3 := n3 R0.le
  rw [← hR, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at n3
  have p3b : R ^ 3 * (1 - 11 / 10 ^ 9) ≤ p3.val ∧ p3.val ≤ R ^ 3 * (1 + 11 / 10 ^ 9) := by
    have t : (2 : ℝ) ^ (-1021 : ℤ) ≤ R ^ 3 / 10 ^ 9 := by
      have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 6 / 10 ^ 9 := by norm_num
      exact t200.trans (a.trans (div_le_div_of_nonneg_right R3l (by norm_num)))
    have := abs_le.1 n3
    constructor <;> linarith [this.1, this.2]
  have p30 : 0 < p3.val := lt_of_lt_of_le (mul_pos R30 (by norm_num)) p3b.1
  obtain ⟨mfin, mb⟩ := triple M R3l R3h f3 p3b
  obtain ⟨qfin, qb⟩ := quotient M R3l R3h mfin mb
  set q := M.div_rn (M.mul_rn (lit M 4) (lit M Real.pi)) (M.mul_rn (lit M 3) p3) with hq
  have qnn : NonNegOrInf q := nonNegOrInf_of_fin qfin qb.2
  have H0nn : NonNegOrInf H0 := hH.1 qnn
  obtain ⟨l3f, l3v⟩ := lit_nat M (n := 3) (by norm_num)
  simp only [Nat.cast_ofNat] at l3f l3v
  obtain ⟨-, n12⟩ := h12.2 f12
  have n12 := n12 (by rw [l3v]; norm_num)
  rw [l3v, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at n12
  have p12b : 3 ^ 12 * (1 - 11 / 10 ^ 9) ≤ p12.val ∧ p12.val ≤ 3 ^ 12 * (1 + 11 / 10 ^ 9) := by
    have t : (2 : ℝ) ^ (-1021 : ℤ) ≤ 3 ^ 12 / 10 ^ 9 := t200.trans (by norm_num)
    have := abs_le.1 n12
    constructor <;> linarith [this.1, this.2]
  obtain ⟨rfin, rb⟩ := quotient12 M f12 p12b
  set r := M.div_rn (lit M (479001600 : ℕ)) p12 with hr
  have rnn : NonNegOrInf r := nonNegOrInf_of_fin rfin rb.2
  have cnn : NonNegOrInf c := hc.1 rnn
  refine ⟨⟨H0nn, cnn⟩, fun fH fH1 => ?_⟩
  have fc : c.IsFin := (mul_rn_isFin_args M fH1).2
  obtain ⟨H0l, H0h, H1l, H1h, Cl⟩ := H_sizes R0 R3l R3h
  set C12 : ℝ := 479001600 / 3 ^ 12 with hC
  have C1 : 1 ≤ C12 := by rw [hC]; norm_num
  set Q0 := 4 * Real.pi / (3 * R ^ 3) with hQ
  have Q00 : 0 < Q0 := div_pos (by have := Real.pi_pos; linarith) (by linarith)
  have H0e : H0_exact R = Q0 ^ (1 / 12 : ℝ) := rfl
  have H1e : H1_exact R = H0_exact R * C12 ^ (1 / 12 : ℝ) := rfl
  set C := C12 ^ (1 / 12 : ℝ) with hCd
  have H00 : 0 ≤ H0_exact R := le_trans (by norm_num) H0l
  have tH : (2 : ℝ) ^ (-1021 : ℤ) ≤ H0_exact R / 10 ^ 9 := by
    have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 8 / 10 ^ 9 := by norm_num
    exact t200.trans (a.trans (div_le_div_of_nonneg_right H0l (by norm_num)))
  have v0 : H0_exact R * (1 - 4 / 10 ^ 8) ≤ H0.val := by
    have a := root12 M qnn Q00.le qb.1 hH fH
    rw [← H0e] at a
    have ex : H0_exact R * (1 - 4 / 10 ^ 8) =
        H0_exact R * (1 - 36 / 10 ^ 9) - H0_exact R * (4 / 10 ^ 9) := by ring
    have : H0_exact R / 10 ^ 9 ≤ H0_exact R * (4 / 10 ^ 9) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) H00
    linarith
  have vc : C * (1 - 4 / 10 ^ 8) ≤ c.val := by
    have a := root12 M rnn (le_trans zero_le_one C1) rb.1 hc fc
    rw [← hCd] at a
    have ex : C * (1 - 4 / 10 ^ 8) = C * (1 - 36 / 10 ^ 9) - C * (4 / 10 ^ 9) := by ring
    have : (2 : ℝ) ^ (-1021 : ℤ) ≤ C * (4 / 10 ^ 9) := by
      refine t200.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_right Cl (by norm_num)))
    linarith
  refine ⟨⟨le_trans (mul_le_mul_of_nonneg_left (by norm_num) H00) v0, ?_⟩, H0l, H0h, H1l, H1h⟩
  have a := (fin_mul_low M fH1 (x := H0_exact R * (1 - 4 / 10 ^ 8)) (y := C * (1 - 4 / 10 ^ 8))
    (mul_nonneg H00 (by norm_num)) (mul_nonneg (le_trans zero_le_one Cl) (by norm_num)) v0 vc).1
  rw [H1e]
  have P0 : 0 ≤ H0_exact R * C := mul_nonneg H00 (le_trans zero_le_one Cl)
  have P1 : 1 / 10 ^ 8 ≤ H0_exact R * C := H1e ▸ H1l
  have k : (1 : ℝ) - 9 / 10 ^ 8 ≤ (1 - u) * ((1 - 4 / 10 ^ 8) * (1 - 4 / 10 ^ 8)) := by rw [u_eq]; norm_num
  have c' := mul_le_mul_of_nonneg_left k P0
  have t : etaMin ≤ H0_exact R * C / 10 ^ 9 := by
    have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 8 / 10 ^ 9 := by norm_num
    exact e200.trans (a.trans (div_le_div_of_nonneg_right P1 (by norm_num)))
  have ex : (1 - u) * (H0_exact R * (1 - 4 / 10 ^ 8) * (C * (1 - 4 / 10 ^ 8))) =
      H0_exact R * C * ((1 - u) * ((1 - 4 / 10 ^ 8) * (1 - 4 / 10 ^ 8))) := by ring
  linarith

/-- One term of `far`, lines 372-373: `(pair X_k) (3.01 H₀ + |k₁-k₂| H₁)`. -/
lemma term_low (M : ArithModel) {m d : ℕ} (m1 : 1 ≤ m) (m2 : m ≤ 2) (hd : d ≤ 200)
    {X H0 H1 : Float64Val} {Xx h0 h1 : ℝ} (Xn : NonNegOrInf X) (H0n : NonNegOrInf H0) (H1n : NonNegOrInf H1)
    (fin : (M.mul_rn (M.mul_rn (lit M m) X) (M.add_rn (M.mul_rn (lit M (301 / 100)) H0)
      (M.mul_rn (lit M d) H1))).IsFin)
    (Xx0 : 0 ≤ Xx) (hX : X.IsFin → Xx * (1 + 17 / 10 ^ 8) ≤ X.val + (2 : ℝ) ^ (-264 : ℤ))
    (hH : H0.IsFin → H1.IsFin → (h0 * (1 - 5 / 10 ^ 8) ≤ H0.val ∧ h1 * (1 - 1 / 10 ^ 7) ≤ H1.val) ∧
      (1 / 10 ^ 8 ≤ h0 ∧ h0 ≤ 4 ∧ 1 / 10 ^ 8 ≤ h1 ∧ h1 ≤ 8)) :
    (m : ℝ) * Xx * (301 / 100 * h0 + (d : ℝ) * h1) * (1 + 1 / 10 ^ 8) ≤
      (M.mul_rn (M.mul_rn (lit M m) X) (M.add_rn (M.mul_rn (lit M (301 / 100)) H0)
        (M.mul_rn (lit M d) H1))).val + 1 / 10 ^ 60 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have e200 : etaMin ≤ 1 / 10 ^ 200 := adjoint.norms.e200
  have τ0 : (0 : ℝ) ≤ 2 ^ (-264 : ℤ) := zpow_nonneg zero_le_two _
  have τ1 := two264
  obtain ⟨ft, fb⟩ := mul_rn_isFin_args M fin
  obtain ⟨fm, fX⟩ := mul_rn_isFin_args M ft
  obtain ⟨fa, fc⟩ := add_rn_isFin_args M fb
  obtain ⟨f3, fH0⟩ := mul_rn_isFin_args M fa
  obtain ⟨fd, fH1⟩ := mul_rn_isFin_args M fc
  obtain ⟨⟨H0l, H1l⟩, h0l, h0h, h1l, h1h⟩ := hH fH0 fH1
  have h00 : 0 ≤ h0 := le_trans (by norm_num) h0l
  have h10 : 0 ≤ h1 := le_trans (by norm_num) h1l
  have big : (4 : ℝ) ≤ 2 ^ (400 : ℤ) := by
    have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (2 : ℤ) ≤ 400 by norm_num)
    exact le_trans (by norm_num) this
  obtain ⟨-, v3⟩ := lit_small M (x := 301 / 100) (by norm_num) (le_trans (by norm_num) big)
  have l3 : 301 / 100 * (1 - 2 * u) ≤ M.rn (301 / 100) := by
    have h := rn_ge M (x := 301 / 100) (by norm_num)
    have k : etaMin / 2 ≤ u * (301 / 100) := by
      have a : (1 : ℝ) / 10 ^ 200 ≤ u := by rw [u_eq]; norm_num
      linarith
    linarith
  obtain ⟨-, vd⟩ := lit_nat M (n := d) (by omega)
  obtain ⟨-, vm⟩ := lit_nat M (n := m) (by omega)
  have u2 : (0 : ℝ) ≤ 1 - 2 * u := by rw [u_eq]; norm_num
  -- the bracket
  have a := (fin_mul_low M fa (x := 301 / 100 * (1 - 2 * u)) (y := h0 * (1 - 5 / 10 ^ 8))
    (mul_nonneg (by norm_num) u2) (mul_nonneg h00 (by norm_num)) (by rw [v3]; exact l3) H0l)
  have b := (fin_mul_low M fc (x := (d : ℝ)) (y := h1 * (1 - 1 / 10 ^ 7)) (Nat.cast_nonneg _)
    (mul_nonneg h10 (by norm_num)) (le_of_eq vd.symm) H1l)
  set A := M.mul_rn (lit M (301 / 100)) H0 with hA
  set B := M.mul_rn (lit M d) H1 with hB
  have s := (fin_add_low M fb a.2 b.2)
  set br := M.add_rn A B with hbr
  set Bx := 301 / 100 * h0 + (d : ℝ) * h1 with hBx
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have Bl : 1 / 10 ^ 8 ≤ Bx := by
    have := mul_nonneg d0 h10
    linarith
  have Bh : Bx ≤ 1700 := by
    have d2 : (d : ℝ) ≤ 200 := by exact_mod_cast hd
    have := mul_le_mul d2 h1h h10 (by norm_num : (0 : ℝ) ≤ 200)
    linarith
  have B0 : 0 ≤ Bx := le_trans (by norm_num) Bl
  have brl : Bx * (1 - 12 / 10 ^ 8) ≤ br.val := by
    have k1 : (1 : ℝ) - 6 / 10 ^ 8 ≤ (1 - u) * ((1 - 2 * u) * (1 - 5 / 10 ^ 8)) := by rw [u_eq]; norm_num
    have k2 : (1 : ℝ) - 11 / 10 ^ 8 ≤ (1 - u) * (1 - 1 / 10 ^ 7) := by rw [u_eq]; norm_num
    have c1 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 301 / 100 * h0 by linarith)
    have c2 := mul_le_mul_of_nonneg_left k2 (mul_nonneg d0 h10)
    have a1 : 301 / 100 * h0 * (1 - 6 / 10 ^ 8) - etaMin / 2 ≤ A.val := by
      have ex : (1 - u) * (301 / 100 * (1 - 2 * u) * (h0 * (1 - 5 / 10 ^ 8))) =
          301 / 100 * h0 * ((1 - u) * ((1 - 2 * u) * (1 - 5 / 10 ^ 8))) := by ring
      linarith [a.1]
    have b1 : (d : ℝ) * h1 * (1 - 11 / 10 ^ 8) - etaMin / 2 ≤ B.val := by
      have ex : (1 - u) * ((d : ℝ) * (h1 * (1 - 1 / 10 ^ 7))) = (d : ℝ) * h1 * ((1 - u) * (1 - 1 / 10 ^ 7)) := by
        ring
      linarith [b.1]
    have sum : Bx * (1 - 11 / 10 ^ 8) - etaMin ≤ A.val + B.val := by
      have : 301 / 100 * h0 * (1 - 11 / 10 ^ 8) ≤ 301 / 100 * h0 * (1 - 6 / 10 ^ 8) :=
        mul_le_mul_of_nonneg_left (by norm_num) (by linarith)
      have ex : Bx * (1 - 11 / 10 ^ 8) = 301 / 100 * h0 * (1 - 11 / 10 ^ 8) + (d : ℝ) * h1 * (1 - 11 / 10 ^ 8) := by
        rw [hBx]; ring
      linarith
    have m1' := mul_le_mul_of_nonneg_left sum one_sub_u_nonneg
    have k3 : (1 : ℝ) - 115 / 10 ^ 9 ≤ (1 - u) * (1 - 11 / 10 ^ 8) := by rw [u_eq]; norm_num
    have c3 := mul_le_mul_of_nonneg_left k3 B0
    have et : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left e0 one_sub_u_le_one
    have t : etaMin ≤ Bx * (5 / 10 ^ 9) := by
      have a : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 8 * (5 / 10 ^ 9) := by norm_num
      exact e200.trans (a.trans (mul_le_mul_of_nonneg_right Bl (by norm_num)))
    have ex : (1 - u) * (Bx * (1 - 11 / 10 ^ 8) - etaMin) = Bx * ((1 - u) * (1 - 11 / 10 ^ 8)) - (1 - u) * etaMin := by
      ring
    have ex2 : Bx * (1 - 12 / 10 ^ 8) = Bx * (1 - 115 / 10 ^ 9) - Bx * (5 / 10 ^ 9) := by ring
    linarith [s.1]
  -- `pair X_k`
  have X0 : 0 ≤ X.val := Xn.2 fX
  have mr : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have mr2 : (m : ℝ) ≤ 2 := by exact_mod_cast m2
  have mX := fin_mul_low M ft (x := (m : ℝ)) (y := X.val) (by positivity) X0 (le_of_eq vm.symm) le_rfl
  set t := M.mul_rn (lit M m) X with htd
  have last := fin_mul_low M fin (x := t.val) (y := Bx * (1 - 12 / 10 ^ 8)) mX.2
    (mul_nonneg B0 (by norm_num)) le_rfl brl
  have XX := hX fX
  set τ := (2 : ℝ) ^ (-264 : ℤ) with hτ
  set Bl' := Bx * (1 - 12 / 10 ^ 8) with hBl
  have Bl0 : 0 ≤ Bl' := mul_nonneg B0 (by norm_num)
  have Blh : Bl' ≤ 1700 := le_trans (mul_le_of_le_one_right B0 (by norm_num)) Bh
  -- together
  have p1 : (m : ℝ) * (Xx * (1 + 17 / 10 ^ 8)) * Bl' ≤ (m : ℝ) * (X.val + τ) * Bl' :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left XX (by positivity)) Bl0
  have p2 : (m : ℝ) * τ * Bl' ≤ 2 * τ * 1700 :=
    mul_le_mul (mul_le_mul_of_nonneg_right mr2 τ0) Blh Bl0 (by positivity)
  have k : (1 : ℝ) + 4 / 10 ^ 8 ≤ (1 + 17 / 10 ^ 8) * (1 - 12 / 10 ^ 8) := by norm_num
  have p3' : (m : ℝ) * Xx * Bx * (1 + 4 / 10 ^ 8) ≤ (m : ℝ) * (Xx * (1 + 17 / 10 ^ 8)) * Bl' := by
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ (m : ℝ) * Xx * Bx by positivity)
    have ex : (m : ℝ) * (Xx * (1 + 17 / 10 ^ 8)) * Bl' =
        (m : ℝ) * Xx * Bx * ((1 + 17 / 10 ^ 8) * (1 - 12 / 10 ^ 8)) := by rw [hBl]; ring
    linarith
  set P := (m : ℝ) * Xx * Bx with hP
  have P0 : 0 ≤ P := by positivity
  have low : P * (1 + 4 / 10 ^ 8) - 2 * τ * 1700 ≤ (m : ℝ) * X.val * Bl' := by
    have ex : (m : ℝ) * (X.val + τ) * Bl' = (m : ℝ) * X.val * Bl' + (m : ℝ) * τ * Bl' := by ring
    linarith
  have p4 : (1 - u) * ((m : ℝ) * X.val) * Bl' - etaMin / 2 * Bl' ≤ t.val * Bl' := by
    have h := mul_le_mul_of_nonneg_right mX.1 Bl0
    have ex : ((1 - u) * ((m : ℝ) * X.val) - etaMin / 2) * Bl' =
        (1 - u) * ((m : ℝ) * X.val) * Bl' - etaMin / 2 * Bl' := by ring
    linarith
  have p5 := mul_le_mul_of_nonneg_left p4 one_sub_u_nonneg
  have p6 : (1 - u) * (1 - u) * (P * (1 + 4 / 10 ^ 8) - 2 * τ * 1700) ≤
      (1 - u) * (1 - u) * ((m : ℝ) * X.val * Bl') :=
    mul_le_mul_of_nonneg_left low (mul_nonneg one_sub_u_nonneg one_sub_u_nonneg)
  have eB : (1 - u) * (etaMin / 2 * Bl') ≤ etaMin * 850 := by
    have a : etaMin / 2 * Bl' ≤ etaMin * 850 := by
      have := mul_le_mul_of_nonneg_left Blh (show 0 ≤ etaMin / 2 by linarith)
      linarith
    exact (mul_le_of_le_one_left (mul_nonneg (by linarith) Bl0) one_sub_u_le_one).trans a
  have k2 : (1 : ℝ) + 1 / 10 ^ 8 ≤ (1 - u) * (1 - u) * (1 + 4 / 10 ^ 8) := by rw [u_eq]; norm_num
  have p7 := mul_le_mul_of_nonneg_left k2 P0
  have uu : (1 - u) * (1 - u) ≤ 1 :=
    (mul_le_of_le_one_left one_sub_u_nonneg one_sub_u_le_one).trans one_sub_u_le_one
  have p8 : (1 - u) * (1 - u) * (2 * τ * 1700) ≤ 2 * τ * 1700 := mul_le_of_le_one_left (by positivity) uu
  have small : 2 * τ * 1700 + etaMin * 851 ≤ 1 / 10 ^ 60 := by
    have b : (2 : ℝ) * (1 / 10 ^ 70) * 1700 + 1 / 10 ^ 200 * 851 ≤ 1 / 10 ^ 60 := by norm_num
    linarith
  have ex : (1 - u) * (1 - u) * (P * (1 + 4 / 10 ^ 8) - 2 * τ * 1700) =
      P * ((1 - u) * (1 - u) * (1 + 4 / 10 ^ 8)) - (1 - u) * (1 - u) * (2 * τ * 1700) := by ring
  have ex2 : (1 - u) * ((1 - u) * ((m : ℝ) * X.val) * Bl' - etaMin / 2 * Bl') =
      (1 - u) * (1 - u) * ((m : ℝ) * X.val * Bl') - (1 - u) * (etaMin / 2 * Bl') := by ring
  have ex3 : (1 - u) * (t.val * Bl') - etaMin / 2 ≤ (M.mul_rn t br).val := last.1
  linarith

end adjoint.norms
