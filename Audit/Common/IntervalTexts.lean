import Audit.Common.Float

/-!
# The decimal texts of the interval (`weights/tail.py`, lines 446-447)

`IntervalTexts.interval_texts`, `pay_w0`, `pay_cmu`, `pay_cex`: `weights/tail.md`, `tail_tests`, conclusion 5 and
"Why" 5.
-/

open NSOrbit NSOrbit.KitFloat

namespace IntervalTexts

/-! ## The decimal texts of the interval (`weights/tail.py`, lines 446-447) -/

private lemma near_step {k : ℕ} {x v w : ℝ} (h : (1 - u) ^ k * x ≤ v ∧ v ≤ (1 + u) ^ k * x)
    (h' : (1 - u) * v ≤ w ∧ w ≤ (1 + u) * v) : (1 - u) ^ (k + 1) * x ≤ w ∧ w ≤ (1 + u) ^ (k + 1) * x := by
  constructor
  · refine le_trans ?_ h'.1
    have := mul_le_mul_of_nonneg_left h.1 one_sub_u_nonneg
    exact le_trans (le_of_eq (by ring)) this
  · refine le_trans h'.2 ?_
    have := mul_le_mul_of_nonneg_left h.2 one_add_u_pos.le
    exact le_trans this (le_of_eq (by ring))

private lemma rn_near (M : ArithModel) {v : ℝ} (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ v) :
    (1 - u) * v ≤ M.rn v ∧ M.rn v ≤ (1 + u) * v :=
  ⟨rn_ge_of_normal M hv, rn_le_of_normal M hv⟩

private lemma text_near {w t : ℝ} (w0 : 0 ≤ w) (h : |t - w| ≤ u * |w|) : (1 - u) * w ≤ t ∧ t ≤ (1 + u) * w := by
  rw [abs_of_nonneg w0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- **The interval of the texts** (`tail_tests`, conclusion 5 and "Why" 5). `m` is the order, `aLo`, `aHi` the ends,
`Mg` is `MARGIN`. The held numbers are `Omega1 = RN(RN(m aLo) / Mg)`, then `RN(Omega1 Mg)` and `RN(m aHi)`; `t`, `t'`
are the exact numbers of the two texts, each within `u` of its double. -/
theorem interval_texts (M : ArithModel) {m aLo aHi Mg t t' : ℝ} (lo : (2 : ℝ) ^ (-500 : ℤ) ≤ m * aLo)
    (hi : (2 : ℝ) ^ (-500 : ℤ) ≤ m * aHi) (Mg0 : 0 < Mg) (Mg1 : Mg ≤ (2 : ℝ) ^ (500 : ℤ))
    (ht : |t - M.rn (M.rn (M.rn (m * aLo) / Mg) * Mg)| ≤ u * |M.rn (M.rn (M.rn (m * aLo) / Mg) * Mg)|)
    (ht' : |t' - M.rn (m * aHi)| ≤ u * |M.rn (m * aHi)|) :
    ((1 - u) ^ 4 * (m * aLo) ≤ t ∧ t ≤ (1 + u) ^ 4 * (m * aLo)) ∧
      ((1 - u) ^ 2 * (m * aHi) ≤ t' ∧ t' ≤ (1 + u) ^ 2 * (m * aHi)) ∧
      (1 - 4 * u) * (m * aLo) ≤ t ∧ t' ≤ (1 + 3 * u) * (m * aHi) := by
  have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-500 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have half : (1 : ℝ) / 2 ≤ 1 - u := by unfold u; norm_num
  have x0 : 0 ≤ m * aLo := le_trans (zpow_pos two_pos _).le lo
  have y0 : 0 ≤ m * aHi := le_trans (zpow_pos two_pos _).le hi
  have s0 : (1 - u) ^ 0 * (m * aLo) ≤ m * aLo ∧ m * aLo ≤ (1 + u) ^ 0 * (m * aLo) := by simp
  set p := M.rn (m * aLo) with hp
  have s1 := near_step s0 (rn_near M (n1.trans lo))
  rw [← hp] at s1
  have pbig : (2 : ℝ) ^ (-501 : ℤ) ≤ p := by
    have e : (2 : ℝ) ^ (-501 : ℤ) = 1 / 2 * (2 : ℝ) ^ (-500 : ℤ) := by
      rw [show (-501 : ℤ) = -1 + -500 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    rw [e]
    refine le_trans (mul_le_mul half lo (zpow_pos two_pos _).le one_sub_u_nonneg) ?_
    exact rn_ge_of_normal M (n1.trans lo)
  have p0 : 0 ≤ p := le_trans (zpow_pos two_pos _).le pbig
  have qbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ p / Mg := by
    rw [le_div_iff₀ Mg0]
    refine le_trans (mul_le_mul_of_nonneg_left Mg1 (zpow_pos two_pos _).le) (le_trans ?_ pbig)
    rw [← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  set Om := M.rn (p / Mg) with hOm
  have h2 := rn_near M qbig
  rw [← hOm] at h2
  have h2' : (1 - u) * p ≤ Om * Mg ∧ Om * Mg ≤ (1 + u) * p := by
    have c : p / Mg * Mg = p := div_mul_cancel₀ p (ne_of_gt Mg0)
    have a := mul_le_mul_of_nonneg_right h2.1 Mg0.le
    have b := mul_le_mul_of_nonneg_right h2.2 Mg0.le
    rw [mul_assoc, c] at a b
    exact ⟨a, b⟩
  have s2 := near_step s1 h2'
  have prodbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ Om * Mg := by
    refine le_trans ?_ h2'.1
    have e : (2 : ℝ) ^ (-502 : ℤ) = 1 / 2 * (2 : ℝ) ^ (-501 : ℤ) := by
      rw [show (-502 : ℤ) = -1 + -501 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    refine le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -502 by norm_num)) ?_
    rw [e]
    exact mul_le_mul half pbig (zpow_pos two_pos _).le one_sub_u_nonneg
  set w := M.rn (Om * Mg) with hw
  have s3 := near_step s2 (show (1 - u) * (Om * Mg) ≤ w ∧ w ≤ (1 + u) * (Om * Mg) from rn_near M prodbig)
  have w0 : 0 ≤ w := rn_nonneg M (le_trans (zpow_pos two_pos _).le prodbig)
  have s4 := near_step s3 (text_near w0 ht)
  have r0 : (1 - u) ^ 0 * (m * aHi) ≤ m * aHi ∧ m * aHi ≤ (1 + u) ^ 0 * (m * aHi) := by simp
  have r1 := near_step r0 (rn_near M (n1.trans hi))
  have r2 := near_step r1 (text_near (rn_nonneg M y0) ht')
  refine ⟨s4, r2, le_trans (mul_le_mul_of_nonneg_right ?_ x0) s4.1, le_trans r2.2 (mul_le_mul_of_nonneg_right ?_ y0)⟩
  · have h := one_add_mul_le_pow (a := -u) (by have := u_lt_one; linarith) 4
    push_cast at h
    exact le_trans (le_of_eq (by ring)) (le_trans h (le_of_eq (by ring)))
  · have h : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left u_lt_one.le u_nonneg
    change (1 + u) ^ (0 + 1 + 1) ≤ 1 + 3 * u
    have e : (1 + u) ^ (0 + 1 + 1) = 1 + 2 * u + u * u := by ring
    linarith

/-- The first payment: `c' >= (1 + 7u) c_form` pays a change of `w0` by `u` (`coefficient_bounds`, step 4: five factors
`1 - u` on `c' w0`). -/
theorem pay_w0 {c' cf w0 w0' : ℝ} (cf0 : 0 ≤ cf) (w00 : 0 ≤ w0) (hc : (1 + 7 * u) * cf ≤ c')
    (hw : w0' ≤ (1 + u) * w0) : cf * w0' ≤ c' * (1 - 5 * u) * w0 := by
  have k : 1 + u ≤ (1 + 7 * u) * (1 - 5 * u) := by unfold u; norm_num
  have five : 0 ≤ 1 - 5 * u := by unfold u; norm_num
  have a := mul_le_mul_of_nonneg_left hw cf0
  have b := mul_le_mul_of_nonneg_right k (mul_nonneg cf0 w00)
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc five) w00
  have e1 : cf * ((1 + u) * w0) = (1 + u) * (cf * w0) := by ring
  have e2 : (1 + 7 * u) * (1 - 5 * u) * (cf * w0) = (1 + 7 * u) * cf * (1 - 5 * u) * w0 := by ring
  linarith

/-- The second payment: with `c_mu <= 9/10` a change of `c_mu` by `u c_mu` changes `1 - c_mu` by at most `9u` of
itself. -/
theorem pay_cmu {c c' : ℝ} (c0 : 0 ≤ c) (c9 : c ≤ 9 / 10) (h : |c' - c| ≤ u * c) :
    |(1 - c') - (1 - c)| ≤ 9 * u * (1 - c) := by
  have e : (1 - c') - (1 - c) = -(c' - c) := by ring
  rw [e, abs_neg]
  refine h.trans ?_
  have : u * c ≤ u * (9 * (1 - c)) := mul_le_mul_of_nonneg_left (by linarith) u_nonneg
  exact this.trans (le_of_eq (by ring))

/-- The third payment: a change of `cex` by `u` changes `cex` and `1 / cex` by at most `2u` of themselves. -/
theorem pay_cex {c c' : ℝ} (c0 : 0 < c) (h : |c' - c| ≤ u * c) :
    |c' - c| ≤ 2 * u * c ∧ |c'⁻¹ - c⁻¹| ≤ 2 * u * c⁻¹ := by
  have u0 := u_nonneg
  have uh : u ≤ 1 / 2 := by unfold u; norm_num
  have h' := abs_le.1 h
  have low : (1 - u) * c ≤ c' := by linarith [h'.1]
  have c'0 : 0 < c' := lt_of_lt_of_le (mul_pos (by linarith) c0) low
  refine ⟨h.trans (mul_le_mul_of_nonneg_right (by linarith) c0.le), ?_⟩
  have e : c'⁻¹ - c⁻¹ = (c - c') / (c' * c) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos c'0 c0), abs_sub_comm, div_le_iff₀ (mul_pos c'0 c0)]
  have e2 : 2 * u * c⁻¹ * (c' * c) = 2 * u * c' := by
    field_simp
  rw [e2]
  refine h.trans ?_
  have k : u * c ≤ u * (2 * ((1 - u) * c)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right uh c0.le]) u0
  have k2 := mul_le_mul_of_nonneg_left low (show 0 ≤ 2 * u by linarith)
  have e3 : u * (2 * ((1 - u) * c)) = 2 * u * ((1 - u) * c) := by ring
  linarith

end IntervalTexts

#print axioms IntervalTexts.interval_texts
#print axioms IntervalTexts.pay_w0
#print axioms IntervalTexts.pay_cmu
#print axioms IntervalTexts.pay_cex
