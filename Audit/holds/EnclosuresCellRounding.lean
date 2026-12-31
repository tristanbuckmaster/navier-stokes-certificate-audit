import Audit.holds.EnclosuresCellHeld
import Audit.holds.EnclosuresCellSteps

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: the rounding of lines 331-336

Helper file of `enclosures.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree

namespace holds.enclosures.cellproof

variable (M : ArithModel)

/-! ## Line 331 -/

lemma lit13 : (lit M (1 / 10 ^ 13)).IsFin ∧ (1 - u) * (1 / 10 ^ 13) ≤ (lit M (1 / 10 ^ 13)).val ∧
    (lit M (1 / 10 ^ 13)).val ≤ 1 := by
  have pos : (0 : ℝ) < 1 / 10 ^ 13 := by positivity
  obtain ⟨f, v⟩ := lit_val M (x := 1 / 10 ^ 13) (by
    rw [abs_of_pos pos]; exact le_trans (by norm_num) one_le_omegaMax)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 13 :=
    le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num)
  have err := rn_rel_err_pos M normal
  rw [abs_le] at err
  refine ⟨f, by rw [v]; linarith [err.1], ?_⟩
  rw [v]
  exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)

/-- What the held `E` says, if `E2` is finite. -/
lemma E_value {E2 : Float64Val} {S : ℝ} (fin : E2.IsFin) (ev : E2.val = 0 ∨ (2 : ℝ) ^ (-960 : ℤ) ≤ |E2.val|)
    (S0 : 0 ≤ S) (low : (1 - 364 * u) * S ≤ E2.val) :
    (M.mul_rn E2 (lit M (1 / 10 ^ 13))).IsFin ∧ 0 ≤ (M.mul_rn E2 (lit M (1 / 10 ^ 13))).val ∧
    700 * u * ((1 + 11 * u) * S) ≤ 81 / 100 * (M.mul_rn E2 (lit M (1 / 10 ^ 13))).val ∧
    ((M.mul_rn E2 (lit M (1 / 10 ^ 13))).val = 0 → S = 0) ∧
    ((M.mul_rn E2 (lit M (1 / 10 ^ 13))).val = 0 ∨
      (2 : ℝ) ^ (-1010 : ℤ) ≤ (M.mul_rn E2 (lit M (1 / 10 ^ 13))).val) := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have hu9 : u ≤ 1 / (9 * 10 ^ 15) := by unfold u; norm_num
  obtain ⟨lf, llo, lhi⟩ := lit13 M
  set l := lit M (1 / 10 ^ 13) with hl
  have l0 : 0 ≤ l.val := le_trans (mul_nonneg (by linarith) (by positivity)) llo
  have E20 : 0 ≤ E2.val := le_trans (mul_nonneg (by linarith) S0) low
  have ebig : E2.val = 0 ∨ (2 : ℝ) ^ (-960 : ℤ) ≤ E2.val := by rwa [abs_of_nonneg E20] at ev
  have prod : |E2.val * l.val| ≤ |E2.val| := by
    rw [abs_mul, abs_of_nonneg l0]
    exact mul_le_of_le_one_right (abs_nonneg _) lhi
  have rb : |M.rn (E2.val * l.val)| ≤ |E2.val| :=
    abs_rn_le_of_abs_le M (isFloat64Unbounded_abs (isFloat64Unbounded_val fin)) prod
  have big : |E2.val| ≤ omegaMax := abs_val_le_omegaMax fin
  have ef : (M.mul_rn E2 l).IsFin := by
    rw [mul_rn_finite M fin lf]
    exact (roundRNVal_isFin_iff M).2 (rb.trans big)
  have rel : ∀ z : ℝ, (2 : ℝ) ^ (-1022 : ℤ) ≤ z → |M.rn z - z| ≤ u * z := fun z hz => rn_rel_err_pos M hz
  rw [mul_rn_val M ef]
  exact ⟨ef, sum_err.scaled_floor M.rn u hu0 hu9 rel (rn_zero M) E2.val l.val S E20 ebig llo lhi S0 low⟩

/-! ## Lines 332-336 -/

lemma nni_round {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    rw [h0, rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

lemma nni_sqrt {x : Float64Val} (h : NonNegOrInf x) : NonNegOrInf (M.sqrt_rn x) := by
  rw [M.sqrt_rn_eq]
  cases x with
  | finite v hv =>
    have v0 : 0 ≤ v := h.2 trivial
    simp only [v0, if_true]
    exact nni_round M (Real.sqrt_nonneg _)
  | posInf => exact h
  | negInf => exact absurd rfl h.1
  | nan => exact h

lemma floor100 : (lit M (1 / 10 ^ 100)).IsFin ∧ (2 : ℝ) ^ (-400 : ℤ) ≤ (lit M (1 / 10 ^ 100)).val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have pos : (0 : ℝ) < 1 / 10 ^ 100 := by positivity
  obtain ⟨f, v⟩ := lit_val M (x := 1 / 10 ^ 100) (by
    rw [abs_of_pos pos]; exact le_trans (by norm_num) one_le_omegaMax)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 100 :=
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 ^ (-70 : ℤ)) ^ 5 := by
          rw [← zpow_natCast, ← zpow_mul]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      _ ≤ (1 / 10 ^ 20) ^ 5 := pow_le_pow_left₀ (zpow_nonneg zero_le_two _) (by norm_num) 5
      _ = 1 / 10 ^ 100 := by norm_num
  have err := rn_rel_err_pos M normal
  rw [abs_le] at err
  refine ⟨f, ?_⟩
  rw [v]
  have h1 : (2 : ℝ) ^ (-400 : ℤ) ≤ 1 / 2 * (1 / 10 ^ 100) := by
    have a : (2 : ℝ) ^ (-400 : ℤ) = 2 ^ (-40 : ℤ) * (2 ^ (-72 : ℤ)) ^ 5 := by
      rw [← zpow_natCast (2 ^ (-72 : ℤ) : ℝ) 5, ← zpow_mul, ← zpow_add₀ two_ne_zero]; norm_num
    rw [a]
    refine mul_le_mul (by norm_num) ?_ (pow_nonneg (zpow_nonneg zero_le_two _) _) (by norm_num)
    exact (pow_le_pow_left₀ (zpow_nonneg zero_le_two _) (show (2 : ℝ) ^ (-72 : ℤ) ≤ 1 / 10 ^ 20 by norm_num)
      5).trans (le_of_eq (by norm_num))
  have h2 : 1 / 2 * (1 / 10 ^ 100) ≤ (1 - u) * (1 / 10 ^ 100) :=
    mul_le_mul_of_nonneg_right (by linarith) pos.le
  linarith [err.1]

lemma lit9 : (lit M (10 ^ 9)).IsFin ∧ (1 - u) * 10 ^ 9 ≤ (lit M (10 ^ 9)).val := by
  have pos : (0 : ℝ) < 10 ^ 9 := by positivity
  obtain ⟨f, v⟩ := lit_val M (x := 10 ^ 9) (by
    rw [abs_of_pos pos]
    exact (by norm_num : (10 : ℝ) ^ 9 ≤ 2 ^ (30 : ℤ)).trans (two_zpow_le_omegaMax (by norm_num)))
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 10 ^ 9 :=
    le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) (by norm_num)
  have err := rn_rel_err_pos M normal
  rw [abs_le] at err
  exact ⟨f, by rw [v]; linarith [err.1]⟩

/-- A float that is not 0 is at least `2^-1074`. -/
lemma float_min {x : Float64Val} (hx : x.IsFin) (h0 : 0 ≤ x.val) (ne : x.val ≠ 0) : (2 : ℝ) ^ (-1074 : ℤ) ≤ x.val := by
  obtain ⟨m, e, _, he, eq⟩ := isFloat64Unbounded_val hx
  have p0 : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have m0 : (0 : ℤ) < m := by
    rcases lt_trichotomy m 0 with w | w | w
    · have : (m : ℝ) < 0 := by exact_mod_cast w
      have := mul_neg_of_neg_of_pos this p0
      linarith
    · exact absurd (by rw [eq, w, Int.cast_zero, zero_mul]) ne
    · exact w
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
  rw [eq]
  exact (zpow_le_zpow_right₀ one_le_two he).trans (le_mul_of_one_le_left p0.le m1)

/-- One hold of lines 332-336: the held square is at least `(1-u)(1-20u)^2 (|V| + 10^9 E)^2`. -/
lemma square_low {r1 E sum r2 : Float64Val} {zV : ℂ}
    (r1nn : NonNegOrInf r1) (r1f : r1.IsFin) (r1low : (1 - 6 * u) * ‖zV‖ ≤ r1.val) (Ef : E.IsFin)
    (E0 : 0 ≤ E.val) (Ebig : E.val = 0 ∨ (2 : ℝ) ^ (-1010 : ℤ) ≤ E.val)
    (hs : sum = M.add_rn r1 (M.mul_rn (lit M (10 ^ 9)) E)) (sf : sum.IsFin) (snn : NonNegOrInf sum)
    (r2nn : NonNegOrInf r2) (r2low : sum.val ≠ 0 → (lit M (1 / 10 ^ 100)).val ≤ r2.val ∧
      (1 - (5 * u + 4 * u ^ 2)) * sum.val ≤ r2.val)
    (r2zero : sum.val = 0 → r2.val = 0) (qf : (M.mul_rn r2 r2).IsFin) :
    (1 - u) * ((1 - 20 * u) * (‖zV‖ + 10 ^ 9 * E.val)) ^ 2 ≤ (M.mul_rn r2 r2).val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  set W := ‖zV‖ + 10 ^ 9 * E.val with hW
  have W0 : 0 ≤ W := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity) E0)
  obtain ⟨l9f, l9low⟩ := lit9 M
  set w := M.mul_rn (lit M (10 ^ 9)) E with hw
  rw [hs] at sf
  have wf : w.IsFin := (add_rn_isFin_args M sf).2
  have l90 : (1 : ℝ) ≤ (lit M (10 ^ 9)).val :=
    le_trans (by unfold u; norm_num) l9low
  have wlow : (1 - u) ^ 2 * (10 ^ 9 * E.val) ≤ w.val := by
    rw [hw, mul_rn_val M wf]
    rcases Ebig with z | b
    · rw [z, mul_zero, mul_zero, mul_zero, rn_zero]
    · have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (lit M (10 ^ 9)).val * E.val :=
        (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (b.trans (le_mul_of_one_le_left E0 l90))
      have err := rn_rel_err_pos M normal
      rw [abs_le] at err
      have h1 := mul_le_mul_of_nonneg_right l9low E0
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
      have e : (1 - u) ^ 2 * (10 ^ 9 * E.val) = (1 - u) * ((1 - u) * 10 ^ 9 * E.val) := by ring
      linarith [err.1]
  have r10 := val_nonneg r1nn
  have w0 : 0 ≤ w.val := le_trans (mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) E0)) wlow
  have slow : (1 - u) * (r1.val + w.val) ≤ sum.val := by
    have err := add_rn_rel_err M sf
    rw [← hs, abs_of_nonneg (add_nonneg r10 w0), abs_le] at err
    linarith [err.1]
  have r20 := val_nonneg r2nn
  have r2W : (1 - 20 * u) * W ≤ r2.val := by
    have base : (1 - 6 * u) * W ≤ r1.val + w.val := by
      have h1 : (1 - 6 * u) * (10 ^ 9 * E.val) ≤ (1 - u) ^ 2 * (10 ^ 9 * E.val) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) E0)
        have : 0 ≤ u ^ 2 := sq_nonneg _
        have e : (1 - u) ^ 2 = 1 - 2 * u + u ^ 2 := by ring
        linarith
      have e : (1 - 6 * u) * W = (1 - 6 * u) * ‖zV‖ + (1 - 6 * u) * (10 ^ 9 * E.val) := by rw [hW]; ring
      linarith
    have s6 : (1 - 6 * u) * sum.val ≤ r2.val := by
      by_cases z : sum.val = 0
      · rw [z, mul_zero]; exact r20
      · have s0 := val_nonneg snn
        refine le_trans (mul_le_mul_of_nonneg_right ?_ s0) (r2low z).2
        unfold u; norm_num
    have num : 1 - 20 * u ≤ (1 - 6 * u) * ((1 - u) * (1 - 6 * u)) := by unfold u; norm_num
    refine (mul_le_mul_of_nonneg_right num W0).trans (le_trans ?_ s6)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ slow) (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left base (by linarith)
  have c0 : 0 ≤ (1 - 20 * u) * W := mul_nonneg (by linarith) W0
  have sq : ((1 - 20 * u) * W) ^ 2 ≤ r2.val * r2.val := by rw [sq]; exact mul_self_le_mul_self c0 r2W
  have qv : (M.mul_rn r2 r2).val = M.rn (r2.val * r2.val) := mul_rn_val M qf
  have low : (1 - u) * (r2.val * r2.val) ≤ (M.mul_rn r2 r2).val := by
    rw [qv]
    by_cases z : r2.val = 0
    · rw [z, mul_zero, mul_zero, rn_zero]
    · have nz : sum.val ≠ 0 := fun c => z (r2zero c)
      have fl := (floor100 M).2.trans (r2low nz).1
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ r2.val * r2.val := by
        have := mul_le_mul fl fl (zpow_nonneg zero_le_two _) r20
        rw [← zpow_add₀ two_ne_zero] at this
        exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans this
      have err := rn_rel_err_pos M normal
      rw [abs_le] at err
      linarith [err.1]
  exact (mul_le_mul_of_nonneg_left sq (by linarith)).trans low

/-- Line 336: the rounded root with the factor `1 + 10^-12` is not below the exact root. -/
lemma root_low {total : Float64Val} {S : ℝ} (tf : total.IsFin) (t0 : 0 ≤ total.val) (S0 : 0 ≤ S)
    (low : (1 - 1042 * u) * S ≤ total.val)
    (bf : (M.mul_rn (M.sqrt_rn total) (M.add_rn float64One (lit M (1 / 10 ^ 12)))).IsFin)
    (bnn : NonNegOrInf (M.mul_rn (M.sqrt_rn total) (M.add_rn float64One (lit M (1 / 10 ^ 12))))) :
    Real.sqrt S ≤ (M.mul_rn (M.sqrt_rn total) (M.add_rn float64One (lit M (1 / 10 ^ 12)))).val := by
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  set s := M.sqrt_rn total with hs
  set K := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hK
  obtain ⟨sf, Kf⟩ := mul_rn_isFin_args M bf
  have sv : s.val = M.rn (Real.sqrt total.val) := sqrt_rn_val M sf
  -- the root
  have root : (1 - u) * Real.sqrt total.val ≤ s.val := by
    by_cases z : total.val = 0
    · rw [sv, z, Real.sqrt_zero, mul_zero, rn_zero]
    · have big := float_min tf t0 z
      have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt total.val := by
        refine (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -537)).trans ?_
        refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) big)
        rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
      have err := rn_rel_err_pos M normal
      rw [abs_le] at err
      rw [sv]; linarith [err.1]
  -- the factor
  have l12 : (lit M (1 / 10 ^ 12)).IsFin ∧ (1 - u) * (1 / 10 ^ 12) ≤ (lit M (1 / 10 ^ 12)).val := by
    have pos : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    obtain ⟨f, v⟩ := lit_val M (x := 1 / 10 ^ 12) (by
      rw [abs_of_pos pos]; exact le_trans (by norm_num) one_le_omegaMax)
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 12 :=
      le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -60)) (by norm_num)
    have err := rn_rel_err_pos M normal
    rw [abs_le] at err
    exact ⟨f, by rw [v]; linarith [err.1]⟩
  have Klow : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 12)) ≤ K.val := by
    have err := add_rn_rel_err M Kf
    have l0 : 0 ≤ (lit M (1 / 10 ^ 12)).val := le_trans (mul_nonneg (by linarith) (by positivity)) l12.2
    rw [← hK, val_float64One, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + (lit M (1 / 10 ^ 12)).val), abs_le] at err
    have h1 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) l12.2) (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith [err.1]
  have Khalf : (1 : ℝ) / 2 ≤ K.val := le_trans (by unfold u; norm_num) Klow
  have s0 : 0 ≤ s.val := le_trans (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) root
  have K0 : 0 ≤ K.val := by linarith
  have rS : Real.sqrt S * (1 - 1042 * u) ≤ Real.sqrt total.val := by
    have c0 : (0 : ℝ) ≤ 1 - 1042 * u := by linarith
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq (by rw [mul_pow, Real.sq_sqrt S0])) (le_trans ?_ low))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ S0
    have : (1 - 1042 * u) * (1 - 1042 * u) ≤ (1 - 1042 * u) * 1 := mul_le_mul_of_nonneg_left (by linarith) c0
    rw [sq]; linarith
  by_cases z : s.val = 0
  · have t : total.val = 0 := by
      by_contra c
      have : 0 < Real.sqrt total.val := Real.sqrt_pos.2 (lt_of_le_of_ne t0 (Ne.symm c))
      have := mul_pos (show (0 : ℝ) < 1 - u by linarith) this
      linarith
    have S00 : S = 0 := by
      rw [t] at low
      have h2 : 1042 * u * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right (by linarith) S0
      linarith
    rw [S00, Real.sqrt_zero]
    exact val_nonneg bnn
  · have sbig : (2 : ℝ) ^ (-1074 : ℤ) ≤ s.val := float_min sf s0 z
    have sbig' : (2 : ℝ) ^ (-538 : ℤ) ≤ s.val := by
      have tz : total.val ≠ 0 := by
        intro c; apply z; rw [sv, c, Real.sqrt_zero, rn_zero]
      have big := float_min tf t0 tz
      have h1 : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt total.val := by
        refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) big)
        rw [sq, ← zpow_add₀ two_ne_zero]; norm_num
      have e : (2 : ℝ) ^ (-538 : ℤ) = 1 / 2 * 2 ^ (-537 : ℤ) := by
        rw [show (-538 : ℤ) = -1 + -537 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      rw [e]
      exact (mul_le_mul (by linarith) h1 (zpow_nonneg zero_le_two _) (by linarith)).trans root
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ s.val * K.val := by
      have h1 : (2 : ℝ) ^ (-1 : ℤ) ≤ K.val := by
        rw [zpow_neg_one]; linarith
      have := mul_le_mul sbig' h1 (zpow_nonneg zero_le_two _) s0
      rw [← zpow_add₀ two_ne_zero] at this
      exact (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans this
    have err := rn_rel_err_pos M normal
    rw [abs_le] at err
    rw [mul_rn_val M bf]
    have h1 : (1 - u) * (s.val * K.val) ≤ M.rn (s.val * K.val) := by linarith [err.1]
    have h2 : (1 - u) * Real.sqrt total.val * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 12))) ≤ s.val * K.val :=
      mul_le_mul root Klow (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by unfold u; norm_num : (1 : ℝ) / 2 ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 12)))) s0
    have num : 1 ≤ (1 - u) * ((1 - u) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 12)))) * (1 - 1042 * u) := by
      unfold u; norm_num
    set c := (1 - u) * ((1 - u) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 12)))) with hc
    have c0 : 0 ≤ c := by rw [hc]; unfold u; norm_num
    have h3 : c * Real.sqrt total.val ≤ M.rn (s.val * K.val) := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - u)).trans h1)
      rw [hc]; ring
    have h4 := mul_le_mul_of_nonneg_right num (Real.sqrt_nonneg S)
    have h5 := mul_le_mul_of_nonneg_left rS c0
    have e : c * (1 - 1042 * u) * Real.sqrt S = c * (Real.sqrt S * (1 - 1042 * u)) := by ring
    linarith

end holds.enclosures.cellproof
