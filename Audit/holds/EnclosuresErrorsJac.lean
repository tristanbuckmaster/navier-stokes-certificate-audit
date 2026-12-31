import Audit.holds.EnclosuresErrorsHelp

/-!
# `holds/enclosures.py`: `HoldErrors._quadrature`, the weights (lines 666-670)

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.covers (pyMax)

namespace holds.enclosures

namespace err

variable (M : ArithModel)

/-- A watched product of two numbers whose exact product is not negative. -/
lemma quiet_mul (a b : Float64Val) (h : (M.mul_rn a b).IsFin)
    (q : Monitor.small (a.val * b.val) (M.mul_rn a b) = false) (h0 : 0 ≤ a.val * b.val) :
    (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val ∧
      (a.val * b.val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.mul_rn a b).val) := by
  have hv := mul_rn_val M h
  rw [Monitor.small_eq_false] at q
  have big : a.val * b.val ≠ 0 → (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.mul_rn a b).val := by
    intro hp
    refine le_of_not_gt fun hc => hp (q h ?_)
    rw [abs_of_nonneg (by rw [hv]; exact rn_nonneg M h0)]
    exact hc
  refine ⟨?_, big⟩
  rcases eq_or_ne (a.val * b.val) 0 with hp | hp
  · rw [hv, hp, mul_zero, rn_zero]
  rw [hv]
  refine rn_ge_of_normal M (normal_of_big M ?_)
  rw [← hv]
  exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) (big hp)

lemma fin_of_abs {x : ℝ} (h : |x| ≤ 10 ^ 200) : |M.rn x| ≤ omegaMax :=
  abs_rn_le_omegaMax M (h.trans (le_of_eq_of_le (abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10 ^ 200)).symm
    (big_lt_omega (x := 10 ^ 200) (by positivity) le_rfl)))

end err

namespace HoldErrors._quadrature

open err
open HoldErrors.cell_errors (Piece Good)

/-! ## The weights, lines 666-670 -/

/-- A rounded number of moderate size is finite. -/
private lemma rn_small (M : ArithModel) (y : ℝ) (hy : |y| ≤ 100000) : |M.rn y| ≤ omegaMax :=
  fin_of_abs M (hy.trans (le_trans (show (100000 : ℝ) ≤ 10 ^ 5 by norm_num)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))))

/-- Half of the width of the piece, as the program computes it. -/
private lemma outer_half (M : ArithModel) (a b : Float64Val) (a0 : 0 ≤ a.val) (ab : a.val ≤ b.val)
    (sb : |b.val| ≤ 5800) (bpos : 0 < b.val) (etab : etaMin ≤ u * b.val / 8) (d1f : (M.sub_rn b a).IsFin)
    (Dvs : (1 - u) * (b.val - a.val) ≤ (M.sub_rn b a).val ∧ (M.sub_rn b a).val ≤ (1 + u) * (b.val - a.val) ∧
      0 ≤ (M.sub_rn b a).val) :
    (M.div_rn (M.sub_rn b a) float64Two).IsFin ∧ 0 ≤ (M.div_rn (M.sub_rn b a) float64Two).val ∧
      (M.div_rn (M.sub_rn b a) float64Two).val ≤ 51 / 100 * b.val ∧
      |(M.div_rn (M.sub_rn b a) float64Two).val - (b.val - a.val) / 2| ≤ 101 / 100 * (u * b.val) + etaMin / 2 := by
  have u0 := u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  have b58 : b.val ≤ 5800 := (abs_le.1 sb).2
  set d1 := M.sub_rn b a with hd1
  set m := M.div_rn d1 float64Two with hm
  have mf : m.IsFin := by
    rw [hm, div_rn_finite M d1f isFin_float64Two two0, roundRNVal_isFin_iff, val_float64Two]
    refine rn_small M _ ?_
    rw [abs_of_nonneg (div_nonneg Dvs.2.2 (by norm_num))]
    have h1 : (1 + u) * (b.val - a.val) ≤ 2 * 5800 :=
      mul_le_mul (by unfold u; norm_num) (by linarith) (by linarith) (by norm_num)
    linarith [Dvs.2.1]
  have mv : m.val = M.rn (d1.val / 2) := by rw [hm, div_rn_val M d1f isFin_float64Two mf, val_float64Two]
  have merr : |m.val - d1.val / 2| ≤ u * (d1.val / 2) + etaMin / 2 := by
    rw [mv]; exact abs_rn_sub_le_of_nonneg M (div_nonneg Dvs.2.2 (by norm_num))
  have d1err : |d1.val - (b.val - a.val)| ≤ u * (b.val - a.val) := by
    rw [abs_le]; constructor
    · linarith [Dvs.1]
    · linarith [Dvs.2.1]
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  have mhalf : |m.val - (b.val - a.val) / 2| ≤ 101 / 100 * (u * b.val) + etaMin / 2 := by
    have h1 := abs_sub_le m.val (d1.val / 2) ((b.val - a.val) / 2)
    have h2 : |d1.val / 2 - (b.val - a.val) / 2| ≤ u * (b.val - a.val) / 2 := by
      rw [← sub_div, abs_div, abs_two]; exact div_le_div_of_nonneg_right d1err (by norm_num)
    have h3 : u * (b.val - a.val) ≤ u * b.val := mul_le_mul_of_nonneg_left (by linarith) u0
    have h4 : u * (d1.val / 2) ≤ 51 / 100 * (u * b.val) := by
      have : d1.val / 2 ≤ 51 / 100 * b.val := by
        have h5 := mul_le_mul_of_nonneg_left (show b.val - a.val ≤ b.val by linarith)
          (show 0 ≤ 1 + u by linarith)
        have h6 := mul_le_mul_of_nonneg_right u1 bpos.le
        linarith [Dvs.2.1]
      have := mul_le_mul_of_nonneg_left this u0
      linarith
    linarith
  have m0 : 0 ≤ m.val := by rw [mv]; exact rn_nonneg M (div_nonneg Dvs.2.2 (by norm_num))
  have mle : m.val ≤ 51 / 100 * b.val := by
    have h1 := (abs_le.1 mhalf).2
    have h2 := mul_le_mul_of_nonneg_right u1 bpos.le
    linarith
  exact ⟨mf, m0, mle, mhalf⟩

/-- The middle of the piece, as the program computes it. -/
private lemma outer_mid (M : ArithModel) (a b : Float64Val) (av : a.IsFin) (bv : b.IsFin) (a0 : 0 ≤ a.val)
    (ab : a.val ≤ b.val) (sb : |b.val| ≤ 5800) (bpos : 0 < b.val) :
    (M.div_rn (M.add_rn b a) float64Two).IsFin ∧
      |(M.div_rn (M.add_rn b a) float64Two).val - (a.val + b.val) / 2| ≤ 202 / 100 * (u * b.val) + etaMin / 2 := by
  have u0 := u_nonneg
  have two0 : float64Two.val ≠ 0 := by rw [val_float64Two]; norm_num
  have b58 : b.val ≤ 5800 := (abs_le.1 sb).2
  have u1 : u ≤ 1 / 1000 := by unfold u; norm_num
  set s2 := M.add_rn b a with hs2
  set mm := M.div_rn s2 float64Two with hmm
  have s2f : s2.IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨bv, av, rn_small M _ ?_⟩
    rw [abs_of_nonneg (by linarith)]; linarith
  have s2v : s2.val = M.rn (b.val + a.val) := add_rn_val M s2f
  have s2err : |s2.val - (b.val + a.val)| ≤ u * (b.val + a.val) := by
    have h := add_rn_rel_err M s2f
    rwa [abs_of_nonneg (show 0 ≤ b.val + a.val by linarith)] at h
  have mmf : mm.IsFin := by
    rw [hmm, div_rn_finite M s2f isFin_float64Two two0, roundRNVal_isFin_iff, val_float64Two]
    refine rn_small M _ ?_
    have h1 := (abs_le.1 s2err).2
    have h2 := (abs_le.1 s2err).1
    have h3 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ b.val + a.val by linarith)
    rw [abs_le]; constructor <;> linarith
  have mmv : mm.val = M.rn (s2.val / 2) := by rw [hmm, div_rn_val M s2f isFin_float64Two mmf, val_float64Two]
  have s20 : 0 ≤ s2.val := by rw [s2v]; exact rn_nonneg M (by linarith)
  refine ⟨mmf, ?_⟩
  have h1 : |mm.val - s2.val / 2| ≤ u * (s2.val / 2) + etaMin / 2 := by
    rw [mmv]; exact abs_rn_sub_le_of_nonneg M (div_nonneg s20 (by norm_num))
  have h2 : |s2.val / 2 - (a.val + b.val) / 2| ≤ u * (b.val + a.val) / 2 := by
    rw [← sub_div, abs_div, abs_two, add_comm a.val]
    exact div_le_div_of_nonneg_right s2err (by norm_num)
  have h3 : u * (b.val + a.val) ≤ 2 * (u * b.val) := by
    have h := mul_le_mul_of_nonneg_left (show b.val + a.val ≤ 2 * b.val by linarith) u0
    linarith
  have h4 : u * (s2.val / 2) ≤ 101 / 100 * (u * b.val) := by
    have : s2.val / 2 ≤ 101 / 100 * b.val := by
      have h5 := (abs_le.1 s2err).2
      have h6 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ b.val + a.val by linarith)
      linarith
    have h := mul_le_mul_of_nonneg_left this u0
    linarith
  have ub0 : 0 ≤ u * b.val := mul_nonneg u0 bpos.le
  have h5 := abs_sub_le mm.val (s2.val / 2) ((a.val + b.val) / 2)
  linarith

/-- The outer variable of line 667, before `maximum(., 0)`. -/
private noncomputable def vhat (M : ArithModel) (a b s : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn s (M.div_rn (M.sub_rn b a) float64Two)) (M.div_rn (M.add_rn b a) float64Two)

private lemma outer_spec (M : ArithModel) (a b s : Float64Val) (x : ℝ) (av : a.IsFin) (bv : b.IsFin) (sf : s.IsFin)
    (a0 : 0 ≤ a.val) (ab : a.val ≤ b.val) (sb : |b.val| ≤ 5800) (sle : |s.val| ≤ 1)
    (hs : |s.val - x| ≤ 21 / 10 ^ 16) (hx : |x| ≤ 99313 / 100000) (d1f : (M.sub_rn b a).IsFin)
    (Dvs : (1 - u) * (b.val - a.val) ≤ (M.sub_rn b a).val ∧ (M.sub_rn b a).val ≤ (1 + u) * (b.val - a.val) ∧
      0 ≤ (M.sub_rn b a).val)
    (bbig : (2 : ℝ) ^ (-1016 : ℤ) ≤ b.val)
    (vb : 343 / 100000 * b.val ≤ (a.val + b.val) / 2 + (b.val - a.val) / 2 * x) :
    (vhat M a b s).IsFin ∧
      (1 - 6 / 10 ^ 13) * ((a.val + b.val) / 2 + (b.val - a.val) / 2 * x) ≤ (vhat M a b s).val ∧
      (vhat M a b s).val ≤ 6000 ∧ 0 < (vhat M a b s).val := by
  have u0 := u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have bpos : 0 < b.val := lt_of_lt_of_le (zpow_pos (by norm_num) _) bbig
  have b58 : b.val ≤ 5800 := (abs_le.1 sb).2
  have xl := abs_le.1 hx
  have ub0 : 0 ≤ u * b.val := mul_nonneg u0 bpos.le
  have etab : etaMin ≤ u * b.val / 8 := by
    have h1 : etaMin * 8 = (2 : ℝ) ^ (-1071 : ℤ) := by
      unfold etaMin
      rw [show (-1071 : ℤ) = -1074 + 3 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : (2 : ℝ) ^ (-1071 : ℤ) ≤ u * b.val := by
      refine le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show (-1071 : ℤ) ≤ -53 + -1016 by norm_num)) ?_
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact mul_le_mul_of_nonneg_left bbig (zpow_pos (by norm_num) _).le
    linarith
  obtain ⟨mf, m0, mle, mhalf⟩ := outer_half M a b a0 ab sb bpos etab d1f Dvs
  obtain ⟨mmf, mmerr⟩ := outer_mid M a b av bv a0 ab sb bpos
  unfold vhat
  set m := M.div_rn (M.sub_rn b a) float64Two with hm
  set mm := M.div_rn (M.add_rn b a) float64Two with hmm
  set p1 := M.mul_rn s m with hp1
  set vh := M.add_rn p1 mm with hvh
  have smle : |s.val * m.val| ≤ 51 / 100 * b.val := by
    rw [abs_mul, abs_of_nonneg m0]
    exact (mul_le_of_le_one_left m0 sle).trans mle
  have p1f : p1.IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨sf, mf, rn_small M _ (smle.trans (by linarith))⟩
  have p1err : |p1.val - x * ((b.val - a.val) / 2)| ≤ 12 * (u * b.val) + 2 * etaMin := by
    have h1 : |p1.val - s.val * m.val| ≤ u * |s.val * m.val| + etaMin / 2 := by
      rw [hp1, mul_rn_val M p1f]; exact abs_rn_sub_le M _
    have h2 : |s.val * m.val - x * ((b.val - a.val) / 2)|
        ≤ (101 / 100 * (u * b.val) + etaMin / 2) + 21 / 10 ^ 16 * (b.val / 2) := by
      have e : s.val * m.val - x * ((b.val - a.val) / 2)
          = s.val * (m.val - (b.val - a.val) / 2) + (s.val - x) * ((b.val - a.val) / 2) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) sle).trans mhalf
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ (b.val - a.val) / 2 by linarith)]
        exact mul_le_mul hs (by linarith) (by linarith) (by norm_num)
    have h3 : u * |s.val * m.val| ≤ 51 / 100 * (u * b.val) := by
      have h := mul_le_mul_of_nonneg_left smle u0
      linarith
    have h4 : 21 / 10 ^ 16 * (b.val / 2) ≤ 10 * (u * b.val) := by
      have c : (21 : ℝ) / 10 ^ 16 / 2 ≤ 10 * u := by unfold u; norm_num
      have h := mul_le_mul_of_nonneg_right c bpos.le
      linarith
    have h5 := abs_sub_le p1.val (s.val * m.val) (x * ((b.val - a.val) / 2))
    linarith
  have p1abs : |p1.val| ≤ 52 / 100 * b.val := by
    have h1 := abs_sub_abs_le_abs_sub p1.val (x * ((b.val - a.val) / 2))
    have h2 : |x * ((b.val - a.val) / 2)| ≤ b.val / 2 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (b.val - a.val) / 2 by linarith)]
      have h3 : |x| ≤ 1 := hx.trans (by norm_num)
      exact (mul_le_of_le_one_left (by linarith) h3).trans (by linarith)
    have h4 : u * b.val ≤ 1 / 10000 * b.val :=
      mul_le_mul_of_nonneg_right (by unfold u; norm_num) bpos.le
    linarith
  have mmle : |mm.val| ≤ 101 / 100 * b.val := by
    have h1 := (abs_le.1 mmerr).2
    have h2 := (abs_le.1 mmerr).1
    have h4 : u * b.val ≤ 1 / 10000 * b.val :=
      mul_le_mul_of_nonneg_right (by unfold u; norm_num) bpos.le
    rw [abs_le]; constructor <;> linarith
  have sumle : |p1.val + mm.val| ≤ 2 * b.val := (abs_add_le _ _).trans (by linarith)
  have vhf : vh.IsFin := (add_rn_isFin_iff M).2 ⟨p1f, mmf, rn_small M _ (sumle.trans (by linarith))⟩
  set v := (a.val + b.val) / 2 + (b.val - a.val) / 2 * x with hv'
  have vherr : |vh.val - v| ≤ 17 * (u * b.val) := by
    have h1 := add_rn_rel_err M vhf
    rw [← hvh] at h1
    have h2 : u * |p1.val + mm.val| ≤ 2 * (u * b.val) := by
      have h := mul_le_mul_of_nonneg_left sumle u0
      linarith
    have h3 : |p1.val + mm.val - v| ≤ (12 * (u * b.val) + 2 * etaMin) + (202 / 100 * (u * b.val) + etaMin / 2) := by
      have e : p1.val + mm.val - v
          = (p1.val - x * ((b.val - a.val) / 2)) + (mm.val - (a.val + b.val) / 2) := by rw [hv']; ring
      rw [e]; exact (abs_add_le _ _).trans (add_le_add p1err mmerr)
    have h4 := abs_sub_le vh.val (p1.val + mm.val) v
    linarith
  have vpos : 0 < v := lt_of_lt_of_le (mul_pos (by norm_num) bpos) vb
  have vhge : (1 - 6 / 10 ^ 13) * v ≤ vh.val := by
    have h1 := (abs_le.1 vherr).1
    have h2 : 17 * (u * b.val) ≤ 6 / 10 ^ 13 * v := by
      have h3 : 17 * u ≤ 6 / 10 ^ 13 * (343 / 100000) := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_right h3 bpos.le
      have h5 := mul_le_mul_of_nonneg_left vb (show (0 : ℝ) ≤ 6 / 10 ^ 13 by norm_num)
      linarith
    linarith
  have vhpos : 0 < vh.val := lt_of_lt_of_le (mul_pos (by norm_num) vpos) vhge
  refine ⟨vhf, vhge, ?_, vhpos⟩
  have h1 := (abs_le.1 vherr).2
  have h4 : u * b.val ≤ 1 / 10000 * b.val := mul_le_mul_of_nonneg_right (by unfold u; norm_num) bpos.le
  have v1 : v ≤ b.val := by
    have h6 := mul_le_mul_of_nonneg_left (show x ≤ 1 from xl.2.trans (by norm_num))
      (show 0 ≤ (b.val - a.val) / 2 by linarith)
    rw [hv']; linarith
  linarith

/-- The linear factor `A + B s` is positive. -/
private lemma line_pos (M : ArithModel) (A B s : Float64Val) (Af : A.IsFin) (Bf : B.IsFin) (B0A : |B.val| < A.val)
    (sle : |s.val| ≤ 1) (ff : (M.add_rn A (M.mul_rn B s)).IsFin) (Bsf : (M.mul_rn B s).IsFin) :
    0 < A.val + M.rn (B.val * s.val) ∧
      (M.add_rn A (M.mul_rn B s)).val = M.rn (A.val + M.rn (B.val * s.val)) ∧
      0 < (M.add_rn A (M.mul_rn B s)).val := by
  have Bsv := mul_rn_val M Bsf
  have Bsle : |M.rn (B.val * s.val)| ≤ |B.val| := by
    refine abs_rn_le_of_abs_le M (isFloat64Unbounded_abs (isFloat64Unbounded_val Bf)) ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) sle
  have fv := add_rn_val M ff
  rw [Bsv] at fv
  have tpos : 0 < A.val + M.rn (B.val * s.val) := by
    have := (abs_le.1 Bsle).1
    linarith
  refine ⟨tpos, fv, ?_⟩
  rw [fv]
  obtain ⟨n1, e1⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val Af)
  obtain ⟨n2, e2⟩ := exists_int_mul_etaMin (M.rn_mem (B.val * s.val))
  have hn : 0 < n1 + n2 := by
    have : (0 : ℝ) < ((n1 + n2 : ℤ) : ℝ) * etaMin := by push_cast; rw [add_mul, ← e1, ← e2]; exact tpos
    exact_mod_cast pos_of_mul_pos_left this etaMin_pos.le
  have h1 : etaMin ≤ A.val + M.rn (B.val * s.val) := by
    have h2 : (1 : ℝ) ≤ ((n1 + n2 : ℤ) : ℝ) := by exact_mod_cast hn
    have h3 := mul_le_mul_of_nonneg_right h2 etaMin_pos.le
    rw [Int.cast_add, add_mul, ← e1, ← e2, one_mul] at h3
    exact h3
  exact lt_of_lt_of_le etaMin_pos (le_rn_of_le M (isFloat64Unbounded_zpow (e := -1074) le_rfl) h1)

/-- The linear factor, as held, is at least the exact one up to `34e-14`, once it is not tiny. -/
private lemma line_ge (M : ArithModel) (A B s : Float64Val) (x f : ℝ) (Af : A.IsFin) (Bf : B.IsFin)
    (B0A : |B.val| < A.val) (sle : |s.val| ≤ 1) (hs : |s.val - x| ≤ 21 / 10 ^ 16) (hx : |x| ≤ 99313 / 100000)
    (tpos : 0 < A.val + M.rn (B.val * s.val)) (fv : f = M.rn (A.val + M.rn (B.val * s.val)))
    (fbig : (2 : ℝ) ^ (-1015 : ℤ) ≤ f) :
    0 < A.val + B.val * x ∧ (1 - 34 / 10 ^ 14) * (A.val + B.val * x) ≤ f := by
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have Apos : 0 < A.val := lt_of_le_of_lt (abs_nonneg _) B0A
  have Bsle : |M.rn (B.val * s.val)| ≤ |B.val| := by
    refine abs_rn_le_of_abs_le M (isFloat64Unbounded_abs (isFloat64Unbounded_val Bf)) ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) sle
  have p2pos : ∀ i : ℤ, (0 : ℝ) < (2 : ℝ) ^ i := fun i => zpow_pos (by norm_num) i
  have split_pow : ∀ i j : ℤ, (2 : ℝ) ^ (i + j) = (2 : ℝ) ^ i * (2 : ℝ) ^ j := fun i j =>
    zpow_add₀ (by norm_num) i j
  set L := A.val + B.val * x with hL
  have Lge : 687 / 100000 * A.val ≤ L := by
    have h1 : |B.val * x| ≤ A.val * (99313 / 100000) := by
      rw [abs_mul]; exact mul_le_mul B0A.le hx (abs_nonneg _) Apos.le
    have h2 := (abs_le.1 h1).1
    rw [hL]; linarith
  have Lpos : 0 < L := lt_of_lt_of_le (mul_pos (by norm_num) Apos) Lge
  refine ⟨Lpos, ?_⟩
  have h1 := rn_add_err M (isFloat64Unbounded_val Af) (M.rn_mem (B.val * s.val))
  rw [← fv, abs_of_pos tpos] at h1
  have h2 : (1 - u) * (A.val + M.rn (B.val * s.val)) ≤ f := by linarith [(abs_le.1 h1).1]
  have h3 : |M.rn (B.val * s.val) - B.val * s.val| ≤ u * |B.val * s.val| + etaMin / 2 := abs_rn_sub_le M _
  have h4 : u * |B.val * s.val| ≤ u * A.val := by
    refine mul_le_mul_of_nonneg_left ?_ u0
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) sle).trans B0A.le
  have h5 : |B.val * s.val - B.val * x| ≤ A.val * (21 / 10 ^ 16) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul B0A.le hs (abs_nonneg _) Apos.le
  have Abig : (2 : ℝ) ^ (-1017 : ℤ) ≤ A.val := by
    have t3 : A.val + M.rn (B.val * s.val) ≤ 2 * A.val := by
      have := (abs_le.1 Bsle).2
      linarith
    have f3' : f ≤ 4 * A.val := by
      have h6 := (abs_le.1 h1).2
      have h7 := mul_le_mul_of_nonneg_right (show u ≤ 1 from by unfold u; norm_num) tpos.le
      linarith
    have e : (2 : ℝ) ^ (-1015 : ℤ) = 4 * (2 : ℝ) ^ (-1017 : ℤ) := by
      rw [show (-1015 : ℤ) = 2 + (-1017) by norm_num, split_pow]; norm_num
    linarith
  have etaL : etaMin / 2 ≤ L * (1 / 10 ^ 15) := by
    have h6 : etaMin / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
      unfold etaMin
      rw [show (-1075 : ℤ) = -1074 + (-1) by norm_num, split_pow, zpow_neg_one]; ring
    have h7 : (2 : ℝ) ^ (-1075 : ℤ) ≤ 687 / 100000 * (2 : ℝ) ^ (-1017 : ℤ) * (1 / 10 ^ 15) := by
      have e : (2 : ℝ) ^ (-1075 : ℤ) = (2 : ℝ) ^ (-1017 : ℤ) * (2 : ℝ) ^ (-58 : ℤ) := by
        rw [← split_pow]; norm_num
      have c : (2 : ℝ) ^ (-58 : ℤ) ≤ 687 / 100000 * (1 / 10 ^ 15) := by norm_num
      rw [e]
      exact le_of_le_of_eq (mul_le_mul_of_nonneg_left c (p2pos _).le) (by ring)
    rw [h6]
    refine h7.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    exact (mul_le_mul_of_nonneg_left Abig (by norm_num)).trans Lge
  have tge : L - A.val * (21 / 10 ^ 16) - u * A.val - etaMin / 2 ≤ A.val + M.rn (B.val * s.val) := by
    have h8 := (abs_le.1 h3).1
    have h9 := (abs_le.1 h5).1
    rw [hL]; linarith
  have k1 : A.val * (21 / 10 ^ 16) + u * A.val + etaMin / 2 ≤ 33 / 10 ^ 14 * L := by
    have h10 : 21 / 10 ^ 16 + u ≤ 32 / 10 ^ 14 * (687 / 100000) + 2 / 10 ^ 17 := by unfold u; norm_num
    have h11 := mul_le_mul_of_nonneg_left h10 Apos.le
    have h12 := mul_le_mul_of_nonneg_left Lge (show (0 : ℝ) ≤ 32 / 10 ^ 14 + 3 / 10 ^ 15 by norm_num)
    have h13 : (32 / 10 ^ 14 * (687 / 100000) + 2 / 10 ^ 17 : ℝ)
        ≤ (32 / 10 ^ 14 + 3 / 10 ^ 15) * (687 / 100000) := by norm_num
    have h14 := mul_le_mul_of_nonneg_left h13 Apos.le
    linarith
  have h15 : (1 - 33 / 10 ^ 14) * L ≤ A.val + M.rn (B.val * s.val) := by linarith
  refine le_trans ?_ h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h15 hu0)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) Lpos.le

theorem jac.contract : jac.Contract := by
  intro M line q s wa wb x ea eb Af Bf Tf hBA T0 T1 good a0 sf hs hx waf wbf hwa hwb hea heb quiet hfin
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  set A := line.1 with hA
  set B := line.2.1 with hB
  set T := line.2.2 with hT
  set a := q.row.a with ha
  set b := q.row.b with hb
  set c := q.c with hc
  set d := q.d with hd
  have av := good.a_fin; have bv := good.b_fin; have cv := good.c_fin; have dv := good.d_fin
  have ab : a.val ≤ b.val := good.ab
  have cd : c.val ≤ d.val := good.cd
  have sa : |a.val| ≤ 5800 := good.a_size
  have sb : |b.val| ≤ 5800 := good.b_size
  have sc : |c.val| ≤ 5800 := good.c_size
  have sd : |d.val| ≤ 5800 := good.d_size
  set one := onePlus M (1 / 10 ^ 10) with hone
  have op := onePlus_spec M (x := 1 / 10 ^ 10)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have one_ge : 1 + 9998 / 10 ^ 14 ≤ one.val := le_trans (by unfold u; norm_num) op.2.1
  have one_pos : 0 < one.val := lt_of_lt_of_le (by positivity) one_ge
  -- the factors
  set r := (if q.row.kind = 1 then pyMax (outer M q s) float64Zero else T) with hr
  set f := M.add_rn A (M.mul_rn B s) with hf
  set Dv := M.sub_rn b a with hDv
  set Dk := M.sub_rn d c with hDk
  set p := M.mul_rn Dv Dk with hp
  set h := M.div_rn p (lit M 4) with hh
  set g1 := M.mul_rn f r with hg1
  set g2 := M.mul_rn g1 h with hg2
  set ww := M.mul_rn wa wb with hww
  set g3 := M.mul_rn g2 ww with hg3
  have ops : jac_ops M line q s wa wb = [(Dv.val * Dk.val, p), (p.val / 4, h), (f.val * r.val, g1),
      (g1.val * h.val, g2), (wa.val * wb.val, ww), (g2.val * ww.val, g3), (g3.val * one.val, M.mul_rn g3 one)] := rfl
  have jdef : jac M line q s wa wb = M.mul_rn g3 one := rfl
  rw [jdef] at hfin ⊢
  rw [ops] at quiet
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at quiet
  obtain ⟨qp, qh, qg1, qg2, qww, qg3, qg4⟩ := quiet
  have f4 := mul_rn_isFin_args M hfin
  have f3 := mul_rn_isFin_args M f4.1
  have f2 := mul_rn_isFin_args M f3.1
  have f1 := mul_rn_isFin_args M f2.1
  have hfin' : h.IsFin := f2.2
  have gf : g1.IsFin := f2.1
  have ff : f.IsFin := f1.1
  have rf : r.IsFin := f1.2
  have pf : p.IsFin := div_rn_isFin_left M hfin'
  have pa := mul_rn_isFin_args M pf
  have Bsf : (M.mul_rn B s).IsFin := (add_rn_isFin_args M ff).2
  -- the widths
  have wid : ∀ (lo hi : Float64Val), lo.IsFin → hi.IsFin → lo.val ≤ hi.val → (M.sub_rn hi lo).IsFin →
      (1 - u) * (hi.val - lo.val) ≤ (M.sub_rn hi lo).val ∧
        (M.sub_rn hi lo).val ≤ (1 + u) * (hi.val - lo.val) ∧ 0 ≤ (M.sub_rn hi lo).val := by
    intro lo hi lf hf' hle sf'
    have e := sub_rn_val M sf'
    have err := rn_add_err M (isFloat64Unbounded_val hf') (isFloat64Unbounded_neg (isFloat64Unbounded_val lf))
    rw [← sub_eq_add_neg, abs_of_nonneg (sub_nonneg.2 hle), ← e] at err
    have h' := abs_le.1 err
    refine ⟨by linarith [h'.1], by linarith [h'.2], ?_⟩
    rw [e]; exact rn_nonneg M (sub_nonneg.2 hle)
  have Dvs := wid a b av bv ab pa.1
  have Dks := wid c d cv dv cd pa.2
  rw [← hDv] at Dvs
  rw [← hDk] at Dks
  -- the weights of the rule
  have ea0 : 0 < ea := lt_of_lt_of_le (by norm_num) hea
  have eb0 : 0 < eb := lt_of_lt_of_le (by norm_num) heb
  have wge : ∀ (w e : ℝ), 176 / 10000 ≤ e → |w - e| ≤ 21 / 10 ^ 16 → (1 - 12 / 10 ^ 14) * e ≤ w := by
    intro w e he hw
    have := (abs_le.1 hw).1
    linarith
  have waV := wge wa.val ea hea hwa
  have wbV := wge wb.val eb heb hwb
  have k12 : (0 : ℝ) ≤ 1 - 12 / 10 ^ 14 := by norm_num
  have wa0 : 0 ≤ wa.val := le_trans (mul_nonneg k12 ea0.le) waV
  have wb0 : 0 ≤ wb.val := le_trans (mul_nonneg k12 eb0.le) wbV
  -- the linear factor
  have B0A : |B.val| < A.val := hBA
  have Apos : 0 < A.val := lt_of_le_of_lt (abs_nonneg _) B0A
  have sle : |s.val| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub s.val x
    have : (99313 : ℝ) / 100000 + 21 / 10 ^ 16 ≤ 1 := by norm_num
    linarith
  obtain ⟨tpos, fv', fpos'⟩ := line_pos M A B s Af Bf B0A sle ff Bsf
  have fv : f.val = M.rn (A.val + M.rn (B.val * s.val)) := fv'
  have fpos : 0 < f.val := fpos'
  have f0 : 0 ≤ f.val := fpos.le
  have r0 : 0 ≤ r.val := by
    rw [hr]
    split
    · rename_i hk
      have rf' := rf
      rw [hr, if_pos hk] at rf'
      revert rf'
      unfold pyMax
      split
      · intro _; rw [val_float64Zero]
      · rename_i hlt
        intro hv
        obtain ⟨v, hv', e⟩ := exists_finite_of_isFin hv
        rw [e] at hlt ⊢
        exact le_of_not_gt hlt
    · exact T0
  have p0 : 0 ≤ p.val := by rw [hp, mul_rn_val M pf]; exact rn_nonneg M (mul_nonneg Dvs.2.2 Dks.2.2)
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have l := lit_spec M (x := 4) (by norm_num)
      (le_trans (show (4 : ℝ) ≤ 10 ^ 1 by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    refine ⟨l.1, ?_⟩
    rw [l.2]
    have e4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [← e4]
    exact rn_of_isFloat64 M (isFloat64_natCast (by norm_num))
  have hv : h.val = M.rn (p.val / 4) := by rw [hh, div_rn_val M pf four.1 hfin', four.2]
  have h0' : 0 ≤ h.val := by rw [hv]; exact rn_nonneg M (div_nonneg p0 (by norm_num))
  have g10 : 0 ≤ g1.val := by rw [hg1, mul_rn_val M gf]; exact rn_nonneg M (mul_nonneg f0 r0)
  have g20 : 0 ≤ g2.val := by rw [hg2, mul_rn_val M f3.1]; exact rn_nonneg M (mul_nonneg g10 h0')
  have ww0 : 0 ≤ ww.val := by rw [hww, mul_rn_val M f3.2]; exact rn_nonneg M (mul_nonneg wa0 wb0)
  have g30 : 0 ≤ g3.val := by rw [hg3, mul_rn_val M f4.1]; exact rn_nonneg M (mul_nonneg g20 ww0)
  have out0 : 0 ≤ (M.mul_rn g3 one).val := by
    rw [mul_rn_val M hfin]; exact rn_nonneg M (mul_nonneg g30 one_pos.le)
  -- the exact factors
  set rho := (if q.row.kind = 1 then (a.val + b.val) / 2 + (b.val - a.val) / 2 * x else T.val) with hrho
  have xl := abs_le.1 hx
  have vge : q.row.kind = 1 → 343 / 100000 * b.val ≤ rho := by
    intro hk
    rw [hrho, if_pos hk]
    have h1 := mul_le_mul_of_nonneg_left xl.1 (show 0 ≤ (b.val - a.val) / 2 by linarith)
    linarith [a0]
  have rho0 : 0 ≤ rho := by
    rcases eq_or_ne q.row.kind 1 with hk | hk
    · exact le_trans (mul_nonneg (by norm_num) (a0.trans ab)) (vge hk)
    · rw [hrho, if_neg hk]; exact T0
  rcases eq_or_lt_of_le ab with eab | ltab
  · have : b.val - a.val = 0 := by rw [eab]; ring
    rw [this]; simpa using out0
  rcases eq_or_lt_of_le cd with ecd | ltcd
  · have : d.val - c.val = 0 := by rw [ecd]; ring
    rw [this]; simpa using out0
  rcases eq_or_lt_of_le rho0 with erho | rhopos
  · rw [← erho]; simpa using out0
  -- nothing vanishes
  have Dvpos : 0 < Dv.val := lt_of_lt_of_le (mul_pos (by unfold u; norm_num) (by linarith)) Dvs.1
  have Dkpos : 0 < Dk.val := lt_of_lt_of_le (mul_pos (by unfold u; norm_num) (by linarith)) Dks.1
  have Q1 := quiet_mul M Dv Dk pf qp (mul_nonneg Dvs.2.2 Dks.2.2)
  rw [← hp] at Q1
  have pbig := Q1.2 (mul_pos Dvpos Dkpos).ne'
  have p2 : ∀ i j : ℤ, i ≤ j → (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := fun i j h => zpow_le_zpow_right₀ (by norm_num) h
  have p2pos : ∀ i : ℤ, (0 : ℝ) < (2 : ℝ) ^ i := fun i => zpow_pos (by norm_num) i
  have Dkle : Dk.val ≤ 12000 := by
    refine Dks.2.1.trans ?_
    have h1 : d.val - c.val ≤ 11600 := by linarith [(abs_le.1 sd).2, (abs_le.1 sc).1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + u by linarith)
    have h3 : (1 + u) * 11600 ≤ 12000 := by unfold u; norm_num
    linarith
  have split_pow : ∀ i j : ℤ, (2 : ℝ) ^ (i + j) = (2 : ℝ) ^ i * (2 : ℝ) ^ j := fun i j =>
    zpow_add₀ (by norm_num) i j
  have prodbig : (2 : ℝ) ^ (-1001 : ℤ) ≤ Dv.val * Dk.val := by
    have pn : (2 : ℝ) ^ (-1022 : ℤ) ≤ Dv.val * Dk.val :=
      normal_of_big M (by
        rw [← mul_rn_val M pf]
        exact (p2 _ _ (by norm_num)).trans pbig)
    have up : p.val ≤ (1 + u) * (Dv.val * Dk.val) := by
      rw [hp, mul_rn_val M pf]; exact rn_le_of_normal M pn
    have h2 : (1 + u) * (Dv.val * Dk.val) ≤ 2 * (Dv.val * Dk.val) :=
      mul_le_mul_of_nonneg_right (by unfold u; norm_num) (mul_pos Dvpos Dkpos).le
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 2 * (2 : ℝ) ^ (-1001 : ℤ) := by
      rw [show (-1000 : ℤ) = 1 + (-1001) by norm_num, split_pow]; norm_num
    linarith
  have Dvbig : (2 : ℝ) ^ (-1015 : ℤ) ≤ Dv.val := by
    refine le_of_not_gt fun hc => ?_
    have h3 : (2 : ℝ) ^ (-1001 : ℤ) = (2 : ℝ) ^ (-1015 + 14 : ℤ) := by norm_num
    have h4 : Dv.val * Dk.val < (2 : ℝ) ^ (-1001 : ℤ) := by
      have : Dv.val * Dk.val < (2 : ℝ) ^ (-1015 : ℤ) * (2 : ℝ) ^ (14 : ℤ) := by
        have a1 : Dv.val * Dk.val < (2 : ℝ) ^ (-1015 : ℤ) * Dk.val := mul_lt_mul_of_pos_right hc Dkpos
        exact a1.trans_le (mul_le_mul_of_nonneg_left (Dkle.trans (by norm_num)) (p2pos _).le)
      rw [← split_pow] at this
      rw [h3]; exact this
    exact absurd prodbig (not_le.2 h4)
  have bbig : (2 : ℝ) ^ (-1016 : ℤ) ≤ b.val := by
    have h1 : Dv.val ≤ 2 * (b.val - a.val) :=
      Dvs.2.1.trans (mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by linarith))
    have e : (2 : ℝ) ^ (-1015 : ℤ) = 2 * (2 : ℝ) ^ (-1016 : ℤ) := by
      rw [show (-1015 : ℤ) = 1 + (-1016) by norm_num, split_pow]; norm_num
    linarith [a0]
  -- the outer variable
  have rge : (1 - 6 / 10 ^ 13) * rho ≤ r.val ∧ r.val ≤ 8000 := by
    rcases eq_or_ne q.row.kind 1 with hk | hk
    swap
    · rw [hr, if_neg hk, hrho, if_neg hk]
      exact ⟨mul_le_of_le_one_left T0 (by norm_num), le_trans T1 (by norm_num)⟩
    have vrho : rho = (a.val + b.val) / 2 + (b.val - a.val) / 2 * x := by rw [hrho, if_pos hk]
    obtain ⟨vhf, vhge, vhle, vhpos⟩ := outer_spec M a b s x av bv sf a0 ab sb sle hs hx pa.1 Dvs bbig
      (by rw [← vrho]; exact vge hk)
    have ov : outer M q s = vhat M a b s := rfl
    have rv : r = vhat M a b s := by
      rw [hr, if_pos hk, ov]
      unfold pyMax
      rw [if_neg]
      intro hlt
      obtain ⟨y, hy, e⟩ := exists_finite_of_isFin vhf
      rw [e] at hlt vhpos
      exact absurd (show y < 0 from hlt) (not_lt.2 (le_of_lt vhpos))
    rw [rv, vrho]
    exact ⟨vhge, vhle.trans (by norm_num)⟩
  have rpos : 0 < r.val := lt_of_lt_of_le (mul_pos (by norm_num) rhopos) rge.1
  -- the chain of products
  have Q3 := quiet_mul M f r gf qg1 (mul_nonneg f0 r0)
  rw [← hg1] at Q3
  have g1big := Q3.2 (mul_pos fpos rpos).ne'
  have frbig : (2 : ℝ) ^ (-1001 : ℤ) ≤ f.val * r.val := by
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ f.val * r.val :=
      normal_of_big M (by rw [← mul_rn_val M gf]; exact (p2 _ _ (by norm_num)).trans g1big)
    have up : g1.val ≤ (1 + u) * (f.val * r.val) := by rw [hg1, mul_rn_val M gf]; exact rn_le_of_normal M n1
    have h2 : (1 + u) * (f.val * r.val) ≤ 2 * (f.val * r.val) :=
      mul_le_mul_of_nonneg_right (by unfold u; norm_num) (mul_pos fpos rpos).le
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 2 * (2 : ℝ) ^ (-1001 : ℤ) := by
      rw [show (-1000 : ℤ) = 1 + (-1001) by norm_num, split_pow]; norm_num
    linarith
  have fbig : (2 : ℝ) ^ (-1015 : ℤ) ≤ f.val := by
    refine le_of_not_gt fun hc => ?_
    have h1 : f.val * r.val < (2 : ℝ) ^ (-1015 : ℤ) * (2 : ℝ) ^ (14 : ℤ) :=
      (mul_lt_mul_of_pos_right hc rpos).trans_le
        (mul_le_mul_of_nonneg_left (rge.2.trans (by norm_num)) (p2pos _).le)
    rw [← split_pow] at h1
    have h3 : (2 : ℝ) ^ (-1001 : ℤ) = (2 : ℝ) ^ (-1015 + 14 : ℤ) := by norm_num
    exact absurd frbig (not_le.2 (by rw [h3]; exact h1))
  -- the linear factor, exact
  obtain ⟨Lpos', fge'⟩ := line_ge M A B s x f.val Af Bf B0A sle hs hx tpos fv fbig
  set L := A.val + B.val * x with hL
  have Lpos : 0 < L := Lpos'
  have fge : (1 - 34 / 10 ^ 14) * L ≤ f.val := fge'
  have Q2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ h.val ∧ (1 - u) * (p.val / 4) ≤ h.val := by
    rw [Monitor.small_eq_false] at qh
    have ppos : 0 < p.val / 4 := div_pos (lt_of_lt_of_le (p2pos _) pbig) (by norm_num)
    have big : (2 : ℝ) ^ (-1000 : ℤ) ≤ h.val := by
      refine le_of_not_gt fun hc => ppos.ne' (qh hfin' ?_)
      rw [abs_of_nonneg h0']; exact hc
    refine ⟨big, ?_⟩
    rw [hv]
    exact rn_ge_of_normal M (normal_of_big M (by rw [← hv]; exact (p2 _ _ (by norm_num)).trans big))
  have hpos : 0 < h.val := lt_of_lt_of_le (p2pos _) Q2.1
  have g1pos : 0 < g1.val := lt_of_lt_of_le (p2pos _) g1big
  have Q4 := quiet_mul M g1 h f3.1 qg2 (mul_nonneg g10 h0')
  have Q5 := quiet_mul M wa wb f3.2 qww (mul_nonneg wa0 wb0)
  have Q6 := quiet_mul M g2 ww f4.1 qg3 (mul_nonneg g20 ww0)
  have Q7 := quiet_mul M g3 one hfin qg4 (mul_nonneg g30 one_pos.le)
  rw [← hg2] at Q4
  rw [← hww] at Q5
  rw [← hg3] at Q6
  set H := (b.val - a.val) * (d.val - c.val) / 4 with hH
  have H0 : 0 ≤ H := by
    rw [hH]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have k1' : (0 : ℝ) ≤ 1 - 34 / 10 ^ 14 := by norm_num
  have k2 : (0 : ℝ) ≤ 1 - 6 / 10 ^ 13 := by norm_num
  have hge : (1 - u) ^ 4 * H ≤ h.val := by
    have p1 : (1 - u) * (((1 - u) * (b.val - a.val)) * ((1 - u) * (d.val - c.val))) ≤ p.val :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul Dvs.1 Dks.1 (mul_nonneg hu0 (by linarith)) Dvs.2.2) hu0) Q1.1
    have p2' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right p1 (show (0 : ℝ) ≤ 4 by norm_num)) hu0
    refine le_trans (le_of_eq (by rw [hH]; ring)) (p2'.trans Q2.2)
  have g1ge : (1 - u) * (((1 - 34 / 10 ^ 14) * L) * ((1 - 6 / 10 ^ 13) * rho)) ≤ g1.val :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul fge rge.1 (mul_nonneg k2 rho0) f0) hu0) Q3.1
  have wwge : (1 - u) * (((1 - 12 / 10 ^ 14) * ea) * ((1 - 12 / 10 ^ 14) * eb)) ≤ ww.val :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul waV wbV (mul_nonneg k12 eb0.le) wa0) hu0) Q5.1
  have X0 : 0 ≤ (1 - u) * (((1 - 34 / 10 ^ 14) * L) * ((1 - 6 / 10 ^ 13) * rho)) :=
    mul_nonneg hu0 (mul_nonneg (mul_nonneg k1' Lpos.le) (mul_nonneg k2 rho0))
  have Y0 : 0 ≤ (1 - u) * (((1 - 12 / 10 ^ 14) * ea) * ((1 - 12 / 10 ^ 14) * eb)) :=
    mul_nonneg hu0 (mul_nonneg (mul_nonneg k12 ea0.le) (mul_nonneg k12 eb0.le))
  have g2ge := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul g1ge hge (mul_nonneg (pow_nonneg hu0 _) H0) g10) hu0) Q4.1
  have Z0 := mul_nonneg hu0 (mul_nonneg X0 (mul_nonneg (pow_nonneg hu0 4) H0))
  have g3ge := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul g2ge wwge Y0 g20) hu0) Q6.1
  have g4ge := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul g3ge one_ge (by norm_num) g30) hu0) Q7.1
  refine le_trans ?_ g4ge
  have e : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * (((1 - 34 / 10 ^ 14) * L) * ((1 - 6 / 10 ^ 13) * rho))
        * ((1 - u) ^ 4 * H)) * ((1 - u) * (((1 - 12 / 10 ^ 14) * ea) * ((1 - 12 / 10 ^ 14) * eb))))
        * (1 + 9998 / 10 ^ 14))
      = ((1 - u) ^ 9 * (1 - 34 / 10 ^ 14) * (1 - 6 / 10 ^ 13) * (1 - 12 / 10 ^ 14) ^ 2 * (1 + 9998 / 10 ^ 14))
        * (L * rho * H * (ea * eb)) := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (mul_nonneg (mul_nonneg Lpos.le rho0) H0) (mul_nonneg ea0.le eb0.le))
  unfold u; norm_num

/-- The hypotheses of the statement on the weights can hold together (a piece without width). -/
example (M : ArithModel) : ∃ (line : Float64Val × Float64Val × Float64Val) (q : Piece) (s wa wb : Float64Val),
    line.1.IsFin ∧ line.2.1.IsFin ∧ line.2.2.IsFin ∧ |line.2.1.val| < line.1.val ∧ 0 ≤ line.2.2.val ∧
    line.2.2.val ≤ 7700 ∧ Good q ∧ 0 ≤ q.row.a.val ∧ s.IsFin ∧ |s.val - 0| ≤ 21 / 10 ^ 16 ∧
    wa.IsFin ∧ wb.IsFin ∧ |wa.val - 1| ≤ 21 / 10 ^ 16 ∧ |wb.val - 1| ≤ 21 / 10 ^ 16 ∧
    (∀ o ∈ jac_ops M line q s wa wb, Monitor.small o.1 o.2 = false) ∧ (jac M line q s wa wb).IsFin := by
  have zf := isFin_float64Zero
  have of' := isFin_float64One
  have zm : ∀ a b : Float64Val, a.IsFin → b.IsFin → a.val * b.val = 0 → M.mul_rn a b = float64Zero :=
    fun a b ha hb h => eq_zero_of_val (mul_zero_spec M ha hb h).1 (mul_zero_spec M ha hb h).2
  have zz : M.mul_rn float64Zero float64Zero = float64Zero := zm _ _ zf zf (by rw [val_float64Zero, mul_zero])
  have sub0 : M.sub_rn float64Zero float64Zero = float64Zero := by
    have z : float64Zero.val - float64Zero.val = 0 := by rw [val_float64Zero, sub_zero]
    have hf : (M.sub_rn float64Zero float64Zero).IsFin :=
      (sub_rn_isFin_iff M).2 ⟨zf, zf, by rw [z, rn_zero, abs_zero]; exact omegaMax_nonneg⟩
    exact eq_zero_of_val hf (by rw [sub_rn_val M hf, z, rn_zero])
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have l := lit_spec M (x := 4) (by norm_num)
      (le_trans (show (4 : ℝ) ≤ 10 ^ 1 by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    refine ⟨l.1, ?_⟩
    rw [l.2]
    have e4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [← e4]
    exact rn_of_isFloat64 M (isFloat64_natCast (by norm_num))
  have four0 : (lit M 4).val ≠ 0 := by rw [four.2]; norm_num
  have div0 : M.div_rn float64Zero (lit M 4) = float64Zero := by
    have z : float64Zero.val / (lit M 4).val = 0 := by rw [val_float64Zero, zero_div]
    have hf : (M.div_rn float64Zero (lit M 4)).IsFin := by
      rw [div_rn_finite M zf four.1 four0, roundRNVal_isFin_iff, z, rn_zero, abs_zero]
      exact omegaMax_nonneg
    exact eq_zero_of_val hf (by rw [div_rn_val M zf four.1 hf, z, rn_zero])
  have ww : (M.mul_rn float64One float64One).IsFin ∧ (M.mul_rn float64One float64One).val = 1 := by
    have e : float64One.val * float64One.val = 1 := by rw [val_float64One, mul_one]
    have hf : (M.mul_rn float64One float64One).IsFin :=
      (mul_rn_isFin_iff M).2 ⟨of', of', by
        rw [e, rn_one, abs_one]; exact le_trans (by norm_num) (two_zpow_le_omegaMax (e := 0) (by norm_num))⟩
    exact ⟨hf, by rw [mul_rn_val M hf, e, rn_one]⟩
  have f1 : (M.add_rn float64One (M.mul_rn float64Zero float64Zero)).IsFin := by
    rw [zz]
    refine (add_rn_isFin_iff M).2 ⟨of', zf, ?_⟩
    rw [val_float64One, val_float64Zero, add_zero, rn_one, abs_one]
    exact le_trans (by norm_num) (two_zpow_le_omegaMax (e := 0) (by norm_num))
  have op := onePlus_spec M (x := 1 / 10 ^ 10)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  have f1' : (M.add_rn float64One float64Zero).IsFin := by
    have h := f1
    rw [zz] at h
    exact h
  have fz : M.mul_rn (M.add_rn float64One float64Zero) float64Zero = float64Zero :=
    zm _ _ f1' zf (by rw [val_float64Zero, mul_zero])
  have g2 : M.mul_rn float64Zero (M.mul_rn float64One float64One) = float64Zero :=
    zm _ _ zf ww.1 (by rw [val_float64Zero, zero_mul])
  have g4 : M.mul_rn float64Zero (onePlus M (1 / 10 ^ 10)) = float64Zero :=
    zm _ _ zf op.1 (by rw [val_float64Zero, zero_mul])
  let q : Piece := ⟨⟨0, 0, 0, float64Zero, float64Zero, (0, float64Zero), (0, float64Zero)⟩, float64Zero, float64Zero⟩
  have sz : |float64Zero.val| ≤ 5800 := by rw [val_float64Zero, abs_zero]; norm_num
  have zle : float64Zero.val ≤ float64Zero.val := le_rfl
  have r0 : (if q.row.kind = 1 then pyMax (outer M q float64Zero) float64Zero else float64Zero) = float64Zero :=
    if_neg (show (0 : ℕ) ≠ 1 by norm_num)
  have notsmall : ∀ (x : ℝ) (y : Float64Val), x = 0 ∨ (y.IsFin ∧ 1 ≤ y.val) → Monitor.small x y = false := by
    intro x y h
    rw [Monitor.small_eq_false]
    intro _ hs
    rcases h with h | ⟨_, h⟩
    · exact h
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 := by
      rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have := le_abs_self y.val
    linarith
  refine ⟨(float64One, float64Zero, float64Zero), q, float64Zero, float64One, float64One, of', zf, zf,
    by rw [val_float64Zero, val_float64One, abs_zero]; norm_num, by rw [val_float64Zero],
    by rw [val_float64Zero]; norm_num, ⟨zf, zf, zf, zf, zle, zle, sz, sz, sz, sz⟩, by rw [show q.row.a = float64Zero from rfl, val_float64Zero],
    zf, by rw [val_float64Zero, sub_zero, abs_zero]; positivity, of', of',
    by rw [val_float64One, sub_self, abs_zero]; positivity, by rw [val_float64One, sub_self, abs_zero]; positivity,
    ?_, ?_⟩
  · have ops : jac_ops M (float64One, float64Zero, float64Zero) q float64Zero float64One float64One
        = [(0, float64Zero), (0, float64Zero), (0, float64Zero), (0, float64Zero),
          (1, M.mul_rn float64One float64One), (0, float64Zero), (0, float64Zero)] := by
      unfold jac_ops
      simp only [show q.row.a = float64Zero from rfl, show q.row.b = float64Zero from rfl,
        show q.c = float64Zero from rfl, show q.d = float64Zero from rfl, r0, sub0, zz, div0, fz, g2, g4,
        val_float64Zero, val_float64One, mul_zero, zero_mul, zero_div, mul_one]
    rw [ops]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨notsmall _ _ (Or.inl rfl), notsmall _ _ (Or.inl rfl), notsmall _ _ (Or.inl rfl),
      notsmall _ _ (Or.inl rfl), notsmall _ _ (Or.inr ⟨ww.1, by rw [ww.2]⟩), notsmall _ _ (Or.inl rfl),
      notsmall _ _ (Or.inl rfl)⟩
  · have e : jac M (float64One, float64Zero, float64Zero) q float64Zero float64One float64One = float64Zero := by
      unfold jac
      simp only [show q.row.a = float64Zero from rfl, show q.row.b = float64Zero from rfl,
        show q.c = float64Zero from rfl, show q.d = float64Zero from rfl, r0, sub0, zz, div0, fz, g2, g4]
    rw [e]; exact zf

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.jac.contract
