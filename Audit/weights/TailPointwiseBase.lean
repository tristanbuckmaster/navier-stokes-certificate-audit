import Audit.weights.TailTests

/-!
# `weights/tail.py`: `tail_tests`, the pointwise test: roundings, expressions, the test of one share

Page: `tail.md`, `tail_tests`, lines 372-409. For the proof of `pointwise.Contract` in `TailPointwise.lean`.

The first statement of `PointPassed` asked only that the two shares, the cross term and the number of one share are
finite. That is not enough. The product `4 A_q` can overflow to `+∞`; then the quotient is `+∞` and the number of the
share is `min(+∞, 9) = 9`, although the exact inequality can fail. Example (by hand, not checked in Lean): `k ≤ 1`,
`share = 0`, `a_s` near `10^308`, a positive `B_q` near `10^-290`, `Omega1 = 0`, `L0 = 10`, `P0 = 10^155`. The page
excludes this with the range monitor, which also counts overflows. So `PointPassed` now asks that the quotient is
finite too.

Two numbers are formed outside the range monitor of `PointPassed`: `lam` (`area`) and `far`. The proof bounds them
directly: an underflow of `lam` is paid by the amount `10^-11 (…+1)`, and `far` cannot underflow because `far*far`
is watched.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open scoped Classical

namespace weights.tail.tail_tests

namespace PW

/-! ### Rounding and comparisons -/

lemma small_u : u ≤ 1 / 100000000 := le_trans u_le (by norm_num)

lemma rn_low (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) : (1 - u) * x - (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn x := by
  have hu0 := u_nonneg
  have e0 : (0 : ℝ) < (2 : ℝ) ^ (-1022 : ℤ) := zpow_pos two_pos _
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x
  · have := (abs_le.1 (rn_rel_err_pos M h)).1
    linarith
  · rw [not_le] at h
    have r := rn_nonneg M x0
    have := mul_nonneg hu0 x0
    linarith

lemma rn_up (M : ArithModel) {x : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : M.rn x ≤ (1 + u) * x := by
  have := (abs_le.1 (rn_rel_err_pos M h)).2
  linarith

lemma within_rn (M : ArithModel) {x : ℝ} (h : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : Within 1 x (M.rn x) := by
  rcases h with h | h
  · rw [h, rn_zero]
    exact ⟨by simp, by simp⟩
  have x0 : 0 ≤ x := le_trans (zpow_pos two_pos _).le h
  have hu0 := u_nonneg
  have e := abs_le.1 (rn_rel_err_pos M h)
  refine ⟨by rw [pow_one]; linarith [e.1], ?_⟩
  rw [pow_one]
  have h1 := mul_le_mul_of_nonneg_right (rn_up M h) (show 0 ≤ 1 - u from one_sub_u_nonneg)
  have h2 : 0 ≤ u * u * x := mul_nonneg (mul_nonneg hu0 hu0) x0
  have e2 : (1 + u) * x * (1 - u) = x - u * u * x := by ring
  linarith

lemma gd_lit (M : ArithModel) {x : ℝ} (h : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x) : Gd M 1 x (.f (lit M x)) := by
  have x0 : 0 ≤ x := by
    rcases h with h | h
    exacts [h.ge, le_trans (zpow_pos two_pos _).le h]
  refine Gd.leaf x0 fun f => ?_
  have v : (lit M x).val = M.rn x := roundRNVal_val M f
  rw [v]; exact within_rn M h

lemma lit_exact (M : ArithModel) {x : ℝ} (h : IsFloat64 x) : (lit M x).IsFin ∧ (lit M x).val = x := by
  have a := lit_val M h.2
  exact ⟨a.1, a.2.trans (rn_of_unbounded M h.1)⟩

lemma half_float : IsFloat64 (1 / 2) := by
  have h : IsFloat64 ((2 : ℝ) ^ (-1 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have e : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  rwa [e] at h

lemma four_float : IsFloat64 4 := by
  simpa using isFloat64_natCast (n := 4) (by norm_num)

lemma nine_float : IsFloat64 9 := by
  simpa using isFloat64_natCast (n := 9) (by norm_num)

lemma threehalf_float : IsFloat64 (3 / 2) := by
  have h := isFloat64_dyadic (m := 3) (e := -1) (by norm_num) (by norm_num) (by norm_num)
  have e : ((3 : ℤ) : ℝ) * (2 : ℝ) ^ (-1 : ℤ) = 3 / 2 := by norm_num
  rwa [e] at h

lemma le_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.le b ↔ a.val ≤ b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

lemma lt_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.lt b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

lemma ne_nan {a : Float64Val} (ha : a.IsFin) : a ≠ .nan := by
  intro h; rw [h] at ha; exact ha

lemma val_nonfin {a : Float64Val} (h : ¬a.IsFin) : a.val = 0 := by
  cases a with
  | finite x hx => exact absurd trivial h
  | posInf => rfl
  | negInf => rfl
  | nan => rfl

lemma pyMax_val {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (pyMax a b).IsFin ∧ (pyMax a b).val = max a.val b.val := by
  unfold pyMax
  split_ifs with c
  · rw [lt_fin ha hb] at c
    exact ⟨hb, (max_eq_right c.le).symm⟩
  · rw [lt_fin ha hb, not_lt] at c
    exact ⟨ha, (max_eq_left c).symm⟩

lemma max0_val {a : Float64Val} (ha : a.IsFin) : (max0 a).IsFin ∧ (max0 a).val = max a.val 0 := by
  have z : float64Zero.IsFin := trivial
  unfold max0
  split_ifs with c
  · rw [lt_fin ha z, val_float64Zero] at c
    exact ⟨z, by rw [val_float64Zero, max_eq_right c.le]⟩
  · rw [lt_fin ha z, val_float64Zero, not_lt] at c
    exact ⟨ha, (max_eq_left c).symm⟩

lemma div_nonfin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : ¬b.IsFin) : (M.div_rn a b).val = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  cases b with
  | finite y hy => exact absurd trivial hb
  | posInf => rw [M.div_rn_fin_posInf]; rfl
  | negInf => rw [M.div_rn_fin_negInf]; rfl
  | nan => rw [M.div_rn_nan_right]; rfl

lemma mul_nn (M : ArithModel) {a b : Float64Val} (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val) : 0 ≤ (M.mul_rn a b).val := by
  by_cases f : (M.mul_rn a b).IsFin
  · rw [mul_rn_val M f]; exact rn_nonneg M (mul_nonneg a0 b0)
  · rw [val_nonfin f]

lemma add_nn (M : ArithModel) {a b : Float64Val} (a0 : 0 ≤ a.val) (b0 : 0 ≤ b.val) : 0 ≤ (M.add_rn a b).val := by
  by_cases f : (M.add_rn a b).IsFin
  · rw [add_rn_val M f]; exact rn_nonneg M (add_nonneg a0 b0)
  · rw [val_nonfin f]

/-- A nonnegative value, taken as it is. -/
lemma gd_self (M : ArithModel) {e : FE} (h : 0 ≤ (e.ev M).val) : Gd M 0 (e.ev M).val e :=
  ⟨h, fun _ _ => Within.zero _⟩

lemma gd_abs (M : ArithModel) (x : Float64Val) : Gd M 0 |x.val| (.abs (.f x)) := by
  refine ⟨abs_nonneg _, fun _ _ => ?_⟩
  change Within 0 |x.val| x.abs.val
  rw [val_abs]; exact Within.zero _

/-! ### Finiteness under a sum of moduli, and the two amounts that are subtracted -/

lemma rn_fin (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) {x : ℝ} (hx : |x| ≤ a.val + b.val) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ |(roundRNVal M.rn M.rn_mem x).val| ≤ (M.add_rn a b).val := by
  have v := add_rn_val M h
  have om : (M.add_rn a b).val ≤ omegaMax := (le_abs_self _).trans (abs_val_le_omegaMax h)
  have r : |M.rn x| ≤ M.rn (a.val + b.val) := by
    have h1 := abs_le.1 hx
    rw [abs_le, ← rn_neg M]
    exact ⟨rn_monotone M h1.1, rn_monotone M h1.2⟩
  have f : (roundRNVal M.rn M.rn_mem x).IsFin := (roundRNVal_isFin_iff M).2 (r.trans (v ▸ om))
  exact ⟨f, by rw [roundRNVal_val M f, v]; exact r⟩

lemma aomega_fin (M : ArithModel) {y l t c : Float64Val} (yf : y.IsFin) (lf : l.IsFin) (tf : t.IsFin)
    (cf : c.IsFin) (l0 : 0 ≤ l.val) (t0 : 0 ≤ t.val) (c0 : 0 ≤ c.val)
    (h : (M.add_rn (M.add_rn (M.add_rn y.abs l) t) c).IsFin) : (M.sub_rn (M.add_rn (M.sub_rn y l) t) c).IsFin := by
  have h2 := (add_rn_isFin_args M h).1
  have h1 := (add_rn_isFin_args M h2).1
  have s1 := rn_fin M h1 (x := y.val - l.val) (by
    rw [val_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg l0])
  rw [← sub_rn_finite M yf lf] at s1
  have s2 := rn_fin M h2 (x := (M.sub_rn y l).val + t.val) (by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg t0]; linarith [s1.2])
  rw [← add_rn_finite M s1.1 tf] at s2
  have s3 := rn_fin M h (x := (M.add_rn (M.sub_rn y l) t).val - c.val) (by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg c0]; linarith [s2.2])
  rw [← sub_rn_finite M s2.1 cf] at s3
  exact s3.1

/-- Page, step 2: the two subtractions. -/
lemma margin_drop (M : ArithModel) {D Q E : Float64Val} {X T : ℝ} (f : (M.sub_rn (M.sub_rn D Q) E).IsFin)
    (Q0 : 0 ≤ Q.val) (T0 : 0 ≤ T) (XT : |X| ≤ T) (DX : |D.val - X| ≤ 31 * u * T) (ET : 890 * u * T ≤ E.val) :
    (M.sub_rn (M.sub_rn D Q) E).val ≤ X - 800 * u * T - Q.val / 2 := by
  have hu := small_u
  have hu0 := u_nonneg
  have uT : 0 ≤ u * T := mul_nonneg hu0 T0
  have E0 : 0 ≤ E.val := le_trans (by rw [mul_assoc]; exact mul_nonneg (by norm_num) uT) ET
  have a1 := sub_rn_isFin_args M f
  have e1 := sub_rn_rel_err M a1.1
  have e2 := sub_rn_rel_err M f
  set P := (M.sub_rn D Q).val with hP
  set S := (M.sub_rn (M.sub_rn D Q) E).val with hS
  have d1 := abs_le.1 DX
  have x1 := abs_le.1 XT
  have Db : |D.val| ≤ (1 + 31 * u) * T := by
    rw [abs_le]; constructor <;> linarith [d1.1, d1.2, x1.1, x1.2]
  have DQ : |D.val - Q.val| ≤ |D.val| + Q.val := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg Q0]
  set W := |D.val| + Q.val with hW
  have W0 : 0 ≤ W := add_nonneg (abs_nonneg _) Q0
  have e1' := e1.trans (mul_le_mul_of_nonneg_left DQ hu0)
  have p1 := abs_le.1 e1'
  have Pb : |P| ≤ (1 + u) * W := by
    have h := abs_sub_abs_le_abs_sub P (D.val - Q.val)
    linarith
  have PE : |P - E.val| ≤ (1 + u) * W + E.val := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg E0]; linarith
  have p2 := (abs_le.1 (e2.trans (mul_le_mul_of_nonneg_left PE hu0))).2
  have Du : D.val ≤ X + 31 * u * T := by linarith [d1.2]
  have small : (2 * u + u * u) * W ≤ 3 * u * T + Q.val / 2 := by
    have k : 2 * u + u * u ≤ 201 / 100 * u := by
      have := mul_le_mul_of_nonneg_left hu hu0
      linarith
    have W1 : W ≤ (1 + 31 * u) * T + Q.val := by rw [hW]; linarith
    have h1 := mul_le_mul k W1 W0 (mul_nonneg (by norm_num) hu0)
    have h2 : 201 / 100 * u * ((1 + 31 * u) * T) ≤ 3 * u * T := by
      have c : 201 / 100 * (1 + 31 * u) ≤ 3 := by linarith
      have := mul_le_mul_of_nonneg_right c uT
      linarith
    have h3 : 201 / 100 * u * Q.val ≤ Q.val / 2 := by
      have c : 201 / 100 * u ≤ 1 / 2 := by linarith
      have := mul_le_mul_of_nonneg_right c Q0
      linarith
    linarith
  have big : 889 * u * T ≤ (1 - u) * E.val := by
    have h1 := mul_le_mul_of_nonneg_left ET (show 0 ≤ 1 - u from one_sub_u_nonneg)
    have c : 889 ≤ (1 - u) * 890 := by linarith
    have h2 := mul_le_mul_of_nonneg_right c uT
    linarith
  have total : S ≤ D.val - Q.val - (1 - u) * E.val + (2 * u + u * u) * W := by
    have h1 : P ≤ D.val - Q.val + u * W := by linarith [p1.2]
    have e3 : D.val - Q.val - (1 - u) * E.val + (2 * u + u * u) * W
        = (D.val - Q.val + u * W) - E.val + u * ((1 + u) * W + E.val) := by ring
    rw [e3]; linarith
  linarith

/-! ### The expressions -/

section E
variable (M : ArithModel) (c w0 : Float64Val) (I : Inp) (P : PIn) (share : Float64Val)

noncomputable def tqE : FE := .mul (.mul (.f I.t_up) (.f P.Q_up)) (.mul (.f I.t_up) (.f P.Q_up))
noncomputable def gE (K : ℕ) : FE := .div (.f (lit M ((K : ℝ) ^ 2))) (tqE I P)
noncomputable def slo2E : FE := .mul (.f (sOf M I.t_up)) (.f (sOf M I.t_up))
noncomputable def lamD : Float64Val := TailEnclosures.area M (sOf M I.t_lo) P.lam_sup P.Lf
noncomputable def termE : FE :=
  .div (.mul (.mul (.f (max0 (coeffs M c w0 I).margin)) (gE M I P (P.k - 1))) (slo2E M I)) (.f I.L0sq)
noncomputable def AoE : FE :=
  .sub (.add (.sub (.f (coeffs M c w0 I).a_omega) (.f (lamD M I P))) (termE M c w0 I P)) (.f P.ch0)
noncomputable def thE : FE :=
  .div (.mul (.mul (.f (max0 (coeffs M c w0 I).h)) (gE M I P (P.k - 2))) (slo2E M I)) (.f I.L0sq)
noncomputable def invD : Float64Val := if I.t_lo.val = 0 then float64Zero else invT M I.t_lo
noncomputable def gradpE : FE :=
  if I.t_lo.val = 0 then .div (.f P.g) (.f (sOf M I.t_up))
  else .div (.mul (.mul (.mul (.f (sOf M I.t_lo)) (.f (sOf M I.t_lo))) (.f P.Pn)) (.f (invD M I))) (.f I.L0sq)
noncomputable def gpsE : FE :=
  scaledE (decide (I.t_lo.val = 0)) P.g (sOf M I.t_lo) (sOf M I.t_up) P.Pn (invD M I) I.L0sq
noncomputable def halfE : FE := .mul (.f (lit M (1 / 2))) (.f P.kappa)
noncomputable def innE : FE := .mul (.mul (halfE M P) (gradpE M I P)) (.f P.ell_hi)
noncomputable def outE : FE := .div (.mul (.mul (halfE M P) (.f (sOf M I.t_lo))) (gpsE M I P)) (.f P.ell_lo)
noncomputable def farD : Float64Val := certificate_cells.far M (sOf M I.t_up) P.Lf P.H
noncomputable def chE : FE :=
  if 0 < P.ch2.val then .div (.mul (.f P.ch2) (.f I.L0sq)) (.mul (.f (farD M I P)) (.f (farD M I P)))
  else .f float64Zero
noncomputable def AptE : FE :=
  .add (.add (.sub (.sub (.f (coeffs M c w0 I).a_s) (innE M I P)) (.f P.ch1))
    (.mul (.f float64Two) (.min0 (AoE M c w0 I P)))) (thE M c w0 I P)
noncomputable def BptE : FE := .sub (.sub (.f (coeffs M c w0 I).B) (outE M I P)) (chE M I P)
noncomputable def b0E : FE := .mul (.f share) (.f (max0 ((AptE M c w0 I P).ev M)))
noncomputable def totAE : FE :=
  .add (.add (.add (.add (.add (.abs (.f (coeffs M c w0 I).a_s)) (innE M I P)) (.f P.ch1))
    (.mul (.f float64Two) (.add (.add (.add (.abs (.f (coeffs M c w0 I).a_omega)) (.f (lamD M I P)))
      (termE M c w0 I P)) (.f P.ch0)))) (thE M c w0 I P)) (b0E M c w0 I P share)
noncomputable def totBE : FE :=
  .add (.add (.add (.abs (.f (coeffs M c w0 I).B)) (outE M I P)) (chE M I P))
    (.mul (b0E M c w0 I P share) (gE M I P (P.k - 1)))
noncomputable def c11E : FE := .f (lit M (1 / 10 ^ 11))
noncomputable def c13E : FE := .f (lit M (1 / 10 ^ 13))
noncomputable def smAE : FE :=
  .add (.add (.abs (.f (coeffs M c w0 I).a_s)) (.abs (.f (coeffs M c w0 I).a_omega))) (.f float64One)
noncomputable def smBE : FE :=
  .add (.abs (.f (coeffs M c w0 I).B)) (.mul (.mul (.f I.L0sq) (.f (lit M (P.v_l : ℝ)))) (.f P.Omega1))
noncomputable def AsE : FE :=
  .sub (.sub (.sub (AptE M c w0 I P) (b0E M c w0 I P share)) (.mul (c11E M) (smAE M c w0 I)))
    (.mul (c13E M) (totAE M c w0 I P share))
noncomputable def BsE : FE :=
  .sub (.sub (.add (BptE M c w0 I P) (.mul (b0E M c w0 I P share) (gE M I P (P.k - 1))))
    (.mul (c11E M) (smBE M c w0 I P))) (.mul (c13E M) (totBE M c w0 I P share))
noncomputable def wE : FE :=
  .div (.mul (.mul (.mul (.f (sOf M I.t_lo)) (.f (sOf M I.t_lo))) (.f P.P0)) (.f (invD M I))) (.f P.Lf)
noncomputable def crE : FE :=
  .mul (.mul (.f P.kappa) (.f P.kappa))
    (if I.t_lo.val = 0 then .div (.mul (.mul (.f P.g) (.f P.g)) (.f I.L0sq)) (slo2E M I)
      else .mul (wE M I P) (wE M I P))
noncomputable def quE (As Bs cr : FE) : FE :=
  .sub (.div (.mul (.mul (.f (lit M 4)) As) Bs)
    (.add (.mul cr (.f (NSOrbit.Rnd5a.margin M))) (.f (lit M (1 / 10 ^ 300))))) (.f float64One)

lemma exprs_eq : exprs M c w0 I P share = ⟨AptE M c w0 I P, AsE M c w0 I P share, BsE M c w0 I P share,
    .div (BsE M c w0 I P share) (.f I.L0sq), crE M I P,
    quE M (AsE M c w0 I P share) (BsE M c w0 I P share) (crE M I P)⟩ := rfl

end E

/-! ### Step 3: the test of one share -/

lemma step3 (M : ArithModel) {Apt As Bs cr : FE} {L0sq : Float64Val} {Xc : ℝ} (Lf : L0sq.IsFin)
    (L0p : 0 < L0sq.val) (crG : Gd M 17 Xc cr) (cand0 : (cand M ⟨Apt, As, Bs, .div Bs (.f L0sq), cr, quE M As Bs cr⟩).IsFin)
    (cand1 : 0 ≤ (cand M ⟨Apt, As, Bs, .div Bs (.f L0sq), cr, quE M As Bs cr⟩).val)
    (Af : (As.ev M).IsFin) (Bf : (Bs.ev M).IsFin) (crf : (cr.ev M).IsFin) (crk : cr.Kept M)
    (qk : (quE M As Bs cr).Kept M) (qf : ((quE M As Bs cr).ev M).IsFin) :
    0 ≤ (As.ev M).val ∧ 0 ≤ (Bs.ev M).val ∧ Xc ≤ 4 * (As.ev M).val * (Bs.ev M).val := by
  have hu := small_u
  have hu0 := u_nonneg
  have z : float64Zero.IsFin := trivial
  have one : float64One.IsFin := trivial
  have q9 := lit_exact M nine_float
  unfold cand at cand0 cand1
  simp only at cand0 cand1
  have el : (FE.div Bs (.f L0sq)).ev M = M.div_rn (Bs.ev M) L0sq := rfl
  rw [el] at cand0 cand1
  by_cases h : float64Zero.le (As.ev M) ∧ float64Zero.le (Bs.ev M)
  swap
  · exfalso
    rw [if_neg h] at cand0 cand1
    rw [le_fin z Af, le_fin z Bf, val_float64Zero] at h
    set m := if As.ev M = .nan ∨ (As.ev M).lt (M.div_rn (Bs.ev M) L0sq) then As.ev M
      else M.div_rn (Bs.ev M) L0sq with hm
    have mf := (sub_rn_isFin_args M cand0).1
    have low : M.div_rn (Bs.ev M) L0sq = roundRNVal M.rn M.rn_mem ((Bs.ev M).val / L0sq.val) :=
      div_rn_finite M Bf Lf L0p.ne'
    have mle : m.val ≤ 0 := by
      by_cases c1 : As.ev M = .nan ∨ (As.ev M).lt (M.div_rn (Bs.ev M) L0sq)
      · have em : m = As.ev M := by rw [hm, if_pos c1]
        rw [em]
        by_contra cA
        rw [not_le] at cA
        have B0 : (Bs.ev M).val < 0 := by
          by_contra cB
          exact h ⟨cA.le, not_lt.1 cB⟩
        have x0 : (Bs.ev M).val / L0sq.val < 0 := div_neg_of_neg_of_pos B0 L0p
        rcases c1 with c1 | c1
        · exact ne_nan Af c1
        rw [low] at c1
        by_cases lf : (roundRNVal M.rn M.rn_mem ((Bs.ev M).val / L0sq.val)).IsFin
        · rw [lt_fin Af lf, roundRNVal_val M lf] at c1
          linarith [rn_nonpos M x0.le]
        · have en : roundRNVal M.rn M.rn_mem ((Bs.ev M).val / L0sq.val) = .negInf := by
            rw [roundRNVal_isFin_iff] at lf
            unfold roundRNVal
            rw [dif_neg lf, if_neg (not_lt.2 x0.le)]
          rw [en] at c1
          obtain ⟨a, ha, e⟩ := exists_finite_of_isFin Af
          rw [e] at c1
          exact c1
      · have em : m = M.div_rn (Bs.ev M) L0sq := by rw [hm, if_neg c1]
        have lf : (M.div_rn (Bs.ev M) L0sq).IsFin := em ▸ mf
        rw [em]
        have lv : (M.div_rn (Bs.ev M) L0sq).val = M.rn ((Bs.ev M).val / L0sq.val) := div_rn_val M Bf Lf lf
        rw [not_or] at c1
        have c2 := c1.2
        rw [lt_fin Af lf, not_lt] at c2
        by_cases cA : 0 ≤ (As.ev M).val
        · have B0 : (Bs.ev M).val < 0 := by
            by_contra cB
            exact h ⟨cA, not_lt.1 cB⟩
          rw [lv]
          exact rn_nonpos M (div_neg_of_neg_of_pos B0 L0p).le
        · rw [not_le] at cA
          linarith
    have v := sub_rn_val M cand0
    rw [v, val_float64One] at cand1
    have r : M.rn (m.val - 1) ≤ -1 := by
      have h1 := rn_monotone M (show m.val - 1 ≤ -1 by linarith)
      rwa [rn_neg, rn_one] at h1
    linarith
  rw [if_pos h] at cand0 cand1
  rw [le_fin z Af, le_fin z Bf, val_float64Zero] at h
  obtain ⟨A0, B0⟩ := h
  refine ⟨A0, B0, ?_⟩
  have q0 : 0 ≤ ((quE M As Bs cr).ev M).val := by
    by_cases c : (quE M As Bs cr).ev M = .nan ∨ ((quE M As Bs cr).ev M).lt (lit M 9)
    · rwa [if_pos c] at cand1
    · rw [not_or] at c
      have c2 := c.2
      rw [lt_fin qf q9.1, q9.2, not_lt] at c2
      linarith
  set n := (FE.mul (.mul (.f (lit M 4)) As) Bs) with hn
  set d := (FE.add (.mul cr (.f (NSOrbit.Rnd5a.margin M))) (.f (lit M (1 / 10 ^ 300)))) with hd
  have eq : (quE M As Bs cr).ev M = M.sub_rn ((FE.div n d).ev M) float64One := rfl
  rw [eq] at qf q0
  have d0f := (sub_rn_isFin_args M qf).1
  have d1 := le_of_sub_rn_nonneg M qf q0
  rw [val_float64One] at d1
  have nf : (n.ev M).IsFin := div_rn_isFin_left M (a := n.ev M) (b := d.ev M) d0f
  have df : (d.ev M).IsFin := by
    by_contra c
    have h0 : ((FE.div n d).ev M).val = 0 := div_nonfin M nf c
    linarith
  have mg := margin_facts M
  have tiny : IsFloat64 ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have tl : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 : ℝ) / 10 ^ 300 := by
    rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (10 : ℝ) ^ 3 ≤ 2 ^ 10 := by norm_num
    calc (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) h1 100
      _ = 2 ^ 1000 := by rw [← pow_mul]
      _ ≤ 2 ^ 1022 := pow_le_pow_right₀ one_le_two (by norm_num)
  have tb : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ one_le_omegaMax
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have tv := lit_val M tb
  have tpos : 0 < (lit M (1 / 10 ^ 300)).val := by
    rw [tv.2]
    exact lt_of_lt_of_le (zpow_pos two_pos _) (le_rn_of_le M tiny.1 tl)
  have denf : (M.add_rn ((FE.mul cr (.f (NSOrbit.Rnd5a.margin M))).ev M) (lit M (1 / 10 ^ 300))).IsFin := df
  have cmf := (add_rn_isFin_args M denf).1
  have cr0 : 0 ≤ (cr.ev M).val := (crG.2 crk crf).nonneg crG.1
  have mu0 : 0 ≤ (NSOrbit.Rnd5a.margin M).val := le_trans (by linarith) mg.2.1
  have cm0 : 0 ≤ ((FE.mul cr (.f (NSOrbit.Rnd5a.margin M))).ev M).val := mul_nn M cr0 mu0
  have dpos : 0 < (d.ev M).val := by
    have e : (d.ev M).val = M.rn (((FE.mul cr (.f (NSOrbit.Rnd5a.margin M))).ev M).val
        + (lit M (1 / 10 ^ 300)).val) := add_rn_val M denf
    rw [e]
    refine lt_of_lt_of_le tpos (le_rn_of_le M (isFloat64Unbounded_val tv.1) ?_)
    linarith
  have d0v : ((FE.div n d).ev M).val = M.rn ((n.ev M).val / (d.ev M).val) := div_rn_val M nf df d0f
  have n4 := lit_exact M four_float
  have nG : Gd M 2 (4 * (As.ev M).val * (Bs.ev M).val) n := by
    have g := ((Gd.exact (M := M) (x := lit M 4) (by rw [n4.2]; norm_num)).mul (gd_self M A0)).mul (gd_self M B0)
    rw [n4.2] at g
    exact g
  have dk : d.Kept M := qk.1.2.1
  have nk : n.Kept M := qk.1.1
  have dG : Gd M 19 (Xc * (NSOrbit.Rnd5a.margin M).val + (lit M (1 / 10 ^ 300)).val) d :=
    (crG.mul (Gd.exact mu0)).add (Gd.exact tpos.le)
  have dw := (dG.2 dk df).1
  have nw := (nG.2 nk nf).2
  have n0 : 0 ≤ (n.ev M).val := (nG.2 nk nf).nonneg nG.1
  set nv := (n.ev M).val with hnv
  set dv := (d.ev M).val with hdv
  have dn : dv ≤ (1 + u) * nv := by
    have x0 : 0 ≤ nv / dv := div_nonneg n0 dpos.le
    have h1 : 1 ≤ (1 + u) * (nv / dv) := by
      by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ nv / dv
      · exact (d0v ▸ d1).trans (rn_up M c)
      · rw [not_le] at c
        have h2 := rn_monotone M c.le
        rw [rn_of_unbounded M tiny.1] at h2
        have h3 : (2 : ℝ) ^ (-1022 : ℤ) < 1 := zpow_lt_one_of_neg₀ one_lt_two (by norm_num)
        rw [d0v] at d1
        linarith
    rwa [← mul_div_assoc, le_div_iff₀ dpos, one_mul] at h1
  have Xc0 : 0 ≤ Xc := crG.1
  have mu := mg.2.1
  set mv := (NSOrbit.Rnd5a.margin M).val with hmv
  set tv' := (lit M (1 / 10 ^ 300)).val with htv
  set F := 4 * (As.ev M).val * (Bs.ev M).val with hF
  have F0 : 0 ≤ F := nG.1
  have q19 : 1 - 19 * u ≤ (1 - u) ^ 19 := by simpa using q_bernoulli 19
  have q2 : 1 - 2 * u ≤ (1 - u) ^ 2 := by simpa using q_bernoulli 2
  have h1 : (1 - 19 * u) * (Xc * mv) ≤ dv := by
    refine le_trans ?_ dw
    refine mul_le_mul q19 (le_add_of_nonneg_right tpos.le) (mul_nonneg Xc0 mu0) (q_pos 19).le
  have h2 : (1 - 2 * u) * nv ≤ F := by
    have h := mul_le_mul_of_nonneg_left q2 n0
    linarith
  have h3 : (1 - 2 * u) * ((1 - 19 * u) * (Xc * mv)) ≤ (1 + u) * F := by
    have a := mul_le_mul_of_nonneg_left (h1.trans dn) (show 0 ≤ 1 - 2 * u by linarith)
    have b := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + u by linarith)
    linarith
  have h4 : 1 + u ≤ (1 - 2 * u) * (1 - 19 * u) * mv := by
    have c : 1 + u ≤ (1 - 2 * u) * (1 - 19 * u) * (1 + 90060 * u) := by
      have e : (1 - 2 * u) * (1 - 19 * u) * (1 + 90060 * u)
          = 1 + 90039 * u - 1891222 * (u * u) + 3422280 * (u * u * u) := by ring
      have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
      have u3 : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
      linarith
    exact c.trans (mul_le_mul_of_nonneg_left mu (mul_nonneg (by linarith) (by linarith)))
  have h5 : (1 + u) * Xc ≤ (1 + u) * F := by
    have a := mul_le_mul_of_nonneg_right h4 Xc0
    linarith
  exact le_of_mul_le_mul_left h5 (by linarith)

end PW

end weights.tail.tail_tests
