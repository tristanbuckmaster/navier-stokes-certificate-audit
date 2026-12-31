import Audit.weights.TailPointwiseBase

/-!
# `weights/tail.py`: `tail_tests`, the pointwise test, conclusion 3

Page: `tail.md`, `tail_tests`, lines 372-409. The proof of `pointwise.Contract`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open scoped Classical

namespace weights.tail.tail_tests

namespace PW

/-! ### The two numbers outside the range monitor -/

lemma L0_low {q : Float64Val} {L : ℝ} (qf : q.IsFin) (close : |q.val - L ^ 2| ≤ 8 * u * L ^ 2) (L0 : 0 < L) :
    (2 : ℝ) ^ (-538 : ℤ) ≤ L := by
  have hu := small_u
  have hu0 := u_nonneg
  have L2 : 0 < L ^ 2 := pow_pos L0 2
  have c := abs_le.1 close
  have qpos : 0 < q.val := by
    have := mul_le_mul_of_nonneg_right (show 8 * u ≤ 1 / 2 by linarith) L2.le
    linarith [c.1]
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val qf)
  have n1 : (1 : ℝ) ≤ n := by
    have h : (0 : ℝ) < n := by
      by_contra d
      rw [not_lt] at d
      have := mul_nonpos_of_nonpos_of_nonneg d etaMin_nonneg
      linarith
    have h' : (0 : ℤ) < n := by exact_mod_cast h
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have q1 : etaMin ≤ q.val := by
    rw [hn]; exact le_mul_of_one_le_left etaMin_nonneg n1
  have q2 : q.val ≤ 2 * L ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 8 * u ≤ 1 by linarith) L2.le
    linarith [c.2]
  by_contra d
  rw [not_le] at d
  have d2 : L ^ 2 < ((2 : ℝ) ^ (-538 : ℤ)) ^ 2 := pow_lt_pow_left₀ d L0.le two_ne_zero
  have e : ((2 : ℝ) ^ (-538 : ℤ)) ^ 2 * 2 ≤ etaMin := by
    unfold etaMin
    rw [sq, ← zpow_add₀ (two_ne_zero' ℝ), ← zpow_add_one₀ (two_ne_zero' ℝ)]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  linarith

lemma far_facts (M : ArithModel) {s L H : Float64Val} (sf : s.IsFin) (s0 : 0 ≤ s.val) (s1 : s.val ≤ 1)
    (Lf : L.IsFin) (Llow : (2 : ℝ) ^ (-538 : ℤ) ≤ L.val) (Hf : H.IsFin) (H0 : 0 ≤ H.val) :
    (certificate_cells.far M s L H).IsFin ∧ 0 ≤ (certificate_cells.far M s L H).val ∧
    (certificate_cells.far M s L H).val ≤ 1 ∧
    ((2 : ℝ) ^ (-501 : ℤ) ≤ (certificate_cells.far M s L H).val →
      (certificate_cells.far M s L H).val ≤ max s.val ((1 + 4 * u) * (L.val / (3 / 2 * H.val + L.val)))) := by
  have hu := small_u
  have hu0 := u_nonneg
  have Lpos : 0 < L.val := lt_of_lt_of_le (zpow_pos two_pos _) Llow
  have th : (toFloat M (3 / 2)).IsFin ∧ (toFloat M (3 / 2)).val = 3 / 2 := lit_exact M threehalf_float
  have zf : float64Zero.IsFin := trivial
  -- the quotient `q` of the program
  set m := M.mul_rn (toFloat M (3 / 2)) H with hm
  set S := M.add_rn m L with hS
  have em : m = roundRNVal M.rn M.rn_mem (3 / 2 * H.val) := by
    rw [hm, mul_rn_finite M th.1 Hf, th.2]
  have x0 : 0 ≤ 3 / 2 * H.val := mul_nonneg (by norm_num) H0
  have top : ∀ x : ℝ, 0 ≤ x → ¬(roundRNVal M.rn M.rn_mem x).IsFin → roundRNVal M.rn M.rn_mem x = .posInf := by
    intro x hx h
    rw [roundRNVal_isFin_iff] at h
    unfold roundRNVal
    rw [dif_neg h, if_pos]
    refine lt_of_le_of_ne hx fun c => h ?_
    rw [← c, rn_zero, abs_zero]; exact omegaMax_nonneg
  have qfacts : (M.div_rn L S).IsFin ∧ 0 ≤ (M.div_rn L S).val ∧ (M.div_rn L S).val ≤ 1 ∧
      ((2 : ℝ) ^ (-501 : ℤ) ≤ (M.div_rn L S).val →
        (M.div_rn L S).val ≤ (1 + 4 * u) * (L.val / (3 / 2 * H.val + L.val))) := by
    have p501 : (0 : ℝ) < (2 : ℝ) ^ (-501 : ℤ) := zpow_pos two_pos _
    have inf : S = .posInf → (M.div_rn L S).IsFin ∧ 0 ≤ (M.div_rn L S).val ∧ (M.div_rn L S).val ≤ 1 ∧
        ((2 : ℝ) ^ (-501 : ℤ) ≤ (M.div_rn L S).val →
          (M.div_rn L S).val ≤ (1 + 4 * u) * (L.val / (3 / 2 * H.val + L.val))) := by
      intro e
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin Lf
      have d : M.div_rn L S = float64Zero := by rw [e, ey, M.div_rn_fin_posInf]; rfl
      rw [d, val_float64Zero]
      exact ⟨zf, le_rfl, zero_le_one, fun c => absurd (lt_of_lt_of_le p501 c) (lt_irrefl _)⟩
    by_cases mf : m.IsFin
    swap
    · refine inf ?_
      have e : m = .posInf := by rw [em] at mf ⊢; exact top _ x0 mf
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin Lf
      rw [hS, e, ey, M.add_rn_eq]; rfl
    have mv : m.val = M.rn (3 / 2 * H.val) := by rw [em] at mf ⊢; exact roundRNVal_val M mf
    have m0 : 0 ≤ m.val := by rw [mv]; exact rn_nonneg M x0
    have eS : S = roundRNVal M.rn M.rn_mem (m.val + L.val) := add_rn_finite M mf Lf
    by_cases Sf : S.IsFin
    swap
    · refine inf ?_
      rw [eS] at Sf ⊢
      exact top _ (add_nonneg m0 Lpos.le) Sf
    have Sv : S.val = M.rn (m.val + L.val) := by rw [eS] at Sf ⊢; exact roundRNVal_val M Sf
    have SL : L.val ≤ S.val := by
      rw [Sv]; exact le_rn_of_le M (isFloat64Unbounded_val Lf) (le_add_of_nonneg_left m0)
    have Spos : 0 < S.val := lt_of_lt_of_le Lpos SL
    have y0 : 0 ≤ L.val / S.val := div_nonneg Lpos.le Spos.le
    have y1 : L.val / S.val ≤ 1 := (div_le_one Spos).2 SL
    have r1 : M.rn (L.val / S.val) ≤ 1 := rn_le_of_le M isFloat64Unbounded_one y1
    have r0 : 0 ≤ M.rn (L.val / S.val) := rn_nonneg M y0
    have qe : M.div_rn L S = roundRNVal M.rn M.rn_mem (L.val / S.val) := div_rn_finite M Lf Sf Spos.ne'
    have qf : (M.div_rn L S).IsFin := by
      rw [qe, roundRNVal_isFin_iff, abs_of_nonneg r0]
      exact r1.trans one_le_omegaMax
    have qv : (M.div_rn L S).val = M.rn (L.val / S.val) := div_rn_val M Lf Sf qf
    refine ⟨qf, qv ▸ r0, qv ▸ r1, fun big => ?_⟩
    rw [qv] at big ⊢
    have tiny : IsFloat64 ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ L.val / S.val := by
      by_contra d
      rw [not_le] at d
      have h := rn_monotone M d.le
      rw [rn_of_unbounded M tiny.1] at h
      have l : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-501 : ℤ) := zpow_lt_zpow_right₀ one_lt_two (by norm_num)
      linarith
    have up := rn_up M normal
    have uL : (2 : ℝ) ^ (-1022 : ℤ) ≤ u * L.val := by
      have e : u = (2 : ℝ) ^ (-53 : ℤ) := u_eq
      have h := mul_le_mul_of_nonneg_left Llow (show (0 : ℝ) ≤ (2 : ℝ) ^ (-53 : ℤ) from (zpow_pos two_pos _).le)
      rw [← zpow_add₀ (two_ne_zero' ℝ), ← e] at h
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) h
    set D := 3 / 2 * H.val + L.val with hD
    have D0 : 0 < D := add_pos_of_nonneg_of_pos x0 Lpos
    have mlow := rn_low M x0
    rw [← mv] at mlow
    have num : (1 - u) * D ≤ m.val + L.val := by
      have h : (1 - u) * D = (1 - u) * (3 / 2 * H.val) + L.val - u * L.val := by rw [hD]; ring
      rw [h]; linarith
    have big2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ m.val + L.val := by
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-538 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      linarith
    have Slow : (1 - u) * ((1 - u) * D) ≤ S.val := by
      have h := (abs_le.1 (rn_rel_err_pos M big2)).1
      rw [← Sv] at h
      have h' := mul_le_mul_of_nonneg_left num (show 0 ≤ 1 - u from one_sub_u_nonneg)
      linarith
    have key : (1 + u) * (L.val / S.val) ≤ (1 + 4 * u) * (L.val / D) := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ Spos D0]
      have c : 1 + u ≤ (1 + 4 * u) * ((1 - u) * (1 - u)) := by
        have e : (1 + 4 * u) * ((1 - u) * (1 - u)) = 1 + 2 * u - 7 * (u * u) + 4 * (u * u * u) := by ring
        have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
        have u3 : 0 ≤ u * u * u := mul_nonneg (mul_nonneg hu0 hu0) hu0
        linarith
      have h1 := mul_le_mul_of_nonneg_right c (mul_nonneg Lpos.le D0.le)
      have h2 := mul_le_mul_of_nonneg_left Slow (mul_nonneg (show 0 ≤ 1 + 4 * u by linarith) Lpos.le)
      linarith
    exact up.trans key
  obtain ⟨qf, q0, q1, qb⟩ := qfacts
  have e : certificate_cells.far M s L H = pyMax s (M.div_rn L S) := rfl
  have pm := pyMax_val sf qf
  rw [e]
  refine ⟨pm.1, ?_, ?_, fun big => ?_⟩
  · rw [pm.2]; exact le_trans s0 (le_max_left _ _)
  · rw [pm.2]; exact max_le s1 q1
  · rw [pm.2] at big ⊢
    rcases le_total (M.div_rn L S).val s.val with c | c
    · rw [max_eq_left c]; exact le_max_left _ _
    · rw [max_eq_right c] at big ⊢
      exact (qb big).trans (le_max_right _ _)

/-- `lam` may underflow: the loss is absolute and tiny. -/
lemma lam_low (M : ArithModel) {t_lo h Lf : Float64Val} (ht : t_lo.IsFin ∧ 0 ≤ t_lo.val ∧ t_lo.val ≤ 1)
    (t1 : t_lo.val < 1) (hf : h.IsFin) (h0 : 0 ≤ h.val) (Lff : Lf.IsFin) (Llow : (2 : ℝ) ^ (-538 : ℤ) ≤ Lf.val)
    (fin : (TailEnclosures.area M (sOf M t_lo) h Lf).IsFin) :
    (1 - t_lo.val) * (1 - t_lo.val) * h.val / Lf.val
      ≤ (1 + 6 * u) * (TailEnclosures.area M (sOf M t_lo) h Lf).val + (2 : ℝ) ^ (-480 : ℤ) := by
  have hu := small_u
  have hu0 := u_nonneg
  have q0 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have Lpos : 0 < Lf.val := lt_of_lt_of_le (zpow_pos two_pos _) Llow
  obtain ⟨sf, sw, s0, -⟩ := sOf_facts M ht.1 ht.2.1 ht.2.2
  have sl := float_lt_one ht.1 t1
  set s := sOf M t_lo with hs
  set a := 1 - t_lo.val with ha
  have a0 : 0 ≤ a := by linarith [ht.2.2]
  have al : (1 - u) * a ≤ s.val := by
    have h := sw.1
    rwa [pow_one] at h
  set m1 := M.mul_rn s s with hm1
  set m2 := M.mul_rn m1 h with hm2
  have eq : TailEnclosures.area M s h Lf = M.div_rn m2 Lf := rfl
  rw [eq] at fin ⊢
  have f2 : m2.IsFin := div_rn_isFin_left M fin
  have f1 : m1.IsFin := (mul_rn_isFin_args M f2).1
  have v1 : m1.val = M.rn (s.val * s.val) := mul_rn_val M f1
  have v2 : m2.val = M.rn (m1.val * h.val) := mul_rn_val M f2
  have v3 : (M.div_rn m2 Lf).val = M.rn (m2.val / Lf.val) := div_rn_val M f2 Lff fin
  have slow : (2 : ℝ) ^ (-55 : ℤ) ≤ s.val := by
    refine le_trans ?_ al
    have h1 : (2 : ℝ) ^ (-55 : ℤ) ≤ (1 / 2) * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
    exact h1.trans (mul_le_mul (by linarith) sl (zpow_pos two_pos _).le q0)
  have ss : (2 : ℝ) ^ (-1022 : ℤ) ≤ s.val * s.val := by
    have h1 := mul_le_mul slow slow (zpow_pos two_pos _).le s0
    rw [← zpow_add₀ (two_ne_zero' ℝ)] at h1
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) h1
  have r1 : (1 - u) * (s.val * s.val) ≤ m1.val := by
    have h1 := (abs_le.1 (rn_rel_err_pos M ss)).1
    rw [← v1] at h1
    linarith
  have m10 : 0 ≤ m1.val := by rw [v1]; exact rn_nonneg M (mul_self_nonneg _)
  have c1 : (1 - u) * ((1 - u) * a * ((1 - u) * a)) ≤ m1.val :=
    (mul_le_mul_of_nonneg_left (mul_le_mul al al (mul_nonneg q0 a0) s0) q0).trans r1
  set e := (2 : ℝ) ^ (-1022 : ℤ) with he
  have e0 : 0 < e := zpow_pos two_pos _
  have r2 : (1 - u) * (m1.val * h.val) - e ≤ m2.val := by rw [v2]; exact rn_low M (mul_nonneg m10 h0)
  have m20 : 0 ≤ m2.val := by rw [v2]; exact rn_nonneg M (mul_nonneg m10 h0)
  have r3 : (1 - u) * (m2.val / Lf.val) - e ≤ (M.div_rn m2 Lf).val := by
    rw [v3]; exact rn_low M (div_nonneg m20 Lpos.le)
  set v := (M.div_rn m2 Lf).val with hv
  have v0 : 0 ≤ v := by rw [v3]; exact rn_nonneg M (div_nonneg m20 Lpos.le)
  set X := a * a * h.val / Lf.val with hX
  have X0 : 0 ≤ X := div_nonneg (mul_nonneg (mul_nonneg a0 a0) h0) Lpos.le
  have eL : e / Lf.val ≤ (2 : ℝ) ^ (-484 : ℤ) := by
    rw [div_le_iff₀ Lpos]
    have h1 := mul_le_mul_of_nonneg_left Llow (show (0 : ℝ) ≤ (2 : ℝ) ^ (-484 : ℤ) from (zpow_pos two_pos _).le)
    rw [← zpow_add₀ (two_ne_zero' ℝ)] at h1
    exact le_trans (by rw [he]; norm_num) h1
  have chain : (1 - u) ^ 5 * X ≤ v + (2 : ℝ) ^ (-483 : ℤ) := by
    have h2 : (1 - u) ^ 4 * (a * a) * h.val - e ≤ m2.val := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 h0) q0
      have e4 : (1 - u) * ((1 - u) * ((1 - u) * a * ((1 - u) * a)) * h.val) = (1 - u) ^ 4 * (a * a) * h.val := by
        ring
      rw [e4] at hh
      linarith
    have h3 : (1 - u) * (((1 - u) ^ 4 * (a * a) * h.val - e) / Lf.val) ≤ (1 - u) * (m2.val / Lf.val) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 Lpos.le) q0
    have e5 : (1 - u) * (((1 - u) ^ 4 * (a * a) * h.val - e) / Lf.val)
        = (1 - u) ^ 5 * X - (1 - u) * (e / Lf.val) := by
      rw [hX]; ring
    rw [e5] at h3
    have h4 : (1 - u) * (e / Lf.val) ≤ (2 : ℝ) ^ (-484 : ℤ) :=
      le_trans (mul_le_of_le_one_left (div_nonneg e0.le Lpos.le) (by linarith)) eL
    have h5 : e ≤ (2 : ℝ) ^ (-484 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h6 : (2 : ℝ) ^ (-483 : ℤ) = (2 : ℝ) ^ (-484 : ℤ) + (2 : ℝ) ^ (-484 : ℤ) := by
      rw [show (-483 : ℤ) = -484 + 1 by norm_num, zpow_add_one₀ (two_ne_zero' ℝ)]; ring
    rw [h6]; linarith
  have q5 : 1 - 5 * u ≤ (1 - u) ^ 5 := by simpa using q_bernoulli 5
  have h1 : (1 - 5 * u) * X ≤ v + (2 : ℝ) ^ (-483 : ℤ) :=
    (mul_le_mul_of_nonneg_right q5 X0).trans chain
  have p483 : (0 : ℝ) < (2 : ℝ) ^ (-483 : ℤ) := zpow_pos two_pos _
  have h2 : X ≤ (1 + 6 * u) * (v + (2 : ℝ) ^ (-483 : ℤ)) := by
    have c : 1 ≤ (1 + 6 * u) * (1 - 5 * u) := by
      have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
      have e6 : (1 + 6 * u) * (1 - 5 * u) = 1 + u - 30 * (u * u) := by ring
      linarith
    have a1 := le_mul_of_one_le_left X0 c
    have a2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 6 * u by linarith)
    linarith
  have h3 : (1 + 6 * u) * (2 : ℝ) ^ (-483 : ℤ) ≤ (2 : ℝ) ^ (-480 : ℤ) := by
    have c : 1 + 6 * u ≤ 8 := by linarith
    refine (mul_le_mul_of_nonneg_right c p483.le).trans (le_of_eq ?_)
    rw [show (-480 : ℤ) = -483 + 3 by norm_num, zpow_add₀ (two_ne_zero' ℝ)]
    norm_num
    ring
  linarith

/-! ### Counts of the terms -/

lemma pow9 : (1 - u) ^ 9 ≤ 1 - 8 * u ∧ (1 + 8 * u) * (1 - u) ^ 9 ≤ 1 := by
  have hu := small_u
  have hu0 := u_nonneg
  have q0 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have h1 : (1 - u) ^ 9 * (1 + u) ^ 9 ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ (mul_nonneg q0 (by linarith)) ?_
    nlinarith [mul_nonneg hu0 hu0]
  have h2 : 1 + 9 * u ≤ (1 + u) ^ 9 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) 9
    simpa using this
  have h3 : (1 - u) ^ 9 * (1 + 9 * u) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg q0 9)).trans h1
  have q9 : (0 : ℝ) ≤ (1 - u) ^ 9 := pow_nonneg q0 9
  constructor
  · have c : 1 ≤ (1 - 8 * u) * (1 + 9 * u) := by
      have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
      have e : (1 - 8 * u) * (1 + 9 * u) = 1 + u - 72 * (u * u) := by ring
      linarith
    exact le_of_mul_le_mul_right (h3.trans c) (by linarith)
  · have := mul_le_mul_of_nonneg_right (show 1 + 8 * u ≤ 1 + 9 * u by linarith) q9
    linarith

section G
variable {M : ArithModel} {c w0 : Float64Val} {I : Inp} {P : PIn} (O : Ok M c w0 I) (D : PData I P)
include O D

lemma sG : Gd M 1 (1 - I.t_lo.val) (.f (sOf M I.t_lo)) :=
  Gd.leaf (by linarith [O.ht.2.2]) fun _ => (sOf_facts M O.ht.1 O.ht.2.1 O.ht.2.2).2.1
lemma s2G : Gd M 1 (1 - I.t_up.val) (.f (sOf M I.t_up)) :=
  Gd.leaf (by linarith [O.htu.2.2]) fun _ => (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).2.1
lemma slo2G : Gd M 3 ((1 - I.t_up.val) * (1 - I.t_up.val)) (slo2E M I) := (s2G O D).mul (s2G O D)

lemma slo_zero (h : 1 - I.t_up.val = 0) : (sOf M I.t_up).val = 0 := by
  have w := (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).2.1
  have s0 := (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).2.2.1
  have h1 := w.2
  rw [h, pow_one] at h1
  exact le_antisymm (nonpos_of_mul_nonpos_left h1 one_sub_u_pos) s0

lemma s2_pos (h : (sOf M I.t_up).val ≠ 0) : 0 < 1 - I.t_up.val :=
  lt_of_le_of_ne (by linarith [O.htu.2.2]) fun c => h (slo_zero O D c.symm)

lemma Lsq_pos : 0 < I.L0 ^ 2 := pow_pos O.hL 2

lemma qpos : 0 < I.L0sq.val := by
  have hu := small_u
  have c := (abs_le.1 O.hq.2).1
  have L2 := Lsq_pos O D
  have := mul_le_mul_of_nonneg_right (show 8 * u ≤ 1 / 2 by linarith) L2.le
  linarith

lemma qG : Gd M 9 (I.L0 ^ 2) (.f I.L0sq) := by
  refine Gd.leaf (sq_nonneg _) fun _ => ?_
  have c := abs_le.1 O.hq.2
  have L2 := (Lsq_pos O D).le
  have q9 := pow9
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right q9.1 L2
    linarith [c.1]
  · have h1 : I.L0sq.val ≤ (1 + 8 * u) * I.L0 ^ 2 := by linarith [c.2]
    refine (mul_le_mul_of_nonneg_right h1 (q_pos 9).le).trans ?_
    have h := mul_le_mul_of_nonneg_right q9.2 L2
    linarith

lemma tqG : Gd M 3 (I.t_up.val * P.Q_up.val * (I.t_up.val * P.Q_up.val)) (tqE I P) :=
  ((Gd.exact O.htu.2.1).mul (Gd.exact D.Q_up.2)).mul ((Gd.exact O.htu.2.1).mul (Gd.exact D.Q_up.2))

/-- A gain as it is held; 0 if the square of `t_up Q_up` overflows. -/
noncomputable def gain (M : ArithModel) (I : Inp) (P : PIn) (K : ℕ) : ℝ :=
  if ((tqE I P).ev M).IsFin then (K : ℝ) ^ 2 / (I.t_up.val * P.Q_up.val * (I.t_up.val * P.Q_up.val)) else 0

lemma gainG (K : ℕ) : Gd M 5 (gain M I P K) (gE M I P K) := by
  have K2 : (K : ℝ) ^ 2 = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ (K : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos K with h | h
    · left; rw [h]; simp
    · right
      have h1 : (1 : ℝ) ≤ K := by exact_mod_cast h
      exact le_trans (zpow_le_one_of_nonpos₀ one_le_two (by norm_num)) (one_le_pow₀ h1)
  have tu := O.htu.2.1
  have Qu := D.Q_up.2
  refine ⟨?_, fun kept fin => ?_⟩
  · unfold gain
    split_ifs
    exacts [div_nonneg (sq_nonneg _) (mul_self_nonneg _), le_rfl]
  have numf : (lit M ((K : ℝ) ^ 2)).IsFin := div_rn_isFin_left M (a := lit M ((K : ℝ) ^ 2)) (b := (tqE I P).ev M) fin
  unfold gain
  by_cases h : ((tqE I P).ev M).IsFin
  · rw [if_pos h]
    have pos : 0 < I.t_up.val * P.Q_up.val := by
      refine lt_of_le_of_ne (mul_nonneg tu Qu) fun cc => ?_
      have w := ((tqG O D).2 kept.2.1 h)
      have z : ((tqE I P).ev M).val = 0 := by
        have h1 := w.2
        rw [← cc, zero_mul] at h1
        exact le_antisymm (nonpos_of_mul_nonpos_left h1 (q_pos 3)) (w.nonneg (mul_self_nonneg _))
      exact div_rn_ne_zero M numf h fin z
    exact (((gd_lit M K2).div (tqG O D) (mul_pos pos pos) h).2 kept fin)
  · rw [if_neg h]
    have z : ((gE M I P K).ev M).val = 0 := div_nonfin M numf h
    rw [z]
    exact ⟨by simp, by simp⟩

noncomputable def p1 (I : Inp) (P : PIn) : ℝ :=
  if I.t_lo.val = 0 then P.g.val / (1 - I.t_up.val)
  else (1 - I.t_lo.val) * (1 - I.t_lo.val) * P.Pn.val * (1 / I.t_lo.val) / I.L0 ^ 2

noncomputable def p2 (I : Inp) (P : PIn) : ℝ :=
  if I.t_lo.val = 0 then P.g.val * I.L0 ^ 2 / ((1 - I.t_up.val) * (1 - I.t_up.val))
  else (1 - I.t_lo.val) * P.Pn.val * (1 / I.t_lo.val)

lemma invG (h : I.t_lo.val ≠ 0) : Gd M 1 (1 / I.t_lo.val) (.f (invD M I)) := by
  have t0 : 0 < I.t_lo.val := lt_of_le_of_ne O.ht.2.1 (Ne.symm h)
  have e : invD M I = invT M I.t_lo := if_neg h
  rw [e]
  exact Gd.leaf (one_div_nonneg.2 t0.le) fun f => invT_within M O.ht.1 t0 O.ht.2.2 f

lemma p1_nonneg : 0 ≤ p1 I P := by
  have := D.g.2
  have := D.Pn.2
  have := O.ht.2.1
  have s2 : 0 ≤ 1 - I.t_up.val := by linarith [O.htu.2.2]
  have s1 : 0 ≤ 1 - I.t_lo.val := by linarith [O.ht.2.2]
  unfold p1
  split_ifs
  · exact div_nonneg D.g.2 s2
  · exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg s1 s1) D.Pn.2) (one_div_nonneg.2 O.ht.2.1)) (sq_nonneg _)

lemma p2_nonneg : 0 ≤ p2 I P := by
  have s1 : 0 ≤ 1 - I.t_lo.val := by linarith [O.ht.2.2]
  unfold p2
  split_ifs
  · exact div_nonneg (mul_nonneg D.g.2 (sq_nonneg _)) (mul_self_nonneg _)
  · exact mul_nonneg (mul_nonneg s1 D.Pn.2) (one_div_nonneg.2 O.ht.2.1)

lemma gradpG : Gd M 16 (p1 I P) (gradpE M I P) := by
  refine ⟨p1_nonneg O D, fun kept fin => ?_⟩
  unfold p1
  unfold gradpE at kept fin ⊢
  by_cases h : I.t_lo.val = 0
  · simp only [if_pos h] at kept fin ⊢
    have slof := (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).1
    have gf : P.g.IsFin := D.g.1
    have ne := div_rn_ne_zero M gf slof fin
    exact ((((Gd.exact D.g.2).div (s2G O D) (s2_pos O D ne) slof).mono (show 0 + 1 + 1 ≤ 16 by norm_num)).2 kept fin)
  · simp only [if_neg h] at kept fin ⊢
    exact ((((((sG O D).mul (sG O D)).mul (Gd.exact D.Pn.2)).mul (invG O D h)).div (qG O D) (Lsq_pos O D)
      O.hq.1).mono (by norm_num)).2 kept fin

lemma gpsG : Gd M 14 (p2 I P) (gpsE M I P) := by
  refine ⟨p2_nonneg O D, fun kept fin => ?_⟩
  unfold p2
  unfold gpsE scaledE at kept fin ⊢
  by_cases h : I.t_lo.val = 0
  · simp only [h, decide_true, if_true] at kept fin ⊢
    have slof := (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).1
    have df : ((FE.mul (.f (sOf M I.t_up)) (.f (sOf M I.t_up))).ev M).IsFin := by
      have e : (FE.mul (.f (sOf M I.t_up)) (.f (sOf M I.t_up))).ev M
          = roundRNVal M.rn M.rn_mem ((sOf M I.t_up).val * (sOf M I.t_up).val) := mul_rn_finite M slof slof
      have s := sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2
      have le : (sOf M I.t_up).val * (sOf M I.t_up).val ≤ 1 := mul_le_one₀ s.2.2.2 s.2.2.1 s.2.2.2
      have r0 := rn_nonneg M (mul_self_nonneg (sOf M I.t_up).val)
      rw [e, roundRNVal_isFin_iff, abs_of_nonneg r0]
      exact (rn_le_of_le M isFloat64Unbounded_one le).trans one_le_omegaMax
    have nf := div_rn_isFin_left M fin
    have ne := div_rn_ne_zero M nf df fin
    have s0 : (sOf M I.t_up).val ≠ 0 := by
      intro c
      apply ne
      have e : ((FE.mul (.f (sOf M I.t_up)) (.f (sOf M I.t_up))).ev M).val
          = M.rn ((sOf M I.t_up).val * (sOf M I.t_up).val) := mul_rn_val M df
      rw [e, c, mul_zero, rn_zero]
    have s2 := s2_pos O D s0
    exact ((((Gd.exact D.g.2).mul (qG O D)).div (slo2G O D) (mul_pos s2 s2) df).mono (by norm_num)).2 kept fin
  · simp only [h, decide_false, if_false, Bool.false_eq_true] at kept fin ⊢
    exact ((((sG O D).mul (Gd.exact D.Pn.2)).mul (invG O D h)).mono (by norm_num)).2 kept fin

lemma halfG : Gd M 1 (1 / 2 * P.kappa.val) (halfE M P) := by
  have h := lit_exact M half_float
  have k0 : 0 ≤ P.kappa.val := le_trans (Real.sqrt_nonneg _) D.kappa.2
  have g := (Gd.exact (M := M) (x := lit M (1 / 2)) (by rw [h.2]; norm_num)).mul (Gd.exact (M := M) k0)
  rw [h.2] at g
  exact g

lemma innG : Gd M 19 (1 / 2 * P.kappa.val * p1 I P * P.ell_hi.val) (innE M I P) :=
  ((halfG O D).mul (gradpG O D)).mul (Gd.exact D.ell.1.2)

lemma outG : Gd M 19 (1 / 2 * P.kappa.val * (1 - I.t_lo.val) * p2 I P / P.ell_lo.val) (outE M I P) := by
  refine ⟨?_, fun kept fin => ?_⟩
  · have k0 : 0 ≤ P.kappa.val := le_trans (Real.sqrt_nonneg _) D.kappa.2
    have s1 : 0 ≤ 1 - I.t_lo.val := by linarith [O.ht.2.2]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) k0) s1) (p2_nonneg O D)) D.ell.2.2.le
  exact ((((halfG O D).mul (sG O D)).mul (gpsG O D)).div (Gd.exact D.ell.2.2.le) D.ell.2.2 D.ell.2.1).2 kept fin

lemma w_nonneg : 0 ≤ (1 - I.t_lo.val) * (1 - I.t_lo.val) * P.P0.val * (1 / I.t_lo.val) / I.L0 := by
  have s1 : 0 ≤ 1 - I.t_lo.val := by linarith [O.ht.2.2]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg s1 s1) D.P0.2) (one_div_nonneg.2 O.ht.2.1)) O.hL.le

noncomputable def W (I : Inp) (P : PIn) : ℝ :=
  if I.t_lo.val = 0 then P.g.val * P.g.val * I.L0 ^ 2 / ((1 - I.t_up.val) * (1 - I.t_up.val))
  else (1 - I.t_lo.val) * (1 - I.t_lo.val) * P.P0.val * (1 / I.t_lo.val) / I.L0 *
    ((1 - I.t_lo.val) * (1 - I.t_lo.val) * P.P0.val * (1 / I.t_lo.val) / I.L0)

lemma crG : Gd M 17 (P.kappa.val * P.kappa.val * W I P) (crE M I P) := by
  have k0 : 0 ≤ P.kappa.val := le_trans (Real.sqrt_nonneg _) D.kappa.2
  have W0 : 0 ≤ W I P := by
    unfold W
    split_ifs
    · exact div_nonneg (mul_nonneg (mul_self_nonneg _) (sq_nonneg _)) (mul_self_nonneg _)
    · exact mul_self_nonneg _
  refine ⟨mul_nonneg (mul_self_nonneg _) W0, fun kept fin => ?_⟩
  unfold W
  unfold crE at kept fin ⊢
  have kk := (Gd.exact (M := M) k0).mul (Gd.exact (M := M) k0)
  by_cases h : I.t_lo.val = 0
  · simp only [if_pos h] at kept fin ⊢
    have qf := (mul_rn_isFin_args M (a := (FE.mul (.f P.kappa) (.f P.kappa)).ev M)
      (b := (FE.div (.mul (.mul (.f P.g) (.f P.g)) (.f I.L0sq)) (slo2E M I)).ev M) fin).2
    have nf := div_rn_isFin_left M (a := (FE.mul (.mul (.f P.g) (.f P.g)) (.f I.L0sq)).ev M)
      (b := (slo2E M I).ev M) qf
    have slof := (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).1
    have df : ((slo2E M I).ev M).IsFin := by
      have s := sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2
      have e : (slo2E M I).ev M
          = roundRNVal M.rn M.rn_mem ((sOf M I.t_up).val * (sOf M I.t_up).val) := mul_rn_finite M slof slof
      have le : (sOf M I.t_up).val * (sOf M I.t_up).val ≤ 1 := mul_le_one₀ s.2.2.2 s.2.2.1 s.2.2.2
      have r0 := rn_nonneg M (mul_self_nonneg (sOf M I.t_up).val)
      rw [e, roundRNVal_isFin_iff, abs_of_nonneg r0]
      exact (rn_le_of_le M isFloat64Unbounded_one le).trans one_le_omegaMax
    have ne := div_rn_ne_zero M nf df qf
    have s0 : (sOf M I.t_up).val ≠ 0 := by
      intro c
      apply ne
      have e : ((slo2E M I).ev M).val = M.rn ((sOf M I.t_up).val * (sOf M I.t_up).val) := mul_rn_val M df
      rw [e, c, mul_zero, rn_zero]
    have s2 := s2_pos O D s0
    exact (((kk.mul ((((Gd.exact D.g.2).mul (Gd.exact D.g.2)).mul (qG O D)).div (slo2G O D) (mul_pos s2 s2)
      df)).mono (by norm_num)).2 kept fin)
  · simp only [if_neg h] at kept fin ⊢
    have Lfpos : 0 < P.Lf.val := by rw [D.Lf.2]; exact O.hL
    have wG : Gd M 7 ((1 - I.t_lo.val) * (1 - I.t_lo.val) * P.P0.val * (1 / I.t_lo.val) / I.L0) (wE M I P) := by
      have g := ((((sG O D).mul (sG O D)).mul (Gd.exact D.P0.2)).mul (invG O D h)).div
        (Gd.exact Lfpos.le) Lfpos D.Lf.1
      rw [D.Lf.2] at g
      exact g.mono (by norm_num)
    exact (((kk.mul (wG.mul wG)).mono (by norm_num)).2 kept fin)

/-! ### The charge -/

/-- The charge term as it is held. -/
noncomputable def chX (M : ArithModel) (I : Inp) (P : PIn) : ℝ :=
  if 0 < P.ch2.val then P.ch2.val * I.L0 ^ 2 / ((farD M I P).val * (farD M I P).val) else 0

lemma farD_facts : (farD M I P).IsFin ∧ 0 ≤ (farD M I P).val ∧ (farD M I P).val ≤ 1 ∧
    ((2 : ℝ) ^ (-501 : ℤ) ≤ (farD M I P).val →
      (farD M I P).val ≤ max (sOf M I.t_up).val ((1 + 4 * u) * (I.L0 / (3 / 2 * P.H.val + I.L0)))) := by
  have s := sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2
  have low := L0_low O.hq.1 O.hq.2 O.hL
  rw [← D.Lf.2] at low
  have h := far_facts M s.1 s.2.2.1 s.2.2.2 D.Lf.1 low D.H.1 D.H.2
  rwa [D.Lf.2] at h

lemma far_square : (M.mul_rn (farD M I P) (farD M I P)).IsFin := by
  have f := farD_facts (M := M) O D
  have r0 := rn_nonneg M (mul_self_nonneg (farD M I P).val)
  rw [mul_rn_finite M f.1 f.1, roundRNVal_isFin_iff, abs_of_nonneg r0]
  exact (rn_le_of_le M isFloat64Unbounded_one (mul_le_one₀ f.2.2.1 f.2.1 f.2.2.1)).trans one_le_omegaMax

/-- If the charge is used and finite, `far` is not 0. -/
lemma far_ne (h : 0 < P.ch2.val) (fin : ((chE M I P).ev M).IsFin) : (farD M I P).val ≠ 0 := by
  unfold chE at fin
  rw [if_pos h] at fin
  have nf := div_rn_isFin_left M (a := (FE.mul (.f P.ch2) (.f I.L0sq)).ev M)
    (b := (FE.mul (.f (farD M I P)) (.f (farD M I P))).ev M) fin
  have df : (M.mul_rn (farD M I P) (farD M I P)).IsFin := far_square O D
  have ne : (M.mul_rn (farD M I P) (farD M I P)).val ≠ 0 := div_rn_ne_zero M nf df fin
  intro c
  apply ne
  rw [mul_rn_val M df, c, mul_zero, rn_zero]

lemma chG : Gd M 12 (chX M I P) (chE M I P) := by
  have c0 := D.ch.2.2.2
  refine ⟨?_, fun kept fin => ?_⟩
  · unfold chX
    split_ifs
    exacts [div_nonneg (mul_nonneg c0 (sq_nonneg _)) (mul_self_nonneg _), le_rfl]
  unfold chX
  by_cases h : 0 < P.ch2.val
  · have ne := far_ne O D h fin
    have pos : 0 < (farD M I P).val := lt_of_le_of_ne (farD_facts (M := M) O D).2.1 ne.symm
    rw [if_pos h]
    unfold chE at kept fin ⊢
    rw [if_pos h] at kept fin ⊢
    have df : ((FE.mul (.f (farD M I P)) (.f (farD M I P))).ev M).IsFin := far_square O D
    exact ((((Gd.exact c0).mul (qG O D)).div ((Gd.exact (farD_facts (M := M) O D).2.1).mul
      (Gd.exact (farD_facts (M := M) O D).2.1)) (mul_pos pos pos) df).mono (by norm_num)).2 kept fin
  · rw [if_neg h]
    have e : ((chE M I P).ev M).val = 0 := by
      unfold chE
      rw [if_neg h]; exact val_float64Zero
    rw [e]
    exact ⟨by simp, by simp⟩

/-- The exact charge is below the held one, up to `13u`. -/
lemma charge_le (chk : (chE M I P).Kept M) (chf : ((chE M I P).ev M).IsFin) {s ch2 : ℝ} (s0 : 0 < s)
    (s2 : 1 - I.t_up.val ≤ s) (c20 : 0 ≤ ch2) (c2U : ch2 ≤ P.ch2.val)
    (axis : ch2 = 0 ∨ I.L0 / (3 / 2 * P.H.val + I.L0) ≤ s) :
    I.L0 ^ 2 / s ^ 2 * ch2 ≤ (1 + 13 * u) * chX M I P := by
  have hu := small_u
  have hu0 := u_nonneg
  have X0 := (chG (M := M) O D).1
  rcases eq_or_lt_of_le c20 with c | c
  · rw [← c, mul_zero]; exact mul_nonneg (by linarith) X0
  have P2 : 0 < P.ch2.val := lt_of_lt_of_le c c2U
  have far := farD_facts (M := M) O D
  have ne := far_ne O D P2 chf
  have pos : 0 < (farD M I P).val := lt_of_le_of_ne far.2.1 ne.symm
  have big : (2 : ℝ) ^ (-501 : ℤ) ≤ (farD M I P).val := by
    by_contra d
    rw [not_le] at d
    unfold chE at chk
    rw [if_pos P2] at chk
    have q : Monitor.small ((farD M I P).val * (farD M I P).val) (M.mul_rn (farD M I P) (farD M I P)) = false :=
      chk.2.1.2.2
    rw [Monitor.small_eq_false] at q
    have df := far_square (M := M) O D
    have lt : (farD M I P).val * (farD M I P).val ≤ (2 : ℝ) ^ (-1002 : ℤ) := by
      have h := mul_le_mul d.le d.le far.2.1 (zpow_pos two_pos _).le
      rwa [← zpow_add₀ (two_ne_zero' ℝ), show (-501 : ℤ) + -501 = -1002 by norm_num] at h
    have un : IsFloat64 ((2 : ℝ) ^ (-1002 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have r := rn_monotone M lt
    rw [rn_of_unbounded M un.1] at r
    have v : |(M.mul_rn (farD M I P) (farD M I P)).val| < (2 : ℝ) ^ (-1000 : ℤ) := by
      rw [mul_rn_val M df, abs_of_nonneg (rn_nonneg M (mul_self_nonneg _))]
      exact lt_of_le_of_lt r (zpow_lt_zpow_right₀ one_lt_two (by norm_num))
    exact (mul_pos pos pos).ne' (q df v)
  have ax : I.L0 / (3 / 2 * P.H.val + I.L0) ≤ s := by
    rcases axis with a | a
    · exact absurd a c.ne'
    · exact a
  have slo : (sOf M I.t_up).val ≤ (1 + 4 * u) * s := by
    have w := (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).2.1
    have h := w.le (by linarith [O.htu.2.2]) (by norm_num)
    refine h.trans (mul_le_mul (by push_cast; linarith) s2 (by linarith [O.htu.2.2]) (by linarith))
  have fle : (farD M I P).val ≤ (1 + 4 * u) * s :=
    (far.2.2.2 big).trans (max_le slo (mul_le_mul_of_nonneg_left ax (by linarith)))
  unfold chX
  rw [if_pos P2]
  have sq : (farD M I P).val * (farD M I P).val ≤ (1 + 13 * u) * s ^ 2 := by
    have h := mul_le_mul fle fle far.2.1 (mul_nonneg (by linarith) s0.le)
    have c3 : (1 + 4 * u) * (1 + 4 * u) ≤ 1 + 13 * u := by
      have uu : u * u ≤ u * (1 / 100000000) := mul_le_mul_of_nonneg_left hu hu0
      have e : (1 + 4 * u) * (1 + 4 * u) = 1 + 8 * u + 16 * (u * u) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right c3 (sq_nonneg s)
    have e : (1 + 4 * u) * s * ((1 + 4 * u) * s) = (1 + 4 * u) * (1 + 4 * u) * s ^ 2 := by ring
    linarith
  have L2 := sq_nonneg I.L0
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ (pow_pos s0 2) (mul_pos pos pos)]
  have h := mul_le_mul_of_nonneg_left sq (mul_nonneg L2 c.le)
  have h2 := mul_le_mul_of_nonneg_left c2U (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 + 13 * u by linarith) L2)
    (sq_nonneg s))
  linarith

/-! ### The gains -/

omit O D in
lemma gain_le (M : ArithModel) {I : Inp} {P : PIn} {t Q : ℝ} {k j : ℕ} (j1 : 1 ≤ j) (t0 : 0 ≤ t)
    (tu : t ≤ I.t_up.val) (Q0 : 0 ≤ Q) (QQ : Q ≤ P.Q_up.val) (axis : (0 < t ∧ 0 < Q) ∨ k ≤ 1) (kk : P.k ≤ k) :
    gain M I P (P.k - j) ≤ ((k - j : ℕ) : ℝ) ^ 2 / (t * Q) ^ 2 := by
  have R0 : (0 : ℝ) ≤ ((k - j : ℕ) : ℝ) ^ 2 / (t * Q) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold gain
  split_ifs
  swap
  · exact R0
  rcases axis with ⟨a, b⟩ | a
  swap
  · have z : P.k - j = 0 := by omega
    rw [z]
    simpa using R0
  have p : 0 < t * Q := mul_pos a b
  have le : t * Q ≤ I.t_up.val * P.Q_up.val := mul_le_mul tu QQ Q0 (le_trans t0 tu)
  rw [← sq (I.t_up.val * P.Q_up.val)]
  refine div_le_div₀ (sq_nonneg _) ?_ (pow_pos p 2) (pow_le_pow_left₀ p.le le 2)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le_sub_right kk j) 2

omit O D in
lemma over_rQ {L0 t s Q K : ℝ} (L : L0 ≠ 0) (s0 : s ≠ 0) :
    K / (L0 * t / s * Q) ^ 2 = K / (t * Q) ^ 2 * (s * s) / L0 ^ 2 := by
  by_cases h : t * Q = 0
  · have e : L0 * t / s * Q = 0 := by
      have : L0 * t / s * Q = L0 / s * (t * Q) := by ring
      rw [this, h, mul_zero]
    rw [e, h]; simp
  have t0 : t ≠ 0 := left_ne_zero_of_mul h
  have Q0 : Q ≠ 0 := right_ne_zero_of_mul h
  field_simp

omit O D in
lemma gain_r (M : ArithModel) {I : Inp} {P : PIn} {t Q L0 : ℝ} {k j : ℕ} (j1 : 1 ≤ j) (t0 : 0 ≤ t)
    (tu : t ≤ I.t_up.val) (t1 : t < 1) (tu1 : I.t_up.val ≤ 1) (L : 0 < L0) (Q0 : 0 ≤ Q) (QQ : Q ≤ P.Q_up.val)
    (axis : (0 < t ∧ 0 < Q) ∨ k ≤ 1) (kk : P.k ≤ k) (g0 : 0 ≤ gain M I P (P.k - j)) :
    gain M I P (P.k - j) * ((1 - I.t_up.val) * (1 - I.t_up.val)) / L0 ^ 2
      ≤ ((k - j : ℕ) : ℝ) ^ 2 / (L0 * t / (1 - t) * Q) ^ 2 := by
  have s0 : 0 < 1 - t := by linarith
  have s2 : 0 ≤ 1 - I.t_up.val := by linarith
  have le : 1 - I.t_up.val ≤ 1 - t := by linarith
  rw [over_rQ L.ne' s0.ne']
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul (gain_le M j1 t0 tu Q0 QQ axis kk) (mul_le_mul le le s2 s0.le) (mul_nonneg s2 s2)
    (div_nonneg (sq_nonneg _) (sq_nonneg _))

end G

end PW

open private fadd fsub fmul from Audit.weights.tail

open PW in
/-- **Conclusion 3 of `tail_tests`**, the pointwise test. -/
theorem pointwise.contract : pointwise.Contract := by
  intro M c w0 hc hw I P O D passed
  have hu := small_u
  have hu0 := u_nonneg
  obtain ⟨margin0, share, shf, shs, -, H⟩ := passed
  have H' : (AptE M c w0 I P).Kept M ∧ (AsE M c w0 I P share).Kept M ∧ (BsE M c w0 I P share).Kept M ∧
      (FE.div (BsE M c w0 I P share) (.f I.L0sq)).Kept M ∧ (crE M I P).Kept M ∧
      (quE M (AsE M c w0 I P share) (BsE M c w0 I P share) (crE M I P)).Kept M ∧
      ((AsE M c w0 I P share).ev M).IsFin ∧ ((BsE M c w0 I P share).ev M).IsFin ∧ ((crE M I P).ev M).IsFin ∧
      (cand M ⟨AptE M c w0 I P, AsE M c w0 I P share, BsE M c w0 I P share,
        .div (BsE M c w0 I P share) (.f I.L0sq), crE M I P,
        quE M (AsE M c w0 I P share) (BsE M c w0 I P share) (crE M I P)⟩).IsFin ∧
      0 ≤ (cand M ⟨AptE M c w0 I P, AsE M c w0 I P share, BsE M c w0 I P share,
        .div (BsE M c w0 I P share) (.f I.L0sq), crE M I P,
        quE M (AsE M c w0 I P share) (BsE M c w0 I P share) (crE M I P)⟩).val ∧
      ((quE M (AsE M c w0 I P share) (BsE M c w0 I P share) (crE M I P)).ev M).IsFin := H
  clear H
  obtain ⟨kApt, kAs, kBs, -, kcr, kq, fAs, fBs, fcr, fcand, cand0, fq⟩ := H'
  obtain ⟨A0, B0, X4⟩ := step3 M (Apt := AptE M c w0 I P) O.hq.1 (qpos O D) (crG O D) fcand cand0 fAs fBs fcr kcr
    kq fq
  -- finiteness
  have a3 := fsub M fAs
  have a2 := fsub M a3.1
  have a1 := fsub M a2.1
  have totAf := (fmul M a3.2).2
  have t6 := fadd M totAf
  have t5 := fadd M t6.1
  have t4 := fadd M t5.1
  have t3 := fadd M t4.1
  have t2 := fadd M t3.1
  have innf := t2.2
  have T2f := (fmul M t4.2).2
  have u3 := fadd M T2f
  have u2 := fadd M u3.1
  have u1 := fadd M u2.1
  have lamf : (lamD M I P).IsFin := u1.2
  have termf := u2.2
  have b3 := fsub M fBs
  have b2 := fsub M b3.1
  have b1 := fadd M b2.1
  have totBf := (fmul M b3.2).2
  have v3 := fadd M totBf
  have v2 := fadd M v3.1
  have chf := v2.2
  -- the monitor
  have kb0 : (b0E M c w0 I P share).Kept M := kAs.1.1.2
  have ktotA : (totAE M c w0 I P share).Kept M := kAs.2.2.1
  have kterm : (termE M c w0 I P).Kept M := ktotA.1.1.2.2.1.1.2
  have kBpt : (BptE M c w0 I P).Kept M := kBs.1.1.1
  have kbg : (FE.mul (b0E M c w0 I P share) (gE M I P (P.k - 1))).Kept M := kBs.1.1.2
  have ktotB : (totBE M c w0 I P share).Kept M := kBs.2.2.1
  have chk : (chE M I P).Kept M := ktotB.1.2
  -- the held numbers
  have Lpos := O.hL
  have Lfpos : 0 < P.Lf.val := by rw [D.Lf.2]; exact O.hL
  have s0 := sOf_facts M O.ht.1 O.ht.2.1 O.ht.2.2
  have lam0 : 0 ≤ (lamD M I P).val := by
    have e : lamD M I P = M.div_rn (M.mul_rn (M.mul_rn (sOf M I.t_lo) (sOf M I.t_lo)) P.lam_sup) P.Lf := rfl
    have f := lamf
    rw [e] at f ⊢
    have nf := div_rn_isFin_left M f
    rw [div_rn_val M nf D.Lf.1 f]
    exact rn_nonneg M (div_nonneg (mul_nn M (mul_nn M s0.2.2.1 s0.2.2.1) D.lam.2) Lfpos.le)
  have mgv : (max0 (coeffs M c w0 I).margin).val = (coeffs M c w0 I).margin.val :=
    (max0_val O.fmargin).2.trans (max_eq_left margin0)
  have hv : (max0 (coeffs M c w0 I).h).val = max (coeffs M c w0 I).h.val 0 := (max0_val O.fh).2
  have mg0 : 0 ≤ (max0 (coeffs M c w0 I).margin).val := by rw [mgv]; exact margin0
  have hv0 : 0 ≤ (max0 (coeffs M c w0 I).h).val := by rw [hv]; exact le_max_right _ _
  have termG : Gd M 20 ((max0 (coeffs M c w0 I).margin).val * gain M I P (P.k - 1) *
      ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2) (termE M c w0 I P) :=
    ((((Gd.exact mg0).mul (gainG O D (P.k - 1))).mul (slo2G O D)).div (qG O D) (Lsq_pos O D) O.hq.1).mono
      (by norm_num)
  have thG : Gd M 20 ((max0 (coeffs M c w0 I).h).val * gain M I P (P.k - 2) *
      ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2) (thE M c w0 I P) :=
    ((((Gd.exact hv0).mul (gainG O D (P.k - 2))).mul (slo2G O D)).div (qG O D) (Lsq_pos O D) O.hq.1).mono
      (by norm_num)
  have term0 : 0 ≤ ((termE M c w0 I P).ev M).val := (termG.2 kterm termf).nonneg termG.1
  have AoF : ((AoE M c w0 I P).ev M).IsFin :=
    aomega_fin M (y := (coeffs M c w0 I).a_omega) (l := lamD M I P) (t := (termE M c w0 I P).ev M) (c := P.ch0)
      O.fomega lamf termf D.ch.1.1 lam0 term0 D.ch.1.2 T2f
  have Apt0 : 0 ≤ (max0 ((AptE M c w0 I P).ev M)).val := by
    rw [(max0_val a1.1).2]; exact le_max_right _ _
  have share0 : 0 ≤ share.val := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at shs
    rcases shs with h | h | h | h | h <;> rw [h] <;> norm_num
  have sig0 : 0 ≤ ((b0E M c w0 I P share).ev M).val := mul_nn M share0 Apt0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ((b0E M c w0 I P share).ev M).val := ⟨_, rfl⟩
  rw [← hσ] at sig0
  have b0G : Gd M 0 σ (b0E M c w0 I P share) := by
    rw [hσ]; exact gd_self M (hσ ▸ sig0)
  have lamG : Gd M 0 (lamD M I P).val (.f (lamD M I P)) := Gd.exact lam0
  have ch0G : Gd M 0 P.ch0.val (.f P.ch0) := Gd.exact D.ch.1.2
  have ch1G : Gd M 0 P.ch1.val (.f P.ch1) := Gd.exact D.ch.2.1.2
  have twoG : Gd M 0 2 (.f float64Two) := Gd.exact (M := M) (x := float64Two) (by rw [val_float64Two]; norm_num)
  have inn := innG (M := M) O D
  have out := outG (M := M) O D
  have chg := chG (M := M) O D
  -- the two sums with signs
  have AoS := (((Sg.float (M := M) (coeffs M c w0 I).a_omega).sub (Sg.ofGd lamG)).add (Sg.ofGd termG)).sub
    (Sg.ofGd ch0G)
  have DAS := (((((Sg.float (M := M) (coeffs M c w0 I).a_s).sub (Sg.ofGd inn)).sub (Sg.ofGd ch1G)).add
    (AoS.twoMin0 AoF)).add (Sg.ofGd thG)).sub (Sg.ofGd b0G)
  have DBS := (((Sg.float (M := M) (coeffs M c w0 I).B).sub (Sg.ofGd out)).sub (Sg.ofGd chg)).add
    (Sg.ofGd (b0G.mul (gainG O D (P.k - 1))))
  have totA := (((((gd_abs M (coeffs M c w0 I).a_s).add inn).add ch1G).add (twoG.mul ((((gd_abs M
    (coeffs M c w0 I).a_omega).add lamG).add termG).add ch0G))).add thG).add b0G
  have totB := (((gd_abs M (coeffs M c w0 I).B).add out).add chg).add (b0G.mul (gainG O D (P.k - 1)))
  have c13G : Gd M 1 (1 / 10 ^ 13) (c13E M) := gd_lit M (Or.inr (by
    rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
      (by norm_num : 13 ≤ 100)) (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 2 ^ 4) 100)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num))))))
  have EA := c13G.mul totA
  have EB := c13G.mul totB
  have EAw := ((EA.mono (k := 30) (by decide)).2 kAs.2 a3.2).ge EA.1
  have EBw := ((EB.mono (k := 30) (by decide)).2 kBs.2 b3.2).ge EB.1
  have gA := gain (M := M) I P (P.k - 1)
  -- names for the exact values of the held formulas
  obtain ⟨In, hIn⟩ : ∃ x : ℝ, x = 1 / 2 * P.kappa.val * p1 I P * P.ell_hi.val := ⟨_, rfl⟩
  obtain ⟨Oe, hOe⟩ : ∃ x : ℝ, x = 1 / 2 * P.kappa.val * (1 - I.t_lo.val) * p2 I P / P.ell_lo.val := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ x : ℝ, x = (max0 (coeffs M c w0 I).margin).val * gain M I P (P.k - 1) *
      ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨th', hth⟩ : ∃ x : ℝ, x = (max0 (coeffs M c w0 I).h).val * gain M I P (P.k - 2) *
      ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ x : ℝ, x = chX M I P := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ x : ℝ, x = gain M I P (P.k - 1) := ⟨_, rfl⟩
  try rw [← hIn] at DAS
  try rw [← hOe] at DAS
  try rw [← htm] at DAS
  try rw [← hth] at DAS
  try rw [← hCh] at DAS
  try rw [← hG1] at DAS
  try rw [← hIn] at DBS
  try rw [← hOe] at DBS
  try rw [← htm] at DBS
  try rw [← hth] at DBS
  try rw [← hCh] at DBS
  try rw [← hG1] at DBS
  try rw [← hIn] at totA
  try rw [← hOe] at totA
  try rw [← htm] at totA
  try rw [← hth] at totA
  try rw [← hCh] at totA
  try rw [← hG1] at totA
  try rw [← hIn] at totB
  try rw [← hOe] at totB
  try rw [← htm] at totB
  try rw [← hth] at totB
  try rw [← hCh] at totB
  try rw [← hG1] at totB
  try rw [← hIn] at EAw
  try rw [← hOe] at EAw
  try rw [← htm] at EAw
  try rw [← hth] at EAw
  try rw [← hCh] at EAw
  try rw [← hG1] at EAw
  try rw [← hIn] at EBw
  try rw [← hOe] at EBw
  try rw [← htm] at EBw
  try rw [← hth] at EBw
  try rw [← hCh] at EBw
  try rw [← hG1] at EBw
  have In0 : 0 ≤ In := by rw [hIn]; exact inn.1
  have Oe0 : 0 ≤ Oe := by rw [hOe]; exact out.1
  have tm0 : 0 ≤ tm := by rw [htm]; exact termG.1
  have th0 : 0 ≤ th' := by rw [hth]; exact thG.1
  have Ch0 : 0 ≤ Ch := by rw [hCh]; exact chg.1
  have G10 : 0 ≤ G1 := by rw [hG1]; exact (gainG (M := M) O D (P.k - 1)).1
  -- side A
  obtain ⟨TA, hTA⟩ : ∃ x : ℝ, x = |(coeffs M c w0 I).a_s.val| + In + P.ch1.val
      + 2 * (|(coeffs M c w0 I).a_omega.val| + (lamD M I P).val + tm + P.ch0.val) + th' + σ := ⟨_, rfl⟩
  obtain ⟨XA, hXA⟩ : ∃ x : ℝ, x = (coeffs M c w0 I).a_s.val - In - P.ch1.val
      + 2 * min ((coeffs M c w0 I).a_omega.val - (lamD M I P).val + tm - P.ch0.val) 0 + th' := ⟨_, rfl⟩
  have c00 := D.ch.1.2
  have c10 := D.ch.2.1.2
  have TA0 : 0 ≤ TA := by
    have := abs_nonneg (coeffs M c w0 I).a_s.val
    have := abs_nonneg (coeffs M c w0 I).a_omega.val
    rw [hTA]; linarith
  have DA1 : |XA - σ| ≤ TA := by
    have h := DAS.1
    rw [← hXA, ← hTA] at h
    exact h
  have DA2 : |((FE.sub (AptE M c w0 I P) (b0E M c w0 I P share)).ev M).val - (XA - σ)| ≤ 31 * u * TA := by
    have h := Sg.lin (DAS.mono (k := 30) (by decide)) (by norm_num) (And.intro kApt kb0) a2.1
    rw [← hXA, ← hTA] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hu0) TA0)
  have big13 : ∀ T X v : ℝ, 0 ≤ T → X = 1 / 10 ^ 13 * T → (1 - (30 : ℕ) * u) * X ≤ v → 890 * u * T ≤ v := by
    intro T X v T0 e h
    refine le_trans ?_ h
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ T0
    have e2 : u = 1 / 2 ^ 53 := by unfold u; norm_num
    rw [e2]; norm_num
  have EA2 : 890 * u * TA ≤ ((FE.mul (c13E M) (totAE M c w0 I P share)).ev M).val := by
    refine big13 TA (1 / 10 ^ 13 * TA) _ TA0 rfl ?_
    have e : |(coeffs M c w0 I).a_s.val| + In + P.ch1.val
        + 2 * (|(coeffs M c w0 I).a_omega.val| + (lamD M I P).val + tm + P.ch0.val) + th' + σ = TA := hTA.symm
    rw [e] at EAw
    exact EAw
  have smAf := (fmul M a2.2).2
  have Q9 : (9 : ℝ) / 10 ^ 12 ≤ ((FE.mul (c11E M) (smAE M c w0 I)).ev M).val := by
    have Qf : (M.mul_rn (lit M (1 / 10 ^ 11)) ((smAE M c w0 I).ev M)).IsFin := a2.2
    have c11 : Gd M 1 (1 / 10 ^ 11) (c11E M) := gd_lit M (Or.inr (by
      rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : 11 ≤ 100)) (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 2 ^ 4) 100)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num))))))
    have cf := (mul_rn_isFin_args M Qf).1
    have cw := (c11.2 trivial cf).1
    rw [pow_one] at cw
    have one : (1 : ℝ) ≤ ((smAE M c w0 I).ev M).val := by
      have f : (M.add_rn (M.add_rn (coeffs M c w0 I).a_s.abs (coeffs M c w0 I).a_omega.abs) float64One).IsFin :=
        smAf
      have e : ((smAE M c w0 I).ev M).val
          = M.rn ((M.add_rn (coeffs M c w0 I).a_s.abs (coeffs M c w0 I).a_omega.abs).val + float64One.val) :=
        add_rn_val M f
      rw [e, val_float64One]
      refine le_rn_of_le M isFloat64Unbounded_one (le_add_of_nonneg_left ?_)
      exact add_nn M (by rw [val_abs]; exact abs_nonneg _) (by rw [val_abs]; exact abs_nonneg _)
    have e : ((FE.mul (c11E M) (smAE M c w0 I)).ev M).val
        = M.rn ((lit M (1 / 10 ^ 11)).val * ((smAE M c w0 I).ev M).val) := mul_rn_val M Qf
    have c0 : (99 : ℝ) / 10 ^ 13 ≤ (lit M (1 / 10 ^ 11)).val := by
      refine le_trans ?_ cw
      have e2 : u = 1 / 2 ^ 53 := by unfold u; norm_num
      rw [e2]; norm_num
    have prod : (99 : ℝ) / 10 ^ 13 ≤ (lit M (1 / 10 ^ 11)).val * ((smAE M c w0 I).ev M).val := by
      have h := mul_le_mul c0 one zero_le_one (le_trans (by positivity) c0)
      rwa [mul_one] at h
    have low := rn_low M (le_trans (by positivity) prod)
    rw [e]
    refine le_trans ?_ low
    have h := mul_le_mul_of_nonneg_left prod (show 0 ≤ 1 - u from one_sub_u_nonneg)
    have tiny : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 13 := by
      rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : 13 ≤ 100)) (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (10 : ℝ) ≤ 2 ^ 4) 100)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num))))
    have h2 : (9 : ℝ) / 10 ^ 12 ≤ (1 - u) * (99 / 10 ^ 13) - 1 / 10 ^ 13 := by
      have e2 : u = 1 / 2 ^ 53 := by unfold u; norm_num
      rw [e2]; norm_num
    linarith
  have HA : ((AsE M c w0 I P share).ev M).val
      ≤ (XA - σ) - 800 * u * TA - ((FE.mul (c11E M) (smAE M c w0 I)).ev M).val / 2 :=
    margin_drop M (D := (FE.sub (AptE M c w0 I P) (b0E M c w0 I P share)).ev M)
      (Q := (FE.mul (c11E M) (smAE M c w0 I)).ev M) (E := (FE.mul (c13E M) (totAE M c w0 I P share)).ev M)
      fAs (le_trans (by positivity) Q9) TA0 DA1 DA2 EA2
  -- side B
  obtain ⟨TB, hTB⟩ : ∃ x : ℝ, x = |(coeffs M c w0 I).B.val| + Oe + Ch + σ * G1 := ⟨_, rfl⟩
  obtain ⟨XB, hXB⟩ : ∃ x : ℝ, x = (coeffs M c w0 I).B.val - Oe - Ch + σ * G1 := ⟨_, rfl⟩
  have TB0 : 0 ≤ TB := by
    have := abs_nonneg (coeffs M c w0 I).B.val
    have := mul_nonneg sig0 G10
    rw [hTB]; linarith
  have DB1 : |XB| ≤ TB := by
    have h := DBS.1
    rw [← hXB, ← hTB] at h
    exact h
  have DB2 : |((FE.add (BptE M c w0 I P) (.mul (b0E M c w0 I P share) (gE M I P (P.k - 1)))).ev M).val - XB|
      ≤ 31 * u * TB := by
    have h := Sg.lin (DBS.mono (k := 30) (by decide)) (by norm_num) (And.intro kBpt kbg) b2.1
    rw [← hXB, ← hTB] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hu0) TB0)
  have EB2 : 890 * u * TB ≤ ((FE.mul (c13E M) (totBE M c w0 I P share)).ev M).val := by
    refine big13 TB (1 / 10 ^ 13 * TB) _ TB0 rfl ?_
    have e : |(coeffs M c w0 I).B.val| + Oe + Ch + σ * G1 = TB := hTB.symm
    rw [e] at EBw
    exact EBw
  have QB : 0 ≤ ((FE.mul (c11E M) (smBE M c w0 I P)).ev M).val := by
    have litnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (lit M x).val := by
      intro x x0
      by_cases f : (lit M x).IsFin
      · have v : (lit M x).val = M.rn x := roundRNVal_val M f
        rw [v]; exact rn_nonneg M x0
      · rw [val_nonfin f]
    have q0 : 0 ≤ I.L0sq.val := (qpos O D).le
    have Babs : 0 ≤ (coeffs M c w0 I).B.abs.val := by rw [val_abs]; exact abs_nonneg _
    refine mul_nn M (litnn _ (by positivity)) (add_nn M Babs ?_)
    exact mul_nn M (mul_nn M q0 (litnn _ (Nat.cast_nonneg _))) D.Omega1.2
  have HB : ((BsE M c w0 I P share).ev M).val
      ≤ XB - 800 * u * TB - ((FE.mul (c11E M) (smBE M c w0 I P)).ev M).val / 2 :=
    margin_drop M (D := (FE.add (BptE M c w0 I P) (.mul (b0E M c w0 I P share) (gE M I P (P.k - 1)))).ev M)
      (Q := (FE.mul (c11E M) (smBE M c w0 I P)).ev M) (E := (FE.mul (c13E M) (totBE M c w0 I P share)).ev M)
      fBs QB TB0 DB1 DB2 EB2
  -- the point
  refine ⟨σ, sig0, fun t Q lam gp g0 ell ch0 ch1 ch2 k htl htu t0 t1 Q0 QQ axis kk hlam gp0 g00 gpo gpf g0o g0f
    ell0 ellL ellU _ c0U _ c1U c20 c2U chs th cform S th2 S2' Thp Thm vpU SU Ap Am vpL SL Dd cf w' Cp Cm Bp Bm D2
    rH rE rO rS rB => ?_⟩
  intro s r k1 k2 A B
  obtain ⟨C1, C2, C3, C4, C5, -⟩ := CertificateCells.coefficient_bounds.contract M (U0 := I.U0) (U1 := I.U1)
    (U2 := I.U2) (U3 := I.U3) (M0 := I.M0) (M1 := I.M1) (M2 := I.M2) (M3 := I.M3) (th_lo := I.th_lo)
    (th_up := I.th_up) (th_d2 := I.th_d2) (vp_lo := I.vp_lo) (vp_up := I.vp_up) (vp_d2 := I.vp_d2) (c := c)
    (w0 := w0) (L0sq := I.L0sq) (t_lo := I.t_lo) (t_up := I.t_up) (L0 := I.L0) O.ht O.htu O.hL O.hq O.hU O.hM
    O.hfun hc hw O.rows0 O.quiet
  have E1 : (coeffs M c w0 I).h.val ≤ th - cform :=
    C1 O.fh th cform S rH.1 rH.2.1 rH.2.2.1 rH.2.2.2.1 rH.2.2.2.2.1 rH.2.2.2.2.2
  have E2 : (coeffs M c w0 I).margin.val ≤ 1 - Thp - Thm - th2 :=
    C2 O.fmargin margin0 th2 S2' Thp Thm rE.1 rE.2.1 rE.2.2.1 rE.2.2.2.1 rE.2.2.2.2
  have E3 : (coeffs M c w0 I).a_omega.val ≤ 1 / 4 + Ap + Am - vpU := by
    obtain ⟨o1, o2, o3, o4, o5⟩ := rO
    have h : (coeffs M c w0 I).a_omega.val ≤ 1 / 4 + Ap + Am - vpU
        - (48900 * u * (2 + |I.U1.val| + |I.M1.val|) + 230 * u * SU) := C3 O.fomega vpU SU Ap Am o1 o2 o3 o4 o5
    have n : 0 ≤ 2 + |I.U1.val| + |I.M1.val| := by linarith [abs_nonneg I.U1.val, abs_nonneg I.M1.val]
    have n1 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 48900 by norm_num) hu0) n
    have n2 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 230 by norm_num) hu0) o5
    linarith
  have E4 : (coeffs M c w0 I).a_s.val ≤ vpL - Dd - cf * w' + Cp + Cm := by
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := rS
    have h : (coeffs M c w0 I).a_s.val + u * |(coeffs M c w0 I).a_s.val|
        ≤ vpL - Dd - cf * w' + Cp + Cm - 138000 * u := C4 O.fs vpL SL Dd cf w' Cp Cm s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    linarith [mul_nonneg hu0 (abs_nonneg (coeffs M c w0 I).a_s.val)]
  have E5 : (coeffs M c w0 I).B.val ≤ Bp + Bm - D2 := by
    have h : (coeffs M c w0 I).B.val ≤ Bp + Bm - D2 - 50000 * u * (|I.U3.val| + |I.M3.val| + 2 * I.L0 ^ 2) :=
      C5 O.fB Bp Bm D2 rB.1 rB.2.1 rB.2.2.1 rB.2.2.2
    have n : 0 ≤ |I.U3.val| + |I.M3.val| + 2 * I.L0 ^ 2 := by
      linarith [abs_nonneg I.U3.val, abs_nonneg I.M3.val, sq_nonneg I.L0]
    linarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 50000 by norm_num) hu0) n]
  have s0' : 0 < s := by change 0 < 1 - t; linarith
  have s2le : 1 - I.t_up.val ≤ s := by change 1 - I.t_up.val ≤ 1 - t; linarith
  have s1le : s ≤ 1 - I.t_lo.val := by change 1 - t ≤ 1 - I.t_lo.val; linarith
  have s20 : 0 ≤ 1 - I.t_up.val := by linarith [O.htu.2.2]
  have s10 : 0 ≤ 1 - I.t_lo.val := by linarith [O.ht.2.2]
  have kap : 0 ≤ P.kappa.val := le_trans (Real.sqrt_nonneg _) D.kappa.2
  -- gains
  have g1r : G1 * ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2 ≤ k1 / (r * Q) ^ 2 := by
    rw [hG1]
    exact gain_r M le_rfl t0 htu t1 O.htu.2.2 Lpos Q0 QQ axis kk (by rw [← hG1]; exact G10)
  have g2r : gain M I P (P.k - 2) * ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2 ≤ k2 / (r * Q) ^ 2 :=
    gain_r M (by norm_num) t0 htu t1 O.htu.2.2 Lpos Q0 QQ axis kk (gainG (M := M) O D (P.k - 2)).1
  have g1t : G1 ≤ k1 / (t * Q) ^ 2 := by
    rw [hG1]; exact gain_le M le_rfl t0 htu Q0 QQ axis kk
  have term_le : tm ≤ (1 - Thp - Thm - th2) * k1 / (r * Q) ^ 2 := by
    have e : tm = (coeffs M c w0 I).margin.val * (G1 * ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2) := by
      rw [htm, mgv, hG1]; ring
    rw [e, mul_div_assoc (1 - Thp - Thm - th2)]
    exact mul_le_mul E2 g1r (div_nonneg (mul_nonneg G10 (mul_nonneg s20 s20)) (sq_nonneg _))
      (le_trans margin0 E2)
  have th_le : th' ≤ max (th - cform) 0 * k2 / (r * Q) ^ 2 := by
    have e : th' = max (coeffs M c w0 I).h.val 0
        * (gain M I P (P.k - 2) * ((1 - I.t_up.val) * (1 - I.t_up.val)) / I.L0 ^ 2) := by
      rw [hth, hv]; ring
    rw [e, mul_div_assoc (max (th - cform) 0)]
    exact mul_le_mul (max_le_max E1 le_rfl) g2r (div_nonneg (mul_nonneg
      (gainG (M := M) O D (P.k - 2)).1 (mul_nonneg s20 s20)) (sq_nonneg _)) (le_max_right _ _)
  -- the first ring
  have ringOne : I.t_lo.val = 0 → 0 < 1 - I.t_up.val := by
    intro h
    have gf : ((gradpE M I P).ev M).IsFin := (fmul M (fmul M innf).1).2
    unfold gradpE at gf
    rw [if_pos h] at gf
    exact s2_pos O D (div_rn_ne_zero M D.g.1 (sOf_facts M O.htu.1 O.htu.2.1 O.htu.2.2).1 gf)
  -- the gradient
  have grad : gp ≤ s * p1 I P ∧ I.L0 ^ 2 / s ^ 2 * gp ≤ p2 I P ∧ (I.L0 / s * g0) ^ 2 ≤ W I P := by
    have L0 := Lpos.ne'
    have sne := s0'.ne'
    have c0 : 0 ≤ I.L0 / s * g0 := mul_nonneg (div_nonneg Lpos.le s0'.le) g00
    unfold p1 p2 W
    by_cases h : I.t_lo.val = 0
    · simp only [if_pos h]
      have s2 := ringOne h
      have a := gpf h
      have b := g0f h
      have g00' := D.g.2
      refine ⟨?_, ?_, ?_⟩
      · refine a.trans ?_
        rw [← mul_div_assoc, le_div_iff₀ s2]
        rw [mul_comm s]
        exact mul_le_mul_of_nonneg_left s2le g00'
      · have h1 : I.L0 ^ 2 / s ^ 2 ≤ I.L0 ^ 2 / ((1 - I.t_up.val) * (1 - I.t_up.val)) := by
          refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos s2 s2) ?_
          rw [sq]; exact mul_le_mul s2le s2le s2.le s0'.le
        refine (mul_le_mul h1 a gp0 (div_nonneg (sq_nonneg _) (mul_nonneg s2.le s2.le))).trans (le_of_eq ?_)
        ring
      · have h1 : I.L0 / s * g0 ≤ I.L0 / (1 - I.t_up.val) * P.g.val :=
          mul_le_mul (div_le_div_of_nonneg_left Lpos.le s2 s2le) b g00 (div_nonneg Lpos.le s2.le)
        have e : ∀ d : ℝ, (I.L0 / d * P.g.val) ^ 2 = P.g.val * P.g.val * I.L0 ^ 2 / (d * d) := fun d => by ring
        exact (pow_le_pow_left₀ c0 h1 2).trans (le_of_eq (e _))
    · simp only [if_neg h]
      have tl : 0 < I.t_lo.val := lt_of_le_of_ne O.ht.2.1 (Ne.symm h)
      have tp : 0 < t := lt_of_lt_of_le tl htl
      have a := gpo h
      have b := g0o h
      have inv : 1 / t ≤ 1 / I.t_lo.val := one_div_le_one_div_of_le tl htl
      have inv0 : 0 ≤ 1 / t := one_div_nonneg.2 tp.le
      have sq1 : s * s ≤ (1 - I.t_lo.val) * (1 - I.t_lo.val) := mul_le_mul s1le s1le s0'.le s10
      have key : ∀ N : ℝ, 0 ≤ N → s * s * N * (1 / t)
          ≤ (1 - I.t_lo.val) * (1 - I.t_lo.val) * N * (1 / I.t_lo.val) := fun N N0 =>
        mul_le_mul (mul_le_mul_of_nonneg_right sq1 N0) inv inv0 (mul_nonneg (mul_nonneg s10 s10) N0)
      refine ⟨?_, ?_, ?_⟩
      · refine a.trans ?_
        have e : (1 - t) ^ 3 * P.Pn.val / (I.L0 ^ 2 * t) = s * (s * s * P.Pn.val * (1 / t)) / I.L0 ^ 2 := by
          change s ^ 3 * P.Pn.val / (I.L0 ^ 2 * t) = _
          ring
        rw [e, ← mul_div_assoc s]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (key _ D.Pn.2) s0'.le) (sq_nonneg _)
      · refine (mul_le_mul_of_nonneg_left a (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
        have e : I.L0 ^ 2 / s ^ 2 * ((1 - t) ^ 3 * P.Pn.val / (I.L0 ^ 2 * t)) = s * P.Pn.val * (1 / t) := by
          change I.L0 ^ 2 / s ^ 2 * (s ^ 3 * P.Pn.val / (I.L0 ^ 2 * t)) = _
          have tne := tp.ne'
          field_simp
          try ring
        rw [e]
        exact mul_le_mul (mul_le_mul_of_nonneg_right s1le D.Pn.2) inv inv0 (mul_nonneg s10 D.Pn.2)
      · have h : I.L0 / s * g0 ≤ (1 - I.t_lo.val) * (1 - I.t_lo.val) * P.P0.val * (1 / I.t_lo.val) / I.L0 := by
          refine (mul_le_mul_of_nonneg_left b (div_nonneg Lpos.le s0'.le)).trans ?_
          have e : I.L0 / s * ((1 - t) ^ 3 * P.P0.val / (I.L0 ^ 2 * t)) = s * s * P.P0.val * (1 / t) / I.L0 := by
            change I.L0 / s * (s ^ 3 * P.P0.val / (I.L0 ^ 2 * t)) = _
            have tne := tp.ne'
            field_simp
            try ring
          rw [e]
          exact div_le_div_of_nonneg_right (key _ D.P0.2) Lpos.le
        rw [sq]
        exact mul_le_mul h h c0 (le_trans c0 h)
  obtain ⟨gr1, gr2, gr3⟩ := grad
  have ell_low : 0 < P.ell_lo.val := D.ell.2.2
  have h32 : Real.sqrt (7 / 2) ≤ P.kappa.val := D.kappa.2
  have r32 := Real.sqrt_nonneg (7 / 2)
  have inner_le : 1 / 2 * Real.sqrt (7 / 2) * gp * ell ≤ In := by
    have p10 := p1_nonneg O D
    have h1 : gp * ell ≤ p1 I P * P.ell_hi.val := by
      refine (mul_le_mul_of_nonneg_right gr1 ell0.le).trans ?_
      have e : s * p1 I P * ell = p1 I P * (ell * (1 - t)) := by change (1 - t) * p1 I P * ell = _; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left ellU p10
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h32 (show (0 : ℝ) ≤ 1 / 2 by norm_num)) h1
      (mul_nonneg gp0 ell0.le) (mul_nonneg (by norm_num) kap)
    rw [hIn]
    linarith
  have outer_le : 1 / 2 * Real.sqrt (7 / 2) * (I.L0 ^ 2 / s ^ 2) * gp / ell ≤ Oe := by
    have p20 := p2_nonneg O D
    have h1 : I.L0 ^ 2 / s ^ 2 * gp / ell ≤ (1 - I.t_lo.val) * p2 I P / P.ell_lo.val := by
      have e : I.L0 ^ 2 / s ^ 2 * gp / ell = (I.L0 ^ 2 / s ^ 2 * gp) * s / (ell * s) := by
        rw [mul_div_mul_right _ _ s0'.ne']
      rw [e]
      refine div_le_div₀ (mul_nonneg s10 p20) ?_ ell_low ellL
      rw [mul_comm (1 - I.t_lo.val)]
      exact mul_le_mul gr2 s1le s0'.le p20
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h32 (show (0 : ℝ) ≤ 1 / 2 by norm_num)) h1
      (div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) gp0) ell0.le)
      (mul_nonneg (by norm_num) kap)
    have e1 : 1 / 2 * Real.sqrt (7 / 2) * (I.L0 ^ 2 / s ^ 2) * gp / ell
        = 1 / 2 * Real.sqrt (7 / 2) * (I.L0 ^ 2 / s ^ 2 * gp / ell) := by ring
    have e2 : Oe = 1 / 2 * P.kappa.val * ((1 - I.t_lo.val) * p2 I P / P.ell_lo.val) := by rw [hOe]; ring
    rw [e1, e2]; exact h2
  have cross_le : 7 / 2 * (I.L0 / s) ^ 2 * g0 ^ 2 ≤ P.kappa.val * P.kappa.val * W I P := by
    have k2' : (7 : ℝ) / 2 ≤ P.kappa.val * P.kappa.val := by
      have h := mul_le_mul h32 h32 r32 kap
      rwa [Real.mul_self_sqrt (by norm_num)] at h
    have e : 7 / 2 * (I.L0 / s) ^ 2 * g0 ^ 2 = 7 / 2 * (I.L0 / s * g0) ^ 2 := by ring
    rw [e]
    exact mul_le_mul k2' gr3 (sq_nonneg _) (mul_self_nonneg _)
  -- `λ`
  have lam_le : lam ≤ (lamD M I P).val + (6 * u * (lamD M I P).val + (2 : ℝ) ^ (-480 : ℤ)) := by
    have low := L0_low O.hq.1 O.hq.2 O.hL
    rw [← D.Lf.2] at low
    have h := lam_low M O.ht D.mesh.2 D.lam.1 D.lam.2 D.Lf.1 low lamf
    have h1 : lam ≤ (1 - I.t_lo.val) * (1 - I.t_lo.val) * P.lam_sup.val / P.Lf.val := by
      refine hlam.trans ?_
      rw [D.Lf.2]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ D.lam.2) Lpos.le
      change s ^ 2 ≤ _
      rw [sq]; exact mul_le_mul s1le s1le s0'.le s10
    have e : TailEnclosures.area M (sOf M I.t_lo) P.lam_sup P.Lf = lamD M I P := rfl
    rw [e] at h
    linarith
  have charge : I.L0 ^ 2 / s ^ 2 * ch2 ≤ (1 + 13 * u) * Ch := by
    rw [hCh]; exact charge_le O D chk chf s0' s2le c20 c2U chs
  -- the two inequalities
  have SA : ((AsE M c w0 I P share).ev M).val + σ ≤ A := by
    set δ := 6 * u * (lamD M I P).val + (2 : ℝ) ^ (-480 : ℤ) with hδ
    have δ0 : 0 ≤ δ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0) lam0) (zpow_pos two_pos _).le
    have low : XA - 2 * δ ≤ A := by
      have z : (coeffs M c w0 I).a_omega.val - (lamD M I P).val + tm - P.ch0.val - δ
          ≤ 1 / 4 + Ap + Am - vpU - lam - ch0 + (1 - Thp - Thm - th2) * k1 / (r * Q) ^ 2 := by
        linarith
      have m : min ((coeffs M c w0 I).a_omega.val - (lamD M I P).val + tm - P.ch0.val) 0 - δ
          ≤ min (1 / 4 + Ap + Am - vpU - lam - ch0 + (1 - Thp - Thm - th2) * k1 / (r * Q) ^ 2) 0 := by
        refine le_min ?_ ?_
        · exact (sub_le_sub_right (min_le_left _ _) δ).trans z
        · have := min_le_right ((coeffs M c w0 I).a_omega.val - (lamD M I P).val + tm - P.ch0.val) 0
          linarith
      have e : A = (vpL - Dd - cf * w' + Cp + Cm) - 1 / 2 * Real.sqrt (7 / 2) * gp * ell - ch1
          + 2 * min (1 / 4 + Ap + Am - vpU - lam - ch0 + (1 - Thp - Thm - th2) * k1 / (r * Q) ^ 2) 0
          + max (th - cform) 0 * k2 / (r * Q) ^ 2 := rfl
      rw [e, hXA]
      linarith
    have pay : 2 * δ ≤ 800 * u * TA + ((FE.mul (c11E M) (smAE M c w0 I)).ev M).val / 2 := by
      have l2 : 2 * (lamD M I P).val ≤ TA := by
        have := abs_nonneg (coeffs M c w0 I).a_s.val
        have := abs_nonneg (coeffs M c w0 I).a_omega.val
        rw [hTA]; linarith
      have h1 := mul_le_mul_of_nonneg_left l2 (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) hu0)
      have h2 : 6 * u * TA ≤ 800 * u * TA :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hu0) TA0
      have h3 : (2 : ℝ) ^ (-480 : ℤ) ≤ 1 / 10 ^ 12 := by
        rw [show (-480 : ℤ) = -((480 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (le_trans (pow_le_pow_left₀ (by norm_num)
          (by norm_num : (10 : ℝ) ≤ 2 ^ 4) 12) (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num)))
      have h4 : (2 : ℝ) * (1 / 10 ^ 12) ≤ 9 / 10 ^ 12 / 2 := by norm_num
      linarith
    linarith
  have SB : ((BsE M c w0 I P share).ev M).val ≤ B + σ * k1 / (t * Q) ^ 2 := by
    have h1 : σ * G1 ≤ σ * k1 / (t * Q) ^ 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left g1t sig0
    have pay : 13 * u * Ch ≤ 800 * u * TB := by
      have l : Ch ≤ TB := by
        have := abs_nonneg (coeffs M c w0 I).B.val
        have := mul_nonneg sig0 G10
        rw [hTB]; linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hu0) l Ch0 (mul_nonneg (by norm_num) hu0)
    have e : B = (Bp + Bm - D2) - 1 / 2 * Real.sqrt (7 / 2) * (I.L0 ^ 2 / s ^ 2) * gp / ell
        - I.L0 ^ 2 / s ^ 2 * ch2 := rfl
    rw [e]
    linarith
  have Aσ : ((AsE M c w0 I P share).ev M).val ≤ A - σ := by linarith
  refine ⟨by linarith, le_trans B0 SB, ?_⟩
  refine cross_le.trans (X4.trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left Aσ (by norm_num)) SB B0
    (mul_nonneg (by norm_num) (le_trans A0 Aσ))

end weights.tail.tail_tests
