import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd01Main

open NSOrbit NSOrbit.Rnd2aDefs

namespace NSOrbit.Rnd115Main

private lemma u_pos : (0 : ℝ) < u := by unfold u; positivity

private lemma u_lt_one : u < 1 := by unfold u; norm_num

private lemma one_sub_u_pos : 0 < 1 - u := by linarith [u_lt_one]

private lemma one_sub_u_le_one : 1 - u ≤ 1 := by linarith [u_pos]

private lemma isFloat64_pow2Neg1022 : IsFloat64 ((2 : ℝ) ^ (-1022 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-1022) (by norm_num) (by norm_num)

private lemma isFloat64_sumFactor : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  refine ⟨⟨(2 : ℤ) ^ 30 + 1, -30, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have h1 : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 := by norm_num
  have h2 : (2 : ℝ) ≤ omegaMax := by
    unfold omegaMax
    have h971 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h1024 : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) := by
      rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, two_mul]
    have h1023 : (2 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℤ) ≤ 1023)
    rw [h1024]
    set A : ℝ := (2 : ℝ) ^ (1023 : ℤ)
    set B : ℝ := (2 : ℝ) ^ (971 : ℤ)
    have hAB : A + B ≤ A + A := add_le_add (le_refl A) h971
    exact le_trans h1023 (le_sub_iff_add_le.mpr hAB)
  linarith

private lemma sumFactor_eq : sumFactor = .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sumFactor := by
  unfold sumFactor f64
  rw [dif_pos isFloat64_sumFactor]

private lemma rn_ge_one_sub_u_mul (M : ArithModel) {x : ℝ} (hx : 0 ≤ x)
    (h : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn x) :
    (1 - u) * x ≤ M.rn x := by
  have h01 := rnd_01 M
  rcases h with rfl | hge
  · have h0 : M.rn 0 = 0 := h01.1.2.2.1 0 ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
    simp [h0]
  · by_cases hlt : x < (2 : ℝ) ^ (-1022 : ℤ)
    · have hmono : M.rn x ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
        rw [← h01.1.2.2.1 _ isFloat64_pow2Neg1022.1]
        exact h01.1.1 hlt.le
      have hmul : (1 - u) * x ≤ x := by nlinarith [u_pos]
      linarith
    · push Not at hlt
      have herr := (h01.2.2.2.1 x).1 (Or.inl (by rwa [abs_of_nonneg hx]))
      rw [abs_of_nonneg hx] at herr
      linarith [(abs_le.mp herr).1]

private lemma roundRNVal_val_of_isFin (M : ArithModel) {x : ℝ}
    (hfin : (roundRNVal M.rn M.rn_mem x).IsFin) :
    (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  unfold roundRNVal at hfin ⊢
  split_ifs at hfin ⊢ <;> simp_all [Float64Val.IsFin, Float64Val.val]

private lemma posExpr_eval_isFin (M : ArithModel) (e : PosExpr) (hr : e.Regular M) :
    (e.eval M).IsFin := by
  cases e with
  | leaf g => exact hr.1
  | add s t => exact hr.2.2.1
  | mul s t => exact hr.2.2.1

private lemma posExpr_exact_nonneg (M : ArithModel) (e : PosExpr) (hr : e.Regular M) :
    0 ≤ e.exact := by
  induction e with
  | leaf g => exact hr.2
  | add s t ihs iht => exact add_nonneg (ihs hr.1) (iht hr.2.1)
  | mul s t ihs iht => exact mul_nonneg (ihs hr.1) (iht hr.2.1)

private lemma posExpr_bound (M : ArithModel) (e : PosExpr) (hr : e.Regular M) :
    (1 - u) ^ e.ops * e.exact ≤ (e.eval M).val := by
  induction e with
  | leaf g => simp [PosExpr.ops, PosExpr.exact, PosExpr.eval]
  | add s t ihs iht =>
    have hs := ihs hr.1
    have ht := iht hr.2.1
    have hs_fin := posExpr_eval_isFin M s hr.1
    have ht_fin := posExpr_eval_isFin M t hr.2.1
    have hs_nn : 0 ≤ (s.eval M).val := le_trans (mul_nonneg (pow_nonneg one_sub_u_pos.le _) (posExpr_exact_nonneg M s hr.1)) hs
    have ht_nn : 0 ≤ (t.eval M).val := le_trans (mul_nonneg (pow_nonneg one_sub_u_pos.le _) (posExpr_exact_nonneg M t hr.2.1)) ht
    have hadd_val : (M.add_rn (s.eval M) (t.eval M)).val = M.rn ((s.eval M).val + (t.eval M).val) := by
      have hfin := hr.2.2.1
      rw [M.add_rn_eq] at hfin ⊢
      cases es : s.eval M <;> cases et : t.eval M <;>
        simp [es, et, ieeeAdd, Float64Val.IsFin] at hs_fin ht_fin hfin ⊢
      exact roundRNVal_val_of_isFin M hfin
    simp only [PosExpr.eval, PosExpr.exact, PosExpr.ops]
    rw [hadd_val]
    have hcond : (s.eval M).val + (t.eval M).val = 0 ∨
        (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn ((s.eval M).val + (t.eval M).val) := by
      rw [← hadd_val]; exact hr.2.2.2
    have hround := rn_ge_one_sub_u_mul M (add_nonneg hs_nn ht_nn) hcond
    have hs' : (1 - u) ^ max s.ops t.ops * s.exact ≤ (s.eval M).val :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one (le_max_left _ _))
        (posExpr_exact_nonneg M s hr.1)) hs
    have ht' : (1 - u) ^ max s.ops t.ops * t.exact ≤ (t.eval M).val :=
      le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one (le_max_right _ _))
        (posExpr_exact_nonneg M t hr.2.1)) ht
    rw [pow_succ]
    nlinarith [one_sub_u_pos]
  | mul s t ihs iht =>
    have hs := ihs hr.1
    have ht := iht hr.2.1
    have hs_fin := posExpr_eval_isFin M s hr.1
    have ht_fin := posExpr_eval_isFin M t hr.2.1
    have hs_nn : 0 ≤ (s.eval M).val := le_trans (mul_nonneg (pow_nonneg one_sub_u_pos.le _) (posExpr_exact_nonneg M s hr.1)) hs
    have ht_nn : 0 ≤ (t.eval M).val := le_trans (mul_nonneg (pow_nonneg one_sub_u_pos.le _) (posExpr_exact_nonneg M t hr.2.1)) ht
    have hmul_val : (M.mul_rn (s.eval M) (t.eval M)).val = M.rn ((s.eval M).val * (t.eval M).val) := by
      have hfin := hr.2.2.1
      rw [M.mul_rn_eq] at hfin ⊢
      cases es : s.eval M <;> cases et : t.eval M <;>
        simp [es, et, ieeeMul, Float64Val.IsFin] at hs_fin ht_fin hfin ⊢
      exact roundRNVal_val_of_isFin M hfin
    simp only [PosExpr.eval, PosExpr.exact, PosExpr.ops]
    rw [hmul_val]
    have hcond : (s.eval M).val * (t.eval M).val = 0 ∨
        (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn ((s.eval M).val * (t.eval M).val) := by
      rw [← hmul_val]; exact hr.2.2.2
    have hround := rn_ge_one_sub_u_mul M (mul_nonneg hs_nn ht_nn) hcond
    have hprod : ((1 - u) ^ s.ops * s.exact) * ((1 - u) ^ t.ops * t.exact) ≤
        (s.eval M).val * (t.eval M).val :=
      mul_le_mul hs ht (mul_nonneg (pow_nonneg one_sub_u_pos.le _) (posExpr_exact_nonneg M t hr.2.1)) hs_nn
    calc (1 - u) ^ (s.ops + t.ops + 1) * (s.exact * t.exact)
        = (1 - u) * (((1 - u) ^ s.ops * s.exact) * ((1 - u) ^ t.ops * t.exact)) := by
            rw [pow_succ, pow_add]; ring
      _ ≤ (1 - u) * ((s.eval M).val * (t.eval M).val) :=
            mul_le_mul_of_nonneg_left hprod one_sub_u_pos.le
      _ ≤ M.rn ((s.eval M).val * (t.eval M).val) := hround

private lemma bernoulli_one_sub_u (k : ℕ) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih one_sub_u_pos.le
    have hsq : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    linarith

end NSOrbit.Rnd115Main

namespace NSOrbit

theorem rnd_115 : RND_115 := by
  intro M e hops hr hrange out hout_fin
  have he_fin := Rnd115Main.posExpr_eval_isFin M e hr
  have he_nn_exact := Rnd115Main.posExpr_exact_nonneg M e hr
  have he_bd := Rnd115Main.posExpr_bound M e hr
  have he_nn : 0 ≤ (e.eval M).val :=
    le_trans (mul_nonneg (pow_nonneg Rnd115Main.one_sub_u_pos.le _) he_nn_exact) he_bd
  have hsf := Rnd115Main.sumFactor_eq
  have hout_val : out.val = M.rn ((e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
    change (M.mul_rn (e.eval M) sumFactor).IsFin at hout_fin
    change (M.mul_rn (e.eval M) sumFactor).val = _
    rw [hsf, M.mul_rn_eq] at hout_fin ⊢
    cases he : e.eval M <;> simp [he, ieeeMul, Float64Val.IsFin] at he_fin hout_fin ⊢
    exact Rnd115Main.roundRNVal_val_of_isFin M hout_fin
  rw [hout_val]
  have hround : (1 - u) * ((e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ))) ≤
      M.rn ((e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
    rcases hrange with h0 | hge
    · have h0' : (e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ)) = 0 := by simp [h0]
      exact Rnd115Main.rn_ge_one_sub_u_mul M (by linarith) (Or.inl h0')
    · have hge' : (2 : ℝ) ^ (-1022 : ℤ) ≤ (e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-30 : ℤ) by positivity]
      have h01 := rnd_01 M
      have hprod_nn : 0 ≤ (e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ)) :=
        mul_nonneg he_nn (by positivity)
      have herr := (h01.2.2.2.1 ((e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ)))).1
        (Or.inl (by rwa [abs_of_nonneg hprod_nn]))
      rw [abs_of_nonneg hprod_nn] at herr
      linarith [(abs_le.mp herr).1]
  have hbern := Rnd115Main.bernoulli_one_sub_u e.ops
  have hpow_ge : 1 - (2 : ℝ) ^ (21 : ℕ) * u ≤ (1 - u) ^ e.ops := by
    have : (e.ops : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by exact_mod_cast hops
    nlinarith [Rnd115Main.u_pos]
  have hcoeff : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤
      (1 - u) * ((1 - (2 : ℝ) ^ (21 : ℕ) * u) * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
    unfold u; norm_num
  have hstep : (1 - (2 : ℝ) ^ (21 : ℕ) * u) * e.exact ≤ (e.eval M).val :=
    le_trans (mul_le_mul_of_nonneg_right hpow_ge he_nn_exact) he_bd
  have hsf_nn : 0 ≤ 1 + (2 : ℝ) ^ (-30 : ℤ) := by positivity
  calc (1 + (2 : ℝ) ^ (-31 : ℤ)) * e.exact
      ≤ (1 - u) * ((1 - (2 : ℝ) ^ (21 : ℕ) * u) * (1 + (2 : ℝ) ^ (-30 : ℤ))) * e.exact :=
          mul_le_mul_of_nonneg_right hcoeff he_nn_exact
    _ = (1 - u) * (((1 - (2 : ℝ) ^ (21 : ℕ) * u) * e.exact) * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by ring
    _ ≤ (1 - u) * ((e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ Rnd115Main.one_sub_u_pos.le
          exact mul_le_mul_of_nonneg_right hstep hsf_nn
    _ ≤ M.rn ((e.eval M).val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := hround

end NSOrbit
