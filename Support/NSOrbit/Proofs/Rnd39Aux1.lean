import Mathlib
import NSOrbit.Statements.Rnd1bA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd02Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd07Main
import NSOrbit.Proofs.Rnd09Main
import NSOrbit.Proofs.Rnd31Main
import NSOrbit.Proofs.Rnd46Main

open scoped BigOperators Classical
open NSOrbit.Rnd1b

namespace NSOrbit.Rnd39Aux1

lemma u_pos : (0 : ℝ) < u := by unfold u; positivity
lemma u_nonneg : (0 : ℝ) ≤ u := u_pos.le
lemma etaMin_pos : (0 : ℝ) < etaMin := by unfold etaMin; positivity
lemma etaMin_nonneg : (0 : ℝ) ≤ etaMin := etaMin_pos.le

lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

lemma isFloat64_zero : IsFloat64 0 :=
  ⟨isFloat64Unbounded_zero, by
    rw [abs_zero]
    unfold omegaMax
    exact sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩

lemma isFloat64_neg {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) := by
  rcases hx with ⟨⟨M, e, hM, he, rfl⟩, hle⟩
  exact ⟨⟨-M, e, by simpa [abs_neg] using hM, he, by push_cast; ring⟩, by simpa [abs_neg] using hle⟩

lemma isFloat64_abs {x : ℝ} (hx : IsFloat64 x) : IsFloat64 |x| := by
  by_cases h : 0 ≤ x
  · simpa [abs_of_nonneg h] using hx
  · simpa [abs_of_neg (lt_of_not_ge h)] using isFloat64_neg hx

lemma isFloat64Unbounded_int_mul_eta {x : ℝ} (hx : IsFloat64Unbounded x) :
    ∃ M : ℤ, x = (M : ℝ) * etaMin := by
  rcases hx with ⟨M, e, _, he, rfl⟩
  refine ⟨M * (2 : ℤ) ^ (e + 1074).toNat, ?_⟩
  unfold etaMin
  push_cast
  rw [mul_assoc]
  congr 1
  rw [← zpow_natCast (2 : ℝ) (e + 1074).toNat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

lemma isEvenFloat64Unbounded_not_eta {x : ℝ} (hx : IsEvenFloat64Unbounded x)
    (habs : |x| = etaMin) : False := by
  rcases hx with rfl | ⟨M, e, hE, _, he, hcan, rfl⟩
  · simp at habs; linarith [etaMin_pos]
  · have hpos_e : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num : (0 : ℝ) < 2) e
    have hM_abs : (|M| : ℝ) * (2 : ℝ) ^ e = etaMin := by
      simpa [abs_mul, abs_of_pos hpos_e] using habs
    rcases hcan with hnorm | heq
    · have h1 : ((2 : ℤ) ^ 52 : ℝ) * etaMin ≤ (|M| : ℝ) * (2 : ℝ) ^ e := by
        refine mul_le_mul (by exact_mod_cast hnorm) ?_ etaMin_pos.le (by positivity)
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
      have h2 : (1 : ℝ) < ((2 : ℤ) ^ 52 : ℝ) := by norm_num
      nlinarith [etaMin_pos]
    · rw [heq] at hM_abs
      change (|M| : ℝ) * etaMin = etaMin at hM_abs
      have hM1 : |M| = 1 := by
        have : (|M| : ℝ) = 1 := by nlinarith [etaMin_pos]
        exact_mod_cast this
      have hnot : ¬ Even (|M|) := by rw [hM1]; decide
      have hE' : Even (|M|) := by
        rcases abs_choice M with h | h <;> rw [h]
        · exact hE
        · exact hE.neg
      exact hnot hE'

lemma rn_half_eta_eq_zero (M : ArithModel) : M.rn (etaMin / 2) = 0 := by
  have hnear := M.rn_nearest (etaMin / 2) 0 isFloat64Unbounded_zero
  rw [show |(0 : ℝ) - etaMin / 2| = etaMin / 2 by
    rw [zero_sub, abs_neg, abs_of_pos (by linarith [etaMin_pos])]] at hnear
  obtain ⟨k, hk⟩ := isFloat64Unbounded_int_mul_eta (M.rn_mem (etaMin / 2))
  have hk_bd : 0 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 := by
    have hab := abs_le.mp hnear
    rw [hk] at hab
    constructor <;> nlinarith [etaMin_pos]
  have hk01 : k = 0 ∨ k = 1 := by
    have h1 : (0 : ℤ) ≤ k := by exact_mod_cast hk_bd.1
    have h2 : k ≤ (1 : ℤ) := by exact_mod_cast hk_bd.2
    omega
  rcases hk01 with rfl | rfl
  · simpa using hk
  · exfalso
    have hy : M.rn (etaMin / 2) = etaMin := by simpa using hk
    have htie := M.rn_tie_even (etaMin / 2) 0 isFloat64Unbounded_zero
      (by
        rw [hy, zero_sub, abs_neg, abs_of_pos (by linarith [etaMin_pos]),
            show etaMin - etaMin / 2 = etaMin / 2 by ring,
            abs_of_pos (by linarith [etaMin_pos])])
      (by rw [hy]; linarith [etaMin_pos])
    rw [hy] at htie
    exact isEvenFloat64Unbounded_not_eta htie (abs_of_pos etaMin_pos)

lemma isFin_of_abs {z : Float64Val} (hz : z.abs.IsFin) : z.IsFin := by
  cases z <;> simp [Float64Val.abs, Float64Val.IsFin] at hz ⊢

lemma val_abs_eq (z : Float64Val) : z.abs.val = |z.val| := by
  cases z <;> simp [Float64Val.abs, Float64Val.val]

lemma partErrSq_nonneg (hc lc : Float64Val) (xc : ℝ) : 0 ≤ partErrSq hc lc xc := by
  cases hc <;> cases lc <;> simp [partErrSq]
  positivity

lemma partErrSq_neg (hc lc : Float64Val) (xc : ℝ) :
    partErrSq hc.neg lc.neg (-xc) = partErrSq hc lc xc := by
  cases hc <;> cases lc <;> simp [Float64Val.neg, partErrSq]
  ring

lemma abs_allLeavesNonneg (z : Float64Val) :
    (PosRUExpr.leaf z.abs).AllLeavesNonneg := by
  intro x hx h
  cases z with
  | finite zv hzv =>
    simp only [Float64Val.abs] at h
    injection h with hEq; subst hEq; exact abs_nonneg zv
  | _ => simp [Float64Val.abs] at h

lemma float64Val_abs_finite {v : Float64Val} {x : ℝ} (hx : IsFloat64 x)
    (h : v.abs = .finite x hx) :
    ∃ y hy, v = .finite y hy ∧ x = |y| := by
  cases v with
  | finite y hy =>
    simp only [Float64Val.abs, Float64Val.finite.injEq] at h
    exact ⟨y, hy, rfl, h.symm⟩
  | _ => simp [Float64Val.abs] at h

lemma isFin_elim {v : Float64Val} (h : v.IsFin) : ∃ x hx, v = .finite x hx := by
  cases v with
  | finite x hx => exact ⟨x, hx, rfl⟩
  | _ => simp [Float64Val.IsFin] at h

lemma two_u_mul_le_pow_1000 {h : ℝ} (hh : IsFloat64 h) :
    2 * u * |h| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
  have homega : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    unfold omegaMax; exact sub_le_self _ (zpow_nonneg (by norm_num) 971)
  have hcalc : 2 * u * (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
    unfold u
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    calc 2 * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (1024 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (1024 : ℤ) := by norm_num
      _ = (2 : ℝ) ^ ((1 : ℤ) + (-53 : ℤ) + (1024 : ℤ)) := by
          rw [← zpow_add₀ h2, ← zpow_add₀ h2]
      _ = (2 : ℝ) ^ (972 : ℤ) := by norm_num
  have hle : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1000 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  calc 2 * u * |h| ≤ 2 * u * omegaMax := mul_le_mul_of_nonneg_left hh.2 (by positivity [u_nonneg])
    _ ≤ 2 * u * (2 : ℝ) ^ (1024 : ℤ) := mul_le_mul_of_nonneg_left homega (by positivity [u_nonneg])
    _ = (2 : ℝ) ^ (972 : ℤ) := hcalc
    _ ≤ (2 : ℝ) ^ (1000 : ℤ) := hle

lemma pow2Neg104_eq : (2 : ℝ) ^ (-104 : ℤ) = 4 * u ^ 2 := by
  unfold u
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  calc (2 : ℝ) ^ (-104 : ℤ)
      = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-106 : ℤ) := by rw [← zpow_add₀ h2]; norm_num
    _ = 4 * ((2 : ℝ) ^ (-53 : ℤ)) ^ 2 := by
        rw [show ((2 : ℝ) ^ (-53 : ℤ)) ^ 2 = (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) by ring,
            ← zpow_add₀ h2]
        norm_num

lemma minkowski_2d {d₁ d₂ a₁ a₂ b₁ b₂ e₁ e₂ ra rb : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
    (ha : a₁ ^ 2 + a₂ ^ 2 ≤ ra ^ 2) (hb : b₁ ^ 2 + b₂ ^ 2 ≤ rb ^ 2)
    (h1 : d₁ ≤ |a₁| + |b₁| + e₁) (h2 : d₂ ≤ |a₂| + |b₂| + e₂) :
    d₁ ^ 2 + d₂ ^ 2 ≤ (ra + rb + (e₁ + e₂)) ^ 2 := by
  have hab : |a₁| * |b₁| + |a₂| * |b₂| ≤ ra * rb := by
    have hcs : (|a₁| * |b₁| + |a₂| * |b₂|) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
      nlinarith [sq_nonneg (|a₁| * |b₂| - |a₂| * |b₁|), sq_abs a₁, sq_abs a₂, sq_abs b₁, sq_abs b₂]
    have hprod : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) ≤ (ra * rb) ^ 2 := by
      calc (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2)
          ≤ ra ^ 2 * rb ^ 2 := mul_le_mul ha hb (by positivity) (by positivity)
        _ = (ra * rb) ^ 2 := by ring
    have hsq : (|a₁| * |b₁| + |a₂| * |b₂|) ^ 2 ≤ (ra * rb) ^ 2 := hcs.trans hprod
    nlinarith [mul_nonneg hra hrb, abs_nonneg a₁, abs_nonneg a₂, abs_nonneg b₁, abs_nonneg b₂]
  have ha₁ : |a₁| ≤ ra := by nlinarith [sq_abs a₁, sq_nonneg a₂, abs_nonneg a₁]
  have ha₂ : |a₂| ≤ ra := by nlinarith [sq_abs a₂, sq_nonneg a₁, abs_nonneg a₂]
  have hb₁ : |b₁| ≤ rb := by nlinarith [sq_abs b₁, sq_nonneg b₂, abs_nonneg b₁]
  have hb₂ : |b₂| ≤ rb := by nlinarith [sq_abs b₂, sq_nonneg b₁, abs_nonneg b₂]
  have hsq1 : d₁ ^ 2 ≤ (|a₁| + |b₁| + e₁) ^ 2 := by nlinarith
  have hsq2 : d₂ ^ 2 ≤ (|a₂| + |b₂| + e₂) ^ 2 := by nlinarith
  nlinarith [sq_abs a₁, sq_abs a₂, sq_abs b₁, sq_abs b₂, mul_nonneg he₁ he₂,
             mul_le_mul_of_nonneg_right ha₁ he₁, mul_le_mul_of_nonneg_right ha₂ he₂,
             mul_le_mul_of_nonneg_right hb₁ he₁, mul_le_mul_of_nonneg_right hb₂ he₂]

lemma abs_le_of_sq_le_sq_nn {a r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 ≤ r ^ 2) : |a| ≤ r := by
  nlinarith [sq_abs a, abs_nonneg a]

lemma rnd39_part_a :
    ∀ (M : ArithModel) (L : ArithLibsV5) (A : ArbOps) (prec : ℕ)
      (v : ArbBall) (x : ℝ) (hi lo : Float64Val),
      (∀ mid r : ℝ, 0 ≤ r → ∀ t : ℝ, |t - mid| ≤ r → t ≤ L.arbUpper (mid, r)) →
      (∀ y : ℝ,
        ((2 : ℝ) ^ (-1022 : ℤ) ≤ |y| → |L.arbFloat y - y| ≤ 2 * u * |y|) ∧
        (|y| < (2 : ℝ) ^ (-1022 : ℤ) → |L.arbFloat y - y| ≤ etaMin)) →
      ArbOpsContain A → ArbMem x v → hi.IsFin → NormalisedTest M hi lo →
      WideValidReal ⟨hi, lo, arbPairRad M L A prec v hi lo⟩ x := by
  intro M L A prec v x hi lo hup hflt hA hmem hhi htest
  obtain ⟨hv, hhv, rfl⟩ := isFin_elim hhi

  have hmul_eq : M.mul_rn float64Pow2Neg53 (.finite |hv| (isFloat64_abs hhv)) =
      roundRNVal M.rn M.rn_mem (u * |hv|) := by
    rw [M.mul_rn_eq]; rfl
  have hu_hv_le : M.rn (u * |hv|) ≤ omegaMax := by
    have h01 := (rnd_01 M).1
    have hle : u * |hv| ≤ omegaMax := by
      have hu1 : u ≤ 1 := by unfold u; norm_num
      nlinarith [hhv.2, abs_nonneg hv]
    have h1 := h01.1 hle
    rwa [h01.2.2.1 omegaMax RoundingBallsAux.isFloat64_omegaMax.1] at h1
  have hu_hv_nn : 0 ≤ M.rn (u * |hv|) := by
    have h01 := (rnd_01 M).1
    have h0 := h01.1 (mul_nonneg u_nonneg (abs_nonneg hv))
    rwa [h01.2.2.1 0 isFloat64Unbounded_zero] at h0
  have hmul_fin : M.mul_rn float64Pow2Neg53 (Float64Val.finite hv hhv).abs =
      .finite (M.rn (u * |hv|)) ⟨M.rn_mem _, by rw [abs_of_nonneg hu_hv_nn]; exact hu_hv_le⟩ := by
    simp only [Float64Val.abs, hmul_eq, roundRNVal]
    rw [dif_pos (by rw [abs_of_nonneg hu_hv_nn]; exact hu_hv_le)]
  unfold NormalisedTest at htest
  rw [hmul_fin] at htest
  have hlo_fin : lo.IsFin := by
    cases lo with
    | finite _ _ => trivial
    | posInf => simp [Float64Val.abs, leF] at htest
    | negInf => simp [Float64Val.abs, leF] at htest
    | nan => simp [Float64Val.abs, leF] at htest
  obtain ⟨lv, hlv, rfl⟩ := isFin_elim hlo_fin
  have hlo_le_rn : |lv| ≤ M.rn (u * |hv|) := by
    simpa [Float64Val.abs, leF] using htest

  cases hrad : arbPairRad M L A prec v (.finite hv hhv) (.finite lv hlv) with
  | posInf => trivial
  | negInf => trivial
  | nan => trivial
  | finite rv hrv =>
    have h31 := rnd_31 M L A prec v x (.finite hv hhv) (.finite lv hlv) rv hrv
      hup hflt hA hmem trivial trivial hrad
    simp only [Float64Val.val] at h31
    have hdist : |x - (hv + lv)| ≤ rv := by
      have : x - (hv + lv) = x - hv - lv := by ring
      rw [this]; linarith [etaMin_pos]
    have hdl : 2 * etaMin ≤ rv - |x - (hv + lv)| := by
      have : x - (hv + lv) = x - hv - lv := by ring
      rw [this]; linarith
    have hrv_nn : 0 ≤ rv := by linarith [abs_nonneg (x - (hv + lv)), etaMin_pos]
    refine ⟨hrv_nn, ?_, hdist⟩
    refine ⟨hhv, hlv, hrv, hrv_nn, ?_⟩
    by_cases hnorm : |lv| ≤ u * |hv|
    · exact Or.inl hnorm
    · push Not at hnorm

      have hhv_lt : |hv| < (2 : ℝ) ^ (-969 : ℤ) := by
        by_contra hge
        push Not at hge
        have hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ |hv * (2 : ℝ) ^ (-53 : ℤ)| := by
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
          calc (2 : ℝ) ^ (-1022 : ℤ)
              = (2 : ℝ) ^ (-969 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
                  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ |hv| * (2 : ℝ) ^ (-53 : ℤ) :=
                  mul_le_mul_of_nonneg_right hge (zpow_nonneg (by norm_num) _)
        have hmem_p : IsFloat64Unbounded (u * |hv|) := by
          rcases hhv.1 with ⟨M0, e0, hM0, he0, heq⟩
          refine ⟨|M0|, e0 - 53, by simpa using hM0, ?_, ?_⟩
          ·
            by_contra he_lt
            push Not at he_lt
            have h1 : |hv| < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (e0 : ℤ) := by
              rw [heq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e0)]
              have : (|M0| : ℝ) < (2 : ℝ) ^ (53 : ℤ) := by
                have : |M0| < (2 : ℤ) ^ 53 := by omega
                exact_mod_cast this
              exact mul_lt_mul_of_pos_right this (zpow_pos (by norm_num) e0)
            have h2 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e0 ≤ (2 : ℝ) ^ (-969 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              exact zpow_le_zpow_right₀ (by norm_num) (by omega)
            linarith
          · unfold u
            rw [heq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e0)]
            push_cast
            calc (2 : ℝ) ^ (-53 : ℤ) * (|(M0 : ℝ)| * (2 : ℝ) ^ e0)
                = |(M0 : ℝ)| * ((2 : ℝ) ^ e0 * (2 : ℝ) ^ (-53 : ℤ)) := by ring
              _ = |(M0 : ℝ)| * (2 : ℝ) ^ (e0 - 53) := by
                  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
        have hfix := (rnd_01 M).1.2.2.1 (u * |hv|) hmem_p
        linarith

      obtain ⟨N, hN_eq⟩ := isFloat64Unbounded_int_mul_eta hhv.1
      obtain ⟨m, hm_eq⟩ := isFloat64Unbounded_int_mul_eta hlv.1
      have hN_abs : |hv| = ((|N| : ℤ) : ℝ) * etaMin := by
        rw [hN_eq, abs_mul, abs_of_pos etaMin_pos]; push_cast; rfl
      have hm_abs : |lv| = ((|m| : ℤ) : ℝ) * etaMin := by
        rw [hm_eq, abs_mul, abs_of_pos etaMin_pos]; push_cast; rfl
      have hm_ge1 : (1 : ℤ) ≤ |m| := by
        have : (0 : ℝ) < ((|m| : ℤ) : ℝ) * etaMin := by
          rw [← hm_abs]; exact lt_of_le_of_lt (mul_nonneg u_nonneg (abs_nonneg hv)) hnorm
        have hpos : (0 : ℤ) < |m| := by
          have : (0 : ℝ) < ((|m| : ℤ) : ℝ) := by nlinarith [etaMin_pos]
          exact_mod_cast this
        omega

      have hsub_err : M.rn (u * |hv|) ≤ u * |hv| + etaMin / 2 := by
        have hlt : u * |hv| < (2 : ℝ) ^ (-1022 : ℤ) := by
          unfold u
          calc (2 : ℝ) ^ (-53 : ℤ) * |hv|
              < (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-969 : ℤ) :=
                mul_lt_mul_of_pos_left hhv_lt (zpow_pos (by norm_num) _)
            _ = (2 : ℝ) ^ (-1022 : ℤ) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have hbd := ((rnd_01 M).2.2.2.1 (u * |hv|)).2
        have hmax : max (u * |u * (|hv|)|) (etaMin / 2) = etaMin / 2 := by
          refine max_eq_right ?_
          rw [abs_of_nonneg (mul_nonneg u_nonneg (abs_nonneg hv))]
          have : u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin / 2 := by
            unfold u etaMin
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                show (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) by
                  rw [zpow_neg_one, div_eq_mul_inv],
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
          nlinarith [u_pos]
        rw [hmax] at hbd
        linarith [(abs_le.mp hbd).2]
      have hineq_R : ((|m| : ℤ) : ℝ) - (1 : ℝ) / 2 ≤ ((|N| : ℤ) : ℝ) / (2 : ℝ) ^ (53 : ℕ) := by
        have h1 : ((|m| : ℤ) : ℝ) * etaMin ≤ u * (((|N| : ℤ) : ℝ) * etaMin) + etaMin / 2 := by
          rw [← hm_abs, ← hN_abs]; linarith
        have hu53 : u = 1 / (2 : ℝ) ^ (53 : ℕ) := by unfold u; norm_num
        rw [hu53] at h1
        nlinarith [etaMin_pos]
      have hineq_Z : (2 * |m| - 1) * (2 : ℤ) ^ 52 ≤ |N| := by
        have h2 : (((2 * |m| - 1) * (2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by
          have : (2 : ℝ) ^ (53 : ℕ) = 2 * (2 : ℝ) ^ (52 : ℕ) := by norm_num
          have h1 : (((|m| : ℤ) : ℝ) - (1 : ℝ) / 2) * (2 : ℝ) ^ (53 : ℕ) ≤ ((|N| : ℤ) : ℝ) := by
            have hp : (0 : ℝ) < (2 : ℝ) ^ (53 : ℕ) := by positivity
            exact (le_div_iff₀ hp).mp hineq_R
          rw [Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_one]
          linarith
        exact_mod_cast h2
      have hN_ge : max (2 * |m| - 2) 1 * (2 : ℤ) ^ 52 + 1 ≤ |N| := by
        by_cases hm1 : |m| = 1
        · rw [hm1] at hineq_Z ⊢
          have hN_ge52 : (2 : ℤ) ^ 52 ≤ |N| := by omega
          by_contra hlt
          have hNeq : |N| = (2 : ℤ) ^ 52 := by omega
          have hu_eq : u * |hv| = etaMin / 2 := by
            rw [hN_abs, hNeq]; unfold u; push_cast; norm_num; ring
          rw [hu_eq, rn_half_eta_eq_zero M] at hlo_le_rn
          linarith [abs_nonneg lv, mul_nonneg u_nonneg (abs_nonneg hv)]
        · have hm2 : 2 ≤ |m| := by omega
          have hmax : max (2 * |m| - 2) 1 = 2 * |m| - 2 := max_eq_left (by omega)
          rw [hmax]
          have : (2 : ℤ) ^ 52 ≥ 1 := by norm_num
          nlinarith
      exact Or.inr ⟨0, |m|, |N|, le_rfl, hm_ge1,
        by simpa using hN_abs, by simpa using hm_abs, hN_ge,
        Or.inr (by simpa using hdl)⟩

lemma wideSizeCond_part_a {h l r dl : ℝ} (hS : WideSizeCond h l r dl) :
    |l| ≤ (2 - u) * u * |h| := by
  rcases hS with ⟨_, _, _, _, hcase | ⟨g, m, M, hg, hm, hheq, hleq, hM, _⟩⟩
  · nlinarith [mul_nonneg u_nonneg (abs_nonneg h), u_pos, show u ≤ 1 by unfold u; norm_num]
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ g * etaMin := by positivity [etaMin_pos]
    rw [hheq, hleq]
    have key : (m : ℝ) ≤ (2 - u) * u * (M : ℝ) := by
      unfold u
      have hcast : ((m : ℤ) * (2 : ℤ) ^ 106 : ℤ) ≤ ((2 : ℤ) ^ 54 - 1) * M := by
        by_cases hm1 : m = 1
        · subst hm1
          have hM1 : (2 : ℤ) ^ 52 + 1 ≤ M :=
            le_trans (by norm_num : (2 : ℤ) ^ 52 + 1 ≤ max (2 * 1 - 2) 1 * (2 : ℤ) ^ 52 + 1) hM
          nlinarith
        · by_cases hm2 : m = 2
          · subst hm2
            have hM2 : (2 : ℤ) ^ 53 + 1 ≤ M :=
              le_trans (by norm_num : (2 : ℤ) ^ 53 + 1 ≤ max (2 * 2 - 2) 1 * (2 : ℤ) ^ 52 + 1) hM
            nlinarith
          · have hm3 : 3 ≤ m := by omega
            have hmax : (2 * m - 2 : ℤ) ≤ max (2 * m - 2) 1 := le_max_left _ _
            have hM3 : (2 * m - 2) * (2 : ℤ) ^ 52 + 1 ≤ M := by nlinarith
            nlinarith
      have hcastR : (m : ℝ) * (2 : ℝ) ^ (106 : ℕ) ≤ ((2 : ℝ) ^ (54 : ℕ) - 1) * (M : ℝ) := by
        exact_mod_cast hcast
      have h2 : (2 - (2 : ℝ) ^ (-53 : ℤ)) * (2 : ℝ) ^ (-53 : ℤ) =
          ((2 : ℝ) ^ (54 : ℕ) - 1) / (2 : ℝ) ^ (106 : ℕ) := by norm_num
      rw [h2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc (m : ℝ) * (2 : ℝ) ^ g * etaMin
        = (m : ℝ) * ((2 : ℝ) ^ g * etaMin) := by ring
      _ ≤ ((2 - u) * u * (M : ℝ)) * ((2 : ℝ) ^ g * etaMin) :=
          mul_le_mul_of_nonneg_right key hpos.le
      _ = (2 - u) * u * ((M : ℝ) * (2 : ℝ) ^ g * etaMin) := by ring

lemma wideSizeCond_lo_le_two_u {h l r dl : ℝ} (hS : WideSizeCond h l r dl) :
    |l| ≤ 2 * u * |h| := by
  have h1 := wideSizeCond_part_a hS
  have hcoef : (2 - u) * u ≤ 2 * u := by nlinarith [u_nonneg]
  exact h1.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg h))

lemma wideSizeCond_part_b {h l r dl : ℝ} (hS : WideSizeCond h l r dl) :
    |l| - u * |h| ≤ max ((2 : ℝ) ^ (-74 : ℤ) * r) (dl / 2) := by
  rcases hS with ⟨_, _, _, hr, hcase | ⟨g, m, M, _, hm, hheq, hleq, hM, hbound⟩⟩
  · have : 0 ≤ (2 : ℝ) ^ (-74 : ℤ) * r := by positivity
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [hheq, hleq]
    have hMge : (m - 1 : ℤ) * (2 : ℤ) ^ 53 ≤ M := by
      have h1 : (2 * m - 2 : ℤ) ≤ max (2 * m - 2) 1 := le_max_left _ _
      nlinarith
    have hMgeR : ((m : ℝ) - 1) * (2 : ℝ) ^ (53 : ℕ) ≤ (M : ℝ) := by exact_mod_cast hMge
    have hsub : (m : ℝ) - u * (M : ℝ) ≤ 1 := by
      unfold u
      have huM : ((m : ℝ) - 1) ≤ (2 : ℝ) ^ (-53 : ℤ) * (M : ℝ) := by
        rw [show (2 : ℝ) ^ (-53 : ℤ) = ((2 : ℝ) ^ (53 : ℕ))⁻¹ by norm_num,
            inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact hMgeR
      linarith
    have hstep : (m : ℝ) * (2 : ℝ) ^ g * etaMin - u * ((M : ℝ) * (2 : ℝ) ^ g * etaMin) ≤
        (2 : ℝ) ^ g * etaMin := by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ g * etaMin := by positivity [etaMin_nonneg]
      calc (m : ℝ) * (2 : ℝ) ^ g * etaMin - u * ((M : ℝ) * (2 : ℝ) ^ g * etaMin)
          = ((m : ℝ) - u * (M : ℝ)) * ((2 : ℝ) ^ g * etaMin) := by ring
        _ ≤ 1 * ((2 : ℝ) ^ g * etaMin) := mul_le_mul_of_nonneg_right hsub hpos
        _ = (2 : ℝ) ^ g * etaMin := one_mul _
    rcases hbound with hrbound | hdlbound
    · refine hstep.trans (le_trans ?_ (le_max_left _ _))
      have heta : etaMin = (2 : ℝ) ^ (-74 : ℤ) * (2 : ℝ) ^ (-1000 : ℤ) := by
        unfold etaMin; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      calc (2 : ℝ) ^ g * etaMin
          = (2 : ℝ) ^ (-74 : ℤ) * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-1000 : ℤ)) := by rw [heta]; ring
        _ ≤ (2 : ℝ) ^ (-74 : ℤ) * r := mul_le_mul_of_nonneg_left hrbound (by positivity)
    · refine hstep.trans (le_trans ?_ (le_max_right _ _))
      have h2 : (2 : ℝ) ^ (g + 1) * etaMin = 2 * ((2 : ℝ) ^ g * etaMin) := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      linarith

lemma wideSizeCond_part_c {h l r dl : ℝ} (hS : WideSizeCond h l r dl) (hh : h = 0) : l = 0 := by
  rcases hS with ⟨_, _, _, _, hcase | ⟨g, m, M, _, hm, hheq, _, hM, _⟩⟩
  · subst hh; simp only [abs_zero, mul_zero, abs_nonpos_iff] at hcase; exact hcase
  · have hMpos : (0 : ℤ) < M := by
      have : (1 : ℤ) ≤ max (2 * m - 2) 1 := le_max_right _ _
      nlinarith
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hpos : (0 : ℝ) < (M : ℝ) * (2 : ℝ) ^ g * etaMin := by positivity [etaMin_pos]
    rw [hh, abs_zero] at hheq; linarith

lemma wideSizeCond_mono {h l r r' dl dl' : ℝ}
    (hfr' : IsFloat64 r') (hr : r ≤ r') (hdl : dl ≤ dl') (hS : WideSizeCond h l r dl) :
    WideSizeCond h l r' dl' := by
  rcases hS with ⟨hh, hl, _, hr0, hcase | ⟨g, m, M, hg, hm, hheq, hleq, hM, hb⟩⟩
  · exact ⟨hh, hl, hfr', le_trans hr0 hr, Or.inl hcase⟩
  · refine ⟨hh, hl, hfr', le_trans hr0 hr, Or.inr ⟨g, m, M, hg, hm, hheq, hleq, hM, ?_⟩⟩
    rcases hb with hb | hb
    · exact Or.inl (hb.trans hr)
    · exact Or.inr (hb.trans hdl)

lemma wideSizeCond_neg {h l r dl : ℝ} (hS : WideSizeCond h l r dl) :
    WideSizeCond (-h) (-l) r dl := by
  rcases hS with ⟨hh, hl, hr, hr0, hdisj⟩
  exact ⟨isFloat64_neg hh, isFloat64_neg hl, hr, hr0, by simpa [abs_neg] using hdisj⟩

lemma wideSizeCond_of_le_u {h l r dl : ℝ}
    (hh : IsFloat64 h) (hl : IsFloat64 l) (hr : IsFloat64 r) (hr0 : 0 ≤ r)
    (hle : |l| ≤ u * |h|) : WideSizeCond h l r dl :=
  ⟨hh, hl, hr, hr0, Or.inl hle⟩

lemma wideSizeCond_zero_zero {r dl : ℝ} (hr : IsFloat64 r) (hr0 : 0 ≤ r) :
    WideSizeCond 0 0 r dl :=
  wideSizeCond_of_le_u isFloat64_zero isFloat64_zero hr hr0 (by simp)

lemma wideSizeCond_sizeExcess_mem_Ico {h l r dl : ℝ} (hS : WideSizeCond h l r dl) :
    0 ≤ sizeExcess h l ∧ sizeExcess h l ≤ 1 := by
  have h1 := wideSizeCond_part_a hS
  unfold sizeExcess sizeAlpha
  refine ⟨le_max_right _ _, max_le ?_ (by norm_num)⟩
  split_ifs with hh
  · norm_num
  · have hdiv : |l| / (u * |h|) ≤ 2 - u := (div_le_iff₀ (mul_pos u_pos (abs_pos.mpr hh))).mpr (by linarith)
    linarith [u_nonneg]

lemma wideSizeCond_abs_lo_le_one_add_excess {h l r dl : ℝ} (hS : WideSizeCond h l r dl) :
    |l| ≤ (1 + sizeExcess h l) * u * |h| := by
  by_cases hh : h = 0
  · simp [hh, wideSizeCond_part_c hS hh]
  · have hpos : 0 < u * |h| := mul_pos u_pos (abs_pos.mpr hh)
    have hle : sizeAlpha h l ≤ 1 + sizeExcess h l := by
      unfold sizeExcess; linarith [le_max_left (sizeAlpha h l - 1) 0]
    have halpha : sizeAlpha h l * (u * |h|) = |l| := by
      unfold sizeAlpha; rw [if_neg hh]; field_simp [u_pos.ne', (abs_pos.mpr hh).ne']
    calc |l| = sizeAlpha h l * (u * |h|) := halpha.symm
      _ ≤ (1 + sizeExcess h l) * (u * |h|) := mul_le_mul_of_nonneg_right hle hpos.le
      _ = (1 + sizeExcess h l) * u * |h| := by ring

lemma wideSizeCond_sizeExcess_mul_abs_le {h l r dl : ℝ} (hdl : 0 ≤ dl) (hS : WideSizeCond h l r dl) :
    sizeExcess h l * |h| ≤ (2 : ℝ) ^ (-21 : ℤ) * r + dl / (2 * u) := by
  have hr : 0 ≤ r := hS.2.2.2.1
  by_cases hh : h = 0
  · subst hh; simp only [abs_zero, mul_zero]; positivity [u_pos]
  · unfold sizeExcess sizeAlpha
    rw [if_neg hh]
    have habs : 0 < |h| := abs_pos.mpr hh
    have h1 : max (|l| / (u * |h|) - 1) 0 * |h| = max (|l| - u * |h|) 0 / u := by
      rcases le_or_gt (|l| / (u * |h|) - 1) 0 with hle | hgt
      · rw [max_eq_right hle, zero_mul]
        have hle' : |l| - u * |h| ≤ 0 := by
          have := (div_le_one (mul_pos u_pos habs)).mp (by linarith); linarith
        rw [max_eq_right hle', zero_div]
      · rw [max_eq_left hgt.le]
        have hge' : 0 ≤ |l| - u * |h| := by
          have := (one_le_div (mul_pos u_pos habs)).mp (by linarith); linarith
        rw [max_eq_left hge']; field_simp [u_pos.ne', habs.ne']
    rw [h1]
    have hb := wideSizeCond_part_b hS
    have hmax : max (|l| - u * |h|) 0 ≤ (2 : ℝ) ^ (-74 : ℤ) * r + dl / 2 :=
      max_le (hb.trans (max_le (by linarith) (by linarith [show 0 ≤ (2 : ℝ) ^ (-74 : ℤ) * r by positivity]))) (by positivity)
    calc max (|l| - u * |h|) 0 / u
        ≤ ((2 : ℝ) ^ (-74 : ℤ) * r + dl / 2) / u := div_le_div_of_nonneg_right hmax u_pos.le
      _ = ((2 : ℝ) ^ (-74 : ℤ) / u) * r + dl / (2 * u) := by ring
      _ = (2 : ℝ) ^ (-21 : ℤ) * r + dl / (2 * u) := by unfold u; norm_num

lemma wide_excess_part_absorb {K h l r dl mb : ℝ}
    (hK : K ≤ 8200) (hdl : 0 ≤ dl) (hmb : 0 ≤ mb) (hS : WideSizeCond h l r dl) :
    K * u ^ 2 * (sizeExcess h l * |h|) * mb ≤ (u ^ 2 * r / 2 + dl / 4) * mb := by
  have hr : 0 ≤ r := hS.2.2.2.1
  have hEx := wideSizeCond_sizeExcess_mul_abs_le hdl hS
  have hKu_r : K * (2 : ℝ) ^ (-21 : ℤ) ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (-21 : ℤ) = 1 / 2097152 := by norm_num
    rw [this]; linarith
  have hKu_d : K * u / 2 ≤ 1 / 4 := by
    unfold u; norm_num at hK ⊢; linarith
  by_cases hKnn : 0 ≤ K
  · have h1 : K * u ^ 2 * (sizeExcess h l * |h|) ≤
        K * u ^ 2 * ((2 : ℝ) ^ (-21 : ℤ) * r + dl / (2 * u)) :=
      mul_le_mul_of_nonneg_left hEx (by positivity)
    have h2 : K * u ^ 2 * ((2 : ℝ) ^ (-21 : ℤ) * r + dl / (2 * u)) =
        (K * (2 : ℝ) ^ (-21 : ℤ)) * (u ^ 2 * r) + (K * u / 2) * dl := by
      field_simp [u_pos.ne']
    have h3 : K * u ^ 2 * (sizeExcess h l * |h|) ≤ u ^ 2 * r / 2 + dl / 4 := by
      nlinarith [mul_nonneg (sq_nonneg u) hr]
    exact mul_le_mul_of_nonneg_right h3 hmb
  · have hneg : K ≤ 0 := le_of_not_ge hKnn
    have hnonneg : 0 ≤ sizeExcess h l * |h| := mul_nonneg (le_max_right _ _) (abs_nonneg h)
    have hlhs : K * u ^ 2 * (sizeExcess h l * |h|) * mb ≤ 0 := by
      have : K * u ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg u)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg this hnonneg) hmb
    have hrhs : 0 ≤ (u ^ 2 * r / 2 + dl / 4) * mb := by positivity
    linarith

lemma wideSizeCond_complex_excess_le {h₁ l₁ h₂ l₂ r dl : ℝ} (hdl : 0 ≤ dl)
    (hS₁ : WideSizeCond h₁ l₁ r dl) (hS₂ : WideSizeCond h₂ l₂ r dl) :
    complexExcess h₁ l₁ h₂ l₂ ≤ (2 : ℝ) ^ (-20 : ℤ) * r + dl / u := by
  unfold complexExcess
  have h1 := wideSizeCond_sizeExcess_mul_abs_le hdl hS₁
  have h2 := wideSizeCond_sizeExcess_mul_abs_le hdl hS₂
  have heq : (2 : ℝ) ^ (-21 : ℤ) * r + (2 : ℝ) ^ (-21 : ℤ) * r = (2 : ℝ) ^ (-20 : ℤ) * r := by
    norm_num; ring
  have hdeq : dl / (2 * u) + dl / (2 * u) = dl / u := by ring
  linarith

lemma wideSizeCond_complexMag_le {h₁ l₁ h₂ l₂ r dl : ℝ}
    (hS₁ : WideSizeCond h₁ l₁ r dl) (hS₂ : WideSizeCond h₂ l₂ r dl) :
    ‖(⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖ ≤ (|h₁| + |l₁|) + (|h₂| + |l₂|) ∧
    (|h₁| + |l₁|) + (|h₂| + |l₂|) ≤ (1 + 2 * u - u ^ 2) * complexMagExact h₁ h₂ := by
  constructor
  · calc ‖(⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖
        ≤ |h₁ + l₁| + |h₂ + l₂| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ (|h₁| + |l₁|) + (|h₂| + |l₂|) := add_le_add (abs_add_le h₁ l₁) (abs_add_le h₂ l₂)
  · unfold complexMagExact
    linarith [wideSizeCond_part_a hS₁, wideSizeCond_part_a hS₂]

lemma wideSizeCond_abs_mid_ge {h l r dl : ℝ} (hS : WideSizeCond h l r dl) :
    (1 - 2 * u) * |h| ≤ |h + l| := by
  have hl := wideSizeCond_lo_le_two_u hS
  have htri : |h| ≤ |h + l| + |l| := by
    calc |h| = |(h + l) - l| := by ring_nf
      _ ≤ |h + l| + |l| := abs_sub _ _
  linarith

lemma wideSizeCond_complex_norm_ge_half {h₁ l₁ h₂ l₂ r dl : ℝ}
    (hS₁ : WideSizeCond h₁ l₁ r dl) (hS₂ : WideSizeCond h₂ l₂ r dl) :
    (1 / 2 : ℝ) * (|h₁| + |h₂|) ≤ ‖(⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖ := by
  have h1 := wideSizeCond_abs_mid_ge hS₁
  have h2 := wideSizeCond_abs_mid_ge hS₂
  have hsq : (1 / 2 * (|h₁| + |h₂|)) ^ 2 ≤ (h₁ + l₁) ^ 2 + (h₂ + l₂) ^ 2 := by
    have hs1 : (1 - 2 * u) * |h₁| ≥ 0 := by
      have : 0 ≤ 1 - 2 * u := by unfold u; norm_num
      exact mul_nonneg this (abs_nonneg _)
    have hs2 : (1 - 2 * u) * |h₂| ≥ 0 := by
      have : 0 ≤ 1 - 2 * u := by unfold u; norm_num
      exact mul_nonneg this (abs_nonneg _)
    have hsq1 : ((1 - 2 * u) * |h₁|) ^ 2 ≤ (h₁ + l₁) ^ 2 := by
      nlinarith [sq_abs (h₁ + l₁), abs_nonneg (h₁ + l₁)]
    have hsq2 : ((1 - 2 * u) * |h₂|) ^ 2 ≤ (h₂ + l₂) ^ 2 := by
      nlinarith [sq_abs (h₂ + l₂), abs_nonneg (h₂ + l₂)]
    have hcoef : (1 / 2 : ℝ) ^ 2 ≤ (1 - 2 * u) ^ 2 / 2 := by unfold u; norm_num
    nlinarith [sq_nonneg (|h₁| - |h₂|), sq_nonneg (|h₁| + |h₂|)]
  have hnorm_sq : ‖(⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖ ^ 2 = (h₁ + l₁) ^ 2 + (h₂ + l₂) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  nlinarith [norm_nonneg (⟨h₁ + l₁, h₂ + l₂⟩ : ℂ), abs_nonneg h₁, abs_nonneg h₂]

lemma widePart_mono {hc lc : Float64Val} {r rs dl dls xc : ℝ}
    (hfrs : IsFloat64 rs) (hrs : r ≤ rs) (hdl : dl ≤ dls) (hv : WidePart hc lc r dl xc) :
    WidePart hc lc rs dls xc := by
  cases hc with
  | finite h hh =>
    cases lc with
    | finite l hl => exact wideSizeCond_mono hfrs hrs hdl hv
    | _ => exact hv
  | posInf =>
    cases lc with
    | finite _ _ => exact le_trans (neg_le_neg hrs) hv
    | _ => trivial
  | negInf =>
    cases lc with
    | finite _ _ => exact le_trans hv hrs
    | _ => trivial
  | nan => trivial

lemma widePart_neg {hc lc : Float64Val} {r dl xc : ℝ}
    (hp : WidePart hc lc r dl xc) : WidePart hc.neg lc.neg r dl (-xc) := by
  cases hc <;> cases lc <;> simp only [Float64Val.neg, WidePart] at hp ⊢
  all_goals first | exact wideSizeCond_neg hp | linarith

lemma widePart_of_validPart {hc lc : Float64Val} {r dl xc : ℝ}
    (hp : ValidPart hc lc r xc) : WidePart hc lc r dl xc := by
  cases hc <;> cases lc <;> first | exact hp | exact wideSizeCond_of_sizeCond dl hp

lemma widePart_isFin_snd {hc lc : Float64Val} {r dl xc : ℝ}
    (hv : WidePart hc lc r dl xc) (hfin : hc.IsFin) :
    ∃ h hh l hl, hc = .finite h hh ∧ lc = .finite l hl ∧ WideSizeCond h l r dl := by
  cases hc with
  | finite h hh =>
    cases lc with
    | finite l hl => exact ⟨h, hh, l, hl, rfl, rfl, hv⟩
    | _ => simp [WidePart] at hv
  | _ => simp [Float64Val.IsFin] at hfin

lemma wideValidReal_rad_nn {a : RealBall} {x : ℝ} (h : WideValidReal a x) :
    ∀ v hv, a.rad = .finite v hv → 0 ≤ v := by
  intro v hv hr; unfold WideValidReal at h; rw [hr] at h; exact h.1

lemma wideValidComplex_rad_nn {a : ComplexBall} {x : ℂ} (h : WideValidComplex a x) :
    ∀ v hv, a.rad = .finite v hv → 0 ≤ v := by
  intro v hv hr; unfold WideValidComplex at h; rw [hr] at h; exact h.1

lemma wideValidReal_to_part {a : RealBall} {x r dl : ℝ} {hr : IsFloat64 r}
    (hva : WideValidReal a x) (hra : a.rad = .finite r hr)
    (hdl : r - |x - (a.hi.val + a.lo.val)| ≤ dl) :
    WidePart a.hi a.lo r dl x := by
  unfold WideValidReal at hva; rw [hra] at hva
  cases hh : a.hi <;> cases hl : a.lo <;> simp only [hh, hl, WidePart, Float64Val.val] at hva hdl ⊢
  · exact wideSizeCond_mono hr le_rfl hdl hva.2.1
  all_goals exact hva.2

lemma wideValidReal_fin_snd {a : RealBall} {x r : ℝ} {hr : IsFloat64 r}
    (hva : WideValidReal a x) (hra : a.rad = .finite r hr) (hfin : a.hi.IsFin) :
    ∃ h hh l hl, a.hi = .finite h hh ∧ a.lo = .finite l hl ∧
      WideSizeCond h l r (r - |x - (h + l)|) ∧ |x - (h + l)| ≤ r := by
  unfold WideValidReal at hva; rw [hra] at hva
  cases hh : a.hi with
  | finite h hhf =>
    cases hl : a.lo with
    | finite l hlf =>
      simp only [hh, hl] at hva
      exact ⟨h, hhf, l, hlf, rfl, rfl, hva.2.1, hva.2.2⟩
    | _ => simp [hh, hl] at hva
  | _ => simp [hh, Float64Val.IsFin] at hfin

lemma wideValidComplex_fin_snd {a : ComplexBall} {x : ℂ} {r : ℝ} {hr : IsFloat64 r}
    (hva : WideValidComplex a x) (hra : a.rad = .finite r hr)
    (hhi : a.hi.IsFin) (hihi : a.ihi.IsFin) :
    ∃ h₁ hh₁ l₁ hl₁ h₂ hh₂ l₂ hl₂,
      a.hi = .finite h₁ hh₁ ∧ a.lo = .finite l₁ hl₁ ∧
      a.ihi = .finite h₂ hh₂ ∧ a.ilo = .finite l₂ hl₂ ∧
      let d := ‖x - (⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖
      0 ≤ r ∧ d ≤ r ∧
      WideSizeCond h₁ l₁ r (r - d) ∧ WideSizeCond h₂ l₂ r (r - d) := by
  unfold WideValidComplex at hva; rw [hra] at hva
  cases h1 : a.hi with
  | finite h₁ hh₁ =>
    cases l1 : a.lo with
    | finite l₁ hl₁ =>
      cases h2 : a.ihi with
      | finite h₂ hh₂ =>
        cases l2 : a.ilo with
        | finite l₂ hl₂ =>
          simp only [h1, l1, h2, l2, WidePart] at hva
          have hd_eq : Real.sqrt (partErrSq (.finite h₁ hh₁) (.finite l₁ hl₁) x.re +
              partErrSq (.finite h₂ hh₂) (.finite l₂ hl₂) x.im) =
              ‖x - (⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖ := by
            simp only [partErrSq, Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im]
            congr 1; ring
          rw [hd_eq] at hva
          exact ⟨h₁, hh₁, l₁, hl₁, h₂, hh₂, l₂, hl₂, rfl, rfl, rfl, rfl,
            hva.1, hva.2.1, hva.2.2.1, hva.2.2.2⟩
        | _ => simp [h1, l1, h2, l2, WidePart] at hva
      | _ => simp [h2, Float64Val.IsFin] at hihi
    | _ => simp [h1, l1, WidePart] at hva
  | _ => simp [h1, Float64Val.IsFin] at hhi

lemma wide_rnd_08_real (M : ArithModel) (a : RealBall) (x : ℝ) (hval : WideValidReal a x) :
    (∀ Av hAv, midBound M (magReal a) = .finite Av hAv →
      ∃ h hv, a.hi = .finite h hv ∧ (1 + 2 * u) * |h| ≤ Av ∧
        (∀ r hr, a.rad = .finite r hr →
          ∃ l hl, a.lo = .finite l hl ∧ |h + l| + u ^ 2 * |h| ≤ (1 + 2 * u) * |h|)) ∧
    (∀ Bv hBv, ballBoundReal M a = .finite Bv hBv →
      ∃ h hv l hl r hr, a.hi = .finite h hv ∧ a.lo = .finite l hl ∧ a.rad = .finite r hr ∧
        |x| ≤ Bv) := by
  have hrnd02 := (rnd_02 M).2
  have hu2 : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by unfold u; norm_num
  have hp52 : ∃ h, float64Pow2Neg52 = .finite ((2 : ℝ) ^ (-52 : ℤ)) h := ⟨_, rfl⟩
  constructor
  · intro Av hAv hmb
    let e : PosRUExpr := .fma (.leaf (magReal a)) (.leaf float64Pow2Neg52) (.leaf (magReal a))
    have hnn : e.AllLeavesNonneg := by
      refine ⟨?_, ?_, ?_⟩
      · intro y hy h; obtain ⟨z, _, _, rfl⟩ := float64Val_abs_finite hy h; exact abs_nonneg z
      · intro y hy h; obtain ⟨_, hp⟩ := hp52; rw [hp] at h; cases h; positivity
      · intro y hy h; obtain ⟨z, _, _, rfl⟩ := float64Val_abs_finite hy h; exact abs_nonneg z
    obtain ⟨hfin, hle, _⟩ := hrnd02 e hnn Av hAv hmb
    obtain ⟨m, hm, hmeq⟩ := isFin_elim hfin.2.1
    obtain ⟨p, hp, hpeq⟩ := isFin_elim hfin.2.2.1
    obtain ⟨h, hv, hhi, hmeq'⟩ := float64Val_abs_finite hm hmeq
    obtain ⟨_, hp'eq⟩ := hp52; rw [hp'eq] at hpeq; cases hpeq
    have hAv_ge : (1 + 2 * u) * |h| ≤ Av := by
      simp only [e, PosRUExpr.evalExact, hmeq, hp'eq, Float64Val.val, hmeq'] at hle
      linarith [show |h| * (2 : ℝ) ^ (-52 : ℤ) + |h| = (1 + 2 * u) * |h| by rw [hu2]; ring]
    refine ⟨h, hv, hhi, hAv_ge, ?_⟩
    intro r hr hrad
    obtain ⟨h', hh', l, hl, hhi', hlo, hsz, _⟩ :=
      wideValidReal_fin_snd hval hrad (by simp [hhi, Float64Val.IsFin])
    rw [hhi] at hhi'; cases hhi'
    refine ⟨l, hl, hlo, ?_⟩
    have ha := wideSizeCond_part_a hsz
    linarith [abs_add_le h l]
  · intro Bv hBv hbb
    let e : PosRUExpr :=
      .add (.fma (.leaf (magReal a)) (.leaf float64Pow2Neg52) (.leaf (magReal a))) (.leaf a.rad)
    have hnn : e.AllLeavesNonneg := by
      refine ⟨⟨?_, ?_, ?_⟩, wideValidReal_rad_nn hval⟩
      · intro y hy h; obtain ⟨z, _, _, rfl⟩ := float64Val_abs_finite hy h; exact abs_nonneg z
      · intro y hy h; obtain ⟨_, hp⟩ := hp52; rw [hp] at h; cases h; positivity
      · intro y hy h; obtain ⟨z, _, _, rfl⟩ := float64Val_abs_finite hy h; exact abs_nonneg z
    obtain ⟨hfin, hle, _⟩ := hrnd02 e hnn Bv hBv hbb
    obtain ⟨m, hm, hmeq⟩ := isFin_elim hfin.2.1.2.1
    obtain ⟨p, hp, hpeq⟩ := isFin_elim hfin.2.1.2.2.1
    obtain ⟨r, hr, hrad⟩ := isFin_elim hfin.2.2
    obtain ⟨h, hv, hhi, hmeq'⟩ := float64Val_abs_finite hm hmeq
    obtain ⟨_, hp'eq⟩ := hp52; rw [hp'eq] at hpeq; cases hpeq
    obtain ⟨h', _, l, hl, hhi', hlo, hsz, herr⟩ :=
      wideValidReal_fin_snd hval hrad (by simp [hhi, Float64Val.IsFin])
    rw [hhi] at hhi'; cases hhi'
    have hBv_ge : |h| * (2 : ℝ) ^ (-52 : ℤ) + |h| + r ≤ Bv := by
      simpa [e, PosRUExpr.evalExact, hmeq, hp'eq, hrad, Float64Val.val, hmeq'] using hle
    have hhl : |h + l| ≤ (1 + 2 * u) * |h| := by
      have := abs_add_le h l
      linarith [wideSizeCond_part_a hsz, mul_nonneg (sq_nonneg u) (abs_nonneg h)]
    have hx : |x| ≤ |h + l| + r := by
      have := abs_add_le (x - (h + l)) (h + l)
      rw [sub_add_cancel] at this; linarith
    refine ⟨h, hv, l, hl, r, hr, hhi, hlo, hrad, ?_⟩
    linarith [show |h| * (2 : ℝ) ^ (-52 : ℤ) + |h| = (1 + 2 * u) * |h| by rw [hu2]; ring]

lemma wide_rnd_08_complex (M : ArithModel) (a : ComplexBall) (x : ℂ) (hval : WideValidComplex a x) :
    (∀ Av hAv, midBound M (magComplex M a) = .finite Av hAv →
      ∃ h₁ hv₁ h₂ hv₂, a.hi = .finite h₁ hv₁ ∧ a.ihi = .finite h₂ hv₂ ∧
        (1 + 2 * u) * complexMagExact h₁ h₂ ≤ Av ∧
        (∀ r hr, a.rad = .finite r hr →
          ∃ l₁ hl₁ l₂ hl₂, a.lo = .finite l₁ hl₁ ∧ a.ilo = .finite l₂ hl₂ ∧
            ‖(⟨h₁ + l₁, h₂ + l₂⟩ : ℂ)‖ + u ^ 2 * complexMagExact h₁ h₂ ≤
              (1 + 2 * u) * complexMagExact h₁ h₂)) ∧
    (∀ Bv hBv, ballBoundComplex M a = .finite Bv hBv →
      ∃ h₁ hv₁ l₁ hl₁ h₂ hv₂ l₂ hl₂ r hr,
        a.hi = .finite h₁ hv₁ ∧ a.lo = .finite l₁ hl₁ ∧
        a.ihi = .finite h₂ hv₂ ∧ a.ilo = .finite l₂ hl₂ ∧ a.rad = .finite r hr ∧
        ‖x‖ ≤ Bv) := by
  have hrnd02 := (rnd_02 M).2
  have hu2 : (2 : ℝ) ^ (-52 : ℤ) = 2 * u := by unfold u; norm_num
  have hp52 : ∃ h, float64Pow2Neg52 = .finite ((2 : ℝ) ^ (-52 : ℤ)) h := ⟨_, rfl⟩
  let eM : PosRUExpr := .add (.leaf a.hi.abs) (.leaf a.ihi.abs)
  have hnnM : eM.AllLeavesNonneg := ⟨abs_allLeavesNonneg a.hi, abs_allLeavesNonneg a.ihi⟩
  constructor
  · intro Av hAv hmb
    let e : PosRUExpr := .fma eM (.leaf float64Pow2Neg52) eM
    have hnn : e.AllLeavesNonneg :=
      ⟨hnnM, fun y hy h => by obtain ⟨_, hp⟩ := hp52; rw [hp] at h; cases h; positivity, hnnM⟩
    obtain ⟨hfin, hle, _⟩ := hrnd02 e hnn Av hAv hmb
    obtain ⟨m₁, hm₁, hm₁eq⟩ := isFin_elim hfin.2.1.2.1
    obtain ⟨m₂, hm₂, hm₂eq⟩ := isFin_elim hfin.2.1.2.2
    obtain ⟨p, hp, hpeq⟩ := isFin_elim hfin.2.2.1
    obtain ⟨h₁, hv₁, hhi₁, hm₁eq'⟩ := float64Val_abs_finite hm₁ hm₁eq
    obtain ⟨h₂, hv₂, hhi₂, hm₂eq'⟩ := float64Val_abs_finite hm₂ hm₂eq
    obtain ⟨_, hp'eq⟩ := hp52; rw [hp'eq] at hpeq; cases hpeq
    have hAv_ge : (1 + 2 * u) * complexMagExact h₁ h₂ ≤ Av := by
      have hle' : (|h₁| + |h₂|) * (2 : ℝ) ^ (-52 : ℤ) + (|h₁| + |h₂|) ≤ Av := by
        simpa [e, eM, PosRUExpr.evalExact, hm₁eq, hm₂eq, hp'eq, Float64Val.val, hm₁eq', hm₂eq'] using hle
      rw [complexMagExact]
      linarith [show (|h₁| + |h₂|) * (2 : ℝ) ^ (-52 : ℤ) + (|h₁| + |h₂|) =
        (1 + 2 * u) * (|h₁| + |h₂|) by rw [hu2]; ring]
    refine ⟨h₁, hv₁, h₂, hv₂, hhi₁, hhi₂, hAv_ge, ?_⟩
    intro r hr hrad
    obtain ⟨h₁', _, l₁, hl₁, h₂', _, l₂, hl₂, eh1, el1, eh2, el2, _, _, hsz1, hsz2⟩ :=
      wideValidComplex_fin_snd hval hrad (by simp [hhi₁, Float64Val.IsFin]) (by simp [hhi₂, Float64Val.IsFin])
    rw [hhi₁] at eh1; cases eh1
    rw [hhi₂] at eh2; cases eh2
    have hmag := wideSizeCond_complexMag_le hsz1 hsz2
    exact ⟨l₁, hl₁, l₂, hl₂, el1, el2, by linarith [hmag.1, hmag.2]⟩
  · intro Bv hBv hbb
    let e : PosRUExpr := .add (.fma eM (.leaf float64Pow2Neg52) eM) (.leaf a.rad)
    have hnn : e.AllLeavesNonneg :=
      ⟨⟨hnnM, fun y hy h => by obtain ⟨_, hp⟩ := hp52; rw [hp] at h; cases h; positivity, hnnM⟩,
        wideValidComplex_rad_nn hval⟩
    obtain ⟨hfin, hle, _⟩ := hrnd02 e hnn Bv hBv hbb
    obtain ⟨m₁, hm₁, hm₁eq⟩ := isFin_elim hfin.2.1.2.1.2.1
    obtain ⟨m₂, hm₂, hm₂eq⟩ := isFin_elim hfin.2.1.2.1.2.2
    obtain ⟨p, hp, hpeq⟩ := isFin_elim hfin.2.1.2.2.1
    obtain ⟨r, hr, hrad⟩ := isFin_elim hfin.2.2
    obtain ⟨h₁, hv₁, hhi₁, hm₁eq'⟩ := float64Val_abs_finite hm₁ hm₁eq
    obtain ⟨h₂, hv₂, hhi₂, hm₂eq'⟩ := float64Val_abs_finite hm₂ hm₂eq
    obtain ⟨_, hp'eq⟩ := hp52; rw [hp'eq] at hpeq; cases hpeq
    obtain ⟨h₁', _, l₁, hl₁, h₂', _, l₂, hl₂, eh1, el1, eh2, el2, _, hd, hsz1, hsz2⟩ :=
      wideValidComplex_fin_snd hval hrad (by simp [hhi₁, Float64Val.IsFin]) (by simp [hhi₂, Float64Val.IsFin])
    rw [hhi₁] at eh1; cases eh1
    rw [hhi₂] at eh2; cases eh2
    have hBv_ge : (1 + 2 * u) * complexMagExact h₁ h₂ + r ≤ Bv := by
      have hle' : (|h₁| + |h₂|) * (2 : ℝ) ^ (-52 : ℤ) + (|h₁| + |h₂|) + r ≤ Bv := by
        simpa [e, eM, PosRUExpr.evalExact, hm₁eq, hm₂eq, hp'eq, hrad, Float64Val.val, hm₁eq', hm₂eq'] using hle
      rw [complexMagExact]
      linarith [show (|h₁| + |h₂|) * (2 : ℝ) ^ (-52 : ℤ) + (|h₁| + |h₂|) =
        (1 + 2 * u) * (|h₁| + |h₂|) by rw [hu2]; ring]
    have hmag := wideSizeCond_complexMag_le hsz1 hsz2
    set xMid : ℂ := ⟨h₁ + l₁, h₂ + l₂⟩
    have hx_le : ‖x‖ ≤ ‖xMid‖ + ‖x - xMid‖ := by
      have := norm_add_le xMid (x - xMid); simpa [add_sub_cancel] using this
    have hu2_nn : 0 ≤ u ^ 2 * complexMagExact h₁ h₂ := by
      unfold complexMagExact; positivity
    exact ⟨h₁, hv₁, l₁, hl₁, h₂, hv₂, l₂, hl₂, r, hr, hhi₁, el1, hhi₂, el2, hrad, by linarith⟩

lemma wideValidReal_of_widePart {hc lc : Float64Val} {r dl xc : ℝ}
    (hr : 0 ≤ r) (hp : WidePart hc lc r dl xc) (he : partErrSq hc lc xc ≤ r ^ 2)
    (hdl : ∀ h hh l hl, hc = .finite h hh → lc = .finite l hl → dl ≤ r - |xc - (h + l)|) :
    ∀ hrad : IsFloat64 r, WideValidReal ⟨hc, lc, .finite r hrad⟩ xc := by
  intro hrad
  refine ⟨hr, ?_⟩
  cases hc <;> cases lc <;> simp only [WidePart, partErrSq] at hp he ⊢
  · rename_i h hh l hl
    have hab : |xc - (h + l)| ≤ r := abs_le_of_sq_le_sq_nn hr (by convert he using 2; ring)
    exact ⟨wideSizeCond_mono hrad le_rfl (hdl h hh l hl rfl rfl) hp, hab⟩
  all_goals exact hp

lemma wideValidReal_neg {a : RealBall} {x : ℝ} (ha : WideValidReal a x) :
    WideValidReal (ballNegReal a) (-x) := by
  cases hr : a.rad with
  | finite r hrad =>
    simp only [WideValidReal, ballNegReal, hr] at ha ⊢
    refine ⟨ha.1, ?_⟩
    cases hhi : a.hi with
    | finite h hh =>
      cases hlo : a.lo with
      | finite l hl =>
        simp only [Float64Val.neg, hhi, hlo] at ha ⊢
        have heq : -x - (-h + -l) = -(x - (h + l)) := by ring
        rw [heq, abs_neg]
        exact ⟨wideSizeCond_neg ha.2.1, ha.2.2⟩
      | _ => simp [hhi, hlo] at ha ⊢
    | posInf => cases hlo : a.lo <;> (simp only [Float64Val.neg, hhi, hlo] at ha ⊢; try linarith [ha.2])
    | negInf => cases hlo : a.lo <;> (simp only [Float64Val.neg, hhi, hlo] at ha ⊢; try linarith [ha.2])
    | nan => cases hlo : a.lo <;> simp [Float64Val.neg]
  | _ => simp [WideValidReal, ballNegReal, hr]

lemma wideValidComplex_toComplexReal {a : RealBall} {x : ℝ} (ha : WideValidReal a x) :
    WideValidComplex (ballToComplexReal a) (x : ℂ) := by
  cases hr : a.rad with
  | finite r hrad =>
    simp only [WideValidReal, WideValidComplex, ballToComplexReal, hr, Complex.ofReal_re,
      Complex.ofReal_im] at ha ⊢
    have h0 : partErrSq float64Zero float64Zero 0 = 0 := by simp [float64Zero, partErrSq]
    rw [h0, add_zero]
    have hsq : partErrSq a.hi a.lo x ≤ r ^ 2 := by
      cases hhi : a.hi with
      | finite h hh =>
        cases hlo : a.lo with
        | finite l hl =>
          simp only [partErrSq, hhi, hlo] at ha ⊢
          have hab := ha.2.2; rw [show (x - h - l) ^ 2 = (x - (h + l)) ^ 2 by ring]
          nlinarith [sq_abs (x - (h + l)), abs_nonneg (x - (h + l)), ha.1]
        | _ => exact sq_nonneg r
      | _ => exact sq_nonneg r
    have hdist : Real.sqrt (partErrSq a.hi a.lo x) ≤ r := (Real.sqrt_le_left ha.1).mpr hsq
    refine ⟨ha.1, hdist, ?_, wideSizeCond_zero_zero hrad ha.1⟩
    cases hhi : a.hi with
    | finite h hh =>
      cases hlo : a.lo with
      | finite l hl =>
        simp only [WidePart, hhi, hlo, partErrSq] at ha ⊢
        have hdeq : Real.sqrt ((x - h - l) ^ 2) = |x - (h + l)| := by
          rw [Real.sqrt_sq_eq_abs]; congr 1; ring
        rw [hdeq]; exact ha.2.1
      | _ => simp [hhi, hlo] at ha ⊢
    | posInf => cases hlo : a.lo <;> (simp only [WidePart, hhi, hlo] at ha ⊢; try exact ha.2)
    | negInf => cases hlo : a.lo <;> (simp only [WidePart, hhi, hlo] at ha ⊢; try exact ha.2)
    | nan => cases hlo : a.lo <;> simp only [WidePart]
  | _ => simp [WideValidComplex, ballToComplexReal, hr]

lemma wideValidComplex_timesIReal {a : RealBall} {x : ℝ} (ha : WideValidReal a x) :
    WideValidComplex (ballTimesIReal a) (Complex.I * (x : ℂ)) := by
  cases hr : a.rad with
  | finite r hrad =>
    have hre : (Complex.I * (x : ℂ)).re = 0 := by simp
    have him : (Complex.I * (x : ℂ)).im = x := by simp
    simp only [WideValidReal, WideValidComplex, ballTimesIReal, hr, hre, him] at ha ⊢
    have h0 : partErrSq float64Zero float64Zero 0 = 0 := by simp [float64Zero, partErrSq]
    rw [h0, zero_add]
    have hsq : partErrSq a.hi a.lo x ≤ r ^ 2 := by
      cases hhi : a.hi with
      | finite h hh =>
        cases hlo : a.lo with
        | finite l hl =>
          simp only [partErrSq, hhi, hlo] at ha ⊢
          have hab := ha.2.2; rw [show (x - h - l) ^ 2 = (x - (h + l)) ^ 2 by ring]
          nlinarith [sq_abs (x - (h + l)), abs_nonneg (x - (h + l)), ha.1]
        | _ => exact sq_nonneg r
      | _ => exact sq_nonneg r
    have hdist : Real.sqrt (partErrSq a.hi a.lo x) ≤ r := (Real.sqrt_le_left ha.1).mpr hsq
    refine ⟨ha.1, hdist, wideSizeCond_zero_zero hrad ha.1, ?_⟩
    cases hhi : a.hi with
    | finite h hh =>
      cases hlo : a.lo with
      | finite l hl =>
        simp only [WidePart, hhi, hlo, partErrSq] at ha ⊢
        have hdeq : Real.sqrt ((x - h - l) ^ 2) = |x - (h + l)| := by
          rw [Real.sqrt_sq_eq_abs]; congr 1; ring
        rw [hdeq]; exact ha.2.1
      | _ => simp [hhi, hlo] at ha ⊢
    | posInf => cases hlo : a.lo <;> (simp only [WidePart, hhi, hlo] at ha ⊢; try exact ha.2)
    | negInf => cases hlo : a.lo <;> (simp only [WidePart, hhi, hlo] at ha ⊢; try exact ha.2)
    | nan => cases hlo : a.lo <;> simp only [WidePart]
  | _ => simp [WideValidComplex, ballTimesIReal, hr]

lemma wide_rnd_14 :
    (∀ (a : RealBall) (x : ℝ), WideValidReal a x →
      WideValidReal (ballNegReal a) (-x) ∧ WideValidReal (ballConjReal a) x ∧
      WideValidComplex (ballTimesIReal a) (Complex.I * (x : ℂ)) ∧
      WideValidReal (ballReReal a) x ∧ WideValidComplex (ballToComplexReal a) (x : ℂ)) ∧
    (∀ (a : ComplexBall) (x : ℂ), WideValidComplex a x →
      WideValidComplex (ballNegComplex a) (-x) ∧
      WideValidComplex (ballConjComplex a) (starRingEnd ℂ x) ∧
      WideValidComplex (ballTimesIComplex a) (Complex.I * x) ∧
      WideValidReal (ballReComplex a) x.re ∧ WideValidReal (ballImComplex a) x.im ∧
      WideValidComplex (ballToComplexComplex a) x) := by
  constructor
  · intro a x ha
    exact ⟨wideValidReal_neg ha, ha, wideValidComplex_timesIReal ha, ha,
      wideValidComplex_toComplexReal ha⟩
  · intro a x ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ha⟩
    · cases hr : a.rad with
      | finite r hrad =>
        simp only [WideValidComplex, ballNegComplex, hr, Complex.neg_re, Complex.neg_im] at ha ⊢
        rw [partErrSq_neg, partErrSq_neg]
        exact ⟨ha.1, ha.2.1, widePart_neg ha.2.2.1, widePart_neg ha.2.2.2⟩
      | _ => simp [WideValidComplex, ballNegComplex, hr]
    · cases hr : a.rad with
      | finite r hrad =>
        simp only [WideValidComplex, ballConjComplex, hr, Complex.conj_re, Complex.conj_im] at ha ⊢
        rw [partErrSq_neg]
        exact ⟨ha.1, ha.2.1, ha.2.2.1, widePart_neg ha.2.2.2⟩
      | _ => simp [WideValidComplex, ballConjComplex, hr]
    · cases hr : a.rad with
      | finite r hrad =>
        have hre : (Complex.I * x).re = -x.im := by simp
        have him : (Complex.I * x).im = x.re := by simp
        simp only [WideValidComplex, ballTimesIComplex, hr, hre, him] at ha ⊢
        rw [partErrSq_neg, add_comm]
        exact ⟨ha.1, ha.2.1, widePart_neg ha.2.2.2, ha.2.2.1⟩
      | _ => simp [WideValidComplex, ballTimesIComplex, hr]
    · cases hr : a.rad with
      | finite r hrad =>
        simp only [WideValidComplex, hr] at ha
        have hle : partErrSq a.hi a.lo x.re ≤ r ^ 2 := by
          have hsq : partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im ≤ r ^ 2 :=
            (Real.sqrt_le_left ha.1).mp ha.2.1
          linarith [partErrSq_nonneg a.ihi a.ilo x.im]
        simpa [ballReComplex, hr] using wideValidReal_of_widePart ha.1 ha.2.2.1 hle (by
          intro h hh l hl hhi hlo
          have hmono : Real.sqrt (partErrSq a.hi a.lo x.re) ≤
              Real.sqrt (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (partErrSq_nonneg _ _ _))
          have hdeq : Real.sqrt (partErrSq a.hi a.lo x.re) = |x.re - (h + l)| := by
            rw [hhi, hlo]; simp only [partErrSq, Real.sqrt_sq_eq_abs]; congr 1; ring
          linarith) hrad
      | _ => simp [WideValidReal, ballReComplex, hr]
    · cases hr : a.rad with
      | finite r hrad =>
        simp only [WideValidComplex, hr] at ha
        have hle : partErrSq a.ihi a.ilo x.im ≤ r ^ 2 := by
          have hsq : partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im ≤ r ^ 2 :=
            (Real.sqrt_le_left ha.1).mp ha.2.1
          linarith [partErrSq_nonneg a.hi a.lo x.re]
        simpa [ballImComplex, hr] using wideValidReal_of_widePart ha.1 ha.2.2.2 hle (by
          intro h hh l hl hhi hlo
          have hmono : Real.sqrt (partErrSq a.ihi a.ilo x.im) ≤
              Real.sqrt (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (partErrSq_nonneg _ _ _))
          have hdeq : Real.sqrt (partErrSq a.ihi a.ilo x.im) = |x.im - (h + l)| := by
            rw [hhi, hlo]; simp only [partErrSq, Real.sqrt_sq_eq_abs]; congr 1; ring
          linarith) hrad
      | _ => simp [WideValidReal, ballImComplex, hr]

private def NonnegD (d : Float64Val) : Prop :=
  match d with | .finite x _ => 0 ≤ x | .posInf => True | .nan => True | .negInf => False

private def IsInfOrNaN (d : Float64Val) : Prop := d = .posInf ∨ d = .nan

private lemma nonnegD_abs (d : Float64Val) : NonnegD d.abs := by
  cases d <;> simp [Float64Val.abs, NonnegD]

private lemma roundRNVal_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    NonnegD (roundRNVal M.rn M.rn_mem x) := by
  unfold roundRNVal
  have homega_nn : 0 ≤ omegaMax := isFloat64_zero.2 |> fun _ =>
    sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hnear : |M.rn x - x| ≤ x := by
    simpa [abs_of_nonneg hx] using M.rn_nearest x 0 isFloat64Unbounded_zero
  have hrn_nn : 0 ≤ M.rn x := by linarith [(abs_le.mp hnear).1]
  split_ifs with h1 h2
  · exact hrn_nn
  · trivial
  · have hx0 : x = 0 := le_antisymm (not_lt.mp h2) hx
    subst hx0
    have hrn0 : M.rn 0 = 0 := abs_nonpos_iff.mp (by simpa using hnear)
    exact (h1 (by simp [hrn0, homega_nn])).elim

private lemma eval_nonneg (M : ArithModel) {ι : Type} {w : ι → Float64Val}
    (hw : ∀ i, NonnegD (w i)) : ∀ G : ReaderExpr ι, G.FactorsPos → NonnegD (G.eval M w)
  | .word i, _ => hw i
  | .add a b, ⟨ha, hb⟩ => by
    have hna := eval_nonneg M hw a ha; have hnb := eval_nonneg M hw b hb
    simp only [ReaderExpr.eval, M.add_rn_eq]
    cases ea : a.eval M w <;> cases eb : b.eval M w <;> simp [ea, eb, NonnegD, ieeeAdd] at hna hnb ⊢
    exact roundRNVal_nonneg M (add_nonneg hna hnb)
  | .mulHeld a c, ⟨ha, hc_fin, hc_pos⟩ => by
    have hna := eval_nonneg M hw a ha
    cases c with
    | finite cv hcv =>
      simp only [Float64Val.val] at hc_pos
      simp only [ReaderExpr.eval, M.mul_rn_eq]
      cases ea : a.eval M w <;> simp [ea, NonnegD, ieeeMul, ne_of_gt hc_pos, hc_pos] at hna ⊢
      exact roundRNVal_nonneg M (mul_nonneg hna hc_pos.le)
    | _ => simp [Float64Val.IsFin] at hc_fin
  | .divHeld a c, ⟨ha, hc_fin, hc_pos⟩ => by
    have hna := eval_nonneg M hw a ha
    cases c with
    | finite cv hcv =>
      simp only [Float64Val.val] at hc_pos
      simp only [ReaderExpr.eval]
      cases ea : a.eval M w <;> simp [ea, NonnegD] at hna ⊢
      · rw [M.div_rn_fin _ _ _ _ (ne_of_gt hc_pos)]
        exact roundRNVal_nonneg M (div_nonneg hna hc_pos.le)
      · rw [M.div_rn_posInf_fin_ne _ _ (ne_of_gt hc_pos)]; simp [hc_pos]
      · rw [M.div_rn_nan_left]; trivial
    | _ => simp [Float64Val.IsFin] at hc_fin
  | .maximum a b, ⟨ha, hb⟩ => by
    have hna := eval_nonneg M hw a ha; have hnb := eval_nonneg M hw b hb
    simp only [ReaderExpr.eval]
    cases ea : a.eval M w <;> cases eb : b.eval M w <;> simp [ea, eb, NonnegD, fmaxNaN] at hna hnb ⊢
    split_ifs <;> assumption

private lemma eval_infOrNaN_of_occurs (M : ArithModel) {ι : Type} {w : ι → Float64Val}
    (hw : ∀ i, NonnegD (w i)) {i : ι} (hi : IsInfOrNaN (w i)) :
    ∀ G : ReaderExpr ι, G.FactorsPos → G.Occurs i → IsInfOrNaN (G.eval M w)
  | .word j, _, hoc => by simp only [ReaderExpr.Occurs] at hoc; subst hoc; exact hi
  | .add a b, ⟨ha, hb⟩, hoc => by
    have hna := eval_nonneg M hw a ha; have hnb := eval_nonneg M hw b hb
    simp only [ReaderExpr.eval, M.add_rn_eq]
    rcases hoc with hoca | hocb
    · have hia := eval_infOrNaN_of_occurs M hw hi a ha hoca
      cases ea : a.eval M w <;> cases eb : b.eval M w <;> simp [ea, eb, IsInfOrNaN, NonnegD, ieeeAdd] at hia hnb ⊢
    · have hib := eval_infOrNaN_of_occurs M hw hi b hb hocb
      cases ea : a.eval M w <;> cases eb : b.eval M w <;> simp [ea, eb, IsInfOrNaN, NonnegD, ieeeAdd] at hib hna ⊢
  | .mulHeld a c, ⟨ha, hc_fin, hc_pos⟩, hoc => by
    have hia := eval_infOrNaN_of_occurs M hw hi a ha hoc
    cases c with
    | finite cv hcv =>
      simp only [Float64Val.val] at hc_pos
      simp only [ReaderExpr.eval, M.mul_rn_eq]
      cases ea : a.eval M w <;> simp [ea, IsInfOrNaN, ieeeMul, ne_of_gt hc_pos, hc_pos] at hia ⊢
    | _ => simp [Float64Val.IsFin] at hc_fin
  | .divHeld a c, ⟨ha, hc_fin, hc_pos⟩, hoc => by
    have hia := eval_infOrNaN_of_occurs M hw hi a ha hoc
    cases c with
    | finite cv hcv =>
      simp only [Float64Val.val] at hc_pos
      simp only [ReaderExpr.eval]
      cases ea : a.eval M w <;> simp [ea, IsInfOrNaN] at hia ⊢
      · rw [M.div_rn_posInf_fin_ne _ _ (ne_of_gt hc_pos)]; simp [hc_pos]
      · rw [M.div_rn_nan_left]; simp
    | _ => simp [Float64Val.IsFin] at hc_fin
  | .maximum a b, ⟨ha, hb⟩, hoc => by
    have hna := eval_nonneg M hw a ha; have hnb := eval_nonneg M hw b hb
    simp only [ReaderExpr.eval]
    rcases hoc with hoca | hocb
    · have hia := eval_infOrNaN_of_occurs M hw hi a ha hoca
      cases ea : a.eval M w <;> cases eb : b.eval M w <;> simp [ea, eb, IsInfOrNaN, NonnegD, fmaxNaN] at hia hnb ⊢
    · have hib := eval_infOrNaN_of_occurs M hw hi b hb hocb
      cases ea : a.eval M w <;> cases eb : b.eval M w <;> simp [ea, eb, IsInfOrNaN, NonnegD, fmaxNaN] at hib hna ⊢

private lemma isFin_of_occurs_readerTest {M : ArithModel} {ι : Type} {w : ι → Float64Val}
    {G : ReaderExpr ι} {t : Float64Val} {i : ι}
    (hw : ∀ j, NonnegD (w j)) (hpos : G.FactorsPos) (hoc : G.Occurs i)
    (htest : ReaderTest (G.eval M w) t) : (w i).IsFin := by
  by_contra hnot
  have hi : IsInfOrNaN (w i) := by
    have := hw i
    cases hwi : w i <;> simp [hwi, Float64Val.IsFin, NonnegD, IsInfOrNaN] at hnot this ⊢
  have hG := eval_infOrNaN_of_occurs M hw hi G hpos hoc
  rcases hG with hG | hG <;> rw [hG] at htest <;> rcases htest with ⟨hfin, hlt⟩ | hfin
  · cases t <;> simp [Float64Val.IsFin, ltF] at hfin hlt
  · simp [Float64Val.IsFin] at hfin
  · cases t <;> simp [Float64Val.IsFin, ltF] at hfin hlt
  · simp [Float64Val.IsFin] at hfin

lemma wide_rnd_45_real (M : ArithModel) (a : RealBall) (x : ℝ) (G : ReaderExpr (Fin 3))
    (t : Float64Val) (hval : WideValidReal a x) (hrad_ne : a.rad ≠ .negInf)
    (hpos : G.FactorsPos) (hoc0 : G.Occurs 0) (hoc2 : G.Occurs 2)
    (htest : ReaderTest (G.eval M ![a.hi.abs, a.lo.abs, a.rad]) t) :
    a.hi.IsFin ∧ a.rad.IsFin ∧ |x - (a.hi.val + a.lo.val)| ≤ a.rad.val ∧
      (∀ hv hh, a.hi = .finite hv hh → ∃ lv hl, a.lo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
      |x| ≤ (1 + 2 * u) * |a.hi.val| + a.rad.val := by
  have hw : ∀ j : Fin 3, NonnegD ((![a.hi.abs, a.lo.abs, a.rad]) j) := by
    intro j; fin_cases j
    · exact nonnegD_abs a.hi
    · exact nonnegD_abs a.lo
    · cases hr : a.rad with
      | finite r hrf => exact wideValidReal_rad_nn hval r hrf hr
      | posInf => trivial
      | nan => trivial
      | negInf => exact (hrad_ne hr).elim
  have hhi_fin : a.hi.IsFin := isFin_of_abs (isFin_of_occurs_readerTest (i := 0) hw hpos hoc0 htest)
  have hrad_fin : a.rad.IsFin := isFin_of_occurs_readerTest (i := 2) hw hpos hoc2 htest
  obtain ⟨r, hr, hrad⟩ := isFin_elim hrad_fin
  obtain ⟨h, hh, l, hl, hhi, hlo, hsz, hdist⟩ := wideValidReal_fin_snd hval hrad hhi_fin
  have hl_2u := wideSizeCond_lo_le_two_u hsz
  refine ⟨by simp [hhi, Float64Val.IsFin], by simp [hrad, Float64Val.IsFin],
    by simpa [hhi, hlo, hrad, Float64Val.val] using hdist, ?_, ?_⟩
  · intro hv hh' heq; rw [hhi] at heq; cases heq; exact ⟨l, hl, hlo, hl_2u⟩
  · simp only [hhi, hrad, Float64Val.val]
    have htri : |x| ≤ |x - (h + l)| + |h| + |l| := by
      calc |x| = |(x - (h + l)) + h + l| := by ring_nf
        _ ≤ |(x - (h + l)) + h| + |l| := abs_add_le _ _
        _ ≤ |x - (h + l)| + |h| + |l| := by linarith [abs_add_le (x - (h + l)) h]
    linarith

lemma wide_rnd_45_complex (M : ArithModel) (a : ComplexBall) (x : ℂ) (G : ReaderExpr (Fin 5))
    (t : Float64Val) (hval : WideValidComplex a x) (hrad_ne : a.rad ≠ .negInf)
    (hpos : G.FactorsPos) (hoc0 : G.Occurs 0) (hoc2 : G.Occurs 2) (hoc4 : G.Occurs 4)
    (htest : ReaderTest (G.eval M ![a.hi.abs, a.lo.abs, a.ihi.abs, a.ilo.abs, a.rad]) t) :
    a.hi.IsFin ∧ a.ihi.IsFin ∧ a.rad.IsFin ∧
      ‖x - (⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩ : ℂ)‖ ≤ a.rad.val ∧
      (∀ hv hh, a.hi = .finite hv hh → ∃ lv hl, a.lo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
      (∀ hv hh, a.ihi = .finite hv hh → ∃ lv hl, a.ilo = .finite lv hl ∧ |lv| ≤ 2 * u * |hv|) ∧
      ‖x‖ ≤ (1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + a.rad.val := by
  have hw : ∀ j : Fin 5, NonnegD ((![a.hi.abs, a.lo.abs, a.ihi.abs, a.ilo.abs, a.rad]) j) := by
    intro j; fin_cases j
    · exact nonnegD_abs a.hi
    · exact nonnegD_abs a.lo
    · exact nonnegD_abs a.ihi
    · exact nonnegD_abs a.ilo
    · cases hr : a.rad with
      | finite r hrf => exact wideValidComplex_rad_nn hval r hrf hr
      | posInf => trivial
      | nan => trivial
      | negInf => exact (hrad_ne hr).elim
  have hhi_fin : a.hi.IsFin := isFin_of_abs (isFin_of_occurs_readerTest (i := 0) hw hpos hoc0 htest)
  have hihi_fin : a.ihi.IsFin := isFin_of_abs (isFin_of_occurs_readerTest (i := 2) hw hpos hoc2 htest)
  have hrad_fin : a.rad.IsFin := isFin_of_occurs_readerTest (i := 4) hw hpos hoc4 htest
  obtain ⟨r, hr, hrad⟩ := isFin_elim hrad_fin
  obtain ⟨h₁, hh₁, l₁, hl₁, h₂, hh₂, l₂, hl₂, eh1, el1, eh2, el2, _, hd, hsz1, hsz2⟩ :=
    wideValidComplex_fin_snd hval hrad hhi_fin hihi_fin
  have hl1_2u := wideSizeCond_lo_le_two_u hsz1
  have hl2_2u := wideSizeCond_lo_le_two_u hsz2
  refine ⟨by simp [eh1, Float64Val.IsFin], by simp [eh2, Float64Val.IsFin],
    by simp [hrad, Float64Val.IsFin], by simpa [eh1, el1, eh2, el2, hrad, Float64Val.val] using hd,
    ?_, ?_, ?_⟩
  · intro hv hh' heq; rw [eh1] at heq; cases heq; exact ⟨l₁, hl₁, el1, hl1_2u⟩
  · intro hv hh' heq; rw [eh2] at heq; cases heq; exact ⟨l₂, hl₂, el2, hl2_2u⟩
  · simp only [eh1, eh2, hrad, Float64Val.val]
    set mid : ℂ := ⟨h₁ + l₁, h₂ + l₂⟩
    have hmid_norm : ‖mid‖ ≤ |h₁| + |l₁| + |h₂| + |l₂| := by
      have := Complex.norm_le_abs_re_add_abs_im mid
      linarith [abs_add_le h₁ l₁, abs_add_le h₂ l₂]
    have htri : ‖x‖ ≤ ‖x - mid‖ + ‖mid‖ := by
      have := norm_add_le (x - mid) mid; simpa [sub_add_cancel] using this
    linarith

lemma wide_rnd_46 (M : ArithModel) (a : RealBall) (x : ℝ) (hval : WideValidReal a x)
    (hfin : (upperEnd M a).IsFin) : x ≤ (upperEnd M a).val := by
  have hweak : ValidRealBall a x ∨ ∃ h hh l hl r hr,
      a.hi = .finite h hh ∧ a.lo = .finite l hl ∧ a.rad = .finite r hr ∧ |x - (h + l)| ≤ r := by
    cases hr : a.rad with
    | finite r hrf =>
      unfold WideValidReal at hval; rw [hr] at hval
      cases hh : a.hi with
      | finite h hhf =>
        cases hl : a.lo with
        | finite l hlf =>
          rw [hh, hl] at hval
          exact Or.inr ⟨h, hhf, l, hlf, r, hrf, rfl, rfl, rfl, hval.2.2⟩
        | _ => rw [hh, hl] at hval; exact False.elim hval.2
      | _ =>
        left; unfold ValidRealBall; rw [hr, hh]
        cases hl : a.lo <;> simpa [hh, hl] using hval
    | _ => left; simp [ValidRealBall, hr]
  rcases hweak with hv | ⟨h, hh, l, hl, r, hr, hhi, hlo, hrad, herr⟩
  · exact rnd_46 M a x hv hfin
  ·
    unfold upperEnd at hfin ⊢
    set s0 := M.add_rn (fmaxZero a.hi) a.lo.abs
    set s1 := M.add_rn s0 a.rad
    rw [M.mul_rn_eq] at hfin ⊢
    have ⟨s1v, hs1, hs1_eq⟩ : ∃ v hv, s1 = .finite v hv := by
      unfold float64OneAddPow2Neg50 at hfin
      cases hs1' : s1 with
      | finite v hv => exact ⟨v, hv, rfl⟩
      | posInf => simp [hs1', ieeeMul] at hfin; split_ifs at hfin <;> simp [Float64Val.IsFin] at hfin
      | negInf => simp [hs1', ieeeMul] at hfin; split_ifs at hfin <;> simp [Float64Val.IsFin] at hfin
      | nan => simp [hs1', ieeeMul, Float64Val.IsFin] at hfin
    have h01 := rnd_01 M
    have hmax_val : fmaxZero a.hi = .finite (max h 0) (by
      by_cases h0 : h ≤ 0
      · rw [max_eq_right h0]; exact isFloat64_zero
      · rw [max_eq_left (le_of_not_ge h0)]; exact hh) := by
      rw [hhi]; unfold fmaxZero fmaxNaN float64Zero
      by_cases h0 : h ≤ 0
      · simp [h0]
      · simp [h0, max_eq_left (le_of_not_ge h0)]
    have htabs : a.lo.abs = .finite |l| (isFloat64_abs hl) := by rw [hlo]; rfl
    have ⟨s0v, hs0, hs0_eq, hs0v_eq⟩ : ∃ s0v hs0, s0 = .finite s0v hs0 ∧ s0v = M.rn (max h 0 + |l|) := by
      have hs1_def : M.add_rn s0 (.finite r hr) = .finite s1v hs1 := by rw [← hrad]; exact hs1_eq
      rw [M.add_rn_eq] at hs1_def
      cases hs0' : s0 <;> simp [hs0', ieeeAdd] at hs1_def
      rename_i s0v hs0
      have hs0_def : M.add_rn (fmaxZero a.hi) a.lo.abs = .finite s0v hs0 := hs0'
      rw [M.add_rn_eq, hmax_val, htabs] at hs0_def
      simp only [ieeeAdd, roundRNVal] at hs0_def
      split_ifs at hs0_def
      · exact ⟨s0v, hs0, rfl, by injection hs0_def with he; exact he.symm⟩
    have hs1v_eq : s1v = M.rn (s0v + r) := by
      have hs1_def : M.add_rn (.finite s0v hs0) (.finite r hr) = .finite s1v hs1 := by
        rw [← hs0_eq, ← hrad]; exact hs1_eq
      rw [M.add_rn_eq] at hs1_def
      simp only [ieeeAdd, roundRNVal] at hs1_def
      split_ifs at hs1_def
      · injection hs1_def with he; exact he.symm
    have hmv : (ieeeMul (roundRNVal M.rn M.rn_mem) s1 float64OneAddPow2Neg50).val =
        M.rn (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
      rw [hs1_eq] at hfin ⊢; unfold float64OneAddPow2Neg50 at hfin ⊢
      simp [ieeeMul, roundRNVal, Float64Val.val] at hfin ⊢
      split_ifs at hfin ⊢ <;> simp [Float64Val.IsFin] at hfin ⊢
    rw [hmv]
    have hr0 : 0 ≤ r := le_trans (abs_nonneg _) herr
    have hm0 : 0 ≤ max h 0 := le_max_right _ _
    set G := max h 0 + |l| + r
    have hx_le_G : x ≤ G := by
      linarith [(abs_le.mp herr).2, le_max_left h 0, le_abs_self l]
    by_cases hGlt : G < (2 : ℝ) ^ (-1021 : ℤ)
    · have hs0_ex : s0v = max h 0 + |l| := by
        rw [hs0v_eq]
        have hd := (h01.2.2.2.2 (max h 0) |l|
          (by by_cases h0 : h ≤ 0; rw [max_eq_right h0]; exact isFloat64_zero.1; rw [max_eq_left (le_of_not_ge h0)]; exact hh.1)
          (isFloat64_abs hl).1).2.2.2.2 (by rw [abs_of_nonneg (add_nonneg hm0 (abs_nonneg l))]; linarith)
        linarith
      have hs1_ex : s1v = G := by
        rw [hs1v_eq, hs0_ex]
        have hd := (h01.2.2.2.2 (max h 0 + |l|) r (by rw [← hs0_ex]; exact hs0.1) hr.1).2.2.2.2
          (by rw [abs_of_nonneg (by linarith [abs_nonneg l])]; linarith)
        linarith
      rw [hs1_ex]
      have hG_ex : IsFloat64Unbounded G := by rw [← hs1_ex]; exact hs1.1
      have hG0 : 0 ≤ G := by linarith [abs_nonneg l]
      have hmono := h01.1.1 (show G ≤ G * (1 + (2 : ℝ) ^ (-50 : ℤ)) by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) by positivity])
      rw [h01.1.2.2.1 G hG_ex] at hmono; linarith
    · push Not at hGlt
      have hs0_ge : (1 - u) * (max h 0 + |l|) ≤ s0v := by
        rw [hs0v_eq]
        have h5 := (h01.2.2.2.2 (max h 0) |l|
          (by by_cases h0 : h ≤ 0; rw [max_eq_right h0]; exact isFloat64_zero.1; rw [max_eq_left (le_of_not_ge h0)]; exact hh.1)
          (isFloat64_abs hl).1).2.2.1
        rw [show |max h 0 + (|l|)| = max h 0 + |l| from abs_of_nonneg (add_nonneg hm0 (abs_nonneg l))] at h5
        linarith [(abs_le.mp h5).2]
      have h1mu : 0 ≤ 1 - u := by unfold u; norm_num
      have hs1_ge : (1 - u) * (s0v + r) ≤ s1v := by
        rw [hs1v_eq]
        have h5 := (h01.2.2.2.2 s0v r hs0.1 hr.1).2.2.1
        have hs0v0 : 0 ≤ s0v := by nlinarith [abs_nonneg l]
        rw [show |s0v + r| = s0v + r from abs_of_nonneg (add_nonneg hs0v0 hr0)] at h5
        linarith [(abs_le.mp h5).2]
      have hs1_ge_G : (1 - u) ^ 2 * G ≤ s1v := by
        have : (1 - u) * r ≤ r := mul_le_of_le_one_left hr0 (by linarith [u_nonneg])
        nlinarith
      have hmul_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
        have hfac : (1 : ℝ) / 2 ≤ (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by unfold u; norm_num
        have hpow : (2 : ℝ) ^ (-1022 : ℤ) = (1 : ℝ) / 2 * (2 : ℝ) ^ (-1021 : ℤ) := by
          rw [show (-1022 : ℤ) = -1 + (-1021) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        calc (2 : ℝ) ^ (-1022 : ℤ)
            = (1 : ℝ) / 2 * (2 : ℝ) ^ (-1021 : ℤ) := hpow
          _ ≤ ((1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-50 : ℤ))) * G :=
              mul_le_mul hfac hGlt (by positivity) (by positivity)
          _ = ((1 - u) ^ 2 * G) * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by ring
          _ ≤ s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)) :=
              mul_le_mul_of_nonneg_right hs1_ge_G (by positivity)
      have hv_ge : (1 - u) * (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) ≤ M.rn (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
        have hp : 0 ≤ s1v * (1 + (2 : ℝ) ^ (-50 : ℤ)) := le_trans (by positivity) hmul_ge
        have hab := (h01.2.2.2.1 _).1 (Or.inl (by rwa [abs_of_nonneg hp]))
        rw [abs_of_nonneg hp] at hab; linarith [(abs_le.mp hab).1]
      have hfac3 : (1 : ℝ) ≤ (1 - u) ^ 3 * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by unfold u; norm_num
      have hG0 : 0 ≤ G := by linarith [abs_nonneg l]
      calc x ≤ G := hx_le_G
        _ = 1 * G := by ring
        _ ≤ ((1 - u) ^ 3 * (1 + (2 : ℝ) ^ (-50 : ℤ))) * G := mul_le_mul_of_nonneg_right hfac3 hG0
        _ = (1 - u) * (((1 - u) ^ 2 * G) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by ring
        _ ≤ (1 - u) * (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1_ge_G (by positivity)) h1mu
        _ ≤ M.rn (s1v * (1 + (2 : ℝ) ^ (-50 : ℤ))) := hv_ge

lemma pairSum_part_valid_weak (M : ArithModel)
    {ah al bh bl : Float64Val} {rs xa ya : ℝ}
    (hal_w : WeakValidPart ah al) (hbl_w : WeakValidPart bh bl)
    (hfin_ah : ah.IsFin) (hfin_bh : bh.IsFin)
    (hrs : 0 ≤ rs) (hfrs : IsFloat64 rs) :
    ValidPart (pairSum M ah al bh bl).1 (pairSum M ah al bh bl).2 rs (xa + ya) ∧
    ∃ (ahv : ℝ) (hah : IsFloat64 ahv) (bhv : ℝ) (hbh : IsFloat64 bhv) (e : ℝ),
      ah = .finite ahv hah ∧ bh = .finite bhv hbh ∧
      0 ≤ e ∧ e ≤ 4 * u ^ 2 * (|ahv| + |bhv|) ∧
      (∀ hv hhv lv hlv, pairSum M ah al bh bl = (.finite hv hhv, .finite lv hlv) →
        ∃ (alv : ℝ) (hal : IsFloat64 alv) (blv : ℝ) (hbl : IsFloat64 blv),
          al = .finite alv hal ∧ bl = .finite blv hbl ∧
          |xa + ya - hv - lv| ≤ |xa - ahv - alv| + |ya - bhv - blv| + e) := by
  obtain ⟨ahv, hah, rfl⟩ := isFin_elim hfin_ah
  obtain ⟨bhv, hbh, rfl⟩ := isFin_elim hfin_bh
  obtain ⟨alv, hal, rfl, hal_2u⟩ := hal_w
  obtain ⟨blv, hbl, rfl, hbl_2u⟩ := hbl_w
  have hal_bnd : ∀ x hx, Float64Val.finite alv hal = .finite x hx → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    intro x hx h; injection h with heq; subst heq; exact hal_2u.trans (two_u_mul_le_pow_1000 hah)
  have hbl_bnd : ∀ x hx, Float64Val.finite blv hbl = .finite x hx → |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    intro x hx h; injection h with heq; subst heq; exact hbl_2u.trans (two_u_mul_le_pow_1000 hbh)
  have hnonfin : ¬(pairSum M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)).1.IsFin →
      ¬(pairSum M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)).2.IsFin := by
    intro hnf
    exact (rnd_04 M (sumExact M (.finite ahv hah) (.finite bhv hbh)).1
      (M.add_rn (sumExact M (.finite ahv hah) (.finite bhv hbh)).2
        (M.add_rn (.finite alv hal) (.finite blv hbl)))).1.1 (Or.inl hnf)
  cases hp1 : (pairSum M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)).1 with
  | nan =>
    exact ⟨by simp [ValidPart], ahv, hah, bhv, hbh, 0, rfl, rfl, le_rfl, by positivity,
      fun hv hhv lv hlv hp => by have := congrArg Prod.fst hp; rw [hp1] at this; cases this⟩
  | posInf =>
    have hnf := hnonfin (by rw [hp1]; simp [Float64Val.IsFin])
    have hvp : ValidPart .posInf (pairSum M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)).2 rs (xa + ya) := by
      cases hp2 : (pairSum M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)).2 with
      | finite _ _ => exact absurd (by rw [hp2]; simp [Float64Val.IsFin]) hnf
      | _ => trivial
    exact ⟨hvp, ahv, hah, bhv, hbh, 0, rfl, rfl, le_rfl, by positivity,
      fun hv hhv lv hlv hp => by have := congrArg Prod.fst hp; rw [hp1] at this; cases this⟩
  | negInf =>
    have hnf := hnonfin (by rw [hp1]; simp [Float64Val.IsFin])
    have hvp : ValidPart .negInf (pairSum M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)).2 rs (xa + ya) := by
      cases hp2 : (pairSum M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)).2 with
      | finite _ _ => exact absurd (by rw [hp2]; simp [Float64Val.IsFin]) hnf
      | _ => trivial
    exact ⟨hvp, ahv, hah, bhv, hbh, 0, rfl, rfl, le_rfl, by positivity,
      fun hv hhv lv hlv hp => by have := congrArg Prod.fst hp; rw [hp1] at this; cases this⟩
  | finite hv hhv =>
    obtain ⟨ahv', hah', alv', hal', bhv', hbh', blv', hbl',
            sv, hsv, tv, htv, wv, hwv, vv, hvv, lv, hlv,
            hahEq, halEq, hbhEq, hblEq, _, _, _, hp2, hlv_le, _, herr⟩ :=
      rnd_09 M (.finite ahv hah) (.finite alv hal) (.finite bhv hbh) (.finite blv hbl)
        hv hhv hp1 hal_bnd hbl_bnd
    injection hahEq with h1; subst h1; injection halEq with h2; subst h2
    injection hbhEq with h3; subst h3; injection hblEq with h4; subst h4
    have herr' := herr ⟨hal_2u, hbl_2u⟩
    refine ⟨by rw [hp2]; exact ⟨hhv, hlv, hfrs, hrs, Or.inl hlv_le⟩,
      ahv, hah, bhv, hbh, 4 * u ^ 2 * (|ahv| + |bhv|), rfl, rfl, by positivity, le_rfl, ?_⟩
    intro hv' hhv' lv' hlv' hp
    have hEq1 : hv' = hv := by have := congrArg Prod.fst hp; rw [hp1] at this; injection this with h; exact h.symm
    have hEq2 : lv' = lv := by have := congrArg Prod.snd hp; rw [hp2] at this; injection this with h; exact h.symm
    subst hEq1 hEq2
    refine ⟨alv, hal, blv, hbl, rfl, rfl, ?_⟩
    have hsplit : xa + ya - hv' - lv' =
        (xa - ahv - alv) + (ya - bhv - blv) - (hv' + lv' - (ahv + alv + bhv + blv)) := by ring
    rw [hsplit]
    calc |(xa - ahv - alv) + (ya - bhv - blv) - (hv' + lv' - (ahv + alv + bhv + blv))|
        ≤ |(xa - ahv - alv) + (ya - bhv - blv)| + |hv' + lv' - (ahv + alv + bhv + blv)| := abs_sub _ _
      _ ≤ |xa - ahv - alv| + |ya - bhv - blv| + |hv' + lv' - (ahv + alv + bhv + blv)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |xa - ahv - alv| + |ya - bhv - blv| + 4 * u ^ 2 * (|ahv| + |bhv|) := by gcongr

private lemma weakPart_of_widePart {hc lc : Float64Val} {r dl xc : ℝ}
    (hv : WidePart hc lc r dl xc) : WeakValidPart hc lc := by
  cases hc with
  | finite h hh =>
    cases lc with
    | finite l hl => exact ⟨l, hl, rfl, wideSizeCond_lo_le_two_u hv⟩
    | _ => simp [WidePart] at hv
  | _ => trivial

private lemma ballAddRR_valid_of_weak (M : ArithModel) (a b : RealBall) (x y : ℝ)
    (hva : WeakValidReal a x) (hvb : WeakValidReal b y) :
    ValidRealBall (ballAddRR M a b) (x + y) := by
  simp only [ValidRealBall, ballAddRR]
  cases hrad : M.fma_ru (M.add_ru (magReal a) (magReal b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) with
  | posInf => trivial
  | negInf => trivial
  | nan => trivial
  | finite rs hrs =>
    let e : PosRUExpr :=
      .fma (.add (.leaf (magReal a)) (.leaf (magReal b)))
           (.leaf float64Pow2Neg104) (.add (.leaf a.rad) (.leaf b.rad))
    have hnn : e.AllLeavesNonneg :=
      ⟨⟨abs_allLeavesNonneg a.hi, abs_allLeavesNonneg b.hi⟩,
       fun z hz h => by injection h with heq; subst heq; positivity,
       fun z hz h => by simp only [WeakValidReal, h] at hva; exact hva.1,
       fun z hz h => by simp only [WeakValidReal, h] at hvb; exact hvb.1⟩
    obtain ⟨hfin, hexact, _⟩ := (rnd_02 M).2 e hnn rs hrs hrad
    obtain ⟨_, ⟨_, hfin_ahi, hfin_bhi⟩, _, ⟨_, hfin_arad, hfin_brad⟩⟩ := hfin
    obtain ⟨ra, hra, hara⟩ := isFin_elim hfin_arad
    obtain ⟨rb, hrb, hbra⟩ := isFin_elim hfin_brad
    simp only [WeakValidReal, hara] at hva
    simp only [WeakValidReal, hbra] at hvb
    have hrs_ge : (|a.hi.val| + |b.hi.val|) * (4 * u ^ 2) + (ra + rb) ≤ rs := by
      simp only [e, PosRUExpr.evalExact, magReal, val_abs_eq,
                 float64Pow2Neg104, pow2Neg104_eq, hara, hbra] at hexact
      simpa only [val_abs_eq, Float64Val.val] using hexact
    have hrs_nn : 0 ≤ rs := by linarith [hva.1, hvb.1, show 0 ≤ (|a.hi.val| + |b.hi.val|) * (4 * u ^ 2) by positivity]
    obtain ⟨hvp, ahv, hah, bhv, hbh, e1, hahiEq, hbhiEq, _, he1_le, herr1⟩ :=
      pairSum_part_valid_weak M hva.2.1 hvb.2.1 (isFin_of_abs hfin_ahi) (isFin_of_abs hfin_bhi) hrs_nn hrs
    refine ⟨hrs_nn, ?_⟩
    cases hp1 : (pairSum M a.hi a.lo b.hi b.lo).1 with
    | finite hv hhv =>
      cases hp2 : (pairSum M a.hi a.lo b.hi b.lo).2 with
      | finite lv hlv =>
        obtain ⟨alv, hal, blv, hbl, haloEq, hbloEq, hbound⟩ := herr1 hv hhv lv hlv (Prod.ext hp1 hp2)
        simp only [ValidPart, hp1, hp2] at hvp
        refine ⟨hvp, ?_⟩
        simp only [hahiEq, haloEq] at hva; simp only [hbhiEq, hbloEq] at hvb
        simp only [hahiEq, hbhiEq, Float64Val.val] at hrs_ge
        have hxa : |x - ahv - alv| ≤ ra := by rw [sub_sub]; exact hva.2.2
        have hyb : |y - bhv - blv| ≤ rb := by rw [sub_sub]; exact hvb.2.2
        rw [show |x + y - (hv + lv)| = |x + y - hv - lv| by ring_nf]
        linarith
      | _ => rw [hp1, hp2] at hvp; exact hvp
    | posInf => cases hp2 : (pairSum M a.hi a.lo b.hi b.lo).2 <;> (simp [hp1, hp2, ValidPart] at hvp ⊢; try exact hvp)
    | negInf => cases hp2 : (pairSum M a.hi a.lo b.hi b.lo).2 <;> (simp [hp1, hp2, ValidPart] at hvp ⊢; try exact hvp)
    | nan => trivial

private lemma ballAddCC_valid_of_weak (M : ArithModel) (a b : ComplexBall) (x y : ℂ)
    (hva : WeakValidComplex a x) (hvb : WeakValidComplex b y) :
    ValidComplexBall (ballAddCC M a b) (x + y) := by
  simp only [ValidComplexBall, ballAddCC]
  cases hrad : M.fma_ru (M.add_ru (magComplex M a) (magComplex M b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) with
  | posInf => trivial
  | negInf => trivial
  | nan => trivial
  | finite rs hrs =>
    let e : PosRUExpr :=
      .fma (.add (.add (.leaf a.hi.abs) (.leaf a.ihi.abs))
                 (.add (.leaf b.hi.abs) (.leaf b.ihi.abs)))
           (.leaf float64Pow2Neg104) (.add (.leaf a.rad) (.leaf b.rad))
    have hnn : e.AllLeavesNonneg :=
      ⟨⟨⟨abs_allLeavesNonneg a.hi, abs_allLeavesNonneg a.ihi⟩,
        ⟨abs_allLeavesNonneg b.hi, abs_allLeavesNonneg b.ihi⟩⟩,
       fun z hz h => by injection h with heq; subst heq; positivity,
       fun z hz h => by simp only [WeakValidComplex, h] at hva; exact hva.1,
       fun z hz h => by simp only [WeakValidComplex, h] at hvb; exact hvb.1⟩
    obtain ⟨hfin, hexact, _⟩ := (rnd_02 M).2 e hnn rs hrs hrad
    obtain ⟨_, ⟨_, ⟨_, hfin_ahi, hfin_aihi⟩, ⟨_, hfin_bhi, hfin_bihi⟩⟩, _, ⟨_, hfin_arad, hfin_brad⟩⟩ := hfin
    obtain ⟨ra, hra, hara⟩ := isFin_elim hfin_arad
    obtain ⟨rb, hrb, hbra⟩ := isFin_elim hfin_brad
    simp only [WeakValidComplex, hara] at hva
    simp only [WeakValidComplex, hbra] at hvb
    have hrs_ge : (|a.hi.val| + |a.ihi.val| + (|b.hi.val| + |b.ihi.val|)) * (4 * u ^ 2) + (ra + rb) ≤ rs := by
      simp only [e, PosRUExpr.evalExact, val_abs_eq, float64Pow2Neg104, pow2Neg104_eq, hara, hbra] at hexact
      simpa only [val_abs_eq, Float64Val.val] using hexact
    have hrs_nn : 0 ≤ rs := by
      linarith [hva.1, hvb.1, show 0 ≤ (|a.hi.val| + |a.ihi.val| + (|b.hi.val| + |b.ihi.val|)) * (4 * u ^ 2) by positivity]
    obtain ⟨hvp1, ahv, hah, bhv, hbh, e1, hahiEq, hbhiEq, he1_nn, he1_le, herr1⟩ :=
      pairSum_part_valid_weak M hva.2.1 hvb.2.1 (isFin_of_abs hfin_ahi) (isFin_of_abs hfin_bhi) hrs_nn hrs
    obtain ⟨hvp2, aihv, haih, bihv, hbih, e2, haihiEq, hbihiEq, he2_nn, he2_le, herr2⟩ :=
      pairSum_part_valid_weak M hva.2.2.1 hvb.2.2.1 (isFin_of_abs hfin_aihi) (isFin_of_abs hfin_bihi) hrs_nn hrs
    have hpe1_sq : partErrSq (pairSum M a.hi a.lo b.hi b.lo).1 (pairSum M a.hi a.lo b.hi b.lo).2 (x.re + y.re) ≤
        (Real.sqrt (partErrSq a.hi a.lo x.re) + Real.sqrt (partErrSq b.hi b.lo y.re) + e1) ^ 2 := by
      cases hp1 : (pairSum M a.hi a.lo b.hi b.lo).1 with
      | finite hv hhv =>
        cases hp2 : (pairSum M a.hi a.lo b.hi b.lo).2 with
        | finite lv hlv =>
          obtain ⟨alv, hal, blv, hbl, haloEq, hbloEq, hbound⟩ := herr1 hv hhv lv hlv (Prod.ext hp1 hp2)
          change (x.re + y.re - hv - lv) ^ 2 ≤ _
          have hxa : |x.re - ahv - alv| = Real.sqrt (partErrSq a.hi a.lo x.re) := by
            simp [partErrSq, hahiEq, haloEq, Real.sqrt_sq_eq_abs]
          have hyb : |y.re - bhv - blv| = Real.sqrt (partErrSq b.hi b.lo y.re) := by
            simp [partErrSq, hbhiEq, hbloEq, Real.sqrt_sq_eq_abs]
          have hle : |x.re + y.re - hv - lv| ≤
              Real.sqrt (partErrSq a.hi a.lo x.re) + Real.sqrt (partErrSq b.hi b.lo y.re) + e1 := by
            linarith [hbound, hxa, hyb]
          calc (x.re + y.re - hv - lv) ^ 2
              = |x.re + y.re - hv - lv| ^ 2 := (sq_abs _).symm
            _ ≤ (Real.sqrt (partErrSq a.hi a.lo x.re) + Real.sqrt (partErrSq b.hi b.lo y.re) + e1) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hle 2
        | _ => change (0 : ℝ) ≤ _; positivity
      | _ => change (0 : ℝ) ≤ _; positivity
    have hpe2_sq : partErrSq (pairSum M a.ihi a.ilo b.ihi b.ilo).1 (pairSum M a.ihi a.ilo b.ihi b.ilo).2 (x.im + y.im) ≤
        (Real.sqrt (partErrSq a.ihi a.ilo x.im) + Real.sqrt (partErrSq b.ihi b.ilo y.im) + e2) ^ 2 := by
      cases hp1 : (pairSum M a.ihi a.ilo b.ihi b.ilo).1 with
      | finite hv hhv =>
        cases hp2 : (pairSum M a.ihi a.ilo b.ihi b.ilo).2 with
        | finite lv hlv =>
          obtain ⟨ailv, hail, bilv, hbil, hailoEq, hbiloEq, hbound⟩ := herr2 hv hhv lv hlv (Prod.ext hp1 hp2)
          change (x.im + y.im - hv - lv) ^ 2 ≤ _
          have hxa : |x.im - aihv - ailv| = Real.sqrt (partErrSq a.ihi a.ilo x.im) := by
            simp [partErrSq, haihiEq, hailoEq, Real.sqrt_sq_eq_abs]
          have hyb : |y.im - bihv - bilv| = Real.sqrt (partErrSq b.ihi b.ilo y.im) := by
            simp [partErrSq, hbihiEq, hbiloEq, Real.sqrt_sq_eq_abs]
          have hle : |x.im + y.im - hv - lv| ≤
              Real.sqrt (partErrSq a.ihi a.ilo x.im) + Real.sqrt (partErrSq b.ihi b.ilo y.im) + e2 := by
            linarith [hbound, hxa, hyb]
          calc (x.im + y.im - hv - lv) ^ 2
              = |x.im + y.im - hv - lv| ^ 2 := (sq_abs _).symm
            _ ≤ (Real.sqrt (partErrSq a.ihi a.ilo x.im) + Real.sqrt (partErrSq b.ihi b.ilo y.im) + e2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hle 2
        | _ => change (0 : ℝ) ≤ _; positivity
      | _ => change (0 : ℝ) ≤ _; positivity
    have he12_bnd : e1 + e2 ≤ (|a.hi.val| + |a.ihi.val| + (|b.hi.val| + |b.ihi.val|)) * (4 * u ^ 2) := by
      simp only [hahiEq, hbhiEq, haihiEq, hbihiEq, Float64Val.val] at he1_le he2_le ⊢; linarith
    have hmink := minkowski_2d
      (d₁ := Real.sqrt (partErrSq (pairSum M a.hi a.lo b.hi b.lo).1 (pairSum M a.hi a.lo b.hi b.lo).2 (x.re + y.re)))
      (d₂ := Real.sqrt (partErrSq (pairSum M a.ihi a.ilo b.ihi b.ilo).1 (pairSum M a.ihi a.ilo b.ihi b.ilo).2 (x.im + y.im)))
      (a₁ := Real.sqrt (partErrSq a.hi a.lo x.re)) (a₂ := Real.sqrt (partErrSq a.ihi a.ilo x.im))
      (b₁ := Real.sqrt (partErrSq b.hi b.lo y.re)) (b₂ := Real.sqrt (partErrSq b.ihi b.ilo y.im))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) he1_nn he2_nn hva.1 hvb.1
      (by rw [Real.sq_sqrt (partErrSq_nonneg _ _ _), Real.sq_sqrt (partErrSq_nonneg _ _ _)]; exact hva.2.2.2)
      (by rw [Real.sq_sqrt (partErrSq_nonneg _ _ _), Real.sq_sqrt (partErrSq_nonneg _ _ _)]; exact hvb.2.2.2)
      (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, hpe1_sq⟩)
      (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, hpe2_sq⟩)
    rw [Real.sq_sqrt (partErrSq_nonneg _ _ _), Real.sq_sqrt (partErrSq_nonneg _ _ _)] at hmink
    exact ⟨hrs_nn, hvp1, hvp2, hmink.trans (pow_le_pow_left₀ (by linarith [hva.1, hvb.1]) (by linarith) 2)⟩

private lemma weakValidReal_of_wide {a : RealBall} {x : ℝ} (h : WideValidReal a x) : WeakValidReal a x := by
  cases hr : a.rad with
  | finite r hrf =>
    unfold WideValidReal at h; rw [hr] at h
    unfold WeakValidReal; rw [hr]
    refine ⟨h.1, ?_, ?_⟩
    · cases hh : a.hi with
      | finite hv hhv =>
        cases hl : a.lo with
        | finite lv hlv => rw [hh, hl] at h; exact ⟨lv, hlv, rfl, wideSizeCond_lo_le_two_u h.2.1⟩
        | _ => rw [hh, hl] at h; exact False.elim h.2
      | _ => trivial
    · cases hh : a.hi <;> cases hl : a.lo <;> simp only [hh, hl] at h ⊢
      exact h.2.2
  | _ => simp [WeakValidReal, hr]

private lemma weakValidComplex_of_wide {a : ComplexBall} {x : ℂ} (h : WideValidComplex a x) :
    WeakValidComplex a x := by
  cases hr : a.rad with
  | finite r hrf =>
    unfold WideValidComplex at h; rw [hr] at h
    unfold WeakValidComplex; rw [hr]
    exact ⟨h.1, weakPart_of_widePart h.2.2.1, weakPart_of_widePart h.2.2.2,
      (Real.sqrt_le_left h.1).mp h.2.1⟩
  | _ => simp [WeakValidComplex, hr]

lemma wide_rnd_11 (M : ArithModel) :
    (∀ (a b : RealBall) (x y : ℝ), WideValidReal a x → WideValidReal b y →
      WideValidReal (ballAddRR M a b) (x + y)) ∧
    (∀ (a b : ComplexBall) (x y : ℂ), WideValidComplex a x → WideValidComplex b y →
      WideValidComplex (ballAddCC M a b) (x + y)) ∧
    (∀ (a : ComplexBall) (b : RealBall) (x : ℂ) (y : ℝ),
      WideValidComplex a x → WideValidReal b y →
      WideValidComplex (ballAddCR M a b) (x + (y : ℂ))) ∧
    (∀ (a : RealBall) (b : ComplexBall) (x : ℝ) (y : ℂ),
      WideValidReal a x → WideValidComplex b y →
      WideValidComplex (ballAddRC M a b) ((x : ℂ) + y)) := by
  have hCR : ∀ (a : ComplexBall) (b : RealBall) (x : ℂ) (y : ℝ),
      WideValidComplex a x → WideValidReal b y →
      WideValidComplex (ballAddCR M a b) (x + (y : ℂ)) := by
    intro a b x y hva hvb
    simp only [WideValidComplex, ballAddCR]
    cases hrad : M.fma_ru (M.add_ru a.hi.abs (magReal b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) with
    | posInf => trivial
    | negInf => trivial
    | nan => trivial
    | finite rs hrs =>
      let e : PosRUExpr :=
        .fma (.add (.leaf a.hi.abs) (.leaf (magReal b)))
             (.leaf float64Pow2Neg104) (.add (.leaf a.rad) (.leaf b.rad))
      have hnn : e.AllLeavesNonneg :=
        ⟨⟨abs_allLeavesNonneg a.hi, abs_allLeavesNonneg b.hi⟩,
         fun z hz h => by injection h with heq; subst heq; positivity,
         wideValidComplex_rad_nn hva, wideValidReal_rad_nn hvb⟩
      obtain ⟨hfin, hexact, _⟩ := (rnd_02 M).2 e hnn rs hrs hrad
      obtain ⟨_, ⟨_, hfin_ahi, hfin_bhi⟩, _, ⟨_, hfin_arad, hfin_brad⟩⟩ := hfin
      obtain ⟨ra, hra, hara⟩ := isFin_elim hfin_arad
      obtain ⟨rb, hrb, hbra⟩ := isFin_elim hfin_brad
      have hwa := weakValidComplex_of_wide hva
      have hwb := weakValidReal_of_wide hvb
      simp only [WideValidComplex, hara] at hva
      simp only [WeakValidComplex, hara] at hwa
      simp only [WideValidReal, hbra] at hvb
      simp only [WeakValidReal, hbra] at hwb
      have hrs_ge : (|a.hi.val| + |b.hi.val|) * (4 * u ^ 2) + (ra + rb) ≤ rs := by
        simp only [e, PosRUExpr.evalExact, magReal, val_abs_eq,
                   float64Pow2Neg104, pow2Neg104_eq, hara, hbra] at hexact
        simpa only [val_abs_eq, Float64Val.val] using hexact
      have h4_nn : 0 ≤ (|a.hi.val| + |b.hi.val|) * (4 * u ^ 2) := by positivity
      have hrs_nn : 0 ≤ rs := by linarith [hva.1, hvb.1]
      obtain ⟨hvp1, ahv, hah, bhv, hbh, e1, hahiEq, hbhiEq, he1_nn, he1_le, herr1⟩ :=
        pairSum_part_valid_weak M hwa.2.1 hwb.2.1 (isFin_of_abs hfin_ahi) (isFin_of_abs hfin_bhi) hrs_nn hrs
      have hre : (x + (y : ℂ)).re = x.re + y := by simp
      have him : (x + (y : ℂ)).im = x.im := by simp
      have hpe1_sq : partErrSq (pairSum M a.hi a.lo b.hi b.lo).1
          (pairSum M a.hi a.lo b.hi b.lo).2 (x.re + y) ≤
          (Real.sqrt (partErrSq a.hi a.lo x.re) + rb + e1) ^ 2 := by
        cases hp1 : (pairSum M a.hi a.lo b.hi b.lo).1 with
        | finite hv hhv =>
          cases hp2 : (pairSum M a.hi a.lo b.hi b.lo).2 with
          | finite lv hlv =>
            obtain ⟨alv, hal, blv, hbl, haloEq, hbloEq, hbound⟩ := herr1 hv hhv lv hlv (Prod.ext hp1 hp2)
            change (x.re + y - hv - lv) ^ 2 ≤ _
            have hxa : |x.re - ahv - alv| = Real.sqrt (partErrSq a.hi a.lo x.re) := by
              simp [partErrSq, hahiEq, haloEq, Real.sqrt_sq_eq_abs]
            have hyb : |y - bhv - blv| ≤ rb := by simp only [hbhiEq, hbloEq] at hwb; rw [sub_sub]; exact hwb.2.2
            have hle : |x.re + y - hv - lv| ≤ Real.sqrt (partErrSq a.hi a.lo x.re) + rb + e1 := by
              linarith [hbound, hxa, hyb]
            calc (x.re + y - hv - lv) ^ 2
                = |x.re + y - hv - lv| ^ 2 := (sq_abs _).symm
              _ ≤ (Real.sqrt (partErrSq a.hi a.lo x.re) + rb + e1) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hle 2
          | _ => change (0 : ℝ) ≤ _; positivity
        | _ => change (0 : ℝ) ≤ _; positivity
      have he1_bnd : e1 ≤ (|a.hi.val| + |b.hi.val|) * (4 * u ^ 2) := by
        simp only [hahiEq, hbhiEq, Float64Val.val] at he1_le ⊢; linarith
      set da := Real.sqrt (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im)
      set ds := Real.sqrt (partErrSq (pairSum M a.hi a.lo b.hi b.lo).1
          (pairSum M a.hi a.lo b.hi b.lo).2 (x.re + y) + partErrSq a.ihi a.ilo x.im)
      have hds_le : ds ≤ da + rb + e1 := by
        have hmink := minkowski_2d
          (d₁ := Real.sqrt (partErrSq (pairSum M a.hi a.lo b.hi b.lo).1 (pairSum M a.hi a.lo b.hi b.lo).2 (x.re + y)))
          (d₂ := Real.sqrt (partErrSq a.ihi a.ilo x.im))
          (a₁ := Real.sqrt (partErrSq a.hi a.lo x.re))
          (a₂ := Real.sqrt (partErrSq a.ihi a.ilo x.im))
          (b₁ := rb) (b₂ := 0) (e₁ := e1) (e₂ := 0) (ra := da) (rb := rb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) he1_nn le_rfl (Real.sqrt_nonneg _) hvb.1
          (by rw [Real.sq_sqrt (partErrSq_nonneg _ _ _), Real.sq_sqrt (partErrSq_nonneg _ _ _),
                  Real.sq_sqrt (add_nonneg (partErrSq_nonneg _ _ _) (partErrSq_nonneg _ _ _))])
          (by nlinarith)
          (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hvb.1]
              exact Real.sqrt_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg (partErrSq a.hi a.lo x.re), hvb.1, he1_nn], hpe1_sq⟩)
          (by simp [abs_of_nonneg (Real.sqrt_nonneg _)])
        rw [Real.sq_sqrt (partErrSq_nonneg _ _ _), Real.sq_sqrt (partErrSq_nonneg _ _ _)] at hmink
        exact (Real.sqrt_le_left (by linarith [Real.sqrt_nonneg (partErrSq a.hi a.lo x.re + partErrSq a.ihi a.ilo x.im), hvb.1, he1_nn])).mpr (by simpa using hmink)
      have hds_rs : ds ≤ rs := by linarith [hva.2.1]
      have hdl_ge : ra - da ≤ rs - ds := by linarith
      refine ⟨hrs_nn, by rwa [hre, him], ?_, ?_⟩
      · rw [hre]; exact widePart_of_validPart hvp1
      · rw [him]; exact widePart_mono hrs (by linarith [hvb.1]) hdl_ge hva.2.2.2
  refine ⟨?_, ?_, hCR, ?_⟩
  · intro a b x y hva hvb
    exact wideValidReal_of_valid (ballAddRR_valid_of_weak M a b x y (weakValidReal_of_wide hva) (weakValidReal_of_wide hvb))
  · intro a b x y hva hvb
    exact wideValidComplex_of_valid (ballAddCC_valid_of_weak M a b x y (weakValidComplex_of_wide hva) (weakValidComplex_of_wide hvb))
  · intro a b x y hva hvb
    rw [show ((x : ℂ) + y) = y + (x : ℂ) from add_comm _ _]
    exact hCR b a y x hvb hva

lemma rnd39_part_c (M : ArithModel) :
    (∀ (a b : RealBall) (x y : ℝ),
      WeakValidReal a x → WeakValidReal b y →
      (∀ r hr, a.rad = .finite r hr → (a.hi = .posInf → -r ≤ x) ∧ (a.hi = .negInf → x ≤ r)) →
      (∀ r hr, b.rad = .finite r hr → (b.hi = .posInf → -r ≤ y) ∧ (b.hi = .negInf → y ≤ r)) →
      ValidRealBall (ballAddRR M a b) (x + y)) ∧
    (∀ (a b : ComplexBall) (x y : ℂ),
      WeakValidComplex a x → WeakValidComplex b y →
      (∀ r hr, a.rad = .finite r hr →
        (a.hi = .posInf → -r ≤ x.re) ∧ (a.hi = .negInf → x.re ≤ r) ∧
        (a.ihi = .posInf → -r ≤ x.im) ∧ (a.ihi = .negInf → x.im ≤ r)) →
      (∀ r hr, b.rad = .finite r hr →
        (b.hi = .posInf → -r ≤ y.re) ∧ (b.hi = .negInf → y.re ≤ r) ∧
        (b.ihi = .posInf → -r ≤ y.im) ∧ (b.ihi = .negInf → y.im ≤ r)) →
      ValidComplexBall (ballAddCC M a b) (x + y)) :=
  ⟨fun a b x y ha hb _ _ => ballAddRR_valid_of_weak M a b x y ha hb,
   fun a b x y ha hb _ _ => ballAddCC_valid_of_weak M a b x y ha hb⟩

end NSOrbit.Rnd39Aux1
