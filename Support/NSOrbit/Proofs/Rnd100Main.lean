import Mathlib
import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd03Main

open scoped BigOperators Classical
open NSOrbit
open NSOrbit.Rnd2aDefs

namespace NSOrbit.Rnd100Main

private lemma zpow_le_omegaMax {e : ℤ} (he : e ≤ 1023) : (2 : ℝ) ^ e ≤ omegaMax := by
  have h := (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2
  rw [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1023)] at h
  exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) h

private lemma isFloat64_zero' : IsFloat64 0 := by
  have h := isFloat64_dyadic 0 0 (by norm_num) (by norm_num) (by norm_num)
  simpa using h

private lemma isFloat64_neg' {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) := by
  refine ⟨?_, by simpa [abs_neg] using hx.2⟩
  rcases hx.1 with ⟨m, e, hm, he, rfl⟩
  exact ⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; ring⟩

private lemma isFloat64_zpow' {e : ℤ} (h1 : (-1074 : ℤ) ≤ e) (h2 : e ≤ 1023) :
    IsFloat64 ((2 : ℝ) ^ e) :=
  RoundingBallsAux.isFloat64_zpow e h1 h2

private lemma isFloat64_of_unbounded_le_zpow {x : ℝ} {e : ℤ}
    (hx : IsFloat64Unbounded x) (he : e ≤ 1023) (hb : |x| ≤ (2 : ℝ) ^ e) :
    IsFloat64 x :=
  ⟨hx, le_trans hb (zpow_le_omegaMax he)⟩

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) :
    M.rn x = x :=
  (NSOrbit.rnd_01 M).1.2.2.1 x hx

private lemma rn_mono (M : ArithModel) : Monotone M.rn :=
  (NSOrbit.rnd_01 M).1.1

private lemma rn_neg (M : ArithModel) (x : ℝ) : M.rn (-x) = -M.rn x :=
  (NSOrbit.rnd_01 M).1.2.1 x

private lemma roundRNVal_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx.1
  unfold roundRNVal
  rw [dif_pos (by simpa [h] using hx.2)]
  congr 1

private lemma f64_eq_finite {x : ℝ} (hx : IsFloat64 x) : f64 x = .finite x hx :=
  dif_pos hx

private lemma isFloat64_int_of_ge_pow52 {x : ℝ} (hx : IsFloat64Unbounded x)
    (hge : (2 : ℝ) ^ (52 : ℤ) ≤ |x|) :
    ∃ n : ℤ, x = (n : ℝ) := by
  rcases hx with ⟨m, e, hm, _, rfl⟩
  have he : 0 ≤ e := by
    by_contra hlt
    have he1 : e ≤ -1 := by omega
    have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by exact_mod_cast (show |m| < (2 : ℤ) ^ 53 by omega)
      rw [Int.cast_abs] at this
      exact this.trans_eq (by norm_num)
    have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he1
    have hmul : |(m : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (52 : ℤ) := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      calc |(m : ℝ)| * (2 : ℝ) ^ e
          < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e :=
            mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) e)
        _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) :=
            mul_le_mul_of_nonneg_left hpow (zpow_nonneg (by norm_num) 53)
        _ = (2 : ℝ) ^ (52 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith
  refine ⟨m * (2 : ℤ) ^ e.toNat, ?_⟩
  push_cast
  rw [show (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat by rw [← zpow_natCast, Int.toNat_of_nonneg he]]

private lemma exists_nonneg_exp_rep_of_int {n : ℤ} (hn : IsFloat64Unbounded (n : ℝ)) :
    ∃ m e : ℤ, |m| ≤ (2 : ℤ) ^ 53 - 1 ∧ 0 ≤ e ∧ (n : ℝ) = (m : ℝ) * (2 : ℝ) ^ e := by
  by_cases hlt : |(n : ℝ)| < (2 : ℝ) ^ (52 : ℤ)
  · have hn_le : |n| ≤ (2 : ℤ) ^ 53 - 1 := by
      have : ((|n| : ℤ) : ℝ) < (((2 : ℤ) ^ 52 : ℤ) : ℝ) := by
        rw [Int.cast_abs]; exact hlt.trans_eq (by norm_num)
      have : |n| < (2 : ℤ) ^ 52 := by exact_mod_cast this
      omega
    exact ⟨n, 0, hn_le, le_rfl, by simp⟩
  · push Not at hlt
    rcases hn with ⟨m, e, hm, _, heq⟩
    have he : 0 ≤ e := by
      by_contra hneg
      have he1 : e ≤ -1 := by omega
      have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
        have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
          exact_mod_cast (show |m| < (2 : ℤ) ^ 53 by omega)
        rw [Int.cast_abs] at this
        exact this.trans_eq (by norm_num)
      have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he1
      have hmul : |(m : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (52 : ℤ) := by
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
        calc |(m : ℝ)| * (2 : ℝ) ^ e
            < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e :=
              mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) e)
          _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) :=
              mul_le_mul_of_nonneg_left hpow (zpow_nonneg (by norm_num) 53)
          _ = (2 : ℝ) ^ (52 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [← heq] at hmul
      linarith
    exact ⟨m, e, hm, he, heq⟩

private lemma abs_sub_rintZ_le_half (x : ℝ) : |x - (rintZ x : ℝ)| ≤ (1 / 2 : ℝ) := by
  have hfr_lo : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr_hi : Int.fract x < 1 := Int.fract_lt_one x
  have hfr_eq : x - (⌊x⌋ : ℝ) = Int.fract x := rfl
  unfold rintZ
  split_ifs with h1 h2 h3
  · rw [hfr_eq, abs_of_nonneg hfr_lo]; linarith
  · push_cast
    rw [show x - ((⌊x⌋ : ℝ) + 1) = Int.fract x - 1 by linarith,
      abs_of_neg (by linarith)]
    linarith
  · have heq : Int.fract x = 1 / 2 := by linarith
    rw [hfr_eq, heq]; norm_num
  · have heq : Int.fract x = 1 / 2 := by linarith
    push_cast
    rw [show x - ((⌊x⌋ : ℝ) + 1) = Int.fract x - 1 by linarith, heq]
    norm_num

private lemma rintZ_of_int (n : ℤ) : rintZ (n : ℝ) = n := by
  unfold rintZ
  simp [Int.fract_intCast]

private lemma rintZ_eq_zero_of_abs_le_half {x : ℝ} (hx : |x| ≤ (1 / 2 : ℝ)) : rintZ x = 0 := by
  have hlo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hhi : x ≤ (1 / 2 : ℝ) := (abs_le.mp hx).2
  unfold rintZ
  by_cases hpos : 0 ≤ x
  · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hpos, by norm_num; linarith⟩
    have hfr : Int.fract x = x := by simp [Int.fract, hfl]
    simp only [hfr, hfl]
    split_ifs with h1 h2 h3
    · rfl
    · linarith
    · rfl
    · exfalso; exact h3 ⟨0, by norm_num⟩
  · push Not at hpos
    have hfl : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfr : Int.fract x = x + 1 := by simp [Int.fract, hfl]
    simp only [hfr, hfl]
    split_ifs with h1 h2 h3
    · linarith
    · norm_num
    · exfalso; rcases h3 with ⟨k, hk⟩; omega
    · norm_num

private lemma abs_rintZ_le_of_abs_le {x : ℝ} {B : ℤ} (_hB : 0 ≤ B) (hx : |x| ≤ (B : ℝ)) :
    |rintZ x| ≤ B := by
  have hlo : -(B : ℝ) ≤ x := (abs_le.mp hx).1
  have hhi : x ≤ (B : ℝ) := (abs_le.mp hx).2
  have hfl_ge : -B ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using hlo)
  have hfl_le : ⌊x⌋ ≤ B := Int.cast_le.mp (le_trans (Int.floor_le x) (by simpa using hhi))
  have hle_B : rintZ x ≤ B := by
    rcases eq_or_lt_of_le hfl_le with heq | hlt
    · have hx_eq : x = (B : ℝ) := by
        have h1 : (B : ℝ) ≤ x := by rw [← heq]; exact Int.floor_le x
        linarith
      rw [hx_eq, rintZ_of_int]
    · unfold rintZ
      split_ifs <;> omega
  have hge_negB : -B ≤ rintZ x := by
    unfold rintZ
    split_ifs <;> omega
  exact abs_le.mpr ⟨hge_negB, hle_B⟩

private lemma isFloat64_rintZ_of_isFloat64Unbounded {x : ℝ} {e : ℤ}
    (hx : IsFloat64Unbounded x) (he : e ≤ 1023) (hb : |x| ≤ (2 : ℝ) ^ e) :
    IsFloat64 (rintZ x : ℝ) := by
  by_cases h52 : (2 : ℝ) ^ (52 : ℤ) ≤ |x|
  · obtain ⟨n, rfl⟩ := isFloat64_int_of_ge_pow52 hx h52
    rw [rintZ_of_int]
    exact isFloat64_of_unbounded_le_zpow hx he hb
  · push Not at h52
    have hr : |rintZ x| ≤ (2 : ℤ) ^ 52 := by
      refine abs_rintZ_le_of_abs_le (by norm_num) ?_
      exact_mod_cast h52.le
    have hrm : |rintZ x| ≤ (2 : ℤ) ^ 53 - 1 := by omega
    have hfin := isFloat64_dyadic (rintZ x) 0 hrm (by norm_num) (by norm_num)
    simpa using hfin

private lemma isFloat64_sub_rintZ (M : ArithModel) {q : ℝ} (hq : IsFloat64Unbounded q) :
    IsFloat64 (q - (rintZ q : ℝ)) := by
  have hrem_le : |q - (rintZ q : ℝ)| ≤ (1 / 2 : ℝ) := abs_sub_rintZ_le_half q
  have hle_half : |q - (rintZ q : ℝ)| ≤ (2 : ℝ) ^ (-1 : ℤ) := by
    simpa [zpow_neg_one] using hrem_le
  by_cases h52 : (2 : ℝ) ^ (52 : ℤ) ≤ |q|
  · obtain ⟨n, rfl⟩ := isFloat64_int_of_ge_pow52 hq h52
    rw [rintZ_of_int, sub_self]
    exact isFloat64_zero'
  · by_cases hhalf : |q| ≤ (1 / 2 : ℝ)
    · rw [rintZ_eq_zero_of_abs_le_half hhalf, Int.cast_zero, sub_zero]
      exact isFloat64_of_unbounded_le_zpow hq (by norm_num : (-1 : ℤ) ≤ 1023)
        (by simpa [zpow_neg_one] using hhalf)
    · push Not at h52 hhalf
      rcases hq with ⟨m, e, hm, _, rfl⟩
      have he_ge : (-53 : ℤ) ≤ e := by
        by_contra hlt
        have he1 : e ≤ -54 := by omega
        have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
          have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
            exact_mod_cast (show |m| < (2 : ℤ) ^ 53 by omega)
          rw [Int.cast_abs] at this
          exact this.trans_eq (by norm_num)
        have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-54 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he1
        have hmul : |(m : ℝ) * (2 : ℝ) ^ e| < (1 / 2 : ℝ) := by
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
          calc |(m : ℝ)| * (2 : ℝ) ^ e
              < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e :=
                mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) e)
            _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-54 : ℤ) :=
                mul_le_mul_of_nonneg_left hpow (zpow_nonneg (by norm_num) 53)
            _ = (1 / 2 : ℝ) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        linarith
      by_cases he0 : 0 ≤ e
      · set n : ℤ := m * (2 : ℤ) ^ e.toNat
        have heq : (m : ℝ) * (2 : ℝ) ^ e = (n : ℝ) := by
          simp only [n]
          push_cast
          rw [show (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat by
            rw [← zpow_natCast, Int.toNat_of_nonneg he0]]
        rw [heq, rintZ_of_int, sub_self]
        exact isFloat64_zero'
      · push Not at he0
        set k : ℕ := (-e).toNat
        have hk : (k : ℤ) = -e := Int.toNat_of_nonneg (by omega)
        set n : ℤ := rintZ ((m : ℝ) * (2 : ℝ) ^ e)
        have hdiff_eq : (m : ℝ) * (2 : ℝ) ^ e - (n : ℝ) =
            ((m - n * (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ e := by
          push_cast
          have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ e = 1 := by
            rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
          calc (m : ℝ) * (2 : ℝ) ^ e - (n : ℝ)
              = (m : ℝ) * (2 : ℝ) ^ e - (n : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ e) := by rw [hpow, mul_one]
            _ = ((m : ℝ) - (n : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ e := by ring
        have hb : |((m - n * (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (e + 53) := by
          rw [← hdiff_eq]
          exact hle_half.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        have hu : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e - (n : ℝ)) := by
          rw [hdiff_eq]
          exact (NSOrbit.rnd_01 M).2.1 e (m - n * (2 : ℤ) ^ k)
            (by omega) hb
        exact isFloat64_of_unbounded_le_zpow hu (by norm_num) hle_half

private lemma split_halves (M : ArithModel) (n : ℤ)
    (hn_fin : IsFloat64 (n : ℝ)) (hn_bd : |n| ≤ (2 : ℤ) ^ 124) :
    let y : Float64Val := .finite (n : ℝ) hn_fin
    let y1 := rintF (M.mul_rn y (f64 ((2 : ℝ) ^ (-63 : ℤ))))
    let y0 := M.fma_rn y1.neg (f64 ((2 : ℝ) ^ (63 : ℤ))) y
    u128 (double2ll y1 * (2 : ℤ) ^ 63 + double2ll y0) = u128 n := by
  have hf_neg63 : IsFloat64 ((2 : ℝ) ^ (-63 : ℤ)) := isFloat64_zpow' (by norm_num) (by norm_num)
  have hf_pos63 : IsFloat64 ((2 : ℝ) ^ (63 : ℤ)) := isFloat64_zpow' (by norm_num) (by norm_num)
  obtain ⟨m, e, hm, he0, hn_rep⟩ := exists_nonneg_exp_rep_of_int hn_fin.1
  have hn_scaled_eq : (n : ℝ) * (2 : ℝ) ^ (-63 : ℤ) = (m : ℝ) * (2 : ℝ) ^ (e - 63) := by
    rw [hn_rep, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
  have hscaled_le : |(n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)| ≤ (2 : ℝ) ^ (61 : ℤ) := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-63))]
    have hn_r : |(n : ℝ)| ≤ (2 : ℝ) ^ (124 : ℤ) := by
      have : ((|n| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 124 : ℤ) : ℝ) := by exact_mod_cast hn_bd
      rw [Int.cast_abs] at this
      exact this.trans_eq (by norm_num)
    calc |(n : ℝ)| * (2 : ℝ) ^ (-63 : ℤ)
        ≤ (2 : ℝ) ^ (124 : ℤ) * (2 : ℝ) ^ (-63 : ℤ) :=
          mul_le_mul_of_nonneg_right hn_r (zpow_nonneg (by norm_num) (-63))
      _ = (2 : ℝ) ^ (61 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hscaled_u : IsFloat64Unbounded ((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)) := by
    rw [hn_scaled_eq]
    have hm' : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
      have : ((|m| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by exact_mod_cast (show |m| ≤ (2 : ℤ) ^ 53 by omega)
      rw [Int.cast_abs] at this
      exact this.trans_eq (by norm_num)
    have hb : |(m : ℝ) * (2 : ℝ) ^ (e - 63)| ≤ (2 : ℝ) ^ ((e - 63) + 53) := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm ((2 : ℝ) ^ (e - 63))]
      exact mul_le_mul_of_nonneg_right hm' (zpow_nonneg (by norm_num) _)
    exact (NSOrbit.rnd_01 M).2.1 (e - 63) m (by omega) hb
  have hscaled_fin : IsFloat64 ((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)) :=
    isFloat64_of_unbounded_le_zpow hscaled_u (by norm_num) hscaled_le
  have hmul_eq : M.mul_rn (.finite (n : ℝ) hn_fin) (f64 ((2 : ℝ) ^ (-63 : ℤ))) =
      .finite ((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)) hscaled_fin := by
    rw [f64_eq_finite hf_neg63, M.mul_rn_eq]
    simpa [ieeeMul] using roundRNVal_exact M hscaled_fin
  set n1 : ℤ := rintZ ((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ))
  have hn1_fin : IsFloat64 (n1 : ℝ) :=
    isFloat64_rintZ_of_isFloat64Unbounded hscaled_u (by norm_num) hscaled_le
  have hy1_eq : rintF (M.mul_rn (.finite (n : ℝ) hn_fin) (f64 ((2 : ℝ) ^ (-63 : ℤ)))) =
      .finite (n1 : ℝ) hn1_fin := by
    rw [hmul_eq, rintF, f64_eq_finite hn1_fin]
  have hn1_bd : |n1| ≤ (2 : ℤ) ^ 61 :=
    abs_rintZ_le_of_abs_le (by norm_num) (hscaled_le.trans_eq (by norm_num))
  have hdll1 : double2ll (.finite (n1 : ℝ) hn1_fin) = n1 := by
    simp only [double2ll, rintZ_of_int]
    have h1 := (abs_le.mp hn1_bd).1
    have h2 := (abs_le.mp hn1_bd).2
    omega
  set n0 : ℤ := n - n1 * (2 : ℤ) ^ 63
  have hd_eq : (-(n1 : ℝ)) * (2 : ℝ) ^ (63 : ℤ) + (n : ℝ) = (n0 : ℝ) := by
    simp only [n0]; push_cast; ring
  have hd_le : |(n0 : ℝ)| ≤ (2 : ℝ) ^ (62 : ℤ) := by
    have hrem := abs_sub_rintZ_le_half ((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ))
    have hmul := mul_le_mul_of_nonneg_right hrem (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 63)
    rw [← abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) 63), ← abs_mul, sub_mul, mul_assoc,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (-63 : ℤ) + 63 = 0 by norm_num, zpow_zero, mul_one] at hmul
    have hlhs : (n : ℝ) - (n1 : ℝ) * (2 : ℝ) ^ (63 : ℤ) = (n0 : ℝ) := by
      simp only [n0]; push_cast; ring
    have hrhs : (1 / 2 : ℝ) * |(2 : ℝ) ^ (63 : ℤ)| = (2 : ℝ) ^ (62 : ℤ) := by
      rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) 63)]
      norm_num
    rw [show rintZ ((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)) = n1 from rfl, hlhs] at hmul
    exact hmul.trans_eq hrhs
  have hn0_bd : |n0| ≤ (2 : ℤ) ^ 62 := by
    have : ((|n0| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 62 : ℤ) : ℝ) := by
      rw [Int.cast_abs]; exact hd_le.trans_eq (by norm_num)
    exact_mod_cast this
  have hn0_u : IsFloat64Unbounded (n0 : ℝ) := by
    by_cases h62 : |n| ≤ (2 : ℤ) ^ 62
    · have hhalf : |(n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)| ≤ (1 / 2 : ℝ) := by
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-63))]
        have hn_r : |(n : ℝ)| ≤ (2 : ℝ) ^ (62 : ℤ) := by
          have : ((|n| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 62 : ℤ) : ℝ) := by exact_mod_cast h62
          rw [Int.cast_abs] at this
          exact this.trans_eq (by norm_num)
        calc |(n : ℝ)| * (2 : ℝ) ^ (-63 : ℤ)
            ≤ (2 : ℝ) ^ (62 : ℤ) * (2 : ℝ) ^ (-63 : ℤ) :=
              mul_le_mul_of_nonneg_right hn_r (zpow_nonneg (by norm_num) (-63))
          _ = (1 / 2 : ℝ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hn1_0 : n1 = 0 := rintZ_eq_zero_of_abs_le_half hhalf
      have hn0_eq : n0 = n := by simp [n0, hn1_0]
      rw [hn0_eq]
      exact hn_fin.1
    · push Not at h62
      have he_ge10 : (10 : ℤ) ≤ e := by
        by_contra hlt
        have he9 : e ≤ 9 := by omega
        have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
          have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
            exact_mod_cast (show |m| < (2 : ℤ) ^ 53 by omega)
          rw [Int.cast_abs] at this
          exact this.trans_eq (by norm_num)
        have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (9 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he9
        have hmul : |(n : ℝ)| < (2 : ℝ) ^ (62 : ℤ) := by
          rw [hn_rep, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
          calc |(m : ℝ)| * (2 : ℝ) ^ e
              < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e :=
                mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num) e)
            _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (9 : ℤ) :=
                mul_le_mul_of_nonneg_left hpow (zpow_nonneg (by norm_num) 53)
            _ = (2 : ℝ) ^ (62 : ℤ) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have hn_gt : (2 : ℝ) ^ (62 : ℤ) < |(n : ℝ)| := by
          have : (((2 : ℤ) ^ 62 : ℤ) : ℝ) < ((|n| : ℤ) : ℝ) := by exact_mod_cast h62
          rw [Int.cast_abs] at this
          exact (by norm_num : (2 : ℝ) ^ (62 : ℤ) = (((2 : ℤ) ^ 62 : ℤ) : ℝ)).trans_lt this
        linarith
      by_cases he63 : 63 ≤ e
      · set q : ℤ := m * (2 : ℤ) ^ (e - 63).toNat
        have hq_eq : (n : ℝ) * (2 : ℝ) ^ (-63 : ℤ) = (q : ℝ) := by
          rw [hn_scaled_eq]; simp only [q]; push_cast
          rw [show (2 : ℝ) ^ (e - 63) = (2 : ℝ) ^ (e - 63).toNat by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
        have hn1_q : n1 = q := by rw [show n1 = rintZ ((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)) from rfl, hq_eq, rintZ_of_int]
        have hn0_0 : (n0 : ℝ) = 0 := by
          rw [← hd_eq, hn1_q, ← hq_eq]
          calc -((n : ℝ) * (2 : ℝ) ^ (-63 : ℤ)) * (2 : ℝ) ^ (63 : ℤ) + (n : ℝ)
              = -((n : ℝ) * ((2 : ℝ) ^ (-63 : ℤ) * (2 : ℝ) ^ (63 : ℤ))) + (n : ℝ) := by ring
            _ = 0 := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one,
                  neg_add_cancel]
        rw [hn0_0]
        exact isFloat64_zero'.1
      · push Not at he63
        set k : ℕ := (63 - e).toNat
        have hk : (k : ℤ) = 63 - e := Int.toNat_of_nonneg (by omega)
        have hm_pow : (n : ℝ) = (m : ℝ) * (2 : ℝ) ^ e := hn_rep
        have hmul_eq : (n0 : ℝ) = ((m - n1 * (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ e := by
          rw [← hd_eq, hm_pow]; push_cast
          have hpow : (2 : ℝ) ^ k * (2 : ℝ) ^ e = (2 : ℝ) ^ (63 : ℤ) := by
            rw [← zpow_natCast, hk, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; omega
          calc -(n1 : ℝ) * (2 : ℝ) ^ (63 : ℤ) + (m : ℝ) * (2 : ℝ) ^ e
              = -(n1 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ e) + (m : ℝ) * (2 : ℝ) ^ e := by rw [hpow]
            _ = ((m : ℝ) - (n1 : ℝ) * (2 : ℝ) ^ k) * (2 : ℝ) ^ e := by ring
        have hb : |((m - n1 * (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (e + 53) := by
          rw [← hmul_eq]
          exact hd_le.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
        rw [hmul_eq]
        exact (NSOrbit.rnd_01 M).2.1 e (m - n1 * (2 : ℤ) ^ k) (by omega) hb
  have hn0_fin : IsFloat64 (n0 : ℝ) :=
    isFloat64_of_unbounded_le_zpow hn0_u (by norm_num) hd_le
  have hfma_eq : M.fma_rn (.finite (-(n1 : ℝ)) (isFloat64_neg' hn1_fin))
      (f64 ((2 : ℝ) ^ (63 : ℤ))) (.finite (n : ℝ) hn_fin) =
      .finite (n0 : ℝ) hn0_fin := by
    rw [f64_eq_finite hf_pos63, M.fma_rn_eq]
    simp only [ieeeFma, hd_eq]
    exact roundRNVal_exact M hn0_fin
  have hdll0 : double2ll (.finite (n0 : ℝ) hn0_fin) = n0 := by
    simp only [double2ll, rintZ_of_int]
    have h1 := (abs_le.mp hn0_bd).1
    have h2 := (abs_le.mp hn0_bd).2
    omega
  change u128 (double2ll (rintF (M.mul_rn (.finite (n : ℝ) hn_fin) (f64 ((2 : ℝ) ^ (-63 : ℤ))))) *
      (2 : ℤ) ^ 63 +
    double2ll (M.fma_rn (rintF (M.mul_rn (.finite (n : ℝ) hn_fin) (f64 ((2 : ℝ) ^ (-63 : ℤ))))).neg
      (f64 ((2 : ℝ) ^ (63 : ℤ))) (.finite (n : ℝ) hn_fin))) = u128 n
  rw [hy1_eq, Float64Val.neg, hfma_eq, hdll1, hdll0]
  congr 1
  simp only [n0]
  ring

end NSOrbit.Rnd100Main

namespace NSOrbit

open NSOrbit.Rnd100Main
open NSOrbit.Rnd2aDefs

theorem rnd_100 : RND_100 := by
  intro M x t hx ht1 ht2 hbd
  cases x with
  | posInf => exact False.elim hx
  | negInf => exact False.elim hx
  | nan => exact False.elim hx
  | finite xv hxv =>
    have hpt := pow2i_eq t ht1 ht2
    have h124_fin : IsFloat64 ((2 : ℝ) ^ (124 : ℤ)) := isFloat64_zpow' (by norm_num) (by norm_num)
    have hneg400_fin : IsFloat64 ((2 : ℝ) ^ (-400 : ℤ)) := isFloat64_zpow' (by norm_num) (by norm_num)
    have hneg1022_fin : IsFloat64 ((2 : ℝ) ^ (-1022 : ℤ)) := isFloat64_zpow' (by norm_num) (by norm_num)
    set qv : ℝ := M.rn (xv * (2 : ℝ) ^ t)
    have hqv_le : |qv| ≤ (2 : ℝ) ^ (124 : ℤ) := by
      have hlo : -((2 : ℝ) ^ (124 : ℤ)) ≤ xv * (2 : ℝ) ^ t := (abs_le.mp hbd).1
      have hhi : xv * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (124 : ℤ) := (abs_le.mp hbd).2
      have hup : qv ≤ (2 : ℝ) ^ (124 : ℤ) := by
        calc qv ≤ M.rn ((2 : ℝ) ^ (124 : ℤ)) := rn_mono M hhi
          _ = (2 : ℝ) ^ (124 : ℤ) := rn_exact M h124_fin.1
      have hdn : -((2 : ℝ) ^ (124 : ℤ)) ≤ qv := by
        calc -((2 : ℝ) ^ (124 : ℤ)) = -M.rn ((2 : ℝ) ^ (124 : ℤ)) := by rw [rn_exact M h124_fin.1]
          _ = M.rn (-((2 : ℝ) ^ (124 : ℤ))) := (rn_neg M _).symm
          _ ≤ qv := rn_mono M hlo
      exact abs_le.mpr ⟨hdn, hup⟩
    have hqv_fin : IsFloat64 qv := isFloat64_of_unbounded_le_zpow (M.rn_mem _) (by norm_num) hqv_le
    have hq_eq : M.mul_rn (.finite xv hxv) (pow2i t) = .finite qv hqv_fin := by
      rw [hpt, M.mul_rn_eq]
      simp only [ieeeMul]
      unfold roundRNVal
      rw [dif_pos hqv_fin.2]
    set n : ℤ := rintZ qv
    have hn_fin : IsFloat64 (n : ℝ) := isFloat64_rintZ_of_isFloat64Unbounded hqv_fin.1 (by norm_num) hqv_le
    have hn_bd : |n| ≤ (2 : ℤ) ^ 124 :=
      abs_rintZ_le_of_abs_le (by norm_num) (hqv_le.trans_eq (by norm_num))
    have hy_eq : rintF (.finite qv hqv_fin) = .finite (n : ℝ) hn_fin := by
      rw [rintF, f64_eq_finite hn_fin]
    have hv_eq := split_halves M n hn_fin hn_bd
    dsimp only [nearestInt128]
    rw [hq_eq, hy_eq]
    have hval_x : (Float64Val.finite xv hxv).val = xv := rfl
    have hval_q : (Float64Val.finite qv hqv_fin).val = qv := rfl
    refine ⟨trivial, rfl, ?_, hv_eq, ?_⟩
    ·
      by_cases hcond : fLt (Float64Val.finite qv hqv_fin).abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧
          ¬ fEq (Float64Val.finite xv hxv) float64Zero
      · rw [if_pos hcond, f64_eq_finite hneg400_fin]; trivial
      · rw [if_neg hcond]
        have hsub_fin : IsFloat64 (qv - (n : ℝ)) := isFloat64_sub_rintZ M hqv_fin.1
        rw [M.sub_rn_eq]
        simp only [ieeeAdd, Float64Val.neg, ← sub_eq_add_neg]
        rw [roundRNVal_exact M hsub_fin]
        trivial
    ·
      by_cases hx0 : xv = 0
      · have hqv0 : qv = 0 := by simp [qv, hx0, rn_exact M isFloat64_zero'.1]
        have hn0 : n = 0 := by simp only [n, hqv0]; simpa using rintZ_of_int 0
        have hnot : ¬ (fLt (Float64Val.finite qv hqv_fin).abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧
            ¬ fEq (Float64Val.finite xv hxv) float64Zero) := by
          intro ⟨_, hne⟩; exact hne (by simp [fEq, float64Zero, hx0])
        rw [if_neg hnot]
        have hsub_fin : IsFloat64 (qv - (n : ℝ)) := isFloat64_sub_rintZ M hqv_fin.1
        have hsub_eq : M.sub_rn (.finite qv hqv_fin) (.finite (n : ℝ) hn_fin) =
            .finite (qv - (n : ℝ)) hsub_fin := by
          rw [M.sub_rn_eq]
          simp only [ieeeAdd, Float64Val.neg, ← sub_eq_add_neg]
          exact roundRNVal_exact M hsub_fin
        rw [hsub_eq]
        simp only [Float64Val.val, hx0, zero_mul, hqv0, show rintZ 0 = 0 by simpa using rintZ_of_int 0,
          hn0, Int.cast_zero, sub_self, abs_zero, le_rfl]
        exact ⟨trivial, by norm_num, fun _ => trivial⟩
      · by_cases hsmall : |qv| < (2 : ℝ) ^ (-400 : ℤ)
        · have hcond : fLt (Float64Val.finite qv hqv_fin).abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧
              ¬ fEq (Float64Val.finite xv hxv) float64Zero := by
            refine ⟨?_, ?_⟩
            · rw [f64_eq_finite hneg400_fin]; exact hsmall
            · simp [fEq, float64Zero, hx0]
          rw [if_pos hcond, f64_eq_finite hneg400_fin]
          have hxv_lt : |xv * (2 : ℝ) ^ t| < (2 : ℝ) ^ (-400 : ℤ) := by
            refine abs_lt.mpr ⟨?_, ?_⟩
            · by_contra hle
              push Not at hle
              have := rn_mono M hle
              rw [rn_neg, rn_exact M hneg400_fin.1] at this
              linarith [(abs_lt.mp hsmall).1]
            · by_contra hle
              push Not at hle
              have := rn_mono M hle
              rw [rn_exact M hneg400_fin.1] at this
              linarith [(abs_lt.mp hsmall).2]
          have h400_le_half : (2 : ℝ) ^ (-400 : ℤ) ≤ (1 / 2 : ℝ) := by
            calc (2 : ℝ) ^ (-400 : ℤ) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
                  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
              _ = (1 / 2 : ℝ) := by norm_num
          have hn0 : n = 0 := rintZ_eq_zero_of_abs_le_half (le_trans hsmall.le h400_le_half)
          have hpos400 : (0 : ℝ) < (2 : ℝ) ^ (-400 : ℤ) := zpow_pos (by norm_num) (-400)
          simp only [Float64Val.val, abs_of_pos hpos400]
          rw [show rintZ qv = 0 from hn0]
          simp only [Int.cast_zero, sub_zero]
          exact ⟨hxv_lt.le, h400_le_half, fun h => (ne_of_gt hpos400 h).elim⟩
        · push Not at hsmall
          have hcond : ¬ (fLt (Float64Val.finite qv hqv_fin).abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧
              ¬ fEq (Float64Val.finite xv hxv) float64Zero) := by
            intro ⟨hlt, _⟩
            rw [f64_eq_finite hneg400_fin] at hlt
            exact not_lt.mpr hsmall hlt
          rw [if_neg hcond]
          have hge_1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |xv * (2 : ℝ) ^ t| := by
            by_contra hlt
            push Not at hlt
            have hup : qv ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
              calc qv ≤ M.rn ((2 : ℝ) ^ (-1022 : ℤ)) := rn_mono M (abs_lt.mp hlt).2.le
                _ = (2 : ℝ) ^ (-1022 : ℤ) := rn_exact M hneg1022_fin.1
            have hdn : -((2 : ℝ) ^ (-1022 : ℤ)) ≤ qv := by
              calc -((2 : ℝ) ^ (-1022 : ℤ)) = -M.rn ((2 : ℝ) ^ (-1022 : ℤ)) := by
                    rw [rn_exact M hneg1022_fin.1]
                _ = M.rn (-((2 : ℝ) ^ (-1022 : ℤ))) := (rn_neg M _).symm
                _ ≤ qv := rn_mono M (abs_lt.mp hlt).1.le
            have hqv_tiny : |qv| ≤ (2 : ℝ) ^ (-1022 : ℤ) := abs_le.mpr ⟨hdn, hup⟩
            have : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-400 : ℤ) :=
              zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
            linarith
          have h03 := NSOrbit.rnd_03 M xv t hxv.1 (Or.inr hge_1022)
          have hqv_exact : qv = xv * (2 : ℝ) ^ t := h03.2
          have hsub_fin : IsFloat64 (qv - (n : ℝ)) := isFloat64_sub_rintZ M hqv_fin.1
          have hsub_eq : M.sub_rn (.finite qv hqv_fin) (.finite (n : ℝ) hn_fin) =
              .finite (qv - (n : ℝ)) hsub_fin := by
            rw [M.sub_rn_eq]
            simp only [ieeeAdd, Float64Val.neg, ← sub_eq_add_neg]
            exact roundRNVal_exact M hsub_fin
          rw [hsub_eq]
          simp only [Float64Val.val]
          have hnq : n = rintZ (xv * (2 : ℝ) ^ t) := by rw [show n = rintZ qv from rfl, hqv_exact]
          rw [show rintZ qv = n from rfl, hnq, hqv_exact]
          exact ⟨le_rfl, hqv_exact ▸ abs_sub_rintZ_le_half qv, fun h => sub_eq_zero.mp h⟩

end NSOrbit
