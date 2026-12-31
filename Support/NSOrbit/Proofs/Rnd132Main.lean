import Mathlib
import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.Rnd04Main

open NSOrbit NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit

namespace Rnd132Main

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma omegaMax_pos : 0 < omegaMax :=
  sub_pos.mpr (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (971 : ℤ) < 1024))

private lemma isFloat64_zero : IsFloat64 0 :=
  ⟨isFloat64Unbounded_zero, by simpa using omegaMax_pos.le⟩

private lemma isFloat64Unbounded_int {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) :
    IsFloat64Unbounded (n : ℝ) :=
  ⟨n, 0, hn, by norm_num, by simp⟩

private lemma pow_le_omegaMax {k : ℤ} (hk : k ≤ 1023) : (2 : ℝ) ^ k ≤ omegaMax := by
  have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
  have h2 : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := by
    unfold omegaMax
    apply le_sub_iff_add_le.mpr
    have hsplit : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) := by
      have : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) * 2 := by
        rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [this, mul_two]
    have hle : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1023)
    rw [hsplit]
    exact add_le_add (le_refl ((2 : ℝ) ^ (1023 : ℤ))) hle
  exact le_trans h1 h2

private lemma isFloat64_int {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) :
    IsFloat64 (n : ℝ) := by
  refine ⟨isFloat64Unbounded_int hn, ?_⟩
  have h1 : |(n : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
    have : (|n| : ℝ) ≤ ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (by omega : |n| ≤ (2 : ℤ) ^ 53)
    simpa [Int.cast_abs] using this
  exact le_trans h1 (pow_le_omegaMax (by norm_num))

private lemma isFloat64Unbounded_zpow {e : ℤ} (he : (-1074 : ℤ) ≤ e) :
    IsFloat64Unbounded ((2 : ℝ) ^ e) :=
  ⟨1, e, by norm_num, he, by simp⟩

private lemma isFloat64Unbounded_mul_zpow {x : ℝ} {e : ℤ}
    (hx : IsFloat64Unbounded x) (he : (-1074 : ℤ) ≤ e) (hint : ∃ n : ℤ, x = (n : ℝ)) :
    IsFloat64Unbounded (x * (2 : ℝ) ^ e) := by
  rcases hx with ⟨M, k, hM, _, hx_eq⟩
  rcases hint with ⟨n, hn⟩
  by_cases hM0 : M = 0
  · simp [hx_eq, hM0]; exact isFloat64Unbounded_zero
  · by_cases hk : 0 ≤ k
    · by_cases hsum : (-1074 : ℤ) ≤ k + e
      · refine ⟨M, k + e, hM, hsum, ?_⟩
        rw [hx_eq, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      · omega
    ·
      set m : ℕ := (-k).toNat
      have hk_eq : k = -(m : ℤ) := by omega
      have hdiv_real : (M : ℝ) = (n : ℝ) * (2 : ℝ) ^ m := by
        have h1 : (n : ℝ) = (M : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by rw [← hn, hx_eq, hk_eq]
        rw [zpow_neg, zpow_natCast] at h1
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos] at h1
        linarith
      have hM_eq : M = n * (2 : ℤ) ^ m := by exact_mod_cast hdiv_real
      have hn_le : |n| ≤ |M| := by
        rw [hM_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m)]
        have hge : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
        nlinarith [abs_nonneg n]
      refine ⟨n, e, le_trans hn_le hM, he, ?_⟩
      rw [hn]

private lemma isFloat64Unbounded_int_of_ge_pow52 {x : ℝ}
    (hx : IsFloat64Unbounded x) (hge : (2 : ℝ) ^ (52 : ℤ) ≤ |x|) :
    ∃ n : ℤ, x = (n : ℝ) := by
  rcases hx with ⟨M, e, hM, _, rfl⟩
  by_cases he : 0 ≤ e
  · refine ⟨M * (2 : ℤ) ^ e.toNat, ?_⟩
    have : (2 : ℝ) ^ e = (2 : ℝ) ^ e.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg he]
    rw [this]; push_cast; rfl
  · exfalso
    have hM_lt : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : (|M| : ℝ) < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (by omega : |M| < (2 : ℤ) ^ 53)
      simpa [Int.cast_abs] using this
    have he_le : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : e ≤ -1)
    have hpos : 0 < (2 : ℝ) ^ e := by positivity
    have hmul : |(M : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (52 : ℤ) := by
      rw [abs_mul, abs_of_pos hpos]
      calc |(M : ℝ)| * (2 : ℝ) ^ e
          < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e := mul_lt_mul_of_pos_right hM_lt hpos
        _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) :=
            mul_le_mul_of_nonneg_left he_le (by positivity)
        _ = (2 : ℝ) ^ (52 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith

private lemma rn_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) :
    M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma rn_int_is_int (M : ArithModel) (N : ℤ) : ∃ n : ℤ, M.rn (N : ℝ) = (n : ℝ) := by
  by_cases h : |N| ≤ (2 : ℤ) ^ 52
  · refine ⟨N, rn_eq_self M (isFloat64Unbounded_int (by omega))⟩
  · have hge : (2 : ℝ) ^ (52 : ℤ) ≤ |M.rn (N : ℝ)| := by
      by_cases hpos : 0 ≤ N
      · have hf : IsFloat64Unbounded ((2 : ℝ) ^ (52 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
        have hnear := M.rn_nearest (N : ℝ) ((2 : ℝ) ^ (52 : ℤ)) hf
        have hN_gt : (2 : ℝ) ^ (52 : ℤ) < (N : ℝ) := by
          rw [abs_of_nonneg hpos] at h
          have : ((2 : ℤ) ^ 52 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ^ 52 < N)
          simpa using this
        have hrh : |(2 : ℝ) ^ (52 : ℤ) - (N : ℝ)| = (N : ℝ) - (2 : ℝ) ^ (52 : ℤ) := by
          rw [abs_of_neg (by linarith)]
          ring
        rw [hrh] at hnear
        have hlb : (2 : ℝ) ^ (52 : ℤ) ≤ M.rn (N : ℝ) := by linarith [(abs_le.mp hnear).1]
        rw [abs_of_nonneg (by linarith : 0 ≤ M.rn (N : ℝ))]
        exact hlb
      · have hf : IsFloat64Unbounded (-((2 : ℝ) ^ (52 : ℤ))) :=
          ⟨-1, 52, by norm_num, by norm_num, by norm_num⟩
        have hnear := M.rn_nearest (N : ℝ) (-((2 : ℝ) ^ (52 : ℤ))) hf
        have hN_lt : (N : ℝ) < -((2 : ℝ) ^ (52 : ℤ)) := by
          rw [abs_of_neg (lt_of_not_ge hpos)] at h
          have : (N : ℝ) < -((2 : ℤ) ^ 52 : ℝ) := by exact_mod_cast (by omega : N < -(2 : ℤ) ^ 52)
          simpa using this
        have hrh : |-((2 : ℝ) ^ (52 : ℤ)) - (N : ℝ)| = -((2 : ℝ) ^ (52 : ℤ)) - (N : ℝ) := by
          rw [abs_of_pos (by linarith)]
        rw [hrh] at hnear
        have hub : M.rn (N : ℝ) ≤ -((2 : ℝ) ^ (52 : ℤ)) := by linarith [(abs_le.mp hnear).2]
        rw [abs_of_neg (by linarith : M.rn (N : ℝ) < 0)]
        linarith
    exact isFloat64Unbounded_int_of_ge_pow52 (M.rn_mem (N : ℝ)) hge

private lemma mul_rn_finite_exact (M : ArithModel) {a : ℝ} (ha : IsFloat64 a)
    {e : ℤ} (he1 : (-1022 : ℤ) ≤ e) (he2 : e ≤ 1023)
    (hres : IsFloat64 (a * (2 : ℝ) ^ e)) :
    M.mul_rn (.finite a ha) (pow2i e) = .finite (a * (2 : ℝ) ^ e) hres := by
  rw [pow2i_eq e he1 he2, M.mul_rn_eq]
  simp only [ieeeMul, roundRNVal, rn_eq_self M hres.1, hres.2, ↓reduceDIte]

private lemma add_rn_finite_exact (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b)
    (hab : |M.rn (a + b)| ≤ omegaMax) :
    M.add_rn (.finite a ha) (.finite b hb) =
      .finite (M.rn (a + b)) ⟨M.rn_mem (a + b), hab⟩ := by
  rw [M.add_rn_eq]
  simp only [ieeeAdd, roundRNVal, hab, ↓reduceDIte]

private lemma xor_two_pow_add {k b : ℕ} (hb : b < 2 ^ k) : b ^^^ 2 ^ k = b + 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases lt_trichotomy i k with hi | rfl | hi
  · simp only [decide_eq_false (ne_of_gt hi), Bool.xor_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi)]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hi)
    have hdiv : (b + 2 ^ k) / 2 ^ i = b / 2 ^ i + 2 ^ (k - i) := by
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    rcases heven with ⟨c, hc⟩
    rw [hdiv, hc]
    simp [Nat.add_mul_mod_self_left]
  · have hb_k : b.testBit i = false := Nat.testBit_lt_two_pow hb
    have hsum_k : (b + 2 ^ i).testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      have hdiv : (b + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hb]
      rw [hdiv]
      simp
    simp only [hb_k, hsum_k]
    decide
  · simp only [decide_eq_false (ne_of_lt hi), Bool.xor_false]
    have hlt1 : b < 2 ^ i := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (le_of_lt hi))
    have hlt2 : b + 2 ^ k < 2 ^ i := by
      have hk1 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hle : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      omega
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private lemma xor_two_pow_31 (a : ℕ) (ha : a < 2 ^ 32) :
    a ^^^ 2 ^ 31 = if a < 2 ^ 31 then a + 2 ^ 31 else a - 2 ^ 31 := by
  by_cases hlt : a < 2 ^ 31
  · rw [if_pos hlt]
    exact xor_two_pow_add hlt
  · rw [if_neg hlt]
    have hge : 2 ^ 31 ≤ a := Nat.le_of_not_lt hlt
    have hb : a - 2 ^ 31 < 2 ^ 31 := by omega
    have ha_eq : a = (a - 2 ^ 31) + 2 ^ 31 := (Nat.sub_add_cancel hge).symm
    conv_lhs => rw [ha_eq]
    rw [← xor_two_pow_add hb, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma words_decomp (w : Word3) :
    let a0 : ℕ := w.u0 % 2 ^ 32
    let a1 : ℕ := w.u1 % 2 ^ 32
    let a2 : ℕ := w.u2 % 2 ^ 32
    let qU : ℕ := (a2 ^^^ 2 ^ 31) * 2 ^ 32 + a1
    let q : ℤ := i64OfU64 qU
    let H : ℤ := q / (2 : ℤ) ^ 11
    let R : ℤ := (((q % (2 : ℤ) ^ 11).toNat * 2 ^ 32 + a0 : ℕ) : ℤ)
    H * (2 : ℤ) ^ 43 + R = wordsToInt w ∧
      |H| ≤ (2 : ℤ) ^ 52 ∧
      0 ≤ R ∧ R < (2 : ℤ) ^ 43 := by
  dsimp only
  set a0 : ℕ := w.u0 % 2 ^ 32
  set a1 : ℕ := w.u1 % 2 ^ 32
  set a2 : ℕ := w.u2 % 2 ^ 32
  have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have ha1 : a1 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have ha2 : a2 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hxor := xor_two_pow_31 a2 ha2
  set qU : ℕ := (a2 ^^^ 2 ^ 31) * 2 ^ 32 + a1
  have hq : i64OfU64 qU = ((a2 : ℤ) - (2 : ℤ) ^ 31) * (2 : ℤ) ^ 32 + (a1 : ℤ) := by
    unfold i64OfU64
    by_cases hlt : a2 < 2 ^ 31
    · have hqU : qU = (a2 + 2 ^ 31) * 2 ^ 32 + a1 := by
        show (a2 ^^^ 2 ^ 31) * 2 ^ 32 + a1 = _
        rw [hxor, if_pos hlt]
      have hlt64 : qU < 2 ^ 64 := by omega
      have hge63 : ¬ (qU < 2 ^ 63) := by omega
      rw [Nat.mod_eq_of_lt hlt64, if_neg hge63, hqU]
      push_cast
      omega
    · have hge : 2 ^ 31 ≤ a2 := Nat.le_of_not_lt hlt
      have hqU : qU = (a2 - 2 ^ 31) * 2 ^ 32 + a1 := by
        show (a2 ^^^ 2 ^ 31) * 2 ^ 32 + a1 = _
        rw [hxor, if_neg hlt]
      have hlt63 : qU < 2 ^ 63 := by omega
      have hlt64 : qU < 2 ^ 64 := lt_trans hlt63 (by norm_num)
      rw [Nat.mod_eq_of_lt hlt64, if_pos hlt63, hqU]
      push_cast [Nat.cast_sub hge]
      omega
  set q : ℤ := i64OfU64 qU
  have hq_lo : -(2 : ℤ) ^ 63 ≤ q := by
    rw [hq]
    have ha1_nn : (0 : ℤ) ≤ (a1 : ℤ) := Int.natCast_nonneg _
    have ha2_nn : (0 : ℤ) ≤ (a2 : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hq_hi : q < (2 : ℤ) ^ 63 := by
    rw [hq]
    have ha1_lt : (a1 : ℤ) < (2 : ℤ) ^ 32 := by exact_mod_cast ha1
    have ha2_lt : (a2 : ℤ) < (2 : ℤ) ^ 32 := by exact_mod_cast ha2
    nlinarith
  have hrem_nn : 0 ≤ q % (2 : ℤ) ^ 11 := Int.emod_nonneg q (by norm_num)
  have hrem_lt : q % (2 : ℤ) ^ 11 < (2 : ℤ) ^ 11 := Int.emod_lt_of_pos q (by norm_num)
  have hq_div : q = (q / (2 : ℤ) ^ 11) * (2 : ℤ) ^ 11 + q % (2 : ℤ) ^ 11 := by
    have := Int.emod_add_mul_ediv q ((2 : ℤ) ^ 11); linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hwords : wordsToInt w =
        (a0 : ℤ) + (a1 : ℤ) * (2 : ℤ) ^ 32 + (a2 : ℤ) * (2 : ℤ) ^ 64 - (2 : ℤ) ^ 95 := rfl
    have htoNat : ((q % (2 : ℤ) ^ 11).toNat : ℤ) = q % (2 : ℤ) ^ 11 := Int.toNat_of_nonneg hrem_nn
    rw [hwords, Int.natCast_add, Int.natCast_mul, htoNat, Int.natCast_pow]
    change (q / (2 : ℤ) ^ 11) * (2 : ℤ) ^ 43 + (q % (2 : ℤ) ^ 11 * (2 : ℤ) ^ 32 + (a0 : ℤ)) = _
    have hlin : (q / (2 : ℤ) ^ 11) * (2 : ℤ) ^ 43 + q % (2 : ℤ) ^ 11 * (2 : ℤ) ^ 32 = q * (2 : ℤ) ^ 32 := by
      calc (q / (2 : ℤ) ^ 11) * (2 : ℤ) ^ 43 + q % (2 : ℤ) ^ 11 * (2 : ℤ) ^ 32
          = ((q / (2 : ℤ) ^ 11) * (2 : ℤ) ^ 11 + q % (2 : ℤ) ^ 11) * (2 : ℤ) ^ 32 := by ring
        _ = q * (2 : ℤ) ^ 32 := by rw [← hq_div]
    rw [← add_assoc, hlin, hq]
    ring
  · rw [abs_le]
    constructor
    · exact Int.le_ediv_of_mul_le (by norm_num) (by linarith)
    · have : q / (2 : ℤ) ^ 11 < (2 : ℤ) ^ 52 := Int.ediv_lt_of_lt_mul (by norm_num) (by linarith)
      linarith
  · exact Int.natCast_nonneg _
  · have htoNat_lt : (q % (2 : ℤ) ^ 11).toNat < 2 ^ 11 := by
      have : ((q % (2 : ℤ) ^ 11).toNat : ℤ) < (2 ^ 11 : ℕ) := by
        rw [Int.toNat_of_nonneg hrem_nn]; exact hrem_lt
      exact_mod_cast this
    have hlt_nat : (q % (2 : ℤ) ^ 11).toNat * 2 ^ 32 + a0 < 2 ^ 43 := by
      calc (q % (2 : ℤ) ^ 11).toNat * 2 ^ 32 + a0
          ≤ (2 ^ 11 - 1) * 2 ^ 32 + (2 ^ 32 - 1) := by
            have h1 : (q % (2 : ℤ) ^ 11).toNat ≤ 2 ^ 11 - 1 := Nat.le_pred_of_lt htoNat_lt
            have h2 : a0 ≤ 2 ^ 32 - 1 := Nat.le_pred_of_lt ha0
            exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
        _ < 2 ^ 43 := by norm_num
    exact_mod_cast hlt_nat

end Rnd132Main

theorem rnd_132 : RND_132 := by
  intro M w e he1 he2
  dsimp only
  set N := wordsToInt w
  set a0 : ℕ := w.u0 % 2 ^ 32
  set a1 : ℕ := w.u1 % 2 ^ 32
  set a2 : ℕ := w.u2 % 2 ^ 32
  set qU : ℕ := (a2 ^^^ 2 ^ 31) * 2 ^ 32 + a1
  set q : ℤ := i64OfU64 qU
  set H : ℤ := q / (2 : ℤ) ^ 11
  set R : ℤ := (((q % (2 : ℤ) ^ 11).toNat * 2 ^ 32 + a0 : ℕ) : ℤ)
  obtain ⟨hHR, hH_abs, hR_nn, hR_lt⟩ := Rnd132Main.words_decomp w
  have hH_is : IsFloat64 (H : ℝ) :=
    Rnd132Main.isFloat64_int (le_trans (show |H| ≤ (2 : ℤ) ^ 52 from hH_abs) (by norm_num))
  have hR_is : IsFloat64 (R : ℝ) :=
    Rnd132Main.isFloat64_int (by
      have h1 : |R| = R := abs_of_nonneg hR_nn
      rw [h1]
      exact le_trans (le_of_lt (show R < (2 : ℤ) ^ 43 from hR_lt)) (by norm_num))
  have hH43_abs : |(H : ℝ) * (2 : ℝ) ^ (43 : ℤ)| ≤ (2 : ℝ) ^ (95 : ℤ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (43 : ℤ))]
    have h1 : |(H : ℝ)| ≤ (2 : ℝ) ^ (52 : ℤ) := by
      have : (|H| : ℝ) ≤ ((2 : ℤ) ^ 52 : ℝ) := by exact_mod_cast hH_abs
      simpa [Int.cast_abs] using this
    calc |(H : ℝ)| * (2 : ℝ) ^ (43 : ℤ)
        ≤ (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (43 : ℤ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (95 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hH43_is : IsFloat64 ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) :=
    ⟨Rnd132Main.isFloat64Unbounded_mul_zpow hH_is.1 (by norm_num) ⟨H, rfl⟩,
     le_trans hH43_abs (Rnd132Main.pow_le_omegaMax (by norm_num))⟩
  have hf64H : f64 (H : ℝ) = .finite (H : ℝ) hH_is := dif_pos hH_is
  have hf64R : f64 (R : ℝ) = .finite (R : ℝ) hR_is := dif_pos hR_is
  have hmulH : M.mul_rn (f64 (H : ℝ)) (pow2i 43) =
      .finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43_is := by
    rw [hf64H]
    exact Rnd132Main.mul_rn_finite_exact M hH_is (by norm_num) (by norm_num) hH43_is
  have hsum_eq : (H : ℝ) * (2 : ℝ) ^ (43 : ℤ) + (R : ℝ) = (N : ℝ) := by
    exact_mod_cast hHR
  have hN_abs : |N| ≤ (2 : ℤ) ^ 95 := by
    have ha0 : a0 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    have ha1 : a1 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    have ha2 : a2 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    change |wordsToInt w| ≤ (2 : ℤ) ^ 95
    unfold wordsToInt
    rw [abs_le]
    constructor <;> omega
  have hN_real_abs : |(N : ℝ)| ≤ (2 : ℝ) ^ (95 : ℤ) := by
    have : (|N| : ℝ) ≤ ((2 : ℤ) ^ 95 : ℝ) := by exact_mod_cast hN_abs
    simpa [Int.cast_abs] using this
  have hRN_abs : |M.rn (N : ℝ)| ≤ (2 : ℝ) ^ (96 : ℤ) := by
    have hnear := M.rn_nearest (N : ℝ) 0 Rnd132Main.isFloat64Unbounded_zero
    simp only [zero_sub, abs_neg] at hnear
    have htri : |M.rn (N : ℝ)| ≤ |M.rn (N : ℝ) - (N : ℝ)| + |(N : ℝ)| := by
      have := abs_add_le (M.rn (N : ℝ) - (N : ℝ)) (N : ℝ)
      simpa using this
    have h2 : (2 : ℝ) ^ (95 : ℤ) + (2 : ℝ) ^ (95 : ℤ) = (2 : ℝ) ^ (96 : ℤ) := by
      have : (2 : ℝ) ^ (96 : ℤ) = (2 : ℝ) ^ (95 : ℤ) * 2 := by
        rw [show (96 : ℤ) = 95 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      rw [this, mul_two]
    linarith
  have hRN_le_omega : |M.rn (N : ℝ)| ≤ omegaMax :=
    le_trans hRN_abs (Rnd132Main.pow_le_omegaMax (by norm_num))
  have hpair_eq : wordsToPair M w =
      sumExact M (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43_is) (.finite (R : ℝ) hR_is) := by
    unfold wordsToPair
    change sumExact M (M.mul_rn (f64 (H : ℝ)) (pow2i 43)) (f64 (R : ℝ)) = _
    rw [hmulH, hf64R]
  have hs_eq : (wordsToPair M w).1 =
      .finite (M.rn (N : ℝ)) ⟨M.rn_mem (N : ℝ), hRN_le_omega⟩ := by
    rw [hpair_eq]
    change M.add_rn (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43_is) (.finite (R : ℝ) hR_is) = _
    rw [Rnd132Main.add_rn_finite_exact M hH43_is hR_is (by rw [hsum_eq]; exact hRN_le_omega)]
    congr 1; rw [hsum_eq]
  have hR_lt_omega : |(R : ℝ)| < omegaMax := by
    have h1 : |(R : ℝ)| < (2 : ℝ) ^ (43 : ℤ) := by
      have hnn : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ R from hR_nn)
      rw [abs_of_nonneg hnn]
      have : (R : ℝ) < ((2 : ℤ) ^ 43 : ℝ) := by exact_mod_cast (show R < (2 : ℤ) ^ 43 from hR_lt)
      simpa using this
    exact lt_of_lt_of_le h1 (Rnd132Main.pow_le_omegaMax (by norm_num))
  have h04 := (rnd_04 M (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43_is) (.finite (R : ℝ) hR_is)).1
  have he_fin : (wordsToPair M w).2.IsFin := by
    rw [hpair_eq]
    exact h04.2.2 _ hH43_is _ hR_is _ ⟨M.rn_mem (N : ℝ), hRN_le_omega⟩ rfl rfl
      (by rw [← hpair_eq]; exact hs_eq) hR_lt_omega
  obtain ⟨e₀, he₀_is, he₀_eq⟩ : ∃ e₀ he₀_is, (wordsToPair M w).2 = .finite e₀ he₀_is := by
    cases h : (wordsToPair M w).2 with
    | finite x hx => exact ⟨x, hx, rfl⟩
    | posInf => simp [h, Float64Val.IsFin] at he_fin
    | negInf => simp [h, Float64Val.IsFin] at he_fin
    | nan => simp [h, Float64Val.IsFin] at he_fin
  have h04_b := h04.2.1 (M.rn (N : ℝ)) ⟨M.rn_mem (N : ℝ), hRN_le_omega⟩ e₀ he₀_is
    (by rw [← hpair_eq]; exact Prod.ext hs_eq he₀_eq)
  obtain ⟨av, ha, bv, hb, hav_eq, hbv_eq, _, hadd_eq, he₀_bd⟩ := h04_b
  cases hav_eq; cases hbv_eq
  rw [hsum_eq] at hadd_eq

  obtain ⟨n₁, hn₁⟩ := Rnd132Main.rn_int_is_int M N
  have hn₂ : ∃ n₂ : ℤ, e₀ = (n₂ : ℝ) := ⟨N - n₁, by push_cast; linarith⟩
  have h2e_pos : 0 < (2 : ℝ) ^ e := by positivity
  have h1_scaled_abs : |M.rn (N : ℝ) * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (696 : ℤ) := by
    rw [abs_mul, abs_of_pos h2e_pos]
    calc |M.rn (N : ℝ)| * (2 : ℝ) ^ e
        ≤ (2 : ℝ) ^ (96 : ℤ) * (2 : ℝ) ^ (600 : ℤ) :=
          mul_le_mul hRN_abs (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he2)
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (696 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h2_scaled_abs : |e₀ * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (643 : ℤ) := by
    rw [abs_mul, abs_of_pos h2e_pos]
    have he₀_abs : |e₀| ≤ (2 : ℝ) ^ (43 : ℤ) := by
      calc |e₀| ≤ u * |M.rn (N : ℝ)| := he₀_bd
        _ ≤ (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (96 : ℤ) :=
            mul_le_mul_of_nonneg_left hRN_abs (by unfold u; positivity)
        _ = (2 : ℝ) ^ (43 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    calc |e₀| * (2 : ℝ) ^ e
        ≤ (2 : ℝ) ^ (43 : ℤ) * (2 : ℝ) ^ (600 : ℤ) :=
          mul_le_mul he₀_abs (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he2)
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (643 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h1_scaled_is : IsFloat64 (M.rn (N : ℝ) * (2 : ℝ) ^ e) :=
    ⟨Rnd132Main.isFloat64Unbounded_mul_zpow (M.rn_mem (N : ℝ)) (by omega) ⟨n₁, hn₁⟩,
     le_trans h1_scaled_abs (Rnd132Main.pow_le_omegaMax (by norm_num))⟩
  have h2_scaled_is : IsFloat64 (e₀ * (2 : ℝ) ^ e) :=
    ⟨Rnd132Main.isFloat64Unbounded_mul_zpow he₀_is.1 (by omega) hn₂,
     le_trans h2_scaled_abs (Rnd132Main.pow_le_omegaMax (by norm_num))⟩
  have hunpack : unpackReadPair M e w =
      (.finite (M.rn (N : ℝ) * (2 : ℝ) ^ e) h1_scaled_is,
       .finite (e₀ * (2 : ℝ) ^ e) h2_scaled_is) := by
    unfold unpackReadPair
    simp only [he1, he2, and_self, ↓reduceIte]
    ext1
    · rw [hs_eq]; exact Rnd132Main.mul_rn_finite_exact M ⟨M.rn_mem (N : ℝ), hRN_le_omega⟩
        (by omega) (by omega) h1_scaled_is
    · rw [he₀_eq]; exact Rnd132Main.mul_rn_finite_exact M he₀_is
        (by omega) (by omega) h2_scaled_is
  rw [hunpack]
  refine ⟨trivial, trivial, ?_, ?_⟩
  · change M.rn (N : ℝ) * (2 : ℝ) ^ e + e₀ * (2 : ℝ) ^ e = (N : ℝ) * (2 : ℝ) ^ e
    rw [← add_mul, hadd_eq]
  · change |e₀ * (2 : ℝ) ^ e| ≤ u * |M.rn (N : ℝ) * (2 : ℝ) ^ e|
    rw [abs_mul, abs_mul, abs_of_pos h2e_pos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he₀_bd h2e_pos.le

end NSOrbit
