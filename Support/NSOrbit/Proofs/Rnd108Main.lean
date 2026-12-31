import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit.Rnd108Main

private lemma isFloat64_int {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) : IsFloat64 (n : ℝ) := by
  simpa using isFloat64_dyadic n 0 hn (by norm_num) (by norm_num)

private lemma isFloat64_zpow_nat (n : ℕ) (hn : n ≤ 1023) : IsFloat64 ((2 : ℝ) ^ n) := by
  have := RoundingBallsAux.isFloat64_zpow (n : ℤ) (by omega) (by omega)
  simpa using this

private lemma exists_finite_of_isFin {x : Float64Val} (hx : x.IsFin) :
    ∃ v hv, x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact False.elim hx
  | negInf => exact False.elim hx
  | nan => exact False.elim hx

private lemma le_omegaMax_of_le_pow {x : ℝ} (hx : |x| ≤ (2 : ℝ) ^ (1000 : ℕ)) : |x| ≤ omegaMax := by
  unfold omegaMax
  have h1 : |x| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have heq : (2 : ℝ) ^ (1000 : ℤ) = (2 : ℝ) ^ (1000 : ℕ) := by
      exact zpow_natCast (2 : ℝ) 1000
    rwa [heq]
  have h2 : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1000 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) = (2 : ℝ) ^ (1001 : ℤ) := by
      rw [← two_mul, show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [this]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h4 : (2 : ℝ) ^ (1000 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) :=
    le_sub_iff_add_le.mpr ((add_le_add_right h2 _).trans h3)
  exact h1.trans h4

private lemma f64_val_of_isFloat64 {x : ℝ} (hx : IsFloat64 x) :
    (f64 x).IsFin ∧ (f64 x).val = x := by
  simp [f64, hx, Float64Val.IsFin, Float64Val.val]

private lemma roundRNVal_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have hrn : M.rn x = x := (rnd_01 M).1.2.2.1 x hx.1
  simp only [roundRNVal, hrn, dif_pos hx.2]

private lemma roundRNVal_isFin_of_bound (M : ArithModel) {x b : ℝ}
    (hb : IsFloat64 b) (hx : |x| ≤ b) :
    ∃ y hy, roundRNVal M.rn M.rn_mem x = .finite y hy ∧ y = M.rn x ∧ |y| ≤ b := by
  have hmono := (rnd_01 M).1.1
  have hrn_neg := (rnd_01 M).1.2.1
  have hrn_id := (rnd_01 M).1.2.2.1
  have hb_hi : M.rn x ≤ b := by
    calc M.rn x ≤ M.rn b := hmono (le_of_abs_le hx)
      _ = b := hrn_id b hb.1
  have hb_lo : -b ≤ M.rn x := by
    have hnb : IsFloat64Unbounded (-b) := by
      obtain ⟨m, e, hm, he, hval⟩ := hb.1
      refine ⟨-m, e, ?_, he, by rw [hval]; push_cast; ring⟩
      simpa using hm
    calc -b = M.rn (-b) := (hrn_id (-b) hnb).symm
      _ ≤ M.rn x := hmono (neg_le_of_abs_le hx)
  have habs : |M.rn x| ≤ b := abs_le.mpr ⟨hb_lo, hb_hi⟩
  have hfin : |M.rn x| ≤ omegaMax := habs.trans (le_trans (le_abs_self b) hb.2)
  exact ⟨M.rn x, ⟨M.rn_mem x, hfin⟩, by simp [roundRNVal, hfin], rfl, habs⟩

private lemma rintZ_sub_abs_le_half (x : ℝ) : |(rintZ x : ℝ) - x| ≤ 1 / 2 := by
  unfold rintZ
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hf : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
  split_ifs with hlt hgt heven
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · push_cast; rw [abs_le]; constructor <;> linarith

private lemma rintZ_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rintZ x := by
  have hfl : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  unfold rintZ
  split_ifs <;> omega

private lemma rintZ_abs_le_of_abs_lt {x : ℝ} {M : ℤ} (h : |x| < (M : ℝ) + 1 / 2) :
    |rintZ x| ≤ M := by
  have hr := rintZ_sub_abs_le_half x
  have hlt : |(rintZ x : ℝ)| < (M : ℝ) + 1 := by
    calc |(rintZ x : ℝ)| = |((rintZ x : ℝ) - x) + x| := by ring_nf
      _ ≤ |(rintZ x : ℝ) - x| + |x| := abs_add_le _ _
      _ < 1 / 2 + ((M : ℝ) + 1 / 2) := by linarith
      _ = (M : ℝ) + 1 := by ring
  have hcast : ((|rintZ x| : ℤ) : ℝ) < ((M + 1 : ℤ) : ℝ) := by
    rw [Int.cast_abs]; push_cast; exact hlt
  have hint : |rintZ x| < M + 1 := by exact_mod_cast hcast
  omega

private lemma digit38_sum_eq (w L : ℕ) (hw : w < 2 ^ (38 * L)) :
    ∑ l ∈ Finset.range L, (digit38 w l : ℤ) * (2 : ℤ) ^ (38 * l) = (w : ℤ) := by
  have hnat : ∑ l ∈ Finset.range L, digit38 w l * 2 ^ (38 * l) = w := by
    induction L generalizing w with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero, Nat.pow_zero] at hw ⊢
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [digit38, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]
      have hdiv : w / 2 ^ 38 < 2 ^ (38 * k) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc w < 2 ^ (38 * (k + 1)) := hw
          _ = 2 ^ (38 * k) * 2 ^ 38 := by rw [Nat.mul_succ, pow_add]
      have hstep : ∑ l ∈ Finset.range k,
            w / 2 ^ (38 * (l + 1)) % 2 ^ 38 * 2 ^ (38 * (l + 1)) =
          (∑ l ∈ Finset.range k, digit38 (w / 2 ^ 38) l * 2 ^ (38 * l)) * 2 ^ 38 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        have hpow : 2 ^ (38 * (l + 1)) = 2 ^ 38 * 2 ^ (38 * l) := by
          rw [Nat.mul_succ, pow_add, mul_comm]
        simp only [digit38]
        rw [hpow, Nat.div_div_eq_div_mul]
        ring
      rw [hstep, ih (w / 2 ^ 38) hdiv]
      have := Nat.div_add_mod w (2 ^ 38)
      omega
  exact_mod_cast hnat

private lemma nDigits_bounds (P : ModuliPlan) (hT : P.Tests) (hbits : 48 ≤ P.bits) :
    2 ≤ P.nDigits ∧ P.nDigits ≤ 7 ∧
    2 ^ (P.bits + 9) ≤ P.product ∧
    2 ^ (38 * (P.nDigits - 1)) ≤ P.product ∧
    P.product < 2 ^ (38 * P.nDigits) := by
  have hLlo : 2 ≤ P.nDigits := le_max_left 2 _
  have hLhi : P.nDigits ≤ 7 := hT.2.2.2.2.2
  have hPge : 2 ^ (P.bits + 9) ≤ P.product := (Nat.le_add_right _ _).trans hT.2.2.2.1
  have hPpos : 0 < P.product := lt_of_lt_of_le (by positivity) hPge
  have hlow : 2 ^ (38 * (P.nDigits - 1)) ≤ P.product := by
    by_cases h2 : P.nDigits = 2
    · rw [h2]
      calc 2 ^ (38 * (2 - 1)) = 2 ^ 38 := by norm_num
        _ ≤ 2 ^ (P.bits + 9) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ P.product := hPge
    · have hceil : ceilDiv (Nat.size P.product) 38 = P.nDigits := by
        unfold ModuliPlan.nDigits at h2 ⊢
        omega
      have hsz : 38 * (P.nDigits - 1) < Nat.size P.product := by
        unfold ceilDiv at hceil
        omega
      have hlt_sz : 2 ^ (Nat.size P.product - 1) ≤ P.product := by
        have hne : P.product ≠ 0 := Nat.ne_of_gt hPpos
        have := Nat.lt_size.mp (show Nat.size P.product - 1 < Nat.size P.product by omega)
        exact this
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hlt_sz
  have hhi : P.product < 2 ^ (38 * P.nDigits) := by
    have hceil_le : ceilDiv (Nat.size P.product) 38 ≤ P.nDigits := le_max_right 2 _
    have hsz_le : Nat.size P.product ≤ 38 * P.nDigits := by
      unfold ceilDiv at hceil_le
      omega
    exact Nat.size_le.mp hsz_le
  exact ⟨hLlo, hLhi, hPge, hlow, hhi⟩

private lemma foldl_carry_inv (M : ArithModel) (L : ℕ) (a0 : ℕ → Float64Val) (a0z : ℕ → ℤ)
    (hL : 2 ≤ L)
    (hfin0 : ∀ l < L, (a0 l).IsFin ∧ (a0 l).val = (a0z l : ℝ))
    (hb0 : ∀ l < L, |a0z l| ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) :
    ∀ k ≤ L - 1,
      let ak := (List.range k).foldl (fun (a : ℕ → Float64Val) l =>
        let carry := rintF (M.mul_rn (a l) (f64 ((2 : ℝ) ^ (-38 : ℤ))))
        let a' := Function.update a l (M.fma_rn carry.neg (f64 ((2 : ℝ) ^ (38 : ℤ))) (a l))
        Function.update a' (l + 1) (M.add_rn (a' (l + 1)) carry)) a0
      ∃ az : ℕ → ℤ,
        (∀ l < L, (ak l).IsFin ∧ (ak l).val = (az l : ℝ)) ∧
        (∀ l < k, |az l| ≤ (2 : ℤ) ^ 37) ∧
        (k < L → |az k| ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1) + (2 : ℤ) ^ 15) ∧
        (∀ l, k < l → l < L → |az l| ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) ∧
        (∑ l ∈ Finset.range L, az l * (2 : ℤ) ^ (38 * l) =
          ∑ l ∈ Finset.range L, a0z l * (2 : ℤ) ^ (38 * l)) := by
  set A : ℤ := ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)
  have hA_plus : A + (2 : ℤ) ^ 15 ≤ (2 : ℤ) ^ 53 - 1 := by
    change ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1) + (2 : ℤ) ^ 15 ≤ (2 : ℤ) ^ 53 - 1
    norm_num
  have h2_neg38 : IsFloat64 ((2 : ℝ) ^ (-38 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow (-38) (by norm_num) (by norm_num)
  have h2_pos38 : IsFloat64 ((2 : ℝ) ^ (38 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow 38 (by norm_num) (by norm_num)
  intro k hk
  induction k with
  | zero =>
    refine ⟨a0z, hfin0, ?_, ?_, ?_, rfl⟩
    · intro l hl; omega
    · intro h0; have := hb0 0 h0; omega
    · intro l _ hl; exact hb0 l hl
  | succ k ih =>
    obtain ⟨az, hfin, hlt, hcur, hgt, hsum⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set ak := (List.range k).foldl (fun (a : ℕ → Float64Val) l =>
      let carry := rintF (M.mul_rn (a l) (f64 ((2 : ℝ) ^ (-38 : ℤ))))
      let a' := Function.update a l (M.fma_rn carry.neg (f64 ((2 : ℝ) ^ (38 : ℤ))) (a l))
      Function.update a' (l + 1) (M.add_rn (a' (l + 1)) carry)) a0
    have hk_lt : k < L := by omega
    have hk1_lt : k + 1 < L := by omega
    obtain ⟨hakk_fin, hakk_val⟩ := hfin k hk_lt
    obtain ⟨vk, hvk, hakk_eq⟩ := exists_finite_of_isFin hakk_fin
    have hvk_eq : vk = (az k : ℝ) := by rw [← hakk_val, hakk_eq]; rfl
    have hazk_le : |az k| ≤ A + (2 : ℤ) ^ 15 := hcur hk_lt
    have hazk_53 : |az k| ≤ (2 : ℤ) ^ 53 - 1 := hazk_le.trans hA_plus
    have hprod_f : IsFloat64 ((az k : ℝ) * (2 : ℝ) ^ (-38 : ℤ)) :=
      isFloat64_dyadic (az k) (-38) hazk_53 (by norm_num) (by norm_num)
    have hmul_eq : M.mul_rn (ak k) (f64 ((2 : ℝ) ^ (-38 : ℤ))) =
        .finite ((az k : ℝ) * (2 : ℝ) ^ (-38 : ℤ)) hprod_f := by
      rw [hakk_eq, show f64 ((2 : ℝ) ^ (-38 : ℤ)) = .finite _ h2_neg38 from dif_pos h2_neg38]
      simp only [M.mul_rn_eq, ieeeMul, hvk_eq]
      exact roundRNVal_eq_self M hprod_f
    set c : ℤ := rintZ ((az k : ℝ) * (2 : ℝ) ^ (-38 : ℤ))
    have hc_abs : |c| ≤ (2 : ℤ) ^ 15 := by
      apply rintZ_abs_le_of_abs_lt
      have habs : |(az k : ℝ)| ≤ (A + (2 : ℤ) ^ 15 : ℝ) := by
        exact_mod_cast hazk_le
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-38 : ℤ) := by positivity
      rw [abs_mul, abs_of_pos hpos]
      have hcalc : (A + (2 : ℤ) ^ 15 : ℝ) * (2 : ℝ) ^ (-38 : ℤ) < (((2 : ℤ) ^ 15 : ℤ) : ℝ) + 1 / 2 := by
        dsimp only [A]
        norm_num
      have hmul : |(az k : ℝ)| * (2 : ℝ) ^ (-38 : ℤ) ≤ (A + (2 : ℤ) ^ 15 : ℝ) * (2 : ℝ) ^ (-38 : ℤ) :=
        mul_le_mul_of_nonneg_right habs hpos.le
      exact hmul.trans_lt hcalc
    have hc_53 : |c| ≤ (2 : ℤ) ^ 53 - 1 := by omega
    have hcf : IsFloat64 (c : ℝ) := isFloat64_int hc_53
    have hcarry_eq : rintF (M.mul_rn (ak k) (f64 ((2 : ℝ) ^ (-38 : ℤ)))) = .finite (c : ℝ) hcf := by
      rw [hmul_eq]; simp only [rintF, f64]; exact dif_pos hcf
    set newk : ℤ := az k - c * (2 : ℤ) ^ 38
    have hnewk_abs : |newk| ≤ (2 : ℤ) ^ 37 := by
      have hr : |(c : ℝ) - (az k : ℝ) * (2 : ℝ) ^ (-38 : ℤ)| ≤ 1 / 2 :=
        rintZ_sub_abs_le_half ((az k : ℝ) * (2 : ℝ) ^ (-38 : ℤ))
      have hreal : |(newk : ℝ)| ≤ ((2 : ℤ) ^ 37 : ℝ) := by
        have hmul : (newk : ℝ) = -((c : ℝ) - (az k : ℝ) * (2 : ℝ) ^ (-38 : ℤ)) * (2 : ℝ) ^ (38 : ℤ) := by
          push_cast [newk]; ring_nf
        rw [hmul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (38 : ℤ))]
        have h38 : (2 : ℝ) ^ (38 : ℤ) = 2 * ((2 : ℤ) ^ 37 : ℝ) := by norm_num
        calc |(c : ℝ) - (az k : ℝ) * (2 : ℝ) ^ (-38 : ℤ)| * (2 : ℝ) ^ (38 : ℤ)
            ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (38 : ℤ) := mul_le_mul_of_nonneg_right hr (by positivity)
          _ = ((2 : ℤ) ^ 37 : ℝ) := by rw [h38]; ring
      exact_mod_cast hreal
    have hnewk_53 : |newk| ≤ (2 : ℤ) ^ 53 - 1 := by omega
    have hnewkf : IsFloat64 (newk : ℝ) := isFloat64_int hnewk_53
    have hfma_eq : M.fma_rn (Float64Val.finite (c : ℝ) hcf).neg (f64 ((2 : ℝ) ^ (38 : ℤ))) (ak k) =
        .finite (newk : ℝ) hnewkf := by
      rw [hakk_eq, show f64 ((2 : ℝ) ^ (38 : ℤ)) = .finite _ h2_pos38 from dif_pos h2_pos38]
      simp only [Float64Val.neg, M.fma_rn_eq, ieeeFma, hvk_eq]
      have harith : -(c : ℝ) * (2 : ℝ) ^ (38 : ℤ) + (az k : ℝ) = (newk : ℝ) := by
        push_cast [newk]; ring
      rw [harith]
      exact roundRNVal_eq_self M hnewkf
    obtain ⟨hakk1_fin, hakk1_val⟩ := hfin (k + 1) hk1_lt
    obtain ⟨vk1, hvk1, hakk1_eq⟩ := exists_finite_of_isFin hakk1_fin
    have hvk1_eq : vk1 = (az (k + 1) : ℝ) := by rw [← hakk1_val, hakk1_eq]; rfl
    have hazk1_le : |az (k + 1)| ≤ A := hgt (k + 1) (by omega) hk1_lt
    set newk1 : ℤ := az (k + 1) + c
    have hnewk1_le : |newk1| ≤ A + (2 : ℤ) ^ 15 := by
      calc |az (k + 1) + c| ≤ |az (k + 1)| + |c| := abs_add_le _ _
        _ ≤ A + (2 : ℤ) ^ 15 := by omega
    have hnewk1_53 : |newk1| ≤ (2 : ℤ) ^ 53 - 1 := hnewk1_le.trans hA_plus
    have hnewk1f : IsFloat64 (newk1 : ℝ) := isFloat64_int hnewk1_53
    have hadd_eq : M.add_rn (ak (k + 1)) (.finite (c : ℝ) hcf) = .finite (newk1 : ℝ) hnewk1f := by
      rw [hakk1_eq]
      simp only [M.add_rn_eq, ieeeAdd, hvk1_eq]
      have harith : (az (k + 1) : ℝ) + (c : ℝ) = (newk1 : ℝ) := by push_cast [newk1]; ring
      rw [harith]
      exact roundRNVal_eq_self M hnewk1f
    let az' : ℕ → ℤ := Function.update (Function.update az k newk) (k + 1) newk1
    refine ⟨az', ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      dsimp only [az']
      rw [hcarry_eq, hfma_eq, Function.update_of_ne (by omega : k + 1 ≠ k), hadd_eq]
      by_cases hlk1 : l = k + 1
      · subst hlk1; simp [Float64Val.IsFin, Float64Val.val]
      · by_cases hlk : l = k
        · subst hlk; simp [Float64Val.IsFin, Float64Val.val]
        · simp [Function.update_of_ne hlk1, Function.update_of_ne hlk, hfin l hl]
    · intro l hl
      dsimp only [az']
      rw [Function.update_of_ne (by omega : l ≠ k + 1)]
      by_cases hlk : l = k
      · subst hlk; simp only [Function.update_self]; exact hnewk_abs
      · rw [Function.update_of_ne hlk]; exact hlt l (by omega)
    · intro _
      dsimp only [az']
      simp only [Function.update_self]; exact hnewk1_le
    · intro l hlk1 hl
      dsimp only [az']
      rw [Function.update_of_ne (by omega : l ≠ k + 1), Function.update_of_ne (by omega : l ≠ k)]
      exact hgt l (by omega) hl
    · rw [← hsum]
      have hterm : ∀ l ∈ Finset.range L, l ≠ k → l ≠ k + 1 →
          az' l * (2 : ℤ) ^ (38 * l) = az l * (2 : ℤ) ^ (38 * l) := by
        intro l _ h1 h2
        dsimp only [az']
        rw [Function.update_of_ne h2, Function.update_of_ne h1]
      have hmemk : k ∈ Finset.range L := Finset.mem_range.mpr hk_lt
      have hmemk1 : k + 1 ∈ Finset.range L := Finset.mem_range.mpr hk1_lt
      have hpair : ∑ l ∈ Finset.range L, az' l * (2 : ℤ) ^ (38 * l) -
            ∑ l ∈ Finset.range L, az l * (2 : ℤ) ^ (38 * l) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hsub : ∑ l ∈ Finset.range L, (az' l * (2 : ℤ) ^ (38 * l) - az l * (2 : ℤ) ^ (38 * l)) =
            ∑ l ∈ ({k, k + 1} : Finset ℕ),
              (az' l * (2 : ℤ) ^ (38 * l) - az l * (2 : ℤ) ^ (38 * l)) := by
          symm
          apply Finset.sum_subset
          · intro l hl
            simp only [Finset.mem_insert, Finset.mem_singleton] at hl
            rcases hl with rfl | rfl <;> assumption
          · intro l hl hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hterm l hl hnot.1 hnot.2, sub_self]
        rw [hsub, Finset.sum_pair (by omega)]
        dsimp only [az']
        rw [Function.update_self, Function.update_of_ne (by omega : k ≠ k + 1), Function.update_self]
        have hpow : (2 : ℤ) ^ (38 * (k + 1)) = (2 : ℤ) ^ 38 * (2 : ℤ) ^ (38 * k) := by
          rw [← pow_add]; congr 1; ring
        dsimp only [newk, newk1]
        rw [hpow]; ring
      omega

private lemma pushTriple_fold_bound (M : ArithModel) (ls : List ℕ) (xs : ℕ → Float64Val)
    (init : Float64Val × Float64Val × Float64Val)
    (hinit : init.1.IsFin)
    (hxs : ∀ l ∈ ls, (xs l).IsFin)
    (hbd : |init.1.val| + 2 * (ls.map fun l => |(xs l).val|).sum ≤ (2 : ℝ) ^ (1000 : ℕ)) :
    let out := ls.foldl (fun (w : Float64Val × Float64Val × Float64Val) l =>
      JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2) init
    out.1.IsFin ∧
    |(init.1.val + (ls.map fun l => (xs l).val).sum) - out.1.val| ≤
      (ls.map fun l => |(xs l).val|).sum := by
  induction ls generalizing init with
  | nil =>
    simp [hinit]
  | cons l ls ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at hbd ⊢
    have hxl : (xs l).IsFin := hxs l (List.mem_cons_self ..)
    have hxs' : ∀ j ∈ ls, (xs j).IsFin := fun j hj => hxs j (List.mem_cons_of_mem _ hj)
    obtain ⟨hv, hhv, hinit_eq⟩ := exists_finite_of_isFin hinit
    obtain ⟨xv, hxv, hxl_eq⟩ := exists_finite_of_isFin hxl
    have hv_eq : hv = init.1.val := by rw [hinit_eq]; rfl
    have xv_eq : xv = (xs l).val := by rw [hxl_eq]; rfl
    have hsum_nn : 0 ≤ (ls.map fun l => |(xs l).val|).sum :=
      List.sum_nonneg (by intro y hy; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; exact abs_nonneg _)
    have hstep_abs : |hv + xv| ≤ (2 : ℝ) ^ (1000 : ℕ) := by
      calc |hv + xv| ≤ |hv| + |xv| := abs_add_le _ _
        _ = |init.1.val| + |(xs l).val| := by rw [hv_eq, xv_eq]
        _ ≤ (2 : ℝ) ^ (1000 : ℕ) := by linarith [abs_nonneg (xs l).val]
    have hstep_omega : |hv + xv| ≤ omegaMax := le_omegaMax_of_le_pow hstep_abs
    obtain ⟨h1v, h1hv, hadd_eq, h1_rn, _⟩ :=
      roundRNVal_isFin_of_bound M (show IsFloat64 omegaMax from RoundingBallsAux.isFloat64_omegaMax) hstep_omega
    have hpush_fst : (JoinSec5B.pushTriple M (xs l) init.1 init.2.1 init.2.2).1 = .finite h1v h1hv := by
      simp only [JoinSec5B.pushTriple, sumExact]
      rw [hinit_eq, hxl_eq, M.add_rn_eq, ieeeAdd, hadd_eq]
    have hnear : |h1v - (hv + xv)| ≤ |xv| := by
      rw [h1_rn]
      have := (rnd_01 M).1.2.2.2 (hv + xv) hv hhv.1
      simpa [sub_eq_add_neg] using this
    have hh1_le : |h1v| ≤ |hv| + 2 * |xv| := by
      calc |h1v| = |(h1v - (hv + xv)) + (hv + xv)| := by ring_nf
        _ ≤ |h1v - (hv + xv)| + |hv + xv| := abs_add_le _ _
        _ ≤ |xv| + (|hv| + |xv|) := add_le_add hnear (abs_add_le _ _)
        _ = |hv| + 2 * |xv| := by ring
    let init' := JoinSec5B.pushTriple M (xs l) init.1 init.2.1 init.2.2
    have hinit'_fin : init'.1.IsFin := by rw [hpush_fst]; trivial
    have hinit'_val : init'.1.val = h1v := by rw [hpush_fst]; rfl
    have hbd' : |init'.1.val| + 2 * (ls.map fun l => |(xs l).val|).sum ≤ (2 : ℝ) ^ (1000 : ℕ) := by
      rw [hinit'_val]; rw [hv_eq, xv_eq] at hh1_le; linarith
    obtain ⟨hout_fin, hout_err⟩ := ih init' hinit'_fin hxs' hbd'
    refine ⟨hout_fin, ?_⟩
    calc |(init.1.val + ((xs l).val + (ls.map fun l => (xs l).val).sum)) -
            (ls.foldl (fun w l => JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2) init').1.val|
        = |((hv + xv) - h1v) + ((init'.1.val + (ls.map fun l => (xs l).val).sum) -
            (ls.foldl (fun w l => JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2) init').1.val)| := by
              rw [hinit'_val, hv_eq, xv_eq]; ring_nf
      _ ≤ |(hv + xv) - h1v| + |(init'.1.val + (ls.map fun l => (xs l).val).sum) -
            (ls.foldl (fun w l => JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2) init').1.val| :=
              abs_add_le _ _
      _ ≤ |xv| + (ls.map fun l => |(xs l).val|).sum := by
              rw [abs_sub_comm (hv + xv) h1v]; exact add_le_add hnear hout_err
      _ = |(xs l).val| + (ls.map fun l => |(xs l).val|).sum := by rw [xv_eq]

end NSOrbit.Rnd108Main

namespace NSOrbit

open Rnd108Main

theorem rnd_108 : RND_108 := by
  intro M Lb P S Sz N bound sc1 sc2 cHi cLo hO hT hbits hN hS hcong hbound_fin hbound_le
  dsimp only
  intro hfail
  set L := P.nDigits
  obtain ⟨hLlo, hLhi, hPge, hPlow, hPhi⟩ := nDigits_bounds P hT hbits
  have hPpos_nat : 0 < P.product := lt_of_lt_of_le (by positivity) hPge
  have hPpos_int : (0 : ℤ) < (P.product : ℤ) := by exact_mod_cast hPpos_nat
  have hPpos_real : (0 : ℝ) < (P.product : ℝ) := by exact_mod_cast hPpos_nat
  have hfail_q : fLt (crtFinish M Lb P S bound sc1 sc2 cHi cLo).q.abs (f64 32768) := by
    by_contra h; exact hfail (Or.inl h)
  have hfail_h : fLe (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.abs bound := by
    by_contra h; exact hfail (Or.inr h)

  have hquot_bd : ∀ y ≤ 2, (P.quot Lb y).IsFin ∧ 0 ≤ (P.quot Lb y).val ∧ (P.quot Lb y).val ≤ 1 := by
    intro y hy
    unfold ModuliPlan.quot
    split_ifs with hyl
    · have hdiv := hO.out5_processor.2.1 ((2 : ℤ) ^ (38 * (L - 1 - y))) (P.product : ℤ) (ne_of_gt hPpos_int)
      rw [hdiv]
      have hnum_nn : (0 : ℝ) ≤ (((2 : ℤ) ^ (38 * (L - 1 - y)) : ℤ) : ℝ) / (P.product : ℝ) := by
        positivity
      have hnum_le : (((2 : ℤ) ^ (38 * (L - 1 - y)) : ℤ) : ℝ) / (P.product : ℝ) ≤ 1 := by
        rw [div_le_one hPpos_real]
        have hle_nat : 2 ^ (38 * (L - 1 - y)) ≤ P.product :=
          (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hPlow
        exact_mod_cast hle_nat
      have hmono := (rnd_01 M).1.1
      have hid := (rnd_01 M).1.2.2.1
      have hrn_nn : 0 ≤ M.rn ((((2 : ℤ) ^ (38 * (L - 1 - y)) : ℤ) : ℝ) / (P.product : ℝ)) := by
        calc (0 : ℝ) = M.rn 0 := (hid 0 (RoundingBallsAux.isFloat64_zero.1)).symm
          _ ≤ _ := hmono hnum_nn
      have hrn_le : M.rn ((((2 : ℤ) ^ (38 * (L - 1 - y)) : ℤ) : ℝ) / (P.product : ℝ)) ≤ 1 := by
        calc _ ≤ M.rn 1 := hmono hnum_le
          _ = 1 := hid 1 (RoundingBallsAux.isFloat64_one.1)
      have hf : IsFloat64 (M.rn ((((2 : ℤ) ^ (38 * (L - 1 - y)) : ℤ) : ℝ) / (P.product : ℝ))) :=
        ⟨M.rn_mem _, by rw [abs_of_nonneg hrn_nn]; exact hrn_le.trans (by
          have := RoundingBallsAux.isFloat64_one.2; simpa using this)⟩
      obtain ⟨hfin, hval⟩ := f64_val_of_isFloat64 hf
      exact ⟨hfin, hval.symm ▸ hrn_nn, hval.symm ▸ hrn_le⟩
    · refine ⟨trivial, le_rfl, zero_le_one⟩

  set A : ℤ := ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)
  have hS_le_253 : ∀ l < L, 0 ≤ (S l).val ∧ (S l).val ≤ (2 : ℝ) ^ (53 : ℕ) := by
    intro l hl
    obtain ⟨_, hval, h0, h1⟩ := hS l hl
    rw [hval]
    refine ⟨by exact_mod_cast h0, ?_⟩
    have hle : Sz l ≤ (2 : ℤ) ^ 53 := by
      have : A ≤ (2 : ℤ) ^ 53 := by change ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1) ≤ _; norm_num
      exact h1.trans this
    exact_mod_cast hle
  set below := if 2 < L then M.mul_rn (S (L - 3)) (P.quot Lb 2) else float64Zero
  have hbelow : below.IsFin ∧ 0 ≤ below.val ∧ below.val ≤ (2 : ℝ) ^ (53 : ℕ) := by
    dsimp only [below]
    split_ifs with h2L
    · obtain ⟨hsf, _, _, _⟩ := hS (L - 3) (by omega)
      obtain ⟨hs0, hs1⟩ := hS_le_253 (L - 3) (by omega)
      obtain ⟨hqf, hq0, hq1⟩ := hquot_bd 2 (by norm_num)
      obtain ⟨sv, hsv, hseq⟩ := exists_finite_of_isFin hsf
      obtain ⟨qv, hqv, hqeq⟩ := exists_finite_of_isFin hqf
      rw [hseq] at hs0 hs1; rw [hqeq] at hq0 hq1
      dsimp only [Float64Val.val] at hs0 hs1 hq0 hq1
      have hpr_nn : 0 ≤ sv * qv := mul_nonneg hs0 hq0
      have hpr_le : sv * qv ≤ (2 : ℝ) ^ (53 : ℕ) := by
        calc sv * qv ≤ (2 : ℝ) ^ (53 : ℕ) * 1 := mul_le_mul hs1 hq1 hq0 (by positivity)
          _ = (2 : ℝ) ^ (53 : ℕ) := mul_one _
      have h253 : IsFloat64 ((2 : ℝ) ^ (53 : ℕ)) := isFloat64_zpow_nat 53 (by norm_num)
      obtain ⟨yv, hyv, heq, hyrn, hyabs⟩ :=
        roundRNVal_isFin_of_bound M h253 (by rw [abs_of_nonneg hpr_nn]; exact hpr_le)
      have hynn : 0 ≤ yv := by
        rw [hyrn]; calc (0 : ℝ) = M.rn 0 := ((rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1).symm
          _ ≤ M.rn (sv * qv) := (rnd_01 M).1.1 hpr_nn
      rw [hseq, hqeq, M.mul_rn_eq, ieeeMul, heq]
      exact ⟨trivial, hynn, (le_abs_self yv).trans hyabs⟩
    · exact ⟨trivial, le_rfl, by positivity⟩
  set qMid := M.fma_rn (S (L - 2)) (P.quot Lb 1) below
  have hqMid : qMid.IsFin ∧ 0 ≤ qMid.val ∧ qMid.val ≤ (2 : ℝ) ^ (54 : ℕ) := by
    obtain ⟨hsf, _, _, _⟩ := hS (L - 2) (by omega)
    obtain ⟨hs0, hs1⟩ := hS_le_253 (L - 2) (by omega)
    obtain ⟨hqf, hq0, hq1⟩ := hquot_bd 1 (by norm_num)
    obtain ⟨hbf, hb0, hb1⟩ := hbelow
    obtain ⟨sv, hsv, hseq⟩ := exists_finite_of_isFin hsf
    obtain ⟨qv, hqv, hqeq⟩ := exists_finite_of_isFin hqf
    obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hbf
    rw [hseq] at hs0 hs1; rw [hqeq] at hq0 hq1; rw [hbeq] at hb0 hb1
    dsimp only [Float64Val.val] at hs0 hs1 hq0 hq1 hb0 hb1
    have hnn : 0 ≤ sv * qv + bv := add_nonneg (mul_nonneg hs0 hq0) hb0
    have hle : sv * qv + bv ≤ (2 : ℝ) ^ (54 : ℕ) := by
      have hmul : sv * qv ≤ (2 : ℝ) ^ (53 : ℕ) := by
        calc sv * qv ≤ (2 : ℝ) ^ (53 : ℕ) * 1 := mul_le_mul hs1 hq1 hq0 (by positivity)
          _ = (2 : ℝ) ^ (53 : ℕ) := mul_one _
      have : (2 : ℝ) ^ (54 : ℕ) = 2 * (2 : ℝ) ^ (53 : ℕ) := by rw [pow_succ]; ring
      linarith
    have h254 : IsFloat64 ((2 : ℝ) ^ (54 : ℕ)) := isFloat64_zpow_nat 54 (by norm_num)
    obtain ⟨yv, hyv, heq, hyrn, hyabs⟩ :=
      roundRNVal_isFin_of_bound M h254 (by rw [abs_of_nonneg hnn]; exact hle)
    have hynn : 0 ≤ yv := by
      rw [hyrn]; calc (0 : ℝ) = M.rn 0 := ((rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1).symm
        _ ≤ M.rn (sv * qv + bv) := (rnd_01 M).1.1 hnn
    dsimp only [qMid]
    rw [hseq, hqeq, hbeq, M.fma_rn_eq, ieeeFma, heq]
    exact ⟨trivial, hynn, (le_abs_self yv).trans hyabs⟩
  set qArg := M.fma_rn (S (L - 1)) (P.quot Lb 0) qMid
  have hqArg : qArg.IsFin ∧ 0 ≤ qArg.val := by
    obtain ⟨hsf, _, _, _⟩ := hS (L - 1) (by omega)
    obtain ⟨hs0, hs1⟩ := hS_le_253 (L - 1) (by omega)
    obtain ⟨hqf, hq0, hq1⟩ := hquot_bd 0 (by norm_num)
    obtain ⟨hmf, hm0, hm1⟩ := hqMid
    obtain ⟨sv, hsv, hseq⟩ := exists_finite_of_isFin hsf
    obtain ⟨qv, hqv, hqeq⟩ := exists_finite_of_isFin hqf
    obtain ⟨mv, hmv, hmeq⟩ := exists_finite_of_isFin hmf
    rw [hseq] at hs0 hs1; rw [hqeq] at hq0 hq1; rw [hmeq] at hm0 hm1
    dsimp only [Float64Val.val] at hs0 hs1 hq0 hq1 hm0 hm1
    have hnn : 0 ≤ sv * qv + mv := add_nonneg (mul_nonneg hs0 hq0) hm0
    have hle : sv * qv + mv ≤ (2 : ℝ) ^ (55 : ℕ) := by
      have hmul : sv * qv ≤ (2 : ℝ) ^ (53 : ℕ) := by
        calc sv * qv ≤ (2 : ℝ) ^ (53 : ℕ) * 1 := mul_le_mul hs1 hq1 hq0 (by positivity)
          _ = (2 : ℝ) ^ (53 : ℕ) := mul_one _
      have h54 : (2 : ℝ) ^ (54 : ℕ) = 2 * (2 : ℝ) ^ (53 : ℕ) := by rw [pow_succ]; ring
      have h55 : (2 : ℝ) ^ (55 : ℕ) = 4 * (2 : ℝ) ^ (53 : ℕ) := by rw [pow_succ, h54]; ring
      linarith
    have h255 : IsFloat64 ((2 : ℝ) ^ (55 : ℕ)) := isFloat64_zpow_nat 55 (by norm_num)
    obtain ⟨yv, hyv, heq, hyrn, _⟩ :=
      roundRNVal_isFin_of_bound M h255 (by rw [abs_of_nonneg hnn]; exact hle)
    have hynn : 0 ≤ yv := by
      rw [hyrn]; calc (0 : ℝ) = M.rn 0 := ((rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1).symm
        _ ≤ M.rn (sv * qv + mv) := (rnd_01 M).1.1 hnn
    dsimp only [qArg]
    rw [hseq, hqeq, hmeq, M.fma_rn_eq, ieeeFma, heq]
    exact ⟨trivial, hynn⟩
  obtain ⟨qav, hqav, hqArg_eq⟩ := exists_finite_of_isFin hqArg.1
  have hqav_nn : 0 ≤ qav := by rw [hqArg_eq] at hqArg; exact hqArg.2
  set qz : ℤ := rintZ qav
  have hqz_nn : 0 ≤ qz := rintZ_nonneg hqav_nn
  have hq_eq_f64 : (crtFinish M Lb P S bound sc1 sc2 cHi cLo).q = f64 (qz : ℝ) := by
    simp only [crtFinish, rintF]
    change rintF qArg = f64 (qz : ℝ)
    rw [hqArg_eq]; rfl
  have h32768 : IsFloat64 (32768 : ℝ) := by
    have := isFloat64_zpow_nat 15 (by norm_num)
    norm_num at this ⊢; exact this
  have hqz_lt : qz < 32768 := by
    rw [hq_eq_f64] at hfail_q
    rw [show f64 (32768 : ℝ) = .finite 32768 h32768 from dif_pos h32768] at hfail_q
    by_cases hqzf : IsFloat64 (qz : ℝ)
    · rw [show f64 (qz : ℝ) = .finite (qz : ℝ) hqzf from dif_pos hqzf] at hfail_q
      simp only [Float64Val.abs, fLt] at hfail_q
      have : (qz : ℝ) < 32768 := (le_abs_self _).trans_lt hfail_q
      exact_mod_cast this
    · simp only [f64, dif_neg hqzf, Float64Val.abs, fLt] at hfail_q
  have hqz_le : qz ≤ (2 : ℤ) ^ 15 - 1 := by omega
  have hqzf : IsFloat64 (qz : ℝ) := isFloat64_int (by
    rw [abs_of_nonneg hqz_nn]; exact hqz_le.trans (by norm_num))
  have hq_fin_eq : (crtFinish M Lb P S bound sc1 sc2 cHi cLo).q = .finite (qz : ℝ) hqzf := by
    rw [hq_eq_f64]; exact dif_pos hqzf

  let a0 : ℕ → Float64Val := fun l =>
    M.fma_rn (crtFinish M Lb P S bound sc1 sc2 cHi cLo).q.neg (P.prodDigit l) (S l)
  let a0z : ℕ → ℤ := fun l => Sz l - qz * (digit38 P.product l : ℤ)
  have ha0_bounds : ∀ l < L, |a0z l| ≤ A := by
    intro l hl
    obtain ⟨_, _, hsz0, hsz1⟩ := hS l hl
    have hd_lt : digit38 P.product l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
    have hd0 : (0 : ℤ) ≤ (digit38 P.product l : ℤ) := by omega
    have hd1 : (digit38 P.product l : ℤ) ≤ (2 : ℤ) ^ 38 - 1 := by omega
    have hqd0 : 0 ≤ qz * (digit38 P.product l : ℤ) := mul_nonneg hqz_nn hd0
    have hqd1 : qz * (digit38 P.product l : ℤ) ≤ A := mul_le_mul hqz_le hd1 hd0 (by omega)
    dsimp only [a0z]; rw [abs_le]; constructor <;> omega
  have ha0_fin : ∀ l < L, (a0 l).IsFin ∧ (a0 l).val = (a0z l : ℝ) := by
    intro l hl
    obtain ⟨hsf, hsval, _, _⟩ := hS l hl
    obtain ⟨sv, hsv, hseq⟩ := exists_finite_of_isFin hsf
    have hsv_eq : sv = (Sz l : ℝ) := by rw [← hsval, hseq]; rfl
    have hd_lt : digit38 P.product l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
    have hdf : IsFloat64 (digit38 P.product l : ℝ) := by
      have := isFloat64_int (n := (digit38 P.product l : ℤ)) (by
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        have hd_int : (digit38 P.product l : ℤ) < (2 : ℤ) ^ 38 := by exact_mod_cast hd_lt
        exact hd_int.le.trans (by norm_num))
      simpa using this
    have ha0_53 : |a0z l| ≤ (2 : ℤ) ^ 53 - 1 := by
      have := ha0_bounds l hl
      have : A ≤ (2 : ℤ) ^ 53 - 1 := by change ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1) ≤ _; norm_num
      omega
    have ha0f : IsFloat64 (a0z l : ℝ) := isFloat64_int ha0_53
    have ha0_eq : a0 l = .finite (a0z l : ℝ) ha0f := by
      dsimp only [a0]
      rw [hq_fin_eq, show P.prodDigit l = .finite _ hdf from dif_pos hdf, hseq]
      simp only [Float64Val.neg, M.fma_rn_eq, ieeeFma, hsv_eq]
      have harith : -(qz : ℝ) * (digit38 P.product l : ℝ) + (Sz l : ℝ) = (a0z l : ℝ) := by
        push_cast [a0z]; ring
      rw [harith]
      exact roundRNVal_eq_self M ha0f
    rw [ha0_eq]; exact ⟨trivial, rfl⟩
  have ha0_cong : (∑ l ∈ Finset.range L, a0z l * (2 : ℤ) ^ (38 * l)) ≡ N [ZMOD (P.product : ℤ)] := by
    have hsum_eq : ∑ l ∈ Finset.range L, a0z l * (2 : ℤ) ^ (38 * l) =
        (∑ l ∈ Finset.range L, Sz l * (2 : ℤ) ^ (38 * l)) - qz * (P.product : ℤ) := by
      calc ∑ l ∈ Finset.range L, a0z l * (2 : ℤ) ^ (38 * l)
          = ∑ l ∈ Finset.range L,
              (Sz l * (2 : ℤ) ^ (38 * l) - qz * ((digit38 P.product l : ℤ) * (2 : ℤ) ^ (38 * l))) := by
                apply Finset.sum_congr rfl; intro l _; dsimp only [a0z]; ring
        _ = (∑ l ∈ Finset.range L, Sz l * (2 : ℤ) ^ (38 * l)) -
              qz * ∑ l ∈ Finset.range L, (digit38 P.product l : ℤ) * (2 : ℤ) ^ (38 * l) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (∑ l ∈ Finset.range L, Sz l * (2 : ℤ) ^ (38 * l)) - qz * (P.product : ℤ) := by
                rw [digit38_sum_eq P.product L hPhi]
    rw [hsum_eq]
    have hmod : (∑ l ∈ Finset.range L, Sz l * (2 : ℤ) ^ (38 * l)) - qz * (P.product : ℤ) ≡
        ∑ l ∈ Finset.range L, Sz l * (2 : ℤ) ^ (38 * l) [ZMOD (P.product : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨qz, by ring⟩
    exact hmod.trans hcong

  obtain ⟨az, ha_fin, ha_small, ha_last, _, ha_sum⟩ :=
    foldl_carry_inv M L a0 a0z hLlo ha0_fin ha0_bounds (L - 1) le_rfl
  have ha_eq_out : (crtFinish M Lb P S bound sc1 sc2 cHi cLo).a =
      (List.range (L - 1)).foldl (fun (a : ℕ → Float64Val) l =>
        let carry := rintF (M.mul_rn (a l) (f64 ((2 : ℝ) ^ (-38 : ℤ))))
        let a' := Function.update a l (M.fma_rn carry.neg (f64 ((2 : ℝ) ^ (38 : ℤ))) (a l))
        Function.update a' (l + 1) (M.add_rn (a' (l + 1)) carry)) a0 := rfl
  have hfloor : ∀ l < L, ⌊((crtFinish M Lb P S bound sc1 sc2 cHi cLo).a l).val⌋ = az l := by
    intro l hl
    rw [ha_eq_out, (ha_fin l hl).2, Int.floor_intCast]
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rw [ha_eq_out]
    exact ⟨(ha_fin l hl).1, by rw [(ha_fin l hl).2, Int.floor_intCast]⟩
  · intro l hl
    rw [hfloor l (by omega)]
    exact ha_small l hl

  set N' : ℤ := ∑ l ∈ Finset.range L, az l * (2 : ℤ) ^ (38 * l)
  have hN'_eq : ∑ l ∈ Finset.range L, ⌊((crtFinish M Lb P S bound sc1 sc2 cHi cLo).a l).val⌋ *
      (2 : ℤ) ^ (38 * l) = N' := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [hfloor l (Finset.mem_range.mp hl)]
  rw [hN'_eq]
  have hA_plus : A + (2 : ℤ) ^ 15 ≤ (2 : ℤ) ^ 53 - 1 := by
    change ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1) + (2 : ℤ) ^ 15 ≤ (2 : ℤ) ^ 53 - 1
    norm_num
  let xs : ℕ → Float64Val := fun l =>
    M.mul_rn ((crtFinish M Lb P S bound sc1 sc2 cHi cLo).a l) (pow2i (38 * (l : ℤ)))
  have hxs_exact : ∀ l < L, (xs l).IsFin ∧ (xs l).val = (az l : ℝ) * (2 : ℝ) ^ (38 * l) := by
    intro l hl
    have haf : ((crtFinish M Lb P S bound sc1 sc2 cHi cLo).a l).IsFin := by
      rw [ha_eq_out]; exact (ha_fin l hl).1
    have haval : ((crtFinish M Lb P S bound sc1 sc2 cHi cLo).a l).val = (az l : ℝ) := by
      rw [ha_eq_out]; exact (ha_fin l hl).2
    obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin haf
    have hav_eq : av = (az l : ℝ) := by rw [← haval, haeq]; rfl
    have haz_53 : |az l| ≤ (2 : ℤ) ^ 53 - 1 := by
      by_cases hlt : l < L - 1
      · have := ha_small l hlt; omega
      · have heq : l = L - 1 := by omega
        subst heq; exact (ha_last (by omega)).trans hA_plus
    have he_lo : (-1022 : ℤ) ≤ 38 * (l : ℤ) := by omega
    have he_hi : 38 * (l : ℤ) ≤ 970 := by omega
    have hxf : IsFloat64 ((az l : ℝ) * (2 : ℝ) ^ (38 * (l : ℤ))) :=
      isFloat64_dyadic (az l) (38 * (l : ℤ)) haz_53 (by omega) he_hi
    have hxeq : xs l = .finite ((az l : ℝ) * (2 : ℝ) ^ (38 * (l : ℤ))) hxf := by
      dsimp only [xs]
      rw [haeq, pow2i_eq (38 * (l : ℤ)) he_lo (by omega)]
      simp only [M.mul_rn_eq, ieeeMul, hav_eq]
      exact roundRNVal_eq_self M hxf
    rw [hxeq]
    refine ⟨trivial, ?_⟩
    show (az l : ℝ) * (2 : ℝ) ^ (38 * (l : ℤ)) = (az l : ℝ) * (2 : ℝ) ^ (38 * l)
    rw [show (38 : ℤ) * (l : ℤ) = ((38 * l : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  let ls : List ℕ := (List.range (L - 1)).reverse
  have hls_lt : ∀ l ∈ ls, l < L - 1 := by
    intro l hl; exact List.mem_range.mp (List.mem_reverse.mp hl)
  have hsum_val_eq : (xs (L - 1)).val + (ls.map fun l => (xs l).val).sum = (N' : ℝ) := by
    have hrev : (ls.map fun l => (xs l).val).sum =
        ((List.range (L - 1)).map fun l => (xs l).val).sum := by
      simp [ls, List.map_reverse, List.sum_reverse]
    rw [hrev, ← List.sum_toFinset _ List.nodup_range]
    have htf : (List.range (L - 1)).toFinset = Finset.range (L - 1) := by ext; simp
    rw [htf, (hxs_exact (L - 1) (by omega)).2]
    have hcast : (N' : ℝ) = ∑ l ∈ Finset.range L, (az l : ℝ) * (2 : ℝ) ^ (38 * l) := by
      dsimp only [N']; push_cast; rfl
    rw [hcast]
    have hsplit : L = (L - 1) + 1 := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    exact (hxs_exact l (by have := Finset.mem_range.mp hl; omega)).2
  have hgeom : ∑ l ∈ Finset.range (L - 1), (2 : ℝ) ^ (38 * l) ≤
      (2 : ℝ) ^ (38 * (L - 1)) / ((2 : ℝ) ^ (38 : ℕ) - 1) := by
    have hmul : (∑ l ∈ Finset.range (L - 1), (2 : ℝ) ^ (38 * l)) * ((2 : ℝ) ^ (38 : ℕ) - 1) =
        (2 : ℝ) ^ (38 * (L - 1)) - 1 := by
      induction (L - 1) with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        have hpow : (2 : ℝ) ^ (38 * (k + 1)) = (2 : ℝ) ^ (38 * k) * (2 : ℝ) ^ (38 : ℕ) := by
          rw [Nat.mul_succ, pow_add]
        rw [hpow]; ring
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (38 : ℕ) - 1)]
    linarith
  have hsum_abs_le : (ls.map fun l => |(xs l).val|).sum ≤
      ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (2 : ℝ) ^ (38 * (L - 1)) := by
    have hrev : (ls.map fun l => |(xs l).val|).sum =
        ∑ l ∈ Finset.range (L - 1), |(xs l).val| := by
      simp only [ls, List.map_reverse, List.sum_reverse]
      rw [← List.sum_toFinset _ List.nodup_range]
      congr 1; ext; simp
    rw [hrev]
    calc ∑ l ∈ Finset.range (L - 1), |(xs l).val|
        ≤ ∑ l ∈ Finset.range (L - 1), (2 : ℝ) ^ (37 : ℕ) * (2 : ℝ) ^ (38 * l) := by
          apply Finset.sum_le_sum
          intro l hl
          have hlt := Finset.mem_range.mp hl
          rw [(hxs_exact l (by omega)).2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (38 * l))]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast ha_small l hlt
      _ = (2 : ℝ) ^ (37 : ℕ) * ∑ l ∈ Finset.range (L - 1), (2 : ℝ) ^ (38 * l) := by
          rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (37 : ℕ) * ((2 : ℝ) ^ (38 * (L - 1)) / ((2 : ℝ) ^ (38 : ℕ) - 1)) := by
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (2 : ℝ) ^ (38 * (L - 1)) := by
          have hconst : (2 : ℝ) ^ (37 : ℕ) / ((2 : ℝ) ^ (38 : ℕ) - 1) ≤
              (1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ) := by norm_num
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (38 * (L - 1)) := by positivity
          calc (2 : ℝ) ^ (37 : ℕ) * ((2 : ℝ) ^ (38 * (L - 1)) / ((2 : ℝ) ^ (38 : ℕ) - 1))
              = ((2 : ℝ) ^ (37 : ℕ) / ((2 : ℝ) ^ (38 : ℕ) - 1)) * (2 : ℝ) ^ (38 * (L - 1)) := by ring
            _ ≤ ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (2 : ℝ) ^ (38 * (L - 1)) :=
              mul_le_mul_of_nonneg_right hconst hpos
  have hbd_1000 : |(xs (L - 1)).val| + 2 * (ls.map fun l => |(xs l).val|).sum ≤ (2 : ℝ) ^ (1000 : ℕ) := by
    have hlast_le : |(xs (L - 1)).val| ≤ (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (38 * (L - 1)) := by
      rw [(hxs_exact (L - 1) (by omega)).2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (38 * (L - 1)))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : |az (L - 1)| ≤ (2 : ℤ) ^ 53 := (ha_last (by omega)).trans (hA_plus.trans (by omega))
      exact_mod_cast this
    have hpow_le : (2 : ℝ) ^ (38 * (L - 1)) ≤ (2 : ℝ) ^ (228 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (228 : ℕ) + 2 * (2 : ℝ) ^ (228 : ℕ) ≤ (2 : ℝ) ^ (1000 : ℕ) := by
      calc (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (228 : ℕ) + 2 * (2 : ℝ) ^ (228 : ℕ)
          ≤ (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (228 : ℕ) + (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (228 : ℕ) := by
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (53 : ℕ) := by norm_num
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 228]
        _ = (2 : ℝ) ^ (282 : ℕ) := by
            rw [← two_mul, ← pow_add, show (53 + 228 : ℕ) = 281 by norm_num, mul_comm, ← pow_succ]
        _ ≤ (2 : ℝ) ^ (1000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hhalf : (1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ) ≤ 1 := by norm_num
    have hsum_le : (ls.map fun l => |(xs l).val|).sum ≤ (2 : ℝ) ^ (38 * (L - 1)) := by
      calc (ls.map fun l => |(xs l).val|).sum
          ≤ ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (2 : ℝ) ^ (38 * (L - 1)) := hsum_abs_le
        _ ≤ 1 * (2 : ℝ) ^ (38 * (L - 1)) := mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = (2 : ℝ) ^ (38 * (L - 1)) := one_mul _
    calc |(xs (L - 1)).val| + 2 * (ls.map fun l => |(xs l).val|).sum
        ≤ (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (38 * (L - 1)) + 2 * (2 : ℝ) ^ (38 * (L - 1)) := by linarith
      _ ≤ (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (228 : ℕ) + 2 * (2 : ℝ) ^ (228 : ℕ) := by
          have h53 : (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (38 * (L - 1)) ≤ (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (228 : ℕ) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          linarith
      _ ≤ (2 : ℝ) ^ (1000 : ℕ) := h1
  obtain ⟨hh_fin, hh_err⟩ := pushTriple_fold_bound M ls xs (xs (L - 1), float64Zero, float64Zero)
    (hxs_exact (L - 1) (by omega)).1 (fun l hl => (hxs_exact l (by have := hls_lt l hl; omega)).1) hbd_1000
  have hh_eq_out : (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h =
      (ls.foldl (fun (w : Float64Val × Float64Val × Float64Val) l =>
        JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2) (xs (L - 1), float64Zero, float64Zero)).1 := rfl
  rw [← hh_eq_out, hsum_val_eq] at hh_err
  rw [← hh_eq_out] at hh_fin
  have hh_abs_le : |(crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| ≤ bound.val := by
    obtain ⟨hv, hhv, hheq⟩ := exists_finite_of_isFin hh_fin
    obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hbound_fin
    rw [hheq, hbeq] at hfail_h ⊢
    simpa [Float64Val.abs, fLe, Float64Val.val] using hfail_h
  have hdiff_lt_P : |(N' : ℝ) - (N : ℝ)| < (P.product : ℝ) := by
    have hN_le : |(N : ℝ)| ≤ (2 : ℝ) ^ P.bits := by exact_mod_cast hN
    have hP_bits : (2 : ℝ) ^ P.bits * 512 ≤ (P.product : ℝ) := by
      have h1 : 2 ^ (P.bits + 9) ≤ P.product := hPge
      have h2 : (2 : ℝ) ^ (P.bits + 9) = (2 : ℝ) ^ P.bits * 512 := by
        rw [pow_add]; norm_num
      have h3 : (2 : ℝ) ^ (P.bits + 9) ≤ (P.product : ℝ) := by exact_mod_cast h1
      linarith
    have hP_low_r : (2 : ℝ) ^ (38 * (L - 1)) ≤ (P.product : ℝ) := by exact_mod_cast hPlow
    have h1 : |(N' : ℝ) - (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| ≤
        ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (P.product : ℝ) := by
      calc |(N' : ℝ) - (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val|
          ≤ (ls.map fun l => |(xs l).val|).sum := hh_err
        _ ≤ ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (2 : ℝ) ^ (38 * (L - 1)) := hsum_abs_le
        _ ≤ ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (P.product : ℝ) :=
            mul_le_mul_of_nonneg_left hP_low_r (by norm_num)
    have h2 : |(crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| + |(N : ℝ)| ≤
        (2 + (2 : ℝ) ^ (-40 : ℤ)) * (2 : ℝ) ^ P.bits := by linarith [hh_abs_le, hbound_le, hN_le]
    have h3 : (2 + (2 : ℝ) ^ (-40 : ℤ)) * (2 : ℝ) ^ P.bits ≤
        ((2 + (2 : ℝ) ^ (-40 : ℤ)) / 512) * (P.product : ℝ) := by
      have : (2 : ℝ) ^ P.bits ≤ (P.product : ℝ) / 512 := by linarith
      calc (2 + (2 : ℝ) ^ (-40 : ℤ)) * (2 : ℝ) ^ P.bits
          ≤ (2 + (2 : ℝ) ^ (-40 : ℤ)) * ((P.product : ℝ) / 512) :=
            mul_le_mul_of_nonneg_left this (by norm_num)
        _ = ((2 + (2 : ℝ) ^ (-40 : ℤ)) / 512) * (P.product : ℝ) := by ring
    have htri : |(N' : ℝ) - (N : ℝ)| ≤
        |(N' : ℝ) - (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| +
        |(crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| + |(N : ℝ)| := by
      calc |(N' : ℝ) - (N : ℝ)|
          = |((N' : ℝ) - (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val) +
              (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val - (N : ℝ)| := by ring_nf
        _ ≤ |((N' : ℝ) - (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val) +
              (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| + |(N : ℝ)| := abs_sub _ _
        _ ≤ |(N' : ℝ) - (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| +
              |(crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| + |(N : ℝ)| :=
              add_le_add (abs_add_le _ _) le_rfl
    have hconst : ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) + (2 + (2 : ℝ) ^ (-40 : ℤ)) / 512 < 1 := by
      norm_num
    calc |(N' : ℝ) - (N : ℝ)|
        ≤ |(N' : ℝ) - (crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| +
            (|(crtFinish M Lb P S bound sc1 sc2 cHi cLo).h.val| + |(N : ℝ)|) := by
              rw [← add_assoc]; exact htri
      _ ≤ ((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) * (P.product : ℝ) +
            ((2 + (2 : ℝ) ^ (-40 : ℤ)) / 512) * (P.product : ℝ) :=
              add_le_add h1 (h2.trans h3)
      _ = (((1 / 2 : ℝ) + (2 : ℝ) ^ (-38 : ℤ)) + (2 + (2 : ℝ) ^ (-40 : ℤ)) / 512) * (P.product : ℝ) := by
          ring
      _ < 1 * (P.product : ℝ) := mul_lt_mul_of_pos_right hconst hPpos_real
      _ = (P.product : ℝ) := one_mul _
  have hdiff_int : |N' - N| < (P.product : ℤ) := by exact_mod_cast hdiff_lt_P
  have hN'_cong : N' ≡ N [ZMOD (P.product : ℤ)] := ha_sum.symm ▸ ha0_cong
  have hdvd : (P.product : ℤ) ∣ (N' - N) := (Int.modEq_iff_dvd.mp hN'_cong.symm)
  have hzero : N' - N = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := hdvd
    have hkne : k ≠ 0 := by intro h0; subst h0; simp at hk; exact hne hk
    have h1 : 1 ≤ |k| := Int.one_le_abs hkne
    have hle : (P.product : ℤ) ≤ |N' - N| := by
      rw [hk, abs_mul, abs_of_pos hPpos_int]
      calc (P.product : ℤ) = (P.product : ℤ) * 1 := (mul_one _).symm
        _ ≤ (P.product : ℤ) * |k| := mul_le_mul_of_nonneg_left h1 hPpos_int.le
    omega
  omega

end NSOrbit
