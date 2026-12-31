import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd108Main
import NSOrbit.Proofs.LapRnd118A

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
open NSOrbit.Rnd109Main (PushInv)
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd118B

lemma exists_finite_of_isFin {x : Float64Val} (hx : x.IsFin) :
    ∃ v hv, x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact False.elim hx
  | negInf => exact False.elim hx
  | nan => exact False.elim hx

lemma isFloat64_zpow_1023 : IsFloat64 ((2 : ℝ) ^ (1023 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)

lemma pow2_1023_lt_omegaMax : (2 : ℝ) ^ (1023 : ℤ) < omegaMax := by
  unfold omegaMax
  have h1 : (2 : ℝ) ^ (971 : ℤ) < (2 : ℝ) ^ (1023 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (971 : ℤ) < 1023)
  have h2 : (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    calc (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ)
        = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (1023 : ℤ) := by rw [zpow_one]; ring
      _ = (2 : ℝ) ^ (1024 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  calc (2 : ℝ) ^ (1023 : ℤ)
      = (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (1023 : ℤ) := eq_sub_of_add_eq h2
    _ < (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := sub_lt_sub_left h1 _

lemma mul_pow2_1002_le_1023 {c : ℝ} (hc : c ≤ 8) :
    c * (2 : ℝ) ^ (1002 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
  calc c * (2 : ℝ) ^ (1002 : ℤ)
      ≤ (2 : ℝ) ^ (3 : ℤ) * (2 : ℝ) ^ (1002 : ℤ) :=
        mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) (zpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (1005 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)

lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  obtain ⟨m, e, hm, he, hval⟩ := hx
  refine ⟨-m, e, ?_, he, ?_⟩
  · simpa using hm
  · rw [hval]; push_cast; ring

lemma roundRNVal_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have hrn : M.rn x = x := (rnd_01 M).1.2.2.1 x hx.1
  simp only [roundRNVal, hrn, dif_pos hx.2]

lemma isFloat64_mul_signed_zpow {x sg : ℝ} {k : ℤ}
    (hx : IsFloat64 x) (hsg : sg = 1 ∨ sg = -1)
    (hlo : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x * (sg * (2 : ℝ) ^ k)|)
    (hhi : |x * (sg * (2 : ℝ) ^ k)| ≤ omegaMax) :
    IsFloat64 (x * (sg * (2 : ℝ) ^ k)) := by
  refine ⟨?_, hhi⟩
  rcases eq_or_ne x 0 with rfl | hne
  · simp only [zero_mul]
    exact ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
  · have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x * (sg * (2 : ℝ) ^ k)| := hlo.resolve_left hne
    obtain ⟨m, e, hm, _, hval⟩ := hx.1
    have hsgZ : ∃ s : ℤ, sg = (s : ℝ) ∧ |s| = 1 := by
      rcases hsg with rfl | rfl
      · exact ⟨1, by norm_num, by norm_num⟩
      · exact ⟨-1, by norm_num, by norm_num⟩
    obtain ⟨s, rfl, hsabs⟩ := hsgZ
    have hrew : x * ((s : ℝ) * (2 : ℝ) ^ k) = ((s * m : ℤ) : ℝ) * (2 : ℝ) ^ (e + k) := by
      rw [hval, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
    have hsm : |s * m| ≤ (2 : ℤ) ^ 53 - 1 := by rw [abs_mul, hsabs, one_mul]; exact hm
    have hek : (-1074 : ℤ) ≤ e + k := by
      by_contra hlt
      push Not at hlt
      have hek' : e + k ≤ -1075 := by omega
      have hm' : |((s * m : ℤ) : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
        have : ((|s * m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
          exact_mod_cast (show |s * m| < (2 : ℤ) ^ 53 by omega)
        rw [Int.cast_abs] at this
        exact this.trans_eq (by norm_num)
      have hpow : (2 : ℝ) ^ (e + k) ≤ (2 : ℝ) ^ (-1075 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hek'
      have hlt' : |x * ((s : ℝ) * (2 : ℝ) ^ k)| < (2 : ℝ) ^ (-1022 : ℤ) := by
        rw [hrew, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
        calc |((s * m : ℤ) : ℝ)| * (2 : ℝ) ^ (e + k)
            ≤ |((s * m : ℤ) : ℝ)| * (2 : ℝ) ^ (-1075 : ℤ) :=
              mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          _ < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) :=
              mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
          _ = (2 : ℝ) ^ (-1022 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      linarith
    exact ⟨s * m, e + k, hsm, hek, hrew⟩

lemma scale_exact_of_int (M : ArithModel) (x : Float64Val) (z : ℤ)
    (sg : ℝ) (g s t : ℤ)
    (hx_fin : x.IsFin) (hx_val : x.val = (z : ℝ))
    (hsg : sg = 1 ∨ sg = -1)
    (hg_lo : (-21 : ℤ) ≤ g) (hg_hi : g ≤ 19)
    (hs_lo : (-480 : ℤ) ≤ s) (hs_hi : s ≤ 480)
    (ht_lo : (-480 : ℤ) ≤ t) (ht_hi : t ≤ 480)
    (hbd1 : |(z : ℝ)| * (2 : ℝ) ^ (g - s) ≤ (2 : ℝ) ^ (1023 : ℤ))
    (hbd2 : |(z : ℝ)| * (2 : ℝ) ^ (g - s - t) ≤ (2 : ℝ) ^ (1023 : ℤ)) :
    let sc1 := M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))
    let sc2 := pow2i (-t)
    let y := M.mul_rn (M.mul_rn x sc1) sc2
    y.IsFin ∧ y.val = (z : ℝ) * (sg * (2 : ℝ) ^ (g - s - t)) := by
  obtain ⟨xv, hxv, hxeq⟩ := exists_finite_of_isFin hx_fin
  have hxv_eq : xv = (z : ℝ) := by rw [← hx_val, hxeq]; rfl
  have hsg_abs : |sg| = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have h1_lo : xv = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |xv * (sg * (2 : ℝ) ^ (g - s))| := by
    by_cases hz : z = 0
    · left; rw [hxv_eq, hz]; simp
    · right
      rw [hxv_eq, abs_mul, abs_mul, hsg_abs, one_mul,
        abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      calc (2 : ℝ) ^ (-1022 : ℤ)
          ≤ (2 : ℝ) ^ (g - s) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 * (2 : ℝ) ^ (g - s) := (one_mul _).symm
        _ ≤ |(z : ℝ)| * (2 : ℝ) ^ (g - s) :=
            mul_le_mul_of_nonneg_right hz1 (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have h1_hi : |xv * (sg * (2 : ℝ) ^ (g - s))| ≤ omegaMax := by
    rw [hxv_eq, abs_mul, abs_mul, hsg_abs, one_mul,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    exact hbd1.trans pow2_1023_lt_omegaMax.le
  have hy1f : IsFloat64 (xv * (sg * (2 : ℝ) ^ (g - s))) :=
    isFloat64_mul_signed_zpow hxv hsg h1_lo h1_hi
  have h2_lo : (xv * (sg * (2 : ℝ) ^ (g - s))) = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |(xv * (sg * (2 : ℝ) ^ (g - s))) * (1 * (2 : ℝ) ^ (-t))| := by
    by_cases hz : z = 0
    · left; rw [hxv_eq, hz]; simp
    · right
      have hrew : (xv * (sg * (2 : ℝ) ^ (g - s))) * (1 * (2 : ℝ) ^ (-t)) =
          (z : ℝ) * (sg * (2 : ℝ) ^ (g - s - t)) := by
        rw [hxv_eq, one_mul, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf
      rw [hrew, abs_mul, abs_mul, hsg_abs, one_mul,
        abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      calc (2 : ℝ) ^ (-1022 : ℤ)
          ≤ (2 : ℝ) ^ (g - s - t) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        _ = 1 * (2 : ℝ) ^ (g - s - t) := (one_mul _).symm
        _ ≤ |(z : ℝ)| * (2 : ℝ) ^ (g - s - t) :=
            mul_le_mul_of_nonneg_right hz1 (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have h2_hi : |(xv * (sg * (2 : ℝ) ^ (g - s))) * (1 * (2 : ℝ) ^ (-t))| ≤ omegaMax := by
    have hrew : (xv * (sg * (2 : ℝ) ^ (g - s))) * (1 * (2 : ℝ) ^ (-t)) =
        (z : ℝ) * (sg * (2 : ℝ) ^ (g - s - t)) := by
      rw [hxv_eq, one_mul, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring_nf
    rw [hrew, abs_mul, abs_mul, hsg_abs, one_mul,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    exact hbd2.trans pow2_1023_lt_omegaMax.le
  have hy2f : IsFloat64 ((xv * (sg * (2 : ℝ) ^ (g - s))) * (1 * (2 : ℝ) ^ (-t))) :=
    isFloat64_mul_signed_zpow hy1f (Or.inl rfl) h2_lo h2_hi
  have hgf : IsFloat64 (sg * (2 : ℝ) ^ g) := by
    have h1 := RoundingBallsAux.isFloat64_zpow g (by omega) (by omega)
    rcases hsg with rfl | rfl
    · rw [one_mul]; exact h1
    · rw [neg_one_mul]; exact ⟨isFloat64Unbounded_neg h1.1, by rw [abs_neg]; exact h1.2⟩
  have hgsf : IsFloat64 (sg * (2 : ℝ) ^ (g - s)) := by
    have h1 := RoundingBallsAux.isFloat64_zpow (g - s) (by omega) (by omega)
    rcases hsg with rfl | rfl
    · rw [one_mul]; exact h1
    · rw [neg_one_mul]; exact ⟨isFloat64Unbounded_neg h1.1, by rw [abs_neg]; exact h1.2⟩
  have hsc1 : M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s)) =
      .finite (sg * (2 : ℝ) ^ (g - s)) hgsf := by
    rw [show f64 (sg * (2 : ℝ) ^ g) = .finite _ hgf from dif_pos hgf,
      pow2i_eq (-s) (by omega) (by omega), M.mul_rn_eq]
    dsimp only [ieeeMul]
    have hmul : sg * (2 : ℝ) ^ g * (2 : ℝ) ^ (-s) = sg * (2 : ℝ) ^ (g - s) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
    rw [hmul]
    exact roundRNVal_eq_self M hgsf
  have hsc2 : pow2i (-t) = .finite ((2 : ℝ) ^ (-t))
      (RoundingBallsAux.isFloat64_zpow (-t) (by omega) (by omega)) :=
    pow2i_eq (-t) (by omega) (by omega)
  have hmul1 : M.mul_rn x (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))) =
      .finite (xv * (sg * (2 : ℝ) ^ (g - s))) hy1f := by
    rw [hsc1, hxeq, M.mul_rn_eq]
    dsimp only [ieeeMul]
    exact roundRNVal_eq_self M hy1f
  dsimp only
  rw [hmul1, hsc2, M.mul_rn_eq]
  dsimp only [ieeeMul]
  have hrew : xv * (sg * (2 : ℝ) ^ (g - s)) * (2 : ℝ) ^ (-t) =
      (xv * (sg * (2 : ℝ) ^ (g - s))) * (1 * (2 : ℝ) ^ (-t)) := by ring
  rw [hrew, roundRNVal_eq_self M hy2f]
  refine ⟨trivial, ?_⟩
  show (xv * (sg * (2 : ℝ) ^ (g - s))) * (1 * (2 : ℝ) ^ (-t)) =
    (z : ℝ) * (sg * (2 : ℝ) ^ (g - s - t))
  rw [hxv_eq, one_mul, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring_nf

lemma nDigits_bounds_109 (P : ModuliPlan) (hT : P.Tests) (hbits : 48 ≤ P.bits) :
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
        unfold ModuliPlan.nDigits at h2 ⊢; omega
      have hsz : 38 * (P.nDigits - 1) < Nat.size P.product := by
        unfold ceilDiv at hceil; omega
      have hlt_sz : 2 ^ (Nat.size P.product - 1) ≤ P.product :=
        Nat.lt_size.mp (show Nat.size P.product - 1 < Nat.size P.product by omega)
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hlt_sz
  have hhi : P.product < 2 ^ (38 * P.nDigits) := by
    have hceil_le : ceilDiv (Nat.size P.product) 38 ≤ P.nDigits := le_max_right 2 _
    have hsz_le : Nat.size P.product ≤ 38 * P.nDigits := by
      unfold ceilDiv at hceil_le; omega
    exact Nat.size_le.mp hsz_le
  exact ⟨hLlo, hLhi, hPge, hlow, hhi⟩

lemma geom_sum_pow38 (k : ℕ) :
    (∑ l ∈ Finset.range k, (2 : ℝ) ^ (38 * l)) * ((2 : ℝ) ^ (38 : ℕ) - 1) =
      (2 : ℝ) ^ (38 * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpow : (2 : ℝ) ^ (38 * (k + 1)) = (2 : ℝ) ^ (38 * k) * (2 : ℝ) ^ (38 : ℕ) := by
      rw [Nat.mul_succ, pow_add]
    rw [hpow]; ring

lemma partial_sum_bound (L : ℕ) (az : ℕ → ℤ) (N : ℤ)
    (hsum : ∑ l ∈ Finset.range L, az l * (2 : ℤ) ^ (38 * l) = N)
    (hsmall : ∀ l < L - 1, |az l| ≤ (2 : ℤ) ^ 37)
    (l : ℕ) (hl : l < L) :
    let X : ℤ := ∑ l' ∈ Finset.Ico l L, az l' * (2 : ℤ) ^ (38 * l')
    |(X : ℝ)| ≤ (201 / 100 : ℝ) * |(N : ℝ)| := by
  intro X
  by_cases hX0 : X = 0
  · rw [hX0]; simp
  · have hdvd : (2 : ℤ) ^ (38 * l) ∣ X := by
      apply Finset.dvd_sum
      intro l' hl'
      have hle : l ≤ l' := (Finset.mem_Ico.mp hl').1
      have hpow_dvd : (2 : ℤ) ^ (38 * l) ∣ (2 : ℤ) ^ (38 * l') :=
        pow_dvd_pow (2 : ℤ) (by omega)
      exact dvd_mul_of_dvd_right hpow_dvd _
    have hpow_le_X : (2 : ℝ) ^ (38 * l) ≤ |(X : ℝ)| := by
      obtain ⟨q, hq⟩ := hdvd
      have hqne : q ≠ 0 := by intro h0; subst h0; simp at hq; exact hX0 hq
      have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
      have hle_z : (2 : ℤ) ^ (38 * l) ≤ |X| := by
        rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (38 * l))]
        calc (2 : ℤ) ^ (38 * l) = (2 : ℤ) ^ (38 * l) * 1 := (mul_one _).symm
          _ ≤ (2 : ℤ) ^ (38 * l) * |q| := mul_le_mul_of_nonneg_left h1 (by positivity)
      exact_mod_cast hle_z
    have hsplit : (∑ l' ∈ Finset.range l, az l' * (2 : ℤ) ^ (38 * l')) + X = N := by
      rw [← hsum]
      exact Finset.sum_range_add_sum_Ico (fun l' => az l' * (2 : ℤ) ^ (38 * l')) (by omega)
    have hlow_sum : |(∑ l' ∈ Finset.range l, (az l' : ℝ) * (2 : ℝ) ^ (38 * l'))| ≤
        (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-37 : ℤ)) * (2 : ℝ) ^ (38 * l) := by
      calc |(∑ l' ∈ Finset.range l, (az l' : ℝ) * (2 : ℝ) ^ (38 * l'))|
          ≤ ∑ l' ∈ Finset.range l, |(az l' : ℝ) * (2 : ℝ) ^ (38 * l')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l' ∈ Finset.range l, (2 : ℝ) ^ (37 : ℕ) * (2 : ℝ) ^ (38 * l') := by
            apply Finset.sum_le_sum
            intro l' hl'
            have hlt : l' < l := Finset.mem_range.mp hl'
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (38 * l'))]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast hsmall l' (by omega)
        _ = (2 : ℝ) ^ (37 : ℕ) * ∑ l' ∈ Finset.range l, (2 : ℝ) ^ (38 * l') := by
            rw [Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ (37 : ℕ) * ((2 : ℝ) ^ (38 * l) / ((2 : ℝ) ^ (38 : ℕ) - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (38 : ℕ) - 1)]
            linarith [geom_sum_pow38 l]
        _ = ((2 : ℝ) ^ (37 : ℕ) / ((2 : ℝ) ^ (38 : ℕ) - 1)) * (2 : ℝ) ^ (38 * l) := by ring
        _ ≤ (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-37 : ℤ)) * (2 : ℝ) ^ (38 * l) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            norm_num
    have hsplit_r : (X : ℝ) = (N : ℝ) - ∑ l' ∈ Finset.range l, (az l' : ℝ) * (2 : ℝ) ^ (38 * l') := by
      have : (∑ l' ∈ Finset.range l, (az l' : ℝ) * (2 : ℝ) ^ (38 * l')) + (X : ℝ) = (N : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have hX_le : |(X : ℝ)| ≤ |(N : ℝ)| +
        (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-37 : ℤ)) * |(X : ℝ)| := by
      calc |(X : ℝ)| = |(N : ℝ) - ∑ l' ∈ Finset.range l, (az l' : ℝ) * (2 : ℝ) ^ (38 * l')| := by
            rw [hsplit_r]
        _ ≤ |(N : ℝ)| + |∑ l' ∈ Finset.range l, (az l' : ℝ) * (2 : ℝ) ^ (38 * l')| := abs_sub _ _
        _ ≤ |(N : ℝ)| + (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-37 : ℤ)) * (2 : ℝ) ^ (38 * l) := by
            linarith
        _ ≤ |(N : ℝ)| + (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-37 : ℤ)) * |(X : ℝ)| := by
            have : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-37 : ℤ)) := by norm_num
            nlinarith
    have hcoeff : (1 : ℝ) ≤ (201 / 100 : ℝ) * ((1 / 2 : ℝ) - (2 : ℝ) ^ (-38 : ℤ)) := by norm_num
    have hhalf : ((1 / 2 : ℝ) - (2 : ℝ) ^ (-38 : ℤ)) * |(X : ℝ)| ≤ |(N : ℝ)| := by
      have heq : (1 : ℝ) - (1 / 2 : ℝ) * (1 + (2 : ℝ) ^ (-37 : ℤ)) =
          (1 / 2 : ℝ) - (2 : ℝ) ^ (-38 : ℤ) := by norm_num
      linarith
    nlinarith [abs_nonneg (X : ℝ)]

theorem crt_pair_big (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (S : ℕ → Float64Val)
    (Sz : ℕ → ℤ) (N : ℤ) (bound c1 c2 : Float64Val) (sg : ℝ) (g s t : ℤ)
    (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hbits : 48 ≤ P.bits)
    (hN : |N| ≤ (2 : ℤ) ^ P.bits)
    (hS : ∀ l < P.nDigits,
      (S l).IsFin ∧ (S l).val = (Sz l : ℝ) ∧ 0 ≤ Sz l ∧
        Sz l ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1))
    (hcong : (∑ l ∈ Finset.range P.nDigits, Sz l * (2 : ℤ) ^ (38 * l)) ≡ N [ZMOD (P.product : ℤ)])
    (hbound_fin : bound.IsFin)
    (hbound_le : bound.val ≤ (2 : ℝ) ^ P.bits * (1 + (2 : ℝ) ^ (-40 : ℤ)))
    (hsg : sg = 1 ∨ sg = -1) (hg_lo : (-21 : ℤ) ≤ g) (hg_hi : g ≤ 19)
    (hs_lo : (-480 : ℤ) ≤ s) (hs_hi : s ≤ 480) (ht_lo : (-480 : ℤ) ≤ t) (ht_hi : t ≤ 480)
    (hNs : |(N : ℝ)| * (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (900 : ℤ))
    (hNst : |(N : ℝ)| * (2 : ℝ) ^ (-(s + t)) ≤ (2 : ℝ) ^ (900 : ℤ))
    (hc1_fin : c1.IsFin) (hc2_fin : c2.IsFin)
    (hZ2 : |sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(s + t))| ≤ 2)
    (hc12 : |c1.val + c2.val| ≤ omegaMax + tw 970 - tw 940)
    (hcside : |c2.val| ≤ (tw 1000) ∨
      |c1.val| + |c2.val| ≤ omegaMax + tw 970 - tw 940)
    (sc1 sc2 : Float64Val) (hsc1 : sc1 = M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s)))
    (hsc2 : sc2 = pow2i (-t))
    (out : CrtOut) (hout : out = crtFinish M Lb P S bound sc1 sc2 c1 c2)
    (hnotfail : ¬ out.fail) (Z A : ℝ)
    (hZ : Z = sg * (2 : ℝ) ^ g * (N : ℝ) * (2 : ℝ) ^ (-(s + t)))
    (hA : A = (201 / 100 : ℝ) * |Z| + |c1.val| + |c2.val|) :
    out.outHi.IsFin ∧ out.outLo.IsFin ∧ out.out3.IsFin ∧
      |out.outHi.val + out.outLo.val + out.out3.val - (Z + c1.val + c2.val)| ≤
        121 * u ^ 3 * A ∧
      |out.outHi.val + out.outLo.val - (Z + c1.val + c2.val)| ≤
        (6 / 5 : ℝ) * u ^ 2 * |out.outHi.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
      |out.outLo.val| ≤ u * |out.outHi.val| := by
  subst hsc1 hsc2 hout
  set out := crtFinish M Lb P S bound (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s))) (pow2i (-t)) c1 c2 with hout
  set sc1 := M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-s)) with hsc1
  set sc2 := pow2i (-t) with hsc2
  set L := P.nDigits
  obtain ⟨hLlo, hLhi, hPge, _, hPhi⟩ := nDigits_bounds_109 P hT hbits

  obtain ⟨ha_fin_int, ha_small_raw, ha_sum_raw⟩ :=
    rnd_108 M Lb P S Sz N bound sc1 sc2 c1 c2 hO hT hbits hN hS hcong hbound_fin hbound_le hnotfail
  let az : ℕ → ℤ := fun l => ⌊(out.a l).val⌋
  have ha_fin : ∀ l < L, (out.a l).IsFin ∧ (out.a l).val = (az l : ℝ) := ha_fin_int
  have ha_small : ∀ l < L - 1, |az l| ≤ (2 : ℤ) ^ 37 := ha_small_raw
  have ha_sum : ∑ l ∈ Finset.range L, az l * (2 : ℤ) ^ (38 * l) = N := ha_sum_raw

  have hbits_lt : P.bits + 9 < 38 * L := by
    have h1 : 2 ^ (P.bits + 9) < 2 ^ (38 * L) := lt_of_le_of_lt hPge hPhi
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
  have hN_pow256 : |(N : ℝ)| ≤ (2 : ℝ) ^ (256 : ℕ) := by
    have h1 : |N| ≤ (2 : ℤ) ^ P.bits := hN
    have h2 : (2 : ℤ) ^ P.bits ≤ (2 : ℤ) ^ (256 : ℕ) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega)
    exact_mod_cast (h1.trans h2)
  have haz_last_bd : |az (L - 1)| ≤ (2 : ℤ) ^ 53 - 1 := by
    have hsplit : (∑ l ∈ Finset.range (L - 1), az l * (2 : ℤ) ^ (38 * l)) +
        az (L - 1) * (2 : ℤ) ^ (38 * (L - 1)) = N := by
      rw [← ha_sum]
      conv_rhs => rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ]
    have hsplit_r : (az (L - 1) : ℝ) * (2 : ℝ) ^ (38 * (L - 1)) =
        (N : ℝ) - ∑ l ∈ Finset.range (L - 1), (az l : ℝ) * (2 : ℝ) ^ (38 * l) := by
      have : (∑ l ∈ Finset.range (L - 1), (az l : ℝ) * (2 : ℝ) ^ (38 * l)) +
          (az (L - 1) : ℝ) * (2 : ℝ) ^ (38 * (L - 1)) = (N : ℝ) := by exact_mod_cast hsplit
      linarith
    have hlow : |∑ l ∈ Finset.range (L - 1), (az l : ℝ) * (2 : ℝ) ^ (38 * l)| ≤
        (2 : ℝ) ^ (38 * (L - 1)) := by
      calc |∑ l ∈ Finset.range (L - 1), (az l : ℝ) * (2 : ℝ) ^ (38 * l)|
          ≤ ∑ l ∈ Finset.range (L - 1), |(az l : ℝ) * (2 : ℝ) ^ (38 * l)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l ∈ Finset.range (L - 1), (2 : ℝ) ^ (37 : ℕ) * (2 : ℝ) ^ (38 * l) := by
            apply Finset.sum_le_sum; intro l hl
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (38 * l))]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast ha_small l (Finset.mem_range.mp hl)
        _ = (2 : ℝ) ^ (37 : ℕ) * ∑ l ∈ Finset.range (L - 1), (2 : ℝ) ^ (38 * l) := by
            rw [Finset.mul_sum]
        _ ≤ (2 : ℝ) ^ (37 : ℕ) * ((2 : ℝ) ^ (38 * (L - 1)) / ((2 : ℝ) ^ (38 : ℕ) - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (38 : ℕ) - 1)]
            linarith [geom_sum_pow38 (L - 1)]
        _ = ((2 : ℝ) ^ (37 : ℕ) / ((2 : ℝ) ^ (38 : ℕ) - 1)) * (2 : ℝ) ^ (38 * (L - 1)) := by ring
        _ ≤ 1 * (2 : ℝ) ^ (38 * (L - 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); norm_num
        _ = (2 : ℝ) ^ (38 * (L - 1)) := one_mul _
    have hN_le : |(N : ℝ)| ≤ (2 : ℝ) ^ (28 : ℕ) * (2 : ℝ) ^ (38 * (L - 1)) := by
      have h1 : |(N : ℝ)| ≤ (2 : ℝ) ^ P.bits := by exact_mod_cast hN
      have h2 : (2 : ℝ) ^ P.bits ≤ (2 : ℝ) ^ (28 + 38 * (L - 1)) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      rw [pow_add] at h2
      exact h1.trans h2
    have hprod_le : |(az (L - 1) : ℝ)| * (2 : ℝ) ^ (38 * (L - 1)) ≤
        ((2 : ℝ) ^ (28 : ℕ) + 1) * (2 : ℝ) ^ (38 * (L - 1)) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (38 * (L - 1)) := by positivity
      calc |(az (L - 1) : ℝ)| * (2 : ℝ) ^ (38 * (L - 1))
          = |(az (L - 1) : ℝ) * (2 : ℝ) ^ (38 * (L - 1))| := by
            rw [abs_mul, abs_of_pos hpos]
        _ = |(N : ℝ) - ∑ l ∈ Finset.range (L - 1), (az l : ℝ) * (2 : ℝ) ^ (38 * l)| := by
            rw [hsplit_r]
        _ ≤ |(N : ℝ)| + |∑ l ∈ Finset.range (L - 1), (az l : ℝ) * (2 : ℝ) ^ (38 * l)| := abs_sub _ _
        _ ≤ ((2 : ℝ) ^ (28 : ℕ) + 1) * (2 : ℝ) ^ (38 * (L - 1)) := by linarith
    have habs_r : |(az (L - 1) : ℝ)| ≤ (2 : ℝ) ^ (28 : ℕ) + 1 :=
      le_of_mul_le_mul_right hprod_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (38 * (L - 1)))
    have habs_z : |az (L - 1)| ≤ (2 : ℤ) ^ 28 + 1 := by exact_mod_cast habs_r
    omega

  let xs : ℕ → Float64Val := fun l => M.mul_rn (out.a l) (pow2i (38 * (l : ℤ)))
  let xz : ℕ → ℤ := fun l => az l * (2 : ℤ) ^ (38 * l)
  have hxs_exact : ∀ l < L, (xs l).IsFin ∧ (xs l).val = (xz l : ℝ) := by
    intro l hl
    obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin (ha_fin l hl).1
    have hav_eq : av = (az l : ℝ) := by rw [← (ha_fin l hl).2, haeq]; rfl
    have haz_53 : |az l| ≤ (2 : ℤ) ^ 53 - 1 := by
      by_cases hlt : l < L - 1
      · exact (ha_small l hlt).trans (by norm_num)
      · have : l = L - 1 := by omega
        subst this; exact haz_last_bd
    have hxf : IsFloat64 ((az l : ℝ) * (2 : ℝ) ^ (38 * (l : ℤ))) :=
      isFloat64_dyadic (az l) (38 * (l : ℤ)) haz_53 (by omega) (by omega)
    have hxeq : xs l = .finite ((az l : ℝ) * (2 : ℝ) ^ (38 * (l : ℤ))) hxf := by
      dsimp only [xs]
      rw [haeq, pow2i_eq (38 * (l : ℤ)) (by omega) (by omega), M.mul_rn_eq]; dsimp only [ieeeMul]
      rw [hav_eq]
      exact roundRNVal_eq_self M hxf
    rw [hxeq]
    refine ⟨trivial, ?_⟩
    show (az l : ℝ) * (2 : ℝ) ^ (38 * (l : ℤ)) = (xz l : ℝ)
    dsimp only [xz]; push_cast
    rw [show (38 : ℤ) * (l : ℤ) = ((38 * l : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

  set A0 : ℝ := (201 / 100 : ℝ) * |(N : ℝ)|
  have hA0_nn : 0 ≤ A0 := by positivity
  have hA0_hi : A0 ≤ (2 : ℝ) ^ (1002 : ℤ) := by
    have h1 : (201 / 100 : ℝ) * (2 : ℝ) ^ (256 : ℕ) ≤ (2 : ℝ) ^ (1002 : ℤ) := by
      have h256 : (2 : ℝ) ^ (256 : ℕ) = (2 : ℝ) ^ (256 : ℤ) := (zpow_natCast _ _).symm
      rw [h256]
      calc (201 / 100 : ℝ) * (2 : ℝ) ^ (256 : ℤ)
          ≤ (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (256 : ℤ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (258 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (2 : ℝ) ^ (1002 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hN_pow256 (by norm_num)).trans h1
  have hA0_258 : A0 ≤ (tw 258) := by
    have h256 : (2 : ℝ) ^ (256 : ℕ) = (2 : ℝ) ^ (256 : ℤ) := (zpow_natCast _ _).symm
    have h1 : A0 ≤ 4 * (2 : ℝ) ^ (256 : ℤ) :=
      mul_le_mul (by norm_num) (h256 ▸ hN_pow256) (abs_nonneg _) (by norm_num)
    have h2 : 4 * (2 : ℝ) ^ (256 : ℤ) = (tw 258) := by
      unfold LapRnd118A.tw
      rw [show (258 : ℤ) = 2 + 256 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    exact h2 ▸ h1
  have hA0_1026 : A0 ≤ (tw 1026) := hA0_258.trans (LapRnd118A.tw_le (by norm_num))
  let Xz : ℕ → ℤ := fun l => ∑ l' ∈ Finset.Ico l L, xz l'
  have hXz_bd : ∀ l < L, |(Xz l : ℝ)| ≤ A0 := fun l hl =>
    partial_sum_bound L az N ha_sum ha_small l hl

  let ls : List ℕ := (List.range (L - 1)).reverse
  have hfold_unscaled : ∀ j ≤ L - 1,
      let w := (ls.take j).foldl
        (fun (w : Float64Val × Float64Val × Float64Val) l =>
          JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2)
        (xs (L - 1), float64Zero, float64Zero)
      ∃ eSum fSum gSum E F G : ℝ,
        PushInv A0 j w.1 w.2.1 w.2.2 (Xz (L - 1 - j) : ℝ) eSum fSum gSum E F G ∧
        ∃ zh zm zr : ℤ, w.1.val = zh ∧ w.2.1.val = zm ∧ w.2.2.val = zr := by
    intro j hj
    induction j with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, Nat.sub_zero]
      have hX_last : Xz (L - 1) = xz (L - 1) := by
        dsimp only [Xz]
        rw [show Finset.Ico (L - 1) L = {L - 1} by ext x; simp; omega, Finset.sum_singleton]
      refine ⟨0, 0, 0, 0, 0, 0, ?_, xz (L - 1), 0, 0, (hxs_exact (L - 1) (by omega)).2,
        by simp [float64Zero, Float64Val.val], by simp [float64Zero, Float64Val.val]⟩
      exact
        { hi_le := by omega
          h_fin := (hxs_exact (L - 1) (by omega)).1
          m_fin := trivial
          r_fin := trivial
          h_eq := by rw [(hxs_exact (L - 1) (by omega)).2, hX_last]; ring
          m_eq := by simp [float64Zero, Float64Val.val]
          r_eq := by simp [float64Zero, Float64Val.val]
          e_abs := by simp
          f_abs := by simp
          g_abs := by simp
          E_bd := by simp
          F_bd := by simp
          G_bd := by simp }
    | succ j ih =>
      obtain ⟨eSum, fSum, gSum, E, F, G, hinv, hzs⟩ := ih (by omega)
      set idx := L - 2 - j
      have hlen : ls.length = L - 1 := by simp [ls]
      have hj_lt : j < ls.length := by omega
      have hget : ls[j]'hj_lt = idx := by
        simp only [ls, List.getElem_reverse, List.length_range, List.getElem_range]
        omega
      have htake : ls.take (j + 1) = ls.take j ++ [idx] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, hget]
      have hX_succ : (Xz (L - 1 - j) : ℝ) + (xs idx).val = (Xz (L - 1 - (j + 1)) : ℝ) := by
        rw [(hxs_exact idx (by omega)).2]
        have hico : Finset.Ico idx L = insert idx (Finset.Ico (idx + 1) L) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot : idx ∉ Finset.Ico (idx + 1) L := by simp
        have hXz_eq : Xz idx = xz idx + Xz (idx + 1) := by
          dsimp only [Xz]; rw [hico, Finset.sum_insert hnot]
        have heq1 : L - 1 - (j + 1) = idx := by omega
        have heq2 : L - 1 - j = idx + 1 := by omega
        rw [heq1, heq2, hXz_eq]; push_cast; ring
      have hidx_bd : |(xs idx).val| ≤ 2 * A0 := by
        have h1 : (xs idx).val = (Xz idx : ℝ) - (Xz (idx + 1) : ℝ) := by
          have heq1 : L - 1 - (j + 1) = idx := by omega
          have heq2 : L - 1 - j = idx + 1 := by omega
          rw [heq1, heq2] at hX_succ; linarith
        rw [h1]
        exact (abs_sub _ _).trans (by linarith [hXz_bd idx (by omega), hXz_bd (idx + 1) (by omega)])
      have hX'_bd : |(Xz (L - 1 - j) : ℝ) + (xs idx).val| ≤ A0 := by
        rw [hX_succ]; exact hXz_bd (L - 1 - (j + 1)) (by omega)
      have hx_small : |(xs idx).val| ≤ (tw 1000) := by
        have h1 : 2 * A0 ≤ (tw 259) := by
          rw [show (259 : ℤ) = 258 + 1 by norm_num, LapRnd118A.tw_double]; linarith
        exact hidx_bd.trans (h1.trans (LapRnd118A.tw_le (by norm_num)))
      have hsum_small : |(List.foldl (fun (w : Float64Val × Float64Val × Float64Val) l =>
            JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2)
            (xs (L - 1), float64Zero, float64Zero) (ls.take j)).1.val + (xs idx).val| <
          omegaMax + (tw 970) := by
        have h1 := LapRnd118A.pushInv_h_bd hinv hA0_nn (hXz_bd (L - 1 - j) (by omega))
        have h2 : (101 / 100 : ℝ) * A0 + 2 * A0 ≤ (tw 261) := by
          have h3 : (tw 261) = 8 * (tw 258) := by
            rw [show (261 : ℤ) = 258 + 1 + 1 + 1 by norm_num, LapRnd118A.tw_double,
            LapRnd118A.tw_double, LapRnd118A.tw_double]; ring
          linarith
        have h4 : (tw 261) ≤ omegaMax := LapRnd118A.tw_le_omega (by norm_num)
        have h5 : (0 : ℝ) < (tw 970) := zpow_pos (by norm_num) _
        have h6 := (abs_add_le _ _).trans (add_le_add h1 hidx_bd)
        linarith
      obtain ⟨eSum', fSum', gSum', E', F', G', hinv', hzs'⟩ :=
        LapRnd118A.pushInv_step_big M hinv (by omega) hA0_nn hA0_1026
          (hxs_exact idx (by omega)).1 hsum_small (Or.inl hx_small) hX'_bd
      rw [hX_succ] at hinv'
      dsimp only
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨eSum', fSum', gSum', E', F', G', hinv', hzs' ?_⟩
      obtain ⟨zh, zm, zr, hzh, hzm, hzr⟩ := hzs
      exact ⟨zh, zm, zr, xz idx, hzh, hzm, hzr, (hxs_exact idx (by omega)).2⟩
  have htake_all : ls.take (L - 1) = ls := List.take_of_length_le (by simp [ls])
  obtain ⟨eU, fU, gU, EU, FU, GU, hinvU, zhU, zmU, zrU, hzhU, hzmU, hzrU⟩ :=
    hfold_unscaled (L - 1) le_rfl
  simp only [htake_all, Nat.sub_self] at hinvU hzhU hzmU hzrU
  have hX0_eq : Xz 0 = N := by
    dsimp only [Xz, xz]
    rw [show Finset.Ico 0 L = Finset.range L by ext x; simp]
    exact ha_sum
  rw [hX0_eq] at hinvU

  have hh_eq : out.h = (ls.foldl (fun (w : Float64Val × Float64Val × Float64Val) l =>
      JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2)
      (xs (L - 1), float64Zero, float64Zero)).1 := rfl
  have hm_eq : out.m = (ls.foldl (fun (w : Float64Val × Float64Val × Float64Val) l =>
      JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2)
      (xs (L - 1), float64Zero, float64Zero)).2.1 := rfl
  have hr_eq : out.r = (ls.foldl (fun (w : Float64Val × Float64Val × Float64Val) l =>
      JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2)
      (xs (L - 1), float64Zero, float64Zero)).2.2 := rfl

  have hN_le_A0 : |(N : ℝ)| ≤ A0 := by dsimp only [A0]; linarith [abs_nonneg (N : ℝ)]
  have hzh_bd : |(zhU : ℝ)| ≤ 3 * |(N : ℝ)| := by
    have h1 := LapRnd118A.pushInv_h_bd hinvU hA0_nn hN_le_A0
    rw [hzhU] at h1
    dsimp only [A0] at h1; linarith [abs_nonneg (N : ℝ)]
  have hzm_bd : |(zmU : ℝ)| ≤ 3 * |(N : ℝ)| := by
    have h1 := LapRnd118A.pushInv_m_bd hinvU hA0_nn
    rw [hzmU] at h1
    have hc : (801 / 100 : ℝ) * u * (201 / 100 : ℝ) ≤ 3 := by unfold u; norm_num
    calc |(zmU : ℝ)| ≤ (801 / 100 : ℝ) * u * A0 := h1
      _ = ((801 / 100 : ℝ) * u * (201 / 100 : ℝ)) * |(N : ℝ)| := by dsimp only [A0]; ring
      _ ≤ 3 * |(N : ℝ)| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hzr_bd : |(zrU : ℝ)| ≤ 3 * |(N : ℝ)| := by
    have h1 := LapRnd118A.pushInv_r_bd hinvU hA0_nn
    rw [hzrU] at h1
    have hc : (37 : ℝ) * u ^ 2 * (201 / 100 : ℝ) ≤ 3 := by unfold u; norm_num
    calc |(zrU : ℝ)| ≤ 37 * u ^ 2 * A0 := h1
      _ = ((37 : ℝ) * u ^ 2 * (201 / 100 : ℝ)) * |(N : ℝ)| := by dsimp only [A0]; ring
      _ ≤ 3 * |(N : ℝ)| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hscale_bd : ∀ {z : ℤ}, |(z : ℝ)| ≤ 3 * |(N : ℝ)| →
      |(z : ℝ)| * (2 : ℝ) ^ (g - s) ≤ (2 : ℝ) ^ (1023 : ℤ) ∧
      |(z : ℝ)| * (2 : ℝ) ^ (g - s - t) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    intro z hz
    have h3_19 : (3 : ℝ) * (2 : ℝ) ^ (19 : ℤ) * (2 : ℝ) ^ (900 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      calc (3 : ℝ) * (2 : ℝ) ^ (19 + 900 : ℤ)
          ≤ (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (919 : ℤ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (921 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    constructor
    · rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      calc |(z : ℝ)| * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-s))
          ≤ 3 * |(N : ℝ)| * ((2 : ℝ) ^ (19 : ℤ) * (2 : ℝ) ^ (-s)) := by
            apply mul_le_mul hz _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hg_hi) (by positivity)
        _ = 3 * (2 : ℝ) ^ (19 : ℤ) * (|(N : ℝ)| * (2 : ℝ) ^ (-s)) := by ring
        _ ≤ 3 * (2 : ℝ) ^ (19 : ℤ) * (2 : ℝ) ^ (900 : ℤ) :=
            mul_le_mul_of_nonneg_left hNs (by positivity)
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) := h3_19
    · rw [show g - s - t = g + -(s + t) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      calc |(z : ℝ)| * ((2 : ℝ) ^ g * (2 : ℝ) ^ (-(s + t)))
          ≤ 3 * |(N : ℝ)| * ((2 : ℝ) ^ (19 : ℤ) * (2 : ℝ) ^ (-(s + t))) := by
            apply mul_le_mul hz _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hg_hi) (by positivity)
        _ = 3 * (2 : ℝ) ^ (19 : ℤ) * (|(N : ℝ)| * (2 : ℝ) ^ (-(s + t))) := by ring
        _ ≤ 3 * (2 : ℝ) ^ (19 : ℤ) * (2 : ℝ) ^ (900 : ℤ) :=
            mul_le_mul_of_nonneg_left hNst (by positivity)
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) := h3_19
  set α : ℝ := sg * (2 : ℝ) ^ (g - s - t)
  have hα_abs : |α| = (2 : ℝ) ^ (g - s - t) := by
    dsimp only [α]
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    rcases hsg with rfl | rfl <;> norm_num
  have hZ_eq : α * (N : ℝ) = Z := by
    dsimp only [α]
    rw [hZ]
    rw [show g - s - t = g + -(s + t) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hα_A0_le : |α| * A0 ≤ A := by
    have : |α| * A0 = (201 / 100 : ℝ) * |Z| := by
      dsimp only [A0]
      rw [← hZ_eq, abs_mul α]; ring
    rw [hA]
    linarith [abs_nonneg c1.val, abs_nonneg c2.val]
  have hA_nn : 0 ≤ A := by rw [hA]; positivity
  have hc1O := LapRnd118A.abs_val_le_omega hc1_fin
  have hc2O := LapRnd118A.abs_val_le_omega hc2_fin
  have hZle : |Z| ≤ 2 := by rw [hZ]; exact hZ2
  have hA_hi : A ≤ (tw 1026) := by
    have h1 : (tw 1026) = 4 * (tw 1024) := by
      rw [show (1026 : ℤ) = 1024 + 1 + 1 by norm_num, LapRnd118A.tw_double, LapRnd118A.tw_double]; ring
    have h2 := LapRnd118A.omega_split
    have h3 : (0 : ℝ) ≤ (tw 970) := LapRnd118A.tw_nn _
    have h4 : (16 : ℝ) ≤ (tw 1024) := by
      have : (2 : ℝ) ^ (4 : ℤ) ≤ (tw 1024) := LapRnd118A.tw_le (by norm_num)
      norm_num only at this ⊢
      exact this
    rw [hA]; linarith
  let scale : Float64Val → Float64Val := fun x => M.mul_rn (M.mul_rn x sc1) sc2
  have hsh := scale_exact_of_int M out.h zhU sg g s t
    (hh_eq ▸ hinvU.h_fin) (hh_eq ▸ hzhU) hsg hg_lo hg_hi hs_lo hs_hi ht_lo ht_hi
    (hscale_bd hzh_bd).1 (hscale_bd hzh_bd).2
  have hsm := scale_exact_of_int M out.m zmU sg g s t
    (hm_eq ▸ hinvU.m_fin) (hm_eq ▸ hzmU) hsg hg_lo hg_hi hs_lo hs_hi ht_lo ht_hi
    (hscale_bd hzm_bd).1 (hscale_bd hzm_bd).2
  have hsr := scale_exact_of_int M out.r zrU sg g s t
    (hr_eq ▸ hinvU.r_fin) (hr_eq ▸ hzrU) hsg hg_lo hg_hi hs_lo hs_hi ht_lo ht_hi
    (hscale_bd hzr_bd).1 (hscale_bd hzr_bd).2

  have hinvS : PushInv A (L - 1) (scale out.h) (scale out.m) (scale out.r)
      Z (α * eU) (α * fU) (α * gU) (|α| * EU) (|α| * FU) (|α| * GU) :=
    { hi_le := by omega
      h_fin := hsh.1
      m_fin := hsm.1
      r_fin := hsr.1
      h_eq := by
        have h1 : (scale out.h).val = α * out.h.val := by
          rw [show (scale out.h).val = (zhU : ℝ) * α from hsh.2, ← hzhU, ← hh_eq]; ring
        rw [h1, ← hZ_eq, hh_eq]; linear_combination α * hinvU.h_eq
      m_eq := by
        have h1 : (scale out.m).val = α * out.m.val := by
          rw [show (scale out.m).val = (zmU : ℝ) * α from hsm.2, ← hzmU, ← hm_eq]; ring
        rw [h1, hm_eq]; linear_combination α * hinvU.m_eq
      r_eq := by
        have h1 : (scale out.r).val = α * out.r.val := by
          rw [show (scale out.r).val = (zrU : ℝ) * α from hsr.2, ← hzrU, ← hr_eq]; ring
        rw [h1, hr_eq]; linear_combination α * hinvU.r_eq
      e_abs := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hinvU.e_abs (abs_nonneg _)
      f_abs := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hinvU.f_abs (abs_nonneg _)
      g_abs := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hinvU.g_abs (abs_nonneg _)
      E_bd := by
        calc |α| * EU ≤ |α| * (((L - 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A0) :=
              mul_le_mul_of_nonneg_left hinvU.E_bd (abs_nonneg _)
          _ = ((L - 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * (|α| * A0) := by ring
          _ ≤ ((L - 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A :=
              mul_le_mul_of_nonneg_left hα_A0_le (by unfold u; positivity)
      F_bd := by
        calc |α| * FU ≤ |α| * ((((L - 1) * (L - 1 + 1) : ℕ) : ℝ) / 2 * u ^ 2 *
                (1 + (2 : ℝ) ^ (-47 : ℤ)) * A0) :=
              mul_le_mul_of_nonneg_left hinvU.F_bd (abs_nonneg _)
          _ = (((L - 1) * (L - 1 + 1) : ℕ) : ℝ) / 2 * u ^ 2 *
                (1 + (2 : ℝ) ^ (-47 : ℤ)) * (|α| * A0) := by ring
          _ ≤ (((L - 1) * (L - 1 + 1) : ℕ) : ℝ) / 2 * u ^ 2 *
                (1 + (2 : ℝ) ^ (-47 : ℤ)) * A :=
              mul_le_mul_of_nonneg_left hα_A0_le (by unfold u; positivity)
      G_bd := by
        calc |α| * GU ≤ |α| * ((((L - 1) * (L - 1 + 1) * (L - 1 + 2) : ℕ) : ℝ) / 6 * u ^ 3 *
                (1 + (2 : ℝ) ^ (-46 : ℤ)) * A0) :=
              mul_le_mul_of_nonneg_left hinvU.G_bd (abs_nonneg _)
          _ = (((L - 1) * (L - 1 + 1) * (L - 1 + 2) : ℕ) : ℝ) / 6 * u ^ 3 *
                (1 + (2 : ℝ) ^ (-46 : ℤ)) * (|α| * A0) := by ring
          _ ≤ (((L - 1) * (L - 1 + 1) * (L - 1 + 2) : ℕ) : ℝ) / 6 * u ^ 3 *
                (1 + (2 : ℝ) ^ (-46 : ℤ)) * A :=
              mul_le_mul_of_nonneg_left hα_A0_le (by unfold u; positivity) }

  have h969 : (tw 970) = 2 * (tw 969) := by
    rw [show (970 : ℤ) = 969 + 1 by norm_num, LapRnd118A.tw_double]
  have h969_big : (64 : ℝ) ≤ (tw 969) := by
    have : (2 : ℝ) ^ (6 : ℤ) ≤ (tw 969) := LapRnd118A.tw_le (by norm_num)
    norm_num only at this ⊢
    exact this
  have h940 : (64 : ℝ) ≤ tw 940 := by
    have : (2 : ℝ) ^ (6 : ℤ) ≤ tw 940 := LapRnd118A.tw_le (by norm_num)
    norm_num only at this
    exact this
  have hZc1_bd : |Z + c1.val| ≤ A := by
    calc |Z + c1.val| ≤ |Z| + |c1.val| := abs_add_le _ _
      _ ≤ A := by rw [hA]; linarith [abs_nonneg Z, abs_nonneg c2.val]
  have hZc1c2_bd : |Z + c1.val + c2.val| ≤ A := by
    calc |Z + c1.val + c2.val| ≤ |Z + c1.val| + |c2.val| := abs_add_le _ _
      _ ≤ |Z| + |c1.val| + |c2.val| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ A := by rw [hA]; linarith [abs_nonneg Z]
  have hsh_small : |(scale out.h).val| ≤ 8 := by
    have h1 : (scale out.h).val = α * (zhU : ℝ) := by
      rw [show (scale out.h).val = (zhU : ℝ) * α from hsh.2]; ring
    have h2 := LapRnd118A.pushInv_h_bd hinvU hA0_nn hN_le_A0
    rw [hzhU] at h2
    have h3 : |α| * A0 = (201 / 100 : ℝ) * |Z| := by
      dsimp only [A0]
      rw [← hZ_eq, abs_mul α]; ring
    rw [h1, abs_mul]
    calc |α| * |(zhU : ℝ)| ≤ |α| * ((101 / 100 : ℝ) * A0) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = (101 / 100 : ℝ) * (|α| * A0) := by ring
      _ ≤ 8 := by rw [h3]; linarith
  have hsh_969 : |(scale out.h).val| ≤ (tw 969) := hsh_small.trans (by linarith)
  have hsum1 : |(scale out.h).val + c1.val| < omegaMax + (tw 970) := by
    have := abs_add_le (scale out.h).val c1.val
    linarith
  obtain ⟨e1, f1, g1, E1, F1, G1, hinv1, _⟩ :=
    LapRnd118A.pushInv_step_big M hinvS (by omega) hA_nn hA_hi hc1_fin hsum1
      (Or.inr (Or.inl hsh_969)) hZc1_bd
  set w1 := JoinSec5B.pushTriple M c1 (scale out.h) (scale out.m) (scale out.r) with hw1
  have hw1c : |w1.1.val - c1.val| ≤ 16 := by
    have hv : w1.1.val = M.rn ((scale out.h).val + c1.val) :=
      (LapRnd118A.sumExact_big M hsh.1 hc1_fin hsum1 (Or.inr (Or.inl hsh_969))).2.2.1
    have hn := M.rn_nearest ((scale out.h).val + c1.val) c1.val (LapRnd118A.isUnb_val hc1_fin)
    rw [← hv] at hn
    have h2 : c1.val - ((scale out.h).val + c1.val) = -(scale out.h).val := by ring
    rw [h2, abs_neg] at hn
    have h3 : w1.1.val - c1.val = (w1.1.val - ((scale out.h).val + c1.val)) + (scale out.h).val := by ring
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith)
  have hsum2 : |w1.1.val + c2.val| < omegaMax + (tw 970) := by
    have h1 : w1.1.val + c2.val = (c1.val + c2.val) + (w1.1.val - c1.val) := by ring
    have h2 := abs_add_le (c1.val + c2.val) (w1.1.val - c1.val)
    rw [h1]; linarith
  have hside2 : |c2.val| ≤ (tw 1000) ∨ |w1.1.val| ≤ (tw 969) ∨
      |w1.1.val| + |c2.val| < omegaMax + (tw 970) := by
    rcases hcside with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inr ?_)
      have h1 : |w1.1.val| ≤ |c1.val| + 16 := by
        have := abs_add_le c1.val (w1.1.val - c1.val)
        rw [add_sub_cancel] at this
        linarith
      linarith
  obtain ⟨e2, f2, g2, E2, F2, G2, hinv2, _⟩ :=
    LapRnd118A.pushInv_step_big M hinv1 (by omega) hA_nn hA_hi hc2_fin hsum2 hside2 hZc1c2_bd
  set w2 := JoinSec5B.pushTriple M c2 w1.1 w1.2.1 w1.2.2 with hw2
  have hXfin : |Z + c1.val + c2.val| ≤ omegaMax + tw 970 - tw 940 + 16 := by
    have h1 : Z + c1.val + c2.val = Z + (c1.val + c2.val) := by ring
    have h2 := abs_add_le Z (c1.val + c2.val)
    rw [h1]; linarith

  have hg2_bd : |g2| ≤ 121 * u ^ 3 * A := by
    have hk : L - 1 + 1 + 1 ≤ 8 := by omega
    have hprod_nat : (L - 1 + 1 + 1) * (L - 1 + 1 + 1 + 1) * (L - 1 + 1 + 1 + 2) ≤ 720 :=
      calc (L - 1 + 1 + 1) * (L - 1 + 1 + 1 + 1) * (L - 1 + 1 + 1 + 2)
          ≤ 8 * 9 * 10 := Nat.mul_le_mul (Nat.mul_le_mul hk (by omega)) (by omega)
        _ = 720 := rfl
    have hnat : (((L - 1 + 1 + 1) * (L - 1 + 1 + 1 + 1) * (L - 1 + 1 + 1 + 2) : ℕ) : ℝ) / 6 ≤ 120 := by
      have hr : (((L - 1 + 1 + 1) * (L - 1 + 1 + 1 + 1) * (L - 1 + 1 + 1 + 2) : ℕ) : ℝ) ≤ 720 := by
        exact_mod_cast hprod_nat
      linarith
    have hc : 120 * (1 + (2 : ℝ) ^ (-46 : ℤ)) ≤ 121 := by norm_num
    have hpos : 0 ≤ u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by unfold u; positivity
    have hG2 : G2 ≤ 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by
      exact hinv2.G_bd.trans (by
        calc (((L - 1 + 1 + 1) * (L - 1 + 1 + 1 + 1) * (L - 1 + 1 + 1 + 2) : ℕ) : ℝ) / 6 *
              u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A
            = ((((L - 1 + 1 + 1) * (L - 1 + 1 + 1 + 1) * (L - 1 + 1 + 1 + 2) : ℕ) : ℝ) / 6) *
              (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) := by ring
          _ ≤ 120 * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) := mul_le_mul_of_nonneg_right hnat hpos
          _ = 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by ring)
    have hG2' : 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A ≤ 121 * u ^ 3 * A := by
      have hp : 0 ≤ u ^ 3 * A := by unfold u; positivity
      calc 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A
          = (120 * (1 + (2 : ℝ) ^ (-46 : ℤ))) * (u ^ 3 * A) := by ring
        _ ≤ 121 * (u ^ 3 * A) := mul_le_mul_of_nonneg_right hc hp
        _ = 121 * u ^ 3 * A := by ring
    exact hinv2.g_abs.trans (hG2.trans hG2')
  have hsum_w2 : w2.1.val + w2.2.1.val + w2.2.2.val = (Z + c1.val + c2.val) - g2 := by
    linarith [hinv2.h_eq, hinv2.m_eq, hinv2.r_eq]
  exact LapRnd118A.finish_four_big M w2.1 w2.2.1 w2.2.2 hA_nn hA_hi hXfin
    hinv2.h_fin hinv2.m_fin hinv2.r_fin hsum_w2 hg2_bd
    (LapRnd118A.pushInv_h_bd hinv2 hA_nn hZc1c2_bd)
    (LapRnd118A.pushInv_m_bd hinv2 hA_nn)
    (LapRnd118A.pushInv_r_bd hinv2 hA_nn)

end NSOrbit.LapRnd118B
