import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd108Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit.Rnd109Main

private lemma exists_finite_of_isFin {x : Float64Val} (hx : x.IsFin) :
    ∃ v hv, x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact False.elim hx
  | negInf => exact False.elim hx
  | nan => exact False.elim hx

private lemma isFloat64_zpow_1023 : IsFloat64 ((2 : ℝ) ^ (1023 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)

private lemma pow2_1023_lt_omegaMax : (2 : ℝ) ^ (1023 : ℤ) < omegaMax := by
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

private lemma mul_pow2_1002_le_1023 {c : ℝ} (hc : c ≤ 8) :
    c * (2 : ℝ) ^ (1002 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
  calc c * (2 : ℝ) ^ (1002 : ℤ)
      ≤ (2 : ℝ) ^ (3 : ℤ) * (2 : ℝ) ^ (1002 : ℤ) :=
        mul_le_mul_of_nonneg_right (hc.trans (by norm_num)) (zpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (1005 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  obtain ⟨m, e, hm, he, hval⟩ := hx
  refine ⟨-m, e, ?_, he, ?_⟩
  · simpa using hm
  · rw [hval]; push_cast; ring

private lemma roundRNVal_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have hrn : M.rn x = x := (rnd_01 M).1.2.2.1 x hx.1
  simp only [roundRNVal, hrn, dif_pos hx.2]

private lemma roundRNVal_isFin_of_le (M : ArithModel) {x b : ℝ}
    (hb : IsFloat64 b) (hx : |x| ≤ b) :
    ∃ y hy, roundRNVal M.rn M.rn_mem x = .finite y hy ∧ y = M.rn x ∧ |y| ≤ b := by
  have hmono := (rnd_01 M).1.1
  have hrn_id := (rnd_01 M).1.2.2.1
  have hb_hi : M.rn x ≤ b := by
    calc M.rn x ≤ M.rn b := hmono (le_of_abs_le hx)
      _ = b := hrn_id b hb.1
  have hb_lo : -b ≤ M.rn x := by
    calc -b = M.rn (-b) := (hrn_id (-b) (isFloat64Unbounded_neg hb.1)).symm
      _ ≤ M.rn x := hmono (neg_le_of_abs_le hx)
  have habs : |M.rn x| ≤ b := abs_le.mpr ⟨hb_lo, hb_hi⟩
  have hfin : |M.rn x| ≤ omegaMax := habs.trans (le_trans (le_abs_self b) hb.2)
  exact ⟨M.rn x, ⟨M.rn_mem x, hfin⟩, by simp [roundRNVal, hfin], rfl, habs⟩

private lemma isFloat64_int_of_ge_pow52 {x : ℝ} (hx : IsFloat64Unbounded x)
    (hge : (2 : ℝ) ^ (52 : ℤ) ≤ |x|) : ∃ n : ℤ, x = (n : ℝ) := by
  obtain ⟨m, e, hm, _, rfl⟩ := hx
  by_cases he : 0 ≤ e
  · refine ⟨m * (2 : ℤ) ^ e.toNat, ?_⟩
    push_cast
    congr 1
    rw [← zpow_natCast (2 : ℝ) e.toNat, Int.toNat_of_nonneg he]
  · exfalso
    have he' : e ≤ -1 := by omega
    have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
        exact_mod_cast (show |m| < (2 : ℤ) ^ 53 by omega)
      rw [Int.cast_abs] at this
      exact this.trans_eq (by norm_num)
    have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he'
    have hlt : |(m : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (52 : ℤ) := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      calc |(m : ℝ)| * (2 : ℝ) ^ e
          ≤ |(m : ℝ)| * (2 : ℝ) ^ (-1 : ℤ) := mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) :=
            mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
        _ = (2 : ℝ) ^ (52 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith

private lemma rn_int_is_int (M : ArithModel) (z : ℤ) : ∃ w : ℤ, M.rn (z : ℝ) = (w : ℝ) := by
  by_cases hsmall : |z| ≤ (2 : ℤ) ^ 53 - 1
  · have hzf : IsFloat64 (z : ℝ) := by
      simpa using isFloat64_dyadic z 0 hsmall (by norm_num) (by norm_num)
    exact ⟨z, (rnd_01 M).1.2.2.1 (z : ℝ) hzf.1⟩
  · have hge_int : (2 : ℤ) ^ 52 ≤ |z| := by omega
    have hge : (2 : ℝ) ^ (52 : ℤ) ≤ |(z : ℝ)| := by
      have : (((2 : ℤ) ^ 52 : ℤ) : ℝ) ≤ ((|z| : ℤ) : ℝ) := by exact_mod_cast hge_int
      rw [Int.cast_abs] at this
      rwa [show (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num] at this
    have hp52 : IsFloat64 ((2 : ℝ) ^ (52 : ℤ)) :=
      RoundingBallsAux.isFloat64_zpow 52 (by norm_num) (by norm_num)
    have hrn_ge : (2 : ℝ) ^ (52 : ℤ) ≤ |M.rn (z : ℝ)| := by
      rcases le_or_gt 0 (z : ℝ) with hz0 | hz0
      · rw [abs_of_nonneg hz0] at hge
        have : (2 : ℝ) ^ (52 : ℤ) ≤ M.rn (z : ℝ) := by
          calc (2 : ℝ) ^ (52 : ℤ) = M.rn ((2 : ℝ) ^ (52 : ℤ)) :=
                ((rnd_01 M).1.2.2.1 _ hp52.1).symm
            _ ≤ M.rn (z : ℝ) := (rnd_01 M).1.1 hge
        exact this.trans (le_abs_self _)
      · rw [abs_of_neg hz0] at hge
        have : M.rn (z : ℝ) ≤ -(2 : ℝ) ^ (52 : ℤ) := by
          calc M.rn (z : ℝ) ≤ M.rn (-((2 : ℝ) ^ (52 : ℤ))) := (rnd_01 M).1.1 (by linarith)
            _ = -((2 : ℝ) ^ (52 : ℤ)) := (rnd_01 M).1.2.2.1 _ (isFloat64Unbounded_neg hp52.1)
        have hneg : (2 : ℝ) ^ (52 : ℤ) ≤ -M.rn (z : ℝ) := by linarith
        exact hneg.trans (neg_le_abs _)
    exact isFloat64_int_of_ge_pow52 (M.rn_mem (z : ℝ)) hrn_ge

private lemma isFloat64_mul_signed_zpow {x sg : ℝ} {k : ℤ}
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

private lemma scale_exact_of_int (M : ArithModel) (x : Float64Val) (z : ℤ)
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

private lemma nDigits_bounds_109 (P : ModuliPlan) (hT : P.Tests) (hbits : 48 ≤ P.bits) :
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

private lemma geom_sum_pow38 (k : ℕ) :
    (∑ l ∈ Finset.range k, (2 : ℝ) ^ (38 * l)) * ((2 : ℝ) ^ (38 : ℕ) - 1) =
      (2 : ℝ) ^ (38 * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpow : (2 : ℝ) ^ (38 * (k + 1)) = (2 : ℝ) ^ (38 * k) * (2 : ℝ) ^ (38 : ℕ) := by
      rw [Nat.mul_succ, pow_add]
    rw [hpow]; ring

private lemma partial_sum_bound (L : ℕ) (az : ℕ → ℤ) (N : ℤ)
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

structure PushInv (A : ℝ) (i : ℕ) (h m r : Float64Val) (X eSum fSum gSum E F G : ℝ) : Prop where
  hi_le : i ≤ 8
  h_fin : h.IsFin
  m_fin : m.IsFin
  r_fin : r.IsFin
  h_eq : h.val + eSum = X
  m_eq : m.val + fSum = eSum
  r_eq : r.val + gSum = fSum
  e_abs : |eSum| ≤ E
  f_abs : |fSum| ≤ F
  g_abs : |gSum| ≤ G
  E_bd : E ≤ (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A
  F_bd : F ≤ ((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A
  G_bd : G ≤ ((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A

private lemma pushInv_h_bd {A : ℝ} {i : ℕ} {h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G) (hA : 0 ≤ A) (hX : |X| ≤ A) :
    |h.val| ≤ (101 / 100 : ℝ) * A := by
  have h1 : |h.val| ≤ |X| + |eSum| := by
    have : h.val = X - eSum := by linarith [hinv.h_eq]
    rw [this]; exact abs_sub _ _
  have hE_le : E ≤ (1 / 100 : ℝ) * A := by
    have hi : (i : ℝ) ≤ 8 := by exact_mod_cast hinv.hi_le
    have hc : (8 : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hcoeff : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ 1 / 100 := by
      have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by unfold u; norm_num
      calc (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))
          = (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := by ring
        _ ≤ 8 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
        _ = 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc
    exact hinv.E_bd.trans (mul_le_mul_of_nonneg_right hcoeff hA)
  linarith [hinv.e_abs]

private lemma pushInv_m_bd {A : ℝ} {i : ℕ} {h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G) (hA : 0 ≤ A) :
    |m.val| ≤ (801 / 100 : ℝ) * u * A := by
  have hi : (i : ℝ) ≤ 8 := by exact_mod_cast hinv.hi_le
  have h1 : |m.val| ≤ |eSum| + |fSum| := by
    have : m.val = eSum - fSum := by linarith [hinv.m_eq]
    rw [this]; exact abs_sub _ _
  have hE1 : E ≤ 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by unfold u; positivity
    exact hinv.E_bd.trans (by
      calc (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A
          = (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) := by ring
        _ ≤ 8 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) := mul_le_mul_of_nonneg_right hi hpos
        _ = 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by ring)
  have hF1 : F ≤ 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by
    have hnat : ((i * (i + 1) : ℕ) : ℝ) / 2 ≤ 36 := by
      have : i * (i + 1) ≤ 72 := by nlinarith [hinv.hi_le]
      have hr : ((i * (i + 1) : ℕ) : ℝ) ≤ 72 := by exact_mod_cast this
      linarith
    have hpos : 0 ≤ u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by unfold u; positivity
    exact hinv.F_bd.trans (by
      calc ((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A
          = (((i * (i + 1) : ℕ) : ℝ) / 2) * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := by ring
        _ ≤ 36 * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by ring)
  have hc : 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) + 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) ≤
      (801 / 100 : ℝ) * u := by unfold u; norm_num
  have hEF : E + F ≤ (801 / 100 : ℝ) * u * A := by
    calc E + F ≤ (8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) + 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) * A := by
          linarith
      _ ≤ ((801 / 100 : ℝ) * u) * A := mul_le_mul_of_nonneg_right hc hA
      _ = (801 / 100 : ℝ) * u * A := by ring
  linarith [hinv.e_abs, hinv.f_abs]

private lemma pushInv_r_bd {A : ℝ} {i : ℕ} {h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G) (hA : 0 ≤ A) :
    |r.val| ≤ 37 * u ^ 2 * A := by
  have h1 : |r.val| ≤ |fSum| + |gSum| := by
    have : r.val = fSum - gSum := by linarith [hinv.r_eq]
    rw [this]; exact abs_sub _ _
  have hF1 : F ≤ 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by
    have hnat : ((i * (i + 1) : ℕ) : ℝ) / 2 ≤ 36 := by
      have : i * (i + 1) ≤ 72 := by nlinarith [hinv.hi_le]
      have hr : ((i * (i + 1) : ℕ) : ℝ) ≤ 72 := by exact_mod_cast this
      linarith
    have hpos : 0 ≤ u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by unfold u; positivity
    exact hinv.F_bd.trans (by
      calc ((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A
          = (((i * (i + 1) : ℕ) : ℝ) / 2) * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := by ring
        _ ≤ 36 * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by ring)
  have hG1 : G ≤ 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by
    have hnat : ((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 ≤ 120 := by
      have hi := hinv.hi_le
      have h1 : i * (i + 1) ≤ 72 := by nlinarith
      have : i * (i + 1) * (i + 2) ≤ 720 := by nlinarith
      have hr : ((i * (i + 1) * (i + 2) : ℕ) : ℝ) ≤ 720 := by exact_mod_cast this
      linarith
    have hpos : 0 ≤ u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by unfold u; positivity
    exact hinv.G_bd.trans (by
      calc ((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A
          = (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6) * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) := by ring
        _ ≤ 120 * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by ring)
  have hc : 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) ≤
      37 * u ^ 2 := by unfold u; norm_num
  have hFG : F + G ≤ 37 * u ^ 2 * A := by
    calc F + G ≤ (36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) * A := by
          linarith
      _ ≤ (37 * u ^ 2) * A := mul_le_mul_of_nonneg_right hc hA
      _ = 37 * u ^ 2 * A := by ring
  linarith [hinv.f_abs, hinv.g_abs]

private lemma pushInv_E_step {A E : ℝ} {i : ℕ} (hi_lt : i < 8) (hA_nn : 0 ≤ A)
    (hE_bd : E ≤ (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) :
    E + u * (A + E) ≤ ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have hu : 0 ≤ u := by unfold u; positivity
  have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by unfold u; norm_num
  have h7 : 7 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ (2 : ℝ) ^ (-49 : ℤ) := by unfold u; norm_num
  have hc : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ (2 : ℝ) ^ (-49 : ℤ) := by
    calc (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))
        = (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := by ring
      _ ≤ 7 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
      _ = 7 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by ring
      _ ≤ (2 : ℝ) ^ (-49 : ℤ) := h7
  have hmul : u * ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) ≤ u * (2 : ℝ) ^ (-49 : ℤ) :=
    mul_le_mul_of_nonneg_left hc hu
  have hcoeff : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) +
      u * (1 + (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) ≤
      ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by push_cast; linarith
  calc E + u * (A + E) = (1 + u) * E + u * A := by ring
    _ ≤ (1 + u) * ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) + u * A :=
        add_le_add (mul_le_mul_of_nonneg_left hE_bd (by linarith : 0 ≤ 1 + u)) le_rfl
    _ = ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) +
          u * (1 + (i : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) * A := by ring
    _ ≤ (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) * A :=
        mul_le_mul_of_nonneg_right hcoeff hA_nn
    _ = ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A := by ring

private lemma pushInv_F_step {A E' F : ℝ} {i : ℕ} (hi_lt : i < 8) (hA_nn : 0 ≤ A)
    (hE'_bd : E' ≤ ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A)
    (hF_bd : F ≤ ((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) :
    F + u * (E' + F) ≤ (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A := by
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have hu : 0 ≤ u := by unfold u; positivity
  have hstep2 : (1 + u) * F + u * E' ≤
      ((1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
        u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) * A := by
    have ha := mul_le_mul_of_nonneg_left hF_bd (by linarith : 0 ≤ 1 + u)
    have hb := mul_le_mul_of_nonneg_left hE'_bd hu
    calc (1 + u) * F + u * E'
        ≤ (1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) +
          u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A) := add_le_add ha hb
      _ = ((1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
          u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) * A := by ring
  have hc : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 2 * (2 : ℝ) ^ (-49 : ℤ) ≤
      2 * (2 : ℝ) ^ (-47 : ℤ) := by
    have h7 : 7 * u * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 2 * (2 : ℝ) ^ (-49 : ℤ) ≤
        2 * (2 : ℝ) ^ (-47 : ℤ) := by unfold u; norm_num
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by unfold u; norm_num
    have hmul : (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-47 : ℤ))) ≤
        7 * (u * (1 + (2 : ℝ) ^ (-47 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
    linarith
  have hpoly : (1 + u) * (((i * (i + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
      u * (((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))) ≤
      (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by
    have hfac : 0 ≤ ((i : ℝ) + 1) / 2 * u ^ 2 := by positivity
    have hdiff := mul_le_mul_of_nonneg_left hc hfac
    push_cast
    have hsub : (((i : ℝ) + 1) * ((i : ℝ) + 2)) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) -
        ((1 + u) * (((i : ℝ) * ((i : ℝ) + 1)) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) +
          u * (((i : ℝ) + 1) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)))) =
        ((i : ℝ) + 1) / 2 * u ^ 2 * (2 * (2 : ℝ) ^ (-47 : ℤ) -
          ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-47 : ℤ)) + 2 * (2 : ℝ) ^ (-49 : ℤ))) := by ring
    linarith
  calc F + u * (E' + F) = (1 + u) * F + u * E' := by ring
    _ ≤ _ := hstep2.trans (mul_le_mul_of_nonneg_right hpoly hA_nn)

private lemma pushInv_G_step {A F' G : ℝ} {i : ℕ} (hi_lt : i < 8) (hA_nn : 0 ≤ A)
    (hF'_bd : F' ≤ (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A)
    (hG_bd : G ≤ ((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) :
    G + u * (F' + G) ≤
      (((i + 1) * (i + 2) * (i + 3) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A := by
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
  have hu : 0 ≤ u := by unfold u; positivity
  have hstep2 : (1 + u) * G + u * F' ≤
      ((1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) +
        u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)))) * A := by
    have ha := mul_le_mul_of_nonneg_left hG_bd (by linarith : 0 ≤ 1 + u)
    have hb := mul_le_mul_of_nonneg_left hF'_bd hu
    calc (1 + u) * G + u * F'
        ≤ (1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A) +
          u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A) := add_le_add ha hb
      _ = ((1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) +
          u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)))) * A := by ring
  have hc : (i : ℝ) * u * (1 + (2 : ℝ) ^ (-46 : ℤ)) + 3 * (2 : ℝ) ^ (-47 : ℤ) ≤
      3 * (2 : ℝ) ^ (-46 : ℤ) := by
    have h7 : 7 * u * (1 + (2 : ℝ) ^ (-46 : ℤ)) + 3 * (2 : ℝ) ^ (-47 : ℤ) ≤
        3 * (2 : ℝ) ^ (-46 : ℤ) := by unfold u; norm_num
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by unfold u; norm_num
    have hmul : (i : ℝ) * (u * (1 + (2 : ℝ) ^ (-46 : ℤ))) ≤
        7 * (u * (1 + (2 : ℝ) ^ (-46 : ℤ))) := mul_le_mul_of_nonneg_right hi hpos
    linarith
  have hpoly : (1 + u) * (((i * (i + 1) * (i + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) +
      u * ((((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) ≤
      (((i + 1) * (i + 2) * (i + 3) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by
    have hfac : 0 ≤ ((i : ℝ) + 1) * ((i : ℝ) + 2) / 6 * u ^ 3 := by positivity
    have hdiff := mul_le_mul_of_nonneg_left hc hfac
    push_cast
    have hsub : (((i : ℝ) + 1) * ((i : ℝ) + 2) * ((i : ℝ) + 3)) / 6 * u ^ 3 *
          (1 + (2 : ℝ) ^ (-46 : ℤ)) -
        ((1 + u) * (((i : ℝ) * ((i : ℝ) + 1) * ((i : ℝ) + 2)) / 6 * u ^ 3 *
            (1 + (2 : ℝ) ^ (-46 : ℤ))) +
          u * ((((i : ℝ) + 1) * ((i : ℝ) + 2)) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)))) =
        ((i : ℝ) + 1) * ((i : ℝ) + 2) / 6 * u ^ 3 * (3 * (2 : ℝ) ^ (-46 : ℤ) -
          ((i : ℝ) * u * (1 + (2 : ℝ) ^ (-46 : ℤ)) + 3 * (2 : ℝ) ^ (-47 : ℤ))) := by ring
    linarith
  calc G + u * (F' + G) = (1 + u) * G + u * F' := by ring
    _ ≤ _ := hstep2.trans (mul_le_mul_of_nonneg_right hpoly hA_nn)

private lemma pushInv_EFG_small {A : ℝ} {j : ℕ} (hj : j ≤ 8) (hA_nn : 0 ≤ A) :
    ((j : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A ≤ (1 / 100 : ℝ) * A) ∧
    (((j * (j + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A ≤ (1 / 100 : ℝ) * A) ∧
    (((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) * A ≤ (1 / 100 : ℝ) * A) := by
  have hjr : (j : ℝ) ≤ 8 := by exact_mod_cast hj
  refine ⟨?_, ?_, ?_⟩
  · have hc : 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hpos : 0 ≤ u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by unfold u; norm_num
    exact mul_le_mul_of_nonneg_right (by
      calc (j : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ))
          = (j : ℝ) * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := by ring
        _ ≤ 8 * (u * (1 + (2 : ℝ) ^ (-49 : ℤ))) := mul_le_mul_of_nonneg_right hjr hpos
        _ = 8 * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc) hA_nn
  · have hnat : ((j * (j + 1) : ℕ) : ℝ) / 2 ≤ 36 := by
      have : j * (j + 1) ≤ 72 := by nlinarith
      have hr : ((j * (j + 1) : ℕ) : ℝ) ≤ 72 := by exact_mod_cast this
      linarith
    have hc : 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hpos : 0 ≤ u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by unfold u; positivity
    exact mul_le_mul_of_nonneg_right (by
      calc ((j * (j + 1) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))
          = (((j * (j + 1) : ℕ) : ℝ) / 2) * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) := by ring
        _ ≤ 36 * (u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ))) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 36 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc) hA_nn
  · have hnat : ((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6 ≤ 120 := by
      have h1 : j * (j + 1) ≤ 72 := by nlinarith
      have : j * (j + 1) * (j + 2) ≤ 720 := by nlinarith
      have hr : ((j * (j + 1) * (j + 2) : ℕ) : ℝ) ≤ 720 := by exact_mod_cast this
      linarith
    have hc : 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) ≤ 1 / 100 := by unfold u; norm_num
    have hpos : 0 ≤ u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by unfold u; positivity
    exact mul_le_mul_of_nonneg_right (by
      calc ((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))
          = (((j * (j + 1) * (j + 2) : ℕ) : ℝ) / 6) * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) := by ring
        _ ≤ 120 * (u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ))) := mul_le_mul_of_nonneg_right hnat hpos
        _ = 120 * u ^ 3 * (1 + (2 : ℝ) ^ (-46 : ℤ)) := by ring
        _ ≤ 1 / 100 := hc) hA_nn

private lemma sumExact_step_aux (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin)
    (hab : |a.val + b.val| ≤ (2 : ℝ) ^ (1023 : ℤ)) (hblt : |b.val| < omegaMax) :
    let p := sumExact M a b
    p.1.IsFin ∧ p.2.IsFin ∧ p.1.val = M.rn (a.val + b.val) ∧
    p.1.val + p.2.val = a.val + b.val ∧ |p.2.val| ≤ u * |a.val + b.val| := by
  obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin ha
  obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hb
  have hab' : |av + bv| ≤ (2 : ℝ) ^ (1023 : ℤ) := by rw [haeq, hbeq] at hab; exact hab
  have hblt' : |bv| < omegaMax := by rw [hbeq] at hblt; exact hblt
  obtain ⟨sv, hsv, hseq, hsrn, _⟩ := roundRNVal_isFin_of_le M isFloat64_zpow_1023 hab'
  have hs1 : (sumExact M a b).1 = .finite sv hsv := by
    change M.add_rn a b = _
    rw [haeq, hbeq, M.add_rn_eq]; dsimp only [ieeeAdd]; exact hseq
  have hefin : (sumExact M a b).2.IsFin :=
    ((rnd_04 M a b).1).2.2 av hav bv hbv sv hsv haeq hbeq hs1 hblt'
  obtain ⟨ev, hev, heeq⟩ := exists_finite_of_isFin hefin
  have hpair : sumExact M a b = (.finite sv hsv, .finite ev hev) := Prod.ext hs1 heeq
  obtain ⟨av', _, bv', _, haeq', hbeq', _, hsex, _⟩ :=
    ((rnd_04 M a b).1).2.1 sv hsv ev hev hpair
  have hav_eq : av' = av := by cases haeq'.symm.trans haeq; rfl
  have hbv_eq : bv' = bv := by cases hbeq'.symm.trans hbeq; rfl
  rw [hav_eq, hbv_eq] at hsex
  have hd_bd : |av + bv - M.rn (av + bv)| ≤ u * |av + bv| :=
    ((rnd_01 M).2.2.2.2 av bv hav.1 hbv.1).2.2.1
  refine ⟨by rw [hs1]; trivial, by rw [heeq]; trivial, ?_, ?_, ?_⟩
  · rw [hs1, haeq, hbeq]; exact hsrn
  · rw [hs1, heeq, haeq, hbeq]; exact hsex
  · rw [heeq, haeq, hbeq]; dsimp only [Float64Val.val]
    have : ev = av + bv - M.rn (av + bv) := by linarith
    rw [this]; exact hd_bd

private lemma pushInv_step (M : ArithModel) {A : ℝ} {i : ℕ}
    {x h m r : Float64Val} {X eSum fSum gSum E F G : ℝ}
    (hinv : PushInv A i h m r X eSum fSum gSum E F G)
    (hi_lt : i < 8) (hA_nn : 0 ≤ A) (hA_hi : A ≤ (2 : ℝ) ^ (1002 : ℤ))
    (hx_fin : x.IsFin) (hx_hi : |x.val| < omegaMax)
    (hX'_bd : |X + x.val| ≤ A) :
    let w := JoinSec5B.pushTriple M x h m r
    ∃ eSum' fSum' gSum' E' F' G' : ℝ,
      PushInv A (i + 1) w.1 w.2.1 w.2.2 (X + x.val) eSum' fSum' gSum' E' F' G' ∧
      ((∃ zh zm zr zx : ℤ, h.val = zh ∧ m.val = zm ∧ r.val = zr ∧ x.val = zx) →
        ∃ zh' zm' zr' : ℤ, w.1.val = zh' ∧ w.2.1.val = zm' ∧ w.2.2.val = zr') := by
  intro w
  have hu : 0 ≤ u := by unfold u; positivity
  have hE_le_A : E ≤ (1 / 100 : ℝ) * A := hinv.E_bd.trans (pushInv_EFG_small hinv.hi_le hA_nn).1
  have hF_le_A : F ≤ (1 / 100 : ℝ) * A := hinv.F_bd.trans (pushInv_EFG_small hinv.hi_le hA_nn).2.1
  have hG_le_A : G ≤ (1 / 100 : ℝ) * A := hinv.G_bd.trans (pushInv_EFG_small hinv.hi_le hA_nn).2.2

  have hsum_h_bd : |h.val + x.val| ≤ A + E := by
    have : h.val + x.val = (X + x.val) - eSum := by linarith [hinv.h_eq]
    rw [this]; exact (abs_sub _ _).trans (add_le_add hX'_bd hinv.e_abs)
  have hsum_h_1023 : |h.val + x.val| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    hsum_h_bd.trans ((by linarith : A + E ≤ 2 * A).trans
      ((by linarith : 2 * A ≤ 2 * (2 : ℝ) ^ (1002 : ℤ)).trans (mul_pow2_1002_le_1023 (by norm_num))))
  obtain ⟨hh1_fin, he_fin, hh1_rn, hh1_ex, he_bd_raw⟩ :=
    sumExact_step_aux M hinv.h_fin hx_fin hsum_h_1023 hx_hi
  set ev := (sumExact M h x).2.val
  have he_abs : |ev| ≤ u * (A + E) := he_bd_raw.trans (mul_le_mul_of_nonneg_left hsum_h_bd hu)
  set E' := E + u * (A + E)
  have hE'_eq : E' ≤ ((i + 1 : ℕ) : ℝ) * u * (1 + (2 : ℝ) ^ (-49 : ℤ)) * A :=
    pushInv_E_step hi_lt hA_nn hinv.E_bd
  have hE'_le_A : E' ≤ (1 / 100 : ℝ) * A :=
    hE'_eq.trans (pushInv_EFG_small (by omega : i + 1 ≤ 8) hA_nn).1
  have he_lt_om : |ev| < omegaMax := by
    have hE0 : 0 ≤ E := (abs_nonneg _).trans hinv.e_abs
    have h1 : |ev| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      (by linarith : |ev| ≤ E').trans ((by linarith : E' ≤ 1 * A).trans
        ((by linarith : 1 * A ≤ 1 * (2 : ℝ) ^ (1002 : ℤ)).trans (mul_pow2_1002_le_1023 (by norm_num))))
    exact lt_of_le_of_lt h1 pow2_1023_lt_omegaMax

  have hsum_m_bd : |m.val + ev| ≤ E' + F := by
    have : m.val + ev = (eSum + ev) - fSum := by linarith [hinv.m_eq]
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_add_le eSum ev, hinv.e_abs, he_abs, hinv.f_abs])
  have hsum_m_1023 : |m.val + ev| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    hsum_m_bd.trans ((by linarith : E' + F ≤ 1 * A).trans
      ((by linarith : 1 * A ≤ 1 * (2 : ℝ) ^ (1002 : ℤ)).trans (mul_pow2_1002_le_1023 (by norm_num))))
  obtain ⟨hm1_fin, hf_fin, hm1_rn, hm1_ex, hf_bd_raw⟩ :=
    sumExact_step_aux M hinv.m_fin he_fin hsum_m_1023 he_lt_om
  set fv := (sumExact M m (sumExact M h x).2).2.val
  have hf_abs : |fv| ≤ u * (E' + F) := hf_bd_raw.trans (mul_le_mul_of_nonneg_left hsum_m_bd hu)
  set F' := F + u * (E' + F)
  have hF'_bd : F' ≤ (((i + 1) * (i + 2) : ℕ) : ℝ) / 2 * u ^ 2 * (1 + (2 : ℝ) ^ (-47 : ℤ)) * A :=
    pushInv_F_step hi_lt hA_nn hE'_eq hinv.F_bd
  have hF'_le_A : F' ≤ (1 / 100 : ℝ) * A :=
    hF'_bd.trans (pushInv_EFG_small (by omega : i + 1 ≤ 8) hA_nn).2.1

  have hsum_r_bd : |r.val + fv| ≤ F' + G := by
    have : r.val + fv = (fSum + fv) - gSum := by linarith [hinv.r_eq]
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_add_le fSum fv, hinv.f_abs, hf_abs, hinv.g_abs])
  have hsum_r_1023 : |r.val + fv| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    hsum_r_bd.trans ((by linarith : F' + G ≤ 1 * A).trans
      ((by linarith : 1 * A ≤ 1 * (2 : ℝ) ^ (1002 : ℤ)).trans (mul_pow2_1002_le_1023 (by norm_num))))
  obtain ⟨rv, hrv, hreq⟩ := exists_finite_of_isFin hinv.r_fin
  obtain ⟨fv', hfv', hfeq⟩ := exists_finite_of_isFin hf_fin
  have hfv_eq : fv' = fv := by dsimp only [fv]; rw [hfeq]; rfl
  have hrv_eq : rv = r.val := by rw [hreq]; rfl
  obtain ⟨r1v, hr1v, hr1_eq, hr1_rn, _⟩ :=
    roundRNVal_isFin_of_le M isFloat64_zpow_1023 (x := rv + fv')
      (by rw [hrv_eq, hfv_eq]; exact hsum_r_1023)
  have hr'_eq : w.2.2 = .finite r1v hr1v := by
    change M.add_rn r (sumExact M m (sumExact M h x).2).2 = _
    rw [hreq, hfeq, M.add_rn_eq]; dsimp only [ieeeAdd]; exact hr1_eq
  have hr1_val_rn : w.2.2.val = M.rn (r.val + fv) := by
    rw [hr'_eq]; show r1v = M.rn (r.val + fv); rw [hr1_rn, hrv_eq, hfv_eq]
  set gv := r.val + fv - w.2.2.val
  have hg_abs : |gv| ≤ u * (F' + G) := by
    have hbd := ((rnd_01 M).2.2.2.2 rv fv' hrv.1 hfv'.1).2.2.1
    rw [hrv_eq, hfv_eq, ← hr1_val_rn] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hsum_r_bd hu)
  set G' := G + u * (F' + G)
  have hG'_bd : G' ≤ (((i + 1) * (i + 2) * (i + 3) : ℕ) : ℝ) / 6 * u ^ 3 *
      (1 + (2 : ℝ) ^ (-46 : ℤ)) * A :=
    pushInv_G_step hi_lt hA_nn hF'_bd hinv.G_bd
  have hw1_eq : w.1 = (sumExact M h x).1 := rfl
  have hw2_eq : w.2.1 = (sumExact M m (sumExact M h x).2).1 := rfl
  refine ⟨eSum + ev, fSum + fv, gSum + gv, E', F', G', ?_, ?_⟩
  · exact
      { hi_le := by omega
        h_fin := hw1_eq ▸ hh1_fin
        m_fin := hw2_eq ▸ hm1_fin
        r_fin := by rw [hr'_eq]; trivial
        h_eq := by rw [hw1_eq]; linarith [hh1_ex, hinv.h_eq]
        m_eq := by rw [hw2_eq]; linarith [hm1_ex, hinv.m_eq]
        r_eq := by dsimp only [gv]; linarith [hinv.r_eq]
        e_abs := (abs_add_le _ _).trans (by linarith [hinv.e_abs, he_abs])
        f_abs := (abs_add_le _ _).trans (by linarith [hinv.f_abs, hf_abs])
        g_abs := (abs_add_le _ _).trans (by linarith [hinv.g_abs, hg_abs])
        E_bd := hE'_eq
        F_bd := hF'_bd
        G_bd := hG'_bd }
  · rintro ⟨zh, zm, zr, zx, hh_z, hm_z, hr_z, hx_z⟩
    obtain ⟨zh', hzh'⟩ := rn_int_is_int M (zh + zx)
    have hh1_z : w.1.val = (zh' : ℝ) := by
      rw [hw1_eq, hh1_rn, hh_z, hx_z, ← Int.cast_add]; exact hzh'
    set ze : ℤ := zh + zx - zh'
    have hev_z : ev = (ze : ℝ) := by
      have hcz : (ze : ℝ) = (zh : ℝ) + (zx : ℝ) - (zh' : ℝ) := by
        dsimp only [ze]; rw [Int.cast_sub, Int.cast_add]
      linarith [hw1_eq ▸ hh1_z, hw1_eq ▸ hh1_ex, hh_z, hx_z, hcz]
    obtain ⟨zm', hzm'⟩ := rn_int_is_int M (zm + ze)
    have hm1_z : w.2.1.val = (zm' : ℝ) := by
      rw [hw2_eq, hm1_rn, hm_z, show (sumExact M h x).2.val = ev from rfl, hev_z, ← Int.cast_add]
      exact hzm'
    set zf : ℤ := zm + ze - zm'
    have hfv_z : fv = (zf : ℝ) := by
      have hcz : (zf : ℝ) = (zm : ℝ) + (ze : ℝ) - (zm' : ℝ) := by
        dsimp only [zf]; rw [Int.cast_sub, Int.cast_add]
      linarith [hw2_eq ▸ hm1_z, hw2_eq ▸ hm1_ex, hm_z, hev_z, hcz]
    obtain ⟨zr', hzr'⟩ := rn_int_is_int M (zr + zf)
    have hr1_z : w.2.2.val = (zr' : ℝ) := by
      rw [hr1_val_rn, hr_z, hfv_z, ← Int.cast_add]; exact hzr'
    exact ⟨zh', zm', zr', hh1_z, hm1_z, hr1_z⟩

private lemma finish_four_sumExact (M : ArithModel) (h m r : Float64Val)
    {A X g2 : ℝ} (hA_nn : 0 ≤ A) (hA_hi : A ≤ (2 : ℝ) ^ (1002 : ℤ))
    (hh_fin : h.IsFin) (hm_fin : m.IsFin) (hr_fin : r.IsFin)
    (hsum : h.val + m.val + r.val = X - g2)
    (hg2_bd : |g2| ≤ 121 * u ^ 3 * A)
    (hh_bd : |h.val| ≤ (101 / 100 : ℝ) * A)
    (hm_bd : |m.val| ≤ (801 / 100 : ℝ) * u * A)
    (hr_bd : |r.val| ≤ 37 * u ^ 2 * A) :
    let mt := sumExact M m r
    let ht := sumExact M h mt.1
    let lt := sumExact M ht.2 mt.2
    let o := sumExact M ht.1 lt.1
    o.1.IsFin ∧ o.2.IsFin ∧ lt.2.IsFin ∧
      |o.1.val + o.2.val + lt.2.val - X| ≤ 121 * u ^ 3 * A ∧
      |o.1.val + o.2.val - X| ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
      |o.2.val| ≤ u * |o.1.val| := by
  intro mt ht lt o
  have h1002_lt_om : A < omegaMax :=
    lt_of_le_of_lt (hA_hi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
      pow2_1023_lt_omegaMax
  have hsumExact_full : ∀ (a b : Float64Val), a.IsFin → b.IsFin →
      |a.val + b.val| ≤ (2 : ℝ) ^ (1023 : ℤ) → |b.val| < omegaMax →
      let p := sumExact M a b
      p.1.IsFin ∧ p.2.IsFin ∧ p.1.val = M.rn (a.val + b.val) ∧
      p.1.val + p.2.val = a.val + b.val ∧ |p.2.val| ≤ u * |p.1.val| ∧
      |p.2.val| ≤ u * |a.val + b.val| := by
    intro a b ha hb hab hblt
    obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin ha
    obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hb
    have hab' : |av + bv| ≤ (2 : ℝ) ^ (1023 : ℤ) := by rw [haeq, hbeq] at hab; exact hab
    have hblt' : |bv| < omegaMax := by rw [hbeq] at hblt; exact hblt
    obtain ⟨sv, hsv, hseq, hsrn, _⟩ := roundRNVal_isFin_of_le M isFloat64_zpow_1023 hab'
    have hs1 : (sumExact M a b).1 = .finite sv hsv := by
      change M.add_rn a b = _
      rw [haeq, hbeq, M.add_rn_eq]; dsimp only [ieeeAdd]; exact hseq
    have hefin : (sumExact M a b).2.IsFin :=
      ((rnd_04 M a b).1).2.2 av hav bv hbv sv hsv haeq hbeq hs1 hblt'
    obtain ⟨ev, hev, heeq⟩ := exists_finite_of_isFin hefin
    have hpair : sumExact M a b = (.finite sv hsv, .finite ev hev) := Prod.ext hs1 heeq
    obtain ⟨av', _, bv', _, haeq', hbeq', _, hsex, hebd⟩ :=
      ((rnd_04 M a b).1).2.1 sv hsv ev hev hpair
    have hav_eq : av' = av := by cases haeq'.symm.trans haeq; rfl
    have hbv_eq : bv' = bv := by cases hbeq'.symm.trans hbeq; rfl
    rw [hav_eq, hbv_eq] at hsex
    have hd_bd : |av + bv - M.rn (av + bv)| ≤ u * |av + bv| :=
      ((rnd_01 M).2.2.2.2 av bv hav.1 hbv.1).2.2.1
    refine ⟨by rw [hs1]; trivial, by rw [heeq]; trivial, ?_, ?_, ?_, ?_⟩
    · rw [hs1, haeq, hbeq]; exact hsrn
    · rw [hs1, heeq, haeq, hbeq]; exact hsex
    · rw [hs1, heeq]; exact hebd
    · rw [heeq, haeq, hbeq]; dsimp only [Float64Val.val]
      have : ev = av + bv - M.rn (av + bv) := by linarith
      rw [this]; exact hd_bd

  have hmt_sum_bd : |m.val + r.val| ≤ (802 / 100 : ℝ) * u * A := by
    have hc : (801 / 100 : ℝ) * u + 37 * u ^ 2 ≤ (802 / 100 : ℝ) * u := by unfold u; norm_num
    calc |m.val + r.val| ≤ |m.val| + |r.val| := abs_add_le _ _
      _ ≤ ((801 / 100 : ℝ) * u + 37 * u ^ 2) * A := by linarith [hm_bd, hr_bd]
      _ ≤ ((802 / 100 : ℝ) * u) * A := mul_le_mul_of_nonneg_right hc hA_nn
      _ = (802 / 100 : ℝ) * u * A := by ring
  have hmt_in_1023 : |m.val + r.val| ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    have hc : (802 / 100 : ℝ) * u ≤ 1 := by unfold u; norm_num
    calc |m.val + r.val| ≤ ((802 / 100 : ℝ) * u) * A := hmt_sum_bd
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hc hA_nn
      _ ≤ 1 * (2 : ℝ) ^ (1002 : ℤ) := mul_le_mul_of_nonneg_left hA_hi (by norm_num)
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) := mul_pow2_1002_le_1023 (by norm_num)
  have hr_lt_om : |r.val| < omegaMax := by
    have hc : 37 * u ^ 2 ≤ 1 := by unfold u; norm_num
    have h1 : |r.val| ≤ A :=
      hr_bd.trans ((mul_le_mul_of_nonneg_right hc hA_nn).trans_eq (one_mul A))
    exact lt_of_le_of_lt h1 h1002_lt_om
  obtain ⟨hmt1_fin, hmt2_fin, hmt1_rn, hmt_ex, hmt2_bd, _⟩ :=
    hsumExact_full m r hm_fin hr_fin hmt_in_1023 hr_lt_om
  have hm'_bd : |mt.1.val| ≤ (803 / 100 : ℝ) * u * A := by
    have hd : |m.val + r.val - mt.1.val| ≤ u * |m.val + r.val| := by
      rw [hmt1_rn]
      obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin hm_fin
      obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hr_fin
      rw [haeq, hbeq]
      exact ((rnd_01 M).2.2.2.2 av bv hav.1 hbv.1).2.2.1
    have htri : |mt.1.val| ≤ (1 + u) * |m.val + r.val| := by
      have h1 : |mt.1.val| ≤ |m.val + r.val| + |m.val + r.val - mt.1.val| := by
        have heq : mt.1.val = (m.val + r.val) - (m.val + r.val - mt.1.val) := by ring
        calc |mt.1.val| = |(m.val + r.val) - (m.val + r.val - mt.1.val)| := congrArg abs heq
          _ ≤ |m.val + r.val| + |m.val + r.val - mt.1.val| := abs_sub _ _
      linarith
    have hc : (1 + u) * ((802 / 100 : ℝ) * u) ≤ (803 / 100 : ℝ) * u := by unfold u; norm_num
    calc |mt.1.val| ≤ (1 + u) * ((802 / 100 : ℝ) * u * A) :=
          htri.trans (mul_le_mul_of_nonneg_left hmt_sum_bd (by unfold u; positivity))
      _ = ((1 + u) * ((802 / 100 : ℝ) * u)) * A := by ring
      _ ≤ ((803 / 100 : ℝ) * u) * A := mul_le_mul_of_nonneg_right hc hA_nn
      _ = (803 / 100 : ℝ) * u * A := by ring

  have hm'_le_A : |mt.1.val| ≤ A := by
    have hc : (803 / 100 : ℝ) * u ≤ 1 := by unfold u; norm_num
    exact hm'_bd.trans ((mul_le_mul_of_nonneg_right hc hA_nn).trans_eq (one_mul A))
  have hht_in_1023 : |h.val + mt.1.val| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    calc |h.val + mt.1.val| ≤ |h.val| + |mt.1.val| := abs_add_le _ _
      _ ≤ 3 * A := by linarith [hh_bd, hm'_le_A]
      _ ≤ 3 * (2 : ℝ) ^ (1002 : ℤ) := mul_le_mul_of_nonneg_left hA_hi (by norm_num)
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) := mul_pow2_1002_le_1023 (by norm_num)
  obtain ⟨hht1_fin, hht2_fin, hht1_rn, hht_ex, hht2_bd, _⟩ :=
    hsumExact_full h mt.1 hh_fin hmt1_fin hht_in_1023 (lt_of_le_of_lt hm'_le_A h1002_lt_om)
  have hh'_le_4A : |ht.1.val| ≤ 4 * A := by
    have hd : |h.val + mt.1.val - ht.1.val| ≤ u * |h.val + mt.1.val| := by
      rw [hht1_rn]
      obtain ⟨av, hav, haeq⟩ := exists_finite_of_isFin hh_fin
      obtain ⟨bv, hbv, hbeq⟩ := exists_finite_of_isFin hmt1_fin
      rw [haeq, hbeq]
      exact ((rnd_01 M).2.2.2.2 av bv hav.1 hbv.1).2.2.1
    have htri : |ht.1.val| ≤ (1 + u) * |h.val + mt.1.val| := by
      have h1 : |ht.1.val| ≤ |h.val + mt.1.val| + |h.val + mt.1.val - ht.1.val| := by
        have heq : ht.1.val = (h.val + mt.1.val) - (h.val + mt.1.val - ht.1.val) := by ring
        calc |ht.1.val| = |(h.val + mt.1.val) - (h.val + mt.1.val - ht.1.val)| := congrArg abs heq
          _ ≤ |h.val + mt.1.val| + |h.val + mt.1.val - ht.1.val| := abs_sub _ _
      linarith
    have hsum_hmt : |h.val + mt.1.val| ≤ 3 * A :=
      (abs_add_le _ _).trans (by linarith [hh_bd, hm'_le_A])
    have hu : (1 + u) * 3 ≤ 4 := by unfold u; norm_num
    calc |ht.1.val| ≤ (1 + u) * (3 * A) :=
          htri.trans (mul_le_mul_of_nonneg_left hsum_hmt (by unfold u; positivity))
      _ = ((1 + u) * 3) * A := by ring
      _ ≤ 4 * A := mul_le_mul_of_nonneg_right hu hA_nn

  have ht1_le_A : |mt.2.val| ≤ A := by
    have hc : u ≤ 1 := by unfold u; norm_num
    exact hmt2_bd.trans ((mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (by linarith [hm'_le_A]))
  have ht2_le_A : |ht.2.val| ≤ A := by
    have hc : 4 * u ≤ 1 := by unfold u; norm_num
    calc |ht.2.val| ≤ u * |ht.1.val| := hht2_bd
      _ ≤ u * (4 * A) := mul_le_mul_of_nonneg_left hh'_le_4A (by unfold u; positivity)
      _ = (4 * u) * A := by ring
      _ ≤ 1 * A := mul_le_mul_of_nonneg_right hc hA_nn
      _ = A := one_mul A
  have hlt_in_1023 : |ht.2.val + mt.2.val| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    calc |ht.2.val + mt.2.val| ≤ |ht.2.val| + |mt.2.val| := abs_add_le _ _
      _ ≤ 2 * A := by linarith
      _ ≤ 2 * (2 : ℝ) ^ (1002 : ℤ) := mul_le_mul_of_nonneg_left hA_hi (by norm_num)
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) := mul_pow2_1002_le_1023 (by norm_num)
  obtain ⟨hlt1_fin, hlt2_fin, _, hlt_ex, _, hlt2_bd⟩ :=
    hsumExact_full ht.2 mt.2 hht2_fin hmt2_fin hlt_in_1023 (lt_of_le_of_lt ht1_le_A h1002_lt_om)

  have hlo'_bd : |lt.1.val| ≤ (1 + u) * (|ht.2.val| + |mt.2.val|) := by
    have h1 : |lt.1.val| ≤ |ht.2.val + mt.2.val| + |lt.2.val| := by
      have heq : lt.1.val = (ht.2.val + mt.2.val) - lt.2.val := by linarith [hlt_ex]
      calc |lt.1.val| = |(ht.2.val + mt.2.val) - lt.2.val| := by rw [heq]
        _ ≤ |ht.2.val + mt.2.val| + |lt.2.val| := abs_sub _ _
    have h2 : |ht.2.val + mt.2.val| ≤ |ht.2.val| + |mt.2.val| := abs_add_le _ _
    have h3 : |lt.2.val| ≤ u * (|ht.2.val| + |mt.2.val|) :=
      hlt2_bd.trans (mul_le_mul_of_nonneg_left h2 (by unfold u; positivity))
    linarith
  have hlo'_le_3A : |lt.1.val| ≤ 3 * A := by
    have hu : (1 + u) * 2 ≤ 3 := by unfold u; norm_num
    calc |lt.1.val| ≤ (1 + u) * (2 * A) :=
          hlo'_bd.trans (mul_le_mul_of_nonneg_left (by linarith [ht1_le_A, ht2_le_A]) (by unfold u; positivity))
      _ = ((1 + u) * 2) * A := by ring
      _ ≤ 3 * A := mul_le_mul_of_nonneg_right hu hA_nn
  have ho_in_1023 : |ht.1.val + lt.1.val| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
    calc |ht.1.val + lt.1.val| ≤ |ht.1.val| + |lt.1.val| := abs_add_le _ _
      _ ≤ 7 * A := by linarith [hh'_le_4A, hlo'_le_3A]
      _ ≤ 7 * (2 : ℝ) ^ (1002 : ℤ) := mul_le_mul_of_nonneg_left hA_hi (by norm_num)
      _ ≤ (2 : ℝ) ^ (1023 : ℤ) := mul_pow2_1002_le_1023 (by norm_num)
  have hlo'_lt_om : |lt.1.val| < omegaMax :=
    lt_of_le_of_lt
      (hlo'_le_3A.trans ((mul_le_mul_of_nonneg_left hA_hi (by norm_num)).trans
        (mul_pow2_1002_le_1023 (by norm_num))))
      pow2_1023_lt_omegaMax
  obtain ⟨ho1_fin, ho2_fin, _, ho_ex, ho2_bd, _⟩ :=
    hsumExact_full ht.1 lt.1 hht1_fin hlt1_fin ho_in_1023 hlo'_lt_om
  have hexact3 : o.1.val + o.2.val + lt.2.val = h.val + m.val + r.val := by
    linarith [ho_ex, hlt_ex, hht_ex, hmt_ex]
  have hclaim1 : |o.1.val + o.2.val + lt.2.val - X| ≤ 121 * u ^ 3 * A := by
    have hdiff : o.1.val + o.2.val + lt.2.val - X = -g2 := by linarith [hexact3, hsum]
    rw [hdiff, abs_neg]; exact hg2_bd
  have ho3_bd : |lt.2.val| ≤ u ^ 2 * (|ht.1.val| + |mt.1.val|) := by
    have h1 : |lt.2.val| ≤ u * (|ht.2.val| + |mt.2.val|) :=
      hlt2_bd.trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by unfold u; positivity))
    have h2 : |ht.2.val| + |mt.2.val| ≤ u * (|ht.1.val| + |mt.1.val|) := by linarith [hht2_bd, hmt2_bd]
    exact h1.trans (by
      calc u * (|ht.2.val| + |mt.2.val|) ≤ u * (u * (|ht.1.val| + |mt.1.val|)) :=
            mul_le_mul_of_nonneg_left h2 (by unfold u; positivity)
        _ = u ^ 2 * (|ht.1.val| + |mt.1.val|) := by ring)
  have hclaim2 : |o.1.val + o.2.val - X| ≤
      (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A := by
    have hsplit : |o.1.val + o.2.val - X| ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := by
      have heq : o.1.val + o.2.val - X = (o.1.val + o.2.val + lt.2.val - X) - lt.2.val := by ring
      calc |o.1.val + o.2.val - X| = |(o.1.val + o.2.val + lt.2.val - X) - lt.2.val| := by rw [heq]
        _ ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := abs_sub _ _
    have hu2 : 0 ≤ u ^ 2 := by unfold u; positivity
    by_cases hcase : |mt.1.val| ≤ |ht.1.val| / 8
    · have ho3_h : |lt.2.val| ≤ (9 / 8 : ℝ) * u ^ 2 * |ht.1.val| := by
        calc |lt.2.val| ≤ u ^ 2 * (|ht.1.val| + |mt.1.val|) := ho3_bd
          _ ≤ u ^ 2 * ((9 / 8 : ℝ) * |ht.1.val|) := mul_le_mul_of_nonneg_left (by linarith) hu2
          _ = (9 / 8 : ℝ) * u ^ 2 * |ht.1.val| := by ring
      have hlo'_h : |lt.1.val| ≤ 2 * u * |ht.1.val| := by
        have h2 : |ht.2.val| + |mt.2.val| ≤ (9 / 8 : ℝ) * u * |ht.1.val| := by
          calc |ht.2.val| + |mt.2.val| ≤ u * (|ht.1.val| + |mt.1.val|) := by linarith [hht2_bd, hmt2_bd]
            _ ≤ u * ((9 / 8 : ℝ) * |ht.1.val|) := mul_le_mul_of_nonneg_left (by linarith) (by unfold u; positivity)
            _ = (9 / 8 : ℝ) * u * |ht.1.val| := by ring
        have hc : (1 + u) * ((9 / 8 : ℝ) * u) ≤ 2 * u := by unfold u; norm_num
        calc |lt.1.val| ≤ (1 + u) * (|ht.2.val| + |mt.2.val|) := hlo'_bd
          _ ≤ (1 + u) * ((9 / 8 : ℝ) * u * |ht.1.val|) := mul_le_mul_of_nonneg_left h2 (by unfold u; positivity)
          _ = ((1 + u) * ((9 / 8 : ℝ) * u)) * |ht.1.val| := by ring
          _ ≤ (2 * u) * |ht.1.val| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
          _ = 2 * u * |ht.1.val| := by ring
      have hhi_lo : (1 - 2 * u) * |ht.1.val| ≤ (1 + u) * |o.1.val| := by
        have h1 : |ht.1.val| - |lt.1.val| ≤ |ht.1.val + lt.1.val| := by
          have := abs_sub_abs_le_abs_sub ht.1.val (-lt.1.val)
          simpa using this
        have h2 : |ht.1.val + lt.1.val| ≤ |o.1.val| + |o.2.val| := by
          rw [← ho_ex]; exact abs_add_le _ _
        linarith [ho2_bd]
      have h98_le : (9 / 8 : ℝ) * |ht.1.val| ≤ (6 / 5 : ℝ) * |o.1.val| := by
        have hc : (9 / 8 : ℝ) * (1 + u) ≤ (6 / 5 : ℝ) * (1 - 2 * u) := by unfold u; norm_num
        have h1u : (0 : ℝ) < 1 + u := by unfold u; norm_num
        have hmul : (9 / 8 : ℝ) * (1 + u) * |ht.1.val| ≤ (6 / 5 : ℝ) * (1 + u) * |o.1.val| := by
          calc (9 / 8 : ℝ) * (1 + u) * |ht.1.val|
              ≤ (6 / 5 : ℝ) * (1 - 2 * u) * |ht.1.val| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
            _ = (6 / 5 : ℝ) * ((1 - 2 * u) * |ht.1.val|) := by ring
            _ ≤ (6 / 5 : ℝ) * ((1 + u) * |o.1.val|) := mul_le_mul_of_nonneg_left hhi_lo (by norm_num)
            _ = (6 / 5 : ℝ) * (1 + u) * |o.1.val| := by ring
        have : (1 + u) * ((9 / 8 : ℝ) * |ht.1.val|) ≤ (1 + u) * ((6 / 5 : ℝ) * |o.1.val|) := by linarith
        exact le_of_mul_le_mul_left this h1u
      have ho3_out : |lt.2.val| ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| := by
        calc |lt.2.val| ≤ u ^ 2 * ((9 / 8 : ℝ) * |ht.1.val|) := by linarith [ho3_h]
          _ ≤ u ^ 2 * ((6 / 5 : ℝ) * |o.1.val|) := mul_le_mul_of_nonneg_left h98_le hu2
          _ = (6 / 5 : ℝ) * u ^ 2 * |o.1.val| := by ring
      have h121 : 121 * u ^ 3 ≤ (2 : ℝ) ^ (-151 : ℤ) := by unfold u; norm_num
      have h121A : 121 * u ^ 3 * A ≤ (2 : ℝ) ^ (-151 : ℤ) * A := mul_le_mul_of_nonneg_right h121 hA_nn
      calc |o.1.val + o.2.val - X|
          ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := hsplit
        _ ≤ (2 : ℝ) ^ (-151 : ℤ) * A + (6 / 5 : ℝ) * u ^ 2 * |o.1.val| :=
            add_le_add (hclaim1.trans h121A) ho3_out
        _ = (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A := add_comm _ _
    · push Not at hcase
      have hsum_mh : |ht.1.val| + |mt.1.val| ≤ 73 * u * A := by
        have hc : (9 : ℝ) * ((803 / 100 : ℝ) * u) ≤ 73 * u := by unfold u; norm_num
        calc |ht.1.val| + |mt.1.val| ≤ 9 * |mt.1.val| := by linarith
          _ ≤ 9 * ((803 / 100 : ℝ) * u * A) := by linarith [hm'_bd]
          _ = (9 * ((803 / 100 : ℝ) * u)) * A := by ring
          _ ≤ (73 * u) * A := mul_le_mul_of_nonneg_right hc hA_nn
          _ = 73 * u * A := by ring
      have ho3_A : |lt.2.val| ≤ 73 * u ^ 3 * A := by
        calc |lt.2.val| ≤ u ^ 2 * (73 * u * A) := ho3_bd.trans (mul_le_mul_of_nonneg_left hsum_mh hu2)
          _ = 73 * u ^ 3 * A := by ring
      have h194 : 194 * u ^ 3 ≤ (2 : ℝ) ^ (-151 : ℤ) := by unfold u; norm_num
      have h194A : 194 * u ^ 3 * A ≤ (2 : ℝ) ^ (-151 : ℤ) * A := mul_le_mul_of_nonneg_right h194 hA_nn
      have hnonneg : 0 ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| := by positivity
      calc |o.1.val + o.2.val - X|
          ≤ |o.1.val + o.2.val + lt.2.val - X| + |lt.2.val| := hsplit
        _ ≤ 121 * u ^ 3 * A + 73 * u ^ 3 * A := add_le_add hclaim1 ho3_A
        _ = 194 * u ^ 3 * A := by ring
        _ ≤ (2 : ℝ) ^ (-151 : ℤ) * A := h194A
        _ ≤ (6 / 5 : ℝ) * u ^ 2 * |o.1.val| + (2 : ℝ) ^ (-151 : ℤ) * A := le_add_of_nonneg_left hnonneg
  exact ⟨ho1_fin, ho2_fin, hlt2_fin, hclaim1, hclaim2, ho2_bd⟩

end NSOrbit.Rnd109Main

namespace NSOrbit

theorem rnd_109 : RND_109 := by
  intro M Lb P S Sz N bound c1 c2 sg g s t hO hT hbits hN hS hcong hbound_fin hbound_le
    hsg hg_lo hg_hi hs_lo hs_hi ht_lo ht_hi hNs hNst hc1_fin hc2_fin hc1_le hc2_le
    sc1 sc2 out hnotfail Z A
  set L := P.nDigits
  obtain ⟨hLlo, hLhi, hPge, _, hPhi⟩ := Rnd109Main.nDigits_bounds_109 P hT hbits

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
            linarith [Rnd109Main.geom_sum_pow38 (L - 1)]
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
    obtain ⟨av, hav, haeq⟩ := Rnd109Main.exists_finite_of_isFin (ha_fin l hl).1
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
      exact Rnd109Main.roundRNVal_eq_self M hxf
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
  let Xz : ℕ → ℤ := fun l => ∑ l' ∈ Finset.Ico l L, xz l'
  have hXz_bd : ∀ l < L, |(Xz l : ℝ)| ≤ A0 := fun l hl =>
    Rnd109Main.partial_sum_bound L az N ha_sum ha_small l hl

  let ls : List ℕ := (List.range (L - 1)).reverse
  have hfold_unscaled : ∀ j ≤ L - 1,
      let w := (ls.take j).foldl
        (fun (w : Float64Val × Float64Val × Float64Val) l =>
          JoinSec5B.pushTriple M (xs l) w.1 w.2.1 w.2.2)
        (xs (L - 1), float64Zero, float64Zero)
      ∃ eSum fSum gSum E F G : ℝ,
        Rnd109Main.PushInv A0 j w.1 w.2.1 w.2.2 (Xz (L - 1 - j) : ℝ) eSum fSum gSum E F G ∧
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
      have hx_lt_om : |(xs idx).val| < omegaMax := by
        have h1 : |(xs idx).val| ≤ (2 : ℝ) ^ (1023 : ℤ) :=
          calc |(xs idx).val| ≤ 2 * A0 := hidx_bd
            _ ≤ 2 * (2 : ℝ) ^ (1002 : ℤ) := mul_le_mul_of_nonneg_left hA0_hi (by norm_num)
            _ ≤ (2 : ℝ) ^ (1023 : ℤ) := Rnd109Main.mul_pow2_1002_le_1023 (by norm_num)
        exact lt_of_le_of_lt h1 Rnd109Main.pow2_1023_lt_omegaMax
      have hX'_bd : |(Xz (L - 1 - j) : ℝ) + (xs idx).val| ≤ A0 := by
        rw [hX_succ]; exact hXz_bd (L - 1 - (j + 1)) (by omega)
      obtain ⟨eSum', fSum', gSum', E', F', G', hinv', hzs'⟩ :=
        Rnd109Main.pushInv_step M hinv (by omega) hA0_nn hA0_hi
          (hxs_exact idx (by omega)).1 hx_lt_om hX'_bd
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
    have h1 := Rnd109Main.pushInv_h_bd hinvU hA0_nn hN_le_A0
    rw [hzhU] at h1
    dsimp only [A0] at h1; linarith [abs_nonneg (N : ℝ)]
  have hzm_bd : |(zmU : ℝ)| ≤ 3 * |(N : ℝ)| := by
    have h1 := Rnd109Main.pushInv_m_bd hinvU hA0_nn
    rw [hzmU] at h1
    have hc : (801 / 100 : ℝ) * u * (201 / 100 : ℝ) ≤ 3 := by unfold u; norm_num
    calc |(zmU : ℝ)| ≤ (801 / 100 : ℝ) * u * A0 := h1
      _ = ((801 / 100 : ℝ) * u * (201 / 100 : ℝ)) * |(N : ℝ)| := by dsimp only [A0]; ring
      _ ≤ 3 * |(N : ℝ)| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hzr_bd : |(zrU : ℝ)| ≤ 3 * |(N : ℝ)| := by
    have h1 := Rnd109Main.pushInv_r_bd hinvU hA0_nn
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
    dsimp only [α, Z]
    rw [show g - s - t = g + -(s + t) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hα_A0_le : |α| * A0 ≤ A := by
    have : |α| * A0 = (201 / 100 : ℝ) * |Z| := by
      dsimp only [A0]
      rw [← hZ_eq, abs_mul α]; ring
    dsimp only [A]
    linarith [abs_nonneg c1.val, abs_nonneg c2.val]
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hA_hi : A ≤ (2 : ℝ) ^ (1002 : ℤ) := by
    have hsg_abs : |sg| = 1 := by rcases hsg with rfl | rfl <;> norm_num
    have hZ_bd : |Z| ≤ (2 : ℝ) ^ (919 : ℤ) := by
      dsimp only [Z]
      rw [abs_mul, abs_mul, abs_mul, hsg_abs, one_mul,
        abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
        abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      calc (2 : ℝ) ^ g * |(N : ℝ)| * (2 : ℝ) ^ (-(s + t))
          = (2 : ℝ) ^ g * (|(N : ℝ)| * (2 : ℝ) ^ (-(s + t))) := by ring
        _ ≤ (2 : ℝ) ^ (19 : ℤ) * (2 : ℝ) ^ (900 : ℤ) :=
            mul_le_mul (zpow_le_zpow_right₀ (by norm_num) hg_hi) hNst (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (919 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h1 : (201 / 100 : ℝ) * (2 : ℝ) ^ (919 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) ≤
        (2 : ℝ) ^ (1002 : ℤ) := by
      have h919 : (201 / 100 : ℝ) * (2 : ℝ) ^ (919 : ℤ) ≤ (2 : ℝ) ^ (1000 : ℤ) := by
        calc (201 / 100 : ℝ) * (2 : ℝ) ^ (919 : ℤ)
            ≤ (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (919 : ℤ) :=
              mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (921 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (2 : ℝ) ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h1002 : (2 : ℝ) ^ (1002 : ℤ) = 4 * (2 : ℝ) ^ (1000 : ℤ) := by
        calc (2 : ℝ) ^ (1002 : ℤ)
            = (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (1000 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ = 4 * (2 : ℝ) ^ (1000 : ℤ) := by norm_num
      have h1000_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (1000 : ℤ) := zpow_nonneg (by norm_num) _
      calc (201 / 100 : ℝ) * (2 : ℝ) ^ (919 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ)
          ≤ (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) + (2 : ℝ) ^ (1000 : ℤ) :=
            add_le_add (add_le_add h919 le_rfl) le_rfl
        _ = 3 * (2 : ℝ) ^ (1000 : ℤ) := by ring
        _ ≤ 4 * (2 : ℝ) ^ (1000 : ℤ) := mul_le_mul_of_nonneg_right (by norm_num) h1000_nn
        _ = (2 : ℝ) ^ (1002 : ℤ) := h1002.symm
    dsimp only [A]
    have hZ_mul : (201 / 100 : ℝ) * |Z| ≤ (201 / 100 : ℝ) * (2 : ℝ) ^ (919 : ℤ) :=
      mul_le_mul_of_nonneg_left hZ_bd (by norm_num)
    exact (add_le_add (add_le_add hZ_mul hc1_le) hc2_le).trans h1
  let scale : Float64Val → Float64Val := fun x => M.mul_rn (M.mul_rn x sc1) sc2
  have hsh := Rnd109Main.scale_exact_of_int M out.h zhU sg g s t
    (hh_eq ▸ hinvU.h_fin) (hh_eq ▸ hzhU) hsg hg_lo hg_hi hs_lo hs_hi ht_lo ht_hi
    (hscale_bd hzh_bd).1 (hscale_bd hzh_bd).2
  have hsm := Rnd109Main.scale_exact_of_int M out.m zmU sg g s t
    (hm_eq ▸ hinvU.m_fin) (hm_eq ▸ hzmU) hsg hg_lo hg_hi hs_lo hs_hi ht_lo ht_hi
    (hscale_bd hzm_bd).1 (hscale_bd hzm_bd).2
  have hsr := Rnd109Main.scale_exact_of_int M out.r zrU sg g s t
    (hr_eq ▸ hinvU.r_fin) (hr_eq ▸ hzrU) hsg hg_lo hg_hi hs_lo hs_hi ht_lo ht_hi
    (hscale_bd hzr_bd).1 (hscale_bd hzr_bd).2

  have hinvS : Rnd109Main.PushInv A (L - 1) (scale out.h) (scale out.m) (scale out.r)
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

  have h1000_lt_om : (2 : ℝ) ^ (1000 : ℤ) < omegaMax :=
    lt_trans (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (1000 : ℤ) < 1023))
      Rnd109Main.pow2_1023_lt_omegaMax
  have hZc1_bd : |Z + c1.val| ≤ A := by
    calc |Z + c1.val| ≤ |Z| + |c1.val| := abs_add_le _ _
      _ ≤ A := by dsimp only [A]; linarith [abs_nonneg Z, abs_nonneg c2.val]
  have hZc1c2_bd : |Z + c1.val + c2.val| ≤ A := by
    calc |Z + c1.val + c2.val| ≤ |Z + c1.val| + |c2.val| := abs_add_le _ _
      _ ≤ |Z| + |c1.val| + |c2.val| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ A := by dsimp only [A]; linarith [abs_nonneg Z]
  let w1 := JoinSec5B.pushTriple M c1 (scale out.h) (scale out.m) (scale out.r)
  let w2 := JoinSec5B.pushTriple M c2 w1.1 w1.2.1 w1.2.2
  obtain ⟨e1, f1, g1, E1, F1, G1, hinv1, _⟩ :=
    Rnd109Main.pushInv_step M hinvS (by omega) hA_nn hA_hi hc1_fin
      (lt_of_le_of_lt hc1_le h1000_lt_om) hZc1_bd
  obtain ⟨e2, f2, g2, E2, F2, G2, hinv2, _⟩ :=
    Rnd109Main.pushInv_step M hinv1 (by omega) hA_nn hA_hi hc2_fin
      (lt_of_le_of_lt hc2_le h1000_lt_om) hZc1c2_bd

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
  exact Rnd109Main.finish_four_sumExact M w2.1 w2.2.1 w2.2.2 hA_nn hA_hi
    hinv2.h_fin hinv2.m_fin hinv2.r_fin hsum_w2 hg2_bd
    (Rnd109Main.pushInv_h_bd hinv2 hA_nn hZc1c2_bd)
    (Rnd109Main.pushInv_m_bd hinv2 hA_nn)
    (Rnd109Main.pushInv_r_bd hinv2 hA_nn)

end NSOrbit
