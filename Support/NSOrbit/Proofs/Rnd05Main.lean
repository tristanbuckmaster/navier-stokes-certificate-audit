import NSOrbit.Statements.ArithModel
import NSOrbit.Proofs.Rnd01Main

namespace NSOrbit.Rnd05Main

private lemma pow2_mem_F_oo {k : ℤ} (hk : (-1074 : ℤ) ≤ k) :
    IsFloat64Unbounded ((2 : ℝ) ^ k) :=
  ⟨1, k, by norm_num, hk, by simp⟩

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma abs_ge_etaMin_of_ne_zero {f : ℝ} (hf : IsFloat64Unbounded f) (hne : f ≠ 0) :
    etaMin ≤ |f| := by
  rcases hf with ⟨M, e, _, he, rfl⟩
  have hMne : M ≠ 0 := by
    intro h0; subst h0; simp at hne
  have hM1 : (1 : ℝ) ≤ |(M : ℝ)| := by
    exact_mod_cast Int.one_le_abs hMne
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
  unfold etaMin
  calc (2 : ℝ) ^ (-1074 : ℤ)
      = 1 * (2 : ℝ) ^ (-1074 : ℤ) := by ring
    _ ≤ |(M : ℝ)| * (2 : ℝ) ^ e :=
        mul_le_mul hM1 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
          (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (abs_nonneg _)

private lemma abs_ge_two_etaMin_of_even_ne_zero {f : ℝ} (hf : IsEvenFloat64Unbounded f)
    (hne : f ≠ 0) : 2 * etaMin ≤ |f| := by
  rcases hf with rfl | ⟨M, e, hEven, _, he, _, rfl⟩
  · exact (hne rfl).elim
  · rcases hEven with ⟨k, rfl⟩
    have hk : k ≠ 0 := by
      intro h0; subst h0; simp at hne
    have hM2 : (2 : ℝ) ≤ |((k + k : ℤ) : ℝ)| := by
      have : (2 : ℤ) ≤ |k + k| := by
        have h1 := Int.one_le_abs hk
        rw [show k + k = 2 * k by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
        omega
      exact_mod_cast this
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    unfold etaMin
    calc 2 * (2 : ℝ) ^ (-1074 : ℤ)
        ≤ |((k + k : ℤ) : ℝ)| * (2 : ℝ) ^ e :=
          mul_le_mul hM2 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
            (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (abs_nonneg _)

private lemma mul_pow2_of_abs_ge {f : ℝ} {t : ℤ} (hf : IsFloat64Unbounded f)
    (hge : (2 : ℝ) ^ (t + 52) ≤ |f|) : ∃ q : ℤ, f = (q : ℝ) * (2 : ℝ) ^ t := by
  rcases hf with ⟨M, e, hM, _, rfl⟩
  have he : t ≤ e := by
    by_contra hlt
    push Not at hlt
    have he1 : e ≤ t - 1 := by omega
    have hMR : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have hMint : |M| < (2 : ℤ) ^ 53 := by omega
      exact_mod_cast hMint
    have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (t + 52) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)] at hge
    have hlt' : |(M : ℝ)| * (2 : ℝ) ^ e < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e :=
      mul_lt_mul_of_pos_right hMR (zpow_pos (by norm_num : (0 : ℝ) < 2) e)
    linarith
  refine ⟨M * (2 : ℤ) ^ (e - t).toNat, ?_⟩
  push_cast
  have hsub : ((e - t).toNat : ℤ) = e - t := Int.toNat_of_nonneg (by omega)
  rw [mul_assoc, ← zpow_natCast, hsub, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; omega

private lemma rn_abs_ge_pow2 (M : ArithModel) {x : ℝ} {k : ℤ} (hk : (-1074 : ℤ) ≤ k)
    (hx : (2 : ℝ) ^ k ≤ |x|) : (2 : ℝ) ^ k ≤ |M.rn x| := by
  have h01 := rnd_01 M
  have hmono : Monotone M.rn := h01.1.1
  have hodd : ∀ y : ℝ, M.rn (-y) = -M.rn y := h01.1.2.1
  have hid : ∀ f : ℝ, IsFloat64Unbounded f → M.rn f = f := h01.1.2.2.1
  have hp : M.rn ((2 : ℝ) ^ k) = (2 : ℝ) ^ k := hid _ (pow2_mem_F_oo hk)
  rcases le_or_gt 0 x with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at hx
    have hle : (2 : ℝ) ^ k ≤ M.rn x := by rw [← hp]; exact hmono hx
    exact le_trans hle (le_abs_self _)
  · rw [abs_of_neg hneg] at hx
    have hle : (2 : ℝ) ^ k ≤ M.rn (-x) := by rw [← hp]; exact hmono hx
    rw [hodd] at hle
    calc (2 : ℝ) ^ k ≤ -M.rn x := hle
      _ ≤ |M.rn x| := neg_le_abs _

private lemma rn_eq_zero_of_abs_le_half_etaMin (M : ArithModel) {x : ℝ}
    (hx : |x| ≤ etaMin / 2) : M.rn x = 0 := by
  by_contra hne
  have h0_mem : IsFloat64Unbounded 0 := isFloat64Unbounded_zero
  have hf_mem : IsFloat64Unbounded (M.rn x) := M.rn_mem x
  have hnear : |M.rn x - x| ≤ |0 - x| := M.rn_nearest x 0 h0_mem
  have hge_eta : etaMin ≤ |M.rn x| := abs_ge_etaMin_of_ne_zero hf_mem hne
  have htri : |M.rn x| - |x| ≤ |M.rn x - x| := abs_sub_abs_le_abs_sub _ _
  have h0x : |0 - x| = |x| := by simp
  have heq : |0 - x| = |M.rn x - x| := by linarith
  have heven : IsEvenFloat64Unbounded (M.rn x) := M.rn_tie_even x 0 h0_mem heq (Ne.symm hne)
  have hge2 : 2 * etaMin ≤ |M.rn x| := abs_ge_two_etaMin_of_even_ne_zero heven hne
  have heta_pos : 0 < etaMin := by unfold etaMin; positivity
  linarith

end NSOrbit.Rnd05Main

namespace NSOrbit

theorem rnd_05 : RND_05 := by
  intro M a b ha hb _
  dsimp only
  have h01 := rnd_01 M
  have hrho_d : |M.rn (a * b) - a * b| ≤ max (u * |a * b|) (etaMin / 2) := (h01.2.2.2.1 (a * b)).2
  have hrho_abs : |a * b - M.rn (a * b)| = |M.rn (a * b) - a * b| := abs_sub_comm _ _
  have h1 : |a * b - M.rn (a * b)| ≤ u * |a * b| + etaMin / 2 := by
    rw [hrho_abs]
    have hu : 0 ≤ u * |a * b| := by unfold u; positivity
    have he : 0 ≤ etaMin / 2 := by unfold etaMin; positivity
    exact le_trans hrho_d (max_le (by linarith) (by linarith))
  have h2 : (a * b = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |a * b|) →
      M.rn (a * b - M.rn (a * b)) = a * b - M.rn (a * b) := by
    intro hcase
    rcases hcase with hzero | hge
    · rw [hzero, h01.1.2.2.1 0 Rnd05Main.isFloat64Unbounded_zero, sub_self,
          h01.1.2.2.1 0 Rnd05Main.isFloat64Unbounded_zero]
    · have hab_pos : 0 < |a * b| := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hge
      set L : ℤ := Int.log 2 |a * b|
      set t : ℤ := L - 52
      have hlog_lo : (2 : ℝ) ^ L ≤ |a * b| := Int.zpow_log_le_self (by norm_num : 1 < 2) hab_pos
      have hlog_hi : |a * b| < (2 : ℝ) ^ (L + 1) := Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) _
      have hL_ge : (-969 : ℤ) ≤ L := by
        by_contra hlt; push Not at hlt
        have : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (-969 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      have ht_ge : (-1021 : ℤ) ≤ t := by omega
      have ht52 : t + 52 = L := by omega
      have ht53 : t + 53 = L + 1 := by omega
      have hrho_le : |a * b - M.rn (a * b)| ≤ (2 : ℝ) ^ (t - 1) := by
        rw [hrho_abs]
        have hc := h01.2.2.1 L (a * b) (by omega) hlog_hi.le
        have huL : u * (2 : ℝ) ^ L = (2 : ℝ) ^ (t - 1) := by
          unfold u
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rwa [huL] at hc
      have hp_ge : (2 : ℝ) ^ (t + 52) ≤ |M.rn (a * b)| :=
        Rnd05Main.rn_abs_ge_pow2 M (by omega) (by rw [ht52]; exact hlog_lo)
      obtain ⟨q, hq⟩ := Rnd05Main.mul_pow2_of_abs_ge (M.rn_mem (a * b)) hp_ge
      rcases ha.1 with ⟨M1, e1, hM1, _, ha_eq⟩
      rcases hb.1 with ⟨M2, e2, hM2, _, hb_eq⟩
      have he12 : t - 53 ≤ e1 + e2 := by
        by_contra hlt; push Not at hlt
        have hM12 : |(M1 * M2 : ℤ)| < (2 : ℤ) ^ 106 := by
          rw [abs_mul]
          have h1' : |M1| < (2 : ℤ) ^ 53 := by omega
          have h2' : |M2| < (2 : ℤ) ^ 53 := by omega
          have h3' := mul_lt_mul'' h1' h2' (abs_nonneg M1) (abs_nonneg M2)
          exact lt_of_lt_of_le h3' (by norm_num)
        have hM12R : |(M1 : ℝ) * (M2 : ℝ)| < (2 : ℝ) ^ (106 : ℤ) := by exact_mod_cast hM12
        have hab_abs : |a * b| = |(M1 : ℝ) * (M2 : ℝ)| * (2 : ℝ) ^ (e1 + e2) := by
          rw [ha_eq, hb_eq]
          have : (M1 : ℝ) * (2 : ℝ) ^ e1 * ((M2 : ℝ) * (2 : ℝ) ^ e2) =
              ((M1 : ℝ) * (M2 : ℝ)) * (2 : ℝ) ^ (e1 + e2) := by
            rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
          rw [this, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
        have hlt' : |a * b| < (2 : ℝ) ^ (106 : ℤ) * (2 : ℝ) ^ (e1 + e2) := by
          rw [hab_abs]
          exact mul_lt_mul_of_pos_right hM12R (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
        have hpow : (2 : ℝ) ^ (106 : ℤ) * (2 : ℝ) ^ (e1 + e2) ≤ (2 : ℝ) ^ L := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
        linarith
      have hrho_eq : a * b - M.rn (a * b) =
          ((M1 * M2 * (2 : ℤ) ^ (e1 + e2 - (t - 53)).toNat - q * (2 : ℤ) ^ 53 : ℤ) : ℝ) *
            (2 : ℝ) ^ (t - 53) := by
        rw [hq, ha_eq, hb_eq]
        push_cast
        have hsub : ((e1 + e2 - (t - 53)).toNat : ℤ) = e1 + e2 - (t - 53) :=
          Int.toNat_of_nonneg (by omega)
        have hp1 : (2 : ℝ) ^ (e1 + e2) = (2 : ℝ) ^ (e1 + e2 - (t - 53)).toNat * (2 : ℝ) ^ (t - 53) := by
          rw [← zpow_natCast, hsub, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        have hp2 : (2 : ℝ) ^ t = (2 : ℝ) ^ (53 : ℕ) * (2 : ℝ) ^ (t - 53) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        have he1e2 : (2 : ℝ) ^ e1 * (2 : ℝ) ^ e2 = (2 : ℝ) ^ (e1 + e2) :=
          (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) e1 e2).symm
        calc (M1 : ℝ) * (2 : ℝ) ^ e1 * ((M2 : ℝ) * (2 : ℝ) ^ e2) - (q : ℝ) * (2 : ℝ) ^ t
            = (M1 : ℝ) * (M2 : ℝ) * (2 : ℝ) ^ (e1 + e2) - (q : ℝ) * (2 : ℝ) ^ t := by
                rw [← he1e2]; ring
          _ = ((M1 : ℝ) * (M2 : ℝ) * (2 : ℝ) ^ (e1 + e2 - (t - 53)).toNat -
                (q : ℝ) * (2 : ℝ) ^ (53 : ℕ)) * (2 : ℝ) ^ (t - 53) := by
                rw [hp1, hp2]; ring
        norm_num
      have hrho_bound : |a * b - M.rn (a * b)| ≤ (2 : ℝ) ^ (t - 53 + 53) := by
        refine le_trans hrho_le ?_
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hrho_mem : IsFloat64Unbounded (a * b - M.rn (a * b)) := by
        rw [hrho_eq] at hrho_bound ⊢
        exact h01.2.1 (t - 53) _ (by omega) hrho_bound
      exact h01.1.2.2.1 _ hrho_mem
  have h3 : |M.rn (a * b - M.rn (a * b)) - (a * b - M.rn (a * b))| ≤ etaMin / 2 := by
    by_cases hge : (2 : ℝ) ^ (-969 : ℤ) ≤ |a * b|
    · rw [h2 (Or.inr hge), sub_self, abs_zero]
      unfold etaMin; positivity
    · push Not at hge
      have hrho_le : |a * b - M.rn (a * b)| ≤ (2 : ℝ) ^ (-1023 : ℤ) := by
        rw [hrho_abs]
        have hc := h01.2.2.1 (-970) (a * b) (by omega)
          (by rw [show (-970 : ℤ) + 1 = -969 by norm_num]; exact hge.le)
        have hval : u * (2 : ℝ) ^ (-970 : ℤ) = (2 : ℝ) ^ (-1023 : ℤ) := by
          unfold u
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        rwa [hval] at hc
      have hd := (h01.2.2.2.1 (a * b - M.rn (a * b))).2
      refine le_trans hd (max_le ?_ le_rfl)
      have hu_rho : u * |a * b - M.rn (a * b)| ≤ u * (2 : ℝ) ^ (-1023 : ℤ) :=
        mul_le_mul_of_nonneg_left hrho_le (by unfold u; positivity)
      refine le_trans hu_rho ?_
      unfold u etaMin
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hdiv : (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [hdiv]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have h4 : |a * b| < (2 : ℝ) ^ (-1022 : ℤ) → M.rn (a * b - M.rn (a * b)) = 0 := by
    intro hlt
    have hrho_le : |a * b - M.rn (a * b)| ≤ etaMin / 2 := by
      rw [hrho_abs]
      refine le_trans hrho_d (max_le ?_ le_rfl)
      have h1' : u * |a * b| ≤ u * (2 : ℝ) ^ (-1022 : ℤ) :=
        mul_le_mul_of_nonneg_left hlt.le (by unfold u; positivity)
      refine le_trans h1' ?_
      unfold u etaMin
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hdiv : (2 : ℝ) ^ (-1074 : ℤ) / 2 = (2 : ℝ) ^ (-1075 : ℤ) := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [hdiv]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact Rnd05Main.rn_eq_zero_of_abs_le_half_etaMin M hrho_le
  exact ⟨h1, h2, h3, h4⟩

end NSOrbit
