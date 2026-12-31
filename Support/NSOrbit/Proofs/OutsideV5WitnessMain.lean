import NSOrbit.Statements.OutsideFactsV5

open scoped BigOperators Classical

namespace NSOrbit.OutsideV5WitnessMain

open NSOrbit.OutsideFactsV2 NSOrbit.OutsideFactsV3 NSOrbit.OutsideFactsV4 NSOrbit.OutsideFactsV5

def IsFUnb (p : ℕ) (eMin : ℤ) (x : ℝ) : Prop :=
  ∃ M e : ℤ, |M| ≤ (2 : ℤ) ^ p - 1 ∧ eMin ≤ e ∧ x = (M : ℝ) * (2 : ℝ) ^ e

def IsEvenFUnb (p : ℕ) (eMin : ℤ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ M e : ℤ, Even M ∧ |M| ≤ (2 : ℤ) ^ p - 1 ∧ eMin ≤ e ∧
    ((2 : ℤ) ^ (p - 1) ≤ |M| ∨ e = eMin) ∧ x = (M : ℝ) * (2 : ℝ) ^ e

private lemma isFUnb_zero (p : ℕ) (eMin : ℤ) : IsFUnb p eMin 0 :=
  ⟨0, eMin, by
    have : (1 : ℤ) ≤ (2 : ℤ) ^ p := one_le_pow₀ (by norm_num)
    simp; omega, le_rfl, by simp⟩

private lemma isFUnb_neg {p : ℕ} {eMin : ℤ} {x : ℝ} (h : IsFUnb p eMin x) :
    IsFUnb p eMin (-x) := by
  rcases h with ⟨M, e, hM, he, rfl⟩
  exact ⟨-M, e, by simpa [abs_neg] using hM, he, by push_cast; ring⟩

private lemma isEvenFUnb_neg {p : ℕ} {eMin : ℤ} {x : ℝ} (h : IsEvenFUnb p eMin x) :
    IsEvenFUnb p eMin (-x) := by
  rcases h with rfl | ⟨M, e, hev, hM, he, hcan, rfl⟩
  · left; simp
  · right; exact ⟨-M, e, hev.neg, by simpa [abs_neg] using hM, he, by simpa [abs_neg] using hcan,
      by push_cast; ring⟩

private lemma two_pow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ k : ℤ, (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  let k : ℤ := ⌊Real.log x / Real.log 2⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (k : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
  have hhi : Real.log x / Real.log 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo' : (k : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).mp hlo
  have hhi' : Real.log x < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hhi
  refine ⟨k, ?_, ?_⟩
  · rw [show (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) by
      rw [← Real.rpow_intCast 2 k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
    exact (Real.exp_le_exp.mpr hlo').trans_eq (Real.exp_log hx)
  · rw [show (2 : ℝ) ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log 2) by
      rw [← Real.rpow_intCast 2 (k + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; ring_nf]
    exact (Real.exp_log hx).symm.trans_lt (Real.exp_lt_exp.mpr hhi')

private lemma isFUnb_bracket {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) {x : ℝ} (hx : 0 < x) :
    ∃ (lo hi : ℝ) (q : ℤ) (e : ℤ),
      eMin ≤ e ∧
      0 ≤ q ∧ q ≤ (2 : ℤ) ^ p - 1 ∧
      lo = (q : ℝ) * (2 : ℝ) ^ e ∧
      hi = ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e ∧
      lo ≤ x ∧ x < hi ∧
      IsFUnb p eMin lo ∧ IsFUnb p eMin hi ∧
      (Even q → IsEvenFUnb p eMin lo) ∧
      (Even (q + 1) → IsEvenFUnb p eMin hi) ∧
      (∀ f, IsFUnb p eMin f → f ≤ lo ∨ hi ≤ f) := by
  obtain ⟨k, hk_lo, hk_hi⟩ := two_pow_bracket hx
  let e : ℤ := max eMin (k - ((p - 1 : ℕ) : ℤ))
  have he_min : eMin ≤ e := le_max_left _ _
  have he_k : k - ((p - 1 : ℕ) : ℤ) ≤ e := le_max_right _ _
  have h2e_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have h2p_pos : (0 : ℤ) < (2 : ℤ) ^ p := pow_pos (by norm_num) p
  have h2pm1_pos : (0 : ℤ) < (2 : ℤ) ^ (p - 1) := pow_pos (by norm_num) (p - 1)
  have hpow_split : (2 : ℤ) ^ p = 2 * (2 : ℤ) ^ (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pow_succ]; ring
  have hs_lt : x / (2 : ℝ) ^ e < ((2 : ℤ) ^ p : ℝ) := by
    rw [div_lt_iff₀ h2e_pos]
    have hexp : k + 1 ≤ (p : ℤ) + e := by omega
    calc x < (2 : ℝ) ^ (k + 1) := hk_hi
      _ ≤ (2 : ℝ) ^ ((p : ℤ) + e) := zpow_le_zpow_right₀ (by norm_num) hexp
      _ = ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ e := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]; push_cast; rfl
  let q : ℤ := ⌊x / (2 : ℝ) ^ e⌋
  have hq0 : 0 ≤ q := Int.floor_nonneg.mpr (div_nonneg (le_of_lt hx) (le_of_lt h2e_pos))
  have hq_lt : q < (2 : ℤ) ^ p := by
    exact_mod_cast (lt_of_le_of_lt (Int.floor_le _) hs_lt)
  have hq_hi : q ≤ (2 : ℤ) ^ p - 1 := by omega
  have hq_lo_case : eMin < e → (2 : ℤ) ^ (p - 1) ≤ q := by
    intro hlt
    have he_eq : e = k - ((p - 1 : ℕ) : ℤ) := by
      unfold e at hlt ⊢
      exact max_eq_right (by omega)
    have hs_ge : (((2 : ℤ) ^ (p - 1) : ℤ) : ℝ) ≤ x / (2 : ℝ) ^ e := by
      rw [le_div_iff₀ h2e_pos]
      have hexp : ((p - 1 : ℕ) : ℤ) + e = k := by omega
      calc (((2 : ℤ) ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ e
          = (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) * (2 : ℝ) ^ e := by push_cast; rw [zpow_natCast]
        _ = (2 : ℝ) ^ (((p - 1 : ℕ) : ℤ) + e) := (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
        _ = (2 : ℝ) ^ k := by rw [hexp]
        _ ≤ x := hk_lo
    exact Int.le_floor.mpr hs_ge
  let lo : ℝ := (q : ℝ) * (2 : ℝ) ^ e
  let hi : ℝ := ((q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e
  have hlo_x : lo ≤ x := (le_div_iff₀ h2e_pos).mp (Int.floor_le _)
  have hx_hi : x < hi := (div_lt_iff₀ h2e_pos).mp (by push_cast; exact Int.lt_floor_add_one _)
  have hlo_mem : IsFUnb p eMin lo :=
    ⟨q, e, by rw [abs_of_nonneg hq0]; exact hq_hi, he_min, rfl⟩
  have hhi_mem : IsFUnb p eMin hi := by
    by_cases htop : q + 1 ≤ (2 : ℤ) ^ p - 1
    · exact ⟨q + 1, e, by rw [abs_of_nonneg (by omega)]; exact htop, he_min, rfl⟩
    · have hqeq : q + 1 = (2 : ℤ) ^ p := by omega
      refine ⟨(2 : ℤ) ^ (p - 1), e + 1, ?_, by omega, ?_⟩
      · rw [abs_of_nonneg (le_of_lt h2pm1_pos)]; omega
      · dsimp only [hi]
        rw [hqeq, hpow_split, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast; ring
  have hlo_even : Even q → IsEvenFUnb p eMin lo := by
    intro hev
    right
    refine ⟨q, e, hev, by rw [abs_of_nonneg hq0]; exact hq_hi, he_min, ?_, rfl⟩
    by_cases heq : e = eMin
    · exact Or.inr heq
    · left; rw [abs_of_nonneg hq0]; exact hq_lo_case (lt_of_le_of_ne he_min (Ne.symm heq))
  have hhi_even : Even (q + 1) → IsEvenFUnb p eMin hi := by
    intro hev
    by_cases htop : q + 1 ≤ (2 : ℤ) ^ p - 1
    · right
      refine ⟨q + 1, e, hev, by rw [abs_of_nonneg (by omega)]; exact htop, he_min, ?_, rfl⟩
      by_cases heq : e = eMin
      · exact Or.inr heq
      · left
        have := hq_lo_case (lt_of_le_of_ne he_min (Ne.symm heq))
        rw [abs_of_nonneg (by omega)]; omega
    · have hqeq : q + 1 = (2 : ℤ) ^ p := by omega
      right
      have hev_pm1 : Even ((2 : ℤ) ^ (p - 1)) := by
        have : p - 1 = (p - 2) + 1 := by omega
        rw [this, pow_succ]
        exact ⟨(2 : ℤ) ^ (p - 2), by ring⟩
      refine ⟨(2 : ℤ) ^ (p - 1), e + 1, hev_pm1, ?_, by omega,
        Or.inl (by rw [abs_of_nonneg (le_of_lt h2pm1_pos)]), ?_⟩
      · rw [abs_of_nonneg (le_of_lt h2pm1_pos)]; omega
      · dsimp only [hi]
        rw [hqeq, hpow_split, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast; ring
  have hsep : ∀ f, IsFUnb p eMin f → f ≤ lo ∨ hi ≤ f := by
    rintro f ⟨M, e', hM, he', rfl⟩
    by_cases hcmp : e ≤ e'
    · let d : ℕ := (e' - e).toNat
      have hd : (d : ℤ) = e' - e := Int.toNat_of_nonneg (by omega)
      have he'_eq : e' = (d : ℤ) + e := by omega
      let n : ℤ := M * (2 : ℤ) ^ d
      have hf_eq : (M : ℝ) * (2 : ℝ) ^ e' = (n : ℝ) * (2 : ℝ) ^ e := by
        rw [he'_eq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        dsimp only [n]; push_cast; ring
      rw [hf_eq]
      by_cases hnq : n ≤ q
      · left; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnq) (le_of_lt h2e_pos)
      · right
        have : q + 1 ≤ n := by omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (le_of_lt h2e_pos)
    · left
      have he_gt : eMin < e := lt_of_le_of_lt he' (lt_of_not_ge hcmp)
      have he_eq : e = k - ((p - 1 : ℕ) : ℤ) := by
        unfold e at he_gt ⊢; exact max_eq_right (by omega)
      have he'_le : e' ≤ k - (p : ℤ) := by omega
      have hM_le : (M : ℝ) ≤ ((2 : ℤ) ^ p : ℝ) := by
        have : M ≤ (2 : ℤ) ^ p := le_trans (le_abs_self M) (by omega)
        exact_mod_cast this
      have hf_le_2k : (M : ℝ) * (2 : ℝ) ^ e' ≤ (2 : ℝ) ^ k := by
        calc (M : ℝ) * (2 : ℝ) ^ e'
            ≤ ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ e' :=
              mul_le_mul_of_nonneg_right hM_le (zpow_nonneg (by norm_num) _)
          _ ≤ ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ (k - (p : ℤ)) :=
              mul_le_mul_of_nonneg_left
                (zpow_le_zpow_right₀ (by norm_num) he'_le) (by positivity)
          _ = (2 : ℝ) ^ (p : ℤ) * (2 : ℝ) ^ (k - (p : ℤ)) := by
              rw [zpow_natCast]; push_cast; rfl
          _ = (2 : ℝ) ^ ((p : ℤ) + (k - (p : ℤ))) :=
              (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
          _ = (2 : ℝ) ^ k := by congr 1; ring
      have h2k_le_lo : (2 : ℝ) ^ k ≤ lo := by
        have hqge : (2 : ℤ) ^ (p - 1) ≤ q := hq_lo_case he_gt
        have hexp : ((p - 1 : ℕ) : ℤ) + e = k := by omega
        calc (2 : ℝ) ^ k
            = (2 : ℝ) ^ (((p - 1 : ℕ) : ℤ) + e) := by rw [hexp]
          _ = (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) * (2 : ℝ) ^ e :=
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _
          _ = (((2 : ℤ) ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ e := by
              rw [zpow_natCast]; push_cast; rfl
          _ ≤ (q : ℝ) * (2 : ℝ) ^ e :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hqge) (le_of_lt h2e_pos)
      exact le_trans hf_le_2k h2k_le_lo
  exact ⟨lo, hi, q, e, he_min, hq0, hq_hi, rfl, rfl, hlo_x, hx_hi, hlo_mem, hhi_mem,
    hlo_even, hhi_even, hsep⟩

private lemma exists_rn_pos {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, IsFUnb p eMin y ∧
      (∀ f, IsFUnb p eMin f → |y - x| ≤ |f - x|) ∧
      (∀ f, IsFUnb p eMin f → |f - x| = |y - x| → f ≠ y → IsEvenFUnb p eMin y) := by
  obtain ⟨lo, hi, q, e, _, _, _, _, _, hlo_x, hx_hi, hlo_mem, hhi_mem,
    hlo_even, hhi_even, hsep⟩ := isFUnb_bracket hp eMin hx
  by_cases h1 : x - lo < hi - x
  · refine ⟨lo, hlo_mem, ?_, ?_⟩
    · intro f hf
      rcases hsep f hf with hfl | hfh
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · intro f hf heq hne
      exfalso
      rcases hsep f hf with hfl | hfh
      · have : f < lo := lt_of_le_of_ne hfl hne
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at heq; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at heq; linarith
  · by_cases h2 : hi - x < x - lo
    · refine ⟨hi, hhi_mem, ?_, ?_⟩
      · intro f hf
        rcases hsep f hf with hfl | hfh
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · intro f hf heq hne
        exfalso
        rcases hsep f hf with hfl | hfh
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)] at heq; linarith
        · have : hi < f := lt_of_le_of_ne hfh hne.symm
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at heq; linarith
    · have htie : x - lo = hi - x := by linarith
      by_cases hev : Even q
      · refine ⟨lo, hlo_mem, ?_, fun _ _ _ _ => hlo_even hev⟩
        intro f hf
        rcases hsep f hf with hfl | hfh
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
      · have hev' : Even (q + 1) := (Int.not_even_iff_odd.mp hev).add_one
        refine ⟨hi, hhi_mem, ?_, fun _ _ _ _ => hhi_even hev'⟩
        intro f hf
        rcases hsep f hf with hfl | hfh
        · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

private lemma exists_rn_float {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) (x : ℝ) :
    ∃ y : ℝ, IsFUnb p eMin y ∧
      (∀ f, IsFUnb p eMin f → |y - x| ≤ |f - x|) ∧
      (∀ f, IsFUnb p eMin f → |f - x| = |y - x| → f ≠ y → IsEvenFUnb p eMin y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨y, hy, hnear, htie⟩ := exists_rn_pos hp eMin (neg_pos.mpr hx)
    refine ⟨-y, isFUnb_neg hy, ?_, ?_⟩
    · intro f hf
      have := hnear (-f) (isFUnb_neg hf)
      have hl : |-y - x| = |y - -x| := by rw [← abs_neg (-y - x)]; congr 1; ring
      have hr : |f - x| = |-f - -x| := by rw [← abs_neg (f - x)]; congr 1; ring
      rwa [hl, hr]
    · intro f hf heq hne
      have hl : |-y - x| = |y - -x| := by rw [← abs_neg (-y - x)]; congr 1; ring
      have hr : |f - x| = |-f - -x| := by rw [← abs_neg (f - x)]; congr 1; ring
      rw [hl, hr] at heq
      exact isEvenFUnb_neg (htie (-f) (isFUnb_neg hf) heq (fun h => hne (by linarith)))
  · refine ⟨0, isFUnb_zero p eMin, fun f _ => by simp, fun _ _ _ _ => Or.inl rfl⟩
  · exact exists_rn_pos hp eMin hx

private lemma exists_ru_float {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) (x : ℝ) :
    ∃ y : ℝ, IsFUnb p eMin y ∧ x ≤ y ∧ (∀ f, IsFUnb p eMin f → x ≤ f → y ≤ f) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · obtain ⟨lo, hi, _, _, _, _, _, _, _, hlo_nx, hnx_hi, hlo_mem, _, _, _, hsep⟩ :=
      isFUnb_bracket hp eMin (neg_pos.mpr hx)
    refine ⟨-lo, isFUnb_neg hlo_mem, by linarith, ?_⟩
    intro f hf hxf
    rcases hsep (-f) (isFUnb_neg hf) with hfl | hfh
    · linarith
    · linarith
  · exact ⟨0, isFUnb_zero p eMin, le_rfl, fun _ _ h => h⟩
  · obtain ⟨lo, hi, _, _, _, _, _, _, _, hlo_x, hx_hi, hlo_mem, hhi_mem, _, _, hsep⟩ :=
      isFUnb_bracket hp eMin hx
    by_cases hlt : lo < x
    · refine ⟨hi, hhi_mem, le_of_lt hx_hi, ?_⟩
      intro f hf hxf
      rcases hsep f hf with hfl | hfh
      · linarith
      · exact hfh
    · have heq : lo = x := le_antisymm hlo_x (le_of_not_gt hlt)
      exact ⟨lo, hlo_mem, le_of_eq heq.symm, fun _ _ hxf => by linarith⟩

private noncomputable def rn64 (x : ℝ) : ℝ :=
  (exists_rn_float (p := 53) (by norm_num) (-1074) x).choose

private noncomputable def ru64 (x : ℝ) : ℝ :=
  (exists_ru_float (p := 53) (by norm_num) (-1074) x).choose

private noncomputable def rn32 (x : ℝ) : ℝ :=
  (exists_rn_float (p := 24) (by norm_num) (-149) x).choose

private lemma rn64_spec (x : ℝ) :
    IsFloat64Unbounded (rn64 x) ∧
    (∀ f, IsFloat64Unbounded f → |rn64 x - x| ≤ |f - x|) ∧
    (∀ f, IsFloat64Unbounded f → |f - x| = |rn64 x - x| → f ≠ rn64 x →
      IsEvenFloat64Unbounded (rn64 x)) :=
  (exists_rn_float (p := 53) (by norm_num) (-1074) x).choose_spec

private lemma ru64_spec (x : ℝ) :
    IsFloat64Unbounded (ru64 x) ∧ x ≤ ru64 x ∧
    (∀ f, IsFloat64Unbounded f → x ≤ f → ru64 x ≤ f) :=
  (exists_ru_float (p := 53) (by norm_num) (-1074) x).choose_spec

private lemma rn32_spec (x : ℝ) :
    IsFloat32Unbounded (rn32 x) ∧
    (∀ f, IsFloat32Unbounded f → |rn32 x - x| ≤ |f - x|) ∧
    (∀ f, IsFloat32Unbounded f → |f - x| = |rn32 x - x| → f ≠ rn32 x →
      IsEvenFloat32Unbounded (rn32 x)) :=
  (exists_rn_float (p := 24) (by norm_num) (-149) x).choose_spec

private lemma isFloat64_zero' : IsFloat64 0 :=
  ⟨isFUnb_zero 53 (-1074), by
    have : (0 : ℝ) ≤ omegaMax := by
      unfold omegaMax
      exact sub_nonneg.mpr (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1024))
    simpa using this⟩

private noncomputable def divRN (a b : Float64Val) : Float64Val :=
  match a, b with
  | .nan, _ | _, .nan => .nan
  | .posInf, .posInf | .posInf, .negInf | .negInf, .posInf | .negInf, .negInf => .nan
  | .finite _ _, .posInf | .finite _ _, .negInf => .finite 0 isFloat64_zero'
  | .posInf, .finite b _ => if b = 0 then .posInf else if 0 < b then .posInf else .negInf
  | .negInf, .finite b _ => if b = 0 then .negInf else if 0 < b then .negInf else .posInf
  | .finite a _, .finite b _ =>
      if b = 0 then if a = 0 then .nan else if 0 < a then .posInf else .negInf
      else roundRNVal rn64 (fun x => (rn64_spec x).1) (a / b)

private noncomputable def witnessM : ArithModel where
  rn := rn64
  rn_mem := fun x => (rn64_spec x).1
  rn_nearest := fun x f hf => (rn64_spec x).2.1 f hf
  rn_tie_even := fun x f hf heq hne => (rn64_spec x).2.2 f hf heq hne
  ru := ru64
  ru_mem := fun x => (ru64_spec x).1
  ru_ge := fun x => (ru64_spec x).2.1
  ru_least := fun x f hf hxf => (ru64_spec x).2.2 f hf hxf
  add_rn := ieeeAdd (roundRNVal rn64 (fun x => (rn64_spec x).1))
  sub_rn := fun a b => ieeeAdd (roundRNVal rn64 (fun x => (rn64_spec x).1)) a b.neg
  mul_rn := ieeeMul (roundRNVal rn64 (fun x => (rn64_spec x).1))
  div_rn := divRN
  sqrt_rn := fun a => match a with
    | .finite x _ => if 0 ≤ x then roundRNVal rn64 (fun y => (rn64_spec y).1) (Real.sqrt x) else .nan
    | .posInf => .posInf
    | .negInf => .nan
    | .nan => .nan
  fma_rn := ieeeFma (roundRNVal rn64 (fun x => (rn64_spec x).1))
  add_ru := ieeeAdd (roundRUVal ru64 (fun x => (ru64_spec x).1))
  mul_ru := ieeeMul (roundRUVal ru64 (fun x => (ru64_spec x).1))
  fma_ru := ieeeFma (roundRUVal ru64 (fun x => (ru64_spec x).1))
  rn32 := rn32
  add_rn_eq := fun _ _ => rfl
  sub_rn_eq := fun _ _ => rfl
  mul_rn_eq := fun _ _ => rfl
  fma_rn_eq := fun _ _ _ => rfl
  add_ru_eq := fun _ _ => rfl
  mul_ru_eq := fun _ _ => rfl
  fma_ru_eq := fun _ _ _ => rfl
  div_rn_fin := fun a ha b hb hb0 => by simp [divRN, hb0]
  div_rn_fin_zero_zero := fun _ _ => by simp [divRN]
  div_rn_fin_zero_ne := fun a ha hb ha0 => by
    simp only [divRN, ↓reduceIte, ha0]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  div_rn_nan_left := fun b => by cases b <;> rfl
  div_rn_nan_right := fun a => by cases a <;> rfl
  div_rn_fin_posInf := fun _ _ => rfl
  div_rn_fin_negInf := fun _ _ => rfl
  div_rn_posInf_fin_ne := fun b _ hb0 => by simp [divRN, hb0]
  div_rn_negInf_fin_ne := fun b _ hb0 => by simp [divRN, hb0]
  div_rn_posInf_zero := fun _ => Or.inl (by simp [divRN])
  div_rn_negInf_zero := fun _ => Or.inr (by simp [divRN])
  div_rn_posInf_posInf := rfl
  div_rn_posInf_negInf := rfl
  div_rn_negInf_posInf := rfl
  div_rn_negInf_negInf := rfl
  sqrt_rn_eq := fun _ => rfl
  rn32_mem := fun x => (rn32_spec x).1
  rn32_nearest := fun x f hf => (rn32_spec x).2.1 f hf
  rn32_tie_even := fun x f hf heq hne => (rn32_spec x).2.2 f hf heq hne

private lemma u_pos : 0 < u := zpow_pos (by norm_num : (0 : ℝ) < 2) (-53 : ℤ)

private lemma isFloat64_int' {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) : IsFloat64 (n : ℝ) := by
  refine ⟨⟨n, 0, hn, by norm_num, by simp⟩, ?_⟩
  have h1 : |(n : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
    have : |n| ≤ (2 : ℤ) ^ 53 := by omega
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ (53 : ℤ) ≤ omegaMax := by
    unfold omegaMax
    have ha : (2 : ℝ) ^ (53 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have hb : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := by
      calc (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (971 : ℤ) := by rw [zpow_one]; ring
        _ = (2 : ℝ) ^ (972 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (2 : ℝ) ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_sub_iff_add_le.mpr (le_trans (add_le_add ha le_rfl) hb)
  exact le_trans h1 h2

private lemma relErr_self (k x : ℝ) (hk : 0 ≤ k) : OutsideFactsV2.RelErrBound k x x :=
  ⟨id, fun _ _ => by
      simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hk (le_of_lt u_pos)) (abs_nonneg x),
    fun _ h => lt_trans h (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))⟩

private lemma crelErr_self (k : ℝ) (z : ℂ) (hk : 0 ≤ k) :
    OutsideFactsV2.ComplexRelErrBound k z z :=
  ⟨id, fun _ _ => by
      simp only [sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hk (le_of_lt u_pos)) (norm_nonneg z),
    fun _ h => lt_trans h (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))⟩

private lemma sumTreeToDot (M : ArithModel) (t : SumTree) {N : ℕ} (ys : Fin N → Float64Val)
    (hperm : t.leafVals.Perm (List.ofFn (fun i => M.mul_rn (ys i) (ys i)))) :
    IsMatmulRealResult M ys ys (t.evalRN M) := by
  have hbuild : ∀ (s : SumTree) (l : List Float64Val),
      s.leafVals.Perm l →
      ∀ (pairs : List (Float64Val × Float64Val)),
        l = pairs.map (fun p => M.mul_rn p.1 p.2) →
        ∃ d : DotTree, (leafPairs d).Perm pairs ∧ d.evalRN M = s.evalRN M := by
    intro s
    induction s with
    | leaf a =>
        intro l hp pairs hl
        have hlen : pairs.length = 1 := by
          have := hp.length_eq; rw [hl] at this; simpa [SumTree.leafVals] using this.symm
        rcases List.length_eq_one_iff.mp hlen with ⟨p, rfl⟩
        simp only [List.map_cons, List.map_nil] at hl
        rw [hl] at hp
        have ha : a = M.mul_rn p.1 p.2 := List.singleton_inj.mp (List.perm_singleton.mp hp)
        exact ⟨.prod p.1 p.2, by simp [leafPairs], by simp [DotTree.evalRN, SumTree.evalRN, ha]⟩
    | add t₁ t₂ ih₁ ih₂ =>
        intro l hp pairs hl
        rw [hl] at hp
        have hgen : ∀ (l₁ l₂ : List Float64Val) (ps : List (Float64Val × Float64Val)),
            (l₁ ++ l₂).Perm (ps.map fun p => M.mul_rn p.1 p.2) →
            ∃ p₁ p₂, ps.Perm (p₁ ++ p₂) ∧
              l₁.Perm (p₁.map fun p => M.mul_rn p.1 p.2) ∧
              l₂.Perm (p₂.map fun p => M.mul_rn p.1 p.2) := by
          intro l₁
          induction l₁ with
          | nil =>
              intro l₂ ps hps
              exact ⟨[], ps, by simp, List.Perm.refl _, by simpa using hps⟩
          | cons a l₁ ih =>
              intro l₂ ps hps
              have hmem : a ∈ ps.map (fun p => M.mul_rn p.1 p.2) := hps.subset (by simp)
              rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_eq⟩
              have hps_perm : ps.Perm (p :: ps.erase p) := List.perm_cons_erase hp_mem
              have htail : (l₁ ++ l₂).Perm ((ps.erase p).map fun q => M.mul_rn q.1 q.2) := by
                have h1 := hps.trans (hps_perm.map _)
                simp only [List.map_cons, hp_eq, List.cons_append] at h1
                exact (List.perm_cons a).mp h1
              rcases ih l₂ (ps.erase p) htail with ⟨p₁, p₂, hp12, hl1, hl2⟩
              refine ⟨p :: p₁, p₂, hps_perm.trans (hp12.cons p), ?_, hl2⟩
              simp only [List.map_cons, hp_eq]; exact hl1.cons a
        rcases hgen t₁.leafVals t₂.leafVals pairs hp with ⟨p₁, p₂, hp12, h₁, h₂⟩
        rcases ih₁ _ h₁ p₁ rfl with ⟨d₁, hd₁, he₁⟩
        rcases ih₂ _ h₂ p₂ rfl with ⟨d₂, hd₂, he₂⟩
        exact ⟨.add d₁ d₂, (hd₁.append hd₂).trans hp12.symm,
          by simp [DotTree.evalRN, SumTree.evalRN, he₁, he₂]⟩
  have hmap : List.ofFn (fun i => M.mul_rn (ys i) (ys i)) =
      (List.ofFn (fun i => (ys i, ys i))).map (fun p => M.mul_rn p.1 p.2) := by
    rw [List.map_ofFn]; rfl
  rcases hbuild t _ hperm _ hmap with ⟨d, hd, he⟩
  exact ⟨d, hd, he.symm⟩

private noncomputable def simpleLibsV5 (M : ArithModel) : ArithLibsV5 where
  sqrt_ru := fun a => match a with
    | .finite x _ => if 0 ≤ x then roundRUVal M.ru M.ru_mem (Real.sqrt x) else .nan
    | .posInf => .posInf
    | .negInf => .nan
    | .nan => .nan
  add_rd := OutsideFactsV2.addRD M
  floatOfRat := fun q => M.rn (q : ℝ)
  intDivFloat := fun a b => M.rn ((a : ℝ) / (b : ℝ))
  hostAdd := M.add_rn
  hostSub := M.sub_rn
  hostMul := M.mul_rn
  hostDiv := M.div_rn
  hostSqrt := M.sqrt_rn
  divCardScalar := fun a b => M.mul_rn a (M.div_rn OutsideFactsV2.oneFloat64 b)
  divScalarCard := fun b a => M.mul_rn b (M.div_rn OutsideFactsV2.oneFloat64 a)
  cdivReal := fun p b =>
    (M.mul_rn p.1 (M.div_rn OutsideFactsV2.oneFloat64 b),
     M.mul_rn p.2 (M.div_rn OutsideFactsV2.oneFloat64 b))
  reduceSumCard := fun _ _ hN xs => (leftSumTree hN xs).evalRN M
  reduceSumHost := fun _ _ hN xs => (leftSumTree hN xs).evalRN M
  meanCard := fun _ N hN xs =>
    if hNF : IsFloat64 (N : ℝ) then
      M.mul_rn ((leftSumTree hN xs).evalRN M) (M.div_rn OutsideFactsV2.oneFloat64 (.finite (N : ℝ) hNF))
    else .nan
  meanHost := fun _ N hN xs =>
    if hNF : IsFloat64 (N : ℝ) then M.div_rn ((leftSumTree hN xs).evalRN M) (.finite (N : ℝ) hNF)
    else .nan
  vectorNorm := fun _ N xs =>
    if hN : 0 < N then M.sqrt_rn ((leftSumTree hN (fun i => M.mul_rn (xs i) (xs i))).evalRN M)
    else OutsideFactsV4.zeroFloat64
  arbUpper := fun p => p.1 + p.2
  arbFloat := id
  arfGetD := M.rn
  matmulRealEntry := fun _ _ hN a b => (leftDotTree hN a b).evalRN M
  matmulComplexEntry := fun _ N _ a b =>
    let h2N : 0 < N + N := by omega
    let aRe := Fin.append (fun i => (a i).1) (fun i => (a i).2.neg)
    let bRe := Fin.append (fun i => (b i).1) (fun i => (b i).2)
    let aIm := Fin.append (fun i => (a i).1) (fun i => (a i).2)
    let bIm := Fin.append (fun i => (b i).2) (fun i => (b i).1)
    ((leftDotTree h2N aRe bRe).evalRN M, (leftDotTree h2N aIm bIm).evalRN M)
  uLD := u
  rnLD := id
  ldAdd := (· + ·)
  ldSub := (· - ·)
  ldMul := (· * ·)
  ldDiv := (· / ·)
  ldOfFloat64 := id
  ldToFloat64 := M.rn
  mathCos := fun _ => Real.cos
  sin := fun _ => Real.sin
  cos := fun _ => Real.cos
  tan := fun _ => Real.tan
  exp := fun _ => Real.exp
  cosh := fun _ => Real.cosh
  log := fun _ => Real.log
  log1p := fun _ x => Real.log (1 + x)
  acos := fun _ => Real.arccos
  asin := fun _ => Real.arcsin
  atan2 := fun _ y x => Complex.arg ⟨x, y⟩
  hypot := fun _ x y => Real.sqrt (x ^ 2 + y ^ 2)
  pow := fun _ x y => x ^ y
  hypotHost := fun _ x y => Real.sqrt (x ^ 2 + y ^ 2)
  powHost := fun _ x y => x ^ y
  powIntHost := fun _ x k => x ^ k
  sinCard := fun _ => Real.sin
  cosCard := fun _ => Real.cos
  expCard := fun _ => Real.exp
  log1pCard := fun _ x => Real.log (1 + x)
  powCard := fun _ x y => x ^ y
  powIntCard := fun _ x k => x ^ k
  cexp := fun _ => Complex.exp
  csin := fun _ => Complex.sin
  ccos := fun _ => Complex.cos
  csqrt := fun _ => OutsideFactsV3.csqrtExact
  cmul := fun _ => (· * ·)
  cdiv := fun _ => (· / ·)
  cangle := fun _ z => if z = 0 then 0 else Complex.arg z
  npSquare := fun a => M.mul_rn a a
  npNegOnePow := fun k => (-1 : ℝ) ^ k
  flintIntToFloat := fun n => (n : ℝ)
  fmt17e := id
  log2Card := fun _ => Real.logb 2
  einsum3Entry := fun _ _ _ hR hS atRow V axRow =>
    let mid := fun i => (leftDotTree hS (V i) axRow).evalRN M
    (leftDotTree hR atRow mid).evalRN M

end NSOrbit.OutsideV5WitnessMain

namespace NSOrbit

open NSOrbit.OutsideV5WitnessMain NSOrbit.OutsideFactsV2 NSOrbit.OutsideFactsV3 NSOrbit.OutsideFactsV4 NSOrbit.OutsideFactsV5

theorem outside_v5_witness : OUTSIDE_V5_WITNESS := by
  let M : ArithModel := witnessM
  let L : ArithLibsV5 := simpleLibsV5 M
  refine ⟨M, L, ?_⟩
  refine
    { out1_card := ⟨fun _ => rfl, fun _ _ => rfl, fun _ hn => isFloat64_int' hn⟩
      out5_processor := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      out6_torch_numpy := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        ?_, ?_, ?_, ?_, ?_⟩
      out7_arb_flint := ⟨?_, ?_, fun _ => rfl⟩
      out8_nvidia_matmul := ⟨?_, ?_⟩
      out9_longdouble := ⟨by dsimp only [L, simpleLibsV5]; exact u_pos, le_rfl, ?_,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      out10_lib_funcs := ?_
      out14_python_numpy_flint := ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
      out15_einsum3 := ?_ }
  · intro _ N hN ys
    exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
  · intro _ N hN ys
    exact ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩
  · intro _ N hN ys hNF
    exact ⟨(leftSumTree hN ys).evalRN M, ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩,
      by simp [L, simpleLibsV5, hNF]⟩
  · intro _ N hN ys hNF
    exact ⟨(leftSumTree hN ys).evalRN M, ⟨leftSumTree hN ys, by rw [leftSumTree_leafVals], rfl⟩,
      by simp [L, simpleLibsV5, hNF]⟩
  · intro _ N ys
    dsimp only [L, simpleLibsV5, OutsideFactsV5.IsVectorNormResult]
    by_cases hN : 0 < N
    · rw [dif_pos hN, dif_pos hN]
      exact ⟨(leftSumTree hN (fun i => M.mul_rn (ys i) (ys i))).evalRN M,
        sumTreeToDot M (leftSumTree hN _) ys (by rw [leftSumTree_leafVals]), rfl⟩
    · rw [dif_neg hN, dif_neg hN]
  · intro mid rad _ x hx
    dsimp only [L, simpleLibsV5]; linarith [(abs_le.mp hx).2]
  · intro y
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · dsimp only [L, simpleLibsV5]; simp only [id_eq, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (abs_nonneg y)
    · dsimp only [L, simpleLibsV5]; simp only [id_eq, sub_self, abs_zero]
      exact zpow_nonneg (by norm_num) _
  · intro _ N hN a b
    exact ⟨leftDotTree hN a b, by rw [leftDotTree_leafPairs], rfl⟩
  · intro _ N hN a b
    have h2N : 0 < N + N := by omega
    have hZip : ∀ (f g f' g' : Fin N → Float64Val),
        List.ofFn (fun i : Fin (N + N) => (Fin.append f f' i, Fin.append g g' i)) =
          (List.ofFn fun i => (f i, g i)) ++ (List.ofFn fun i => (f' i, g' i)) := by
      intro f g f' g'
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_append]
        split_ifs with h <;> (rw [List.length_ofFn] at h; simp [Fin.append, Fin.addCases, h])
    dsimp only [L, simpleLibsV5, IsMatmulComplexResult]
    exact ⟨⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩,
           ⟨leftDotTree h2N _ _, by rw [leftDotTree_leafPairs, hZip], rfl⟩⟩
  · intro x _
    dsimp only [L, simpleLibsV5]; simp only [id_eq, sub_self, abs_zero]
    exact mul_nonneg (le_of_lt u_pos) (abs_nonneg x)
  · refine ⟨fun _ x _ => by simp [L, simpleLibsV5],
      fun _ x => relErr_self 4 _ (by norm_num),
      fun _ x => relErr_self 4 _ (by norm_num),
      fun _ x => relErr_self 4 _ (by norm_num),
      fun _ x => relErr_self 4 _ (by norm_num),
      fun _ x _ => relErr_self 4 _ (by norm_num),
      fun _ x _ => relErr_self 4 _ (by norm_num),
      fun _ x _ => relErr_self 4 _ (by norm_num),
      fun _ x _ => relErr_self 4 _ (by norm_num),
      fun _ x _ => relErr_self 4 _ (by norm_num),
      fun _ y x => ⟨fun ⟨hy, hx⟩ => Or.inl (by
          dsimp only [L, simpleLibsV5]
          have harg : Complex.arg ⟨x, y⟩ = Real.pi := by
            rw [hy]
            change Complex.arg (x : ℂ) = Real.pi
            exact Complex.arg_ofReal_of_neg hx
          rw [harg]; exact relErr_self 4 _ (by norm_num)),
        fun _ => relErr_self 4 _ (by norm_num)⟩,
      fun _ x y => relErr_self 4 _ (by norm_num),
      fun _ x y _ => relErr_self 4 _ (by norm_num),
      fun _ y hy => Real.zero_rpow (ne_of_gt hy),
      fun _ x y => relErr_self 8 _ (by norm_num),
      fun _ x y _ => relErr_self 8 _ (by norm_num),
      fun _ y hy => Real.zero_rpow (ne_of_gt hy),
      fun _ x k _ _ => relErr_self 8 _ (by norm_num),
      fun _ x => relErr_self 8 _ (by norm_num),
      fun _ x => relErr_self 8 _ (by norm_num),
      fun _ x => relErr_self 8 _ (by norm_num),
      fun _ x _ => relErr_self 8 _ (by norm_num),
      fun _ x y _ => relErr_self 8 _ (by norm_num),
      fun _ y hy => Real.zero_rpow (ne_of_gt hy),
      fun _ x k _ _ => relErr_self 8 _ (by norm_num),
      fun _ z _ => crelErr_self 6 _ (by norm_num),
      fun _ z => crelErr_self 16 _ (by norm_num),
      fun _ z => ⟨fun hz => by
          have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, simpleLibsV5]
          rw [← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErr_self 4 _ (by norm_num), rfl⟩,
        fun _ _ => by
          dsimp only [L, simpleLibsV5]; simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))⟩,
      fun _ z => ⟨fun hz => by
          have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
          rw [hzeq]; dsimp only [L, simpleLibsV5]
          rw [← Complex.ofReal_cos, Complex.ofReal_re, Complex.ofReal_im]
          exact ⟨relErr_self 4 _ (by norm_num), rfl⟩,
        fun _ _ => by
          dsimp only [L, simpleLibsV5]; simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt u_pos)) (le_of_lt (Real.cosh_pos _))⟩,
      fun _ z => ⟨fun _ => Or.inl (crelErr_self 4 _ (by norm_num)),
        fun _ => crelErr_self 4 _ (by norm_num)⟩,
      fun _ z w => crelErr_self 4 _ (by norm_num),
      fun _ z w _ _ _ => crelErr_self 8 _ (by norm_num),
      fun _ z => ⟨fun hz => by simp [L, simpleLibsV5, hz],
        fun ⟨hi, hr⟩ => Or.inl (by
          have hne : z ≠ 0 := fun hz => by subst hz; norm_num at hr
          have hzeq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
          dsimp only [L, simpleLibsV5]; rw [if_neg hne, hzeq, Complex.arg_ofReal_of_neg hr]
          exact relErr_self 4 _ (by norm_num)),
        fun _ => by
          dsimp only [L, simpleLibsV5]
          by_cases hz : z = 0
          · rw [if_pos hz, hz, Complex.arg_zero]; exact relErr_self 4 _ (by norm_num)
          · rw [if_neg hz]; exact relErr_self 4 _ (by norm_num)⟩⟩
  · intro n
    refine ⟨1, ?_, ?_, by simp [L, simpleLibsV5]⟩
    · have h1 : u < 1 := by norm_num [u]
      exact pow_le_one₀ (by linarith) (by linarith [u_pos])
    · have h1 : u < 1 := by norm_num [u]
      have hpos : 0 < 1 - u := by linarith
      have hle1 : (1 - u) ^ (3 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hpos) (by linarith [u_pos])
      rw [zpow_neg, show ((3 : ℤ) : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
      exact (one_le_inv₀ (pow_pos hpos 3)).mpr hle1
  · intro v; simp only [L, simpleLibsV5, id_eq, sub_self, abs_zero]; positivity
  · intro _ x _ _; simp [L, simpleLibsV5]
  · intro _ R S hR hS atRow V axRow
    dsimp only [L, simpleLibsV5, IsEinsum3Result]
    left
    exact ⟨fun i => (leftDotTree hS (V i) axRow).evalRN M,
      fun i => ⟨leftDotTree hS (V i) axRow, by rw [leftDotTree_leafPairs], rfl⟩,
      ⟨leftDotTree hR atRow _, by rw [leftDotTree_leafPairs], rfl⟩⟩

end NSOrbit
