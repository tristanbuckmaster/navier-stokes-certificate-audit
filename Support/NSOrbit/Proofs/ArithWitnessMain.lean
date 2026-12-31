import NSOrbit.Statements.ArithModel

open scoped Classical

namespace NSOrbit.ArithWitnessMain

def IsBinFloat (p : ℕ) (eMin : ℤ) (x : ℝ) : Prop :=
  ∃ M e : ℤ, |M| ≤ (2 : ℤ) ^ p - 1 ∧ eMin ≤ e ∧ x = (M : ℝ) * (2 : ℝ) ^ e

def IsEvenBinFloat (p : ℕ) (eMin : ℤ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ M e : ℤ, Even M ∧ |M| ≤ (2 : ℤ) ^ p - 1 ∧ eMin ≤ e ∧
    ((2 : ℤ) ^ (p - 1) ≤ |M| ∨ e = eMin) ∧ x = (M : ℝ) * (2 : ℝ) ^ e

private lemma isBinFloat_neg {p : ℕ} {eMin : ℤ} {x : ℝ} (hx : IsBinFloat p eMin x) :
    IsBinFloat p eMin (-x) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  refine ⟨-M, e, by simpa [abs_neg] using hM, he, ?_⟩
  push_cast; ring

private lemma isEvenBinFloat_neg {p : ℕ} {eMin : ℤ} {x : ℝ} (hx : IsEvenBinFloat p eMin x) :
    IsEvenBinFloat p eMin (-x) := by
  rcases hx with rfl | ⟨M, e, hE, hM, he, hcan, rfl⟩
  · exact Or.inl (by simp)
  · refine Or.inr ⟨-M, e, hE.neg, by simpa [abs_neg] using hM, he, by simpa [abs_neg] using hcan, ?_⟩
    push_cast; ring

private lemma two_zpow_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) e

private lemma two_pow_pred_le_pred {p : ℕ} (hp : 2 ≤ p) :
    (2 : ℤ) ^ (p - 1) ≤ (2 : ℤ) ^ p - 1 := by
  have h1 : (2 : ℤ) ^ p = 2 * (2 : ℤ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  have h2 : (1 : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
    exact one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
  linarith

private lemma even_two_pow_pred {p : ℕ} (hp : 2 ≤ p) : Even ((2 : ℤ) ^ (p - 1)) := by
  have hpos : 0 < p - 1 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hk, pow_succ]
  exact even_two.mul_left _

private lemma exp_floor_log2_bracket {x : ℝ} (hx : 0 < x) :
    (2 : ℝ) ^ ⌊Real.log x / Real.log 2⌋ ≤ x ∧
    x < (2 : ℝ) ^ (⌊Real.log x / Real.log 2⌋ + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set k : ℤ := ⌊Real.log x / Real.log 2⌋
  have h1 : (k : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
  have h2 : Real.log x / Real.log 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hm1 : (k : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).mp h1
  have hm2 : Real.log x < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp h2
  constructor
  · have h := Real.exp_le_exp.mpr hm1
    rw [Real.exp_log hx] at h
    have hpow : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
    rwa [hpow] at h
  · have h := Real.exp_lt_exp.mpr hm2
    rw [Real.exp_log hx] at h
    have hpow : Real.exp (((k : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (k + 1) := by
      have : ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
    rwa [hpow] at h

noncomputable def binExp (p : ℕ) (eMin : ℤ) (x : ℝ) : ℤ :=
  if x < (2 : ℝ) ^ (eMin + p) then eMin
  else ⌊Real.log x / Real.log 2⌋ - ((p : ℤ) - 1)

noncomputable def binMant (p : ℕ) (eMin : ℤ) (x : ℝ) : ℤ :=
  ⌊x / (2 : ℝ) ^ binExp p eMin x⌋

private lemma bracket_spec {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    let e := binExp p eMin x
    let m := binMant p eMin x
    let lo := (m : ℝ) * (2 : ℝ) ^ e
    let hi := ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e
    eMin ≤ e ∧ 0 ≤ m ∧ m ≤ (2 : ℤ) ^ p - 1 ∧
    lo ≤ x ∧ x < hi ∧ hi - lo = (2 : ℝ) ^ e ∧
    IsBinFloat p eMin lo ∧ IsBinFloat p eMin hi ∧
    (Even m → IsEvenBinFloat p eMin lo) ∧
    (Even (m + 1) → IsEvenBinFloat p eMin hi) ∧
    (∀ f : ℝ, IsBinFloat p eMin f → f ≤ lo ∨ hi ≤ f) := by
  dsimp only
  set e := binExp p eMin x
  set m := binMant p eMin x
  set lo := (m : ℝ) * (2 : ℝ) ^ e
  set hi := ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e
  have he_pos : 0 < (2 : ℝ) ^ e := two_zpow_pos e
  have hlo_le : lo ≤ x := by
    have := (le_div_iff₀ he_pos).mp (Int.floor_le (x / (2 : ℝ) ^ e))
    exact this
  have hx_lt_hi : x < hi := by
    have h := (div_lt_iff₀ he_pos).mp (Int.lt_floor_add_one (x / (2 : ℝ) ^ e))
    change x < ((m : ℝ) + 1) * (2 : ℝ) ^ e at h
    simpa [hi, Int.cast_add, Int.cast_one] using h
  have hdiff : hi - lo = (2 : ℝ) ^ e := by
    simp only [hi, lo, Int.cast_add, Int.cast_one]; ring
  have hm_nn : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg hx he_pos.le)
  have hkey : eMin ≤ e ∧ m ≤ (2 : ℤ) ^ p - 1 ∧ ((2 : ℤ) ^ (p - 1) ≤ m ∨ e = eMin) ∧
      (∀ f : ℝ, IsBinFloat p eMin f → f ≤ lo ∨ hi ≤ f) := by
    by_cases hsub : x < (2 : ℝ) ^ (eMin + p)
    · have he_eq : e = eMin := if_pos hsub
      have hdiv_lt : x / (2 : ℝ) ^ e < ((2 : ℤ) ^ p : ℝ) := by
        rw [div_lt_iff₀ he_pos, he_eq]
        have hpow : ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ eMin = (2 : ℝ) ^ (eMin + p) := by
          rw [show ((2 : ℤ) ^ p : ℝ) = (2 : ℝ) ^ (p : ℤ) by push_cast; rw [zpow_natCast],
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
        rwa [hpow]
      have hm_lt : m < (2 : ℤ) ^ p :=
        Int.floor_lt.mpr (by simpa [Int.cast_pow, Int.cast_ofNat] using hdiv_lt)
      refine ⟨he_eq.ge, by omega, Or.inr he_eq, fun f hf => ?_⟩
      rcases hf with ⟨M, e', _, he', rfl⟩
      have hnn : 0 ≤ e' - eMin := by omega
      let q : ℤ := M * (2 : ℤ) ^ (e' - eMin).toNat
      have hf_eq : (M : ℝ) * (2 : ℝ) ^ e' = (q : ℝ) * (2 : ℝ) ^ e := by
        rw [he_eq]
        simp only [q, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc]
        congr 1
        rw [← zpow_natCast (2 : ℝ) (e' - eMin).toNat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [hf_eq]
      rcases le_or_gt q m with hle | hgt
      · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) he_pos.le)
      · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m + 1 ≤ q by omega)) he_pos.le)
    · have hnorm : (2 : ℝ) ^ (eMin + p) ≤ x := not_lt.mp hsub
      have hx_pos : 0 < x := lt_of_lt_of_le (two_zpow_pos _) hnorm
      have ⟨h2k_le, hx_lt_2k1⟩ := exp_floor_log2_bracket hx_pos
      set k : ℤ := ⌊Real.log x / Real.log 2⌋
      have he_eq : e = k - ((p : ℤ) - 1) := if_neg hsub
      have hk_ge : eMin + (p : ℤ) ≤ k := by
        have hlt : (2 : ℝ) ^ (eMin + (p : ℤ)) < (2 : ℝ) ^ (k + 1) := hnorm.trans_lt hx_lt_2k1
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
        omega
      have he_ge : eMin + 1 ≤ e := by omega
      have hlo_bound : ((2 : ℤ) ^ (p - 1) : ℝ) ≤ x / (2 : ℝ) ^ e := by
        rw [le_div_iff₀ he_pos]
        have hpow : ((2 : ℤ) ^ (p - 1) : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ k := by
          rw [show ((2 : ℤ) ^ (p - 1) : ℝ) = (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) by
                push_cast; rw [zpow_natCast],
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rwa [hpow]
      have hhi_bound : x / (2 : ℝ) ^ e < ((2 : ℤ) ^ p : ℝ) := by
        rw [div_lt_iff₀ he_pos]
        have hpow : ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ (k + 1) := by
          rw [show ((2 : ℤ) ^ p : ℝ) = (2 : ℝ) ^ (p : ℤ) by push_cast; rw [zpow_natCast],
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rwa [hpow]
      have hm_ge : (2 : ℤ) ^ (p - 1) ≤ m :=
        Int.le_floor.mpr (by simpa [Int.cast_pow, Int.cast_ofNat] using hlo_bound)
      have hm_lt : m < (2 : ℤ) ^ p :=
        Int.floor_lt.mpr (by simpa [Int.cast_pow, Int.cast_ofNat] using hhi_bound)
      refine ⟨by omega, by omega, Or.inl hm_ge, fun f hf => ?_⟩
      rcases hf with ⟨M, e', hM, he', rfl⟩
      by_cases hee : e ≤ e'
      · let q : ℤ := M * (2 : ℤ) ^ (e' - e).toNat
        have hf_eq : (M : ℝ) * (2 : ℝ) ^ e' = (q : ℝ) * (2 : ℝ) ^ e := by
          simp only [q, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc]
          congr 1
          rw [← zpow_natCast (2 : ℝ) (e' - e).toNat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rw [hf_eq]
        rcases le_or_gt q m with hle | hgt
        · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) he_pos.le)
        · exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast (show m + 1 ≤ q by omega)) he_pos.le)
      · left
        have he'_le : e' ≤ e - 1 := by omega
        have hM_le : (M : ℝ) ≤ ((2 : ℤ) ^ p : ℝ) := by
          have : M ≤ |M| := le_abs_self M
          exact_mod_cast (show M ≤ (2 : ℤ) ^ p by omega)
        have hpow_le : (2 : ℝ) ^ e' ≤ (2 : ℝ) ^ (e - 1) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he'_le
        have hprod : ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ (e - 1) = ((2 : ℤ) ^ (p - 1) : ℝ) * (2 : ℝ) ^ e := by
          rw [show ((2 : ℤ) ^ p : ℝ) = (2 : ℝ) ^ (p : ℤ) by push_cast; rw [zpow_natCast],
              show ((2 : ℤ) ^ (p - 1) : ℝ) = (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) by
                push_cast; rw [zpow_natCast],
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
              ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        calc (M : ℝ) * (2 : ℝ) ^ e'
            ≤ ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ e' :=
              mul_le_mul_of_nonneg_right hM_le (two_zpow_pos e').le
          _ ≤ ((2 : ℤ) ^ p : ℝ) * (2 : ℝ) ^ (e - 1) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = ((2 : ℤ) ^ (p - 1) : ℝ) * (2 : ℝ) ^ e := hprod
          _ ≤ (m : ℝ) * (2 : ℝ) ^ e :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge) he_pos.le
  rcases hkey with ⟨he_ge, hm_le, hcan, hgap⟩
  have hlo_mem : IsBinFloat p eMin lo :=
    ⟨m, e, by rwa [abs_of_nonneg hm_nn], he_ge, rfl⟩
  have hhi_mem : IsBinFloat p eMin hi := by
    by_cases htop : m + 1 ≤ (2 : ℤ) ^ p - 1
    · exact ⟨m + 1, e, by rwa [abs_of_nonneg (by omega)], he_ge, rfl⟩
    · have hm1 : m + 1 = (2 : ℤ) ^ p := by omega
      refine ⟨(2 : ℤ) ^ (p - 1), e + 1, ?_, by omega, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact two_pow_pred_le_pred hp
      · simp only [hi, hm1]
        push_cast
        rw [show (2 : ℝ) ^ p = (2 : ℝ) ^ (p : ℤ) by rw [zpow_natCast],
            show (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) by rw [zpow_natCast],
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
  have hlo_even : Even m → IsEvenBinFloat p eMin lo := fun hE => by
    by_cases hm0 : m = 0
    · exact Or.inl (by simp [lo, hm0])
    · exact Or.inr ⟨m, e, hE, by rwa [abs_of_nonneg hm_nn], he_ge,
        by rwa [abs_of_nonneg hm_nn], rfl⟩
  have hhi_even : Even (m + 1) → IsEvenBinFloat p eMin hi := fun hE => by
    by_cases htop : m + 1 ≤ (2 : ℤ) ^ p - 1
    · exact Or.inr ⟨m + 1, e, hE, by rwa [abs_of_nonneg (by omega)], he_ge, by
        rw [abs_of_nonneg (by omega)]
        rcases hcan with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr h2, rfl⟩
    · have hm1 : m + 1 = (2 : ℤ) ^ p := by omega
      refine Or.inr ⟨(2 : ℤ) ^ (p - 1), e + 1, even_two_pow_pred hp, ?_, by omega, ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact two_pow_pred_le_pred hp
      · exact Or.inl (by rw [abs_of_nonneg (by positivity)])
      · simp only [hi, hm1]
        push_cast
        rw [show (2 : ℝ) ^ p = (2 : ℝ) ^ (p : ℤ) by rw [zpow_natCast],
            show (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ ((p - 1 : ℕ) : ℤ) by rw [zpow_natCast],
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
  exact ⟨he_ge, hm_nn, hm_le, hlo_le, hx_lt_hi, hdiff, hlo_mem, hhi_mem, hlo_even, hhi_even, hgap⟩

noncomputable def binRNPos (p : ℕ) (eMin : ℤ) (x : ℝ) : ℝ :=
  let e := binExp p eMin x
  let m := binMant p eMin x
  let lo := (m : ℝ) * (2 : ℝ) ^ e
  let hi := ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e
  if 2 * (x - lo) < (2 : ℝ) ^ e then lo
  else if (2 : ℝ) ^ e < 2 * (x - lo) then hi
  else if Even m then lo else hi

noncomputable def binRN (p : ℕ) (eMin : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ x then binRNPos p eMin x else -binRNPos p eMin (-x)

noncomputable def binRU (p : ℕ) (eMin : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    let e := binExp p eMin x
    let m := binMant p eMin x
    let lo := (m : ℝ) * (2 : ℝ) ^ e
    let hi := ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e
    if x = lo then lo else hi
  else
    (-(binMant p eMin (-x) : ℝ)) * (2 : ℝ) ^ binExp p eMin (-x)

private lemma binRNPos_spec {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    IsBinFloat p eMin (binRNPos p eMin x) ∧
    (∀ f : ℝ, IsBinFloat p eMin f → |binRNPos p eMin x - x| ≤ |f - x|) ∧
    (∀ f : ℝ, IsBinFloat p eMin f → |f - x| = |binRNPos p eMin x - x| →
      f ≠ binRNPos p eMin x → IsEvenBinFloat p eMin (binRNPos p eMin x)) := by
  have ⟨_, _, _, hlo_le, hx_lt_hi, hdiff, hlo_mem, hhi_mem, hlo_even, hhi_even, hgap⟩ :=
    bracket_spec hp eMin hx
  set e := binExp p eMin x
  set m := binMant p eMin x
  set lo := (m : ℝ) * (2 : ℝ) ^ e
  set hi := ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e
  have hrn_eq : binRNPos p eMin x =
      if 2 * (x - lo) < (2 : ℝ) ^ e then lo
      else if (2 : ℝ) ^ e < 2 * (x - lo) then hi
      else if Even m then lo else hi := rfl
  have hlo_dist : |lo - x| = x - lo := by rw [abs_of_nonpos (by linarith)]; ring
  have hhi_dist : |hi - x| = hi - x := abs_of_nonneg (by linarith)
  have hdist_f : ∀ f : ℝ, IsBinFloat p eMin f →
      (f ≤ lo ∧ x - lo ≤ |f - x|) ∨ (hi ≤ f ∧ hi - x ≤ |f - x|) := fun f hf => by
    rcases hgap f hf with h1 | h2
    · exact Or.inl ⟨h1, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    · exact Or.inr ⟨h2, by rw [abs_of_nonneg (by linarith)]; linarith⟩
  rw [hrn_eq]
  split_ifs with h1 h2 h3
  · refine ⟨hlo_mem, fun f hf => ?_, fun f hf heq hne => ?_⟩
    · rw [hlo_dist]
      rcases hdist_f f hf with ⟨_, hle⟩ | ⟨_, hle⟩ <;> linarith
    · rw [hlo_dist] at heq
      rcases hdist_f f hf with ⟨hfl, _⟩ | ⟨_, hle⟩
      · have : f = lo := by
          rw [abs_of_nonpos (by linarith)] at heq; linarith
        exact absurd this hne
      · linarith
  · refine ⟨hhi_mem, fun f hf => ?_, fun f hf heq hne => ?_⟩
    · rw [hhi_dist]
      rcases hdist_f f hf with ⟨_, hle⟩ | ⟨_, hle⟩ <;> linarith
    · rw [hhi_dist] at heq
      rcases hdist_f f hf with ⟨_, hle⟩ | ⟨hfh, _⟩
      · linarith
      · have : f = hi := by
          rw [abs_of_nonneg (by linarith)] at heq; linarith
        exact absurd this hne
  · refine ⟨hlo_mem, fun f hf => ?_, fun _ _ _ _ => hlo_even h3⟩
    rw [hlo_dist]
    rcases hdist_f f hf with ⟨_, hle⟩ | ⟨_, hle⟩ <;> linarith
  · have hodd_even : Even (m + 1) := by
      have ho : Odd m := Int.not_even_iff_odd.mp h3
      exact ho.add_odd odd_one
    refine ⟨hhi_mem, fun f hf => ?_, fun _ _ _ _ => hhi_even hodd_even⟩
    rw [hhi_dist]
    rcases hdist_f f hf with ⟨_, hle⟩ | ⟨_, hle⟩ <;> linarith

private lemma binRN_spec {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) :
    (∀ x : ℝ, IsBinFloat p eMin (binRN p eMin x)) ∧
    (∀ x f : ℝ, IsBinFloat p eMin f → |binRN p eMin x - x| ≤ |f - x|) ∧
    (∀ x f : ℝ, IsBinFloat p eMin f → |f - x| = |binRN p eMin x - x| →
      f ≠ binRN p eMin x → IsEvenBinFloat p eMin (binRN p eMin x)) := by
  refine ⟨fun x => ?_, fun x f hf => ?_, fun x f hf heq hne => ?_⟩
  · unfold binRN
    split_ifs with hx
    · exact (binRNPos_spec hp eMin hx).1
    · exact isBinFloat_neg (binRNPos_spec hp eMin (by linarith)).1
  · unfold binRN
    split_ifs with hx
    · exact (binRNPos_spec hp eMin hx).2.1 f hf
    · have h := (binRNPos_spec hp eMin (by linarith : 0 ≤ -x)).2.1 (-f) (isBinFloat_neg hf)
      have h1 : |-binRNPos p eMin (-x) - x| = |binRNPos p eMin (-x) - (-x)| := by
        rw [show -binRNPos p eMin (-x) - x = -(binRNPos p eMin (-x) - (-x)) by ring, abs_neg]
      have h2 : |-f - (-x)| = |f - x| := by
        rw [show -f - (-x) = -(f - x) by ring, abs_neg]
      linarith
  · unfold binRN at heq hne ⊢
    by_cases hx : 0 ≤ x
    · simp only [if_pos hx] at heq hne ⊢
      exact (binRNPos_spec hp eMin hx).2.2 f hf heq hne
    · simp only [if_neg hx] at heq hne ⊢
      have h1 : |-binRNPos p eMin (-x) - x| = |binRNPos p eMin (-x) - (-x)| := by
        rw [show -binRNPos p eMin (-x) - x = -(binRNPos p eMin (-x) - (-x)) by ring, abs_neg]
      have h2 : |-f - (-x)| = |f - x| := by
        rw [show -f - (-x) = -(f - x) by ring, abs_neg]
      have hne' : -f ≠ binRNPos p eMin (-x) := fun h => hne (by linarith)
      exact isEvenBinFloat_neg ((binRNPos_spec hp eMin (by linarith : 0 ≤ -x)).2.2
        (-f) (isBinFloat_neg hf) (by linarith) hne')

private lemma binRU_spec {p : ℕ} (hp : 2 ≤ p) (eMin : ℤ) :
    (∀ x : ℝ, IsBinFloat p eMin (binRU p eMin x)) ∧
    (∀ x : ℝ, x ≤ binRU p eMin x) ∧
    (∀ x f : ℝ, IsBinFloat p eMin f → x ≤ f → binRU p eMin x ≤ f) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x f hf hxf => ?_⟩
  · unfold binRU
    split_ifs with hx
    · have ⟨_, _, _, _, _, _, hlo_mem, hhi_mem, _, _, _⟩ := bracket_spec hp eMin hx
      dsimp only
      split_ifs
      · exact hlo_mem
      · exact hhi_mem
    · have ⟨_, _, _, _, _, _, hlo_mem, _, _, _, _⟩ := bracket_spec hp eMin (by linarith : 0 ≤ -x)
      have := isBinFloat_neg hlo_mem
      simpa [neg_mul] using this
  · unfold binRU
    split_ifs with hx
    · have ⟨_, _, _, _, hx_lt_hi, _, _, _, _, _, _⟩ := bracket_spec hp eMin hx
      dsimp only
      split_ifs with heq
      · exact heq.le
      · exact hx_lt_hi.le
    · have ⟨_, _, _, hlo_le, _, _, _, _, _, _, _⟩ := bracket_spec hp eMin (by linarith : 0 ≤ -x)
      linarith
  · unfold binRU
    split_ifs with hx
    · have ⟨_, _, _, hlo_le, _, _, _, _, _, _, hgap⟩ := bracket_spec hp eMin hx
      dsimp only
      split_ifs with heq
      · linarith
      · rcases hgap f hf with hfl | hfh
        · have : x = (binMant p eMin x : ℝ) * (2 : ℝ) ^ binExp p eMin x := by linarith
          exact absurd this heq
        · exact hfh
    · have ⟨_, _, _, _, hx_lt_hi, _, _, _, _, _, hgap⟩ :=
        bracket_spec hp eMin (by linarith : 0 ≤ -x)
      rcases hgap (-f) (isBinFloat_neg hf) with hfl | hfh
      · linarith
      · linarith

end NSOrbit.ArithWitnessMain

namespace NSOrbit

open NSOrbit.ArithWitnessMain

theorem arith_model_nonempty : ARITH_MODEL_NONEMPTY := by
  have h64_rn := binRN_spec (by norm_num : 2 ≤ 53) (-1074)
  have h64_ru := binRU_spec (by norm_num : 2 ≤ 53) (-1074)
  have h32_rn := binRN_spec (by norm_num : 2 ≤ 24) (-149)
  let rn64 : ℝ → ℝ := binRN 53 (-1074)
  let ru64 : ℝ → ℝ := binRU 53 (-1074)
  let rn32 : ℝ → ℝ := binRN 24 (-149)
  have hrn64_mem : ∀ x, IsFloat64Unbounded (rn64 x) := h64_rn.1
  have hru64_mem : ∀ x, IsFloat64Unbounded (ru64 x) := h64_ru.1
  have hzero : IsFloat64 0 :=
    ⟨⟨0, -1074, by norm_num, le_rfl, by norm_num⟩, by
      unfold omegaMax
      simp only [abs_zero]
      exact sub_nonneg.mpr
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (971 : ℤ) ≤ 1024))⟩
  let divFn : Float64Val → Float64Val → Float64Val := fun a b =>
    match a, b with
    | .finite x _, .finite y _ =>
        if y = 0 then if x = 0 then .nan else .posInf
        else roundRNVal rn64 hrn64_mem (x / y)
    | .finite _ _, .posInf => .finite 0 hzero
    | .finite _ _, .negInf => .finite 0 hzero
    | .posInf, .finite y _ => if y = 0 then .posInf else if 0 < y then .posInf else .negInf
    | .negInf, .finite y _ => if y = 0 then .posInf else if 0 < y then .negInf else .posInf
    | _, _ => .nan
  refine ⟨{
    rn := rn64
    rn_mem := hrn64_mem
    rn_nearest := h64_rn.2.1
    rn_tie_even := h64_rn.2.2
    ru := ru64
    ru_mem := hru64_mem
    ru_ge := h64_ru.2.1
    ru_least := h64_ru.2.2
    add_rn := ieeeAdd (roundRNVal rn64 hrn64_mem)
    sub_rn := fun a b => ieeeAdd (roundRNVal rn64 hrn64_mem) a b.neg
    mul_rn := ieeeMul (roundRNVal rn64 hrn64_mem)
    div_rn := divFn
    sqrt_rn := fun a => match a with
      | .finite x _ => if 0 ≤ x then roundRNVal rn64 hrn64_mem (Real.sqrt x) else .nan
      | .posInf => .posInf
      | .negInf => .nan
      | .nan => .nan
    fma_rn := ieeeFma (roundRNVal rn64 hrn64_mem)
    add_ru := ieeeAdd (roundRUVal ru64 hru64_mem)
    mul_ru := ieeeMul (roundRUVal ru64 hru64_mem)
    fma_ru := ieeeFma (roundRUVal ru64 hru64_mem)
    rn32 := rn32
    add_rn_eq := fun _ _ => rfl
    sub_rn_eq := fun _ _ => rfl
    mul_rn_eq := fun _ _ => rfl
    fma_rn_eq := fun _ _ _ => rfl
    add_ru_eq := fun _ _ => rfl
    mul_ru_eq := fun _ _ => rfl
    fma_ru_eq := fun _ _ _ => rfl
    div_rn_fin := fun a ha b hb hne => by simp [divFn, hne]
    div_rn_fin_zero_zero := fun _ _ => by simp [divFn]
    div_rn_fin_zero_ne := fun a _ _ hne => Or.inl (by simp [divFn, hne])
    div_rn_nan_left := fun b => by cases b <;> rfl
    div_rn_nan_right := fun a => by cases a <;> rfl
    div_rn_fin_posInf := fun _ _ => rfl
    div_rn_fin_negInf := fun _ _ => rfl
    div_rn_posInf_fin_ne := fun b _ hne => by simp [divFn, hne]
    div_rn_negInf_fin_ne := fun b _ hne => by simp [divFn, hne]
    div_rn_posInf_zero := fun _ => Or.inl (by simp [divFn])
    div_rn_negInf_zero := fun _ => Or.inl (by simp [divFn])
    div_rn_posInf_posInf := rfl
    div_rn_posInf_negInf := rfl
    div_rn_negInf_posInf := rfl
    div_rn_negInf_negInf := rfl
    sqrt_rn_eq := fun _ => rfl
    rn32_mem := h32_rn.1
    rn32_nearest := h32_rn.2.1
    rn32_tie_even := h32_rn.2.2
  }⟩

end NSOrbit
