import Mathlib
import NSOrbit.Statements.ArithModel
import NSOrbit.Proofs.Rnd01Main

namespace NSOrbit.Rnd04Main

private lemma two_pos : (0 : ℝ) < 2 := by norm_num
private lemma two_ne_zero : (2 : ℝ) ≠ 0 := by norm_num
private lemma one_le_two : (1 : ℝ) ≤ 2 := by norm_num
private lemma zpow_two_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos two_pos e
private lemma zpow_two_add (a b : ℤ) : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  zpow_add₀ two_ne_zero a b

private lemma omegaMax_eq_mul :
    omegaMax = (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) := by
  unfold omegaMax
  have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
    rw [← zpow_two_add]; norm_num
  rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num,
    sub_mul, one_mul, hpow]

private lemma omegaMax_pos : 0 < omegaMax := by
  rw [omegaMax_eq_mul]
  exact mul_pos (by norm_num) (zpow_two_pos 971)

private lemma pow970_le_pow971 : (2 : ℝ) ^ (970 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
  zpow_le_zpow_right₀ one_le_two (by norm_num)

private lemma pow970_lt_pow971 : (2 : ℝ) ^ (970 : ℤ) < (2 : ℝ) ^ (971 : ℤ) :=
  zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

private lemma sub_pow971_add_pow970_le :
    omegaMax - (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (970 : ℤ) ≤ omegaMax := by
  rw [sub_add_eq_add_sub, sub_le_iff_le_add]
  exact add_le_add_right pow970_le_pow971 omegaMax

private lemma pow971_le_omegaMax : (2 : ℝ) ^ (971 : ℤ) ≤ omegaMax := by
  rw [omegaMax_eq_mul]
  have h1 : (1 : ℝ) ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) := by norm_num
  calc (2 : ℝ) ^ (971 : ℤ) = 1 * (2 : ℝ) ^ (971 : ℤ) := (one_mul _).symm
    _ ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) :=
        mul_le_mul_of_nonneg_right h1 (zpow_two_pos 971).le

private lemma pow970_le_omegaMax : (2 : ℝ) ^ (970 : ℤ) ≤ omegaMax :=
  le_trans pow970_le_pow971 pow971_le_omegaMax

private lemma omegaMax_lt_pow1024 : omegaMax < (2 : ℝ) ^ (1024 : ℤ) := by
  unfold omegaMax
  exact sub_lt_self _ (zpow_two_pos 971)

private lemma omegaMax_add_omegaMax_ge : (2 : ℝ) ^ (1024 : ℤ) ≤ omegaMax + omegaMax := by
  have h972 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
    rw [show (972 : ℤ) = 1 + 971 by norm_num, zpow_two_add, zpow_one]; ring
  have hle : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) :=
    zpow_le_zpow_right₀ one_le_two (by norm_num)
  have h1 : omegaMax + omegaMax =
      (2 : ℝ) ^ (1024 : ℤ) + ((2 : ℝ) ^ (1024 : ℤ) - ((2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ))) := by
    unfold omegaMax; ring
  rw [h1, h972]
  exact le_add_of_nonneg_right (sub_nonneg.mpr hle)

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma isFloat64Unbounded_zpow (k : ℤ) (hk : (-1074 : ℤ) ≤ k) :
    IsFloat64Unbounded ((2 : ℝ) ^ k) :=
  ⟨1, k, by norm_num, hk, by simp⟩

private lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) :
    IsFloat64Unbounded (-x) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  exact ⟨-M, e, by simpa [abs_neg] using hM, he, by push_cast; ring⟩

private lemma isFloat64Unbounded_of_mul_zpow (k m : ℤ) (hk : (-1074 : ℤ) ≤ k)
    (hb : |(m : ℝ) * (2 : ℝ) ^ k| ≤ (2 : ℝ) ^ (k + 53)) :
    IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ k) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_two_pos k
  have hmr : |(m : ℝ)| ≤ ((2 : ℤ) ^ 53 : ℝ) := by
    rw [abs_mul, abs_of_pos hpos, zpow_two_add] at hb
    have h1 : (2 : ℝ) ^ (53 : ℤ) = ((2 : ℤ) ^ 53 : ℝ) := by norm_num
    rw [h1] at hb; nlinarith
  have hm : |m| ≤ (2 : ℤ) ^ 53 := by exact_mod_cast hmr
  by_cases hlt : |m| ≤ (2 : ℤ) ^ 53 - 1
  · exact ⟨m, k, hlt, hk, rfl⟩
  · have heq : |m| = (2 : ℤ) ^ 53 := by omega
    rcases (abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ 53)).mp heq with rfl | rfl
    · refine ⟨(2 : ℤ) ^ 52, k + 1, by norm_num, by omega, ?_⟩
      rw [zpow_two_add]; norm_num; ring
    · refine ⟨-(2 : ℤ) ^ 52, k + 1, by norm_num, by omega, ?_⟩
      rw [zpow_two_add]; norm_num; ring

private lemma isFloat64Unbounded_of_mult {x : ℝ} {k : ℤ} (hk : (-1074 : ℤ) ≤ k)
    (hmult : ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ k)
    (hb : |x| ≤ (2 : ℝ) ^ (k + 53)) :
    IsFloat64Unbounded x := by
  rcases hmult with ⟨m, rfl⟩
  exact isFloat64Unbounded_of_mul_zpow k m hk hb

private def IsCanon (M e : ℤ) : Prop :=
  M ≠ 0 ∧ |M| ≤ (2 : ℤ) ^ 53 - 1 ∧ (-1074 : ℤ) ≤ e ∧ ((2 : ℤ) ^ 52 ≤ |M| ∨ e = -1074)

private lemma exists_canon_aux :
    ∀ (n : ℕ) (M e : ℤ),
      M ≠ 0 → |M| ≤ (2 : ℤ) ^ 53 - 1 → (-1074 : ℤ) ≤ e → (e + 1074).toNat = n →
      ∃ M' e' : ℤ, IsCanon M' e' ∧ (M : ℝ) * (2 : ℝ) ^ e = (M' : ℝ) * (2 : ℝ) ^ e' := by
  intro n
  induction n with
  | zero =>
    intro M e hM0 hM he hn
    exact ⟨M, e, ⟨hM0, hM, he, Or.inr (by omega)⟩, rfl⟩
  | succ n ih =>
    intro M e hM0 hM he hn
    by_cases hnorm : (2 : ℤ) ^ 52 ≤ |M|
    · exact ⟨M, e, ⟨hM0, hM, he, Or.inl hnorm⟩, rfl⟩
    · have hM2 : |2 * M| ≤ (2 : ℤ) ^ 53 - 1 := by
        have : |M| < (2 : ℤ) ^ 52 := lt_of_not_ge hnorm
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; omega
      rcases ih (2 * M) (e - 1) (by omega) hM2 (by omega) (by omega) with ⟨M', e', hc, heq⟩
      refine ⟨M', e', hc, ?_⟩
      rw [← heq]
      have hpow : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
        calc (2 : ℝ) ^ e = (2 : ℝ) ^ ((1 : ℤ) + (e - 1)) := by ring_nf
          _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (e - 1) := zpow_two_add 1 (e - 1)
          _ = 2 * (2 : ℝ) ^ (e - 1) := by rw [zpow_one]
      rw [hpow]; push_cast; ring

private lemma exists_canon {x : ℝ} (hx : IsFloat64Unbounded x) (hx0 : x ≠ 0) :
    ∃ M e : ℤ, IsCanon M e ∧ x = (M : ℝ) * (2 : ℝ) ^ e := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  exact exists_canon_aux (e + 1074).toNat M e (fun h0 => hx0 (by simp [h0])) hM he rfl

private lemma canon_abs_lt {M e : ℤ} (hc : IsCanon M e) :
    |(M : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (e + 53) := by
  rw [abs_mul, abs_of_pos (zpow_two_pos e), zpow_two_add]
  have hM : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have : |M| < (2 : ℤ) ^ 53 := by have := hc.2.1; omega
    have h1 : |(M : ℝ)| < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast this
    simpa [show ((2 : ℤ) ^ 53 : ℝ) = (2 : ℝ) ^ (53 : ℤ) by norm_num] using h1
  nlinarith [zpow_two_pos e]

private lemma canon_abs_le_pred {M e : ℤ} (hc : IsCanon M e) :
    |(M : ℝ) * (2 : ℝ) ^ e| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
  rw [abs_mul, abs_of_pos (zpow_two_pos e)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc.2.1) (le_of_lt (zpow_two_pos e))

private lemma canon_exp_le {M₁ e₁ M₂ e₂ : ℤ} (hc₁ : IsCanon M₁ e₁) (hc₂ : IsCanon M₂ e₂)
    (hle : |(M₁ : ℝ) * (2 : ℝ) ^ e₁| ≤ |(M₂ : ℝ) * (2 : ℝ) ^ e₂|) :
    e₁ ≤ e₂ := by
  by_contra hgt
  push Not at hgt
  have hnorm₁ : (2 : ℤ) ^ 52 ≤ |M₁| := by
    rcases hc₁.2.2.2 with h | h
    · exact h
    · have := hc₂.2.2.1; omega
  have hlow : (2 : ℝ) ^ (e₁ + 52) ≤ |(M₁ : ℝ) * (2 : ℝ) ^ e₁| := by
    rw [abs_mul, abs_of_pos (zpow_two_pos e₁), zpow_two_add]
    have h1 : ((2 : ℤ) ^ 52 : ℝ) ≤ |(M₁ : ℝ)| := by exact_mod_cast hnorm₁
    have h2 : (2 : ℝ) ^ (52 : ℤ) = ((2 : ℤ) ^ 52 : ℝ) := by norm_num
    rw [h2]; nlinarith [zpow_two_pos e₁]
  have hhigh : |(M₂ : ℝ) * (2 : ℝ) ^ e₂| < (2 : ℝ) ^ (e₂ + 53) := canon_abs_lt hc₂
  have hpow : (2 : ℝ) ^ (e₂ + 53) ≤ (2 : ℝ) ^ (e₁ + 52) :=
    zpow_le_zpow_right₀ one_le_two (by omega)
  linarith

private lemma isMultiple_of_le {x : ℝ} {k e : ℤ} (hke : k ≤ e)
    (hx : ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ e) :
    ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ k := by
  rcases hx with ⟨m, rfl⟩
  refine ⟨m * (2 : ℤ) ^ (e - k).toNat, ?_⟩
  have hpow : (2 : ℝ) ^ (e - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ e := by
    rw [← zpow_two_add]; ring_nf
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ e - k), mul_assoc, hpow]

private lemma isMultiple_add {x y : ℝ} {k : ℤ}
    (hx : ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ k)
    (hy : ∃ m : ℤ, y = (m : ℝ) * (2 : ℝ) ^ k) :
    ∃ m : ℤ, x + y = (m : ℝ) * (2 : ℝ) ^ k := by
  rcases hx with ⟨mx, rfl⟩; rcases hy with ⟨my, rfl⟩
  exact ⟨mx + my, by push_cast; ring⟩

private lemma isMultiple_sub {x y : ℝ} {k : ℤ}
    (hx : ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ k)
    (hy : ∃ m : ℤ, y = (m : ℝ) * (2 : ℝ) ^ k) :
    ∃ m : ℤ, x - y = (m : ℝ) * (2 : ℝ) ^ k := by
  rcases hx with ⟨mx, rfl⟩; rcases hy with ⟨my, rfl⟩
  exact ⟨mx - my, by push_cast; ring⟩

private lemma grid_approx (k : ℤ) (x : ℝ) (hk : (-1074 : ℤ) ≤ k) (hx : |x| ≤ (2 : ℝ) ^ (k + 53)) :
    ∃ f : ℝ, IsFloat64Unbounded f ∧ |f - x| ≤ (2 : ℝ) ^ (k - 1) := by
  let s : ℝ := (2 : ℝ) ^ k
  have hs : 0 < s := zpow_two_pos k
  let m : ℤ := ⌊x / s + 1 / 2⌋
  have hm_le : (m : ℝ) ≤ x / s + 1 / 2 := Int.floor_le _
  have hm_gt : x / s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff : |(m : ℝ) - x / s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq : |x / s| ≤ (2 : ℝ) ^ 53 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have h1 : (2 : ℝ) ^ (k + 53) = (2 : ℝ) ^ 53 * s := by
      rw [zpow_two_add]; norm_num; ring
    linarith
  have hm_abs : |m| ≤ (2 : ℤ) ^ 53 := by
    rcases abs_le.mp hq with ⟨hq1, hq2⟩
    have hup : m < (2 : ℤ) ^ 53 + 1 := by
      have : (m : ℝ) < (((2 : ℤ) ^ 53 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hlo : -((2 : ℤ) ^ 53) - 1 < m := by
      have : (((-((2 : ℤ) ^ 53) - 1 : ℤ) : ℝ) < (m : ℝ)) := by push_cast; linarith
      exact_mod_cast this
    exact abs_le.mpr ⟨by omega, by omega⟩
  refine ⟨(m : ℝ) * s, isFloat64Unbounded_of_mul_zpow k m hk ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hs, zpow_two_add]
    have h1 : |(m : ℝ)| ≤ (2 : ℝ) ^ 53 := by
      have : |(m : ℝ)| ≤ ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast hm_abs
      simpa using this
    rw [show (2 : ℝ) ^ (53 : ℤ) = (2 : ℝ) ^ 53 by norm_num]; nlinarith
  · calc |(m : ℝ) * s - x|
        = |(m : ℝ) - x / s| * s := by
          rw [show (m : ℝ) * s - x = ((m : ℝ) - x / s) * s by field_simp, abs_mul, abs_of_pos hs]
      _ ≤ (1 / 2) * s := mul_le_mul_of_nonneg_right hdiff (le_of_lt hs)
      _ = (2 : ℝ) ^ (k - 1) := by
          calc (1 / 2 : ℝ) * (2 : ℝ) ^ k
              = (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ k := by rw [zpow_neg_one]; norm_num
            _ = (2 : ℝ) ^ ((-1 : ℤ) + k) := (zpow_two_add (-1) k).symm
            _ = (2 : ℝ) ^ (k - 1) := by ring_nf

private lemma exists_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ j : ℤ, (2 : ℝ) ^ j ≤ x ∧ x < (2 : ℝ) ^ (j + 1) := by
  let j : ℤ := ⌊Real.log x / Real.log 2⌋
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (j : ℝ) ≤ Real.log x / Real.log 2 := Int.floor_le _
  have hhi : Real.log x / Real.log 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨j, ?_, ?_⟩
  · have h2 := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hlo)
    rw [Real.exp_log hx] at h2
    calc (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_intCast 2 j).symm
      _ = Real.exp ((j : ℝ) * Real.log 2) := by rw [Real.rpow_def_of_pos two_pos]; ring_nf
      _ ≤ x := h2
  · have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp hhi)
    rw [Real.exp_log hx] at h2
    calc x < Real.exp (((j : ℝ) + 1) * Real.log 2) := h2
      _ = (2 : ℝ) ^ ((j + 1 : ℤ) : ℝ) := by
          rw [Real.rpow_def_of_pos two_pos]; push_cast; ring_nf
      _ = (2 : ℝ) ^ (j + 1) := Real.rpow_intCast 2 (j + 1)

private lemma exists_fact4 (M : ArithModel)
    {x : ℝ} {k : ℤ} (hk : (-1074 : ℤ) ≤ k)
    (hmult : ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ k)
    (hnot : ¬IsFloat64Unbounded x) :
    ∃ t : ℤ,
      (2 : ℝ) ^ (t + 52) ≤ |x| ∧
      |x| < (2 : ℝ) ^ (t + 53) ∧
      k + 1 ≤ t ∧
      (∃ m : ℤ, M.rn x = (m : ℝ) * (2 : ℝ) ^ t) ∧
      |M.rn x - x| ≤ (2 : ℝ) ^ (t - 1) := by
  have ⟨hmono, _, hid, hnear⟩ := (rnd_01 M).1
  have hx0 : x ≠ 0 := fun h => hnot (by rw [h]; exact isFloat64Unbounded_zero)
  rcases exists_zpow_bracket (abs_pos.mpr hx0) with ⟨s, hs_lo, hs_hi⟩
  let t : ℤ := s - 52
  have hlo : (2 : ℝ) ^ (t + 52) ≤ |x| := by simpa [t] using hs_lo
  have hhi : |x| < (2 : ℝ) ^ (t + 53) := by
    simpa [t, show s - 52 + 53 = s + 1 by omega] using hs_hi
  have hkt : k + 1 ≤ t := by
    by_contra h; push Not at h
    exact hnot (isFloat64Unbounded_of_mult hk hmult
      (le_trans (le_of_lt hhi) (zpow_le_zpow_right₀ one_le_two (by omega))))
  have ht : (-1074 : ℤ) ≤ t := by omega
  have hlow_mem : IsFloat64Unbounded ((2 : ℝ) ^ (t + 52)) :=
    isFloat64Unbounded_zpow (t + 52) (by omega)
  have hhigh_mem : IsFloat64Unbounded ((2 : ℝ) ^ (t + 53)) :=
    isFloat64Unbounded_zpow (t + 53) (by omega)
  have hlo_c : IsCanon ((2 : ℤ) ^ 52) t := ⟨by norm_num, by norm_num, ht, Or.inl le_rfl⟩
  have hlo_val : (((2 : ℤ) ^ 52 : ℤ) : ℝ) * (2 : ℝ) ^ t = (2 : ℝ) ^ (t + 52) := by
    rw [zpow_two_add]; norm_num; ring
  have hmult_rn : ∃ m : ℤ, M.rn x = (m : ℝ) * (2 : ℝ) ^ t := by
    by_cases hxpos : 0 ≤ x
    · rw [abs_of_nonneg hxpos] at hlo hhi
      have hrn_lo : (2 : ℝ) ^ (t + 52) ≤ M.rn x := by
        have := hmono hlo; rwa [hid _ hlow_mem] at this
      have hrn_pos : 0 < M.rn x := lt_of_lt_of_le (zpow_two_pos (t + 52)) hrn_lo
      rcases exists_canon (M.rn_mem x) hrn_pos.ne' with ⟨Mr, er, hcr, hr_eq⟩
      have he_ge : t ≤ er := canon_exp_le hlo_c hcr (by
        rw [hlo_val, ← hr_eq, abs_of_pos (zpow_two_pos (t + 52)), abs_of_pos hrn_pos]
        exact hrn_lo)
      exact isMultiple_of_le he_ge ⟨Mr, hr_eq⟩
    · have hxneg : x < 0 := lt_of_not_ge hxpos
      rw [abs_of_neg hxneg] at hlo hhi
      have hrn_hi : M.rn x ≤ -(2 : ℝ) ^ (t + 52) := by
        have := hmono (by linarith : x ≤ -(2 : ℝ) ^ (t + 52))
        rwa [hid _ (isFloat64Unbounded_neg hlow_mem)] at this
      have hrn_neg : M.rn x < 0 := lt_of_le_of_lt hrn_hi (by linarith [zpow_two_pos (t + 52)])
      rcases exists_canon (M.rn_mem x) hrn_neg.ne with ⟨Mr, er, hcr, hr_eq⟩
      have he_ge : t ≤ er := canon_exp_le hlo_c hcr (by
        rw [hlo_val, ← hr_eq, abs_of_pos (zpow_two_pos (t + 52)), abs_of_neg hrn_neg]
        linarith)
      exact isMultiple_of_le he_ge ⟨Mr, hr_eq⟩
  have hdist : |M.rn x - x| ≤ (2 : ℝ) ^ (t - 1) := by
    rcases grid_approx t x ht (le_of_lt hhi) with ⟨f, hf, hd⟩
    exact le_trans (hnear x f hf) hd
  exact ⟨t, hlo, hhi, hkt, hmult_rn, hdist⟩

private lemma abs_le_omegaMax_sub_of_lt {x : ℝ} (hx : IsFloat64 x) (hlt : |x| < omegaMax) :
    |x| ≤ omegaMax - (2 : ℝ) ^ (971 : ℤ) := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [abs_zero]
    linarith [pow971_le_omegaMax]
  rcases exists_canon hx.1 hx0 with ⟨M, e, hc, hx_eq⟩
  have he_le : e ≤ 971 := by
    by_contra hgt; push Not at hgt
    have hnorm : (2 : ℤ) ^ 52 ≤ |M| := by
      rcases hc.2.2.2 with h | h
      · exact h
      · omega
    have hlow : (2 : ℝ) ^ (1024 : ℤ) ≤ |x| := by
      rw [hx_eq, abs_mul, abs_of_pos (zpow_two_pos e)]
      calc (2 : ℝ) ^ (1024 : ℤ)
          = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (972 : ℤ) := by rw [← zpow_two_add]; norm_num
        _ ≤ |(M : ℝ)| * (2 : ℝ) ^ e := mul_le_mul
            (by have : ((2 : ℤ) ^ 52 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast hnorm
                simpa [show ((2 : ℤ) ^ 52 : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num] using this)
            (zpow_le_zpow_right₀ one_le_two (by omega : (972 : ℤ) ≤ e))
            (le_of_lt (zpow_two_pos 972)) (abs_nonneg _)
    linarith [omegaMax_lt_pow1024]
  by_cases he971 : e = 971
  · subst he971
    rw [hx_eq, abs_mul, abs_of_pos (zpow_two_pos 971), omegaMax_eq_mul] at hlt ⊢
    have hM_lt : |M| < (2 : ℤ) ^ 53 - 1 := by
      have : |(M : ℝ)| < (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) :=
        lt_of_mul_lt_mul_right hlt (zpow_two_pos 971).le
      exact_mod_cast this
    have hM_le : |(M : ℝ)| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) - 1 := by
      have : |M| ≤ (2 : ℤ) ^ 53 - 2 := by omega
      have h1 : |(M : ℝ)| ≤ (((2 : ℤ) ^ 53 - 2 : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at h1 ⊢; linarith
    calc |(M : ℝ)| * (2 : ℝ) ^ (971 : ℤ)
        ≤ ((((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) - 1) * (2 : ℝ) ^ (971 : ℤ) :=
          mul_le_mul_of_nonneg_right hM_le (zpow_two_pos 971).le
      _ = (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by ring
  · have hlt1023 : |x| < (2 : ℝ) ^ (1023 : ℤ) := by
      rw [hx_eq]
      calc |(M : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (e + 53) := canon_abs_lt hc
        _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
    have hle_om : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax - (2 : ℝ) ^ (971 : ℤ) := by
      have h1024 : (2 : ℝ) ^ (1024 : ℤ) = (2 : ℝ) ^ (1023 : ℤ) + (2 : ℝ) ^ (1023 : ℤ) := by
        rw [show (1024 : ℤ) = 1 + 1023 by norm_num, zpow_two_add, zpow_one]; ring
      have h972 : (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (972 : ℤ) := by
        rw [show (972 : ℤ) = 1 + 971 by norm_num, zpow_two_add, zpow_one]; ring
      have hle : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) :=
        zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h1 : omegaMax - (2 : ℝ) ^ (971 : ℤ) =
          (2 : ℝ) ^ (1024 : ℤ) - ((2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ)) := by
        unfold omegaMax; ring
      rw [h1, h1024, h972, add_sub_assoc]
      exact le_add_of_nonneg_right (sub_nonneg.mpr hle)
    exact le_trans hlt1023.le hle_om

private lemma abs_rn_le_of_abs_le (M : ArithModel) {x : ℝ} (hx : |x| ≤ omegaMax) :
    |M.rn x| ≤ omegaMax := by
  have ⟨hmono, hneg, hid, _⟩ := (rnd_01 M).1
  have hOm_mem : IsFloat64Unbounded omegaMax :=
    ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, omegaMax_eq_mul⟩
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := hmono hlo; rwa [hneg, hid _ hOm_mem] at this
  · have := hmono hhi; rwa [hid _ hOm_mem] at this

private lemma roundRNVal_of_abs_le (M : ArithModel) {x : ℝ} (hx : |x| ≤ omegaMax) :
    ∃ h : |M.rn x| ≤ omegaMax,
      roundRNVal M.rn M.rn_mem x = .finite (M.rn x) ⟨M.rn_mem x, h⟩ := by
  have h := abs_rn_le_of_abs_le M hx
  exact ⟨h, dif_pos h⟩

private lemma roundRNVal_of_isFloat64 (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have hid := (rnd_01 M).1.2.2.1 x hx.1
  unfold roundRNVal
  rw [dif_pos (by rw [hid]; exact hx.2)]
  congr 1

private lemma sub_rn_fin (M : ArithModel) {a b : ℝ} (ha : IsFloat64 a) (hb : IsFloat64 b) :
    M.sub_rn (.finite a ha) (.finite b hb) = roundRNVal M.rn M.rn_mem (a - b) := by
  rw [M.sub_rn_eq]
  change ieeeAdd (roundRNVal M.rn M.rn_mem) (.finite a ha)
    (.finite (-b) ⟨isFloat64Unbounded_neg hb.1, by simpa [abs_neg] using hb.2⟩) = _
  simp only [ieeeAdd, ← sub_eq_add_neg]

private lemma d_le_pow970 (M : ArithModel) {av bv : ℝ}
    (hs : |M.rn (av + bv)| ≤ omegaMax) :
    |av + bv - M.rn (av + bv)| ≤ (2 : ℝ) ^ (970 : ℤ) := by
  have ⟨hmono, hneg, hid, _⟩ := (rnd_01 M).1
  have h1024_mem : IsFloat64Unbounded ((2 : ℝ) ^ (1024 : ℤ)) :=
    isFloat64Unbounded_zpow 1024 (by norm_num)
  have hab : |av + bv| ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    by_contra hgt; push Not at hgt
    rcases lt_abs.mp hgt with hpos | hneg_gt
    · have hle := hmono hpos.le
      rw [hid _ h1024_mem] at hle
      linarith [(abs_le.mp hs).2, omegaMax_lt_pow1024]
    · have hle := hmono (by linarith : av + bv ≤ -(2 : ℝ) ^ (1024 : ℤ))
      rw [hneg, hid _ h1024_mem] at hle
      linarith [(abs_le.mp hs).1, omegaMax_lt_pow1024]
  have hbound := (rnd_01 M).2.2.1 1023 (av + bv) (by norm_num) (by simpa using hab)
  rw [abs_sub_comm] at hbound
  calc |av + bv - M.rn (av + bv)|
      ≤ u * (2 : ℝ) ^ (1023 : ℤ) := hbound
    _ = (2 : ℝ) ^ (970 : ℤ) := by
        unfold u; rw [← zpow_two_add]; norm_num

private lemma twoSum_oo_details (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    let s := M.rn (a + b)
    let d := a + b - s
    let q := M.rn (s - a)
    let g := q - (s - a)
    let r := M.rn (s - q)
    IsFloat64Unbounded d ∧
    |d| ≤ min |a| |b| ∧
    |g| ≤ |d| ∧
    ((|b| ≤ |a| ∨ a = 0) → IsFloat64Unbounded (s - a) ∧ g = 0 ∧ q = s - a ∧ r = a) ∧
    (|a| < |b| →
      IsFloat64Unbounded g ∧
      IsFloat64Unbounded (s - q) ∧
      r = a - g ∧
      IsFloat64Unbounded (a - r) ∧
      IsFloat64Unbounded (b - q) ∧
      M.rn (a - r) = g ∧
      M.rn (b - q) = d - g ∧
      M.rn (g + (d - g)) = d) := by
  have ⟨_, _, hid, hnear⟩ := (rnd_01 M).1
  have ⟨hd_mem, hd_min, _, _, _⟩ := (rnd_01 M).2.2.2.2 a b ha hb
  dsimp only
  set s := M.rn (a + b)
  set d := a + b - s
  set q := M.rn (s - a)
  set g := q - (s - a)
  set r := M.rn (s - q)
  have hd_le_a : |d| ≤ |a| := le_trans hd_min (min_le_left _ _)
  have hd_le_b : |d| ≤ |b| := le_trans hd_min (min_le_right _ _)
  have hg_le_d : |g| ≤ |d| := by
    have h := hnear (s - a) b hb
    have : b - (s - a) = d := by ring
    rwa [this] at h
  refine ⟨hd_mem, hd_min, hg_le_d, ?_, ?_⟩
  ·
    intro hord
    have hpa : IsFloat64Unbounded (s - a) := by
      rcases hord with hba | rfl
      · by_cases ha0 : a = 0
        · subst ha0
          have : s - 0 = b := by simp [s, hid b hb]
          rwa [this]
        by_cases hb0 : b = 0
        · subst hb0
          have : s - a = 0 := by simp [s, hid a ha]
          rw [this]; exact isFloat64Unbounded_zero
        by_cases hsum : IsFloat64Unbounded (a + b)
        · have : s - a = b := by simp only [s, hid _ hsum]; ring
          rwa [this]
        rcases exists_canon ha ha0 with ⟨Ma, ea, hca, ha_eq⟩
        rcases exists_canon hb hb0 with ⟨Mb, eb, hcb, hb_eq⟩
        have hbe : eb ≤ ea := canon_exp_le hcb hca (by rw [← hb_eq, ← ha_eq]; exact hba)
        have hma : ∃ m : ℤ, a = (m : ℝ) * (2 : ℝ) ^ eb := isMultiple_of_le hbe ⟨Ma, ha_eq⟩
        have hmult_ab : ∃ m : ℤ, a + b = (m : ℝ) * (2 : ℝ) ^ eb := isMultiple_add hma ⟨Mb, hb_eq⟩
        rcases exists_fact4 M hcb.2.2.1 hmult_ab hsum with ⟨t, ht_lo, _, het, hmult_s, hd_raw⟩
        have hd_bd : |d| ≤ (2 : ℝ) ^ (t - 1) := by simpa [d, s, abs_sub_comm] using hd_raw
        have ht_le : t ≤ ea + 1 := by
          have hb_lt : |b| < (2 : ℝ) ^ (ea + 53) :=
            lt_of_lt_of_le (by rw [hb_eq]; exact canon_abs_lt hcb)
              (zpow_le_zpow_right₀ one_le_two (by omega))
          have ha_lt : |a| < (2 : ℝ) ^ (ea + 53) := by rw [ha_eq]; exact canon_abs_lt hca
          have hab_lt : |a + b| < (2 : ℝ) ^ (ea + 54) := by
            calc |a + b| ≤ |a| + |b| := abs_add_le a b
              _ < (2 : ℝ) ^ (ea + 53) + (2 : ℝ) ^ (ea + 53) := add_lt_add ha_lt hb_lt
              _ = (2 : ℝ) ^ (ea + 54) := by
                  calc (2 : ℝ) ^ (ea + 53) + (2 : ℝ) ^ (ea + 53)
                      = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (ea + 53) := by rw [zpow_one]; ring
                    _ = (2 : ℝ) ^ (ea + 54) := by rw [← zpow_two_add]; ring_nf
          have hpow : t + 52 < ea + 54 :=
            (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt ht_lo hab_lt)
          omega
        have hb_lt_t52 : |b| < (2 : ℝ) ^ (t + 52) :=
          lt_of_lt_of_le (by rw [hb_eq]; exact canon_abs_lt hcb)
            (zpow_le_zpow_right₀ one_le_two (by omega))
        have hpa_eq : s - a = b - d := by ring
        by_cases htea : t ≤ ea
        · have hmult_pa : ∃ m : ℤ, s - a = (m : ℝ) * (2 : ℝ) ^ t :=
            isMultiple_sub hmult_s (isMultiple_of_le htea ⟨Ma, ha_eq⟩)
          have hpa_bd : |s - a| ≤ (2 : ℝ) ^ (t + 53) := by
            calc |s - a| = |b - d| := by rw [hpa_eq]
              _ ≤ |b| + |d| := abs_sub b d
              _ ≤ (2 : ℝ) ^ (t + 52) + (2 : ℝ) ^ (t - 1) := add_le_add hb_lt_t52.le hd_bd
              _ ≤ (2 : ℝ) ^ (t + 52) + (2 : ℝ) ^ (t + 52) :=
                  add_le_add le_rfl (zpow_le_zpow_right₀ one_le_two (by omega))
              _ = (2 : ℝ) ^ (t + 53) := by
                  calc (2 : ℝ) ^ (t + 52) + (2 : ℝ) ^ (t + 52)
                      = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (t + 52) := by rw [zpow_one]; ring
                    _ = (2 : ℝ) ^ (t + 53) := by rw [← zpow_two_add]; ring_nf
          exact isFloat64Unbounded_of_mult (by have := hcb.2.2.1; omega) hmult_pa hpa_bd
        · have ht_eq : t = ea + 1 := by omega
          have hmult_pa : ∃ m : ℤ, s - a = (m : ℝ) * (2 : ℝ) ^ ea :=
            isMultiple_sub (isMultiple_of_le (by omega : ea ≤ t) hmult_s) ⟨Ma, ha_eq⟩
          have hb_le_ea : |b| ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ ea :=
            le_trans (by rw [hb_eq]; exact canon_abs_le_pred hcb)
              (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two hbe) (by norm_num))
          have hd_le_ea : |d| ≤ (2 : ℝ) ^ ea := by
            simpa [show t - 1 = ea by omega] using hd_bd
          have hpa_bd : |s - a| ≤ (2 : ℝ) ^ (ea + 53) := by
            calc |s - a| = |b - d| := by rw [hpa_eq]
              _ ≤ |b| + |d| := abs_sub b d
              _ ≤ (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) * (2 : ℝ) ^ ea + (2 : ℝ) ^ ea :=
                  add_le_add hb_le_ea hd_le_ea
              _ = (2 : ℝ) ^ (ea + 53) := by rw [zpow_two_add]; norm_num; ring
          exact isFloat64Unbounded_of_mult hca.2.2.1 hmult_pa hpa_bd
      · have : s - 0 = b := by simp [s, hid b hb]
        rwa [this]
    have hq_eq : q = s - a := hid (s - a) hpa
    have hg_eq : g = 0 := by simp [g, hq_eq]
    have hr_eq : r = a := by
      have : s - q = a := by linarith
      simp [r, this, hid a ha]
    exact ⟨hpa, hg_eq, hq_eq, hr_eq⟩
  ·
    intro hab
    by_cases hpa : IsFloat64Unbounded (s - a)
    · have hq_eq : q = s - a := hid _ hpa
      have hg_eq : g = 0 := by simp [g, hq_eq]
      have hsq_eq : s - q = a := by linarith
      have hr_eq : r = a := by simp [r, hsq_eq, hid a ha]
      have hbq_eq : b - q = d := by linarith
      refine ⟨by rw [hg_eq]; exact isFloat64Unbounded_zero,
              by rwa [hsq_eq], by linarith,
              by simp [hr_eq, isFloat64Unbounded_zero],
              by rwa [hbq_eq],
              by simp [hr_eq, hg_eq, hid 0 isFloat64Unbounded_zero],
              by rw [hbq_eq, hg_eq, sub_zero, hid d hd_mem],
              by simp [hg_eq, hid d hd_mem]⟩
    · have ha0 : a ≠ 0 := by
        intro h0; subst h0
        apply hpa
        have : s - 0 = b := by simp [s, hid b hb]
        rwa [this]
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        simp only [abs_zero] at hab
        exact not_lt_of_ge (abs_nonneg a) hab
      have hsum : ¬IsFloat64Unbounded (a + b) := by
        intro hsm
        apply hpa
        have : s - a = b := by simp only [s, hid _ hsm]; ring
        rwa [this]
      rcases exists_canon ha ha0 with ⟨Ma, ea, hca, ha_eq⟩
      rcases exists_canon hb hb0 with ⟨Mb, eb, hcb, hb_eq⟩
      have hae : ea ≤ eb := canon_exp_le hca hcb (by rw [← ha_eq, ← hb_eq]; exact hab.le)
      have hmb_ea : ∃ m : ℤ, b = (m : ℝ) * (2 : ℝ) ^ ea := isMultiple_of_le hae ⟨Mb, hb_eq⟩
      have hmult_ab : ∃ m : ℤ, a + b = (m : ℝ) * (2 : ℝ) ^ ea := isMultiple_add ⟨Ma, ha_eq⟩ hmb_ea
      rcases exists_fact4 M hca.2.2.1 hmult_ab hsum with ⟨t, ht_lo, _, _, hmult_s, hd_raw⟩
      have hd_bd : |d| ≤ (2 : ℝ) ^ (t - 1) := by simpa [d, s, abs_sub_comm] using hd_raw
      have hd_lt_ea53 : |d| < (2 : ℝ) ^ (ea + 53) :=
        lt_of_le_of_lt hd_le_a (by rw [ha_eq]; exact canon_abs_lt hca)
      have hd_mult_ea : ∃ m : ℤ, d = (m : ℝ) * (2 : ℝ) ^ ea :=
        isMultiple_sub hmult_ab (isMultiple_of_le (by omega) hmult_s)
      have hpa_eq : s - a = b - d := by ring
      have hmult_pa : ∃ m : ℤ, s - a = (m : ℝ) * (2 : ℝ) ^ ea := by
        rw [hpa_eq]; exact isMultiple_sub hmb_ea hd_mult_ea
      rcases exists_fact4 M hca.2.2.1 hmult_pa hpa with ⟨w, _, hw_hi, hkw, hmult_q, _⟩
      have hg_mult_ea : ∃ m : ℤ, g = (m : ℝ) * (2 : ℝ) ^ ea :=
        isMultiple_sub (isMultiple_of_le (by omega : ea ≤ w) hmult_q) hmult_pa
      have hg_mem : IsFloat64Unbounded g :=
        isFloat64Unbounded_of_mult hca.2.2.1 hg_mult_ea (le_of_lt (lt_of_le_of_lt hg_le_d hd_lt_ea53))
      let m1 : ℤ := min t w
      have hpq_mult : ∃ m : ℤ, s - q = (m : ℝ) * (2 : ℝ) ^ m1 :=
        isMultiple_sub
          (isMultiple_of_le (min_le_left t w) hmult_s)
          (isMultiple_of_le (min_le_right t w) hmult_q)
      have hpq_bd : |s - q| ≤ (2 : ℝ) ^ (m1 + 53) := by
        have hpq_eq : s - q = a - g := by ring
        have ha_lt : |a| < (2 : ℝ) ^ (ea + 53) := by rw [ha_eq]; exact canon_abs_lt hca
        calc |s - q| = |a - g| := by rw [hpq_eq]
          _ ≤ |a| + |g| := abs_sub a g
          _ ≤ |a| + |d| := add_le_add le_rfl hg_le_d
          _ ≤ |a| + |a| := add_le_add le_rfl hd_le_a
          _ ≤ (2 : ℝ) ^ (ea + 53) + (2 : ℝ) ^ (ea + 53) := add_le_add ha_lt.le ha_lt.le
          _ = (2 : ℝ) ^ (ea + 54) := by
              calc (2 : ℝ) ^ (ea + 53) + (2 : ℝ) ^ (ea + 53)
                  = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (ea + 53) := by rw [zpow_one]; ring
                _ = (2 : ℝ) ^ (ea + 54) := by rw [← zpow_two_add]; ring_nf
          _ ≤ (2 : ℝ) ^ (m1 + 53) := zpow_le_zpow_right₀ one_le_two (by omega)
      have hpq_mem : IsFloat64Unbounded (s - q) :=
        isFloat64Unbounded_of_mult (by have := hca.2.2.1; omega) hpq_mult hpq_bd
      have hr_eq : r = a - g := by
        rw [show r = M.rn (s - q) from rfl, hid _ hpq_mem]; ring
      have har_eq : a - r = g := by linarith
      have hb_gt : (2 : ℝ) ^ (t + 51) < |b| := by
        have hab_lt : |a + b| < |b| + |b| := by linarith [abs_add_le a b]
        have hpow : (2 : ℝ) ^ (t + 52) = 2 * (2 : ℝ) ^ (t + 51) := by
          calc (2 : ℝ) ^ (t + 52) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (t + 51) := by
                rw [← zpow_two_add]; ring_nf
            _ = 2 * (2 : ℝ) ^ (t + 51) := by rw [zpow_one]
        linarith
      have hpa_gt : (2 : ℝ) ^ (t + 50) < |s - a| := by
        have htri : |b| - |d| ≤ |s - a| := by rw [hpa_eq]; exact abs_sub_abs_le_abs_sub b d
        have hd_le_50 : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ (t + 50) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        have hpow : (2 : ℝ) ^ (t + 51) = (2 : ℝ) ^ (t + 50) + (2 : ℝ) ^ (t + 50) := by
          calc (2 : ℝ) ^ (t + 51) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (t + 50) := by
                rw [← zpow_two_add]; ring_nf
            _ = (2 : ℝ) ^ (t + 50) + (2 : ℝ) ^ (t + 50) := by rw [zpow_one]; ring
        linarith
      have hwt : t - 2 ≤ w := by
        have : t + 50 < w + 53 :=
          (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_trans hpa_gt hw_hi)
        omega
      have ht_le_eb : t ≤ eb + 1 := by
        have hb_lt : |b| < (2 : ℝ) ^ (eb + 53) := by rw [hb_eq]; exact canon_abs_lt hcb
        have hab_lt : |a + b| < (2 : ℝ) ^ (eb + 54) := by
          calc |a + b| ≤ |a| + |b| := abs_add_le a b
            _ < |b| + |b| := add_lt_add_left hab _
            _ < (2 : ℝ) ^ (eb + 53) + (2 : ℝ) ^ (eb + 53) := add_lt_add hb_lt hb_lt
            _ = (2 : ℝ) ^ (eb + 54) := by
                calc (2 : ℝ) ^ (eb + 53) + (2 : ℝ) ^ (eb + 53)
                    = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (eb + 53) := by rw [zpow_one]; ring
                  _ = (2 : ℝ) ^ (eb + 54) := by rw [← zpow_two_add]; ring_nf
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt ht_lo hab_lt)
        omega
      let m2 : ℤ := min eb w
      have hbq_mult : ∃ m : ℤ, b - q = (m : ℝ) * (2 : ℝ) ^ m2 :=
        isMultiple_sub
          (isMultiple_of_le (min_le_left eb w) ⟨Mb, hb_eq⟩)
          (isMultiple_of_le (min_le_right eb w) hmult_q)
      have hbq_eq : b - q = d - g := by ring
      have hbq_bd : |b - q| ≤ (2 : ℝ) ^ (m2 + 53) := by
        calc |b - q| = |d - g| := by rw [hbq_eq]
          _ ≤ |d| + |g| := abs_sub d g
          _ ≤ |d| + |d| := add_le_add le_rfl hg_le_d
          _ ≤ (2 : ℝ) ^ (t - 1) + (2 : ℝ) ^ (t - 1) := add_le_add hd_bd hd_bd
          _ = (2 : ℝ) ^ t := by
              calc (2 : ℝ) ^ (t - 1) + (2 : ℝ) ^ (t - 1)
                  = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (t - 1) := by rw [zpow_one]; ring
                _ = (2 : ℝ) ^ t := by rw [← zpow_two_add]; ring_nf
          _ ≤ (2 : ℝ) ^ (m2 + 53) := zpow_le_zpow_right₀ one_le_two (by
              change t ≤ min eb w + 53; omega)
      have hbq_mem : IsFloat64Unbounded (b - q) :=
        isFloat64Unbounded_of_mult (by
          change (-1074 : ℤ) ≤ min eb w
          have := hca.2.2.1; have := hcb.2.2.1; omega) hbq_mult hbq_bd
      refine ⟨hg_mem, hpq_mem, hr_eq,
              by rwa [har_eq], hbq_mem,
              by rw [har_eq, hid g hg_mem],
              by rw [hid _ hbq_mem, hbq_eq],
              by rw [show g + (d - g) = d by ring, hid d hd_mem]⟩

private lemma sumExact_of_q_fin (M : ArithModel) {av bv s q : ℝ}
    (ha : IsFloat64 av) (hb : IsFloat64 bv) (hs : IsFloat64 s) (hq : IsFloat64 q)
    (hs_eq : s = M.rn (av + bv)) (hq_eq : q = M.rn (s - av)) :
    (sumExact M (.finite av ha) (.finite bv hb)).2 =
      .finite (av + bv - s) ⟨by simpa [hs_eq] using ((rnd_01 M).2.2.2.2 av bv ha.1 hb.1).1,
        le_trans (by simpa [hs_eq] using d_le_pow970 M (av := av) (bv := bv) (by simpa [hs_eq] using hs.2))
          pow970_le_omegaMax⟩ := by
  have hd_le_970 : |av + bv - s| ≤ (2 : ℝ) ^ (970 : ℤ) := by
    simpa [hs_eq] using d_le_pow970 M (av := av) (bv := bv) (by simpa [hs_eq] using hs.2)
  have hd_mem : IsFloat64Unbounded (av + bv - s) := by
    simpa [hs_eq] using ((rnd_01 M).2.2.2.2 av bv ha.1 hb.1).1
  have hdet := twoSum_oo_details M ha.1 hb.1
  dsimp only at hdet
  rw [← hs_eq, ← hq_eq] at hdet
  obtain ⟨_, _, hg_le_d, hord, hunord⟩ := hdet
  have hstep : ∃ (r : ℝ) (hr : IsFloat64 r),
      M.sub_rn (.finite s hs) (.finite q hq) = .finite r hr ∧
      M.rn (av - r) = q - (s - av) ∧
      IsFloat64 (q - (s - av)) ∧
      M.rn (bv - q) = (av + bv - s) - (q - (s - av)) ∧
      IsFloat64 ((av + bv - s) - (q - (s - av))) ∧
      M.rn ((q - (s - av)) + ((av + bv - s) - (q - (s - av)))) = av + bv - s := by
    have hg_bd : |q - (s - av)| ≤ omegaMax :=
      le_trans (le_trans hg_le_d hd_le_970) pow970_le_omegaMax
    have hdg_bd : |(av + bv - s) - (q - (s - av))| ≤ omegaMax := by
      have h2 : (2 : ℝ) ^ (970 : ℤ) + (2 : ℝ) ^ (970 : ℤ) = (2 : ℝ) ^ (971 : ℤ) := by
        calc (2 : ℝ) ^ (970 : ℤ) + (2 : ℝ) ^ (970 : ℤ)
            = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (970 : ℤ) := by rw [zpow_one]; ring
          _ = (2 : ℝ) ^ (971 : ℤ) := by rw [← zpow_two_add]; norm_num
      exact le_trans (by
        calc |(av + bv - s) - (q - (s - av))|
            ≤ |av + bv - s| + |q - (s - av)| := abs_sub _ _
          _ ≤ (2 : ℝ) ^ (970 : ℤ) + (2 : ℝ) ^ (970 : ℤ) := add_le_add hd_le_970 (le_trans hg_le_d hd_le_970)
          _ = (2 : ℝ) ^ (971 : ℤ) := h2) pow971_le_omegaMax
    by_cases hba : |bv| ≤ |av|
    · obtain ⟨_, hg0, hq0, hr0⟩ := hord (Or.inl hba)
      have hsq_mem : IsFloat64 (s - q) := ⟨by rw [show s - q = av by linarith]; exact ha.1,
        by rw [show s - q = av by linarith]; exact ha.2⟩
      refine ⟨av, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [sub_rn_fin, roundRNVal_of_isFloat64 M hsq_mem]
        congr 1; linarith
      · rw [hg0, sub_self, (rnd_01 M).1.2.2.1 0 isFloat64Unbounded_zero]
      · exact ⟨by rw [hg0]; exact isFloat64Unbounded_zero, hg_bd⟩
      · rw [show bv - q = av + bv - s by linarith, (rnd_01 M).1.2.2.1 _ hd_mem]; linarith
      · exact ⟨by rw [hg0, sub_zero]; exact hd_mem, hdg_bd⟩
      · rw [show q - (s - av) + (av + bv - s - (q - (s - av))) = av + bv - s by ring,
            (rnd_01 M).1.2.2.1 _ hd_mem]
    · have hab : |av| < |bv| := lt_of_not_ge hba
      obtain ⟨hg_mem, hpq_mem, hr_eq, har_mem, hbq_mem, harn, hbqrn, hsumrn⟩ := hunord hab
      have hav_lt : |av| ≤ omegaMax - (2 : ℝ) ^ (971 : ℤ) :=
        abs_le_omegaMax_sub_of_lt ha (lt_of_lt_of_le hab hb.2)
      have hr_bd : |av - (q - (s - av))| ≤ omegaMax := by
        have hg_le_970 : |q - (s - av)| ≤ (2 : ℝ) ^ (970 : ℤ) := le_trans hg_le_d hd_le_970
        calc |av - (q - (s - av))| ≤ |av| + |q - (s - av)| := abs_sub _ _
          _ ≤ (omegaMax - (2 : ℝ) ^ (971 : ℤ)) + (2 : ℝ) ^ (970 : ℤ) := add_le_add hav_lt hg_le_970
          _ ≤ omegaMax := sub_pow971_add_pow970_le
      have hr_fin : IsFloat64 (av - (q - (s - av))) :=
        ⟨by rw [← hr_eq]; exact M.rn_mem (s - q), hr_bd⟩
      refine ⟨av - (q - (s - av)), hr_fin, ?_, ?_, ⟨hg_mem, hg_bd⟩, hbqrn, ?_, hsumrn⟩
      · rw [sub_rn_fin, roundRNVal_of_isFloat64 M (by
              have heq_sq : s - q = av - (q - (s - av)) := by ring
              rwa [heq_sq])]
        congr 1; ring
      · rw [show av - (av - (q - (s - av))) = av - M.rn (s - q) by rw [hr_eq]]
        exact harn
      · exact ⟨by rw [← hbqrn]; exact M.rn_mem (bv - q), hdg_bd⟩
  obtain ⟨r, hr, hsub_r, harn, hg_fin, hbqrn, hdg_fin, hsumrn⟩ := hstep
  simp only [sumExact]
  have hs_val : M.add_rn (.finite av ha) (.finite bv hb) = .finite s hs := by
    rw [M.add_rn_eq, ieeeAdd]
    unfold roundRNVal
    simp only [← hs_eq, dif_pos hs.2]
  have hq_val : M.sub_rn (.finite s hs) (.finite av ha) = .finite q hq := by
    rw [sub_rn_fin]
    unfold roundRNVal
    simp only [← hq_eq, dif_pos hq.2]
  rw [hs_val, hq_val, hsub_r]
  have har_val : M.sub_rn (.finite av ha) (.finite r hr) =
      .finite (q - (s - av)) hg_fin := by
    rw [sub_rn_fin]
    unfold roundRNVal
    simp only [harn, dif_pos hg_fin.2]
  have hbq_val : M.sub_rn (.finite bv hb) (.finite q hq) =
      .finite ((av + bv - s) - (q - (s - av))) hdg_fin := by
    rw [sub_rn_fin]
    unfold roundRNVal
    simp only [hbqrn, dif_pos hdg_fin.2]
  rw [har_val, hbq_val, M.add_rn_eq, ieeeAdd]
  unfold roundRNVal
  simp only [hsumrn, dif_pos (le_trans hd_le_970 pow970_le_omegaMax)]

private lemma sumExact_part_a (M : ArithModel) (a b : Float64Val) :
    (¬(sumExact M a b).1.IsFin ∨ ¬a.IsFin ∨ ¬b.IsFin) → ¬(sumExact M a b).2.IsFin := by
  cases a with
  | finite av ha =>
    cases b with
    | finite bv hb =>
      intro h
      rcases h with hns | hna | hnb
      · simp only [sumExact, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg] at hns ⊢
        cases hr : roundRNVal M.rn M.rn_mem (av + bv) <;> simp [hr, Float64Val.IsFin] at hns ⊢
      · exact absurd trivial hna
      · exact absurd trivial hnb
    | posInf => intro _; simp [sumExact, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
    | negInf => intro _; simp [sumExact, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
    | nan => intro _; simp [sumExact, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
  | posInf =>
    cases b <;> intro _ <;> simp [sumExact, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
  | negInf =>
    cases b <;> intro _ <;> simp [sumExact, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
  | nan =>
    cases b <;> intro _ <;> simp [sumExact, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]

private lemma sumExactOrdered_part_a (M : ArithModel) (a b : Float64Val) :
    (¬(sumExactOrdered M a b).1.IsFin ∨ ¬a.IsFin ∨ ¬b.IsFin) →
    ¬(sumExactOrdered M a b).2.IsFin := by
  cases a with
  | finite av ha =>
    cases b with
    | finite bv hb =>
      intro h
      rcases h with hns | hna | hnb
      · simp only [sumExactOrdered, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg] at hns ⊢
        cases hr : roundRNVal M.rn M.rn_mem (av + bv) <;> simp [hr, Float64Val.IsFin] at hns ⊢
      · exact absurd trivial hna
      · exact absurd trivial hnb
    | posInf => intro _; simp [sumExactOrdered, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
    | negInf => intro _; simp [sumExactOrdered, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
    | nan => intro _; simp [sumExactOrdered, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.IsFin]
  | posInf =>
    cases b <;> intro _ <;> simp [sumExactOrdered, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
  | negInf =>
    cases b <;> intro _ <;> simp [sumExactOrdered, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]
  | nan =>
    cases b <;> intro _ <;> simp [sumExactOrdered, M.add_rn_eq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin]

private lemma ordered_s_sub_a_le_omegaMax (M : ArithModel) {av bv s : ℝ}
    (ha : IsFloat64 av) (hb : IsFloat64 bv) (hs : IsFloat64 s)
    (hs_eq : s = M.rn (av + bv)) (hord : |bv| ≤ |av| ∨ av = 0) :
    |s - av| ≤ omegaMax := by
  have hd_le_970 : |av + bv - s| ≤ (2 : ℝ) ^ (970 : ℤ) := by
    simpa [hs_eq] using d_le_pow970 M (av := av) (bv := bv) (by simpa [hs_eq] using hs.2)
  by_contra hgt; push Not at hgt
  have hbv_gt : omegaMax - (2 : ℝ) ^ (971 : ℤ) < |bv| := by
    have htri : |s - av| ≤ |bv| + |av + bv - s| := by
      rw [show s - av = bv - (av + bv - s) by ring]; exact abs_sub _ _
    have h1 : omegaMax < |bv| + (2 : ℝ) ^ (970 : ℤ) := by
      have : |bv| + |av + bv - s| ≤ |bv| + (2 : ℝ) ^ (970 : ℤ) := by gcongr
      exact lt_of_lt_of_le hgt (le_trans htri this)
    have h2 : omegaMax < |bv| + (2 : ℝ) ^ (971 : ℤ) := by
      have : |bv| + (2 : ℝ) ^ (970 : ℤ) < |bv| + (2 : ℝ) ^ (971 : ℤ) := by
        have := pow970_lt_pow971; gcongr
      exact lt_trans h1 this
    exact sub_lt_iff_lt_add.mpr h2
  have hbv_eq : |bv| = omegaMax := by
    by_contra hne
    have := abs_le_omegaMax_sub_of_lt hb (lt_of_le_of_ne hb.2 hne)
    linarith
  have hav_eq : |av| = omegaMax := by
    rcases hord with hba | rfl
    · exact le_antisymm ha.2 (hbv_eq ▸ hba)
    · have hs0 : s = bv := by
        rw [hs_eq, zero_add, (rnd_01 M).1.2.2.1 bv hb.1]
      rw [hs0, sub_zero] at hgt
      exact absurd hgt (not_lt_of_ge hb.2)
  rcases (abs_eq omegaMax_pos.le).mp hav_eq with rfl | rfl <;>
  rcases (abs_eq omegaMax_pos.le).mp hbv_eq with rfl | rfl
  · have hle := (rnd_01 M).1.1 omegaMax_add_omegaMax_ge
    rw [(rnd_01 M).1.2.2.1 _ (isFloat64Unbounded_zpow 1024 (by norm_num)), ← hs_eq] at hle
    linarith only [hle, (abs_le.mp hs.2).2, omegaMax_lt_pow1024]
  · have hs0 : s = 0 := by
      rw [hs_eq, add_neg_cancel, (rnd_01 M).1.2.2.1 0 isFloat64Unbounded_zero]
    simp only [hs0, zero_sub, abs_neg, abs_of_pos omegaMax_pos] at hgt
    exact lt_irrefl _ hgt
  · have hs0 : s = 0 := by
      rw [hs_eq, neg_add_cancel, (rnd_01 M).1.2.2.1 0 isFloat64Unbounded_zero]
    simp only [hs0, zero_sub, abs_neg, abs_of_pos omegaMax_pos] at hgt
    exact lt_irrefl _ hgt
  · have h2 : -omegaMax + -omegaMax ≤ -(2 : ℝ) ^ (1024 : ℤ) := by
      linarith only [omegaMax_add_omegaMax_ge]
    have hle := (rnd_01 M).1.1 h2
    rw [(rnd_01 M).1.2.1, (rnd_01 M).1.2.2.1 _ (isFloat64Unbounded_zpow 1024 (by norm_num)),
        ← hs_eq] at hle
    linarith only [hle, (abs_le.mp hs.2).1, omegaMax_lt_pow1024]

end NSOrbit.Rnd04Main

namespace NSOrbit

open NSOrbit.Rnd04Main

theorem rnd_04 : RND_04 := by
  intro M a b
  constructor
  ·
    refine ⟨sumExact_part_a M a b, ?_, ?_⟩
    ·
      intro s hs e he hp
      have hfin : (sumExact M a b).1.IsFin ∧ a.IsFin ∧ b.IsFin := by
        by_contra h
        push Not at h
        have hnot : ¬(sumExact M a b).2.IsFin :=
          sumExact_part_a M a b (by tauto)
        rw [hp] at hnot
        exact hnot trivial
      cases a with
      | finite av ha =>
        cases b with
        | finite bv hb =>
          have hs_eq : s = M.rn (av + bv) := by
            have h1 := congr_arg Prod.fst hp
            simp only [sumExact, M.add_rn_eq, ieeeAdd] at h1
            unfold roundRNVal at h1
            split_ifs at h1
            · exact (Float64Val.finite.inj h1).symm
          have hq_fin : (M.sub_rn (.finite s hs) (.finite av ha)).IsFin := by
            by_contra hnq
            have h2 := congr_arg Prod.snd hp
            simp only [sumExact, M.add_rn_eq, ieeeAdd] at h2
            have hs_val : roundRNVal M.rn M.rn_mem (av + bv) = .finite s hs := by
              unfold roundRNVal; simp only [← hs_eq, dif_pos hs.2]
            rw [hs_val] at h2
            cases hq : M.sub_rn (.finite s hs) (.finite av ha) <;>
              simp [hq, M.sub_rn_eq, ieeeAdd, Float64Val.neg, Float64Val.IsFin] at hnq h2
          cases hq : M.sub_rn (.finite s hs) (.finite av ha) with
          | finite q hqv =>
            have hq_eq : q = M.rn (s - av) := by
              rw [sub_rn_fin] at hq
              unfold roundRNVal at hq
              split_ifs at hq
              · exact (Float64Val.finite.inj hq).symm
            have he_val := sumExact_of_q_fin M ha hb hs hqv hs_eq hq_eq
            have he_eq : e = av + bv - s := by
              have h2 := congr_arg Prod.snd hp
              rw [he_val] at h2
              exact (Float64Val.finite.inj h2).symm
            have hd_bd : |av + bv - M.rn (av + bv)| ≤ u * |M.rn (av + bv)| :=
              ((rnd_01 M).2.2.2.2 av bv ha.1 hb.1).2.2.2.1
            refine ⟨av, ha, bv, hb, rfl, rfl, hs_eq, by linarith, ?_⟩
            rw [he_eq, hs_eq]; exact hd_bd
          | posInf => simp [hq, Float64Val.IsFin] at hq_fin
          | negInf => simp [hq, Float64Val.IsFin] at hq_fin
          | nan => simp [hq, Float64Val.IsFin] at hq_fin
        | posInf => exact absurd hfin.2.2 (by simp [Float64Val.IsFin])
        | negInf => exact absurd hfin.2.2 (by simp [Float64Val.IsFin])
        | nan => exact absurd hfin.2.2 (by simp [Float64Val.IsFin])
      | posInf => exact absurd hfin.2.1 (by simp [Float64Val.IsFin])
      | negInf => exact absurd hfin.2.1 (by simp [Float64Val.IsFin])
      | nan => exact absurd hfin.2.1 (by simp [Float64Val.IsFin])
    ·
      intro av ha bv hb s hs ha_eq hb_eq hs_eq hbv_lt
      subst ha_eq; subst hb_eq
      have hs_rn : s = M.rn (av + bv) := by
        simp only [sumExact, M.add_rn_eq, ieeeAdd] at hs_eq
        unfold roundRNVal at hs_eq
        split_ifs at hs_eq
        · exact (Float64Val.finite.inj hs_eq).symm
      have hd_le_970 : |av + bv - s| ≤ (2 : ℝ) ^ (970 : ℤ) := by
        simpa [hs_rn] using d_le_pow970 M (av := av) (bv := bv) (by simpa [hs_rn] using hs.2)
      have hbv_bd : |bv| ≤ omegaMax - (2 : ℝ) ^ (971 : ℤ) :=
        abs_le_omegaMax_sub_of_lt hb hbv_lt
      have hsa_bd : |s - av| ≤ omegaMax := by
        calc |s - av| = |bv - (av + bv - s)| := by congr 1; ring
          _ ≤ |bv| + |av + bv - s| := abs_sub _ _
          _ ≤ (omegaMax - (2 : ℝ) ^ (971 : ℤ)) + (2 : ℝ) ^ (970 : ℤ) := add_le_add hbv_bd hd_le_970
          _ ≤ omegaMax := sub_pow971_add_pow970_le
      obtain ⟨hq_le, _⟩ := roundRNVal_of_abs_le M hsa_bd
      have he_val := sumExact_of_q_fin M ha hb hs ⟨M.rn_mem (s - av), hq_le⟩ hs_rn rfl
      rw [he_val]
      trivial
  ·
    intro hord_hyp
    refine ⟨sumExactOrdered_part_a M a b, ?_, ?_⟩
    ·
      intro s hs e he hp
      have hfin : (sumExactOrdered M a b).1.IsFin ∧ a.IsFin ∧ b.IsFin := by
        by_contra h
        push Not at h
        have hnot : ¬(sumExactOrdered M a b).2.IsFin :=
          sumExactOrdered_part_a M a b (by tauto)
        rw [hp] at hnot
        exact hnot trivial
      cases a with
      | finite av ha =>
        cases b with
        | finite bv hb =>
          have hs_eq : s = M.rn (av + bv) := by
            have h1 := congr_arg Prod.fst hp
            simp only [sumExactOrdered, M.add_rn_eq, ieeeAdd] at h1
            unfold roundRNVal at h1
            split_ifs at h1
            · exact (Float64Val.finite.inj h1).symm
          have hord := hord_hyp av ha bv hb rfl rfl
          have ⟨hsa_mem, _, _, _⟩ := (twoSum_oo_details M ha.1 hb.1).2.2.2.1 hord
          have hd_le_970 : |av + bv - s| ≤ (2 : ℝ) ^ (970 : ℤ) := by
            simpa [hs_eq] using d_le_pow970 M (av := av) (bv := bv) (by simpa [hs_eq] using hs.2)
          have hsa_bd : |s - av| ≤ omegaMax :=
            ordered_s_sub_a_le_omegaMax M ha hb hs hs_eq hord
          have hsa_fin : IsFloat64 (s - av) := ⟨by simpa [hs_eq] using hsa_mem, hsa_bd⟩
          have hd_mem : IsFloat64Unbounded (av + bv - s) := by
            simpa [hs_eq] using ((rnd_01 M).2.2.2.2 av bv ha.1 hb.1).1
          have hd_fin : IsFloat64 (av + bv - s) := ⟨hd_mem, le_trans hd_le_970 pow970_le_omegaMax⟩
          have he_val : (sumExactOrdered M (.finite av ha) (.finite bv hb)).2 =
              .finite (av + bv - s) hd_fin := by
            simp only [sumExactOrdered, M.add_rn_eq, ieeeAdd]
            have hs_val : roundRNVal M.rn M.rn_mem (av + bv) = .finite s hs := by
              unfold roundRNVal; simp only [← hs_eq, dif_pos hs.2]
            rw [hs_val, sub_rn_fin, roundRNVal_of_isFloat64 M hsa_fin,
                sub_rn_fin, show bv - (s - av) = av + bv - s by ring,
                roundRNVal_of_isFloat64 M hd_fin]
          have he_eq : e = av + bv - s := by
            have h2 := congr_arg Prod.snd hp
            rw [he_val] at h2
            exact (Float64Val.finite.inj h2).symm
          have hd_bd : |av + bv - M.rn (av + bv)| ≤ u * |M.rn (av + bv)| :=
            ((rnd_01 M).2.2.2.2 av bv ha.1 hb.1).2.2.2.1
          refine ⟨av, ha, bv, hb, rfl, rfl, hs_eq, by linarith, ?_⟩
          rw [he_eq, hs_eq]; exact hd_bd
        | posInf => exact absurd hfin.2.2 (by simp [Float64Val.IsFin])
        | negInf => exact absurd hfin.2.2 (by simp [Float64Val.IsFin])
        | nan => exact absurd hfin.2.2 (by simp [Float64Val.IsFin])
      | posInf => exact absurd hfin.2.1 (by simp [Float64Val.IsFin])
      | negInf => exact absurd hfin.2.1 (by simp [Float64Val.IsFin])
      | nan => exact absurd hfin.2.1 (by simp [Float64Val.IsFin])
    ·
      intro av ha bv hb s hs ha_eq hb_eq hs_eq
      subst ha_eq; subst hb_eq
      have hs_rn : s = M.rn (av + bv) := by
        simp only [sumExactOrdered, M.add_rn_eq, ieeeAdd] at hs_eq
        unfold roundRNVal at hs_eq
        split_ifs at hs_eq
        · exact (Float64Val.finite.inj hs_eq).symm
      have hord := hord_hyp av ha bv hb rfl rfl
      have ⟨hsa_mem, _, _, _⟩ := (twoSum_oo_details M ha.1 hb.1).2.2.2.1 hord
      have hd_le_970 : |av + bv - s| ≤ (2 : ℝ) ^ (970 : ℤ) := by
        simpa [hs_rn] using d_le_pow970 M (av := av) (bv := bv) (by simpa [hs_rn] using hs.2)
      have hsa_bd : |s - av| ≤ omegaMax :=
        ordered_s_sub_a_le_omegaMax M ha hb hs hs_rn hord
      have hsa_fin : IsFloat64 (s - av) := ⟨by simpa [hs_rn] using hsa_mem, hsa_bd⟩
      have hd_mem : IsFloat64Unbounded (av + bv - s) := by
        simpa [hs_rn] using ((rnd_01 M).2.2.2.2 av bv ha.1 hb.1).1
      have hd_fin : IsFloat64 (av + bv - s) := ⟨hd_mem, le_trans hd_le_970 pow970_le_omegaMax⟩
      have hs_val : roundRNVal M.rn M.rn_mem (av + bv) = .finite s hs := by
        unfold roundRNVal; simp only [← hs_rn, dif_pos hs.2]
      simp only [sumExactOrdered, M.add_rn_eq, ieeeAdd]
      rw [hs_val, sub_rn_fin, roundRNVal_of_isFloat64 M hsa_fin,
          sub_rn_fin, show bv - (s - av) = av + bv - s by ring,
          roundRNVal_of_isFloat64 M hd_fin]
      trivial

end NSOrbit
