import Mathlib
import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.Rnd100Main

open NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit.Rnd131MainV2

private lemma zpow_le_omegaMax {k : ℤ} (hk : k ≤ 1023) : (2 : ℝ) ^ k ≤ omegaMax := by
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

private lemma isFloat64_zpow (t : ℤ) (hlo : (-1022 : ℤ) ≤ t) (hhi : t ≤ 1023) :
    IsFloat64 ((2 : ℝ) ^ t) := by
  refine ⟨⟨1, t, by norm_num, by omega, by simp⟩, ?_⟩
  rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) t)]
  exact zpow_le_omegaMax hhi

private lemma pow2i_val (t : ℤ) (hlo : (-1022 : ℤ) ≤ t) (hhi : t ≤ 1023) :
    (pow2i t).val = (2 : ℝ) ^ t ∧ (pow2i t).IsFin := by
  rw [pow2i_eq t hlo hhi]
  exact ⟨rfl, trivial⟩

private lemma isFin_of_abs_fLe_fin {a b : Float64Val} (hb : b.IsFin) (h : fLe a.abs b) : a.IsFin := by
  cases a <;> cases b <;> simp [Float64Val.abs, fLe, Float64Val.IsFin] at hb h ⊢

private lemma le_of_fLe {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : fLe a b) :
    a.val ≤ b.val := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
    cases b with
    | posInf => exact absurd hb (by simp [Float64Val.IsFin])
    | negInf => exact absurd hb (by simp [Float64Val.IsFin])
    | nan => exact absurd hb (by simp [Float64Val.IsFin])
    | finite bv hbv => simpa [fLe, Float64Val.val] using h

private lemma abs_val_eq (a : Float64Val) (ha : a.IsFin) : a.abs.val = |a.val| := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav => rfl

private lemma isFin_of_abs_isFin {a : Float64Val} (h : a.abs.IsFin) : a.IsFin := by
  cases a <;> simp [Float64Val.abs, Float64Val.IsFin] at h ⊢

private lemma wordsToInt_toWords (N : ℤ) (hN : |N| < (2 : ℤ) ^ 95) :
    Rnd2bDefs.wordsToInt (Rnd2bDefs.toWords (u128 N)) = N := by
  have h1 : 0 ≤ N + (2 : ℤ) ^ 95 := by linarith [abs_lt.mp hN]
  have h2 : N + (2 : ℤ) ^ 95 < (2 : ℤ) ^ 96 := by linarith [abs_lt.mp hN]
  unfold Rnd2bDefs.wordsToInt Rnd2bDefs.toWords Rnd2aDefs.u32 u128
  dsimp only
  have hv : (N % 2 ^ 128 + 2 ^ 95) % 2 ^ 128 = N + 2 ^ 95 := by omega
  rw [hv]
  omega

private lemma u128_add (a b : ℤ) : u128 (u128 a + u128 b) = u128 (a + b) := by
  unfold u128
  omega

end NSOrbit.Rnd131MainV2

namespace NSOrbit

theorem rnd_131 : RND_131 := by
  intro M t h l ht_lo ht_hi hNR f N v
  have ⟨hf_val, hf_fin⟩ := Rnd131MainV2.pow2i_val t (by omega) (by omega)
  set ah := nearestInt128 M h f
  set al := nearestInt128 M l f
  set bound := pow2i 94
  set boundLo := M.mul_rn bound (f64 (1 / 2))
  have ⟨hb_val, hb_fin⟩ := Rnd131MainV2.pow2i_val 94 (by omega) (by omega)
  have hhalf_mem : IsFloat64 (1 / 2 : ℝ) := by
    have := Rnd131MainV2.isFloat64_zpow (-1) (by omega) (by omega)
    simpa using this
  have hblo_eq : boundLo.val = (2 : ℝ) ^ (93 : ℤ) ∧ boundLo.IsFin := by
    unfold boundLo
    rw [M.mul_rn_eq]
    have h93_mem : IsFloat64Unbounded ((2 : ℝ) ^ (93 : ℤ)) :=
      ⟨1, 93, by norm_num, by omega, by simp⟩
    have hrn93 : M.rn ((2 : ℝ) ^ (93 : ℤ)) = (2 : ℝ) ^ (93 : ℤ) := by
      have hn := M.rn_nearest ((2 : ℝ) ^ (93 : ℤ)) ((2 : ℝ) ^ (93 : ℤ)) h93_mem
      simp at hn
      exact sub_eq_zero.mp hn
    have h93_fin : |(2 : ℝ) ^ (93 : ℤ)| ≤ omegaMax := by
      rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) 93)]
      exact Rnd131MainV2.zpow_le_omegaMax (by omega)
    have hbd : bound = .finite ((2 : ℝ) ^ (94 : ℤ)) (Rnd131MainV2.isFloat64_zpow 94 (by omega) (by omega)) :=
      pow2i_eq 94 (by omega) (by omega)
    have hprod' : (2 : ℝ) ^ (94 : ℤ) * (1 / 2 : ℝ) = (2 : ℝ) ^ (93 : ℤ) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [hbd]
    simp only [f64, hhalf_mem, ↓reduceDIte, ieeeMul, roundRNVal, hprod', hrn93, h93_fin,
      Float64Val.val, Float64Val.IsFin, and_self]
  rcases hNR with ⟨hh_le, hl_le, _⟩
  have hah_y_fin : ah.y.IsFin := Rnd131MainV2.isFin_of_abs_fLe_fin hb_fin hh_le
  have hal_y_fin : al.y.IsFin := Rnd131MainV2.isFin_of_abs_fLe_fin hblo_eq.2 hl_le
  have hah_abs_fin : ah.y.abs.IsFin := by
    cases hya : ah.y <;> simp [hya, Float64Val.abs, Float64Val.IsFin] at hah_y_fin ⊢
  have hal_abs_fin : al.y.abs.IsFin := by
    cases hya : al.y <;> simp [hya, Float64Val.abs, Float64Val.IsFin] at hal_y_fin ⊢
  have hah_abs : |ah.y.val| ≤ (2 : ℝ) ^ (94 : ℤ) := by
    have h1 := Rnd131MainV2.le_of_fLe hah_abs_fin hb_fin hh_le
    rw [Rnd131MainV2.abs_val_eq _ hah_y_fin, hb_val] at h1
    exact h1
  have hal_abs : |al.y.val| ≤ (2 : ℝ) ^ (93 : ℤ) := by
    have h1 := Rnd131MainV2.le_of_fLe hal_abs_fin hblo_eq.2 hl_le
    rw [Rnd131MainV2.abs_val_eq _ hal_y_fin, hblo_eq.1] at h1
    exact h1
  have hx_hyp : ∀ (x : Float64Val), (nearestInt128 M x f).y.IsFin →
      |(nearestInt128 M x f).y.val| ≤ (2 : ℝ) ^ (94 : ℤ) →
      x.IsFin ∧ |x.val * (2 : ℝ) ^ t| ≤ (2 : ℝ) ^ (124 : ℤ) := by
    intro x hy_fin hy_abs
    dsimp only [nearestInt128] at hy_fin hy_abs
    have hf_eq : f = .finite ((2 : ℝ) ^ t) (Rnd131MainV2.isFloat64_zpow t (by omega) (by omega)) :=
      pow2i_eq t (by omega) (by omega)
    have hq_fin : (M.mul_rn x f).IsFin := by
      cases hq : M.mul_rn x f <;> simp [hq, rintF, Float64Val.IsFin] at hy_fin ⊢
    have hx_fin : x.IsFin := by
      rw [M.mul_rn_eq, hf_eq] at hq_fin
      cases hx : x <;> simp [hx, ieeeMul, Float64Val.IsFin] at hq_fin ⊢
      · split_ifs at hq_fin <;> simp at hq_fin
      · split_ifs at hq_fin <;> simp at hq_fin
    have hq_val : (M.mul_rn x f).val = M.rn (x.val * (2 : ℝ) ^ t) := by
      rw [M.mul_rn_eq, hf_eq] at hq_fin ⊢
      cases hx : x with
      | posInf => rw [hx] at hx_fin; exact absurd hx_fin (by simp [Float64Val.IsFin])
      | negInf => rw [hx] at hx_fin; exact absurd hx_fin (by simp [Float64Val.IsFin])
      | nan => rw [hx] at hx_fin; exact absurd hx_fin (by simp [Float64Val.IsFin])
      | finite xv hxv =>
        simp only [hx, ieeeMul, roundRNVal] at hq_fin ⊢
        split_ifs at hq_fin ⊢ with h
        · simp [Float64Val.val]
        · exact absurd hq_fin (by simp [Float64Val.IsFin])
        · exact absurd hq_fin (by simp [Float64Val.IsFin])
    have hrn_abs : |M.rn (x.val * (2 : ℝ) ^ t)| ≤ (2 : ℝ) ^ (94 : ℤ) + 1 := by
      rw [← hq_val]
      cases hq : M.mul_rn x f with
      | posInf => rw [hq] at hq_fin; exact absurd hq_fin (by simp [Float64Val.IsFin])
      | negInf => rw [hq] at hq_fin; exact absurd hq_fin (by simp [Float64Val.IsFin])
      | nan => rw [hq] at hq_fin; exact absurd hq_fin (by simp [Float64Val.IsFin])
      | finite qv hqv =>
        simp only [hq, rintF, Float64Val.val] at hy_abs ⊢
        have hdiff : |qv - (rintZ qv : ℝ)| ≤ 1 := by
          unfold rintZ
          set n : ℤ := ⌊qv⌋
          have hlo : (n : ℝ) ≤ qv := Int.floor_le qv
          have hhi : qv < (n : ℝ) + 1 := Int.lt_floor_add_one qv
          split_ifs <;> push_cast <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hrint_mem : IsFloat64 (rintZ qv : ℝ) := by
          simp only [hq, rintF, f64, Float64Val.IsFin] at hy_fin
          split_ifs at hy_fin with hm
          · exact hm
          · exact absurd hy_fin (by simp)
        have hy_abs' : |(rintZ qv : ℝ)| ≤ (2 : ℝ) ^ (94 : ℤ) := by
          simpa [f64, hrint_mem, Float64Val.val] using hy_abs
        calc |qv| = |(qv - (rintZ qv : ℝ)) + (rintZ qv : ℝ)| := by ring_nf
          _ ≤ |qv - (rintZ qv : ℝ)| + |(rintZ qv : ℝ)| := abs_add_le _ _
          _ ≤ 1 + (2 : ℝ) ^ (94 : ℤ) := by linarith
          _ = (2 : ℝ) ^ (94 : ℤ) + 1 := by ring
    refine ⟨hx_fin, ?_⟩
    by_contra hgt
    push Not at hgt
    have h124_pos : IsFloat64Unbounded ((2 : ℝ) ^ (124 : ℤ)) :=
      ⟨1, 124, by norm_num, by omega, by simp⟩
    have h124_neg : IsFloat64Unbounded (-(2 : ℝ) ^ (124 : ℤ)) :=
      ⟨-1, 124, by norm_num, by omega, by simp⟩
    rcases lt_or_ge (x.val * (2 : ℝ) ^ t) 0 with hneg | hnn
    · rw [abs_of_neg hneg] at hgt
      have hnear := M.rn_nearest (x.val * (2 : ℝ) ^ t) (-(2 : ℝ) ^ (124 : ℤ)) h124_neg
      have h1 : (2 : ℝ) ^ (94 : ℤ) + 1 < (2 : ℝ) ^ (124 : ℤ) := by norm_num
      have hle1 : M.rn (x.val * (2 : ℝ) ^ t) ≥ -((2 : ℝ) ^ (94 : ℤ) + 1) := (abs_le.mp hrn_abs).1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hnear
      linarith
    · rw [abs_of_nonneg hnn] at hgt
      have hnear := M.rn_nearest (x.val * (2 : ℝ) ^ t) ((2 : ℝ) ^ (124 : ℤ)) h124_pos
      have h1 : (2 : ℝ) ^ (94 : ℤ) + 1 < (2 : ℝ) ^ (124 : ℤ) := by norm_num
      have hle1 : M.rn (x.val * (2 : ℝ) ^ t) ≤ (2 : ℝ) ^ (94 : ℤ) + 1 := (abs_le.mp hrn_abs).2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hnear
      linarith
  have ⟨hh_fin, hh_bnd⟩ := hx_hyp h hah_y_fin hah_abs
  have ⟨hl_fin, hl_bnd⟩ := hx_hyp l hal_y_fin (hal_abs.trans (by
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (93 : ℤ) ≤ 94)))
  have h100_h := rnd_100 M h t hh_fin (by omega) (by omega) hh_bnd
  have h100_l := rnd_100 M l t hl_fin (by omega) (by omega) hl_bnd
  rcases h100_h with ⟨_, hah_yn, _, hah_v, hah_err, hah_r, _⟩
  rcases h100_l with ⟨_, hal_yn, _, hal_v, hal_err, hal_r, _⟩
  have hah_n_abs : |ah.n| ≤ (2 : ℤ) ^ 94 := by
    have : |(ah.n : ℝ)| ≤ ((2 ^ 94 : ℤ) : ℝ) := by
      rw [← hah_yn]
      calc |ah.y.val| ≤ (2 : ℝ) ^ (94 : ℤ) := hah_abs
        _ = ((2 ^ 94 : ℤ) : ℝ) := by norm_num
    exact_mod_cast this
  have hal_n_abs : |al.n| ≤ (2 : ℤ) ^ 93 := by
    have : |(al.n : ℝ)| ≤ ((2 ^ 93 : ℤ) : ℝ) := by
      rw [← hal_yn]
      calc |al.y.val| ≤ (2 : ℝ) ^ (93 : ℤ) := hal_abs
        _ = ((2 ^ 93 : ℤ) : ℝ) := by norm_num
    exact_mod_cast this
  have hN_abs : |N| < (2 : ℤ) ^ 95 := by
    change |ah.n + al.n| < (2 : ℤ) ^ 95
    have h1 := abs_add_le ah.n al.n
    omega
  refine ⟨hN_abs, ?_, ?_⟩
  · have hv_eq : v = u128 N := by
      change u128 (ah.v + al.v) = u128 (ah.n + al.n)
      rw [hah_v, hal_v]
      exact Rnd131MainV2.u128_add ah.n al.n
    rw [hv_eq]
    exact Rnd131MainV2.wordsToInt_toWords N hN_abs
  · have hcast : (N : ℝ) = (ah.n : ℝ) + (al.n : ℝ) := by
      change ((ah.n + al.n : ℤ) : ℝ) = (ah.n : ℝ) + (al.n : ℝ)
      push_cast; rfl
    rw [hcast]
    calc |(h.val + l.val) * (2 : ℝ) ^ t - ((ah.n : ℝ) + (al.n : ℝ))|
        = |(h.val * (2 : ℝ) ^ t - (ah.n : ℝ)) + (l.val * (2 : ℝ) ^ t - (al.n : ℝ))| := by
            ring_nf
      _ ≤ |h.val * (2 : ℝ) ^ t - (ah.n : ℝ)| + |l.val * (2 : ℝ) ^ t - (al.n : ℝ)| :=
            abs_add_le _ _
      _ ≤ |ah.rest.val| + |al.rest.val| := add_le_add hah_err hal_err
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hah_r hal_r
      _ = 1 := by norm_num

end NSOrbit
