import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd100Main
import NSOrbit.Proofs.Rnd101Main
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.Rnd205Main
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA

namespace NSOrbit.Rnd103Main

private lemma u_pos : (0 : ℝ) < u := by unfold u; positivity
private lemma u_lt_one : u < 1 := by unfold u; norm_num
private lemma u_le_e15 : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num

private lemma roundRNVal_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h01 := (rnd_01 M).1.2.2.1 x hx.1
  unfold roundRNVal
  rw [dif_pos (h01.symm ▸ hx.2)]
  congr 1

private lemma f64_eq_finite {x : ℝ} (hx : IsFloat64 x) : f64 x = .finite x hx :=
  dif_pos hx

private lemma f64_val_exact {x : ℝ} (hx : IsFloat64 x) : (f64 x).val = x := by
  rw [f64_eq_finite hx]; rfl

private lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx le_rfl) (M.ru_ge x)

private lemma ru_mono (M : ArithModel) {x y : ℝ} (hxy : x ≤ y) : M.ru x ≤ M.ru y :=
  M.ru_least x (M.ru y) (M.ru_mem y) (le_trans hxy (M.ru_ge y))

private lemma rn_mono (M : ArithModel) {x y : ℝ} (hxy : x ≤ y) : M.rn x ≤ M.rn y :=
  (rnd_01 M).1.1 hxy

private lemma omegaMax_pos : 0 < omegaMax := by
  have h : (2 : ℝ) ^ (971 : ℤ) < (2 : ℝ) ^ (1024 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  unfold omegaMax; exact sub_pos.mpr h

private lemma isFloat64_neg_omegaMax : IsFloat64 (-omegaMax) := by
  refine ⟨?_, by rw [abs_neg, abs_of_pos omegaMax_pos]⟩
  rcases RoundingBallsAux.isFloat64_omegaMax.1 with ⟨m, e, hm, he, hval⟩
  refine ⟨-m, e, by simpa [abs_neg] using hm, he, ?_⟩
  rw [hval]; push_cast; ring

private lemma lit_val_le (M : ArithModel) {x : ℝ} (hx : |x| ≤ omegaMax) :
    (lit M x).val = M.rn x := by
  unfold lit roundRNVal
  have hrm : |M.rn x| ≤ omegaMax := by
    have h1 := (rnd_01 M).1.2.2.1 omegaMax RoundingBallsAux.isFloat64_omegaMax.1
    have h2 := (rnd_01 M).1.2.2.1 (-omegaMax) isFloat64_neg_omegaMax.1
    have hle := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith [rn_mono M hle.1], by linarith [rn_mono M hle.2]⟩
  rw [dif_pos hrm]
  rfl

private lemma pow2_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e := by positivity

private lemma isFloat64_mul_pow2 {y : ℝ} {e : ℤ}
    (hy : IsFloat64Unbounded y) (he_lo : -980 ≤ e)
    (hy_ge : y = 0 ∨ 1 ≤ |y|) (hhi : |y * (2 : ℝ) ^ e| ≤ omegaMax) :
    IsFloat64 (y * (2 : ℝ) ^ e) := by
  refine ⟨?_, hhi⟩
  rcases hy_ge with rfl | h1
  · simp only [zero_mul]
    exact RoundingBallsAux.isFloat64_zero.1
  · rcases hy with ⟨M, k, hM, hk, rfl⟩
    have hpow : (1 : ℝ) ≤ |(M : ℝ)| * (2 : ℝ) ^ k := by
      rwa [abs_mul, abs_of_pos (pow2_pos k)] at h1
    have hM_lt : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : (M : ℝ) ≤ (2 : ℝ) ^ (53 : ℤ) - 1 := by exact_mod_cast (abs_le.mp hM).2
      have : -((2 : ℝ) ^ (53 : ℤ) - 1) ≤ (M : ℝ) := by exact_mod_cast (abs_le.mp hM).1
      rw [abs_lt]; constructor <;> linarith
    have hk_ge : (-52 : ℤ) ≤ k := by
      by_contra hlt
      push Not at hlt
      have hk_le : k ≤ -53 := by omega
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-53 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) hk_le
      have hprod : |(M : ℝ)| * (2 : ℝ) ^ k < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by
        calc |(M : ℝ)| * (2 : ℝ) ^ k
            < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ k := mul_lt_mul_of_pos_right hM_lt (pow2_pos k)
          _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) := by gcongr
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hprod
      norm_num at hprod
      linarith
    refine ⟨M, k + e, hM, by omega, ?_⟩
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma shift_abs_le (R : Row) (hsign : R.innerSign = 1 ∨ R.innerSign = -1)
    (h500 : match R.innerExp with | none => True | some p => ∀ k < R.inner, |p k| ≤ 500)
    {a : ℕ} (ha : a < R.nVals) : |R.shift a| ≤ 500 := by
  unfold Row.shift
  cases hE : R.innerExp with
  | none => norm_num
  | some p =>
    rw [hE] at h500
    have hnp : 0 < nParts R.cx := by cases R.cx <;> decide
    have hk : a / nParts R.cx < R.inner := by
      unfold Row.nVals at ha
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hp := h500 _ hk
    rcases hsign with hs | hs <;> simp [hs, hp]

private lemma norm_mul_pow2_le (M : ArithModel) {norm : Float64Val} {s : ℤ} {rho : Float64Val}
    {bits : ℕ} (hnorm_f : norm.IsFin) (hnorm_nn : 0 ≤ norm.val)
    (hrho_f : rho.IsFin) (hrho_nn : 0 ≤ rho.val)
    (hs1 : -480 ≤ s) (hs2 : s ≤ 480)
    (hbits : bits ≤ 124)
    (hle : fLe (M.add_ru (M.mul_ru norm (pow2i s)) rho) (pow2i bits)) :
    norm.val * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (124 : ℤ) ∧ rho.val ≤ (2 : ℝ) ^ (124 : ℤ) := by
  have hp_eq : pow2i s = .finite ((2 : ℝ) ^ s) (RoundingBallsAux.isFloat64_zpow s (by omega) (by omega)) :=
    pow2i_eq s (by omega) (by omega)
  have hb_eq : pow2i bits = .finite ((2 : ℝ) ^ (bits : ℤ))
      (RoundingBallsAux.isFloat64_zpow (bits : ℤ) (by omega) (by omega)) :=
    pow2i_eq bits (by omega) (by omega)
  cases hn : norm with
  | posInf => exact absurd (hn ▸ hnorm_f) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hn ▸ hnorm_f) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hn ▸ hnorm_f) (by simp [Float64Val.IsFin])
  | finite nv hnv =>
  cases hr : rho with
  | posInf => exact absurd (hr ▸ hrho_f) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hr ▸ hrho_f) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hr ▸ hrho_f) (by simp [Float64Val.IsFin])
  | finite rv hrv =>
  rw [hn] at hnorm_nn
  rw [hr] at hrho_nn
  dsimp only [Float64Val.val] at hnorm_nn hrho_nn
  have hmul_eq : M.mul_ru (.finite nv hnv) (pow2i s) = roundRUVal M.ru M.ru_mem (nv * (2 : ℝ) ^ s) := by
    rw [hp_eq, M.mul_ru_eq]; rfl
  rw [hn, hr, hmul_eq, hb_eq] at hle
  have hru_nv : nv * (2 : ℝ) ^ s ≤ M.ru (nv * (2 : ℝ) ^ s) := M.ru_ge _
  have hnv_nn : 0 ≤ nv * (2 : ℝ) ^ s := mul_nonneg hnorm_nn (pow2_pos s).le
  have hm_fin : |M.ru (nv * (2 : ℝ) ^ s)| ≤ omegaMax := by
    by_contra hgt
    push Not at hgt
    rw [abs_of_nonneg (le_trans hnv_nn hru_nv)] at hgt
    have hgt' : omegaMax < nv * (2 : ℝ) ^ s := by
      by_contra hle'
      push Not at hle'
      have hru_om := ru_exact M RoundingBallsAux.isFloat64_omegaMax.1
      have hmono := ru_mono M hle'
      linarith
    have hinf : roundRUVal M.ru M.ru_mem (nv * (2 : ℝ) ^ s) = .posInf := by
      unfold roundRUVal
      have hnot : ¬ |M.ru (nv * (2 : ℝ) ^ s)| ≤ omegaMax :=
        not_le.mpr (by rw [abs_of_nonneg (le_trans hnv_nn hru_nv)]; exact hgt)
      rw [dif_neg hnot, if_pos hgt']
    rw [hinf, M.add_ru_eq] at hle
    simp [ieeeAdd, fLe] at hle
  have hmul_f : roundRUVal M.ru M.ru_mem (nv * (2 : ℝ) ^ s) =
      .finite (M.ru (nv * (2 : ℝ) ^ s)) ⟨M.ru_mem _, hm_fin⟩ := by
    unfold roundRUVal; rw [dif_pos hm_fin]
  rw [hmul_f, M.add_ru_eq] at hle
  simp only [ieeeAdd] at hle
  have hsum_nn : 0 ≤ M.ru (nv * (2 : ℝ) ^ s) + rv := add_nonneg (le_trans hnv_nn hru_nv) hrho_nn
  have hru_sum_ge : M.ru (nv * (2 : ℝ) ^ s) + rv ≤ M.ru (M.ru (nv * (2 : ℝ) ^ s) + rv) := M.ru_ge _
  have hsum_fin : |M.ru (M.ru (nv * (2 : ℝ) ^ s) + rv)| ≤ omegaMax := by
    by_contra hgt
    push Not at hgt
    rw [abs_of_nonneg (le_trans hsum_nn hru_sum_ge)] at hgt
    have hgt' : omegaMax < M.ru (nv * (2 : ℝ) ^ s) + rv := by
      by_contra hle'
      push Not at hle'
      have hru_om := ru_exact M RoundingBallsAux.isFloat64_omegaMax.1
      have hmono := ru_mono M hle'
      linarith
    have hinf : roundRUVal M.ru M.ru_mem (M.ru (nv * (2 : ℝ) ^ s) + rv) = .posInf := by
      unfold roundRUVal
      have hnot : ¬ |M.ru (M.ru (nv * (2 : ℝ) ^ s) + rv)| ≤ omegaMax :=
        not_le.mpr (by rw [abs_of_nonneg (le_trans hsum_nn hru_sum_ge)]; exact hgt)
      rw [dif_neg hnot, if_pos hgt']
    rw [hinf] at hle
    simp [fLe] at hle
  have hadd_f : roundRUVal M.ru M.ru_mem (M.ru (nv * (2 : ℝ) ^ s) + rv) =
      .finite (M.ru (M.ru (nv * (2 : ℝ) ^ s) + rv)) ⟨M.ru_mem _, hsum_fin⟩ := by
    unfold roundRUVal; rw [dif_pos hsum_fin]
  rw [hadd_f] at hle
  simp only [fLe] at hle
  have h2b : (2 : ℝ) ^ (bits : ℤ) ≤ (2 : ℝ) ^ (124 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  constructor
  · change nv * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (124 : ℤ); linarith
  · change rv ≤ (2 : ℝ) ^ (124 : ℤ); linarith

private lemma zpow_le_omegaMax {k : ℤ} (hk : k ≤ 1023) : (2 : ℝ) ^ k ≤ omegaMax := by
  have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk
  have h2 := (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2
  rw [abs_of_pos (pow2_pos 1023)] at h2
  exact le_trans h1 h2

private lemma norm_val_lt_10_105 (M : ArithModel) {norm : Float64Val}
    (hnorm_f : norm.IsFin) (hmod : NormModerate M norm) :
    norm.val < (2 : ℝ) ^ (350 : ℤ) := by
  have h10_le : (10 : ℝ) ^ (105 : ℕ) < (2 : ℝ) ^ (350 : ℤ) := by
    calc (10 : ℝ) ^ (105 : ℕ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (35 : ℕ) := by ring
      _ < ((2 : ℝ) ^ (10 : ℕ)) ^ (35 : ℕ) :=
          pow_lt_pow_left₀ (by norm_num) (by positivity) (by norm_num)
      _ = (2 : ℝ) ^ (350 : ℤ) := by rw [← pow_mul, ← zpow_natCast]; norm_num
  have h10_om : |(10 : ℝ) ^ (105 : ℕ)| ≤ omegaMax := by
    rw [abs_of_pos (by positivity)]
    exact le_trans h10_le.le (zpow_le_omegaMax (by norm_num))
  have hlit_le : (lit M ((10 : ℝ) ^ (105 : ℕ))).val ≤ (2 : ℝ) ^ (350 : ℤ) := by
    rw [lit_val_le M h10_om]
    have h2 : IsFloat64Unbounded ((2 : ℝ) ^ (350 : ℤ)) :=
      (RoundingBallsAux.isFloat64_zpow 350 (by norm_num) (by norm_num)).1
    have hrn := (rnd_01 M).1.2.2.1 ((2 : ℝ) ^ (350 : ℤ)) h2
    have hmono := rn_mono M h10_le.le
    linarith
  cases hn : norm with
  | posInf => exact absurd (hn ▸ hnorm_f) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hn ▸ hnorm_f) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hn ▸ hnorm_f) (by simp [Float64Val.IsFin])
  | finite nv hnv =>
    rw [hn] at hmod
    have hlit_f : (lit M ((10 : ℝ) ^ (105 : ℕ))).IsFin := by
      unfold lit roundRNVal
      have hrm : |M.rn ((10 : ℝ) ^ (105 : ℕ))| ≤ omegaMax := by
        have h1 := (rnd_01 M).1.2.2.1 omegaMax RoundingBallsAux.isFloat64_omegaMax.1
        have h2 := (rnd_01 M).1.2.2.1 (-omegaMax) isFloat64_neg_omegaMax.1
        have hle := abs_le.mp h10_om
        exact abs_le.mpr ⟨by linarith [rn_mono M hle.1], by linarith [rn_mono M hle.2]⟩
      rw [dif_pos hrm]; trivial
    cases hl : lit M ((10 : ℝ) ^ (105 : ℕ)) with
    | posInf => exact absurd (hl ▸ hlit_f) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (hl ▸ hlit_f) (by simp [Float64Val.IsFin])
    | nan => exact absurd (hl ▸ hlit_f) (by simp [Float64Val.IsFin])
    | finite lv hlv =>
      rw [hl] at hlit_le
      unfold NormModerate at hmod
      rw [hl] at hmod
      have : nv < lv := hmod
      dsimp only [Float64Val.val] at hlit_le ⊢
      linarith

private lemma mul_rn_pow2_exact (M : ArithModel) {y : Float64Val} {t : ℤ}
    (hy_f : y.IsFin) (ht_lo : -980 ≤ t) (ht_hi : t ≤ 980)
    (hy_ge : y.val = 0 ∨ 1 ≤ |y.val|)
    (hhi : |y.val * (2 : ℝ) ^ (-t)| ≤ omegaMax) :
    (M.mul_rn y (pow2i (-t))).IsFin ∧
    (M.mul_rn y (pow2i (-t))).val = y.val * (2 : ℝ) ^ (-t) := by
  cases hy : y with
  | posInf => exact absurd (hy ▸ hy_f) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hy ▸ hy_f) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hy ▸ hy_f) (by simp [Float64Val.IsFin])
  | finite yv hyv =>
    rw [hy] at hy_ge hhi
    have his : IsFloat64 (yv * (2 : ℝ) ^ (-t)) :=
      isFloat64_mul_pow2 hyv.1 (by omega) hy_ge hhi
    have hp := pow2i_eq (-t) (by omega) (by omega)
    rw [M.mul_rn_eq, hp]
    simp only [ieeeMul]
    rw [roundRNVal_exact M his]
    exact ⟨trivial, rfl⟩

private lemma rintZ_of_int (n : ℤ) : rintZ (n : ℝ) = n := by
  unfold rintZ
  have hfl : ⌊(n : ℝ)⌋ = n := Int.floor_intCast n
  have hfr : Int.fract (n : ℝ) = 0 := Int.fract_intCast n
  rw [hfr, hfl]
  norm_num

private lemma mul_rn_exact_of_isFloat64 (M : ArithModel) {x : Float64Val} {t : ℤ} {n : ℤ}
    (hx_f : x.IsFin) (ht1 : -1022 ≤ t) (ht2 : t ≤ 1023)
    (heq : x.val * (2 : ℝ) ^ t = (n : ℝ)) (hn_is : IsFloat64 (n : ℝ)) :
    M.mul_rn x (pow2i t) = .finite (n : ℝ) hn_is := by
  cases hx : x with
  | posInf => exact absurd (hx ▸ hx_f) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hx ▸ hx_f) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hx ▸ hx_f) (by simp [Float64Val.IsFin])
  | finite xv hxv =>
    rw [hx] at heq
    have hp := pow2i_eq t ht1 ht2
    rw [M.mul_rn_eq, hp]
    simp only [ieeeMul]
    rw [show xv * (2 : ℝ) ^ t = (n : ℝ) from heq]
    exact roundRNVal_exact M hn_is

private lemma nearestInt128_reread (M : ArithModel) {x : Float64Val} {t : ℤ} {n : ℤ}
    (hx_f : x.IsFin) (ht1 : -1022 ≤ t) (ht2 : t ≤ 1023)
    (heq : x.val * (2 : ℝ) ^ t = (n : ℝ)) (hn_is : IsFloat64 (n : ℝ)) :
    (nearestInt128 M x (pow2i t)).n = n ∧ (nearestInt128 M x (pow2i t)).rest = float64Zero := by
  have hmul := mul_rn_exact_of_isFloat64 M hx_f ht1 ht2 heq hn_is
  have hrint : rintF (.finite (n : ℝ) hn_is) = .finite (n : ℝ) hn_is := by
    dsimp only [rintF]
    rw [rintZ_of_int n]
    exact f64_eq_finite hn_is
  have hsub : M.sub_rn (.finite (n : ℝ) hn_is) (.finite (n : ℝ) hn_is) = float64Zero := by
    rw [M.sub_rn_eq]
    simp only [ieeeAdd, Float64Val.neg]
    rw [add_neg_cancel]
    exact roundRNVal_exact M RoundingBallsAux.isFloat64_zero
  have hcond : ¬ (fLt (Float64Val.finite (n : ℝ) hn_is).abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧
      ¬ fEq x float64Zero) := by
    rintro ⟨hlt, hne⟩
    have hp400 : IsFloat64 ((2 : ℝ) ^ (-400 : ℤ)) :=
      RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num)
    by_cases hn0 : n = 0
    · subst hn0
      have hx0 : x.val = 0 := by
        have hpos : (2 : ℝ) ^ t ≠ 0 := (pow2_pos t).ne'
        simpa [hpos] using heq
      cases hx : x with
      | finite xv hxv =>
        rw [hx] at hx0 hne
        dsimp only [Float64Val.val] at hx0
        exact hne (by simpa [fEq, float64Zero] using hx0)
      | posInf => exact absurd (hx ▸ hx_f) (by simp [Float64Val.IsFin])
      | negInf => exact absurd (hx ▸ hx_f) (by simp [Float64Val.IsFin])
      | nan => exact absurd (hx ▸ hx_f) (by simp [Float64Val.IsFin])
    · have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have habs_lt : |(n : ℝ)| < (2 : ℝ) ^ (-400 : ℤ) := by
        rw [f64_eq_finite hp400] at hlt
        exact hlt
      have h400_lt : (2 : ℝ) ^ (-400 : ℤ) < 1 := by
        calc (2 : ℝ) ^ (-400 : ℤ) < (2 : ℝ) ^ (0 : ℤ) :=
              zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
          _ = 1 := by simp
      linarith
  unfold nearestInt128
  dsimp only
  rw [hmul, hrint, hsub]
  change rintZ (n : ℝ) = n ∧ _
  rw [rintZ_of_int n]
  exact ⟨rfl, by rw [if_neg hcond]⟩

private lemma min_pos_float64 {x : ℝ} (hx : IsFloat64Unbounded x) (hpos : 0 < x) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ x := by
  rcases hx with ⟨M, e, _, he, rfl⟩
  have hM_pos : 0 < M := by
    by_contra hle; push Not at hle
    have : (M : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith [pow2_pos e]
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have he_pow : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) he
  nlinarith [pow2_pos e]

private lemma roundRUVal_zero (M : ArithModel) :
    roundRUVal M.ru M.ru_mem 0 = float64Zero := by
  have h := ru_exact M RoundingBallsAux.isFloat64_zero.1
  unfold roundRUVal float64Zero
  rw [dif_pos (by rw [h, abs_zero]; exact le_trans (pow2_pos 0).le (zpow_le_omegaMax (by norm_num)) |>.trans' (by norm_num))]
  congr 1

private lemma add_ru_zero_zero (M : ArithModel) :
    M.add_ru float64Zero float64Zero = float64Zero := by
  rw [M.add_ru_eq]
  simp only [ieeeAdd, float64Zero, add_zero]
  exact roundRUVal_zero M

private lemma mul_ru_zero_left (M : ArithModel) {b : Float64Val} (hb : b.IsFin) :
    M.mul_ru float64Zero b = float64Zero := by
  cases hb_e : b with
  | posInf => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
  | finite bv hbv =>
    rw [M.mul_ru_eq]
    simp only [ieeeMul, float64Zero, zero_mul]
    exact roundRUVal_zero M

private lemma fma_ru_zero_zero (M : ArithModel) :
    M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by
  rw [M.fma_ru_eq]
  simp only [ieeeFma, float64Zero, zero_mul, add_zero]
  exact roundRUVal_zero M

private lemma add_rn_zero_zero (M : ArithModel) :
    M.add_rn float64Zero float64Zero = float64Zero := by
  rw [M.add_rn_eq]
  simp only [ieeeAdd, float64Zero, add_zero]
  exact roundRNVal_exact M RoundingBallsAux.isFloat64_zero

private lemma mul_rn_zero_left (M : ArithModel) {b : Float64Val} (hb : b.IsFin) :
    M.mul_rn float64Zero b = float64Zero := by
  cases hb_e : b with
  | posInf => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
  | negInf => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
  | nan => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
  | finite bv hbv =>
    rw [M.mul_rn_eq]
    simp only [ieeeMul, float64Zero, zero_mul]
    exact roundRNVal_exact M RoundingBallsAux.isFloat64_zero

private lemma foldl_fma_ru_zero (M : ArithModel) (l : List ℕ) (f : ℕ → Float64Val)
    (hf : ∀ a ∈ l, f a = float64Zero) :
    l.foldl (fun sq a => M.fma_ru (f a) (f a) sq) float64Zero = float64Zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hf x List.mem_cons_self, fma_ru_zero_zero]
    exact ih fun a ha => hf a (List.mem_cons_of_mem x ha)

private lemma foldl_add_ru_zero (M : ArithModel) (l : List ℕ) (f : ℕ → Float64Val)
    (hf : ∀ a ∈ l, f a = float64Zero) :
    l.foldl (fun acc k => M.add_ru acc (f k)) float64Zero = float64Zero := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, hf x List.mem_cons_self, add_ru_zero_zero]
    exact ih fun a ha => hf a (List.mem_cons_of_mem x ha)

private lemma warpSumRU_zero (M : ArithModel) (s : ℕ → Float64Val) (hs : ∀ k, s k = float64Zero) :
    ∀ k, warpSumRU M s k = float64Zero := by
  have hstep : ∀ st (f : ℕ → Float64Val), (∀ k, f k = float64Zero) →
      ∀ k, warpStep M st f k = float64Zero := by
    intro st f hf k; unfold warpStep; rw [hf k, hf (k ^^^ st), add_ru_zero_zero]
  intro k
  unfold warpSumRU
  exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 _ hs)))) k

private lemma rowRho_zero_of_rests_zero (M : ArithModel) (Lb : ArithLibsV5)
    (R : Row) (s : ℤ) (norm : Float64Val) (hO : OutsideFactsV5 M Lb)
    (hrest : ∀ a < R.nVals,
      (rowNearHi M R s a).rest = float64Zero ∧ (rowNearLo M R s a).rest = float64Zero) :
    rowRho M Lb R s norm = float64Zero := by
  have hEntry : ∀ a < R.nVals, rowRestEntry M R s a = float64Zero := by
    intro a ha
    unfold rowRestEntry
    rw [(hrest a ha).1, (hrest a ha).2]
    simpa [Float64Val.abs, float64Zero] using add_ru_zero_zero M
  have hPart : ∀ blk, rowPartial M R s blk = float64Zero := by
    intro blk
    unfold rowPartial
    apply warpSumRU_zero
    intro lane
    apply foldl_fma_ru_zero
    intro a ha
    rw [List.mem_filter] at ha
    exact hEntry a (of_decide_eq_true ha.2)
  have hS : (List.range (ceilDiv (padded128 R.inner) 512)).foldl
      (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero = float64Zero :=
    foldl_add_ru_zero M _ _ fun k _ => hPart k
  unfold rowRho
  dsimp only
  rw [hS]
  have hnot : ¬ fLt float64Zero float64Zero := by
    change ¬ ((0 : ℝ) < 0); norm_num
  by_cases hn : fLt float64Zero norm
  · rw [if_pos (Or.inr hn), if_neg hnot]
    have hsqrt0 : Lb.sqrt_ru float64Zero = float64Zero := by
      rw [hO.out1_card.1 float64Zero]
      simp only [float64Zero, le_refl, ↓reduceIte, Real.sqrt_zero]
      exact roundRUVal_zero M
    rw [hsqrt0, add_ru_zero_zero]
  · rw [if_neg (by rintro (h | h); exact hnot h; exact hn h)]

private lemma sum_add_sq_le_sq_add {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∑ i ∈ s, u i ^ 2 ≤ A ^ 2) (hv : ∑ i ∈ s, v i ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, (u i + v i) ^ 2 ≤ (A + B) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have huv_sq : (∑ i ∈ s, u i * v i) ^ 2 ≤ (A * B) ^ 2 := by
    have h1 : (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) ≤ A ^ 2 * B ^ 2 :=
      mul_le_mul hu hv (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg A)
    have : A ^ 2 * B ^ 2 = (A * B) ^ 2 := by ring
    linarith
  have huv : ∑ i ∈ s, u i * v i ≤ A * B := by
    have hle := abs_le_of_sq_le_sq' huv_sq (mul_nonneg hA hB)
    exact hle.2
  have hexp : ∑ i ∈ s, (u i + v i) ^ 2 =
      ∑ i ∈ s, u i ^ 2 + 2 * ∑ i ∈ s, u i * v i + ∑ i ∈ s, v i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  nlinarith

private lemma rn_add_mul_ge (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin)
    (ha_nn : 0 ≤ a.val) (hb_nn : 0 ≤ b.val)
    (ha_lo : (2 : ℝ) ^ (-537 : ℤ) ≤ a.val)
    (ha_hi : a.val < (2 : ℝ) ^ (350 : ℤ))
    (hb_hi : b.val < (2 : ℝ) ^ (605 : ℤ)) :
    let res := M.mul_rn (M.add_rn a b) float64OneAddPow2Neg50
    res.IsFin ∧ a.val + b.val ≤ res.val := by
  have hs_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val + b.val := by
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-537 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have hs_hi : a.val + b.val ≤ (2 : ℝ) ^ (606 : ℤ) := by
    have h1 : (2 : ℝ) ^ (350 : ℤ) ≤ (2 : ℝ) ^ (605 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (605 : ℤ) + (2 : ℝ) ^ (605 : ℤ) = (2 : ℝ) ^ (606 : ℤ) := by
      rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    calc a.val + b.val
        ≤ (2 : ℝ) ^ (605 : ℤ) + (2 : ℝ) ^ (605 : ℤ) := add_le_add (le_trans ha_hi.le h1) hb_hi.le
      _ = (2 : ℝ) ^ (606 : ℤ) := h2
  have hadd_f : (M.add_rn a b).IsFin := by
    cases ha_e : a with
    | posInf => exact absurd (ha_e ▸ ha) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (ha_e ▸ ha) (by simp [Float64Val.IsFin])
    | nan => exact absurd (ha_e ▸ ha) (by simp [Float64Val.IsFin])
    | finite av hav =>
    cases hb_e : b with
    | posInf => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
    | nan => exact absurd (hb_e ▸ hb) (by simp [Float64Val.IsFin])
    | finite bv hbv =>
      rw [ha_e] at hs_hi ha_nn
      rw [hb_e] at hs_hi hb_nn
      dsimp only [Float64Val.val] at hs_hi ha_nn hb_nn
      rw [M.add_rn_eq]; simp only [ieeeAdd]
      have h606 : IsFloat64 ((2 : ℝ) ^ (606 : ℤ)) :=
        RoundingBallsAux.isFloat64_zpow 606 (by norm_num) (by norm_num)
      have hrn606 := (rnd_01 M).1.2.2.1 _ h606.1
      have hrn0 := (rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1
      have hle_rn : M.rn (av + bv) ≤ (2 : ℝ) ^ (606 : ℤ) := by
        linarith [rn_mono M hs_hi]
      have hge_rn : 0 ≤ M.rn (av + bv) := by
        linarith [rn_mono M (add_nonneg ha_nn hb_nn)]
      have hbd : |M.rn (av + bv)| ≤ omegaMax := by
        rw [abs_of_nonneg hge_rn]
        exact le_trans hle_rn (zpow_le_omegaMax (by norm_num))
      unfold roundRNVal; rw [dif_pos hbd]; trivial
  have hadd_err : |(M.add_rn a b).val - (a.val + b.val)| ≤ u * (a.val + b.val) := by
    cases a with
    | posInf => exact absurd ha (by simp [Float64Val.IsFin])
    | negInf => exact absurd ha (by simp [Float64Val.IsFin])
    | nan => exact absurd ha (by simp [Float64Val.IsFin])
    | finite av hav =>
    cases b with
    | posInf => exact absurd hb (by simp [Float64Val.IsFin])
    | negInf => exact absurd hb (by simp [Float64Val.IsFin])
    | nan => exact absurd hb (by simp [Float64Val.IsFin])
    | finite bv hbv =>
      dsimp only [Float64Val.val] at hs_lo ha_nn hb_nn ⊢
      rw [M.add_rn_eq] at hadd_f ⊢; simp only [ieeeAdd] at hadd_f ⊢
      cases hr : roundRNVal M.rn M.rn_mem (av + bv) with
      | posInf => exact absurd (hr ▸ hadd_f) (by simp [Float64Val.IsFin])
      | negInf => exact absurd (hr ▸ hadd_f) (by simp [Float64Val.IsFin])
      | nan => exact absurd (hr ▸ hadd_f) (by simp [Float64Val.IsFin])
      | finite rv hrv =>
        have hrv_eq : rv = M.rn (av + bv) := by
          unfold roundRNVal at hr; split_ifs at hr; cases hr; rfl
        change |rv - (av + bv)| ≤ u * (av + bv)
        rw [hrv_eq]
        have := Rnd205Main.rn_rel_err_of_ge M (by rw [abs_of_nonneg (add_nonneg ha_nn hb_nn)]; exact hs_lo)
        rwa [abs_of_nonneg (add_nonneg ha_nn hb_nn)] at this
  have hadd_lo : (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
    linarith [(abs_le.mp hadd_err).1]
  have hadd_hi : (M.add_rn a b).val ≤ (1 + u) * (a.val + b.val) := by
    linarith [(abs_le.mp hadd_err).2]
  have hadd_val_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn a b).val := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-538 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (-538 : ℤ) = (1 / 2) * (2 : ℝ) ^ (-537 : ℤ) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    nlinarith [u_le_e15, pow2_pos (-537)]
  have hadd_val_nn : 0 ≤ (M.add_rn a b).val := by linarith [pow2_pos (-1022)]
  have h8u : float64OneAddPow2Neg50.val = 1 + 8 * u := by
    change 1 + (2 : ℝ) ^ (-50 : ℤ) = 1 + 8 * (2 : ℝ) ^ (-53 : ℤ)
    norm_num
  have hp_hi : (M.add_rn a b).val * float64OneAddPow2Neg50.val ≤ (2 : ℝ) ^ (608 : ℤ) := by
    have h4 : (2 : ℝ) ^ (606 : ℤ) * 4 = (2 : ℝ) ^ (608 : ℤ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [h8u]
    calc (M.add_rn a b).val * (1 + 8 * u)
        ≤ (1 + u) * (a.val + b.val) * (1 + 8 * u) :=
          mul_le_mul_of_nonneg_right hadd_hi (by positivity [u_pos])
      _ ≤ (1 + u) * (2 : ℝ) ^ (606 : ℤ) * (1 + 8 * u) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_hi (by linarith [u_pos]))
            (by linarith [u_pos])
      _ = (1 + u) * (1 + 8 * u) * (2 : ℝ) ^ (606 : ℤ) := by ring
      _ ≤ 4 * (2 : ℝ) ^ (606 : ℤ) := by
          have : (1 + u) * (1 + 8 * u) ≤ 4 := by nlinarith [u_pos, u_le_e15]
          exact mul_le_mul_of_nonneg_right this (pow2_pos 606).le
      _ = (2 : ℝ) ^ (608 : ℤ) := by rw [mul_comm, h4]
  have hp_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn a b).val * float64OneAddPow2Neg50.val := by
    rw [h8u]; nlinarith [u_pos]
  have hmul_f : (M.mul_rn (M.add_rn a b) float64OneAddPow2Neg50).IsFin := by
    cases hs_e : M.add_rn a b with
    | posInf => exact absurd (hs_e ▸ hadd_f) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (hs_e ▸ hadd_f) (by simp [Float64Val.IsFin])
    | nan => exact absurd (hs_e ▸ hadd_f) (by simp [Float64Val.IsFin])
    | finite sv hsv =>
      rw [hs_e] at hp_hi hadd_val_nn
      dsimp only [Float64Val.val] at hp_hi hadd_val_nn
      rw [M.mul_rn_eq]; dsimp only [ieeeMul, float64OneAddPow2Neg50]
      have h608 : IsFloat64 ((2 : ℝ) ^ (608 : ℤ)) :=
        RoundingBallsAux.isFloat64_zpow 608 (by norm_num) (by norm_num)
      have hrn608 := (rnd_01 M).1.2.2.1 _ h608.1
      have hrn0 := (rnd_01 M).1.2.2.1 0 RoundingBallsAux.isFloat64_zero.1
      have hle_rn : M.rn (sv * (1 + (2 : ℝ) ^ (-50 : ℤ))) ≤ (2 : ℝ) ^ (608 : ℤ) := by
        have h := rn_mono M hp_hi
        rw [hrn608] at h
        exact h
      have hge_rn : 0 ≤ M.rn (sv * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
        have hfp : 0 ≤ 1 + (2 : ℝ) ^ (-50 : ℤ) := by positivity
        linarith [rn_mono M (mul_nonneg hadd_val_nn hfp)]
      have hbd : |M.rn (sv * (1 + (2 : ℝ) ^ (-50 : ℤ)))| ≤ omegaMax := by
        rw [abs_of_nonneg hge_rn]
        exact le_trans hle_rn (zpow_le_omegaMax (by norm_num))
      unfold roundRNVal; rw [dif_pos hbd]; trivial
  have hmul_err : |(M.mul_rn (M.add_rn a b) float64OneAddPow2Neg50).val -
      (M.add_rn a b).val * float64OneAddPow2Neg50.val| ≤
      u * ((M.add_rn a b).val * float64OneAddPow2Neg50.val) := by
    cases hs_e : M.add_rn a b with
    | posInf => exact absurd (hs_e ▸ hadd_f) (by simp [Float64Val.IsFin])
    | negInf => exact absurd (hs_e ▸ hadd_f) (by simp [Float64Val.IsFin])
    | nan => exact absurd (hs_e ▸ hadd_f) (by simp [Float64Val.IsFin])
    | finite sv hsv =>
      dsimp only [Float64Val.val] at hp_lo ⊢
      rw [M.mul_rn_eq] at hmul_f ⊢; dsimp only [ieeeMul] at hmul_f ⊢
      have hrv_eq : ∀ (rv : ℝ) (hrv : IsFloat64 rv),
          roundRNVal M.rn M.rn_mem (sv * (1 + (2 : ℝ) ^ (-50 : ℤ))) = .finite rv hrv →
          rv = M.rn (sv * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
        intro rv hrv hr; unfold roundRNVal at hr; split_ifs at hr; cases hr; rfl
      cases hr : roundRNVal M.rn M.rn_mem (sv * (1 + (2 : ℝ) ^ (-50 : ℤ))) with
      | posInf =>
        rw [hs_e] at hmul_f; dsimp only [float64OneAddPow2Neg50] at hmul_f
        rw [hr] at hmul_f; exact absurd hmul_f (by simp [Float64Val.IsFin])
      | negInf =>
        rw [hs_e] at hmul_f; dsimp only [float64OneAddPow2Neg50] at hmul_f
        rw [hr] at hmul_f; exact absurd hmul_f (by simp [Float64Val.IsFin])
      | nan =>
        rw [hs_e] at hmul_f; dsimp only [float64OneAddPow2Neg50] at hmul_f
        rw [hr] at hmul_f; exact absurd hmul_f (by simp [Float64Val.IsFin])
      | finite rv hrv =>
        have hrveq := hrv_eq rv hrv hr
        have hp_lo' : (2 : ℝ) ^ (-1022 : ℤ) ≤ sv * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
          rw [hs_e] at hp_lo; exact hp_lo
        have hnn : 0 ≤ sv * (1 + (2 : ℝ) ^ (-50 : ℤ)) :=
          le_trans (pow2_pos (-1022)).le hp_lo'
        dsimp only [float64OneAddPow2Neg50]
        rw [hr]
        change |rv - sv * (1 + (2 : ℝ) ^ (-50 : ℤ))| ≤
          u * (sv * (1 + (2 : ℝ) ^ (-50 : ℤ)))
        rw [hrveq]
        have := Rnd205Main.rn_rel_err_of_ge M (by rw [abs_of_nonneg hnn]; exact hp_lo')
        rwa [abs_of_nonneg hnn] at this
  refine ⟨hmul_f, ?_⟩
  have hmul_lo : (1 - u) * ((M.add_rn a b).val * float64OneAddPow2Neg50.val) ≤
      (M.mul_rn (M.add_rn a b) float64OneAddPow2Neg50).val := by
    linarith [(abs_le.mp hmul_err).1]
  have hcoeff : 1 ≤ (1 - u) * (1 - u) * (1 + 8 * u) := by
    have : (1 - u) * (1 - u) * (1 + 8 * u) = 1 + 6 * u - 15 * u ^ 2 + 8 * u ^ 3 := by ring
    rw [this]
    nlinarith [u_pos, u_le_e15, sq_nonneg u]
  rw [h8u] at hmul_lo
  nlinarith [u_pos, u_lt_one]

private lemma rowNorm_pos_ge (M : ArithModel) (Lb : ArithLibsV5) (R : Row)
    (hO : OutsideFactsV5 M Lb) (hpos : 0 < (rowNorm M Lb R).val) :
    (2 : ℝ) ^ (-537 : ℤ) ≤ (rowNorm M Lb R).val := by
  have hcase : ∃ sq : Float64Val, rowNorm M Lb R = Lb.sqrt_ru sq := by
    unfold rowNorm
    split_ifs <;> exact ⟨_, rfl⟩
  rcases hcase with ⟨sq, hsq_eq⟩
  rw [hsq_eq] at hpos ⊢
  rw [hO.out1_card.1 sq] at hpos ⊢
  cases hsq : sq with
  | finite v hv =>
    dsimp only at hpos ⊢
    by_cases hv0 : v ≤ 0
    · by_cases hvz : v = 0
      · subst hvz
        rw [hsq] at hpos
        simp only [le_refl, ↓reduceIte, Real.sqrt_zero] at hpos
        rw [roundRUVal_zero M] at hpos
        norm_num [Float64Val.val, float64Zero] at hpos
      · have hlt : ¬ (0 ≤ v) := by
          have : v < 0 := lt_of_le_of_ne hv0 hvz
          linarith
        rw [hsq] at hpos
        simp only [hlt, ↓reduceIte] at hpos
        norm_num [Float64Val.val] at hpos
    · push Not at hv0
      simp only [hv0.le, ↓reduceIte] at hpos ⊢
      have hv_ge : (2 : ℝ) ^ (-1074 : ℤ) ≤ v := min_pos_float64 hv.1 hv0
      have hsq_ge : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt v := by
        have hsq_eq' : ((2 : ℝ) ^ (-537 : ℤ)) ^ 2 = (2 : ℝ) ^ (-1074 : ℤ) := by
          rw [← zpow_natCast, ← zpow_mul]; norm_num
        rw [← Real.sqrt_sq (pow2_pos (-537)).le, hsq_eq']
        exact Real.sqrt_le_sqrt hv_ge
      have hru_ge := M.ru_ge (Real.sqrt v)
      have hnn_ru : 0 ≤ M.ru (Real.sqrt v) := le_trans (Real.sqrt_nonneg v) hru_ge
      have hpos' : 0 < (roundRUVal M.ru M.ru_mem (Real.sqrt v)).val := by
        simpa [hsq, hv0.le] using hpos
      unfold roundRUVal at hpos' ⊢
      by_cases hbd : |M.ru (Real.sqrt v)| ≤ omegaMax
      · rw [dif_pos hbd]
        change (2 : ℝ) ^ (-537 : ℤ) ≤ M.ru (Real.sqrt v)
        linarith
      · rw [dif_neg hbd] at hpos'
        have hgt_om : omegaMax < Real.sqrt v := by
          by_contra hle'
          push Not at hle'
          have hru_om := ru_exact M RoundingBallsAux.isFloat64_omegaMax.1
          have hmono := ru_mono M hle'
          exact hbd (by rw [abs_of_nonneg hnn_ru]; linarith)
        rw [if_pos hgt_om] at hpos'
        norm_num [Float64Val.val] at hpos'
  | posInf =>
    rw [hsq] at hpos; dsimp only at hpos
    norm_num [Float64Val.val] at hpos
  | negInf =>
    rw [hsq] at hpos; dsimp only at hpos
    norm_num [Float64Val.val] at hpos
  | nan =>
    rw [hsq] at hpos; dsimp only at hpos
    norm_num [Float64Val.val] at hpos

end NSOrbit.Rnd103Main

namespace NSOrbit

open NSOrbit.Rnd103Main

theorem rnd_103 : RND_103 := by
  intro M Lb R bits given conj hO hsign hno
  rcases hno with ⟨hbits_lo, hbits_hi, h500, hmod, hs_hi, hs_lo, hint_le⟩
  have h1022 : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022 := by
    intro p hp k hk
    rw [hp] at h500
    have := h500 k hk
    omega
  set norm := rowNorm M Lb R
  set s := rowExpOf M bits norm given
  set rho := rowRho M Lb R s norm
  set A := toIntegers M Lb R bits given true conj
  set R' : Row := { R with hi := A.outHi, lo := match R.lo with | none => none | some _ => some A.outLo }
  set A' := toIntegers M Lb R' bits (some A.rowExp) false conj
  obtain ⟨hnorm_f, hnorm_nn, hwords_f, hnorm_sum⟩ := rnd_101 M Lb R hO hsign h1022 hmod
  obtain ⟨hrho_f, hrho_nn, hrb_f, hrb_nn, _, _, _, hres_sum, hrho_rb, _, _, _, _, _, _⟩ :=
    rnd_102 M Lb R bits given true conj hO hsign ⟨hbits_lo, hbits_hi, h500, hmod, hs_hi, hs_lo, hint_le⟩
  obtain ⟨hns_le, hrho_le⟩ := norm_mul_pow2_le M hnorm_f hnorm_nn hrho_f hrho_nn hs_lo hs_hi hbits_hi hint_le
  have hnorm_lt : norm.val < (2 : ℝ) ^ (350 : ℤ) := norm_val_lt_10_105 M hnorm_f hmod
  have hword_le_norm : ∀ a < R.nVals,
      |(R.hi a).val| * (2 : ℝ) ^ (R.shift a) ≤ norm.val ∧
      (∀ l, R.lo = some l → |(l a).val| * (2 : ℝ) ^ (R.shift a) ≤ norm.val) := by
    intro a ha
    have hterm_le : (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
        (4 : ℝ) ^ (R.shift a) ≤ norm.val ^ 2 := by
      refine le_trans ?_ hnorm_sum
      exact Finset.single_le_sum
        (f := fun i => (|(R.hi i).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l i).val|)) ^ 2 *
          (4 : ℝ) ^ (R.shift i))
        (fun i _ => mul_nonneg (sq_nonneg _) (by positivity))
        (Finset.mem_range.mpr ha)
    have h4 : (4 : ℝ) ^ (R.shift a) = ((2 : ℝ) ^ (R.shift a)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
      congr 1; ring
    rw [h4, ← mul_pow] at hterm_le
    have hnn : 0 ≤ (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) *
        (2 : ℝ) ^ (R.shift a) :=
      mul_nonneg (add_nonneg (abs_nonneg _) (by cases R.lo <;> simp [abs_nonneg])) (pow2_pos _).le
    have hle : (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) *
        (2 : ℝ) ^ (R.shift a) ≤ norm.val :=
      le_of_sq_le_sq hterm_le hnorm_nn
    constructor
    · have h0 : 0 ≤ match R.lo with | none => (0 : ℝ) | some l => |(l a).val| := by
        cases R.lo <;> simp [abs_nonneg]
      nlinarith [pow2_pos (R.shift a)]
    · intro l hl
      rw [hl] at hle
      nlinarith [abs_nonneg (R.hi a).val, pow2_pos (R.shift a)]
  have hsingle_ok : ∀ (a : ℕ) (ha : a < R.nVals) (x : Float64Val),
      x.IsFin → |x.val| * (2 : ℝ) ^ (R.shift a) ≤ norm.val →
      let t := R.ex s a
      let out := nearestInt128 M x (pow2i t)
      let x' := M.mul_rn out.y (pow2i (-t))
      x'.IsFin ∧ x'.val = (out.n : ℝ) * (2 : ℝ) ^ (-t) ∧
      (nearestInt128 M x' (pow2i t)).n = out.n ∧
      (nearestInt128 M x' (pow2i t)).rest = float64Zero := by
    intro a ha x hx_f hx_le
    set t := R.ex s a
    have hsh := shift_abs_le R hsign h500 ha
    have ht_abs : |t| ≤ 980 := by
      have h1 := abs_le.mp hsh
      rw [abs_le]
      dsimp only [t, Row.ex]
      omega
    have ht_lo : -980 ≤ t := (abs_le.mp ht_abs).1
    have ht_hi : t ≤ 980 := (abs_le.mp ht_abs).2
    have hxt_le : |x.val * (2 : ℝ) ^ t| ≤ (2 : ℝ) ^ (124 : ℤ) := by
      rw [abs_mul, abs_of_pos (pow2_pos t)]
      dsimp only [t, Row.ex]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm ((2 : ℝ) ^ s), ← mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_right hx_le (pow2_pos s).le) hns_le
    have h100 := rnd_100 M x t hx_f (by omega) (by omega) hxt_le
    obtain ⟨hy_f, hy_val, _, _, hdiff_le, hrest_le, _⟩ := h100
    set out := nearestInt128 M x (pow2i t)
    have hy_ge : out.y.val = 0 ∨ 1 ≤ |out.y.val| := by
      rw [hy_val]
      by_cases hn0 : out.n = 0
      · left; simp [hn0]
      · right; exact_mod_cast Int.one_le_abs hn0
    have hhi : |out.y.val * (2 : ℝ) ^ (-t)| ≤ omegaMax := by
      rw [hy_val]
      by_cases hn0 : out.n = 0
      · simp [hn0]; exact omegaMax_pos.le
      · have h1 : (1 : ℝ) ≤ |(out.n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have htri : |(out.n : ℝ)| - |x.val * (2 : ℝ) ^ t| ≤ |x.val * (2 : ℝ) ^ t - (out.n : ℝ)| := by
          have := abs_sub_abs_le_abs_sub (out.n : ℝ) (x.val * (2 : ℝ) ^ t)
          rwa [abs_sub_comm] at this
        have hn_le : |(out.n : ℝ)| ≤ 2 * |x.val * (2 : ℝ) ^ t| := by linarith
        have hmul_le : |(out.n : ℝ) * (2 : ℝ) ^ (-t)| ≤ 2 * |x.val| := by
          rw [abs_mul, abs_of_pos (pow2_pos (-t))]
          rw [abs_mul, abs_of_pos (pow2_pos t)] at hn_le
          have hcanc : (2 : ℝ) ^ t * (2 : ℝ) ^ (-t) = 1 := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          calc |(out.n : ℝ)| * (2 : ℝ) ^ (-t)
              ≤ 2 * (|x.val| * (2 : ℝ) ^ t) * (2 : ℝ) ^ (-t) :=
                mul_le_mul_of_nonneg_right hn_le (pow2_pos (-t)).le
            _ = 2 * |x.val| * ((2 : ℝ) ^ t * (2 : ℝ) ^ (-t)) := by ring
            _ = 2 * |x.val| := by rw [hcanc, mul_one]
        have hx_abs_le : |x.val| ≤ norm.val * (2 : ℝ) ^ (500 : ℤ) := by
          have hsh_lo : (-500 : ℤ) ≤ R.shift a := (abs_le.mp hsh).1
          have : (2 : ℝ) ^ (-500 : ℤ) ≤ (2 : ℝ) ^ (R.shift a) :=
            zpow_le_zpow_right₀ (by norm_num) hsh_lo
          have h1' : |x.val| * (2 : ℝ) ^ (-500 : ℤ) ≤ norm.val :=
            le_trans (mul_le_mul_of_nonneg_left this (abs_nonneg _)) hx_le
          have hcanc : (2 : ℝ) ^ (-500 : ℤ) * (2 : ℝ) ^ (500 : ℤ) = 1 := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
          calc |x.val|
              = |x.val| * ((2 : ℝ) ^ (-500 : ℤ) * (2 : ℝ) ^ (500 : ℤ)) := by rw [hcanc, mul_one]
            _ = (|x.val| * (2 : ℝ) ^ (-500 : ℤ)) * (2 : ℝ) ^ (500 : ℤ) := by ring
            _ ≤ norm.val * (2 : ℝ) ^ (500 : ℤ) :=
                mul_le_mul_of_nonneg_right h1' (pow2_pos 500).le
        have hom : 2 * ((2 : ℝ) ^ (350 : ℤ) * (2 : ℝ) ^ (500 : ℤ)) ≤ omegaMax := by
          have : 2 * ((2 : ℝ) ^ (350 : ℤ) * (2 : ℝ) ^ (500 : ℤ)) = (2 : ℝ) ^ (851 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
          rw [this]; exact zpow_le_omegaMax (by norm_num)
        calc |(out.n : ℝ) * (2 : ℝ) ^ (-t)|
            ≤ 2 * |x.val| := hmul_le
          _ ≤ 2 * (norm.val * (2 : ℝ) ^ (500 : ℤ)) := by linarith
          _ ≤ 2 * ((2 : ℝ) ^ (350 : ℤ) * (2 : ℝ) ^ (500 : ℤ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hnorm_lt.le (pow2_pos 500).le) (by norm_num)
          _ ≤ omegaMax := hom
    obtain ⟨hx'_f, hx'_val⟩ := mul_rn_pow2_exact M hy_f ht_lo ht_hi hy_ge hhi
    have hy_is : IsFloat64 (out.n : ℝ) := by
      cases hy_e : out.y with
      | finite yv hyv =>
        rw [hy_e] at hy_val
        exact hy_val ▸ hyv
      | posInf => exact absurd (hy_e ▸ hy_f) (by simp [Float64Val.IsFin])
      | negInf => exact absurd (hy_e ▸ hy_f) (by simp [Float64Val.IsFin])
      | nan => exact absurd (hy_e ▸ hy_f) (by simp [Float64Val.IsFin])
    have hreread_eq : (M.mul_rn out.y (pow2i (-t))).val * (2 : ℝ) ^ t = (out.n : ℝ) := by
      rw [hx'_val, hy_val, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    obtain ⟨hn_eq, hrest_eq⟩ := nearestInt128_reread M hx'_f (by omega) (by omega) hreread_eq hy_is
    refine ⟨hx'_f, ?_, hn_eq, hrest_eq⟩
    rw [hx'_val, hy_val]
  have hpart1 : ∀ a < R.nVals,
      (A.outHi a).IsFin ∧ (R.lo.isSome → (A.outLo a).IsFin) ∧
        (A.outHi a).val + (A.outLo a).val = (A.n a : ℝ) * (2 : ℝ) ^ (-(R.ex A.rowExp a)) := by
    intro a ha
    have hhi_ok := hsingle_ok a ha (R.hi a) (hwords_f a ha).1 (hword_le_norm a ha).1
    refine ⟨hhi_ok.1, ?_, ?_⟩
    · intro hsome
      cases hlo : R.lo with
      | none => rw [hlo] at hsome; simp at hsome
      | some l =>
        have hlo_ok := hsingle_ok a ha (l a) ((hwords_f a ha).2 l hlo) ((hword_le_norm a ha).2 l hlo)
        simpa [A, toIntegers, rowNearLo, hlo] using hlo_ok.1
    · cases hlo : R.lo with
      | none =>
        have heq : (A.outHi a).val = ((rowNearHi M R s a).n : ℝ) * (2 : ℝ) ^ (-(R.ex s a)) := hhi_ok.2.1
        simpa [A, toIntegers, rowNearLo, hlo, nearestNone, float64Zero, Float64Val.val, s] using heq
      | some l =>
        have hlo_ok := hsingle_ok a ha (l a) ((hwords_f a ha).2 l hlo) ((hword_le_norm a ha).2 l hlo)
        have h1 : (A.outHi a).val = ((rowNearHi M R s a).n : ℝ) * (2 : ℝ) ^ (-(R.ex s a)) := hhi_ok.2.1
        have h2 : (A.outLo a).val = ((rowNearLo M R s a).n : ℝ) * (2 : ℝ) ^ (-(R.ex s a)) := by
          simpa [A, toIntegers, rowNearLo, hlo] using hlo_ok.2.1
        rw [h1, h2, ← add_mul]
        simp [A, toIntegers, s, norm]
  have hrest_zero : ∀ a < R'.nVals,
      (rowNearHi M R' s a).rest = float64Zero ∧ (rowNearLo M R' s a).rest = float64Zero := by
    intro a ha
    have ha' : a < R.nVals := ha
    have hhi_ok := hsingle_ok a ha' (R.hi a) (hwords_f a ha').1 (hword_le_norm a ha').1
    constructor
    · simpa [R', rowNearHi, A, toIntegers, Row.ex, Row.shift, s] using hhi_ok.2.2.2
    · cases hlo : R.lo with
      | none => simp [R', rowNearLo, hlo, nearestNone]
      | some l =>
        have hlo_ok := hsingle_ok a ha' (l a) ((hwords_f a ha').2 l hlo) ((hword_le_norm a ha').2 l hlo)
        simpa [R', rowNearLo, hlo, A, toIntegers, Row.ex, Row.shift, s] using hlo_ok.2.2.2
  have hpart2 : ∀ a < R.nVals, A'.n a = A.n a := by
    intro a ha
    have hhi_ok := hsingle_ok a ha (R.hi a) (hwords_f a ha).1 (hword_le_norm a ha).1
    cases hlo : R.lo with
    | none =>
      have h1 : (rowNearHi M R' s a).n = (rowNearHi M R s a).n := by
        simpa [R', rowNearHi, A, toIntegers, Row.ex, Row.shift, s] using hhi_ok.2.2.1
      change (rowNearHi M R' s a).n + (rowNearLo M R' s a).n =
        (rowNearHi M R s a).n + (rowNearLo M R s a).n
      rw [h1]
      simp [rowNearLo, R', hlo, nearestNone]
    | some l =>
      have hlo_ok := hsingle_ok a ha (l a) ((hwords_f a ha).2 l hlo) ((hword_le_norm a ha).2 l hlo)
      have h1 : (rowNearHi M R' s a).n = (rowNearHi M R s a).n := by
        simpa [R', rowNearHi, A, toIntegers, Row.ex, Row.shift, s] using hhi_ok.2.2.1
      have h2 : (rowNearLo M R' s a).n = (rowNearLo M R s a).n := by
        simpa [R', rowNearLo, hlo, A, toIntegers, Row.ex, Row.shift, s] using hlo_ok.2.2.1
      change (rowNearHi M R' s a).n + (rowNearLo M R' s a).n =
        (rowNearHi M R s a).n + (rowNearLo M R s a).n
      rw [h1, h2]
  have hpart3 : A'.rest = float64Zero := by
    have hrho0 := rowRho_zero_of_rests_zero M Lb R' s (rowNorm M Lb R') hO hrest_zero
    change M.mul_ru (rowRho M Lb R' s (rowNorm M Lb R')) (pow2i (-s)) = float64Zero
    rw [hrho0]
    have hp := pow2i_eq (-s) (by omega) (by omega)
    exact mul_ru_zero_left M (by rw [hp]; trivial)

  have hsum_out : ∑ a ∈ Finset.range R.nVals,
      ((A.outHi a).val + (A.outLo a).val) ^ 2 * (4 : ℝ) ^ (R.shift a) ≤
      (norm.val + A.restBefore.val) ^ 2 := by
    have heq_sum : ∑ a ∈ Finset.range R.nVals,
        ((A.outHi a).val + (A.outLo a).val) ^ 2 * (4 : ℝ) ^ (R.shift a) =
        (∑ a ∈ Finset.range R.nVals, ((A.n a : ℝ)) ^ 2) * (2 : ℝ) ^ (-2 * s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 := (hpart1 a (Finset.mem_range.mp ha)).2.2
      rw [h1, mul_pow, mul_assoc]
      congr 1
      dsimp only [A, toIntegers, rowExpOf, Row.ex, s, norm]
      have h4 : (4 : ℝ) ^ (R.shift a) = (2 : ℝ) ^ (2 * R.shift a) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
      rw [h4, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    have hexact_sum : ∑ a ∈ Finset.range R.nVals, (R.exact a * (2 : ℝ) ^ (R.ex s a)) ^ 2 ≤
        (norm.val * (2 : ℝ) ^ s) ^ 2 := by
      have hfactor : ∑ a ∈ Finset.range R.nVals, (R.exact a * (2 : ℝ) ^ (R.ex s a)) ^ 2 =
          (∑ a ∈ Finset.range R.nVals, (R.exact a) ^ 2 * (4 : ℝ) ^ (R.shift a)) *
          ((2 : ℝ) ^ s) ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [Row.ex]
        have h4 : ((2 : ℝ) ^ (R.shift a)) ^ 2 = (4 : ℝ) ^ (R.shift a) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
          congr 1; push_cast; ring
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, mul_pow, ← h4]
        ring
      rw [hfactor, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine le_trans ?_ hnorm_sum
      refine Finset.sum_le_sum fun a _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have habs : |R.exact a| ≤ |(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
        unfold Row.exact
        cases R.lo with
        | none => simp
        | some l => exact abs_add_le _ _
      exact sq_le_sq.mpr (le_trans habs (le_abs_self _))
    have hN_sum : ∑ a ∈ Finset.range R.nVals, ((A.n a : ℝ)) ^ 2 ≤
        (norm.val * (2 : ℝ) ^ s + rho.val) ^ 2 := by
      have hrewrite : ∀ a, (A.n a : ℝ) =
          R.exact a * (2 : ℝ) ^ (R.ex s a) + ((A.n a : ℝ) - R.exact a * (2 : ℝ) ^ (R.ex s a)) := by
        intro a; ring
      have hsub_sum : ∑ a ∈ Finset.range R.nVals,
          ((A.n a : ℝ) - R.exact a * (2 : ℝ) ^ (R.ex s a)) ^ 2 ≤ rho.val ^ 2 := by
        refine le_trans (Finset.sum_le_sum fun a _ =>
          le_of_eq (by dsimp only [A, toIntegers, s, norm]; ring)) hres_sum
      have hsum_eq : ∑ a ∈ Finset.range R.nVals, ((A.n a : ℝ)) ^ 2 =
          ∑ a ∈ Finset.range R.nVals,
            (R.exact a * (2 : ℝ) ^ (R.ex s a) +
              ((A.n a : ℝ) - R.exact a * (2 : ℝ) ^ (R.ex s a))) ^ 2 :=
        Finset.sum_congr rfl fun a _ => by rw [← hrewrite a]
      rw [hsum_eq]
      exact sum_add_sq_le_sq_add _ _ _ (mul_nonneg hnorm_nn (pow2_pos s).le) hrho_nn hexact_sum hsub_sum
    rw [heq_sum]
    calc (∑ a ∈ Finset.range R.nVals, ((A.n a : ℝ)) ^ 2) * (2 : ℝ) ^ (-2 * s)
        ≤ (norm.val * (2 : ℝ) ^ s + rho.val) ^ 2 * (2 : ℝ) ^ (-2 * s) :=
          mul_le_mul_of_nonneg_right hN_sum (pow2_pos _).le
      _ = (norm.val + rho.val * (2 : ℝ) ^ (-s)) ^ 2 := by
          have h2 : (2 : ℝ) ^ (-2 * s) = ((2 : ℝ) ^ (-s)) ^ 2 := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
          rw [h2, ← mul_pow, add_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          simp
      _ ≤ (norm.val + A.restBefore.val) ^ 2 := by
          have h1 : 0 ≤ norm.val + rho.val * (2 : ℝ) ^ (-s) :=
            add_nonneg hnorm_nn (mul_nonneg hrho_nn (pow2_pos _).le)
          exact pow_le_pow_left₀ h1 (by linarith) 2
  have hpart4 : A.norm.IsFin ∧ 0 ≤ A.norm.val ∧
      (∑ a ∈ Finset.range R.nVals, ((A.outHi a).val + (A.outLo a).val) ^ 2 * (4 : ℝ) ^ (R.shift a)) ≤
      A.norm.val ^ 2 := by
    by_cases hnz : norm.val = 0
    · have hzeros : ∀ a < R.nVals, (R.hi a).val = 0 ∧ (∀ l, R.lo = some l → (l a).val = 0) := by
        intro a ha
        have h := hword_le_norm a ha
        rw [hnz] at h
        constructor
        · have : |(R.hi a).val| ≤ 0 := by nlinarith [pow2_pos (R.shift a)]
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        · intro l hl
          have : |(l a).val| ≤ 0 := by nlinarith [h.2 l hl, pow2_pos (R.shift a)]
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      have hrest0 : ∀ a < R.nVals,
          (rowNearHi M R s a).rest = float64Zero ∧ (rowNearLo M R s a).rest = float64Zero := by
        intro a ha
        have hz := hzeros a ha
        constructor
        · have hsh := abs_le.mp (shift_abs_le R hsign h500 ha)
          have h := nearestInt128_reread M (hwords_f a ha).1
            (by change -1022 ≤ s + R.shift a; omega) (by change s + R.shift a ≤ 1023; omega)
            (n := 0) (by rw [hz.1]; simp) (by simpa using RoundingBallsAux.isFloat64_zero)
          exact h.2
        · cases hlo : R.lo with
          | none => simp [rowNearLo, hlo, nearestNone]
          | some l =>
            have hsh := abs_le.mp (shift_abs_le R hsign h500 ha)
            have h := nearestInt128_reread M ((hwords_f a ha).2 l hlo)
              (by change -1022 ≤ s + R.shift a; omega) (by change s + R.shift a ≤ 1023; omega)
              (n := 0) (by rw [hz.2 l hlo]; simp) (by simpa using RoundingBallsAux.isFloat64_zero)
            simpa [rowNearLo, hlo, Row.ex] using h.2
      have hrho0 : rho = float64Zero := rowRho_zero_of_rests_zero M Lb R s norm hO hrest0
      have hrb0 : A.restBefore = float64Zero := by
        change M.mul_ru rho (pow2i (-s)) = float64Zero
        rw [hrho0]
        have hp := pow2i_eq (-s) (by omega) (by omega)
        exact mul_ru_zero_left M (by rw [hp]; trivial)
      have hnorm0 : norm = float64Zero := by
        change norm.IsFin at hnorm_f
        cases hn_e : norm with
        | finite nv hnv =>
          rw [hn_e] at hnz; dsimp only [Float64Val.val] at hnz
          subst hnz; rfl
        | posInf => exact absurd (hn_e ▸ hnorm_f) (by simp [Float64Val.IsFin])
        | negInf => exact absurd (hn_e ▸ hnorm_f) (by simp [Float64Val.IsFin])
        | nan => exact absurd (hn_e ▸ hnorm_f) (by simp [Float64Val.IsFin])
      have hanorm0 : A.norm = float64Zero := by
        change M.mul_rn (M.add_rn norm A.restBefore) float64OneAddPow2Neg50 = float64Zero
        rw [hnorm0, hrb0, add_rn_zero_zero, mul_rn_zero_left M (by trivial)]
      rw [hanorm0]
      refine ⟨by trivial, by norm_num [float64Zero, Float64Val.val], ?_⟩
      rw [hrb0, hnz] at hsum_out
      simpa [float64Zero, Float64Val.val] using hsum_out
    · have hnorm_pos : 0 < norm.val := lt_of_le_of_ne hnorm_nn (Ne.symm hnz)
      have hnorm_lo : (2 : ℝ) ^ (-537 : ℤ) ≤ norm.val := rowNorm_pos_ge M Lb R hO hnorm_pos
      have hrb_lt : A.restBefore.val < (2 : ℝ) ^ (605 : ℤ) := by
        have hp := pow2i_eq (-s) (by omega) (by omega)
        change rho.IsFin at hrho_f
        change rho.val ≤ (2 : ℝ) ^ (124 : ℤ) at hrho_le
        change 0 ≤ rho.val at hrho_nn
        cases hr_e : rho with
        | posInf => exact absurd (hr_e ▸ hrho_f) (by simp [Float64Val.IsFin])
        | negInf => exact absurd (hr_e ▸ hrho_f) (by simp [Float64Val.IsFin])
        | nan => exact absurd (hr_e ▸ hrho_f) (by simp [Float64Val.IsFin])
        | finite rv hrv =>
          rw [hr_e] at hrho_le hrho_nn
          have hprod_le : rv * (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (604 : ℤ) := by
            have h2s : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (480 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            calc rv * (2 : ℝ) ^ (-s)
                ≤ (2 : ℝ) ^ (124 : ℤ) * (2 : ℝ) ^ (480 : ℤ) :=
                  mul_le_mul hrho_le h2s (pow2_pos (-s)).le (by positivity)
              _ = (2 : ℝ) ^ (604 : ℤ) := by
                  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          have h604 : IsFloat64 ((2 : ℝ) ^ (604 : ℤ)) :=
            RoundingBallsAux.isFloat64_zpow 604 (by norm_num) (by norm_num)
          have hru604 := ru_exact M h604.1
          have hmono := ru_mono M hprod_le
          have heq_rb : A.restBefore = roundRUVal M.ru M.ru_mem (rv * (2 : ℝ) ^ (-s)) := by
            change M.mul_ru rho (pow2i (-s)) = _
            rw [hr_e, hp, M.mul_ru_eq]; rfl
          have hge0 : 0 ≤ M.ru (rv * (2 : ℝ) ^ (-s)) :=
            le_trans (mul_nonneg hrho_nn (pow2_pos (-s)).le) (M.ru_ge _)
          have hbd : |M.ru (rv * (2 : ℝ) ^ (-s))| ≤ omegaMax := by
            rw [abs_of_nonneg hge0]
            have hle604 : M.ru (rv * (2 : ℝ) ^ (-s)) ≤ (2 : ℝ) ^ (604 : ℤ) := by linarith
            exact le_trans hle604 (zpow_le_omegaMax (by norm_num))
          rw [heq_rb]; unfold roundRUVal; rw [dif_pos hbd]
          change M.ru (rv * (2 : ℝ) ^ (-s)) < (2 : ℝ) ^ (605 : ℤ)
          exact lt_of_le_of_lt (hru604 ▸ hmono)
            (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (604 : ℤ) < 605))
      have hres := rn_add_mul_ge M hnorm_f hrb_f hnorm_nn hrb_nn hnorm_lo hnorm_lt hrb_lt
      refine ⟨hres.1, le_trans (add_nonneg hnorm_nn hrb_nn) hres.2, ?_⟩
      exact le_trans hsum_out (pow_le_pow_left₀ (add_nonneg hnorm_nn hrb_nn) hres.2 2)
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end NSOrbit
