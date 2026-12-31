import Mathlib
import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit.Rnd120Main

private lemma omegaMax_pos : 0 < omegaMax := by
  unfold omegaMax
  exact sub_pos.mpr (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num : (971 : ℤ) < 1024))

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
    exact add_le_add le_rfl hle
  exact h1.trans h2

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma isFloat64_zero : IsFloat64 0 :=
  ⟨isFloat64Unbounded_zero, by simpa using omegaMax_pos.le⟩

private lemma isFloat64Unbounded_zpow {e : ℤ} (he : -1074 ≤ e) :
    IsFloat64Unbounded ((2 : ℝ) ^ e) :=
  ⟨1, e, by norm_num, he, by simp⟩

private lemma isFloat64_zpow {e : ℤ} (he1 : -1074 ≤ e) (he2 : e ≤ 1023) :
    IsFloat64 ((2 : ℝ) ^ e) :=
  ⟨isFloat64Unbounded_zpow he1, by rw [abs_of_pos (zpow_pos (by norm_num) e)]; exact pow_le_omegaMax he2⟩

private lemma isFloat64Unbounded_int {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) :
    IsFloat64Unbounded (n : ℝ) :=
  ⟨n, 0, hn, by norm_num, by simp⟩

private lemma isFloat64_int {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) :
    IsFloat64 (n : ℝ) := by
  refine ⟨isFloat64Unbounded_int hn, ?_⟩
  have h1 : |(n : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
    have : (|n| : ℝ) ≤ ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (by omega : |n| ≤ (2 : ℤ) ^ 53)
    simpa [Int.cast_abs] using this
  exact h1.trans (pow_le_omegaMax (by norm_num))

private lemma rn_exact_oo (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x :=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_self, abs_zero] using M.rn_nearest x x hx))

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x :=
  rn_exact_oo M hx.1

private lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx.1 le_rfl) (M.ru_ge x)

private lemma add_rn_sub_abs_le (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  have h := (rnd_01 M).2.2.2.2 a b ha hb
  rw [abs_sub_comm]
  exact h.2.2.1

private lemma abs_rn_add_le (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b)| ≤ (1 + u) * |a + b| := by
  have h := add_rn_sub_abs_le M ha hb
  calc |M.rn (a + b)| = |(M.rn (a + b) - (a + b)) + (a + b)| := by ring_nf
    _ ≤ |M.rn (a + b) - (a + b)| + |a + b| := abs_add_le _ _
    _ ≤ u * |a + b| + |a + b| := by linarith
    _ = (1 + u) * |a + b| := by ring

private lemma sub_rn_sub_abs_le (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a - b) - (a - b)| ≤ u * |a - b| := by
  have hnb : IsFloat64Unbounded (-b) := by
    rcases hb with ⟨m, e, hm, he, rfl⟩
    exact ⟨-m, e, by simpa using hm, he, by push_cast; ring⟩
  simpa [sub_eq_add_neg] using add_rn_sub_abs_le M ha hnb

private lemma abs_rn_sub_le (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a - b)| ≤ (1 + u) * |a - b| := by
  have h := sub_rn_sub_abs_le M ha hb
  calc |M.rn (a - b)| = |(M.rn (a - b) - (a - b)) + (a - b)| := by ring_nf
    _ ≤ |M.rn (a - b) - (a - b)| + |a - b| := abs_add_le _ _
    _ ≤ u * |a - b| + |a - b| := by linarith
    _ = (1 + u) * |a - b| := by ring

private lemma add_rn_isFin_inputs (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [M.add_rn_eq] at h ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      simp only [ieeeAdd] at h ⊢
      unfold roundRNVal at h ⊢
      by_cases hfin : |M.rn (av + bv)| ≤ omegaMax
      · simp [dif_pos hfin, Float64Val.val, Float64Val.IsFin]
      · simp only [dif_neg hfin] at h
        split_ifs at h <;> simp [Float64Val.IsFin] at h
    | posInf | negInf | nan => simp [ieeeAdd, Float64Val.IsFin] at h
  | posInf | negInf | nan => cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h

private lemma roundRN_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx; unfold roundRNVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1

private lemma roundRU_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRUVal M.ru M.ru_mem x = .finite x hx := by
  have h := ru_exact M hx; unfold roundRUVal; rw [dif_pos (h.symm ▸ hx.2)]; congr 1

private lemma roundRN_fin_of_abs_le (M : ArithModel) {x : ℝ} (hfin : |M.rn x| ≤ omegaMax) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  unfold roundRNVal; rw [dif_pos hfin]; exact ⟨trivial, rfl⟩

private lemma add_rn_of_isFin (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hfin : |M.rn (a.val + b.val)| ≤ omegaMax) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.add_rn_eq]; simp only [ieeeAdd]
      exact roundRN_fin_of_abs_le M hfin
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma sub_rn_of_isFin (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hfin : |M.rn (a.val - b.val)| ≤ omegaMax) :
    (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.sub_rn_eq]; simp only [Float64Val.neg, ieeeAdd, ← sub_eq_add_neg]
      exact roundRN_fin_of_abs_le M hfin
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma add_ru_ge (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hout : (M.add_ru a b).IsFin) :
    a.val + b.val ≤ (M.add_ru a b).val := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      rw [M.add_ru_eq] at hout ⊢
      simp only [ieeeAdd, Float64Val.val] at hout ⊢
      unfold roundRUVal at hout ⊢
      by_cases hfin : |M.ru (av + bv)| ≤ omegaMax
      · rw [dif_pos hfin]; exact M.ru_ge _
      · rw [dif_neg hfin] at hout ⊢
        by_cases hgt : omegaMax < av + bv
        · rw [if_pos hgt] at hout; simp [Float64Val.IsFin] at hout
        · rw [if_neg hgt]; push Not at hgt
          have hru_le : M.ru (av + bv) ≤ omegaMax :=
            M.ru_least (av + bv) omegaMax ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, by
              unfold omegaMax
              rw [show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              push_cast; ring⟩ hgt
          rcases lt_or_ge (M.ru (av + bv)) (-omegaMax) with hlt | hge
          · linarith [M.ru_ge (av + bv)]
          · exact absurd (abs_le.mpr ⟨hge, hru_le⟩) hfin
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

private lemma add_ru_isFin_inputs (M : ArithModel) {a b : Float64Val}
    (hout : (M.add_ru a b).IsFin) : a.IsFin ∧ b.IsFin := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv => exact ⟨trivial, trivial⟩
    | posInf | negInf | nan => rw [M.add_ru_eq] at hout; simp [ieeeAdd, Float64Val.IsFin] at hout
  | posInf | negInf | nan =>
    rw [M.add_ru_eq] at hout; cases b <;> simp [ieeeAdd, Float64Val.IsFin] at hout

private lemma isFloat64Val_unbounded {a : Float64Val} (ha : a.IsFin) : IsFloat64Unbounded a.val := by
  cases a with
  | finite v hv => exact hv.1
  | _ => simp [Float64Val.IsFin] at ha

private lemma abs_val_of_isFin {a : Float64Val} (ha : a.IsFin) :
    a.abs.IsFin ∧ a.abs.val = |a.val| := by
  cases a with
  | finite v hv =>
    refine ⟨?_, ?_⟩
    · simp [Float64Val.abs, Float64Val.IsFin]
    · simp [Float64Val.abs, Float64Val.val]
  | _ => simp [Float64Val.IsFin] at ha

private lemma isFloat64_mul_zpow_normal {x : ℝ} {E : ℤ}
    (hx : IsFloat64Unbounded x) (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x * (2 : ℝ) ^ E|)
    (hhi : |x * (2 : ℝ) ^ E| ≤ omegaMax) :
    IsFloat64 (x * (2 : ℝ) ^ E) := by
  refine ⟨?_, hhi⟩
  rcases hx with ⟨m, e, hm, _, rfl⟩
  have hepos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ E := zpow_pos (by norm_num) E
  by_cases hsum : -1074 ≤ e + E
  · exact ⟨m, e + E, hm, hsum, by rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  · exfalso
    have hm_lt : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
      have : (|m| : ℝ) < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (by omega : |m| < (2 : ℤ) ^ 53)
      simpa [Int.cast_abs] using this
    have hpow : (2 : ℝ) ^ e * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hprod : |(m : ℝ) * (2 : ℝ) ^ e * (2 : ℝ) ^ E| < (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [abs_mul, abs_mul, abs_of_pos hepos, abs_of_pos hEpos, mul_assoc]
      calc |(m : ℝ)| * ((2 : ℝ) ^ e * (2 : ℝ) ^ E)
          ≤ |(m : ℝ)| * (2 : ℝ) ^ (-1075 : ℤ) := by gcongr
        _ < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) := by gcongr
        _ = (2 : ℝ) ^ (-1022 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    linarith

private lemma isFloat64_mul_zpow_of_ge {x : ℝ} {E : ℤ}
    (hx : IsFloat64Unbounded x) (hE : 0 ≤ E) (hhi : |x * (2 : ℝ) ^ E| ≤ omegaMax) :
    IsFloat64 (x * (2 : ℝ) ^ E) := by
  refine ⟨?_, hhi⟩
  rcases hx with ⟨m, e, hm, he, rfl⟩
  exact ⟨m, e + E, hm, by omega, by rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩

private lemma mul_rn_finite_exact (M : ArithModel) {a : Float64Val} {E : ℤ}
    (ha : a.IsFin) (hE1 : -1022 ≤ E) (hE2 : E ≤ 1023)
    (hres : IsFloat64 (a.val * (2 : ℝ) ^ E)) :
    (M.mul_rn a (pow2i E)).IsFin ∧ (M.mul_rn a (pow2i E)).val = a.val * (2 : ℝ) ^ E := by
  cases a with
  | finite av hav =>
    change IsFloat64 (av * (2 : ℝ) ^ E) at hres
    rw [pow2i_eq E hE1 hE2, M.mul_rn_eq]; simp only [ieeeMul]
    rw [roundRN_exact M hres]; exact ⟨trivial, rfl⟩
  | _ => simp [Float64Val.IsFin] at ha

private lemma mul_rn_neg_finite_exact (M : ArithModel) {a : Float64Val} {E : ℤ}
    (ha : a.IsFin) (hE1 : -1022 ≤ E) (hE2 : E ≤ 1023)
    (hres : IsFloat64 (a.val * (2 : ℝ) ^ E)) :
    (M.mul_rn a (pow2i E).neg).IsFin ∧ (M.mul_rn a (pow2i E).neg).val = -(a.val * (2 : ℝ) ^ E) := by
  cases a with
  | finite av hav =>
    change IsFloat64 (av * (2 : ℝ) ^ E) at hres
    rw [pow2i_eq E hE1 hE2, M.mul_rn_eq]
    have hneg : IsFloat64 (-(av * (2 : ℝ) ^ E)) := by
      refine ⟨?_, by simpa using hres.2⟩
      rcases hres.1 with ⟨m, e, hm, he, heq⟩
      exact ⟨-m, e, by simpa using hm, he, by rw [heq]; push_cast; ring⟩
    simp only [Float64Val.neg, ieeeMul]
    rw [show av * -(2 : ℝ) ^ E = -(av * (2 : ℝ) ^ E) by ring, roundRN_exact M hneg]
    exact ⟨trivial, rfl⟩
  | _ => simp [Float64Val.IsFin] at ha

private def OnGrid (g : ℤ) (v : ℝ) : Prop :=
  ∃ m : ℤ, v = (m : ℝ) * (2 : ℝ) ^ g

private lemma isFloat64Unbounded_of_onGrid {g : ℤ} {v : ℝ}
    (hg : -1074 ≤ g) (hgrid : OnGrid g v) (hbd : |v| ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ g) :
    IsFloat64Unbounded v := by
  rcases hgrid with ⟨m, rfl⟩
  have hgpos : (0 : ℝ) < (2 : ℝ) ^ g := zpow_pos (by norm_num) g
  have hm_real : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
    rw [abs_mul, abs_of_pos hgpos] at hbd
    exact le_of_mul_le_mul_right hbd hgpos
  have hm_int : |m| ≤ (2 : ℤ) ^ 53 := by
    exact_mod_cast (by simpa [Int.cast_abs] using hm_real : (|m| : ℝ) ≤ ((2 : ℤ) ^ 53 : ℝ))
  by_cases hlt : |m| ≤ (2 : ℤ) ^ 53 - 1
  · exact ⟨m, g, hlt, hg, rfl⟩
  · have habs : |m| = (2 : ℤ) ^ 53 := by omega
    rcases abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ 53) |>.mp habs with rfl | rfl
    · refine ⟨(2 : ℤ) ^ 52, g + 1, by norm_num, by omega, ?_⟩
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; push_cast; ring
    · refine ⟨-((2 : ℤ) ^ 52), g + 1, by norm_num, by omega, ?_⟩
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; push_cast; ring

private lemma onGrid_of_isFloat64_neg1074 {x : ℝ} (hx : IsFloat64Unbounded x) :
    OnGrid (-1074) x := by
  rcases hx with ⟨m, e, _, he, rfl⟩
  refine ⟨m * (2 : ℤ) ^ (e + 1074).toNat, ?_⟩
  have heq : (2 : ℝ) ^ e = (2 : ℝ) ^ (e + 1074).toNat * (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [heq]; push_cast; ring

private lemma onGrid_mono {g₁ g₂ : ℤ} {v : ℝ} (hle : g₁ ≤ g₂) (h : OnGrid g₂ v) :
    OnGrid g₁ v := by
  rcases h with ⟨m, rfl⟩
  refine ⟨m * (2 : ℤ) ^ (g₂ - g₁).toNat, ?_⟩
  have heq : (2 : ℝ) ^ g₂ = (2 : ℝ) ^ (g₂ - g₁).toNat * (2 : ℝ) ^ g₁ := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [heq]; push_cast; ring

private lemma onGrid_add {g : ℤ} {a b : ℝ} (ha : OnGrid g a) (hb : OnGrid g b) :
    OnGrid g (a + b) := by
  rcases ha with ⟨ma, rfl⟩; rcases hb with ⟨mb, rfl⟩
  exact ⟨ma + mb, by push_cast; ring⟩

private lemma onGrid_sub {g : ℤ} {a b : ℝ} (ha : OnGrid g a) (hb : OnGrid g b) :
    OnGrid g (a - b) := by
  rcases ha with ⟨ma, rfl⟩; rcases hb with ⟨mb, rfl⟩
  exact ⟨ma - mb, by push_cast; ring⟩

private lemma rn_onGrid_step1 (M : ArithModel) {g : ℤ} {v : ℝ}
    (hg : -1074 ≤ g) (hv : OnGrid g v) :
    OnGrid g (M.rn v) ∧ (M.rn v ≠ v → (2 : ℝ) ^ g < u * |v|) := by
  have hgpos : (0 : ℝ) < (2 : ℝ) ^ g := zpow_pos (by norm_num) g
  have hne : M.rn v ≠ v → (2 : ℝ) ^ g < u * |v| := by
    intro hdiff
    by_contra hle; push Not at hle
    have hbd : |v| ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ g := by
      have hu : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
      rw [hu] at hle
      have := mul_le_mul_of_nonneg_left hle (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 53)
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at this
      simpa using this
    exact hdiff (rn_exact_oo M (isFloat64Unbounded_of_onGrid hg hv hbd))
  refine ⟨?_, hne⟩
  by_cases hbd : |v| ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ g
  · rw [rn_exact_oo M (isFloat64Unbounded_of_onGrid hg hv hbd)]
    exact hv
  · push Not at hbd
    have hge52 : (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g ≤ |M.rn v| := by
      by_contra hlt; push Not at hlt
      let c : ℝ := if 0 ≤ v then (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g else -((2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g)
      have hc_mem : IsFloat64Unbounded c := by
        refine ⟨if 0 ≤ v then (2 : ℤ) ^ 52 else -((2 : ℤ) ^ 52), g, ?_, hg, ?_⟩
        · split_ifs <;> norm_num
        · dsimp only [c]; split_ifs <;> push_cast <;> ring
      have hnear := M.rn_nearest v c hc_mem
      have hdist_c : |v - c| < |v - M.rn v| := by
        have hp52 : (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ g :=
          mul_lt_mul_of_pos_right (by norm_num : (2 : ℝ) ^ (52 : ℤ) < (2 : ℝ) ^ (53 : ℤ)) hgpos
        by_cases hv0 : 0 ≤ v
        · simp only [c, if_pos hv0]
          rw [abs_of_nonneg hv0] at hbd
          have h1 : M.rn v < (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g := (abs_lt.mp hlt).2
          rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        · push Not at hv0
          simp only [c, if_neg (not_le.mpr hv0)]
          rw [abs_of_neg hv0] at hbd
          have h1 : -((2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g) < M.rn v := (abs_lt.mp hlt).1
          rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      rw [abs_sub_comm v c, abs_sub_comm v (M.rn v)] at hdist_c
      linarith
    rcases M.rn_mem v with ⟨m, e, hm, _, hm_eq⟩
    by_cases heg : g ≤ e
    · refine ⟨m * (2 : ℤ) ^ (e - g).toNat, ?_⟩
      have heq : (2 : ℝ) ^ e = (2 : ℝ) ^ (e - g).toNat * (2 : ℝ) ^ g := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      rw [hm_eq, heq]; push_cast; ring
    · exfalso
      have hepos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
      have hm_lt : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
        have : (|m| : ℝ) < ((2 : ℤ) ^ 53 : ℝ) := by exact_mod_cast (by omega : |m| < (2 : ℤ) ^ 53)
        simpa [Int.cast_abs] using this
      have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (g - 1) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hlt_abs : |M.rn v| < (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g := by
        rw [hm_eq, abs_mul, abs_of_pos hepos]
        calc |(m : ℝ)| * (2 : ℝ) ^ e
            ≤ |(m : ℝ)| * (2 : ℝ) ^ (g - 1) := by gcongr
          _ < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (g - 1) := by gcongr
          _ = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ g := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
              congr 1; omega
      linarith

private lemma sumExact_unpack (M : ArithModel) {a b : Float64Val}
    (h1 : (sumExact M a b).1.IsFin) (h2 : (sumExact M a b).2.IsFin) :
    ∃ (av : ℝ) (ha : IsFloat64 av) (bv : ℝ) (hb : IsFloat64 bv),
      a = .finite av ha ∧ b = .finite bv hb ∧
      (sumExact M a b).1.val = M.rn (av + bv) ∧
      (sumExact M a b).1.val + (sumExact M a b).2.val = av + bv ∧
      |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| ∧
      |(sumExact M a b).2.val| ≤ u * |av + bv| ∧
      |(sumExact M a b).1.val| ≤ (1 + u) * |av + bv| := by
  cases hs : (sumExact M a b).1 with
  | finite sv hsv =>
    cases he : (sumExact M a b).2 with
    | finite ev hev =>
      have hp : sumExact M a b = (.finite sv hsv, .finite ev hev) := Prod.ext hs he
      rcases (rnd_04 M a b).1.2.1 sv hsv ev hev hp with
        ⟨av, ha, bv, hb, ha_eq, hb_eq, hs_eq, hsum, hle_s⟩
      have he_eq : ev = -(M.rn (av + bv) - (av + bv)) := by linarith
      have hle_ab : |ev| ≤ u * |av + bv| := by
        rw [he_eq, abs_neg]; exact add_rn_sub_abs_le M ha.1 hb.1
      have hs_le : |sv| ≤ (1 + u) * |av + bv| := by
        rw [hs_eq]; exact abs_rn_add_le M ha.1 hb.1
      exact ⟨av, ha, bv, hb, ha_eq, hb_eq, hs_eq, hsum, hle_s, hle_ab, hs_le⟩
    | posInf | negInf | nan => simp [he, Float64Val.IsFin] at h2
  | posInf | negInf | nan => simp [hs, Float64Val.IsFin] at h1

private lemma sumExact_isFin_of_abs_le (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hbd : |a.val| + |b.val| ≤ 3 / 4 * omegaMax) :
    (sumExact M a b).1.IsFin ∧ (sumExact M a b).2.IsFin := by
  have hu_pos : 0 < u := by norm_num [u]
  have hΩ : 0 < omegaMax := omegaMax_pos
  set T := |a.val| + |b.val|
  have hT_nn : 0 ≤ T := by positivity
  have hau : IsFloat64Unbounded a.val := isFloat64Val_unbounded ha
  have hbu : IsFloat64Unbounded b.val := isFloat64Val_unbounded hb
  have hmul_le_Ω : ∀ c : ℝ, c * (3 / 4 : ℝ) ≤ 1 → 0 ≤ c → c * T ≤ omegaMax := fun c hc hc0 =>
    calc c * T ≤ c * (3 / 4 * omegaMax) := mul_le_mul_of_nonneg_left hbd hc0
      _ = (c * (3 / 4)) * omegaMax := by ring
      _ ≤ 1 * omegaMax := mul_le_mul_of_nonneg_right hc hΩ.le
      _ = omegaMax := one_mul _
  have hab : |a.val + b.val| ≤ T := abs_add_le _ _
  have hs_abs : |M.rn (a.val + b.val)| ≤ (1 + u) * T :=
    (abs_rn_add_le M hau hbu).trans (mul_le_mul_of_nonneg_left hab (by linarith))
  have hs_fin := add_rn_of_isFin M ha hb (hs_abs.trans (hmul_le_Ω (1 + u) (by norm_num [u]) (by linarith)))
  set s := M.add_rn a b
  have hs_err : |s.val - (a.val + b.val)| ≤ u * T := by
    rw [hs_fin.2]; exact (add_rn_sub_abs_le M hau hbu).trans (mul_le_mul_of_nonneg_left hab hu_pos.le)
  have hsu : IsFloat64Unbounded s.val := isFloat64Val_unbounded hs_fin.1
  have hsa : |s.val - a.val| ≤ (1 + u) * T := by
    have : s.val - a.val = b.val + (s.val - (a.val + b.val)) := by ring
    rw [this]; calc |b.val + (s.val - (a.val + b.val))|
        ≤ |b.val| + |s.val - (a.val + b.val)| := abs_add_le _ _
      _ ≤ T + u * T := add_le_add (by linarith [abs_nonneg a.val]) hs_err
      _ = (1 + u) * T := by ring
  have hbv_abs : |M.rn (s.val - a.val)| ≤ (1 + u) ^ 2 * T :=
    (abs_rn_sub_le M hsu hau).trans (by
      calc (1 + u) * |s.val - a.val| ≤ (1 + u) * ((1 + u) * T) :=
            mul_le_mul_of_nonneg_left hsa (by linarith)
        _ = (1 + u) ^ 2 * T := by ring)
  have hbv_fin := sub_rn_of_isFin M hs_fin.1 ha
    (hbv_abs.trans (hmul_le_Ω ((1 + u) ^ 2) (by norm_num [u]) (by positivity)))
  set bv := M.sub_rn s a
  have hbv_err : |bv.val - (s.val - a.val)| ≤ u * (1 + u) * T := by
    rw [hbv_fin.2]
    calc |M.rn (s.val - a.val) - (s.val - a.val)|
        ≤ u * |s.val - a.val| := sub_rn_sub_abs_le M hsu hau
      _ ≤ u * ((1 + u) * T) := mul_le_mul_of_nonneg_left hsa hu_pos.le
      _ = u * (1 + u) * T := by ring
  have hbvu : IsFloat64Unbounded bv.val := isFloat64Val_unbounded hbv_fin.1
  have hsbv : |s.val - bv.val| ≤ (1 + u + u ^ 2) * T := by
    have : s.val - bv.val = a.val - (bv.val - (s.val - a.val)) := by ring
    rw [this]; calc |a.val - (bv.val - (s.val - a.val))|
        ≤ |a.val| + |bv.val - (s.val - a.val)| := abs_sub _ _
      _ ≤ T + u * (1 + u) * T := add_le_add (by linarith [abs_nonneg b.val]) hbv_err
      _ = (1 + u + u ^ 2) * T := by ring
  have hav_abs : |M.rn (s.val - bv.val)| ≤ (1 + u) * (1 + u + u ^ 2) * T :=
    (abs_rn_sub_le M hsu hbvu).trans (by
      calc (1 + u) * |s.val - bv.val| ≤ (1 + u) * ((1 + u + u ^ 2) * T) :=
            mul_le_mul_of_nonneg_left hsbv (by linarith)
        _ = (1 + u) * (1 + u + u ^ 2) * T := by ring)
  have hav_fin := sub_rn_of_isFin M hs_fin.1 hbv_fin.1
    (hav_abs.trans (hmul_le_Ω ((1 + u) * (1 + u + u ^ 2)) (by norm_num [u]) (by positivity)))
  set av := M.sub_rn s bv
  have hav_err : |av.val - (s.val - bv.val)| ≤ u * (1 + u + u ^ 2) * T := by
    rw [hav_fin.2]
    calc |M.rn (s.val - bv.val) - (s.val - bv.val)|
        ≤ u * |s.val - bv.val| := sub_rn_sub_abs_le M hsu hbvu
      _ ≤ u * ((1 + u + u ^ 2) * T) := mul_le_mul_of_nonneg_left hsbv hu_pos.le
      _ = u * (1 + u + u ^ 2) * T := by ring
  have hda : |a.val - av.val| ≤ 5 * u * T := by
    have hc : u * (1 + u) + u * (1 + u + u ^ 2) ≤ 5 * u := by norm_num [u]
    have : a.val - av.val = (bv.val - (s.val - a.val)) - (av.val - (s.val - bv.val)) := by ring
    rw [this]; calc |(bv.val - (s.val - a.val)) - (av.val - (s.val - bv.val))|
        ≤ |bv.val - (s.val - a.val)| + |av.val - (s.val - bv.val)| := abs_sub _ _
      _ ≤ u * (1 + u) * T + u * (1 + u + u ^ 2) * T := add_le_add hbv_err hav_err
      _ = (u * (1 + u) + u * (1 + u + u ^ 2)) * T := by ring
      _ ≤ 5 * u * T := mul_le_mul_of_nonneg_right hc hT_nn
  have hdb : |b.val - bv.val| ≤ 5 * u * T := by
    have hc : u + u * (1 + u) ≤ 5 * u := by norm_num [u]
    have : b.val - bv.val = -(s.val - (a.val + b.val)) - (bv.val - (s.val - a.val)) := by ring
    rw [this]; calc |-(s.val - (a.val + b.val)) - (bv.val - (s.val - a.val))|
        ≤ |-(s.val - (a.val + b.val))| + |bv.val - (s.val - a.val)| := abs_sub _ _
      _ = |s.val - (a.val + b.val)| + |bv.val - (s.val - a.val)| := by rw [abs_neg]
      _ ≤ u * T + u * (1 + u) * T := add_le_add hs_err hbv_err
      _ = (u + u * (1 + u)) * T := by ring
      _ ≤ 5 * u * T := mul_le_mul_of_nonneg_right hc hT_nn
  have hdaf_rn : |M.rn (a.val - av.val)| ≤ ((1 + u) * (5 * u)) * T :=
    (abs_rn_sub_le M hau (isFloat64Val_unbounded hav_fin.1)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hda (by linarith))
  have hdbf_rn : |M.rn (b.val - bv.val)| ≤ ((1 + u) * (5 * u)) * T :=
    (abs_rn_sub_le M hbu hbvu).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdb (by linarith))
  have hdaf : (M.sub_rn a av).IsFin ∧ (M.sub_rn a av).val = M.rn (a.val - av.val) :=
    sub_rn_of_isFin M ha hav_fin.1
      (hdaf_rn.trans (hmul_le_Ω ((1 + u) * (5 * u)) (by norm_num [u]) (by positivity)))
  have hdbf : (M.sub_rn b bv).IsFin ∧ (M.sub_rn b bv).val = M.rn (b.val - bv.val) :=
    sub_rn_of_isFin M hb hbv_fin.1
      (hdbf_rn.trans (hmul_le_Ω ((1 + u) * (5 * u)) (by norm_num [u]) (by positivity)))
  have he_fin := add_rn_of_isFin M hdaf.1 hdbf.1 (by
    have h1 := abs_rn_add_le M (isFloat64Val_unbounded hdaf.1) (isFloat64Val_unbounded hdbf.1)
    have h2 := abs_add_le (M.sub_rn a av).val (M.sub_rn b bv).val
    rw [hdaf.2, hdbf.2]
    rw [hdaf.2, hdbf.2] at h1 h2
    calc |M.rn (M.rn (a.val - av.val) + M.rn (b.val - bv.val))|
        ≤ (1 + u) * |M.rn (a.val - av.val) + M.rn (b.val - bv.val)| := h1
      _ ≤ (1 + u) * (|M.rn (a.val - av.val)| + |M.rn (b.val - bv.val)|) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ (1 + u) * (((1 + u) * (5 * u)) * T + ((1 + u) * (5 * u)) * T) :=
          mul_le_mul_of_nonneg_left (add_le_add hdaf_rn hdbf_rn) (by linarith)
      _ = ((1 + u) * (2 * ((1 + u) * (5 * u)))) * T := by ring
      _ ≤ omegaMax := hmul_le_Ω _ (by norm_num [u]) (by positivity))
  exact ⟨hs_fin.1, he_fin.1⟩

private lemma rnd_170_and_grid (M : ArithModel) {g : ℤ} {h l x y : Float64Val}
    (hg : -1074 ≤ g) (hg_hi : g ≤ -700)
    (hh : h.IsFin) (hl : l.IsFin) (hx : x.IsFin) (hy : y.IsFin)
    (hgh : OnGrid g h.val) (hgl : OnGrid g l.val) (hgx : OnGrid g x.val) (hgy : OnGrid g y.val)
    (hhl : |l.val| ≤ u * |h.val|) (hxy : |y.val| ≤ u * |x.val| + (2 : ℝ) ^ g)
    (hT_bd : |h.val| + |x.val| ≤ omegaMax / 2) :
    let out := extendAdd M h l x y
    out.1.IsFin ∧ out.2.IsFin ∧ OnGrid g out.1.val ∧ OnGrid g out.2.val ∧
    |out.1.val + out.2.val - (h.val + l.val + x.val + y.val)| ≤
      3 * u ^ 2 * (1 + 4 * u) * (|h.val| + |x.val|) ∧
    |out.2.val| ≤ u * |out.1.val| := by
  set eta : ℝ := (2 : ℝ) ^ g
  set T : ℝ := |h.val| + |x.val|
  have heta_pos : 0 < eta := zpow_pos (by norm_num) g
  have heta_le1 : eta ≤ 1 := by
    calc (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := by norm_num
  have hΩ_ge : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := by
    have := pow_le_omegaMax (k := 1023) le_rfl; exact this
  have heta_tiny : eta ≤ omegaMax / 1000 := by
    have h1000 : (1000 : ℝ) ≤ omegaMax := by
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
            have : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) := by norm_num
            exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        _ ≤ omegaMax := hΩ_ge
    exact heta_le1.trans ((one_le_div (by norm_num : (0 : ℝ) < 1000)).mpr h1000)
  have hT_nn : 0 ≤ T := by positivity
  have hu_pos : 0 < u := by norm_num [u]
  have hΩ_pos : 0 < omegaMax := omegaMax_pos
  have hT_le_34 : T ≤ 3 / 4 * omegaMax :=
    calc T ≤ omegaMax / 2 := hT_bd
      _ = (1 / 2 : ℝ) * omegaMax := by ring
      _ ≤ (3 / 4 : ℝ) * omegaMax := mul_le_mul_of_nonneg_right (by norm_num) hΩ_pos.le
  have hcombo : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c / 2 + d / 1000 ≤ 1 → c * T + d * eta ≤ omegaMax := by
    intro c d hc hd hcd
    calc c * T + d * eta ≤ c * (omegaMax / 2) + d * (omegaMax / 1000) :=
          add_le_add (mul_le_mul_of_nonneg_left hT_bd hc) (mul_le_mul_of_nonneg_left heta_tiny hd)
      _ = (c / 2 + d / 1000) * omegaMax := by ring
      _ ≤ 1 * omegaMax := mul_le_mul_of_nonneg_right hcd hΩ_pos.le
      _ = omegaMax := one_mul _

  set se := sumExact M h x
  have hse_fin := sumExact_isFin_of_abs_le M hh hx hT_le_34
  rcases sumExact_unpack M hse_fin.1 hse_fin.2 with
    ⟨hv, hhv, xv, hxv, hh_eq, hx_eq, hs_eq, hse_sum, _, he_le, hs_le⟩
  have hhv_eq : h.val = hv := by rw [hh_eq]; rfl
  have hxv_eq : x.val = xv := by rw [hx_eq]; rfl
  have hT_eq : T = |hv| + |xv| := by dsimp only [T]; rw [hhv_eq, hxv_eq]
  rw [hhv_eq] at hhl; rw [hxv_eq] at hxy
  have hse_s_bd : |se.1.val| ≤ (1 + u) * T :=
    hs_le.trans (mul_le_mul_of_nonneg_left (by rw [hT_eq]; exact abs_add_le hv xv) (by linarith))
  have hse_e_bd : |se.2.val| ≤ u * T :=
    he_le.trans (mul_le_mul_of_nonneg_left (by rw [hT_eq]; exact abs_add_le hv xv) hu_pos.le)
  set tr := sumExact M l y
  have htr_fin := sumExact_isFin_of_abs_le M hl hy (by
    have hly : |l.val| + |y.val| ≤ u * T + eta := by
      rw [hT_eq]; linarith [hhl, hxy]
    calc |l.val| + |y.val| ≤ u * T + 1 * eta := by linarith
      _ ≤ (3 / 4) * omegaMax := by
        calc u * T + 1 * eta ≤ u * (omegaMax / 2) + 1 * (omegaMax / 1000) :=
              add_le_add (mul_le_mul_of_nonneg_left hT_bd hu_pos.le) (mul_le_mul_of_nonneg_left heta_tiny zero_le_one)
          _ = (u / 2 + 1 / 1000) * omegaMax := by ring
          _ ≤ (3 / 4) * omegaMax := mul_le_mul_of_nonneg_right (by norm_num [u]) hΩ_pos.le)
  rcases sumExact_unpack M htr_fin.1 htr_fin.2 with
    ⟨lv, hlv, yv, hyv, hl_eq, hy_eq, ht_eq, htr_sum, _, hr_le, ht_le⟩
  have hlv_eq : l.val = lv := by rw [hl_eq]; rfl
  have hyv_eq : y.val = yv := by rw [hy_eq]; rfl
  rw [hlv_eq] at hhl; rw [hyv_eq] at hxy
  have hly_le : |lv + yv| ≤ u * T + eta := by
    calc |lv + yv| ≤ |lv| + |yv| := abs_add_le _ _
      _ ≤ u * |hv| + (u * |xv| + eta) := by linarith
      _ = u * T + eta := by rw [hT_eq]; ring
  have htr_t_bd : |tr.1.val| ≤ (1 + u) * (u * T + eta) :=
    ht_le.trans (mul_le_mul_of_nonneg_left hly_le (by linarith))
  have htr_r_bd : |tr.2.val| ≤ u * (u * T + eta) :=
    hr_le.trans (mul_le_mul_of_nonneg_left hly_le hu_pos.le)
  set e1 := M.add_rn se.2 tr.1
  have het_bd : |se.2.val + tr.1.val| ≤ (2 * u + u ^ 2) * T + (1 + u) * eta := by
    calc |se.2.val + tr.1.val| ≤ |se.2.val| + |tr.1.val| := abs_add_le _ _
      _ ≤ u * T + (1 + u) * (u * T + eta) := by linarith
      _ = (2 * u + u ^ 2) * T + (1 + u) * eta := by ring
  have he1_bd : |M.rn (se.2.val + tr.1.val)| ≤ (1 + u) * ((2 * u + u ^ 2) * T + (1 + u) * eta) :=
    (abs_rn_add_le M (isFloat64Val_unbounded hse_fin.2) (isFloat64Val_unbounded htr_fin.1)).trans
      (mul_le_mul_of_nonneg_left het_bd (by linarith))
  have he1_fin := add_rn_of_isFin M hse_fin.2 htr_fin.1 (by
    calc |M.rn (se.2.val + tr.1.val)|
        ≤ ((1 + u) * (2 * u + u ^ 2)) * T + (1 + u) ^ 2 * eta := by linarith [he1_bd]
      _ ≤ omegaMax := hcombo _ _ (by positivity) (by positivity) (by norm_num [u]))
  have he1_abs : |e1.val| ≤ (1 + u) * ((2 * u + u ^ 2) * T + (1 + u) * eta) := by
    change |(M.add_rn se.2 tr.1).val| ≤ _
    rw [he1_fin.2]; exact he1_bd
  set se' := sumExact M se.1 e1
  have hse'_fin := sumExact_isFin_of_abs_le M hse_fin.1 he1_fin.1 (by
    have hsum : |se.1.val| + |e1.val| ≤ ((1 + u) + (1 + u) * (2 * u + u ^ 2)) * T + (1 + u) ^ 2 * eta := by
      linarith [hse_s_bd, he1_abs]
    calc |se.1.val| + |e1.val|
        ≤ ((1 + u) + (1 + u) * (2 * u + u ^ 2)) * (omegaMax / 2) + (1 + u) ^ 2 * (omegaMax / 1000) :=
          hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hT_bd (by positivity))
            (mul_le_mul_of_nonneg_left heta_tiny (by positivity)))
      _ = (((1 + u) + (1 + u) * (2 * u + u ^ 2)) / 2 + (1 + u) ^ 2 / 1000) * omegaMax := by ring
      _ ≤ (3 / 4) * omegaMax := mul_le_mul_of_nonneg_right (by norm_num [u]) hΩ_pos.le)
  rcases sumExact_unpack M hse'_fin.1 hse'_fin.2 with
    ⟨sv, hsv, e1v, he1v, hse1_eq, he1_eq, hs2_eq, hse'_sum, _, he2_le, _⟩
  have hsv_eq : se.1.val = sv := by change (sumExact M h x).1.val = sv; rw [hse1_eq]; rfl
  have he1v_eq : e1.val = e1v := by change (M.add_rn se.2 tr.1).val = e1v; rw [he1_eq]; rfl
  rw [← hsv_eq, ← he1v_eq] at hs2_eq hse'_sum he2_le
  have hse'_e2_bd : |se'.2.val| ≤ u * ((1 + u) * T + |e1.val|) :=
    he2_le.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hu_pos.le)
  set e3 := M.add_rn se'.2 tr.2
  have he2r_bd : |se'.2.val + tr.2.val| ≤ u * (1 + 5 * u) * T + 3 * u * eta := by
    have hcT : u * (1 + u) + u * (1 + u) * (2 * u + u ^ 2) + u ^ 2 ≤ u * (1 + 5 * u) := by
      norm_num [u]
    have hcE : u * (1 + u) ^ 2 + u ≤ 3 * u := by norm_num [u]
    calc |se'.2.val + tr.2.val| ≤ |se'.2.val| + |tr.2.val| := abs_add_le _ _
      _ ≤ u * ((1 + u) * T + |e1.val|) + u * (u * T + eta) := add_le_add hse'_e2_bd htr_r_bd
      _ ≤ u * ((1 + u) * T + (1 + u) * ((2 * u + u ^ 2) * T + (1 + u) * eta)) +
            u * (u * T + eta) := add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl he1_abs) hu_pos.le) le_rfl
      _ = (u * (1 + u) + u * (1 + u) * (2 * u + u ^ 2) + u ^ 2) * T +
            (u * (1 + u) ^ 2 + u) * eta := by ring
      _ ≤ u * (1 + 5 * u) * T + 3 * u * eta := add_le_add
            (mul_le_mul_of_nonneg_right hcT hT_nn) (mul_le_mul_of_nonneg_right hcE heta_pos.le)
  have he3_bd : |M.rn (se'.2.val + tr.2.val)| ≤ (1 + u) * (u * (1 + 5 * u) * T + 3 * u * eta) :=
    (abs_rn_add_le M (isFloat64Val_unbounded hse'_fin.2) (isFloat64Val_unbounded htr_fin.2)).trans
      (mul_le_mul_of_nonneg_left he2r_bd (by linarith))
  have he3_fin := add_rn_of_isFin M hse'_fin.2 htr_fin.2 (by
    calc |M.rn (se'.2.val + tr.2.val)|
        ≤ ((1 + u) * (u * (1 + 5 * u))) * T + ((1 + u) * (3 * u)) * eta := by linarith [he3_bd]
      _ ≤ omegaMax := hcombo _ _ (by positivity) (by positivity) (by norm_num [u]))
  have he3_abs : |e3.val| ≤ (1 + u) * (u * (1 + 5 * u) * T + 3 * u * eta) := by
    change |(M.add_rn se'.2 tr.2).val| ≤ _
    rw [he3_fin.2]; exact he3_bd
  set out := sumExact M se'.1 e3
  have hout_fin := sumExact_isFin_of_abs_le M hse'_fin.1 he3_fin.1 (by
    have hse'_s_bd : |se'.1.val| ≤ (1 + u) * ((1 + u) * T + |e1.val|) := by
      have h1 := abs_rn_add_le M (isFloat64Val_unbounded hse_fin.1) (isFloat64Val_unbounded he1_fin.1)
      rw [← hs2_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by linarith))
    have hsum : |se'.1.val| + |e3.val| ≤
        ((1 + u) * ((1 + u) + (1 + u) * (2 * u + u ^ 2)) + (1 + u) * (u * (1 + 5 * u))) * T +
        ((1 + u) * (1 + u) ^ 2 + (1 + u) * (3 * u)) * eta :=
      calc |se'.1.val| + |e3.val|
          ≤ (1 + u) * ((1 + u) * T + |e1.val|) + (1 + u) * (u * (1 + 5 * u) * T + 3 * u * eta) :=
            add_le_add hse'_s_bd he3_abs
        _ ≤ (1 + u) * ((1 + u) * T + (1 + u) * ((2 * u + u ^ 2) * T + (1 + u) * eta)) +
              (1 + u) * (u * (1 + 5 * u) * T + 3 * u * eta) :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl he1_abs) (by linarith)) le_rfl
        _ = ((1 + u) * ((1 + u) + (1 + u) * (2 * u + u ^ 2)) + (1 + u) * (u * (1 + 5 * u))) * T +
              ((1 + u) * (1 + u) ^ 2 + (1 + u) * (3 * u)) * eta := by ring
    calc |se'.1.val| + |e3.val|
        ≤ ((1 + u) * ((1 + u) + (1 + u) * (2 * u + u ^ 2)) + (1 + u) * (u * (1 + 5 * u))) * (omegaMax / 2) +
          ((1 + u) * (1 + u) ^ 2 + (1 + u) * (3 * u)) * (omegaMax / 1000) :=
          hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hT_bd (by positivity))
            (mul_le_mul_of_nonneg_left heta_tiny (by positivity)))
      _ = (((1 + u) * ((1 + u) + (1 + u) * (2 * u + u ^ 2)) + (1 + u) * (u * (1 + 5 * u))) / 2 +
          ((1 + u) * (1 + u) ^ 2 + (1 + u) * (3 * u)) / 1000) * omegaMax := by ring
      _ ≤ (3 / 4) * omegaMax := mul_le_mul_of_nonneg_right (by norm_num [u]) hΩ_pos.le)
  rcases sumExact_unpack M hout_fin.1 hout_fin.2 with
    ⟨s2v, hs2v, e3v, he3v, hs2_eq', he3_eq', hh'_eq, hout_sum, hout_bd, _, _⟩
  have hs2v_eq : se'.1.val = s2v := by change (sumExact M se.1 e1).1.val = s2v; rw [hs2_eq']; rfl
  have he3v_eq : e3.val = e3v := by change (M.add_rn se'.2 tr.2).val = e3v; rw [he3_eq']; rfl
  rw [← hs2v_eq, ← he3v_eq] at hh'_eq hout_sum

  have hg_s : OnGrid g se.1.val := by rw [hs_eq, ← hhv_eq, ← hxv_eq]; exact (rn_onGrid_step1 M hg (onGrid_add hgh hgx)).1
  have hg_e : OnGrid g se.2.val := by
    have : se.2.val = hv + xv - se.1.val := by linarith
    rw [this]; exact onGrid_sub (onGrid_add (hhv_eq ▸ hgh) (hxv_eq ▸ hgx)) hg_s
  have hg_t : OnGrid g tr.1.val := by rw [ht_eq, ← hlv_eq, ← hyv_eq]; exact (rn_onGrid_step1 M hg (onGrid_add hgl hgy)).1
  have hg_r : OnGrid g tr.2.val := by
    have : tr.2.val = lv + yv - tr.1.val := by linarith
    rw [this]; exact onGrid_sub (onGrid_add (hlv_eq ▸ hgl) (hyv_eq ▸ hgy)) hg_t
  have hg_e1 : OnGrid g e1.val := by
    change OnGrid g (M.add_rn se.2 tr.1).val
    rw [he1_fin.2]; exact (rn_onGrid_step1 M hg (onGrid_add hg_e hg_t)).1
  have hg_s2 : OnGrid g se'.1.val := by rw [hs2_eq]; exact (rn_onGrid_step1 M hg (onGrid_add hg_s hg_e1)).1
  have hg_e2 : OnGrid g se'.2.val := by
    have : se'.2.val = se.1.val + e1.val - se'.1.val := by linarith
    rw [this]; exact onGrid_sub (onGrid_add hg_s hg_e1) hg_s2
  have hg_e3 : OnGrid g e3.val := by
    change OnGrid g (M.add_rn se'.2 tr.2).val
    rw [he3_fin.2]; exact (rn_onGrid_step1 M hg (onGrid_add hg_e2 hg_r)).1
  have hg_h' : OnGrid g out.1.val := by rw [hh'_eq]; exact (rn_onGrid_step1 M hg (onGrid_add hg_s2 hg_e3)).1
  have hg_l' : OnGrid g out.2.val := by
    have : out.2.val = se'.1.val + e3.val - out.1.val := by linarith
    rw [this]; exact onGrid_sub (onGrid_add hg_s2 hg_e3) hg_h'

  set d1 : ℝ := e1.val - (se.2.val + tr.1.val)
  have hd1_bd : |d1| ≤ (2 * u ^ 2 + 6 * u ^ 3) * T := by
    by_cases h0 : d1 = 0
    · rw [h0, abs_zero]; positivity
    · have hne : M.rn (se.2.val + tr.1.val) ≠ se.2.val + tr.1.val := by
        intro heq; apply h0; dsimp only [d1, e1]; rw [he1_fin.2, heq, sub_self]
      have hgt : eta < u * |se.2.val + tr.1.val| :=
        (rn_onGrid_step1 M hg (onGrid_add hg_e hg_t)).2 hne
      have hlin : (1 - u - u ^ 2) * |se.2.val + tr.1.val| ≤ (2 * u + u ^ 2) * T := by
        have h1 : (1 + u) * eta ≤ (1 + u) * (u * |se.2.val + tr.1.val|) :=
          mul_le_mul_of_nonneg_left hgt.le (by linarith)
        linarith [het_bd, h1]
      have hcoef : (2 * u + u ^ 2) ≤ (2 * u + 6 * u ^ 2) * (1 - u - u ^ 2) := by norm_num [u]
      have het_T : |se.2.val + tr.1.val| ≤ (2 * u + 6 * u ^ 2) * T := by
        have hpos : 0 < 1 - u - u ^ 2 := by norm_num [u]
        have hmul : (1 - u - u ^ 2) * |se.2.val + tr.1.val| ≤ (1 - u - u ^ 2) * ((2 * u + 6 * u ^ 2) * T) :=
          calc (1 - u - u ^ 2) * |se.2.val + tr.1.val|
              ≤ (2 * u + u ^ 2) * T := hlin
            _ ≤ ((2 * u + 6 * u ^ 2) * (1 - u - u ^ 2)) * T := mul_le_mul_of_nonneg_right hcoef hT_nn
            _ = (1 - u - u ^ 2) * ((2 * u + 6 * u ^ 2) * T) := by ring
        exact le_of_mul_le_mul_left hmul hpos
      have hd1_u : |d1| ≤ u * |se.2.val + tr.1.val| := by
        dsimp only [d1, e1]; rw [he1_fin.2]
        exact add_rn_sub_abs_le M (isFloat64Val_unbounded hse_fin.2) (isFloat64Val_unbounded htr_fin.1)
      calc |d1| ≤ u * |se.2.val + tr.1.val| := hd1_u
        _ ≤ u * ((2 * u + 6 * u ^ 2) * T) := mul_le_mul_of_nonneg_left het_T hu_pos.le
        _ = (2 * u ^ 2 + 6 * u ^ 3) * T := by ring

  set d2 : ℝ := e3.val - (se'.2.val + tr.2.val)
  have hd2_bd : |d2| ≤ u ^ 2 * (1 + 5 * u) * (1 + 4 * u ^ 2) * T := by
    by_cases h0 : d2 = 0
    · rw [h0, abs_zero]; positivity
    · have hne : M.rn (se'.2.val + tr.2.val) ≠ se'.2.val + tr.2.val := by
        intro heq; apply h0; dsimp only [d2, e3]; rw [he3_fin.2, heq, sub_self]
      have hgt : eta < u * |se'.2.val + tr.2.val| :=
        (rn_onGrid_step1 M hg (onGrid_add hg_e2 hg_r)).2 hne
      have hlin : (1 - 3 * u ^ 2) * |se'.2.val + tr.2.val| ≤ u * (1 + 5 * u) * T := by
        have h1 : 3 * u * eta ≤ 3 * u * (u * |se'.2.val + tr.2.val|) :=
          mul_le_mul_of_nonneg_left hgt.le (by positivity)
        linarith [he2r_bd, h1]
      have hcoef : (1 : ℝ) ≤ (1 + 4 * u ^ 2) * (1 - 3 * u ^ 2) := by norm_num [u]
      have he2r_T : |se'.2.val + tr.2.val| ≤ u * (1 + 5 * u) * (1 + 4 * u ^ 2) * T := by
        have hpos : 0 < 1 - 3 * u ^ 2 := by norm_num [u]
        have hmul : (1 - 3 * u ^ 2) * |se'.2.val + tr.2.val| ≤
            (1 - 3 * u ^ 2) * (u * (1 + 5 * u) * (1 + 4 * u ^ 2) * T) :=
          calc (1 - 3 * u ^ 2) * |se'.2.val + tr.2.val|
              ≤ 1 * (u * (1 + 5 * u) * T) := by simpa using hlin
            _ ≤ ((1 + 4 * u ^ 2) * (1 - 3 * u ^ 2)) * (u * (1 + 5 * u) * T) :=
                mul_le_mul_of_nonneg_right hcoef (mul_nonneg (mul_nonneg hu_pos.le (by linarith)) hT_nn)
            _ = (1 - 3 * u ^ 2) * (u * (1 + 5 * u) * (1 + 4 * u ^ 2) * T) := by ring
        exact le_of_mul_le_mul_left hmul hpos
      have hd2_u : |d2| ≤ u * |se'.2.val + tr.2.val| := by
        dsimp only [d2, e3]; rw [he3_fin.2]
        exact add_rn_sub_abs_le M (isFloat64Val_unbounded hse'_fin.2) (isFloat64Val_unbounded htr_fin.2)
      calc |d2| ≤ u * |se'.2.val + tr.2.val| := hd2_u
        _ ≤ u * (u * (1 + 5 * u) * (1 + 4 * u ^ 2) * T) := mul_le_mul_of_nonneg_left he2r_T hu_pos.le
        _ = u ^ 2 * (1 + 5 * u) * (1 + 4 * u ^ 2) * T := by ring

  have htot_eq : out.1.val + out.2.val - (h.val + l.val + x.val + y.val) = d1 + d2 := by
    rw [hhv_eq, hxv_eq, hlv_eq, hyv_eq]; dsimp only [d1, d2]; linarith
  have hcoef_tot : (2 * u ^ 2 + 6 * u ^ 3) + u ^ 2 * (1 + 5 * u) * (1 + 4 * u ^ 2) ≤
      3 * u ^ 2 * (1 + 4 * u) := by norm_num [u]
  refine ⟨hout_fin.1, hout_fin.2, hg_h', hg_l', ?_, hout_bd⟩
  change |out.1.val + out.2.val - (h.val + l.val + x.val + y.val)| ≤ _
  rw [htot_eq]
  calc |d1 + d2| ≤ |d1| + |d2| := abs_add_le _ _
    _ ≤ ((2 * u ^ 2 + 6 * u ^ 3) + u ^ 2 * (1 + 5 * u) * (1 + 4 * u ^ 2)) * T := by
        linarith [hd1_bd, hd2_bd]
    _ ≤ 3 * u ^ 2 * (1 + 4 * u) * T := mul_le_mul_of_nonneg_right hcoef_tot hT_nn

private lemma lit_le_of_isFloat64 (M : ArithModel) {x b : ℝ} (hb : IsFloat64 b) (hxb : x ≤ b) :
    M.rn x ≤ b := by
  by_contra hlt; push Not at hlt
  have h1 := M.rn_nearest x b hb.1
  rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at h1; linarith

private lemma fLt_lit_1e200_le (M : ArithModel) {x : Float64Val}
    (h : fLt x.abs (lit M ((10 : ℝ) ^ (200 : ℕ)))) :
    x.IsFin ∧ |x.val| ≤ (2 : ℝ) ^ (670 : ℤ) := by
  have hb_fin : IsFloat64 ((2 : ℝ) ^ (670 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have hle_b : (10 : ℝ) ^ (200 : ℕ) ≤ (2 : ℝ) ^ (670 : ℤ) := by
    have h10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
    calc (10 : ℝ) ^ (200 : ℕ) ≤ ((10 : ℝ) ^ 3) ^ (67 : ℕ) := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ ((2 : ℝ) ^ 10) ^ (67 : ℕ) := pow_le_pow_left₀ (by norm_num) h10 67
      _ = (2 : ℝ) ^ (670 : ℤ) := by rw [← pow_mul, ← zpow_natCast]; norm_num
  have hlit_le : M.rn ((10 : ℝ) ^ (200 : ℕ)) ≤ (2 : ℝ) ^ (670 : ℤ) :=
    lit_le_of_isFloat64 M hb_fin hle_b
  have hlit_ge : 0 ≤ M.rn ((10 : ℝ) ^ (200 : ℕ)) := by
    by_contra hneg; push Not at hneg
    have h1 := M.rn_nearest ((10 : ℝ) ^ (200 : ℕ)) 0 isFloat64Unbounded_zero
    have hp : (0 : ℝ) < (10 : ℝ) ^ (200 : ℕ) := pow_pos (by norm_num) 200
    rw [abs_of_neg (by linarith), zero_sub, abs_neg, abs_of_pos hp] at h1; linarith
  have hlit_eq : lit M ((10 : ℝ) ^ (200 : ℕ)) =
      .finite (M.rn ((10 : ℝ) ^ (200 : ℕ)))
        ⟨M.rn_mem _, abs_le.mpr ⟨by linarith [omegaMax_pos],
          hlit_le.trans (pow_le_omegaMax (by norm_num))⟩⟩ := by
    unfold lit roundRNVal
    rw [dif_pos (abs_le.mpr ⟨by linarith [omegaMax_pos],
      hlit_le.trans (pow_le_omegaMax (by norm_num))⟩)]
  rw [hlit_eq] at h
  cases x with
  | finite v hv =>
    simp only [Float64Val.abs, fLt] at h
    exact ⟨trivial, le_trans h.le hlit_le⟩
  | posInf => simp [Float64Val.abs, fLt] at h
  | negInf => simp [Float64Val.abs, fLt] at h
  | nan => simp [Float64Val.abs, fLt] at h

private lemma fLt_lit_tiny_ge (M : ArithModel) {x : Float64Val}
    (hx : x.IsFin) (h : ¬ fLt x.abs (lit M (1 / (10 : ℝ) ^ (280 : ℕ)))) :
    (2 : ℝ) ^ (-1021 : ℤ) ≤ |x.val| := by
  have ha : IsFloat64 ((2 : ℝ) ^ (-1021 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have h10 : (10 : ℝ) ^ (280 : ℕ) ≤ (2 : ℝ) ^ (1021 : ℤ) := by
    have h3 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
    calc (10 : ℝ) ^ (280 : ℕ) ≤ ((10 : ℝ) ^ 3) ^ (94 : ℕ) := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ ((2 : ℝ) ^ 10) ^ (94 : ℕ) := pow_le_pow_left₀ (by norm_num) h3 94
      _ = (2 : ℝ) ^ (940 : ℤ) := by rw [← pow_mul, ← zpow_natCast]; norm_num
      _ ≤ (2 : ℝ) ^ (1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hax : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 / (10 : ℝ) ^ (280 : ℕ) := by
    rw [show (2 : ℝ) ^ (-1021 : ℤ) = ((2 : ℝ) ^ (1021 : ℤ))⁻¹ from zpow_neg 2 1021, one_div]
    exact inv_anti₀ (pow_pos (by norm_num) 280) h10
  have hlit_ge : (2 : ℝ) ^ (-1021 : ℤ) ≤ M.rn (1 / (10 : ℝ) ^ (280 : ℕ)) := by
    by_contra hlt; push Not at hlt
    have h1 := M.rn_nearest (1 / (10 : ℝ) ^ (280 : ℕ)) ((2 : ℝ) ^ (-1021 : ℤ)) ha.1
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h1; linarith
  have hlit_le : M.rn (1 / (10 : ℝ) ^ (280 : ℕ)) ≤ 1 :=
    lit_le_of_isFloat64 M (by simpa using isFloat64_zpow (e := 0) (by norm_num) (by norm_num))
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) (by positivity))
  have hlit_eq : lit M (1 / (10 : ℝ) ^ (280 : ℕ)) =
      .finite (M.rn (1 / (10 : ℝ) ^ (280 : ℕ)))
        ⟨M.rn_mem _, abs_le.mpr ⟨by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-1021 : ℤ), omegaMax_pos],
          hlit_le.trans (by simpa using pow_le_omegaMax (k := 0) (by norm_num))⟩⟩ := by
    unfold lit roundRNVal
    rw [dif_pos (abs_le.mpr ⟨by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-1021 : ℤ), omegaMax_pos],
      hlit_le.trans (by simpa using pow_le_omegaMax (k := 0) (by norm_num))⟩)]
  rw [hlit_eq] at h
  cases x with
  | finite v hv =>
    simp only [Float64Val.abs, fLt, not_lt] at h
    exact hlit_ge.trans h
  | _ => simp [Float64Val.IsFin] at hx

private lemma ru_mul_u_le (M : ArithModel) {a : ℝ} (ha : IsFloat64Unbounded a) (ha0 : 0 ≤ a) :
    M.ru (a * u) ≤ a * u + (2 : ℝ) ^ (-1074 : ℤ) := by
  rcases ha with ⟨m, e, hm, he, rfl⟩
  have hm0 : 0 ≤ m := by
    have : 0 ≤ (m : ℝ) * (2 : ℝ) ^ e := ha0
    have hepos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
    exact_mod_cast nonneg_of_mul_nonneg_left this hepos
  by_cases he' : -1074 ≤ e - 53
  · have hmem : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e * u) :=
      ⟨m, e - 53, hm, he', by
        rw [mul_assoc, show u = (2 : ℝ) ^ (-53 : ℤ) from rfl, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rfl⟩
    have hle := M.ru_least ((m : ℝ) * (2 : ℝ) ^ e * u) ((m : ℝ) * (2 : ℝ) ^ e * u) hmem le_rfl
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ)]
  ·
    set s : ℕ := (-(e - 53 + 1074)).toNat
    have hs_pos : 1 ≤ s := by omega
    have hpow_eq : (m : ℝ) * (2 : ℝ) ^ e * u = ((m : ℝ) / (2 : ℝ) ^ s) * (2 : ℝ) ^ (-1074 : ℤ) := by
      have : (2 : ℝ) ^ e * u = (2 : ℝ) ^ (-s : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
        change (2 : ℝ) ^ e * (2 : ℝ) ^ (-53 : ℤ) = _
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [mul_assoc, this, zpow_neg, zpow_natCast]; ring
    set q : ℤ := (m + (2 : ℤ) ^ s - 1) / (2 : ℤ) ^ s
    have hq_bounds : (m : ℝ) / (2 : ℝ) ^ s ≤ (q : ℝ) ∧ (q : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ s + 1 := by
      have hd_pos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
      have hdiv := Int.mul_ediv_add_emod (m + (2 : ℤ) ^ s - 1) ((2 : ℤ) ^ s)
      have h1 : m ≤ q * (2 : ℤ) ^ s := by
        have := Int.emod_lt_of_pos (m + (2 : ℤ) ^ s - 1) hd_pos
        nlinarith
      have h2 : q * (2 : ℤ) ^ s ≤ m + (2 : ℤ) ^ s - 1 := by
        have := Int.emod_nonneg (m + (2 : ℤ) ^ s - 1) hd_pos.ne'
        nlinarith
      have hd_r : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      constructor
      · rw [div_le_iff₀ hd_r]; exact_mod_cast h1
      · have h2r : (q : ℝ) * (2 : ℝ) ^ s ≤ (m : ℝ) + (2 : ℝ) ^ s := by
          have : q * (2 : ℤ) ^ s ≤ m + (2 : ℤ) ^ s := by omega
          exact_mod_cast this
        rw [show (m : ℝ) / (2 : ℝ) ^ s + 1 = ((m : ℝ) + (2 : ℝ) ^ s) / (2 : ℝ) ^ s by field_simp]
        exact (le_div_iff₀ hd_r).mpr h2r
    have hq_abs : |q| ≤ (2 : ℤ) ^ 53 - 1 := by
      have hm_le : m ≤ (2 : ℤ) ^ 53 - 1 := by
        have := abs_le.mp hm; omega
      have hd_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ s := one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
      have hd_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ s := by
        calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
          _ ≤ (2 : ℤ) ^ s := pow_le_pow_right₀ (by norm_num) hs_pos
      have hq_nn : 0 ≤ q := Int.ediv_nonneg (by omega) (by omega)
      have hdiv := Int.mul_ediv_add_emod (m + (2 : ℤ) ^ s - 1) ((2 : ℤ) ^ s)
      have hrem_nn := Int.emod_nonneg (m + (2 : ℤ) ^ s - 1) (by omega : ((2 : ℤ) ^ s) ≠ 0)
      rw [abs_of_nonneg hq_nn]
      by_cases hhm : m = (2 : ℤ) ^ 53 - 1
      · subst hhm; nlinarith
      · nlinarith
    have hq_mem : IsFloat64Unbounded ((q : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) :=
      ⟨q, -1074, hq_abs, le_rfl, rfl⟩
    have hge : (m : ℝ) * (2 : ℝ) ^ e * u ≤ (q : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [hpow_eq]; exact mul_le_mul_of_nonneg_right hq_bounds.1 (zpow_nonneg (by norm_num) _)
    calc M.ru ((m : ℝ) * (2 : ℝ) ^ e * u)
        ≤ (q : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := M.ru_least _ _ hq_mem hge
      _ ≤ ((m : ℝ) / (2 : ℝ) ^ s + 1) * (2 : ℝ) ^ (-1074 : ℤ) :=
          mul_le_mul_of_nonneg_right hq_bounds.2 (zpow_nonneg (by norm_num) _)
      _ = (m : ℝ) * (2 : ℝ) ^ e * u + (2 : ℝ) ^ (-1074 : ℤ) := by rw [hpow_eq]; ring

private lemma leafBlock_pair_spec (M : ArithModel) (B : LeafBlock) (pe : ℕ → ℤ) (r s c : ℕ)
    (hok : B.OK M pe r s c) :
    let E := B.exponent pe r s
    let g := max E 0 - 1074
    let x0 := B.hi r s c
    let y0 := match B.lo with | none => float64Zero | some l => l r s c
    let xy := B.pair M pe r s c
    let sg : ℝ := if c = 1 ∧ B.place r < B.place s then -1 else 1
    (-600 ≤ E) ∧ E ≤ 600 ∧ x0.IsFin ∧ y0.IsFin ∧ xy.1.IsFin ∧ xy.2.IsFin ∧
    xy.1.val = sg * x0.val * (2 : ℝ) ^ E ∧ xy.2.val = sg * y0.val * (2 : ℝ) ^ E ∧
    OnGrid g xy.1.val ∧ OnGrid g xy.2.val ∧
    |xy.2.val| ≤ u * |xy.1.val| + (2 : ℝ) ^ g ∧
    (c = 1 → r = s → xy.1.val = 0 ∧ xy.2.val = 0) := by
  dsimp only
  rcases hok with ⟨hE1, hE2, hlt200, htiny_x, htiny_y, hle_y, hdiag⟩
  set E := B.exponent pe r s
  set g := max E 0 - 1074
  set x0 := B.hi r s c
  set y0 := match B.lo with | none => float64Zero | some l => l r s c
  set xy := B.pair M pe r s c
  set sg : ℝ := if c = 1 ∧ B.place r < B.place s then -1 else 1
  have hsg_abs : |sg| = 1 := by dsimp [sg]; split_ifs <;> norm_num
  have hE_cond : ¬ (E < -600 ∨ E > 600) := by omega
  have hpow_eq : xy.1 = M.mul_rn x0 (if c = 1 ∧ B.place r < B.place s then (pow2i E).neg else pow2i E) := by
    dsimp only [xy, LeafBlock.pair]; rw [if_neg hE_cond]
  have hpow_eq2 : xy.2 = M.mul_rn y0 (if c = 1 ∧ B.place r < B.place s then (pow2i E).neg else pow2i E) := by
    dsimp only [xy, LeafBlock.pair]; rw [if_neg hE_cond]; rfl

  have hxy1_pair := fLt_lit_1e200_le M hlt200
  have hxy1_fin : xy.1.IsFin := hxy1_pair.1
  have hxy1_bd : |xy.1.val| ≤ (2 : ℝ) ^ (670 : ℤ) := hxy1_pair.2
  have hx0_fin : x0.IsFin := by
    have h1 := hxy1_fin
    rw [hpow_eq, M.mul_rn_eq, pow2i_eq E (by omega) (by omega)] at h1
    cases hx : x0 with
    | finite _ _ => exact trivial
    | posInf | negInf | nan =>
      rw [hx] at h1
      by_cases hc : c = 1 ∧ B.place r < B.place s
      · rw [if_pos hc] at h1; simp only [Float64Val.neg, ieeeMul] at h1
        try split_ifs at h1
        all_goals simp [Float64Val.IsFin] at h1
      · rw [if_neg hc] at h1; simp only [ieeeMul] at h1
        try split_ifs at h1
        all_goals simp [Float64Val.IsFin] at h1
  have hx0_mul_bd : |x0.val * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (671 : ℤ) := by
    set v := sg * x0.val * (2 : ℝ) ^ E
    have hres_eq_rn : xy.1.val = M.rn v := by
      have h1 : ∀ (a : Float64Val) (res : Float64Val), a.IsFin → res.IsFin →
          res = M.mul_rn a (if c = 1 ∧ B.place r < B.place s then (pow2i E).neg else pow2i E) →
          res.val = M.rn (sg * a.val * (2 : ℝ) ^ E) := by
        intro a res ha hres hreq
        cases ha_eq : a with
        | finite w hw =>
          rw [hreq, ha_eq, pow2i_eq E (by omega) (by omega), M.mul_rn_eq] at hres ⊢
          dsimp only [sg]
          split_ifs at hres ⊢
          · simp only [Float64Val.neg, ieeeMul, Float64Val.val] at hres ⊢
            have heq : w * -(2 : ℝ) ^ E = -1 * w * (2 : ℝ) ^ E := by ring
            rw [heq] at hres ⊢
            unfold roundRNVal at hres ⊢
            by_cases hf : |M.rn (-1 * w * (2 : ℝ) ^ E)| ≤ omegaMax
            · rw [dif_pos hf]
            · rw [dif_neg hf] at hres; split_ifs at hres <;> simp [Float64Val.IsFin] at hres
          · simp only [ieeeMul, Float64Val.val] at hres ⊢
            have heq : w * (2 : ℝ) ^ E = 1 * w * (2 : ℝ) ^ E := by ring
            rw [heq] at hres ⊢
            unfold roundRNVal at hres ⊢
            by_cases hf : |M.rn (1 * w * (2 : ℝ) ^ E)| ≤ omegaMax
            · rw [dif_pos hf]
            · rw [dif_neg hf] at hres; split_ifs at hres <;> simp [Float64Val.IsFin] at hres
        | _ => simp [ha_eq, Float64Val.IsFin] at ha
      exact h1 x0 xy.1 hx0_fin hxy1_fin hpow_eq
    have hv_abs : |v| ≤ (2 : ℝ) ^ (671 : ℤ) := by
      by_contra hgt; push Not at hgt
      let c : ℝ := if 0 ≤ v then (2 : ℝ) ^ (671 : ℤ) else -((2 : ℝ) ^ (671 : ℤ))
      have hc_mem : IsFloat64Unbounded c := by
        dsimp [c]; split_ifs
        · exact isFloat64Unbounded_zpow (by norm_num)
        · exact ⟨-1, 671, by norm_num, by norm_num, by simp⟩
      have hnear := M.rn_nearest v c hc_mem
      have hrn_le : |M.rn v| ≤ (2 : ℝ) ^ (670 : ℤ) := hres_eq_rn ▸ hxy1_bd
      have hp670 : (2 : ℝ) ^ (670 : ℤ) < (2 : ℝ) ^ (671 : ℤ) :=
        zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      have hdist : |v - c| < |v - M.rn v| := by
        by_cases hv0 : 0 ≤ v
        · simp only [c, if_pos hv0]; rw [abs_of_nonneg hv0] at hgt
          have hmr : M.rn v ≤ (2 : ℝ) ^ (670 : ℤ) := (abs_le.mp hrn_le).2
          have hlt1 : M.rn v < (2 : ℝ) ^ (671 : ℤ) := lt_of_le_of_lt hmr hp670
          rw [abs_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr (lt_trans hlt1 hgt))]
          exact sub_lt_sub_left hlt1 v
        · push Not at hv0; simp only [c, if_neg (not_le.mpr hv0)]; rw [abs_of_neg hv0] at hgt
          have hmr : -((2 : ℝ) ^ (670 : ℤ)) ≤ M.rn v := (abs_le.mp hrn_le).1
          have hlt1 : -((2 : ℝ) ^ (671 : ℤ)) < M.rn v := lt_of_lt_of_le (neg_lt_neg hp670) hmr
          have hvlt : v < -((2 : ℝ) ^ (671 : ℤ)) := by linarith [hgt]
          rw [abs_of_neg (sub_neg.mpr hvlt), abs_of_neg (sub_neg.mpr (lt_trans hvlt hlt1))]
          exact neg_lt_neg (sub_lt_sub_left hlt1 v)
      rw [abs_sub_comm v c, abs_sub_comm v (M.rn v)] at hdist
      linarith
    simpa [v, mul_assoc, abs_mul, hsg_abs] using hv_abs

  have hru_bound : |y0.val| ≤ u * |x0.val| + (2 : ℝ) ^ (-1074 : ℤ) ∧ y0.IsFin := by
    have hx0a := abs_val_of_isFin hx0_fin
    have hu_fin : IsFloat64 ((2 : ℝ) ^ (-53 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
    have hf64_u : f64 ((2 : ℝ) ^ (-53 : ℤ)) = .finite ((2 : ℝ) ^ (-53 : ℤ)) hu_fin := dif_pos _
    have hru_le : M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ)) ≤ |x0.val| * u + (2 : ℝ) ^ (-1074 : ℤ) :=
      ru_mul_u_le M (hx0a.2 ▸ isFloat64Val_unbounded hx0a.1) (abs_nonneg _)
    have hru_fin : M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ)) ≤ omegaMax := by
      have h1 : |x0.val| ≤ omegaMax := by
        cases h : x0 with
        | finite v hv => exact hv.2
        | _ => simp [h, Float64Val.IsFin] at hx0_fin
      have h1074 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := by
        calc (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = 1 := by norm_num
      have hu1 : u ≤ 1 / 1000 := by norm_num [u]
      have hΩ : 1000 ≤ omegaMax := by
        calc (1000 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
              have : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) := by norm_num
              exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
          _ ≤ omegaMax := pow_le_omegaMax le_rfl
      calc M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ))
          ≤ |x0.val| * u + (2 : ℝ) ^ (-1074 : ℤ) := hru_le
        _ ≤ omegaMax * (1 / 1000) + 1 := add_le_add (mul_le_mul h1 hu1 (by norm_num [u]) (by linarith)) h1074
        _ ≤ omegaMax := by linarith
    have hmul_eq : M.mul_ru x0.abs (f64 ((2 : ℝ) ^ (-53 : ℤ))) =
        .finite (M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ)))
          ⟨M.ru_mem _, abs_le.mpr ⟨by
            have : 0 ≤ M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ)) :=
              le_trans (by positivity) (M.ru_ge _)
            linarith [omegaMax_pos], hru_fin⟩⟩ := by
      rw [hf64_u, M.mul_ru_eq]
      cases h : x0.abs with
      | finite av hav =>
        have hav_eq : av = |x0.val| := by rw [← hx0a.2, h]; rfl
        simp only [ieeeMul, hav_eq]
        unfold roundRUVal
        rw [dif_pos (abs_le.mpr ⟨by
          have : 0 ≤ M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ)) :=
            le_trans (by positivity) (M.ru_ge _)
          linarith [omegaMax_pos], hru_fin⟩)]
      | _ => simp [h, Float64Val.IsFin] at hx0a
    have hle_y' : fLe y0.abs (.finite (M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ)))
        ⟨M.ru_mem _, abs_le.mpr ⟨by
          have : 0 ≤ M.ru (|x0.val| * (2 : ℝ) ^ (-53 : ℤ)) :=
            le_trans (by positivity) (M.ru_ge _)
          linarith [omegaMax_pos], hru_fin⟩⟩) := by
      rw [← hmul_eq]; exact hle_y
    cases hy : y0 with
    | finite yv hyv =>
      rw [hy] at hle_y'
      simp only [Float64Val.abs, fLe] at hle_y'
      exact ⟨by
        change |yv| ≤ u * |x0.val| + (2 : ℝ) ^ (-1074 : ℤ)
        linarith [hle_y', hru_le], trivial⟩
    | posInf => rw [hy] at hle_y'; simp [Float64Val.abs, fLe] at hle_y'
    | negInf => rw [hy] at hle_y'; simp [Float64Val.abs, fLe] at hle_y'
    | nan => rw [hy] at hle_y'; simp [Float64Val.abs, fLe] at hle_y'
  have hy0_fin : y0.IsFin := hru_bound.2
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ E := zpow_pos (by norm_num) E
  have hx0_mul_omega : |x0.val * (2 : ℝ) ^ E| ≤ omegaMax :=
    hx0_mul_bd.trans (pow_le_omegaMax (by norm_num))
  have hy0_mul_omega : |y0.val * (2 : ℝ) ^ E| ≤ omegaMax := by
    have h1 : |y0.val * (2 : ℝ) ^ E| ≤ u * |x0.val * (2 : ℝ) ^ E| + (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ E := by
      rw [abs_mul, abs_of_pos hEpos, abs_mul, abs_of_pos hEpos]
      nlinarith [hru_bound.1, hEpos]
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ E ≤ 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      calc (2 : ℝ) ^ (-1074 + E) ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 := by norm_num
    have hu1 : u ≤ 1 / 1000 := by norm_num [u]
    have hΩ : 1000 ≤ omegaMax := by
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
            have : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) := by norm_num
            exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        _ ≤ omegaMax := pow_le_omegaMax le_rfl
    calc |y0.val * (2 : ℝ) ^ E|
        ≤ u * |x0.val * (2 : ℝ) ^ E| + (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ E := h1
      _ ≤ (1 / 1000) * omegaMax + 1 := add_le_add
            (mul_le_mul hu1 hx0_mul_omega (abs_nonneg _) (by norm_num)) h2
      _ ≤ omegaMax := by linarith

  have hscal : ∀ (a : Float64Val) (res : Float64Val),
      a.IsFin → res.IsFin →
      res = M.mul_rn a (if c = 1 ∧ B.place r < B.place s then (pow2i E).neg else pow2i E) →
      (¬ fEq a float64Zero → (2 : ℝ) ^ (-1021 : ℤ) ≤ |res.val|) →
      |a.val * (2 : ℝ) ^ E| ≤ omegaMax →
      res.val = sg * a.val * (2 : ℝ) ^ E ∧ OnGrid g res.val := by
    intro a res ha hres hreq htiny hleO
    by_cases ha0 : a.val = 0
    · have hzero : IsFloat64 (a.val * (2 : ℝ) ^ E) := by simpa [ha0] using isFloat64_zero
      have hres_val : res.val = sg * a.val * (2 : ℝ) ^ E := by
        rw [hreq]; dsimp only [sg]; split_ifs
        · rw [(mul_rn_neg_finite_exact M ha (by omega) (by omega) hzero).2]; ring
        · rw [(mul_rn_finite_exact M ha (by omega) (by omega) hzero).2]; ring
      exact ⟨hres_val, by rw [hres_val, ha0]; exact ⟨0, by simp⟩⟩
    · have hfne : ¬ fEq a float64Zero := by
        cases a with
        | finite v hv => simp [fEq, float64Zero]; exact ha0
        | _ => simp [Float64Val.IsFin] at ha
      have hres_ge := htiny hfne
      have hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * (2 : ℝ) ^ E| := by
        by_contra hlt; push Not at hlt
        set v := sg * a.val * (2 : ℝ) ^ E
        have hres_eq_rn : |res.val| = |M.rn v| := by
          have hrv : ∀ (b : Float64Val) (res' : Float64Val), b.IsFin → res'.IsFin →
              res' = M.mul_rn b (if c = 1 ∧ B.place r < B.place s then (pow2i E).neg else pow2i E) →
              res'.val = M.rn (sg * b.val * (2 : ℝ) ^ E) := by
            intro b res' hb hres' hreq'
            cases hb_eq : b with
            | finite w hw =>
              rw [hreq', hb_eq, pow2i_eq E (by omega) (by omega), M.mul_rn_eq] at hres' ⊢
              dsimp only [sg]
              split_ifs at hres' ⊢
              · simp only [Float64Val.neg, ieeeMul, Float64Val.val] at hres' ⊢
                have heq : w * -(2 : ℝ) ^ E = -1 * w * (2 : ℝ) ^ E := by ring
                rw [heq] at hres' ⊢
                unfold roundRNVal at hres' ⊢
                by_cases hf : |M.rn (-1 * w * (2 : ℝ) ^ E)| ≤ omegaMax
                · rw [dif_pos hf]
                · rw [dif_neg hf] at hres'; split_ifs at hres' <;> simp [Float64Val.IsFin] at hres'
              · simp only [ieeeMul, Float64Val.val] at hres' ⊢
                have heq : w * (2 : ℝ) ^ E = 1 * w * (2 : ℝ) ^ E := by ring
                rw [heq] at hres' ⊢
                unfold roundRNVal at hres' ⊢
                by_cases hf : |M.rn (1 * w * (2 : ℝ) ^ E)| ≤ omegaMax
                · rw [dif_pos hf]
                · rw [dif_neg hf] at hres'; split_ifs at hres' <;> simp [Float64Val.IsFin] at hres'
            | _ => simp [hb_eq, Float64Val.IsFin] at hb
          exact congrArg abs (hrv a res ha hres hreq)
        rw [hres_eq_rn] at hres_ge
        have hv_lt : |v| < (2 : ℝ) ^ (-1022 : ℤ) := by
          simpa [v, mul_assoc, abs_mul, hsg_abs] using hlt
        have hnear := M.rn_nearest v 0 isFloat64Unbounded_zero
        have hrn_lt : |M.rn v| < (2 : ℝ) ^ (-1021 : ℤ) := by
          have htri : |M.rn v| ≤ |v - M.rn v| + |v| := by
            calc |M.rn v| = |v - (v - M.rn v)| := by ring_nf
              _ ≤ |v| + |v - M.rn v| := abs_sub _ _
              _ = |v - M.rn v| + |v| := add_comm _ _
          have hsum : (2 : ℝ) ^ (-1022 : ℤ) + (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (-1021 : ℤ) := by
            rw [show (-1021 : ℤ) = -1022 + 1 by norm_num,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
          rw [zero_sub, abs_neg] at hnear; rw [abs_sub_comm] at hnear; linarith
        linarith
      have hres_f := isFloat64_mul_zpow_normal (isFloat64Val_unbounded ha) hnorm hleO
      have hres_val : res.val = sg * a.val * (2 : ℝ) ^ E := by
        rw [hreq]; dsimp only [sg]; split_ifs
        · rw [(mul_rn_neg_finite_exact M ha (by omega) (by omega) hres_f).2]; ring
        · rw [(mul_rn_finite_exact M ha (by omega) (by omega) hres_f).2]; ring
      refine ⟨hres_val, ?_⟩
      by_cases hE0 : 0 ≤ E
      · have hg_eq : g = E - 1074 := by dsimp [g]; omega
        rcases onGrid_of_isFloat64_neg1074 (isFloat64Val_unbounded ha) with ⟨m, hm⟩
        refine ⟨(if c = 1 ∧ B.place r < B.place s then -m else m), ?_⟩
        rw [hres_val, hm, hg_eq]
        have : (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ E = (2 : ℝ) ^ (E - 1074) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        dsimp [sg]; split_ifs <;> rw [← this] <;> push_cast <;> ring
      · have hg_eq : g = -1074 := by dsimp [g]; omega
        rw [hg_eq]; exact onGrid_of_isFloat64_neg1074 (isFloat64Val_unbounded hres)
  have hxy2_fin : xy.2.IsFin := by
    rw [hpow_eq2]
    have hbd_rn : |M.rn (sg * y0.val * (2 : ℝ) ^ E)| ≤ omegaMax := by
      have h1 : |sg * y0.val * (2 : ℝ) ^ E| ≤ omegaMax := by
        simpa [mul_assoc, abs_mul, hsg_abs] using hy0_mul_omega
      have hu1 : u ≤ 1 / 1000 := by norm_num [u]
      have hy_half : |y0.val * (2 : ℝ) ^ E| ≤ omegaMax / 2 := by
        have h2 : (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ E ≤ 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          calc (2 : ℝ) ^ (-1074 + E) ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = 1 := by norm_num
        have hΩ : 1000 ≤ omegaMax := by
          calc (1000 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
                have : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) := by norm_num
                exact this.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
            _ ≤ omegaMax := pow_le_omegaMax le_rfl
        rw [abs_mul, abs_of_pos hEpos]
        have hx_abs : |x0.val| * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (671 : ℤ) := by
          rwa [abs_mul, abs_of_pos hEpos] at hx0_mul_bd
        have hp : (2 : ℝ) ^ (671 : ℤ) ≤ omegaMax := pow_le_omegaMax (by norm_num)
        calc |y0.val| * (2 : ℝ) ^ E
            ≤ (u * |x0.val| + (2 : ℝ) ^ (-1074 : ℤ)) * (2 : ℝ) ^ E := mul_le_mul_of_nonneg_right hru_bound.1 hEpos.le
          _ = u * (|x0.val| * (2 : ℝ) ^ E) + (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ E := by ring
          _ ≤ (1 / 1000) * omegaMax + 1 := add_le_add
                (mul_le_mul hu1 (hx_abs.trans hp) (mul_nonneg (abs_nonneg _) hEpos.le) (by norm_num)) h2
          _ ≤ omegaMax / 2 := by linarith
      have hnear := M.rn_nearest (sg * y0.val * (2 : ℝ) ^ E) 0 isFloat64Unbounded_zero
      rw [zero_sub, abs_neg, abs_sub_comm] at hnear
      have hv_half : |sg * y0.val * (2 : ℝ) ^ E| ≤ omegaMax / 2 := by
        simpa [mul_assoc, abs_mul, hsg_abs] using hy_half
      have htri : |M.rn (sg * y0.val * (2 : ℝ) ^ E)| ≤
          |sg * y0.val * (2 : ℝ) ^ E - M.rn (sg * y0.val * (2 : ℝ) ^ E)| +
            |sg * y0.val * (2 : ℝ) ^ E| := by
        calc |M.rn _| = |_ - (_ - M.rn _)| := by ring_nf
          _ ≤ |_| + |_| := abs_sub _ _
          _ = _ := add_comm _ _
      linarith
    have hxy2_rn : ∀ (w : ℝ) (hw : IsFloat64 w), y0 = .finite w hw →
        (M.mul_rn y0 (if c = 1 ∧ B.place r < B.place s then (pow2i E).neg else pow2i E)).IsFin := by
      intro w hw hy
      rw [hy, pow2i_eq E (by omega) (by omega), M.mul_rn_eq]
      have hweq : y0.val = w := by rw [hy]; rfl
      rw [hweq] at hbd_rn
      dsimp only [sg] at hbd_rn
      by_cases hc : c = 1 ∧ B.place r < B.place s
      · rw [if_pos hc] at hbd_rn ⊢
        simp only [Float64Val.neg, ieeeMul]
        have heq : w * -(2 : ℝ) ^ E = -1 * w * (2 : ℝ) ^ E := by ring
        rw [heq]; exact (roundRN_fin_of_abs_le M hbd_rn).1
      · rw [if_neg hc] at hbd_rn ⊢
        simp only [ieeeMul]
        have heq : w * (2 : ℝ) ^ E = 1 * w * (2 : ℝ) ^ E := by ring
        rw [heq]; exact (roundRN_fin_of_abs_le M hbd_rn).1
    cases hy : y0 with
    | finite yv hyv => rw [← hy]; exact hxy2_rn yv hyv hy
    | _ => simp [hy, Float64Val.IsFin] at hy0_fin
  have hx_sc := hscal x0 xy.1 hx0_fin hxy1_fin hpow_eq
    (fun hne => fLt_lit_tiny_ge M hxy1_fin (fun hlt => htiny_x ⟨hne, hlt⟩)) hx0_mul_omega
  have hy_sc := hscal y0 xy.2 hy0_fin hxy2_fin hpow_eq2
    (fun hne => fLt_lit_tiny_ge M hxy2_fin (fun hlt => htiny_y ⟨hne, hlt⟩)) hy0_mul_omega
  refine ⟨hE1, hE2, hx0_fin, hy0_fin, hxy1_fin, hxy2_fin, hx_sc.1, hy_sc.1, hx_sc.2, hy_sc.2, ?_, ?_⟩
  · rw [hx_sc.1, hy_sc.1]
    have h1 : |sg * y0.val * (2 : ℝ) ^ E| = |y0.val| * (2 : ℝ) ^ E := by
      rw [mul_assoc, abs_mul, hsg_abs, one_mul, abs_mul, abs_of_pos hEpos]
    have h2 : |sg * x0.val * (2 : ℝ) ^ E| = |x0.val| * (2 : ℝ) ^ E := by
      rw [mul_assoc, abs_mul, hsg_abs, one_mul, abs_mul, abs_of_pos hEpos]
    rw [h1, h2]
    have hpow_le : (2 : ℝ) ^ (-1074 : ℤ) * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ g := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by dsimp [g]; omega)
    nlinarith [hru_bound.1, hEpos, hpow_le]
  · intro hc hrs
    have hx0_z : x0.val = 0 := by
      by_contra hne
      apply hdiag
      refine ⟨hc, hrs, ?_⟩
      cases hx : x0 with
      | finite v hv => simp [fEq, float64Zero]; rw [hx] at hne; exact hne
      | _ => simp [hx, Float64Val.IsFin] at hx0_fin
    have hy0_z : y0.val = 0 := by
      have hx0a : x0.abs = float64Zero := by
        cases hx : x0 with
        | finite v hv =>
          rw [hx] at hx0_z; change v = 0 at hx0_z
          simp [Float64Val.abs, float64Zero, hx0_z]
        | _ => simp [hx, Float64Val.IsFin] at hx0_fin
      have hle_y' : fLe y0.abs (.finite 0 isFloat64_zero) := by
        have hm0 : M.mul_ru x0.abs (f64 ((2 : ℝ) ^ (-53 : ℤ))) = .finite 0 isFloat64_zero := by
          rw [hx0a, M.mul_ru_eq]
          have hf64_u : f64 ((2 : ℝ) ^ (-53 : ℤ)) =
              .finite ((2 : ℝ) ^ (-53 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num)) := dif_pos _
          rw [hf64_u]; simp only [float64Zero, ieeeMul, zero_mul]
          exact roundRU_exact M isFloat64_zero
        rw [← hm0]; exact hle_y
      cases hy : y0 with
      | finite yv hyv =>
        rw [hy] at hle_y'
        simp only [Float64Val.abs, fLe] at hle_y'
        exact abs_nonpos_iff.mp hle_y'
      | _ => simp [hy, Float64Val.IsFin] at hy0_fin
    exact ⟨by rw [hx_sc.1, hx0_z]; simp, by rw [hy_sc.1, hy0_z]; simp⟩

private lemma storedForm_pair_spec (M : ArithModel) (S : StoredForm) (pe : ℕ → ℤ) (r s c : ℕ)
    (hE1 : -700 ≤ S.exponent pe r s) (hE2 : S.exponent pe r s ≤ 600)
    (hN : |S.N r s c| ≤ (2 : ℤ) ^ 95) (g : ℤ) (hg : g ≤ -700) :
    let E := S.exponent pe r s
    let xy := S.pair M pe r s c
    xy.1.IsFin ∧ xy.2.IsFin ∧
    xy.1.val + xy.2.val = (S.N r s c : ℝ) * (2 : ℝ) ^ E ∧
    |xy.2.val| ≤ u * |xy.1.val| ∧
    OnGrid g xy.1.val ∧ OnGrid g xy.2.val := by
  dsimp only
  set E := S.exponent pe r s
  set N := S.N r s c
  set q : ℤ := N / (2 : ℤ) ^ 32
  set H : ℤ := q / (2 : ℤ) ^ 11
  set R : ℤ := (q % (2 : ℤ) ^ 11) * (2 : ℤ) ^ 32 + N % (2 : ℤ) ^ 32
  have hN_split : H * (2 : ℤ) ^ 43 + R = N := by
    dsimp [H, R, q]; omega
  have hR_nn : 0 ≤ R := by dsimp [R, q]; omega
  have hR_lt : R < (2 : ℤ) ^ 43 := by dsimp [R, q]; omega
  have hH_abs : |H| ≤ (2 : ℤ) ^ 52 := by
    rw [abs_le]; have := abs_le.mp hN; constructor <;> (dsimp [H, q]; omega)
  have hH_abs_f : |H| ≤ (2 : ℤ) ^ 53 - 1 := by
    have := abs_le.mp hH_abs; rw [abs_le]; omega
  have hR_abs_f : |R| ≤ (2 : ℤ) ^ 53 - 1 := by rw [abs_le]; omega
  have hHf : IsFloat64 (H : ℝ) := isFloat64_int hH_abs_f
  have hRf : IsFloat64 (R : ℝ) := isFloat64_int hR_abs_f
  have hH43_f : IsFloat64 ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) :=
    ⟨⟨H, 43, hH_abs_f, by norm_num, rfl⟩, by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (43 : ℤ))]
      have h1 : |(H : ℝ)| ≤ (2 : ℝ) ^ (52 : ℤ) := by
        have : (|H| : ℝ) ≤ ((2 : ℤ) ^ 52 : ℝ) := by exact_mod_cast hH_abs
        simpa [Int.cast_abs] using this
      calc |(H : ℝ)| * (2 : ℝ) ^ (43 : ℤ) ≤ (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (43 : ℤ) :=
            mul_le_mul_of_nonneg_right h1 (zpow_nonneg (by norm_num) 43)
        _ = (2 : ℝ) ^ (95 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ omegaMax := pow_le_omegaMax (by norm_num)⟩
  have ha_eq : M.mul_rn (f64 (H : ℝ)) (pow2i 43) = .finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43_f := by
    rw [show f64 (H : ℝ) = .finite (H : ℝ) hHf from dif_pos hHf, pow2i_eq 43 (by norm_num) (by norm_num),
      M.mul_rn_eq]
    simp only [ieeeMul]
    exact roundRN_exact M hH43_f
  have hb_eq : f64 (R : ℝ) = .finite (R : ℝ) hRf := dif_pos hRf
  set wp := wordsToPair M N
  have hwp_def : wp = sumExact M (.finite ((H : ℝ) * (2 : ℝ) ^ (43 : ℤ)) hH43_f) (.finite (R : ℝ) hRf) := by
    change sumExact M (M.mul_rn (f64 (H : ℝ)) (pow2i 43)) (f64 (R : ℝ)) = _
    rw [ha_eq, hb_eq]
  have hwp_fin : wp.1.IsFin ∧ wp.2.IsFin := by
    rw [hwp_def]
    refine sumExact_isFin_of_abs_le M trivial trivial ?_
    have h1 : |(H : ℝ) * (2 : ℝ) ^ (43 : ℤ)| ≤ (2 : ℝ) ^ (95 : ℤ) := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (43 : ℤ))]
      have : |(H : ℝ)| ≤ (2 : ℝ) ^ (52 : ℤ) := by exact_mod_cast hH_abs
      calc |(H : ℝ)| * (2 : ℝ) ^ (43 : ℤ) ≤ (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (43 : ℤ) :=
            mul_le_mul_of_nonneg_right this (zpow_nonneg (by norm_num) 43)
        _ = (2 : ℝ) ^ (95 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : |(R : ℝ)| ≤ (2 : ℝ) ^ (43 : ℤ) := by
      rw [abs_of_nonneg (by exact_mod_cast hR_nn)]
      have : (R : ℝ) ≤ ((2 : ℤ) ^ 43 : ℝ) := by exact_mod_cast hR_lt.le
      simpa using this
    have hΩ : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := pow_le_omegaMax le_rfl
    have hp1 : (2 : ℝ) ^ (95 : ℤ) + (2 : ℝ) ^ (43 : ℤ) ≤ (2 : ℝ) ^ (96 : ℤ) := by
      have : (2 : ℝ) ^ (43 : ℤ) ≤ (2 : ℝ) ^ (95 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [show (96 : ℤ) = 95 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      linarith
    have hp2 : (2 : ℝ) ^ (96 : ℤ) ≤ 3 / 4 * (2 : ℝ) ^ (1023 : ℤ) := by
      have h96 : (2 : ℝ) ^ (96 : ℤ) ≤ (2 : ℝ) ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hp1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 * (2 : ℝ) ^ (1022 : ℤ) := by
        rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (1022 : ℤ) := zpow_nonneg (by norm_num) (1022 : ℤ)
      rw [hp1023]
      calc (2 : ℝ) ^ (96 : ℤ) ≤ (2 : ℝ) ^ (1022 : ℤ) := h96
        _ = 1 * (2 : ℝ) ^ (1022 : ℤ) := (one_mul _).symm
        _ ≤ 3 / 2 * (2 : ℝ) ^ (1022 : ℤ) := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = 3 / 4 * (2 * (2 : ℝ) ^ (1022 : ℤ)) := by ring
    calc |(H : ℝ) * (2 : ℝ) ^ (43 : ℤ)| + |(R : ℝ)|
        ≤ (2 : ℝ) ^ (95 : ℤ) + (2 : ℝ) ^ (43 : ℤ) := add_le_add h1 h2
      _ ≤ (2 : ℝ) ^ (96 : ℤ) := hp1
      _ ≤ 3 / 4 * (2 : ℝ) ^ (1023 : ℤ) := hp2
      _ ≤ 3 / 4 * omegaMax := mul_le_mul_of_nonneg_left hΩ (by norm_num)
  rcases sumExact_unpack M (hwp_def ▸ hwp_fin.1) (hwp_def ▸ hwp_fin.2) with
    ⟨av, hav, bv, hbv, hav_eq, hbv_eq, hwp_hs, hwp_sum, hwp_err, _, _⟩
  rw [← hwp_def] at hwp_hs hwp_sum hwp_err
  have hav_val : av = (H : ℝ) * (2 : ℝ) ^ (43 : ℤ) := (by injection hav_eq : _ = av).symm
  have hbv_val : bv = (R : ℝ) := (by injection hbv_eq : _ = bv).symm
  have hsum_eq : (H : ℝ) * (2 : ℝ) ^ (43 : ℤ) + (R : ℝ) = (N : ℝ) := by
    have : ((H * (2 : ℤ) ^ 43 + R : ℤ) : ℝ) = (N : ℝ) := by exact_mod_cast hN_split
    push_cast at this; linarith
  have hwp_sumN : wp.1.val + wp.2.val = (N : ℝ) := by
    rw [hwp_sum, hav_val, hbv_val, hsum_eq]

  have hwp1_rn : wp.1.val = M.rn (N : ℝ) := by
    rw [hwp_hs, hav_val, hbv_val, hsum_eq]
  have hwp1_grid : OnGrid 0 wp.1.val := by
    rw [hwp1_rn]; exact (rn_onGrid_step1 M (g := 0) (by norm_num) ⟨N, by simp⟩).1
  have hwp2_grid : OnGrid 0 wp.2.val := by
    have : wp.2.val = (N : ℝ) - wp.1.val := by linarith
    rw [this]; exact onGrid_sub ⟨N, by simp⟩ hwp1_grid

  have hwp1_bd : |wp.1.val| ≤ (2 : ℝ) ^ (96 : ℤ) := by
    have hN_bd : |(N : ℝ)| ≤ (2 : ℝ) ^ (95 : ℤ) := by
      have : (|N| : ℝ) ≤ ((2 : ℤ) ^ 95 : ℝ) := by exact_mod_cast hN
      simpa [Int.cast_abs] using this
    have hle := abs_rn_add_le M hav.1 hbv.1
    rw [← hwp_hs, hav_val, hbv_val, hsum_eq] at hle
    have hu1 : u ≤ 1 := by norm_num [u]
    have hp : (2 : ℝ) ^ (96 : ℤ) = 2 * (2 : ℝ) ^ (95 : ℤ) := by
      rw [show (96 : ℤ) = 95 + 1 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
    calc |wp.1.val| ≤ (1 + u) * |(N : ℝ)| := hle
      _ ≤ 2 * (2 : ℝ) ^ (95 : ℤ) := mul_le_mul (by linarith) hN_bd (abs_nonneg _) (by norm_num)
      _ = (2 : ℝ) ^ (96 : ℤ) := hp.symm
  have hwp2_bd : |wp.2.val| ≤ (2 : ℝ) ^ (96 : ℤ) := by
    have hu1 : u ≤ 1 := by norm_num [u]
    calc |wp.2.val| ≤ u * |wp.1.val| := hwp_err
      _ ≤ 1 * (2 : ℝ) ^ (96 : ℤ) := mul_le_mul hu1 hwp1_bd (abs_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ (96 : ℤ) := one_mul _
  have hscale_exact : ∀ (a : Float64Val), a.IsFin → OnGrid 0 a.val → |a.val| ≤ (2 : ℝ) ^ (96 : ℤ) →
      (M.mul_rn a (pow2i E)).IsFin ∧ (M.mul_rn a (pow2i E)).val = a.val * (2 : ℝ) ^ E ∧
      OnGrid g (M.mul_rn a (pow2i E)).val := by
    intro a ha hag habd
    have hEpos : (0 : ℝ) < (2 : ℝ) ^ E := zpow_pos (by norm_num) E
    have hmul_hi : |a.val * (2 : ℝ) ^ E| ≤ omegaMax := by
      rw [abs_mul, abs_of_pos hEpos]
      calc |a.val| * (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (96 : ℤ) * (2 : ℝ) ^ (600 : ℤ) :=
            mul_le_mul habd (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hE2) hEpos.le (by positivity)
        _ = (2 : ℝ) ^ (696 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ omegaMax := pow_le_omegaMax (by norm_num)
    have hres_f : IsFloat64 (a.val * (2 : ℝ) ^ E) := by
      by_cases ha0 : a.val = 0
      · simpa [ha0] using isFloat64_zero
      · rcases hag with ⟨ma, hma⟩
        have hma_ne : ma ≠ 0 := fun hz => ha0 (by simp [hma, hz])
        have hma_ge : (1 : ℝ) ≤ |a.val| := by
          rw [hma, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (0 : ℤ))]
          simp only [zpow_zero, mul_one]
          exact_mod_cast Int.one_le_abs hma_ne
        have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val * (2 : ℝ) ^ E| := by
          rw [abs_mul, abs_of_pos hEpos]
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ E := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
            _ = 1 * (2 : ℝ) ^ E := (one_mul _).symm
            _ ≤ |a.val| * (2 : ℝ) ^ E := by gcongr
        exact isFloat64_mul_zpow_normal (isFloat64Val_unbounded ha) hlo hmul_hi
    have hmul := mul_rn_finite_exact M ha (by omega) (by omega) hres_f
    refine ⟨hmul.1, hmul.2, ?_⟩
    rcases hag with ⟨ma, hma⟩
    have hEgrid : OnGrid E (a.val * (2 : ℝ) ^ E) := ⟨ma, by rw [hma]; simp⟩
    rw [hmul.2]; exact onGrid_mono (by omega : g ≤ E) hEgrid
  have hE_cond : ¬ (E < -700 ∨ E > 600) := by omega
  have hp_eq : S.pair M pe r s c = (M.mul_rn wp.1 (pow2i E), M.mul_rn wp.2 (pow2i E)) := by
    unfold StoredForm.pair
    dsimp only
    rw [if_neg (show ¬ (S.exponent pe r s < -700 ∨ S.exponent pe r s > 600) from hE_cond)]
  rw [hp_eq]
  have hs1 := hscale_exact wp.1 hwp_fin.1 hwp1_grid hwp1_bd
  have hs2 := hscale_exact wp.2 hwp_fin.2 hwp2_grid hwp2_bd
  have hEpos : (0 : ℝ) < (2 : ℝ) ^ E := zpow_pos (by norm_num) E
  refine ⟨hs1.1, hs2.1, ?_, ?_, hs1.2.2, hs2.2.2⟩
  · rw [hs1.2.1, hs2.2.1, ← add_mul, hwp_sumN]
  · rw [hs1.2.1, hs2.2.1, abs_mul, abs_mul, abs_of_pos hEpos]
    nlinarith [hwp_err, hEpos]

private lemma raiseMax_spec {m v : Float64Val} (hm : m.IsFin) (hv : v.IsFin) :
    (raiseMax m v).IsFin ∧ m.val ≤ (raiseMax m v).val ∧ v.val ≤ (raiseMax m v).val := by
  unfold raiseMax
  cases hm_eq : m with
  | finite mv hmv =>
    cases hv_eq : v with
    | finite vv hvv =>
      by_cases hlt : mv < vv
      · have hflt : fLt (.finite mv hmv) (.finite vv hvv) := hlt
        rw [if_pos hflt]; exact ⟨trivial, hlt.le, le_rfl⟩
      · have hflt : ¬ fLt (.finite mv hmv) (.finite vv hvv) := hlt
        rw [if_neg hflt]; exact ⟨trivial, le_rfl, not_lt.mp hlt⟩
    | _ => simp [hv_eq, Float64Val.IsFin] at hv
  | _ => simp [hm_eq, Float64Val.IsFin] at hm

private lemma addTerm_norm1_isFin_or_posInf (M : ArithModel) (cx : Bool) (V t : PairEntry)
    (hV : ∀ c < nParts cx, (V c).1.IsFin) (ht : ∀ c < nParts cx, (t c).1.IsFin) :
    (addTerm M cx V t).2.IsFin ∨ (addTerm M cx V t).2 = .posInf := by
  have hadd_ru_ok : ∀ a b : Float64Val, (a.IsFin ∨ a = .posInf) → (b.IsFin ∨ b = .posInf) →
      (M.add_ru a b).IsFin ∨ (M.add_ru a b) = .posInf := by
    intro a b ha hb
    rw [M.add_ru_eq]
    cases a with
    | finite av hav =>
      cases b with
      | finite bv hbv =>
        simp only [ieeeAdd]; unfold roundRUVal
        by_cases h1 : |M.ru (av + bv)| ≤ omegaMax
        · left; simp [dif_pos h1, Float64Val.IsFin]
        · simp only [dif_neg h1]
          split_ifs
          · right; rfl
          · left; trivial
      | posInf => right; simp [ieeeAdd]
      | negInf => rcases hb with h | h <;> simp [Float64Val.IsFin] at h
      | nan => rcases hb with h | h <;> simp [Float64Val.IsFin] at h
    | posInf =>
      cases b with
      | finite _ _ => right; simp [ieeeAdd]
      | posInf => right; simp [ieeeAdd]
      | negInf => rcases hb with h | h <;> simp [Float64Val.IsFin] at h
      | nan => rcases hb with h | h <;> simp [Float64Val.IsFin] at h
    | negInf => rcases ha with h | h <;> simp [Float64Val.IsFin] at h
    | nan => rcases ha with h | h <;> simp [Float64Val.IsFin] at h
  unfold addTerm; dsimp only
  cases cx
  · simp only [nParts, Bool.false_eq_true, ↓reduceIte, List.range_one, List.foldl_cons, List.foldl_nil]
    have hVa := (abs_val_of_isFin (hV 0 (by simp [nParts]))).1
    have hta := (abs_val_of_isFin (ht 0 (by simp [nParts]))).1
    exact hadd_ru_ok _ _ (Or.inl trivial) (hadd_ru_ok _ _ (Or.inl hVa) (Or.inl hta))
  · simp only [nParts, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
      List.singleton_append, List.foldl_cons, List.foldl_nil]
    have hVa0 := (abs_val_of_isFin (hV 0 (by simp [nParts]))).1
    have hta0 := (abs_val_of_isFin (ht 0 (by simp [nParts]))).1
    have hVa1 := (abs_val_of_isFin (hV 1 (by simp [nParts]))).1
    have hta1 := (abs_val_of_isFin (ht 1 (by simp [nParts]))).1
    exact hadd_ru_ok _ _
      (hadd_ru_ok _ _ (Or.inl trivial) (hadd_ru_ok _ _ (Or.inl hVa0) (Or.inl hta0)))
      (hadd_ru_ok _ _ (Or.inl hVa1) (Or.inl hta1))

private lemma foldl_raiseMax_le {ls : List Float64Val} {init : Float64Val}
    (hinit : init.IsFin) (hfin : (ls.foldl raiseMax init).IsFin) :
    init.val ≤ (ls.foldl raiseMax init).val ∧
      ∀ x ∈ ls, x ≠ .posInf ∧ (x.IsFin → x.val ≤ (ls.foldl raiseMax init).val) := by
  have hpos_stick : ∀ (xs : List Float64Val), xs.foldl raiseMax .posInf = .posInf := by
    intro xs; induction xs with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.foldl_cons]
      have : raiseMax .posInf b = .posInf := by unfold raiseMax; cases b <;> simp [fLt]
      rw [this]; exact ihb
  induction ls generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    simp only [List.foldl_cons] at hfin ⊢
    have ha_ne : a ≠ .posInf := by
      intro hpos; subst hpos
      have : raiseMax init .posInf = .posInf := by
        unfold raiseMax; cases init with
        | finite _ _ => simp [fLt]
        | _ => simp [Float64Val.IsFin] at hinit
      rw [this, hpos_stick] at hfin
      simp [Float64Val.IsFin] at hfin
    have hstep_fin : (raiseMax init a).IsFin := by
      unfold raiseMax
      cases init with
      | finite mv hmv =>
        cases a with
        | finite vv hvv =>
          by_cases hlt : fLt (.finite mv hmv) (.finite vv hvv)
          · rw [if_pos hlt]; exact trivial
          · rw [if_neg hlt]; exact trivial
        | posInf => exact absurd rfl ha_ne
        | negInf => simp [fLt, Float64Val.IsFin]
        | nan => simp [fLt, Float64Val.IsFin]
      | _ => simp [Float64Val.IsFin] at hinit
    have hstep_ge : init.val ≤ (raiseMax init a).val := by
      cases a with
      | finite vv hvv => exact (raiseMax_spec hinit (show (Float64Val.finite vv hvv).IsFin from trivial)).2.1
      | posInf => exact absurd rfl ha_ne
      | negInf =>
        cases init with
        | finite _ _ => simp [raiseMax, fLt]
        | _ => simp [Float64Val.IsFin] at hinit
      | nan =>
        cases init with
        | finite _ _ => simp [raiseMax, fLt]
        | _ => simp [Float64Val.IsFin] at hinit
    have hrest := ih hstep_fin hfin
    refine ⟨hstep_ge.trans hrest.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨ha_ne, fun ha => (raiseMax_spec hinit ha).2.2.trans hrest.1⟩
    · exact hrest.2 x hmem

private lemma addTerm_norm1_bounds (M : ArithModel) (cx : Bool) (V t : PairEntry)
    (hV : ∀ c < nParts cx, (V c).1.IsFin) (ht : ∀ c < nParts cx, (t c).1.IsFin)
    (hnrm : (addTerm M cx V t).2.IsFin) :
    ∑ c ∈ Finset.range (nParts cx), (|(V c).1.val| + |(t c).1.val|) ≤ (addTerm M cx V t).2.val := by
  unfold addTerm; dsimp only
  cases cx
  · simp only [nParts, Bool.false_eq_true, ↓reduceIte, List.range_one, List.foldl_cons,
      List.foldl_nil, Finset.range_one, Finset.sum_singleton] at hnrm ⊢
    have hVa := abs_val_of_isFin (hV 0 (by simp [nParts]))
    have hta := abs_val_of_isFin (ht 0 (by simp [nParts]))
    have h1_in := add_ru_isFin_inputs M hnrm
    have hsum1 := add_ru_ge M (show float64Zero.IsFin from trivial) h1_in.2 hnrm
    have hsum2 := add_ru_ge M hVa.1 hta.1 h1_in.2
    have h0 : float64Zero.val = 0 := rfl
    linarith [hVa.2, hta.2]
  · simp only [nParts, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
      List.singleton_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add] at hnrm ⊢
    have hVa0 := abs_val_of_isFin (hV 0 (by simp [nParts]))
    have hta0 := abs_val_of_isFin (ht 0 (by simp [nParts]))
    have hVa1 := abs_val_of_isFin (hV 1 (by simp [nParts]))
    have hta1 := abs_val_of_isFin (ht 1 (by simp [nParts]))
    have h_outer := add_ru_isFin_inputs M hnrm
    have h_mid := add_ru_isFin_inputs M h_outer.1
    have hge_outer := add_ru_ge M h_outer.1 h_outer.2 hnrm
    have hge_mid := add_ru_ge M (show float64Zero.IsFin from trivial) h_mid.2 h_outer.1
    have hge0 := add_ru_ge M hVa0.1 hta0.1 h_mid.2
    have hge1 := add_ru_ge M hVa1.1 hta1.1 h_outer.2
    have h0 : float64Zero.val = 0 := rfl
    linarith [hVa0.2, hta0.2, hVa1.2, hta1.2]

private lemma foldl_addTerm_complex_err (M : ArithModel) (cx : Bool) (g : ℤ) (a_max : ℝ)
    (hg : -1074 ≤ g) (hg_hi : g ≤ -700) (ha_le : a_max ≤ omegaMax / 2)
    (ts : List PairEntry)
    (hts_ok : ∀ t ∈ ts, ∀ c < nParts cx,
      (t c).1.IsFin ∧ (t c).2.IsFin ∧ OnGrid g (t c).1.val ∧ OnGrid g (t c).2.val ∧
      |(t c).2.val| ≤ u * |(t c).1.val| + (2 : ℝ) ^ g)
    (hns_bd : ∀ nrm ∈ (ts.foldl (fun st t =>
      ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (zeroEntry, [])).2,
      nrm ≠ .posInf ∧ (nrm.IsFin → nrm.val ≤ a_max)) :
    let res := ts.foldl (fun st t =>
      ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (zeroEntry, [])
    ‖entryValue cx res.1 - (ts.map (entryValue cx)).sum‖ ≤
      3 * u ^ 2 * (1 + 4 * u) * (ts.length : ℝ) * a_max := by

  suffices hsum : ∀ (st0 : PairEntry)
      (hst0 : ∀ c < nParts cx, (st0 c).1.IsFin ∧ (st0 c).2.IsFin ∧
        OnGrid g (st0 c).1.val ∧ OnGrid g (st0 c).2.val ∧ |(st0 c).2.val| ≤ u * |(st0 c).1.val|)
      (hbd : ∀ nrm ∈ (ts.foldl (fun st t =>
        ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (st0, [])).2,
        nrm ≠ .posInf ∧ (nrm.IsFin → nrm.val ≤ a_max)),
      let res := ts.foldl (fun st t =>
        ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (st0, [])
      ∑ c ∈ Finset.range (nParts cx),
        |(res.1 c).1.val + (res.1 c).2.val -
          ((st0 c).1.val + (st0 c).2.val + (ts.map fun t => (t c).1.val + (t c).2.val).sum)| ≤
        3 * u ^ 2 * (1 + 4 * u) * (ts.length : ℝ) * a_max by
    have h0 := hsum zeroEntry (fun c _ => ⟨trivial, trivial, ⟨0, by change (0 : ℝ) = _; simp⟩,
      ⟨0, by change (0 : ℝ) = _; simp⟩, by change |(0 : ℝ)| ≤ u * |(0 : ℝ)|; simp⟩) hns_bd
    have hnorm_le : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z => Complex.norm_le_abs_re_add_abs_im z
    have hre_sum : ∀ ys : List PairEntry,
        (ys.map (entryValue cx)).sum.re = (ys.map fun t => (t 0).1.val + (t 0).2.val).sum := by
      intro ys; induction ys with
      | nil => simp
      | cons t r ihr => simp [entryValue, ihr]
    have him_sum : ∀ ys : List PairEntry,
        (ys.map (entryValue cx)).sum.im =
        if cx then (ys.map fun t => (t 1).1.val + (t 1).2.val).sum else 0 := by
      intro ys; cases cx
      · induction ys with
        | nil => simp
        | cons t r ihr => simp [entryValue, ihr]
      · induction ys with
        | nil => simp
        | cons t r ihr => simp [entryValue, ihr]
    have hdiff_le : ‖entryValue cx (ts.foldl (fun st t =>
        ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (zeroEntry, [])).1 -
        (ts.map (entryValue cx)).sum‖ ≤
        ∑ c ∈ Finset.range (nParts cx),
          |((ts.foldl (fun st t =>
            ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (zeroEntry, [])).1 c).1.val +
          ((ts.foldl (fun st t =>
            ((addTerm M cx st.1 t).1, st.2 ++ [(addTerm M cx st.1 t).2])) (zeroEntry, [])).1 c).2.val -
          ((zeroEntry c).1.val + (zeroEntry c).2.val + (ts.map fun t => (t c).1.val + (t c).2.val).sum)| := by
      refine (hnorm_le _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im, entryValue, hre_sum ts, him_sum ts, zeroEntry, float64Zero,
        Float64Val.val, add_zero, zero_add]
      cases cx
      · simp [nParts]
      · simp [nParts, Finset.sum_range_succ]
    exact hdiff_le.trans h0
  clear hns_bd
  induction ts with
  | nil =>
    intro st0 _ _; simp
  | cons t rest ih =>
    intro st0 hst0 hbd
    have hfold_acc : ∀ (xs : List PairEntry) (p : PairEntry) (l₁ l₂ : List Float64Val),
        (xs.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (p, l₁ ++ l₂)).2 =
        l₁ ++ (xs.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (p, l₂)).2 ∧
        (xs.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (p, l₁ ++ l₂)).1 =
        (xs.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (p, l₂)).1 := by
      intro xs; induction xs with
      | nil => intro p l₁ l₂; simp
      | cons x xs ihx =>
        intro p l₁ l₂
        simp only [List.foldl_cons, List.append_assoc]
        exact ihx (addTerm M cx p x).1 l₁ (l₂ ++ [(addTerm M cx p x).2])
    set st1 := (addTerm M cx st0 t).1
    have hhead_mem : (addTerm M cx st0 t).2 ∈
        ((t :: rest).foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st0, [])).2 := by
      simp only [List.foldl_cons, List.nil_append]
      have := (hfold_acc rest st1 [(addTerm M cx st0 t).2] []).1
      simp only [List.append_nil] at this; rw [this]; simp
    have hhead_bd := hbd _ hhead_mem
    have hhead_fin : (addTerm M cx st0 t).2.IsFin :=
      (addTerm_norm1_isFin_or_posInf M cx st0 t (fun c hc => (hst0 c hc).1)
        (fun c hc => (hts_ok t (by simp) c hc).1)).resolve_right hhead_bd.1
    have hhead_le : (addTerm M cx st0 t).2.val ≤ a_max := hhead_bd.2 hhead_fin
    have hnorm_ge := addTerm_norm1_bounds M cx st0 t (fun c hc => (hst0 c hc).1)
      (fun c hc => (hts_ok t (by simp) c hc).1) hhead_fin
    have hrest_bd : ∀ nrm ∈ (rest.foldl (fun st x =>
        ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st1, [])).2,
        nrm ≠ .posInf ∧ (nrm.IsFin → nrm.val ≤ a_max) := by
      intro nrm hnrm; apply hbd
      simp only [List.foldl_cons, List.nil_append]
      have := (hfold_acc rest st1 [(addTerm M cx st0 t).2] []).1
      simp only [List.append_nil] at this; rw [this]; exact List.mem_append_right _ hnrm
    have hstep_c : ∀ c < nParts cx,
        (st1 c).1.IsFin ∧ (st1 c).2.IsFin ∧
        OnGrid g (st1 c).1.val ∧ OnGrid g (st1 c).2.val ∧
        |(st1 c).2.val| ≤ u * |(st1 c).1.val| ∧
        |(st1 c).1.val + (st1 c).2.val -
          ((st0 c).1.val + (st0 c).2.val + ((t c).1.val + (t c).2.val))| ≤
          3 * u ^ 2 * (1 + 4 * u) * (|(st0 c).1.val| + |(t c).1.val|) := by
      intro c hc
      have hV := hst0 c hc
      have ht := hts_ok t (by simp) c hc
      have hT_le : |(st0 c).1.val| + |(t c).1.val| ≤ a_max := by
        have hsingle : |(st0 c).1.val| + |(t c).1.val| ≤
            ∑ c' ∈ Finset.range (nParts cx), (|(st0 c').1.val| + |(t c').1.val|) :=
          Finset.single_le_sum (f := fun c' => |(st0 c').1.val| + |(t c').1.val|)
            (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_range.mpr hc)
        linarith
      have h170 := rnd_170_and_grid M hg hg_hi hV.1 hV.2.1 ht.1 ht.2.1
        hV.2.2.1 hV.2.2.2.1 ht.2.2.1 ht.2.2.2.1 hV.2.2.2.2 ht.2.2.2.2 (hT_le.trans ha_le)
      refine ⟨h170.1, h170.2.1, h170.2.2.1, h170.2.2.2.1, h170.2.2.2.2.2, ?_⟩
      simpa [st1, addTerm, add_assoc] using h170.2.2.2.2.1
    have hstep_sum : ∑ c ∈ Finset.range (nParts cx),
        |(st1 c).1.val + (st1 c).2.val - ((st0 c).1.val + (st0 c).2.val + ((t c).1.val + (t c).2.val))| ≤
        3 * u ^ 2 * (1 + 4 * u) * a_max := by
      calc ∑ c ∈ Finset.range (nParts cx),
            |(st1 c).1.val + (st1 c).2.val - ((st0 c).1.val + (st0 c).2.val + ((t c).1.val + (t c).2.val))|
          ≤ ∑ c ∈ Finset.range (nParts cx), 3 * u ^ 2 * (1 + 4 * u) * (|(st0 c).1.val| + |(t c).1.val|) :=
            Finset.sum_le_sum fun c hc => (hstep_c c (Finset.mem_range.mp hc)).2.2.2.2.2
        _ = 3 * u ^ 2 * (1 + 4 * u) * ∑ c ∈ Finset.range (nParts cx), (|(st0 c).1.val| + |(t c).1.val|) := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * u ^ 2 * (1 + 4 * u) * a_max :=
            mul_le_mul_of_nonneg_left (hnorm_ge.trans hhead_le) (by norm_num [u])
    have hih := ih (fun t' ht' => hts_ok t' (List.mem_cons_of_mem _ ht')) st1
      (fun c hc => ⟨(hstep_c c hc).1, (hstep_c c hc).2.1, (hstep_c c hc).2.2.1,
        (hstep_c c hc).2.2.2.1, (hstep_c c hc).2.2.2.2.1⟩) hrest_bd
    have hres_eq : ((t :: rest).foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st0, [])).1 =
        (rest.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st1, [])).1 := by
      simp only [List.foldl_cons, List.nil_append]
      have := (hfold_acc rest st1 [(addTerm M cx st0 t).2] []).2
      simpa using this
    dsimp only; rw [hres_eq]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htri_sum : ∑ c ∈ Finset.range (nParts cx),
        |((rest.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st1, [])).1 c).1.val +
          ((rest.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st1, [])).1 c).2.val -
          ((st0 c).1.val + (st0 c).2.val + (((t c).1.val + (t c).2.val) + (rest.map fun x => (x c).1.val + (x c).2.val).sum))| ≤
      ∑ c ∈ Finset.range (nParts cx),
        |((rest.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st1, [])).1 c).1.val +
          ((rest.foldl (fun st x => ((addTerm M cx st.1 x).1, st.2 ++ [(addTerm M cx st.1 x).2])) (st1, [])).1 c).2.val -
          ((st1 c).1.val + (st1 c).2.val + (rest.map fun x => (x c).1.val + (x c).2.val).sum)| +
      ∑ c ∈ Finset.range (nParts cx),
        |(st1 c).1.val + (st1 c).2.val - ((st0 c).1.val + (st0 c).2.val + ((t c).1.val + (t c).2.val))| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      have hring : ∀ a b c : ℝ, a - c = (a - b) + (b - c) := fun _ _ _ => by ring
      rw [hring _ ((st1 c).1.val + (st1 c).2.val + (rest.map fun x => (x c).1.val + (x c).2.val).sum) _]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ = _ := by congr 2; ring
    linarith [htri_sum, hih, hstep_sum]

private lemma part_terms_length_and_sum (M : ArithModel) (cx : Bool) (n : ℕ) (pe : ℕ → ℤ)
    (p : FrontPart) (hp_ok : PartsOK cx n [p]) (hp_nr : PartsNoReport M cx [p] pe)
    (i j : ℕ) (hji : j ≤ i) (hin : i < n) (g : ℤ) (hg : g = max (-pe i - pe j) 0 - 1074)
    (hg_hi : g ≤ -700) :
    (p.terms M pe i j).length ≤ 1 ∧
    (∀ t ∈ p.terms M pe i j, ∀ c < nParts cx,
      (t c).1.IsFin ∧ (t c).2.IsFin ∧ OnGrid g (t c).1.val ∧ OnGrid g (t c).2.val ∧
      |(t c).2.val| ≤ u * |(t c).1.val| + (2 : ℝ) ^ g) ∧
    ((p.terms M pe i j).map (entryValue cx)).sum =
      ∑ r ∈ Finset.range p.size, ∑ s ∈ Finset.range p.size,
        if p.place r = i ∧ p.place s = j then
          p.herm cx r s * (((2 : ℝ) ^ (p.expo r - pe i) * (2 : ℝ) ^ (p.expo s - pe j) : ℝ) : ℂ)
        else 0 := by
  have hok := hp_ok p (by simp)
  have hnr := hp_nr p (by simp)
  cases p with
  | leaf B =>
    rcases hok with ⟨hpl_lt, hpl_inj⟩
    let pairs := ((List.range B.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).filter
      fun rs => max (B.place rs.1) (B.place rs.2) = i ∧ min (B.place rs.1) (B.place rs.2) = j
    have hmem_pairs : ∀ rs, rs ∈ pairs ↔
        rs.1 < B.m ∧ rs.2 ≤ rs.1 ∧ max (B.place rs.1) (B.place rs.2) = i ∧ min (B.place rs.1) (B.place rs.2) = j := by
      intro rs
      simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨r, hr, s, hs, rfl⟩, hmax, hmin⟩; exact ⟨hr, Nat.lt_succ_iff.mp hs, hmax, hmin⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨rs.1, h1, rs.2, Nat.lt_succ_of_le h2, rfl⟩, h3, h4⟩
    have hpair_eq : ∀ a ∈ pairs, ∀ b ∈ pairs, a = b := by
      intro a ha b hb
      rcases (hmem_pairs a).mp ha with ⟨ha1, ha2, hmax_a, hmin_a⟩
      rcases (hmem_pairs b).mp hb with ⟨hb1, hb2, hmax_b, hmin_b⟩
      have ha2' : a.2 < B.m := lt_of_le_of_lt ha2 ha1
      have hb2' : b.2 < B.m := lt_of_le_of_lt hb2 hb1
      have hset_a : (B.place a.1 = i ∧ B.place a.2 = j) ∨ (B.place a.1 = j ∧ B.place a.2 = i) := by
        rcases max_choice (B.place a.1) (B.place a.2) with h | h
        · left; refine ⟨h ▸ hmax_a, ?_⟩
          have : B.place a.2 ≤ B.place a.1 := max_eq_left_iff.mp h
          rwa [min_eq_right this] at hmin_a
        · right; refine ⟨?_, h ▸ hmax_a⟩
          have : B.place a.1 ≤ B.place a.2 := max_eq_right_iff.mp h
          rwa [min_eq_left this] at hmin_a
      have hset_b : (B.place b.1 = i ∧ B.place b.2 = j) ∨ (B.place b.1 = j ∧ B.place b.2 = i) := by
        rcases max_choice (B.place b.1) (B.place b.2) with h | h
        · left; refine ⟨h ▸ hmax_b, ?_⟩
          have : B.place b.2 ≤ B.place b.1 := max_eq_left_iff.mp h
          rwa [min_eq_right this] at hmin_b
        · right; refine ⟨?_, h ▸ hmax_b⟩
          have : B.place b.1 ≤ B.place b.2 := max_eq_right_iff.mp h
          rwa [min_eq_left this] at hmin_b
      rcases hset_a with ⟨ha_i, ha_j⟩ | ⟨ha_j, ha_i⟩ <;> rcases hset_b with ⟨hb_i, hb_j⟩ | ⟨hb_j, hb_i⟩
      · exact Prod.ext (hpl_inj _ ha1 _ hb1 (ha_i.trans hb_i.symm)) (hpl_inj _ ha2' _ hb2' (ha_j.trans hb_j.symm))
      · have h1 := hpl_inj _ ha1 _ hb2' (ha_i.trans hb_i.symm)
        have h2 := hpl_inj _ ha2' _ hb1 (ha_j.trans hb_j.symm)
        exact Prod.ext (by omega) (by omega)
      · have h1 := hpl_inj _ ha1 _ hb2' (ha_j.trans hb_j.symm)
        have h2 := hpl_inj _ ha2' _ hb1 (ha_i.trans hb_i.symm)
        exact Prod.ext (by omega) (by omega)
      · exact Prod.ext (hpl_inj _ ha1 _ hb1 (ha_j.trans hb_j.symm)) (hpl_inj _ ha2' _ hb2' (ha_i.trans hb_i.symm))
    have hnodup_tri : ∀ m : ℕ, ((List.range m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).Nodup := by
      intro m; induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine List.nodup_append.mpr ⟨ih, List.nodup_range.map (fun s₁ s₂ h => by injection h), ?_⟩
        intro rs1 h1 rs2 h2 heq
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h1 h2
        rcases h1 with ⟨r, hr, s, _, rfl⟩
        rcases h2 with ⟨s', _, rfl⟩
        have : r = k := (Prod.mk.inj heq).1
        omega
    have hnodup : pairs.Nodup := List.Nodup.filter _ (hnodup_tri _)
    have hlen_p : pairs.length ≤ 1 := by
      cases hp : pairs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b bs =>
          have hab := hpair_eq a (by simp [hp]) b (by simp [hp])
          rw [hp] at hnodup
          simp [hab] at hnodup
    have hterms_eq : (FrontPart.leaf B).terms M pe i j = pairs.map fun rs c => B.pair M pe rs.1 rs.2 c := rfl
    refine ⟨by rw [hterms_eq, List.length_map]; exact hlen_p, ?_, ?_⟩
    · intro t ht c hc
      rw [hterms_eq, List.mem_map] at ht
      rcases ht with ⟨rs, hrs, rfl⟩
      rcases (hmem_pairs rs).mp hrs with ⟨hr, hs, hmax, hmin⟩
      have hE_eq : B.exponent pe rs.1 rs.2 = -pe i - pe j := by
        unfold LeafBlock.exponent
        rcases max_choice (B.place rs.1) (B.place rs.2) with h | h
        · have hle : B.place rs.2 ≤ B.place rs.1 := max_eq_left_iff.mp h
          have hi_eq : B.place rs.1 = i := h.symm.trans hmax
          have hj_eq : B.place rs.2 = j := (min_eq_right hle).symm.trans hmin
          rw [hi_eq, hj_eq]; ring
        · have hle : B.place rs.1 ≤ B.place rs.2 := max_eq_right_iff.mp h
          have hi_eq : B.place rs.2 = i := h.symm.trans hmax
          have hj_eq : B.place rs.1 = j := (min_eq_left hle).symm.trans hmin
          rw [hi_eq, hj_eq]; ring
      have hspec := leafBlock_pair_spec M B pe rs.1 rs.2 c (hnr rs.1 hr rs.2 hs c hc)
      dsimp only at hspec
      rw [hE_eq, ← hg] at hspec
      exact ⟨hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1,
        hspec.2.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2.1⟩
    · rw [hterms_eq, List.map_map]
      simp only [FrontPart.size, FrontPart.place, FrontPart.expo]
      have hpow_eq : (2 : ℝ) ^ (0 - pe i) * (2 : ℝ) ^ (0 - pe j) = (2 : ℝ) ^ (-pe i - pe j) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      have hterm_val : ∀ rs ∈ pairs,
          entryValue cx (fun c => B.pair M pe rs.1 rs.2 c) =
          (if B.place rs.1 = i ∧ B.place rs.2 = j then (FrontPart.leaf B).herm cx rs.1 rs.2
           else (FrontPart.leaf B).herm cx rs.2 rs.1) *
            (((2 : ℝ) ^ (-pe i - pe j) : ℝ) : ℂ) := by
        intro rs hrs
        rcases (hmem_pairs rs).mp hrs with ⟨hr, hs, hmax, hmin⟩
        have hE_eq : B.exponent pe rs.1 rs.2 = -pe i - pe j := by
          unfold LeafBlock.exponent
          rcases max_choice (B.place rs.1) (B.place rs.2) with h | h
          · have hle : B.place rs.2 ≤ B.place rs.1 := max_eq_left_iff.mp h
            have hi_eq : B.place rs.1 = i := h.symm.trans hmax
            have hj_eq : B.place rs.2 = j := (min_eq_right hle).symm.trans hmin
            rw [hi_eq, hj_eq]; ring
          · have hle : B.place rs.1 ≤ B.place rs.2 := max_eq_right_iff.mp h
            have hi_eq : B.place rs.2 = i := h.symm.trans hmax
            have hj_eq : B.place rs.1 = j := (min_eq_left hle).symm.trans hmin
            rw [hi_eq, hj_eq]; ring
        have h0 := leafBlock_pair_spec M B pe rs.1 rs.2 0 (hnr rs.1 hr rs.2 hs 0 (by cases cx <;> simp [nParts]))
        dsimp only at h0
        have hre_val : (B.pair M pe rs.1 rs.2 0).1.val + (B.pair M pe rs.1 rs.2 0).2.val =
            ((B.hi rs.1 rs.2 0).val + (match B.lo with | none => 0 | some l => (l rs.1 rs.2 0).val)) *
              (2 : ℝ) ^ (-pe i - pe j) := by
          rw [h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1, hE_eq]
          cases B.lo <;> simp [float64Zero, Float64Val.val] <;> ring
        have hnle_of_not : ¬ (B.place rs.1 = i ∧ B.place rs.2 = j) → ¬ rs.1 ≤ rs.2 := by
          intro hij hle
          have heq : rs.1 = rs.2 := le_antisymm hle hs
          apply hij
          rw [heq] at hmax hmin
          exact ⟨by rw [heq]; simpa using hmax, by simpa using hmin⟩
        have hmk_re : ∀ x y z : ℝ, (({ re := x, im := y } : ℂ) * (z : ℂ)).re = x * z := fun x y z => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        have hmk_im : ∀ x y z : ℝ, (({ re := x, im := y } : ℂ) * (z : ℂ)).im = y * z := fun x y z => by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        apply Complex.ext
        · split_ifs with hij
          · cases cx <;> (simp only [entryValue, FrontPart.herm, hs, ↓reduceIte, FrontPart.value, hre_val,
              Bool.false_eq_true, hmk_re]; rfl)
          · have hnle := hnle_of_not hij
            cases cx <;> (simp only [entryValue, FrontPart.herm, hnle, ↓reduceIte, FrontPart.value, hre_val,
              Bool.false_eq_true, Complex.conj_re, hmk_re]; rfl)
        · cases cx
          · split_ifs with hij
            · simp only [entryValue, FrontPart.herm, hs, ↓reduceIte, FrontPart.value,
                Bool.false_eq_true, hmk_im, zero_mul]
            · have hnle := hnle_of_not hij
              simp only [entryValue, FrontPart.herm, hnle, ↓reduceIte, FrontPart.value,
                Bool.false_eq_true, Complex.conj_im, neg_zero, hmk_im, zero_mul]
          · have h1 := leafBlock_pair_spec M B pe rs.1 rs.2 1 (hnr rs.1 hr rs.2 hs 1 (by simp [nParts]))
            dsimp only at h1
            by_cases hij : B.place rs.1 = i ∧ B.place rs.2 = j
            · have hnlt : ¬ B.place rs.1 < B.place rs.2 := by omega
              have him_val : (B.pair M pe rs.1 rs.2 1).1.val + (B.pair M pe rs.1 rs.2 1).2.val =
                  ((B.hi rs.1 rs.2 1).val + (match B.lo with | none => 0 | some l => (l rs.1 rs.2 1).val)) *
                    (2 : ℝ) ^ (-pe i - pe j) := by
                rw [h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, hE_eq, if_neg (by tauto)]
                cases B.lo <;> simp [float64Zero, Float64Val.val] <;> ring
              simp only [hij, and_self, ↓reduceIte, entryValue, FrontPart.herm, hs, FrontPart.value, him_val,
                hmk_im]
              rfl
            · have hlt_pl : B.place rs.1 < B.place rs.2 := by
                rcases max_choice (B.place rs.1) (B.place rs.2) with h | h
                · have hle : B.place rs.2 ≤ B.place rs.1 := max_eq_left_iff.mp h
                  exfalso; apply hij; exact ⟨h.symm.trans hmax, (min_eq_right hle).symm.trans hmin⟩
                · have hle : B.place rs.1 ≤ B.place rs.2 := max_eq_right_iff.mp h
                  have h1' : B.place rs.2 = i := h.symm.trans hmax
                  have h2' : B.place rs.1 = j := (min_eq_left hle).symm.trans hmin
                  by_contra hnl
                  exact hij ⟨by omega, by omega⟩
              have hnle := hnle_of_not hij
              have him_val : (B.pair M pe rs.1 rs.2 1).1.val + (B.pair M pe rs.1 rs.2 1).2.val =
                  -(((B.hi rs.1 rs.2 1).val + (match B.lo with | none => 0 | some l => (l rs.1 rs.2 1).val)) *
                    (2 : ℝ) ^ (-pe i - pe j)) := by
                rw [h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, hE_eq, if_pos ⟨rfl, hlt_pl⟩]
                cases B.lo <;> simp [float64Zero, Float64Val.val] <;> ring
              simp only [hij, ↓reduceIte, entryValue, FrontPart.herm, hnle, FrontPart.value, him_val,
                Complex.conj_im, hmk_im]
              cases B.lo <;> ring
      simp_rw [hpow_eq]
      cases hp : pairs with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        symm
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        split_ifs with hij
        · exfalso
          have hmem : (if s ≤ r then (r, s) else (s, r)) ∈ pairs := by
            rw [hmem_pairs]; split_ifs with hsr
            · exact ⟨Finset.mem_range.mp hr, hsr, by simp [hij.1, hij.2, hji], by simp [hij.1, hij.2, hji]⟩
            · exact ⟨Finset.mem_range.mp hs, by omega, by simp [hij.1, hij.2, hji], by simp [hij.1, hij.2, hji]⟩
          simp [hp] at hmem
        · rfl
      | cons a rest =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b bs => linarith [hlen_p, show pairs.length = bs.length + 2 by simp [hp]]
        subst hrest_nil
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_apply]
        have ha_mem : a ∈ pairs := by simp [hp]
        rw [hterm_val a ha_mem]
        rcases (hmem_pairs a).mp ha_mem with ⟨ha1, ha2, hmax_a, hmin_a⟩
        have huniq : ∀ r s, r < B.m → s < B.m → B.place r = i → B.place s = j →
            (B.place a.1 = i ∧ B.place a.2 = j ∧ r = a.1 ∧ s = a.2) ∨
            (¬ (B.place a.1 = i ∧ B.place a.2 = j) ∧ r = a.2 ∧ s = a.1) := by
          intro r s hr hs hri hsj
          by_cases h1 : B.place a.1 = i ∧ B.place a.2 = j
          · left
            exact ⟨h1.1, h1.2, hpl_inj r hr a.1 ha1 (hri.trans h1.1.symm),
              hpl_inj s hs a.2 (lt_of_le_of_lt ha2 ha1) (hsj.trans h1.2.symm)⟩
          · right
            have hsw : B.place a.2 = i ∧ B.place a.1 = j := by
              rcases max_choice (B.place a.1) (B.place a.2) with h | h
              · have hle : B.place a.2 ≤ B.place a.1 := max_eq_left_iff.mp h
                exact False.elim (h1 ⟨h.symm.trans hmax_a, (min_eq_right hle).symm.trans hmin_a⟩)
              · have hle : B.place a.1 ≤ B.place a.2 := max_eq_right_iff.mp h
                exact ⟨h.symm.trans hmax_a, (min_eq_left hle).symm.trans hmin_a⟩
            exact ⟨h1, hpl_inj r hr a.2 (lt_of_le_of_lt ha2 ha1) (hri.trans hsw.1.symm),
              hpl_inj s hs a.1 ha1 (hsj.trans hsw.2.symm)⟩
        by_cases h1 : B.place a.1 = i ∧ B.place a.2 = j
        · rw [if_pos h1]; symm
          rw [Finset.sum_eq_single a.1]
          · rw [Finset.sum_eq_single a.2]
            · simp [h1]
            · intro s hs hne; split_ifs with hij
              · rcases huniq a.1 s ha1 (Finset.mem_range.mp hs) hij.1 hij.2 with ⟨_, _, _, h2⟩ | ⟨hn, _, _⟩
                · exact absurd h2 hne
                · exact absurd h1 hn
              · rfl
            · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_le_of_lt ha2 ha1)) hnot
          · intro r hr hne; refine Finset.sum_eq_zero fun s hs => ?_
            split_ifs with hij
            · rcases huniq r s (Finset.mem_range.mp hr) (Finset.mem_range.mp hs) hij.1 hij.2 with ⟨_, _, h2, _⟩ | ⟨hn, _, _⟩
              · exact absurd h2 hne
              · exact absurd h1 hn
            · rfl
          · intro hnot; exact absurd (Finset.mem_range.mpr ha1) hnot
        · rw [if_neg h1]; symm
          have hsw : B.place a.2 = i ∧ B.place a.1 = j := by
            rcases max_choice (B.place a.1) (B.place a.2) with h | h
            · have hle : B.place a.2 ≤ B.place a.1 := max_eq_left_iff.mp h
              exact False.elim (h1 ⟨h ▸ hmax_a, (min_eq_right hle) ▸ hmin_a⟩)
            · have hle : B.place a.1 ≤ B.place a.2 := max_eq_right_iff.mp h
              exact ⟨h ▸ hmax_a, (min_eq_left hle) ▸ hmin_a⟩
          rw [Finset.sum_eq_single a.2]
          · rw [Finset.sum_eq_single a.1]
            · simp [hsw]
            · intro s hs hne; split_ifs with hij
              · rcases huniq a.2 s (lt_of_le_of_lt ha2 ha1) (Finset.mem_range.mp hs) hij.1 hij.2 with ⟨h2, h3, _, _⟩ | ⟨_, _, h2⟩
                · exact absurd ⟨h2, h3⟩ h1
                · exact absurd h2 hne
              · rfl
            · intro hnot; exact absurd (Finset.mem_range.mpr ha1) hnot
          · intro r hr hne; refine Finset.sum_eq_zero fun s hs => ?_
            split_ifs with hij
            · rcases huniq r s (Finset.mem_range.mp hr) (Finset.mem_range.mp hs) hij.1 hij.2 with ⟨h2, h3, _, _⟩ | ⟨_, h2, _⟩
              · exact absurd ⟨h2, h3⟩ h1
              · exact absurd h2 hne
            · rfl
          · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_le_of_lt ha2 ha1)) hnot
  | form S =>
    rcases hok with ⟨hpl_lt, hpl_mono, hN_bd, hdiag, _⟩
    have hpl_inj : ∀ r < S.m, ∀ s < S.m, S.place r = S.place s → r = s := by
      intro r hr s hs heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hpl_mono s hs r h; omega
      · have := hpl_mono r hr s h; omega
    let pairs := ((List.range S.m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).filter
      fun rs => S.place rs.1 = i ∧ S.place rs.2 = j
    have hmem_pairs : ∀ rs, rs ∈ pairs ↔
        rs.1 < S.m ∧ rs.2 ≤ rs.1 ∧ S.place rs.1 = i ∧ S.place rs.2 = j := by
      intro rs
      simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨r, hr, s, hs, rfl⟩, h1, h2⟩; exact ⟨hr, Nat.lt_succ_iff.mp hs, h1, h2⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨rs.1, h1, rs.2, Nat.lt_succ_of_le h2, rfl⟩, h3, h4⟩
    have hnodup_tri : ∀ m : ℕ, ((List.range m).flatMap fun r => (List.range (r + 1)).map fun s => (r, s)).Nodup := by
      intro m; induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        refine List.nodup_append.mpr ⟨ih, List.nodup_range.map (fun s₁ s₂ h => by injection h), ?_⟩
        intro rs1 h1 rs2 h2 heq
        simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h1 h2
        rcases h1 with ⟨r, hr, s, _, rfl⟩
        rcases h2 with ⟨s', _, rfl⟩
        have : r = k := (Prod.mk.inj heq).1
        omega
    have hnodup : pairs.Nodup := List.Nodup.filter _ (hnodup_tri _)
    have hpair_eq : ∀ a ∈ pairs, ∀ b ∈ pairs, a = b := by
      intro a ha b hb
      rcases (hmem_pairs a).mp ha with ⟨ha1, ha2, ha_i, ha_j⟩
      rcases (hmem_pairs b).mp hb with ⟨hb1, hb2, hb_i, hb_j⟩
      exact Prod.ext (hpl_inj _ ha1 _ hb1 (ha_i.trans hb_i.symm))
        (hpl_inj _ (lt_of_le_of_lt ha2 ha1) _ (lt_of_le_of_lt hb2 hb1) (ha_j.trans hb_j.symm))
    have hlen_p : pairs.length ≤ 1 := by
      cases hp : pairs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b bs =>
          have hab := hpair_eq a (by simp [hp]) b (by simp [hp])
          rw [hp] at hnodup; simp [hab] at hnodup
    have hterms_eq : (FrontPart.form S).terms M pe i j = pairs.map fun rs c => S.pair M pe rs.1 rs.2 c := rfl
    refine ⟨by rw [hterms_eq, List.length_map]; exact hlen_p, ?_, ?_⟩
    · intro t ht c hc
      rw [hterms_eq, List.mem_map] at ht
      rcases ht with ⟨rs, hrs, rfl⟩
      rcases (hmem_pairs rs).mp hrs with ⟨hr, hs, _, _⟩
      have hE := hnr rs.1 rs.2 hs hr
      have hspec := storedForm_pair_spec M S pe rs.1 rs.2 c hE.1 hE.2 (hN_bd rs.1 hr rs.2 hs c hc) g hg_hi
      refine ⟨hspec.1, hspec.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2, ?_⟩
      linarith [hspec.2.2.2.1, zpow_pos (by norm_num : (0 : ℝ) < 2) g]
    · rw [hterms_eq, List.map_map]
      simp only [FrontPart.size, FrontPart.place, FrontPart.expo]
      have hterm_val : ∀ rs ∈ pairs,
          entryValue cx (fun c => S.pair M pe rs.1 rs.2 c) =
          (FrontPart.form S).herm cx rs.1 rs.2 *
            (((2 : ℝ) ^ (S.expo rs.1 - pe i) * (2 : ℝ) ^ (S.expo rs.2 - pe j) : ℝ) : ℂ) := by
        intro rs hrs
        rcases (hmem_pairs rs).mp hrs with ⟨hr, hs, hri, hsj⟩
        have hE := hnr rs.1 rs.2 hs hr
        have hE_eq : S.exponent pe rs.1 rs.2 = (S.expo rs.1 - pe i) - 92 + (S.expo rs.2 - pe j) := by
          unfold StoredForm.exponent; rw [hri, hsj]
        have hpow_rw : ∀ N : ℤ, (N : ℝ) * (2 : ℝ) ^ (S.exponent pe rs.1 rs.2) =
            ((N : ℝ) / (2 : ℝ) ^ (92 : ℕ)) * ((2 : ℝ) ^ (S.expo rs.1 - pe i) * (2 : ℝ) ^ (S.expo rs.2 - pe j)) := by
          intro N; rw [hE_eq, div_mul_eq_mul_div, eq_div_iff (by positivity : (2 : ℝ) ^ (92 : ℕ) ≠ 0)]
          rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; ring
        have h0 := storedForm_pair_spec M S pe rs.1 rs.2 0 hE.1 hE.2
          (hN_bd rs.1 hr rs.2 hs 0 (by cases cx <;> simp [nParts])) g hg_hi
        have hmk_re : ∀ x y z : ℝ, (({ re := x, im := y } : ℂ) * (z : ℂ)).re = x * z := fun x y z => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        have hmk_im : ∀ x y z : ℝ, (({ re := x, im := y } : ℂ) * (z : ℂ)).im = y * z := fun x y z => by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
        apply Complex.ext
        · cases cx <;> simp only [entryValue, FrontPart.herm, hs, ↓reduceIte, FrontPart.value, h0.2.2.1, hpow_rw,
            Bool.false_eq_true, hmk_re]
        · cases cx
          · simp only [entryValue, FrontPart.herm, hs, ↓reduceIte, FrontPart.value,
              Bool.false_eq_true, hmk_im, zero_mul]
          · have h1 := storedForm_pair_spec M S pe rs.1 rs.2 1 hE.1 hE.2
              (hN_bd rs.1 hr rs.2 hs 1 (by simp [nParts])) g hg_hi
            simp only [entryValue, FrontPart.herm, hs, ↓reduceIte, FrontPart.value, h1.2.2.1, hpow_rw,
              hmk_im]
      cases hp : pairs with
      | nil =>
        simp only [List.map_nil, List.sum_nil]; symm
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        by_cases hij : S.place r = i ∧ S.place s = j
        · exfalso
          have hsr : s ≤ r := by
            by_contra hlt; push Not at hlt
            have := hpl_mono s (Finset.mem_range.mp hs) r hlt; omega
          have hmem : (r, s) ∈ pairs := (hmem_pairs (r, s)).mpr ⟨Finset.mem_range.mp hr, hsr, hij.1, hij.2⟩
          simp [hp] at hmem
        · simp [hij]
      | cons a rest =>
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b bs => linarith [hlen_p, show pairs.length = bs.length + 2 by simp [hp]]
        subst hrest_nil
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.comp_apply]
        have ha_mem : a ∈ pairs := by simp [hp]
        rw [hterm_val a ha_mem]
        rcases (hmem_pairs a).mp ha_mem with ⟨ha1, ha2, ha_i, ha_j⟩
        symm
        rw [Finset.sum_eq_single a.1]
        · rw [Finset.sum_eq_single a.2]
          · simp [ha_i, ha_j]
          · intro s hs hne; split_ifs with hij
            · exact absurd (hpl_inj s (Finset.mem_range.mp hs) a.2 (lt_of_le_of_lt ha2 ha1) (hij.2.trans ha_j.symm)) hne
            · simp [hij]
          · intro hnot; exact absurd (Finset.mem_range.mpr (lt_of_le_of_lt ha2 ha1)) hnot
        · intro r hr hne; refine Finset.sum_eq_zero fun s hs => ?_
          split_ifs with hij
          · exact absurd (hpl_inj r (Finset.mem_range.mp hr) a.1 ha1 (hij.1.trans ha_i.symm)) hne
          · simp [hij]
        · intro hnot; exact absurd (Finset.mem_range.mpr ha1) hnot

end NSOrbit.Rnd120Main

namespace NSOrbit

open NSOrbit.Rnd2aDefs NSOrbit.Rnd120Main

theorem rnd_120 : RND_120 := by
  intro M cx n parts pe hnr hok hpe hamax i j hji hin
  set g : ℤ := max (-pe i - pe j) 0 - 1074
  have hg_lo : -1074 ≤ g := by dsimp [g]; omega
  have hg_hi : g ≤ -700 := by
    have hi : -149 ≤ pe i := hpe i hin
    have hj : -149 ≤ pe j := hpe j (lt_of_le_of_lt hji hin)
    dsimp [g]; omega
  let ts : List PairEntry := parts.flatMap fun p => p.terms M pe i j
  have hper : ∀ p ∈ parts,
      (p.terms M pe i j).length ≤ 1 ∧
      (∀ t ∈ p.terms M pe i j, ∀ c < nParts cx,
        (t c).1.IsFin ∧ (t c).2.IsFin ∧ OnGrid g (t c).1.val ∧ OnGrid g (t c).2.val ∧
        |(t c).2.val| ≤ u * |(t c).1.val| + (2 : ℝ) ^ g) ∧
      ((p.terms M pe i j).map (entryValue cx)).sum =
        ∑ r ∈ Finset.range p.size, ∑ s ∈ Finset.range p.size,
          if p.place r = i ∧ p.place s = j then
            p.herm cx r s * (((2 : ℝ) ^ (p.expo r - pe i) * (2 : ℝ) ^ (p.expo s - pe j) : ℝ) : ℂ)
          else 0 :=
    fun p hp => part_terms_length_and_sum M cx n pe p (fun q hq => by simp at hq; rw [hq]; exact hok p hp)
      (fun q hq => by simp at hq; rw [hq]; exact hnr p hp) i j hji hin g rfl hg_hi
  have hlen : ts.length ≤ parts.length := by
    have : ∀ ps : List FrontPart, (∀ p ∈ ps, (p.terms M pe i j).length ≤ 1) →
        (ps.flatMap fun p => p.terms M pe i j).length ≤ ps.length := by
      intro ps; induction ps with
      | nil => intro _; simp
      | cons p r ih =>
        intro hp
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hp p (by simp)
        have h2 := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        omega
    exact this parts (fun p hp => (hper p hp).1)
  have hts_ok : ∀ t ∈ ts, ∀ c < nParts cx,
      (t c).1.IsFin ∧ (t c).2.IsFin ∧ OnGrid g (t c).1.val ∧ OnGrid g (t c).2.val ∧
      |(t c).2.val| ≤ u * |(t c).1.val| + (2 : ℝ) ^ g := by
    intro t ht
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    exact (hper p hp).2.1 t htp
  have hsum_eq : (ts.map (entryValue cx)).sum = assembledExact cx parts pe i j := by
    unfold assembledExact
    have : ∀ ps : List FrontPart,
        (∀ p ∈ ps, ((p.terms M pe i j).map (entryValue cx)).sum =
          ∑ r ∈ Finset.range p.size, ∑ s ∈ Finset.range p.size,
            if p.place r = i ∧ p.place s = j then
              p.herm cx r s * (((2 : ℝ) ^ (p.expo r - pe i) * (2 : ℝ) ^ (p.expo s - pe j) : ℝ) : ℂ)
            else 0) →
        ((ps.flatMap fun p => p.terms M pe i j).map (entryValue cx)).sum =
        (ps.map fun p => ∑ r ∈ Finset.range p.size, ∑ s ∈ Finset.range p.size,
          if p.place r = i ∧ p.place s = j then
            p.herm cx r s * (((2 : ℝ) ^ (p.expo r - pe i) * (2 : ℝ) ^ (p.expo s - pe j) : ℝ) : ℂ)
          else 0).sum := by
      intro ps; induction ps with
      | nil => intro _; simp
      | cons p r ih =>
        intro hp
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        rw [hp p (by simp), ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    exact this parts (fun p hp => (hper p hp).2.2)
  have hns_bd : ∀ nrm ∈ (assembleEntry M cx parts pe i j).2,
      nrm ≠ .posInf ∧ (nrm.IsFin → nrm.val ≤ (assembleMax M cx parts pe 0 n i float64Zero).val) := by
    have ham := (hamax i hin).1
    have hfl := foldl_raiseMax_le (init := float64Zero) trivial ham
    intro nrm hnrm
    refine hfl.2 nrm ?_
    rw [List.mem_flatMap]
    refine ⟨j, ?_, hnrm⟩
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le hji, Nat.zero_le j, lt_of_le_of_lt hji hin⟩
  have hmain := foldl_addTerm_complex_err M cx g (assembleMax M cx parts pe 0 n i float64Zero).val
    hg_lo hg_hi (hamax i hin).2 ts hts_ok hns_bd
  have hherm : (assembled M cx parts pe).herm cx i j =
      entryValue cx (assembleEntry M cx parts pe i j).1 := by
    simp only [PairMat.herm, if_pos hji, PairMat.entry, assembled]
    cases cx <;> rfl
  rw [hherm, ← hsum_eq]
  refine hmain.trans ?_
  have hC_nn : 0 ≤ 3 * u ^ 2 * (1 + 4 * u) := by norm_num [u]
  have ha_nn : 0 ≤ (assembleMax M cx parts pe 0 n i float64Zero).val := by
    have hfl := foldl_raiseMax_le (init := float64Zero) trivial (hamax i hin).1
    exact le_trans (by change (0 : ℝ) ≤ 0; exact le_rfl) hfl.1
  have hlen_r : (ts.length : ℝ) ≤ (parts.length : ℝ) := by exact_mod_cast hlen
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen_r hC_nn) ha_nn

end NSOrbit
