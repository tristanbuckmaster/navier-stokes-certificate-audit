import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd101Main
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.Rnd205Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit.Rnd141Aux

lemma pow2_1023_le_omegaMax : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := by
  have h := (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2
  rwa [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 1023)] at h

lemma zpow_le_omegaMax {e : ℤ} (he : e ≤ 1023) : (2 : ℝ) ^ e ≤ omegaMax :=
  le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he) pow2_1023_le_omegaMax

lemma omegaMax_mem : IsFloat64Unbounded omegaMax := by
  refine ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by omega, ?_⟩
  unfold omegaMax
  have h1 : (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 := by norm_num
  rw [h1, sub_mul, one_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

lemma omegaMax_lt_pow2_1024 : omegaMax < (2 : ℝ) ^ (1024 : ℤ) :=
  sub_lt_self _ (zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : ℤ))

lemma one_le_omegaMax : (1 : ℝ) ≤ omegaMax :=
  le_trans (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023)) pow2_1023_le_omegaMax

lemma isFloat64Unbounded_of_isFin {x : Float64Val} (hx : x.IsFin) :
    IsFloat64Unbounded x.val := by
  cases x with
  | finite _ hv => exact hv.1
  | posInf | negInf | nan => simp [Float64Val.IsFin] at hx

lemma isFloat64_neg' {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (-x) := by
  refine ⟨?_, by simpa [abs_neg] using hx.2⟩
  rcases hx.1 with ⟨m, e, hm, he, rfl⟩
  exact ⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; ring⟩

lemma rn_mono (M : ArithModel) : Monotone M.rn := (NSOrbit.rnd_01 M).1.1
lemma rn_neg (M : ArithModel) (x : ℝ) : M.rn (-x) = -M.rn x := (NSOrbit.rnd_01 M).1.2.1 x
lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x :=
  (NSOrbit.rnd_01 M).1.2.2.1 x hx

lemma ru_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.ru x = x :=
  le_antisymm (M.ru_least x x hx le_rfl) (M.ru_ge x)

lemma ru_mono (M : ArithModel) {x y : ℝ} (hxy : x ≤ y) : M.ru x ≤ M.ru y :=
  M.ru_least x (M.ru y) (M.ru_mem y) (le_trans hxy (M.ru_ge y))

lemma float64_pos_ge_etaMin {x : ℝ} (hx : IsFloat64Unbounded x) (hpos : 0 < x) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ x := by
  rcases hx with ⟨m, e, _, he, rfl⟩
  have hm_pos : 0 < m := by
    by_contra hc; push Not at hc
    have : (m : ℝ) * (2 : ℝ) ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hc) (zpow_nonneg (by norm_num) e)
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  calc (2 : ℝ) ^ (-1074 : ℤ) = 1 * (2 : ℝ) ^ (-1074 : ℤ) := (one_mul _).symm
    _ ≤ (m : ℝ) * (2 : ℝ) ^ e :=
        mul_le_mul hm1 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
          (zpow_nonneg (by norm_num) _) (by linarith)

lemma isFloat64Unbounded_add_of_small {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (hsm : |a + b| < (2 : ℝ) ^ (-1022 : ℤ)) : IsFloat64Unbounded (a + b) := by
  rcases ha with ⟨m1, e1, _, he1, rfl⟩
  rcases hb with ⟨m2, e2, _, he2, rfl⟩
  set k1 : ℕ := (e1 + 1074).toNat
  set k2 : ℕ := (e2 + 1074).toNat
  set N : ℤ := m1 * (2 : ℤ) ^ k1 + m2 * (2 : ℤ) ^ k2
  have hsum : (m1 : ℝ) * (2 : ℝ) ^ e1 + (m2 : ℝ) * (2 : ℝ) ^ e2 =
      (N : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    have h1 : (2 : ℝ) ^ e1 = (2 : ℝ) ^ k1 * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) k1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    have h2 : (2 : ℝ) ^ e2 = (2 : ℝ) ^ k2 * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) k2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    rw [h1, h2]; push_cast [N]; ring
  refine ⟨N, -1074, ?_, by omega, hsum⟩
  rw [hsum, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ))] at hsm
  have hmul : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1
  rw [hmul] at hsm
  have hN_real : |(N : ℝ)| < (2 : ℝ) ^ (52 : ℤ) :=
    lt_of_mul_lt_mul_right hsm (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ)))
  have hN : |N| < (2 : ℤ) ^ 52 := by exact_mod_cast hN_real
  omega

lemma rn_subnormal_abs_err (M : ArithModel) {x : ℝ} (hx_nn : 0 ≤ x)
    (hx_lt : x < (2 : ℝ) ^ (-1022 : ℤ)) : |M.rn x - x| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
  have h := Rnd205Main.rn_abs_err_le_of_subnormal M hx_nn hx_lt
  have heq : u * (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (-1075 : ℤ) := by
    unfold u; rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  rwa [heq] at h

lemma rn_lo_any (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    (1 - u) * x - (2 : ℝ) ^ (-1075 : ℤ) ≤ M.rn x := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x
  · have herr := Rnd205Main.rn_rel_err_of_ge M (by rwa [abs_of_nonneg hx])
    rw [abs_of_nonneg hx] at herr
    linarith [(abs_le.mp herr).1, zpow_pos (by norm_num : (0 : ℝ) < 2) (-1075 : ℤ)]
  · push Not at h
    have herr := rn_subnormal_abs_err M hx h
    have hu_pos : 0 ≤ u := by unfold u; positivity
    linarith [(abs_le.mp herr).1, mul_nonneg hu_pos hx]

lemma rn_abs_le_any (M : ArithModel) {x : ℝ} :
    |M.rn x| ≤ (1 + u) * |x| + (2 : ℝ) ^ (-1075 : ℤ) := by
  have hnn : ∀ y : ℝ, 0 ≤ y → M.rn y ≤ (1 + u) * y + (2 : ℝ) ^ (-1075 : ℤ) := by
    intro y hy
    by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ y
    · have herr := Rnd205Main.rn_rel_err_of_ge M (by rwa [abs_of_nonneg hy])
      rw [abs_of_nonneg hy] at herr
      linarith [(abs_le.mp herr).2, zpow_pos (by norm_num : (0 : ℝ) < 2) (-1075 : ℤ)]
    · push Not at h
      have herr := rn_subnormal_abs_err M hy h
      have hu_pos : 0 ≤ u := by unfold u; positivity
      linarith [(abs_le.mp herr).2, mul_nonneg hu_pos hy]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (Rnd205Main.rn_nonneg M hx), abs_of_nonneg hx]; exact hnn x hx
  · push Not at hx
    have hnx : 0 ≤ -x := by linarith
    have heq : M.rn x = -M.rn (-x) := by linarith [rn_neg M x]
    rw [heq, abs_neg, abs_of_nonneg (Rnd205Main.rn_nonneg M hnx), abs_of_neg hx]
    exact hnn (-x) hnx

lemma ru_le_of_ge (M : ArithModel) {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    M.ru x ≤ (1 + 2 * u) * x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hx
  set k : ℤ := ⌊Real.logb 2 x⌋
  have hk_lo : (k : ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have hk_hi : Real.logb 2 x < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2_lo : (2 : ℝ) ^ k ≤ x := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_lo
      _ = x := Real.rpow_logb (by norm_num) (by norm_num) hx_pos
  have h2_hi : x < (2 : ℝ) ^ (k + 1) := by
    calc x = (2 : ℝ) ^ (Real.logb 2 x) := (Real.rpow_logb (by norm_num) (by norm_num) hx_pos).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_hi
      _ = (2 : ℝ) ^ (k + 1) := by rw [← Real.rpow_intCast 2 (k + 1)]; push_cast; rfl
  have hk_ge : (-1022 : ℤ) ≤ k := by
    have hlt : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt hx h2_hi
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  set e : ℤ := k - 52
  have he_ge : (-1074 : ℤ) ≤ e := by omega
  have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
  set t : ℝ := x / (2 : ℝ) ^ e
  set m : ℤ := ⌈t⌉
  have hm_ge : t ≤ (m : ℝ) := Int.le_ceil t
  have hm_lt : (m : ℝ) < t + 1 := Int.ceil_lt_add_one t
  have hstep : (2 : ℝ) ^ e = 2 * u * (2 : ℝ) ^ k := by
    unfold u
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ k := by norm_num
    rw [h1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  have ht_hi : t < (2 : ℝ) ^ (53 : ℤ) := by
    rw [div_lt_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have heq : (53 : ℤ) + e = k + 1 := by omega
    rwa [heq]
  have hm_pos : 0 ≤ m := by
    have ht_nn : 0 ≤ t := div_nonneg (le_of_lt hx_pos) (le_of_lt hpe_pos)
    exact_mod_cast le_trans ht_nn hm_ge
  have hm_le : m ≤ (2 : ℤ) ^ 53 := by
    have : (m : ℝ) < ((2 : ℤ) ^ 53 : ℝ) + 1 := by
      have : (2 : ℝ) ^ (53 : ℤ) = ((2 : ℤ) ^ 53 : ℝ) := by norm_num
      linarith
    have : m < (2 : ℤ) ^ 53 + 1 := by exact_mod_cast this
    omega
  have hx_le_f : x ≤ (m : ℝ) * (2 : ℝ) ^ e := by
    have := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hpe_pos)
    rwa [show t * (2 : ℝ) ^ e = x by simp only [t]; field_simp [ne_of_gt hpe_pos]] at this
  have hf_le : (m : ℝ) * (2 : ℝ) ^ e ≤ (1 + 2 * u) * x := by
    have h1 : (m : ℝ) * (2 : ℝ) ^ e ≤ (t + 1) * (2 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_of_lt hm_lt) (le_of_lt hpe_pos)
    have h2 : (t + 1) * (2 : ℝ) ^ e = x + (2 : ℝ) ^ e := by
      simp only [t]; field_simp [ne_of_gt hpe_pos]
    have hu_nn : 0 ≤ 2 * u := by unfold u; positivity
    have h3 : (2 : ℝ) ^ e ≤ 2 * u * x := by rw [hstep]; exact mul_le_mul_of_nonneg_left h2_lo hu_nn
    linarith
  by_cases htop : m ≤ (2 : ℤ) ^ 53 - 1
  · have hmem : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) :=
      ⟨m, e, by rwa [abs_of_nonneg hm_pos], he_ge, rfl⟩
    exact le_trans (M.ru_least x _ hmem hx_le_f) hf_le
  · have hmeq : m = (2 : ℤ) ^ 53 := by omega
    have hmem : IsFloat64Unbounded ((2 : ℝ) ^ (k + 1)) :=
      ⟨(2 : ℤ) ^ 52, k - 51, by norm_num, by omega, by
        have h52 : (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) := by norm_num
        rw [h52, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega⟩
    have hf_eq : (m : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ (k + 1) := by
      rw [hmeq]
      have h53 : (((2 : ℤ) ^ 53 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) := by norm_num
      rw [h53, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
    exact le_trans (M.ru_least x _ hmem (hf_eq ▸ hx_le_f)) (hf_eq ▸ hf_le)

lemma ru_le_any (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    M.ru x ≤ (1 + 2 * u) * x + (2 : ℝ) ^ (-1074 : ℤ) := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x
  · linarith [ru_le_of_ge M h, zpow_pos (by norm_num : (0 : ℝ) < 2) (-1074 : ℤ)]
  · push Not at h
    set e : ℤ := -1074
    have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
    set t : ℝ := x / (2 : ℝ) ^ e
    set m : ℤ := ⌈t⌉
    have hm_ge : t ≤ (m : ℝ) := Int.le_ceil t
    have hm_lt : (m : ℝ) < t + 1 := Int.ceil_lt_add_one t
    have ht_lt : t < (2 : ℝ) ^ (52 : ℤ) := by
      rw [div_lt_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have : (52 : ℤ) + e = -1022 := by omega
      rwa [this]
    have hm_nn : 0 ≤ m := by exact_mod_cast le_trans (div_nonneg hx (le_of_lt hpe_pos)) hm_ge
    have hm_le : m ≤ (2 : ℤ) ^ 52 := by
      have : (m : ℝ) < ((2 : ℤ) ^ 52 : ℝ) + 1 := by
        have : (2 : ℝ) ^ (52 : ℤ) = ((2 : ℤ) ^ 52 : ℝ) := by norm_num
        linarith
      have : m < (2 : ℤ) ^ 52 + 1 := by exact_mod_cast this
      omega
    have hmem : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) :=
      ⟨m, e, by rw [abs_of_nonneg hm_nn]; omega, by omega, rfl⟩
    have hx_le : x ≤ (m : ℝ) * (2 : ℝ) ^ e := by
      have := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hpe_pos)
      rwa [show t * (2 : ℝ) ^ e = x by simp only [t]; field_simp [ne_of_gt hpe_pos]] at this
    have hf_le : (m : ℝ) * (2 : ℝ) ^ e ≤ x + (2 : ℝ) ^ (-1074 : ℤ) := by
      have h1 := mul_le_mul_of_nonneg_right (le_of_lt hm_lt) (le_of_lt hpe_pos)
      rw [add_mul, one_mul, show t * (2 : ℝ) ^ e = x by simp only [t]; field_simp [ne_of_gt hpe_pos]] at h1
      linarith
    have hu_nn : 0 ≤ 2 * u := by unfold u; positivity
    linarith [M.ru_least x _ hmem hx_le, hf_le, mul_nonneg hu_nn hx]

lemma ru_add_le_of_fin (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) (hann : 0 ≤ a) (hbnn : 0 ≤ b) :
    M.ru (a + b) ≤ (1 + 2 * u) * (a + b) := by
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ a + b
  · exact ru_le_of_ge M h
  · push Not at h
    have hmem := isFloat64Unbounded_add_of_small ha hb (by rwa [abs_of_nonneg (add_nonneg hann hbnn)])
    rw [ru_exact M hmem]
    have hu_nn : 0 ≤ 2 * u := by unfold u; positivity
    nlinarith

lemma ru_zero (M : ArithModel) : M.ru 0 = 0 :=
  ru_exact M ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

lemma val_roundRUVal_of_isFin (M : ArithModel) (x : ℝ) (h : (roundRUVal M.ru M.ru_mem x).IsFin) :
    (roundRUVal M.ru M.ru_mem x).val = M.ru x ∨
      (roundRUVal M.ru M.ru_mem x).val = -omegaMax := by
  unfold roundRUVal at h ⊢
  split_ifs at h ⊢
  · exact Or.inl rfl
  · simp [Float64Val.IsFin] at h
  · exact Or.inr rfl

lemma isFin_add_rn_args {M : ArithModel} {a b : Float64Val} (h : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

lemma isFin_mul_rn_args {M : ArithModel} {a b : Float64Val} (h : (M.mul_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  rw [M.mul_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeMul, Float64Val.IsFin] at h ⊢
  all_goals split_ifs at h <;> simp at h

lemma isFin_add_ru_args {M : ArithModel} {a b : Float64Val} (h : (M.add_ru a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  rw [M.add_ru_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

lemma isFin_mul_ru_args {M : ArithModel} {a b : Float64Val} (h : (M.mul_ru a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  rw [M.mul_ru_eq] at h
  cases a <;> cases b <;> simp [ieeeMul, Float64Val.IsFin] at h ⊢
  all_goals split_ifs at h <;> simp at h

lemma isFin_fma_ru_args {M : ArithModel} {a b c : Float64Val} (h : (M.fma_ru a b c).IsFin) :
    a.IsFin ∧ b.IsFin ∧ c.IsFin := by
  rw [M.fma_ru_eq] at h
  cases a <;> cases b <;> cases c <;> simp [ieeeFma, ieeeMul, ieeeAdd, Float64Val.IsFin] at h ⊢
  all_goals split_ifs at h <;> simp at h

lemma add_ru_val_of_nonneg (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hann : 0 ≤ a.val) (hbnn : 0 ≤ b.val)
    (hf : (M.add_ru a b).IsFin) :
    (M.add_ru a b).val = M.ru (a.val + b.val) := by
  rw [M.add_ru_eq] at hf ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      change (roundRUVal M.ru M.ru_mem (av + bv)).IsFin at hf
      change (roundRUVal M.ru M.ru_mem (av + bv)).val = M.ru (av + bv)
      unfold roundRUVal at hf ⊢
      split_ifs at hf ⊢ with h1 h2
      · rfl
      · simp [Float64Val.IsFin] at hf
      · exfalso
        have hnn : 0 ≤ M.ru (av + bv) := le_trans (add_nonneg hann hbnn) (M.ru_ge _)
        have hle := M.ru_least (av + bv) omegaMax omegaMax_mem (le_of_not_gt h2)
        exact h1 (by rwa [abs_of_nonneg hnn])
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma mul_ru_val_of_nonneg (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hann : 0 ≤ a.val) (hbnn : 0 ≤ b.val)
    (hf : (M.mul_ru a b).IsFin) :
    (M.mul_ru a b).val = M.ru (a.val * b.val) := by
  rw [M.mul_ru_eq] at hf ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      change (roundRUVal M.ru M.ru_mem (av * bv)).IsFin at hf
      change (roundRUVal M.ru M.ru_mem (av * bv)).val = M.ru (av * bv)
      unfold roundRUVal at hf ⊢
      split_ifs at hf ⊢ with h1 h2
      · rfl
      · simp [Float64Val.IsFin] at hf
      · exfalso
        have hnn : 0 ≤ M.ru (av * bv) := le_trans (mul_nonneg hann hbnn) (M.ru_ge _)
        have hle := M.ru_least (av * bv) omegaMax omegaMax_mem (le_of_not_gt h2)
        exact h1 (by rwa [abs_of_nonneg hnn])
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma fma_ru_val_of_nonneg (M : ArithModel) {a b c : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin)
    (hann : 0 ≤ a.val) (hbnn : 0 ≤ b.val) (hcnn : 0 ≤ c.val)
    (hf : (M.fma_ru a b c).IsFin) :
    (M.fma_ru a b c).val = M.ru (a.val * b.val + c.val) := by
  rw [M.fma_ru_eq] at hf ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      cases c with
      | finite cv hcv =>
        change (roundRUVal M.ru M.ru_mem (av * bv + cv)).IsFin at hf
        change (roundRUVal M.ru M.ru_mem (av * bv + cv)).val = M.ru (av * bv + cv)
        unfold roundRUVal at hf ⊢
        split_ifs at hf ⊢ with h1 h2
        · rfl
        · simp [Float64Val.IsFin] at hf
        · exfalso
          have hnn : 0 ≤ M.ru (av * bv + cv) := le_trans (add_nonneg (mul_nonneg hann hbnn) hcnn) (M.ru_ge _)
          have hle := M.ru_least (av * bv + cv) omegaMax omegaMax_mem (le_of_not_gt h2)
          exact h1 (by rwa [abs_of_nonneg hnn])
      | _ => simp [Float64Val.IsFin] at hc
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma sqrt_ru_isFin_and_val (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    {a : Float64Val} (ha : a.IsFin) (hann : 0 ≤ a.val) :
    (Lb.sqrt_ru a).IsFin ∧ (Lb.sqrt_ru a).val = M.ru (Real.sqrt a.val) := by
  rw [hO.out1_card.1]
  cases a with
  | finite av hav =>
    change 0 ≤ av at hann
    simp only [if_pos hann]
    have hsq_nn : 0 ≤ Real.sqrt av := Real.sqrt_nonneg av
    have hsq_le : Real.sqrt av ≤ omegaMax := by
      have h1 : av ≤ omegaMax := (abs_le.mp hav.2).2
      have h2 : 1 ≤ omegaMax := one_le_omegaMax
      have h3 : Real.sqrt av ≤ Real.sqrt omegaMax := Real.sqrt_le_sqrt h1
      have h4 : Real.sqrt omegaMax ≤ omegaMax := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith
      exact le_trans h3 h4
    have hru_nn : 0 ≤ M.ru (Real.sqrt av) := le_trans hsq_nn (M.ru_ge _)
    have hru_le : M.ru (Real.sqrt av) ≤ omegaMax := M.ru_least _ omegaMax omegaMax_mem hsq_le
    unfold roundRUVal
    rw [dif_pos (by rwa [abs_of_nonneg hru_nn])]
    exact ⟨trivial, rfl⟩
  | _ => simp [Float64Val.IsFin] at ha

lemma sqrt_rn_isFin_and_val (M : ArithModel) {a : Float64Val} (ha : a.IsFin) (hann : 0 ≤ a.val) :
    (M.sqrt_rn a).IsFin ∧ (M.sqrt_rn a).val = M.rn (Real.sqrt a.val) := by
  rw [M.sqrt_rn_eq]
  cases a with
  | finite av hav =>
    change 0 ≤ av at hann
    simp only [if_pos hann]
    have hsq_nn : 0 ≤ Real.sqrt av := Real.sqrt_nonneg av
    have h1 : av ≤ omegaMax := (abs_le.mp hav.2).2
    have h2 : 1 ≤ omegaMax := one_le_omegaMax
    have hsq_le : Real.sqrt av ≤ omegaMax :=
      le_trans (Real.sqrt_le_sqrt h1) ((Real.sqrt_le_left (by linarith)).mpr (by nlinarith))
    have hrn_nn : 0 ≤ M.rn (Real.sqrt av) := Rnd205Main.rn_nonneg M hsq_nn
    have hrn_le : M.rn (Real.sqrt av) ≤ omegaMax := by
      calc M.rn (Real.sqrt av) ≤ M.rn omegaMax := rn_mono M hsq_le
        _ = omegaMax := rn_exact M omegaMax_mem
    unfold roundRNVal
    rw [dif_pos (by rwa [abs_of_nonneg hrn_nn])]
    exact ⟨trivial, rfl⟩
  | _ => simp [Float64Val.IsFin] at ha

def NonNegOrInf (x : Float64Val) : Prop := x ≠ .negInf ∧ (x.IsFin → 0 ≤ x.val)

lemma nonNegOrInf_of_fin_nonneg {x : Float64Val} (hx : x.IsFin) (hnn : 0 ≤ x.val) : NonNegOrInf x :=
  ⟨by intro h; simp [h, Float64Val.IsFin] at hx, fun _ => hnn⟩

lemma nonNegOrInf_zero : NonNegOrInf float64Zero :=
  nonNegOrInf_of_fin_nonneg trivial (by simp [float64Zero, Float64Val.val])

lemma nonNegOrInf_one : NonNegOrInf float64One :=
  nonNegOrInf_of_fin_nonneg trivial (by simp [float64One, Float64Val.val])

lemma nonNegOrInf_abs (x : Float64Val) : NonNegOrInf x.abs := by
  cases x <;> simp [NonNegOrInf, Float64Val.abs, Float64Val.IsFin, Float64Val.val]

lemma nonNegOrInf_add_rn (M : ArithModel) {a b : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (M.add_rn a b) := by
  rw [M.add_rn_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have hnn : 0 ≤ M.rn (av + bv) := Rnd205Main.rn_nonneg M (add_nonneg (ha.2 trivial) (hb.2 trivial))
      change NonNegOrInf (roundRNVal M.rn M.rn_mem (av + bv))
      unfold roundRNVal
      split_ifs with h1 h2
      · exact ⟨by simp, fun _ => hnn⟩
      · exact ⟨by simp, fun h => by simp [Float64Val.IsFin] at h⟩
      · exfalso
        have h0 : av + bv = 0 := le_antisymm (le_of_not_gt h2) (add_nonneg (ha.2 trivial) (hb.2 trivial))
        rw [h0, Rnd205Main.rn_zero M, abs_zero] at h1
        exact h1 (le_trans (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (1023 : ℤ))) pow2_1023_le_omegaMax)
    | posInf => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite _ _ | posInf => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]

lemma nonNegOrInf_mul_rn (M : ArithModel) {a b : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (M.mul_rn a b) := by
  rw [M.mul_rn_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have hnn : 0 ≤ M.rn (av * bv) := Rnd205Main.rn_nonneg M (mul_nonneg (ha.2 trivial) (hb.2 trivial))
      change NonNegOrInf (roundRNVal M.rn M.rn_mem (av * bv))
      unfold roundRNVal
      split_ifs with h1 h2
      · exact ⟨by simp, fun _ => hnn⟩
      · exact ⟨by simp, fun h => by simp [Float64Val.IsFin] at h⟩
      · exfalso
        have h0 : av * bv = 0 := le_antisymm (le_of_not_gt h2) (mul_nonneg (ha.2 trivial) (hb.2 trivial))
        rw [h0, Rnd205Main.rn_zero M, abs_zero] at h1
        exact h1 (le_trans (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (1023 : ℤ))) pow2_1023_le_omegaMax)
    | posInf =>
      simp only [ieeeMul]
      split_ifs with h0 h1
      · simp [NonNegOrInf, Float64Val.IsFin]
      · simp [NonNegOrInf, Float64Val.IsFin]
      · exfalso; exact h1 (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0))
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite bv hbv =>
      simp only [ieeeMul]
      split_ifs with h0 h1
      · simp [NonNegOrInf, Float64Val.IsFin]
      · simp [NonNegOrInf, Float64Val.IsFin]
      · exfalso; exact h1 (lt_of_le_of_ne (hb.2 trivial) (Ne.symm h0))
    | posInf => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]

lemma nonNegOrInf_add_ru (M : ArithModel) {a b : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (M.add_ru a b) := by
  rw [M.add_ru_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have hnn : 0 ≤ M.ru (av + bv) := le_trans (add_nonneg (ha.2 trivial) (hb.2 trivial)) (M.ru_ge _)
      change NonNegOrInf (roundRUVal M.ru M.ru_mem (av + bv))
      unfold roundRUVal
      split_ifs with h1 h2
      · exact ⟨by simp, fun _ => hnn⟩
      · exact ⟨by simp, fun h => by simp [Float64Val.IsFin] at h⟩
      · exfalso; exact h1 (by rw [abs_of_nonneg hnn]; exact M.ru_least _ omegaMax omegaMax_mem (le_of_not_gt h2))
    | posInf => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite _ _ | posInf => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]

lemma nonNegOrInf_mul_ru (M : ArithModel) {a b : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) : NonNegOrInf (M.mul_ru a b) := by
  rw [M.mul_ru_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      have hnn : 0 ≤ M.ru (av * bv) := le_trans (mul_nonneg (ha.2 trivial) (hb.2 trivial)) (M.ru_ge _)
      change NonNegOrInf (roundRUVal M.ru M.ru_mem (av * bv))
      unfold roundRUVal
      split_ifs with h1 h2
      · exact ⟨by simp, fun _ => hnn⟩
      · exact ⟨by simp, fun h => by simp [Float64Val.IsFin] at h⟩
      · exfalso; exact h1 (by rw [abs_of_nonneg hnn]; exact M.ru_least _ omegaMax omegaMax_mem (le_of_not_gt h2))
    | posInf =>
      simp only [ieeeMul]
      split_ifs with h0 h1
      · simp [NonNegOrInf, Float64Val.IsFin]
      · simp [NonNegOrInf, Float64Val.IsFin]
      · exfalso; exact h1 (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0))
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite bv hbv =>
      simp only [ieeeMul]
      split_ifs with h0 h1
      · simp [NonNegOrInf, Float64Val.IsFin]
      · simp [NonNegOrInf, Float64Val.IsFin]
      · exfalso; exact h1 (lt_of_le_of_ne (hb.2 trivial) (Ne.symm h0))
    | posInf => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [NonNegOrInf, ieeeMul, Float64Val.IsFin]

lemma nonNegOrInf_fma_ru (M : ArithModel) {a b c : Float64Val}
    (ha : NonNegOrInf a) (hb : NonNegOrInf b) (hc : NonNegOrInf c) :
    NonNegOrInf (M.fma_ru a b c) := by
  rw [M.fma_ru_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      cases c with
      | finite cv hcv =>
        have hnn : 0 ≤ M.ru (av * bv + cv) :=
          le_trans (add_nonneg (mul_nonneg (ha.2 trivial) (hb.2 trivial)) (hc.2 trivial)) (M.ru_ge _)
        change NonNegOrInf (roundRUVal M.ru M.ru_mem (av * bv + cv))
        unfold roundRUVal
        split_ifs with h1 h2
        · exact ⟨by simp, fun _ => hnn⟩
        · exact ⟨by simp, fun h => by simp [Float64Val.IsFin] at h⟩
        · exfalso; exact h1 (by rw [abs_of_nonneg hnn]; exact M.ru_least _ omegaMax omegaMax_mem (le_of_not_gt h2))
      | posInf => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]
      | negInf => exact absurd rfl hc.1
      | nan => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]
    | posInf =>
      cases c with
      | finite _ _ | posInf =>
        simp only [ieeeFma, ieeeMul]; split_ifs with h0 h1 <;>
          simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
        all_goals exfalso; exact h1 (lt_of_le_of_ne (ha.2 trivial) (Ne.symm h0))
      | negInf => exact absurd rfl hc.1
      | nan => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]
  | posInf =>
    cases b with
    | finite bv hbv =>
      cases c with
      | finite _ _ | posInf =>
        simp only [ieeeFma, ieeeMul]; split_ifs with h0 h1 <;>
          simp [NonNegOrInf, ieeeAdd, Float64Val.IsFin]
        all_goals exfalso; exact h1 (lt_of_le_of_ne (hb.2 trivial) (Ne.symm h0))
      | negInf => exact absurd rfl hc.1
      | nan => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]
    | posInf =>
      cases c with
      | finite _ _ | posInf => simp [NonNegOrInf, ieeeFma, ieeeMul, ieeeAdd, Float64Val.IsFin]
      | negInf => exact absurd rfl hc.1
      | nan => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]
    | negInf => exact absurd rfl hb.1
    | nan => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [NonNegOrInf, ieeeFma, Float64Val.IsFin]

lemma nonNegOrInf_sqrt_ru (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    {a : Float64Val} (ha : NonNegOrInf a) : NonNegOrInf (Lb.sqrt_ru a) := by
  rw [hO.out1_card.1]
  cases a with
  | finite av hav =>
    have hnn : 0 ≤ av := ha.2 trivial
    simp only [if_pos hnn]
    have h := sqrt_ru_isFin_and_val M Lb hO (a := .finite av hav) trivial hnn
    rw [hO.out1_card.1] at h; simp only [if_pos hnn] at h
    exact nonNegOrInf_of_fin_nonneg h.1 (by rw [h.2]; exact le_trans (Real.sqrt_nonneg _) (M.ru_ge _))
  | posInf => simp [NonNegOrInf, Float64Val.IsFin]
  | negInf => exact absurd rfl ha.1
  | nan => simp [NonNegOrInf, Float64Val.IsFin]

lemma nonNegOrInf_exactPow2 (e : ℤ) : NonNegOrInf (exactPow2 e) := by
  unfold exactPow2
  split_ifs with h1 h2
  · simp [NonNegOrInf, Float64Val.IsFin]
  · unfold f64; split_ifs with hf
    · exact nonNegOrInf_of_fin_nonneg trivial (by simp [Float64Val.val]; positivity)
    · simp [NonNegOrInf, Float64Val.IsFin]
  · exact nonNegOrInf_zero

lemma nonNegOrInf_f64_nonneg {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (f64 x) := by
  unfold f64; split_ifs with h
  · exact nonNegOrInf_of_fin_nonneg trivial hx
  · simp [NonNegOrInf, Float64Val.IsFin]

lemma nonNegOrInf_absSumsSame (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words)
    (n : ℕ) (w : Option (ℕ → Float64Val)) (lower : Option ℤ) (r : ℕ → Float64Val) (i : ℕ)
    (hw : ∀ f, w = some f → ∀ j, NonNegOrInf (f j)) (hr : NonNegOrInf (r i)) :
    NonNegOrInf (absSumsSame M cx hi lo n w lower r i) := by
  have hwt : ∀ j, NonNegOrInf (weightOr1 w j) := by
    intro j; cases hwc : w with
    | none => exact nonNegOrInf_one
    | some f => exact hw f hwc j
  have hent : ∀ a b, NonNegOrInf (absEntry M cx hi lo lower n a b) := by
    intro a b; unfold absEntry
    by_cases hst : absStored lower n a b
    · rw [if_pos hst]
      have ha0 := nonNegOrInf_abs (hi a b 0)
      cases cx <;> cases lo
      · exact ha0
      · exact nonNegOrInf_add_ru M ha0 (nonNegOrInf_abs _)
      · exact nonNegOrInf_add_ru M ha0 (nonNegOrInf_abs _)
      · exact nonNegOrInf_add_ru M (nonNegOrInf_add_ru M (nonNegOrInf_add_ru M ha0 (nonNegOrInf_abs _)) (nonNegOrInf_abs _)) (nonNegOrInf_abs _)
    · rw [if_neg hst]; exact nonNegOrInf_zero
  have hwarp : ∀ (s : ℕ → Float64Val), (∀ k, NonNegOrInf (s k)) →
      ∀ k, NonNegOrInf (warpSumRU M s k) := by
    intro s hs
    have hstep : ∀ d (t : ℕ → Float64Val), (∀ k, NonNegOrInf (t k)) →
        ∀ k, NonNegOrInf (warpStep M d t k) :=
      fun d t ht k => nonNegOrInf_add_ru M (ht k) (ht (k ^^^ d))
    exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 s hs))))
  have hfold_add : ∀ (l : List ℕ) (f : ℕ → Float64Val) (acc : Float64Val),
      (∀ k, NonNegOrInf (f k)) → NonNegOrInf acc →
      NonNegOrInf (l.foldl (fun s k => M.add_ru s (f k)) acc) := by
    intro l f acc hf hacc
    induction l generalizing acc with
    | nil => exact hacc
    | cons a rest ih => exact ih _ (nonNegOrInf_add_ru M hacc (hf a))
  have hrow : NonNegOrInf (absSumsRow M cx hi lo n w lower (r i) i) := by
    apply hfold_add _ _ _ ?_ hr
    intro bx; unfold absPartRow; split_ifs
    · exact nonNegOrInf_zero
    · apply hfold_add _ _ _ ?_ nonNegOrInf_zero
      intro w0; apply hwarp; intro lane
      apply nonNegOrInf_mul_ru M (hent _ _)
      split_ifs
      · exact hwt _
      · exact nonNegOrInf_zero
  unfold absSumsSame absSumsCol
  apply hfold_add _ _ _ ?_ hrow
  intro blkY; unfold absPartCol; split_ifs
  · exact nonNegOrInf_zero
  · have hfold_fma : ∀ (l : List ℕ) (acc : Float64Val), NonNegOrInf acc →
        NonNegOrInf (l.foldl (fun col t =>
          let i' := blkY * 64 + t
          if (match lower with | none => False | some d => (i : ℤ) = i' + d) then col
          else M.fma_ru (absEntry M cx hi lo lower n i' i) (weightOr1 w i') col) acc) := by
      intro l acc hacc
      induction l generalizing acc with
      | nil => exact hacc
      | cons t rest ih =>
        apply ih; dsimp only; split_ifs
        · exact hacc
        · exact nonNegOrInf_fma_ru M (hent _ _) (hwt _) hacc
    exact hfold_fma _ _ nonNegOrInf_zero

lemma isFin_fClampMin_right_of_ne_negInf {lo x : Float64Val} (hlo : lo.IsFin)
    (hne : x ≠ .negInf) (h : (fClampMin lo x).IsFin) : x.IsFin := by
  cases lo <;> cases x <;> simp [fClampMin, fMax, Float64Val.IsFin] at hlo hne h ⊢

lemma fClampMin_val_ge_left {lo x : Float64Val} (hlo : lo.IsFin) (hx : x.IsFin) :
    lo.val ≤ (fClampMin lo x).val := by
  cases lo with
  | finite lv hlv =>
    cases x with
    | finite xv hxv =>
      simp only [fClampMin, fMax, Float64Val.val]; split_ifs with h
      · exact h
      · exact le_refl lv
    | _ => simp [Float64Val.IsFin] at hx
  | _ => simp [Float64Val.IsFin] at hlo

lemma fClampMin_val_ge_right {lo x : Float64Val} (hlo : lo.IsFin) (hx : x.IsFin) :
    x.val ≤ (fClampMin lo x).val := by
  cases lo with
  | finite lv hlv =>
    cases x with
    | finite xv hxv =>
      simp only [fClampMin, fMax, Float64Val.val]; split_ifs with h
      · exact le_refl xv
      · exact le_of_not_ge h
    | _ => simp [Float64Val.IsFin] at hx
  | _ => simp [Float64Val.IsFin] at hlo

lemma fMax_isFin_and_val {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    (fMax a b).IsFin ∧ (fMax a b).val = max a.val b.val := by
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      simp only [fMax, Float64Val.IsFin, Float64Val.val]; split_ifs with h
      · exact ⟨trivial, (max_eq_right h).symm⟩
      · exact ⟨trivial, (max_eq_left (le_of_not_ge h)).symm⟩
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma sumTree_nonNegOrInf (M : ArithModel) (T : OutsideFactsV2.SumTree)
    (hl : ∀ v ∈ T.leafVals, NonNegOrInf v) : NonNegOrInf (T.evalRN M) := by
  induction T with
  | leaf v => exact hl v (by simp [OutsideFactsV2.SumTree.leafVals])
  | add t1 t2 ih1 ih2 =>
    exact nonNegOrInf_add_rn M
      (ih1 fun v hv => hl v (by simp [OutsideFactsV2.SumTree.leafVals, hv]))
      (ih2 fun v hv => hl v (by simp [OutsideFactsV2.SumTree.leafVals, hv]))

lemma sumTree_leafVals_pos (T : OutsideFactsV2.SumTree) : 1 ≤ T.leafVals.length := by
  induction T with
  | leaf _ => simp [OutsideFactsV2.SumTree.leafVals]
  | add _ _ ih1 ih2 => simp [OutsideFactsV2.SumTree.leafVals]; omega

lemma add_rn_lo (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hf : (M.add_rn a b).IsFin)
    (hann : 0 ≤ a.val) (hbnn : 0 ≤ b.val) :
    0 ≤ (M.add_rn a b).val ∧ (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  rw [Rnd205Main.add_rn_val M ha hb hf]
  have hsum_nn : 0 ≤ a.val + b.val := add_nonneg hann hbnn
  refine ⟨Rnd205Main.rn_nonneg M hsum_nn, ?_⟩
  by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a.val + b.val|
  · have herr := Rnd205Main.rn_rel_err_of_ge M h
    rw [abs_of_nonneg hsum_nn] at herr
    linarith [(abs_le.mp herr).1]
  · push Not at h
    rw [rn_exact M (isFloat64Unbounded_add_of_small (isFloat64Unbounded_of_isFin ha)
      (isFloat64Unbounded_of_isFin hb) h)]
    have hu_pos : 0 < u := by unfold u; positivity
    nlinarith

lemma sumTree_fin_and_lb (M : ArithModel) (T : OutsideFactsV2.SumTree)
    (hl : ∀ v ∈ T.leafVals, NonNegOrInf v) (hf : (T.evalRN M).IsFin) :
    (∀ v ∈ T.leafVals, v.IsFin ∧ 0 ≤ v.val) ∧
    (1 - u) ^ (T.leafVals.length - 1) * (T.leafVals.map Float64Val.val).sum ≤ (T.evalRN M).val := by
  induction T with
  | leaf v =>
    have hnn := (hl v (by simp [OutsideFactsV2.SumTree.leafVals])).2 hf
    exact ⟨fun w hw => by simp [OutsideFactsV2.SumTree.leafVals] at hw; subst hw; exact ⟨hf, hnn⟩,
           by simp [OutsideFactsV2.SumTree.leafVals, OutsideFactsV2.SumTree.evalRN]⟩
  | add t1 t2 ih1 ih2 =>
    have ha := isFin_add_rn_args hf
    have hl1 : ∀ v ∈ t1.leafVals, NonNegOrInf v :=
      fun v hv => hl v (by simp [OutsideFactsV2.SumTree.leafVals, hv])
    have hl2 : ∀ v ∈ t2.leafVals, NonNegOrInf v :=
      fun v hv => hl v (by simp [OutsideFactsV2.SumTree.leafVals, hv])
    obtain ⟨hf1, hlb1⟩ := ih1 hl1 ha.1
    obtain ⟨hf2, hlb2⟩ := ih2 hl2 ha.2
    have hnn1 : 0 ≤ (t1.evalRN M).val := (sumTree_nonNegOrInf M t1 hl1).2 ha.1
    have hnn2 : 0 ≤ (t2.evalRN M).val := (sumTree_nonNegOrInf M t2 hl2).2 ha.2
    have hadd := (add_rn_lo M ha.1 ha.2 hf hnn1 hnn2).2
    have h1u_nn : 0 ≤ 1 - u := by unfold u; norm_num
    have h1u_le : 1 - u ≤ 1 := by unfold u; norm_num
    have hp1 := sumTree_leafVals_pos t1
    have hp2 := sumTree_leafVals_pos t2
    have hk1 : t1.leafVals.length - 1 ≤ (t1.leafVals.length + t2.leafVals.length - 1) - 1 := by omega
    have hk2 : t2.leafVals.length - 1 ≤ (t1.leafVals.length + t2.leafVals.length - 1) - 1 := by omega
    have hpow1 : (1 - u) ^ ((t1.leafVals.length + t2.leafVals.length - 1) - 1) ≤
        (1 - u) ^ (t1.leafVals.length - 1) := pow_le_pow_of_le_one h1u_nn h1u_le hk1
    have hpow2 : (1 - u) ^ ((t1.leafVals.length + t2.leafVals.length - 1) - 1) ≤
        (1 - u) ^ (t2.leafVals.length - 1) := pow_le_pow_of_le_one h1u_nn h1u_le hk2
    have hs1_nn : 0 ≤ (t1.leafVals.map Float64Val.val).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr; exact (hf1 v hv).2)
    have hs2_nn : 0 ≤ (t2.leafVals.map Float64Val.val).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr; exact (hf2 v hv).2)
    refine ⟨fun w hw => ?_, ?_⟩
    · simp only [OutsideFactsV2.SumTree.leafVals, List.mem_append] at hw
      exact hw.elim (hf1 w) (hf2 w)
    · simp only [OutsideFactsV2.SumTree.leafVals, List.length_append, List.map_append, List.sum_append]
      have hsub : t1.leafVals.length + t2.leafVals.length - 1 =
          ((t1.leafVals.length + t2.leafVals.length - 1) - 1) + 1 := by omega
      rw [hsub, pow_succ']
      calc (1 - u) * (1 - u) ^ ((t1.leafVals.length + t2.leafVals.length - 1) - 1) *
              ((t1.leafVals.map Float64Val.val).sum + (t2.leafVals.map Float64Val.val).sum)
          = (1 - u) * ((1 - u) ^ ((t1.leafVals.length + t2.leafVals.length - 1) - 1) *
              (t1.leafVals.map Float64Val.val).sum +
              (1 - u) ^ ((t1.leafVals.length + t2.leafVals.length - 1) - 1) *
              (t2.leafVals.map Float64Val.val).sum) := by ring
        _ ≤ (1 - u) * ((1 - u) ^ (t1.leafVals.length - 1) * (t1.leafVals.map Float64Val.val).sum +
              (1 - u) ^ (t2.leafVals.length - 1) * (t2.leafVals.map Float64Val.val).sum) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hpow1 hs1_nn)
              (mul_le_mul_of_nonneg_right hpow2 hs2_nn)) h1u_nn
        _ ≤ (1 - u) * ((t1.evalRN M).val + (t2.evalRN M).val) :=
            mul_le_mul_of_nonneg_left (add_le_add hlb1 hlb2) h1u_nn
        _ ≤ ((OutsideFactsV2.SumTree.add t1 t2).evalRN M).val := hadd

lemma one_sub_u_pow_ge (k : ℕ) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ']
    have hu_nn : 0 ≤ u := by unfold u; positivity
    have h1u_nn : 0 ≤ 1 - u := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_left ih h1u_nn
    have h2 : (1 - u) * (1 - (n : ℝ) * u) = 1 - ((n : ℝ) + 1) * u + (n : ℝ) * u ^ 2 := by ring
    have h3 : 0 ≤ (n : ℝ) * u ^ 2 := by positivity
    linarith

lemma one_add_2u_pow_le_exp (k : ℕ) : (1 + 2 * u) ^ k ≤ Real.exp ((k : ℝ) * (2 * u)) := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  calc (1 + 2 * u) ^ k ≤ (Real.exp (2 * u)) ^ k :=
        pow_le_pow_left₀ (by unfold u; positivity) h1 k
    _ = Real.exp ((k : ℝ) * (2 * u)) := (Real.exp_nat_mul (2 * u) k).symm

lemma exactPow2_isFin_of_bounds {e : ℤ} (hlo : -1074 ≤ e) (hhi : e ≤ 1023) :
    (exactPow2 e).IsFin ∧ (exactPow2 e).val = (2 : ℝ) ^ e := by
  have hmem : IsFloat64 ((2 : ℝ) ^ e) := RoundingBallsAux.isFloat64_zpow e hlo hhi
  unfold exactPow2
  rw [if_neg (by omega : ¬ (1023 < e)), if_pos hlo]
  unfold f64; rw [dif_pos hmem]
  exact ⟨trivial, rfl⟩

lemma pow2Exponent_ge (x : Float64Val) : -149 ≤ pow2Exponent x := by
  cases x with
  | finite v hv =>
    simp only [pow2Exponent]
    split_ifs with hlt
    · have hlt2 : (2 : ℝ) ^ (-150 : ℤ) < (2 : ℝ) ^ (Int.log 2 v + 1) :=
        lt_trans hlt (Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) v)
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt2
      omega
    · omega
  | _ => simp [pow2Exponent]

lemma pow2Exponent_le_513 {x : Float64Val} (hx : x.IsFin) (hle : x.val ≤ (2 : ℝ) ^ (512 : ℤ)) :
    pow2Exponent x ≤ 513 := by
  cases x with
  | finite v hv =>
    change v ≤ (2 : ℝ) ^ (512 : ℤ) at hle
    simp only [pow2Exponent]
    split_ifs with hlt
    · have hpos : 0 < v := lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (-150 : ℤ)) hlt
      have hlog : Int.log 2 v ≤ 512 := by
        have h1 : (2 : ℝ) ^ Int.log 2 v ≤ (2 : ℝ) ^ (512 : ℤ) :=
          le_trans (Int.zpow_log_le_self (by norm_num : 1 < 2) hpos) hle
        exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1
      omega
    · omega
  | _ => simp [Float64Val.IsFin] at hx

lemma pow2Exponent_gt_spec {x : Float64Val} (hx : x.IsFin) (hgt : (2 : ℝ) ^ (-150 : ℤ) < x.val) :
    (2 : ℝ) ^ (pow2Exponent x - 1) ≤ x.val ∧ x.val < (2 : ℝ) ^ (pow2Exponent x) := by
  cases x with
  | finite v hv =>
    change (2 : ℝ) ^ (-150 : ℤ) < v at hgt
    have hpos : 0 < v := lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hgt
    simp only [pow2Exponent, if_pos hgt, add_sub_cancel_right]
    exact ⟨Int.zpow_log_le_self (by norm_num : 1 < 2) hpos,
           Int.lt_zpow_succ_log_self (by norm_num : 1 < 2) v⟩
  | _ => simp [Float64Val.IsFin] at hx

lemma pow2Exponent_le_spec {x : Float64Val} (hx : x.IsFin) (hle : x.val ≤ (2 : ℝ) ^ (-150 : ℤ)) :
    pow2Exponent x = 0 := by
  cases x with
  | finite v hv =>
    change v ≤ (2 : ℝ) ^ (-150 : ℤ) at hle
    simp only [pow2Exponent, if_neg (not_lt.mpr hle)]
  | _ => simp [Float64Val.IsFin] at hx

lemma f64_spec_of_isFloat64 {x : ℝ} (hx : IsFloat64 x) :
    (f64 x).IsFin ∧ (f64 x).val = x := by
  unfold f64; rw [dif_pos hx]; exact ⟨trivial, rfl⟩

lemma isFloat64_sumFactor : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  convert isFloat64_dyadic (2 ^ 30 + 1) (-30) (by norm_num) (by norm_num) (by norm_num) using 1
  push_cast; norm_num

lemma sumFactor_spec : sumFactor.IsFin ∧ sumFactor.val = 1 + (2 : ℝ) ^ (-30 : ℤ) :=
  f64_spec_of_isFloat64 isFloat64_sumFactor

lemma f64_pow2_neg600_spec :
    (f64 ((2 : ℝ) ^ (-600 : ℤ))).IsFin ∧ (f64 ((2 : ℝ) ^ (-600 : ℤ))).val = (2 : ℝ) ^ (-600 : ℤ) :=
  f64_spec_of_isFloat64 (RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num))

lemma f64_pow2_neg500_spec :
    (f64 ((2 : ℝ) ^ (-500 : ℤ))).IsFin ∧ (f64 ((2 : ℝ) ^ (-500 : ℤ))).val = (2 : ℝ) ^ (-500 : ℤ) :=
  f64_spec_of_isFloat64 (RoundingBallsAux.isFloat64_zpow (-500) (by norm_num) (by norm_num))

lemma f64_pow2_neg400_spec :
    (f64 ((2 : ℝ) ^ (-400 : ℤ))).IsFin ∧ (f64 ((2 : ℝ) ^ (-400 : ℤ))).val = (2 : ℝ) ^ (-400 : ℤ) :=
  f64_spec_of_isFloat64 (RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num))

lemma pow2Neg104_spec : float64Pow2Neg104.IsFin ∧ float64Pow2Neg104.val = (2 : ℝ) ^ (-104 : ℤ) :=
  ⟨trivial, rfl⟩

lemma pow2Neg145_spec :
    JoinSec5B.float64Pow2Neg145.IsFin ∧ JoinSec5B.float64Pow2Neg145.val = (2 : ℝ) ^ (-145 : ℤ) :=
  ⟨trivial, rfl⟩

lemma oneAddPow2Neg48_spec :
    JoinSec5B.float64OneAddPow2Neg48.IsFin ∧
    JoinSec5B.float64OneAddPow2Neg48.val = 1 + (2 : ℝ) ^ (-48 : ℤ) :=
  ⟨trivial, rfl⟩

lemma lit_1e105_le (M : ArithModel) :
    (lit M ((10 : ℝ) ^ (105 : ℕ))).IsFin ∧ (lit M ((10 : ℝ) ^ (105 : ℕ))).val ≤ (2 : ℝ) ^ (350 : ℤ) := by
  have h10 : (10 : ℝ) ^ (105 : ℕ) ≤ (2 : ℝ) ^ (350 : ℤ) := by
    have : (10 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (10 : ℕ) := by norm_num
    calc (10 : ℝ) ^ (105 : ℕ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (35 : ℕ) := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (35 : ℕ) := pow_le_pow_left₀ (by norm_num) this 35
      _ = (2 : ℝ) ^ (350 : ℤ) := by rw [← pow_mul]; norm_num
  have hmem := (RoundingBallsAux.isFloat64_zpow 350 (by norm_num) (by norm_num)).1
  have hnn : 0 ≤ M.rn ((10 : ℝ) ^ (105 : ℕ)) := Rnd205Main.rn_nonneg M (by positivity)
  have hle : M.rn ((10 : ℝ) ^ (105 : ℕ)) ≤ (2 : ℝ) ^ (350 : ℤ) := by
    calc M.rn ((10 : ℝ) ^ (105 : ℕ)) ≤ M.rn ((2 : ℝ) ^ (350 : ℤ)) := rn_mono M h10
      _ = (2 : ℝ) ^ (350 : ℤ) := rn_exact M hmem
  have hmax : |M.rn ((10 : ℝ) ^ (105 : ℕ))| ≤ omegaMax := by
    rw [abs_of_nonneg hnn]; exact le_trans hle (zpow_le_omegaMax (by norm_num))
  unfold lit roundRNVal; rw [dif_pos hmax]
  exact ⟨trivial, hle⟩

lemma rintZ_neg (x : ℝ) : rintZ (-x) = -rintZ x := by
  unfold rintZ
  by_cases hf0 : Int.fract x = 0
  · have hfl : ⌊-x⌋ = -⌊x⌋ := by
      have hx : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
      rw [hx, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]
    have hfr : Int.fract (-x) = 0 := by
      rw [Int.fract, hfl, Int.cast_neg]; linarith [Int.floor_add_fract x]
    simp [hf0, hfr, hfl]
  · have hfl : ⌊-x⌋ = -⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast
      have hpos : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hf0)
      have hlt : Int.fract x < 1 := Int.fract_lt_one x
      have hx := Int.floor_add_fract x
      constructor <;> linarith
    have hfr : Int.fract (-x) = 1 - Int.fract x := by
      rw [Int.fract, hfl, Int.cast_sub, Int.cast_neg, Int.cast_one]
      linarith [Int.floor_add_fract x]
    rw [hfl, hfr]
    by_cases h1 : Int.fract x < 1 / 2
    · rw [if_pos h1, if_neg (by linarith), if_pos (by linarith)]; omega
    · rw [if_neg h1]
      by_cases h2 : 1 / 2 < Int.fract x
      · rw [if_pos h2, if_pos (by linarith)]; omega
      · have heq : Int.fract x = 1 / 2 := by linarith
        rw [if_neg h2, if_neg (by linarith), if_neg (by linarith)]
        by_cases hev : Even ⌊x⌋
        · have hodd : ¬ Even (-⌊x⌋ - 1) := by
            rcases hev with ⟨k, hk⟩; rw [hk]; intro ⟨m, hm⟩; omega
          rw [if_pos hev, if_neg hodd]; omega
        · have hev' : Even (-⌊x⌋ - 1) := by
            rw [Int.not_even_iff_odd] at hev
            rcases hev with ⟨k, hk⟩; rw [hk]; exact ⟨-k - 1, by omega⟩
          rw [if_neg hev, if_pos hev']; omega

lemma rintZ_abs_le {x : ℝ} {B : ℤ} (hx : |x| ≤ (B : ℝ)) : |rintZ x| ≤ B := by
  have h1 : ∀ y : ℝ, y ≤ (B : ℝ) → rintZ y ≤ B := by
    intro y hy; unfold rintZ
    by_cases hf : Int.fract y = 0
    · have : y = (⌊y⌋ : ℝ) := by linarith [Int.floor_add_fract y]
      have : ⌊y⌋ ≤ B := by exact_mod_cast (this ▸ hy)
      simp [hf, this]
    · have hfl_lt : ⌊y⌋ < B := by
        have hpos : 0 < Int.fract y := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hf)
        have : (⌊y⌋ : ℝ) < (B : ℝ) := by linarith [Int.floor_add_fract y]
        exact_mod_cast this
      split_ifs <;> omega
  rw [abs_le] at hx ⊢
  refine ⟨?_, h1 x hx.2⟩
  have := h1 (-x) (by linarith)
  rw [rintZ_neg] at this; omega

lemma rintF_neg (x : Float64Val) : rintF x.neg = (rintF x).neg := by
  cases x with
  | finite v hv =>
    simp only [Float64Val.neg, rintF, rintZ_neg, Int.cast_neg]
    unfold f64
    by_cases hf : IsFloat64 (rintZ v : ℝ)
    · rw [dif_pos (isFloat64_neg' hf), dif_pos hf]
    · have hnf : ¬ IsFloat64 (-(rintZ v : ℝ)) := fun h => hf (by simpa using isFloat64_neg' h)
      rw [dif_neg hnf, dif_neg hf]
  | posInf | negInf | nan => rfl

private lemma roundRNVal_neg (M : ArithModel) (x : ℝ) :
    roundRNVal M.rn M.rn_mem (-x) = (roundRNVal M.rn M.rn_mem x).neg := by
  unfold roundRNVal
  have habs : |M.rn (-x)| = |M.rn x| := by rw [rn_neg, abs_neg]
  by_cases h1 : |M.rn x| ≤ omegaMax
  · have h1' : |M.rn (-x)| ≤ omegaMax := habs ▸ h1
    rw [dif_pos h1', dif_pos h1]
    simp only [Float64Val.neg]
    congr 1; exact rn_neg M x
  · have h1' : ¬ |M.rn (-x)| ≤ omegaMax := habs ▸ h1
    rw [dif_neg h1', dif_neg h1]
    have hne : x ≠ 0 := by
      intro h0; rw [h0, Rnd205Main.rn_zero M, abs_zero] at h1
      exact h1 (le_trans (le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) (1023 : ℤ))) pow2_1023_le_omegaMax)
    by_cases hpos : 0 < x
    · rw [if_neg (by linarith), if_pos hpos]; rfl
    · rw [if_pos (by linarith [lt_of_le_of_ne (le_of_not_gt hpos) hne]), if_neg hpos]; rfl

lemma mul_rn_neg_left (M : ArithModel) (a b : Float64Val) :
    M.mul_rn a.neg b = (M.mul_rn a b).neg := by
  rw [M.mul_rn_eq, M.mul_rn_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      change roundRNVal M.rn M.rn_mem ((-av) * bv) = (roundRNVal M.rn M.rn_mem (av * bv)).neg
      rw [show (-av) * bv = -(av * bv) by ring]; exact roundRNVal_neg M _
    | posInf =>
      simp only [Float64Val.neg, ieeeMul]
      by_cases h0 : av = 0 <;> by_cases hp : 0 < av
      · linarith
      · simp [h0]
      · simp [h0, show -av ≠ 0 by linarith, hp, show ¬ (0 < -av) by linarith]
      · have hn : av < 0 := lt_of_le_of_ne (le_of_not_gt hp) h0
        simp [h0, show -av ≠ 0 by linarith, hp, show 0 < -av by linarith]
    | negInf =>
      simp only [Float64Val.neg, ieeeMul]
      by_cases h0 : av = 0 <;> by_cases hp : 0 < av
      · linarith
      · simp [h0]
      · simp [h0, show -av ≠ 0 by linarith, hp, show ¬ (0 < -av) by linarith]
      · have hn : av < 0 := lt_of_le_of_ne (le_of_not_gt hp) h0
        simp [h0, show -av ≠ 0 by linarith, hp, show 0 < -av by linarith]
    | nan => rfl
  | posInf => cases b <;> simp [Float64Val.neg, ieeeMul]; all_goals split_ifs <;> rfl
  | negInf => cases b <;> simp [Float64Val.neg, ieeeMul]; all_goals split_ifs <;> rfl
  | nan => cases b <;> rfl

lemma sub_rn_neg_neg (M : ArithModel) (a b : Float64Val) :
    M.sub_rn a.neg b.neg = (M.sub_rn a b).neg := by
  rw [M.sub_rn_eq, M.sub_rn_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      change roundRNVal M.rn M.rn_mem ((-av) + (-(-bv))) = (roundRNVal M.rn M.rn_mem (av + (-bv))).neg
      rw [show (-av) + (-(-bv)) = -(av + (-bv)) by ring]; exact roundRNVal_neg M _
    | posInf | negInf | nan => simp [Float64Val.neg, ieeeAdd]
  | posInf | negInf | nan => cases b <;> simp [Float64Val.neg, ieeeAdd]

lemma fma_rn_neg_neg_neg (M : ArithModel) {a b c : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin) :
    M.fma_rn a.neg b c.neg = (M.fma_rn a b c).neg := by
  rw [M.fma_rn_eq, M.fma_rn_eq]
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      cases c with
      | finite cv hcv =>
        change roundRNVal M.rn M.rn_mem ((-av) * bv + (-cv)) = (roundRNVal M.rn M.rn_mem (av * bv + cv)).neg
        rw [show (-av) * bv + (-cv) = -(av * bv + cv) by ring]; exact roundRNVal_neg M _
      | _ => simp [Float64Val.IsFin] at hc
    | _ => simp [Float64Val.IsFin] at hb
  | _ => simp [Float64Val.IsFin] at ha

lemma abs_neg_eq (x : Float64Val) : x.neg.abs = x.abs := by
  cases x <;> simp [Float64Val.neg, Float64Val.abs]

lemma fEq_neg_zero (x : Float64Val) : fEq x.neg float64Zero ↔ fEq x float64Zero := by
  cases x <;> simp [Float64Val.neg, fEq, float64Zero]

private lemma isFloat64_int_repr {n : ℤ} (hn : IsFloat64 (n : ℝ)) :
    ∃ m e : ℤ, |m| ≤ (2 : ℤ) ^ 53 - 1 ∧ 0 ≤ e ∧ (n : ℝ) = (m : ℝ) * (2 : ℝ) ^ e := by
  rcases hn.1 with ⟨m, e, hm, _, heq⟩
  by_cases he : 0 ≤ e
  · exact ⟨m, e, hm, he, heq⟩
  · have hpos : 0 < (-e).toNat := by omega
    have hpow : (2 : ℝ) ^ (-e).toNat * (2 : ℝ) ^ e = 1 := by
      rw [← zpow_natCast (2 : ℝ) (-e).toNat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [show ((-e).toNat : ℤ) + e = 0 by omega, zpow_zero]
    have hmul : (n : ℝ) * (2 : ℝ) ^ (-e).toNat = (m : ℝ) := by
      rw [heq, mul_assoc, mul_comm ((2 : ℝ) ^ e), hpow, mul_one]
    have hmul_z : n * (2 : ℤ) ^ (-e).toNat = m := by exact_mod_cast hmul
    have hle : |n| ≤ |m| := by
      rw [← hmul_z, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (-e).toNat)]
      have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (-e).toNat := by exact_mod_cast @Nat.one_le_two_pow (-e).toNat
      exact le_mul_of_one_le_right (abs_nonneg n) h1
    exact ⟨n, 0, le_trans hle hm, le_rfl, by simp⟩

private lemma isFloat64_rintZ_of_isFloat64 {x : ℝ} (hx : IsFloat64 x) :
    IsFloat64 (rintZ x : ℝ) := by
  by_cases h52 : (2 : ℝ) ^ (52 : ℤ) ≤ |x|
  · rcases hx.1 with ⟨m, e, hm, _, heq⟩
    have he : 0 ≤ e := by
      by_contra hlt; push Not at hlt
      have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
        have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
          exact_mod_cast (show |m| < (2 : ℤ) ^ 53 by omega)
        rw [Int.cast_abs] at this; exact this.trans_eq (by norm_num)
      have hlt' : |x| < (2 : ℝ) ^ (52 : ℤ) := by
        rw [heq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
        calc |(m : ℝ)| * (2 : ℝ) ^ e
            < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e :=
              mul_lt_mul_of_pos_right hm' (zpow_pos (by norm_num : (0 : ℝ) < 2) e)
          _ ≤ (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1 : ℤ) :=
              mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity)
          _ = (2 : ℝ) ^ (52 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      linarith
    have hxint : x = ((m * (2 : ℤ) ^ e.toNat : ℤ) : ℝ) := by
      rw [heq]; push_cast
      rw [← zpow_natCast (2 : ℝ) e.toNat, show (e.toNat : ℤ) = e by omega]
    have hr : rintZ x = m * (2 : ℤ) ^ e.toNat := by
      rw [hxint]; unfold rintZ
      rw [Int.fract_intCast, if_pos (by norm_num), Int.floor_intCast]
    rw [hr, ← hxint]; exact hx
  · have hrb : |rintZ x| ≤ (2 : ℤ) ^ 52 :=
      rintZ_abs_le (x := x) (B := (2 : ℤ) ^ 52) (by norm_num at h52 ⊢; exact le_of_lt h52)
    have hr_real : |(rintZ x : ℝ)| ≤ (2 : ℝ) ^ (52 : ℤ) := by
      have h' : ((|rintZ x| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 52 : ℤ) : ℝ) := by exact_mod_cast hrb
      rw [Int.cast_abs] at h'; exact h'.trans_eq (by norm_num)
    exact ⟨⟨rintZ x, 0, by omega, by omega, by simp⟩, le_trans hr_real (zpow_le_omegaMax (by norm_num))⟩

private lemma roundRNVal_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have h := rn_exact M hx.1
  unfold roundRNVal; rw [dif_pos (by simpa [h] using hx.2)]; congr 1

lemma double2ll_neg_of_abs_le {x : Float64Val} (hx : x.IsFin)
    (hbd : |x.val| ≤ (2 : ℝ) ^ (62 : ℤ)) : double2ll x.neg = -double2ll x := by
  cases x with
  | finite v hv =>
    change |v| ≤ (2 : ℝ) ^ (62 : ℤ) at hbd
    have hr := rintZ_abs_le (x := v) (B := (2 : ℤ) ^ 62) (by norm_num at hbd ⊢; exact hbd)
    have h1 : -(2 : ℤ) ^ 63 ≤ rintZ v ∧ rintZ v ≤ (2 : ℤ) ^ 63 - 1 := by
      rw [abs_le] at hr; constructor <;> linarith [show (0 : ℤ) < (2 : ℤ) ^ 62 by norm_num]
    have h2 : -(2 : ℤ) ^ 63 ≤ -rintZ v ∧ -rintZ v ≤ (2 : ℤ) ^ 63 - 1 := by
      rw [abs_le] at hr; constructor <;> linarith [show (0 : ℤ) < (2 : ℤ) ^ 62 by norm_num]
    simp only [Float64Val.neg, double2ll, rintZ_neg]
    rw [min_eq_right h2.2, max_eq_right h2.1, min_eq_right h1.2, max_eq_right h1.1]
  | _ => simp [Float64Val.IsFin] at hx

lemma nearestInt128_neg (M : ArithModel) {x : Float64Val} {s : ℤ}
    (hx : x.IsFin) (hs1 : -1022 ≤ s) (hs2 : s ≤ 1023)
    (hbd : |x.val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ)) :
    let a := nearestInt128 M x (pow2i s)
    let b := nearestInt128 M x.neg (pow2i s)
    b.n = -a.n ∧ b.v = u128 (-a.v) ∧ b.rest.abs = a.rest.abs := by
  set f := pow2i s
  have hf_eq : f = .finite ((2 : ℝ) ^ s) (RoundingBallsAux.isFloat64_zpow s (by omega) hs2) :=
    pow2i_eq s hs1 hs2
  have hq_eq : M.mul_rn x.neg f = (M.mul_rn x f).neg := mul_rn_neg_left M x f
  have h124_mem : IsFloat64 ((2 : ℝ) ^ (124 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow 124 (by norm_num) (by norm_num)
  have hq_fin : (M.mul_rn x f).IsFin ∧ |(M.mul_rn x f).val| ≤ (2 : ℝ) ^ (124 : ℤ) := by
    cases x with
    | finite xv hxv =>
      rw [hf_eq, M.mul_rn_eq]
      change |xv * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ) at hbd
      have hle : |M.rn (xv * (2 : ℝ) ^ s)| ≤ (2 : ℝ) ^ (124 : ℤ) := by
        rw [abs_le] at hbd ⊢
        constructor
        · calc -(2 : ℝ) ^ (124 : ℤ) = M.rn (-(2 : ℝ) ^ (124 : ℤ)) :=
                (rn_exact M (isFloat64_neg' h124_mem).1).symm
            _ ≤ M.rn (xv * (2 : ℝ) ^ s) := rn_mono M hbd.1
        · calc M.rn (xv * (2 : ℝ) ^ s) ≤ M.rn ((2 : ℝ) ^ (124 : ℤ)) := rn_mono M hbd.2
            _ = (2 : ℝ) ^ (124 : ℤ) := rn_exact M h124_mem.1
      have hmax : |M.rn (xv * (2 : ℝ) ^ s)| ≤ omegaMax := le_trans hle (zpow_le_omegaMax (by norm_num))
      change (roundRNVal M.rn M.rn_mem (xv * (2 : ℝ) ^ s)).IsFin ∧
        |(roundRNVal M.rn M.rn_mem (xv * (2 : ℝ) ^ s)).val| ≤ (2 : ℝ) ^ (124 : ℤ)
      unfold roundRNVal; rw [dif_pos hmax]
      exact ⟨trivial, hle⟩
    | _ => simp [Float64Val.IsFin] at hx
  set q := M.mul_rn x f
  have hq_neg_val : q.neg.val = -q.val := by cases q <;> simp [Float64Val.neg, Float64Val.val]
  have hy_eq : rintF q.neg = (rintF q).neg := rintF_neg q
  have hr_q : |rintZ q.val| ≤ (2 : ℤ) ^ 124 :=
    rintZ_abs_le (x := q.val) (B := (2 : ℤ) ^ 124) (by norm_num; linarith [hq_fin.2])
  have hy_fin : (rintF q).IsFin ∧ (rintF q).val = (rintZ q.val : ℝ) := by
    cases hqc : q with
    | finite qv hqv =>
      have hr_mem : IsFloat64 (rintZ qv : ℝ) := isFloat64_rintZ_of_isFloat64 hqv
      simp only [rintF, f64, dif_pos hr_mem, Float64Val.IsFin, Float64Val.val, true_and]
    | _ => rw [hqc] at hq_fin; simp [Float64Val.IsFin] at hq_fin
  set y := rintF q
  have hy_abs : |y.val| ≤ (2 : ℝ) ^ (124 : ℤ) := by
    rw [hy_fin.2]
    have h' : ((|rintZ q.val| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 124 : ℤ) : ℝ) := by exact_mod_cast hr_q
    rw [Int.cast_abs] at h'; exact h'.trans_eq (by norm_num)
  have hrest_abs : (if fLt q.neg.abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧ ¬ fEq x.neg float64Zero
      then f64 ((2 : ℝ) ^ (-400 : ℤ)) else M.sub_rn q.neg y.neg).abs =
      (if fLt q.abs (f64 ((2 : ℝ) ^ (-400 : ℤ))) ∧ ¬ fEq x float64Zero
      then f64 ((2 : ℝ) ^ (-400 : ℤ)) else M.sub_rn q y).abs := by
    rw [abs_neg_eq, sub_rn_neg_neg, propext (fEq_neg_zero x)]
    split_ifs <;> simp [abs_neg_eq]
  have hp63n := f64_spec_of_isFloat64 (RoundingBallsAux.isFloat64_zpow (-63) (by norm_num) (by norm_num))
  have hp63p := f64_spec_of_isFloat64 (RoundingBallsAux.isFloat64_zpow 63 (by norm_num) (by norm_num))
  set w1 := M.mul_rn y (f64 ((2 : ℝ) ^ (-63 : ℤ)))
  have hw1_fin : w1.IsFin ∧ w1.val = y.val * (2 : ℝ) ^ (-63 : ℤ) ∧ |w1.val| ≤ (2 : ℝ) ^ (61 : ℤ) := by
    cases hyc : y with
    | finite yv hyv =>
      rw [hyc] at hy_abs hy_fin
      change |yv| ≤ (2 : ℝ) ^ (124 : ℤ) at hy_abs
      have hmul_bd : |yv * (2 : ℝ) ^ (-63 : ℤ)| ≤ (2 : ℝ) ^ (61 : ℤ) := by
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
        calc |yv| * (2 : ℝ) ^ (-63 : ℤ)
            ≤ (2 : ℝ) ^ (124 : ℤ) * (2 : ℝ) ^ (-63 : ℤ) :=
              mul_le_mul_of_nonneg_right hy_abs (by positivity)
          _ = (2 : ℝ) ^ (61 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hmem : IsFloat64Unbounded (yv * (2 : ℝ) ^ (-63 : ℤ)) := by
        have hy_int : IsFloat64 (rintZ q.val : ℝ) := by
          have : yv = (rintZ q.val : ℝ) := hy_fin.2
          rwa [← this]
        rcases isFloat64_int_repr hy_int with ⟨m, e, hm, he, heq⟩
        have hy_eq_m : yv = (m : ℝ) * (2 : ℝ) ^ e := hy_fin.2.trans heq
        refine ⟨m, e - 63, hm, by omega, ?_⟩
        rw [hy_eq_m, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2
      have heq_f : w1 = .finite (yv * (2 : ℝ) ^ (-63 : ℤ)) ⟨hmem, le_trans hmul_bd (zpow_le_omegaMax (by norm_num))⟩ := by
        change M.mul_rn y (f64 ((2 : ℝ) ^ (-63 : ℤ))) = _
        have hp := show f64 ((2 : ℝ) ^ (-63 : ℤ)) = .finite ((2 : ℝ) ^ (-63 : ℤ))
            (RoundingBallsAux.isFloat64_zpow (-63) (by norm_num) (by norm_num)) from dif_pos _
        rw [hyc, hp, M.mul_rn_eq]; exact roundRNVal_exact M ⟨hmem, le_trans hmul_bd (zpow_le_omegaMax (by norm_num))⟩
      rw [heq_f]; exact ⟨trivial, rfl, hmul_bd⟩
    | _ => rw [hyc] at hy_fin; simp [Float64Val.IsFin] at hy_fin
  set y1 := rintF w1
  have hy1_fin : y1.IsFin ∧ y1.val = (rintZ w1.val : ℝ) ∧ |y1.val| ≤ (2 : ℝ) ^ (61 : ℤ) := by
    have hrb : |rintZ w1.val| ≤ (2 : ℤ) ^ 61 :=
      rintZ_abs_le (x := w1.val) (B := (2 : ℤ) ^ 61) (by norm_num; linarith [hw1_fin.2.2])
    have hrb_real : |(rintZ w1.val : ℝ)| ≤ (2 : ℝ) ^ (61 : ℤ) := by
      have h' : ((|rintZ w1.val| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ 61 : ℤ) : ℝ) := by exact_mod_cast hrb
      rw [Int.cast_abs] at h'; exact h'.trans_eq (by norm_num)
    cases hw1c : w1 with
    | finite wv hwv =>
      have hmem : IsFloat64 (rintZ wv : ℝ) := isFloat64_rintZ_of_isFloat64 hwv
      rw [hw1c] at hrb_real
      change |(rintZ wv : ℝ)| ≤ (2 : ℝ) ^ (61 : ℤ) at hrb_real
      have hy1_eq : y1 = .finite (rintZ wv : ℝ) hmem := by
        show rintF w1 = _; rw [hw1c, rintF, f64, dif_pos hmem]
      rw [hy1_eq]; exact ⟨trivial, rfl, hrb_real⟩
    | _ => rw [hw1c] at hw1_fin; simp [Float64Val.IsFin] at hw1_fin
  have hy1_bd62 : |y1.val| ≤ (2 : ℝ) ^ (62 : ℤ) :=
    le_trans hy1_fin.2.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  set y0 := M.fma_rn y1.neg (f64 ((2 : ℝ) ^ (63 : ℤ))) y
  have hy0_fin : y0.IsFin ∧ |y0.val| ≤ (2 : ℝ) ^ (62 : ℤ) := by
    have hdiff_bd : |(-y1.val) * (2 : ℝ) ^ (63 : ℤ) + y.val| ≤ (2 : ℝ) ^ (62 : ℤ) := by
      have hclose : |(rintZ w1.val : ℝ) - w1.val| ≤ 1 / 2 := by
        unfold rintZ
        have hfl := Int.floor_add_fract w1.val
        split_ifs with h1 h2 h3
        · rw [abs_le]; constructor <;> linarith [Int.fract_nonneg w1.val]
        · push_cast; rw [abs_le]; constructor <;> linarith [Int.fract_lt_one w1.val]
        · have : Int.fract w1.val = 1 / 2 := by linarith
          rw [abs_le]; constructor <;> linarith
        · push_cast; have : Int.fract w1.val = 1 / 2 := by linarith
          rw [abs_le]; constructor <;> linarith
      have heq : (-y1.val) * (2 : ℝ) ^ (63 : ℤ) + y.val = -((rintZ w1.val : ℝ) - w1.val) * (2 : ℝ) ^ (63 : ℤ) := by
        rw [hy1_fin.2.1, hw1_fin.2.1]
        have : (2 : ℝ) ^ (-63 : ℤ) * (2 : ℝ) ^ (63 : ℤ) = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        linarith [show y.val * (2 : ℝ) ^ (-63 : ℤ) * (2 : ℝ) ^ (63 : ℤ) = y.val by rw [mul_assoc, this, mul_one]]
      rw [heq, abs_mul, abs_neg, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      calc |(rintZ w1.val : ℝ) - w1.val| * (2 : ℝ) ^ (63 : ℤ)
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (63 : ℤ) := mul_le_mul_of_nonneg_right hclose (by positivity)
        _ = (2 : ℝ) ^ (62 : ℤ) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hp := show f64 ((2 : ℝ) ^ (63 : ℤ)) = .finite ((2 : ℝ) ^ (63 : ℤ))
        (RoundingBallsAux.isFloat64_zpow 63 (by norm_num) (by norm_num)) from dif_pos _
    cases hy1c : y1 with
    | finite u1 hu1 =>
      cases hyc : y with
      | finite uy huy =>
        rw [hy1c, hyc] at hdiff_bd
        change |(-u1) * (2 : ℝ) ^ (63 : ℤ) + uy| ≤ (2 : ℝ) ^ (62 : ℤ) at hdiff_bd
        have hle : |M.rn ((-u1) * (2 : ℝ) ^ (63 : ℤ) + uy)| ≤ (2 : ℝ) ^ (62 : ℤ) := by
          rw [abs_le] at hdiff_bd ⊢
          have hm62 := RoundingBallsAux.isFloat64_zpow 62 (by norm_num) (by norm_num)
          exact ⟨by calc -(2 : ℝ) ^ (62 : ℤ) = M.rn (-(2 : ℝ) ^ (62 : ℤ)) := (rn_exact M (isFloat64_neg' hm62).1).symm
                      _ ≤ _ := rn_mono M hdiff_bd.1,
                 by calc _ ≤ M.rn ((2 : ℝ) ^ (62 : ℤ)) := rn_mono M hdiff_bd.2
                      _ = (2 : ℝ) ^ (62 : ℤ) := rn_exact M hm62.1⟩
        show (M.fma_rn y1.neg (f64 ((2 : ℝ) ^ (63 : ℤ))) y).IsFin ∧
          |(M.fma_rn y1.neg (f64 ((2 : ℝ) ^ (63 : ℤ))) y).val| ≤ (2 : ℝ) ^ (62 : ℤ)
        rw [hy1c, hyc, hp, M.fma_rn_eq]
        change (roundRNVal M.rn M.rn_mem ((-u1) * (2 : ℝ) ^ (63 : ℤ) + uy)).IsFin ∧
          |(roundRNVal M.rn M.rn_mem ((-u1) * (2 : ℝ) ^ (63 : ℤ) + uy)).val| ≤ (2 : ℝ) ^ (62 : ℤ)
        unfold roundRNVal; rw [dif_pos (le_trans hle (zpow_le_omegaMax (by norm_num)))]
        exact ⟨trivial, hle⟩
      | _ => simp [hyc, Float64Val.IsFin] at hy_fin
    | _ => simp [hy1c, Float64Val.IsFin] at hy1_fin
  have hdv1 := double2ll_neg_of_abs_le hy1_fin.1 hy1_bd62
  have hdv0 := double2ll_neg_of_abs_le hy0_fin.1 hy0_fin.2
  have hy1_neg_eq : rintF (M.mul_rn y.neg (f64 ((2 : ℝ) ^ (-63 : ℤ)))) = y1.neg := by
    rw [mul_rn_neg_left, rintF_neg]
  have hy0_neg_eq : M.fma_rn y1.neg.neg (f64 ((2 : ℝ) ^ (63 : ℤ))) y.neg = y0.neg :=
    fma_rn_neg_neg_neg M (by cases hy1c : y1 <;> rw [hy1c] at hy1_fin <;> simp [Float64Val.neg, Float64Val.IsFin] at hy1_fin ⊢) hp63p.1 hy_fin.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [nearestInt128, show M.mul_rn x.neg f = q.neg from hq_eq, hq_neg_val, rintZ_neg]; rfl
  · simp only [nearestInt128, show M.mul_rn x.neg f = q.neg from hq_eq, hy_eq, hy1_neg_eq, hy0_neg_eq, hdv1, hdv0]
    change u128 ((-double2ll y1) * (2 : ℤ) ^ 63 + -double2ll y0) = u128 (-(u128 (double2ll y1 * (2 : ℤ) ^ 63 + double2ll y0)))
    simp only [u128, show (-double2ll y1) * (2 : ℤ) ^ 63 + -double2ll y0 = -(double2ll y1 * (2 : ℤ) ^ 63 + double2ll y0) by ring]
    omega
  · simpa only [nearestInt128, show M.mul_rn x.neg f = q.neg from hq_eq, hy_eq] using hrest_abs

lemma rowSign_toIntegers_eq (M : ArithModel) (Lb : ArithLibsV5) (R : Row)
    (hnoexp : R.innerExp = none) (bits : ℕ) (given : Option ℤ) (quantise conj : Bool) (sg : ℤ) :
    let R' : Row := { R with innerSign := sg }
    toIntegers M Lb R' bits given quantise conj = toIntegers M Lb R bits given quantise conj ∧
    (ToIntegersNoReport M Lb R' bits given ↔ ToIntegersNoReport M Lb R bits given) := by
  have hsh : ∀ a, ({ R with innerSign := sg } : Row).shift a = R.shift a := by
    intro a; simp [Row.shift, hnoexp]
  have hex : ∀ s a, ({ R with innerSign := sg } : Row).ex s a = R.ex s a := by
    intro s a; simp [Row.ex, hsh]
  have hsz : ∀ a, rowSize M { R with innerSign := sg } a = rowSize M R a := by
    intro a; simp [rowSize, hnoexp]
  have hrss : ∀ f st, rowSquareSum M { R with innerSign := sg } f st = rowSquareSum M R f st := by
    intro f st; simp [rowSquareSum, Row.nVals, hsz]
  have hnm : rowNorm M Lb { R with innerSign := sg } = rowNorm M Lb R := by
    unfold rowNorm; simp only [show ({ R with innerSign := sg } : Row).nVals = R.nVals from rfl, hrss]
  have hnh : ∀ s a, rowNearHi M { R with innerSign := sg } s a = rowNearHi M R s a := by
    intro s a; simp [rowNearHi, hex]
  have hnl : ∀ s a, rowNearLo M { R with innerSign := sg } s a = rowNearLo M R s a := by
    intro s a; simp [rowNearLo, hex]
  have hre : ∀ s a, rowRestEntry M { R with innerSign := sg } s a = rowRestEntry M R s a := by
    intro s a; simp [rowRestEntry, hnh, hnl]
  have hrp : ∀ s k, rowPartial M { R with innerSign := sg } s k = rowPartial M R s k := by
    intro s k
    unfold rowPartial
    dsimp only
    simp only [show ({ R with innerSign := sg } : Row).nVals = R.nVals from rfl, hre]
  have hrho : ∀ s nm, rowRho M Lb { R with innerSign := sg } s nm = rowRho M Lb R s nm := by
    intro s nm; simp [rowRho, hrp]
  have hrwv : ∀ s c a, rowWordV M { R with innerSign := sg } s c a = rowWordV M R s c a := by
    intro s c a
    unfold rowWordV
    dsimp only
    simp only [show ({ R with innerSign := sg } : Row).nVals = R.nVals from rfl, hnh, hnl]
  exact ⟨by simp [toIntegers, hnm, hrho, hnh, hnl, hrwv, hex],
         by simp only [ToIntegersNoReport]; rw [hnm, hrho, hnoexp]⟩

def rowConj (R : Row) : Row :=
  { R with
    hi := fun a => if R.cx ∧ a % 2 = 1 then (R.hi a).neg else R.hi a
    lo := R.lo.map fun l a => if R.cx ∧ a % 2 = 1 then (l a).neg else l a
    innerSign := 1 }

lemma rowConj_spec (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (bits : ℕ)
    (hnoexp : R.innerExp = none) (hsign : R.innerSign = 1 ∨ R.innerSign = -1)
    (hO : OutsideFactsV5 M Lb) (hnor : ToIntegersNoReport M Lb R bits none) :
    let L := toIntegers M Lb R bits none false R.cx
    let A := toIntegers M Lb (rowConj R) bits none false false
    ToIntegersNoReport M Lb (rowConj R) bits none ∧
    A.cx = L.cx ∧ A.inner = L.inner ∧ A.bits = L.bits ∧ A.rowExp = L.rowExp ∧
    A.norm = L.norm ∧ A.restBefore = L.restBefore ∧ A.rest = L.rest ∧ A.intNorm = L.intNorm ∧
    A.word = L.word ∧
    (∀ a < R.nVals, A.n a = if R.cx ∧ a % 2 = 1 then -L.n a else L.n a) := by
  set Rc := rowConj R
  have hsh : ∀ a, Rc.shift a = 0 := fun _ => by simp [Rc, rowConj, Row.shift, hnoexp]
  have hshR : ∀ a, R.shift a = 0 := fun _ => by simp [Row.shift, hnoexp]
  have hsz : ∀ a, rowSize M Rc a = rowSize M R a := by
    intro a; simp only [rowSize, Rc, rowConj, hnoexp]
    cases R.lo with
    | none => simp only [Option.map_none]; split_ifs <;> simp [abs_neg_eq]
    | some l => simp only [Option.map_some]; split_ifs <;> simp [abs_neg_eq]
  have hnm : rowNorm M Lb Rc = rowNorm M Lb R := by
    have hrss : ∀ f st, rowSquareSum M Rc f st = rowSquareSum M R f st := by
      intro f st; unfold rowSquareSum
      simp only [show Rc.nVals = R.nVals from rfl, hsz]
    unfold rowNorm; simp only [show Rc.nVals = R.nVals from rfl, hrss]
  set norm := rowNorm M Lb R
  set s := rowExpOf M bits norm none
  have h101 := rnd_101 M Lb R hO hsign (fun p hp => by simp [hnoexp] at hp) hnor.2.2.2.1
  have hs_lo : -480 ≤ s := hnor.2.2.2.2.2.1
  have hs_hi : s ≤ 480 := hnor.2.2.2.2.1
  have hbits_le : bits ≤ 124 := hnor.2.1
  have hword_bd : ∀ a < R.nVals,
      |(R.hi a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ) ∧
      (∀ l, R.lo = some l → |(l a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ)) := by
    intro a ha
    have hnorm_mul : norm.val * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (124 : ℤ) := by
      have hfLe : fLe (M.add_ru (M.mul_ru norm (pow2i s)) (rowRho M Lb R s norm)) (pow2i (bits : ℤ)) :=
        hnor.2.2.2.2.2.2
      have hrho_nn : 0 ≤ (rowRho M Lb R s norm).val :=
        (rnd_102 M Lb R bits none false R.cx hO hsign hnor).2.1
      have hrho_fin : (rowRho M Lb R s norm).IsFin :=
        (rnd_102 M Lb R bits none false R.cx hO hsign hnor).1
      have hps : pow2i s = .finite ((2 : ℝ) ^ s) (RoundingBallsAux.isFloat64_zpow s (by omega) (by omega)) :=
        pow2i_eq s (by omega) (by omega)
      have hpb : pow2i (bits : ℤ) = .finite ((2 : ℝ) ^ (bits : ℤ))
          (RoundingBallsAux.isFloat64_zpow (bits : ℤ) (by omega) (by omega)) :=
        pow2i_eq (bits : ℤ) (by omega) (by omega)
      have hmul_nni : NonNegOrInf (M.mul_ru norm (pow2i s)) :=
        nonNegOrInf_mul_ru M (nonNegOrInf_of_fin_nonneg h101.1 h101.2.1)
          (by rw [hps]; exact nonNegOrInf_of_fin_nonneg trivial (zpow_nonneg (by norm_num) s))
      have hadd_nni : NonNegOrInf (M.add_ru (M.mul_ru norm (pow2i s)) (rowRho M Lb R s norm)) :=
        nonNegOrInf_add_ru M hmul_nni (nonNegOrInf_of_fin_nonneg hrho_fin hrho_nn)
      have hadd_fin : (M.add_ru (M.mul_ru norm (pow2i s)) (rowRho M Lb R s norm)).IsFin := by
        rw [hpb] at hfLe
        cases ha_c : M.add_ru (M.mul_ru norm (pow2i s)) (rowRho M Lb R s norm) with
        | finite _ _ => trivial
        | posInf => simp [ha_c, fLe] at hfLe
        | negInf => exact absurd ha_c hadd_nni.1
        | nan => simp [ha_c, fLe] at hfLe
      have hmul_fin : (M.mul_ru norm (pow2i s)).IsFin := (isFin_add_ru_args hadd_fin).1
      have hmul_val := mul_ru_val_of_nonneg M h101.1 (by rw [hps]; trivial)
        h101.2.1 (by rw [hps]; exact zpow_nonneg (by norm_num) s) hmul_fin
      have hadd_val := add_ru_val_of_nonneg M hmul_fin hrho_fin (hmul_nni.2 hmul_fin) hrho_nn hadd_fin
      have hadd_le : (M.add_ru (M.mul_ru norm (pow2i s)) (rowRho M Lb R s norm)).val ≤ (2 : ℝ) ^ (bits : ℤ) := by
        rw [hpb] at hfLe
        cases ha_c : M.add_ru (M.mul_ru norm (pow2i s)) (rowRho M Lb R s norm) with
        | finite v hv => simpa [ha_c, fLe, Float64Val.val] using hfLe
        | _ => simp [ha_c, Float64Val.IsFin] at hadd_fin
      have h1 : norm.val * (2 : ℝ) ^ s ≤ M.ru (norm.val * (2 : ℝ) ^ s) := M.ru_ge _
      have h2 : (M.mul_ru norm (pow2i s)).val = M.ru (norm.val * (2 : ℝ) ^ s) := by
        rw [hmul_val, hps]; rfl
      have h3 : (M.mul_ru norm (pow2i s)).val + (rowRho M Lb R s norm).val ≤
          M.ru ((M.mul_ru norm (pow2i s)).val + (rowRho M Lb R s norm).val) := M.ru_ge _
      have h4 : (2 : ℝ) ^ (bits : ℤ) ≤ (2 : ℝ) ^ (124 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [h1, h2, h3, hadd_val, hadd_le, h4, hrho_nn]
    have hsum_le := h101.2.2.2
    have hterm_le : (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 ≤
        norm.val ^ 2 := by
      have := Finset.single_le_sum (f := fun k =>
        (|(R.hi k).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l k).val|)) ^ 2 *
          (4 : ℝ) ^ (R.shift k))
        (fun k _ => by positivity) (Finset.mem_range.mpr ha)
      simpa [hshR] using le_trans this hsum_le
    have hsum_abs_le : |(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ≤
        norm.val := by
      have hlhs : 0 ≤ |(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
        cases R.lo <;> positivity
      nlinarith [h101.2.1]
    constructor
    · rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) s)]
      have hhi_le : |(R.hi a).val| ≤ norm.val := by
        cases hlo : R.lo with
        | none => simpa [hlo] using hsum_abs_le
        | some l => linarith [show 0 ≤ |(l a).val| by positivity, show |(R.hi a).val| + |(l a).val| ≤ norm.val by simpa [hlo] using hsum_abs_le]
      exact le_trans (mul_le_mul_of_nonneg_right hhi_le (by positivity)) hnorm_mul
    · intro l hl
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) s)]
      have hl_le : |(l a).val| ≤ norm.val := by
        linarith [show 0 ≤ |(R.hi a).val| by positivity, show |(R.hi a).val| + |(l a).val| ≤ norm.val by simpa [hl] using hsum_abs_le]
      exact le_trans (mul_le_mul_of_nonneg_right hl_le (by positivity)) hnorm_mul
  have hnear_hi : ∀ a < R.nVals,
      (rowNearHi M Rc s a).n = (if R.cx ∧ a % 2 = 1 then -(rowNearHi M R s a).n else (rowNearHi M R s a).n) ∧
      (rowNearHi M Rc s a).v = (if R.cx ∧ a % 2 = 1 then u128 (-(rowNearHi M R s a).v) else (rowNearHi M R s a).v) ∧
      (rowNearHi M Rc s a).rest.abs = (rowNearHi M R s a).rest.abs := by
    intro a ha
    have hhi_fin := (h101.2.2.1 a ha).1
    simp only [rowNearHi, Row.ex, hsh, hshR, add_zero]
    simp only [Rc, rowConj]
    by_cases hc : R.cx ∧ a % 2 = 1
    · simp only [if_pos hc]
      exact nearestInt128_neg M hhi_fin (by omega) (by omega) (hword_bd a ha).1
    · simp [hc]
  have hnear_lo : ∀ a < R.nVals,
      (rowNearLo M Rc s a).n = (if R.cx ∧ a % 2 = 1 then -(rowNearLo M R s a).n else (rowNearLo M R s a).n) ∧
      (rowNearLo M Rc s a).v = (if R.cx ∧ a % 2 = 1 then u128 (-(rowNearLo M R s a).v) else (rowNearLo M R s a).v) ∧
      (rowNearLo M Rc s a).rest.abs = (rowNearLo M R s a).rest.abs := by
    intro a ha
    simp only [rowNearLo, Row.ex, hsh, hshR, add_zero]
    simp only [Rc, rowConj]
    cases hlo : R.lo with
    | none => simp only [Option.map_none, nearestNone]; split_ifs <;> simp [u128]
    | some l =>
      simp only [Option.map_some]
      have hl_fin := (h101.2.2.1 a ha).2 l hlo
      by_cases hc : R.cx ∧ a % 2 = 1
      · simp only [if_pos hc]
        exact nearestInt128_neg M hl_fin (by omega) (by omega) ((hword_bd a ha).2 l hlo)
      · simp [hc]
  have hrest_eq : ∀ a < R.nVals, rowRestEntry M Rc s a = rowRestEntry M R s a := by
    intro a ha; simp [rowRestEntry, (hnear_hi a ha).2.2, (hnear_lo a ha).2.2]
  have hrp_eq : ∀ k, rowPartial M Rc s k = rowPartial M R s k := by
    intro k; simp only [rowPartial, show Rc.cx = R.cx from rfl, show Rc.nVals = R.nVals from rfl]
    congr 1; funext lane
    have hcongr : ∀ (l : List ℕ) (acc : Float64Val), (∀ a ∈ l, a < R.nVals) →
        l.foldl (fun sq a => M.fma_ru (rowRestEntry M Rc s a) (rowRestEntry M Rc s a) sq) acc =
        l.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) acc := by
      intro l acc hl
      induction l generalizing acc with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.foldl_cons, hrest_eq a (hl a (by simp))]
        exact ih _ (fun b hb => hl b (by simp [hb]))
    exact hcongr _ _ (fun a ha => by simpa using (List.mem_filter.mp ha).2)
  have hrho_eq : rowRho M Lb Rc s norm = rowRho M Lb R s norm := by
    simp [rowRho, show Rc.inner = R.inner from rfl, hrp_eq]
  have hnor_c : ToIntegersNoReport M Lb Rc bits none := by
    simp only [ToIntegersNoReport, hnm, show Rc.innerExp = none from hnoexp]
    exact ⟨hnor.1, hnor.2.1, trivial, hnor.2.2.2.1, hnor.2.2.2.2.1, hnor.2.2.2.2.2.1,
           by simpa [s, norm, hrho_eq] using hnor.2.2.2.2.2.2⟩
  have hword_eq : ∀ a t, offsetWord (nWords bits) (rowWordV M Rc s false a) t =
      offsetWord (nWords bits) (rowWordV M R s R.cx a) t := by
    intro a t; congr 1
    simp only [rowWordV, show Rc.nVals = R.nVals from rfl, show Rc.cx = R.cx from rfl]
    by_cases ha : a < R.nVals
    · rw [if_pos ha, if_pos ha]
      have hhi := (hnear_hi a ha).2.1
      have hlo := (hnear_lo a ha).2.1
      by_cases hc : R.cx ∧ a % 2 = 1
      · simp only [if_pos hc] at hhi hlo ⊢
        simp only [Bool.false_eq_true, and_false, if_false, hhi, hlo, u128]
        rw [if_pos ⟨hc.1, hc.2, hc.1⟩]
        rw [← Int.add_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero,
            show -(rowNearHi M R s a).v + -(rowNearLo M R s a).v -
                -(((rowNearHi M R s a).v + (rowNearLo M R s a).v) % (2 : ℤ) ^ 128) =
              -((rowNearHi M R s a).v + (rowNearLo M R s a).v) +
                ((rowNearHi M R s a).v + (rowNearLo M R s a).v) % (2 : ℤ) ^ 128 by ring,
            Int.add_emod, Int.emod_emod, ← Int.add_emod, neg_add_cancel, Int.zero_emod]
      · simp only [if_neg hc] at hhi hlo ⊢
        simp only [Bool.false_eq_true, and_false, if_false, hhi, hlo]
        by_cases hcx : R.cx = true
        · have ha2 : ¬ a % 2 = 1 := fun h => hc ⟨hcx, h⟩
          simp [hcx, ha2]
        · simp [hcx]
    · simp [ha]
  refine ⟨hnor_c, rfl, rfl, rfl, ?_, hnm, ?_, ?_, ?_, ?_, ?_⟩
  · simp [toIntegers, hnm, norm]
  · simp [toIntegers, hnm, hrho_eq, norm, s]
  · simp [toIntegers, hnm, hrho_eq, norm, s]
  · simp [toIntegers, hnm, hrho_eq, norm, s]
  · funext a t; simp only [toIntegers, hnm, norm]; exact hword_eq a t
  · intro a ha
    have hhi := (hnear_hi a ha).1
    have hlo := (hnear_lo a ha).1
    simp only [toIntegers, hnm, norm]
    change (rowNearHi M Rc s a).n + (rowNearLo M Rc s a).n =
      if R.cx ∧ a % 2 = 1 then -((rowNearHi M R s a).n + (rowNearLo M R s a).n)
      else (rowNearHi M R s a).n + (rowNearLo M R s a).n
    rw [hhi, hlo]; split_ifs <;> omega

private lemma list_map_sum_eq_finset_sum {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → ℝ) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a r ih =>
    have hnr : a ∉ r := (List.nodup_cons.mp hnd).1
    have hrnd : r.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (mt List.mem_toFinset.mp hnr), ih hrnd]

lemma foldl_fma_ru_bound (M : ArithModel) (l : List ℕ) (f : ℕ → Float64Val) (acc : Float64Val)
    (hf : ∀ a ∈ l, NonNegOrInf (f a)) (hacc : NonNegOrInf acc)
    (hres : (l.foldl (fun sq a => M.fma_ru (f a) (f a) sq) acc).IsFin) :
    acc.IsFin ∧ (∀ a ∈ l, (f a).IsFin) ∧
    (l.foldl (fun sq a => M.fma_ru (f a) (f a) sq) acc).val ≤
      (1 + 2 * u) ^ l.length *
        (acc.val + (l.map fun a => (f a).val ^ 2).sum + (l.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
  induction l generalizing acc with
  | nil => simpa using hres
  | cons a rest ih =>
    simp only [List.foldl_cons] at hres ⊢
    have hfa := hf a (by simp)
    have hacc'_nni := nonNegOrInf_fma_ru M hfa hfa hacc
    obtain ⟨hacc'_fin, hrest_fin, hbd⟩ :=
      ih (M.fma_ru (f a) (f a) acc) (fun b hb => hf b (by simp [hb])) hacc'_nni hres
    obtain ⟨hfa_fin, _, hacc_fin⟩ := isFin_fma_ru_args hacc'_fin
    have hv := fma_ru_val_of_nonneg M hfa_fin hfa_fin hacc_fin
      (hfa.2 hfa_fin) (hfa.2 hfa_fin) (hacc.2 hacc_fin) hacc'_fin
    have hru := ru_le_any M (x := (f a).val * (f a).val + acc.val)
      (add_nonneg (mul_nonneg (hfa.2 hfa_fin) (hfa.2 hfa_fin)) (hacc.2 hacc_fin))
    have hacc'_le : (M.fma_ru (f a) (f a) acc).val ≤
        (1 + 2 * u) * (acc.val + (f a).val ^ 2 + (2 : ℝ) ^ (-1074 : ℤ)) := by
      rw [hv]
      have hsq : (f a).val * (f a).val = (f a).val ^ 2 := by ring
      have hu_nn : 0 ≤ 2 * u := by unfold u; positivity
      have heta_pos : 0 ≤ (2 : ℝ) ^ (-1074 : ℤ) := by positivity
      linarith [hru, hsq, mul_nonneg hu_nn heta_pos]
    have hsum_nn : 0 ≤ (rest.map fun b => (f b).val ^ 2).sum :=
      List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact sq_nonneg _)
    have h1u_ge : 1 ≤ 1 + 2 * u := by unfold u; norm_num
    have hlen_nn : 0 ≤ (rest.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by positivity
    refine ⟨hacc_fin, fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; exact hfa_fin; exact hrest_fin b hb', ?_⟩
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    calc (rest.foldl (fun sq a => M.fma_ru (f a) (f a) sq) (M.fma_ru (f a) (f a) acc)).val
        ≤ (1 + 2 * u) ^ rest.length *
            ((M.fma_ru (f a) (f a) acc).val + (rest.map fun b => (f b).val ^ 2).sum +
              (rest.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := hbd
      _ ≤ (1 + 2 * u) ^ rest.length *
            ((1 + 2 * u) * (acc.val + (f a).val ^ 2 + (2 : ℝ) ^ (-1074 : ℤ)) +
              (1 + 2 * u) * ((rest.map fun b => (f b).val ^ 2).sum +
                (rest.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ))) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
          nlinarith [hacc'_le, hsum_nn, hlen_nn, h1u_ge]
      _ = (1 + 2 * u) ^ rest.length * (1 + 2 * u) *
            (acc.val + ((f a).val ^ 2 + (rest.map fun b => (f b).val ^ 2).sum) +
              ((rest.length : ℝ) + 1) * (2 : ℝ) ^ (-1074 : ℤ)) := by ring

lemma foldl_add_ru_bound (M : ArithModel) (l : List ℕ) (f : ℕ → Float64Val) (acc : Float64Val)
    (hf : ∀ a ∈ l, NonNegOrInf (f a)) (hacc : NonNegOrInf acc)
    (hres : (l.foldl (fun s a => M.add_ru s (f a)) acc).IsFin) :
    acc.IsFin ∧ (∀ a ∈ l, (f a).IsFin) ∧
    (l.foldl (fun s a => M.add_ru s (f a)) acc).val ≤
      (1 + 2 * u) ^ l.length * (acc.val + (l.map fun a => (f a).val).sum) := by
  induction l generalizing acc with
  | nil => simpa using hres
  | cons a rest ih =>
    simp only [List.foldl_cons] at hres ⊢
    have hfa := hf a (by simp)
    have hacc'_nni := nonNegOrInf_add_ru M hacc hfa
    obtain ⟨hacc'_fin, hrest_fin, hbd⟩ :=
      ih (M.add_ru acc (f a)) (fun b hb => hf b (by simp [hb])) hacc'_nni hres
    obtain ⟨hacc_fin, hfa_fin⟩ := isFin_add_ru_args hacc'_fin
    have hv := add_ru_val_of_nonneg M hacc_fin hfa_fin (hacc.2 hacc_fin) (hfa.2 hfa_fin) hacc'_fin
    have hru := ru_add_le_of_fin M (isFloat64Unbounded_of_isFin hacc_fin)
      (isFloat64Unbounded_of_isFin hfa_fin) (hacc.2 hacc_fin) (hfa.2 hfa_fin)
    have hsum_nn : 0 ≤ (rest.map fun b => (f b).val).sum :=
      List.sum_nonneg (fun r hr => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
        exact (hf b (by simp [hb])).2 (hrest_fin b hb))
    have h1u_ge : 1 ≤ 1 + 2 * u := by unfold u; norm_num
    refine ⟨hacc_fin, fun b hb => by rcases List.mem_cons.mp hb with rfl | hb'; exact hfa_fin; exact hrest_fin b hb', ?_⟩
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [pow_succ]
    calc (rest.foldl (fun s a => M.add_ru s (f a)) (M.add_ru acc (f a))).val
        ≤ (1 + 2 * u) ^ rest.length *
            ((M.add_ru acc (f a)).val + (rest.map fun b => (f b).val).sum) := hbd
      _ ≤ (1 + 2 * u) ^ rest.length *
            ((1 + 2 * u) * (acc.val + (f a).val) +
              (1 + 2 * u) * (rest.map fun b => (f b).val).sum) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
          rw [hv]; nlinarith [hru, hsum_nn, h1u_ge]
      _ = (1 + 2 * u) ^ rest.length * (1 + 2 * u) *
            (acc.val + ((f a).val + (rest.map fun b => (f b).val).sum)) := by ring

lemma warpStep_bound (M : ArithModel) (d : ℕ) (s : ℕ → Float64Val) (hs : ∀ k, NonNegOrInf (s k))
    (B : ℕ → ℝ) (_hB_nn : ∀ k, 0 ≤ B k) (hbound : ∀ k, (s k).IsFin → (s k).val ≤ B k) :
    ∀ k, (warpStep M d s k).IsFin →
      (s k).IsFin ∧ (s (k ^^^ d)).IsFin ∧
      (warpStep M d s k).val ≤ (1 + 2 * u) * (B k + B (k ^^^ d)) := by
  intro k hf
  obtain ⟨h1, h2⟩ := isFin_add_ru_args hf
  have hv := add_ru_val_of_nonneg M h1 h2 ((hs k).2 h1) ((hs (k ^^^ d)).2 h2) hf
  have hru := ru_add_le_of_fin M (isFloat64Unbounded_of_isFin h1) (isFloat64Unbounded_of_isFin h2)
    ((hs k).2 h1) ((hs (k ^^^ d)).2 h2)
  exact ⟨h1, h2, by
    unfold warpStep; rw [hv]
    exact le_trans hru (mul_le_mul_of_nonneg_left (add_le_add (hbound k h1) (hbound (k ^^^ d) h2))
      (by unfold u; positivity))⟩

lemma warpSumRU_bound (M : ArithModel) (s : ℕ → Float64Val) (hs : ∀ k, NonNegOrInf (s k))
    (B : ℕ → ℝ) (_hB_nn : ∀ k, 0 ≤ B k) (hbound : ∀ k < 32, (s k).IsFin → (s k).val ≤ B k)
    (hf : (warpSumRU M s 0).IsFin) :
    (∀ k < 32, (s k).IsFin) ∧
    (warpSumRU M s 0).val ≤ (1 + 2 * u) ^ 5 * ∑ k ∈ Finset.range 32, B k := by
  let s4 := warpStep M 16 s
  let s3 := warpStep M 8 s4
  let s2 := warpStep M 4 s3
  let s1 := warpStep M 2 s2
  have hs4 : ∀ k, NonNegOrInf (s4 k) := fun k => nonNegOrInf_add_ru M (hs k) (hs (k ^^^ 16))
  have hs3 : ∀ k, NonNegOrInf (s3 k) := fun k => nonNegOrInf_add_ru M (hs4 k) (hs4 (k ^^^ 8))
  have hs2 : ∀ k, NonNegOrInf (s2 k) := fun k => nonNegOrInf_add_ru M (hs3 k) (hs3 (k ^^^ 4))
  have hs1 : ∀ k, NonNegOrInf (s1 k) := fun k => nonNegOrInf_add_ru M (hs2 k) (hs2 (k ^^^ 2))
  have h1u : 0 ≤ 1 + 2 * u := by unfold u; positivity
  have hxor_lt : ∀ a b, a < 32 → b < 32 → a ^^^ b < 32 := by
    intro a b ha hb
    have ha' : a < 2 ^ 5 := by omega
    have hb' : b < 2 ^ 5 := by omega
    exact Nat.xor_lt_two_pow ha' hb'
  have step_fin : ∀ (d : ℕ) (hd : d < 32) (t : ℕ → Float64Val) (k : ℕ),
      (warpStep M d t k).IsFin → (t k).IsFin ∧ (t (k ^^^ d)).IsFin :=
    fun _ _ _ _ h => isFin_add_ru_args h
  have step_val : ∀ (d : ℕ) (t : ℕ → Float64Val) (ht : ∀ k, NonNegOrInf (t k)) (k : ℕ),
      (warpStep M d t k).IsFin →
      (warpStep M d t k).val ≤ (1 + 2 * u) * ((t k).val + (t (k ^^^ d)).val) := by
    intro d t ht k h
    obtain ⟨h1, h2⟩ := isFin_add_ru_args h
    unfold warpStep
    rw [add_ru_val_of_nonneg M h1 h2 ((ht k).2 h1) ((ht (k ^^^ d)).2 h2) h]
    exact ru_add_le_of_fin M (isFloat64Unbounded_of_isFin h1) (isFloat64Unbounded_of_isFin h2)
      ((ht k).2 h1) ((ht (k ^^^ d)).2 h2)
  have hf_all : ∀ k < 32, (s k).IsFin := by

    have h1_0 := step_fin 1 (by omega) s1 0 hf
    have h2_f : ∀ k ∈ ({0, 1} : Finset ℕ), (s2 k).IsFin ∧ (s2 (k ^^^ 2)).IsFin := by
      intro k hk; simp at hk; rcases hk with rfl | rfl
      · exact step_fin 2 (by omega) s2 0 h1_0.1
      · exact step_fin 2 (by omega) s2 1 h1_0.2
    have h2_all : ∀ k < 4, (s2 k).IsFin := by
      intro k hk; interval_cases k
      · exact (h2_f 0 (by simp)).1
      · exact (h2_f 1 (by simp)).1
      · simpa using (h2_f 0 (by simp)).2
      · simpa using (h2_f 1 (by simp)).2
    have h3_all : ∀ k < 8, (s3 k).IsFin := by
      intro k hk
      by_cases h4 : k < 4
      · exact (step_fin 4 (by omega) s3 k (h2_all k h4)).1
      · have h := (step_fin 4 (by omega) s3 (k ^^^ 4) (h2_all (k ^^^ 4) (by
          have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> decide))).2
        have hinv : (k ^^^ 4) ^^^ 4 = k := by simp
        rwa [hinv] at h
    have h4_all : ∀ k < 16, (s4 k).IsFin := by
      intro k hk
      by_cases h8 : k < 8
      · exact (step_fin 8 (by omega) s4 k (h3_all k h8)).1
      · have h := (step_fin 8 (by omega) s4 (k ^^^ 8) (h3_all (k ^^^ 8) (by
          have : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))).2
        have hinv : (k ^^^ 8) ^^^ 8 = k := by simp
        rwa [hinv] at h
    intro k hk
    by_cases h16 : k < 16
    · exact (step_fin 16 (by omega) s k (h4_all k h16)).1
    · have hklt : k ^^^ 16 < 16 := by
        have := Nat.div_lt_of_lt_mul (show k < 2 * 16 by omega)
        have h1 : ∀ m, 16 ≤ m → m < 32 → m ^^^ 16 < 16 := by decide
        exact h1 k (by omega) hk
      have h := (step_fin 16 (by omega) s (k ^^^ 16) (h4_all (k ^^^ 16) hklt)).2
      have hinv : (k ^^^ 16) ^^^ 16 = k := by simp
      rwa [hinv] at h
  have h4_fin : ∀ k < 16, (s4 k).IsFin := by
    have h1_0 := step_fin 1 (by omega) s1 0 hf
    have h2_all : ∀ k < 4, (s2 k).IsFin := by
      intro k hk; interval_cases k
      · exact (step_fin 2 (by omega) s2 0 h1_0.1).1
      · exact (step_fin 2 (by omega) s2 1 h1_0.2).1
      · simpa using (step_fin 2 (by omega) s2 0 h1_0.1).2
      · simpa using (step_fin 2 (by omega) s2 1 h1_0.2).2
    have h3_all : ∀ k < 8, (s3 k).IsFin := by
      intro k hk
      by_cases h4 : k < 4
      · exact (step_fin 4 (by omega) s3 k (h2_all k h4)).1
      · have hsub : ∀ m, 4 ≤ m → m < 8 → m ^^^ 4 < 4 := by decide
        have h := (step_fin 4 (by omega) s3 (k ^^^ 4) (h2_all (k ^^^ 4) (hsub k (by omega) hk))).2
        rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
    intro k hk
    by_cases h8 : k < 8
    · exact (step_fin 8 (by omega) s4 k (h3_all k h8)).1
    · have hsub : ∀ m, 8 ≤ m → m < 16 → m ^^^ 8 < 8 := by decide
      have h := (step_fin 8 (by omega) s4 (k ^^^ 8) (h3_all (k ^^^ 8) (hsub k (by omega) hk))).2
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
  have h3_fin : ∀ k < 8, (s3 k).IsFin := by
    have h1_0 := step_fin 1 (by omega) s1 0 hf
    have h2_all : ∀ k < 4, (s2 k).IsFin := by
      intro k hk; interval_cases k
      · exact (step_fin 2 (by omega) s2 0 h1_0.1).1
      · exact (step_fin 2 (by omega) s2 1 h1_0.2).1
      · simpa using (step_fin 2 (by omega) s2 0 h1_0.1).2
      · simpa using (step_fin 2 (by omega) s2 1 h1_0.2).2
    intro k hk
    by_cases h4 : k < 4
    · exact (step_fin 4 (by omega) s3 k (h2_all k h4)).1
    · have hsub : ∀ m, 4 ≤ m → m < 8 → m ^^^ 4 < 4 := by decide
      have h := (step_fin 4 (by omega) s3 (k ^^^ 4) (h2_all (k ^^^ 4) (hsub k (by omega) hk))).2
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
  have h2_fin : ∀ k < 4, (s2 k).IsFin := by
    have h1_0 := step_fin 1 (by omega) s1 0 hf
    intro k hk; interval_cases k
    · exact (step_fin 2 (by omega) s2 0 h1_0.1).1
    · exact (step_fin 2 (by omega) s2 1 h1_0.2).1
    · simpa using (step_fin 2 (by omega) s2 0 h1_0.1).2
    · simpa using (step_fin 2 (by omega) s2 1 h1_0.2).2
  have h1_fin : ∀ k < 2, (s1 k).IsFin := by
    have h1_0 := step_fin 1 (by omega) s1 0 hf
    intro k hk; interval_cases k; exact h1_0.1; exact h1_0.2
  have hpair : ∀ (m : ℕ) (f : ℕ → ℝ),
      ∑ k ∈ Finset.range m, (f k + f (k + m)) = ∑ k ∈ Finset.range (2 * m), f k := by
    intro m f
    rw [Finset.sum_add_distrib, show 2 * m = m + m by omega, Finset.sum_range_add]
    congr 1; apply Finset.sum_congr rfl; intro k _; rw [add_comm]
  have h4_bd : ∀ k < 16, (s4 k).val ≤ (1 + 2 * u) * (B k + B (k + 16)) := by
    intro k hk
    have hxk : k ^^^ 16 = k + 16 := by
      have : ∀ m < 16, m ^^^ 16 = m + 16 := by decide
      exact this k hk
    have hv := step_val 16 s hs k (h4_fin k hk)
    rw [hxk] at hv
    exact le_trans hv (mul_le_mul_of_nonneg_left
      (add_le_add (hbound k (by omega) (hf_all k (by omega)))
                  (hbound (k + 16) (by omega) (hf_all (k + 16) (by omega)))) h1u)
  have h3_bd : ∀ k < 8, (s3 k).val ≤ (1 + 2 * u) ^ 2 * ((B k + B (k + 16)) + (B (k + 8) + B (k + 24))) := by
    intro k hk
    have hxk : k ^^^ 8 = k + 8 := by
      have : ∀ m < 8, m ^^^ 8 = m + 8 := by decide
      exact this k hk
    have hv := step_val 8 s4 hs4 k (h3_fin k hk)
    rw [hxk] at hv
    have hadd := add_le_add (h4_bd k (by omega)) (h4_bd (k + 8) (by omega))
    have hmul := mul_le_mul_of_nonneg_left hadd h1u
    have heq : k + 8 + 16 = k + 24 := by omega
    rw [heq, ← mul_add, ← mul_assoc, ← sq] at hmul
    exact le_trans hv hmul
  have h2_bd : ∀ k < 4, (s2 k).val ≤ (1 + 2 * u) ^ 3 *
      (((B k + B (k + 16)) + (B (k + 8) + B (k + 24))) +
       ((B (k + 4) + B (k + 20)) + (B (k + 12) + B (k + 28)))) := by
    intro k hk
    have hxk : k ^^^ 4 = k + 4 := by
      have : ∀ m < 4, m ^^^ 4 = m + 4 := by decide
      exact this k hk
    have hv := step_val 4 s3 hs3 k (h2_fin k hk)
    rw [hxk] at hv
    have hadd := add_le_add (h3_bd k (by omega)) (h3_bd (k + 4) (by omega))
    have hmul := mul_le_mul_of_nonneg_left hadd h1u
    simp only [show k + 4 + 16 = k + 20 by omega, show k + 4 + 8 = k + 12 by omega,
               show k + 4 + 24 = k + 28 by omega, ← mul_add, ← mul_assoc, ← pow_succ'] at hmul
    exact le_trans hv hmul
  have h1_bd : ∀ k < 2, (s1 k).val ≤ (1 + 2 * u) ^ 4 *
      (∑ j ∈ Finset.range 16, B (k + 2 * j)) := by
    intro k hk
    have hxk : k ^^^ 2 = k + 2 := by interval_cases k <;> decide
    have hv := step_val 2 s2 hs2 k (h1_fin k hk)
    rw [hxk] at hv
    have hadd := add_le_add (h2_bd k (by omega)) (h2_bd (k + 2) (by omega))
    have hmul := mul_le_mul_of_nonneg_left hadd h1u
    have hsum_eq : ∑ j ∈ Finset.range 16, B (k + 2 * j) =
        (((B k + B (k + 16)) + (B (k + 8) + B (k + 24))) +
         ((B (k + 4) + B (k + 20)) + (B (k + 12) + B (k + 28)))) +
        (((B (k + 2) + B (k + 2 + 16)) + (B (k + 2 + 8) + B (k + 2 + 24))) +
         ((B (k + 2 + 4) + B (k + 2 + 20)) + (B (k + 2 + 12) + B (k + 2 + 28)))) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      ring_nf
    rw [← mul_add, ← mul_assoc, ← pow_succ', ← hsum_eq] at hmul
    exact le_trans hv hmul
  refine ⟨hf_all, ?_⟩
  have hv0 : (warpSumRU M s 0).val ≤ (1 + 2 * u) * ((s1 0).val + (s1 (0 ^^^ 1)).val) :=
    step_val 1 s1 hs1 0 hf
  have hadd := add_le_add (h1_bd 0 (by omega)) (h1_bd (0 ^^^ 1) (by decide))
  have hmul := mul_le_mul_of_nonneg_left hadd h1u
  have htot : (∑ j ∈ Finset.range 16, B (0 + 2 * j)) + (∑ j ∈ Finset.range 16, B (1 + 2 * j)) =
      ∑ k ∈ Finset.range 32, B k := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    ring
  rw [show (0 ^^^ 1) = 1 by decide] at hmul hv0
  rw [← mul_add, ← mul_assoc, ← pow_succ', htot] at hmul
  exact le_trans hv0 hmul

lemma blockSumRU_bound (M : ArithModel) (s : ℕ → Float64Val) (hs : ∀ k, NonNegOrInf (s k))
    (B : ℕ → ℝ) (hB_nn : ∀ k, 0 ≤ B k) (hbound : ∀ k < 256, (s k).IsFin → (s k).val ≤ B k)
    (hf : (blockSumRU M s).IsFin) :
    (∀ k < 256, (s k).IsFin) ∧
    (blockSumRU M s).val ≤ (1 + 2 * u) ^ 10 * ∑ k ∈ Finset.range 256, B k := by
  let perWarp : ℕ → Float64Val := fun w => warpSumRU M (fun lane => s (32 * w + lane)) 0
  let outer : ℕ → Float64Val := fun k => if k < 8 then perWarp k else float64Zero
  have hpw_nni : ∀ w, NonNegOrInf (perWarp w) := fun w => by
    have hstep : ∀ d (q : ℕ → Float64Val), (∀ k, NonNegOrInf (q k)) → ∀ k, NonNegOrInf (warpStep M d q k) :=
      fun d q hq k => nonNegOrInf_add_ru M (hq k) (hq (k ^^^ d))
    exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 (fun lane => s (32 * w + lane)) (fun _ => hs _))))) 0
  have ho_nni : ∀ k, NonNegOrInf (outer k) := fun k => by
    simp only [outer]; split_ifs; exact hpw_nni k; exact nonNegOrInf_zero
  let Bo : ℕ → ℝ := fun w => if w < 8 then (1 + 2 * u) ^ 5 * ∑ lane ∈ Finset.range 32, B (32 * w + lane) else 0
  have hpw_bd : ∀ w < 8, (perWarp w).IsFin →
      (∀ lane < 32, (s (32 * w + lane)).IsFin) ∧ (perWarp w).val ≤ Bo w := by
    intro w hw hwf
    have h := warpSumRU_bound M (fun lane => s (32 * w + lane)) (fun lane => hs _)
      (fun lane => B (32 * w + lane)) (fun lane => hB_nn _)
      (fun lane hlt => hbound _ (by omega)) hwf
    exact ⟨h.1, by simpa [Bo, hw] using h.2⟩
  have ho_bd := warpSumRU_bound M outer ho_nni Bo
    (fun w => by simp only [Bo]; split_ifs; exact mul_nonneg (by unfold u; positivity) (Finset.sum_nonneg fun _ _ => hB_nn _); exact le_refl 0)
    (fun w _ hwf => by
      simp only [Bo, outer] at hwf ⊢
      split_ifs with hw
      · simp only [hw, if_true] at hwf; simpa [Bo, hw] using (hpw_bd w hw hwf).2
      · simp [float64Zero, Float64Val.val])
    hf
  refine ⟨fun k hk => (hpw_bd (k / 32) (by omega) (by simpa [outer, show k / 32 < 8 by omega] using ho_bd.1 (k / 32) (by omega))).1 (k % 32) (by omega) |> fun h => by rwa [show 32 * (k / 32) + k % 32 = k by omega] at h, ?_⟩
  have hsum : ∑ w ∈ Finset.range 32, Bo w = (1 + 2 * u) ^ 5 * ∑ k ∈ Finset.range 256, B k := by
    have hcut : ∑ w ∈ Finset.range 32, Bo w = ∑ w ∈ Finset.range 8, (1 + 2 * u) ^ 5 * ∑ lane ∈ Finset.range 32, B (32 * w + lane) := by
      rw [show ∑ w ∈ Finset.range 32, Bo w = ∑ w ∈ (Finset.range 32).filter (· < 8), Bo w by
        symm; apply Finset.sum_filter_of_ne; intro w _ hw; by_contra hge; exact hw (by simp [Bo, hge])]
      have hfeq : (Finset.range 32).filter (· < 8) = Finset.range 8 := by ext w; simp; omega
      rw [hfeq]; apply Finset.sum_congr rfl; intro w hw; simp [Bo, Finset.mem_range.mp hw]
    rw [hcut, ← Finset.mul_sum]
    congr 1
    have h256 : ∑ k ∈ Finset.range 256, B k = ∑ w ∈ Finset.range 8, ∑ lane ∈ Finset.range 32, B (32 * w + lane) := by
      have hgen : ∀ q : ℕ, ∑ k ∈ Finset.range (32 * q), B k =
          ∑ w ∈ Finset.range q, ∑ lane ∈ Finset.range 32, B (32 * w + lane) := by
        intro q; induction q with
        | zero => simp
        | succ n ih =>
          rw [show 32 * (n + 1) = 32 * n + 32 by omega, Finset.sum_range_add, ih]
          symm; exact Finset.sum_range_succ _ n
      exact hgen 8
    exact h256.symm
  calc (blockSumRU M s).val ≤ (1 + 2 * u) ^ 5 * ∑ w ∈ Finset.range 32, Bo w := ho_bd.2
    _ = (1 + 2 * u) ^ 10 * ∑ k ∈ Finset.range 256, B k := by rw [hsum]; ring

lemma exp_001_le : Real.exp (1 / 100 : ℝ) ≤ (102 / 100 : ℝ) := by
  have h := Real.exp_bound (x := (1 / 100 : ℝ)) (n := 3) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat] at h
  linarith [(abs_le.mp h).2]

private lemma one_add_2u_pow_le_102_of_le (K : ℕ) (hK : (K : ℝ) ≤ (2 : ℝ) ^ (44 : ℤ)) :
    (1 + 2 * u) ^ K ≤ (102 / 100 : ℝ) := by
  refine le_trans (one_add_2u_pow_le_exp K) (le_trans (Real.exp_le_exp.mpr ?_) exp_001_le)
  have h1 : (K : ℝ) * (2 * u) ≤ (2 : ℝ) ^ (44 : ℤ) * (2 * u) :=
    mul_le_mul_of_nonneg_right hK (by unfold u; positivity)
  have h2 : (2 : ℝ) ^ (44 : ℤ) * (2 * u) ≤ (1 / 100 : ℝ) := by
    unfold u
    have h44 : (2 : ℝ) ^ (44 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-9 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    nlinarith [h44, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]
  linarith

private lemma one_add_2u_pow_le_101_of_le (K : ℕ) (hK : (K : ℝ) ≤ (2 : ℝ) ^ (43 : ℤ)) :
    (1 + 2 * u) ^ K ≤ (101 / 100 : ℝ) := by
  have hexp_le : Real.exp ((1 / 200 : ℝ)) ≤ (101 / 100 : ℝ) := by
    have h := Real.exp_bound (x := (1 / 200 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_mul,
      Nat.cast_one, Nat.cast_ofNat] at h
    linarith [(abs_le.mp h).2]
  refine le_trans (one_add_2u_pow_le_exp K) (le_trans (Real.exp_le_exp.mpr ?_) hexp_le)
  have h1 : (K : ℝ) * (2 * u) ≤ (2 : ℝ) ^ (43 : ℤ) * (2 * u) :=
    mul_le_mul_of_nonneg_right hK (by unfold u; positivity)
  have h2 : (2 : ℝ) ^ (43 : ℤ) * (2 * u) ≤ (1 / 200 : ℝ) := by
    unfold u
    have h43 : (2 : ℝ) ^ (43 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (-10 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    nlinarith [h43, show (2 : ℝ) ^ (-10 : ℤ) = 1 / 1024 by norm_num]
  linarith

lemma rowNorm_sq_le (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (m : ℕ) (R : Row)
    (hO : OutsideFactsV5 M Lb)
    (hcx : R.cx = cx) (hm : R.inner = m) (hnoexp : R.innerExp = none) (hm_le : m ≤ 2 ^ 50)
    (h4 : ∀ a < R.nVals, match R.lo with | none => True | some l => |(l a).val| ≤ |(R.hi a).val| / 8)
    (hnorm_fin : (rowNorm M Lb R).IsFin) :
    (rowNorm M Lb R).val ^ 2 ≤
      3 * (∑ a ∈ Finset.range m, ‖Rnd2bA.rowEntry R a‖ ^ 2) + (2 : ℝ) ^ (-1020 : ℤ) := by
  have hnv : R.nVals ≤ 2 ^ 51 := by
    simp only [Row.nVals, hm, hcx, nParts]; split_ifs <;> omega
  have hsz_nni : ∀ a, NonNegOrInf (rowSize M R a) := by
    intro a; simp only [rowSize, hnoexp]
    cases R.lo with
    | none => exact nonNegOrInf_abs (R.hi a)
    | some l => exact nonNegOrInf_add_ru M (nonNegOrInf_abs (R.hi a)) (nonNegOrInf_abs (l a))
  have hrss_nni : ∀ f st, NonNegOrInf (rowSquareSum M R f st) := by
    intro f st; unfold rowSquareSum
    have hfold : ∀ (l : List ℕ) (acc : Float64Val), NonNegOrInf acc →
        NonNegOrInf (l.foldl (fun sq a => M.fma_ru (rowSize M R a) (rowSize M R a) sq) acc) := by
      intro l acc hacc; induction l generalizing acc with
      | nil => exact hacc
      | cons a rest ih => exact ih _ (nonNegOrInf_fma_ru M (hsz_nni a) (hsz_nni a) hacc)
    exact hfold _ _ nonNegOrInf_zero
  set sq : Float64Val :=
    if R.nVals ≤ 2048 then warpSumRU M (fun lane => rowSquareSum M R lane 32) 0
    else blockSumRU M (fun t => rowSquareSum M R t 256)
  have hsq_nni : NonNegOrInf sq := by
    simp only [sq]; split_ifs
    · have hstep : ∀ d (q : ℕ → Float64Val), (∀ k, NonNegOrInf (q k)) → ∀ k, NonNegOrInf (warpStep M d q k) :=
        fun d q hq k => nonNegOrInf_add_ru M (hq k) (hq (k ^^^ d))
      exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 _ (fun lane => hrss_nni lane 32))))) 0
    · let pw : ℕ → Float64Val := fun w => warpSumRU M (fun lane => rowSquareSum M R (32 * w + lane) 256) 0
      have hpw : ∀ w, NonNegOrInf (pw w) := fun w => by
        have hstep : ∀ d (q : ℕ → Float64Val), (∀ k, NonNegOrInf (q k)) → ∀ k, NonNegOrInf (warpStep M d q k) :=
          fun d q hq k => nonNegOrInf_add_ru M (hq k) (hq (k ^^^ d))
        exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 _ (fun lane => hrss_nni (32 * w + lane) 256))))) 0
      have hstep : ∀ d (q : ℕ → Float64Val), (∀ k, NonNegOrInf (q k)) → ∀ k, NonNegOrInf (warpStep M d q k) :=
        fun d q hq k => nonNegOrInf_add_ru M (hq k) (hq (k ^^^ d))
      exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 (fun k => if k < 8 then pw k else float64Zero)
        (fun k => by split_ifs; exact hpw k; exact nonNegOrInf_zero))))) 0
  have hsq_fin : sq.IsFin := by
    have heq : rowNorm M Lb R = Lb.sqrt_ru sq := by unfold rowNorm; simp only [sq]; split_ifs <;> rfl
    rw [heq, hO.out1_card.1] at hnorm_fin
    cases hsc : sq with
    | finite _ _ => trivial
    | posInf => simp [hsc, Float64Val.IsFin] at hnorm_fin
    | negInf => exact absurd hsc hsq_nni.1
    | nan => simp [hsc, Float64Val.IsFin] at hnorm_fin
  have hsq_nn : 0 ≤ sq.val := hsq_nni.2 hsq_fin
  have hsq_val : (rowNorm M Lb R).val = M.ru (Real.sqrt sq.val) := by
    have heq : rowNorm M Lb R = Lb.sqrt_ru sq := by unfold rowNorm; simp only [sq]; split_ifs <;> rfl
    rw [heq]; exact (sqrt_ru_isFin_and_val M Lb hO hsq_fin hsq_nn).2

  have hsz_sq : ∀ a < R.nVals, (rowSize M R a).IsFin →
      (rowSize M R a).val ^ 2 ≤ (1 + 2 * u) ^ 2 * (81 / 49 : ℝ) * R.exact a ^ 2 := by
    intro a ha hsf
    have hh4 := h4 a ha
    have hhi_le : (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 ≤
        (81 / 49 : ℝ) * R.exact a ^ 2 := by
      unfold Row.exact
      cases hlo : R.lo with
      | none =>
        simp only [add_zero]
        nlinarith [sq_abs (R.hi a).val, sq_nonneg (R.hi a).val]
      | some l =>
        simp only [hlo] at hh4 ⊢
        have htri : |(R.hi a).val| - |(l a).val| ≤ |(R.hi a).val + (l a).val| := by
          have := abs_sub_abs_le_abs_sub (R.hi a).val (-(l a).val)
          simpa [abs_neg, sub_neg_eq_add] using this
        have h1 : |(R.hi a).val| + |(l a).val| ≤ (9 / 7 : ℝ) * |(R.hi a).val + (l a).val| := by linarith
        have h2 : 0 ≤ |(R.hi a).val| + |(l a).val| := by positivity
        nlinarith [sq_abs ((R.hi a).val + (l a).val)]
    have hsz_le : (rowSize M R a).val ≤
        (1 + 2 * u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
      simp only [rowSize, hnoexp] at hsf ⊢
      cases hlo : R.lo with
      | none =>
        simp only [hlo, add_zero] at hsf ⊢
        have hv : (R.hi a).abs.val = |(R.hi a).val| := by cases R.hi a <;> simp [Float64Val.abs, Float64Val.val]
        rw [hv]; have hu_nn : 0 ≤ 2 * u := by unfold u; positivity
        nlinarith [abs_nonneg (R.hi a).val]
      | some l =>
        simp only [hlo] at hsf ⊢
        obtain ⟨h1, h2⟩ := isFin_add_ru_args hsf
        have hv1 : (R.hi a).abs.val = |(R.hi a).val| := by cases R.hi a <;> simp [Float64Val.abs, Float64Val.val]
        have hv2 : (l a).abs.val = |(l a).val| := by cases l a <;> simp [Float64Val.abs, Float64Val.val]
        rw [add_ru_val_of_nonneg M h1 h2 (by rw [hv1]; positivity) (by rw [hv2]; positivity) hsf, hv1, hv2]
        exact ru_add_le_of_fin M (isFloat64Unbounded_of_isFin h1 |> fun h => by rwa [hv1] at h)
          (isFloat64Unbounded_of_isFin h2 |> fun h => by rwa [hv2] at h) (by positivity) (by positivity)
    have hsz_nn : 0 ≤ (rowSize M R a).val := (hsz_nni a).2 hsf
    calc (rowSize M R a).val ^ 2
        ≤ ((1 + 2 * u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 := by nlinarith
      _ = (1 + 2 * u) ^ 2 * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 := by ring
      _ ≤ (1 + 2 * u) ^ 2 * ((81 / 49 : ℝ) * R.exact a ^ 2) :=
          mul_le_mul_of_nonneg_left hhi_le (by positivity)
      _ = (1 + 2 * u) ^ 2 * (81 / 49 : ℝ) * R.exact a ^ 2 := by ring

  have hrss_len : ∀ f st, 0 < st → ((List.range R.nVals).filter fun a => a % st = f).length ≤
      R.nVals / st + 1 := by
    intro f st hst
    have hinj : ∀ a ∈ (List.range R.nVals).filter (· % st = f),
        ∀ b ∈ (List.range R.nVals).filter (· % st = f), a / st = b / st → a = b := by
      intro a ha b hb hdiv
      have ma := of_decide_eq_true (List.mem_filter.mp ha).2
      have mb := of_decide_eq_true (List.mem_filter.mp hb).2
      calc a = st * (a / st) + a % st := (Nat.div_add_mod a st).symm
        _ = st * (b / st) + b % st := by rw [hdiv, ma, mb]
        _ = b := Nat.div_add_mod b st
    have hnd : ((List.range R.nVals).filter fun a => a % st = f).Nodup :=
      List.nodup_range.filter _
    have hsub : (((List.range R.nVals).filter fun a => a % st = f).map (· / st)).toFinset ⊆
        Finset.range (R.nVals / st + 1) := by
      intro q hq
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range] at hq
      rcases hq with ⟨a, ⟨ha, _⟩, rfl⟩
      exact Finset.mem_range.mpr (by have := Nat.div_le_div_right (c := st) (le_of_lt ha); omega)
    have hcard_eq : (((List.range R.nVals).filter fun a => a % st = f).map (· / st)).toFinset.card =
        ((List.range R.nVals).filter fun a => a % st = f).length := by
      rw [List.toFinset_card_of_nodup (hnd.map_on hinj), List.length_map]
    rw [← hcard_eq]
    exact Finset.card_le_card hsub |> fun h => by simpa using h
  have hterm_sum : ∀ st, 0 < st →
      ∑ f ∈ Finset.range st,
        ((((List.range R.nVals).filter fun a => a % st = f).map fun a => R.exact a ^ 2).sum +
          ((((List.range R.nVals).filter fun a => a % st = f).length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ))) =
      (∑ a ∈ Finset.range R.nVals, R.exact a ^ 2) + (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    intro st hst
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    · have : ∀ f, (((List.range R.nVals).filter fun a => a % st = f).map fun a => R.exact a ^ 2).sum =
          ∑ a ∈ (Finset.range R.nVals).filter (· % st = f), R.exact a ^ 2 := by
        intro f
        have hnd : ((List.range R.nVals).filter fun a => a % st = f).Nodup := List.nodup_range.filter _
        rw [list_map_sum_eq_finset_sum _ hnd]
        congr 1; ext a; simp
      simp_rw [this]
      rw [← Finset.sum_biUnion]
      · congr 1; ext a; simp [Nat.mod_lt _ hst]
      · intro f1 _ f2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2; exact hne (ha1.2.symm.trans ha2.2)
    · congr 1
      norm_cast
      have : ∀ f, ((List.range R.nVals).filter fun a => a % st = f).length =
          ((Finset.range R.nVals).filter (· % st = f)).card := by
        intro f
        have hnd : ((List.range R.nVals).filter fun a => a % st = f).Nodup := List.nodup_range.filter _
        have heq : ((List.range R.nVals).filter fun a => a % st = f).toFinset =
            (Finset.range R.nVals).filter (· % st = f) := by ext a; simp
        rw [← heq, List.toFinset_card_of_nodup hnd]
      simp_rw [this]
      rw [← Finset.card_biUnion]
      · rw [← Finset.card_range R.nVals]; congr 1; ext a; simp [Nat.mod_lt _ hst]
      · intro f1 _ f2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro a ha1 ha2
        simp only [Finset.mem_filter] at ha1 ha2; exact hne (ha1.2.symm.trans ha2.2)
  have hrss_bd : ∀ f st (K : ℕ), 0 < st → R.nVals / st + 1 ≤ K →
      (rowSquareSum M R f st).IsFin →
      (rowSquareSum M R f st).val ≤
        (1 + 2 * u) ^ (K + 2) * (81 / 49 : ℝ) *
          ((((List.range R.nVals).filter fun a => a % st = f).map fun a => R.exact a ^ 2).sum +
            (((List.range R.nVals).filter fun a => a % st = f).length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
    intro f st K hst hK hf
    set l := (List.range R.nVals).filter fun a => a % st = f
    have hbd := foldl_fma_ru_bound M l (rowSize M R) float64Zero (fun a _ => hsz_nni a) nonNegOrInf_zero hf
    have hpow : (1 + 2 * u) ^ l.length ≤ (1 + 2 * u) ^ K :=
      pow_le_pow_right₀ (by unfold u; norm_num) (le_trans (hrss_len f st hst) hK)
    have hsum_le : (l.map fun a => (rowSize M R a).val ^ 2).sum ≤
        (1 + 2 * u) ^ 2 * (81 / 49 : ℝ) * (l.map fun a => R.exact a ^ 2).sum := by
      have : ∀ xs : List ℕ, (∀ a ∈ xs, a < R.nVals ∧ (rowSize M R a).IsFin) →
          (xs.map fun a => (rowSize M R a).val ^ 2).sum ≤
            (1 + 2 * u) ^ 2 * (81 / 49 : ℝ) * (xs.map fun a => R.exact a ^ 2).sum := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have ha := hxs a (by simp)
          have h1 := hsz_sq a ha.1 ha.2
          have h2 := ih (fun b hb => hxs b (by simp [hb]))
          linarith
      exact this l (fun a ha => ⟨List.mem_range.mp (List.mem_filter.mp ha).1, hbd.2.1 a ha⟩)
    have h1_le : (1 : ℝ) ≤ (1 + 2 * u) ^ 2 * (81 / 49 : ℝ) := by unfold u; norm_num
    have hlen_nn : 0 ≤ (l.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by positivity
    calc (rowSquareSum M R f st).val
        ≤ (1 + 2 * u) ^ l.length * (0 + (l.map fun a => (rowSize M R a).val ^ 2).sum +
            (l.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
          have hb := hbd.2.2
          simp only [float64Zero, Float64Val.val] at hb
          exact hb
      _ ≤ (1 + 2 * u) ^ K * ((1 + 2 * u) ^ 2 * (81 / 49 : ℝ) *
            ((l.map fun a => R.exact a ^ 2).sum + (l.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ))) := by
          apply mul_le_mul hpow _ (by
            have : 0 ≤ (l.map fun a => (rowSize M R a).val ^ 2).sum :=
              List.sum_nonneg (fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; positivity)
            linarith) (by unfold u; positivity)
          nlinarith [hsum_le, hlen_nn, h1_le]
      _ = (1 + 2 * u) ^ (K + 2) * (81 / 49 : ℝ) *
            ((l.map fun a => R.exact a ^ 2).sum + (l.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
          rw [pow_add]; ring
  set Kmax : ℕ := max 65 (R.nVals / 256 + 1)
  have hsq_bd : sq.val ≤
      (1 + 2 * u) ^ (Kmax + 12) * (81 / 49 : ℝ) *
        ((∑ a ∈ Finset.range R.nVals, R.exact a ^ 2) + (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
    by_cases hsm : R.nVals ≤ 2048
    · have hsq_eq : sq = warpSumRU M (fun lane => rowSquareSum M R lane 32) 0 := if_pos hsm
      have hf' : (warpSumRU M (fun lane => rowSquareSum M R lane 32) 0).IsFin := hsq_eq ▸ hsq_fin
      have hbd := warpSumRU_bound M (fun lane => rowSquareSum M R lane 32) (fun lane => hrss_nni lane 32)
        (fun f => (1 + 2 * u) ^ (65 + 2) * (81 / 49 : ℝ) *
          ((((List.range R.nVals).filter fun a => a % 32 = f).map fun a => R.exact a ^ 2).sum +
            (((List.range R.nVals).filter fun a => a % 32 = f).length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)))
        (fun _ => mul_nonneg (mul_nonneg (by unfold u; positivity) (by norm_num))
          (add_nonneg (List.sum_nonneg fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; positivity) (by positivity)))
        (fun f _ hff => hrss_bd f 32 65 (by norm_num) (by omega) hff) hf'
      have h1 : sq.val ≤ (1 + 2 * u) ^ (65 + 2 + 5) * (81 / 49 : ℝ) *
          ((∑ a ∈ Finset.range R.nVals, R.exact a ^ 2) + (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
        have hsum := hterm_sum 32 (by norm_num)
        calc sq.val ≤ (1 + 2 * u) ^ 5 * ∑ f ∈ Finset.range 32, _ := hsq_eq.symm ▸ hbd.2
          _ = (1 + 2 * u) ^ (65 + 2 + 5) * (81 / 49 : ℝ) *
                ((∑ a ∈ Finset.range R.nVals, R.exact a ^ 2) + (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
              rw [← Finset.mul_sum, hsum, pow_add]; ring
      exact le_trans h1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by unfold u; norm_num) (by have : 65 ≤ Kmax := le_max_left _ _; omega)) (by norm_num))
        (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
    · have hsq_eq : sq = blockSumRU M (fun t => rowSquareSum M R t 256) := if_neg hsm
      have hf' : (blockSumRU M fun t => rowSquareSum M R t 256).IsFin := hsq_eq ▸ hsq_fin
      have hbd := blockSumRU_bound M (fun t => rowSquareSum M R t 256) (fun t => hrss_nni t 256)
        (fun f => (1 + 2 * u) ^ (Kmax + 2) * (81 / 49 : ℝ) *
          ((((List.range R.nVals).filter fun a => a % 256 = f).map fun a => R.exact a ^ 2).sum +
            (((List.range R.nVals).filter fun a => a % 256 = f).length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)))
        (fun _ => mul_nonneg (mul_nonneg (by unfold u; positivity) (by norm_num))
          (add_nonneg (List.sum_nonneg fun r hr => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; positivity) (by positivity)))
        (fun f _ hff => hrss_bd f 256 Kmax (by norm_num) (le_max_right _ _) hff) hf'
      have hsum := hterm_sum 256 (by norm_num)
      calc sq.val ≤ (1 + 2 * u) ^ 10 * ∑ f ∈ Finset.range 256, _ := hsq_eq.symm ▸ hbd.2
        _ = (1 + 2 * u) ^ (Kmax + 12) * (81 / 49 : ℝ) *
              ((∑ a ∈ Finset.range R.nVals, R.exact a ^ 2) + (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
            rw [← Finset.mul_sum, hsum, ← mul_assoc, ← mul_assoc, ← pow_add,
                show 10 + (Kmax + 2) = Kmax + 12 by omega]

  have hex_eq : ∑ a ∈ Finset.range R.nVals, R.exact a ^ 2 =
      ∑ a ∈ Finset.range m, ‖Rnd2bA.rowEntry R a‖ ^ 2 := by
    simp only [Row.nVals, hm, hcx, nParts, Rnd2bA.rowEntry]
    cases hcx' : cx with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    | true =>
      have hpair : ∀ k : ℕ, ∑ a ∈ Finset.range (k * 2), R.exact a ^ 2 =
          ∑ a ∈ Finset.range k, (R.exact (2 * a) ^ 2 + R.exact (2 * a + 1) ^ 2) := by
        intro k; induction k with
        | zero => simp
        | succ n ih =>
          rw [show (n + 1) * 2 = n * 2 + 2 by omega, Finset.sum_range_add, ih, Finset.sum_range_succ]
          simp [Finset.sum_range_succ, mul_comm 2 n]
      simp only [if_true]
      rw [hpair]; apply Finset.sum_congr rfl; intro a _
      simp [Complex.sq_norm, Complex.normSq_apply]; ring

  have hfac_le : (1 + 2 * u) ^ (Kmax + 14) ≤ (102 / 100 : ℝ) := by
    apply one_add_2u_pow_le_102_of_le
    have hnat : Kmax + 14 ≤ 2 ^ 44 := by
      have : Kmax ≤ 2 ^ 43 + 1 := by simp only [Kmax]; omega
      omega
    calc ((Kmax + 14 : ℕ) : ℝ) ≤ ((2 ^ 44 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      _ = (2 : ℝ) ^ (44 : ℤ) := by rw [Nat.cast_pow, Nat.cast_ofNat]; norm_cast
  have hnorm_sq : (rowNorm M Lb R).val ^ 2 ≤ (1 + 2 * u) ^ 2 * sq.val := by
    rw [hsq_val]
    by_cases h0 : sq.val = 0
    · rw [h0, Real.sqrt_zero, ru_zero]; simp
    · have hpos : 0 < sq.val := lt_of_le_of_ne hsq_nn (Ne.symm h0)
      have hge := float64_pos_ge_etaMin (isFloat64Unbounded_of_isFin hsq_fin) hpos
      have hrt_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt sq.val := by
        rw [Real.le_sqrt (by positivity) (le_of_lt hpos)]
        calc ((2 : ℝ) ^ (-1022 : ℤ)) ^ 2 = (2 : ℝ) ^ (-2044 : ℤ) := by
              rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (2 : ℝ) ^ (-1074 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ sq.val := hge
      have hru := ru_le_of_ge M hrt_ge
      have hnn_ru : 0 ≤ M.ru (Real.sqrt sq.val) := le_trans (Real.sqrt_nonneg _) (M.ru_ge _)
      calc M.ru (Real.sqrt sq.val) ^ 2 ≤ ((1 + 2 * u) * Real.sqrt sq.val) ^ 2 := by nlinarith
        _ = (1 + 2 * u) ^ 2 * sq.val := by rw [mul_pow, Real.sq_sqrt hsq_nn]
  have hnv_err : (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-1023 : ℤ) := by
    have : (R.nVals : ℝ) ≤ (2 : ℝ) ^ (51 : ℤ) := by exact_mod_cast hnv
    calc (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)
        ≤ (2 : ℝ) ^ (51 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (2 : ℝ) ^ (-1023 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.range m, ‖Rnd2bA.rowEntry R a‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hex_eq] at hsq_bd
  calc (rowNorm M Lb R).val ^ 2
      ≤ (1 + 2 * u) ^ 2 * sq.val := hnorm_sq
    _ ≤ (1 + 2 * u) ^ (Kmax + 14) * (81 / 49 : ℝ) *
          ((∑ a ∈ Finset.range m, ‖Rnd2bA.rowEntry R a‖ ^ 2) + (R.nVals : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
        have := mul_le_mul_of_nonneg_left hsq_bd (by unfold u; positivity : (0 : ℝ) ≤ (1 + 2 * u) ^ 2)
        calc (1 + 2 * u) ^ 2 * sq.val ≤ _ := this
          _ = _ := by
              rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 + (Kmax + 12) = Kmax + 14 by omega]
    _ ≤ (102 / 100 : ℝ) * (81 / 49 : ℝ) *
          ((∑ a ∈ Finset.range m, ‖Rnd2bA.rowEntry R a‖ ^ 2) + (2 : ℝ) ^ (-1023 : ℤ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hfac_le (by norm_num))
          (add_le_add le_rfl hnv_err) (add_nonneg hsum_nn (by positivity)) (by norm_num)
    _ ≤ 3 * (∑ a ∈ Finset.range m, ‖Rnd2bA.rowEntry R a‖ ^ 2) + (2 : ℝ) ^ (-1020 : ℤ) := by
        have h1 : (2 : ℝ) ^ (-1020 : ℤ) = 8 * (2 : ℝ) ^ (-1023 : ℤ) := by
          have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
          rw [h8, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rw [h1]; nlinarith [hsum_nn, zpow_pos (by norm_num : (0 : ℝ) < 2) (-1023 : ℤ)]

private lemma nearestInt128_rest_le (M : ArithModel) {x : Float64Val} {s : ℤ}
    (hx : x.IsFin) (hs1 : -1022 ≤ s) (hs2 : s ≤ 1023)
    (hbd : |x.val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ)) :
    (nearestInt128 M x (pow2i s)).rest.IsFin ∧
    |(nearestInt128 M x (pow2i s)).rest.val| ≤ (1 + u) * |x.val| * (2 : ℝ) ^ s + (2 : ℝ) ^ (-400 : ℤ) ∧
    (x.val = 0 → (nearestInt128 M x (pow2i s)).rest.val = 0) := by
  set f := pow2i s
  have hf_eq : f = .finite ((2 : ℝ) ^ s) (RoundingBallsAux.isFloat64_zpow s (by omega) hs2) :=
    pow2i_eq s hs1 hs2
  have hp400 := f64_pow2_neg400_spec
  have hp400_eq : f64 ((2 : ℝ) ^ (-400 : ℤ)) = .finite ((2 : ℝ) ^ (-400 : ℤ))
      (RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num)) := dif_pos _
  have h124_mem := RoundingBallsAux.isFloat64_zpow 124 (by norm_num) (by norm_num)
  cases x with
  | finite xv hxv =>
    change |xv * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ) at hbd
    set qv := M.rn (xv * (2 : ℝ) ^ s)
    have hqv_le : |qv| ≤ (2 : ℝ) ^ (124 : ℤ) := by
      rw [abs_le] at hbd ⊢
      exact ⟨by calc -(2 : ℝ) ^ (124 : ℤ) = M.rn (-(2 : ℝ) ^ (124 : ℤ)) := (rn_exact M (isFloat64_neg' h124_mem).1).symm
                  _ ≤ _ := rn_mono M hbd.1,
             by calc _ ≤ M.rn ((2 : ℝ) ^ (124 : ℤ)) := rn_mono M hbd.2
                  _ = (2 : ℝ) ^ (124 : ℤ) := rn_exact M h124_mem.1⟩
    have hq_eq : M.mul_rn (.finite xv hxv) f = .finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩ := by
      rw [hf_eq, M.mul_rn_eq]; change roundRNVal M.rn M.rn_mem (xv * (2 : ℝ) ^ s) = _
      unfold roundRNVal; rw [dif_pos (le_trans hqv_le (zpow_le_omegaMax (by norm_num)))]
    have hy_fin : (rintF (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩)).IsFin ∧
        (rintF (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩)).val = (rintZ qv : ℝ) := by
      have hr_mem : IsFloat64 (rintZ qv : ℝ) :=
        isFloat64_rintZ_of_isFloat64 ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩
      simp only [rintF, f64, dif_pos hr_mem, Float64Val.IsFin, Float64Val.val, true_and]
    have hdiff_le : |qv - (rintZ qv : ℝ)| ≤ |qv| := by
      have hr0 : ∀ z : ℝ, |z - (rintZ z : ℝ)| ≤ |z| := by
        intro z; unfold rintZ
        have hfl := Int.floor_add_fract z
        split_ifs with h1 h2 h3
        · rw [abs_of_nonneg (by linarith [Int.fract_nonneg z])]
          by_cases hz : 0 ≤ z
          · rw [abs_of_nonneg hz]
            have : (0 : ℝ) ≤ (⌊z⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hz
            linarith
          · have : (⌊z⌋ : ℝ) ≤ -1 := by
              have : ⌊z⌋ < 0 := Int.floor_lt.mpr (by push_cast; linarith)
              exact_mod_cast (show ⌊z⌋ ≤ -1 by omega)
            rw [abs_of_neg (lt_of_not_ge hz)]; linarith
        · rw [abs_of_neg (by push_cast; linarith [Int.fract_lt_one z])]
          by_cases hz : 0 ≤ z
          · rw [abs_of_nonneg hz]
            have : (0 : ℝ) ≤ (⌊z⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hz
            push_cast; linarith
          · rw [abs_of_neg (lt_of_not_ge hz)]
            have : (⌊z⌋ : ℝ) ≤ -1 := by
              have : ⌊z⌋ < 0 := Int.floor_lt.mpr (by push_cast; linarith)
              exact_mod_cast (show ⌊z⌋ ≤ -1 by omega)
            push_cast; linarith
        · have hf : Int.fract z = 1 / 2 := by linarith
          have h12 : |z - (⌊z⌋ : ℝ)| = 1 / 2 := by rw [show z - ⌊z⌋ = Int.fract z by linarith, hf]; norm_num
          rw [h12]
          by_cases hz : 0 ≤ z
          · have : (0 : ℝ) ≤ (⌊z⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hz
            rw [abs_of_nonneg hz]; linarith
          · have : (⌊z⌋ : ℝ) ≤ -1 := by
              have : ⌊z⌋ < 0 := Int.floor_lt.mpr (by push_cast; linarith)
              exact_mod_cast (show ⌊z⌋ ≤ -1 by omega)
            rw [abs_of_neg (lt_of_not_ge hz)]; linarith
        · have hf : Int.fract z = 1 / 2 := by linarith
          have h12 : |z - ((⌊z⌋ + 1 : ℤ) : ℝ)| = 1 / 2 := by
            push_cast; rw [show z - (⌊z⌋ + 1) = Int.fract z - 1 by linarith, hf]; norm_num
          rw [h12]
          by_cases hz : 0 ≤ z
          · have : (0 : ℝ) ≤ (⌊z⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hz
            rw [abs_of_nonneg hz]; linarith
          · have : (⌊z⌋ : ℝ) ≤ -1 := by
              have : ⌊z⌋ < 0 := Int.floor_lt.mpr (by push_cast; linarith)
              exact_mod_cast (show ⌊z⌋ ≤ -1 by omega)
            rw [abs_of_neg (lt_of_not_ge hz)]; linarith
      exact hr0 qv
    have hrest0_spec : (M.sub_rn (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩)
        (rintF (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩))).IsFin ∧
        |(M.sub_rn (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩)
          (rintF (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩))).val| ≤ |qv| := by
      cases hyc : rintF (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩) with
      | finite yv hyv =>
        have hyeq : yv = (rintZ qv : ℝ) := by simpa [hyc, Float64Val.val] using hy_fin.2
        subst hyeq
        rw [M.sub_rn_eq]
        change (roundRNVal M.rn M.rn_mem (qv + -(rintZ qv : ℝ))).IsFin ∧
          |(roundRNVal M.rn M.rn_mem (qv + -(rintZ qv : ℝ))).val| ≤ |qv|
        have hrn_le : |M.rn (qv - (rintZ qv : ℝ))| ≤ |qv| := by
          rw [abs_le]
          have hq_mem := M.rn_mem (xv * (2 : ℝ) ^ s)
          have hd := abs_le.mp (show |qv - (rintZ qv : ℝ)| ≤ |qv| from hdiff_le)
          constructor
          · have : -|qv| = M.rn (-|qv|) := by
              by_cases hp : 0 ≤ qv
              · rw [abs_of_nonneg hp, rn_neg, rn_exact M hq_mem]
              · rw [abs_of_neg (lt_of_not_ge hp), neg_neg, rn_exact M hq_mem]
            rw [this]; exact rn_mono M hd.1
          · have : |qv| = M.rn |qv| := by
              by_cases hp : 0 ≤ qv
              · rw [abs_of_nonneg hp, rn_exact M hq_mem]
              · rw [abs_of_neg (lt_of_not_ge hp), rn_neg, rn_exact M hq_mem]
            rw [this]; exact rn_mono M hd.2
        rw [show qv + -(rintZ qv : ℝ) = qv - (rintZ qv : ℝ) by ring]
        unfold roundRNVal; rw [dif_pos (le_trans hrn_le (le_trans hqv_le (zpow_le_omegaMax (by norm_num))))]
        exact ⟨trivial, hrn_le⟩
      | _ => simp [hyc, Float64Val.IsFin] at hy_fin
    simp only [nearestInt128, show M.mul_rn (.finite xv hxv) f = _ from hq_eq]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs; exact hp400.1; exact hrest0_spec.1
    · split_ifs with hcond
      · rw [hp400.2, abs_of_pos (by positivity)]
        simp only [Float64Val.val]
        linarith [mul_nonneg (mul_nonneg (by unfold u; positivity : (0 : ℝ) ≤ 1 + u) (abs_nonneg xv))
          (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)]
      · have : |qv| ≤ (1 + u) * |xv| * (2 : ℝ) ^ s ∨ |qv| ≤ (2 : ℝ) ^ (-400 : ℤ) := by
          by_cases h1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |xv * (2 : ℝ) ^ s|
          · left
            have herr := Rnd205Main.rn_rel_err_of_ge M h1022
            have habs : |qv| - |xv * (2 : ℝ) ^ s| ≤ |qv - xv * (2 : ℝ) ^ s| :=
              abs_sub_abs_le_abs_sub _ _
            have he : |xv * (2 : ℝ) ^ s| = |xv| * (2 : ℝ) ^ s := by
              rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) s)]
            rw [he] at herr habs; linarith
          · right
            push Not at h1022
            have hm := (RoundingBallsAux.isFloat64_zpow (-400) (by norm_num) (by norm_num)).1
            have hlt400 : |xv * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (-400 : ℤ) :=
              le_trans (le_of_lt h1022) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
            rw [abs_le] at hlt400 ⊢
            exact ⟨by calc -(2 : ℝ) ^ (-400 : ℤ) = M.rn (-(2 : ℝ) ^ (-400 : ℤ)) := by rw [rn_neg, rn_exact M hm]
                        _ ≤ qv := rn_mono M hlt400.1,
                   by calc qv ≤ M.rn ((2 : ℝ) ^ (-400 : ℤ)) := rn_mono M hlt400.2
                        _ = (2 : ℝ) ^ (-400 : ℤ) := rn_exact M hm⟩
        change |(M.sub_rn (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩)
            (rintF (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩))).val| ≤
          (1 + u) * |xv| * (2 : ℝ) ^ s + (2 : ℝ) ^ (-400 : ℤ)
        rcases this with h1 | h2
        · linarith [hrest0_spec.2, h1, zpow_pos (by norm_num : (0 : ℝ) < 2) (-400 : ℤ)]
        · linarith [hrest0_spec.2, h2, mul_nonneg (mul_nonneg (by unfold u; positivity : (0 : ℝ) ≤ 1 + u) (abs_nonneg xv))
            (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)]
    · intro hxv0; change xv = 0 at hxv0; subst hxv0
      have h0 : qv = 0 := by simp [qv, Rnd205Main.rn_zero M]
      rw [if_neg (by simp [fEq, float64Zero])]
      have hle0 : |(M.sub_rn (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩)
          (rintF (.finite qv ⟨M.rn_mem _, le_trans hqv_le (zpow_le_omegaMax (by norm_num))⟩))).val| ≤ 0 :=
        le_trans hrest0_spec.2 (by rw [h0, abs_zero])
      exact abs_nonpos_iff.mp hle0
  | _ => simp [Float64Val.IsFin] at hx

lemma rowNorm_pos_ge_537 (M : ArithModel) (Lb : ArithLibsV5) (R : Row)
    (hO : OutsideFactsV5 M Lb) (hnoexp : R.innerExp = none)
    (hnorm_fin : (rowNorm M Lb R).IsFin) (hnorm_pos : 0 < (rowNorm M Lb R).val) :
    (2 : ℝ) ^ (-537 : ℤ) ≤ (rowNorm M Lb R).val := by
  set norm := rowNorm M Lb R
  set sq : Float64Val :=
    if R.nVals ≤ 2048 then warpSumRU M (fun lane => rowSquareSum M R lane 32) 0
    else blockSumRU M (fun t => rowSquareSum M R t 256)
  have hsq_nni : NonNegOrInf sq := by
    have hsz : ∀ a, NonNegOrInf (rowSize M R a) := fun a => by
      simp only [rowSize, hnoexp]; cases R.lo with
      | none => exact nonNegOrInf_abs _
      | some l => exact nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _)
    have hrss : ∀ f st, NonNegOrInf (rowSquareSum M R f st) := fun f st => by
      unfold rowSquareSum
      have hf : ∀ (l : List ℕ) (acc : Float64Val), NonNegOrInf acc →
          NonNegOrInf (l.foldl (fun sq a => M.fma_ru (rowSize M R a) (rowSize M R a) sq) acc) := by
        intro l acc hacc; induction l generalizing acc with
        | nil => exact hacc
        | cons a rest ih => exact ih _ (nonNegOrInf_fma_ru M (hsz a) (hsz a) hacc)
      exact hf _ _ nonNegOrInf_zero
    have hstep : ∀ d (q : ℕ → Float64Val), (∀ k, NonNegOrInf (q k)) → ∀ k, NonNegOrInf (warpStep M d q k) :=
      fun d q hq k => nonNegOrInf_add_ru M (hq k) (hq (k ^^^ d))
    simp only [sq]; split_ifs
    · exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 _ fun l => hrss l 32)))) 0
    · let pw : ℕ → Float64Val := fun w => warpSumRU M (fun l => rowSquareSum M R (32 * w + l) 256) 0
      have hpw : ∀ w, NonNegOrInf (pw w) := fun w =>
        hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 _ fun l => hrss (32 * w + l) 256)))) 0
      exact hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 (fun k => if k < 8 then pw k else float64Zero)
        (fun k => by split_ifs; exact hpw k; exact nonNegOrInf_zero))))) 0
  have heq : norm = Lb.sqrt_ru sq := by change rowNorm M Lb R = _; unfold rowNorm; simp only [sq]; split_ifs <;> rfl
  have hsq_fin : sq.IsFin := by
    have hnf := hnorm_fin; rw [heq, hO.out1_card.1] at hnf
    cases hsc : sq with
    | finite _ _ => trivial
    | posInf => simp [hsc, Float64Val.IsFin] at hnf
    | negInf => exact absurd hsc hsq_nni.1
    | nan => simp [hsc, Float64Val.IsFin] at hnf
  have hsq_nn : 0 ≤ sq.val := hsq_nni.2 hsq_fin
  have hnv : norm.val = M.ru (Real.sqrt sq.val) := by
    rw [heq]; exact (sqrt_ru_isFin_and_val M Lb hO hsq_fin hsq_nn).2
  have hsq_pos : 0 < sq.val := by
    by_contra hc; push Not at hc
    have : sq.val = 0 := le_antisymm hc hsq_nn
    rw [hnv, this, Real.sqrt_zero, ru_zero] at hnorm_pos; linarith
  have hsq_ge := float64_pos_ge_etaMin (isFloat64Unbounded_of_isFin hsq_fin) hsq_pos
  have hrt : (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt sq.val := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hsq_pos)]
    calc ((2 : ℝ) ^ (-537 : ℤ)) ^ 2 = (2 : ℝ) ^ (-1074 : ℤ) := by
          rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ sq.val := hsq_ge
  rw [hnv]; exact le_trans hrt (M.ru_ge _)

private lemma rowRest_tail_arith (nVals : ℕ) (hnv : nVals ≤ 2 ^ 51)
    (ns : ℝ) (hns_ge : (2 : ℝ) ^ (-173 : ℤ) ≤ ns) :
    (101 / 100 : ℝ) * ((1 + 2 * u) ^ 2 * 2 * (1 + u) ^ 2 * ns ^ 2 +
      (nVals : ℝ) * ((1 + 2 * u) ^ 2 * (2 * (2 : ℝ) ^ (-798 : ℤ)) + (2 : ℝ) ^ (-1074 : ℤ))) ≤
      (205 / 100 : ℝ) * ns ^ 2 := by
  have hns_sq : (2 : ℝ) ^ (-346 : ℤ) ≤ ns ^ 2 := by
    calc (2 : ℝ) ^ (-346 : ℤ) = ((2 : ℝ) ^ (-173 : ℤ)) ^ 2 := by
          rw [pow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ ns ^ 2 := pow_le_pow_left₀ (zpow_nonneg (by norm_num) (-173)) hns_ge 2
  have hnv_r : (nVals : ℝ) ≤ (2 : ℝ) ^ (51 : ℤ) := by exact_mod_cast hnv
  have hinner : (1 + 2 * u) ^ 2 * (2 * (2 : ℝ) ^ (-798 : ℤ)) + (2 : ℝ) ^ (-1074 : ℤ) ≤
      (2 : ℝ) ^ (-796 : ℤ) := by
    have h1 : (2 : ℝ) ^ (-796 : ℤ) = 4 * (2 : ℝ) ^ (-798 : ℤ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-798 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 : (1 + 2 * u) ^ 2 * 2 ≤ 3 := by unfold u; norm_num
    have h4 : (1 + 2 * u) ^ 2 * (2 * (2 : ℝ) ^ (-798 : ℤ)) ≤ 3 * (2 : ℝ) ^ (-798 : ℤ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (zpow_nonneg (by norm_num) (-798))
    linarith only [h1, h2, h4]
  have hinn_nn : 0 ≤ (1 + 2 * u) ^ 2 * (2 * (2 : ℝ) ^ (-798 : ℤ)) + (2 : ℝ) ^ (-1074 : ℤ) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) (-798))))
      (zpow_nonneg (by norm_num) (-1074))
  have htail : (nVals : ℝ) * ((1 + 2 * u) ^ 2 * (2 * (2 : ℝ) ^ (-798 : ℤ)) + (2 : ℝ) ^ (-1074 : ℤ)) ≤
      (2 : ℝ) ^ (-745 : ℤ) :=
    calc (nVals : ℝ) * _ ≤ (2 : ℝ) ^ (51 : ℤ) * (2 : ℝ) ^ (-796 : ℤ) :=
          mul_le_mul hnv_r hinner hinn_nn (zpow_nonneg (by norm_num) 51)
      _ = (2 : ℝ) ^ (-745 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h745 : (2 : ℝ) ^ (-745 : ℤ) ≤ (1 / 1000 : ℝ) * ns ^ 2 := by
    have h1 : (2 : ℝ) ^ (-745 : ℤ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ (-346 : ℤ) := by
      have h2 : (1 / 1000 : ℝ) ≥ (2 : ℝ) ^ (-10 : ℤ) := by norm_num
      calc (2 : ℝ) ^ (-745 : ℤ) ≤ (2 : ℝ) ^ (-356 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (-10 : ℤ) * (2 : ℝ) ^ (-346 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ (-346 : ℤ) := mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) (-346))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hns_sq (by norm_num))
  have hc : (1 + 2 * u) ^ 2 * 2 * (1 + u) ^ 2 ≤ (201 / 100 : ℝ) := by unfold u; norm_num
  have ht1 : (1 + 2 * u) ^ 2 * 2 * (1 + u) ^ 2 * ns ^ 2 ≤ (201 / 100 : ℝ) * ns ^ 2 :=
    mul_le_mul_of_nonneg_right hc (sq_nonneg ns)
  linarith only [ht1, htail, h745, sq_nonneg ns]

private lemma rowRest_final_bound (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (norm rho S : Float64Val) (s : ℤ)
    (hnorm_pos : 0 < norm.val) (hnorm_ge_537 : (2 : ℝ) ^ (-537 : ℤ) ≤ norm.val)
    (hns_ge : (2 : ℝ) ^ (-173 : ℤ) ≤ norm.val * (2 : ℝ) ^ s)
    (hrho_fin : rho.IsFin) (hrho_nn : 0 ≤ rho.val)
    (hS_fin : S.IsFin) (hS_nn : 0 ≤ S.val)
    (hS_le : S.val ≤ (205 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s) ^ 2)
    (hrho_eq : rho = M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero)) :
    M.ru (rho.val * (2 : ℝ) ^ (-s)) ≤ 2 * norm.val := by
  have hns_nn : 0 ≤ norm.val * (2 : ℝ) ^ s := mul_nonneg (le_of_lt hnorm_pos) (zpow_nonneg (by norm_num) s)
  have hsq_rt := sqrt_ru_isFin_and_val M Lb hO hS_fin hS_nn
  have hrt_le : (Lb.sqrt_ru S).val ≤ (15 / 10 : ℝ) * (norm.val * (2 : ℝ) ^ s) := by
    rw [hsq_rt.2]
    have hsqrt_le : Real.sqrt S.val ≤ (145 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s) := by
      rw [Real.sqrt_le_left (by linarith only [hns_nn])]
      linarith only [hS_le, sq_nonneg (norm.val * (2 : ℝ) ^ s)]
    have hru := ru_le_any M (Real.sqrt_nonneg S.val)
    have h1074 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (1 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s) := by
      have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (-173 : ℤ) := by
        have h2 : (2 : ℝ) ^ (-7 : ℤ) ≤ (1 / 100 : ℝ) := by norm_num
        calc (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-180 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = (2 : ℝ) ^ (-7 : ℤ) * (2 : ℝ) ^ (-173 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (-173 : ℤ) := mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) (-173))
      exact le_trans h1 (mul_le_mul_of_nonneg_left hns_ge (by norm_num))
    have hu : (1 + 2 * u) * (145 / 100 : ℝ) ≤ (149 / 100 : ℝ) := by unfold u; norm_num
    have hmul : (1 + 2 * u) * Real.sqrt S.val ≤ (149 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s) :=
      calc (1 + 2 * u) * Real.sqrt S.val
          ≤ (1 + 2 * u) * ((145 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by unfold u; norm_num)
        _ = ((1 + 2 * u) * (145 / 100 : ℝ)) * (norm.val * (2 : ℝ) ^ s) := by ring
        _ ≤ (149 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right hu hns_nn
    linarith only [hru, hmul, h1074]
  have hp500 := f64_pow2_neg500_spec
  have h500_le : (2 : ℝ) ^ (-500 : ℤ) ≤ (1 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s) := by
    have h1 : (2 : ℝ) ^ (-500 : ℤ) ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (-173 : ℤ) := by
      have h2 : (2 : ℝ) ^ (-7 : ℤ) ≤ (1 / 100 : ℝ) := by norm_num
      calc (2 : ℝ) ^ (-500 : ℤ) ≤ (2 : ℝ) ^ (-180 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (-7 : ℤ) * (2 : ℝ) ^ (-173 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (-173 : ℤ) := mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) (-173))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hns_ge (by norm_num))
  have hrho_le : rho.val ≤ (16 / 10 : ℝ) * (norm.val * (2 : ℝ) ^ s) := by
    rw [hrho_eq] at hrho_fin ⊢
    have ha2 := isFin_add_ru_args hrho_fin
    have hb_nn : 0 ≤ (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero).val := by
      split_ifs; rw [hp500.2]; positivity; simp [float64Zero, Float64Val.val]
    have hb_le : (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero).val ≤ (2 : ℝ) ^ (-500 : ℤ) := by
      split_ifs; rw [hp500.2]; simp [float64Zero, Float64Val.val]
    rw [add_ru_val_of_nonneg M ha2.1 ha2.2 (by rw [hsq_rt.2]; exact le_trans (Real.sqrt_nonneg _) (M.ru_ge _)) hb_nn hrho_fin]
    have hru := ru_add_le_of_fin M (isFloat64Unbounded_of_isFin ha2.1) (isFloat64Unbounded_of_isFin ha2.2)
      (by rw [hsq_rt.2]; exact le_trans (Real.sqrt_nonneg _) (M.ru_ge _)) hb_nn
    have hu : (1 + 2 * u) * (151 / 100 : ℝ) ≤ (16 / 10 : ℝ) := by unfold u; norm_num
    have hmul : (1 + 2 * u) * ((Lb.sqrt_ru S).val + (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero).val) ≤
        (16 / 10 : ℝ) * (norm.val * (2 : ℝ) ^ s) :=
      calc _ ≤ (1 + 2 * u) * ((151 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hrt_le, hb_le, h500_le]) (by unfold u; norm_num)
        _ = ((1 + 2 * u) * (151 / 100 : ℝ)) * (norm.val * (2 : ℝ) ^ s) := by ring
        _ ≤ (16 / 10 : ℝ) * (norm.val * (2 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right hu hns_nn
    exact le_trans hru hmul
  have hprod_le : rho.val * (2 : ℝ) ^ (-s) ≤ (16 / 10 : ℝ) * norm.val := by
    have hcancel : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have := mul_le_mul_of_nonneg_right hrho_le (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-s))
    calc rho.val * (2 : ℝ) ^ (-s) ≤ (16 / 10 : ℝ) * (norm.val * (2 : ℝ) ^ s) * (2 : ℝ) ^ (-s) := this
      _ = (16 / 10 : ℝ) * norm.val := by rw [mul_assoc, mul_assoc, hcancel, mul_one]
  have hru := ru_le_any M (mul_nonneg hrho_nn (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-s)))
  have h1074 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (1 / 10 : ℝ) * norm.val := by
    have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ (-537 : ℤ) := by
      have h2 : (2 : ℝ) ^ (-4 : ℤ) ≤ (1 / 10 : ℝ) := by norm_num
      calc (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-541 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = (2 : ℝ) ^ (-4 : ℤ) * (2 : ℝ) ^ (-537 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ (-537 : ℤ) := mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) (-537))
    exact le_trans h1 (mul_le_mul_of_nonneg_left hnorm_ge_537 (by norm_num))
  have hu : (1 + 2 * u) * (16 / 10 : ℝ) ≤ (19 / 10 : ℝ) := by unfold u; norm_num
  have hmul : (1 + 2 * u) * (rho.val * (2 : ℝ) ^ (-s)) ≤ (19 / 10 : ℝ) * norm.val :=
    calc _ ≤ (1 + 2 * u) * ((16 / 10 : ℝ) * norm.val) :=
          mul_le_mul_of_nonneg_left hprod_le (by unfold u; norm_num)
      _ = ((1 + 2 * u) * (16 / 10 : ℝ)) * norm.val := by ring
      _ ≤ (19 / 10 : ℝ) * norm.val := mul_le_mul_of_nonneg_right hu (le_of_lt hnorm_pos)
  linarith only [hru, hmul, h1074, hnorm_pos]

private lemma warpSumRU_arg_isFin (M : ArithModel) (s0 : ℕ → Float64Val)
    (hs0 : (warpSumRU M s0 0).IsFin) : ∀ l < 32, (s0 l).IsFin := by
  have h1 := isFin_add_ru_args hs0
  have h2 : ∀ k < 4, (warpStep M 4 (warpStep M 8 (warpStep M 16 s0)) k).IsFin := fun k hk => by
    interval_cases k
    · exact (isFin_add_ru_args h1.1).1
    · exact (isFin_add_ru_args h1.2).1
    · exact (isFin_add_ru_args h1.1).2
    · exact (isFin_add_ru_args h1.2).2
  have h3 : ∀ k < 8, (warpStep M 8 (warpStep M 16 s0) k).IsFin := fun k hk => by
    by_cases h4 : k < 4
    · exact (isFin_add_ru_args (h2 k h4)).1
    · have hs : ∀ m, 4 ≤ m → m < 8 → m ^^^ 4 < 4 := by decide
      have h := (isFin_add_ru_args (h2 (k ^^^ 4) (hs k (by omega) hk))).2
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
  have h4 : ∀ k < 16, (warpStep M 16 s0 k).IsFin := fun k hk => by
    by_cases h8 : k < 8
    · exact (isFin_add_ru_args (h3 k h8)).1
    · have hs : ∀ m, 8 ≤ m → m < 16 → m ^^^ 8 < 8 := by decide
      have h := (isFin_add_ru_args (h3 (k ^^^ 8) (hs k (by omega) hk))).2
      rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
  intro l hl
  by_cases h16 : l < 16
  · exact (isFin_add_ru_args (h4 l h16)).1
  · have hs : ∀ m, 16 ≤ m → m < 32 → m ^^^ 16 < 16 := by decide
    have h := (isFin_add_ru_args (h4 (l ^^^ 16) (hs l (by omega) hl))).2
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h

private lemma rowRest_map_sum_le (K : ℕ) (partVal : ℕ → ℝ) (laneList : ℕ → ℕ → List ℕ)
    (slotSum : ℕ → ℝ)
    (hpart_bd : ∀ blk ∈ List.range K,
      partVal blk ≤ (1 + 2 * u) ^ 37 * ∑ lane ∈ Finset.range 32, ((laneList blk lane).map slotSum).sum) :
    ((List.range K).map partVal).sum ≤
      (1 + 2 * u) ^ 37 *
        (((List.range K).flatMap fun blk => (List.range 32).flatMap fun lane => laneList blk lane).map slotSum).sum := by
  have hlhs : ((List.range K).map partVal).sum = ∑ blk ∈ Finset.range K, partVal blk := by
    rw [list_map_sum_eq_finset_sum _ List.nodup_range]
    simp only [List.toFinset_range]
  have hsum_fm : ∀ (l : List ℕ) (g : ℕ → List ℝ),
      (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
    intro l g; induction l with
    | nil => simp
    | cons x r ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hflat : (((List.range K).flatMap fun blk => (List.range 32).flatMap fun lane => laneList blk lane).map slotSum).sum =
      ∑ blk ∈ Finset.range K, ∑ lane ∈ Finset.range 32, ((laneList blk lane).map slotSum).sum := by
    simp only [List.map_flatMap, hsum_fm]
    have h1 : ∀ blk, ((List.range 32).map fun lane => ((laneList blk lane).map slotSum).sum).sum =
        ∑ lane ∈ Finset.range 32, ((laneList blk lane).map slotSum).sum := fun blk => by
      rw [list_map_sum_eq_finset_sum _ List.nodup_range]
      simp only [List.toFinset_range]
    simp_rw [h1]
    rw [list_map_sum_eq_finset_sum _ List.nodup_range]
    simp only [List.toFinset_range]
  rw [hlhs, hflat, Finset.mul_sum]
  exact Finset.sum_le_sum fun blk hblk => hpart_bd blk (List.mem_range.mpr (Finset.mem_range.mp hblk))

private lemma rowRest_S_combine (K nVals : ℕ) (s : ℤ) (norm_val S_val map_sum all_sum : ℝ)
    (f : ℕ → ℝ)
    (hK_le : K + 37 ≤ 2 ^ 43) (hnv : nVals ≤ 2 ^ 51)
    (hns_ge : (2 : ℝ) ^ (-173 : ℤ) ≤ norm_val * (2 : ℝ) ^ s)
    (hf_le : ∑ a ∈ Finset.range nVals, f a ≤ norm_val ^ 2)
    (hS_ub : S_val ≤ (1 + 2 * u) ^ K * map_sum)
    (hS_map : map_sum ≤ (1 + 2 * u) ^ 37 * all_sum)
    (hall_nn : 0 ≤ all_sum)
    (hall_ub : all_sum ≤ ∑ a ∈ Finset.range nVals,
      ((1 + 2 * u) ^ 2 * (2 * (1 + u) ^ 2 * (f a * (4 : ℝ) ^ s) + 2 * (2 : ℝ) ^ (-798 : ℤ)) +
        (2 : ℝ) ^ (-1074 : ℤ))) :
    S_val ≤ (205 / 100 : ℝ) * (norm_val * (2 : ℝ) ^ s) ^ 2 := by
  have hpowK : (1 + 2 * u) ^ (K + 37) ≤ (101 / 100 : ℝ) := by
    apply one_add_2u_pow_le_101_of_le
    calc ((K + 37 : ℕ) : ℝ) ≤ ((2 ^ 43 : ℕ) : ℝ) := Nat.cast_le.mpr hK_le
      _ = (2 : ℝ) ^ (43 : ℤ) := by rw [Nat.cast_pow, Nat.cast_ofNat]; norm_cast
  have h4s_eq : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast (2 : ℝ) 2,
        ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hnorm_sum : ∑ a ∈ Finset.range nVals, f a * (4 : ℝ) ^ s ≤ (norm_val * (2 : ℝ) ^ s) ^ 2 := by
    rw [← Finset.sum_mul, mul_pow, h4s_eq]
    exact mul_le_mul_of_nonneg_right hf_le (sq_nonneg _)
  have hdist : ∑ a ∈ Finset.range nVals,
      ((1 + 2 * u) ^ 2 * (2 * (1 + u) ^ 2 * (f a * (4 : ℝ) ^ s) + 2 * (2 : ℝ) ^ (-798 : ℤ)) +
        (2 : ℝ) ^ (-1074 : ℤ)) =
      (1 + 2 * u) ^ 2 * 2 * (1 + u) ^ 2 * (∑ a ∈ Finset.range nVals, f a * (4 : ℝ) ^ s) +
      (nVals : ℝ) * ((1 + 2 * u) ^ 2 * (2 * (2 : ℝ) ^ (-798 : ℤ)) + (2 : ℝ) ^ (-1074 : ℤ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    ring
  have hcu : 0 ≤ (1 + 2 * u) ^ 2 * 2 * (1 + u) ^ 2 := by unfold u; norm_num
  have hsum_final : all_sum ≤ (1 + 2 * u) ^ 2 * 2 * (1 + u) ^ 2 * (norm_val * (2 : ℝ) ^ s) ^ 2 +
      (nVals : ℝ) * ((1 + 2 * u) ^ 2 * (2 * (2 : ℝ) ^ (-798 : ℤ)) + (2 : ℝ) ^ (-1074 : ℤ)) := by
    rw [hdist] at hall_ub
    exact le_trans hall_ub (add_le_add (mul_le_mul_of_nonneg_left hnorm_sum hcu) le_rfl)
  have hS_step2 : (1 + 2 * u) ^ K * map_sum ≤ (1 + 2 * u) ^ (K + 37) * all_sum := by
    have h1 := mul_le_mul_of_nonneg_left hS_map (pow_nonneg (by unfold u; norm_num : (0 : ℝ) ≤ 1 + 2 * u) K)
    have h2 : (1 + 2 * u) ^ K * ((1 + 2 * u) ^ 37 * all_sum) = (1 + 2 * u) ^ (K + 37) * all_sum := by
      rw [← mul_assoc, ← pow_add]
    exact h2 ▸ h1
  exact le_trans hS_ub (le_trans hS_step2 (le_trans (mul_le_mul hpowK hsum_final hall_nn (by norm_num))
    (rowRest_tail_arith nVals hnv (norm_val * (2 : ℝ) ^ s) hns_ge)))

private lemma rowRest_allSlots_nodup (K nVals np : ℕ) (hnp : np = 1 ∨ np = 2) :
    ((List.range K).flatMap fun blk =>
      (List.range 32).flatMap fun lane =>
      ((List.range 4).flatMap fun seg =>
        (List.range 4).flatMap fun e =>
        (List.range np).map fun c =>
          (((blk * 4 + seg) * 32 + lane) * 4 + e) * np + c).filter
        fun a => decide (a < nVals)).Nodup := by
  let flatIdx : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    (List.range K).flatMap fun blk =>
    (List.range 32).flatMap fun lane =>
    (List.range 4).flatMap fun seg =>
    (List.range 4).flatMap fun e =>
    (List.range np).map fun c => (blk, lane, seg, e, c)
  let enc : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun t =>
    (((t.1 * 4 + t.2.2.1) * 32 + t.2.1) * 4 + t.2.2.2.1) * np + t.2.2.2.2
  have hflat_eq :
      ((List.range K).flatMap fun blk =>
        (List.range 32).flatMap fun lane =>
        ((List.range 4).flatMap fun seg =>
          (List.range 4).flatMap fun e =>
          (List.range np).map fun c =>
            (((blk * 4 + seg) * 32 + lane) * 4 + e) * np + c).filter
          fun a => decide (a < nVals)) =
      (flatIdx.map enc).filter fun a => decide (a < nVals) := by
    simp only [flatIdx, List.map_flatMap, List.filter_flatMap, List.map_map, Function.comp_def, enc]
  rw [hflat_eq]; apply List.Nodup.filter
  apply List.Nodup.map_on
  · intro ⟨b1, l1, s1, e1, c1⟩ h1 ⟨b2, l2, s2, e2, c2⟩ h2 heq
    simp only [flatIdx, List.mem_flatMap, List.mem_map, List.mem_range] at h1 h2
    rcases h1 with ⟨b1', _, l1', hl1, s1', hs1, e1', he1, c1', hc1, h1eq⟩
    rcases h2 with ⟨b2', _, l2', hl2, s2', hs2, e2', he2, c2', hc2, h2eq⟩
    simp only [Prod.mk.injEq] at h1eq h2eq
    rcases h1eq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rcases h2eq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    simp only [enc] at heq
    simp only [Prod.mk.injEq]
    rcases hnp with hp | hp
    · simp only [hp, mul_one] at hc1 hc2 heq
      have hc : c1' = c2' := by omega
      have he : e1' = e2' := by omega
      have hl : l1' = l2' := by omega
      have hs : s1' = s2' := by omega
      have hb : b1' = b2' := by omega
      exact ⟨hb, hl, hs, he, hc⟩
    · simp only [hp] at hc1 hc2 heq
      have hc : c1' = c2' := by omega
      have he : e1' = e2' := by omega
      have hl : l1' = l2' := by omega
      have hs : s1' = s2' := by omega
      have hb : b1' = b2' := by omega
      exact ⟨hb, hl, hs, he, hc⟩
  · apply List.nodup_flatMap.mpr
    refine ⟨fun blk _ => ?_, ?_⟩
    · apply List.nodup_flatMap.mpr
      refine ⟨fun lane _ => ?_, ?_⟩
      · apply List.nodup_flatMap.mpr
        refine ⟨fun seg _ => ?_, ?_⟩
        · apply List.nodup_flatMap.mpr
          refine ⟨fun e _ => List.nodup_range.map (fun _ _ h => by injection h with _ h; injection h with _ h; injection h with _ h; injection h), ?_⟩
          exact List.nodup_range.pairwise_of_forall_ne (fun e1 _ e2 _ hne x hx1 hx2 => by
            simp only [List.mem_map] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, heq⟩; simp at heq; exact hne heq.1.symm)
        · exact List.nodup_range.pairwise_of_forall_ne (fun s1 _ s2 _ hne x hx1 hx2 => by
            simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
            rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, heq⟩; simp at heq; exact hne heq.1.symm)
      · exact List.nodup_range.pairwise_of_forall_ne (fun l1 _ l2 _ hne x hx1 hx2 => by
          simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
          rcases hx1 with ⟨_, _, _, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, _, _, heq⟩; simp at heq; exact hne heq.1.symm)
    · exact List.nodup_range.pairwise_of_forall_ne (fun b1 _ b2 _ hne x hx1 hx2 => by
        simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, _, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, _, _, _, _, heq⟩; simp at heq; exact hne heq.1.symm)

private lemma rowRest_ns_ge (M : ArithModel) (bits : ℕ) (norm : Float64Val) (s : ℤ)
    (hbits_lo : 24 ≤ bits) (hbits_le : bits ≤ 124)
    (hnorm_fin : norm.IsFin) (hnorm_pos : 0 < norm.val)
    (hnorm_ge_537 : (2 : ℝ) ^ (-537 : ℤ) ≤ norm.val)
    (hlt_mod : NormModerate M norm)
    (hs_eq : s = JoinSec5B.storeRowExp M bits norm) :
    (2 : ℝ) ^ (-173 : ℤ) ≤ norm.val * (2 : ℝ) ^ s := by
  have h1e105 := lit_1e105_le M
  have hnorm_lt_350 : norm.val < (2 : ℝ) ^ (350 : ℤ) := by
    cases hnc : norm with
    | finite nv hnv =>
      cases hlc : lit M ((10 : ℝ) ^ (105 : ℕ)) with
      | finite lv hlv =>
        have hlt : nv < lv := by simpa [NormModerate, hnc, hlc, fLt] using hlt_mod
        have hle : lv ≤ (2 : ℝ) ^ (350 : ℤ) := by simpa [hlc, Float64Val.val] using h1e105.2
        change nv < (2 : ℝ) ^ (350 : ℤ); linarith
      | _ => simp [hlc, Float64Val.IsFin] at h1e105
    | _ => simp [hnc, Float64Val.IsFin] at hnorm_fin
  have hcMod_eq : M.rn ((10 : ℝ) ^ (105 : ℕ)) = (lit M ((10 : ℝ) ^ (105 : ℕ))).val := by
    unfold lit roundRNVal
    have : |M.rn ((10 : ℝ) ^ (105 : ℕ))| ≤ omegaMax := by
      rw [abs_of_nonneg (Rnd205Main.rn_nonneg M (by positivity))]
      have h10 : (10 : ℝ) ^ (105 : ℕ) ≤ (2 : ℝ) ^ (350 : ℤ) := by
        calc (10 : ℝ) ^ (105 : ℕ) = ((10 : ℝ) ^ (3 : ℕ)) ^ (35 : ℕ) := by rw [← pow_mul]
          _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (35 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) 35
          _ = (2 : ℝ) ^ (350 : ℤ) := by rw [← pow_mul]; norm_num
      exact le_trans (le_trans (rn_mono M h10) (by rw [rn_exact M (RoundingBallsAux.isFloat64_zpow 350 (by norm_num) (by norm_num)).1]))
        (zpow_le_omegaMax (by norm_num))
    rw [dif_pos this]; rfl
  have hcond : 0 < norm.val ∧ norm.val < M.rn ((10 : ℝ) ^ (105 : ℕ)) := by
    refine ⟨hnorm_pos, ?_⟩
    rw [hcMod_eq]
    cases hnc : norm with
    | finite nv hnv =>
      cases hlc : lit M ((10 : ℝ) ^ (105 : ℕ)) with
      | finite lv hlv => simpa [NormModerate, hnc, hlc, fLt, Float64Val.val] using hlt_mod
      | _ => simp [hlc, Float64Val.IsFin] at h1e105
    | _ => simp [hnc, Float64Val.IsFin] at hnorm_fin
  have hw_fin : (M.mul_ru norm JoinSec5B.float64OneAddPow2Neg10).IsFin ∧
      (M.mul_ru norm JoinSec5B.float64OneAddPow2Neg10).val = M.ru (norm.val * (1 + (2 : ℝ) ^ (-10 : ℤ))) := by
    cases hnc : norm with
    | finite nv hnv =>
      rw [hnc] at hcond hnorm_lt_350
      change 0 < nv ∧ nv < M.rn ((10 : ℝ) ^ (105 : ℕ)) at hcond
      change nv < (2 : ℝ) ^ (350 : ℤ) at hnorm_lt_350
      have hmul_le : nv * (1 + (2 : ℝ) ^ (-10 : ℤ)) ≤ (2 : ℝ) ^ (351 : ℤ) := by
        have h2 : (1 + (2 : ℝ) ^ (-10 : ℤ)) ≤ 2 := by norm_num
        have := mul_le_mul_of_nonneg_left h2 (le_of_lt hcond.1)
        calc nv * (1 + (2 : ℝ) ^ (-10 : ℤ)) ≤ nv * 2 := this
          _ ≤ (2 : ℝ) ^ (350 : ℤ) * 2 := by linarith
          _ = (2 : ℝ) ^ (351 : ℤ) := by
              rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hru_le : M.ru (nv * (1 + (2 : ℝ) ^ (-10 : ℤ))) ≤ (2 : ℝ) ^ (351 : ℤ) :=
        M.ru_least _ _ (RoundingBallsAux.isFloat64_zpow 351 (by norm_num) (by norm_num)).1 hmul_le
      have hru_nn : 0 ≤ M.ru (nv * (1 + (2 : ℝ) ^ (-10 : ℤ))) :=
        le_trans (mul_nonneg (le_of_lt hcond.1) (by positivity)) (M.ru_ge _)
      have hmax : |M.ru (nv * (1 + (2 : ℝ) ^ (-10 : ℤ)))| ≤ omegaMax := by
        rw [abs_of_nonneg hru_nn]; exact le_trans hru_le (zpow_le_omegaMax (by norm_num))
      rw [M.mul_ru_eq]
      change (roundRUVal M.ru M.ru_mem (nv * (1 + (2 : ℝ) ^ (-10 : ℤ)))).IsFin ∧
        (roundRUVal M.ru M.ru_mem (nv * (1 + (2 : ℝ) ^ (-10 : ℤ)))).val = M.ru (nv * (1 + (2 : ℝ) ^ (-10 : ℤ)))
      unfold roundRUVal; rw [dif_pos hmax]; exact ⟨trivial, rfl⟩
    | _ => simp [hnc, Float64Val.IsFin] at hnorm_fin
  set wv := (M.mul_ru norm JoinSec5B.float64OneAddPow2Neg10).val
  have hs_form : s = (bits : ℤ) - max (-340) (float64ExpField wv - 1022) := by
    rw [hs_eq]
    cases hnc : norm with
    | finite nv hnv =>
      have hc' : 0 < nv ∧ nv < M.rn ((10 : ℝ) ^ (105 : ℕ)) := by simpa [hnc, Float64Val.val] using hcond
      unfold JoinSec5B.storeRowExp; simp only [if_pos hc']
      cases hwc : M.mul_ru (.finite nv hnv) JoinSec5B.float64OneAddPow2Neg10 with
      | finite w' hw' => simp [wv, hnc, hwc, Float64Val.val]
      | _ => rw [hnc] at hw_fin; simp [hwc, Float64Val.IsFin] at hw_fin
    | _ => simp [hnc, Float64Val.IsFin] at hnorm_fin
  set e := float64ExpField wv - 1022
  by_cases he : -340 < e
  · have hmax_eq : max (-340) e = e := max_eq_right (le_of_lt he)
    have hnot_sub : ¬ (wv < (2 : ℝ) ^ (-1022 : ℤ)) := by
      intro hlt
      have : float64ExpField wv = 0 := by unfold float64ExpField; rw [if_pos hlt]
      omega
    have he_eq : e = Int.log 2 wv + 1 := by
      simp only [e, float64ExpField, if_neg hnot_sub]; omega
    have hwv_pos : 0 < wv := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)) (le_of_not_gt hnot_sub)
    have hpow_le : (2 : ℝ) ^ (e - 1) ≤ wv := by
      rw [he_eq, add_sub_cancel_right]; exact Int.zpow_log_le_self (by norm_num : 1 < 2) hwv_pos
    have hprod_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ norm.val * (1 + (2 : ℝ) ^ (-10 : ℤ)) := by
      by_contra hlt; push Not at hlt
      have hle_m := M.ru_least _ _ (RoundingBallsAux.isFloat64_zpow (-1022) (by norm_num) (by norm_num)).1 (le_of_lt hlt)
      have hwv_eq : wv = (2 : ℝ) ^ (-1022 : ℤ) := le_antisymm (hw_fin.2 ▸ hle_m) (le_of_not_gt hnot_sub)
      have hlog : Int.log 2 ((2 : ℝ) ^ (-1022 : ℤ)) = -1022 := Int.log_zpow (by norm_num : 1 < 2) (-1022)
      rw [hwv_eq, hlog] at he_eq; omega
    have hwv_le : wv ≤ 2 * norm.val := by
      rw [hw_fin.2]
      calc M.ru (norm.val * (1 + (2 : ℝ) ^ (-10 : ℤ)))
          ≤ (1 + 2 * u) * (norm.val * (1 + (2 : ℝ) ^ (-10 : ℤ))) := ru_le_of_ge M hprod_ge
        _ ≤ 2 * norm.val := by
            have hc : (1 + 2 * u) * (1 + (2 : ℝ) ^ (-10 : ℤ)) ≤ 2 := by unfold u; norm_num
            nlinarith [hnorm_pos, hc]
    have hns : (2 : ℝ) ^ ((bits : ℤ) - 2) ≤ norm.val * (2 : ℝ) ^ s := by
      rw [hs_form, hmax_eq]
      have h1 : (2 : ℝ) ^ (e - 2) ≤ norm.val := by
        have h2 : (2 : ℝ) ^ (e - 1) = 2 * (2 : ℝ) ^ (e - 2) := by
          rw [show e - 1 = (e - 2) + 1 by omega, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
        linarith [hpow_le, hwv_le]
      calc (2 : ℝ) ^ ((bits : ℤ) - 2)
          = (2 : ℝ) ^ (e - 2) * (2 : ℝ) ^ ((bits : ℤ) - e) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        _ ≤ norm.val * (2 : ℝ) ^ ((bits : ℤ) - e) := mul_le_mul_of_nonneg_right h1 (by positivity)
    exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (-173 : ℤ) ≤ (bits : ℤ) - 2)) hns
  · have hmax_eq : max (-340) e = -340 := max_eq_left (le_of_not_gt he)
    rw [hs_form, hmax_eq, sub_neg_eq_add]
    calc (2 : ℝ) ^ (-173 : ℤ)
        = (2 : ℝ) ^ (-537 : ℤ) * (2 : ℝ) ^ (364 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      _ ≤ norm.val * (2 : ℝ) ^ ((bits : ℤ) + 340) :=
          mul_le_mul hnorm_ge_537 (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (le_of_lt hnorm_pos)

private lemma rowRest_word_bd (M : ArithModel) (bits : ℕ) (R : Row)
    (norm rho : Float64Val) (s : ℤ)
    (hnoexp : R.innerExp = none) (hbits_lo : 24 ≤ bits) (hbits_le : bits ≤ 124)
    (hs_lo : -480 ≤ s) (hs_hi : s ≤ 480)
    (hnorm_fin : norm.IsFin) (hnorm_nn : 0 ≤ norm.val)
    (hrho_fin : rho.IsFin) (hrho_nn : 0 ≤ rho.val)
    (hsq_le : ∑ k ∈ Finset.range R.nVals,
      (|(R.hi k).val| + match R.lo with | none => (0 : ℝ) | some l => |(l k).val|) ^ 2 *
        (4 : ℝ) ^ (R.shift k) ≤ norm.val ^ 2)
    (hfLe : fLe (M.add_ru (M.mul_ru norm (pow2i s)) rho) (pow2i (bits : ℤ))) :
    ∀ a < R.nVals,
      |(R.hi a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ) ∧
      (∀ l, R.lo = some l → |(l a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ)) := by
  have hps : pow2i s = .finite ((2 : ℝ) ^ s) (RoundingBallsAux.isFloat64_zpow s (by omega) (by omega)) :=
    pow2i_eq s (by omega) (by omega)
  intro a ha
  have hnorm_mul : norm.val * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (124 : ℤ) := by
    have hpb : pow2i (bits : ℤ) = .finite ((2 : ℝ) ^ (bits : ℤ))
        (RoundingBallsAux.isFloat64_zpow (bits : ℤ) (by omega) (by omega)) :=
      pow2i_eq (bits : ℤ) (by omega) (by omega)
    have hmul_nni : NonNegOrInf (M.mul_ru norm (pow2i s)) :=
      nonNegOrInf_mul_ru M (nonNegOrInf_of_fin_nonneg hnorm_fin hnorm_nn)
        (by rw [hps]; exact nonNegOrInf_of_fin_nonneg trivial (zpow_nonneg (by norm_num) s))
    have hadd_nni : NonNegOrInf (M.add_ru (M.mul_ru norm (pow2i s)) rho) :=
      nonNegOrInf_add_ru M hmul_nni (nonNegOrInf_of_fin_nonneg hrho_fin hrho_nn)
    have hadd_fin : (M.add_ru (M.mul_ru norm (pow2i s)) rho).IsFin := by
      rw [hpb] at hfLe
      cases hac : M.add_ru (M.mul_ru norm (pow2i s)) rho with
      | finite _ _ => trivial
      | posInf => simp [hac, fLe] at hfLe
      | negInf => exact absurd hac hadd_nni.1
      | nan => simp [hac, fLe] at hfLe
    have hmul_fin : (M.mul_ru norm (pow2i s)).IsFin := (isFin_add_ru_args hadd_fin).1
    have hmul_val := mul_ru_val_of_nonneg M hnorm_fin (by rw [hps]; trivial)
      hnorm_nn (by rw [hps]; exact zpow_nonneg (by norm_num) s) hmul_fin
    have hadd_val := add_ru_val_of_nonneg M hmul_fin hrho_fin (hmul_nni.2 hmul_fin) hrho_nn hadd_fin
    have hadd_le : (M.add_ru (M.mul_ru norm (pow2i s)) rho).val ≤ (2 : ℝ) ^ (bits : ℤ) := by
      rw [hpb] at hfLe
      cases hac : M.add_ru (M.mul_ru norm (pow2i s)) rho with
      | finite v hv => simpa [hac, fLe, Float64Val.val] using hfLe
      | _ => simp [hac, Float64Val.IsFin] at hadd_fin
    have h1 : norm.val * (2 : ℝ) ^ s ≤ M.ru (norm.val * (2 : ℝ) ^ s) := M.ru_ge _
    have h2 : (M.mul_ru norm (pow2i s)).val = M.ru (norm.val * (2 : ℝ) ^ s) := by
      rw [hmul_val, hps]; rfl
    have h3 : (M.mul_ru norm (pow2i s)).val + rho.val ≤
        M.ru ((M.mul_ru norm (pow2i s)).val + rho.val) := M.ru_ge _
    have h4 : (2 : ℝ) ^ (bits : ℤ) ≤ (2 : ℝ) ^ (124 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [h1, h2, h3, hadd_val, hadd_le, h4, hrho_nn]
  have hsh0 : ∀ k, R.shift k = 0 := fun _ => by simp [Row.shift, hnoexp]
  have hterm_le : (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 ≤
      norm.val ^ 2 := by
    have := Finset.single_le_sum (f := fun k =>
      (|(R.hi k).val| + match R.lo with | none => (0 : ℝ) | some l => |(l k).val|) ^ 2 * (4 : ℝ) ^ (R.shift k))
      (fun k _ => by positivity) (Finset.mem_range.mpr ha)
    simpa [hsh0] using le_trans this hsq_le
  have hsum_abs : |(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ≤ norm.val := by
    have : 0 ≤ |(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val| := by
      cases R.lo <;> positivity
    nlinarith [hnorm_nn]
  constructor
  · rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) s)]
    have hh : |(R.hi a).val| ≤ norm.val := by
      cases hlo : R.lo with
      | none => simpa [hlo] using hsum_abs
      | some l => linarith [show 0 ≤ |(l a).val| by positivity, show |(R.hi a).val| + |(l a).val| ≤ norm.val by simpa [hlo] using hsum_abs]
    exact le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) hnorm_mul
  · intro l hl
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) s)]
    have hh : |(l a).val| ≤ norm.val := by
      linarith [show 0 ≤ |(R.hi a).val| by positivity, show |(R.hi a).val| + |(l a).val| ≤ norm.val by simpa [hl] using hsum_abs]
    exact le_trans (mul_le_mul_of_nonneg_right hh (by positivity)) hnorm_mul

private lemma rowRest_hre_sq (M : ArithModel) (R : Row) (s : ℤ)
    (hnoexp : R.innerExp = none) (hs_lo : -480 ≤ s) (hs_hi : s ≤ 480)
    (hre_nni : ∀ a, NonNegOrInf (rowRestEntry M R s a))
    (a : ℕ)
    (hhi_fin : (R.hi a).IsFin)
    (hlo_fin : ∀ l : ℕ → Float64Val, R.lo = some l → (l a).IsFin)
    (hwb_hi : |(R.hi a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ))
    (hwb_lo : ∀ l : ℕ → Float64Val, R.lo = some l → |(l a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ))
    (hraf : (rowRestEntry M R s a).IsFin) :
    (rowRestEntry M R s a).val ^ 2 ≤
      (1 + 2 * u) ^ 2 *
        (2 * (1 + u) ^ 2 *
          ((|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 * (4 : ℝ) ^ s) +
          2 * (2 : ℝ) ^ (-798 : ℤ)) := by
  have hhi_sp := nearestInt128_rest_le M hhi_fin (by omega) (by omega) hwb_hi
  have hhi_val : (rowNearHi M R s a).rest.abs.val ≤ (1 + u) * |(R.hi a).val| * (2 : ℝ) ^ s + (2 : ℝ) ^ (-400 : ℤ) := by
    simp only [rowNearHi, Row.ex, Row.shift, hnoexp, add_zero]
    have hv : (nearestInt128 M (R.hi a) (pow2i s)).rest.abs.val = |(nearestInt128 M (R.hi a) (pow2i s)).rest.val| := by
      cases (nearestInt128 M (R.hi a) (pow2i s)).rest <;> simp [Float64Val.abs, Float64Val.val]
    rw [hv]; exact hhi_sp.2.1
  have hlo_val : (rowNearLo M R s a).rest.abs.val ≤
      (1 + u) * (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) * (2 : ℝ) ^ s + (2 : ℝ) ^ (-400 : ℤ) := by
    simp only [rowNearLo, Row.ex, Row.shift, hnoexp, add_zero]
    cases hlo : R.lo with
    | none => simp [nearestNone, Float64Val.abs, float64Zero, Float64Val.val]
    | some l =>
      have hsp := nearestInt128_rest_le M (hlo_fin l hlo) (by omega) (by omega) (hwb_lo l hlo)
      have hv : (nearestInt128 M (l a) (pow2i s)).rest.abs.val = |(nearestInt128 M (l a) (pow2i s)).rest.val| := by
        cases (nearestInt128 M (l a) (pow2i s)).rest <;> simp [Float64Val.abs, Float64Val.val]
      rw [hv]; exact hsp.2.1
  obtain ⟨h1, h2⟩ := isFin_add_ru_args hraf
  have hn1 : 0 ≤ (rowNearHi M R s a).rest.abs.val := (nonNegOrInf_abs _).2 h1
  have hn2 : 0 ≤ (rowNearLo M R s a).rest.abs.val := (nonNegOrInf_abs _).2 h2
  have hv := add_ru_val_of_nonneg M h1 h2 hn1 hn2 hraf
  have hru := ru_add_le_of_fin M (isFloat64Unbounded_of_isFin h1) (isFloat64Unbounded_of_isFin h2) hn1 hn2
  have hsum_le : (rowNearHi M R s a).rest.abs.val + (rowNearLo M R s a).rest.abs.val ≤
      (1 + u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) * (2 : ℝ) ^ s +
        (2 : ℝ) ^ (-399 : ℤ) := by
    have h2e : (2 : ℝ) ^ (-400 : ℤ) + (2 : ℝ) ^ (-400 : ℤ) = (2 : ℝ) ^ (-399 : ℤ) := by
      have : (2 : ℝ) ^ (-399 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-400 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rw [this, zpow_one]; ring
    linarith [hhi_val, hlo_val, h2e]
  have hsq_rhs : ((1 + u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) * (2 : ℝ) ^ s +
        (2 : ℝ) ^ (-399 : ℤ)) ^ 2 ≤
      2 * (1 + u) ^ 2 * ((|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 * (4 : ℝ) ^ s) +
        2 * (2 : ℝ) ^ (-798 : ℤ) := by
    set X := (1 + u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) * (2 : ℝ) ^ s
    set Y := (2 : ℝ) ^ (-399 : ℤ)
    have hxy : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have h4s : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast (2 : ℝ) 2,
          ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have hY2 : Y ^ 2 = (2 : ℝ) ^ (-798 : ℤ) := by
      simp only [Y, sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    have hX2 : X ^ 2 = (1 + u) ^ 2 *
        ((|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 * (4 : ℝ) ^ s) := by
      simp only [X, mul_pow, h4s]; ring
    linarith
  have hnn_ra : 0 ≤ (rowRestEntry M R s a).val := (hre_nni a).2 hraf
  have hra_le : (rowRestEntry M R s a).val ≤ (1 + 2 * u) *
      ((1 + u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) * (2 : ℝ) ^ s +
        (2 : ℝ) ^ (-399 : ℤ)) := by
    unfold rowRestEntry; rw [hv]
    exact le_trans hru (mul_le_mul_of_nonneg_left hsum_le (by unfold u; norm_num))
  calc (rowRestEntry M R s a).val ^ 2
      ≤ ((1 + 2 * u) * ((1 + u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) * (2 : ℝ) ^ s +
          (2 : ℝ) ^ (-399 : ℤ))) ^ 2 := pow_le_pow_left₀ hnn_ra hra_le 2
    _ = (1 + 2 * u) ^ 2 * ((1 + u) * (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) * (2 : ℝ) ^ s +
          (2 : ℝ) ^ (-399 : ℤ)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq_rhs (sq_nonneg _)

private lemma rowRest_hrp_bd (M : ArithModel) (R : Row) (s : ℤ)
    (hre_nni : ∀ a, NonNegOrInf (rowRestEntry M R s a))
    (blk : ℕ) (hbf : (rowPartial M R s blk).IsFin) :
    (rowPartial M R s blk).val ≤ (1 + 2 * u) ^ 37 *
      ∑ lane ∈ Finset.range 32,
        ((((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e => (List.range (nParts R.cx)).map fun c =>
            (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).filter fun a => a < R.nVals).map
          fun a => (rowRestEntry M R s a).val ^ 2 + (2 : ℝ) ^ (-1074 : ℤ)).sum := by
  let laneList : ℕ → List ℕ := fun lane =>
    ((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e => (List.range (nParts R.cx)).map fun c =>
      (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).filter fun a => a < R.nVals
  let slotSum : ℕ → ℝ := fun a => (rowRestEntry M R s a).val ^ 2 + (2 : ℝ) ^ (-1074 : ℤ)
  have hlane_len : ∀ lane, (laneList lane).length ≤ 32 := by
    intro lane
    calc (laneList lane).length
        ≤ ((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e => (List.range (nParts R.cx)).map fun c =>
            (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).length := List.length_filter_le _ _
      _ ≤ 4 * (4 * 2) := by
          simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate,
            smul_eq_mul, nParts]
          cases R.cx <;> norm_num
      _ = 32 := by norm_num
  have hslot_nn : ∀ lane, 0 ≤ ((laneList lane).map slotSum).sum := fun lane =>
    List.sum_nonneg fun r hr => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      exact add_nonneg (sq_nonneg _) (zpow_nonneg (by norm_num) (-1074))
  have hwbd := warpSumRU_bound M (fun lane => (laneList lane).foldl
      (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero)
    (fun lane => by
      have hfold : ∀ (l : List ℕ) (acc : Float64Val), NonNegOrInf acc →
          NonNegOrInf (l.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) acc) := by
        intro l acc hacc; induction l generalizing acc with
        | nil => exact hacc
        | cons a rest ih => exact ih _ (nonNegOrInf_fma_ru M (hre_nni a) (hre_nni a) hacc)
      exact hfold _ _ nonNegOrInf_zero)
    (fun lane => (1 + 2 * u) ^ 32 * ((laneList lane).map slotSum).sum)
    (fun lane => mul_nonneg (pow_nonneg (by unfold u; norm_num) 32) (hslot_nn lane))
    (fun lane _ hlf => by
      have hfb := foldl_fma_ru_bound M (laneList lane) (rowRestEntry M R s) float64Zero
        (fun a _ => hre_nni a) nonNegOrInf_zero hlf
      have hmap_eq : ((laneList lane).map fun a => (rowRestEntry M R s a).val ^ 2).sum +
          ((laneList lane).length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) =
          ((laneList lane).map slotSum).sum := by
        have hgen : ∀ ll : List ℕ,
            (ll.map fun a => (rowRestEntry M R s a).val ^ 2).sum +
              (ll.length : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) = (ll.map slotSum).sum := by
          intro ll; induction ll with
          | nil => simp
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, slotSum] at ih ⊢
            linarith
        exact hgen _
      have hpow := pow_le_pow_right₀ (by unfold u; norm_num : (1 : ℝ) ≤ 1 + 2 * u) (hlane_len lane)
      calc _ ≤ (1 + 2 * u) ^ (laneList lane).length * (0 + ((laneList lane).map slotSum).sum) := by
            rw [← hmap_eq]; simpa [float64Zero, Float64Val.val] using hfb.2.2
        _ ≤ (1 + 2 * u) ^ 32 * ((laneList lane).map slotSum).sum := by
            rw [zero_add]; exact mul_le_mul_of_nonneg_right hpow (hslot_nn lane))
    hbf
  calc (rowPartial M R s blk).val
      ≤ (1 + 2 * u) ^ 5 * ∑ lane ∈ Finset.range 32, (1 + 2 * u) ^ 32 * ((laneList lane).map slotSum).sum := hwbd.2
    _ = (1 + 2 * u) ^ 37 * ∑ lane ∈ Finset.range 32, ((laneList lane).map slotSum).sum := by
        rw [← Finset.mul_sum, show 37 = 5 + 32 by norm_num, pow_add]; ring

lemma rowRest_le_two_norm (M : ArithModel) (Lb : ArithLibsV5) (cx : Bool) (m bits : ℕ) (R : Row)
    (hO : OutsideFactsV5 M Lb)
    (hcx : R.cx = cx) (hm : R.inner = m) (hnoexp : R.innerExp = none)
    (hsign : R.innerSign = 1 ∨ R.innerSign = -1) (hm_le : m ≤ 2 ^ 50)
    (hnor : ToIntegersNoReport M Lb R bits none) :
    let A := toIntegers M Lb R bits none false cx
    A.rest.val ≤ 2 * A.norm.val := by
  set norm := rowNorm M Lb R
  set s := rowExpOf M bits norm none
  set rho := rowRho M Lb R s norm
  have h101 := rnd_101 M Lb R hO hsign (fun p hp => by simp [hnoexp] at hp) hnor.2.2.2.1
  have h102 := rnd_102 M Lb R bits none false cx hO hsign hnor
  have hs_lo : -480 ≤ s := hnor.2.2.2.2.2.1
  have hs_hi : s ≤ 480 := hnor.2.2.2.2.1
  have hbits_lo : 24 ≤ bits := hnor.1
  have hbits_le : bits ≤ 124 := hnor.2.1
  have hps : pow2i s = .finite ((2 : ℝ) ^ s) (RoundingBallsAux.isFloat64_zpow s (by omega) (by omega)) :=
    pow2i_eq s (by omega) (by omega)
  have hps_neg : pow2i (-s) = .finite ((2 : ℝ) ^ (-s)) (RoundingBallsAux.isFloat64_zpow (-s) (by omega) (by omega)) :=
    pow2i_eq (-s) (by omega) (by omega)
  have hword_bd : ∀ a < R.nVals,
      |(R.hi a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ) ∧
      (∀ l, R.lo = some l → |(l a).val * (2 : ℝ) ^ s| ≤ (2 : ℝ) ^ (124 : ℤ)) :=
    rowRest_word_bd M bits R norm rho s hnoexp hbits_lo hbits_le hs_lo hs_hi
      h101.1 h101.2.1 h102.1 h102.2.1 h101.2.2.2 hnor.2.2.2.2.2.2
  have hre_nni : ∀ a, NonNegOrInf (rowRestEntry M R s a) := fun a =>
    nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _)
  have hrp_nni : ∀ blk, NonNegOrInf (rowPartial M R s blk) := by
    intro blk; unfold rowPartial
    have hstep : ∀ d (q : ℕ → Float64Val), (∀ k, NonNegOrInf (q k)) → ∀ k, NonNegOrInf (warpStep M d q k) :=
      fun d q hq k => nonNegOrInf_add_ru M (hq k) (hq (k ^^^ d))
    apply hstep 1 _ (hstep 2 _ (hstep 4 _ (hstep 8 _ (hstep 16 _ _)))) 0
    intro lane
    have hfold : ∀ (l : List ℕ) (acc : Float64Val), NonNegOrInf acc →
        NonNegOrInf (l.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) acc) := by
      intro l acc hacc; induction l generalizing acc with
      | nil => exact hacc
      | cons a rest ih => exact ih _ (nonNegOrInf_fma_ru M (hre_nni a) (hre_nni a) hacc)
    exact hfold _ _ nonNegOrInf_zero
  set K : ℕ := ceilDiv (padded128 R.inner) 512
  set S : Float64Val := (List.range K).foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero
  have hS_nni : NonNegOrInf S := by
    have hfold : ∀ (l : List ℕ) (acc : Float64Val), NonNegOrInf acc →
        NonNegOrInf (l.foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) acc) := by
      intro l acc hacc; induction l generalizing acc with
      | nil => exact hacc
      | cons k rest ih => exact ih _ (nonNegOrInf_add_ru M hacc (hrp_nni k))
    exact hfold _ _ nonNegOrInf_zero
  have hrho_fin : rho.IsFin := h102.1
  have hrest_val : (toIntegers M Lb R bits none false cx).rest.val =
      (M.mul_ru rho (pow2i (-s))).val := rfl
  have hnorm_eq : (toIntegers M Lb R bits none false cx).norm = norm := rfl
  dsimp only
  rw [hrest_val, hnorm_eq]
  have hrest_fin : (M.mul_ru rho (pow2i (-s))).IsFin := h102.2.2.1
  have hrest_eq_ru : (M.mul_ru rho (pow2i (-s))).val = M.ru (rho.val * (2 : ℝ) ^ (-s)) := by
    rw [mul_ru_val_of_nonneg M hrho_fin (by rw [hps_neg]; trivial) h102.2.1 (by rw [hps_neg]; exact zpow_nonneg (by norm_num) (-s)) hrest_fin,
        hps_neg]; rfl
  rw [hrest_eq_ru]
  by_cases hn0 : norm.val = 0
  ·
    have hzero : ∀ a < R.nVals, (R.hi a).val = 0 ∧ ∀ l, R.lo = some l → (l a).val = 0 := by
      intro a ha
      have hsh0 : ∀ k, R.shift k = 0 := fun _ => by simp [Row.shift, hnoexp]
      have hle : (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 ≤ 0 := by
        have := Finset.single_le_sum (f := fun k =>
          (|(R.hi k).val| + match R.lo with | none => (0 : ℝ) | some l => |(l k).val|) ^ 2 * (4 : ℝ) ^ (R.shift k))
          (fun k _ => by positivity) (Finset.mem_range.mpr ha)
        have h := le_trans this h101.2.2.2
        have hn0' : (rowNorm M Lb R).val = 0 := hn0
        simpa [hsh0, hn0'] using h
      have h0 : |(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) = 0 := by
        have hnn : 0 ≤ |(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val| := by
          cases R.lo <;> positivity
        nlinarith
      cases hlo : R.lo with
      | none =>
        simp [hlo] at h0
        exact ⟨h0, fun _ h => by simp at h⟩
      | some l =>
        simp [hlo] at h0
        have ha0 : |(R.hi a).val| = 0 := by linarith [abs_nonneg (R.hi a).val, abs_nonneg (l a).val]
        have hl0 : |(l a).val| = 0 := by linarith [abs_nonneg (R.hi a).val, abs_nonneg (l a).val]
        exact ⟨abs_eq_zero.mp ha0, fun l' hl' => by cases hl'; exact abs_eq_zero.mp hl0⟩
    have hre0 : ∀ a < R.nVals, rowRestEntry M R s a = float64Zero := by
      intro a ha
      have hz := hzero a ha
      have hhi := (nearestInt128_rest_le M (h101.2.2.1 a ha).1 (by omega) (by omega) (hword_bd a ha).1).2.2 hz.1
      have hhif := (nearestInt128_rest_le M (h101.2.2.1 a ha).1 (by omega) (by omega) (hword_bd a ha).1).1
      have hhi_eq : (rowNearHi M R s a).rest.abs = float64Zero := by
        simp only [rowNearHi, Row.ex, Row.shift, hnoexp, add_zero] at hhif hhi ⊢
        cases hr : (nearestInt128 M (R.hi a) (pow2i s)).rest with
        | finite v hv =>
          have : v = 0 := by simpa [hr, Float64Val.val] using hhi
          subst this; simp [Float64Val.abs, float64Zero]
        | _ => simp [hr, Float64Val.IsFin] at hhif
      have hlo_eq : (rowNearLo M R s a).rest.abs = float64Zero := by
        simp only [rowNearLo, Row.ex, Row.shift, hnoexp, add_zero]
        cases hlo : R.lo with
        | none => simp [nearestNone, Float64Val.abs, float64Zero]
        | some l =>
          have hlz := hz.2 l hlo
          have hlf := (nearestInt128_rest_le M ((h101.2.2.1 a ha).2 l hlo) (by omega) (by omega) ((hword_bd a ha).2 l hlo)).1
          have hlr := (nearestInt128_rest_le M ((h101.2.2.1 a ha).2 l hlo) (by omega) (by omega) ((hword_bd a ha).2 l hlo)).2.2 hlz
          cases hr : (nearestInt128 M (l a) (pow2i s)).rest with
          | finite v hv =>
            have : v = 0 := by simpa [hr, Float64Val.val] using hlr
            subst this; simp [Float64Val.abs, float64Zero]
          | _ => simp [hr, Float64Val.IsFin] at hlf
      rw [rowRestEntry, hhi_eq, hlo_eq, M.add_ru_eq]
      change roundRUVal M.ru M.ru_mem (0 + 0) = float64Zero
      rw [add_zero]; unfold roundRUVal
      rw [dif_pos (by rw [ru_zero, abs_zero]; exact le_trans (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ)) pow2_1023_le_omegaMax)]
      simp [ru_zero, float64Zero]
    have hfma0 : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by
      rw [M.fma_ru_eq]; change roundRUVal M.ru M.ru_mem (0 * 0 + 0) = float64Zero
      simp only [mul_zero, add_zero]; unfold roundRUVal
      rw [dif_pos (by rw [ru_zero, abs_zero]; exact le_trans (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ)) pow2_1023_le_omegaMax)]
      simp [ru_zero, float64Zero]
    have hadd0 : M.add_ru float64Zero float64Zero = float64Zero := by
      rw [M.add_ru_eq]; change roundRUVal M.ru M.ru_mem (0 + 0) = float64Zero
      simp only [add_zero]; unfold roundRUVal
      rw [dif_pos (by rw [ru_zero, abs_zero]; exact le_trans (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ)) pow2_1023_le_omegaMax)]
      simp [ru_zero, float64Zero]
    have hrp0 : ∀ blk, rowPartial M R s blk = float64Zero := by
      intro blk; unfold rowPartial
      have hlane0 : ∀ lane, (((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e =>
          (List.range (nParts R.cx)).map fun c => (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).filter
          fun a => a < R.nVals).foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq)
          float64Zero = float64Zero := by
        intro lane
        have hf : ∀ (l : List ℕ), (∀ a ∈ l, a < R.nVals) →
            l.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero = float64Zero := by
          intro l hl; induction l with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.foldl_cons, hre0 a (hl a (by simp)), hfma0]
            exact ih (fun b hb => hl b (by simp [hb]))
        exact hf _ (fun a ha => by simpa using (List.mem_filter.mp ha).2)
      simp only [hlane0, warpSumRU, warpStep, hadd0]
    have hS0 : S = float64Zero := by
      change (List.range K).foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero = float64Zero
      have hf : ∀ (l : List ℕ), l.foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero = float64Zero := by
        intro l; induction l with
        | nil => rfl
        | cons k rest ih => simp only [List.foldl_cons, hrp0 k, hadd0]; exact ih
      exact hf _
    have hrho0 : rho.val = 0 := by
      change (rowRho M Lb R s norm).val = 0
      unfold rowRho; change (if fLt float64Zero S ∨ fLt float64Zero norm then _ else S).val = 0
      rw [hS0, if_neg]
      · rfl
      · rintro (h1 | h2)
        · simp [fLt, float64Zero] at h1
        · cases hnc : norm with
          | finite v hv =>
            have : v = 0 := by simpa [hnc, Float64Val.val] using hn0
            simp [hnc, this, fLt, float64Zero] at h2
          | _ => have hnf : norm.IsFin := h101.1; simp [hnc, Float64Val.IsFin] at hnf
    rw [hrho0, zero_mul, ru_zero, hn0]; norm_num
  ·
    have hnorm_pos : 0 < norm.val := lt_of_le_of_ne h101.2.1 (Ne.symm hn0)
    have hnorm_ge_537 : (2 : ℝ) ^ (-537 : ℤ) ≤ norm.val :=
      rowNorm_pos_ge_537 M Lb R hO hnoexp h101.1 hnorm_pos
    have hns_ge : (2 : ℝ) ^ (-173 : ℤ) ≤ norm.val * (2 : ℝ) ^ s :=
      rowRest_ns_ge M bits norm s hbits_lo hbits_le h101.1 hnorm_pos hnorm_ge_537 hnor.2.2.2.1 rfl

    have hS_fin : S.IsFin := by
      have hrho_eq : rho = if fLt float64Zero S ∨ fLt float64Zero norm then
          M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero) else S := rfl
      rw [hrho_eq] at hrho_fin
      have hfn : fLt float64Zero norm := by
        cases hnc : norm with
        | finite nv hnv => simpa [hnc, fLt, float64Zero, Float64Val.val] using hnorm_pos
        | _ => have hnf : norm.IsFin := h101.1; simp [hnc, Float64Val.IsFin] at hnf
      simp only [hfn, or_true, if_true] at hrho_fin
      have hsq_fin := (isFin_add_ru_args hrho_fin).1
      rw [hO.out1_card.1] at hsq_fin
      cases hsc : S with
      | finite _ _ => trivial
      | posInf => simp [hsc, Float64Val.IsFin] at hsq_fin
      | negInf => exact absurd hsc hS_nni.1
      | nan => simp [hsc, Float64Val.IsFin] at hsq_fin

    have hre_sq : ∀ a < R.nVals, (rowRestEntry M R s a).IsFin →
        (rowRestEntry M R s a).val ^ 2 ≤
          (1 + 2 * u) ^ 2 *
            (2 * (1 + u) ^ 2 *
              ((|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2 * (4 : ℝ) ^ s) +
              2 * (2 : ℝ) ^ (-798 : ℤ)) :=
      fun a ha hraf => rowRest_hre_sq M R s hnoexp hs_lo hs_hi hre_nni a
        (h101.2.2.1 a ha).1 (h101.2.2.1 a ha).2 (hword_bd a ha).1 (hword_bd a ha).2 hraf

    have hK_le : K ≤ 2 ^ 41 + 1 := by
      simp only [K, padded128, ceilDiv]; omega
    have hS_outer := foldl_add_ru_bound M (List.range K) (rowPartial M R s) float64Zero
      (fun k _ => hrp_nni k) nonNegOrInf_zero hS_fin
    let laneList : ℕ → ℕ → List ℕ := fun blk lane =>
      ((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e => (List.range (nParts R.cx)).map fun c =>
        (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).filter fun a => a < R.nVals
    let slotSum : ℕ → ℝ := fun a => (rowRestEntry M R s a).val ^ 2 + (2 : ℝ) ^ (-1074 : ℤ)
    have hrp_bd : ∀ blk, (rowPartial M R s blk).IsFin →
        (rowPartial M R s blk).val ≤ (1 + 2 * u) ^ 37 *
          ∑ lane ∈ Finset.range 32, ((laneList blk lane).map slotSum).sum :=
      fun blk hbf => rowRest_hrp_bd M R s hre_nni blk hbf

    let allSlots : List ℕ := (List.range K).flatMap fun blk => (List.range 32).flatMap fun lane => laneList blk lane
    have hall_lt : ∀ a ∈ allSlots, a < R.nVals := by
      intro a ha
      simp only [allSlots, List.mem_flatMap, laneList, List.mem_filter, decide_eq_true_eq] at ha
      rcases ha with ⟨_, _, _, _, ha⟩; exact ha.2
    have hall_nodup : allSlots.Nodup :=
      rowRest_allSlots_nodup K R.nVals (nParts R.cx) (by simp [nParts])
    have hall_fin : ∀ a ∈ allSlots, (rowRestEntry M R s a).IsFin := by
      intro a ha
      simp only [allSlots, List.mem_flatMap, List.mem_range] at ha
      rcases ha with ⟨blk, hblk, lane, hlane, ha'⟩
      have hbf : (rowPartial M R s blk).IsFin := hS_outer.2.1 blk (List.mem_range.mpr hblk)
      have hwf := foldl_fma_ru_bound M (laneList blk lane) (rowRestEntry M R s) float64Zero
        (fun x _ => hre_nni x) nonNegOrInf_zero (warpSumRU_arg_isFin M _ hbf lane hlane)
      exact hwf.2.1 a ha'
    let fR : ℕ → ℝ := fun a => (|(R.hi a).val| + match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) ^ 2
    have hsum_all_slots : (allSlots.map slotSum).sum ≤
        ∑ a ∈ Finset.range R.nVals,
          ((1 + 2 * u) ^ 2 * (2 * (1 + u) ^ 2 * (fR a * (4 : ℝ) ^ s) + 2 * (2 : ℝ) ^ (-798 : ℤ)) +
            (2 : ℝ) ^ (-1074 : ℤ)) := by
      have hsub : allSlots.toFinset ⊆ Finset.range R.nVals := by
        intro a ha; exact Finset.mem_range.mpr (hall_lt a (List.mem_toFinset.mp ha))
      have h1 : (allSlots.map slotSum).sum = ∑ a ∈ allSlots.toFinset, slotSum a :=
        list_map_sum_eq_finset_sum allSlots hall_nodup slotSum
      rw [h1]
      calc ∑ a ∈ allSlots.toFinset, slotSum a
          ≤ ∑ a ∈ allSlots.toFinset,
              ((1 + 2 * u) ^ 2 * (2 * (1 + u) ^ 2 * (fR a * (4 : ℝ) ^ s) + 2 * (2 : ℝ) ^ (-798 : ℤ)) +
                (2 : ℝ) ^ (-1074 : ℤ)) := Finset.sum_le_sum fun a ha => by
            have ham := List.mem_toFinset.mp ha
            exact add_le_add (hre_sq a (hall_lt a ham) (hall_fin a ham)) le_rfl
        _ ≤ ∑ a ∈ Finset.range R.nVals,
              ((1 + 2 * u) ^ 2 * (2 * (1 + u) ^ 2 * (fR a * (4 : ℝ) ^ s) + 2 * (2 : ℝ) ^ (-798 : ℤ)) +
                (2 : ℝ) ^ (-1074 : ℤ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              add_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg
                (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (zpow_nonneg (by norm_num) s)))
                (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) (-798)))))
                (zpow_nonneg (by norm_num) (-1074))
    have hS_le : S.val ≤ (205 / 100 : ℝ) * (norm.val * (2 : ℝ) ^ s) ^ 2 := by
      have hS_map : ((List.range K).map fun k => (rowPartial M R s k).val).sum ≤
          (1 + 2 * u) ^ 37 * (allSlots.map slotSum).sum :=
        rowRest_map_sum_le K (fun k => (rowPartial M R s k).val) laneList slotSum
          (fun blk hblk => hrp_bd blk (hS_outer.2.1 blk hblk))
      have hsh0 : ∀ k, R.shift k = 0 := fun _ => by simp [Row.shift, hnoexp]
      have h101s : ∑ a ∈ Finset.range R.nVals, fR a ≤ norm.val ^ 2 := by
        have h := h101.2.2.2
        simp only [hsh0, zpow_zero, mul_one] at h
        exact h
      have hnv : R.nVals ≤ 2 ^ 51 := by simp only [Row.nVals, hm, hcx, nParts]; split_ifs <;> omega
      have hall_nn : 0 ≤ (allSlots.map slotSum).sum :=
        List.sum_nonneg fun r hr => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
          exact add_nonneg (sq_nonneg _) (zpow_nonneg (by norm_num) (-1074))
      have hS_ub : S.val ≤ (1 + 2 * u) ^ K * ((List.range K).map fun k => (rowPartial M R s k).val).sum := by
        have hb := hS_outer.2.2
        rw [List.length_range, show float64Zero.val = 0 from rfl, zero_add] at hb
        exact hb
      exact rowRest_S_combine K R.nVals s norm.val S.val
        ((List.range K).map fun k => (rowPartial M R s k).val).sum (allSlots.map slotSum).sum fR
        (Nat.add_le_add_right hK_le 37 |> fun h => le_trans h (by norm_num)) hnv hns_ge h101s hS_ub hS_map hall_nn hsum_all_slots

    have hrho_eq : rho = M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero) := by
      have hfn : fLt float64Zero norm := by
        cases hnc : norm with
        | finite nv hnv => simpa [hnc, fLt, float64Zero, Float64Val.val] using hnorm_pos
        | _ => have hnf : norm.IsFin := h101.1; simp [hnc, Float64Val.IsFin] at hnf
      change (if fLt float64Zero S ∨ fLt float64Zero norm then
        M.add_ru (Lb.sqrt_ru S) (if fLt float64Zero S then f64 ((2 : ℝ) ^ (-500 : ℤ)) else float64Zero) else S) = _
      simp only [hfn, or_true, if_true]
    exact rowRest_final_bound M Lb hO norm rho S s hnorm_pos hnorm_ge_537 hns_ge
      hrho_fin h102.2.1 hS_fin (hS_nni.2 hS_fin) hS_le hrho_eq

lemma errorBound_le_four_norm (M : ArithModel) (A B : RowInts)
    (hAn : A.norm.IsFin) (hAnn : 0 ≤ A.norm.val) (hA_le : A.norm.val ≤ (2 : ℝ) ^ (350 : ℤ))
    (hA_floor : A.norm.val = 0 ∨ (2 : ℝ) ^ (-537 : ℤ) ≤ A.norm.val)
    (hAr : A.rest.IsFin) (hArnn : 0 ≤ A.rest.val) (hAr_le : A.rest.val ≤ 2 * A.norm.val)
    (hBeq_n : B.norm = A.norm) (hBeq_r : B.rest = A.rest) :
    let eb := errorBound M A B float64One
    eb.1.IsFin ∧ eb.2.1.IsFin ∧ eb.2.2.1.IsFin ∧ eb.2.2.2.IsFin ∧
    0 ≤ eb.1.val ∧ 0 ≤ eb.2.1.val ∧ 0 ≤ eb.2.2.1.val ∧ 0 ≤ eb.2.2.2.val ∧
    eb.1.val ≤ 4 * A.norm.val ∧ eb.2.1.val ≤ 4 * A.norm.val ∧
    eb.2.2.1.val ≤ 4 * A.norm.val ∧ eb.2.2.2.val ≤ 4 * A.norm.val := by
  have hup := oneAddPow2Neg48_spec
  have h145 := pow2Neg145_spec
  have habs1 : float64One.abs = float64One := by simp [Float64Val.abs, float64One]
  have hmul1 : ∀ x : Float64Val, x.IsFin → M.mul_rn x float64One = x := by
    intro x hx; cases x with
    | finite xv hxv =>
      rw [M.mul_rn_eq]; change roundRNVal M.rn M.rn_mem (xv * 1) = .finite xv hxv
      rw [mul_one]; exact roundRNVal_exact M hxv
    | _ => simp [Float64Val.IsFin] at hx
  have hmul_le : ∀ (a b : Float64Val), a.IsFin → b.IsFin → 0 ≤ a.val → 0 ≤ b.val →
      a.val * b.val ≤ omegaMax →
      (M.mul_rn a b).IsFin ∧ 0 ≤ (M.mul_rn a b).val ∧
      (M.mul_rn a b).val ≤ (1 + u) * (a.val * b.val) + (2 : ℝ) ^ (-1075 : ℤ) := by
    intro a b ha hb hann hbnn hle
    cases a with
    | finite av hav =>
      cases b with
      | finite bv hbv =>
        rw [M.mul_rn_eq]
        change (roundRNVal M.rn M.rn_mem (av * bv)).IsFin ∧
          0 ≤ (roundRNVal M.rn M.rn_mem (av * bv)).val ∧
          (roundRNVal M.rn M.rn_mem (av * bv)).val ≤ (1 + u) * (av * bv) + (2 : ℝ) ^ (-1075 : ℤ)
        have hnn : 0 ≤ M.rn (av * bv) := Rnd205Main.rn_nonneg M (mul_nonneg hann hbnn)
        have hrle : M.rn (av * bv) ≤ omegaMax := by
          calc M.rn (av * bv) ≤ M.rn omegaMax := rn_mono M hle
            _ = omegaMax := rn_exact M omegaMax_mem
        unfold roundRNVal; rw [dif_pos (by rwa [abs_of_nonneg hnn])]
        change 0 ≤ av at hann; change 0 ≤ bv at hbnn
        have hbd := rn_abs_le_any M (x := av * bv)
        rw [abs_of_nonneg hnn, abs_of_nonneg (mul_nonneg hann hbnn)] at hbd
        exact ⟨trivial, hnn, hbd⟩
      | _ => simp [Float64Val.IsFin] at hb
    | _ => simp [Float64Val.IsFin] at ha
  have hadd_le : ∀ (a b : Float64Val), a.IsFin → b.IsFin → 0 ≤ a.val → 0 ≤ b.val →
      a.val + b.val ≤ omegaMax →
      (M.add_rn a b).IsFin ∧ 0 ≤ (M.add_rn a b).val ∧
      (M.add_rn a b).val ≤ (1 + u) * (a.val + b.val) := by
    intro a b ha hb hann hbnn hle
    cases a with
    | finite av hav =>
      cases b with
      | finite bv hbv =>
        rw [M.add_rn_eq]
        change (roundRNVal M.rn M.rn_mem (av + bv)).IsFin ∧
          0 ≤ (roundRNVal M.rn M.rn_mem (av + bv)).val ∧
          (roundRNVal M.rn M.rn_mem (av + bv)).val ≤ (1 + u) * (av + bv)
        have hnn : 0 ≤ M.rn (av + bv) := Rnd205Main.rn_nonneg M (add_nonneg hann hbnn)
        have hrle : M.rn (av + bv) ≤ omegaMax := by
          calc M.rn (av + bv) ≤ M.rn omegaMax := rn_mono M hle
            _ = omegaMax := rn_exact M omegaMax_mem
        unfold roundRNVal; rw [dif_pos (by rwa [abs_of_nonneg hnn])]
        change 0 ≤ av at hann; change 0 ≤ bv at hbnn
        have hbd := Rnd205Main.rn_add_le_one_add_u M hav.1 hbv.1
        rw [abs_of_nonneg (add_nonneg hann hbnn)] at hbd
        refine ⟨trivial, hnn, ?_⟩
        change M.rn (av + bv) ≤ (1 + u) * (av + bv)
        linarith only [(abs_le.mp hbd).2]
      | _ => simp [Float64Val.IsFin] at hb
    | _ => simp [Float64Val.IsFin] at ha
  have hmul_zero_r : ∀ a : Float64Val, a.IsFin → M.mul_rn float64Zero a = float64Zero := by
    intro a ha; cases a with
    | finite av hav =>
      rw [M.mul_rn_eq]; change roundRNVal M.rn M.rn_mem (0 * av) = float64Zero
      rw [zero_mul]; unfold roundRNVal
      rw [dif_pos (by rw [Rnd205Main.rn_zero M, abs_zero]; exact le_trans (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ)) pow2_1023_le_omegaMax)]
      simp [Rnd205Main.rn_zero M, float64Zero]
    | _ => simp [Float64Val.IsFin] at ha
  have hmul_zero_l : ∀ a : Float64Val, a.IsFin → M.mul_rn a float64Zero = float64Zero := by
    intro a ha; cases a with
    | finite av hav =>
      rw [M.mul_rn_eq]; change roundRNVal M.rn M.rn_mem (av * 0) = float64Zero
      rw [mul_zero]; unfold roundRNVal
      rw [dif_pos (by rw [Rnd205Main.rn_zero M, abs_zero]; exact le_trans (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ)) pow2_1023_le_omegaMax)]
      simp [Rnd205Main.rn_zero M, float64Zero]
    | _ => simp [Float64Val.IsFin] at ha
  have hadd_zero : M.add_rn float64Zero float64Zero = float64Zero := by
    rw [M.add_rn_eq]; change roundRNVal M.rn M.rn_mem (0 + 0) = float64Zero
    rw [add_zero]; unfold roundRNVal
    rw [dif_pos (by rw [Rnd205Main.rn_zero M, abs_zero]; exact le_trans (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ)) pow2_1023_le_omegaMax)]
    simp [Rnd205Main.rn_zero M, float64Zero]
  have hmul1_l : ∀ x : Float64Val, x.IsFin → M.mul_rn float64One x = x := by
    intro x hx; cases x with
    | finite xv hxv =>
      rw [M.mul_rn_eq]; change roundRNVal M.rn M.rn_mem (1 * xv) = .finite xv hxv
      rw [one_mul]; exact roundRNVal_exact M hxv
    | _ => simp [Float64Val.IsFin] at hx
  simp only [errorBound, hBeq_n, hBeq_r, habs1]
  rw [hmul1_l JoinSec5B.float64OneAddPow2Neg48 hup.1]
  rcases hA_floor with h0 | hfloor
  · have hr0 : A.rest.val = 0 := le_antisymm (by linarith) hArnn
    have hAn0 : A.norm = float64Zero := by
      cases hnc : A.norm with
      | finite v hv => rw [hnc] at h0; change v = 0 at h0; subst h0; rfl
      | _ => rw [hnc] at hAn; simp [Float64Val.IsFin] at hAn
    have hAr0 : A.rest = float64Zero := by
      cases hrc : A.rest with
      | finite v hv => rw [hrc] at hr0; change v = 0 at hr0; subst hr0; rfl
      | _ => rw [hrc] at hAr; simp [Float64Val.IsFin] at hAr
    rw [hAn0, hAr0, hadd_zero, hmul_zero_r _ hup.1, hmul_zero_r _ h145.1, hadd_zero, hmul_zero_r _ hup.1,
        hmul1 float64Zero trivial]
    simp [float64Zero, Float64Val.IsFin, Float64Val.val]
  · have h350_le : (2 : ℝ) ^ (354 : ℤ) ≤ omegaMax := zpow_le_omegaMax (by norm_num)
    have h4_350 : 4 * (2 : ℝ) ^ (350 : ℤ) ≤ (2 : ℝ) ^ (354 : ℤ) := by
      rw [show (354 : ℤ) = 4 + 350 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hp : 0 ≤ (2 : ℝ) ^ (350 : ℤ) := zpow_nonneg (by norm_num) 350
      have h24 : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
      rw [h24]
      exact mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 16) hp
    have hsum_le : A.norm.val + A.rest.val ≤ omegaMax :=
      calc A.norm.val + A.rest.val ≤ 3 * A.norm.val := by linarith only [hAr_le]
        _ ≤ 4 * A.norm.val := by linarith only [hAnn]
        _ ≤ 4 * (2 : ℝ) ^ (350 : ℤ) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
        _ ≤ (2 : ℝ) ^ (354 : ℤ) := h4_350
        _ ≤ omegaMax := h350_le
    have hs := hadd_le A.norm A.rest hAn hAr hAnn hArnn hsum_le
    have h1u_nn : 0 ≤ 1 + u := by unfold u; norm_num
    have hs_le : (M.add_rn A.norm A.rest).val ≤ (1 + u) * (3 * A.norm.val) :=
      le_trans hs.2.2 (mul_le_mul_of_nonneg_left (by linarith only [hAr_le]) h1u_nn)
    have hna_prod : (M.add_rn A.norm A.rest).val * JoinSec5B.float64OneAddPow2Neg48.val ≤ omegaMax := by
      rw [hup.2]
      have hc : (1 + u) * 3 * (1 + (2 : ℝ) ^ (-48 : ℤ)) ≤ 4 := by unfold u; norm_num
      calc (M.add_rn A.norm A.rest).val * (1 + (2 : ℝ) ^ (-48 : ℤ))
          ≤ (1 + u) * (3 * A.norm.val) * (1 + (2 : ℝ) ^ (-48 : ℤ)) :=
            mul_le_mul_of_nonneg_right hs_le (by positivity)
        _ = ((1 + u) * 3 * (1 + (2 : ℝ) ^ (-48 : ℤ))) * A.norm.val := by ring
        _ ≤ 4 * A.norm.val := mul_le_mul_of_nonneg_right hc hAnn
        _ ≤ 4 * (2 : ℝ) ^ (350 : ℤ) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
        _ ≤ (2 : ℝ) ^ (354 : ℤ) := h4_350
        _ ≤ omegaMax := h350_le
    have hna := hmul_le _ _ hs.1 hup.1 hs.2.1 (by rw [hup.2]; positivity) hna_prod
    have h1075 : (2 : ℝ) ^ (-1075 : ℤ) ≤ (1 / 100 : ℝ) * A.norm.val := by
      have h1 : (2 : ℝ) ^ (-1075 : ℤ) ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (-537 : ℤ) := by
        have h2 : (2 : ℝ) ^ (-7 : ℤ) ≤ (1 / 100 : ℝ) := by norm_num
        calc (2 : ℝ) ^ (-1075 : ℤ) ≤ (2 : ℝ) ^ (-544 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = (2 : ℝ) ^ (-7 : ℤ) * (2 : ℝ) ^ (-537 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (1 / 100 : ℝ) * (2 : ℝ) ^ (-537 : ℤ) := mul_le_mul_of_nonneg_right h2 (zpow_nonneg (by norm_num) (-537))
      exact le_trans h1 (mul_le_mul_of_nonneg_left hfloor (by norm_num))
    set na := M.mul_rn (M.add_rn A.norm A.rest) JoinSec5B.float64OneAddPow2Neg48
    have hna_le : na.val ≤ 4 * A.norm.val := by
      have hna_bd := hna.2.2; rw [hup.2] at hna_bd
      have hc : (1 + u) * (1 + u) * 3 * (1 + (2 : ℝ) ^ (-48 : ℤ)) ≤ (7 / 2 : ℝ) := by unfold u; norm_num
      calc na.val ≤ (1 + u) * ((M.add_rn A.norm A.rest).val * (1 + (2 : ℝ) ^ (-48 : ℤ))) + (2 : ℝ) ^ (-1075 : ℤ) := hna_bd
        _ ≤ (1 + u) * ((1 + u) * (3 * A.norm.val) * (1 + (2 : ℝ) ^ (-48 : ℤ))) + (2 : ℝ) ^ (-1075 : ℤ) :=
            add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le (by positivity)) h1u_nn) le_rfl
        _ = ((1 + u) * (1 + u) * 3 * (1 + (2 : ℝ) ^ (-48 : ℤ))) * A.norm.val + (2 : ℝ) ^ (-1075 : ℤ) := by ring
        _ ≤ (7 / 2 : ℝ) * A.norm.val + (1 / 100 : ℝ) * A.norm.val :=
            add_le_add (mul_le_mul_of_nonneg_right hc hAnn) h1075
        _ ≤ 4 * A.norm.val := by linarith only [hAnn]
    have ht1_prod : na.val * JoinSec5B.float64Pow2Neg145.val ≤ omegaMax := by
      rw [h145.2]
      have hp145 : 0 ≤ (2 : ℝ) ^ (-145 : ℤ) := zpow_nonneg (by norm_num) (-145)
      have hp145_le : (2 : ℝ) ^ (-145 : ℤ) ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-145 : ℤ) ≤ 0)
      calc na.val * (2 : ℝ) ^ (-145 : ℤ) ≤ (4 * A.norm.val) * 1 :=
            mul_le_mul hna_le hp145_le hp145 (by linarith only [hAnn])
        _ = 4 * A.norm.val := mul_one _
        _ ≤ 4 * (2 : ℝ) ^ (350 : ℤ) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
        _ ≤ (2 : ℝ) ^ (354 : ℤ) := h4_350
        _ ≤ omegaMax := h350_le
    have ht1 := hmul_le na JoinSec5B.float64Pow2Neg145 hna.1 h145.1 hna.2.1 (by rw [h145.2]; positivity) ht1_prod
    set t1 := M.mul_rn na JoinSec5B.float64Pow2Neg145
    have ht1_le : t1.val ≤ (1 / 2 : ℝ) * A.norm.val := by
      have ht1_bd := ht1.2.2; rw [h145.2] at ht1_bd
      have hc : (1 + u) * 4 * (2 : ℝ) ^ (-145 : ℤ) ≤ (1 / 4 : ℝ) := by unfold u; norm_num
      have hp145 : 0 ≤ (2 : ℝ) ^ (-145 : ℤ) := zpow_nonneg (by norm_num) (-145)
      calc t1.val ≤ (1 + u) * (na.val * (2 : ℝ) ^ (-145 : ℤ)) + (2 : ℝ) ^ (-1075 : ℤ) := ht1_bd
        _ ≤ (1 + u) * ((4 * A.norm.val) * (2 : ℝ) ^ (-145 : ℤ)) + (2 : ℝ) ^ (-1075 : ℤ) :=
            add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hna_le hp145) h1u_nn) le_rfl
        _ = ((1 + u) * 4 * (2 : ℝ) ^ (-145 : ℤ)) * A.norm.val + (2 : ℝ) ^ (-1075 : ℤ) := by ring
        _ ≤ (1 / 4 : ℝ) * A.norm.val + (1 / 100 : ℝ) * A.norm.val :=
            add_le_add (mul_le_mul_of_nonneg_right hc hAnn) h1075
        _ ≤ (1 / 2 : ℝ) * A.norm.val := by linarith only [hAnn]
    have ht2_sum : A.rest.val + t1.val ≤ omegaMax :=
      calc A.rest.val + t1.val ≤ 2 * A.norm.val + (1 / 2 : ℝ) * A.norm.val := add_le_add hAr_le ht1_le
        _ ≤ 4 * A.norm.val := by linarith only [hAnn]
        _ ≤ 4 * (2 : ℝ) ^ (350 : ℤ) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
        _ ≤ (2 : ℝ) ^ (354 : ℤ) := h4_350
        _ ≤ omegaMax := h350_le
    have ht2 := hadd_le A.rest t1 hAr ht1.1 hArnn ht1.2.1 ht2_sum
    set t2 := M.add_rn A.rest t1
    have ht2_le : t2.val ≤ 3 * A.norm.val := by
      have hc : (1 + u) * (5 / 2 : ℝ) ≤ 3 := by unfold u; norm_num
      calc t2.val ≤ (1 + u) * (A.rest.val + t1.val) := ht2.2.2
        _ ≤ (1 + u) * ((5 / 2 : ℝ) * A.norm.val) :=
            mul_le_mul_of_nonneg_left (by linarith only [hAr_le, ht1_le]) h1u_nn
        _ = ((1 + u) * (5 / 2 : ℝ)) * A.norm.val := by ring
        _ ≤ 3 * A.norm.val := mul_le_mul_of_nonneg_right hc hAnn
    have hr1_prod : t2.val * JoinSec5B.float64OneAddPow2Neg48.val ≤ omegaMax := by
      rw [hup.2]
      have hc : 3 * (1 + (2 : ℝ) ^ (-48 : ℤ)) ≤ 4 := by norm_num
      calc t2.val * (1 + (2 : ℝ) ^ (-48 : ℤ))
          ≤ (3 * A.norm.val) * (1 + (2 : ℝ) ^ (-48 : ℤ)) := mul_le_mul_of_nonneg_right ht2_le (by positivity)
        _ = (3 * (1 + (2 : ℝ) ^ (-48 : ℤ))) * A.norm.val := by ring
        _ ≤ 4 * A.norm.val := mul_le_mul_of_nonneg_right hc hAnn
        _ ≤ 4 * (2 : ℝ) ^ (350 : ℤ) := mul_le_mul_of_nonneg_left hA_le (by norm_num)
        _ ≤ (2 : ℝ) ^ (354 : ℤ) := h4_350
        _ ≤ omegaMax := h350_le
    have hr1 := hmul_le t2 JoinSec5B.float64OneAddPow2Neg48 ht2.1 hup.1 ht2.2.1 (by rw [hup.2]; positivity) hr1_prod
    have hr1_le : (M.mul_rn t2 JoinSec5B.float64OneAddPow2Neg48).val ≤ 4 * A.norm.val := by
      have hr1_bd := hr1.2.2; rw [hup.2] at hr1_bd
      have hc : (1 + u) * 3 * (1 + (2 : ℝ) ^ (-48 : ℤ)) ≤ (7 / 2 : ℝ) := by unfold u; norm_num
      calc (M.mul_rn t2 JoinSec5B.float64OneAddPow2Neg48).val
          ≤ (1 + u) * (t2.val * (1 + (2 : ℝ) ^ (-48 : ℤ))) + (2 : ℝ) ^ (-1075 : ℤ) := hr1_bd
        _ ≤ (1 + u) * ((3 * A.norm.val) * (1 + (2 : ℝ) ^ (-48 : ℤ))) + (2 : ℝ) ^ (-1075 : ℤ) :=
            add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht2_le (by positivity)) h1u_nn) le_rfl
        _ = ((1 + u) * 3 * (1 + (2 : ℝ) ^ (-48 : ℤ))) * A.norm.val + (2 : ℝ) ^ (-1075 : ℤ) := by ring
        _ ≤ (7 / 2 : ℝ) * A.norm.val + (1 / 100 : ℝ) * A.norm.val :=
            add_le_add (mul_le_mul_of_nonneg_right hc hAnn) h1075
        _ ≤ 4 * A.norm.val := by linarith only [hAnn]
    rw [hmul1 na hna.1]
    exact ⟨hr1.1, hna.1, hna.1, hAr, hr1.2.1, hna.2.1, hna.2.1, hArnn, hr1_le, hna_le, hna_le, by linarith only [hAr_le, hAnn]⟩

lemma pow_1_sub_u_mul_sf2_gt :
    ∀ n : ℕ, n < 2 ^ 22 →
      1 + (2 : ℝ) ^ (-31 : ℤ) ≤ (1 - u) ^ (n + 9) * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 := by
  intro n hn
  have h1 := one_sub_u_pow_ge (n + 9)
  have h2 : ((n + 9 : ℕ) : ℝ) * u ≤ (2 : ℝ) ^ (-30 : ℤ) := by
    have : ((n + 9 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (23 : ℤ) := by exact_mod_cast (show n + 9 ≤ 2 ^ 23 by omega)
    calc ((n + 9 : ℕ) : ℝ) * u ≤ (2 : ℝ) ^ (23 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) :=
          mul_le_mul_of_nonneg_right this (by unfold u; positivity)
      _ = (2 : ℝ) ^ (-30 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h3 : 1 - (2 : ℝ) ^ (-30 : ℤ) ≤ (1 - u) ^ (n + 9) := by linarith
  have h4 : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ (1 - (2 : ℝ) ^ (-30 : ℤ)) * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 := by norm_num
  exact le_trans h4 (mul_le_mul_of_nonneg_right h3 (by positivity))

lemma mul_rn_lo_sub (M : ArithModel) {a b : Float64Val}
    (ha : a.IsFin) (hb : b.IsFin) (hf : (M.mul_rn a b).IsFin)
    (hann : 0 ≤ a.val) (hbnn : 0 ≤ b.val) :
    0 ≤ (M.mul_rn a b).val ∧
    (1 - u) * (a.val * b.val) - (2 : ℝ) ^ (-1075 : ℤ) ≤ (M.mul_rn a b).val := by
  rw [Rnd205Main.mul_rn_val M ha hb hf]
  exact ⟨Rnd205Main.rn_nonneg M (mul_nonneg hann hbnn), rn_lo_any M (mul_nonneg hann hbnn)⟩

lemma cardSum_mul_iw_lb (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (site n : ℕ) (f iw : ℕ → Float64Val)
    (hf : ∀ j < n, (f j).IsFin ∧ 0 ≤ (f j).val)
    (hiw : ∀ j < n, (iw j).IsFin ∧ 0 ≤ (iw j).val)
    (hres : (cardSum Lb site n fun j => M.mul_rn (f j) (iw j)).IsFin) :
    0 ≤ (cardSum Lb site n fun j => M.mul_rn (f j) (iw j)).val ∧
    (1 - u) ^ n * (∑ j ∈ Finset.range n, (f j).val * (iw j).val) - (n : ℝ) * (2 : ℝ) ^ (-1075 : ℤ) ≤
      (cardSum Lb site n fun j => M.mul_rn (f j) (iw j)).val := by
  by_cases hn : 0 < n
  · unfold cardSum at hres ⊢
    rw [dif_pos hn] at hres ⊢
    obtain ⟨T, hperm, heval⟩ := hO.out6_torch_numpy.2.2.2.1 site n hn (fun j => M.mul_rn (f j.val) (iw j.val))
    rw [heval] at hres ⊢
    have hleaves_nni : ∀ x ∈ T.leafVals, NonNegOrInf x := by
      intro x hx
      have hx' := hperm.mem_iff.mp hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx'
      exact nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg (hf j.val j.isLt).1 (hf j.val j.isLt).2)
        (nonNegOrInf_of_fin_nonneg (hiw j.val j.isLt).1 (hiw j.val j.isLt).2)
    have hlb := sumTree_fin_and_lb M T hleaves_nni hres
    have hnn := (sumTree_nonNegOrInf M T hleaves_nni).2 hres
    have hlen : T.leafVals.length = n := by rw [hperm.length_eq, List.length_ofFn]
    have hsum_eq : (T.leafVals.map Float64Val.val).sum =
        ∑ j : Fin n, (M.mul_rn (f j.val) (iw j.val)).val := by
      rw [(hperm.map Float64Val.val).sum_eq, List.map_ofFn, List.sum_ofFn]; rfl
    have hleaf_fin : ∀ j : Fin n, (M.mul_rn (f j.val) (iw j.val)).IsFin := fun j =>
      (hlb.1 _ (hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))).1
    have hsum_lb : (1 - u) * (∑ j ∈ Finset.range n, (f j).val * (iw j).val) - (n : ℝ) * (2 : ℝ) ^ (-1075 : ℤ) ≤
        ∑ j : Fin n, (M.mul_rn (f j.val) (iw j.val)).val := by
      rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
          show (n : ℝ) * (2 : ℝ) ^ (-1075 : ℤ) = ∑ _j : Fin n, (2 : ℝ) ^ (-1075 : ℤ) by simp,
          ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro j _
      exact (mul_rn_lo_sub M (hf j.val j.isLt).1 (hiw j.val j.isLt).1 (hleaf_fin j)
        (hf j.val j.isLt).2 (hiw j.val j.isLt).2).2
    have h1u_nn : 0 ≤ 1 - u := by unfold u; norm_num
    have h1u_le : 1 - u ≤ 1 := by unfold u; norm_num
    have hpow_le : (1 - u) ^ (n - 1) ≤ 1 := pow_le_one₀ h1u_nn h1u_le
    refine ⟨hnn, ?_⟩
    calc (1 - u) ^ n * (∑ j ∈ Finset.range n, (f j).val * (iw j).val) - (n : ℝ) * (2 : ℝ) ^ (-1075 : ℤ)
        ≤ (1 - u) ^ (n - 1) * ((1 - u) * (∑ j ∈ Finset.range n, (f j).val * (iw j).val) -
            (n : ℝ) * (2 : ℝ) ^ (-1075 : ℤ)) := by
          have : (1 - u) ^ n = (1 - u) ^ (n - 1) * (1 - u) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
          rw [this]; nlinarith [hpow_le, show 0 ≤ (n : ℝ) * (2 : ℝ) ^ (-1075 : ℤ) by positivity]
      _ ≤ (1 - u) ^ (n - 1) * ∑ j : Fin n, (M.mul_rn (f j.val) (iw j.val)).val :=
          mul_le_mul_of_nonneg_left hsum_lb (pow_nonneg h1u_nn _)
      _ ≤ (T.evalRN M).val := by rw [hlen, hsum_eq] at hlb; exact hlb.2
  · have hn0 : n = 0 := by omega
    subst hn0; simp [cardSum, float64Zero, Float64Val.val]

private lemma shift_final_arith (n : ℕ) (hn : n < 2 ^ 22) (v P w_val q3_val out_val : ℝ)
    (hv_nn : 0 ≤ v) (hP_nn : 0 ≤ P)
    (hw_gt : (2 : ℝ) ^ (-150 : ℤ) < v → w_val ≤ 2 * v)
    (hw_le : v ≤ (2 : ℝ) ^ (-150 : ℤ) → w_val = 1)
    (hv_sq_le : v ^ 2 ≤ (2 : ℝ) ^ (147 : ℤ) * P + (2 : ℝ) ^ (-1020 : ℤ))
    (hq3_final : (1 + (2 : ℝ) ^ (-31 : ℤ)) * P - (w_val * (17 * (n : ℝ) * v + 7) + 4) * (2 : ℝ) ^ (-1075 : ℤ) ≤ q3_val)
    (hge_600 : (2 : ℝ) ^ (-600 : ℤ) ≤ out_val)
    (hge_q3 : q3_val ≤ out_val) :
    P ≤ out_val := by
  set eta : ℝ := (2 : ℝ) ^ (-1075 : ℤ)
  have heta_pos : 0 < eta := zpow_pos (by norm_num : (0 : ℝ) < 2) (-1075 : ℤ)
  set L : ℝ := (w_val * (17 * (n : ℝ) * v + 7) + 4) * eta
  have hq3_f : (1 + (2 : ℝ) ^ (-31 : ℤ)) * P - L ≤ q3_val := hq3_final
  by_cases hv : (2 : ℝ) ^ (-150 : ℤ) < v
  · have h1020 : (2 : ℝ) ^ (-1020 : ℤ) ≤ (2 : ℝ) ^ (-720 : ℤ) * v ^ 2 := by
      calc (2 : ℝ) ^ (-1020 : ℤ) = (2 : ℝ) ^ (-720 : ℤ) * ((2 : ℝ) ^ (-150 : ℤ)) ^ 2 := by
            rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (2 : ℝ) ^ (-720 : ℤ) * v ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zpow_nonneg (by norm_num) (-150)) (le_of_lt hv) 2)
              (zpow_nonneg (by norm_num) (-720))
    have hP_ge : (2 : ℝ) ^ (-148 : ℤ) * v ^ 2 ≤ P := by
      have hhalf : (1 / 2 : ℝ) * v ^ 2 ≤ (2 : ℝ) ^ (147 : ℤ) * P := by
        have : (2 : ℝ) ^ (-720 : ℤ) ≤ (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have hm := mul_le_mul_of_nonneg_right this (sq_nonneg v)
        linarith only [hv_sq_le, h1020, hm]
      have h1 : (2 : ℝ) ^ (-148 : ℤ) = (2 : ℝ) ^ (-147 : ℤ) * (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have h2 : (2 : ℝ) ^ (-147 : ℤ) * (2 : ℝ) ^ (147 : ℤ) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-147 : ℤ))
      calc (2 : ℝ) ^ (-148 : ℤ) * v ^ 2 = (2 : ℝ) ^ (-147 : ℤ) * ((1 / 2 : ℝ) * v ^ 2) := by rw [h1]; ring
        _ ≤ (2 : ℝ) ^ (-147 : ℤ) * ((2 : ℝ) ^ (147 : ℤ) * P) := hm
        _ = P := by rw [← mul_assoc, h2, one_mul]
    have hw_bd := hw_gt hv
    have h1_le_v : 1 ≤ (2 : ℝ) ^ (150 : ℤ) * v := by
      have h2 : (2 : ℝ) ^ (150 : ℤ) * (2 : ℝ) ^ (-150 : ℤ) = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      calc (1 : ℝ) = (2 : ℝ) ^ (150 : ℤ) * (2 : ℝ) ^ (-150 : ℤ) := h2.symm
        _ ≤ (2 : ℝ) ^ (150 : ℤ) * v := mul_le_mul_of_nonneg_left (le_of_lt hv) (zpow_nonneg (by norm_num) 150)
    have hn_r : (n : ℝ) ≤ (2 : ℝ) ^ (22 : ℤ) := by exact_mod_cast le_of_lt hn
    have hL_bd : L ≤ (2 : ℝ) ^ (-31 : ℤ) * P := by
      have hcoef : w_val * (17 * (n : ℝ) * v + 7) + 4 ≤ (2 : ℝ) ^ (303 : ℤ) * v ^ 2 := by
        have ht1 : w_val * (17 * (n : ℝ) * v) ≤ (2 : ℝ) ^ (28 : ℤ) * v ^ 2 := by
          have hc : 2 * 17 * (2 : ℝ) ^ (22 : ℤ) ≤ (2 : ℝ) ^ (28 : ℤ) := by norm_num
          calc w_val * (17 * (n : ℝ) * v)
              ≤ (2 * v) * (17 * (2 : ℝ) ^ (22 : ℤ) * v) :=
                mul_le_mul hw_bd (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_r (by norm_num)) hv_nn)
                  (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hv_nn) (by linarith only [hv_nn])
            _ = (2 * 17 * (2 : ℝ) ^ (22 : ℤ)) * v ^ 2 := by ring
            _ ≤ (2 : ℝ) ^ (28 : ℤ) * v ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg v)
        have ht2 : w_val * 7 ≤ 14 * (2 : ℝ) ^ (150 : ℤ) * v ^ 2 := by
          calc w_val * 7 ≤ (2 * v) * 7 := mul_le_mul_of_nonneg_right hw_bd (by norm_num)
            _ = 14 * 1 * v := by ring
            _ ≤ 14 * ((2 : ℝ) ^ (150 : ℤ) * v) * v :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_v (by norm_num)) hv_nn
            _ = 14 * (2 : ℝ) ^ (150 : ℤ) * v ^ 2 := by ring
        have ht3 : (4 : ℝ) ≤ 4 * (2 : ℝ) ^ (300 : ℤ) * v ^ 2 := by
          have hsq : 1 ≤ ((2 : ℝ) ^ (150 : ℤ) * v) ^ 2 := by
            have := mul_le_mul h1_le_v h1_le_v (by norm_num) (mul_nonneg (zpow_nonneg (by norm_num) 150) hv_nn)
            linarith only [this]
          have h300 : ((2 : ℝ) ^ (150 : ℤ)) ^ 2 = (2 : ℝ) ^ (300 : ℤ) := by
            rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          calc (4 : ℝ) = 4 * 1 := by ring
            _ ≤ 4 * ((2 : ℝ) ^ (150 : ℤ) * v) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
            _ = 4 * ((2 : ℝ) ^ (150 : ℤ)) ^ 2 * v ^ 2 := by ring
            _ = 4 * (2 : ℝ) ^ (300 : ℤ) * v ^ 2 := by rw [h300]
        have hsum_c : (2 : ℝ) ^ (28 : ℤ) + 14 * (2 : ℝ) ^ (150 : ℤ) + 4 * (2 : ℝ) ^ (300 : ℤ) ≤ (2 : ℝ) ^ (303 : ℤ) := by
          have ha : (2 : ℝ) ^ (28 : ℤ) ≤ (2 : ℝ) ^ (300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have h300_nn : 0 ≤ (2 : ℝ) ^ (300 : ℤ) := zpow_nonneg (by norm_num) 300
          have hc : (2 : ℝ) ^ (303 : ℤ) = 8 * (2 : ℝ) ^ (300 : ℤ) := by
            rw [show (303 : ℤ) = 3 + 300 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          have h14 : 14 * (2 : ℝ) ^ (150 : ℤ) ≤ (2 : ℝ) ^ (300 : ℤ) := by
            calc 14 * (2 : ℝ) ^ (150 : ℤ) ≤ (2 : ℝ) ^ (4 : ℤ) * (2 : ℝ) ^ (150 : ℤ) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (by norm_num) 150)
              _ = (2 : ℝ) ^ (154 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
              _ ≤ (2 : ℝ) ^ (300 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          rw [hc]
          calc (2 : ℝ) ^ (28 : ℤ) + 14 * (2 : ℝ) ^ (150 : ℤ) + 4 * (2 : ℝ) ^ (300 : ℤ)
              ≤ (2 : ℝ) ^ (300 : ℤ) + (2 : ℝ) ^ (300 : ℤ) + 4 * (2 : ℝ) ^ (300 : ℤ) :=
                add_le_add (add_le_add ha h14) le_rfl
            _ = 6 * (2 : ℝ) ^ (300 : ℤ) := by ring
            _ ≤ 8 * (2 : ℝ) ^ (300 : ℤ) := mul_le_mul_of_nonneg_right (by norm_num) h300_nn
        have hms := mul_le_mul_of_nonneg_right hsum_c (sq_nonneg v)
        calc w_val * (17 * (n : ℝ) * v + 7) + 4
            = w_val * (17 * (n : ℝ) * v) + w_val * 7 + 4 := by ring
          _ ≤ (2 : ℝ) ^ (28 : ℤ) * v ^ 2 + 14 * (2 : ℝ) ^ (150 : ℤ) * v ^ 2 + 4 * (2 : ℝ) ^ (300 : ℤ) * v ^ 2 := by
              linarith only [ht1, ht2, ht3]
          _ = ((2 : ℝ) ^ (28 : ℤ) + 14 * (2 : ℝ) ^ (150 : ℤ) + 4 * (2 : ℝ) ^ (300 : ℤ)) * v ^ 2 := by ring
          _ ≤ (2 : ℝ) ^ (303 : ℤ) * v ^ 2 := hms
      calc L ≤ ((2 : ℝ) ^ (303 : ℤ) * v ^ 2) * eta := mul_le_mul_of_nonneg_right hcoef (le_of_lt heta_pos)
        _ = (2 : ℝ) ^ (-772 : ℤ) * v ^ 2 := by
            simp only [eta]; rw [mul_right_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ = (2 : ℝ) ^ (-624 : ℤ) * ((2 : ℝ) ^ (-148 : ℤ) * v ^ 2) := by
            rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (2 : ℝ) ^ (-624 : ℤ) * P := mul_le_mul_of_nonneg_left hP_ge (zpow_nonneg (by norm_num) (-624))
        _ ≤ (2 : ℝ) ^ (-31 : ℤ) * P := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hP_nn
    linarith only [hq3_f, hge_q3, hL_bd]
  · push Not at hv
    have hw1 := hw_le hv
    have hL_bd : L ≤ (2 : ℝ) ^ (-1071 : ℤ) := by
      have hn_r : (n : ℝ) ≤ (2 : ℝ) ^ (22 : ℤ) := by exact_mod_cast le_of_lt hn
      have hcoef : w_val * (17 * (n : ℝ) * v + 7) + 4 ≤ 16 := by
        rw [hw1]
        have h17 : 17 * (2 : ℝ) ^ (22 : ℤ) * (2 : ℝ) ^ (-150 : ℤ) ≤ 1 := by
          calc 17 * (2 : ℝ) ^ (22 : ℤ) * (2 : ℝ) ^ (-150 : ℤ)
              ≤ (2 : ℝ) ^ (5 : ℤ) * (2 : ℝ) ^ (22 : ℤ) * (2 : ℝ) ^ (-150 : ℤ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (by norm_num) 22))
                  (zpow_nonneg (by norm_num) (-150))
            _ = (2 : ℝ) ^ (-123 : ℤ) := by
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 := zpow_zero 2
        have hnv_le : 17 * (n : ℝ) * v ≤ 1 := by
          calc 17 * (n : ℝ) * v
              ≤ 17 * (2 : ℝ) ^ (22 : ℤ) * (2 : ℝ) ^ (-150 : ℤ) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hn_r (by norm_num)) hv hv_nn
                  (mul_nonneg (by norm_num) (zpow_nonneg (by norm_num) 22))
            _ ≤ 1 := h17
        linarith only [hnv_le]
      calc L ≤ 16 * eta := mul_le_mul_of_nonneg_right hcoef (le_of_lt heta_pos)
        _ = (2 : ℝ) ^ (-1071 : ℤ) := by
            simp only [eta]; rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    by_cases hP_sm : P ≤ (2 : ℝ) ^ (-600 : ℤ)
    · exact le_trans hP_sm hge_600
    · push Not at hP_sm
      have : (2 : ℝ) ^ (-1071 : ℤ) ≤ (2 : ℝ) ^ (-31 : ℤ) * P := by
        have h1 : (2 : ℝ) ^ (-1071 : ℤ) ≤ (2 : ℝ) ^ (-631 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h2 : (2 : ℝ) ^ (-631 : ℤ) = (2 : ℝ) ^ (-31 : ℤ) * (2 : ℝ) ^ (-600 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have h3 := mul_le_mul_of_nonneg_left (le_of_lt hP_sm) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-31))
        linarith only [h1, h2, h3]
      linarith only [hq3_f, hge_q3, hL_bd, this]

lemma shift_ge_exact (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (n : ℕ) (hn : n < 2 ^ 22) (sites : Fin 4 → ℕ)
    (r1 c1 r2 c2 : ℕ → Float64Val) (w : Float64Val) (iw : ℕ → Float64Val)
    (S0 S1 c0 : Float64Val) (i : ℕ) (hi : i < n)
    (v P e0 e1 : ℝ)
    (hv_nn : 0 ≤ v) (hP_nn : 0 ≤ P) (he0_nn : 0 ≤ e0) (he1_nn : 0 ≤ e1)
    (hr_fin : ∀ j < n, (r1 j).IsFin ∧ (c1 j).IsFin ∧ (r2 j).IsFin ∧ (c2 j).IsFin ∧
      0 ≤ (r1 j).val ∧ 0 ≤ (c1 j).val ∧ 0 ≤ (r2 j).val ∧ 0 ≤ (c2 j).val)
    (hr_le_4v : (r1 i).val ≤ 4 * v ∧ (c1 i).val ≤ 4 * v ∧ (r2 i).val ≤ 4 * v ∧ (c2 i).val ≤ 4 * v)
    (hw_fin : w.IsFin) (hw_nn : 0 ≤ w.val)
    (hw_gt : (2 : ℝ) ^ (-150 : ℤ) < v → w.val ≤ 2 * v)
    (hw_le : v ≤ (2 : ℝ) ^ (-150 : ℤ) → w.val = 1)
    (hiw_fin : ∀ j < n, (iw j).IsFin ∧ 0 ≤ (iw j).val)
    (hS0_fin : S0.IsFin) (hS0_le : e0 ≤ S0.val)
    (hS1_fin : S1.IsFin) (hS1_le : e1 ≤ S1.val)
    (hc0_fin : c0.IsFin) (hc0_ge : (2 : ℝ) ^ (-104 : ℤ) ≤ c0.val)
    (hP_le : P ≤ w.val * ((r1 i).val * (∑ j ∈ Finset.range n, (c1 j).val * (iw j).val) +
      (c1 i).val * (∑ j ∈ Finset.range n, (r1 j).val * (iw j).val) +
      (r2 i).val * (∑ j ∈ Finset.range n, (c2 j).val * (iw j).val) +
      (c2 i).val * (∑ j ∈ Finset.range n, (r2 j).val * (iw j).val) +
      (2 : ℝ) ^ (-104 : ℤ) * e0 + (2 : ℝ) ^ (-145 : ℤ) * e1))
    (hv_sq_le : v ^ 2 ≤ (2 : ℝ) ^ (147 : ℤ) * P + (2 : ℝ) ^ (-1020 : ℤ))
    (hsh_fin :
      let wt := fun s (f : ℕ → Float64Val) => cardSum Lb s n fun j => M.mul_rn (f j) (iw j)
      let t1 := M.add_rn (M.mul_rn (r1 i) (wt (sites 0) c1)) (M.mul_rn (c1 i) (wt (sites 1) r1))
      let t2 := M.add_rn t1 (M.mul_rn (r2 i) (wt (sites 2) c2))
      let t3 := M.add_rn t2 (M.mul_rn (c2 i) (wt (sites 3) r2))
      let t4 := M.add_rn t3 (M.mul_rn S0 c0)
      let t5 := M.add_rn t4 (M.mul_rn S1 JoinSec5B.float64Pow2Neg145)
      (fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ)))
        (M.mul_rn (M.mul_rn (M.mul_rn w t5) sumFactor) sumFactor)).IsFin) :
    let wt := fun s (f : ℕ → Float64Val) => cardSum Lb s n fun j => M.mul_rn (f j) (iw j)
    let t1 := M.add_rn (M.mul_rn (r1 i) (wt (sites 0) c1)) (M.mul_rn (c1 i) (wt (sites 1) r1))
    let t2 := M.add_rn t1 (M.mul_rn (r2 i) (wt (sites 2) c2))
    let t3 := M.add_rn t2 (M.mul_rn (c2 i) (wt (sites 3) r2))
    let t4 := M.add_rn t3 (M.mul_rn S0 c0)
    let t5 := M.add_rn t4 (M.mul_rn S1 JoinSec5B.float64Pow2Neg145)
    P ≤ (fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ)))
      (M.mul_rn (M.mul_rn (M.mul_rn w t5) sumFactor) sumFactor)).val := by
  let wt := fun s (f : ℕ → Float64Val) => cardSum Lb s n fun j => M.mul_rn (f j) (iw j)
  let p1 := M.mul_rn (r1 i) (wt (sites 0) c1)
  let p2 := M.mul_rn (c1 i) (wt (sites 1) r1)
  let p3 := M.mul_rn (r2 i) (wt (sites 2) c2)
  let p4 := M.mul_rn (c2 i) (wt (sites 3) r2)
  let p5 := M.mul_rn S0 c0
  let p6 := M.mul_rn S1 JoinSec5B.float64Pow2Neg145
  let t1 := M.add_rn p1 p2
  let t2 := M.add_rn t1 p3
  let t3 := M.add_rn t2 p4
  let t4 := M.add_rn t3 p5
  let t5 := M.add_rn t4 p6
  let q1 := M.mul_rn w t5
  let q2 := M.mul_rn q1 sumFactor
  let q3 := M.mul_rn q2 sumFactor
  have hf600 := f64_pow2_neg600_spec
  have hSF := sumFactor_spec
  have h145 := pow2Neg145_spec
  have hwt_nni : ∀ s f, (∀ j < n, (f j).IsFin ∧ 0 ≤ (f j).val) → NonNegOrInf (wt s f) := by
    intro s f hff
    have hn_pos : 0 < n := by omega
    unfold wt cardSum; rw [dif_pos hn_pos]
    obtain ⟨T, hperm, heval⟩ := hO.out6_torch_numpy.2.2.2.1 s n hn_pos (fun j => M.mul_rn (f j.val) (iw j.val))
    rw [heval]
    apply sumTree_nonNegOrInf
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (hperm.mem_iff.mp hx)
    exact nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg (hff j.val j.isLt).1 (hff j.val j.isLt).2)
      (nonNegOrInf_of_fin_nonneg (hiw_fin j.val j.isLt).1 (hiw_fin j.val j.isLt).2)
  have hp1_nni := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg (hr_fin i hi).1 (hr_fin i hi).2.2.2.2.1)
    (hwt_nni (sites 0) c1 fun j hj => ⟨(hr_fin j hj).2.1, (hr_fin j hj).2.2.2.2.2.1⟩)
  have hp2_nni := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg (hr_fin i hi).2.1 (hr_fin i hi).2.2.2.2.2.1)
    (hwt_nni (sites 1) r1 fun j hj => ⟨(hr_fin j hj).1, (hr_fin j hj).2.2.2.2.1⟩)
  have hp3_nni := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg (hr_fin i hi).2.2.1 (hr_fin i hi).2.2.2.2.2.2.1)
    (hwt_nni (sites 2) c2 fun j hj => ⟨(hr_fin j hj).2.2.2.1, (hr_fin j hj).2.2.2.2.2.2.2⟩)
  have hp4_nni := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg (hr_fin i hi).2.2.2.1 (hr_fin i hi).2.2.2.2.2.2.2)
    (hwt_nni (sites 3) r2 fun j hj => ⟨(hr_fin j hj).2.2.1, (hr_fin j hj).2.2.2.2.2.2.1⟩)
  have hp5_nni := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg hS0_fin (le_trans he0_nn hS0_le))
    (nonNegOrInf_of_fin_nonneg hc0_fin (le_trans (by positivity) hc0_ge))
  have hp6_nni := nonNegOrInf_mul_rn M (nonNegOrInf_of_fin_nonneg hS1_fin (le_trans he1_nn hS1_le))
    (nonNegOrInf_of_fin_nonneg h145.1 (by rw [h145.2]; positivity))
  have hSF_nni := nonNegOrInf_of_fin_nonneg hSF.1 (by rw [hSF.2]; positivity)
  have hq3_nni := nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M
    (nonNegOrInf_of_fin_nonneg hw_fin hw_nn)
    (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
      (nonNegOrInf_add_rn M hp1_nni hp2_nni) hp3_nni) hp4_nni) hp5_nni) hp6_nni)) hSF_nni) hSF_nni
  have hq3_fin : q3.IsFin := isFin_fClampMin_right_of_ne_negInf hf600.1 hq3_nni.1 hsh_fin
  have hq2_fin := (isFin_mul_rn_args hq3_fin).1
  have hq1_fin := (isFin_mul_rn_args hq2_fin).1
  have ht5_fin := (isFin_mul_rn_args hq1_fin).2
  have ht4_fin := (isFin_add_rn_args ht5_fin).1
  have hp6_fin := (isFin_add_rn_args ht5_fin).2
  have ht3_fin := (isFin_add_rn_args ht4_fin).1
  have hp5_fin := (isFin_add_rn_args ht4_fin).2
  have ht2_fin := (isFin_add_rn_args ht3_fin).1
  have hp4_fin := (isFin_add_rn_args ht3_fin).2
  have ht1_fin := (isFin_add_rn_args ht2_fin).1
  have hp3_fin := (isFin_add_rn_args ht2_fin).2
  have hp1_fin := (isFin_add_rn_args ht1_fin).1
  have hp2_fin := (isFin_add_rn_args ht1_fin).2
  have hw0_fin := (isFin_mul_rn_args hp1_fin).2
  have hw1_fin := (isFin_mul_rn_args hp2_fin).2
  have hw2_fin := (isFin_mul_rn_args hp3_fin).2
  have hw3_fin := (isFin_mul_rn_args hp4_fin).2
  have h1u_nn : 0 ≤ 1 - u := by unfold u; norm_num
  have h1u_le : 1 - u ≤ 1 := by unfold u; norm_num
  set eta : ℝ := (2 : ℝ) ^ (-1075 : ℤ)
  have heta_pos : 0 < eta := zpow_pos (by norm_num : (0 : ℝ) < 2) (-1075 : ℤ)
  have hprod_wt_lb : ∀ (site : ℕ) (a f : ℕ → Float64Val),
      (∀ j < n, (f j).IsFin ∧ 0 ≤ (f j).val) →
      (a i).IsFin → 0 ≤ (a i).val →
      (wt site f).IsFin → (M.mul_rn (a i) (wt site f)).IsFin →
      (1 - u) ^ (n + 1) * ((a i).val * ∑ j ∈ Finset.range n, (f j).val * (iw j).val) -
        ((a i).val * (n : ℝ) + 1) * eta ≤ (M.mul_rn (a i) (wt site f)).val := by
    intro site a f hff ha_fin ha_nn hwtf hm_fin
    have hwt_lb := cardSum_mul_iw_lb M Lb hO site n f iw hff hiw_fin hwtf
    have hm_lb := (mul_rn_lo_sub M ha_fin hwtf hm_fin ha_nn hwt_lb.1).2
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt_lb.2 ha_nn) h1u_nn
    have hpow : (1 - u) * (1 - u) ^ n = (1 - u) ^ (n + 1) := by rw [pow_succ']
    have hwt_lb' : (1 - u) ^ n * ∑ j ∈ Finset.range n, (f j).val * (iw j).val - (n : ℝ) * eta ≤ (wt site f).val := hwt_lb.2
    have hm_lb' : (1 - u) * ((a i).val * (wt site f).val) - eta ≤ (M.mul_rn (a i) (wt site f)).val := hm_lb
    have h1 : (1 - u) * ((a i).val * ((1 - u) ^ n * ∑ j ∈ Finset.range n, (f j).val * (iw j).val - (n : ℝ) * eta)) ≤
        (1 - u) * ((a i).val * (wt site f).val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt_lb' ha_nn) h1u_nn
    have h2 : (1 - u) * ((a i).val * ((n : ℝ) * eta)) ≤ (a i).val * (n : ℝ) * eta := by
      have hnn := mul_nonneg ha_nn (mul_nonneg (Nat.cast_nonneg n) (le_of_lt heta_pos))
      calc (1 - u) * ((a i).val * ((n : ℝ) * eta))
          ≤ 1 * ((a i).val * ((n : ℝ) * eta)) := mul_le_mul_of_nonneg_right h1u_le hnn
        _ = (a i).val * (n : ℝ) * eta := by ring
    calc (1 - u) ^ (n + 1) * ((a i).val * ∑ j ∈ Finset.range n, (f j).val * (iw j).val) -
          ((a i).val * (n : ℝ) + 1) * eta
        = (1 - u) * ((a i).val * ((1 - u) ^ n * ∑ j ∈ Finset.range n, (f j).val * (iw j).val)) -
          (a i).val * (n : ℝ) * eta - eta := by rw [← hpow]; ring
      _ ≤ (1 - u) * ((a i).val * ((1 - u) ^ n * ∑ j ∈ Finset.range n, (f j).val * (iw j).val - (n : ℝ) * eta)) - eta := by
          linarith only [h2]
      _ ≤ (1 - u) * ((a i).val * (wt site f).val) - eta := by linarith only [h1]
      _ ≤ (M.mul_rn (a i) (wt site f)).val := hm_lb'
  have hp1_lb := hprod_wt_lb (sites 0) r1 c1 (fun j hj => ⟨(hr_fin j hj).2.1, (hr_fin j hj).2.2.2.2.2.1⟩)
    (hr_fin i hi).1 (hr_fin i hi).2.2.2.2.1 hw0_fin hp1_fin
  have hp2_lb := hprod_wt_lb (sites 1) c1 r1 (fun j hj => ⟨(hr_fin j hj).1, (hr_fin j hj).2.2.2.2.1⟩)
    (hr_fin i hi).2.1 (hr_fin i hi).2.2.2.2.2.1 hw1_fin hp2_fin
  have hp3_lb := hprod_wt_lb (sites 2) r2 c2 (fun j hj => ⟨(hr_fin j hj).2.2.2.1, (hr_fin j hj).2.2.2.2.2.2.2⟩)
    (hr_fin i hi).2.2.1 (hr_fin i hi).2.2.2.2.2.2.1 hw2_fin hp3_fin
  have hp4_lb := hprod_wt_lb (sites 3) c2 r2 (fun j hj => ⟨(hr_fin j hj).2.2.1, (hr_fin j hj).2.2.2.2.2.2.1⟩)
    (hr_fin i hi).2.2.2.1 (hr_fin i hi).2.2.2.2.2.2.2 hw3_fin hp4_fin
  have hpow_1_ge : (1 - u) ^ (n + 1) ≤ 1 - u := by
    simpa [pow_one] using pow_le_pow_of_le_one h1u_nn h1u_le (by omega : 1 ≤ n + 1)
  have hp5_lb : (1 - u) ^ (n + 1) * ((2 : ℝ) ^ (-104 : ℤ) * e0) - eta ≤ p5.val := by
    have hm := (mul_rn_lo_sub M hS0_fin hc0_fin hp5_fin (le_trans he0_nn hS0_le) (le_trans (by positivity) hc0_ge)).2
    have h1 := mul_le_mul hpow_1_ge (mul_le_mul hS0_le hc0_ge (by positivity) (le_trans he0_nn hS0_le))
      (by positivity) h1u_nn
    linarith
  have hp6_lb : (1 - u) ^ (n + 1) * ((2 : ℝ) ^ (-145 : ℤ) * e1) - eta ≤ p6.val := by
    have hp145 : (0 : ℝ) ≤ (2 : ℝ) ^ (-145 : ℤ) := zpow_nonneg (by norm_num) (-145)
    have hm : (1 - u) * (S1.val * (2 : ℝ) ^ (-145 : ℤ)) - eta ≤ p6.val := by
      have h := (mul_rn_lo_sub M hS1_fin h145.1 hp6_fin (le_trans he1_nn hS1_le) (by rw [h145.2]; exact hp145)).2
      rwa [h145.2] at h
    have h1 := mul_le_mul hpow_1_ge (mul_le_mul_of_nonneg_right hS1_le hp145) (mul_nonneg he1_nn hp145) h1u_nn
    rw [mul_comm ((2 : ℝ) ^ (-145 : ℤ)) e1]
    linarith only [hm, h1]

  set Sig : ℝ := (r1 i).val * (∑ j ∈ Finset.range n, (c1 j).val * (iw j).val) +
    (c1 i).val * (∑ j ∈ Finset.range n, (r1 j).val * (iw j).val) +
    (r2 i).val * (∑ j ∈ Finset.range n, (c2 j).val * (iw j).val) +
    (c2 i).val * (∑ j ∈ Finset.range n, (r2 j).val * (iw j).val) +
    (2 : ℝ) ^ (-104 : ℤ) * e0 + (2 : ℝ) ^ (-145 : ℤ) * e1
  set Lbkt : ℝ := (16 * (n : ℝ) * v + 6) * eta
  have hsum_la : ((r1 i).val * (n : ℝ) + 1) * eta + ((c1 i).val * (n : ℝ) + 1) * eta +
      ((r2 i).val * (n : ℝ) + 1) * eta + ((c2 i).val * (n : ℝ) + 1) * eta + eta + eta ≤ Lbkt := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (r1 i).val + (c1 i).val + (r2 i).val + (c2 i).val ≤ 16 * v := by
      linarith only [hr_le_4v.1, hr_le_4v.2.1, hr_le_4v.2.2.1, hr_le_4v.2.2.2]
    have hcoeff : (r1 i).val * (n : ℝ) + (c1 i).val * (n : ℝ) + (r2 i).val * (n : ℝ) + (c2 i).val * (n : ℝ) ≤
        16 * (n : ℝ) * v := by
      calc (r1 i).val * (n : ℝ) + (c1 i).val * (n : ℝ) + (r2 i).val * (n : ℝ) + (c2 i).val * (n : ℝ)
          = ((r1 i).val + (c1 i).val + (r2 i).val + (c2 i).val) * (n : ℝ) := by ring
        _ ≤ (16 * v) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_nn
        _ = 16 * (n : ℝ) * v := by ring
    change _ ≤ (16 * (n : ℝ) * v + 6) * eta
    calc ((r1 i).val * (n : ℝ) + 1) * eta + ((c1 i).val * (n : ℝ) + 1) * eta +
          ((r2 i).val * (n : ℝ) + 1) * eta + ((c2 i).val * (n : ℝ) + 1) * eta + eta + eta
        = ((r1 i).val * (n : ℝ) + (c1 i).val * (n : ℝ) + (r2 i).val * (n : ℝ) + (c2 i).val * (n : ℝ) + 6) * eta := by ring
      _ ≤ (16 * (n : ℝ) * v + 6) * eta := mul_le_mul_of_nonneg_right (by linarith only [hcoeff]) (le_of_lt heta_pos)
  have hadd_step : ∀ (a b : Float64Val) (A B la lb : ℝ),
      a.IsFin → b.IsFin → (M.add_rn a b).IsFin →
      0 ≤ a.val → 0 ≤ b.val → 0 ≤ la → 0 ≤ lb →
      A - la ≤ a.val → B - lb ≤ b.val →
      (1 - u) * (A + B) - (la + lb) ≤ (M.add_rn a b).val := by
    intro a b A B la lb ha hb hf hann hbnn hla hlb hA hB
    have h := (add_rn_lo M ha hb hf hann hbnn).2
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hA hB) h1u_nn
    have h2 : (1 - u) * (la + lb) ≤ la + lb := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right h1u_le (add_nonneg hla hlb)
    calc (1 - u) * (A + B) - (la + lb)
        ≤ (1 - u) * (A + B) - (1 - u) * (la + lb) := by linarith only [h2]
      _ = (1 - u) * ((A - la) + (B - lb)) := by ring
      _ ≤ (1 - u) * (a.val + b.val) := h1
      _ ≤ (M.add_rn a b).val := h
  have hla1 : 0 ≤ ((r1 i).val * (n : ℝ) + 1) * eta := mul_nonneg (by linarith [mul_nonneg (hr_fin i hi).2.2.2.2.1 (Nat.cast_nonneg n)]) (le_of_lt heta_pos)
  have hla2 : 0 ≤ ((c1 i).val * (n : ℝ) + 1) * eta := mul_nonneg (by linarith [mul_nonneg (hr_fin i hi).2.2.2.2.2.1 (Nat.cast_nonneg n)]) (le_of_lt heta_pos)
  have hla3 : 0 ≤ ((r2 i).val * (n : ℝ) + 1) * eta := mul_nonneg (by linarith [mul_nonneg (hr_fin i hi).2.2.2.2.2.2.1 (Nat.cast_nonneg n)]) (le_of_lt heta_pos)
  have hla4 : 0 ≤ ((c2 i).val * (n : ℝ) + 1) * eta := mul_nonneg (by linarith [mul_nonneg (hr_fin i hi).2.2.2.2.2.2.2 (Nat.cast_nonneg n)]) (le_of_lt heta_pos)
  set S1c : ℝ := (r1 i).val * (∑ j ∈ Finset.range n, (c1 j).val * (iw j).val)
  set S2c : ℝ := (c1 i).val * (∑ j ∈ Finset.range n, (r1 j).val * (iw j).val)
  set S3c : ℝ := (r2 i).val * (∑ j ∈ Finset.range n, (c2 j).val * (iw j).val)
  set S4c : ℝ := (c2 i).val * (∑ j ∈ Finset.range n, (r2 j).val * (iw j).val)
  set S5c : ℝ := (2 : ℝ) ^ (-104 : ℤ) * e0
  set S6c : ℝ := (2 : ℝ) ^ (-145 : ℤ) * e1
  set la1 : ℝ := ((r1 i).val * (n : ℝ) + 1) * eta
  set la2 : ℝ := ((c1 i).val * (n : ℝ) + 1) * eta
  set la3 : ℝ := ((r2 i).val * (n : ℝ) + 1) * eta
  set la4 : ℝ := ((c2 i).val * (n : ℝ) + 1) * eta
  have hS1_nn : 0 ≤ S1c := mul_nonneg (hr_fin i hi).2.2.2.2.1 (Finset.sum_nonneg fun j hj => mul_nonneg (hr_fin j (Finset.mem_range.mp hj)).2.2.2.2.2.1 (hiw_fin j (Finset.mem_range.mp hj)).2)
  have hS2_nn : 0 ≤ S2c := mul_nonneg (hr_fin i hi).2.2.2.2.2.1 (Finset.sum_nonneg fun j hj => mul_nonneg (hr_fin j (Finset.mem_range.mp hj)).2.2.2.2.1 (hiw_fin j (Finset.mem_range.mp hj)).2)
  have hS3_nn : 0 ≤ S3c := mul_nonneg (hr_fin i hi).2.2.2.2.2.2.1 (Finset.sum_nonneg fun j hj => mul_nonneg (hr_fin j (Finset.mem_range.mp hj)).2.2.2.2.2.2.2 (hiw_fin j (Finset.mem_range.mp hj)).2)
  have hS4_nn : 0 ≤ S4c := mul_nonneg (hr_fin i hi).2.2.2.2.2.2.2 (Finset.sum_nonneg fun j hj => mul_nonneg (hr_fin j (Finset.mem_range.mp hj)).2.2.2.2.2.2.1 (hiw_fin j (Finset.mem_range.mp hj)).2)
  have hS5_nn : 0 ≤ S5c := mul_nonneg (zpow_nonneg (by norm_num) (-104)) he0_nn
  have hS6_nn : 0 ≤ S6c := mul_nonneg (zpow_nonneg (by norm_num) (-145)) he1_nn
  have hS_nn : 0 ≤ Sig := by
    change 0 ≤ S1c + S2c + S3c + S4c + S5c + S6c
    linarith only [hS1_nn, hS2_nn, hS3_nn, hS4_nn, hS5_nn, hS6_nn]
  have ht1_lb : (1 - u) ^ (n + 2) * (S1c + S2c) - (la1 + la2) ≤ t1.val := by
    have h := hadd_step p1 p2 ((1 - u) ^ (n + 1) * S1c) ((1 - u) ^ (n + 1) * S2c) la1 la2
      hp1_fin hp2_fin ht1_fin (hp1_nni.2 hp1_fin) (hp2_nni.2 hp2_fin) hla1 hla2 hp1_lb hp2_lb
    have heq : (1 - u) * ((1 - u) ^ (n + 1) * S1c + (1 - u) ^ (n + 1) * S2c) =
        (1 - u) ^ (n + 2) * (S1c + S2c) := by rw [pow_succ']; ring
    rwa [heq] at h
  have ht2_lb : (1 - u) ^ (n + 3) * (S1c + S2c + S3c) - (la1 + la2 + la3) ≤ t2.val := by
    have hp3' : (1 - u) ^ (n + 2) * S3c - la3 ≤ p3.val := by
      have h1 : (1 - u) ^ (n + 2) ≤ (1 - u) ^ (n + 1) := pow_le_pow_of_le_one h1u_nn h1u_le (by omega)
      have h2 := mul_le_mul_of_nonneg_right h1 hS3_nn
      linarith only [hp3_lb, h2]
    have h := hadd_step t1 p3 ((1 - u) ^ (n + 2) * (S1c + S2c)) ((1 - u) ^ (n + 2) * S3c) (la1 + la2) la3
      ht1_fin hp3_fin ht2_fin
      ((nonNegOrInf_add_rn M hp1_nni hp2_nni).2 ht1_fin) (hp3_nni.2 hp3_fin)
      (add_nonneg hla1 hla2) hla3 ht1_lb hp3'
    have heq : (1 - u) * ((1 - u) ^ (n + 2) * (S1c + S2c) + (1 - u) ^ (n + 2) * S3c) =
        (1 - u) ^ (n + 3) * (S1c + S2c + S3c) := by rw [pow_succ']; ring
    rwa [heq] at h
  have ht3_lb : (1 - u) ^ (n + 4) * (S1c + S2c + S3c + S4c) - (la1 + la2 + la3 + la4) ≤ t3.val := by
    have hp4' : (1 - u) ^ (n + 3) * S4c - la4 ≤ p4.val := by
      have h1 : (1 - u) ^ (n + 3) ≤ (1 - u) ^ (n + 1) := pow_le_pow_of_le_one h1u_nn h1u_le (by omega)
      have h2 := mul_le_mul_of_nonneg_right h1 hS4_nn
      linarith only [hp4_lb, h2]
    have h := hadd_step t2 p4 ((1 - u) ^ (n + 3) * (S1c + S2c + S3c)) ((1 - u) ^ (n + 3) * S4c)
      (la1 + la2 + la3) la4 ht2_fin hp4_fin ht3_fin
      ((nonNegOrInf_add_rn M (nonNegOrInf_add_rn M hp1_nni hp2_nni) hp3_nni).2 ht2_fin) (hp4_nni.2 hp4_fin)
      (add_nonneg (add_nonneg hla1 hla2) hla3) hla4 ht2_lb hp4'
    have heq : (1 - u) * ((1 - u) ^ (n + 3) * (S1c + S2c + S3c) + (1 - u) ^ (n + 3) * S4c) =
        (1 - u) ^ (n + 4) * (S1c + S2c + S3c + S4c) := by rw [pow_succ']; ring
    rwa [heq] at h
  have ht4_lb : (1 - u) ^ (n + 5) * (S1c + S2c + S3c + S4c + S5c) - (la1 + la2 + la3 + la4 + eta) ≤ t4.val := by
    have hp5' : (1 - u) ^ (n + 4) * S5c - eta ≤ p5.val := by
      have h1 : (1 - u) ^ (n + 4) ≤ (1 - u) ^ (n + 1) := pow_le_pow_of_le_one h1u_nn h1u_le (by omega)
      have h2 := mul_le_mul_of_nonneg_right h1 hS5_nn
      linarith only [hp5_lb, h2]
    have h := hadd_step t3 p5 ((1 - u) ^ (n + 4) * (S1c + S2c + S3c + S4c)) ((1 - u) ^ (n + 4) * S5c)
      (la1 + la2 + la3 + la4) eta ht3_fin hp5_fin ht4_fin
      ((nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M hp1_nni hp2_nni) hp3_nni) hp4_nni).2 ht3_fin)
      (hp5_nni.2 hp5_fin) (add_nonneg (add_nonneg (add_nonneg hla1 hla2) hla3) hla4) (le_of_lt heta_pos) ht3_lb hp5'
    have heq : (1 - u) * ((1 - u) ^ (n + 4) * (S1c + S2c + S3c + S4c) + (1 - u) ^ (n + 4) * S5c) =
        (1 - u) ^ (n + 5) * (S1c + S2c + S3c + S4c + S5c) := by rw [pow_succ']; ring
    rwa [heq] at h
  have ht5_lb : (1 - u) ^ (n + 6) * Sig - Lbkt ≤ t5.val := by
    have hp6' : (1 - u) ^ (n + 5) * S6c - eta ≤ p6.val := by
      have h1 : (1 - u) ^ (n + 5) ≤ (1 - u) ^ (n + 1) := pow_le_pow_of_le_one h1u_nn h1u_le (by omega)
      have h2 := mul_le_mul_of_nonneg_right h1 hS6_nn
      linarith only [hp6_lb, h2]
    have h := hadd_step t4 p6 ((1 - u) ^ (n + 5) * (S1c + S2c + S3c + S4c + S5c)) ((1 - u) ^ (n + 5) * S6c)
      (la1 + la2 + la3 + la4 + eta) eta ht4_fin hp6_fin ht5_fin
      ((nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M hp1_nni hp2_nni) hp3_nni) hp4_nni) hp5_nni).2 ht4_fin)
      (hp6_nni.2 hp6_fin) (add_nonneg (add_nonneg (add_nonneg (add_nonneg hla1 hla2) hla3) hla4) (le_of_lt heta_pos))
      (le_of_lt heta_pos) ht4_lb hp6'
    have heq : (1 - u) * ((1 - u) ^ (n + 5) * (S1c + S2c + S3c + S4c + S5c) + (1 - u) ^ (n + 5) * S6c) =
        (1 - u) ^ (n + 6) * Sig := by
      change (1 - u) * ((1 - u) ^ (n + 5) * (S1c + S2c + S3c + S4c + S5c) + (1 - u) ^ (n + 5) * S6c) =
        (1 - u) ^ (n + 6) * (S1c + S2c + S3c + S4c + S5c + S6c)
      rw [pow_succ']; ring
    rw [heq] at h
    have hla_sum : la1 + la2 + la3 + la4 + eta + eta ≤ Lbkt := hsum_la
    linarith only [h, hla_sum]

  have ht5_nn : 0 ≤ t5.val :=
    (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
      (nonNegOrInf_add_rn M hp1_nni hp2_nni) hp3_nni) hp4_nni) hp5_nni) hp6_nni).2 ht5_fin
  have hq1_lb := (mul_rn_lo_sub M hw_fin ht5_fin hq1_fin hw_nn ht5_nn).2
  have hq1_nn := (mul_rn_lo_sub M hw_fin ht5_fin hq1_fin hw_nn ht5_nn).1
  have hSF_nn : 0 ≤ sumFactor.val := by rw [hSF.2]; positivity
  have hq2_lb := (mul_rn_lo_sub M hq1_fin hSF.1 hq2_fin hq1_nn hSF_nn).2
  have hq2_nn := (mul_rn_lo_sub M hq1_fin hSF.1 hq2_fin hq1_nn hSF_nn).1
  have hq3_lb := (mul_rn_lo_sub M hq2_fin hSF.1 hq3_fin hq2_nn hSF_nn).2
  set L : ℝ := (w.val * (17 * (n : ℝ) * v + 7) + 4) * eta
  have hSF_le : (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 ≤ 7 / 6 := by norm_num
  have hSF_sum : (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 + (1 + (2 : ℝ) ^ (-30 : ℤ)) + 1 ≤ 4 := by norm_num
  have hLbkt_nn : 0 ≤ Lbkt := by simp only [Lbkt]; positivity
  have hq3_final : (1 + (2 : ℝ) ^ (-31 : ℤ)) * P - L ≤ q3.val := by
    rw [hSF.2] at hq2_lb hq3_lb hSF_nn
    have hq1_lb' : (1 - u) * (w.val * t5.val) - eta ≤ q1.val := hq1_lb
    have hq2_lb' : (1 - u) * (q1.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) - eta ≤ q2.val := hq2_lb
    have hq3_lb' : (1 - u) * (q2.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) - eta ≤ q3.val := hq3_lb
    have hsf_nn : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-30 : ℤ) := by positivity
    have h1 : (1 - u) ^ (n + 7) * (w.val * Sig) - (w.val * Lbkt + eta) ≤ q1.val := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht5_lb hw_nn) h1u_nn
      have hpw : (1 - u) * (1 - u) ^ (n + 6) = (1 - u) ^ (n + 7) := (pow_succ' (1 - u) (n + 6)).symm
      have hwL : (1 - u) * (w.val * Lbkt) ≤ w.val * Lbkt := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1u_le (mul_nonneg hw_nn hLbkt_nn)
      calc (1 - u) ^ (n + 7) * (w.val * Sig) - (w.val * Lbkt + eta)
          = (1 - u) * (w.val * ((1 - u) ^ (n + 6) * Sig)) - w.val * Lbkt - eta := by rw [← hpw]; ring
        _ ≤ (1 - u) * (w.val * ((1 - u) ^ (n + 6) * Sig - Lbkt)) - eta := by linarith only [hwL]
        _ ≤ (1 - u) * (w.val * t5.val) - eta := by linarith only [hm]
        _ ≤ q1.val := hq1_lb'
    have h2 : (1 - u) ^ (n + 8) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Sig) -
        ((1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) + eta) ≤ q2.val := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hsf_nn) h1u_nn
      have hpw : (1 - u) * (1 - u) ^ (n + 7) = (1 - u) ^ (n + 8) := (pow_succ' (1 - u) (n + 7)).symm
      have hnn := mul_nonneg hsf_nn (add_nonneg (mul_nonneg hw_nn hLbkt_nn) (le_of_lt heta_pos))
      have hle : (1 - u) * ((1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta)) ≤
          (1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1u_le hnn
      calc (1 - u) ^ (n + 8) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Sig) -
            ((1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) + eta)
          = (1 - u) * ((1 - u) ^ (n + 7) * (w.val * Sig) * (1 + (2 : ℝ) ^ (-30 : ℤ))) -
            (1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) - eta := by rw [← hpw]; ring
        _ ≤ (1 - u) * (((1 - u) ^ (n + 7) * (w.val * Sig) - (w.val * Lbkt + eta)) *
            (1 + (2 : ℝ) ^ (-30 : ℤ))) - eta := by linarith only [hle]
        _ ≤ (1 - u) * (q1.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) - eta := by linarith only [hm]
        _ ≤ q2.val := hq2_lb'
    have h3 : (1 - u) ^ (n + 9) * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * Sig) -
        ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * Lbkt) +
         ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 + (1 + (2 : ℝ) ^ (-30 : ℤ)) + 1) * eta) ≤ q3.val := by
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hsf_nn) h1u_nn
      have hpw : (1 - u) * (1 - u) ^ (n + 8) = (1 - u) ^ (n + 9) := (pow_succ' (1 - u) (n + 8)).symm
      have hnn := mul_nonneg (add_nonneg (mul_nonneg hsf_nn (add_nonneg (mul_nonneg hw_nn hLbkt_nn) (le_of_lt heta_pos))) (le_of_lt heta_pos)) hsf_nn
      have hle : (1 - u) * (((1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) + eta) * (1 + (2 : ℝ) ^ (-30 : ℤ))) ≤
          ((1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) + eta) * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1u_le hnn
      calc (1 - u) ^ (n + 9) * (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * Sig) -
            ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * Lbkt) +
             ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 + (1 + (2 : ℝ) ^ (-30 : ℤ)) + 1) * eta)
          = (1 - u) * ((1 - u) ^ (n + 8) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Sig) *
              (1 + (2 : ℝ) ^ (-30 : ℤ))) -
            ((1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) + eta) * (1 + (2 : ℝ) ^ (-30 : ℤ)) - eta := by
            rw [← hpw]; ring
        _ ≤ (1 - u) * (((1 - u) ^ (n + 8) * (1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Sig) -
              ((1 + (2 : ℝ) ^ (-30 : ℤ)) * (w.val * Lbkt + eta) + eta)) *
              (1 + (2 : ℝ) ^ (-30 : ℤ))) - eta := by linarith only [hle]
        _ ≤ (1 - u) * (q2.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) - eta := by linarith only [hm]
        _ ≤ q3.val := hq3_lb'
    have hL_le : (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * Lbkt) +
        ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 + (1 + (2 : ℝ) ^ (-30 : ℤ)) + 1) * eta ≤ L := by
      have h16 : (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * 16 ≤ 17 := by norm_num
      have h6 : (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * 6 ≤ 7 := by norm_num
      have hwnv : 0 ≤ w.val * ((n : ℝ) * v) := mul_nonneg hw_nn (mul_nonneg (Nat.cast_nonneg n) hv_nn)
      have ha1 := mul_le_mul_of_nonneg_right h16 hwnv
      have ha2 := mul_le_mul_of_nonneg_right h6 hw_nn
      have hinner : (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * (16 * (n : ℝ) * v + 6)) +
          ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 + (1 + (2 : ℝ) ^ (-30 : ℤ)) + 1) ≤
          w.val * (17 * (n : ℝ) * v + 7) + 4 := by
        linarith only [ha1, ha2, hSF_sum]
      calc (1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * Lbkt) +
            ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 + (1 + (2 : ℝ) ^ (-30 : ℤ)) + 1) * eta
          = ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 * (w.val * (16 * (n : ℝ) * v + 6)) +
            ((1 + (2 : ℝ) ^ (-30 : ℤ)) ^ 2 + (1 + (2 : ℝ) ^ (-30 : ℤ)) + 1)) * eta := by
            simp only [Lbkt]; ring
        _ ≤ (w.val * (17 * (n : ℝ) * v + 7) + 4) * eta :=
            mul_le_mul_of_nonneg_right hinner (le_of_lt heta_pos)
        _ = L := rfl
    have hfac := mul_le_mul_of_nonneg_right (pow_1_sub_u_mul_sf2_gt n hn) (mul_nonneg hw_nn hS_nn)
    have hP := mul_le_mul_of_nonneg_left hP_le (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-31 : ℤ))
    linarith
  have hge_600 : (2 : ℝ) ^ (-600 : ℤ) ≤ (fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ))) q3).val := by
    have h := fClampMin_val_ge_left hf600.1 hq3_fin
    rwa [hf600.2] at h
  have hge_q3 : q3.val ≤ (fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ))) q3).val :=
    fClampMin_val_ge_right hf600.1 hq3_fin
  exact shift_final_arith n hn v P w.val q3.val (fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ))) q3).val
    hv_nn hP_nn hw_gt hw_le hv_sq_le hq3_final hge_600 hge_q3

end NSOrbit.Rnd141Aux
