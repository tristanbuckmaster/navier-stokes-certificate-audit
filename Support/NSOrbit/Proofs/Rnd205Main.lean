import NSOrbit.Statements.Rnd3aA

open NSOrbit.Rnd3a

namespace NSOrbit

namespace Rnd205Main

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, 0, by norm_num, by omega, by simp⟩

lemma rn_zero (M : ArithModel) : M.rn 0 = 0 := by
  have h := M.rn_nearest 0 0 isFloat64Unbounded_zero
  simp only [sub_zero, abs_zero] at h
  exact abs_nonpos_iff.mp h

lemma rn_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  have h := M.rn_nearest x 0 isFloat64Unbounded_zero
  rw [zero_sub, abs_neg, abs_of_nonneg hx] at h
  linarith [(abs_le.mp h).1]

lemma rn_rel_err_of_ge (M : ArithModel) {x : ℝ}
    (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) : |M.rn x - x| ≤ u * |x| := by
  set a : ℝ := |x|
  have hu_pos : 0 < u := by unfold u; positivity
  have ha_pos : 0 < a := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hx
  set k : ℤ := ⌊Real.logb 2 a⌋
  have hk_lo : (k : ℝ) ≤ Real.logb 2 a := Int.floor_le _
  have hk_hi : Real.logb 2 a < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2_lo : (2 : ℝ) ^ k ≤ a := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 a) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk_lo
      _ = a := Real.rpow_logb (by norm_num) (by norm_num) ha_pos
  have h2_hi : a < (2 : ℝ) ^ (k + 1) := by
    calc a = (2 : ℝ) ^ (Real.logb 2 a) := (Real.rpow_logb (by norm_num) (by norm_num) ha_pos).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk_hi
      _ = (2 : ℝ) ^ (k + 1) := by
          rw [← Real.rpow_intCast 2 (k + 1)]; push_cast; rfl
  have hk_ge : (-1022 : ℤ) ≤ k := by
    have hlt : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt hx h2_hi
    have : (-1022 : ℤ) < k + 1 :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  set e : ℤ := k - 52
  have he_ge : (-1074 : ℤ) ≤ e := by omega
  have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
  set t : ℝ := a / (2 : ℝ) ^ e
  have ht_lo : (2 : ℝ) ^ (52 : ℤ) ≤ t := by
    rw [le_div_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa [e] using h2_lo
  have ht_hi : t < (2 : ℝ) ^ (53 : ℤ) := by
    rw [div_lt_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have heq : (53 : ℤ) + e = k + 1 := by omega
    rwa [heq]
  have hf_exists : ∃ f : ℝ, IsFloat64Unbounded f ∧ |f - a| ≤ u * a := by
    set m : ℤ := ⌊t + 1 / 2⌋
    have hm_le : (m : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hm_gt : t - 1 / 2 < (m : ℝ) := by linarith [Int.lt_floor_add_one (t + 1 / 2)]
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ e ≤ u * a := by
      have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ e = u * (2 : ℝ) ^ k := by
        unfold u
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2_lo (le_of_lt hu_pos)
    by_cases htop : m ≤ (2 : ℤ) ^ 53 - 1
    · have hm_nn : 0 ≤ m := by
        have : (0 : ℝ) < (m : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) := by norm_num
          linarith
        exact_mod_cast le_of_lt this
      have hm_abs : |m| ≤ (2 : ℤ) ^ 53 - 1 := by rwa [abs_of_nonneg hm_nn]
      refine ⟨(m : ℝ) * (2 : ℝ) ^ e, ⟨m, e, hm_abs, he_ge, rfl⟩, ?_⟩
      have hsub : (m : ℝ) * (2 : ℝ) ^ e - a = ((m : ℝ) - t) * (2 : ℝ) ^ e := by
        simp only [t]; field_simp [ne_of_gt hpe_pos]
      rw [hsub, abs_mul, abs_of_pos hpe_pos]
      exact le_trans (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (le_of_lt hpe_pos)) hhalf
    · refine ⟨(2 : ℝ) ^ (k + 1), ⟨(2 : ℤ) ^ 52, k - 51, by norm_num, by omega, ?_⟩, ?_⟩
      · have h52 : (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) := by norm_num
        rw [h52, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      · have hm_ge : ((2 : ℤ) ^ 53 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ^ 53 ≤ m)
        have ht_ge : (2 : ℝ) ^ (53 : ℤ) - 1 / 2 ≤ t := by norm_num at hm_ge; linarith
        have hsub_le : (2 : ℝ) ^ (k + 1) - a ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ e := by
          have heq : (2 : ℝ) ^ (k + 1) - a = ((2 : ℝ) ^ (53 : ℤ) - t) * (2 : ℝ) ^ e := by
            have hk1 : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            rw [hk1]; simp only [t]; field_simp [ne_of_gt hpe_pos]
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpe_pos)
        rw [abs_of_nonneg (by linarith [h2_hi])]
        exact le_trans hsub_le hhalf
  rcases hf_exists with ⟨f, hf_mem, hf_err⟩
  by_cases hx_nn : 0 ≤ x
  · have ha_eq : a = x := abs_of_nonneg hx_nn
    rw [ha_eq] at hf_err ⊢
    exact le_trans (M.rn_nearest x f hf_mem) hf_err
  · have hx_neg : x < 0 := lt_of_not_ge hx_nn
    have ha_eq : a = -x := abs_of_neg hx_neg
    have hneg_mem : IsFloat64Unbounded (-f) := by
      rcases hf_mem with ⟨m, e, hm, he, rfl⟩
      exact ⟨-m, e, by rwa [abs_neg], he, by push_cast; ring⟩
    have hneg_err : |(-f) - x| ≤ u * (-x) := by
      rw [show (-f) - x = -(f - (-x)) by ring, abs_neg, ← ha_eq]
      exact hf_err
    exact le_trans (M.rn_nearest x (-f) hneg_mem) (by rwa [ha_eq])

lemma rn_abs_err_le_of_subnormal (M : ArithModel) {x : ℝ} (hx_nn : 0 ≤ x)
    (hx_lt : x < (2 : ℝ) ^ (-1022 : ℤ)) : |M.rn x - x| ≤ u * (2 : ℝ) ^ (-1022 : ℤ) := by
  have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
  set e : ℤ := -1074
  have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
  set t : ℝ := x / (2 : ℝ) ^ e
  set m : ℤ := ⌊t + 1 / 2⌋
  have hm_le : (m : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hm_gt : t - 1 / 2 < (m : ℝ) := by linarith [Int.lt_floor_add_one (t + 1 / 2)]
  have ht_nn : 0 ≤ t := div_nonneg hx_nn (le_of_lt hpe_pos)
  have ht_lt : t < (2 : ℝ) ^ (52 : ℤ) := by
    rw [div_lt_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have : (52 : ℤ) + e = -1022 := by omega
    rw [this]; exact hx_lt
  have hm_nn : 0 ≤ m := Int.floor_nonneg.mpr (by linarith)
  have hm_le_52 : m ≤ (2 : ℤ) ^ 52 := by
    have : (m : ℝ) < ((2 : ℤ) ^ 52 : ℝ) + 1 := by
      have : (2 : ℝ) ^ (52 : ℤ) = ((2 : ℤ) ^ 52 : ℝ) := by norm_num
      linarith
    have : m < (2 : ℤ) ^ 52 + 1 := by exact_mod_cast this
    omega
  have hm_abs : |m| ≤ (2 : ℤ) ^ 53 - 1 := by rw [abs_of_nonneg hm_nn]; omega
  have hf_mem : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) := ⟨m, e, hm_abs, by omega, rfl⟩
  have hsub : (m : ℝ) * (2 : ℝ) ^ e - x = ((m : ℝ) - t) * (2 : ℝ) ^ e := by
    simp only [t]; field_simp [ne_of_gt hpe_pos]
  have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ e = u * (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [hu_eq, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  refine le_trans (M.rn_nearest x ((m : ℝ) * (2 : ℝ) ^ e) hf_mem) ?_
  rw [hsub, abs_mul, abs_of_pos hpe_pos, ← hhalf]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (le_of_lt hpe_pos)

lemma rn_add_le_one_add_u (M : ArithModel) {a b : ℝ} (ha : IsFloat64Unbounded a)
    (hb : IsFloat64Unbounded b) : |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  by_cases hnorm : (2 : ℝ) ^ (-1022 : ℤ) ≤ |a + b|
  · exact rn_rel_err_of_ge M hnorm
  ·
    rcases ha with ⟨m1, e1, hm1, he1, rfl⟩
    rcases hb with ⟨m2, e2, hm2, he2, rfl⟩
    have hsum_mem : IsFloat64Unbounded ((m1 : ℝ) * (2 : ℝ) ^ e1 + (m2 : ℝ) * (2 : ℝ) ^ e2) := by
      set e : ℤ := -1074
      have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
      set m : ℤ := m1 * (2 : ℤ) ^ (e1 - e).toNat + m2 * (2 : ℤ) ^ (e2 - e).toNat
      have heq1 : (m1 : ℝ) * (2 : ℝ) ^ e1 = (m1 * (2 : ℤ) ^ (e1 - e).toNat : ℤ) * (2 : ℝ) ^ e := by
        push_cast
        have h : (2 : ℝ) ^ (e1 - e).toNat * (2 : ℝ) ^ e = (2 : ℝ) ^ e1 := by
          rw [← zpow_natCast (2 : ℝ) (e1 - e).toNat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rw [mul_assoc, h]
      have heq2 : (m2 : ℝ) * (2 : ℝ) ^ e2 = (m2 * (2 : ℤ) ^ (e2 - e).toNat : ℤ) * (2 : ℝ) ^ e := by
        push_cast
        have h : (2 : ℝ) ^ (e2 - e).toNat * (2 : ℝ) ^ e = (2 : ℝ) ^ e2 := by
          rw [← zpow_natCast (2 : ℝ) (e2 - e).toNat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; omega
        rw [mul_assoc, h]
      have hsum_eq : (m1 : ℝ) * (2 : ℝ) ^ e1 + (m2 : ℝ) * (2 : ℝ) ^ e2 = (m : ℝ) * (2 : ℝ) ^ e := by
        rw [heq1, heq2]; push_cast [m]; ring
      have hm_abs : |m| ≤ (2 : ℤ) ^ 53 - 1 := by
        have hlt : |(m : ℝ)| * (2 : ℝ) ^ e < (2 : ℝ) ^ (-1022 : ℤ) := by
          rw [← abs_of_pos hpe_pos, ← abs_mul, ← hsum_eq]
          exact lt_of_not_ge hnorm
        have hlt2 : |(m : ℝ)| < (2 : ℝ) ^ (52 : ℤ) := by
          rw [← lt_div_iff₀ hpe_pos, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)] at hlt
          simpa [e] using hlt
        have hlt3 : |m| < (2 : ℤ) ^ 52 := by exact_mod_cast hlt2
        omega
      exact ⟨m, e, hm_abs, by omega, hsum_eq⟩
    have h := M.rn_nearest ((m1 : ℝ) * (2 : ℝ) ^ e1 + (m2 : ℝ) * (2 : ℝ) ^ e2)
      ((m1 : ℝ) * (2 : ℝ) ^ e1 + (m2 : ℝ) * (2 : ℝ) ^ e2) hsum_mem
    simp only [sub_self, abs_zero] at h
    rw [abs_nonpos_iff.mp h, abs_zero]
    exact mul_nonneg (by unfold u; positivity) (abs_nonneg _)

lemma val_roundRNVal_of_isFin (M : ArithModel) (x : ℝ) (h : (roundRNVal M.rn M.rn_mem x).IsFin) :
    (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  unfold roundRNVal at h ⊢
  split_ifs at h ⊢
  · rfl
  · simp [Float64Val.IsFin] at h
  · simp [Float64Val.IsFin] at h

lemma toFloat_val_of_isFin (M : ArithModel) (x : ℝ) (h : (toFloat M x).IsFin) :
    (toFloat M x).val = M.rn x :=
  val_roundRNVal_of_isFin M x h

lemma add_rn_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hfin : (M.add_rn a b).IsFin) :
    (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [M.add_rn_eq] at hfin ⊢
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy => exact val_roundRNVal_of_isFin M (x + y) hfin
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

lemma sub_rn_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hfin : (M.sub_rn a b).IsFin) :
    (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  rw [M.sub_rn_eq] at hfin ⊢
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy =>
      unfold ieeeAdd at hfin ⊢
      simpa [sub_eq_add_neg, Float64Val.neg, Float64Val.val] using
        val_roundRNVal_of_isFin M (x + (-y)) hfin
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

lemma mul_rn_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (hfin : (M.mul_rn a b).IsFin) :
    (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  rw [M.mul_rn_eq] at hfin ⊢
  cases a with
  | finite x hx =>
    cases b with
    | finite y hy => exact val_roundRNVal_of_isFin M (x * y) hfin
    | posInf => simp [Float64Val.IsFin] at hb
    | negInf => simp [Float64Val.IsFin] at hb
    | nan => simp [Float64Val.IsFin] at hb
  | posInf => simp [Float64Val.IsFin] at ha
  | negInf => simp [Float64Val.IsFin] at ha
  | nan => simp [Float64Val.IsFin] at ha

lemma isFloat64Unbounded_neg {x : ℝ} (hx : IsFloat64Unbounded x) : IsFloat64Unbounded (-x) := by
  rcases hx with ⟨m, e, hm, he, hx_eq⟩
  exact ⟨-m, e, by rwa [abs_neg], he, by rw [hx_eq]; push_cast; ring⟩

lemma isFloat64Unbounded_abs {x : ℝ} (hx : IsFloat64Unbounded x) : IsFloat64Unbounded |x| := by
  rcases hx with ⟨m, e, hm, he, hx_eq⟩
  refine ⟨|m|, e, by rwa [abs_abs], he, ?_⟩
  rw [hx_eq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _), Int.cast_abs]

lemma isFloat64Unbounded_of_isFin {v : Float64Val} (hv : v.IsFin) : IsFloat64Unbounded v.val := by
  cases v with
  | finite x hx => exact hx.1
  | posInf => simp [Float64Val.IsFin] at hv
  | negInf => simp [Float64Val.IsFin] at hv
  | nan => simp [Float64Val.IsFin] at hv

end Rnd205Main

theorem rnd_205 : RND_205 := by
  intro M L a b ha hb hIn
  have hu_eq : u = (2 : ℝ) ^ (-53 : ℤ) := rfl
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  set q : ℝ := |a.val| + |b.val|
  have hq_nn : 0 ≤ q := by positivity

  rcases hIn with ⟨hsub_in, hmul_in, hfin_ld⟩
  rcases hsub_in with ⟨_, _, hfin_sub⟩
  rcases hmul_in with ⟨hc_in, hsum_in, hnoted_w⟩
  rcases hsum_in with ⟨_, _, hfin_sum⟩
  have hfin_c : ((1e-11 : FloatExpr).eval M L).IsFin := hc_in
  have hfin_w : ((FloatExpr.mul (1e-11) (.absv (.held a) + .absv (.held b))).eval M L).IsFin := hnoted_w.1

  set c : ℝ := ((1e-11 : FloatExpr).eval M L).val
  have hc_eq : c = M.rn (1 / (10 : ℝ) ^ 11) :=
    (Rnd205Main.toFloat_val_of_isFin M _ hfin_c).trans (by norm_num)
  have hc_err : |c - 1 / (10 : ℝ) ^ 11| ≤ u * (1 / (10 : ℝ) ^ 11) := by
    rw [hc_eq]
    have hpos : (0 : ℝ) < 1 / (10 : ℝ) ^ 11 := by norm_num
    have hnorm_c : (2 : ℝ) ^ (-1022 : ℤ) ≤ |1 / (10 : ℝ) ^ 11| := by
      rw [abs_of_pos hpos, zpow_neg]
      have h1 : (10 : ℝ) ^ 11 ≤ (2 : ℝ) ^ 1022 := by
        calc (10 : ℝ) ^ 11 ≤ (2 : ℝ) ^ 37 := by norm_num
          _ ≤ (2 : ℝ) ^ 1022 := by gcongr <;> norm_num
      exact (inv_le_comm₀ (by positivity) hpos).mpr (by simpa [one_div] using h1)
    have h := Rnd205Main.rn_rel_err_of_ge M hnorm_c
    rwa [abs_of_pos hpos] at h
  have hc_lo : 90071 * u ≤ c := by
    have := (abs_le.mp hc_err).1
    rw [hu_eq] at this ⊢; norm_num at this ⊢; linarith
  have hc_hi : c ≤ 90073 * u := by
    have := (abs_le.mp hc_err).2
    rw [hu_eq] at this ⊢; norm_num at this ⊢; linarith
  have hc_nn : 0 ≤ c := by linarith
  have ha_unb : IsFloat64Unbounded a.val := Rnd205Main.isFloat64Unbounded_of_isFin ha
  have hb_unb : IsFloat64Unbounded b.val := Rnd205Main.isFloat64Unbounded_of_isFin hb
  have habs_a_unb : IsFloat64Unbounded |a.val| := Rnd205Main.isFloat64Unbounded_abs ha_unb
  have habs_b_unb : IsFloat64Unbounded |b.val| := Rnd205Main.isFloat64Unbounded_abs hb_unb
  set qHat : ℝ := ((FloatExpr.absv (.held a) + FloatExpr.absv (.held b)).eval M L).val
  have hqHat_eq : qHat = M.rn q := by
    have hfin_aa : (a.abs).IsFin := by cases a <;> simp [Float64Val.abs, Float64Val.IsFin] at ha ⊢
    have hfin_ab : (b.abs).IsFin := by cases b <;> simp [Float64Val.abs, Float64Val.IsFin] at hb ⊢
    have h := Rnd205Main.add_rn_val M hfin_aa hfin_ab hfin_sum
    have hva : a.abs.val = |a.val| := by cases a <;> simp [Float64Val.abs, Float64Val.val]
    have hvb : b.abs.val = |b.val| := by cases b <;> simp [Float64Val.abs, Float64Val.val]
    rw [hva, hvb] at h
    exact h
  have hqHat_err : |qHat - q| ≤ u * q := by
    rw [hqHat_eq]
    have h := Rnd205Main.rn_add_le_one_add_u M habs_a_unb habs_b_unb
    rwa [abs_of_nonneg hq_nn] at h
  have hqHat_lo : (1 - u) * q ≤ qHat := by linarith [(abs_le.mp hqHat_err).1]
  have hqHat_hi : qHat ≤ (1 + u) * q := by linarith [(abs_le.mp hqHat_err).2]
  have hqHat_nn : 0 ≤ qHat := by rw [hqHat_eq]; exact Rnd205Main.rn_nonneg M hq_nn
  set w : ℝ := ((FloatExpr.mul (1e-11) (.absv (.held a) + .absv (.held b))).eval M L).val
  have hw_eq : w = M.rn (c * qHat) := Rnd205Main.mul_rn_val M hfin_c hfin_sum hfin_w
  have hw_nn : 0 ≤ w := by rw [hw_eq]; exact Rnd205Main.rn_nonneg M (mul_nonneg hc_nn hqHat_nn)
  have hw_err : |w - c * qHat| ≤ 2 * u * w := by
    by_cases hw0 : w = 0
    · have hzero : ¬ (c ≠ 0 ∧ qHat ≠ 0) := hnoted_w.2.2.1 hw0
      have hcq0 : c * qHat = 0 := by
        by_contra hne
        exact hzero ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
      rw [hw0, hcq0]; simp
    · have hw_norm : (2 : ℝ) ^ (-1022 : ℤ) ≤ |w| := hnoted_w.2.2.2 hw0
      have hcw_nn : 0 ≤ c * qHat := mul_nonneg hc_nn hqHat_nn
      by_cases hcq_norm : (2 : ℝ) ^ (-1022 : ℤ) ≤ c * qHat
      · have h := Rnd205Main.rn_rel_err_of_ge M (x := c * qHat) (by rwa [abs_of_nonneg hcw_nn])
        rw [abs_of_nonneg hcw_nn, ← hw_eq] at h
        have h2 : (1 - u) * (c * qHat) ≤ w := by linarith [(abs_le.mp h).1]
        have hu_half : u ≤ 1 / 2 := by rw [hu_eq]; norm_num
        have hcw_le : c * qHat ≤ 2 * w := by nlinarith
        nlinarith
      · have h := Rnd205Main.rn_abs_err_le_of_subnormal M hcw_nn (lt_of_not_ge hcq_norm)
        rw [← hw_eq] at h
        rw [abs_of_nonneg hw_nn] at hw_norm
        nlinarith
  have hw_lo : 90070 * u * q ≤ w := by
    by_cases hw0 : w = 0
    · have hzero : ¬ (c ≠ 0 ∧ qHat ≠ 0) := hnoted_w.2.2.1 hw0
      have hqHat0 : qHat = 0 := by
        by_contra hne
        exact hzero ⟨by linarith, hne⟩
      have hq0 : q = 0 := by nlinarith [show u < 1 by rw [hu_eq]; norm_num]
      rw [hw0, hq0]; simp
    · have h1 : w - c * qHat ≥ -(2 * u * w) := (abs_le.mp hw_err).1
      have h2 : (1 + 2 * u) * w ≥ c * qHat := by linarith
      have h3 : 90071 * u * (1 - u) * q ≤ c * qHat := by nlinarith
      have hu_lt : u < 1 / 10 ^ 10 := by rw [hu_eq]; norm_num
      have h4 : 90070 * u * (1 + 2 * u) ≤ 90071 * u * (1 - u) := by nlinarith
      nlinarith
  have hw_hi : w ≤ q / 1000 := by
    have h1 : w - c * qHat ≤ 2 * u * w := (abs_le.mp hw_err).2
    have h2 : (1 - 2 * u) * w ≤ c * qHat := by linarith
    have h3 : c * qHat ≤ 90073 * u * (1 + u) * q := by nlinarith
    have hu_lt : u < 1 / 10 ^ 15 := by rw [hu_eq]; norm_num
    nlinarith

  set d : ℝ := ((FloatExpr.sub (.held a) (.held b)).eval M L).val
  have hd_eq : d = M.rn (a.val - b.val) := Rnd205Main.sub_rn_val M ha hb hfin_sub
  have hd_err : |d - (a.val - b.val)| ≤ u * |a.val - b.val| := by
    rw [hd_eq]
    have h := Rnd205Main.rn_add_le_one_add_u M ha_unb (Rnd205Main.isFloat64Unbounded_neg hb_unb)
    simpa [sub_eq_add_neg] using h
  have hab_le : |a.val - b.val| ≤ q := by
    calc |a.val - b.val| = |a.val + (-b.val)| := by rw [sub_eq_add_neg]
      _ ≤ |a.val| + |-b.val| := abs_add_le _ _
      _ = q := by rw [abs_neg]
  have hd_hi : d ≤ a.val - b.val + u * q := by
    have := (abs_le.mp hd_err).2
    nlinarith
  have hd_abs : |d| ≤ (1 + u) * q := by
    have h1 : |d| - |a.val - b.val| ≤ |d - (a.val - b.val)| := abs_sub_abs_le_abs_sub _ _
    nlinarith

  have hdw_abs : |d - w| ≤ (11 / 10) * q := by
    have h1 : |d - w| ≤ |d| + |w| := abs_sub _ _
    rw [abs_of_nonneg hw_nn] at h1
    have hu_lt : u < 1 / 100 := by rw [hu_eq]; norm_num
    nlinarith

  have hld_eq : (lowerDifference (.held a) (.held b)).num M L = M.rn (d - w) :=
    Rnd205Main.sub_rn_val M hfin_sub hfin_w hfin_ld
  have hdw_err : |M.rn (d - w) - (d - w)| ≤ u * |d - w| := by
    have hd_unb : IsFloat64Unbounded d := Rnd205Main.isFloat64Unbounded_of_isFin hfin_sub
    have hw_unb : IsFloat64Unbounded w := Rnd205Main.isFloat64Unbounded_of_isFin hfin_w
    have h := Rnd205Main.rn_add_le_one_add_u M hd_unb (Rnd205Main.isFloat64Unbounded_neg hw_unb)
    simpa [sub_eq_add_neg] using h
  rw [hld_eq]
  have hld_hi : M.rn (d - w) ≤ d - w + u * |d - w| := by linarith [(abs_le.mp hdw_err).2]
  nlinarith

end NSOrbit
