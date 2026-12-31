import NSOrbit.Statements.Rnd5aA

namespace NSOrbit.Rnd405Main

private lemma zpow_two_pos (e : ℤ) : (0 : ℝ) < (2 : ℝ) ^ e :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) e

private lemma zpow_two_add (a b : ℤ) :
    (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b

private lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩

private lemma isFloat64Unbounded_zpow (e : ℤ) (he : (-1074 : ℤ) ≤ e) :
    IsFloat64Unbounded ((2 : ℝ) ^ e) :=
  ⟨1, e, by norm_num, he, by simp⟩

private lemma isFloat64Unbounded_neg_zpow (e : ℤ) (he : (-1074 : ℤ) ≤ e) :
    IsFloat64Unbounded (-(2 : ℝ) ^ e) :=
  ⟨-1, e, by norm_num, he, by simp⟩

private lemma exists_int_mul_eta {x : ℝ} (hx : IsFloat64Unbounded x) :
    ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
  rcases hx with ⟨M, e, _, he, rfl⟩
  refine ⟨M * 2 ^ (e + 1074).toNat, ?_⟩
  have heq : e = ((e + 1074).toNat : ℤ) + (-1074 : ℤ) := by omega
  conv_lhs => rw [heq, zpow_two_add]
  push_cast
  rw [zpow_natCast]
  ring

private lemma abs_sub_ge_eta {x y : ℝ} (hx : IsFloat64Unbounded x)
    (hy : IsFloat64Unbounded y) (hne : x ≠ y) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ |x - y| := by
  rcases exists_int_mul_eta hx with ⟨mx, rfl⟩
  rcases exists_int_mul_eta hy with ⟨my, rfl⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_two_pos (-1074)
  have hmne : mx ≠ my := by
    intro h
    apply hne
    rw [h]
  have h1 : (1 : ℤ) ≤ |mx - my| := Int.one_le_abs (sub_ne_zero.mpr hmne)
  have h1r : (1 : ℝ) ≤ |(mx : ℝ) - (my : ℝ)| := by
    exact_mod_cast h1
  calc (2 : ℝ) ^ (-1074 : ℤ) = 1 * (2 : ℝ) ^ (-1074 : ℤ) := (one_mul _).symm
    _ ≤ |(mx : ℝ) - (my : ℝ)| * (2 : ℝ) ^ (-1074 : ℤ) :=
        mul_le_mul_of_nonneg_right h1r hpos.le
    _ = |(mx : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) - (my : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)| := by
        rw [← sub_mul, abs_mul, abs_of_pos hpos]

private lemma rn_pos_of_ge_eta (M : ArithModel) {d : ℝ}
    (hd : (2 : ℝ) ^ (-1074 : ℤ) ≤ d) : 0 < M.rn d := by
  have hnear := M.rn_nearest d ((2 : ℝ) ^ (-1074 : ℤ)) (isFloat64Unbounded_zpow (-1074) le_rfl)
  by_contra hle
  push Not at hle
  have hrn_le_zero : M.rn d ≤ 0 := by
    rcases exists_int_mul_eta (M.rn_mem d) with ⟨m, hm⟩
    rw [hm] at hle ⊢
    exact hle
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_two_pos (-1074)
  have h1 : |M.rn d - d| = d - M.rn d := by
    rw [abs_of_nonpos (by linarith)]; ring
  have h2 : |(2 : ℝ) ^ (-1074 : ℤ) - d| = d - (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [abs_of_nonpos (by linarith)]; ring
  linarith

private lemma rn_neg_of_le_neg_eta (M : ArithModel) {d : ℝ}
    (hd : d ≤ -(2 : ℝ) ^ (-1074 : ℤ)) : M.rn d < 0 := by
  have hnear := M.rn_nearest d (-(2 : ℝ) ^ (-1074 : ℤ)) (isFloat64Unbounded_neg_zpow (-1074) le_rfl)
  by_contra hge
  push Not at hge
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_two_pos (-1074)
  have h1 : |M.rn d - d| = M.rn d - d := by
    rw [abs_of_nonneg (by linarith)]
  have h2 : |-(2 : ℝ) ^ (-1074 : ℤ) - d| = -(2 : ℝ) ^ (-1074 : ℤ) - d := by
    rw [abs_of_nonneg (by linarith)]
  linarith

private lemma rn_zero (M : ArithModel) : M.rn 0 = 0 := by
  have hnear := M.rn_nearest 0 0 isFloat64Unbounded_zero
  simp at hnear
  exact hnear

private lemma sub_rn_val (M : ArithModel) (x y : Float64Val)
    (hx : x.IsFin) (hy : y.IsFin) (hxy : (M.sub_rn x y).IsFin) :
    (M.sub_rn x y).val = M.rn (x.val - y.val) := by
  cases x with
  | posInf => exact absurd hx (by simp [Float64Val.IsFin])
  | negInf => exact absurd hx (by simp [Float64Val.IsFin])
  | nan => exact absurd hx (by simp [Float64Val.IsFin])
  | finite xv hxv =>
    cases y with
    | posInf => exact absurd hy (by simp [Float64Val.IsFin])
    | negInf => exact absurd hy (by simp [Float64Val.IsFin])
    | nan => exact absurd hy (by simp [Float64Val.IsFin])
    | finite yv hyv =>
      rw [M.sub_rn_eq] at hxy ⊢
      simp only [Float64Val.neg, ieeeAdd, roundRNVal, Float64Val.val] at hxy ⊢
      split_ifs at hxy ⊢ with h
      · simp [sub_eq_add_neg]
      · exact absurd hxy (by simp [Float64Val.IsFin])
      · exact absurd hxy (by simp [Float64Val.IsFin])

private lemma isFloat64Unbounded_of_mul_zpow (e m : ℤ) (he : (-1074 : ℤ) ≤ e)
    (hb : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ)) :
    IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) := by
  have hbound : |m| ≤ 2 ^ 53 := by
    have : |(m : ℝ)| ≤ ((2 ^ 53 : ℤ) : ℝ) := by
      calc |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := hb
        _ = ((2 ^ 53 : ℤ) : ℝ) := by norm_num
    exact_mod_cast this
  by_cases hlt : |m| < 2 ^ 53
  · exact ⟨m, e, by omega, he, rfl⟩
  · have habs : |m| = 2 ^ 53 := le_antisymm hbound (not_lt.mp hlt)
    have hcases : m = 2 ^ 53 ∨ m = -(2 ^ 53) := abs_eq (by positivity) |>.mp habs
    rcases hcases with rfl | rfl
    · refine ⟨2 ^ 52, e + 1, by norm_num, by omega, ?_⟩
      rw [zpow_two_add]; push_cast; norm_num; ring
    · refine ⟨-(2 ^ 52), e + 1, by norm_num, by omega, ?_⟩
      rw [zpow_two_add]; push_cast; norm_num; ring

private lemma exists_int_mul_at_binade {x : ℝ} {k : ℤ}
    (hx : IsFloat64Unbounded x) (hk : (-1022 : ℤ) ≤ k)
    (hlo : (2 : ℝ) ^ k ≤ |x|) (hhi : |x| < (2 : ℝ) ^ (k + 1)) :
    ∃ m : ℤ, x = (m : ℝ) * (2 : ℝ) ^ (k - 52) ∧ (2 : ℝ) ^ (52 : ℤ) ≤ |(m : ℝ)| ∧
      |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
  rcases hx with ⟨M, e, hM, he, rfl⟩
  have hpe : (0 : ℝ) < (2 : ℝ) ^ e := zpow_two_pos e
  have hkpe : (0 : ℝ) < (2 : ℝ) ^ (k - 52) := zpow_two_pos (k - 52)
  have hMlt : |(M : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have h1 : |M| < 2 ^ 53 := by omega
    have h2 : |(M : ℝ)| < ((2 ^ 53 : ℤ) : ℝ) := by exact_mod_cast h1
    calc |(M : ℝ)| < ((2 ^ 53 : ℤ) : ℝ) := h2
      _ = (2 : ℝ) ^ (53 : ℤ) := by norm_num
  have hke : k - 52 ≤ e := by
    by_contra hlt
    push Not at hlt
    have h1 : |(M : ℝ) * (2 : ℝ) ^ e| < (2 : ℝ) ^ (53 + e) := by
      rw [abs_mul, abs_of_pos hpe, zpow_two_add]
      exact mul_lt_mul_of_pos_right hMlt hpe
    have h2 : (2 : ℝ) ^ (53 + e) ≤ (2 : ℝ) ^ k :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
    linarith
  refine ⟨M * 2 ^ (e - (k - 52)).toNat, ?_, ?_, ?_⟩
  · have heq : e = ((e - (k - 52)).toNat : ℤ) + (k - 52) := by omega
    conv_lhs => rw [heq, zpow_two_add]
    push_cast
    rw [zpow_natCast]
    ring
  · have hmul : (M : ℝ) * (2 : ℝ) ^ e =
        ((M * 2 ^ (e - (k - 52)).toNat : ℤ) : ℝ) * (2 : ℝ) ^ (k - 52) := by
      have heq : e = ((e - (k - 52)).toNat : ℤ) + (k - 52) := by omega
      conv_lhs => rw [heq, zpow_two_add]
      push_cast
      rw [zpow_natCast]
      ring
    rw [hmul, abs_mul, abs_of_pos hkpe] at hlo
    have : (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (k - 52) = (2 : ℝ) ^ k := by
      rw [← zpow_two_add]; ring_nf
    rw [← this] at hlo
    exact le_of_mul_le_mul_right hlo hkpe
  · have hmul : (M : ℝ) * (2 : ℝ) ^ e =
        ((M * 2 ^ (e - (k - 52)).toNat : ℤ) : ℝ) * (2 : ℝ) ^ (k - 52) := by
      have heq : e = ((e - (k - 52)).toNat : ℤ) + (k - 52) := by omega
      conv_lhs => rw [heq, zpow_two_add]
      push_cast
      rw [zpow_natCast]
      ring
    rw [hmul, abs_mul, abs_of_pos hkpe] at hhi
    have : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (k - 52) = (2 : ℝ) ^ (k + 1) := by
      rw [← zpow_two_add]; ring_nf
    rw [← this] at hhi
    exact lt_of_mul_lt_mul_right hhi hkpe.le

private lemma rn_repr_bound (M : ArithModel) {d x : ℝ}
    (hx_mem : IsFloat64Unbounded x) (hrn : M.rn d = x)
    (hx_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) :
    |d - x| ≤ u * |x| := by
  set a : ℝ := |x|
  have ha_pos : 0 < a := lt_of_lt_of_le (zpow_two_pos (-1022)) hx_lo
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
    have hlt : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt hx_lo h2_hi
    have : (-1022 : ℤ) < k + 1 :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  set e : ℤ := k - 52
  have he_ge : (-1074 : ℤ) ≤ e := by omega
  have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_two_pos e
  rcases exists_int_mul_at_binade hx_mem hk_ge h2_lo h2_hi with ⟨m, hxm, _, hm_lt⟩
  have hm_le_int : |m| ≤ 2 ^ 53 - 1 := by
    have h1 : |(m : ℝ)| < ((2 ^ 53 : ℤ) : ℝ) := by
      calc |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := hm_lt
        _ = ((2 ^ 53 : ℤ) : ℝ) := by norm_num
    have : |m| < 2 ^ 53 := by exact_mod_cast h1
    omega
  have hp_mem : IsFloat64Unbounded (x + (2 : ℝ) ^ e) := by
    have heq : x + (2 : ℝ) ^ e = ((m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
      rw [hxm]; push_cast; ring
    rw [heq]
    apply isFloat64Unbounded_of_mul_zpow e (m + 1) he_ge
    have h1 : |(m + 1 : ℤ)| ≤ 2 ^ 53 := by
      calc |(m + 1 : ℤ)| ≤ |m| + |1| := abs_add_le m 1
        _ ≤ 2 ^ 53 := by norm_num; omega
    have h2 : |((m + 1 : ℤ) : ℝ)| ≤ ((2 ^ 53 : ℤ) : ℝ) := by exact_mod_cast h1
    calc |((m + 1 : ℤ) : ℝ)| ≤ ((2 ^ 53 : ℤ) : ℝ) := h2
      _ = (2 : ℝ) ^ (53 : ℤ) := by norm_num
  have hq_mem : IsFloat64Unbounded (x - (2 : ℝ) ^ e) := by
    have heq : x - (2 : ℝ) ^ e = ((m - 1 : ℤ) : ℝ) * (2 : ℝ) ^ e := by
      rw [hxm]; push_cast; ring
    rw [heq]
    apply isFloat64Unbounded_of_mul_zpow e (m - 1) he_ge
    have h1 : |(m - 1 : ℤ)| ≤ 2 ^ 53 := by
      calc |(m - 1 : ℤ)| ≤ |m| + |1| := abs_sub m 1
        _ ≤ 2 ^ 53 := by norm_num; omega
    have h2 : |((m - 1 : ℤ) : ℝ)| ≤ ((2 ^ 53 : ℤ) : ℝ) := by exact_mod_cast h1
    calc |((m - 1 : ℤ) : ℝ)| ≤ ((2 ^ 53 : ℤ) : ℝ) := h2
      _ = (2 : ℝ) ^ (53 : ℤ) := by norm_num
  have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ e ≤ u * a := by
    have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ e = u * (2 : ℝ) ^ k := by
      unfold u
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num, ← zpow_two_add, ← zpow_two_add]
      congr 1; omega
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2_lo (by unfold u; positivity)
  have hnp : |x - d| ≤ |(x + (2 : ℝ) ^ e) - d| := by
    simpa [hrn] using M.rn_nearest d (x + (2 : ℝ) ^ e) hp_mem
  have hnq : |x - d| ≤ |(x - (2 : ℝ) ^ e) - d| := by
    simpa [hrn] using M.rn_nearest d (x - (2 : ℝ) ^ e) hq_mem
  have hup : d - x ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ e := by
    have hsq : (x - d) ^ 2 ≤ ((x + (2 : ℝ) ^ e) - d) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hnp 2
    nlinarith
  have hdn : x - d ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ e := by
    have hsq : (x - d) ^ 2 ≤ ((x - (2 : ℝ) ^ e) - d) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hnq 2
    nlinarith
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hhalf

end NSOrbit.Rnd405Main

namespace NSOrbit

theorem rnd_405 : RND_405 := by
  refine ⟨?_, ?_⟩
  · intro M x y hx hy hxy
    have hval := Rnd405Main.sub_rn_val M x y hx hy hxy
    rw [hval]
    have hx_u : IsFloat64Unbounded x.val := by
      cases x with
      | posInf => exact absurd hx (by simp [Float64Val.IsFin])
      | negInf => exact absurd hx (by simp [Float64Val.IsFin])
      | nan => exact absurd hx (by simp [Float64Val.IsFin])
      | finite xv hxv => exact hxv.1
    have hy_u : IsFloat64Unbounded y.val := by
      cases y with
      | posInf => exact absurd hy (by simp [Float64Val.IsFin])
      | negInf => exact absurd hy (by simp [Float64Val.IsFin])
      | nan => exact absurd hy (by simp [Float64Val.IsFin])
      | finite yv hyv => exact hyv.1
    have hpos : ∀ h : y.val < x.val, 0 < M.rn (x.val - y.val) := by
      intro h
      have hge : (2 : ℝ) ^ (-1074 : ℤ) ≤ x.val - y.val := by
        have := Rnd405Main.abs_sub_ge_eta hx_u hy_u (ne_of_gt h)
        rwa [abs_of_pos (sub_pos.mpr h)] at this
      exact Rnd405Main.rn_pos_of_ge_eta M hge
    have hneg : ∀ h : x.val < y.val, M.rn (x.val - y.val) < 0 := by
      intro h
      have hle : x.val - y.val ≤ -(2 : ℝ) ^ (-1074 : ℤ) := by
        have := Rnd405Main.abs_sub_ge_eta hx_u hy_u (ne_of_lt h)
        rw [abs_of_neg (sub_neg.mpr h)] at this
        linarith
      exact Rnd405Main.rn_neg_of_le_neg_eta M hle
    have hzero : ∀ h : x.val = y.val, M.rn (x.val - y.val) = 0 := by
      intro h
      rw [h, sub_self, Rnd405Main.rn_zero M]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h
      by_contra hlt
      push Not at hlt
      linarith [hneg hlt]
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact (hpos hlt).le
      · rw [hzero heq.symm]
    · intro h
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · linarith [hneg hlt]
      · linarith [hzero heq]
    · exact hpos
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hneg hlt]
      · linarith [hpos hgt]
    · exact hzero
  · intro M dec x hRT hx hlo
    have hx_u : IsFloat64Unbounded x.val := by
      cases x with
      | posInf => exact absurd hx (by simp [Float64Val.IsFin])
      | negInf => exact absurd hx (by simp [Float64Val.IsFin])
      | nan => exact absurd hx (by simp [Float64Val.IsFin])
      | finite xv hxv => exact hxv.1
    exact Rnd405Main.rn_repr_bound M hx_u (hRT x hx) hlo

end NSOrbit
