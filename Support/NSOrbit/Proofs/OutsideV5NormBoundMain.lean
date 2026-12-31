import Mathlib
import NSOrbit.Statements.OutsideFactsV5

open scoped ENNReal

namespace NSOrbit.OutsideV5NormBoundMain

lemma u_pos : 0 < u := by
  unfold u
  positivity

lemma u_lt_one : u < 1 := by
  unfold u
  norm_num

lemma isFloat64Unbounded_zero : IsFloat64Unbounded 0 :=
  ⟨0, 0, by norm_num, by omega, by simp⟩

lemma rn_exact_of_mem (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) :
    M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

lemma rn_zero (M : ArithModel) : M.rn 0 = 0 :=
  rn_exact_of_mem M isFloat64Unbounded_zero

lemma rn_nonneg (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ M.rn x := by
  by_contra h
  push Not at h
  have h1 := M.rn_nearest x 0 isFloat64Unbounded_zero
  rw [zero_sub, abs_neg, abs_of_nonneg hx, abs_of_neg (by linarith)] at h1
  linarith

lemma rn_rel_err_of_ge (M : ArithModel) {x : ℝ}
    (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) : |M.rn x - x| ≤ u * |x| := by
  set a : ℝ := |x|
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
    exact mul_le_mul_of_nonneg_left h2_lo (le_of_lt u_pos)
  have hdiff_a : |(m : ℝ) * (2 : ℝ) ^ e - a| ≤ u * a := by
    have hsub : (m : ℝ) * (2 : ℝ) ^ e - a = ((m : ℝ) - t) * (2 : ℝ) ^ e := by
      dsimp only [t]; field_simp [ne_of_gt hpe_pos]
    rw [hsub, abs_mul, abs_of_pos hpe_pos]
    have hmt : |(m : ℝ) - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact le_trans (mul_le_mul_of_nonneg_right hmt (le_of_lt hpe_pos)) hhalf
  have hm_nonneg : 0 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (52 : ℤ)]
    exact_mod_cast le_of_lt this
  have hfa : IsFloat64Unbounded ((m : ℝ) * (2 : ℝ) ^ e) := by
    by_cases htop : m < (2 : ℤ) ^ 53
    · refine ⟨m, e, ?_, he_ge, rfl⟩
      rw [abs_of_nonneg hm_nonneg]
      omega
    · push Not at htop
      have hm_eq : m = (2 : ℤ) ^ 53 := by
        have hlt : (m : ℝ) < (2 : ℝ) ^ (53 : ℤ) + 1 / 2 := by linarith
        have hlt' : (m : ℝ) < ((2 : ℤ) ^ 53 + 1 : ℤ) := by
          push_cast; linarith
        have hlt_z : m < (2 : ℤ) ^ 53 + 1 := by exact_mod_cast hlt'
        omega
      refine ⟨(2 : ℤ) ^ 52, e + 1, ?_, by omega, ?_⟩
      · norm_num
      · rw [hm_eq, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        push_cast; ring
  rcases le_or_gt 0 x with hx_nn | hx_neg
  · have ha_eq : a = x := abs_of_nonneg hx_nn
    have h1 := M.rn_nearest x ((m : ℝ) * (2 : ℝ) ^ e) hfa
    rw [← ha_eq]
    exact le_trans (by rwa [← ha_eq] at h1) hdiff_a
  · have ha_eq : a = -x := abs_of_neg hx_neg
    have hfn : IsFloat64Unbounded (-(m : ℝ) * (2 : ℝ) ^ e) := by
      rcases hfa with ⟨m', e', hm', he', hval⟩
      refine ⟨-m', e', by simpa using hm', he', ?_⟩
      push_cast; linarith
    have h1 := M.rn_nearest x (-(m : ℝ) * (2 : ℝ) ^ e) hfn
    have h2 : |-(m : ℝ) * (2 : ℝ) ^ e - x| = |(m : ℝ) * (2 : ℝ) ^ e - a| := by
      rw [ha_eq, ← abs_neg]
      congr 1; ring
    rw [h2] at h1
    exact le_trans h1 hdiff_a

lemma rn_bounds_of_ge_or_zero (M : ArithModel) {x : ℝ} (hx_nn : 0 ≤ x)
    (hx : x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    (1 - u) * x ≤ M.rn x ∧ M.rn x ≤ (1 + u) * x := by
  have herr : |M.rn x - x| ≤ u * x := by
    rcases hx with rfl | hge
    · simp [rn_zero]
    · have := rn_rel_err_of_ge M (by rwa [abs_of_nonneg hx_nn])
      rwa [abs_of_nonneg hx_nn] at this
  have h := abs_le.mp herr
  constructor <;> linarith

lemma isFloat64Unbounded_int_mul_eta (x : ℝ) (hx : IsFloat64Unbounded x) :
    ∃ k : ℤ, x = (k : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
  rcases hx with ⟨m, e, _hm, he, rfl⟩
  refine ⟨m * (2 : ℤ) ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [mul_assoc]
  congr 1
  have hnat : ((e + 1074).toNat : ℤ) = e + 1074 := Int.toNat_of_nonneg (by omega)
  rw [← zpow_natCast (2 : ℝ) (e + 1074).toNat, hnat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

lemma rn_add_exact_of_lt_normal (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (hlt : |a + b| < (2 : ℝ) ^ (-1022 : ℤ)) :
    M.rn (a + b) = a + b := by
  rcases isFloat64Unbounded_int_mul_eta a ha with ⟨ka, hka⟩
  rcases isFloat64Unbounded_int_mul_eta b hb with ⟨kb, hkb⟩
  have hsum : a + b = ((ka + kb : ℤ) : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [hka, hkb]; push_cast; ring
  have hmem : IsFloat64Unbounded (a + b) := by
    refine ⟨ka + kb, -1074, ?_, le_rfl, hsum⟩
    have hpe : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
    have h1 : |((ka + kb : ℤ) : ℝ)| * (2 : ℝ) ^ (-1074 : ℤ) < (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [← abs_of_pos hpe, ← abs_mul, ← hsum]
      exact hlt
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h2] at h1
    have h3 : |((ka + kb : ℤ) : ℝ)| < (2 : ℝ) ^ (52 : ℤ) := lt_of_mul_lt_mul_right h1 (le_of_lt hpe)
    have h4 : |((ka + kb : ℤ) : ℝ)| < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by
      calc |((ka + kb : ℤ) : ℝ)| < (2 : ℝ) ^ (52 : ℤ) := h3
        _ < (2 : ℝ) ^ (53 : ℤ) := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
        _ = (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by norm_num
    have h5 : |ka + kb| < (2 : ℤ) ^ 53 := by exact_mod_cast h4
    omega
  exact rn_exact_of_mem M hmem

lemma roundRNVal_eq_finite_iff (M : ArithModel) (x y : ℝ) (hy : IsFloat64 y) :
    roundRNVal M.rn M.rn_mem x = .finite y hy ↔ y = M.rn x ∧ |M.rn x| ≤ omegaMax := by
  unfold roundRNVal
  constructor
  · intro h
    by_cases hle : |M.rn x| ≤ omegaMax
    · rw [dif_pos hle] at h
      cases h
      exact ⟨rfl, hle⟩
    · rw [dif_neg hle] at h
      split_ifs at h
  · rintro ⟨rfl, hle⟩
    rw [dif_pos hle]

lemma one_sub_u_nonneg : 0 ≤ 1 - u := by linarith [u_lt_one]

lemma one_add_u_ge_one : 1 ≤ 1 + u := by linarith [u_pos]

lemma one_sub_u_le_one : 1 - u ≤ 1 := by linarith [u_pos]

lemma dotTree_evalRN_fin_bounds (M : ArithModel) :
    ∀ (t : DotTree) (s : ℝ) (hs : IsFloat64 s),
      (∀ p ∈ OutsideFactsV2.leafPairs t,
        p.1 = p.2 ∧ (p.1.val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |p.1.val|)) →
      t.evalRN M = .finite s hs →
      t.AllFin M ∧
      0 ≤ t.evalExact ∧
      (t.evalExact = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ t.evalExact) ∧
      0 ≤ s ∧
      (1 - u) ^ t.leaves * t.evalExact ≤ s ∧
      s ≤ (1 + u) ^ t.leaves * t.evalExact
  | .prod a b, s, hs, hp, heq => by
      have hab := hp (a, b) (by simp [OutsideFactsV2.leafPairs])
      have ha_eq_b : a = b := hab.1
      have hlo_a : a.val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |a.val| := hab.2
      subst ha_eq_b
      simp only [DotTree.evalRN, M.mul_rn_eq] at heq
      cases a with
      | finite x hx =>
        simp only [ieeeMul] at heq
        have hs_eq : s = M.rn (x * x) :=
          ((roundRNVal_eq_finite_iff M (x * x) s hs).mp heq).1
        have hxx_nn : 0 ≤ x * x := mul_self_nonneg x
        have hxx_lo : x * x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x * x := by
          rcases hlo_a with h0 | hge
          · left; simp [Float64Val.val] at h0; simp [h0]
          · right
            have hge' : (2 : ℝ) ^ (-511 : ℤ) ≤ |x| := hge
            have hsq : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 ≤ |x| ^ 2 :=
              pow_le_pow_left₀ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hge' 2
            have hp2 : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 = (2 : ℝ) ^ (-1022 : ℤ) := by
              rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            rw [hp2, sq_abs, sq] at hsq
            exact hsq
        have hb := rn_bounds_of_ge_or_zero M hxx_nn hxx_lo
        refine ⟨?_, hxx_nn, hxx_lo, ?_, ?_, ?_⟩
        · refine ⟨?_, trivial, trivial⟩
          change (M.mul_rn (.finite x hx) (.finite x hx)).IsFin
          rw [M.mul_rn_eq]; simp only [ieeeMul]; rw [heq]; trivial
        · rw [hs_eq]; exact rn_nonneg M hxx_nn
        · simp only [DotTree.leaves, DotTree.evalExact, Float64Val.val, pow_one, hs_eq]
          exact hb.1
        · simp only [DotTree.leaves, DotTree.evalExact, Float64Val.val, pow_one, hs_eq]
          exact hb.2
      | posInf => simp only [ieeeMul] at heq; cases heq
      | negInf => simp only [ieeeMul] at heq; cases heq
      | nan => simp only [ieeeMul] at heq; cases heq
  | .add t₁ t₂, s, hs, hp, heq => by
      have hp₁ : ∀ p ∈ OutsideFactsV2.leafPairs t₁,
          p.1 = p.2 ∧ (p.1.val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |p.1.val|) :=
        fun p h => hp p (List.mem_append_left _ h)
      have hp₂ : ∀ p ∈ OutsideFactsV2.leafPairs t₂,
          p.1 = p.2 ∧ (p.1.val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |p.1.val|) :=
        fun p h => hp p (List.mem_append_right _ h)
      simp only [DotTree.evalRN, M.add_rn_eq] at heq
      cases h1 : t₁.evalRN M with
      | finite s₁ hs₁ =>
        cases h2 : t₂.evalRN M with
        | finite s₂ hs₂ =>
          rw [h1, h2] at heq
          simp only [ieeeAdd] at heq
          have hs_eq : s = M.rn (s₁ + s₂) :=
            ((roundRNVal_eq_finite_iff M (s₁ + s₂) s hs).mp heq).1
          have ih₁ := dotTree_evalRN_fin_bounds M t₁ s₁ hs₁ hp₁ h1
          have ih₂ := dotTree_evalRN_fin_bounds M t₂ s₂ hs₂ hp₂ h2
          rcases ih₁ with ⟨hfin₁, hw₁_nn, hw₁_lo, hs₁_nn, hlo₁, hhi₁⟩
          rcases ih₂ with ⟨hfin₂, hw₂_nn, hw₂_lo, hs₂_nn, hlo₂, hhi₂⟩
          have hw_nn : 0 ≤ t₁.evalExact + t₂.evalExact := add_nonneg hw₁_nn hw₂_nn
          have hw_lo : t₁.evalExact + t₂.evalExact = 0 ∨
              (2 : ℝ) ^ (-1022 : ℤ) ≤ t₁.evalExact + t₂.evalExact := by
            rcases hw₁_lo with h0₁ | hge₁
            · rcases hw₂_lo with h0₂ | hge₂
              · left; linarith
              · right; linarith
            · right; linarith
          have hround : (1 - u) * (s₁ + s₂) ≤ M.rn (s₁ + s₂) ∧
              M.rn (s₁ + s₂) ≤ (1 + u) * (s₁ + s₂) := by
            by_cases hlt : s₁ + s₂ < (2 : ℝ) ^ (-1022 : ℤ)
            · have hex := rn_add_exact_of_lt_normal M hs₁.1 hs₂.1
                (by rwa [abs_of_nonneg (add_nonneg hs₁_nn hs₂_nn)])
              rw [hex]
              have hnn := add_nonneg hs₁_nn hs₂_nn
              constructor <;> nlinarith [u_pos]
            · push Not at hlt
              exact rn_bounds_of_ge_or_zero M (add_nonneg hs₁_nn hs₂_nn) (Or.inr hlt)
          have hleaves_pos : ∀ t : DotTree, 1 ≤ t.leaves := by
            intro t; induction t with
            | prod _ _ => exact le_rfl
            | add a b iha ihb => simp only [DotTree.leaves]; omega
            | fma _ _ a iha => simp only [DotTree.leaves]; omega
          have hn₁ : 1 ≤ t₁.leaves := hleaves_pos t₁
          have hn₂ : 1 ≤ t₂.leaves := hleaves_pos t₂
          have hpow_lo₁ : (1 - u) ^ (t₁.leaves + t₂.leaves) ≤ (1 - u) * (1 - u) ^ t₁.leaves := by
            rw [← pow_succ']
            exact pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one (by omega)
          have hpow_lo₂ : (1 - u) ^ (t₁.leaves + t₂.leaves) ≤ (1 - u) * (1 - u) ^ t₂.leaves := by
            rw [← pow_succ']
            exact pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one (by omega)
          have hpow_hi₁ : (1 + u) * (1 + u) ^ t₁.leaves ≤ (1 + u) ^ (t₁.leaves + t₂.leaves) := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ one_add_u_ge_one (by omega)
          have hpow_hi₂ : (1 + u) * (1 + u) ^ t₂.leaves ≤ (1 + u) ^ (t₁.leaves + t₂.leaves) := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ one_add_u_ge_one (by omega)
          refine ⟨?_, hw_nn, hw_lo, ?_, ?_, ?_⟩
          · refine ⟨?_, hfin₁, hfin₂⟩
            change (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).IsFin
            rw [M.add_rn_eq, h1, h2]; simp only [ieeeAdd]; rw [heq]; trivial
          · rw [hs_eq]; exact rn_nonneg M (add_nonneg hs₁_nn hs₂_nn)
          · simp only [DotTree.leaves, DotTree.evalExact, hs_eq]
            calc (1 - u) ^ (t₁.leaves + t₂.leaves) * (t₁.evalExact + t₂.evalExact)
                = (1 - u) ^ (t₁.leaves + t₂.leaves) * t₁.evalExact +
                  (1 - u) ^ (t₁.leaves + t₂.leaves) * t₂.evalExact := mul_add _ _ _
              _ ≤ (1 - u) * (1 - u) ^ t₁.leaves * t₁.evalExact +
                  (1 - u) * (1 - u) ^ t₂.leaves * t₂.evalExact :=
                  add_le_add (mul_le_mul_of_nonneg_right hpow_lo₁ hw₁_nn)
                             (mul_le_mul_of_nonneg_right hpow_lo₂ hw₂_nn)
              _ = (1 - u) * ((1 - u) ^ t₁.leaves * t₁.evalExact +
                  (1 - u) ^ t₂.leaves * t₂.evalExact) := by ring
              _ ≤ (1 - u) * (s₁ + s₂) :=
                  mul_le_mul_of_nonneg_left (add_le_add hlo₁ hlo₂) one_sub_u_nonneg
              _ ≤ M.rn (s₁ + s₂) := hround.1
          · simp only [DotTree.leaves, DotTree.evalExact, hs_eq]
            calc M.rn (s₁ + s₂)
                ≤ (1 + u) * (s₁ + s₂) := hround.2
              _ ≤ (1 + u) * ((1 + u) ^ t₁.leaves * t₁.evalExact +
                  (1 + u) ^ t₂.leaves * t₂.evalExact) :=
                  mul_le_mul_of_nonneg_left (add_le_add hhi₁ hhi₂) (by linarith [u_pos])
              _ = (1 + u) * (1 + u) ^ t₁.leaves * t₁.evalExact +
                  (1 + u) * (1 + u) ^ t₂.leaves * t₂.evalExact := by ring
              _ ≤ (1 + u) ^ (t₁.leaves + t₂.leaves) * t₁.evalExact +
                  (1 + u) ^ (t₁.leaves + t₂.leaves) * t₂.evalExact :=
                  add_le_add (mul_le_mul_of_nonneg_right hpow_hi₁ hw₁_nn)
                             (mul_le_mul_of_nonneg_right hpow_hi₂ hw₂_nn)
              _ = (1 + u) ^ (t₁.leaves + t₂.leaves) * (t₁.evalExact + t₂.evalExact) := by ring
        | posInf => rw [h1, h2] at heq; simp [ieeeAdd] at heq
        | negInf => rw [h1, h2] at heq; simp [ieeeAdd] at heq
        | nan => rw [h1, h2] at heq; simp [ieeeAdd] at heq
      | posInf =>
        cases h2 : t₂.evalRN M <;> (rw [h1, h2] at heq; simp [ieeeAdd] at heq)
      | negInf =>
        cases h2 : t₂.evalRN M <;> (rw [h1, h2] at heq; simp [ieeeAdd] at heq)
      | nan =>
        cases h2 : t₂.evalRN M <;> (rw [h1, h2] at heq; simp [ieeeAdd] at heq)
  | .fma a b t', s, hs, hp, heq => by
      have hab := hp (a, b) (by simp [OutsideFactsV2.leafPairs])
      have ha_eq_b : a = b := hab.1
      have hlo_a : a.val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |a.val| := hab.2
      have hp' : ∀ p ∈ OutsideFactsV2.leafPairs t',
          p.1 = p.2 ∧ (p.1.val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |p.1.val|) :=
        fun p h => hp p (List.mem_cons_of_mem _ h)
      subst ha_eq_b
      simp only [DotTree.evalRN, M.fma_rn_eq] at heq
      cases a with
      | finite x hx =>
        cases h' : t'.evalRN M with
        | finite s' hs' =>
          rw [h'] at heq
          simp only [ieeeFma] at heq
          have hs_eq : s = M.rn (x * x + s') :=
            ((roundRNVal_eq_finite_iff M (x * x + s') s hs).mp heq).1
          have ih := dotTree_evalRN_fin_bounds M t' s' hs' hp' h'
          rcases ih with ⟨hfin', hw'_nn, hw'_lo, hs'_nn, hlo', hhi'⟩
          have hxx_nn : 0 ≤ x * x := mul_self_nonneg x
          have hxx_lo : x * x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x * x := by
            rcases hlo_a with h0 | hge
            · left; simp [Float64Val.val] at h0; simp [h0]
            · right
              have hsq : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 ≤ |x| ^ 2 :=
                pow_le_pow_left₀ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hge 2
              have hp2 : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 = (2 : ℝ) ^ (-1022 : ℤ) := by
                rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
              rw [hp2, sq_abs, sq] at hsq
              exact hsq
          have hw_nn : 0 ≤ x * x + t'.evalExact := add_nonneg hxx_nn hw'_nn
          have hw_lo : x * x + t'.evalExact = 0 ∨
              (2 : ℝ) ^ (-1022 : ℤ) ≤ x * x + t'.evalExact := by
            rcases hxx_lo with h0 | hge
            · rcases hw'_lo with h0' | hge'
              · left; linarith
              · right; linarith
            · right; linarith
          have hround : (1 - u) * (x * x + s') ≤ M.rn (x * x + s') ∧
              M.rn (x * x + s') ≤ (1 + u) * (x * x + s') := by
            rcases hxx_lo with h0 | hge
            · rw [h0, zero_add, rn_exact_of_mem M hs'.1]
              constructor <;> nlinarith [u_pos]
            · exact rn_bounds_of_ge_or_zero M (add_nonneg hxx_nn hs'_nn)
                (Or.inr (by linarith))
          have hpow_lo_xx : (1 - u) ^ t'.leaves ≤ 1 :=
            pow_le_one₀ one_sub_u_nonneg one_sub_u_le_one
          have hpow_hi_xx : 1 ≤ (1 + u) ^ t'.leaves :=
            one_le_pow₀ one_add_u_ge_one
          refine ⟨?_, hw_nn, hw_lo, ?_, ?_, ?_⟩
          · refine ⟨?_, trivial, trivial, hfin'⟩
            change (M.fma_rn (.finite x hx) (.finite x hx) (t'.evalRN M)).IsFin
            rw [M.fma_rn_eq, h']; simp only [ieeeFma]; rw [heq]; trivial
          · rw [hs_eq]; exact rn_nonneg M (add_nonneg hxx_nn hs'_nn)
          · simp only [DotTree.leaves, DotTree.evalExact, Float64Val.val, hs_eq, pow_succ']
            calc (1 - u) * (1 - u) ^ t'.leaves * (x * x + t'.evalExact)
                = (1 - u) * ((1 - u) ^ t'.leaves * (x * x) +
                  (1 - u) ^ t'.leaves * t'.evalExact) := by ring
              _ ≤ (1 - u) * (1 * (x * x) + s') :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add (mul_le_mul_of_nonneg_right hpow_lo_xx hxx_nn) hlo')
                    one_sub_u_nonneg
              _ = (1 - u) * (x * x + s') := by ring
              _ ≤ M.rn (x * x + s') := hround.1
          · simp only [DotTree.leaves, DotTree.evalExact, Float64Val.val, hs_eq, pow_succ']
            calc M.rn (x * x + s')
                ≤ (1 + u) * (x * x + s') := hround.2
              _ ≤ (1 + u) * (1 * (x * x) + (1 + u) ^ t'.leaves * t'.evalExact) := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hhi') (by linarith [u_pos])
              _ ≤ (1 + u) * ((1 + u) ^ t'.leaves * (x * x) +
                  (1 + u) ^ t'.leaves * t'.evalExact) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add (mul_le_mul_of_nonneg_right hpow_hi_xx hxx_nn) le_rfl)
                    (by linarith [u_pos])
              _ = (1 + u) * (1 + u) ^ t'.leaves * (x * x + t'.evalExact) := by ring
        | posInf => rw [h'] at heq; simp [ieeeFma] at heq
        | negInf => rw [h'] at heq; simp [ieeeFma] at heq
        | nan => rw [h'] at heq; simp [ieeeFma] at heq
      | posInf =>
        cases h' : t'.evalRN M <;> (rw [h'] at heq; simp [ieeeFma, ieeeAdd, ieeeMul] at heq)
      | negInf =>
        cases h' : t'.evalRN M <;> (rw [h'] at heq; simp [ieeeFma, ieeeAdd, ieeeMul] at heq)
      | nan =>
        cases h' : t'.evalRN M <;> (rw [h'] at heq; simp [ieeeFma] at heq)

lemma dotTree_leaves_pos : ∀ t : DotTree, 1 ≤ t.leaves
  | .prod _ _ => le_rfl
  | .add a b => by simp only [DotTree.leaves]; have := dotTree_leaves_pos a; omega
  | .fma _ _ a => by simp only [DotTree.leaves]; have := dotTree_leaves_pos a; omega

lemma one_add_u_le_exp_u : 1 + u ≤ Real.exp u := by
  simpa [add_comm] using Real.add_one_le_exp u

lemma two_mul_2e8_mul_2p960_le_omegaMax :
    2 * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) ≤ omegaMax := by
  unfold omegaMax
  have hpow : (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) =
      ((2 : ℝ) ^ (64 : ℤ) - (2 : ℝ) ^ (11 : ℤ)) * (2 : ℝ) ^ (960 : ℤ) := by
    rw [sub_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

lemma pow_one_add_u_le {N : ℕ} (hN : N < 2 * 10 ^ 8) :
    (1 + u) ^ ((N : ℝ) / 2 + 1) ≤ 1 + ((N : ℝ) / 2 + 2) * u := by
  set k : ℝ := (N : ℝ) / 2 + 1
  set t : ℝ := k * u
  have hu_nn : 0 ≤ u := le_of_lt u_pos
  have hk_nn : 0 ≤ k := by dsimp only [k]; positivity
  have ht_nn : 0 ≤ t := mul_nonneg hk_nn hu_nn
  have hk_le : k ≤ (10 ^ 8 : ℝ) + 1 := by
    have hN_r : (N : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by exact_mod_cast le_of_lt hN
    dsimp only [k]; linarith
  have ht_le_one : t ≤ 1 := by
    dsimp only [t]
    calc k * u ≤ ((10 ^ 8 : ℝ) + 1) * u := mul_le_mul_of_nonneg_right hk_le (le_of_lt u_pos)
      _ ≤ 1 := by unfold u; norm_num
  have ht_sq_le : t ^ 2 / 2 + t ^ 3 ≤ u := by
    have ht_bound : t ≤ ((10 ^ 8 : ℝ) + 1) * u := mul_le_mul_of_nonneg_right hk_le (le_of_lt u_pos)
    have h1 : t ^ 2 / 2 + t ^ 3 ≤
        (((10 ^ 8 : ℝ) + 1) * u) ^ 2 / 2 + (((10 ^ 8 : ℝ) + 1) * u) ^ 3 :=
      add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht_nn ht_bound 2) (by norm_num))
                 (pow_le_pow_left₀ ht_nn ht_bound 3)
    have h2 : (((10 ^ 8 : ℝ) + 1) * u) ^ 2 / 2 + (((10 ^ 8 : ℝ) + 1) * u) ^ 3 ≤ u := by
      unfold u; norm_num
    exact le_trans h1 h2
  have hexp_bound : Real.exp t ≤ 1 + t + t ^ 2 / 2 + t ^ 3 := by
    have h := Real.exp_bound (x := t) (n := 3) (by rw [abs_of_nonneg ht_nn]; exact ht_le_one)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, div_one] at h
    have h' : Real.exp t - (1 + t + t ^ 2 / 2) ≤
        |t| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ))) := by
      exact le_trans (le_abs_self _) h
    rw [abs_of_nonneg ht_nn] at h'
    norm_num [Nat.factorial] at h'
    nlinarith [pow_nonneg ht_nn 3]
  have h1 : (1 + u) ^ k ≤ Real.exp t := by
    calc (1 + u) ^ k ≤ (Real.exp u) ^ k :=
          Real.rpow_le_rpow (by linarith [u_pos]) one_add_u_le_exp_u hk_nn
      _ = Real.exp (u * k) := (Real.exp_mul u k).symm
      _ = Real.exp t := by dsimp only [t]; ring_nf
  have h2 : 1 + t + u = 1 + ((N : ℝ) / 2 + 2) * u := by dsimp only [t, k]; ring
  linarith

lemma pow_one_sub_u_ge {N : ℕ} :
    1 - ((N : ℝ) / 2 + 2) * u ≤ (1 - u) ^ ((N : ℝ) / 2 + 1) := by
  set n : ℕ := (N + 1) / 2 + 1
  have hn_ge : (N : ℝ) / 2 + 1 ≤ (n : ℝ) := by
    have : N + 1 ≤ 2 * ((N + 1) / 2) + 1 := by omega
    have h_r : (N : ℝ) + 1 ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    dsimp only [n]; push_cast; linarith
  have hn_le : (n : ℝ) ≤ (N : ℝ) / 2 + 2 := by
    have : 2 * ((N + 1) / 2) ≤ N + 1 := by omega
    have h_r : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast this
    dsimp only [n]; push_cast; linarith
  have hbern : 1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
    have h := one_add_mul_le_pow (a := -u) (by linarith [u_lt_one] : (-2 : ℝ) ≤ -u) n
    rw [show 1 + (-u) = 1 - u by ring] at h
    linarith
  have hpow : (1 - u) ^ n ≤ (1 - u) ^ ((N : ℝ) / 2 + 1) := by
    rw [← Real.rpow_natCast (1 - u) n]
    exact Real.rpow_le_rpow_of_exponent_ge (by linarith [u_lt_one]) one_sub_u_le_one hn_ge
  nlinarith [u_pos]

lemma dotTree_leaves_eq_length (t : DotTree) :
    t.leaves = (OutsideFactsV2.leafPairs t).length := by
  induction t with
  | prod _ _ => simp [DotTree.leaves, OutsideFactsV2.leafPairs]
  | add t₁ t₂ ih₁ ih₂ => simp [DotTree.leaves, OutsideFactsV2.leafPairs, ih₁, ih₂]
  | fma _ _ t ih => simp [DotTree.leaves, OutsideFactsV2.leafPairs, ih, add_comm]

lemma dotTree_evalExact_eq_sum (t : DotTree) :
    t.evalExact = ((OutsideFactsV2.leafPairs t).map fun p => p.1.val * p.2.val).sum := by
  induction t with
  | prod a b => simp [DotTree.evalExact, OutsideFactsV2.leafPairs]
  | add t₁ t₂ ih₁ ih₂ => simp [DotTree.evalExact, OutsideFactsV2.leafPairs, ih₁, ih₂]
  | fma a b t ih => simp [DotTree.evalExact, OutsideFactsV2.leafPairs, ih]

lemma vectorNorm_relErr_of_isFin
    (M : ArithModel) (L : ArithLibsV5) (site N : ℕ) (xs : Fin N → Float64Val)
    (hOut : OutsideFactsV5 M L) (hN : N < 2 * 10 ^ 8)
    (hlo : ∀ i, (xs i).val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |(xs i).val|)
    {r : ℝ} {hr : IsFloat64 r} (hr_eq : L.vectorNorm site xs = .finite r hr) :
    OutsideFactsV2.RelErrBound ((N : ℝ) / 2 + 2)
      (Real.sqrt (∑ i : Fin N, (xs i).val ^ 2)) r := by
  have hvn := hOut.out6_torch_numpy.2.2.2.2.2.2.2 site N xs
  unfold OutsideFactsV5.IsVectorNormResult at hvn
  by_cases hNpos : 0 < N
  · rw [dif_pos hNpos] at hvn
    rcases hvn with ⟨s, hmat, hr_sqrt⟩
    rcases hmat with ⟨t, hperm, rfl⟩
    rw [hr_eq, M.sqrt_rn_eq] at hr_sqrt
    cases hs_eq : t.evalRN M with
    | finite sv hsv =>
      rw [hs_eq] at hr_sqrt
      dsimp only at hr_sqrt
      by_cases hsv_nn : 0 ≤ sv
      · rw [if_pos hsv_nn] at hr_sqrt
        have hr_rn : r = M.rn (Real.sqrt sv) :=
          ((roundRNVal_eq_finite_iff M (Real.sqrt sv) r hr).mp hr_sqrt.symm).1
        have hp_ok : ∀ p ∈ OutsideFactsV2.leafPairs t,
            p.1 = p.2 ∧ (p.1.val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |p.1.val|) := by
          intro p hp
          have hmem : p ∈ List.ofFn (fun i : Fin N => (xs i, xs i)) := hperm.subset hp
          rcases List.mem_ofFn.mp hmem with ⟨i, rfl⟩
          exact ⟨rfl, hlo i⟩
        have htree := dotTree_evalRN_fin_bounds M t sv hsv hp_ok hs_eq
        rcases htree with ⟨_hfin, _hS_nn, hS_lo, _hsv_nn', hlo_sv, hhi_sv⟩
        have hlen : t.leaves = N := by
          rw [dotTree_leaves_eq_length, hperm.length_eq, List.length_ofFn]
        have hS_eq : t.evalExact = ∑ i : Fin N, (xs i).val ^ 2 := by
          rw [dotTree_evalExact_eq_sum]
          have := (hperm.map (fun p : Float64Val × Float64Val => p.1.val * p.2.val)).sum_eq
          rw [this, List.map_ofFn, List.sum_ofFn]
          simp [sq]
        rw [hlen, hS_eq] at hlo_sv hhi_sv
        rw [hS_eq] at hS_lo
        set S : ℝ := ∑ i : Fin N, (xs i).val ^ 2
        have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hsqrtS_nn : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
        refine ⟨?_, ?_, ?_⟩
        · intro hzero
          have hS0 : S = 0 := by
            have := congrArg (fun x => x ^ 2) hzero
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              Real.sq_sqrt hS_nonneg] at this
            exact this
          have hsv0 : sv = 0 := by rw [hS0, mul_zero] at hlo_sv hhi_sv; linarith
          rw [hr_rn, hsv0, Real.sqrt_zero, rn_zero]
        · intro _hlo_ex _hhi_ex
          have hS_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ S := by
            rcases hS_lo with h0 | hge
            · exfalso
              have hsq0 : Real.sqrt S = 0 := by rw [h0, Real.sqrt_zero]
              rw [hsq0, abs_zero] at _hlo_ex
              linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)]
            · exact hge
          have h1subNu : (1 / 2 : ℝ) ≤ (1 - u) ^ N := by
            have hbern := one_add_mul_le_pow (a := -u) (by linarith [u_lt_one] : (-2 : ℝ) ≤ -u) N
            rw [show 1 + (-u) = 1 - u by ring] at hbern
            have hNu : (N : ℝ) * u ≤ 1 / 2 := by
              have hN_r : (N : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by exact_mod_cast le_of_lt hN
              calc (N : ℝ) * u ≤ (2 * 10 ^ 8 : ℝ) * u :=
                    mul_le_mul_of_nonneg_right hN_r (le_of_lt u_pos)
                _ ≤ 1 / 2 := by unfold u; norm_num
            linarith
          have hsv_ge : (2 : ℝ) ^ (-1023 : ℤ) ≤ sv := by
            calc (2 : ℝ) ^ (-1023 : ℤ)
                = (1 / 2 : ℝ) * (2 : ℝ) ^ (-1022 : ℤ) := by
                    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
                      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
              _ ≤ (1 - u) ^ N * S :=
                  mul_le_mul h1subNu hS_ge (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
                    (pow_nonneg one_sub_u_nonneg N)
              _ ≤ sv := hlo_sv
          have hsqrtsv_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt sv := by
            have h1 : (2 : ℝ) ^ (-2044 : ℤ) ≤ sv :=
              le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)) hsv_ge
            have h2 : Real.sqrt ((2 : ℝ) ^ (-2044 : ℤ)) = (2 : ℝ) ^ (-1022 : ℤ) := by
              rw [show (2 : ℝ) ^ (-2044 : ℤ) = ((2 : ℝ) ^ (-1022 : ℤ)) ^ 2 by
                rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
              exact Real.sqrt_sq (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
            rw [← h2]
            exact Real.sqrt_le_sqrt h1
          have hr_b := rn_bounds_of_ge_or_zero M (Real.sqrt_nonneg sv) (Or.inr hsqrtsv_ge)
          have hsqrt_lo : (1 - u) ^ ((N : ℝ) / 2) * Real.sqrt S ≤ Real.sqrt sv := by
            have h := Real.sqrt_le_sqrt hlo_sv
            rw [Real.sqrt_mul (pow_nonneg one_sub_u_nonneg N)] at h
            have hp : Real.sqrt ((1 - u) ^ N) = (1 - u) ^ ((N : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - u) N,
                ← Real.rpow_mul one_sub_u_nonneg]
              ring_nf
            rwa [hp] at h
          have hsqrt_hi : Real.sqrt sv ≤ (1 + u) ^ ((N : ℝ) / 2) * Real.sqrt S := by
            have h := Real.sqrt_le_sqrt hhi_sv
            rw [Real.sqrt_mul (pow_nonneg (by linarith [u_pos]) N)] at h
            have hp : Real.sqrt ((1 + u) ^ N) = (1 + u) ^ ((N : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 + u) N,
                ← Real.rpow_mul (by linarith [u_pos])]
              ring_nf
            rwa [hp] at h
          have hr_lo : (1 - u) ^ ((N : ℝ) / 2 + 1) * Real.sqrt S ≤ r := by
            rw [hr_rn]
            calc (1 - u) ^ ((N : ℝ) / 2 + 1) * Real.sqrt S
                = (1 - u) * ((1 - u) ^ ((N : ℝ) / 2) * Real.sqrt S) := by
                    rw [Real.rpow_add_one (by linarith [u_lt_one] : 1 - u ≠ 0)]; ring
              _ ≤ (1 - u) * Real.sqrt sv := mul_le_mul_of_nonneg_left hsqrt_lo one_sub_u_nonneg
              _ ≤ M.rn (Real.sqrt sv) := hr_b.1
          have hr_hi : r ≤ (1 + u) ^ ((N : ℝ) / 2 + 1) * Real.sqrt S := by
            rw [hr_rn]
            calc M.rn (Real.sqrt sv)
                ≤ (1 + u) * Real.sqrt sv := hr_b.2
              _ ≤ (1 + u) * ((1 + u) ^ ((N : ℝ) / 2) * Real.sqrt S) :=
                  mul_le_mul_of_nonneg_left hsqrt_hi (by linarith [u_pos])
              _ = (1 + u) ^ ((N : ℝ) / 2 + 1) * Real.sqrt S := by
                    rw [Real.rpow_add_one (by linarith [u_pos] : 1 + u ≠ 0)]; ring
          have hub := pow_one_add_u_le hN
          have hlb := pow_one_sub_u_ge (N := N)
          rw [abs_of_nonneg hsqrtS_nn]
          refine abs_le.mpr ⟨?_, ?_⟩
          · nlinarith
          · nlinarith
        · intro hpos hlt
          exfalso
          rcases hS_lo with h0 | hge
          · rw [h0, Real.sqrt_zero, abs_zero] at hpos; linarith
          · have h1 : (2 : ℝ) ^ (-511 : ℤ) ≤ Real.sqrt S := by
              rw [show (2 : ℝ) ^ (-511 : ℤ) = Real.sqrt ((2 : ℝ) ^ (-1022 : ℤ)) by
                rw [show (2 : ℝ) ^ (-1022 : ℤ) = ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 by
                  rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
                exact (Real.sqrt_sq (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)).symm]
              exact Real.sqrt_le_sqrt hge
            rw [abs_of_nonneg hsqrtS_nn] at hlt
            have : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (-511 : ℤ) :=
              zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)
            linarith
      · rw [if_neg hsv_nn] at hr_sqrt; cases hr_sqrt
    | posInf => rw [hs_eq] at hr_sqrt; cases hr_sqrt
    | negInf => rw [hs_eq] at hr_sqrt; cases hr_sqrt
    | nan => rw [hs_eq] at hr_sqrt; cases hr_sqrt
  · have hN0 : N = 0 := by omega
    subst hN0
    rw [dif_neg (Nat.lt_irrefl 0)] at hvn
    rw [hvn] at hr_eq
    change Float64Val.finite 0 _ = .finite r hr at hr_eq
    cases hr_eq
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · simp
    · simp

lemma dotTree_evalRN_isFin_of_bound (M : ArithModel) {N : ℕ} (hN : N < 2 * 10 ^ 8) :
    ∀ (t : DotTree),
      t.leaves ≤ N →
      (∀ p ∈ OutsideFactsV2.leafPairs t,
        p.1 = p.2 ∧ p.1.IsFin ∧
        (p.1.val = 0 ∨
          ((2 : ℝ) ^ (-511 : ℤ) ≤ |p.1.val| ∧ |p.1.val| ≤ (2 : ℝ) ^ (480 : ℤ)))) →
      ∃ (s : ℝ) (hs : IsFloat64 s),
        t.evalRN M = .finite s hs ∧
        0 ≤ s ∧
        s ≤ (1 + u) ^ t.leaves * (t.leaves : ℝ) * (2 : ℝ) ^ (960 : ℤ)
  | .prod a b, hle, hp => by
      have hab := hp (a, b) (by simp [OutsideFactsV2.leafPairs])
      have ha_eq_b : a = b := hab.1
      subst ha_eq_b
      cases a with
      | finite x hx =>
        have hlo : x = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |x| := by
          rcases hab.2.2 with h0 | ⟨h1, _⟩
          · left; exact h0
          · right; exact h1
        have hhi : |x| ≤ (2 : ℝ) ^ (480 : ℤ) := by
          rcases hab.2.2 with h0 | ⟨_, h2⟩
          · simp [Float64Val.val] at h0; rw [h0, abs_zero]; positivity
          · exact h2
        have hxx_nn : 0 ≤ x * x := mul_self_nonneg x
        have hxx_hi : x * x ≤ (2 : ℝ) ^ (960 : ℤ) := by
          have hsq : |x| ^ 2 ≤ ((2 : ℝ) ^ (480 : ℤ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg x) hhi 2
          rw [sq_abs, sq] at hsq
          have hp2 : ((2 : ℝ) ^ (480 : ℤ)) ^ 2 = (2 : ℝ) ^ (960 : ℤ) := by
            rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          exact hsq.trans_eq hp2
        have hxx_lo : x * x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x * x := by
          rcases hlo with h0 | hge
          · left; simp [h0]
          · right
            have hsq : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 ≤ |x| ^ 2 :=
              pow_le_pow_left₀ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hge 2
            have hp2 : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 = (2 : ℝ) ^ (-1022 : ℤ) := by
              rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            rw [hp2, sq_abs, sq] at hsq
            exact hsq
        have hb := rn_bounds_of_ge_or_zero M hxx_nn hxx_lo
        have hrn_nn : 0 ≤ M.rn (x * x) := rn_nonneg M hxx_nn
        have hrn_hi : M.rn (x * x) ≤ (1 + u) * (2 : ℝ) ^ (960 : ℤ) :=
          le_trans hb.2 (mul_le_mul_of_nonneg_left hxx_hi (by linarith [u_pos]))
        have hrn_le_om : |M.rn (x * x)| ≤ omegaMax := by
          rw [abs_of_nonneg hrn_nn]
          refine le_trans hrn_hi ?_
          have h1 : (1 + u) * (2 : ℝ) ^ (960 : ℤ) ≤ 2 * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
            mul_le_mul_of_nonneg_right (by unfold u; norm_num)
              (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          exact le_trans h1 two_mul_2e8_mul_2p960_le_omegaMax
        refine ⟨M.rn (x * x), ⟨M.rn_mem _, hrn_le_om⟩, ?_, hrn_nn, ?_⟩
        · change M.mul_rn (.finite x hx) (.finite x hx) = _
          rw [M.mul_rn_eq]; simp only [ieeeMul]
          exact (roundRNVal_eq_finite_iff M (x * x) _ _).mpr ⟨rfl, hrn_le_om⟩
        · simpa [DotTree.leaves] using hrn_hi
      | posInf => exact absurd hab.2.1 (by simp [Float64Val.IsFin])
      | negInf => exact absurd hab.2.1 (by simp [Float64Val.IsFin])
      | nan => exact absurd hab.2.1 (by simp [Float64Val.IsFin])
  | .add t₁ t₂, hle, hp => by
      have hp₁ := fun p h => hp p (List.mem_append_left _ h)
      have hp₂ := fun p h => hp p (List.mem_append_right _ h)
      have hle₁ : t₁.leaves ≤ N := by simp only [DotTree.leaves] at hle; omega
      have hle₂ : t₂.leaves ≤ N := by simp only [DotTree.leaves] at hle; omega
      rcases dotTree_evalRN_isFin_of_bound M hN t₁ hle₁ hp₁ with ⟨s₁, hs₁, he₁, hs₁_nn, hs₁_hi⟩
      rcases dotTree_evalRN_isFin_of_bound M hN t₂ hle₂ hp₂ with ⟨s₂, hs₂, he₂, hs₂_nn, hs₂_hi⟩
      have hsum_nn : 0 ≤ s₁ + s₂ := add_nonneg hs₁_nn hs₂_nn
      have hpos₁ : 1 ≤ t₁.leaves := dotTree_leaves_pos t₁
      have hpos₂ : 1 ≤ t₂.leaves := dotTree_leaves_pos t₂
      have hpow₁ : (1 + u) ^ t₁.leaves ≤ (1 + u) ^ (t₁.leaves + t₂.leaves - 1) :=
        pow_le_pow_right₀ one_add_u_ge_one (by omega)
      have hpow₂ : (1 + u) ^ t₂.leaves ≤ (1 + u) ^ (t₁.leaves + t₂.leaves - 1) :=
        pow_le_pow_right₀ one_add_u_ge_one (by omega)
      have hpos_sum : 1 ≤ t₁.leaves + t₂.leaves := by omega
      have hsum_hi : s₁ + s₂ ≤
          (1 + u) ^ (t₁.leaves + t₂.leaves - 1) * ((t₁.leaves + t₂.leaves : ℕ) : ℝ) *
            (2 : ℝ) ^ (960 : ℤ) := by
        calc s₁ + s₂
            ≤ (1 + u) ^ t₁.leaves * (t₁.leaves : ℝ) * (2 : ℝ) ^ (960 : ℤ) +
              (1 + u) ^ t₂.leaves * (t₂.leaves : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
                add_le_add hs₁_hi hs₂_hi
          _ ≤ (1 + u) ^ (t₁.leaves + t₂.leaves - 1) * (t₁.leaves : ℝ) * (2 : ℝ) ^ (960 : ℤ) +
              (1 + u) ^ (t₁.leaves + t₂.leaves - 1) * (t₂.leaves : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow₁ (Nat.cast_nonneg _)) (by positivity))
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hpow₂ (Nat.cast_nonneg _)) (by positivity))
          _ = (1 + u) ^ (t₁.leaves + t₂.leaves - 1) * ((t₁.leaves + t₂.leaves : ℕ) : ℝ) *
              (2 : ℝ) ^ (960 : ℤ) := by push_cast; ring
      have hrn_nn : 0 ≤ M.rn (s₁ + s₂) := rn_nonneg M hsum_nn
      have hrn_le_mul : M.rn (s₁ + s₂) ≤ (1 + u) * (s₁ + s₂) := by
        by_cases hlt : s₁ + s₂ < (2 : ℝ) ^ (-1022 : ℤ)
        · rw [rn_add_exact_of_lt_normal M hs₁.1 hs₂.1 (by rwa [abs_of_nonneg hsum_nn])]
          nlinarith [u_pos]
        · push Not at hlt
          exact (rn_bounds_of_ge_or_zero M hsum_nn (Or.inr hlt)).2
      have hrn_hi : M.rn (s₁ + s₂) ≤
          (1 + u) ^ (t₁.leaves + t₂.leaves) * ((t₁.leaves + t₂.leaves : ℕ) : ℝ) *
            (2 : ℝ) ^ (960 : ℤ) := by
        have hpeq : (1 + u) * (1 + u) ^ (t₁.leaves + t₂.leaves - 1) =
            (1 + u) ^ (t₁.leaves + t₂.leaves) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos_sum]
        calc M.rn (s₁ + s₂) ≤ (1 + u) * (s₁ + s₂) := hrn_le_mul
          _ ≤ (1 + u) * ((1 + u) ^ (t₁.leaves + t₂.leaves - 1) *
              ((t₁.leaves + t₂.leaves : ℕ) : ℝ) * (2 : ℝ) ^ (960 : ℤ)) :=
              mul_le_mul_of_nonneg_left hsum_hi (by linarith [u_pos])
          _ = (1 + u) ^ (t₁.leaves + t₂.leaves) * ((t₁.leaves + t₂.leaves : ℕ) : ℝ) *
              (2 : ℝ) ^ (960 : ℤ) := by rw [← mul_assoc, ← mul_assoc, hpeq]
      have hpowN : (1 + u) ^ (t₁.leaves + t₂.leaves) ≤ (1 + u) ^ N :=
        pow_le_pow_right₀ one_add_u_ge_one (by simpa [DotTree.leaves] using hle)
      have h1uN : (1 + u) ^ N ≤ 2 := by
        calc (1 + u) ^ N ≤ (Real.exp u) ^ N :=
              pow_le_pow_left₀ (by linarith [u_pos]) one_add_u_le_exp_u N
          _ = Real.exp ((N : ℝ) * u) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (1 / 2) := by
              refine Real.exp_le_exp.mpr ?_
              have hN_r : (N : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by exact_mod_cast le_of_lt hN
              calc (N : ℝ) * u ≤ (2 * 10 ^ 8 : ℝ) * u :=
                    mul_le_mul_of_nonneg_right hN_r (le_of_lt u_pos)
                _ ≤ 1 / 2 := by unfold u; norm_num
          _ ≤ 2 := by
              have h := Real.exp_one_lt_d9
              have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; norm_num
              nlinarith [Real.exp_pos (1 / 2)]
      have hN_le_r : ((t₁.leaves + t₂.leaves : ℕ) : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by
        have h' : t₁.leaves + t₂.leaves ≤ 2 * 10 ^ 8 := by
          simp only [DotTree.leaves] at hle; omega
        exact_mod_cast h'
      have hrn_le_om : |M.rn (s₁ + s₂)| ≤ omegaMax := by
        rw [abs_of_nonneg hrn_nn]
        calc M.rn (s₁ + s₂)
            ≤ (1 + u) ^ N * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
              le_trans hrn_hi
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul hpowN hN_le_r (Nat.cast_nonneg _) (pow_nonneg (by linarith [u_pos]) N))
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
          _ ≤ 2 * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1uN (by positivity))
                (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
          _ ≤ omegaMax := two_mul_2e8_mul_2p960_le_omegaMax
      refine ⟨M.rn (s₁ + s₂), ⟨M.rn_mem _, hrn_le_om⟩, ?_, hrn_nn, ?_⟩
      · change M.add_rn (t₁.evalRN M) (t₂.evalRN M) = _
        rw [M.add_rn_eq, he₁, he₂]; simp only [ieeeAdd]
        exact (roundRNVal_eq_finite_iff M (s₁ + s₂) _ _).mpr ⟨rfl, hrn_le_om⟩
      · simpa [DotTree.leaves] using hrn_hi
  | .fma a b t', hle, hp => by
      have hab := hp (a, b) (by simp [OutsideFactsV2.leafPairs])
      have ha_eq_b : a = b := hab.1
      subst ha_eq_b
      cases a with
      | finite x hx =>
        have hp' := fun p h => hp p (List.mem_cons_of_mem _ h)
        have hle' : t'.leaves ≤ N := by simp only [DotTree.leaves] at hle; omega
        rcases dotTree_evalRN_isFin_of_bound M hN t' hle' hp' with ⟨s', hs', he', hs'_nn, hs'_hi⟩
        have hlo : x = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |x| := by
          rcases hab.2.2 with h0 | ⟨h1, _⟩
          · left; exact h0
          · right; exact h1
        have hhi : |x| ≤ (2 : ℝ) ^ (480 : ℤ) := by
          rcases hab.2.2 with h0 | ⟨_, h2⟩
          · simp [Float64Val.val] at h0; rw [h0, abs_zero]; positivity
          · exact h2
        have hxx_nn : 0 ≤ x * x := mul_self_nonneg x
        have hxx_hi : x * x ≤ (2 : ℝ) ^ (960 : ℤ) := by
          have hsq : |x| ^ 2 ≤ ((2 : ℝ) ^ (480 : ℤ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg x) hhi 2
          rw [sq_abs, sq] at hsq
          have hp2 : ((2 : ℝ) ^ (480 : ℤ)) ^ 2 = (2 : ℝ) ^ (960 : ℤ) := by
            rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          exact hsq.trans_eq hp2
        have hsum_nn : 0 ≤ x * x + s' := add_nonneg hxx_nn hs'_nn
        have hpow_one : 1 ≤ (1 + u) ^ t'.leaves := one_le_pow₀ one_add_u_ge_one
        have hsum_hi : x * x + s' ≤
            (1 + u) ^ t'.leaves * ((t'.leaves + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (960 : ℤ) := by
          have hxx_hi' : x * x ≤ (1 + u) ^ t'.leaves * (2 : ℝ) ^ (960 : ℤ) :=
            le_trans hxx_hi (le_mul_of_one_le_left (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hpow_one)
          calc x * x + s'
              ≤ (1 + u) ^ t'.leaves * (2 : ℝ) ^ (960 : ℤ) +
                (1 + u) ^ t'.leaves * (t'.leaves : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
                  add_le_add hxx_hi' hs'_hi
            _ = (1 + u) ^ t'.leaves * ((t'.leaves + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (960 : ℤ) := by
                push_cast; ring
        have hrn_nn : 0 ≤ M.rn (x * x + s') := rn_nonneg M hsum_nn
        have hrn_le_mul : M.rn (x * x + s') ≤ (1 + u) * (x * x + s') := by
          rcases hlo with h0 | hge
          · rw [h0, zero_mul, zero_add, rn_exact_of_mem M hs'.1]
            nlinarith [u_pos]
          · have hxx_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ x * x := by
              have hsq : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 ≤ |x| ^ 2 :=
                pow_le_pow_left₀ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hge 2
              have hp2 : ((2 : ℝ) ^ (-511 : ℤ)) ^ 2 = (2 : ℝ) ^ (-1022 : ℤ) := by
                rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
              rw [hp2, sq_abs, sq] at hsq
              exact hsq
            exact (rn_bounds_of_ge_or_zero M hsum_nn (Or.inr (by linarith))).2
        have hrn_hi : M.rn (x * x + s') ≤
            (1 + u) ^ (t'.leaves + 1) * ((t'.leaves + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (960 : ℤ) := by
          calc M.rn (x * x + s') ≤ (1 + u) * (x * x + s') := hrn_le_mul
            _ ≤ (1 + u) * ((1 + u) ^ t'.leaves * ((t'.leaves + 1 : ℕ) : ℝ) *
                (2 : ℝ) ^ (960 : ℤ)) :=
                mul_le_mul_of_nonneg_left hsum_hi (by linarith [u_pos])
            _ = (1 + u) ^ (t'.leaves + 1) * ((t'.leaves + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (960 : ℤ) := by
                rw [pow_succ']; ring
        have hpowN : (1 + u) ^ (t'.leaves + 1) ≤ (1 + u) ^ N :=
          pow_le_pow_right₀ one_add_u_ge_one (by simpa [DotTree.leaves] using hle)
        have h1uN : (1 + u) ^ N ≤ 2 := by
          calc (1 + u) ^ N ≤ (Real.exp u) ^ N :=
                pow_le_pow_left₀ (by linarith [u_pos]) one_add_u_le_exp_u N
            _ = Real.exp ((N : ℝ) * u) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (1 / 2) := by
                refine Real.exp_le_exp.mpr ?_
                have hN_r : (N : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by exact_mod_cast le_of_lt hN
                calc (N : ℝ) * u ≤ (2 * 10 ^ 8 : ℝ) * u :=
                      mul_le_mul_of_nonneg_right hN_r (le_of_lt u_pos)
                  _ ≤ 1 / 2 := by unfold u; norm_num
            _ ≤ 2 := by
                have h := Real.exp_one_lt_d9
                have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
                  rw [← Real.exp_nat_mul]; norm_num
                nlinarith [Real.exp_pos (1 / 2)]
        have hN_le_r : ((t'.leaves + 1 : ℕ) : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by
          have h' : t'.leaves + 1 ≤ 2 * 10 ^ 8 := by
            simp only [DotTree.leaves] at hle; omega
          exact_mod_cast h'
        have hrn_le_om : |M.rn (x * x + s')| ≤ omegaMax := by
          rw [abs_of_nonneg hrn_nn]
          calc M.rn (x * x + s')
              ≤ (1 + u) ^ N * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
                le_trans hrn_hi
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul hpowN hN_le_r (Nat.cast_nonneg _) (pow_nonneg (by linarith [u_pos]) N))
                    (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
            _ ≤ 2 * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1uN (by positivity))
                  (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
            _ ≤ omegaMax := two_mul_2e8_mul_2p960_le_omegaMax
        refine ⟨M.rn (x * x + s'), ⟨M.rn_mem _, hrn_le_om⟩, ?_, hrn_nn, ?_⟩
        · change M.fma_rn (.finite x hx) (.finite x hx) (t'.evalRN M) = _
          rw [M.fma_rn_eq, he']; simp only [ieeeFma]
          exact (roundRNVal_eq_finite_iff M (x * x + s') _ _).mpr ⟨rfl, hrn_le_om⟩
        · simpa [DotTree.leaves] using hrn_hi
      | posInf => exact absurd hab.2.1 (by simp [Float64Val.IsFin])
      | negInf => exact absurd hab.2.1 (by simp [Float64Val.IsFin])
      | nan => exact absurd hab.2.1 (by simp [Float64Val.IsFin])

end NSOrbit.OutsideV5NormBoundMain

namespace NSOrbit

open NSOrbit.OutsideV5NormBoundMain

theorem outside_v5_vector_norm_bound : OUTSIDE_V5_VECTOR_NORM_BOUND := by
  intro M L site N xs hOut hN hfin hbound
  have hlo : ∀ i, (xs i).val = 0 ∨ (2 : ℝ) ^ (-511 : ℤ) ≤ |(xs i).val| := fun i =>
    (hbound i).imp id And.left
  have hvn := hOut.out6_torch_numpy.2.2.2.2.2.2.2 site N xs
  unfold OutsideFactsV5.IsVectorNormResult at hvn
  by_cases hNpos : 0 < N
  · rw [dif_pos hNpos] at hvn
    rcases hvn with ⟨s, hmat, hr_sqrt⟩
    rcases hmat with ⟨t, hperm, rfl⟩
    have hlen : t.leaves = N := by
      rw [dotTree_leaves_eq_length, hperm.length_eq, List.length_ofFn]
    have hp : ∀ p ∈ OutsideFactsV2.leafPairs t,
        p.1 = p.2 ∧ p.1.IsFin ∧
        (p.1.val = 0 ∨
          ((2 : ℝ) ^ (-511 : ℤ) ≤ |p.1.val| ∧ |p.1.val| ≤ (2 : ℝ) ^ (480 : ℤ))) := by
      intro p hp
      have hmem : p ∈ List.ofFn (fun i : Fin N => (xs i, xs i)) := hperm.subset hp
      rcases List.mem_ofFn.mp hmem with ⟨i, rfl⟩
      exact ⟨rfl, hfin i, hbound i⟩
    rcases dotTree_evalRN_isFin_of_bound M hN t (le_of_eq hlen) hp with ⟨sv, hsv, hs_eq, hsv_nn, hsv_hi⟩
    have hsqrt_le_om : |M.rn (Real.sqrt sv)| ≤ omegaMax := by
      rw [abs_of_nonneg (rn_nonneg M (Real.sqrt_nonneg sv))]
      have h1 : Real.sqrt sv ≤ sv + 1 := by
        nlinarith [Real.sq_sqrt hsv_nn, Real.sqrt_nonneg sv]
      have hsv_le_om : sv ≤ omegaMax := by
        have h1uN : (1 + u) ^ t.leaves ≤ 2 := by
          rw [hlen]
          calc (1 + u) ^ N ≤ (Real.exp u) ^ N :=
                pow_le_pow_left₀ (by linarith [u_pos]) one_add_u_le_exp_u N
            _ = Real.exp ((N : ℝ) * u) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (1 / 2) := by
                refine Real.exp_le_exp.mpr ?_
                have hN_r : (N : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by exact_mod_cast le_of_lt hN
                calc (N : ℝ) * u ≤ (2 * 10 ^ 8 : ℝ) * u :=
                      mul_le_mul_of_nonneg_right hN_r (le_of_lt u_pos)
                  _ ≤ 1 / 2 := by unfold u; norm_num
            _ ≤ 2 := by
                have h := Real.exp_one_lt_d9
                have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
                  rw [← Real.exp_nat_mul]; norm_num
                nlinarith [Real.exp_pos (1 / 2)]
        have hN_le_r : (t.leaves : ℝ) ≤ (2 * 10 ^ 8 : ℝ) := by
          rw [hlen]; exact_mod_cast le_of_lt hN
        calc sv ≤ 2 * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) :=
              le_trans hsv_hi
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul h1uN hN_le_r (Nat.cast_nonneg _) (by positivity))
                  (by positivity))
          _ ≤ omegaMax := two_mul_2e8_mul_2p960_le_omegaMax
      have hsqrt_le : Real.sqrt sv ≤ omegaMax / 2 := by
        have h4 : (4 : ℝ) ≤ omegaMax := by
          have h1 : (4 : ℝ) ≤ 2 * (2 * 10 ^ 8 : ℝ) * (2 : ℝ) ^ (960 : ℤ) := by
            have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (960 : ℤ) :=
              one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
            have h3 : (4 : ℝ) ≤ 2 * (2 * 10 ^ 8 : ℝ) := by norm_num
            simpa only [mul_one] using mul_le_mul h3 h2 (by norm_num) (by norm_num)
          exact le_trans h1 two_mul_2e8_mul_2p960_le_omegaMax
        have hsv_small : sv ≤ (omegaMax / 2) ^ 2 := by
          calc sv ≤ omegaMax := hsv_le_om
            _ ≤ (omegaMax / 2) ^ 2 := by nlinarith
        exact (Real.sqrt_le_iff).mpr ⟨by linarith, hsv_small⟩
      have hnear := M.rn_nearest (Real.sqrt sv) 0 isFloat64Unbounded_zero
      rw [zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg sv)] at hnear
      have : M.rn (Real.sqrt sv) ≤ 2 * Real.sqrt sv := by
        have := (abs_le.mp hnear).2; linarith
      linarith
    have hr_eq : L.vectorNorm site xs =
        .finite (M.rn (Real.sqrt sv)) ⟨M.rn_mem _, hsqrt_le_om⟩ := by
      rw [hr_sqrt, hs_eq, M.sqrt_rn_eq]; dsimp only
      rw [if_pos hsv_nn]
      exact (roundRNVal_eq_finite_iff M (Real.sqrt sv) _ _).mpr ⟨rfl, hsqrt_le_om⟩
    exact ⟨M.rn (Real.sqrt sv), ⟨M.rn_mem _, hsqrt_le_om⟩, hr_eq,
      vectorNorm_relErr_of_isFin M L site N xs hOut hN hlo hr_eq⟩
  · have hN0 : N = 0 := by omega
    subst hN0
    rw [dif_neg (Nat.lt_irrefl 0)] at hvn
    refine ⟨0, ?_, hvn, ?_⟩
    · refine ⟨isFloat64Unbounded_zero, ?_⟩
      rw [abs_zero]
      exact le_trans (by positivity) two_mul_2e8_mul_2p960_le_omegaMax
    · refine ⟨fun _ => rfl, by simp, by simp⟩

end NSOrbit
