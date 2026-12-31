import NSOrbit.Statements.ArithModel

namespace NSOrbit

theorem rnd_02 : RND_02 := by
  intro M
  have hzero_mem : IsFloat64Unbounded 0 :=
    ⟨0, -1074, by norm_num, le_rfl, by norm_num⟩
  have homega_mem : IsFloat64Unbounded omegaMax := by
    refine ⟨(2 : ℤ) ^ 53 - 1, 971, by norm_num, by norm_num, ?_⟩
    unfold omegaMax
    have hpow : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (971 : ℤ) = (2 : ℝ) ^ (1024 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [show (((2 : ℤ) ^ 53 - 1 : ℤ) : ℝ) = (2 : ℝ) ^ (53 : ℤ) - 1 by norm_num]
    rw [sub_mul, one_mul, hpow]
  have hru_mono : Monotone M.ru := fun x y hxy =>
    M.ru_least x (M.ru y) (M.ru_mem y) (le_trans hxy (M.ru_ge y))
  have hru_pos : ∀ x : ℝ, 0 < x → 0 < M.ru x := fun x hx =>
    lt_of_lt_of_le hx (M.ru_ge x)
  have hru_zero : M.ru 0 = 0 :=
    le_antisymm (M.ru_least 0 0 hzero_mem le_rfl) (M.ru_ge 0)
  have hround_fin_nonneg : ∀ (x y : ℝ) (hy : IsFloat64 y),
      0 ≤ x → roundRUVal M.ru M.ru_mem x = .finite y hy →
        y = M.ru x ∧ x ≤ y ∧ (y = 0 → x = 0) := by
    intro x y hy hx hEq
    unfold roundRUVal at hEq
    by_cases hle : |M.ru x| ≤ omegaMax
    · simp only [dif_pos hle] at hEq
      have hy_eq : y = M.ru x := by
        injection hEq with h
        exact h.symm
      refine ⟨hy_eq, hy_eq ▸ M.ru_ge x, fun hy0 => ?_⟩
      have hx_le : x ≤ 0 := by linarith [M.ru_ge x, hy_eq, hy0]
      exact le_antisymm hx_le hx
    · have hru_nn : 0 ≤ M.ru x := le_trans hx (M.ru_ge x)
      have hru_gt : omegaMax < M.ru x := by
        rw [abs_of_nonneg hru_nn] at hle
        exact lt_of_not_ge hle
      have hx_gt : omegaMax < x := by
        by_contra hnot
        have hx_le : x ≤ omegaMax := le_of_not_gt hnot
        exact not_lt_of_ge (M.ru_least x omegaMax homega_mem hx_le) hru_gt
      simp [dif_neg hle, if_pos hx_gt] at hEq
  have hnonneg_exact : ∀ (e : PosRUExpr), e.AllLeavesNonneg → 0 ≤ e.evalExact := by
    intro e
    induction e with
    | leaf z =>
      intro hz
      cases z with
      | finite x hx => exact hz x hx rfl
      | posInf => simp [PosRUExpr.evalExact, Float64Val.val]
      | negInf => simp [PosRUExpr.evalExact, Float64Val.val]
      | nan => simp [PosRUExpr.evalExact, Float64Val.val]
    | add e₁ e₂ ih₁ ih₂ =>
      rintro ⟨h₁, h₂⟩
      exact add_nonneg (ih₁ h₁) (ih₂ h₂)
    | mul e₁ e₂ ih₁ ih₂ =>
      rintro ⟨h₁, h₂⟩
      exact mul_nonneg (ih₁ h₁) (ih₂ h₂)
    | fma e₁ e₂ e₃ ih₁ ih₂ ih₃ =>
      rintro ⟨h₁, h₂, h₃⟩
      exact add_nonneg (mul_nonneg (ih₁ h₁) (ih₂ h₂)) (ih₃ h₃)
  have hadd_fin : ∀ (a b : Float64Val) (y : ℝ) (hy : IsFloat64 y),
      ieeeAdd (roundRUVal M.ru M.ru_mem) a b = .finite y hy →
        ∃ x₁ hx₁ x₂ hx₂, a = .finite x₁ hx₁ ∧ b = .finite x₂ hx₂ ∧
          roundRUVal M.ru M.ru_mem (x₁ + x₂) = .finite y hy := by
    intro a b y hy h
    cases a <;> cases b <;> simp [ieeeAdd] at h
    exact ⟨_, _, _, _, rfl, rfl, h⟩
  have hmul_fin : ∀ (a b : Float64Val) (y : ℝ) (hy : IsFloat64 y),
      ieeeMul (roundRUVal M.ru M.ru_mem) a b = .finite y hy →
        ∃ x₁ hx₁ x₂ hx₂, a = .finite x₁ hx₁ ∧ b = .finite x₂ hx₂ ∧
          roundRUVal M.ru M.ru_mem (x₁ * x₂) = .finite y hy := by
    intro a b y hy h
    cases a <;> cases b <;> simp [ieeeMul] at h
    · exact ⟨_, _, _, _, rfl, rfl, h⟩
    all_goals split_ifs at h
  have hfma_fin : ∀ (a b c : Float64Val) (y : ℝ) (hy : IsFloat64 y),
      ieeeFma (roundRUVal M.ru M.ru_mem) a b c = .finite y hy →
        ∃ x₁ hx₁ x₂ hx₂ x₃ hx₃,
          a = .finite x₁ hx₁ ∧ b = .finite x₂ hx₂ ∧ c = .finite x₃ hx₃ ∧
          roundRUVal M.ru M.ru_mem (x₁ * x₂ + x₃) = .finite y hy := by
    intro a b c y hy h
    cases a <;> cases b <;> cases c <;> simp [ieeeFma, ieeeAdd, ieeeMul] at h
    · exact ⟨_, _, _, _, _, _, rfl, rfl, rfl, h⟩
    all_goals split_ifs at h
  refine ⟨⟨hru_mono, M.ru_ge, hru_pos, hru_zero⟩, ?_⟩
  intro e
  induction e with
  | leaf z =>
    intro hz y hy hEq
    change z = .finite y hy at hEq
    subst hEq
    exact ⟨trivial, le_rfl, fun h0 => h0⟩
  | add e₁ e₂ ih₁ ih₂ =>
    rintro ⟨h₁, h₂⟩ y hy hEq
    change M.add_ru (e₁.evalRU M) (e₂.evalRU M) = .finite y hy at hEq
    rw [M.add_ru_eq] at hEq
    obtain ⟨x₁, hx₁, x₂, hx₂, he₁, he₂, hround⟩ := hadd_fin _ _ y hy hEq
    obtain ⟨hfin₁, hle₁, _⟩ := ih₁ h₁ x₁ hx₁ he₁
    obtain ⟨hfin₂, hle₂, _⟩ := ih₂ h₂ x₂ hx₂ he₂
    have he1_nn : 0 ≤ e₁.evalExact := hnonneg_exact e₁ h₁
    have he2_nn : 0 ≤ e₂.evalExact := hnonneg_exact e₂ h₂
    have hsum_nn : 0 ≤ x₁ + x₂ := add_nonneg (le_trans he1_nn hle₁) (le_trans he2_nn hle₂)
    obtain ⟨_, hxy, hy0⟩ := hround_fin_nonneg (x₁ + x₂) y hy hsum_nn hround
    refine ⟨⟨?_, hfin₁, hfin₂⟩, ?_, ?_⟩
    · change (M.add_ru (e₁.evalRU M) (e₂.evalRU M)).IsFin
      rw [M.add_ru_eq, hEq]; trivial
    · exact le_trans (add_le_add hle₁ hle₂) hxy
    · intro h0
      have hsum0 : x₁ + x₂ = 0 := hy0 h0
      change e₁.evalExact + e₂.evalExact = 0
      linarith
  | mul e₁ e₂ ih₁ ih₂ =>
    rintro ⟨h₁, h₂⟩ y hy hEq
    change M.mul_ru (e₁.evalRU M) (e₂.evalRU M) = .finite y hy at hEq
    rw [M.mul_ru_eq] at hEq
    obtain ⟨x₁, hx₁, x₂, hx₂, he₁, he₂, hround⟩ := hmul_fin _ _ y hy hEq
    obtain ⟨hfin₁, hle₁, _⟩ := ih₁ h₁ x₁ hx₁ he₁
    obtain ⟨hfin₂, hle₂, _⟩ := ih₂ h₂ x₂ hx₂ he₂
    have he1_nn : 0 ≤ e₁.evalExact := hnonneg_exact e₁ h₁
    have he2_nn : 0 ≤ e₂.evalExact := hnonneg_exact e₂ h₂
    have hx1_nn : 0 ≤ x₁ := le_trans he1_nn hle₁
    have hx2_nn : 0 ≤ x₂ := le_trans he2_nn hle₂
    obtain ⟨_, hxy, hy0⟩ := hround_fin_nonneg (x₁ * x₂) y hy (mul_nonneg hx1_nn hx2_nn) hround
    refine ⟨⟨?_, hfin₁, hfin₂⟩, ?_, ?_⟩
    · change (M.mul_ru (e₁.evalRU M) (e₂.evalRU M)).IsFin
      rw [M.mul_ru_eq, hEq]; trivial
    · exact le_trans (mul_le_mul hle₁ hle₂ he2_nn hx1_nn) hxy
    · intro h0
      have hprod0 : x₁ * x₂ = 0 := hy0 h0
      have hle : e₁.evalExact * e₂.evalExact ≤ x₁ * x₂ :=
        mul_le_mul hle₁ hle₂ he2_nn hx1_nn
      exact le_antisymm (hprod0 ▸ hle) (mul_nonneg he1_nn he2_nn)
  | fma e₁ e₂ e₃ ih₁ ih₂ ih₃ =>
    rintro ⟨h₁, h₂, h₃⟩ y hy hEq
    change M.fma_ru (e₁.evalRU M) (e₂.evalRU M) (e₃.evalRU M) = .finite y hy at hEq
    rw [M.fma_ru_eq] at hEq
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, he₁, he₂, he₃, hround⟩ := hfma_fin _ _ _ y hy hEq
    obtain ⟨hfin₁, hle₁, _⟩ := ih₁ h₁ x₁ hx₁ he₁
    obtain ⟨hfin₂, hle₂, _⟩ := ih₂ h₂ x₂ hx₂ he₂
    obtain ⟨hfin₃, hle₃, _⟩ := ih₃ h₃ x₃ hx₃ he₃
    have he1_nn : 0 ≤ e₁.evalExact := hnonneg_exact e₁ h₁
    have he2_nn : 0 ≤ e₂.evalExact := hnonneg_exact e₂ h₂
    have he3_nn : 0 ≤ e₃.evalExact := hnonneg_exact e₃ h₃
    have hx1_nn : 0 ≤ x₁ := le_trans he1_nn hle₁
    have hx2_nn : 0 ≤ x₂ := le_trans he2_nn hle₂
    have hx3_nn : 0 ≤ x₃ := le_trans he3_nn hle₃
    have hfma_nn : 0 ≤ x₁ * x₂ + x₃ := add_nonneg (mul_nonneg hx1_nn hx2_nn) hx3_nn
    obtain ⟨_, hxy, hy0⟩ := hround_fin_nonneg (x₁ * x₂ + x₃) y hy hfma_nn hround
    have hle : e₁.evalExact * e₂.evalExact + e₃.evalExact ≤ x₁ * x₂ + x₃ :=
      add_le_add (mul_le_mul hle₁ hle₂ he2_nn hx1_nn) hle₃
    refine ⟨⟨?_, hfin₁, hfin₂, hfin₃⟩, le_trans hle hxy, ?_⟩
    · change (M.fma_ru (e₁.evalRU M) (e₂.evalRU M) (e₃.evalRU M)).IsFin
      rw [M.fma_ru_eq, hEq]; trivial
    · intro h0
      have h0' : x₁ * x₂ + x₃ = 0 := hy0 h0
      exact le_antisymm (h0' ▸ hle) (add_nonneg (mul_nonneg he1_nn he2_nn) he3_nn)

end NSOrbit
