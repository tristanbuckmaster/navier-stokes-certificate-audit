import Audit.orbit.SupremaL3Defs

/-!
# Helpers of `SupremaL3.lean`: rounded sums and products from below and from above, and Hoelder for the families
-/

open NSOrbit NSOrbit.KitFloat Common MeasureTheory
open scoped ENNReal

namespace orbit.suprema

/-- Adding one after the other numbers that are never negative. -/
lemma foldl_add_lower (M : ArithModel) : ∀ (l : List Float64Val) (a : Float64Val), NonNegOrInf a →
    (∀ v ∈ l, NonNegOrInf v) → NonNegOrInf (l.foldl M.add_rn a) ∧ ((l.foldl M.add_rn a).IsFin →
      a.IsFin ∧ (∀ v ∈ l, v.IsFin) ∧
      (1 - u) ^ l.length * (a.val + (l.map Float64Val.val).sum) ≤ (l.foldl M.add_rn a).val) := by
  intro l
  induction l with
  | nil => intro a ha _; exact ⟨ha, fun f => ⟨f, by simp, by simp⟩⟩
  | cons v l ih =>
    intro a ha hl
    have hv : NonNegOrInf v := hl v (by simp)
    have hl' : ∀ w ∈ l, NonNegOrInf w := fun w hw => hl w (by simp [hw])
    have hb := nonNegOrInf_add_rn M ha hv
    obtain ⟨nn, fin⟩ := ih (M.add_rn a v) hb hl'
    refine ⟨nn, fun f => ?_⟩
    obtain ⟨bf, lf, le⟩ := fin f
    obtain ⟨af, vf⟩ := add_rn_isFin_args M bf
    refine ⟨af, fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact vf
      · exact lf w hw
    have step := Common.one_sub_mul_le_add_rn M bf (add_nonneg (ha.2 af) (hv.2 vf))
    have S0 : 0 ≤ (l.map Float64Val.val).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact (hl' w hw).2 (lf w hw)
    simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons]
    refine le_trans ?_ le
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg one_sub_u_nonneg _)
    have := mul_le_of_le_one_left S0 one_sub_u_le_one
    linarith only [step, this]

lemma foldl_add_zero (M : ArithModel) : ∀ (l : List Float64Val) (a : Float64Val), a.IsFin → a.val = 0 →
    (∀ v ∈ l, v.IsFin ∧ v.val = 0) → (l.foldl M.add_rn a).IsFin ∧ (l.foldl M.add_rn a).val = 0 := by
  intro l
  induction l with
  | nil => intro a f z _; exact ⟨f, z⟩
  | cons v l ih =>
    intro a f z hl
    obtain ⟨vf, vz⟩ := hl v (by simp)
    have e := add_rn_finite M f vf
    rw [z, vz, add_zero] at e
    have bf : (M.add_rn a v).IsFin := by
      rw [e, roundRNVal_isFin_iff, rn_zero, abs_zero]; exact omegaMax_nonneg
    have bz : (M.add_rn a v).val = 0 := by rw [add_rn_val M bf, z, vz, add_zero, rn_zero]
    exact ih _ bf bz fun w hw => hl w (by simp [hw])

lemma sum_roots (M : ArithModel) {L : ℕ} (r : Fin L → Float64Val) (nn : ∀ l, NonNegOrInf (r l))
    (f : ((List.ofFn r).foldl M.add_rn float64Zero).IsFin) :
    (∀ l, (r l).IsFin) ∧ (1 - u) ^ L * ∑ l, (r l).val ≤ ((List.ofFn r).foldl M.add_rn float64Zero).val := by
  obtain ⟨-, h⟩ := foldl_add_lower M (List.ofFn r) float64Zero nonNegOrInf_zero fun v hv => by
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hv; exact nn l
  obtain ⟨-, fin, le⟩ := h f
  refine ⟨fun l => fin _ (List.mem_ofFn.2 ⟨l, rfl⟩), ?_⟩
  rw [List.length_ofFn, List.map_ofFn, List.sum_ofFn] at le
  simpa [float64Zero, Float64Val.val] using le

lemma mul_ge (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (hx : x ≤ a.val) (hy : y ≤ b.val) (normal : x * y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x * y) :
    (1 - u) * (x * y) ≤ (M.mul_rn a b).val := by
  have prod : x * y ≤ a.val * b.val := mul_le_mul hx hy y0 (x0.trans hx)
  rw [mul_rn_val M f]
  rcases normal with h | h
  · rw [h, mul_zero]; exact rn_nonneg M (mul_nonneg (x0.trans hx) (y0.trans hy))
  · exact le_trans (mul_le_mul_of_nonneg_left prod one_sub_u_nonneg) (rn_ge_of_normal M (h.trans prod))

/-- Hölder, for one function: `∫ g^3 ≤ (∫ g^2)^(1/2) (∫ g^4)^(1/2)`, written for the third root. -/
lemma third_le {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (g : Ω → ℝ≥0∞) (hg : AEMeasurable g ν) :
    (∫⁻ x, g x ^ (3 : ℝ) ∂ν) ^ (1 / 3 : ℝ) ≤
      ((∫⁻ x, g x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) *
      ((∫⁻ x, g x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ)) ^ (2 / 3 : ℝ) := by
  have two : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν two (f := g) (g := fun x => g x ^ (2 : ℝ)) hg (hg.pow_const _)
  have e3 : ∀ x, (g * fun x => g x ^ (2 : ℝ)) x = g x ^ (3 : ℝ) := by
    intro x
    rw [Pi.mul_apply, show (3 : ℝ) = 1 + 2 by norm_num, ENNReal.rpow_add_of_nonneg 1 2 (by norm_num) (by norm_num),
      ENNReal.rpow_one]
  have e4 : ∀ x, (g x ^ (2 : ℝ)) ^ (2 : ℝ) = g x ^ (4 : ℝ) := by
    intro x
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [e3, e4] at h
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  congr 1
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- Minkowski for a finite sum, third powers. -/
lemma minkowski_sum {Ω ι : Type} [MeasurableSpace Ω] (ν : Measure Ω) (g : ι → Ω → ℝ≥0∞)
    (hg : ∀ i, AEMeasurable (g i) ν) (s : Finset ι) :
    (∫⁻ x, (∑ i ∈ s, g i x) ^ (3 : ℝ) ∂ν) ^ (1 / 3 : ℝ) ≤ ∑ i ∈ s, (∫⁻ x, g i x ^ (3 : ℝ) ∂ν) ^ (1 / 3 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : AEMeasurable (fun x => ∑ i ∈ s, g i x) ν := by
      exact Finset.aemeasurable_fun_sum s fun i _ => hg i
    have h := ENNReal.lintegral_Lp_add_le (p := 3) (hg a) hs (by norm_num)
    simp only [Pi.add_apply] at h
    simp only [Finset.sum_insert ha]
    exact h.trans (add_le_add le_rfl ih)

/-- `(∫ (Σ g_l)^3) ≤ (Σ N_2(l)) (Σ N_4(l))^2` (page, "Why"). -/
lemma holder_families {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) {L : ℕ} (g : Fin L → Ω → ℝ≥0∞)
    (hg : ∀ l, AEMeasurable (g l) ν) :
    ∫⁻ x, (∑ l, g l x) ^ (3 : ℝ) ∂ν ≤ (∑ l, (∫⁻ x, g l x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ)) *
      (∑ l, (∫⁻ x, g l x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := by
  set a := fun l => (∫⁻ x, g l x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) with ha
  set b := fun l => (∫⁻ x, g l x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) with hb
  have conj : (3 : ℝ).HolderConjugate (3 / 2) := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have sum := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun l => a l ^ (1 / 3 : ℝ)) (fun l => b l ^ (2 / 3 : ℝ)) conj
  have e1 : ∀ l, (a l ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = a l := by
    intro l; rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ l, (b l ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = b l := by
    intro l; rw [← ENNReal.rpow_mul]; norm_num
  simp only [e1, e2] at sum
  have third : (∫⁻ x, (∑ l, g l x) ^ (3 : ℝ) ∂ν) ^ (1 / 3 : ℝ) ≤
      (∑ l, a l) ^ (1 / 3 : ℝ) * (∑ l, b l) ^ (1 / (3 / 2) : ℝ) :=
    (minkowski_sum ν g hg Finset.univ).trans
      ((Finset.sum_le_sum fun l _ => third_le ν (g l) (hg l)).trans sum)
  have cube := ENNReal.rpow_le_rpow third (by norm_num : (0 : ℝ) ≤ 3)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at cube
  have n1 : (1 / 3 : ℝ) * 3 = 1 := by norm_num
  have n2 : (1 / (3 / 2) : ℝ) * 3 = 2 := by norm_num
  rw [n1, n2, ENNReal.rpow_one, ENNReal.rpow_one] at cube
  exact cube

/-- The bound of the integral from a bound `o` of the two sums of roots. -/
lemma integral_bound {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) {L : ℕ} (g : Fin L → Ω → ℝ≥0∞)
    (hg : ∀ l, AEMeasurable (g l) ν) {I2 I4 : Fin L → ℝ} (h2 : ∀ l, 0 ≤ I2 l) (h4 : ∀ l, 0 ≤ I4 l)
    (b2 : ∀ l, ∫⁻ x, g l x ^ (2 : ℝ) ∂ν ≤ ENNReal.ofReal (4 * Real.pi * I2 l))
    (b4 : ∀ l, ∫⁻ x, g l x ^ (4 : ℝ) ∂ν ≤ ENNReal.ofReal (4 * Real.pi * I4 l))
    {o : ℝ} (ho : (∑ l, Real.sqrt (I2 l)) * (∑ l, Real.sqrt (Real.sqrt (I4 l))) ^ 2 ≤ o) :
    ∫⁻ x, (∑ l, g l x) ^ (3 : ℝ) ∂ν ≤ ENNReal.ofReal (4 * Real.pi * o) := by
  set c := 4 * Real.pi with hc
  have c0 : 0 ≤ c := by positivity
  have half : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal y ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt y) := by
    intro y y0
    rw [ENNReal.ofReal_rpow_of_nonneg y0 (by norm_num), Real.sqrt_eq_rpow]
  have quarter : ∀ y : ℝ, 0 ≤ y → ENNReal.ofReal y ^ (1 / 4 : ℝ) = ENNReal.ofReal (Real.sqrt (Real.sqrt y)) := by
    intro y y0
    rw [ENNReal.ofReal_rpow_of_nonneg y0 (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul y0]
    norm_num
  have A : ∑ l, (∫⁻ x, g l x ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt c * ∑ l, Real.sqrt (I2 l)) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Finset.sum_le_sum fun l _ => (ENNReal.rpow_le_rpow (b2 l) (by norm_num)).trans (le_of_eq ?_)
    rw [half _ (mul_nonneg c0 (h2 l)), Real.sqrt_mul c0]
  have B : ∑ l, (∫⁻ x, g l x ^ (4 : ℝ) ∂ν) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (Real.sqrt c) * ∑ l, Real.sqrt (Real.sqrt (I4 l))) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Finset.sum_le_sum fun l _ => (ENNReal.rpow_le_rpow (b4 l) (by norm_num)).trans (le_of_eq ?_)
    rw [quarter _ (mul_nonneg c0 (h4 l)), Real.sqrt_mul c0, Real.sqrt_mul (Real.sqrt_nonneg _)]
  have S2 : 0 ≤ ∑ l, Real.sqrt (I2 l) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have S4 : 0 ≤ ∑ l, Real.sqrt (Real.sqrt (I4 l)) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have B0 : 0 ≤ Real.sqrt (Real.sqrt c) * ∑ l, Real.sqrt (Real.sqrt (I4 l)) := mul_nonneg (Real.sqrt_nonneg _) S4
  refine (holder_families ν g hg).trans ((mul_le_mul' A (ENNReal.rpow_le_rpow B (by norm_num))).trans ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg B0 (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) S2)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_two, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have e : Real.sqrt c * (∑ l, Real.sqrt (I2 l)) * (Real.sqrt c * (∑ l, Real.sqrt (Real.sqrt (I4 l))) ^ 2)
      = c * ((∑ l, Real.sqrt (I2 l)) * (∑ l, Real.sqrt (Real.sqrt (I4 l))) ^ 2) := by
    have s := Real.mul_self_sqrt c0
    linear_combination ((∑ l, Real.sqrt (I2 l)) * (∑ l, Real.sqrt (Real.sqrt (I4 l))) ^ 2) * s
  rw [e]
  exact mul_le_mul_of_nonneg_left ho c0

/-- Adding one after the other at most 102 numbers from `[0, c]`, if the first `102` multiples of `c` are doubles:
the sum is finite and at most as many times `c`. -/
lemma foldl_add_upper (M : ArithModel) (c : ℝ) (rep : ∀ k : ℕ, k ≤ 102 → IsFloat64 ((k : ℝ) * c)) :
    ∀ (l : List Float64Val) (a : Float64Val) (k : ℕ), a.IsFin → 0 ≤ a.val → a.val ≤ k * c →
      (∀ v ∈ l, v.IsFin ∧ 0 ≤ v.val ∧ v.val ≤ c) → k + l.length ≤ 102 →
      (l.foldl M.add_rn a).IsFin ∧ 0 ≤ (l.foldl M.add_rn a).val ∧
        (l.foldl M.add_rn a).val ≤ ((k + l.length : ℕ) : ℝ) * c := by
  intro l
  induction l with
  | nil => intro a k f a0 ak _ _; exact ⟨f, a0, by simpa using ak⟩
  | cons v l ih =>
    intro a k f a0 ak hl len
    obtain ⟨vf, v0, vc⟩ := hl v (by simp)
    rw [List.length_cons] at len
    have s : a.val + v.val ≤ ((k + 1 : ℕ) : ℝ) * c := by
      push_cast; rw [add_mul, one_mul]; exact add_le_add ak vc
    have r := rep (k + 1) (by omega)
    have le : M.rn (a.val + v.val) ≤ ((k + 1 : ℕ) : ℝ) * c := rn_le_of_le M r.1 s
    have nn : 0 ≤ M.rn (a.val + v.val) := rn_nonneg M (add_nonneg a0 v0)
    have big : |M.rn (a.val + v.val)| ≤ omegaMax := by
      rw [abs_of_nonneg nn]; exact le.trans ((le_abs_self _).trans r.2)
    have fin : (M.add_rn a v).IsFin := by
      rw [add_rn_finite M f vf, roundRNVal_isFin_iff]; exact big
    have val := add_rn_val M fin
    have h := ih (M.add_rn a v) (k + 1) fin (by rw [val]; exact nn) (by rw [val]; exact le)
      (fun w hw => hl w (by simp [hw])) (by omega)
    have e : k + 1 + l.length = k + (v :: l).length := by rw [List.length_cons]; omega
    rw [e] at h
    exact h

end orbit.suprema
