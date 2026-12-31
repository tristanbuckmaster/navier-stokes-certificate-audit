import NSOrbit.Statements.SupSampling
import NSOrbit.Proofs.SamplingS0
import NSOrbit.Proofs.SamplingS1Cos

namespace NSOrbit

theorem sup_04 : SUP_04 := by
  intro n N p θ d B _hN hdeg _hθ hd h1 h2 h3 x hx
  obtain ⟨c, hc⟩ := NSOrbit.SamplingS1Cos.exists_trigSum_eq_eval_cos p n hdeg
  let X : Set ℝ := Set.range θ ∪ Neg.neg '' Set.range θ
  have hcov : Covers X d := by
    intro a
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊(a + Real.pi) / (2 * Real.pi)⌋
    let a' : ℝ := a - 2 * Real.pi * (k : ℝ)
    have ha'_lo : -Real.pi ≤ a' := by
      have hk := Int.floor_le ((a + Real.pi) / (2 * Real.pi))
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ a + Real.pi := (le_div_iff₀ h2pi).mp hk
      dsimp [a']
      linarith
    have ha'_hi : a' ≤ Real.pi := by
      have hk := Int.lt_floor_add_one ((a + Real.pi) / (2 * Real.pi))
      have hmul : a + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hk
      dsimp [a']
      linarith
    by_cases ha'0 : 0 ≤ a'
    · obtain ⟨i, hi⟩ := h1 a' ⟨ha'0, ha'_hi⟩
      refine ⟨θ i, Or.inl ⟨i, rfl⟩, k, ?_⟩
      have heq : a - θ i - 2 * Real.pi * (k : ℝ) = a' - θ i := by dsimp [a']; ring
      rwa [heq]
    · push Not at ha'0
      obtain ⟨i, hi⟩ := h1 (-a') ⟨by linarith, by linarith⟩
      refine ⟨-θ i, Or.inr ⟨θ i, ⟨i, rfl⟩, rfl⟩, k, ?_⟩
      have heq : a - -θ i - 2 * Real.pi * (k : ℝ) = -(-a' - θ i) := by dsimp [a']; ring
      rw [heq, abs_neg]
      exact hi
  have hX : ∀ y ∈ X, ‖trigSum n c y‖ ≤ B := by
    intro y hy
    rcases hy with ⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩
    · rw [hc (θ i), Complex.norm_real, Real.norm_eq_abs]
      exact h3 i
    · rw [hc (-θ i), Real.cos_neg, Complex.norm_real, Real.norm_eq_abs]
      exact h3 i
  have hbound :=
    NSOrbit.trigCovering_ok ℂ n c X d B hd h2.le hcov hX (Real.arccos x)
  rw [hc (Real.arccos x), Real.cos_arccos hx.1 hx.2, Complex.norm_real, Real.norm_eq_abs] at hbound
  have hcos_pos : 0 < Real.cos ((n : ℝ) * d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hd, Real.pi_pos], h2⟩
  exact (le_div_iff₀ hcos_pos).mpr hbound

end NSOrbit
