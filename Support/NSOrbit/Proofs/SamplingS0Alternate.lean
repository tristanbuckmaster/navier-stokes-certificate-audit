import NSOrbit.Statements.Sampling

namespace NSOrbit.SamplingS0Alternate

private lemma mono_of_step {N : ℕ} {x : ℕ → ℝ} (hx : ∀ i < N, x i < x (i + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ N → x i ≤ x j := by
  intro i j hij hjN
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 : x i ≤ x j := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hjN)
      have h2 : x j < x (j + 1) := hx j hjN
      linarith

theorem exists_zeros_of_alternating (f : ℝ → ℝ) (N : ℕ) (x : ℕ → ℝ) (hf : Continuous f)
    (hx : ∀ i < N, x i < x (i + 1)) (hsign : ∀ i ≤ N, 0 < (-1 : ℝ) ^ i * f (x i)) :
    ∃ S : Finset ℝ, S.card = N ∧ (∀ θ ∈ S, θ ∈ Set.Ioo (x 0) (x N)) ∧ (∀ θ ∈ S, f θ = 0) := by
  have hex : ∀ i, i < N → ∃ θ ∈ Set.Ioo (x i) (x (i + 1)), f θ = 0 := by
    intro i hi
    have h1 := hsign i (Nat.le_of_lt hi)
    have h2 := hsign (i + 1) hi
    rw [pow_succ] at h2
    have hlt := hx i hi
    rcases neg_one_pow_eq_or ℝ i with hpow | hpow
    · rw [hpow] at h1 h2
      have h0 : (0 : ℝ) ∈ Set.Ioo (f (x (i + 1))) (f (x i)) := ⟨by linarith, by linarith⟩
      exact intermediate_value_Ioo' (le_of_lt hlt) hf.continuousOn h0
    · rw [hpow] at h1 h2
      have h0 : (0 : ℝ) ∈ Set.Ioo (f (x i)) (f (x (i + 1))) := ⟨by linarith, by linarith⟩
      exact intermediate_value_Ioo (le_of_lt hlt) hf.continuousOn h0
  let z : ℕ → ℝ := fun i => if hi : i < N then Classical.choose (hex i hi) else 0
  have hz_mem : ∀ i, i < N → z i ∈ Set.Ioo (x i) (x (i + 1)) := by
    intro i hi
    simp only [z, dif_pos hi]
    exact (Classical.choose_spec (hex i hi)).1
  have hz_zero : ∀ i, i < N → f (z i) = 0 := by
    intro i hi
    simp only [z, dif_pos hi]
    exact (Classical.choose_spec (hex i hi)).2
  have hinj : Set.InjOn z (Finset.range N) := by
    intro i hi j hj hij
    have hiN : i < N := Finset.mem_range.mp hi
    have hjN : j < N := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hle : x (i + 1) ≤ x j := mono_of_step hx hlt (Nat.le_of_lt hjN)
      linarith [(hz_mem i hiN).2, (hz_mem j hjN).1]
    · exact heq
    · have hle : x (j + 1) ≤ x i := mono_of_step hx hgt (Nat.le_of_lt hiN)
      linarith [(hz_mem j hjN).2, (hz_mem i hiN).1]
  refine ⟨(Finset.range N).image z, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨i, hi, rfl⟩
    have hiN : i < N := Finset.mem_range.mp hi
    have hlow : x 0 ≤ x i := mono_of_step hx (Nat.zero_le i) (Nat.le_of_lt hiN)
    have hhigh : x (i + 1) ≤ x N := mono_of_step hx hiN le_rfl
    exact ⟨by linarith [(hz_mem i hiN).1], by linarith [(hz_mem i hiN).2]⟩
  · intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨i, hi, rfl⟩
    exact hz_zero i (Finset.mem_range.mp hi)

end NSOrbit.SamplingS0Alternate
