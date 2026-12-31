import NSOrbit.Statements.Sampling
import NSOrbit.Proofs.SamplingS0Compare

open scoped BigOperators ComplexConjugate

namespace NSOrbit.SamplingS0

lemma trigSum_periodic {E : Type} [AddCommGroup E] [Module ℂ E]
    (n : ℕ) (c : ℤ → E) (θ : ℝ) (k : ℤ) :
    NSOrbit.trigSum n c (θ + 2 * Real.pi * k) = NSOrbit.trigSum n c θ := by
  unfold NSOrbit.trigSum
  refine Finset.sum_congr rfl fun j _ => ?_
  have hexp :
      (j : ℂ) * ((θ + 2 * Real.pi * k : ℝ) : ℂ) * Complex.I =
        (j : ℂ) * (θ : ℂ) * Complex.I + ((j * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma continuous_trigSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (c : ℤ → E) : Continuous (NSOrbit.trigSum n c) := by
  unfold NSOrbit.trigSum
  refine continuous_finsetSum _ fun k _ => ?_
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).smul
    continuous_const

lemma exists_global_max_trigSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (c : ℤ → E) :
    ∃ θ₀ : ℝ, ∀ θ : ℝ, ‖NSOrbit.trigSum n c θ‖ ≤ ‖NSOrbit.trigSum n c θ₀‖ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr hpi.le⟩
  have hcont : ContinuousOn (fun θ => ‖NSOrbit.trigSum n c θ‖) (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_norm.comp (continuous_trigSum n c)).continuousOn
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨θ₀, fun θ => ?_⟩
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ' : ℝ := θ + 2 * Real.pi * ((-k : ℤ) : ℝ)
  have hlo : 0 ≤ θ' := by
    have h := Int.floor_le (θ / (2 * Real.pi))
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ hpi).mp h
    dsimp [θ']
    push_cast
    linarith
  have hhi : θ' ≤ 2 * Real.pi := by
    have h := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp h
    dsimp [θ']
    push_cast
    linarith
  have hper : NSOrbit.trigSum n c θ' = NSOrbit.trigSum n c θ := trigSum_periodic n c θ (-k)
  rw [← hper]
  exact hmax ⟨hlo, hhi⟩

lemma trigSum_map_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : StrongDual ℂ E) (n : ℕ) (c : ℤ → E) (θ : ℝ) :
    f (NSOrbit.trigSum n c θ) = NSOrbit.trigSum n (fun k => f (c k)) θ := by
  simp [NSOrbit.trigSum, map_sum, map_smul]

lemma re_trigSum_eq_trigSum (n : ℕ) (a : ℤ → ℂ) (θ : ℝ) :
    (((NSOrbit.trigSum n a θ).re : ℝ) : ℂ) =
      NSOrbit.trigSum n (fun k => (a k + starRingEnd ℂ (a (-k))) / 2) θ := by
  have hre : (((NSOrbit.trigSum n a θ).re : ℝ) : ℂ) =
      (NSOrbit.trigSum n a θ + starRingEnd ℂ (NSOrbit.trigSum n a θ)) / 2 := by
    have h := Complex.add_conj (NSOrbit.trigSum n a θ)
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    rw [eq_div_iff h2]
    simpa [mul_comm] using h.symm
  rw [hre]
  unfold NSOrbit.trigSum
  rw [map_sum]
  have hconj_sum :
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        starRingEnd ℂ (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) • a k) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) • starRingEnd ℂ (a (-k)) := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro k hk
      refine ⟨-k, ?_, neg_neg k⟩
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k _
      simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, neg_neg]
      congr 2
      simp [Complex.conj_ofReal, Complex.conj_I]
  rw [hconj_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul]
  ring

theorem trigCovering_of_compare
    (hCompare : ∀ (n : ℕ) (c : ℤ → ℂ) (t : ℝ → ℝ) (m θ₀ : ℝ),
      1 ≤ n → 0 < m →
      (∀ θ : ℝ, (t θ : ℂ) = NSOrbit.trigSum n c θ) →
      (∀ θ : ℝ, |t θ| ≤ m) →
      t θ₀ = m →
      ∀ θ : ℝ, |θ - θ₀| ≤ Real.pi / n → m * Real.cos (n * (θ - θ₀)) ≤ t θ) :
    NSOrbit.TrigCovering := by
  intro E _ _ n c X δ B hδ hnδ hcov hX θ
  have hXne : X.Nonempty := by
    obtain ⟨x, hx, _⟩ := hcov 0
    exact ⟨x, hx⟩
  have hB : 0 ≤ B := by
    obtain ⟨x, hx⟩ := hXne
    exact (norm_nonneg _).trans (hX x hx)
  by_cases hn0 : n = 0
  · subst hn0
    have hconst : ∀ φ : ℝ, NSOrbit.trigSum 0 c φ = c 0 := fun φ => by simp [NSOrbit.trigSum]
    obtain ⟨x, hx⟩ := hXne
    rw [hconst θ, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
    exact hconst x ▸ hX x hx
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨θ₀, hmax⟩ := exists_global_max_trigSum n c
    set m : ℝ := ‖NSOrbit.trigSum n c θ₀‖
    have hm_nonneg : 0 ≤ m := norm_nonneg _
    by_cases hm0 : m = 0
    · have hzero : ‖NSOrbit.trigSum n c θ‖ = 0 :=
        le_antisymm (hm0 ▸ hmax θ) (norm_nonneg _)
      rw [hzero, zero_mul]
      exact hB
    · have hm : 0 < m := lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
      obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℂ (NSOrbit.trigSum n c θ₀) (ne_of_gt hm)
      set t : ℝ → ℝ := fun φ => (f (NSOrbit.trigSum n c φ)).re
      set d : ℤ → ℂ := fun k => (f (c k) + starRingEnd ℂ (f (c (-k)))) / 2
      have ht_eq : ∀ φ : ℝ, (t φ : ℂ) = NSOrbit.trigSum n d φ := by
        intro φ
        change ((f (NSOrbit.trigSum n c φ)).re : ℂ) = NSOrbit.trigSum n d φ
        rw [trigSum_map_clm, re_trigSum_eq_trigSum]
      have ht_bound : ∀ φ : ℝ, |t φ| ≤ m := by
        intro φ
        calc
          |t φ| ≤ ‖f (NSOrbit.trigSum n c φ)‖ := Complex.abs_re_le_norm _
          _ ≤ ‖f‖ * ‖NSOrbit.trigSum n c φ‖ := f.le_opNorm _
          _ = ‖NSOrbit.trigSum n c φ‖ := by rw [hf_norm, one_mul]
          _ ≤ m := hmax φ
      have ht_max : t θ₀ = m := by
        dsimp [t]
        rw [hf_val]
        simp [m]
      obtain ⟨x, hx, k, hk⟩ := hcov θ₀
      set θ' : ℝ := x + 2 * Real.pi * k
      have hdist : |θ' - θ₀| ≤ δ := by
        have hneg : θ' - θ₀ = -(θ₀ - x - 2 * Real.pi * k) := by dsimp [θ']; ring
        rw [hneg, abs_neg]
        exact hk
      have hδ_le : δ ≤ Real.pi / n := by
        rw [le_div_iff₀ hn_pos]
        linarith [Real.pi_pos]
      have hdist_pi : |θ' - θ₀| ≤ Real.pi / n := hdist.trans hδ_le
      have hcmp : m * Real.cos (n * (θ' - θ₀)) ≤ t θ' :=
        hCompare n d t m θ₀ hn hm ht_eq ht_bound ht_max θ' hdist_pi
      have hcos_le : Real.cos (n * δ) ≤ Real.cos (n * (θ' - θ₀)) := by
        rw [← Real.cos_abs (n * (θ' - θ₀))]
        apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
        rw [abs_mul, abs_of_pos hn_pos]
        exact mul_le_mul_of_nonneg_left hdist hn_pos.le
      have ht_per : t θ' = t x := by
        dsimp [t, θ']
        rw [trigSum_periodic]
      have htx_le : t x ≤ B := by
        calc
          t x ≤ ‖f (NSOrbit.trigSum n c x)‖ := Complex.re_le_norm _
          _ ≤ ‖f‖ * ‖NSOrbit.trigSum n c x‖ := f.le_opNorm _
          _ = ‖NSOrbit.trigSum n c x‖ := by rw [hf_norm, one_mul]
          _ ≤ B := hX x hx
      have hcos_nonneg : 0 ≤ Real.cos (n * δ) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor <;> linarith [mul_nonneg hn_pos.le hδ, Real.pi_pos]
      calc
        ‖NSOrbit.trigSum n c θ‖ * Real.cos (n * δ)
            ≤ m * Real.cos (n * δ) := mul_le_mul_of_nonneg_right (hmax θ) hcos_nonneg
        _ ≤ m * Real.cos (n * (θ' - θ₀)) := mul_le_mul_of_nonneg_left hcos_le hm.le
        _ ≤ t θ' := hcmp
        _ = t x := ht_per
        _ ≤ B := htx_le

end NSOrbit.SamplingS0

namespace NSOrbit

theorem trigCovering_ok : TrigCovering :=
  NSOrbit.SamplingS0.trigCovering_of_compare NSOrbit.SamplingS0Compare.trig_compare

end NSOrbit
