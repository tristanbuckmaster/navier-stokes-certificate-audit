import NSOrbit.Statements.Sampling
import NSOrbit.Proofs.SamplingS0Zeros
import NSOrbit.Proofs.SamplingS0Alternate

namespace NSOrbit.SamplingS0Compare

open scoped BigOperators

private noncomputable def cTrans (c : ℤ → ℂ) (θ₀ : ℝ) : ℤ → ℂ :=
  fun k => Complex.exp ((k : ℂ) * (θ₀ : ℂ) * Complex.I) * c k

private lemma trigSum_cTrans (n : ℕ) (c : ℤ → ℂ) (θ₀ θ : ℝ) :
    NSOrbit.trigSum n (cTrans c θ₀) θ = NSOrbit.trigSum n c (θ + θ₀) := by
  unfold NSOrbit.trigSum cTrans
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private noncomputable def cRefl (c : ℤ → ℂ) : ℤ → ℂ :=
  fun k => c (-k)

private lemma trigSum_cRefl (n : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    NSOrbit.trigSum n (cRefl c) θ = NSOrbit.trigSum n c (-θ) := by
  unfold NSOrbit.trigSum cRefl
  refine Finset.sum_nbij (fun k => -k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    exact neg_injective h
  · intro k hk
    refine ⟨-k, ?_, by simp⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hk ⊢
    omega
  · intro k _
    simp only [smul_eq_mul]
    congr 2
    push_cast
    ring

private noncomputable def cCos (n : ℕ) (η : ℝ) : ℤ → ℂ :=
  fun k =>
    (if k = (n : ℤ) then Complex.exp ((n : ℂ) * (η : ℂ) * Complex.I) / 2 else 0) +
    (if k = -(n : ℤ) then Complex.exp (-(n : ℂ) * (η : ℂ) * Complex.I) / 2 else 0)

private lemma trigSum_cCos (n : ℕ) (η θ : ℝ) :
    NSOrbit.trigSum n (cCos n η) θ = (Real.cos ((n : ℝ) * (θ + η)) : ℂ) := by
  unfold NSOrbit.trigSum cCos
  have h1 : (n : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    rw [Finset.mem_Icc]; omega
  have h2 : -(n : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    rw [Finset.mem_Icc]; omega
  simp only [smul_eq_mul, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', h1, h2, ↓reduceIte]
  rw [Complex.ofReal_cos, Complex.cos]
  have e1 : Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) *
      (Complex.exp ((n : ℂ) * (η : ℂ) * Complex.I) / 2) =
      Complex.exp (((((n : ℝ) * (θ + η) : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have e2 : Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
      (Complex.exp (-(n : ℂ) * (η : ℂ) * Complex.I) / 2) =
      Complex.exp (-((((n : ℝ) * (θ + η) : ℝ) : ℂ) * Complex.I)) / 2 := by
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2
    push_cast
    ring
  push_cast at e1 e2 ⊢
  rw [e1, e2]
  ring

private lemma trigSum_linear (n : ℕ) (a b : ℂ) (c₁ c₂ : ℤ → ℂ) (θ : ℝ) :
    NSOrbit.trigSum n (fun k => a * c₁ k + b * c₂ k) θ =
      a * NSOrbit.trigSum n c₁ θ + b * NSOrbit.trigSum n c₂ θ := by
  unfold NSOrbit.trigSum
  simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

private lemma continuous_of_eq_trigSum (n : ℕ) (c : ℤ → ℂ) (t : ℝ → ℝ)
    (ht : ∀ θ : ℝ, (t θ : ℂ) = NSOrbit.trigSum n c θ) : Continuous t := by
  have heq : t = fun θ => (NSOrbit.trigSum n c θ).re := by
    ext θ
    have := congrArg Complex.re (ht θ)
    simpa using this
  rw [heq]
  refine Complex.continuous_re.comp ?_
  unfold NSOrbit.trigSum
  refine continuous_finsetSum _ fun k _ => ?_
  simp only [smul_eq_mul]
  exact (Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul continuous_const

private theorem trig_compare_zero
    (hZeros : ∀ (n : ℕ) (c : ℤ → ℂ) (a : ℝ) (S : Finset ℝ),
      (∀ θ ∈ S, θ ∈ Set.Ico a (a + 2 * Real.pi)) →
      (∀ θ ∈ S, NSOrbit.trigSum n c θ = 0) →
      2 * n < S.card →
      ∀ θ : ℝ, NSOrbit.trigSum n c θ = 0)
    (hAlt : ∀ (f : ℝ → ℝ) (N : ℕ) (x : ℕ → ℝ),
      Continuous f →
      (∀ i < N, x i < x (i + 1)) →
      (∀ i ≤ N, 0 < (-1 : ℝ) ^ i * f (x i)) →
      ∃ S : Finset ℝ, S.card = N ∧
        (∀ θ ∈ S, θ ∈ Set.Ioo (x 0) (x N)) ∧
        (∀ θ ∈ S, f θ = 0))
    (n : ℕ) (c : ℤ → ℂ) (t : ℝ → ℝ) (m : ℝ)
    (hn : 1 ≤ n) (hm : 0 < m)
    (ht : ∀ θ : ℝ, (t θ : ℂ) = NSOrbit.trigSum n c θ)
    (hbound : ∀ θ : ℝ, |t θ| ≤ m)
    (hmax : t 0 = m)
    (θ₁ : ℝ) (h0 : 0 ≤ θ₁) (h1 : θ₁ ≤ Real.pi / n) :
    m * Real.cos ((n : ℝ) * θ₁) ≤ t θ₁ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp [hmax]
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · have hmul : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := by field_simp
    rw [hmul, Real.cos_pi]
    linarith [(abs_le.mp (hbound (Real.pi / (n : ℝ)))).1]
  by_contra hlt
  push Not at hlt
  have hg_cont : Continuous (fun η : ℝ =>
      m * Real.cos ((n : ℝ) * (θ₁ + η)) - (1 - (1 - Real.cos ((n : ℝ) * η)) / 2) * t θ₁) := by
    refine (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.add continuous_id)))).sub ?_
    refine (continuous_const.sub ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).div_const 2)).mul continuous_const
  have hg0 : 0 < m * Real.cos ((n : ℝ) * (θ₁ + 0)) -
      (1 - (1 - Real.cos ((n : ℝ) * 0)) / 2) * t θ₁ := by
    simp only [add_zero, mul_zero, Real.cos_zero, sub_self, zero_div, sub_zero, one_mul]
    linarith
  have ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) _ hg0
  let η : ℝ := min (δ / 2) ((Real.pi / (n : ℝ) - θ₁) / 2)
  have hη_pos : 0 < η := by
    refine lt_min (by linarith) ?_
    linarith
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθη_lt : θ₁ + η < Real.pi / (n : ℝ) := by
    have : η ≤ (Real.pi / (n : ℝ) - θ₁) / 2 := min_le_right _ _
    linarith
  have hDθ₁_raw : 0 < m * Real.cos ((n : ℝ) * (θ₁ + η)) -
      (1 - (1 - Real.cos ((n : ℝ) * η)) / 2) * t θ₁ := by
    have hdist : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact hη_lt_δ
    have := hδ hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have hnη_pos : 0 < (n : ℝ) * η := mul_pos hn_pos hη_pos
  have hnη_lt_pi : (n : ℝ) * η < Real.pi := by
    have : (n : ℝ) * (θ₁ + η) < (n : ℝ) * (Real.pi / (n : ℝ)) :=
      mul_lt_mul_of_pos_left hθη_lt hn_pos
    have hmul : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := by field_simp
    nlinarith
  have hcos_lt_one : Real.cos ((n : ℝ) * η) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
      ⟨hnη_pos.le, hnη_lt_pi.le⟩ hnη_pos
  have hneg_one_lt_cos : -1 < Real.cos ((n : ℝ) * η) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hnη_pos.le, hnη_lt_pi.le⟩
      ⟨Real.pi_pos.le, le_refl Real.pi⟩ hnη_lt_pi
  let ε : ℝ := (1 - Real.cos ((n : ℝ) * η)) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt_one : ε < 1 := by dsimp only [ε]; linarith
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_lt_one : 1 - ε < 1 := by linarith
  have hbound_scaled : ∀ θ : ℝ, |(1 - ε) * t θ| < m := by
    intro θ
    rw [abs_mul, abs_of_pos h1mε_pos]
    calc (1 - ε) * |t θ| ≤ (1 - ε) * m := mul_le_mul_of_nonneg_left (hbound θ) h1mε_pos.le
      _ < 1 * m := mul_lt_mul_of_pos_right h1mε_lt_one hm
      _ = m := one_mul m
  let D : ℝ → ℝ := fun θ => m * Real.cos ((n : ℝ) * (θ + η)) - (1 - ε) * t θ
  have hD_cont : Continuous D := by
    have ht_cont : Continuous t := continuous_of_eq_trigSum n c t ht
    exact (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.add continuous_const)))).sub
      (continuous_const.mul ht_cont)
  let x : ℕ → ℝ := fun i =>
    if i = 0 then -η
    else if i = 1 then 0
    else if i = 2 then θ₁
    else -η + ((i - 2 : ℕ) : ℝ) * (Real.pi / (n : ℝ))
  have hx_strict : ∀ i < 2 * n + 2, x i < x (i + 1) := by
    intro i _
    match i with
    | 0 =>
      dsimp only [x]
      norm_num
      linarith
    | 1 =>
      dsimp only [x]
      norm_num
      exact h0'
    | 2 =>
      dsimp only [x]
      norm_num
      linarith
    | i + 3 =>
      rw [show i + 3 + 1 = i + 4 by omega]
      simp only [x, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega, show i + 3 ≠ 2 by omega,
        show i + 4 ≠ 0 by omega, show i + 4 ≠ 1 by omega, show i + 4 ≠ 2 by omega, ↓reduceIte]
      have hsub : (i + 3 - 2 : ℕ) = i + 1 := by omega
      have hsub' : (i + 4 - 2 : ℕ) = i + 2 := by omega
      rw [hsub, hsub']
      push_cast
      have hdiv_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
      linarith
  have hsign : ∀ i ≤ 2 * n + 2, 0 < (-1 : ℝ) ^ i * D (x i) := by
    intro i _
    match i with
    | 0 =>
      simp only [x, ↓reduceIte, pow_zero, one_mul, D, neg_add_cancel, mul_zero, Real.cos_zero,
        mul_one]
      have := (abs_lt.mp (hbound_scaled (-η))).2
      linarith
    | 1 =>
      simp only [x, one_ne_zero, ↓reduceIte, pow_one, D, zero_add, hmax]
      have : Real.cos ((n : ℝ) * η) - (1 - ε) = -ε := by dsimp only [ε]; ring
      nlinarith
    | 2 =>
      simp only [x, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
        even_two.neg_one_pow, one_mul, D]
      exact hDθ₁_raw
    | i + 3 =>
      simp only [x, show i + 3 ≠ 0 by omega, show i + 3 ≠ 1 by omega, show i + 3 ≠ 2 by omega,
        ↓reduceIte, D]
      have hsub : (i + 3 - 2 : ℕ) = i + 1 := by omega
      rw [hsub]
      have harg : (n : ℝ) * (-η + ((i + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ)) + η) =
          ((i + 1 : ℕ) : ℝ) * Real.pi := by
        field_simp
        ring
      rw [harg, Real.cos_nat_mul_pi]
      have hpow : (-1 : ℝ) ^ (i + 3) = (-1 : ℝ) ^ (i + 1) := by
        rw [show i + 3 = (i + 1) + 2 by omega, pow_add]
        norm_num
      rw [hpow]
      have hsq : (-1 : ℝ) ^ (i + 1) * (-1 : ℝ) ^ (i + 1) = 1 := by
        rw [← pow_add, show i + 1 + (i + 1) = 2 * (i + 1) by omega, pow_mul]
        norm_num
      have habs : |(-1 : ℝ) ^ (i + 1) * ((1 - ε) * t (-η + ((i + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ))))| < m := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hbound_scaled _
      have hle := (abs_lt.mp habs).2
      calc 0 < m - (-1 : ℝ) ^ (i + 1) * ((1 - ε) * t (-η + ((i + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ)))) := by linarith
        _ = m * ((-1 : ℝ) ^ (i + 1) * (-1 : ℝ) ^ (i + 1)) -
            (-1 : ℝ) ^ (i + 1) * ((1 - ε) * t (-η + ((i + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ)))) := by
          rw [hsq, mul_one]
        _ = (-1 : ℝ) ^ (i + 1) * (m * (-1 : ℝ) ^ (i + 1) -
            (1 - ε) * t (-η + ((i + 1 : ℕ) : ℝ) * (Real.pi / (n : ℝ)))) := by ring
  obtain ⟨S, hScard, hSmem, hSzero⟩ := hAlt D (2 * n + 2) x hD_cont hx_strict hsign
  have hx0 : x 0 = -η := by simp [x]
  have hxN : x (2 * n + 2) = -η + 2 * Real.pi := by
    simp only [x, show 2 * n + 2 ≠ 0 by omega, show 2 * n + 2 ≠ 1 by omega,
      show 2 * n + 2 ≠ 2 by omega, ↓reduceIte, show 2 * n + 2 - 2 = 2 * n by omega]
    push_cast
    field_simp
  let d : ℤ → ℂ := fun k => (m : ℂ) * cCos n η k + (-((1 - ε : ℝ) : ℂ)) * c k
  have hD_trig : ∀ θ : ℝ, (D θ : ℂ) = NSOrbit.trigSum n d θ := by
    intro θ
    dsimp only [D, d]
    rw [trigSum_linear, trigSum_cCos, ← ht θ]
    push_cast
    ring
  have hS_ico : ∀ θ ∈ S, θ ∈ Set.Ico (-η) (-η + 2 * Real.pi) := by
    intro θ hθ
    have := hSmem θ hθ
    rw [hx0, hxN] at this
    exact ⟨this.1.le, this.2⟩
  have hS_tzero : ∀ θ ∈ S, NSOrbit.trigSum n d θ = 0 := by
    intro θ hθ
    rw [← hD_trig θ, hSzero θ hθ, Complex.ofReal_zero]
  have hD0_eq : D 0 = 0 := by
    have h0_c : NSOrbit.trigSum n d 0 = 0 := hZeros n d (-η) S hS_ico hS_tzero (by omega) 0
    rw [← hD_trig 0] at h0_c
    exact_mod_cast h0_c
  have hD0_neg : D 0 < 0 := by
    dsimp only [D]
    rw [zero_add, hmax]
    have : Real.cos ((n : ℝ) * η) - (1 - ε) = -ε := by dsimp only [ε]; ring
    nlinarith
  linarith

theorem trig_compare_aux
    (hZeros : ∀ (n : ℕ) (c : ℤ → ℂ) (a : ℝ) (S : Finset ℝ),
      (∀ θ ∈ S, θ ∈ Set.Ico a (a + 2 * Real.pi)) →
      (∀ θ ∈ S, NSOrbit.trigSum n c θ = 0) →
      2 * n < S.card →
      ∀ θ : ℝ, NSOrbit.trigSum n c θ = 0)
    (hAlt : ∀ (f : ℝ → ℝ) (N : ℕ) (x : ℕ → ℝ),
      Continuous f →
      (∀ i < N, x i < x (i + 1)) →
      (∀ i ≤ N, 0 < (-1 : ℝ) ^ i * f (x i)) →
      ∃ S : Finset ℝ, S.card = N ∧
        (∀ θ ∈ S, θ ∈ Set.Ioo (x 0) (x N)) ∧
        (∀ θ ∈ S, f θ = 0))
    (n : ℕ) (c : ℤ → ℂ) (t : ℝ → ℝ) (m θ₀ : ℝ)
    (hn : 1 ≤ n) (hm : 0 < m)
    (ht : ∀ θ : ℝ, (t θ : ℂ) = NSOrbit.trigSum n c θ)
    (hbound : ∀ θ : ℝ, |t θ| ≤ m)
    (hmax : t θ₀ = m) :
    ∀ θ : ℝ, |θ - θ₀| ≤ Real.pi / n → m * Real.cos (n * (θ - θ₀)) ≤ t θ := by
  intro θ hθ
  let c' := cTrans c θ₀
  let t' : ℝ → ℝ := fun u => t (u + θ₀)
  have ht' : ∀ u : ℝ, (t' u : ℂ) = NSOrbit.trigSum n c' u := by
    intro u
    rw [trigSum_cTrans]
    exact ht (u + θ₀)
  have hbound' : ∀ u : ℝ, |t' u| ≤ m := fun u => hbound (u + θ₀)
  have hmax' : t' 0 = m := by simp [t', hmax]
  by_cases hsign : 0 ≤ θ - θ₀
  · have hle : θ - θ₀ ≤ Real.pi / n := (abs_le.mp hθ).2
    have hres := trig_compare_zero hZeros hAlt n c' t' m hn hm ht' hbound' hmax' (θ - θ₀) hsign hle
    simpa [t'] using hres
  · push Not at hsign
    let c'' := cRefl c'
    let t'' : ℝ → ℝ := fun u => t' (-u)
    have ht'' : ∀ u : ℝ, (t'' u : ℂ) = NSOrbit.trigSum n c'' u := by
      intro u
      rw [trigSum_cRefl]
      exact ht' (-u)
    have hbound'' : ∀ u : ℝ, |t'' u| ≤ m := fun u => hbound' (-u)
    have hmax'' : t'' 0 = m := by simp [t'', hmax']
    have h0 : 0 ≤ -(θ - θ₀) := by linarith
    have h1 : -(θ - θ₀) ≤ Real.pi / n := by linarith [(abs_le.mp hθ).1]
    have hres := trig_compare_zero hZeros hAlt n c'' t'' m hn hm ht'' hbound'' hmax'' (-(θ - θ₀)) h0 h1
    have hcos : Real.cos ((n : ℝ) * -(θ - θ₀)) = Real.cos ((n : ℝ) * (θ - θ₀)) := by
      rw [mul_neg, Real.cos_neg]
    rw [hcos] at hres
    simpa [t'', t'] using hres

theorem trig_compare (n : ℕ) (c : ℤ → ℂ) (t : ℝ → ℝ) (m θ₀ : ℝ)
    (hn : 1 ≤ n) (hm : 0 < m)
    (ht : ∀ θ : ℝ, (t θ : ℂ) = NSOrbit.trigSum n c θ)
    (hbound : ∀ θ : ℝ, |t θ| ≤ m)
    (hmax : t θ₀ = m) :
    ∀ θ : ℝ, |θ - θ₀| ≤ Real.pi / n → m * Real.cos (n * (θ - θ₀)) ≤ t θ :=
  trig_compare_aux
    NSOrbit.SamplingS0Zeros.trigSum_eq_zero_of_card_zeros_gt
    NSOrbit.SamplingS0Alternate.exists_zeros_of_alternating
    n c t m θ₀ hn hm ht hbound hmax

end NSOrbit.SamplingS0Compare
