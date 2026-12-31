import NSOrbit.Statements.Sampling

namespace NSOrbit.SamplingS1Cos

private lemma trigSum_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (d : ℤ → ℂ) (θ : ℝ) :
    NSOrbit.trigSum m₂ (fun k => if |k| ≤ (m₁ : ℤ) then d k else 0) θ = NSOrbit.trigSum m₁ d θ := by
  unfold NSOrbit.trigSum
  have hsub : Finset.Icc (-(m₁ : ℤ)) m₁ ⊆ Finset.Icc (-(m₂ : ℤ)) m₂ := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hle : |k| ≤ (m₁ : ℤ) := abs_le.mpr hk
    simp [hle]
  · intro k _ hk
    simp only [Finset.mem_Icc] at hk
    have hnot : ¬ |k| ≤ (m₁ : ℤ) := fun hle => hk (abs_le.mp hle)
    simp [hnot]

private lemma trigSum_add (m : ℕ) (d₁ d₂ : ℤ → ℂ) (θ : ℝ) :
    NSOrbit.trigSum m (fun k => d₁ k + d₂ k) θ = NSOrbit.trigSum m d₁ θ + NSOrbit.trigSum m d₂ θ := by
  unfold NSOrbit.trigSum
  simp only [smul_add, Finset.sum_add_distrib]

private lemma trigSum_const_mul (m : ℕ) (a : ℂ) (d : ℤ → ℂ) (θ : ℝ) :
    NSOrbit.trigSum m (fun k => a * d k) θ = a * NSOrbit.trigSum m d θ := by
  unfold NSOrbit.trigSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul]
  ring

private lemma trigSum_finset_sum {α : Type*} (s : Finset α) (m : ℕ) (d : α → ℤ → ℂ) (θ : ℝ) :
    NSOrbit.trigSum m (fun k => ∑ a ∈ s, d a k) θ = ∑ a ∈ s, NSOrbit.trigSum m (d a) θ := by
  unfold NSOrbit.trigSum
  simp only [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma trigSum_shift (m : ℕ) (d : ℤ → ℂ) (s : ℤ) (hs : |s| ≤ 1) (θ : ℝ) :
    Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I) * NSOrbit.trigSum m d θ =
      NSOrbit.trigSum (m + 1) (fun j => if |j - s| ≤ (m : ℤ) then d (j - s) else 0) θ := by
  unfold NSOrbit.trigSum
  have hs_bounds := abs_le.mp hs
  let S : Finset ℤ := (Finset.Icc (-(m : ℤ)) m).image (fun k => k + s)
  have hsub : S ⊆ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hle : |k| ≤ (m : ℤ) := abs_le.mpr hk
    simp only [add_sub_cancel_right, hle, ↓reduceIte, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro j _ hj
    have hnot : ¬ |j - s| ≤ (m : ℤ) := by
      intro hle
      apply hj
      refine Finset.mem_image.mpr ⟨j - s, Finset.mem_Icc.mpr (abs_le.mp hle), sub_add_cancel j s⟩
    simp [hnot]

private lemma trigSum_mul_cos (m : ℕ) (d : ℤ → ℂ) :
    ∃ d' : ℤ → ℂ, ∀ θ : ℝ, NSOrbit.trigSum (m + 1) d' θ = ((Real.cos θ : ℝ) : ℂ) * NSOrbit.trigSum m d θ := by
  let d₁ : ℤ → ℂ := fun j => if |j - 1| ≤ (m : ℤ) then d (j - 1) else 0
  let d₂ : ℤ → ℂ := fun j => if |j - (-1)| ≤ (m : ℤ) then d (j - (-1)) else 0
  refine ⟨fun j => (1 / 2 : ℂ) * (d₁ j + d₂ j), fun θ => ?_⟩
  rw [trigSum_const_mul, trigSum_add]
  have h1 := trigSum_shift m d 1 (by norm_num) θ
  have h2 := trigSum_shift m d (-1) (by norm_num) θ
  change (1 / 2 : ℂ) *
      (NSOrbit.trigSum (m + 1) (fun j => if |j - 1| ≤ (m : ℤ) then d (j - 1) else 0) θ +
       NSOrbit.trigSum (m + 1) (fun j => if |j - (-1)| ≤ (m : ℤ) then d (j - (-1)) else 0) θ) = _
  rw [← h1, ← h2, Complex.ofReal_cos, Complex.cos]
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul]
  ring

private lemma exists_trigSum_cos_pow (k : ℕ) :
    ∃ d : ℤ → ℂ, ∀ θ : ℝ, NSOrbit.trigSum k d θ = ((Real.cos θ ^ k : ℝ) : ℂ) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun θ => ?_⟩
    simp [NSOrbit.trigSum]
  | succ k ih =>
    rcases ih with ⟨d, hd⟩
    rcases trigSum_mul_cos k d with ⟨d', hd'⟩
    refine ⟨d', fun θ => ?_⟩
    rw [hd', hd]
    push_cast
    ring

theorem exists_trigSum_eq_eval_cos (P : Polynomial ℝ) (m : ℕ) (hdeg : P.natDegree ≤ m) :
    ∃ d : ℤ → ℂ, ∀ θ : ℝ, NSOrbit.trigSum m d θ = ((P.eval (Real.cos θ) : ℝ) : ℂ) := by
  let term : ℕ → ℤ → ℂ := fun k j =>
    ((P.coeff k : ℝ) : ℂ) * (if |j| ≤ (k : ℤ) then (exists_trigSum_cos_pow k).choose j else 0)
  refine ⟨fun j => ∑ k ∈ Finset.range (m + 1), term k j, fun θ => ?_⟩
  rw [trigSum_finset_sum]
  have heval : P.eval (Real.cos θ) = ∑ k ∈ Finset.range (m + 1), P.coeff k * (Real.cos θ) ^ k :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (Real.cos θ)
  rw [heval]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  change NSOrbit.trigSum m
      (fun j => ((P.coeff k : ℝ) : ℂ) * (if |j| ≤ (k : ℤ) then (exists_trigSum_cos_pow k).choose j else 0)) θ = _
  rw [trigSum_const_mul, trigSum_mono hkm, (exists_trigSum_cos_pow k).choose_spec θ]
  push_cast
  rfl

end NSOrbit.SamplingS1Cos
