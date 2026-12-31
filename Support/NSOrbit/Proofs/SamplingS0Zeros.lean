import NSOrbit.Statements.Sampling

open scoped BigOperators
open Polynomial

namespace NSOrbit.SamplingS0Zeros

private lemma exp_I_injOn_Ico (a : ℝ) :
    Set.InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Set.Ico a (a + 2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  rw [Complex.exp_eq_exp_iff_exists_int] at hEq
  obtain ⟨m, hm⟩ := hEq
  have hI : (θ₁ : ℂ) = (θ₂ : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ)) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [add_mul, mul_assoc]
    exact hm
  have hR : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
    exact_mod_cast hI
  have hlt : (m : ℝ) < 1 := by
    nlinarith [hθ₁.2, hθ₂.1, Real.pi_pos, hR]
  have hgt : (-1 : ℝ) < (m : ℝ) := by
    nlinarith [hθ₁.1, hθ₂.2, Real.pi_pos, hR]
  have hmlt : m < (1 : ℤ) := by exact_mod_cast hlt
  have hmgt : (-1 : ℤ) < m := by exact_mod_cast hgt
  have hm0 : m = 0 := by omega
  subst hm0
  simpa using hR

private lemma exp_mul_trigSum_eq_eval (n : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) * NSOrbit.trigSum n c θ =
      (∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (c ((k : ℤ) - n)) * Polynomial.X ^ k).eval
        (Complex.exp ((θ : ℂ) * Complex.I)) := by
  unfold NSOrbit.trigSum
  rw [Finset.mul_sum, Polynomial.eval_finsetSum]
  refine (Finset.sum_nbij (fun k : ℕ => (k : ℤ) - n) ?_ ?_ ?_ ?_).symm
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ hEq
    dsimp only at hEq
    omega
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    refine ⟨(j + n).toNat, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]
      omega
    · dsimp only
      omega
  · intro k _
    simp only [smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
    rw [mul_comm (c ((k : ℤ) - n))]
    congr 2
    push_cast
    ring

theorem trigSum_eq_zero_of_card_zeros_gt (n : ℕ) (c : ℤ → ℂ) (a : ℝ) (S : Finset ℝ)
    (hS : ∀ θ ∈ S, θ ∈ Set.Ico a (a + 2 * Real.pi))
    (hzero : ∀ θ ∈ S, NSOrbit.trigSum n c θ = 0)
    (hcard : 2 * n < S.card) :
    ∀ θ : ℝ, NSOrbit.trigSum n c θ = 0 := by
  let q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (2 * n + 1), Polynomial.C (c ((k : ℤ) - n)) * Polynomial.X ^ k
  have hdeg : q.natDegree ≤ 2 * n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.mp hk)
  have hinj : Function.Injective (fun x : S => Complex.exp ((x.1 : ℂ) * Complex.I)) := by
    intro x y hxy
    exact Subtype.ext (exp_I_injOn_Ico a (hS x.1 x.2) (hS y.1 y.2) hxy)
  have heval : ∀ x : S, q.eval (Complex.exp ((x.1 : ℂ) * Complex.I)) = 0 := by
    intro x
    have := exp_mul_trigSum_eq_eval n c x.1
    rw [hzero x.1 x.2, mul_zero] at this
    exact this.symm
  have hq : q = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hinj heval
      (by rw [Fintype.card_coe]; exact lt_of_le_of_lt hdeg hcard)
  intro θ
  have h := exp_mul_trigSum_eq_eval n c θ
  change Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) * NSOrbit.trigSum n c θ =
    q.eval (Complex.exp ((θ : ℂ) * Complex.I)) at h
  rw [hq, Polynomial.eval_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

end NSOrbit.SamplingS0Zeros
