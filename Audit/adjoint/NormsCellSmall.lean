import Audit.adjoint.NormsCellHelp

/-!
# `cell_norms`: a field with tiny numbers has a tiny norm

For the skipped line 232 (all squares of an adjoint are 0), used in `NormsCellTests.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

/-- A field whose numbers are all tiny has a tiny `v`. -/
lemma v_small {C n K : ℕ} {keys : Fin K → ℤ × ℤ} (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
    (K2000 : K ≤ 2000) (C9 : C ≤ 9) (nodes : n ≤ 10000) {z : Fin C → Fin n → Fin K → ℂ} {cc : Fin C → Fin n → ℝ}
    {W2 W4 : Fin n → ℝ} (cc0 : ∀ c nd, 0 ≤ cc c nd)
    (small : ∀ c nd k, Real.sqrt (cc c nd) * ‖z c nd k‖ ≤ 1 / 10 ^ 112)
    (h2 : ∀ nd, 0 ≤ W2 nd ∧ W2 nd ≤ 10 ^ 60) (h4 : ∀ nd, 0 ≤ W4 nd ∧ W4 nd ≤ 10 ^ 60) :
    v_exact keys z cc W2 W4 ≤ 1 / 10 ^ 80 := by
  have pi0 : 0 < 2 * Real.pi := by positivity
  have size : ∀ g nd (a : ℝ), Gsize keys z cc g nd a ≤ 1 / 10 ^ 107 := by
    intro g nd a
    have one : ∀ c, Real.sqrt (cc c nd) * ‖gfun keys z g c nd a‖ ≤ 4000 * (1 / 10 ^ 112) := by
      intro c
      have b : ‖gfun keys z g c nd a‖ ≤ ∑ p ∈ members keys g, ‖z c nd p.1‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        unfold exactMode
        split_ifs
        · rw [Complex.norm_conj]
        · exact le_rfl
      refine (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun p _ => small c nd p.1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have a := Finset.card_le_univ (members keys g)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at a
      exact_mod_cast (show (members keys g).card ≤ 4000 by omega)
    have sq : ∑ c, cc c nd * ‖gfun keys z g c nd a‖ ^ 2 ≤
        (∑ c, Real.sqrt (cc c nd) * ‖gfun keys z g c nd a‖) ^ 2 := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_))
        (Finset.sum_sq_le_sq_sum_of_nonneg fun c _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow, Real.sq_sqrt (cc0 c nd)]
    have S0 : 0 ≤ ∑ c, Real.sqrt (cc c nd) * ‖gfun keys z g c nd a‖ :=
      Finset.sum_nonneg fun c _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    unfold Gsize
    refine (Real.sqrt_le_sqrt sq).trans ?_
    rw [Real.sqrt_sq S0]
    refine (Finset.sum_le_sum fun c _ => one c).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have a : (C : ℝ) * (4000 * (1 / 10 ^ 112)) ≤ 9 * (4000 * (1 / 10 ^ 112)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast C9) (by positivity)
    refine a.trans ?_
    norm_num
  have bound : ∀ (p : ℕ) (W : Fin n → ℝ), (∀ nd, 0 ≤ W nd ∧ W nd ≤ 10 ^ 60) → ∀ g,
      0 ≤ Ip keys z cc W p g ∧ Ip keys z cc W p g ≤ 10000 * (10 ^ 60 * (1 / 10 ^ 107) ^ p) := by
    intro p W hW g
    have G0 : ∀ nd a, 0 ≤ Gsize keys z cc g nd a ^ p := fun nd a => pow_nonneg (Real.sqrt_nonneg _) _
    have I0 : ∀ nd, 0 ≤ (∫ a in (0 : ℝ)..(2 * Real.pi), Gsize keys z cc g nd a ^ p) / (2 * Real.pi) := fun nd =>
      div_nonneg (intervalIntegral.integral_nonneg pi0.le fun a _ => G0 nd a) pi0.le
    have I1 : ∀ nd, (∫ a in (0 : ℝ)..(2 * Real.pi), Gsize keys z cc g nd a ^ p) / (2 * Real.pi) ≤
        (1 / 10 ^ 107) ^ p := by
      intro nd
      rw [div_le_iff₀ pi0]
      have a := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (C := (1 / 10 ^ 107) ^ p) (f := fun a => Gsize keys z cc g nd a ^ p) (fun a _ => by
          rw [Real.norm_of_nonneg (G0 nd a)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (size g nd a) p)
      rw [sub_zero, abs_of_pos pi0] at a
      exact (le_abs_self _).trans a
    refine ⟨Finset.sum_nonneg fun nd _ => mul_nonneg (hW nd).1 (I0 nd), ?_⟩
    refine (Finset.sum_le_sum fun nd _ =>
      mul_le_mul (hW nd).2 (I1 nd) (I0 nd) (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nodes) (by positivity)
  have group : ∀ g, (if 0 < labelAt keys g then (2 : ℝ) else 1) *
      (Ip keys z cc W2 2 g ^ (1 / 6 : ℝ) * Ip keys z cc W4 4 g ^ (1 / 6 : ℝ)) ≤ 2 * (1 / 10 ^ 85) := by
    intro g
    obtain ⟨a0, a1⟩ := bound 2 W2 h2 g
    obtain ⟨b0, b1⟩ := bound 4 W4 h4 g
    have a2 : Ip keys z cc W2 2 g ≤ 1 / 10 ^ 149 := a1.trans (by norm_num)
    have b2 : Ip keys z cc W4 4 g ≤ 1 / 10 ^ 250 / 10 ^ 114 := b1.trans (by norm_num)
    have X : Ip keys z cc W2 2 g ^ (1 / 6 : ℝ) * Ip keys z cc W4 4 g ^ (1 / 6 : ℝ) ≤ 1 / 10 ^ 85 := by
      rw [← Real.mul_rpow a0 b0]
      have c : Ip keys z cc W2 2 g * Ip keys z cc W4 4 g ≤ (1 / 10 ^ 85) ^ 6 := by
        refine (mul_le_mul a2 b2 b0 (by positivity)).trans ?_
        norm_num
      refine (Real.rpow_le_rpow (mul_nonneg a0 b0) c (by norm_num)).trans (le_of_eq ?_)
      rw [show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have P0 : 0 ≤ Ip keys z cc W2 2 g ^ (1 / 6 : ℝ) * Ip keys z cc W4 4 g ^ (1 / 6 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg a0 _) (Real.rpow_nonneg b0 _)
    exact mul_le_mul (by split_ifs <;> norm_num) X P0 zero_le_two
  unfold v_exact
  refine (Finset.sum_le_sum fun g _ => group g).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have G102 := card_labels_le keys near
  have a : ((labels keys).card : ℝ) * (2 * (1 / 10 ^ 85)) ≤ 102 * (2 * (1 / 10 ^ 85)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast G102) (by positivity)
  refine a.trans ?_
  norm_num

/-- A sum over the groups of `k₁ + k₂` in the order of `np.unique`. -/
lemma sum_kinds (s : Finset ℤ) (f : ℤ → ℝ) : ∑ n ∈ s, f n = ∑ g : Fin s.card, f (s.orderEmbOfFin rfl g) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.sum_map]
  rfl

end NC

end adjoint.norms
