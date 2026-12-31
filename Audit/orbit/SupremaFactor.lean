import Audit.orbit.suprema

/-!
# The unused factor of `cell_suprema.over_cell`

`cell_suprema.over_cell` (`orbit/suprema.lean`) concludes `Φ ≤ s` and leaves out the factor `1 + 5e-10` that the node
conclusion of `cell_suprema.contract` has (`orbit/suprema.py:119`). `norms_bounds.contract` (`DefectSweep.lean`) asks
for it: `(1 + 5/10^10) v ≤ stored + 1/10^130` for `far_sup` and `far_gradL3`. No theorem of `orbit/suprema.lean`
concludes this. The theorem below does, with the same assumptions as `over_cell` and the same proof.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common orbit.box

namespace orbit.suprema

theorem cell_suprema.over_cell_factor {K J Nt Nx nt nx : ℕ} (m : Fin K → ℝ) (C : Fin J → ℝ) (m0 : ∀ k, 0 ≤ m k)
    (C0 : ∀ i, 0 ≤ C i) (g : Fin K → Fin J → ℝ → ℝ → ℂ) (h : ℝ → ℝ) (cw : Fin J → ℝ → ℝ)
    (c : Fin K → Fin J → Fin (nt + 1) → Fin (nx + 1) → ℂ) (θt : Fin Nt → ℝ) (θx : Fin Nx → ℝ) (dt dx : ℝ)
    (A : Fin J → Fin Nt → Fin Nx → Fin K → ℂ) (Rρ fx : Fin Nt → ℝ) (s Mt Fb : ℝ)
    (range_t : ∀ i, θt i ∈ Set.Icc 0 Real.pi) (range_x : ∀ i, θx i ∈ Set.Icc 0 Real.pi)
    (dt0 : 0 ≤ dt) (dx0 : 0 ≤ dx) (cover_t : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θt i| ≤ dt)
    (cover_x : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θx i| ≤ dx)
    (test_t : (nt : ℝ) * dt ≤ 3 / 2) (test_x : (nx : ℝ) * dx ≤ 3 / 2)
    (h1 : ∀ y1 ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ h y1)
    (poly : ∀ k i, ∀ y1 ∈ Set.Icc (-1 : ℝ) 1, ∀ y2 ∈ Set.Icc (-1 : ℝ) 1,
      (h y1 : ℂ) * g k i y1 y2 = poly2 (c k i) y1 y2)
    (weight : ∀ i, ∀ y2 ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ cw i y2 ∧ cw i y2 ≤ C i)
    (at_node : ∀ k i τ ξ, g k i (Real.cos (θt τ)) (Real.cos (θx ξ)) = (Rρ τ : ℂ) * A i τ ξ k)
    (R0 : ∀ τ, 0 ≤ Rρ τ) (factor : ∀ τ, h (Real.cos (θt τ)) * Rρ τ ≤ fx τ)
    (nodes : ∀ τ ξ, (1 + 5 / 10 ^ 10) * (1 / (Real.cos ((nt : ℝ) * dt) * Real.cos ((nx : ℝ) * dx)) * fx τ *
        ∑ k, m k * Real.sqrt (∑ i, C i * ‖A i τ ξ k‖ ^ 2)) + 1 / 10 ^ 140 / 2 - Mt * Fb * (3 / 2) / 10 ^ 159 ≤ s)
    {y1 y2 : ℝ} (hy1 : y1 ∈ Set.Icc (-1 : ℝ) 1) (hy2 : y2 ∈ Set.Icc (-1 : ℝ) 1) :
    let Φ := ∑ k, m k * Real.sqrt (∑ i, cw i y2 * ‖g k i y1 y2‖ ^ 2)
    Mt * Fb ≤ 65 * 10 ^ 27 → (1 + 5 / 10 ^ 10) * Φ ≤ s + 1 / 10 ^ 130 := by
  intro Φ
  set N : Fin Nt → Fin Nx → ℝ := fun τ ξ => ∑ k, m k * Real.sqrt (∑ i, C i * ‖A i τ ξ k‖ ^ 2) with hN
  set zx := 1 / (Real.cos ((nt : ℝ) * dt) * Real.cos ((nx : ℝ) * dx)) with hzx
  have nonempty_t : Nonempty (Fin Nt) := by
    obtain ⟨i, -⟩ := cover_t 0 ⟨le_rfl, Real.pi_pos.le⟩; exact ⟨i⟩
  have nonempty_x : Nonempty (Fin Nx) := by
    obtain ⟨i, -⟩ := cover_x 0 ⟨le_rfl, Real.pi_pos.le⟩; exact ⟨i⟩
  obtain ⟨⟨τ, ξ⟩, big⟩ := Finite.exists_max fun p : Fin Nt × Fin Nx => fx p.1 * N p.1 p.2
  have N0 : ∀ τ ξ, 0 ≤ N τ ξ := fun τ ξ => Finset.sum_nonneg fun k _ => mul_nonneg (m0 k) (Real.sqrt_nonneg _)
  have h0 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h y := fun y hy => le_trans zero_le_one (h1 y hy)
  have cosmem : ∀ x : ℝ, Real.cos x ∈ Set.Icc (-1 : ℝ) 1 := fun x => ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have scale : ∀ (k : Fin K) (i : Fin J) (lam : ℝ), 0 ≤ lam → ∀ z : ℂ, ‖(lam : ℂ) * z‖ = lam * ‖z‖ := by
    intro _ _ lam l z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg l]
  have atn : ∀ τ' ξ', ∑ k, m k * Real.sqrt (∑ i, C i *
      ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2) ≤ fx τ * N τ ξ := by
    intro τ' ξ'
    refine le_trans ?_ (big (τ', ξ'))
    have lam0 : 0 ≤ h (Real.cos (θt τ')) * Rρ τ' := mul_nonneg (h0 _ (cosmem _)) (R0 _)
    have each : ∀ k i, ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖
        = h (Real.cos (θt τ')) * Rρ τ' * ‖A i τ' ξ' k‖ := by
      intro k i
      rw [← poly k i _ (cosmem _) _ (cosmem _), at_node, ← mul_assoc, ← Complex.ofReal_mul]
      exact scale k i _ lam0 _
    have key : ∀ k, Real.sqrt (∑ i, C i * ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2)
        = h (Real.cos (θt τ')) * Rρ τ' * Real.sqrt (∑ i, C i * ‖A i τ' ξ' k‖ ^ 2) := by
      intro k
      have e : ∑ i, C i * ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2
          = (h (Real.cos (θt τ')) * Rρ τ') ^ 2 * ∑ i, C i * ‖A i τ' ξ' k‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [each]; ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq lam0]
    have e : ∑ k, m k * Real.sqrt (∑ i, C i * ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2)
        = h (Real.cos (θt τ')) * Rρ τ' * N τ' ξ' := by
      rw [hN]
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [key]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (factor τ') (N0 _ _)
  have p3 := Real.pi_gt_three
  have samp := cell_suprema.sampling m C m0 C0 c θt θx dt dx _ range_t range_x dt0 dx0 cover_t cover_x
    (lt_of_le_of_lt test_t (by linarith)) (lt_of_le_of_lt test_x (by linarith)) atn hy1 hy2
  have low : Φ ≤ ∑ k, m k * Real.sqrt (∑ i, C i * ‖poly2 (c k i) y1 y2‖ ^ 2) := by
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => ?_)) (m0 k)
    have w := weight i y2 hy2
    have e : ‖g k i y1 y2‖ ≤ ‖poly2 (c k i) y1 y2‖ := by
      rw [← poly k i y1 hy1 y2 hy2, scale k i _ (h0 y1 hy1)]
      exact le_mul_of_one_le_left (norm_nonneg _) (h1 y1 hy1)
    exact mul_le_mul w.2 (pow_le_pow_left₀ (norm_nonneg _) e 2) (sq_nonneg _) (C0 i)
  have Φle : Φ ≤ zx * fx τ * N τ ξ := by
    refine (low.trans samp).trans_eq ?_
    rw [hzx, div_div]; ring
  have Φ0 : 0 ≤ Φ := Finset.sum_nonneg fun k _ => mul_nonneg (m0 k) (Real.sqrt_nonneg _)
  have main : (1 + 5 / 10 ^ 10) * Φ + 1 / 10 ^ 140 / 2 - Mt * Fb * (3 / 2) / 10 ^ 159 ≤ s := by
    refine le_trans ?_ (nodes τ ξ)
    exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left Φle (by norm_num)) le_rfl) _

  intro size
  have k : (65 * 10 ^ 27 : ℝ) * (3 / 2) / 10 ^ 159 ≤ 1 / 10 ^ 130 := by norm_num
  have h2 : Mt * Fb * (3 / 2) / 10 ^ 159 ≤ 65 * 10 ^ 27 * (3 / 2) / 10 ^ 159 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right size (by norm_num)) (by norm_num)
  have c0 : (0 : ℝ) ≤ 1 / 10 ^ 140 / 2 := by norm_num
  linarith only [main, h2, k, c0]

end orbit.suprema
