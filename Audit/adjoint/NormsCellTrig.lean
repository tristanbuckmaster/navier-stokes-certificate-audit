import Audit.adjoint.NormsCellSteps

/-!
# `l3_bound`: the sizes at the samples

For one group: the exact size `Gsize` at the angle `2 pi s / N` is the sum that the program forms, and the two numbers
`I_2`, `I_4` of the page are the means over the `N = 2 width - 1` samples.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root rv cv)
open adjoint.norms_stage (UP)
open arith.fma_products
open adjoint.norms.NC

namespace adjoint.norms

namespace NC

variable {C n K : ℕ} (keys : Fin K → ℤ × ℤ) (z : Fin C → Fin n → Fin K → ℂ) (cc : Fin C → Fin n → ℝ)

lemma sample_value (g : Fin (labels keys).card) (nd : Fin n) (N s : ℕ) :
    Gsize keys z cc g nd (2 * Real.pi * (s : ℕ) / N) = Real.sqrt (∑ c, cc c nd * ‖∑ p : members keys g,
      root N ((s : ℤ) * (place keys g p.1 : ℤ)) * exactMode (z c nd) p.1‖ ^ 2) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun c _ => ?_)
  have shift : gfun keys z g c nd (2 * Real.pi * (s : ℕ) / N) =
      root N ((s : ℤ) * lowest keys g) * ∑ p : members keys g,
        root N ((s : ℤ) * (place keys g p.1 : ℤ)) * exactMode (z c nd) p.1 := by
    unfold gfun
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (members keys g)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, ← root_add, ← mul_add, ← angle_eq keys p.2, mul_comm]
    congr 1
    unfold root
    congr 1
    push_cast; ring
  rw [shift, norm_mul, norm_root, one_mul]

lemma trig_size (cc0 : ∀ c nd, 0 ≤ cc c nd) (g : Fin (labels keys).card) (nd : Fin n) :
    IsTrig (gwidth keys - 1) (fun a => ((Gsize keys z cc g nd a ^ 2 : ℝ) : ℂ)) := by
  have e : (fun a => ((Gsize keys z cc g nd a ^ 2 : ℝ) : ℂ)) = fun a => ∑ c : Fin C, ∑ p ∈ members keys g,
      ∑ q ∈ members keys g, ((cc c nd : ℂ) * exactMode (z c nd) p * (starRingEnd ℂ) (exactMode (z c nd) q)) *
        Complex.exp (((((angleOf (modeOf keys p) - angleOf (modeOf keys q) : ℤ) : ℝ) * a : ℝ) : ℂ) *
          Complex.I) := by
    funext a
    unfold Gsize
    rw [Real.sq_sqrt (Finset.sum_nonneg fun c _ => mul_nonneg (cc0 c nd) (sq_nonneg _))]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Complex.mul_conj']
    unfold gfun
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have x : Complex.exp ((((angleOf (modeOf keys p) : ℝ) - (angleOf (modeOf keys q) : ℝ)) : ℂ) * (a : ℂ) *
        Complex.I) = Complex.exp ((((angleOf (modeOf keys p) : ℝ) * a : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((angleOf (modeOf keys q) : ℝ) * a : ℝ) : ℂ) * -Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    push_cast at x ⊢
    rw [x]
    ring
  rw [e]
  refine IsTrig.sum _ fun c _ => IsTrig.sum _ fun p hp => IsTrig.sum _ fun q hq => IsTrig.char _ _ ?_
  rw [angle_eq keys hp, angle_eq keys hq]
  have a := place_lt keys hp
  have b := place_lt keys hq
  rw [abs_le]
  omega

lemma Ip_samples (cc0 : ∀ c nd, 0 ≤ cc c nd) (g : Fin (labels keys).card) (V : Fin n → ℝ) {N : ℕ}
    (hN : N = 2 * gwidth keys - 1) (Gs : Fin n → Fin N → ℝ)
    (hGs : ∀ nd (s : Fin N), Gsize keys z cc g nd (2 * Real.pi * (s : ℕ) / N) = Gs nd s) :
    Ip keys z cc V 2 g = ∑ nd, V nd * ((∑ s, Gs nd s ^ 2) / N) ∧
    Ip keys z cc V 4 g = ∑ nd, V nd * ((∑ s, Gs nd s ^ 4) / N) := by
  have W1 : 1 ≤ gwidth keys := Nat.succ_le_succ (Nat.zero_le _)
  have N0 : 0 < N := by omega
  have q2 : ∀ nd, (∑ s, Gs nd s ^ 2) / N =
      (∫ a in (0 : ℝ)..(2 * Real.pi), Gsize keys z cc g nd a ^ 2) / (2 * Real.pi) := by
    intro nd
    simp only [← hGs]
    exact quadrature (D := gwidth keys - 1) N0 (by omega) (trig_size keys z cc cc0 g nd)
  have q4 : ∀ nd, (∑ s, Gs nd s ^ 4) / N =
      (∫ a in (0 : ℝ)..(2 * Real.pi), Gsize keys z cc g nd a ^ 4) / (2 * Real.pi) := by
    intro nd
    simp only [← hGs]
    refine quadrature (F := fun a => Gsize keys z cc g nd a ^ 4)
      (D := (gwidth keys - 1) + (gwidth keys - 1)) N0 (by omega) ?_
    have e : (fun a => ((Gsize keys z cc g nd a ^ 4 : ℝ) : ℂ)) = fun a =>
        ((Gsize keys z cc g nd a ^ 2 : ℝ) : ℂ) * ((Gsize keys z cc g nd a ^ 2 : ℝ) : ℂ) := by
      funext a; push_cast; ring
    rw [e]
    exact (trig_size keys z cc cc0 g nd).mul (trig_size keys z cc cc0 g nd)
  constructor
  · exact Finset.sum_congr rfl fun nd _ => by rw [q2]
  · exact Finset.sum_congr rfl fun nd _ => by rw [q4]

end NC

end adjoint.norms
