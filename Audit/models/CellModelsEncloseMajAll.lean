import Audit.models.CellModelsEncloseMajPhase
import Audit.models.CellModelsEncloseBound

/-!
# `models/cell_models.py`, `majorants`: the contract

The rounded entry (`majorants.rounding`) and the mathematics (`majorants.bound`). Then one step that the page
needs for the symmetric part `S`: there the exact amplitude is not one of the functions `amp_fun`, but its norm is
at most the number `amp`, and the same bound holds.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

theorem majorants.contract : majorants.Contract := ⟨majorants.rounding_proof, majorants.bound_proof⟩

/-- The bound of `majorants.bound` for any vector `X` whose norm is at most the amplitude part `amp`, and for the
model alone. The hypotheses are those of `majorants.bound` without the amplitudes. -/
theorem majorants.bound_of_norm (m d : ℕ) (p : Fin m → Fin (d + 1) → Fin (d + 1) → ℂ) (ν1 ν2 : Fin (d + 1) → ℝ)
    (n : Fin 11 → ℝ) (w β : ℝ) (urho uz logW : ℂ) (X : Fin m → ℂ) (amp : ℝ) (v1 : ∀ a, 0 ≤ ν1 a)
    (v2 : ∀ b, 0 ≤ ν2 b) (hrho : halfAxes urho ≤ n 2) (hz : halfAxes uz ≤ n 3) (hlog : |logW.im| / 2 ≤ n 10)
    (hX : l2 X ≤ amp) :
    let phase := Complex.exp (Complex.I * ((w * (β / 2) : ℝ) : ℂ) * logW)
    let model := ∑ a, ∑ b, (∑ c, ‖p c a b‖) * (ν1 a * ν2 b) * n 2 ^ a.val * n 3 ^ b.val
    l2 (fun c => X c * phase - model_fun (p c) ν1 ν2 urho uz) ≤ amp * Real.exp (|w| * |β| * n 10) + model ∧
      l2 (fun c => model_fun (p c) ν1 ν2 urho uz) ≤ model := by
  intro phase model
  -- the model alone: `majorants.bound` with no amplitude
  have alone : l2 (fun c => model_fun (p c) ν1 ν2 urho uz) ≤ model := by
    obtain ⟨n', hn'⟩ : ∃ n' : Fin 11 → ℝ, n' = ![1, 1, n 2, n 3, 1, 1, 1, 1, 1, 1, n 10] := ⟨_, rfl⟩
    have h := (majorants.bound_proof m 0 0 d (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) p ν1 ν2 n' w β 0 0 urho uz 1 1 0 0 logW (fun _ k => k.elim0) v1 v2
      (by norm_num [hn', halfAxes]) (by norm_num [hn', halfAxes]) (by simpa [hn'] using hrho)
      (by simpa [hn'] using hz) (by simp [hn']) (by simp [hn']) (by simp [hn'])
      (fun _ h => absurd h (lt_irrefl _)) (by simp [hn']) (by simp [hn']) (by simpa [hn'] using hlog)).1
    have h' : l2 (fun c : Fin m => amp_fun (fun (_ : Fin 0) (_ : Fin 0) => (0 : ℂ)) 0 0 0 0 0 0 1 1 0 0 * phase
          - model_fun (p c) ν1 ν2 urho uz)
        ≤ Real.sqrt (∑ _c : Fin m, maj_comp n' (fun (_ : Fin 0) (_ : Fin 0) => (0 : ℝ)) 0 0 0 0 ^ 2)
            * Real.exp (|w| * |β| * n' 10)
          + ∑ a, ∑ b, (∑ c, ‖p c a b‖) * (ν1 a * ν2 b) * n' 2 ^ a.val * n' 3 ^ b.val := h
    have e1 : (fun c : Fin m => amp_fun (fun (_ : Fin 0) (_ : Fin 0) => (0 : ℂ)) 0 0 0 0 0 0 1 1 0 0 * phase
          - model_fun (p c) ν1 ν2 urho uz) = fun c => -model_fun (p c) ν1 ν2 urho uz := by
      funext c
      simp [amp_fun]
    have neg : l2 (fun c => -model_fun (p c) ν1 ν2 urho uz) = l2 (fun c => model_fun (p c) ν1 ν2 urho uz) := by
      unfold l2; congr 1
      exact Finset.sum_congr rfl fun c _ => by rw [norm_neg]
    have am : Real.sqrt (∑ _c : Fin m, maj_comp n' (fun (_ : Fin 0) (_ : Fin 0) => (0 : ℝ)) 0 0 0 0 ^ 2) = 0 := by
      simp [maj_comp]
    have e2 : n' 2 = n 2 := by simp [hn']
    have e3 : n' 3 = n 3 := by simp [hn']
    rw [e1, neg, am, zero_mul, zero_add, e2, e3] at h'
    exact h'
  refine ⟨?_, alone⟩
  have ph : ‖phase‖ ≤ Real.exp (|w| * |β| * n 10) := by
    show ‖Complex.exp (Complex.I * ((w * (β / 2) : ℝ) : ℂ) * logW)‖ ≤ _
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e : (Complex.I * ((w * (β / 2) : ℝ) : ℂ) * logW).re = -(w * (β / 2) * logW.im) := by
      rw [mul_assoc, Complex.I_mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [e]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_two]
    have e2 : |w| * (|β| / 2) * |logW.im| = |w| * |β| * (|logW.im| / 2) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hlog (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have first : l2 (fun c => X c * phase) ≤ amp * Real.exp (|w| * |β| * n 10) := by
    have e : (fun c => X c * phase) = fun c => phase * X c := by funext c; ring
    have h1 : l2 (fun c => phase * X c) = ‖phase‖ * l2 X := by
      unfold l2
      have h2 : ∑ c, ‖phase * X c‖ ^ 2 = ‖phase‖ ^ 2 * ∑ c, ‖X c‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [norm_mul, mul_pow]
      rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [e, h1, mul_comm amp]
    exact mul_le_mul ph hX (l2_nonneg _) (Real.exp_pos _).le
  have tri := l2_add_le (fun c => X c * phase) (fun c => -model_fun (p c) ν1 ν2 urho uz)
  have neg : l2 (fun c => -model_fun (p c) ν1 ν2 urho uz) = l2 (fun c => model_fun (p c) ν1 ν2 urho uz) := by
    unfold l2; congr 1
    exact Finset.sum_congr rfl fun c _ => by rw [norm_neg]
  simp only [← sub_eq_add_neg] at tri
  linarith

/-- The hypotheses of `majorants.bound_of_norm` hold together. -/
example : ∃ (ν1 ν2 : Fin 1 → ℝ) (n : Fin 11 → ℝ) (urho uz logW : ℂ) (X : Fin 1 → ℂ) (amp : ℝ),
    (∀ a, 0 ≤ ν1 a) ∧ (∀ b, 0 ≤ ν2 b) ∧ halfAxes urho ≤ n 2 ∧ halfAxes uz ≤ n 3 ∧ |logW.im| / 2 ≤ n 10 ∧
      l2 X ≤ amp :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 1, 0, 0, 0, fun _ => 0, 0, fun _ => zero_le_one, fun _ => zero_le_one,
    by norm_num [halfAxes], by norm_num [halfAxes], by simp, by simp [l2]⟩

#print axioms majorants.contract
#print axioms majorants.bound_of_norm

end models.cell_models
