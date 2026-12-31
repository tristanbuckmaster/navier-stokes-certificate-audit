import Audit.adjoint.NormsCellAll
import Audit.adjoint.norms

/-!
# `gradient_frame` is a `Frame` that `cell_norms` can use

`gradient_frame.contract` of `norms.lean` is the hypothesis `FrameContract` of `cell_norms.contract`
(`NormsCellAll.lean`). The last example gives data that satisfy the hypotheses of that contract.
`norms.lean` must not import this file.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (root)
open arith.fma_products
open arith.kernels.fma_product (lastError_exact)

namespace adjoint.norms

theorem gradient_frame.frameContract (M : ArithModel) : FrameContract M (gradient_frame M) frame_exact enters := by
  intro mid rad xh qh z x q x0 x1 qd hx hq rn enc frame radii out
  exact gradient_frame.contract M x0 x1 qd hx hq rn enc out

/-- One node, one field, one direction; the test fields have the key `0` and the tangents the key `(1, 0)`, so the two
tables of roots have `N = 1` and `N = 5` points. Stored roots, balls of weight 1 and a run of `cell_norms` with
`gradient_frame`. The proof applies `cell_norms.contract` to these data (`x = 0`, `q = R = 1`, all modes and radii 0,
direction radius 1), so all its hypotheses hold at once. -/
example (M : ArithModel) : ∃ (tw : ℕ → ℤ → ℤ → ComplexF) (b : Ball 1),
    (∀ (N : ℕ) (s j : ℤ), (tw N s j).IsFin ∧ ‖(tw N s j).val - root N (s * j)‖ ≤ 2 * u) ∧
    b.Data M ∧ b.Encl (fun _ => 1) ∧
    ∃ o, o ∈ cell_norms M lastError_exact tw (gradient_frame M) (n := 1) (J := 1) (na := 1) (I := 1) (le_refl 1)
      (fun _ : Fin 1 => (0 : ℤ × ℤ)) (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) (fun _ => float64Zero)
      (fun _ => lit M (1 : ℕ)) (fun _ => lit M (1 : ℕ)) b b b b b (fun _ => 1)
      (fun _ _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ _ => float64Zero)
      (fun _ _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ _ => float64Zero)
      (K0 := 1) (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) := by
  have H := fun N => rounded_roots M N
  choose tw htw using H
  obtain ⟨b, data, encl, hx, hq⟩ := unit_data M
  have near : ∀ _k : Fin 1, |(0 : ℤ × ℤ).1| ≤ 100 ∧ |(0 : ℤ × ℤ).2| ≤ 100 := fun _ => by norm_num
  have tnear : ∀ _k : Fin 1, |((1, 0) : ℤ × ℤ).1| ≤ 100 ∧ |((1, 0) : ℤ × ℤ).2| ≤ 100 := fun _ => by norm_num
  have tnoneg : ∀ _i _j : Fin 1, ((1, 0) : ℤ × ℤ) = -((1, 0) : ℤ × ℤ) → ((1, 0) : ℤ × ℤ) = 0 := fun _ _ h => by
    have a := congrArg Prod.fst h
    simp only [Prod.fst_neg] at a
    omega
  have o1 : (0 : ℤ) ∈ lastError_exact [true] := show _ ↔ _ by simp
  have o2 : (0 : ℤ) ∈ lastError_exact [true, true] := show _ ↔ _ by simp
  obtain ⟨o, run⟩ := cell_norms.exists_result M o1 o2 tw (gradient_frame.exists_result M) (le_refl 1)
    (fun _ : Fin 1 => (0 : ℤ × ℤ)) (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) (n := 1) (by norm_num) (by norm_num)
    (by norm_num) near tnear
    (fun _ => float64Zero) (fun _ => lit M (1 : ℕ)) (fun _ => lit M (1 : ℕ)) b b b b b (I := 1) (fun _ => 1)
    (J := 1) (fun _ _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ _ => float64Zero)
    (fun _ _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ _ => float64Zero)
    (K0 := 1) (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero)
  have small : ‖(0 : ℂ) - ComplexF.val (float64Zero, float64Zero)‖ ≤
      (float64Zero : Float64Val).val + 2 ^ (-1072 : ℤ) := by
    have zz : ComplexF.val (float64Zero, float64Zero) = 0 := by
      apply Complex.ext <;> simp [ComplexF.val, val_float64Zero]
    rw [zz, sub_zero, norm_zero, val_float64Zero, zero_add]
    positivity
  have last_reported : ∀ l s, s ∈ lastError_exact (l ++ [false]) → s ≠ 0 := fun l s h e =>
    Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))
  have kept' : ∀ s, s ∈ lastError_exact [false, true] → s ≠ 0 := fun s h e =>
    Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))
  have T := cell_norms.contract M (gradient_frame.frameContract M) (le_refl 1) (x := fun _ => 0) (q := fun _ => 1)
    (R := fun _ => 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) near
    (fun a b _ => Subsingleton.elim a b) (fun _ _ _ => rfl) tnear (fun a b _ => Subsingleton.elim a b)
    tnoneg htw (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) hx hq hq data data data data data
    (fun _ _ _ _ => nonNegOrInf_zero) (fun _ _ _ _ => nonNegOrInf_zero) (fun _ _ _ => nonNegOrInf_zero)
    (fun _ => Or.inr (by rw [Rat.cast_one, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))) (by simp)
    last_reported kept'
    run encl encl encl encl encl (z := fun _ _ _ _ => 0) (tz := fun _ _ _ _ => 0) (cz := fun _ _ _ => 0)
    (fun _ _ _ _ _ _ => small) (fun _ _ _ _ _ _ => small) (fun _ _ _ _ _ => small) (fun _ _ => rfl) (fun _ => rfl)
  exact ⟨tw, b, htw, data, encl, o, run⟩

#print axioms gradient_frame.frameContract

end adjoint.norms
