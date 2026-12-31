import Audit.adjoint.AdjointCellRemainderProof
import Audit.adjoint.AdjointCellValueBase

/-!
The hypotheses of `cell_bounds.remainder_rounding.contract` can hold together, with numbers that are not all zero: one
node, one sample, one key `(0, 0)`, `x = 0`, `q = 1`, `r = 1`, both tables 1, all fields 0, one call of `add` with the
ball of radius 0 about 1, all weights of the nodes 1, the weights of the modes 8 and `g = 1`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

example (M : ArithModel) : True := by
  have one : NonNegOrInf float64One := nonNegOrInf_of_fin isFin_float64One (by rw [val_float64One]; norm_num)
  have zero : NonNegOrInf float64Zero := nonNegOrInf_zero
  have cv : ComplexF.val (float64One, float64Zero) = 1 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64One, val_float64Zero]
  have rt0 : TwoStep.rt 1 0 = 1 := by
    unfold TwoStep.rt
    simp
  obtain ⟨ef, ev, en⟩ := cell_bounds.lit_nat M (m := 8) (by norm_num)
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have un := u_nonneg
  have two_u : ∀ a : ℝ, 0 ≤ a → 0 ≤ 2 * u * a := fun a a0 => mul_nonneg (mul_nonneg zero_le_two un) a0
  have _h := cell_bounds.remainder_rounding.contract M (fun _ => pure 1) 1 1 1 0 0 1 3
    (fun _ _ _ _ => float64Zero) (fun _ _ _ _ => float64Zero) (fun _ => float64Zero) (fun _ => float64One)
    (fun _ => float64One) (fun _ _ => ![float64One, float64Zero]) (fun _ _ => (float64One, float64Zero))
    (fun _ => (0, 0)) (fun _ => false) (fun _ => (0, 0))
    (fun _ _ _ => some ((float64One, float64Zero), float64Zero)) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => false) (fun _ _ _ => (float64Zero, float64Zero))
    (fun _ _ _ => float64Zero) (fun _ _ _ => 0) (fun _ _ => lit M ((8 : ℕ) : ℝ)) (fun _ => float64One)
    (fun _ => float64One) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ => float64Zero) (fun _ _ => float64Zero)
    (fun _ _ => float64Zero) (fun _ _ => float64Zero) float64One (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (Function.injective_of_subsingleton _) (fun _ => Or.inr ⟨by norm_num, le_rfl⟩) (fun _ => by decide)
    (fun _ => by simp)
    (fun n k => by
      have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      have hn : n = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst hk hn
      refine ⟨isFin_float64One, isFin_float64Zero, ?_⟩
      have a : (⟨(![float64One, float64Zero] 0 : Float64Val).val, (![float64One, float64Zero] 1 : Float64Val).val⟩ :
          ℂ) = 1 := cv
      have b : TwoStep.rt 1 (-((((0 : Fin (0 + 1)) : ℕ) : ℤ) * (((0 : Fin 1) : ℕ) : ℤ))) = 1 := by
        simpa using rt0
      rw [a, b]
      simp only [Nat.cast_one, div_one, sub_self, norm_zero]
      positivity)
    (fun i n => by
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      have hn : n = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst hi hn
      refine ⟨⟨isFin_float64One, isFin_float64Zero⟩, ?_⟩
      have b : TwoStep.rt 1 (-(((((0 : Fin (2 * 0 + 1)) : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * (((0 : Fin 1) : ℕ) : ℤ))) = 1 := by
        simpa using rt0
      rw [b, cv]
      simp only [Nat.cast_one, div_one, sub_self, norm_zero]
      positivity)
    (fun _ s h => by rw [show s = 1 from h]; decide) (fun s h => by rw [show s = 1 from h]; decide)
    (fun _ => ⟨isFin_float64Zero, by norm_num, by simp [val_float64Zero]⟩)
    (fun _ => ⟨isFin_float64One, one_pos, by norm_num, by
      rw [val_float64One, sub_self, abs_zero]; exact two_u _ zero_le_one⟩)
    (fun _ => ⟨isFin_float64One, by norm_num, by norm_num, by
      rw [val_float64One, sub_self, abs_zero]; exact two_u _ zero_le_one⟩)
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
    ⟨fun _ _ => ⟨zero, zero⟩, fun _ _ _ _ _ _ => by simp [val_float64Zero]⟩
    ⟨fun _ _ => ⟨zero, zero⟩, fun _ _ _ _ _ _ => by simp [val_float64Zero]⟩
    (fun _ _ _ => by norm_num)
    (fun _ _ _ => ⟨⟨zero, fun _ _ => by rw [cv, sub_self, norm_zero, val_float64Zero]⟩, rfl, rfl⟩)
    (fun _ _ _ h => by simp at h)
    (fun c _ => ⟨en, fun _ => by
      rw [ev]
      have h : cell_bounds.hExact 3 (0, 0) c ≤ 8 := by
        unfold cell_bounds.hExact
        fin_cases c <;> norm_num
      have h0 : 0 ≤ cell_bounds.hExact 3 (0, 0) c := by
        unfold cell_bounds.hExact
        fin_cases c <;> norm_num
      have := mul_le_of_le_one_left h0 (one_sub_u_le_one)
      push_cast
      linarith⟩)
    (fun _ => ⟨zero_le_one, by norm_num, by norm_num, one, fun _ => by
      rw [val_float64One, one_pow, mul_one, mul_one]
      exact pow_le_one₀ one_sub_u_nonneg one_sub_u_le_one, one, fun _ => by rw [val_float64One]⟩)
    one (fun _ => by
      rw [val_float64One]
      refine ⟨?_, le_rfl⟩
      unfold cell_bounds.gA
      rw [Nat.cast_one, Real.sqrt_one]
      linarith)
  trivial

end adjoint.adjoint_defect
