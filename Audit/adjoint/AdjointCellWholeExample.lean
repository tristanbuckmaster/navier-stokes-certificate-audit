import Audit.adjoint.AdjointCellWhole

/-!
The hypotheses of `cell_bounds.contract` can hold together: one piece with one node, one sample, one key `(0, 0)`,
one potential key, one adjoint key, one tangent and one block; `x = 0`, `q = 1`, `r = 1`, the tables 1, all fields 0,
one call of `add` with the ball of radius 0 about 1, all weights of the nodes 1, the weights of the modes 8, `g = 1`,
`lastError` always reporting 1.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

example (M : ArithModel) : True := by
  have one : NonNegOrInf float64One := nonNegOrInf_of_fin isFin_float64One (by rw [val_float64One]; norm_num)
  have zero : NonNegOrInf float64Zero := nonNegOrInf_zero
  have cv : ComplexF.val (float64One, float64Zero) = 1 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64One, val_float64Zero]
  have rt0 : ∀ a : ℤ, a = 0 → TwoStep.rt 1 a = 1 := fun a h => by rw [h]; exact TwoStep.rt_zero 1
  obtain ⟨ef, ev, en⟩ := cell_bounds.lit_nat M (m := 8) (by norm_num)
  have u1 : u ≤ 1 / 10 ^ 15 := u_le
  have un := u_nonneg
  have two_u : ∀ a : ℝ, 0 ≤ a → 0 ≤ 2 * u * a := fun a a0 => mul_nonneg (mul_nonneg zero_le_two un) a0
  have gA := cell_bounds.gA_bounds (N1 := 1) (N2 := 1) (by norm_num) (by norm_num)
  have gOne : float64One.IsFin → cell_bounds.gA 1 1 ≤ float64One.val ∧ float64One.val ≤ 1 := fun _ => by
    rw [val_float64One]
    exact ⟨gA.2.trans (by norm_num), le_rfl⟩
  have zeros : ∀ {S : ℕ}, cell_bounds.Sampled (N1 := 1) (nn := 1) (N2 := 1) (fun (_ : Fin S) _ _ _ => float64Zero)
      (fun _ _ _ _ => 0) (fun _ _ => float64Zero) (fun _ _ => float64Zero) := fun {S} =>
    ⟨fun _ _ => ⟨zero, zero⟩, fun _ _ _ _ _ _ => by simp [val_float64Zero]⟩
  have half0 : ∀ d : Fin (0 + 1), 0 < (cell_bounds.diagKey d).1 + (cell_bounds.diagKey d).2 ∨
      ((cell_bounds.diagKey d).1 + (cell_bounds.diagKey d).2 = 0 ∧ 0 ≤ (cell_bounds.diagKey d).1) := fun d =>
    Or.inr ⟨by simp [cell_bounds.diagKey], by simp [cell_bounds.diagKey]⟩
  have h8 : ∀ (h : ℤ × ℤ), (0 < h.1 + h.2 ∨ (h.1 + h.2 = 0 ∧ 0 ≤ h.1)) → ∀ c : Fin 3,
      NonNegOrInf (lit M ((8 : ℕ) : ℝ)) ∧ ((lit M ((8 : ℕ) : ℝ)).IsFin →
        (1 - u) * cell_bounds.hExact 3 h c ≤ (lit M ((8 : ℕ) : ℝ)).val) := by
    intro h hh c
    refine ⟨en, fun _ => ?_⟩
    have b := (cell_bounds.hExact_le (m := 3) le_rfl hh).1 c
    rw [ev]
    push_cast
    exact (mul_le_of_le_one_left b.1 one_sub_u_le_one).trans b.2
  have _h := cell_bounds.contract M (fun _ => pure 1) (C := 1) (n := fun _ => 1) (fun _ => one_pos)
    1 1 0 0 1 3 (by simp) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    -- nodes
    (fun _ => float64Zero) (fun _ => float64One) (fun _ => float64One) (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (fun _ => ⟨isFin_float64Zero, le_rfl, zero_le_one, by simp [val_float64Zero]⟩)
    (fun _ => ⟨isFin_float64One, by norm_num, by norm_num, by rw [val_float64One], by
      rw [val_float64One, sub_self, abs_zero]; exact two_u _ zero_le_one⟩)
    (fun _ => ⟨isFin_float64One, by norm_num, by norm_num, by
      rw [val_float64One, sub_self, abs_zero]; exact two_u _ zero_le_one⟩)
    -- THETA, PHI, FLUX
    1 (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) (fun _ _ _ => 0) (fun _ => float64One)
    (fun _ => 1) (fun _ => float64One) (fun _ => float64One) (fun _ => float64One) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (by norm_num)
    (fun _ _ _ => ⟨zero, fun _ _ => by simp [ComplexF.val, val_float64Zero, Complex.ext_iff]⟩)
    (fun _ => ⟨Or.inl rfl, isFin_float64One, val_float64One⟩)
    (fun W w h a => by
      rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
        exact ⟨zero_le_one, by norm_num, one, fun _ => by rw [val_float64One]⟩)
    -- keys and weights
    (fun _ => (0, 0)) (Function.injective_of_subsingleton _) (fun _ => Or.inr ⟨by norm_num, le_rfl⟩)
    (fun _ _ => lit M ((8 : ℕ) : ℝ)) (fun _ => float64One) (fun _ => float64One) (fun _ => 1)
    (fun c _ => h8 (0, 0) (Or.inr ⟨by norm_num, le_rfl⟩) c)
    (fun _ => ⟨zero_le_one, by norm_num, by norm_num, one, fun _ => by
      rw [val_float64One, one_pow, mul_one, mul_one]
      exact pow_le_one₀ one_sub_u_nonneg one_sub_u_le_one, one, fun _ => by rw [val_float64One]⟩)
    -- GROWTH
    1 (fun k => k) (fun _ => 0) (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) (fun _ _ _ => 0)
    Function.injective_id (fun _ => by norm_num)
    (fun _ _ _ => ⟨zero, fun _ _ => by simp [ComplexF.val, val_float64Zero, Complex.ext_iff]⟩)
    -- REMAINDER, ROUNDING
    (fun _ _ _ _ => float64Zero) (fun _ _ _ _ => float64Zero) (fun _ _ => ![float64One, float64Zero])
    (fun _ _ => (float64One, float64Zero)) (fun _ => (0, 0)) (fun _ => false)
    (fun _ _ _ => some ((float64One, float64Zero), float64Zero)) (fun _ _ _ => none) (fun _ _ _ => none)
    (fun _ _ _ => 1) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => false) (fun _ _ _ => (float64Zero, float64Zero))
    (fun _ _ _ => float64Zero) (fun _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ => float64Zero)
    (fun _ _ => float64Zero) (fun _ _ => float64Zero) (fun _ _ => float64Zero) float64One
    (fun _ => by decide) (fun _ => by simp)
    (fun a k => by
      have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      have ha : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst hk ha
      refine ⟨isFin_float64One, isFin_float64Zero, ?_⟩
      have e : (⟨(![float64One, float64Zero] 0 : Float64Val).val, (![float64One, float64Zero] 1 : Float64Val).val⟩ :
          ℂ) = 1 := cv
      rw [e, rt0 _ (by simp), Nat.cast_one, div_one, sub_self, norm_zero]
      positivity)
    (fun i a => by
      have hi : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      have ha : a = 0 := Subsingleton.elim (α := Fin 1) _ _
      subst hi ha
      refine ⟨⟨isFin_float64One, isFin_float64Zero⟩, ?_⟩
      rw [cv, rt0 _ (by simp), Nat.cast_one, div_one, sub_self, norm_zero]
      positivity)
    (fun _ s h => by rw [show s = 1 from Prog.mem_pure.1 h]; decide)
    (fun s h => by rw [show s = 1 from Prog.mem_pure.1 h]; decide)
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => ⟨rfl, rfl⟩) zeros zeros
    (fun _ _ _ => by norm_num)
    (fun _ _ _ => ⟨⟨zero, fun _ _ => by rw [cv, sub_self, norm_zero, val_float64Zero]⟩, rfl, rfl⟩)
    (fun _ _ _ h => by simp at h) one gOne
    -- VALUE, GRADIENT
    1 (by norm_num) (fun _ _ _ _ _ => float64Zero) (fun _ _ _ => float64Zero) (fun _ _ _ => float64Zero)
    (fun _ => float64One) (fun _ _ _ _ => float64Zero) (fun _ _ => float64Zero) (fun _ _ => float64Zero)
    (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ => 1) 0 (fun _ _ => float64One) (fun _ _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl, one, fun _ => by rw [val_float64One]⟩) (fun _ => zeros) zeros le_rfl (by positivity)
    (fun j _ _ _ _ => by
      have h : ∀ d : Fin 2, cell_bounds.exactOf d (fun _ => (0 : ℝ)) 0 1 ≤ 0 ^ 2 := Fin.forall_fin_two.2
        ⟨by simp [cell_bounds.exactOf, square_norm_exact], by simp [cell_bounds.exactOf, gradient_square_exact]⟩
      exact h j)
    (fun _ _ _ => by simp [square_norm_exact])
    (fun _ _ => ⟨zero_le_one, by norm_num, one, fun _ => by rw [val_float64One]⟩)
    -- SHARP, SHARP_ROUNDING
    0 1 (ns := fun _ => 1) (fun _ _ _ _ _ => float64Zero) (fun _ _ _ _ _ => float64Zero) (fun _ _ => float64Zero)
    (fun _ _ => float64One) (fun _ _ _ => float64Zero) (fun _ _ _ => float64Zero) (fun _ _ _ => float64Zero)
    (fun _ _ _ => float64Zero) (fun _ => float64Zero) (fun _ _ p => if p = 0 then float64One else float64Zero)
    (fun _ _ => (float64One, float64Zero)) (fun _ _ => lit M ((8 : ℕ) : ℝ)) float64One (fun _ _ => float64Zero)
    (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun a d => by
      have d0 : (d : ℕ) = 0 := by omega
      refine ⟨isFin_float64One, isFin_float64Zero, ?_⟩
      simp only [if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
      have e : (⟨float64One.val, float64Zero.val⟩ : ℂ) = 1 := cv
      rw [e, rt0 _ (by rw [d0]; simp), Nat.cast_one, div_one, sub_self, norm_zero]
      positivity)
    (fun a d => by
      have d0 : (d : ℕ) = 0 := by omega
      refine ⟨⟨isFin_float64One, isFin_float64Zero⟩, ?_⟩
      rw [cv, rt0 _ (by rw [d0]; simp), Nat.cast_one, div_one, sub_self, norm_zero]
      positivity)
    (fun _ _ => ⟨isFin_float64Zero, le_rfl, zero_le_one, by simp [val_float64Zero]⟩)
    (fun _ _ => ⟨isFin_float64One, zero_le_one, by norm_num, by
      rw [val_float64One, sub_self, abs_zero]; exact two_u _ zero_le_one⟩)
    (fun _ => zeros) (fun _ => zeros) (fun _ _ _ _ => by simp [val_float64Zero])
    (fun _ _ _ _ => by simp [val_float64Zero]) (fun _ => ⟨le_rfl, zero, fun _ => by simp [val_float64Zero]⟩)
    (fun c d => h8 _ (half0 d) c) (fun _ _ => ⟨le_rfl, by norm_num, zero, fun _ => by simp [val_float64Zero]⟩)
    one gOne
  trivial

end adjoint.adjoint_defect
