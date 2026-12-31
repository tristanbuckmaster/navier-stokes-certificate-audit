import Audit.Common.Prog
import Audit.Common.Float
import NSOrbit.Proofs.KitFloat

/-!
# `checks/side_conditions.py`: `m2_exact`

Page: `side_conditions.md`. The exact test of the tail of one call of `tail_budgets`. All numbers are doubles read as
fractions; nothing is rounded.

Outside Lean: the other functions of the file. The list of shares is read by the program and not used here. The second
output (the relative room) goes to the report only and is left out. That the held numbers `A_s`, `A_omega`, `A_v`
bound what they are named after is the contract of `tail_budgets` and not claimed here.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped Classical

namespace checks.side_conditions

/-- The table that `tail_budgets` returns: the entries that `m2_exact` uses, and in `rest` all its other entries
(`alpha_s`, `alpha_v`, `a_own_s`, `a_own_v`, `Lambda`, `Lambda_v`, `ell`, `room`), which line 350 converts too. -/
structure Budgets where
  (A_s A_omega A_v gamma_s gamma_v beta_s beta_v lambda_s lambda_v a_v_K : Float64Val)
  (rest : List Float64Val)

/-- All entries are finite (`Fraction(float(x))` at line 350 stops otherwise). -/
def Budgets.IsFin (b : Budgets) : Prop :=
  b.A_s.IsFin ∧ b.A_omega.IsFin ∧ b.A_v.IsFin ∧ b.gamma_s.IsFin ∧ b.gamma_v.IsFin ∧ b.beta_s.IsFin ∧
    b.beta_v.IsFin ∧ b.lambda_s.IsFin ∧ b.lambda_v.IsFin ∧ b.a_v_K.IsFin ∧ ∀ v ∈ b.rest, v.IsFin

/-- Lines 339-341: `box = (r1, r2, z1, z2)`. -/
noncomputable def eigenvalue_radial (j : ℕ) (box : Fin 4 → ℝ) : ℝ :=
  4 * j * (j + 1 + if box 0 = 0 then 1 else 0) / (box 1 - box 0) ^ 2

/-- Lines 344-346. -/
noncomputable def eigenvalue_vertical (j : ℕ) (box : Fin 4 → ℝ) : ℝ :=
  4 * j * (j + 1) / (box 3 - box 2) ^ 2

/-- `mu` of line 358. -/
noncomputable def mu (Q : ℕ) (box : Fin 4 → ℝ) : ℝ :=
  (if box 0 = 0 then 1 else box 0) * min (eigenvalue_radial (Q + 1) box) (eigenvalue_vertical (Q + 1) box)

/-- Line 359. -/
noncomputable def Lambda (k : ℤ) (Q : ℕ) (box : Fin 4 → ℝ) : ℝ := mu Q box + ((max (|k| - 2) 0) ^ 2 : ℤ) / box 1

/-- Line 360. -/
noncomputable def Lambda_omega (k : ℤ) (Q : ℕ) (box : Fin 4 → ℝ) : ℝ :=
  mu Q box + ((max (|k| - 1) 0) ^ 2 : ℤ) / box 1

/-- Line 361. -/
noncomputable def Lambda_v (Q : ℕ) (box : Fin 4 → ℝ) : ℝ :=
  min (eigenvalue_radial Q box) (eigenvalue_vertical Q box)

/-- Lines 369-370. -/
noncomputable def right (k : ℤ) (Q : ℕ) (box : Fin 4 → ℝ) (e_omega extra_s : ℝ) (b : Budgets) : ℝ :=
  b.A_s.val + 2 * max 0 (b.A_omega.val - e_omega * Lambda_omega k Q box) + extra_s + b.beta_s.val + b.lambda_s.val
    + b.gamma_s.val + b.a_v_K.val / Lambda_v Q box

/-- `m2_exact`, lines 349-375: the list of faults. The arguments are the entries 0-4 and 11 of the arguments of the
call of `tail_budgets`, and its table. The requirements are the places where Python stops: a number that is not finite,
and the divisions by 0. -/
noncomputable def m2_exact (box : Fin 4 → Float64Val) (k : ℤ) (Q : ℕ) (e e_omega : Float64Val)
    (extra : Fin 2 → Float64Val) (b : Budgets) : Prog (List String) := do
  Prog.require ((∀ i, (box i).IsFin) ∧ e.IsFin ∧ e_omega.IsFin ∧ (∀ i, (extra i).IsFin) ∧ b.IsFin)
  let B : Fin 4 → ℝ := fun i => (box i).val
  Prog.require (B 1 - B 0 ≠ 0 ∧ B 3 - B 2 ≠ 0 ∧ B 1 ≠ 0 ∧ Lambda_v Q B ≠ 0)
  pure
    ((if (extra 0).val ≠ 0 ∨ (extra 1).val ≠ 0 ∨ b.gamma_v.val ≠ 0 then ["extras or gamma_v not 0"] else []) ++
     (if ¬ (0 < b.beta_s.val ∧ 0 < b.beta_v.val ∧ 0 < b.lambda_s.val ∧ 0 < b.lambda_v.val ∧ 0 ≤ b.gamma_s.val)
        then ["a budget beta or lambda not positive, or gamma_s negative"] else []) ++
     (if ¬ right k Q B e_omega.val (extra 0).val b ≤ e.val * Lambda k Q B
        then ["e Lambda < alpha^s + beta^s + lambda^s + gamma^s + a^v_K / Lambda^v"] else []) ++
     (if ¬ max 0 (b.A_v.val + (extra 1).val + b.beta_v.val + b.lambda_v.val + b.gamma_v.val) ≤ b.a_v_K.val
        then ["a^v_K < (A^v + extra^v + beta^v + lambda^v + gamma^v)_+"] else []))

private lemma ite_nil {c : Prop} [Decidable c] {s : String} (h : (if c then [s] else []) = []) : ¬ c := by
  intro hc
  rw [if_pos hc] at h
  exact List.cons_ne_nil _ _ h

/-- **`m2_exact`** (page). If the call returns the empty list, then all numbers are finite, no division was by 0 (so
`r1 ≠ r2`, `z1 ≠ z2`, `r2 ≠ 0`, `Q ≠ 0`), and exactly: 1. `e Lambda ≥ A_s + 2 max(0, A_ω - e_ω Lambda_ω) + β_s + λ_s +
γ_s + a_vK / Lambda_v`; 2. `a_vK ≥ max(0, A_v + β_v + λ_v + γ_v)`; 3. `β_s, β_v, λ_s, λ_v > 0`, `γ_s ≥ 0`, `γ_v = 0`,
and both extras are 0. -/
theorem m2_exact.contract (box : Fin 4 → Float64Val) (k : ℤ) (Q : ℕ) (e e_omega : Float64Val)
    (extra : Fin 2 → Float64Val) (b : Budgets) (out : [] ∈ m2_exact box k Q e e_omega extra b) :
    let B : Fin 4 → ℝ := fun i => (box i).val
    ((∀ i, (box i).IsFin) ∧ e.IsFin ∧ e_omega.IsFin ∧ (∀ i, (extra i).IsFin) ∧ b.IsFin) ∧
    (B 0 ≠ B 1 ∧ B 2 ≠ B 3 ∧ B 1 ≠ 0 ∧ Q ≠ 0 ∧ Lambda_v Q B ≠ 0) ∧
    b.A_s.val + 2 * max 0 (b.A_omega.val - e_omega.val * Lambda_omega k Q B) + b.beta_s.val + b.lambda_s.val
        + b.gamma_s.val + b.a_v_K.val / Lambda_v Q B ≤ e.val * Lambda k Q B ∧
    max 0 (b.A_v.val + b.beta_v.val + b.lambda_v.val + b.gamma_v.val) ≤ b.a_v_K.val ∧
    (0 < b.beta_s.val ∧ 0 < b.beta_v.val ∧ 0 < b.lambda_s.val ∧ 0 < b.lambda_v.val ∧ 0 ≤ b.gamma_s.val ∧
      b.gamma_v.val = 0 ∧ (extra 0).val = 0 ∧ (extra 1).val = 0) := by
  intro B
  unfold m2_exact at out
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨_, fin, _, ⟨r12, z12, r2, Lv⟩, eq⟩ := out
  have eq' := eq.symm
  simp only [List.append_eq_nil_iff] at eq'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := eq'
  have c1 := ite_nil h1
  have c2 := not_not.1 (ite_nil h2)
  have c3 := not_not.1 (ite_nil h3)
  have c4 := not_not.1 (ite_nil h4)
  simp only [not_or, not_not] at c1
  obtain ⟨x0, x1, gv⟩ := c1
  have Q0 : Q ≠ 0 := by
    intro h
    apply Lv
    simp [Lambda_v, eigenvalue_radial, eigenvalue_vertical, h]
  refine ⟨fin, ⟨fun h => r12 (by change B 1 - B 0 = 0; rw [h, sub_self]),
    fun h => z12 (by change B 3 - B 2 = 0; rw [h, sub_self]), r2, Q0, Lv⟩, ?_, ?_,
    c2.1, c2.2.1, c2.2.2.1, c2.2.2.2.1, c2.2.2.2.2, gv, x0, x1⟩
  · unfold right at c3
    rw [x0, add_zero] at c3
    exact c3
  · rw [x1, add_zero] at c4
    exact c4

/-- The assumption of `m2_exact.contract` can be met: the box `[0,1] × [0,1]`, `k = 0`, `Q = 1`, `e = 1`. -/
example : [] ∈ m2_exact (fun i => if i = 1 ∨ i = 3 then float64One else float64Zero) 0 1 float64One float64Zero
    (fun _ => float64Zero)
    ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64One, float64One, float64One,
      float64One, float64Two, []⟩ := by
  set box : Fin 4 → Float64Val := fun i => if i = 1 ∨ i = 3 then float64One else float64Zero with hbox
  have B0 : (box 0).val = 0 := by rw [hbox]; simp [val_float64Zero]
  have B1 : (box 1).val = 1 := by rw [hbox]; simp [val_float64One]
  have B2 : (box 2).val = 0 := by
    have : box 2 = float64Zero := by rw [hbox]; exact if_neg (by decide)
    rw [this, val_float64Zero]
  have B3 : (box 3).val = 1 := by
    have : box 3 = float64One := by rw [hbox]; exact if_pos (Or.inr rfl)
    rw [this, val_float64One]
  have Lv : Lambda_v 1 (fun i => (box i).val) = 8 := by
    simp only [Lambda_v, eigenvalue_radial, eigenvalue_vertical, B0, B1, B2, B3]
    norm_num
  have m : mu 1 (fun i => (box i).val) = 24 := by
    simp only [mu, eigenvalue_radial, eigenvalue_vertical, B0, B1, B2, B3]
    norm_num
  have L : Lambda 0 1 (fun i => (box i).val) = 24 := by
    simp [Lambda, m]
  have Lo : Lambda_omega 0 1 (fun i => (box i).val) = 24 := by
    simp [Lambda_omega, m]
  unfold m2_exact
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure]
  refine ⟨(), ⟨fun i => ?_, isFin_float64One, isFin_float64Zero, fun _ => isFin_float64Zero, ?_⟩, (), ?_, ?_⟩
  · rw [hbox]
    dsimp only
    split_ifs
    · exact isFin_float64One
    · exact isFin_float64Zero
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, by simp⟩
  · rw [B0, B1, B2, B3, Lv]
    norm_num
  · have c3 : right 0 1 (fun i => (box i).val) float64Zero.val float64Zero.val
        ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero, float64One, float64One, float64One,
          float64One, float64Two, []⟩ ≤ float64One.val * Lambda 0 1 (fun i => (box i).val) := by
      simp only [right, Lv, Lo, L, val_float64Zero, val_float64One, val_float64Two]
      norm_num
    rw [if_neg (by simp [val_float64Zero]), if_neg (by simp [val_float64Zero, val_float64One]),
      if_neg (not_not_intro c3),
      if_neg (by simp only [val_float64Zero, val_float64One, val_float64Two]; norm_num)]
    rfl

end checks.side_conditions

#print axioms checks.side_conditions.m2_exact.contract
