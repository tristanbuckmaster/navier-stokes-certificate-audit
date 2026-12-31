import Audit.defect.ProjectedPiecesRules

/-!
# `defect/projected.py`, `piece_rules`: the contract

Page: `projected.md`, `piece_rules`. `defect.projected.piece_rules` is lines 239-271 for one piece; the numbers of
`log_majorant` for the 12 values of `rho` and the two variables are arguments `m₀`, `m₁`.

`piece_rules.contract`:
* conclusion 1: the counts are multiples of 8 from 8 to 200, `E` is `≥ 0` or `+∞`;
* conclusion 2: if `E` is finite, the product Gauss rule with these counts errs for `J` on `[-1,1]²`, times `half`, by at
  most `E`, plus `half (4 δ₀ μ + 2 δ₂)`. The last part is what steps 6 and 7 of *Why* count: `μ` is the length of the angles
  that the held discs miss, `δ₀` the change of `J` from there to a covered angle, `δ₂` the error for a piece with
  `half ≤ 1e-9`.

All roundings of the loop are in it. Proved with it: steps 1, 2 and 3 of *Why*, and the counting of step 6.
`discs_cover` is the exact part of step 4.
Hypotheses: `J` is holomorphic on the ellipse of every `rho` with a finite `M`, and `|J| ≤ exp (M + 0.06)` there (conclusion
of `log_majorant`, steps 4 and 5). By hand: the numbers `δ₀ μ ≤ ...`, `δ₂ ≤ ...` of steps 6 and 7.
-/

open NSOrbit NSOrbit.KitFloat Common Real MeasureTheory Polynomial
open Polynomial.Chebyshev (T)

namespace defect.projected

open Pieces

/-- `piece_rules`, lines 239-271, for one piece. `lt` is `log_target`; `m₀ ρ`, `m₁ ρ` are the numbers `M` of `log_majorant`
(lines 249, 252, with the replacement of line 259) for the variable `λ` and for `θ`. -/
noncomputable def piece_rules (M : ArithModel) (L : piece_rules.Lib) (lt half : Float64Val) (m₀ m₁ : ℝ → Float64Val) :
    Prog (Float64Val × Float64Val × Float64Val) :=
  piece_rules.piece_rules M L lt half (lit M (1 + 1 / 10 ^ 9)) m₀ m₁

namespace piece_rules

/-- The accuracy of `math.log` and of the exponential of the card (N11). -/
structure Accurate (L : Lib) : Prop where
  logc : ∀ ρ ∈ rhos, |(L.logc ρ).val - log (128 / 15 / (ρ ^ 2 - 1))| ≤ 1 / 10 ^ 12
  logr : ∀ ρ ∈ rhos, |(L.logr ρ).val - log ρ| ≤ 1 / 10 ^ 14
  exp_low : ∀ x, x.IsFin → (L.exp x).IsFin → (1 - 1 / 10 ^ 12) * exp x.val - 1 / 10 ^ 300 ≤ (L.exp x).val
  exp_high : ∀ x, x.IsFin → 710 < x.val → L.exp x = .posInf
  exp_inf : L.exp .posInf = .posInf

/-- The exact Gauss rule with `N` points: the four properties that step 1 uses. -/
structure IsRule (N : ℕ) (x w : Fin N → ℝ) : Prop where
  nodes : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1
  weights : ∀ i, 0 ≤ w i
  exactness : ∀ p : ℝ[X], p.natDegree ≤ 2 * N - 1 → ∑ i, w i * p.eval (x i) = ∫ t in (-1 : ℝ)..1, p.eval t
  odd : ∀ j : ℕ, Odd j → ∑ i, w i * (T ℝ (j : ℤ)).eval (x i) = 0

/-- `f` is holomorphic on the closed ellipse of `ρ` and at most `B` on its boundary. -/
def Holo (ρ : ℝ) (f : ℂ → ℂ) (B : ℝ) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ bernsteinRegion ρ ⊆ V ∧ AnalyticOnNhd ℂ f V ∧ ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ B

/-! ### The number that is kept -/

/-- What line 265 stores belongs to one `rho`. -/
def Kept (M : ArithModel) (L : Lib) (m : ℝ → Float64Val) (s : State) : Prop :=
  ∃ ρ ∈ rhos, s.error = M.sub_rn (M.add_rn (m ρ) (L.logc ρ))
    (M.mul_rn (M.mul_rn float64Two (M.sub_rn s.nodes float64One)) (L.logr ρ))

lemma rule_kept (M : ArithModel) (L : Lib) (lt : Float64Val) (m : ℝ → Float64Val) :
    (rule M L lt m).nodes = lit M (10 ^ 9) ∨ Kept M L m (rule M L lt m) := by
  have gen : ∀ (l : List ℝ) (s : State), (∀ ρ ∈ l, ρ ∈ rhos) → (s.nodes = lit M (10 ^ 9) ∨ Kept M L m s) →
      ((l.foldl (fun s ρ => step M L lt (m ρ) ρ s) s).nodes = lit M (10 ^ 9) ∨
        Kept M L m (l.foldl (fun s ρ => step M L lt (m ρ) ρ s) s)) := by
    intro l
    induction l with
    | nil => exact fun s _ h => h
    | cons a t ih =>
      intro s sub h
      refine ih _ (fun ρ k => sub ρ (List.mem_cons_of_mem _ k)) ?_
      unfold step
      simp only
      split_ifs
      · exact Or.inr ⟨a, sub a (by simp), rfl⟩
      · exact h
  exact gen rhos _ (fun _ h => h) (Or.inl rfl)

lemma rhos_range {ρ : ℝ} (h : ρ ∈ rhos) : 13 / 10 ≤ ρ ∧ ρ ≤ 48 := by
  simp only [rhos, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- *Step 3*: the kept exponent against the exact one, for a count of at most 200. -/
lemma exponent_low (M : ArithModel) {L : Lib} (ok : ∀ ρ ∈ rhos, LibOk L ρ) (acc : Accurate L) {m : ℝ → Float64Val}
    (hm : ∀ ρ ∈ rhos, ((m ρ).IsFin ∧ -1000 ≤ (m ρ).val) ∨ m ρ = .posInf) {s : State} (hs : Kept M L m s) {k : ℕ} (k1 : 1 ≤ k)
    (k25 : k ≤ 25) (sf : s.nodes.IsFin) (sv : s.nodes.val = 8 * k) (fin : (L.exp s.error).IsFin) :
    ∃ ρ ∈ rhos, (m ρ).IsFin ∧ (m ρ).val ≤ 2300 ∧ s.error.IsFin ∧
      (m ρ).val + log (128 / 15 / (ρ ^ 2 - 1)) - 2 * (8 * k - 1) * log ρ - 1 / 10 ^ 10 ≤ s.error.val := by
  obtain ⟨ρ, hρ, e⟩ := hs
  have lc := (ok ρ hρ).logc
  have lr := (ok ρ hρ).logr
  have ac := acc.logc ρ hρ
  have ar := acc.logr ρ hρ
  have one := isFin_float64One
  -- the number of nodes less one, twice: exact
  have n1 : M.sub_rn s.nodes float64One = lit M (((8 * k - 1 : ℤ)) : ℝ) := by
    rw [sub_lit M sf one, sv, val_float64One]; push_cast; rfl
  have i1 := lit_int M (8 * k - 1) (by rw [abs_of_nonneg (by omega)]; exact le_trans (by omega : (8 * k - 1 : ℤ) ≤ 200) (by norm_num))
  have n2 : M.mul_rn float64Two (M.sub_rn s.nodes float64One) = lit M (((2 * (8 * k - 1) : ℤ)) : ℝ) := by
    rw [n1, mul_lit M isFin_float64Two i1.1, i1.2, val_float64Two]; push_cast; rfl
  have i2 := lit_int M (2 * (8 * k - 1)) (by
    rw [abs_of_nonneg (by omega)]; exact le_trans (by omega : (2 * (8 * k - 1) : ℤ) ≤ 400) (by norm_num))
  rw [n2] at e
  set c : ℝ := ((2 * (8 * k - 1) : ℤ) : ℝ) with hc
  have cv : c = 2 * (8 * k - 1) := by rw [hc]; push_cast; ring
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k25' : (k : ℝ) ≤ 25 := by exact_mod_cast k25
  have c0 : 0 ≤ c := by rw [cv]; linarith
  have c4 : c ≤ 400 := by rw [cv]; linarith
  have η0 := etaMin_nonneg
  have η1 : etaMin ≤ 1 / 10 ^ 20 := eta_small.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have small : ∀ {x : ℝ}, |x| ≤ 10 ^ 4 → |x| ≤ 10 ^ 300 := fun h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have near : ∀ {x : ℝ}, |x| ≤ 10 ^ 4 → |M.rn x - x| ≤ 2 / 10 ^ 12 := by
    intro x hx
    refine (rn_near M x).trans ?_
    have := mul_le_mul u_hi hx (abs_nonneg _) (by norm_num)
    refine (add_le_add this η1).trans (by norm_num)
  have pr : |c * (L.logr ρ).val| ≤ 10 ^ 4 := by
    rw [abs_of_nonneg (mul_nonneg c0 (by linarith [lr.2.1]))]
    refine (mul_le_mul c4 lr.2.2 (by linarith [lr.2.1]) (by norm_num)).trans (by norm_num)
  have p := litv M (small pr)
  have pe : M.mul_rn (lit M c) (L.logr ρ) = lit M (c * (L.logr ρ).val) := by rw [mul_lit M i2.1 lr.1, i2.2]
  rw [pe] at e
  have pn := near pr
  rw [← p.2] at pn
  -- `M` is finite
  rcases hm ρ hρ with ⟨mf, ml⟩ | mi
  swap
  · rw [mi, show M.add_rn .posInf (L.logc ρ) = .posInf by
      obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin lc.1
      rw [ey, M.add_rn_eq]; rfl, sub_posInf_left M p.1] at e
    rw [e, acc.exp_inf] at fin
    exact absurd fin (by simp [Float64Val.IsFin])
  have pv := (abs_le.1 (show |(lit M (c * (L.logr ρ).val)).val| ≤ 2001 by
    have a := abs_sub_abs_le_abs_sub (lit M (c * (L.logr ρ).val)).val (c * (L.logr ρ).val)
    have b : |c * (L.logr ρ).val| ≤ 1600 := by
      rw [abs_of_nonneg (mul_nonneg c0 (by linarith [lr.2.1]))]
      refine (mul_le_mul c4 lr.2.2 (by linarith [lr.2.1]) (by norm_num)).trans (by norm_num)
    have : (2 : ℝ) / 10 ^ 12 ≤ 1 := by norm_num
    linarith))
  have lcb := abs_le.1 lc.2
  -- `M` is not large
  have mt : (m ρ).val ≤ 4000 := by
    by_contra big
    rw [not_le] at big
    have a1 : (M.add_rn (m ρ) (L.logc ρ)) = lit M ((m ρ).val + (L.logc ρ).val) := add_lit M mf lc.1
    have low : 3900 ≤ M.rn ((m ρ).val + (L.logc ρ).val) := by
      have h := lit_int M 3900 (by norm_num)
      have h1 := rn_mono M (show ((3900 : ℤ) : ℝ) ≤ (m ρ).val + (L.logc ρ).val by push_cast; linarith [lcb.1])
      have h2 := (litv M (x := ((3900 : ℤ) : ℝ)) (small (by push_cast; rw [abs_of_nonneg] <;> norm_num))).2
      rw [h.2] at h2
      rw [← h2] at h1
      push_cast at h1
      exact h1
    have case : (M.add_rn (m ρ) (L.logc ρ)).IsFin ∨ M.add_rn (m ρ) (L.logc ρ) = .posInf := by
      rcases pos_lit M (show 0 ≤ (m ρ).val + (L.logc ρ).val by linarith [lcb.1]) with h | h
      · exact Or.inl (a1 ▸ h.1)
      · exact Or.inr (a1.trans h)
    rcases case with f | f
    · have v := add_rn_val M f
      have d := sub_lit M f p.1
      rw [d] at e
      have r0 : 0 ≤ (M.add_rn (m ρ) (L.logc ρ)).val - (lit M (c * (L.logr ρ).val)).val := by rw [v]; linarith [pv.2]
      rcases pos_lit M r0 with h | h
      · rw [← e] at h
        have ev : s.error.val = M.rn ((M.add_rn (m ρ) (L.logc ρ)).val - (lit M (c * (L.logr ρ).val)).val) := by
          have f' := h.1
          rw [e, ← d] at f' ⊢
          exact sub_rn_val M f'
        have big2 : 710 < s.error.val := by
          rw [ev]
          have h := lit_int M 800 (by norm_num)
          have h1 := rn_mono M (show ((800 : ℤ) : ℝ) ≤ (M.add_rn (m ρ) (L.logc ρ)).val - (lit M (c * (L.logr ρ).val)).val by
            rw [v]; push_cast; linarith [pv.2])
          have h2 := (litv M (x := ((800 : ℤ) : ℝ)) (small (by push_cast; rw [abs_of_nonneg] <;> norm_num))).2
          rw [h.2] at h2
          rw [← h2] at h1
          push_cast at h1
          linarith
        rw [acc.exp_high _ h.1 big2] at fin
        exact absurd fin (by simp [Float64Val.IsFin])
      · rw [← e] at h
        rw [h, acc.exp_inf] at fin
        exact absurd fin (by simp [Float64Val.IsFin])
    · rw [f, sub_posInf_left M p.1] at e
      rw [e, acc.exp_inf] at fin
      exact absurd fin (by simp [Float64Val.IsFin])
  -- all finite and moderate
  have b1 : |(m ρ).val + (L.logc ρ).val| ≤ 5000 := abs_le.2 ⟨by linarith [lcb.1], by linarith [lcb.2]⟩
  have q := litv M (small (b1.trans (by norm_num)))
  have qn := near (b1.trans (by norm_num))
  rw [← q.2] at qn
  rw [add_lit M mf lc.1, sub_lit M q.1 p.1] at e
  have qb := abs_le.1 qn
  have b1' := abs_le.1 b1
  have b2 : |(lit M ((m ρ).val + (L.logc ρ).val)).val - (lit M (c * (L.logr ρ).val)).val| ≤ 10 ^ 4 := by
    have : (2 : ℝ) / 10 ^ 12 ≤ 1 := by norm_num
    exact abs_le.2 ⟨by linarith [pv.2, qb.1], by linarith [pv.1, qb.2]⟩
  have t := litv M (small b2)
  have tn := near b2
  rw [← t.2, ← e] at tn
  rw [← e] at t
  have ef : s.error.val ≤ 710 := by
    by_contra big
    rw [acc.exp_high _ t.1 (not_le.1 big)] at fin
    exact absurd fin (by simp [Float64Val.IsFin])
  have lrd : |c * (L.logr ρ).val - c * log ρ| ≤ 400 * (1 / 10 ^ 14) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg c0]
    exact mul_le_mul c4 ar (abs_nonneg _) (by norm_num)
  have x1 := abs_le.1 tn
  have x2 := abs_le.1 pn
  have x3 := abs_le.1 lrd
  have x4 := abs_le.1 ac
  have n : (2 : ℝ) / 10 ^ 12 ≤ 1 := by norm_num
  have ecl : 2 * (8 * (k : ℝ) - 1) * log ρ = c * log ρ := by rw [cv]
  refine ⟨ρ, hρ, mf, ?_, t.1, ?_⟩
  · have : c * (L.logr ρ).val ≤ 1600 :=
      (mul_le_mul c4 lr.2.2 (by linarith [lr.2.1]) (by norm_num)).trans (by norm_num)
    -- `2 (8k-1) log ρ ≤ 398 · 3.9 ≤ 1553`
    have sharp : c * (L.logr ρ).val ≤ 1553 := by
      have l48 : log ρ ≤ 39 / 10 := by
        have h1 := (rhos_range hρ)
        have h2 : log ρ ≤ log 48 := log_le_log (by linarith) h1.2
        have h3 : log 48 ≤ 39 / 10 := by
          rw [log_le_iff_le_exp (by norm_num)]
          have e1 := exp_one_gt_d9
          have h4 : (exp 1) ^ 39 = (exp (39 / 10)) ^ 10 := by
            rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
          have h5 : (48 : ℝ) ^ 10 ≤ (exp (39 / 10)) ^ 10 := by
            rw [← h4]
            refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (show (2.718 : ℝ) ≤ exp 1 by linarith) 39)
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (exp_pos _).le h5
        exact h2.trans h3
      have a1 := (abs_le.1 ar).2
      have a2 : (L.logr ρ).val ≤ 39 / 10 + 1 / 10 ^ 14 := by linarith
      have c3 : c ≤ 398 := by rw [cv]; linarith
      refine (mul_le_mul c3 a2 (by linarith [lr.2.1]) (by norm_num)).trans (by norm_num)
    linarith [lcb.1, x1.1, x2.2, qb.1]
  · rw [ecl]
    have : (2 : ℝ) / 10 ^ 12 + 2 / 10 ^ 12 + 2 / 10 ^ 12 + 400 * (1 / 10 ^ 14) + 1 / 10 ^ 12 ≤ 1 / 10 ^ 10 := by norm_num
    linarith [x1.1, x2.2, qb.1, x3.2, x4.1]

/-! ### One variable -/

/-- The error of a rule on one function. -/
noncomputable def ruleErr {N : ℕ} (x w : Fin N → ℝ) (f : ℝ → ℂ) : ℂ := (∫ t in (-1 : ℝ)..1, f t) - ∑ i, (w i : ℂ) * f (x i)

/-- Steps 1 and 3 together: twice the error of the rule with the kept count is below the stored exponential, with a factor
`1 + 1e-9` left for the products. -/
lemma one_rule {L : Lib} (acc : Accurate L) {ρ m e : ℝ} {ex : Float64Val} {k : ℕ} (k1 : 1 ≤ k) (hρ : ρ ∈ rhos)
    (low : m + log (128 / 15 / (ρ ^ 2 - 1)) - 2 * (8 * k - 1) * log ρ - 1 / 10 ^ 10 ≤ ex.val) (ef : ex.IsFin)
    (xf : (L.exp ex).IsFin) {N : ℕ} (hN : N = 8 * k) {x w : Fin N → ℝ} (R : IsRule N x w) {f : ℂ → ℂ}
    (hf : Holo ρ f (exp (m + 6 / 100))) (he : e = ‖ruleErr x w fun t => f t‖) :
    2 * e ≤ (1 - 1 / 10 ^ 9) * ((L.exp ex).val + 1 / 10 ^ 300) := by
  have r := rhos_range hρ
  have r0 : 0 < ρ := by linarith
  have r1 : 1 < ρ := by linarith
  obtain ⟨V, hV, sub, an, bd⟩ := hf
  have g := gauss_step_sharp (by omega : 8 ≤ N) x w R.nodes R.weights R.exactness R.odd r1 (exp_pos _).le hV sub an bd
  have p2 : 0 < ρ ^ 2 - 1 := by have := one_lt_pow₀ r1 two_ne_zero; linarith
  have ph : exp (2 * (8 * k - 1) * log ρ) = ρ ^ (2 * (N - 1)) := by
    have c : (2 * (8 * (k : ℝ) - 1)) = ((2 * (N - 1) : ℕ) : ℝ) := by
      rw [hN]; push_cast [Nat.cast_sub (show 1 ≤ 8 * k by omega)]; ring
    rw [c, exp_nat_mul, exp_log r0]
  have E := exp_le_exp.2 low
  rw [exp_sub, exp_sub, exp_add, exp_log (div_pos (by norm_num) p2), ph] at E
  have xl := acc.exp_low ex ef xf
  set P := ρ ^ (2 * (N - 1))
  have P0 : 0 < P := pow_pos r0 _
  have g' : e ≤ exp (6 / 100) * (1024 / 255) * (exp m * P⁻¹ / (ρ ^ 2 - 1)) := by
    rw [he]
    refine g.trans (le_of_eq ?_)
    rw [exp_add]; ring
  set Y := exp m * P⁻¹ / (ρ ^ 2 - 1)
  have Y0 : 0 ≤ Y := div_nonneg (mul_nonneg (exp_pos _).le (inv_nonneg.2 P0.le)) p2.le
  have E' : 128 / 15 * Y ≤ exp ex.val * exp (1 / 10 ^ 10) := by
    rw [div_le_iff₀ (exp_pos _)] at E
    refine le_trans (le_of_eq ?_) E
    simp only [Y]; field_simp
  have e6 : exp (6 / 100 : ℝ) ≤ 10619 / 10000 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (6 / 100 : ℝ)) (by rw [abs_of_nonneg] <;> norm_num))).2
    have b := exp_bound' (x := (6 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine b.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e10 : exp (1 / 10 ^ 10 : ℝ) ≤ 1 + 2 / 10 ^ 10 := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (1 / 10 ^ 10 : ℝ)) (by rw [abs_of_nonneg] <;> norm_num))).2
    refine le_trans (by linarith) (show (1 : ℝ) + 1 / 10 ^ 10 + (1 / 10 ^ 10) ^ 2 ≤ _ by norm_num)
  have X0 := (exp_pos ex.val).le
  have a1 := mul_le_mul_of_nonneg_left e10 X0
  have a2 := mul_le_mul_of_nonneg_right e6 Y0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ 300 := ⟨_, rfl⟩
  rw [← hδ] at xl ⊢
  -- `2 · 1.0619 · 1024/255 · 15/128 = 0.99953`
  linarith

/-! ### The two variables -/

/-- *Step 2* and the counting of step 6. `Bad` are the angles (in `v`) that the discs miss. -/
lemma two_rules {Nu Nv : ℕ} {xu wu : Fin Nu → ℝ} {xv wv : Fin Nv → ℝ} (U : IsRule Nu xu wu) (V : IsRule Nv xv wv)
    (hu : 1 ≤ Nu) (J : ℂ → ℂ → ℂ) (cont : Continuous fun p : ℝ × ℝ => J p.1 p.2) {Bad : Set ℝ} (mB : MeasurableSet Bad)
    {μ δ₀ e₀ e₁ : ℝ} (hμ : (volume (Bad ∩ Set.Ioc (-1 : ℝ) 1)).toReal ≤ μ) (δ0 : 0 ≤ δ₀) (e0 : 0 ≤ e₀)
    (h₀ : ∀ v ∈ Set.Icc (-1 : ℝ) 1 \ Bad, ‖ruleErr xu wu fun l => J l v‖ ≤ e₀)
    (missed : ∀ v ∈ Bad ∩ Set.Icc (-1 : ℝ) 1, ∃ v' ∈ Set.Icc (-1 : ℝ) 1 \ Bad,
      ∀ l ∈ Set.Icc (-1 : ℝ) 1, ‖J l v - J l v'‖ ≤ δ₀)
    (h₁ : ∀ l ∈ Set.Icc (-1 : ℝ) 1, ‖ruleErr xv wv fun v => J l v‖ ≤ e₁) :
    ‖(∫ v in (-1 : ℝ)..1, ∫ l in (-1 : ℝ)..1, J l v) - ∑ j, ∑ i, (wv j : ℂ) * (wu i : ℂ) * J (xu i) (xv j)‖ ≤
      2 * e₀ + 4 * δ₀ * μ + 2 * e₁ := by
  have le1 : (-1 : ℝ) ≤ 1 := by norm_num
  have cl : ∀ v : ℝ, Continuous fun l : ℝ => J l v := fun v => cont.comp (Continuous.prodMk continuous_id continuous_const)
  have cv : ∀ l : ℝ, Continuous fun v : ℝ => J l v := fun l => cont.comp (Continuous.prodMk continuous_const continuous_id)
  have total : ∑ i, wu i = 2 := by
    have := U.exactness 1 (by simp)
    simp only [eval_one, mul_one, intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have cI : Continuous fun v : ℝ => ∫ l in (-1 : ℝ)..1, J l v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun v l : ℝ => J l v)
      (cont.comp (continuous_snd.prodMk continuous_fst)) _ _
  have cS : Continuous fun v : ℝ => ∑ i, (wu i : ℂ) * J (xu i) v :=
    continuous_finset_sum _ fun i _ => continuous_const.mul (cv _)
  have split : (∫ v in (-1 : ℝ)..1, ∫ l in (-1 : ℝ)..1, J l v) - ∑ j, ∑ i, (wv j : ℂ) * (wu i : ℂ) * J (xu i) (xv j) =
      (∫ v in (-1 : ℝ)..1, ruleErr xu wu fun l => J l v) + ∑ i, (wu i : ℂ) * ruleErr xv wv fun v => J (xu i) v := by
    unfold ruleErr
    rw [intervalIntegral.integral_sub (cI.intervalIntegrable _ _) (cS.intervalIntegrable _ _),
      show (∫ v in (-1 : ℝ)..1, ∑ i, (wu i : ℂ) * J (xu i) v) = ∑ i, ∫ v in (-1 : ℝ)..1, (wu i : ℂ) * J (xu i) v from
        intervalIntegral.integral_finset_sum (f := fun i (v : ℝ) => (wu i : ℂ) * J (xu i) v)
          fun i _ => (continuous_const.mul (cv _)).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_const_mul, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    have : ∀ i j, (wv j : ℂ) * (wu i : ℂ) * J (xu i) (xv j) = (wu i : ℂ) * ((wv j : ℂ) * J (xu i) (xv j)) := fun i j => by ring
    simp only [this]
    ring
  rw [split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the error in `l`, over all angles
    have pt : ∀ v ∈ Set.Icc (-1 : ℝ) 1, ‖ruleErr xu wu fun l => J l v‖ ≤ e₀ + 4 * δ₀ * Bad.indicator (fun _ => 1) v := by
      intro v hv
      by_cases b : v ∈ Bad
      · rw [Set.indicator_of_mem b, mul_one]
        obtain ⟨v', hv', d⟩ := missed v ⟨b, hv⟩
        have a1 := h₀ v' hv'
        have diff : (ruleErr xu wu fun l => J l v) - (ruleErr xu wu fun l => J l v') =
            (∫ l in (-1 : ℝ)..1, (J l v - J l v')) - ∑ i, (wu i : ℂ) * (J (xu i) v - J (xu i) v') := by
          unfold ruleErr
          rw [intervalIntegral.integral_sub ((cl v).intervalIntegrable _ _) ((cl v').intervalIntegrable _ _)]
          simp only [mul_sub, Finset.sum_sub_distrib]
          ring
        have b1 : ‖∫ l in (-1 : ℝ)..1, (J l v - J l v')‖ ≤ δ₀ * |1 - (-1 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun l hl => by
            rw [Set.uIoc_of_le le1] at hl
            exact d l ⟨hl.1.le, hl.2⟩
        have b2 : ‖∑ i, (wu i : ℂ) * (J (xu i) v - J (xu i) v')‖ ≤ 2 * δ₀ := by
          refine (norm_sum_le _ _).trans ?_
          rw [← total, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (U.weights i)]
          exact mul_le_mul_of_nonneg_left (d _ (U.nodes i)) (U.weights i)
        have t := norm_sub_norm_le (ruleErr xu wu fun l => J l v) (ruleErr xu wu fun l => J l v')
        rw [diff] at t
        have t2 := norm_sub_le (∫ l in (-1 : ℝ)..1, (J l v - J l v')) (∑ i, (wu i : ℂ) * (J (xu i) v - J (xu i) v'))
        have ab : |1 - (-1 : ℝ)| = 2 := by norm_num
        rw [ab] at b1
        linarith
      · rw [Set.indicator_of_notMem b, mul_zero, add_zero]
        exact h₀ v ⟨hv, b⟩
    have ind : IntervalIntegrable (Bad.indicator fun _ => (1 : ℝ)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le1]
      exact (integrable_const (1 : ℝ)).indicator mB
    refine (intervalIntegral.norm_integral_le_of_norm_le le1 (ae_of_all _ fun v hv => pt v ⟨hv.1.le, hv.2⟩)
      (intervalIntegrable_const.add (ind.const_mul _))).trans ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const (ind.const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le le1, integral_indicator mB, setIntegral_const,
      measureReal_restrict_apply' measurableSet_Ioc]
    simp only [smul_eq_mul, mul_one]
    have := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 4 * δ₀ by linarith)
    rw [show volume.real (Bad ∩ Set.Ioc (-1 : ℝ) 1) = (volume (Bad ∩ Set.Ioc (-1 : ℝ) 1)).toReal from rfl]
    linarith
  · refine (norm_sum_le _ _).trans ?_
    rw [← total, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (U.weights i)]
    exact mul_le_mul_of_nonneg_left (h₁ _ (U.nodes i)) (U.weights i)

/-- `two_rules` for a `J` that is continuous on the square only. -/
lemma two_rules_on {Nu Nv : ℕ} {xu wu : Fin Nu → ℝ} {xv wv : Fin Nv → ℝ} (U : IsRule Nu xu wu) (V : IsRule Nv xv wv)
    (hu : 1 ≤ Nu) (J : ℂ → ℂ → ℂ)
    (cont : ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1))
    {Bad : Set ℝ} (mB : MeasurableSet Bad)
    {μ δ₀ e₀ e₁ : ℝ} (hμ : (volume (Bad ∩ Set.Ioc (-1 : ℝ) 1)).toReal ≤ μ) (δ0 : 0 ≤ δ₀) (e0 : 0 ≤ e₀)
    (h₀ : ∀ v ∈ Set.Icc (-1 : ℝ) 1 \ Bad, ‖ruleErr xu wu fun l => J l v‖ ≤ e₀)
    (missed : ∀ v ∈ Bad ∩ Set.Icc (-1 : ℝ) 1, ∃ v' ∈ Set.Icc (-1 : ℝ) 1 \ Bad,
      ∀ l ∈ Set.Icc (-1 : ℝ) 1, ‖J l v - J l v'‖ ≤ δ₀)
    (h₁ : ∀ l ∈ Set.Icc (-1 : ℝ) 1, ‖ruleErr xv wv fun v => J l v‖ ≤ e₁) :
    ‖(∫ v in (-1 : ℝ)..1, ∫ l in (-1 : ℝ)..1, J l v) - ∑ j, ∑ i, (wv j : ℂ) * (wu i : ℂ) * J (xu i) (xv j)‖ ≤
      2 * e₀ + 4 * δ₀ * μ + 2 * e₁ := by
  have le1 : (-1 : ℝ) ≤ 1 := by norm_num
  set c : ℝ → ℝ := fun x => (Set.projIcc (-1 : ℝ) 1 le1 x : ℝ) with hc
  have cc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have cm : ∀ x, c x ∈ Set.Icc (-1 : ℝ) 1 := fun x => (Set.projIcc (-1 : ℝ) 1 le1 x).2
  have ce : ∀ x ∈ Set.Icc (-1 : ℝ) 1, c x = x := fun x hx => by rw [hc]; simp only [Set.projIcc_of_mem le1 hx]
  set K : ℂ → ℂ → ℂ := fun l v => J (c l.re) (c v.re) with hK
  have Kc : Continuous fun p : ℝ × ℝ => K p.1 p.2 := by
    simp only [hK, Complex.ofReal_re]
    exact cont.comp_continuous ((cc.comp continuous_fst).prodMk (cc.comp continuous_snd)) fun p => ⟨cm _, cm _⟩
  have Ke : ∀ l ∈ Set.Icc (-1 : ℝ) 1, ∀ v ∈ Set.Icc (-1 : ℝ) 1, K l v = J l v := by
    intro l hl v hv
    simp only [hK, Complex.ofReal_re, ce l hl, ce v hv]
  have uI : ∀ {x : ℝ}, x ∈ Set.uIcc (-1 : ℝ) 1 → x ∈ Set.Icc (-1 : ℝ) 1 := fun h => by rwa [Set.uIcc_of_le le1] at h
  have r0 : ∀ v ∈ Set.Icc (-1 : ℝ) 1, (ruleErr xu wu fun l => K l v) = ruleErr xu wu fun l => J l v := by
    intro v hv
    unfold ruleErr
    congr 1
    · exact intervalIntegral.integral_congr fun l hl => Ke l (uI hl) v hv
    · exact Finset.sum_congr rfl fun i _ => by
        change (wu i : ℂ) * K (xu i) v = (wu i : ℂ) * J (xu i) v
        rw [Ke _ (U.nodes i) v hv]
  have r1 : ∀ l ∈ Set.Icc (-1 : ℝ) 1, (ruleErr xv wv fun v => K l v) = ruleErr xv wv fun v => J l v := by
    intro l hl
    unfold ruleErr
    congr 1
    · exact intervalIntegral.integral_congr fun v hv => Ke l hl v (uI hv)
    · exact Finset.sum_congr rfl fun i _ => by
        change (wv i : ℂ) * K l (xv i) = (wv i : ℂ) * J l (xv i)
        rw [Ke l hl _ (V.nodes i)]
  have main := two_rules U V hu K Kc mB hμ δ0 e0 (fun v hv => by rw [r0 v hv.1]; exact h₀ v hv)
    (fun v hv => by
      obtain ⟨v', hv', d⟩ := missed v hv
      exact ⟨v', hv', fun l hl => by rw [Ke l hl v hv.2, Ke l hl v' hv'.1]; exact d l hl⟩)
    (fun l hl => by rw [r1 l hl]; exact h₁ l hl)
  have i1 : (∫ v in (-1 : ℝ)..1, ∫ l in (-1 : ℝ)..1, K l v) = ∫ v in (-1 : ℝ)..1, ∫ l in (-1 : ℝ)..1, J l v :=
    intervalIntegral.integral_congr fun v hv => intervalIntegral.integral_congr fun l hl => Ke l (uI hl) v (uI hv)
  have i2 : ∑ j, ∑ i, (wv j : ℂ) * (wu i : ℂ) * K (xu i) (xv j) = ∑ j, ∑ i, (wv j : ℂ) * (wu i : ℂ) * J (xu i) (xv j) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [Ke _ (U.nodes i) _ (V.nodes j)]
  rwa [i1, i2] at main

/-- *Step 4*, exact: the discs around the 24 points of the upper half of the ellipse, of radius `H π/48`, cover it. -/
theorem discs_cover {r φ : ℝ} (r1 : 1 ≤ r) (φ0 : 0 ≤ φ) (φ1 : φ ≤ π) :
    ∃ k : ℕ, k < 24 ∧ ‖((r * Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ)) / r) / 2 : ℂ) -
      (r * Complex.exp (Complex.I * ((k + 1 / 2) * π / 24 : ℝ)) +
        Complex.exp (-(Complex.I * ((k + 1 / 2) * π / 24 : ℝ))) / r) / 2‖ ≤ (r + r⁻¹) / 2 * (π / 48) := by
  have p0 := pi_pos
  have r0 : 0 < r := by linarith
  -- the arc
  obtain ⟨k, hk, near⟩ : ∃ k : ℕ, k < 24 ∧ |φ - (k + 1 / 2) * π / 24| ≤ π / 48 := by
    set y := φ * 24 / π with hy
    have y0 : 0 ≤ y := by positivity
    have y1 : y ≤ 24 := by rw [hy, div_le_iff₀ p0]; linarith
    have e : φ = y * π / 24 := by rw [hy]; field_simp
    rcases lt_or_ge y 24 with h | h
    · refine ⟨⌊y⌋₊, (Nat.floor_lt y0).2 (by exact_mod_cast h), ?_⟩
      have a := Nat.floor_le y0
      have b := Nat.lt_floor_add_one y
      rw [e, show y * π / 24 - ((⌊y⌋₊ : ℝ) + 1 / 2) * π / 24 = (y - ⌊y⌋₊ - 1 / 2) * (π / 24) by ring, abs_mul,
        abs_of_pos (show 0 < π / 24 by positivity)]
      have c : |y - ⌊y⌋₊ - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have := mul_le_mul_of_nonneg_right c (show 0 ≤ π / 24 by positivity)
      linarith
    · refine ⟨23, by norm_num, ?_⟩
      have : y = 24 := le_antisymm y1 h
      rw [e, this, show (24 : ℝ) * π / 24 - (((23 : ℕ) : ℝ) + 1 / 2) * π / 24 = π / 48 by push_cast; ring, abs_of_pos (by positivity)]
  refine ⟨k, hk, ?_⟩
  set ψ := (k + 1 / 2) * π / 24
  have ex : ∀ a b : ℝ, ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
    intro a b
    have f : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
        Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [f, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)
  have s1 := ex φ ψ
  have s2 := ex (-φ) (-ψ)
  rw [show -φ - -ψ = -(φ - ψ) by ring, abs_neg] at s2
  have e : ((r * Complex.exp (Complex.I * φ) + Complex.exp (-(Complex.I * φ)) / r) / 2 : ℂ) -
      (r * Complex.exp (Complex.I * ψ) + Complex.exp (-(Complex.I * ψ)) / r) / 2 =
      ((r : ℂ) * (Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * ψ)) +
        ((r⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)))) / 2 := by
    push_cast
    rw [mul_neg, mul_neg]
    ring
  rw [e, norm_div, Complex.norm_two]
  have i0 : 0 ≤ r⁻¹ := inv_nonneg.2 r0.le
  have t : ‖(r : ℂ) * (Complex.exp (Complex.I * φ) - Complex.exp (Complex.I * ψ)) +
      ((r⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)))‖ ≤
      r * (π / 48) + r⁻¹ * (π / 48) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]
      exact mul_le_mul_of_nonneg_left (s1.trans near) r0.le
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg i0]
      exact mul_le_mul_of_nonneg_left (s2.trans near) i0
  linarith

/-- `piece_rules`, conclusions 1 and 2 of the page (see the head of the file). `J l v` is the integrand in the variables
`λ' = 2λ - 1` and `v` of `[-1, 1]`; on the page `I - Q` is `cf S half` times the difference here. -/
theorem contract (M : ArithModel) {L : Lib} (ok : ∀ ρ ∈ rhos, LibOk L ρ) (eok : ExpOk L) (acc : Accurate L)
    (lt : Float64Val) {half : Float64Val} (hf : half.IsFin) (h0 : 0 < half.val) (h1 : half.val ≤ 1) {m₀ m₁ : ℝ → Float64Val}
    (hm₀ : ∀ ρ ∈ rhos, ((m₀ ρ).IsFin ∧ -1000 ≤ (m₀ ρ).val) ∨ m₀ ρ = .posInf)
    (hm₁ : ∀ ρ ∈ rhos, ((m₁ ρ).IsFin ∧ -1000 ≤ (m₁ ρ).val) ∨ m₁ ρ = .posInf)
    {Nu Nv E : Float64Val} (out : (Nu, Nv, E) ∈ defect.projected.piece_rules M L lt half m₀ m₁) :
    PosInfty E ∧ ∃ ku kv : ℕ, (1 ≤ ku ∧ ku ≤ 25 ∧ Nu.IsFin ∧ Nu.val = 8 * ku) ∧ (1 ≤ kv ∧ kv ≤ 25 ∧ Nv.IsFin ∧ Nv.val = 8 * kv) ∧
      (E.IsFin → ∀ (J : ℂ → ℂ → ℂ) (Bad : Set ℝ) (μ δ₀ δ₂ : ℝ) (xu wu : Fin (8 * ku) → ℝ) (xv wv : Fin (8 * kv) → ℝ),
        IsRule (8 * ku) xu wu → IsRule (8 * kv) xv wv →
        ContinuousOn (fun p : ℝ × ℝ => J p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) → MeasurableSet Bad →
        (volume (Bad ∩ Set.Ioc (-1 : ℝ) 1)).toReal ≤ μ → 0 ≤ δ₀ → 0 ≤ δ₂ →
        (∀ ρ ∈ rhos, (m₀ ρ).IsFin → (m₀ ρ).val ≤ 2300 → ∀ v ∈ Set.Icc (-1 : ℝ) 1 \ Bad,
          Holo ρ (fun l => J l v) (exp ((m₀ ρ).val + 6 / 100))) →
        (∀ v ∈ Bad ∩ Set.Icc (-1 : ℝ) 1, ∃ v' ∈ Set.Icc (-1 : ℝ) 1 \ Bad,
          ∀ l ∈ Set.Icc (-1 : ℝ) 1, ‖J l v - J l v'‖ ≤ δ₀) →
        (∀ ρ ∈ rhos, (m₁ ρ).IsFin → (m₁ ρ).val ≤ 2300 → ∀ l ∈ Set.Icc (-1 : ℝ) 1,
          Holo ρ (J l) (exp ((m₁ ρ).val + 6 / 100)) ∨ ‖ruleErr xv wv fun v => J l v‖ ≤ δ₂) →
        half.val * ‖(∫ v in (-1 : ℝ)..1, ∫ l in (-1 : ℝ)..1, J l v) -
            ∑ j, ∑ i, (wv j : ℂ) * (wu i : ℂ) * J (xu i) (xv j)‖ ≤
          E.val + half.val * (4 * δ₀ * μ + 2 * δ₂) + 1 / 10 ^ 290) := by
  have upl := litv M (x := 1 + 1 / 10 ^ 9) (by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num : (1 + 1 / 10 ^ 9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have upv := (rn_two M (x := 1 + 1 / 10 ^ 9) (by
    refine le_trans ?_ (show (1 : ℝ) ≤ 1 + 1 / 10 ^ 9 by norm_num)
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))).1
  rw [← upl.2] at upv
  have up0 : 0 < (lit M (1 + 1 / 10 ^ 9)).val := lt_of_lt_of_le (by unfold u; norm_num) upv
  have w0 : ∀ ρ ∈ rhos, (m₀ ρ).IsFin ∨ m₀ ρ = .posInf := fun ρ h => (hm₀ ρ h).imp And.left id
  have w1 : ∀ ρ ∈ rhos, (m₁ ρ).IsFin ∨ m₁ ρ = .posInf := fun ρ h => (hm₁ ρ h).imp And.left id
  have cnt := counts M ok eok lt hf h0 upl.1 up0 w0 w1 _ out
  obtain ⟨a, b, e⟩ := out
  obtain ⟨e1, e2, e3⟩ : Nu = _ ∧ Nv = _ ∧ E = _ := by simpa only [Prod.mk.injEq] using e
  obtain ⟨⟨ku, ku1, ku25, nuf, nuv⟩, ne0⟩ := final M (rule_inv M ok lt w0) a
  obtain ⟨⟨kv, kv1, kv25, nvf, nvv⟩, ne1⟩ := final M (rule_inv M ok lt w1) b
  refine ⟨cnt.2.2, ku, kv, ⟨ku1, ku25, e1 ▸ nuf, e1 ▸ nuv⟩, ⟨kv1, kv25, e2 ▸ nvf, e2 ▸ nvv⟩, ?_⟩
  intro Ef J Bad μ δ₀ δ₂ xu wu xv wv U V cont mB hμ δ0 δ2 holo₀ missed holo₁
  have kept : ∀ m : ℝ → Float64Val, ∀ k : ℕ, k ≤ 25 → (rule M L lt m).nodes.val = 8 * k → Kept M L m (rule M L lt m) := by
    intro m k k25 v
    refine (rule_kept M L lt m).resolve_left fun h => ?_
    rw [h, (lit_eq M (10 ^ 9) (10 ^ 9) (by norm_num) (by norm_num)).2] at v
    have : (k : ℝ) ≤ 25 := by exact_mod_cast k25
    linarith
  -- everything that goes into `E` is finite
  rw [e3] at Ef
  obtain ⟨f1, -⟩ := mul_rn_isFin_args M Ef
  obtain ⟨f2, f3⟩ := add_rn_isFin_args M f1
  have x0 := (mul_rn_isFin_args M f2).1
  have x1 := (mul_rn_isFin_args M f3).1
  obtain ⟨ρ0, hρ0, mf0, mb0, ef0, lo0⟩ := exponent_low M ok acc hm₀ (kept m₀ ku ku25 nuv) ku1 ku25 nuf nuv x0
  obtain ⟨ρ1, hρ1, mf1, mb1, ef1, lo1⟩ := exponent_low M ok acc hm₁ (kept m₁ kv kv25 nvv) kv1 kv25 nvf nvv x1
  set X0 := L.exp (rule M L lt m₀).error
  set X1 := L.exp (rule M L lt m₁).error
  set UP := lit M (1 + 1 / 10 ^ 9)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ 300 := ⟨_, rfl⟩
  have δp : 0 ≤ δ := by rw [hδ]; positivity
  have X0p : 0 ≤ X0.val := by
    rcases eok.exp _ ne0 with h | h
    · exact h.2
    · exact absurd x0 (by rw [show X0 = .posInf from h]; simp [Float64Val.IsFin])
  have X1p : 0 ≤ X1.val := by
    rcases eok.exp _ ne1 with h | h
    · exact h.2
    · exact absurd x1 (by rw [show X1 = .posInf from h]; simp [Float64Val.IsFin])
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (1 - 1 / 10 ^ 9) / 2 := ⟨_, rfl⟩
  have b0 : ∀ v ∈ Set.Icc (-1 : ℝ) 1 \ Bad, ‖ruleErr xu wu fun l => J l v‖ ≤ g * (X0.val + δ) := by
    intro v hv
    have := one_rule acc ku1 hρ0 lo0 ef0 x0 rfl U (holo₀ ρ0 hρ0 mf0 mb0 v hv) rfl
    rw [← hδ] at this
    rw [hg]
    linarith
  have b1 : ∀ l ∈ Set.Icc (-1 : ℝ) 1, ‖ruleErr xv wv fun v => J l v‖ ≤ g * (X1.val + δ) + δ₂ := by
    intro l hl
    rcases holo₁ ρ1 hρ1 mf1 mb1 l hl with h | h
    · have := one_rule acc kv1 hρ1 lo1 ef1 x1 rfl V h rfl
      rw [← hδ] at this
      rw [hg]
      linarith
    · have : 0 ≤ g * (X1.val + δ) := mul_nonneg (by rw [hg]; norm_num) (add_nonneg X1p δp)
      linarith
  have main := two_rules_on U V (by omega) J cont mB hμ δ0 (mul_nonneg (by rw [hg]; norm_num) (add_nonneg X0p δp)) b0 missed b1
  refine (mul_le_mul_of_nonneg_left main h0.le).trans ?_
  -- the roundings of line 269-271
  rw [e3]
  have η : etaMin ≤ δ * 10 ^ 0 := by
    have h1 : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := by rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 300 := by
      have e3 : (2 : ℝ) ^ (-1000 : ℤ) = 1 / (2 : ℝ) ^ 1000 := by rw [zpow_neg, one_div]; norm_cast
      rw [e3]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 300 = (10 ^ 30) ^ 10 from pow_mul 10 30 10, show (2 : ℝ) ^ 1000 = (2 ^ 100) ^ 10 from pow_mul 2 100 10]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) 10
    rw [pow_zero, mul_one, hδ]
    exact h1.trans h2
  rw [pow_zero, mul_one] at η
  have us : u ≤ 1112 / 10 ^ 19 := u_hi
  have u0 := u_nonneg
  have p0 := rn_lo M (mul_nonneg X0p up0.le)
  have p1 := rn_lo M (mul_nonneg X1p up0.le)
  rw [← mul_rn_val M f2] at p0
  rw [← mul_rn_val M f3] at p1
  have UPl : 1 + 9 / 10 ^ 10 ≤ UP.val * (1 - u) := by
    have := mul_le_mul_of_nonneg_right upv one_sub_u_nonneg
    refine le_trans ?_ this
    unfold u; norm_num
  have q0 : X0.val - δ ≤ (M.mul_rn X0 UP).val := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ UP.val * (1 - u) by linarith) X0p
    linarith
  have q1 : X1.val - δ ≤ (M.mul_rn X1 UP).val := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ UP.val * (1 - u) by linarith) X1p
    linarith
  have r0 : 0 ≤ (M.mul_rn X0 UP).val := by rw [mul_rn_val M f2]; exact rn_nonneg M (mul_nonneg X0p up0.le)
  have r1 : 0 ≤ (M.mul_rn X1 UP).val := by rw [mul_rn_val M f3]; exact rn_nonneg M (mul_nonneg X1p up0.le)
  have s := one_sub_mul_le_add_rn M f1 (add_nonneg r0 r1)
  set S0 := (M.add_rn (M.mul_rn X0 UP) (M.mul_rn X1 UP)).val
  have s0 : 0 ≤ S0 := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg r0 r1)) s
  have t := rn_lo M (mul_nonneg s0 h0.le)
  rw [← mul_rn_val M Ef] at t
  have s' : (1 - u) * (X0.val + X1.val - 2 * δ) ≤ S0 :=
    (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg).trans s
  have key : (1 - 1 / 10 ^ 9) * (X0.val + X1.val + 2 * δ) ≤ S0 * (1 - u) + 5 * δ := by
    have := mul_le_mul_of_nonneg_right s' one_sub_u_nonneg
    have c : (1 - 1 / 10 ^ 9 : ℝ) ≤ (1 - u) * (1 - u) := by unfold u; norm_num
    have c1 : (1 - u) * (1 - u) ≤ 1 := by unfold u; norm_num
    have d := mul_le_mul_of_nonneg_right c (add_nonneg X0p X1p)
    have d2 := mul_le_mul_of_nonneg_right c1 δp
    linarith
  have fin := mul_le_mul_of_nonneg_left key h0.le
  have hδ' : half.val * δ ≤ δ := mul_le_of_le_one_left δp h1
  have δ290 : 10 * δ ≤ 1 / 10 ^ 290 := by
    rw [hδ, show (10 : ℝ) ^ 300 = 10 ^ 290 * 10 ^ 10 by rw [← pow_add], mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have k := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ 10 ^ 10 by norm_num) (show (0 : ℝ) ≤ 10 ^ 290 by positivity)
    rw [one_mul, mul_comm ((10 : ℝ) ^ 290)]
    exact k
  refine le_trans ?_ (add_le_add le_rfl δ290)
  rw [hg]
  linarith

end piece_rules

end defect.projected

#print axioms defect.projected.piece_rules.contract
#print axioms defect.projected.piece_rules.discs_cover
