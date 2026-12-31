import Audit.defect.ProjectedBoundCentre

/-!
# `defect/projected.py`, `centre_harmonics`: the discrete sum over the torus is the exact coefficient

Page: `projected.md`, `centre_harmonics`, *Why*, "The formula".

* `defect.projected.Bound.torus_orthogonality`: `Σ_{s<N} e^{2πi a s/N}` is `N` if `N ∣ a`, else 0.
* `defect.projected.Bound.discrete_coefficient`: for a trigonometric polynomial whose modes have `2|m_i| + 1 ≤ N_i`
  (the size of the torus, `orbit/torus.py:229-230`), the mean over the `N1 × N2` points is the exact coefficient of
  every label with `2|k_i| < N_i`.
* `defect.projected.Bound.centre_harmonics.coefficient_enclosed`: with `centre_harmonics.entry_enclosed`, the held
  `mids`, `rads` enclose the exact coefficient.
-/

open NSOrbit NSOrbit.KitFloat Common Real Complex

namespace defect.projected.Bound

/-- The character `e^{2πi a s/N}`. -/
noncomputable def wave (N : ℕ) (a s : ℤ) : ℂ := Complex.exp (2 * π * I * a * s / N)

theorem torus_orthogonality {N : ℕ} (N0 : 0 < N) (a : ℤ) :
    ∑ s ∈ Finset.range N, wave N a s = if (N : ℤ) ∣ a then (N : ℂ) else 0 := by
  have Nc : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  have pw : ∀ s : ℕ, wave N a s = wave N a 1 ^ s := by
    intro s
    unfold wave
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have one : wave N a 1 = 1 ↔ (N : ℤ) ∣ a := by
    unfold wave
    rw [Complex.exp_eq_one_iff]
    have tp : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h : (a : ℂ) = (N : ℂ) * n := by
        refine mul_left_cancel₀ tp ?_
        field_simp at hn
        push_cast at hn
        linear_combination (2 * π * I : ℂ) * hn
      exact_mod_cast h
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hn]
      push_cast
      field_simp
  rw [Finset.sum_congr rfl fun s _ => pw s]
  split_ifs with h
  · rw [one.2 h]
    simp
  · have ne : wave N a 1 ≠ 1 := fun e => h (one.1 e)
    have top : wave N a 1 ^ N = 1 := by
      rw [← pw N]
      unfold wave
      rw [Complex.exp_eq_one_iff]
      refine ⟨a, ?_⟩
      push_cast
      field_simp
    rw [geom_sum_eq ne, top, sub_self, zero_div]

/-- The mean of `F(s) e^{-2πi(k1 s1/N1 + k2 s2/N2)}` over the torus points is the coefficient of `(k1, k2)`. -/
theorem discrete_coefficient {N1 N2 : ℕ} (n1 : 0 < N1) (n2 : 0 < N2) (S : Finset (ℤ × ℤ)) (co : ℤ × ℤ → ℂ)
    (size : ∀ m ∈ S, 2 * |m.1| + 1 ≤ N1 ∧ 2 * |m.2| + 1 ≤ N2) (k : ℤ × ℤ) (k1 : 2 * |k.1| < N1)
    (k2 : 2 * |k.2| < N2) :
    (∑ t : Fin N1 × Fin N2, (∑ m ∈ S, co m * (wave N1 m.1 (t.1 : ℕ) * wave N2 m.2 (t.2 : ℕ))) *
        (wave N1 (-k.1) (t.1 : ℕ) * wave N2 (-k.2) (t.2 : ℕ))) / ((N1 : ℂ) * N2) =
      if k ∈ S then co k else 0 := by
  have add : ∀ (N : ℕ) (a b s : ℤ), wave N a s * wave N (-b) s = wave N (a - b) s := by
    intro N a b s
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have near : ∀ (N : ℕ) (m k : ℤ), 2 * |m| + 1 ≤ N → 2 * |k| < N → ((N : ℤ) ∣ m - k ↔ m = k) := by
    intro N m k hm hk
    constructor
    · intro d
      have small : |m - k| < (N : ℤ) := by
        have := abs_sub m k
        omega
      have := Int.eq_zero_of_abs_lt_dvd d small
      omega
    · rintro rfl
      simp
  have each : ∀ m ∈ S, (∑ t : Fin N1 × Fin N2, co m * (wave N1 m.1 (t.1 : ℕ) * wave N2 m.2 (t.2 : ℕ)) *
      (wave N1 (-k.1) (t.1 : ℕ) * wave N2 (-k.2) (t.2 : ℕ))) =
      if m = k then co k * ((N1 : ℂ) * N2) else 0 := by
    intro m hm
    have f : ∀ t : Fin N1 × Fin N2, co m * (wave N1 m.1 (t.1 : ℕ) * wave N2 m.2 (t.2 : ℕ)) *
        (wave N1 (-k.1) (t.1 : ℕ) * wave N2 (-k.2) (t.2 : ℕ)) =
        co m * (wave N1 (m.1 - k.1) (t.1 : ℕ) * wave N2 (m.2 - k.2) (t.2 : ℕ)) := by
      intro t
      rw [← add N1, ← add N2]
      ring
    rw [Finset.sum_congr rfl fun t _ => f t, ← Finset.mul_sum, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum,
      Fin.sum_univ_eq_sum_range (fun s => wave N1 (m.1 - k.1) (s : ℕ)),
      Fin.sum_univ_eq_sum_range (fun s => wave N2 (m.2 - k.2) (s : ℕ)),
      torus_orthogonality n1, torus_orthogonality n2,
      if_congr (near N1 m.1 k.1 (size m hm).1 k1) rfl rfl, if_congr (near N2 m.2 k.2 (size m hm).2 k2) rfl rfl]
    by_cases h : m = k
    · subst h
      simp
    · rw [if_neg h]
      have : ¬ (m.1 = k.1 ∧ m.2 = k.2) := fun c => h (Prod.ext c.1 c.2)
      rcases not_and_or.1 this with c | c
      · rw [if_neg c]
        ring
      · rw [if_neg c]
        ring
  have nn : (N1 : ℂ) * N2 ≠ 0 := mul_ne_zero (by exact_mod_cast n1.ne') (by exact_mod_cast n2.ne')
  have swap : (∑ t : Fin N1 × Fin N2, (∑ m ∈ S, co m * (wave N1 m.1 (t.1 : ℕ) * wave N2 m.2 (t.2 : ℕ))) *
      (wave N1 (-k.1) (t.1 : ℕ) * wave N2 (-k.2) (t.2 : ℕ))) =
      ∑ m ∈ S, if m = k then co k * ((N1 : ℂ) * N2) else 0 := by
    rw [Finset.sum_congr rfl fun t _ => Finset.sum_mul _ _ _, Finset.sum_comm]
    exact Finset.sum_congr rfl each
  rw [swap, Finset.sum_ite_eq']
  split_ifs
  · rw [mul_div_assoc, div_self nn, mul_one]
  · rw [zero_div]

/-- **`centre_harmonics`, conclusion 1, for one component, node and label.** `A i t` is the exact sample of the
component at the torus point `t`, a trigonometric polynomial with the modes `S`; the columns `j1`, `j2` of `B` are the
real and imaginary parts of the exact numbers of `torus_matrix`. The other hypotheses are those of
`centre_harmonics.entry_enclosed`. -/
theorem centre_harmonics.coefficient_enclosed (M : ArithModel) {m k N1 N2 : ℕ} (n1 : 0 < N1) (n2 : 0 < N2)
    {a : Fin m → Fin N1 × Fin N2 → RealBall} {b : Fin k → Fin N1 × Fin N2 → RealBall}
    {A : Fin m → Fin N1 × Fin N2 → ℂ} {B : Fin k → Fin N1 × Fin N2 → ℂ}
    {h l : Arr .real m k} {row1 row2 radA : Fin m → Float64Val} {col1 col2 radB : Fin k → Float64Val}
    (left : arith.MatrixCallsLow.RowsFitLow (k := .real) a A radA)
    (right : arith.MatrixCallsLow.RowsFitLow (k := .real) b B radB)
    (product : arith.balls.MiddleFits (k := .real) h l row1 row2 col1 col2 fun i j =>
      ∑ t, arith.balls.midpoint (k := .real) (a i t) * arith.balls.midpoint (k := .real) (b j t))
    (norm_a : ∀ i, ∑ t, ‖arith.balls.midpoint (k := .real) (a i t)‖ ^ 2 ≤ (row2 i).val ^ 2)
    (norm_b : ∀ j, ∑ t, ‖arith.balls.midpoint (k := .real) (b j t)‖ ^ 2 ≤ (col1 j).val ^ 2)
    (i : Fin m) (j1 j2 : Fin k) {mids : CF} {rads : Float64Val}
    (out : (mids, rads) ∈ centreEntry M (Fintype.card (Fin N1 × Fin N2))
      (arith.balls.ball_product M (k := .real) h l row1 row2 radA col1 col2 radB i j1)
      (arith.balls.ball_product M (k := .real) h l row1 row2 radA col1 col2 radB i j2))
    (fin : rads.IsFin)
    (S : Finset (ℤ × ℤ)) (co : ℤ × ℤ → ℂ) (size : ∀ w ∈ S, 2 * |w.1| + 1 ≤ N1 ∧ 2 * |w.2| + 1 ≤ N2)
    (label : ℤ × ℤ) (l1 : 2 * |label.1| < N1) (l2 : 2 * |label.2| < N2)
    (sample : ∀ t, A i t = ∑ w ∈ S, co w * (wave N1 w.1 (t.1 : ℕ) * wave N2 w.2 (t.2 : ℕ)))
    (matrix : ∀ t : Fin N1 × Fin N2, B j1 t + Complex.I * B j2 t =
      wave N1 (-label.1) (t.1 : ℕ) * wave N2 (-label.2) (t.2 : ℕ)) :
    CFin mids ∧ 0 ≤ rads.val ∧
      ‖(if label ∈ S then co label else 0) - cv mids‖ ≤ (1 + 6 * u) * rads.val + 16 * etaMin := by
  have card : 0 < Fintype.card (Fin N1 × Fin N2) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos n1 n2
  have e := centre_harmonics.entry_enclosed M card left right product norm_a norm_b i j1 j2 out fin
  have v : (∑ t, A i t * (B j1 t + Complex.I * B j2 t)) / (Fintype.card (Fin N1 × Fin N2) : ℂ) =
      if label ∈ S then co label else 0 := by
    rw [← discrete_coefficient n1 n2 S co size label l1 l2, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [sample t, matrix t]
  rw [v] at e
  exact e

end defect.projected.Bound

#print axioms defect.projected.Bound.centre_harmonics.coefficient_enclosed
