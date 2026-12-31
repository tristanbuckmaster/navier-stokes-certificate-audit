import Audit.Common.Library
import Audit.Common.Float
import NSOrbit.Proofs.KitFloat
import Audit.bounds.second_model_suprema_ellipse
import Audit.bounds.second_model_suprema_eigen

/-!
# `bounds/second_model_suprema.py`: suprema of the second model

Page: `second_model_suprema.md`. Here: `chebyshev_zeros`, `suprema_of_rows` (one step: the conversion to 32 bits of
line 788 with the comparison of line 789), `_up`, `ellipse_arcs`, `bernstein_radius`, `_floor_at_zero`,
`chebyshev_values`, `_Cell.__init__` (one step: the angles of lines 238-241), and, at the end of the file,
`t_bounds` (one ellipse table and one sub-cell), `theta_bounds` (one sub-cell) and `extreme_eigenvalues` (one entry
of the six tensors; the monitor event is not modelled). The helper `second_model_suprema_ellipse.lean` holds facts
about ellipses, `second_model_suprema_eigen.lean` the steps and the proof for `extreme_eigenvalues`.
Not here: `_sub_cell_suprema`, `power_bound`, `potential_grid`, `merge_rows`, `check_suprema`.

`M` is the rounded arithmetic.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped ComplexConjugate

namespace bounds.second_model_suprema

/-! ### `chebyshev_zeros`, lines 190-193 -/

/-- `chebyshev_zeros`, lines 190-193: `-cos((2i+1) π / (2m))`. `π` is the nearest double, the product and the quotient
are rounded to nearest, the whole numbers are exact. NumPy's real cosine has an absolute error of at most `100 u`
(`Assumptions.md`, section 8, L7: NumPy calls the C library; its manual gives at most `3 u`). -/
noncomputable irreducible_def chebyshev_zeros (M : ArithModel) (m : ℕ) : Prog (Fin m → Float64Val) :=
  Prog.each fun i => do
    let arg := M.div_rn (M.mul_rn (lit M ((2 * (i : ℕ) + 1 : ℕ) : ℝ)) (lit M Real.pi)) (lit M ((2 * m : ℕ) : ℝ))
    let c ← Lib.approx arg.IsFin 0 (100 * u) (Real.cos arg.val)
    pure c.neg

/-- The double nearest to `π` is within `2 u`. -/
private lemma rn_pi (M : ArithModel) : |M.rn Real.pi - Real.pi| ≤ 2 * u := by
  set k : ℤ := round (Real.pi * 2 ^ 51) with hk
  have near : |Real.pi * 2 ^ 51 - k| ≤ 1 / 2 := abs_sub_round _
  have p3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have p4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hkb : |k| ≤ 2 ^ 53 - 1 := by
    have h1 := (abs_le.1 near).1
    have h2 := (abs_le.1 near).2
    have a : (0 : ℝ) ≤ k := by nlinarith
    have b : (k : ℝ) ≤ (2 ^ 53 - 1 : ℤ) := by push_cast; nlinarith
    have a' : 0 ≤ k := by exact_mod_cast a
    have b' : k ≤ 2 ^ 53 - 1 := by exact_mod_cast b
    rw [abs_of_nonneg a']; exact b'
  have dbl : IsFloat64Unbounded ((k : ℝ) * 2 ^ (-51 : ℤ)) := ⟨k, -51, hkb, by norm_num, rfl⟩
  refine (M.rn_nearest _ _ dbl).trans ?_
  have e : (k : ℝ) * 2 ^ (-51 : ℤ) - Real.pi = -(Real.pi * 2 ^ 51 - k) * 2 ^ (-51 : ℤ) := by
    have c : (2 : ℝ) ^ 51 * 2 ^ (-51 : ℤ) = 1 := by norm_num
    calc (k : ℝ) * 2 ^ (-51 : ℤ) - Real.pi = k * 2 ^ (-51 : ℤ) - Real.pi * (2 ^ 51 * 2 ^ (-51 : ℤ)) := by
          rw [c, mul_one]
      _ = _ := by ring
  have e2 : (1 / 2 : ℝ) * 2 ^ (-51 : ℤ) = 2 * u := by rw [u_eq]; norm_num
  rw [e, abs_mul, abs_neg, abs_of_nonneg (zpow_nonneg (zero_le_two (α := ℝ)) (-51 : ℤ)), ← e2]
  exact mul_le_mul_of_nonneg_right near (zpow_nonneg zero_le_two _)

private lemma cos_le_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have key : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    set f : ℝ → ℝ := fun z => 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z with hf
    have d : ∀ z, HasDerivAt f (-z + z ^ 3 / 6 + Real.sin z) z := by
      intro z
      have h := ((((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_pow 2 z).div_const 2)).add
        ((hasDerivAt_pow 4 z).div_const 24)).sub (Real.hasDerivAt_cos z))
      refine h.congr_deriv ?_
      norm_num
      ring
    have mono : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ => (d z).continuousAt.continuousWithinAt)
        (fun z _ => (d z).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
      rw [interior_Ici] at hz
      rw [(d z).deriv]
      have := Real.sin_ge_sub_cube (le_of_lt hz)
      linarith
    have h := mono (Set.self_mem_Ici) hy hy
    have f0 : f 0 = 0 := by simp [hf]
    rw [f0] at h
    simp only [hf] at h
    linarith
  rcases le_total 0 x with h | h
  · exact key x h
  · have := key (-x) (by linarith)
    rw [Real.cos_neg] at this
    have e2 : (-x) ^ 2 = x ^ 2 := by ring
    have e4 : (-x) ^ 4 = x ^ 4 := by ring
    rwa [e2, e4] at this

private lemma mul_sin_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) : θ * Real.sin θ ≤ 37 / 20 := by
  set x := θ - Real.pi / 2 with hx
  have p4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have p3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have es : Real.sin θ = Real.cos x := by rw [hx, Real.cos_sub_pi_div_two]
  have c := cos_le_quartic x
  have c0 : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
  have g0 : 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := c0.trans c
  have step : θ * Real.sin θ ≤ (x + 1.5708) * (1 - x ^ 2 / 2 + x ^ 4 / 24) := by
    rw [es]
    refine mul_le_mul (by rw [hx]; norm_num; linarith) c c0 ?_
    norm_num at p3 ⊢
    rw [hx]; linarith
  refine step.trans ?_
  have xu : x ≤ 1.5708 := by rw [hx]; norm_num at p4 ⊢; linarith
  have xl : -1.5708 ≤ x := by rw [hx]; norm_num at p4 ⊢; linarith
  norm_num at xu xl ⊢
  rcases le_total x 0 with hn | hp
  · have g1 : 1 - x ^ 2 / 2 + x ^ 4 / 24 ≤ 1 := by
      have q : x ^ 2 ≤ 12 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 q)]
    have := mul_le_mul (show x + 3927 / 2500 ≤ 3927 / 2500 by linarith) g1 g0 (by norm_num)
    linarith
  · have k : 0 ≤ (2792 : ℝ) / 10000 - x + 7854 / 10000 * x ^ 2 + 28 / 100 * x ^ 3 := by
      nlinarith [mul_nonneg hp (sq_nonneg (x - 1 / 2)), sq_nonneg (x - 1 / 2), sq_nonneg (x - 1002 / 2000)]
    have h3 : 0 ≤ x ^ 3 := pow_nonneg hp 3
    have r : 0 ≤ x ^ 3 * (22 / 100 - 6545 / 100000 * x - 4167 / 100000 * x ^ 2) := by
      refine mul_nonneg h3 ?_
      have q : x ^ 2 ≤ 2.5 := by nlinarith
      norm_num at q
      linarith
    nlinarith

/-- The error of the argument `(odd · π) / two`, with `v` the unit roundoff. -/
private lemma arg_error {v odd two p a q : ℝ} (v0 : 0 < v) (v1 : v ≤ 1 / 100000000) (odd0 : 0 ≤ odd) (two0 : 0 < two)
    (θ0 : 0 ≤ odd * Real.pi / two) (pe : |p - Real.pi| ≤ 2 * v) (a_rel : |a - odd * p| ≤ v * (odd * p))
    (q_rel : |q - a / two| ≤ v * (a / two)) : |q - odd * Real.pi / two| ≤ 265 / 100 * v * (odd * Real.pi / two) := by
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  set θ := odd * Real.pi / two with hθ
  have pe' : |p - Real.pi| ≤ 637 / 1000 * v * Real.pi := by
    refine pe.trans ?_
    have h1 : (2 : ℝ) ≤ 637 / 1000 * Real.pi := by norm_num at pi3 ⊢; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 v0.le
    linarith
  have h1 := (abs_le.1 pe').1
  have h2 := (abs_le.1 pe').2
  have pp : (1 - 637 / 1000 * v) * Real.pi ≤ p := by linarith
  have pp' : p ≤ (1 + 637 / 1000 * v) * Real.pi := by linarith
  have a1 : (1 - v) * (odd * p) ≤ a := by have := (abs_le.1 a_rel).1; linarith
  have a2 : a ≤ (1 + v) * (odd * p) := by have := (abs_le.1 a_rel).2; linarith
  have q1 : (1 - v) * (a / two) ≤ q := by have := (abs_le.1 q_rel).1; linarith
  have q2 : q ≤ (1 + v) * (a / two) := by have := (abs_le.1 q_rel).2; linarith
  have um : 0 ≤ 1 - v := by linarith
  have lo : (1 - v) * (1 - v) * (1 - 637 / 1000 * v) * θ ≤ q := by
    refine le_trans ?_ q1
    have h3 : (1 - v) * (1 - 637 / 1000 * v) * (odd * Real.pi) ≤ a := by
      refine le_trans ?_ a1
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ um
      have := mul_le_mul_of_nonneg_left pp odd0
      linarith
    have h4 := div_le_div_of_nonneg_right h3 two0.le
    have h5 := mul_le_mul_of_nonneg_left h4 um
    refine le_trans (le_of_eq ?_) h5
    rw [hθ]; ring
  have hi' : q ≤ (1 + v) * (1 + v) * (1 + 637 / 1000 * v) * θ := by
    refine le_trans q2 ?_
    have h3 : a ≤ (1 + v) * (1 + 637 / 1000 * v) * (odd * Real.pi) := by
      refine le_trans a2 ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := mul_le_mul_of_nonneg_left pp' odd0
      linarith
    have h4 := div_le_div_of_nonneg_right h3 two0.le
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 + v by linarith)
    refine le_trans h5 (le_of_eq ?_)
    rw [hθ]; ring
  have v2 : v * v ≤ v * (1 / 100000000) := mul_le_mul_of_nonneg_left v1 v0.le
  have v3 : v * v * v ≤ v * (1 / 100000000) * (1 / 100000000) :=
    mul_le_mul v2 v1 v0.le (mul_nonneg v0.le (by norm_num))
  have vv : 0 ≤ v * v := mul_nonneg v0.le v0.le
  have vvv : 0 ≤ v * v * v := mul_nonneg vv v0.le
  have k1 : 1 - 265 / 100 * v ≤ (1 - v) * (1 - v) * (1 - 637 / 1000 * v) := by
    have e : (1 - v) * (1 - v) * (1 - 637 / 1000 * v) =
        1 - 2637 / 1000 * v + 2274 / 1000 * (v * v) - 637 / 1000 * (v * v * v) := by ring
    rw [e]; linarith
  have k2 : (1 + v) * (1 + v) * (1 + 637 / 1000 * v) ≤ 1 + 265 / 100 * v := by
    have e : (1 + v) * (1 + v) * (1 + 637 / 1000 * v) =
        1 + 2637 / 1000 * v + 2274 / 1000 * (v * v) + 637 / 1000 * (v * v * v) := by ring
    rw [e]; linarith
  have b1 := (mul_le_mul_of_nonneg_right k1 θ0).trans lo
  have b2 := hi'.trans (mul_le_mul_of_nonneg_right k2 θ0)
  rw [abs_le]
  constructor <;> linarith

private lemma cos_error {v θ q : ℝ} (v0 : 0 < v) (v1 : v ≤ 1 / 100000000) (θ0 : 0 ≤ θ) (θpi : θ ≤ Real.pi)
    (dq : |q - θ| ≤ 265 / 100 * v * θ) : |Real.cos q - Real.cos θ| ≤ 5 * v := by
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have sin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi θ0 θpi
  have s1 : |Real.sin ((q - θ) / 2)| ≤ |q - θ| / 2 := by
    refine (Real.abs_sin_le_abs).trans (le_of_eq ?_)
    rw [abs_div, abs_two]
  have s2 : |Real.sin ((q + θ) / 2)| ≤ Real.sin θ + |q - θ| / 2 := by
    have h := Real.abs_sin_sub_sin_le ((q + θ) / 2) θ
    have e : (q + θ) / 2 - θ = (q - θ) / 2 := by ring
    rw [e, abs_div, abs_two] at h
    have t := abs_sub_abs_le_abs_sub (Real.sin ((q + θ) / 2)) (Real.sin θ)
    rw [abs_of_nonneg sin0] at t
    linarith
  have c : |Real.cos q - Real.cos θ| ≤ |q - θ| * Real.sin θ + |q - θ| * (|q - θ| / 2) := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul]
    have e : |(-2 : ℝ)| = 2 := by norm_num
    rw [e]
    have m1 := mul_le_mul s2 s1 (abs_nonneg _) (add_nonneg sin0 (div_nonneg (abs_nonneg _) zero_le_two))
    linarith
  have ms := mul_sin_le θ0 θpi
  have d9 : |q - θ| ≤ 9 * v := by
    refine dq.trans ?_
    have : θ ≤ 3.1416 := θpi.trans pi4.le
    norm_num at this
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 265 / 100 * v by linarith)
    linarith
  have h1 : |q - θ| * Real.sin θ ≤ 265 / 100 * v * θ * Real.sin θ := mul_le_mul_of_nonneg_right dq sin0
  have h2 : 265 / 100 * v * θ * Real.sin θ ≤ 265 / 100 * v * (37 / 20) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ms (by linarith)
  have h3 : |q - θ| * (|q - θ| / 2) ≤ 9 * v * (9 * v / 2) :=
    mul_le_mul d9 (by linarith) (div_nonneg (abs_nonneg _) zero_le_two) (by linarith)
  have h4 : v * v ≤ v * (1 / 100000000) := mul_le_mul_of_nonneg_left v1 v0.le
  have e : 9 * v * (9 * v / 2) = 81 / 2 * (v * v) := by ring
  linarith

/-- The exact values of `chebyshev_zeros` are zeros of `T_m`. -/
private lemma zero_of_T (m i : ℕ) (hm : 0 < m) :
    (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-Real.cos ((2 * i + 1) * Real.pi / (2 * m))) = 0 := by
  have mr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Real.cos_pi_sub, Polynomial.Chebyshev.T_real_cos]
  have e : ((m : ℤ) : ℝ) * (Real.pi - (2 * i + 1) * Real.pi / (2 * m)) =
      (m : ℕ) * Real.pi - (2 * i + 1) * Real.pi / 2 := by push_cast; field_simp
  have c : Real.cos ((2 * i + 1) * Real.pi / 2) = 0 :=
    Real.cos_eq_zero_iff.2 ⟨i, by push_cast; ring⟩
  rw [e, Real.cos_sub, c, Real.sin_nat_mul_pi, mul_zero, zero_mul, add_zero]

/-- **Contract of `chebyshev_zeros`.** For `1 ≤ m ≤ 513` all entries are finite, within `105 u` of the numbers
`-cos((2i+1)π/(2m))`, smaller than 1 in size, and increasing; and these numbers are zeros of `T_m`. -/
theorem chebyshev_zeros.contract (M : ArithModel) {m : ℕ} (hm : m ≤ 513) {y : Fin m → Float64Val}
    (returned : y ∈ chebyshev_zeros M m) :
    (∀ i : Fin m, (y i).IsFin ∧ |(y i).val + Real.cos ((2 * (i : ℕ) + 1) * Real.pi / (2 * m))| ≤ 105 * u ∧
      |(y i).val| < 1) ∧
    (StrictMono fun i => (y i).val) ∧
    ∀ i : Fin m,
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (-Real.cos ((2 * (i : ℕ) + 1) * Real.pi / (2 * m))) = 0 := by
  have u0 : (0 : ℝ) < u := u_pos
  have u1 : u ≤ 1 / 100000000 := by rw [u_eq]; norm_num
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have pi0 := Real.pi_pos
  have one : ∀ i : Fin m, (y i).IsFin ∧ |(y i).val + Real.cos ((2 * (i : ℕ) + 1) * Real.pi / (2 * m))| ≤ 105 * u := by
    intro i
    rw [chebyshev_zeros_def] at returned
    obtain ⟨c, hc, ey⟩ := returned i
    have hi := i.isLt
    have mpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hi
    set odd : ℝ := ((2 * (i : ℕ) + 1 : ℕ) : ℝ) with hodd
    set two : ℝ := ((2 * m : ℕ) : ℝ) with htwo
    have odd1 : 1 ≤ odd := by rw [hodd]; exact_mod_cast (show 1 ≤ 2 * (i : ℕ) + 1 by omega)
    have oddu : odd ≤ 1025 := by rw [hodd]; exact_mod_cast (show 2 * (i : ℕ) + 1 ≤ 1025 by omega)
    have two2 : 2 ≤ two := by rw [htwo]; exact_mod_cast (show 2 ≤ 2 * m by omega)
    have twou : two ≤ 1026 := by rw [htwo]; exact_mod_cast (show 2 * m ≤ 1026 by omega)
    have oddtwo : odd ≤ two := by rw [hodd, htwo]; exact_mod_cast (show 2 * (i : ℕ) + 1 ≤ 2 * m by omega)
    have big : (8192 : ℝ) ≤ omegaMax := by
      have h := (NSOrbit.RoundingBallsAux.isFloat64_zpow 13 (by norm_num) (by norm_num)).2
      rw [abs_of_nonneg (zpow_nonneg zero_le_two _)] at h
      exact le_trans (by norm_num) h
    -- whole numbers are exact
    have exact_nat : ∀ k : ℕ, k ≤ 2000 → (lit M (k : ℝ)).IsFin ∧ (lit M (k : ℝ)).val = k := by
      intro k hk
      have f : IsFloat64 (k : ℝ) := by
        refine ⟨⟨(k : ℤ), 0, ?_, by norm_num, by simp⟩, ?_⟩
        · rw [Nat.abs_cast]; exact le_trans (show (k : ℤ) ≤ 2000 by exact_mod_cast hk) (by norm_num)
        · rw [Nat.abs_cast]; exact le_trans (by exact_mod_cast (show k ≤ 8192 by omega)) big
      obtain ⟨a, b⟩ := lit_val M (x := (k : ℝ)) f.2
      exact ⟨a, b.trans (rn_of_isFloat64 M f)⟩
    obtain ⟨of, ov⟩ := exact_nat (2 * (i : ℕ) + 1) (by omega)
    obtain ⟨tf, tv⟩ := exact_nat (2 * m) (by omega)
    rw [← hodd] at of ov
    rw [← htwo] at tf tv
    obtain ⟨pf, pv⟩ := lit_val M (x := Real.pi) (by
      rw [abs_of_pos pi0]; exact le_trans (by norm_num at pi4 ⊢; linarith) big)
    have pe := rn_pi M
    set p := M.rn Real.pi with hp
    have plo : 3 ≤ p := by have := (abs_le.1 pe).1; norm_num at pi3; linarith
    have phi : p ≤ 4 := by have := (abs_le.1 pe).2; norm_num at pi4; linarith
    have normal : ∀ z : ℝ, 1 / 1000 ≤ z → (2 : ℝ) ^ (-1022 : ℤ) ≤ z := by
      intro z hz
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-10 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact this.trans (le_trans (by norm_num) hz)
    -- the product
    have prod1 : 3 ≤ odd * p := by nlinarith
    have produ : odd * p ≤ 4100 := by nlinarith
    have a_rel := rn_rel_err_pos M (normal (odd * p) (le_trans (by norm_num) prod1))
    set a := M.rn (odd * p) with ha
    have alo : 2 ≤ a := by
      have h1 := (abs_le.1 a_rel).1
      have h2 : u * (odd * p) ≤ 1 / 100000000 * 4100 := mul_le_mul u1 produ (by linarith) (by norm_num)
      linarith
    have ahi : a ≤ 4101 := by
      have h1 := (abs_le.1 a_rel).2
      have h2 : u * (odd * p) ≤ 1 / 100000000 * 4100 := mul_le_mul u1 produ (by linarith) (by norm_num)
      linarith
    have amf : (M.mul_rn (lit M odd) (lit M Real.pi)).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨of, pf, ?_⟩
      rw [ov, pv, ← ha, abs_of_nonneg (by linarith)]
      linarith
    have amv : (M.mul_rn (lit M odd) (lit M Real.pi)).val = a := by rw [mul_rn_val M amf, ov, pv]
    have quot1 : 1 / 1000 ≤ a / two := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have quotu : a / two ≤ 2100 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have q_rel := rn_rel_err_pos M (normal (a / two) quot1)
    set q := M.rn (a / two) with hq
    have two0 : (lit M two).val ≠ 0 := by rw [tv]; linarith
    have argf : (M.div_rn (M.mul_rn (lit M odd) (lit M Real.pi)) (lit M two)).IsFin := by
      rw [div_rn_finite M amf tf two0]
      refine (roundRNVal_isFin_iff M).2 ?_
      rw [amv, tv, ← hq]
      have h1 := (abs_le.1 q_rel).2
      have h2 : u * (a / two) ≤ 1 / 100000000 * 2100 := mul_le_mul u1 quotu (by linarith) (by norm_num)
      have q0 : 0 ≤ q := hq ▸ rn_nonneg M (le_trans (by norm_num) quot1)
      rw [abs_of_nonneg q0]; linarith
    have argv : (M.div_rn (M.mul_rn (lit M odd) (lit M Real.pi)) (lit M two)).val = q := by
      rw [div_rn_val M amf tf argf, amv, tv]
    set arg := M.div_rn (M.mul_rn (lit M odd) (lit M Real.pi)) (lit M two) with harg
    -- the library
    have cos1 : |Real.cos arg.val| ≤ omegaMax / 2 :=
      (Real.abs_cos_le_one _).trans (by linarith)
    obtain ⟨cf, ce⟩ := hc argf cos1
    rw [zero_mul, zero_add, argv] at ce
    have eyv : (y i).val = -c.val ∧ (y i).IsFin := by
      have e : y i = c.neg := ey
      obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin cf
      rw [e]; exact ⟨rfl, trivial⟩
    refine ⟨eyv.2, ?_⟩
    set θ : ℝ := (2 * (i : ℕ) + 1) * Real.pi / (2 * m) with hθ
    have θe : θ = odd * Real.pi / two := by rw [hθ, hodd, htwo]; push_cast; ring
    have θ0 : 0 ≤ θ := by rw [θe]; exact div_nonneg (mul_nonneg (by linarith) pi0.le) (by linarith)
    have θ0' : (0 : ℝ) ≤ odd * Real.pi / two := θe ▸ θ0
    have θpi : θ ≤ Real.pi := by
      rw [θe, div_le_iff₀ (by linarith), mul_comm Real.pi]
      exact mul_le_mul_of_nonneg_right oddtwo pi0.le
    -- the error of the argument
    have dq : |q - θ| ≤ 265 / 100 * u * θ := by
      rw [θe]
      exact arg_error u0 u1 (by linarith) (by linarith) θ0' pe a_rel q_rel
    -- the cosine
    have dc : |Real.cos q - Real.cos θ| ≤ 5 * u := cos_error u0 u1 θ0 θpi dq
    rw [eyv.1]
    have t : |(-c.val) + Real.cos θ| ≤ |c.val - Real.cos q| + |Real.cos q - Real.cos θ| := by
      have h := abs_sub_le c.val (Real.cos q) (Real.cos θ)
      rw [show -c.val + Real.cos θ = -(c.val - Real.cos θ) by ring, abs_neg]
      exact h
    linarith
  -- size and order
  have range : ∀ i : Fin m, let θ := (2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * m)
      Real.pi / (2 * m) ≤ θ ∧ θ ≤ Real.pi - Real.pi / (2 * m) := by
    intro i θ
    have hi := i.isLt
    have mr : (0 : ℝ) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hi
    have i1 : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hi
    have i0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : θ = (2 * ((i : ℕ) : ℝ) + 1) * (Real.pi / (2 * m)) := by simp only [θ]; ring
    have d0 : 0 ≤ Real.pi / (2 * m) := by positivity
    have full : (2 * (m : ℝ)) * (Real.pi / (2 * m)) = Real.pi := by field_simp
    constructor
    · rw [e]; exact le_mul_of_one_le_left d0 (by linarith)
    · have h := mul_le_mul_of_nonneg_right (show 2 * ((i : ℕ) : ℝ) + 1 ≤ 2 * m - 1 by linarith) d0
      rw [e]
      linarith
  refine ⟨fun i => ⟨(one i).1, (one i).2, ?_⟩, fun i j hij => ?_,
    fun i => zero_of_T m i (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩
  · have hi := i.isLt
    have mr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have mu : (m : ℝ) ≤ 513 := by exact_mod_cast hm
    have m0 : (0 : ℝ) < m := by linarith
    obtain ⟨lo, hi'⟩ := range i
    set θ := (2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * m) with hθ
    set d := Real.pi / (2 * m) with hd
    have d0 : 0 ≤ d := by positivity
    have dpi : d ≤ Real.pi / 2 := by
      rw [hd]; exact div_le_div_of_nonneg_left pi0.le two_pos (by linarith)
    have c1 : |Real.cos θ| ≤ Real.cos d := by
      rw [abs_le]
      constructor
      · have h := Real.cos_le_cos_of_nonneg_of_le_pi (x := d) (y := Real.pi - θ) d0 (by linarith) (by linarith)
        rw [Real.cos_pi_sub] at h
        linarith
      · exact Real.cos_le_cos_of_nonneg_of_le_pi d0 (by linarith) lo
    have c2 : Real.cos d ≤ 1 - 1 / (2 * (m : ℝ) ^ 2) := by
      have j := Real.mul_le_sin (x := d / 2) (by positivity) (by linarith)
      have e : 2 / Real.pi * (d / 2) = 1 / (2 * m) := by rw [hd]; field_simp
      rw [e] at j
      have s := Real.sin_sq_eq_half_sub (d / 2)
      rw [show 2 * (d / 2) = d by ring] at s
      have sq := pow_le_pow_left₀ (by positivity) j 2
      have e2 : (1 / (2 * (m : ℝ))) ^ 2 * 2 = 1 / (2 * (m : ℝ) ^ 2) := by field_simp
      linarith
    have c3 : 105 * u < 1 / (2 * (m : ℝ) ^ 2) := by
      have h1 : (1 : ℝ) / (2 * 513 ^ 2) ≤ 1 / (2 * (m : ℝ) ^ 2) := by
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have := pow_le_pow_left₀ m0.le mu 2
        linarith
      refine lt_of_lt_of_le ?_ h1
      rw [u_eq]; norm_num
    have t : |(y i).val| ≤ |(y i).val + Real.cos θ| + |Real.cos θ| := by
      have h := abs_add_le ((y i).val + Real.cos θ) (-Real.cos θ)
      rwa [add_neg_cancel_right, abs_neg] at h
    linarith [(one i).2]
  · have hi := i.isLt
    have hj := j.isLt
    have ij : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have mr : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have mu : (m : ℝ) ≤ 513 := by exact_mod_cast hm
    have m0 : (0 : ℝ) < m := by linarith
    set θi := (2 * ((i : ℕ) : ℝ) + 1) * Real.pi / (2 * m) with hθi
    set θj := (2 * ((j : ℕ) : ℝ) + 1) * Real.pi / (2 * m) with hθj
    set k := (2 * ((i : ℕ) : ℝ) + 3) * Real.pi / (2 * m) with hk
    have i0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have i2 : ((i : ℕ) : ℝ) + 2 ≤ m := by exact_mod_cast (show (i : ℕ) + 2 ≤ m by omega)
    have kj : k ≤ θj := by
      have h : 2 * ((i : ℕ) : ℝ) + 3 ≤ 2 * ((j : ℕ) : ℝ) + 1 := by
        have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast ij
        linarith
      rw [hk, hθj]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h pi0.le) (by positivity)
    have θjpi : θj ≤ Real.pi := by
      have h := (range j).2
      have : 0 ≤ Real.pi / (2 * (m : ℝ)) := by positivity
      linarith
    have k0 : 0 ≤ k := by positivity
    have mono : Real.cos θj ≤ Real.cos k := Real.cos_le_cos_of_nonneg_of_le_pi k0 θjpi kj
    have gap : 4 / (m : ℝ) ^ 2 ≤ Real.cos θi - Real.cos k := by
      set s := (((i : ℕ) : ℝ) + 1) * Real.pi / m with hs
      set d := Real.pi / (2 * m) with hd
      have e : Real.cos θi - Real.cos k = 2 * Real.sin s * Real.sin d := by
        rw [Real.cos_sub_cos]
        have e1 : (θi + k) / 2 = s := by rw [hθi, hk, hs]; ring
        have e2 : (θi - k) / 2 = -d := by rw [hθi, hk, hd]; ring
        rw [e1, e2, Real.sin_neg]; ring
      have d0 : 0 ≤ d := by positivity
      have dpi : d ≤ Real.pi / 2 := by
        rw [hd]; exact div_le_div_of_nonneg_left pi0.le two_pos (by linarith)
      have sd : 1 / (m : ℝ) ≤ Real.sin d := by
        have j := Real.mul_le_sin d0 dpi
        have e : 2 / Real.pi * d = 1 / m := by rw [hd]; field_simp
        rwa [e] at j
      set w := Real.pi / m with hw
      have w0 : 0 ≤ w := by positivity
      have wpi : w ≤ Real.pi / 2 := by
        rw [hw]; exact div_le_div_of_nonneg_left pi0.le two_pos mr
      have sw : 2 / (m : ℝ) ≤ Real.sin w := by
        have j := Real.mul_le_sin w0 wpi
        have e : 2 / Real.pi * w = 2 / m := by rw [hw]; field_simp
        rwa [e] at j
      have ss : Real.sin w ≤ Real.sin s := by
        have se : s = (((i : ℕ) : ℝ) + 1) * w := by rw [hs, hw]; ring
        have full : (m : ℝ) * w = Real.pi := by rw [hw]; field_simp
        have ws : w ≤ s := by rw [se]; exact le_mul_of_one_le_left w0 (by linarith)
        have sw' : s ≤ Real.pi - w := by
          have h := mul_le_mul_of_nonneg_right (show ((i : ℕ) : ℝ) + 1 ≤ m - 1 by linarith) w0
          rw [se]; linarith
        rcases le_total s (Real.pi / 2) with h | h
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h ws
        · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := w) (y := Real.pi - s) (by linarith) (by linarith)
            (by linarith)
          rwa [Real.sin_pi_sub] at this
      have s2 : 2 / (m : ℝ) ≤ Real.sin s := sw.trans ss
      have prod := mul_le_mul s2 sd (by positivity) (le_trans (by positivity) s2)
      have e3 : 4 / (m : ℝ) ^ 2 = 2 * (2 / (m : ℝ) * (1 / (m : ℝ))) := by field_simp; ring
      rw [e, e3]
      linarith
    have big : 210 * u < 4 / (m : ℝ) ^ 2 := by
      have h1 : (4 : ℝ) / 513 ^ 2 ≤ 4 / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ m0.le mu 2)
      refine lt_of_lt_of_le ?_ h1
      rw [u_eq]; norm_num
    have a := (abs_le.1 (one i).2).2
    have b := (abs_le.1 (one j).2).1
    rw [← hθi] at a
    rw [← hθj] at b
    show (y i).val < (y j).val
    linarith

/-- There is a result for every `m`. -/
theorem chebyshev_zeros.exists_result (M : ArithModel) (m : ℕ) : ∃ y, y ∈ chebyshev_zeros M m := by
  rw [chebyshev_zeros_def]
  refine Prog.exists_each fun i => Prog.exists_bind ?_ (fun _ _ => Prog.exists_pure _)
  set z := Real.cos (M.div_rn (M.mul_rn (lit M ((2 * (i : ℕ) + 1 : ℕ) : ℝ)) (lit M Real.pi))
    (lit M ((2 * m : ℕ) : ℝ))).val with hz
  have z1 : |z| ≤ 1 := hz ▸ Real.abs_cos_le_one _
  refine ⟨lit M z, fun _ _ => ?_⟩
  obtain ⟨a, b⟩ := lit_val M (x := z) (z1.trans (le_trans one_le_two two_le_omegaMax))
  refine ⟨a, ?_⟩
  rw [b, zero_mul, zero_add]
  have h := abs_rn_sub_le M z
  have h1 : u * |z| ≤ u := mul_le_of_le_one_right u_nonneg z1
  have h2 : etaMin ≤ u := by
    unfold etaMin; rw [u_eq]
    have e : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact e.trans (le_of_eq (by norm_num))
  linarith [u_nonneg, etaMin_nonneg]

/-! ### `suprema_of_rows`, the step of lines 788-789 -/

/-- The conversion of a 64-bit number to 32 bits (IEEE 754): rounded to nearest with 24 digits, infinite from `2^128`
on. A number of 32 bits is held as the equal 64-bit number. -/
noncomputable def float32 (M : ArithModel) : Float64Val → Float64Val
  | .finite v _ =>
      if |M.rn32 v| < (2 : ℝ) ^ (128 : ℤ) then lit M (M.rn32 v)
      else if 0 < M.rn32 v then .posInf else .negInf
  | x => x

/-- `suprema_of_rows`, lines 788-789: the entries `hb` of 64 bits (the bounds of single labels that
`_sub_cell_suprema` returns) are multiplied by `1 + 1e-6`, stored with 32 bits, and compared with themselves; the second
output is the number of entries that are now smaller. The index `ι` runs over all entries of all rows. -/
noncomputable def suprema_of_rows (M : ArithModel) {ι : Type} [Fintype ι] (hb : ι → Float64Val) :
    (ι → Float64Val) × ℕ :=
  let X := fun i => float32 M (M.mul_rn (hb i) (M.add_rn float64One (lit M (1 / 10 ^ 6))))
  (X, open Classical in (Finset.univ.filter fun i => Float64Val.lt (X i) (hb i)).card)

private lemma float32_spec (M : ArithModel) (y : Float64Val) (h : (float32 M y).IsFin) :
    y.IsFin ∧ |(float32 M y).val| < (2 : ℝ) ^ (128 : ℤ) := by
  rcases y with ⟨v, hv⟩ | _ | _ | _
  · refine ⟨trivial, ?_⟩
    unfold float32 at h ⊢
    by_cases c : |M.rn32 v| < (2 : ℝ) ^ (128 : ℤ)
    swap
    · simp only [if_neg c] at h
      split_ifs at h <;> exact h.elim
    simp only [if_pos c] at h ⊢
    have d : IsFloat64Unbounded (M.rn32 v) := by
      obtain ⟨n, e, hn, he, hx⟩ := M.rn32_mem v
      exact ⟨n, e, le_trans hn (by norm_num), le_trans (by norm_num) he, hx⟩
    have e : (lit M (M.rn32 v)).val = M.rn (M.rn32 v) := roundRNVal_val M h
    rw [e, rn_of_unbounded M d]
    exact c
  all_goals exact absurd h (by simp [float32, Float64Val.IsFin])

/-- **Contract of the step.** `a i` is the exact size `|Â|` of the scaled amplitude of the entry `i`; a finite
64-bit number `hb i` bounds it (supplied by the contract of `_sub_cell_suprema`, `SubCellFull.lean`, relative to its hypotheses). Then:
every finite entry of 32 bits is below `2^128`; an entry that was not counted and is finite bounds `a i`; so if the count
is 0, all finite entries bound. -/
theorem suprema_of_rows.contract (M : ArithModel) {ι : Type} [Fintype ι] {hb : ι → Float64Val} {a : ι → ℝ}
    (bound : ∀ i, (hb i).IsFin → a i ≤ (hb i).val) :
    let X := (suprema_of_rows M hb).1
    (∀ i, (X i).IsFin → |(X i).val| < (2 : ℝ) ^ (128 : ℤ)) ∧
    (∀ i, ¬ Float64Val.lt (X i) (hb i) → (X i).IsFin → a i ≤ (X i).val) ∧
    ((suprema_of_rows M hb).2 = 0 → ∀ i, (X i).IsFin → a i ≤ (X i).val) := by
  intro X
  have one : ∀ i, ¬ Float64Val.lt (X i) (hb i) → (X i).IsFin → a i ≤ (X i).val := by
    intro i nlt fin
    have f := (float32_spec M _ fin).1
    have fh : (hb i).IsFin := (mul_rn_isFin_args M f).1
    refine (bound i fh).trans ?_
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin fh
    obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin fin
    rw [ev, ew] at nlt ⊢
    exact not_lt.1 nlt
  refine ⟨fun i h => (float32_spec M _ h).2, one, fun zero i fin => one i (fun c => ?_) fin⟩
  classical
  have e := Finset.card_eq_zero.1 zero
  have mem : i ∈ Finset.univ.filter fun i => Float64Val.lt (X i) (hb i) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, c⟩
  exact Finset.notMem_empty i (e ▸ mem)

/-! ### Shared steps of rounding -/

private lemma big_le_omega : (2 : ℝ) ^ (1000 : ℤ) ≤ omegaMax := by
  have h := (isFloat64_zpow (e := 1000) (by norm_num) (by norm_num)).2
  rwa [abs_of_nonneg (zpow_nonneg zero_le_two _)] at h

private lemma le_big {x : ℝ} (h : x ≤ 2 ^ 100) : x ≤ (2 : ℝ) ^ (1000 : ℤ) := by
  refine h.trans ?_
  rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

private lemma small_le_etaBound {x : ℝ} (h : (1 : ℝ) / 2 ^ 200 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  refine le_trans ?_ h
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

private lemma rn_fin (M : ArithModel) {x : ℝ} (h : |x| ≤ 2 ^ 100) : |M.rn x| ≤ omegaMax :=
  abs_rn_le_omegaMax M ((le_big h).trans big_le_omega)

private lemma mul_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ 2 ^ 100) : (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have f := (mul_rn_isFin_iff M).2 ⟨ha, hb, rn_fin M h⟩
  exact ⟨f, mul_rn_val M f⟩

private lemma add_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ 2 ^ 100) : (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have f := (add_rn_isFin_iff M).2 ⟨ha, hb, rn_fin M h⟩
  exact ⟨f, add_rn_val M f⟩

private lemma sub_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| ≤ 2 ^ 100) : (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  have f := (sub_rn_isFin_iff M).2 ⟨ha, hb, rn_fin M h⟩
  exact ⟨f, sub_rn_val M f⟩

private lemma div_ok (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hb0 : b.val ≠ 0)
    (h : |a.val / b.val| ≤ 2 ^ 100) : (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
  have f : (M.div_rn a b).IsFin := by
    rw [div_rn_finite M ha hb hb0]; exact (roundRNVal_isFin_iff M).2 (rn_fin M h)
  exact ⟨f, div_rn_val M ha hb f⟩

private lemma lit_ok (M : ArithModel) {x : ℝ} (h : |x| ≤ 2 ^ 100) : (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M ((le_big h).trans big_le_omega)

private lemma rn_between (M : ArithModel) {x : ℝ} (h : (1 : ℝ) / 2 ^ 200 ≤ x) :
    (1 - u) * x ≤ M.rn x ∧ M.rn x ≤ (1 + u) * x := by
  have := abs_le.1 (rn_rel_err_pos M (small_le_etaBound h))
  constructor <;> linarith [this.1, this.2]

private lemma u_small : u ≤ 1 / 9000000000000000 := by
  rw [u_eq]; norm_num

private lemma two_u_nat : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num

/-! ### `_up`, lines 56-57 -/

/-- The factor `ROUND_UP` of line 21: `1 + 10⁻¹²` in double arithmetic. -/
noncomputable def roundUp (M : ArithModel) : Float64Val := M.add_rn float64One (lit M (1 / 10 ^ 12))

/-- `_up`, line 57: the product with the factor of line 21, rounded once. -/
noncomputable def _up (M : ArithModel) (v : Float64Val) : Float64Val := M.mul_rn v (roundUp M)

private lemma one_fin : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, rfl⟩

/-- The factor is exactly `1 + 9008 u`. -/
private lemma roundUp_val (M : ArithModel) : (roundUp M).IsFin ∧ (roundUp M).val = 1 + 9008 * u := by
  have eu : u = 1 / 9007199254740992 := two_u_nat
  obtain ⟨ef, ev⟩ := lit_ok M (x := 1 / 10 ^ 12) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have e0 := abs_le.1 (rn_rel_err_pos M (small_le_etaBound (x := 1 / 10 ^ 12) (by norm_num)))
  set e := M.rn (1 / 10 ^ 12) with he
  have ue : u * (1 / 10 ^ 12) ≤ 1 / 10 ^ 27 := by rw [eu]; norm_num
  have elo : 1 / 10 ^ 12 - 1 / 10 ^ 27 ≤ e := by linarith [e0.1]
  have ehi : e ≤ 1 / 10 ^ 12 + 1 / 10 ^ 27 := by linarith [e0.2]
  obtain ⟨f, v⟩ := add_ok M (a := float64One) (b := lit M (1 / 10 ^ 12)) one_fin.1 ef
    (by
      rw [one_fin.2, ev, abs_of_nonneg (by norm_num at elo ⊢; linarith)]
      norm_num at ehi ⊢; linarith)
  refine ⟨f, ?_⟩
  unfold roundUp
  rw [v, one_fin.2, ev]
  set y := M.rn (1 + e) with hy
  have dbl : IsFloat64Unbounded (1 + 9008 * u) := by
    refine ⟨2 ^ 52 + 4504, -52, by norm_num, by norm_num, ?_⟩
    rw [eu]; norm_num
  have near : |y - (1 + e)| ≤ |1 + 9008 * u - (1 + e)| := M.rn_nearest _ _ dbl
  have d : |1 + 9008 * u - (1 + e)| ≤ 81 / 100 * u := by
    rw [abs_le, eu]; norm_num at elo ehi ⊢; constructor <;> linarith
  have yb := abs_le.1 (near.trans d)
  have ylo : 1 + 9006 * u ≤ y := by
    have := yb.1; rw [eu] at this ⊢; norm_num at this elo ⊢; linarith
  have yhi : y ≤ 1 + 9009 * u := by
    have := yb.2; rw [eu] at this ⊢; norm_num at this ehi ⊢; linarith
  obtain ⟨n, ex, hn, _, hyn⟩ := M.rn_mem (1 + e)
  rw [← hy] at hyn
  have y1 : 1 ≤ y := by rw [eu] at ylo; norm_num at ylo; linarith
  have exlo : -52 ≤ ex := by
    by_contra c
    have c' : ex ≤ -53 := by omega
    have p1 : (2 : ℝ) ^ ex ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two c'
    have p0 : (0 : ℝ) ≤ 2 ^ ex := zpow_nonneg zero_le_two _
    have n1 : (n : ℝ) ≤ 2 ^ 53 - 1 := by
      have : n ≤ 2 ^ 53 - 1 := (le_abs_self n).trans hn
      exact_mod_cast this
    have : y ≤ (2 ^ 53 - 1) * 2 ^ (-53 : ℤ) := by
      rw [hyn]; exact mul_le_mul n1 p1 p0 (by norm_num)
    have : y < 1 := lt_of_le_of_lt this (by norm_num)
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ex = (m : ℤ) - 52 := ⟨(ex + 52).toNat, by omega⟩
  set k : ℤ := n * 2 ^ m with hk
  have yk : y = (k : ℝ) * (1 / 2 ^ 52) := by
    rw [hyn, hm, zpow_sub₀ two_ne_zero, zpow_natCast, hk]
    push_cast
    rw [show (2 : ℝ) ^ (52 : ℤ) = 2 ^ 52 by norm_cast]; ring
  have klo : (2 : ℤ) ^ 52 + 4503 < k := by
    have : ((2 : ℝ) ^ 52 + 4503) < k := by
      have h := ylo; rw [yk, eu] at h; norm_num at h ⊢; linarith
    exact_mod_cast this
  have khi : k < (2 : ℤ) ^ 52 + 4505 := by
    have : (k : ℝ) < (2 : ℝ) ^ 52 + 4505 := by
      have h := yhi; rw [yk, eu] at h; norm_num at h ⊢; linarith
    exact_mod_cast this
  have kv : k = 2 ^ 52 + 4504 := by omega
  rw [yk, kv, eu]; norm_num

/-- For a finite `v ≥ 0` the raised number is not below `v`, also if it is `+∞`; so it is not "not a number". -/
theorem _up.le (M : ArithModel) (v : Float64Val) (vf : v.IsFin) (v0 : 0 ≤ v.val) : v.le (_up M v) := by
  obtain ⟨cf, cv⟩ := roundUp_val M
  have u0 := u_pos
  obtain ⟨x, hx, ev⟩ := exists_finite_of_isFin vf
  obtain ⟨c, hc, ec⟩ := exists_finite_of_isFin cf
  have nn : NonNegOrInf (_up M v) := by
    refine nonNegOrInf_mul_rn M (nonNegOrInf_of_fin vf v0) (nonNegOrInf_of_fin cf ?_)
    rw [cv]; linarith
  have notnan : _up M v ≠ .nan := by
    rw [ev]; unfold _up
    rw [ec, M.mul_rn_eq]
    simp only [ieeeMul]
    unfold roundRNVal; split_ifs <;> simp
  have big : (_up M v).IsFin → v.val ≤ (_up M v).val := by
    intro rf
    have e : (_up M v).val = M.rn (v.val * (1 + 9008 * u)) := by
      unfold _up at rf ⊢; rw [mul_rn_val M rf, cv]
    have h : M.rn v.val = v.val := rn_of_unbounded M (isFloat64Unbounded_val vf)
    rw [e]
    refine le_trans (le_of_eq h.symm) (rn_mono M (le_mul_of_one_le_right v0 ?_))
    linarith
  have vx : v.val = x := by rw [ev]; rfl
  generalize hw : _up M v = w at nn notnan big ⊢
  rcases w with ⟨y, hy⟩ | _ | _ | _
  · have h : v.val ≤ y := big trivial
    rw [ev]; exact vx ▸ h
  · rw [ev]; trivial
  · exact absurd rfl nn.1
  · exact absurd rfl notnan

/-- **Contract of `_up`.** A finite result comes from a finite argument. For `v ≥ 0` it is at least `v`, and at least
`(1 + 9006 u) v` if `v ≥ 2^-1021`, so it is at least every `y ≥ 0` with `(1 - 9000 u) y ≤ v`. `+∞` and not a number
stay. -/
theorem _up.contract (M : ArithModel) (v : Float64Val) :
    ((_up M v).IsFin → v.IsFin) ∧
    (v.IsFin → 0 ≤ v.val → (_up M v).IsFin →
      v.val ≤ (_up M v).val ∧
      ((2 : ℝ) ^ (-1021 : ℤ) ≤ v.val → (1 + 9006 * u) * v.val ≤ (_up M v).val ∧
        ∀ y : ℝ, 0 ≤ y → (1 - 9000 * u) * y ≤ v.val → y ≤ (_up M v).val)) ∧
    (v = .posInf → _up M v = .posInf) ∧ (v = .nan → _up M v = .nan) := by
  obtain ⟨cf, cv⟩ := roundUp_val M
  have u0 := u_pos
  have us := u_small
  refine ⟨fun h => (mul_rn_isFin_args M h).1, fun vf v0 rf => ?_, ?_, ?_⟩
  · have e : (_up M v).val = M.rn (v.val * (1 + 9008 * u)) := by
      unfold _up at rf ⊢; rw [mul_rn_val M rf, cv]
    have low : v.val ≤ (_up M v).val := by
      have h : M.rn v.val = v.val := rn_of_unbounded M (isFloat64Unbounded_val vf)
      rw [e]
      refine le_of_eq_of_le h.symm (rn_mono M ?_)
      exact le_mul_of_one_le_right v0 (by linarith)
    refine ⟨low, fun big => ?_⟩
    have h1 : (1 + 9006 * u) * v.val ≤ (_up M v).val := by
      have nb : (2 : ℝ) ^ (-1022 : ℤ) ≤ v.val * (1 + 9008 * u) := by
        refine le_trans ?_ (le_mul_of_one_le_right v0 (by linarith))
        exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) big
      have r := (abs_le.1 (rn_rel_err_pos M nb)).1
      rw [e]
      have k : (1 + 9006 * u) ≤ (1 + 9008 * u) * (1 - u) := by
        have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
        nlinarith
      have := mul_le_mul_of_nonneg_left k v0
      nlinarith
    refine ⟨h1, fun y y0 hy => le_trans ?_ h1⟩
    have k : 1 ≤ (1 + 9006 * u) * (1 - 9000 * u) := by
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      nlinarith
    calc y = 1 * y := (one_mul y).symm
      _ ≤ ((1 + 9006 * u) * (1 - 9000 * u)) * y := mul_le_mul_of_nonneg_right k y0
      _ = (1 + 9006 * u) * ((1 - 9000 * u) * y) := by ring
      _ ≤ (1 + 9006 * u) * v.val := mul_le_mul_of_nonneg_left hy (by linarith)
  · rintro rfl
    have c0 : 0 < 1 + 9008 * u := by linarith
    obtain ⟨c, hc, ec⟩ := exists_finite_of_isFin cf
    have : c = 1 + 9008 * u := by rw [← cv, ec]; rfl
    unfold _up
    rw [M.mul_rn_eq, ec]
    simp only [ieeeMul]
    rw [if_neg (by rw [this]; exact c0.ne'), if_pos (by rw [this]; exact c0)]
  · rintro rfl
    obtain ⟨c, hc, ec⟩ := exists_finite_of_isFin cf
    unfold _up
    rw [M.mul_rn_eq, ec]
    rfl

/-! ### `ellipse_arcs`, lines 64-74 -/

/-- `ellipse_arcs(rho, n)`. Line 70: `(k + 1/2) π / n`, the product and the quotient rounded. Lines 71-72: the half
axes, three rounded operations each. Line 73: NumPy's cosine and sine, absolute error at most `1000 u` (L7). Line 74:
the centres (one product for each part) and the radius `a π / n / 2`, raised. -/
noncomputable irreducible_def ellipse_arcs (M : ArithModel) (rho : Float64Val) (n : ℕ) :
    Prog ((Fin n → ComplexF) × Float64Val) :=
  let a := M.div_rn (M.add_rn rho (M.div_rn float64One rho)) (lit M 2)
  let b := M.div_rn (M.sub_rn rho (M.div_rn float64One rho)) (lit M 2)
  do
  let w ← Prog.each fun (k : Fin n) => do
    let angle := M.div_rn (M.mul_rn (lit M ((k : ℕ) + 1 / 2)) (lit M Real.pi)) (lit M (n : ℝ))
    let c ← Lib.approx angle.IsFin 0 (1000 * u) (Real.cos angle.val)
    let s ← Lib.approx angle.IsFin 0 (1000 * u) (Real.sin angle.val)
    pure ((M.mul_rn a c, M.mul_rn b s) : ComplexF)
  pure (w, _up M (M.div_rn (M.div_rn (M.mul_rn a (lit M Real.pi)) (lit M (n : ℝ))) (lit M 2)))

private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  set f : ℝ → ℝ := fun z => z - z ^ 3 / 6 + z ^ 5 / 120 - Real.sin z with hf
  have d : ∀ z, HasDerivAt f (1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z) z := by
    intro z
    have h := ((((hasDerivAt_id z).sub ((hasDerivAt_pow 3 z).div_const 6)).add
      ((hasDerivAt_pow 5 z).div_const 120)).sub (Real.hasDerivAt_sin z))
    refine h.congr_deriv ?_
    norm_num
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun z _ => (d z).continuousAt.continuousWithinAt)
      (fun z _ => (d z).differentiableAt.differentiableWithinAt) (fun z _ => ?_)
    rw [(d z).deriv]
    linarith [cos_le_quartic z]
  have h := mono (Set.self_mem_Ici) hx hx
  have f0 : f 0 = 0 := by simp [hf]
  rw [f0] at h
  simp only [hf] at h
  linarith

private lemma arc_gap : 2 * Real.sin (Real.pi / 128) + 49 / 10 ^ 7 + 2 / 10 ^ 8 ≤ Real.pi / 64 := by
  have p3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have p4 : Real.pi < 3.1416 := Real.pi_lt_d4
  set x := Real.pi / 128 with hx
  have x1 : (3.1415 : ℝ) / 128 ≤ x := by rw [hx]; linarith
  have x2 : x ≤ 3.1416 / 128 := by rw [hx]; linarith
  have x0 : 0 ≤ x := le_trans (by norm_num) x1
  have h := sin_le_quintic x0
  have c3 := pow_le_pow_left₀ (by norm_num) x1 3
  have c5 := pow_le_pow_left₀ x0 x2 5
  have e : Real.pi / 64 = 2 * x := by rw [hx]; ring
  rw [e]
  norm_num at c3 c5 ⊢
  linarith

/-- The distance of two points of the upper half of an ellipse, `0 ≤ b ≤ a`. -/
private lemma arc_dist {a b φ ψ : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ba : b ≤ a) (d : |φ - ψ| ≤ Real.pi / 64) :
    ‖((⟨a * Real.cos φ, b * Real.sin φ⟩ : ℂ) - ⟨a * Real.cos ψ, b * Real.sin ψ⟩)‖
      ≤ a * (2 * Real.sin (Real.pi / 128)) := by
  have pi0 := Real.pi_pos
  have s0 : 0 ≤ Real.sin (Real.pi / 128) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  set t := (φ - ψ) / 2 with ht
  have td : |t| ≤ Real.pi / 128 := by rw [ht, abs_div, abs_two]; linarith
  have st : Real.sin t ^ 2 ≤ Real.sin (Real.pi / 128) ^ 2 := by
    have h := abs_le.1 td
    have m1 : Real.sin t ≤ Real.sin (Real.pi / 128) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h.2
    have m2 : Real.sin (-(Real.pi / 128)) ≤ Real.sin t :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h.1
    rw [Real.sin_neg] at m2
    exact sq_le_sq' m2 m1
  have key : (Real.cos φ - Real.cos ψ) ^ 2 + (Real.sin φ - Real.sin ψ) ^ 2 = 4 * Real.sin t ^ 2 := by
    have h1 := Real.sin_sq_eq_half_sub t
    rw [show 2 * t = φ - ψ by rw [ht]; ring, Real.cos_sub] at h1
    have h2 := Real.sin_sq_add_cos_sq φ
    have h3 := Real.sin_sq_add_cos_sq ψ
    nlinarith
  have r0 : 0 ≤ a * (2 * Real.sin (Real.pi / 128)) := mul_nonneg a0 (mul_nonneg zero_le_two s0)
  refine (sq_le_sq₀ (norm_nonneg _) r0).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  have bb : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ b0 ba 2
  have h1 := mul_le_mul_of_nonneg_right bb (sq_nonneg (Real.sin φ - Real.sin ψ))
  have h2 := mul_le_mul_of_nonneg_left st (show 0 ≤ 4 * a ^ 2 by positivity)
  have h3 : a ^ 2 * ((Real.cos φ - Real.cos ψ) ^ 2 + (Real.sin φ - Real.sin ψ) ^ 2)
      = 4 * a ^ 2 * Real.sin t ^ 2 := by rw [key]; ring
  nlinarith

private lemma norm_le_parts (z : ℂ) {x y : ℝ} (hx : |z.re| ≤ x) (hy : |z.im| ≤ y) : ‖z‖ ≤ x + y :=
  (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hx hy)

private lemma axes_spec (M : ArithModel) {rho : Float64Val} (rf : rho.IsFin) (r1 : 1 ≤ rho.val)
    (r14 : rho.val ≤ 14) :
    let a := (rho.val + 1 / rho.val) / 2
    let b := (rho.val - 1 / rho.val) / 2
    let ah := M.div_rn (M.add_rn rho (M.div_rn float64One rho)) (lit M 2)
    let bh := M.div_rn (M.sub_rn rho (M.div_rn float64One rho)) (lit M 2)
    (1 ≤ a ∧ a ≤ 8 ∧ 0 ≤ b ∧ b ≤ a) ∧ (ah.IsFin ∧ |ah.val - a| ≤ 50 * u * a) ∧
      (bh.IsFin ∧ |bh.val - b| ≤ 60 * u * a) := by
  intro a b ah' bh'
  have u0 := u_pos
  have us := u_small
  set r := rho.val with hr
  have r0 : (0 : ℝ) < r := by linarith
  set iv := 1 / r with hiv
  have iv1 : iv ≤ 1 := by rw [hiv]; exact (div_le_one r0).2 r1
  have iv0 : 1 / 14 ≤ iv := by rw [hiv]; exact one_div_le_one_div_of_le r0 r14
  have a1 : 1 ≤ a := by
    have h : r * iv = 1 := by rw [hiv]; field_simp
    have : 2 - r ≤ iv := by
      rw [hiv, le_div_iff₀ r0]; nlinarith only [sq_nonneg (r - 1)]
    change 1 ≤ (r + iv) / 2
    linarith
  have a8 : a ≤ 8 := by change (r + iv) / 2 ≤ 8; linarith
  have b0 : 0 ≤ b := by change 0 ≤ (r - iv) / 2; linarith
  have ba : b ≤ a := by change (r - iv) / 2 ≤ (r + iv) / 2; linarith
  have ea : a = (r + iv) / 2 := rfl
  have eb : b = (r - iv) / 2 := rfl
  -- the half axes
  obtain ⟨tf, tv⟩ := lit_ok M (x := 2) (by norm_num)
  have rn2 : M.rn 2 = 2 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
    simpa using h
  rw [rn2] at tv
  obtain ⟨df, dv⟩ := div_ok M (a := float64One) (b := rho) one_fin.1 rf r0.ne' (by
    rw [one_fin.2, ← hr, ← hiv, abs_of_nonneg (by linarith)]; linarith)
  rw [one_fin.2, ← hr, ← hiv] at dv
  have dr := rn_between M (x := iv) (le_trans (by norm_num) iv0)
  set d := M.rn iv with hd
  have uiv : u * iv ≤ u * 1 := mul_le_mul_of_nonneg_left iv1 u0.le
  have d0 : 0 ≤ d := le_trans (mul_nonneg (by linarith) (by linarith)) dr.1
  have d2 : d ≤ 2 := dr.2.trans (by
    have e : (1 + u) * iv = iv + u * iv := by ring
    linarith)
  -- the sum
  obtain ⟨sf, sv⟩ := add_ok M rf df (by rw [← hr, dv, abs_of_nonneg (by linarith)]; linarith)
  rw [← hr, dv] at sv
  have sr := rn_between M (x := r + d) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1) (by linarith))
  set s := M.rn (r + d) with hs
  have ss : |s - 2 * a| ≤ 40 * u * a := by
    have e1 : (1 + u) * (r + d) = r + d + u * (r + d) := by ring
    have e2 : (1 - u) * (r + d) = r + d - u * (r + d) := by ring
    have e3 : (1 + u) * iv = iv + u * iv := by ring
    have e4 : (1 - u) * iv = iv - u * iv := by ring
    have h0 : u * iv ≤ u := by linarith
    have h1 : d ≤ iv + u := by linarith [dr.2]
    have h2 : u * (r + d) ≤ u * (2 * a + u) := mul_le_mul_of_nonneg_left (by rw [ea]; linarith) u0.le
    have h3 : u * (2 * a + u) = 2 * (u * a) + u * u := by ring
    have h4 : u * u ≤ u := mul_le_of_le_one_right u0.le (by linarith)
    have h5 : u ≤ u * a := le_mul_of_one_le_right u0.le a1
    have h6 : 40 * u * a = 40 * (u * a) := by ring
    rw [abs_le]
    constructor <;> linarith [sr.1, sr.2, dr.1, dr.2]
  have s1 : 1 ≤ s := by
    have := (abs_le.1 ss).1
    have h : 40 * u * a ≤ 40 * u * 8 := mul_le_mul_of_nonneg_left a8 (by linarith)
    linarith
  have s17 : s ≤ 17 := by
    have := (abs_le.1 ss).2
    have h : 40 * u * a ≤ 40 * u * 8 := mul_le_mul_of_nonneg_left a8 (by linarith)
    linarith
  obtain ⟨af, av⟩ := div_ok M sf tf (by rw [tv]; norm_num) (by
    rw [sv, tv, abs_of_nonneg (by linarith)]; linarith)
  rw [sv, tv] at av
  have ar := rn_between M (x := s / 2) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2) (by linarith))
  set ah := M.rn (s / 2) with hah
  have aherr : |ah - a| ≤ 50 * u * a := by
    have ua0 : 0 ≤ u * a := mul_nonneg u0.le (le_trans zero_le_one a1)
    have h1 : u * (s / 2) ≤ u * (a + 20 * u * a) :=
      mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 ss).2]) u0.le
    have h2 : u * (u * a) ≤ 1 / 100 * (u * a) := mul_le_mul_of_nonneg_right (by linarith) ua0
    have h3 : u * (a + 20 * u * a) = u * a + 20 * (u * (u * a)) := by ring
    have h4 : |s / 2 - a| ≤ 20 * u * a := by
      rw [show s / 2 - a = (s - 2 * a) / 2 by ring, abs_div, abs_two]; linarith
    have h5 : |ah - s / 2| ≤ u * (s / 2) := by
      rw [abs_le]; constructor <;> linarith [ar.1, ar.2]
    have h6 := abs_sub_le ah (s / 2) a
    have h7 : 20 * u * a = 20 * (u * a) := by ring
    have h8 : 50 * u * a = 50 * (u * a) := by ring
    linarith
  -- the difference
  obtain ⟨mf, mv⟩ := sub_ok M rf df (by rw [← hr, dv, abs_le]; constructor <;> linarith)
  rw [← hr, dv] at mv
  have mr := abs_rn_sub_le M (r - d)
  set m := M.rn (r - d) with hm
  have eta : etaMin ≤ u := by
    unfold etaMin; rw [u_eq]
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
  have ua : u ≤ u * a := le_mul_of_one_le_right u0.le a1
  have ua0 : 0 ≤ u * a := mul_nonneg u0.le (le_trans zero_le_one a1)
  have ua8 : u * a ≤ u * 8 := mul_le_mul_of_nonneg_left a8 u0.le
  have mm : |m - 2 * b| ≤ 40 * u * a := by
    have h1 : |r - d| ≤ 2 * a := by
      rw [abs_le, ea]; constructor <;> linarith [dr.1, dr.2, uiv]
    have h2 : u * |r - d| ≤ u * (2 * a) := mul_le_mul_of_nonneg_left h1 u0.le
    have h3 : |d - iv| ≤ u := by
      rw [abs_le]; constructor <;> linarith [dr.1, dr.2, uiv]
    have h4 := abs_sub_le m (r - d) (2 * b)
    have h5 : r - d - 2 * b = -(d - iv) := by rw [eb]; ring
    rw [h5, abs_neg] at h4
    have h6 : 40 * u * a = 40 * (u * a) := by ring
    linarith [etaMin_nonneg]
  have mabs : |m| ≤ 17 := by
    have h1 := abs_sub_abs_le_abs_sub m (2 * b)
    rw [abs_of_nonneg (mul_nonneg zero_le_two b0)] at h1
    linarith
  obtain ⟨bf, bv⟩ := div_ok M mf tf (by rw [tv]; norm_num) (by
    rw [mv, tv, abs_div, abs_two]; linarith)
  rw [mv, tv] at bv
  have br := abs_rn_sub_le M (m / 2)
  set bh := M.rn (m / 2) with hbh
  have bherr : |bh - b| ≤ 60 * u * a := by
    have h1 : |m / 2 - b| ≤ 20 * u * a := by
      rw [show m / 2 - b = (m - 2 * b) / 2 by ring, abs_div, abs_two]; linarith
    have h2 : |m / 2| ≤ b + 20 * u * a := by
      have := abs_sub_abs_le_abs_sub (m / 2) b
      rw [abs_of_nonneg b0] at this; linarith
    have h3 : u * |m / 2| ≤ u * (9 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) u0.le
    have h4 := abs_sub_le bh (m / 2) b
    have h5 : 60 * u * a = 60 * (u * a) := by ring
    have h6 : 20 * u * a = 20 * (u * a) := by ring
    linarith [etaMin_nonneg]
  exact ⟨⟨a1, a8, b0, ba⟩, ⟨af, by show |(M.div_rn _ (lit M 2)).val - a| ≤ _; rw [av]; exact aherr⟩,
    ⟨bf, by show |(M.div_rn _ (lit M 2)).val - b| ≤ _; rw [bv]; exact bherr⟩⟩

private lemma nat32 (M : ArithModel) :
    (lit M ((32 : ℕ) : ℝ)).IsFin ∧ (lit M ((32 : ℕ) : ℝ)).val = 32 := by
  have e32 : ((32 : ℕ) : ℝ) = 32 := by norm_num
  obtain ⟨nf, nv⟩ := lit_ok M (x := ((32 : ℕ) : ℝ)) (by rw [e32]; norm_num)
  have rn32' : M.rn 32 = 32 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 5) (by norm_num) (by norm_num))
    norm_num at h; exact h
  rw [e32, rn32'] at nv
  exact ⟨nf, by rw [e32]; exact nv⟩

private lemma pi_stored (M : ArithModel) :
    (lit M Real.pi).IsFin ∧ (lit M Real.pi).val = M.rn Real.pi ∧ |M.rn Real.pi - Real.pi| ≤ 2 * u ∧
      3 ≤ M.rn Real.pi ∧ M.rn Real.pi ≤ 4 := by
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have us := u_small
  obtain ⟨pf, pv⟩ := lit_ok M (x := Real.pi) (by
    rw [abs_of_pos Real.pi_pos]; linarith [show (4 : ℝ) ≤ 2 ^ 100 by norm_num])
  have pe := abs_le.1 (rn_pi M)
  refine ⟨pf, pv, rn_pi M, ?_, ?_⟩
  · have := pe.1; norm_num at pi3; linarith
  · have := pe.2; norm_num at pi4; linarith

private lemma arc_part (M : ArithModel) {a h hh e l : ℝ} (a1 : 1 ≤ a) (a8 : a ≤ 8) (eh : |hh - h| ≤ 60 * u * a)
    (h0 : 0 ≤ h) (ha' : h ≤ a) (l1 : |l| ≤ 1) (el : |e - l| ≤ 1020 * u) :
    |hh * e| ≤ 9 ∧ |M.rn (hh * e) - h * l| ≤ 2000 * u * a := by
  have u0 := u_pos
  have us := u_small
  have ua0 : 0 ≤ u * a := mul_nonneg u0.le (le_trans zero_le_one a1)
  have ua : u ≤ u * a := le_mul_of_one_le_right u0.le a1
  have eta : etaMin ≤ u := by
    unfold etaMin; rw [u_eq]
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
  have e2 : |e| ≤ 1 + 1020 * u := by
    have := abs_sub_abs_le_abs_sub e l; linarith
  have t1 : |hh * e - h * l| ≤ 60 * u * a * (1 + 1020 * u) + a * (1020 * u) := by
    rw [show hh * e - h * l = (hh - h) * e + h * (e - l) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul eh e2 (abs_nonneg _) (mul_nonneg (by linarith) (le_trans zero_le_one a1))
    · rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul ha' el (abs_nonneg _) (le_trans zero_le_one a1)
  have h5 : u * a * u ≤ u * a * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us ua0
  have t2 : |hh * e - h * l| ≤ 1100 * u * a := by
    have e1 : 60 * u * a * (1 + 1020 * u) + a * (1020 * u) = 1080 * (u * a) + 61200 * (u * a * u) := by ring
    rw [e1] at t1
    linarith
  have hl : |h * l| ≤ a := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul ha' l1 (abs_nonneg _) (le_trans zero_le_one a1)).trans (le_of_eq (mul_one a))
  have t3 : |hh * e| ≤ a + 1100 * u * a := by
    have := abs_sub_abs_le_abs_sub (hh * e) (h * l); linarith
  have ua8 : u * a ≤ u * 8 := mul_le_mul_of_nonneg_left a8 u0.le
  have t4 : |hh * e| ≤ 9 := by linarith
  refine ⟨t4, ?_⟩
  have t5 := abs_rn_sub_le M (hh * e)
  have t6 : u * |hh * e| ≤ u * (a + 1100 * u * a) := mul_le_mul_of_nonneg_left t3 u0.le
  have t7 := abs_sub_le (M.rn (hh * e)) (hh * e) (h * l)
  have e1 : u * (a + 1100 * u * a) = u * a + 1100 * (u * a * u) := by ring
  rw [e1] at t6
  linarith [etaMin_nonneg]

private lemma angle_spec (M : ArithModel) {k : ℕ} (ki : k ≤ 31) :
    let angle := M.div_rn (M.mul_rn (lit M ((k : ℝ) + 1 / 2)) (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ))
    angle.IsFin ∧ |angle.val - ((k : ℝ) + 1 / 2) * Real.pi / 32| ≤ 20 * u := by
  intro angle
  have u0 := u_pos
  have us := u_small
  obtain ⟨nf, nv⟩ := nat32 M
  obtain ⟨pf, pv, pe', plo, phi⟩ := pi_stored M
  have pe := abs_le.1 pe'
  set p := M.rn Real.pi with hp
  set x : ℝ := (k : ℝ) + 1 / 2 with hx
  have x0 : 1 / 2 ≤ x := by rw [hx]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _; linarith
  have x32 : x ≤ 63 / 2 := by
    rw [hx]; have : (k : ℝ) ≤ 31 := by exact_mod_cast ki
    linarith
  have xd : IsFloat64 x := by
    refine ⟨⟨(2 * k + 1 : ℕ), -1, ?_, by norm_num, ?_⟩, ?_⟩
    · rw [Nat.abs_cast]; norm_num; omega
    · rw [hx, zpow_neg_one]; push_cast; ring
    · rw [abs_of_nonneg (by linarith)]
      exact (le_big (by linarith [show (32 : ℝ) ≤ 2 ^ 100 by norm_num])).trans big_le_omega
  obtain ⟨xf, xv⟩ := lit_ok M (x := x) (by
    rw [abs_of_nonneg (by linarith)]; linarith [show (32 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [rn_of_isFloat64 M xd] at xv
  obtain ⟨qf, qv⟩ := mul_ok M xf pf (by
    rw [xv, pv, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    have := mul_le_mul x32 phi (by linarith) (by norm_num : (0 : ℝ) ≤ 63 / 2)
    linarith [show (126 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [xv, pv] at qv
  have xp : 1 ≤ x * p := by
    have := mul_le_mul x0 plo (by norm_num) (by linarith)
    linarith
  have xp' : x * p ≤ 126 := by
    have := mul_le_mul x32 phi (by linarith) (by norm_num : (0 : ℝ) ≤ 63 / 2)
    linarith
  have qr := rn_between M (x := x * p) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1) xp)
  set q := M.rn (x * p) with hq
  have uxp : u * (x * p) ≤ u * 126 := mul_le_mul_of_nonneg_left xp' u0.le
  have q1 : 1 / 2 ≤ q := by
    have := qr.1; linarith
  have q2 : q ≤ 127 := by have := qr.2; linarith
  obtain ⟨gf, gv⟩ := div_ok M qf nf (by rw [nv]; norm_num) (by
    rw [qv, nv, abs_of_nonneg (by linarith)]; linarith [show (4 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [qv, nv] at gv
  have gr := rn_between M (x := q / 32) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 64) (by linarith))
  refine ⟨gf, ?_⟩
  show |(M.div_rn _ _).val - x * Real.pi / 32| ≤ 20 * u
  rw [gv]
  have pp : |x * p - x * Real.pi| ≤ 63 * u := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)]
    have := mul_le_mul x32 pe' (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 63 / 2)
    linarith
  have pp' := abs_le.1 pp
  have uq : u * (q / 32) ≤ u * 4 := mul_le_mul_of_nonneg_left (by linarith) u0.le
  have h1 := qr.1
  have h2 := qr.2
  have h3 := gr.1
  have h4 := gr.2
  rw [abs_le]
  constructor <;> linarith [pp'.1, pp'.2]

private lemma centre_spec (M : ArithModel) {a b : ℝ} {ah bh : Float64Val} (a1 : 1 ≤ a) (a8 : a ≤ 8) (b0 : 0 ≤ b)
    (ba : b ≤ a) (af : ah.IsFin) (aherr : |ah.val - a| ≤ 50 * u * a) (bf : bh.IsFin)
    (bherr : |bh.val - b| ≤ 60 * u * a) {k : ℕ} (ki : k ≤ 31) {c s' : Float64Val}
    (hc : c ∈ Lib.approx (M.div_rn (M.mul_rn (lit M ((k : ℝ) + 1 / 2)) (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ))).IsFin
      0 (1000 * u) (Real.cos (M.div_rn (M.mul_rn (lit M ((k : ℝ) + 1 / 2)) (lit M Real.pi))
        (lit M ((32 : ℕ) : ℝ))).val))
    (hs' : s' ∈ Lib.approx (M.div_rn (M.mul_rn (lit M ((k : ℝ) + 1 / 2)) (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ))).IsFin
      0 (1000 * u) (Real.sin (M.div_rn (M.mul_rn (lit M ((k : ℝ) + 1 / 2)) (lit M Real.pi))
        (lit M ((32 : ℕ) : ℝ))).val)) :
    (M.mul_rn ah c).IsFin ∧ (M.mul_rn bh s').IsFin ∧
      |(M.mul_rn ah c).val - a * Real.cos (((k : ℝ) + 1 / 2) * Real.pi / 32)| ≤ 2000 * u * a ∧
      |(M.mul_rn bh s').val - b * Real.sin (((k : ℝ) + 1 / 2) * Real.pi / 32)| ≤ 2000 * u * a := by
  have u0 := u_pos
  obtain ⟨gf, dg⟩ := angle_spec M ki
  set angle := M.div_rn (M.mul_rn (lit M ((k : ℝ) + 1 / 2)) (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ)) with hangle
  set θ : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / 32 with hθ
  set g := angle.val with hg
  have big1 : (1 : ℝ) ≤ omegaMax / 2 := by
    have := two_le_omegaMax; linarith
  obtain ⟨cf, ce⟩ := hc gf ((Real.abs_cos_le_one _).trans big1)
  obtain ⟨sf', se⟩ := hs' gf ((Real.abs_sin_le_one _).trans big1)
  rw [zero_mul, zero_add] at ce se
  have c1 : |c.val - Real.cos θ| ≤ 1020 * u := by
    have h1 := abs_sub_le c.val (Real.cos g) (Real.cos θ)
    have h2 : |Real.cos g - Real.cos θ| ≤ |g - θ| := by
      have := Real.lipschitzWith_cos.dist_le_mul g θ
      simpa [Real.dist_eq] using this
    linarith
  have s1' : |s'.val - Real.sin θ| ≤ 1020 * u := by
    have h1 := abs_sub_le s'.val (Real.sin g) (Real.sin θ)
    have h2 : |Real.sin g - Real.sin θ| ≤ |g - θ| := by
      have := Real.lipschitzWith_sin.dist_le_mul g θ
      simpa [Real.dist_eq] using this
    linarith
  have pr := arc_part M a1 a8 (h := a) (hh := ah.val) (e := c.val) (l := Real.cos θ)
    (le_trans aherr (by nlinarith [mul_nonneg u0.le (le_trans zero_le_one a1)])) (le_trans zero_le_one a1) le_rfl
    (Real.abs_cos_le_one _) c1
  have pi' := arc_part M a1 a8 (h := b) (hh := bh.val) (e := s'.val) (l := Real.sin θ) bherr b0 ba
    (Real.abs_sin_le_one _) s1'
  have nine : (9 : ℝ) ≤ 2 ^ 100 := by norm_num
  obtain ⟨uf, uv⟩ := mul_ok M af cf (pr.1.trans nine)
  obtain ⟨vf, vv⟩ := mul_ok M bf sf' (pi'.1.trans nine)
  refine ⟨uf, vf, ?_, ?_⟩
  · rw [uv]; exact pr.2
  · rw [vv]; exact pi'.2

private lemma radius_chain (M : ArithModel) {x p : ℝ} (ap1 : 1 ≤ x * p) (ap2 : x * p ≤ 36) :
    let t3 := M.rn (M.rn (M.rn (x * p) / 32) / 2)
    (1 / 131 ≤ t3 ∧ t3 ≤ 2) ∧ x * p / 64 * (1 - 4 * u) ≤ t3 ∧ t3 ≤ x * p / 64 * (1 + 4 * u) := by
  intro t3'
  have u0 := u_pos
  have us := u_small
  have r1' := rn_between M (x := x * p) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1) ap1)
  set t1 := M.rn (x * p) with ht1
  have uap : u * (x * p) ≤ u * 36 := mul_le_mul_of_nonneg_left ap2 u0.le
  have t1b : 1 / 2 ≤ t1 ∧ t1 ≤ 37 := by
    constructor <;> linarith [r1'.1, r1'.2]
  have r2' := rn_between M (x := t1 / 32)
    (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 64) (by linarith [t1b.1]))
  set t2 := M.rn (t1 / 32) with ht2
  have ut1 : u * (t1 / 32) ≤ u * 2 := mul_le_mul_of_nonneg_left (by linarith [t1b.2]) u0.le
  have t2b : 1 / 65 ≤ t2 ∧ t2 ≤ 2 := by
    constructor <;> linarith [r2'.1, r2'.2, t1b.1, t1b.2]
  have r3' := rn_between M (x := t2 / 2)
    (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 130) (by linarith [t2b.1]))
  set t3 := M.rn (t2 / 2) with ht3
  have e3 : t3' = t3 := rfl
  rw [e3]
  have ut2 : u * (t2 / 2) ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith [t2b.2]) u0.le
  have t3b : 1 / 131 ≤ t3 ∧ t3 ≤ 2 := by
    constructor <;> linarith [r3'.1, r3'.2, t2b.1, t2b.2]
  refine ⟨t3b, ?_⟩
  have chain : x * p / 64 * (1 - 4 * u) ≤ t3 ∧ t3 ≤ x * p / 64 * (1 + 4 * u) := by
    have w0 : 0 ≤ 1 - u := by linarith
    have w1 : 0 ≤ 1 + u := by linarith
    have z0 : 0 ≤ x * p / 64 := by linarith
    have l2 : (1 - u) * ((1 - u) * (x * p) / 32) ≤ t2 :=
      le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right r1'.1 (by norm_num)) w0) r2'.1
    have l3 : (1 - u) * ((1 - u) * ((1 - u) * (x * p) / 32) / 2) ≤ t3 :=
      le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right l2 (by norm_num)) w0) r3'.1
    have h2 : t2 ≤ (1 + u) * ((1 + u) * (x * p) / 32) :=
      le_trans r2'.2 (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right r1'.2 (by norm_num)) w1)
    have h3 : t3 ≤ (1 + u) * ((1 + u) * ((1 + u) * (x * p) / 32) / 2) :=
      le_trans r3'.2 (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by norm_num)) w1)
    have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    have q3 : u * u * u ≤ u * u := by
      have := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) (mul_nonneg u0.le u0.le)
      linarith
    have qq : 0 ≤ u * u := mul_nonneg u0.le u0.le
    have qqq : 0 ≤ u * u * u := mul_nonneg qq u0.le
    have k1 : 1 - 4 * u ≤ (1 - u) * (1 - u) * (1 - u) := by
      have e : (1 - u) * (1 - u) * (1 - u) = 1 - 3 * u + 3 * (u * u) - u * u * u := by ring
      rw [e]; linarith
    have k2 : (1 + u) * (1 + u) * (1 + u) ≤ 1 + 4 * u := by
      have e : (1 + u) * (1 + u) * (1 + u) = 1 + 3 * u + 3 * (u * u) + u * u * u := by ring
      rw [e]; linarith
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_left k1 z0) (le_trans (le_of_eq ?_) l3)
      ring
    · refine le_trans h3 (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k2 z0))
      ring
  exact chain

private lemma radius_apa {a x p : ℝ} (a1 : 1 ≤ a) (aherr : |x - a| ≤ 50 * u * a) (pe : |p - Real.pi| ≤ 2 * u)
    (x0 : 0 ≤ x) : a * Real.pi * (1 - 55 * u) ≤ x * p ∧ x * p ≤ a * Real.pi * (1 + 55 * u) := by
  have u0 := u_pos
  have us := u_small
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi0 := Real.pi_pos
  have pe' := pe
  have apa : a * Real.pi * (1 - 55 * u) ≤ x * p ∧ x * p ≤ a * Real.pi * (1 + 55 * u) := by
    have h1 := abs_le.1 aherr
    have p0' : |p - Real.pi| ≤ u * Real.pi := by
      refine pe.trans ?_
      have h2 : u * 2 ≤ u * Real.pi := mul_le_mul_of_nonneg_left (by linarith) u0.le
      linarith
    have p1 := abs_le.1 p0'
    have lo1 : a * (1 - 50 * u) ≤ x := by linarith [h1.1]
    have hi1 : x ≤ a * (1 + 50 * u) := by linarith [h1.2]
    have lo2 : Real.pi * (1 - u) ≤ p := by linarith [p1.1]
    have hi2 : p ≤ Real.pi * (1 + u) := by linarith [p1.2]
    have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    have qq : 0 ≤ u * u := mul_nonneg u0.le u0.le
    have z0 : 0 ≤ a * Real.pi := mul_nonneg (le_trans zero_le_one a1) pi0.le
    constructor
    · have m := mul_le_mul lo1 lo2 (mul_nonneg pi0.le (by linarith)) x0
      have k : 1 - 55 * u ≤ (1 - 50 * u) * (1 - u) := by
        have e : (1 - 50 * u) * (1 - u) = 1 - 51 * u + 50 * (u * u) := by ring
        rw [e]; linarith
      refine le_trans (mul_le_mul_of_nonneg_left k z0) (le_trans (le_of_eq ?_) m)
      ring
    · have m := mul_le_mul hi1 hi2 (le_trans (mul_nonneg pi0.le (by linarith)) lo2)
        (mul_nonneg (le_trans zero_le_one a1) (by linarith))
      have k : (1 + 50 * u) * (1 + u) ≤ 1 + 55 * u := by
        have e : (1 + 50 * u) * (1 + u) = 1 + 51 * u + 50 * (u * u) := by ring
        rw [e]; linarith
      refine le_trans m (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k z0))
      ring
  exact apa

private lemma radius_spec (M : ArithModel) {a : ℝ} {ah : Float64Val} (a1 : 1 ≤ a) (a8 : a ≤ 8) (af : ah.IsFin)
    (aherr : |ah.val - a| ≤ 50 * u * a) :
    let q := _up M (M.div_rn (M.div_rn (M.mul_rn ah (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ))) (lit M 2))
    q.IsFin ∧ a * Real.pi / 64 * (1 - 100 * u) ≤ q.val ∧ q.val ≤ a / 20 := by
  intro q'
  have u0 := u_pos
  have us := u_small
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have pi0 := Real.pi_pos
  obtain ⟨nf, nv⟩ := nat32 M
  obtain ⟨pf, pv, pe', plo, phi⟩ := pi_stored M
  have pe := abs_le.1 pe'
  set p := M.rn Real.pi with hp
  obtain ⟨tf, tv⟩ := lit_ok M (x := 2) (by norm_num)
  have rn2 : M.rn 2 = 2 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
    simpa using h
  rw [rn2] at tv
  set x := ah.val with hx
  have ah0 : 1 / 2 ≤ x ∧ x ≤ 9 := by
    have := abs_le.1 aherr
    have h : 50 * u * a ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left a8 (show 0 ≤ 50 * u by linarith)
      linarith
    constructor <;> linarith [this.1, this.2]
  have ap1 : 1 ≤ x * p := by
    have := mul_le_mul ah0.1 plo (by norm_num) (by linarith [ah0.1])
    linarith
  have ap2 : x * p ≤ 36 := by
    have := mul_le_mul ah0.2 phi (by linarith) (by norm_num : (0 : ℝ) ≤ 9)
    linarith
  obtain ⟨t3b, chain⟩ := radius_chain M ap1 ap2
  have apa := radius_apa a1 aherr pe' (by linarith [ah0.1])
  obtain ⟨t1f, t1v⟩ := mul_ok M af pf (by
    rw [pv, ← hx, abs_of_nonneg (le_trans zero_le_one ap1)]
    linarith [show (36 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [pv, ← hx] at t1v
  have r1' := rn_between M (x := x * p) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1) ap1)
  set t1 := M.rn (x * p) with ht1
  have uap : u * (x * p) ≤ u * 36 := mul_le_mul_of_nonneg_left ap2 u0.le
  have t1b : 1 / 2 ≤ t1 ∧ t1 ≤ 37 := by
    constructor <;> linarith [r1'.1, r1'.2]
  obtain ⟨t2f, t2v⟩ := div_ok M t1f nf (by rw [nv]; norm_num) (by
    rw [t1v, nv, abs_of_nonneg (by linarith [t1b.1])]; linarith [show (2 : ℝ) ≤ 2 ^ 100 by norm_num, t1b.2])
  rw [t1v, nv] at t2v
  have r2' := rn_between M (x := t1 / 32)
    (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 64) (by linarith [t1b.1]))
  set t2 := M.rn (t1 / 32) with ht2
  have ut1 : u * (t1 / 32) ≤ u * 2 := mul_le_mul_of_nonneg_left (by linarith [t1b.2]) u0.le
  have t2b : 1 / 65 ≤ t2 ∧ t2 ≤ 2 := by
    constructor <;> linarith [r2'.1, r2'.2, t1b.1, t1b.2]
  obtain ⟨t3f, t3v⟩ := div_ok M t2f tf (by rw [tv]; norm_num) (by
    rw [t2v, tv, abs_of_nonneg (by linarith [t2b.1])]; linarith [show (1 : ℝ) ≤ 2 ^ 100 by norm_num, t2b.2])
  rw [t2v, tv] at t3v
  set t3 := M.rn (t2 / 2) with ht3
  have z0 : 0 ≤ a * Real.pi / 64 := by
    have := mul_nonneg (le_trans zero_le_one a1) pi0.le
    linarith
  have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  have qq : 0 ≤ u * u := mul_nonneg u0.le u0.le
  have t3low : a * Real.pi / 64 * (1 - 100 * u) ≤ t3 := by
    have k : 1 - 100 * u ≤ (1 - 55 * u) * (1 - 4 * u) := by
      have e : (1 - 55 * u) * (1 - 4 * u) = 1 - 59 * u + 220 * (u * u) := by ring
      rw [e]; linarith
    refine le_trans (mul_le_mul_of_nonneg_left k z0) (le_trans ?_ chain.1)
    have := mul_le_mul_of_nonneg_right apa.1 (show 0 ≤ (1 - 4 * u) / 64 by
      have : 0 ≤ 1 - 4 * u := by linarith
      positivity)
    linarith
  have t3high : t3 ≤ a * Real.pi / 64 * (1 + 100 * u) := by
    have k : (1 + 55 * u) * (1 + 4 * u) ≤ 1 + 100 * u := by
      have e : (1 + 55 * u) * (1 + 4 * u) = 1 + 59 * u + 220 * (u * u) := by ring
      rw [e]; linarith
    refine le_trans chain.2 (le_trans ?_ (mul_le_mul_of_nonneg_left k z0))
    have := mul_le_mul_of_nonneg_right apa.2 (show 0 ≤ (1 + 4 * u) / 64 by
      have : 0 ≤ 1 + 4 * u := by linarith
      positivity)
    linarith
  have t30 : 0 ≤ t3 := by linarith [t3b.1]
  obtain ⟨cf, cv⟩ := roundUp_val M
  have radf : (_up M (M.div_rn (M.div_rn (M.mul_rn
      ah (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ)))
      (lit M 2))).IsFin := by
    refine (mul_ok M t3f cf ?_).1
    rw [t3v, cv, abs_of_nonneg (mul_nonneg t30 (by linarith))]
    have := mul_le_mul t3b.2 (show 1 + 9008 * u ≤ 2 by linarith) (by linarith) zero_le_two
    linarith [show (4 : ℝ) ≤ 2 ^ 100 by norm_num]
  have t3f' := (_up.contract M (M.div_rn (M.div_rn (M.mul_rn
      ah (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ)))
      (lit M 2))).2.1
  have radlow := (t3f' t3f (by rw [t3v]; exact t30) radf).1
  have radhigh : (_up M (M.div_rn (M.div_rn (M.mul_rn ah (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ)))
      (lit M 2))).val ≤ a / 20 := by
    unfold _up
    rw [mul_rn_val M radf, t3v, cv]
    have h1 := (rn_between M (x := t3 * (1 + 9008 * u)) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 131)
      (le_trans t3b.1 (le_mul_of_one_le_right t30 (by linarith))))).2
    refine h1.trans ?_
    have h2 : (1 + u) * (t3 * (1 + 9008 * u)) ≤ t3 * (101 / 100) := by
      have k : (1 + u) * (1 + 9008 * u) ≤ 101 / 100 := by nlinarith
      have := mul_le_mul_of_nonneg_left k t30
      linarith
    refine h2.trans ?_
    have h3 : a * Real.pi / 64 * (1 + 100 * u) ≤ a * (495 / 10000) := by
      have k : Real.pi / 64 * (1 + 100 * u) ≤ 495 / 10000 := by
        have h4 : Real.pi / 64 ≤ 3.1416 / 64 := by linarith
        have h5 := mul_le_mul h4 (show 1 + 100 * u ≤ 1001 / 1000 by linarith) (by linarith) (by norm_num)
        norm_num at h5 ⊢; linarith
      have := mul_le_mul_of_nonneg_left k (le_trans zero_le_one a1)
      linarith
    linarith
  rw [t3v] at radlow
  have radlow' : t3 ≤ (_up M (M.div_rn (M.div_rn (M.mul_rn ah (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ)))
      (lit M 2))).val := radlow
  exact ⟨radf, t3low.trans radlow', radhigh⟩

private lemma arc_cover {a b q : ℝ} (a1 : 1 ≤ a) (b0 : 0 ≤ b) (ba : b ≤ a) {w : Fin 32 → ℂ}
    (w1 : ∀ k : Fin 32, |(w k).re - a * Real.cos (((k : ℕ) + 1 / 2) * Real.pi / 32)| ≤ 2000 * u * a)
    (w2 : ∀ k : Fin 32, |(w k).im - b * Real.sin (((k : ℕ) + 1 / 2) * Real.pi / 32)| ≤ 2000 * u * a)
    (qlow : a * Real.pi / 64 * (1 - 100 * u) ≤ q) :
    ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖(⟨a * Real.cos φ, b * Real.sin φ⟩ : ℂ) - w k‖ ≤ q - 49 / 10 ^ 7 * a := by
  intro φ hφ
  have u0 := u_pos
  have us := u_small
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have pi0 := Real.pi_pos
  obtain ⟨p0, p1⟩ := hφ
  set j := ⌊32 * φ / Real.pi⌋₊ with hj
  have jb : (j : ℝ) ≤ 32 * φ / Real.pi := Nat.floor_le (by positivity)
  have jt : 32 * φ / Real.pi < j + 1 := Nat.lt_floor_add_one _
  have top : 32 * φ / Real.pi ≤ 32 := by rw [div_le_iff₀ pi0]; linarith
  set k := min j 31 with hk
  have klt : k < 32 := by omega
  have k1 : (k : ℝ) ≤ 32 * φ / Real.pi := by
    refine le_trans ?_ jb; exact_mod_cast min_le_left j 31
  have k2 : 32 * φ / Real.pi ≤ k + 1 := by
    rcases le_total j 31 with h | h
    · rw [hk, min_eq_left h]; exact jt.le
    · rw [hk, min_eq_right h]; norm_num; linarith
  refine ⟨⟨k, klt⟩, ?_⟩
  set θ : ℝ := ((k : ℝ) + 1 / 2) * Real.pi / 32 with hθ
  have dθ : |φ - θ| ≤ Real.pi / 64 := by
    have e : φ - θ = (32 * φ / Real.pi - k - 1 / 2) * (Real.pi / 32) := by
      rw [hθ]; field_simp; ring
    have h : |32 * φ / Real.pi - k - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ Real.pi / 32 by positivity)]
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ Real.pi / 32 by positivity)
    linarith
  have we1 := w1 ⟨k, klt⟩
  have we2 := w2 ⟨k, klt⟩
  have d1 := arc_dist (a := a) (b := b) (φ := φ) (ψ := θ) (le_trans zero_le_one a1) b0 ba dθ
  have d2 : ‖(⟨a * Real.cos θ, b * Real.sin θ⟩ : ℂ) - (w ⟨k, klt⟩)‖ ≤ 2000 * u * a + 2000 * u * a := by
    refine norm_le_parts _ ?_ ?_
    · rw [Complex.sub_re, abs_sub_comm]; exact we1
    · rw [Complex.sub_im, abs_sub_comm]; exact we2
  have d3 := norm_sub_le_norm_sub_add_norm_sub (⟨a * Real.cos φ, b * Real.sin φ⟩ : ℂ)
    ⟨a * Real.cos θ, b * Real.sin θ⟩ (w ⟨k, klt⟩)
  have gap := arc_gap
  have m1 := mul_le_mul_of_nonneg_left gap (le_trans zero_le_one a1)
  have h5 : a * Real.pi / 64 * (100 * u) ≤ a * (1 / 10 ^ 9) := by
    have k3 : Real.pi / 64 * (100 * u) ≤ 1 / 10 ^ 9 := by
      have h4 : Real.pi / 64 ≤ 1 := by linarith
      have := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 100 * u by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left k3 (le_trans zero_le_one a1)
    linarith
  have h6 : 4000 * u * a ≤ a * (1 / 10 ^ 9) := by
    have := mul_le_mul_of_nonneg_left (show 4000 * u ≤ 1 / 10 ^ 9 by
      have := us; norm_num; linarith) (le_trans zero_le_one a1)
    linarith
  have h7 := qlow
  have a0 : 0 ≤ a := le_trans zero_le_one a1
  norm_num at m1 h5 h6 ⊢
  linarith

/-- **Contract of `ellipse_arcs`** for 32 arcs. `rho` is a finite double in `[1, 14]`, `a = (ρ + 1/ρ)/2` and
`b = (ρ - 1/ρ)/2` are the exact half axes. All outputs are finite; **every** point `a cos φ + i b sin φ`, `φ ∈ [0, π]`,
of the upper half of the ellipse has distance at most `q - 4.9·10⁻⁶ a` to one of the 32 centres. The last two parts
are the sizes that the callers use. -/
theorem ellipse_arcs.contract (M : ArithModel) {rho : Float64Val} (rf : rho.IsFin) (r1 : 1 ≤ rho.val)
    (r14 : rho.val ≤ 14) {out : (Fin 32 → ComplexF) × Float64Val} (returned : out ∈ ellipse_arcs M rho 32) :
    let a := (rho.val + 1 / rho.val) / 2
    let b := (rho.val - 1 / rho.val) / 2
    (∀ k, (out.1 k).IsFin) ∧ out.2.IsFin ∧
    (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖(⟨a * Real.cos φ, b * Real.sin φ⟩ : ℂ) - (out.1 k).val‖ ≤ out.2.val - 49 / 10 ^ 7 * a) ∧
    (∀ k, |(out.1 k).1.val| ≤ 101 / 100 * a ∧ |(out.1 k).2.val| ≤ 101 / 100 * a) ∧
    (a * Real.pi / 64 * (1 - 100 * u) ≤ out.2.val ∧ out.2.val ≤ a / 20) := by
  intro a b
  have u0 := u_pos
  have us := u_small
  obtain ⟨⟨a1, a8, b0, ba⟩, ⟨af, aherr⟩, ⟨bf, bherr⟩⟩ := axes_spec M rf r1 r14
  rw [ellipse_arcs_def] at returned
  obtain ⟨w, hw, eo⟩ := returned
  have eo' : out = (w, _up M (M.div_rn (M.div_rn (M.mul_rn
      (M.div_rn (M.add_rn rho (M.div_rn float64One rho)) (lit M 2)) (lit M Real.pi)) (lit M ((32 : ℕ) : ℝ)))
      (lit M 2))) := eo
  have centre : ∀ k : Fin 32, ComplexF.IsFin (w k) ∧
      |(ComplexF.val (w k)).re - a * Real.cos (((k : ℕ) + 1 / 2) * Real.pi / 32)| ≤ 2000 * u * a ∧
      |(ComplexF.val (w k)).im - b * Real.sin (((k : ℕ) + 1 / 2) * Real.pi / 32)| ≤ 2000 * u * a := by
    intro k
    obtain ⟨c, hc, s', hs', ek⟩ := hw k
    have ek' : w k = (M.mul_rn (M.div_rn (M.add_rn rho (M.div_rn float64One rho)) (lit M 2)) c,
        M.mul_rn (M.div_rn (M.sub_rn rho (M.div_rn float64One rho)) (lit M 2)) s') := ek
    have ki : (k : ℕ) ≤ 31 := by have := k.isLt; omega
    obtain ⟨uf, vf, e1, e2⟩ := centre_spec M a1 a8 b0 ba af aherr bf bherr ki hc hs'
    rw [ek']
    exact ⟨⟨uf, vf⟩, e1, e2⟩
  obtain ⟨qf, qlow, qhigh⟩ := radius_spec M a1 a8 af aherr
  rw [eo']
  refine ⟨fun k => (centre k).1, qf, arc_cover a1 b0 ba (w := fun k => ComplexF.val (w k)) (fun k => (centre k).2.1)
    (fun k => (centre k).2.2) qlow, fun k => ?_, qlow, qhigh⟩
  have c1 := (centre k).2.1
  have c2 := (centre k).2.2
  have a0 : 0 ≤ a := le_trans zero_le_one a1
  have small : 2000 * u * a ≤ a / 100 := by
    have := mul_le_mul_of_nonneg_right (show 2000 * u ≤ 1 / 100 by linarith) a0
    linarith
  have h1 : |a * Real.cos (((k : ℕ) + 1 / 2) * Real.pi / 32)| ≤ a := by
    rw [abs_mul, abs_of_nonneg (le_trans zero_le_one a1)]
    exact mul_le_of_le_one_right (le_trans zero_le_one a1) (Real.abs_cos_le_one _)
  have h2 : |b * Real.sin (((k : ℕ) + 1 / 2) * Real.pi / 32)| ≤ a := by
    rw [abs_mul, abs_of_nonneg b0]
    exact (mul_le_of_le_one_right b0 (Real.abs_sin_le_one _)).trans ba
  change |(ComplexF.val (w k)).re| ≤ 101 / 100 * a ∧ |(ComplexF.val (w k)).im| ≤ 101 / 100 * a
  constructor
  · have := abs_sub_abs_le_abs_sub (ComplexF.val (w k)).re (a * Real.cos (((k : ℕ) + 1 / 2) * Real.pi / 32))
    linarith
  · have := abs_sub_abs_le_abs_sub (ComplexF.val (w k)).im (b * Real.sin (((k : ℕ) + 1 / 2) * Real.pi / 32))
    linarith

/-- A library value with an absolute error: the nearest double is one, for a value of size at most 1. -/
private lemma exists_approx_abs {ok : Prop} {a y : ℝ} (hy : |y| ≤ 1) (ha : 2 * u ≤ a) :
    ∃ f, f ∈ Lib.approx ok 0 a y := by
  obtain ⟨M⟩ := arith_exists
  refine ⟨lit M y, fun _ _ => ?_⟩
  obtain ⟨f, v⟩ := lit_ok M (x := y) (hy.trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [v, zero_mul, zero_add]
  have h := abs_rn_sub_le M y
  have h1 : u * |y| ≤ u := mul_le_of_le_one_right u_nonneg hy
  have h2 : etaMin ≤ u := by
    unfold etaMin; rw [u_eq]
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
  linarith [u_nonneg, etaMin_nonneg]

/-- There is a result. -/
theorem ellipse_arcs.exists_result (M : ArithModel) (rho : Float64Val) (n : ℕ) :
    ∃ out, out ∈ ellipse_arcs M rho n := by
  rw [ellipse_arcs_def]
  have t : 2 * u ≤ 1000 * u := by linarith [u_nonneg]
  exact Prog.exists_bind (Prog.exists_each fun _ =>
    Prog.exists_bind (exists_approx_abs (Real.abs_cos_le_one _) t) fun _ _ =>
      Prog.exists_bind (exists_approx_abs (Real.abs_sin_le_one _) t) fun _ _ => Prog.exists_pure _)
    fun _ _ => Prog.exists_pure _

/-! ### `bernstein_radius`, lines 77-82 -/

/-- NumPy's modulus of a stored complex number (`Assumptions.md`, section 8, L1 and L7): never below 0; finite only for
finite parts; from `10⁻¹⁵⁰` on a relative error of at most `1000 u`. Finite parts of moderate size give a finite
result. -/
noncomputable def numpy_abs (z : ComplexF) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → ComplexF.IsFin z ∧
    (1 / 10 ^ 150 ≤ ‖ComplexF.val z‖ → |r.val - ‖ComplexF.val z‖| ≤ 1000 * u * ‖ComplexF.val z‖)) ∧
  (ComplexF.IsFin z → ‖ComplexF.val z‖ ≤ 2 ^ 100 → r.IsFin)

/-- `bernstein_radius(centre, radius)`, lines 80-82, for one entry. A complex number minus or plus 1 rounds the real
part only. -/
noncomputable irreducible_def bernstein_radius (M : ArithModel) (centre : ComplexF) (radius : Float64Val) :
    Prog Float64Val := do
  let m1 ← numpy_abs (M.sub_rn centre.1 float64One, centre.2)
  let m2 ← numpy_abs (M.add_rn centre.1 float64One, centre.2)
  let half := M.add_rn (M.div_rn (M.add_rn m1 m2) (lit M 2)) radius
  let h ← Assume.torch.maximum (_up M half) float64One
  pure (_up M (M.add_rn h (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One))))

/-- `T_k` at `(w + 1/w)/2`. -/
private lemma T_joukowsky {w : ℂ} (hw : w ≠ 0) (k : ℕ) :
    (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval ((w + w⁻¹) / 2) = (w ^ k + w⁻¹ ^ k) / 2 := by
  have h1 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have two : ∀ n : ℕ, (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((w + w⁻¹) / 2) = (w ^ n + w⁻¹ ^ n) / 2 ∧
      (Polynomial.Chebyshev.T ℂ ((n : ℤ) + 1)).eval ((w + w⁻¹) / 2) = (w ^ (n + 1) + w⁻¹ ^ (n + 1)) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have e : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 := by push_cast; ring
      rw [e, Polynomial.Chebyshev.T_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [ih.1, ih.2]
      linear_combination (w ^ n + w⁻¹ ^ n) / 2 * h1
  exact (two k).1

/-- Chebyshev polynomials inside the ellipse with foci `±1` and sum of the distances `2 H`. -/
private lemma norm_T_le_of_foci {z : ℂ} {H : ℝ} (H1 : 1 ≤ H) (hz : ‖z - 1‖ + ‖z + 1‖ ≤ 2 * H) (k : ℕ) :
    ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval z‖ ≤ (H + Real.sqrt (H ^ 2 - 1)) ^ k := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 1) (n := 2) two_pos
  have prod : (z + s) * (z - s) = 1 := by linear_combination -hs
  obtain ⟨w, w', ww, mid, w1⟩ : ∃ w w' : ℂ, w * w' = 1 ∧ w + w' = 2 * z ∧ 1 ≤ ‖w‖ := by
    rcases le_total 1 ‖z + s‖ with h | h
    · exact ⟨z + s, z - s, prod, by ring, h⟩
    · refine ⟨z - s, z + s, by rw [mul_comm]; exact prod, by ring, ?_⟩
      have n := congrArg (‖·‖) prod
      simp only [norm_mul, norm_one] at n
      have := mul_le_mul_of_nonneg_right h (norm_nonneg (z - s))
      linarith
  have w0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at w1; linarith
  have wi : w' = w⁻¹ := eq_inv_of_mul_eq_one_right ww
  rw [wi] at mid ww
  have ez : z = (w + w⁻¹) / 2 := by rw [mid]; ring
  set r := ‖w‖ with hr
  have r0 : 0 < r := by linarith
  have ni : ‖w⁻¹‖ = r⁻¹ := norm_inv w
  have dist : ∀ e : ℂ, e ^ 2 = 1 → ‖z - e‖ = ‖w - e‖ ^ 2 / (2 * r) := by
    intro e he
    have f : z - e = (w - e) ^ 2 / (2 * w) := by
      rw [ez, eq_div_iff (mul_ne_zero two_ne_zero w0)]
      linear_combination ww - he
    rw [f, norm_div, norm_pow, norm_mul, ← hr]
    norm_num
  have sum : ‖z - 1‖ + ‖z + 1‖ = r + r⁻¹ := by
    have h1 := dist 1 (by ring)
    have h2 := dist (-1) (by ring)
    rw [sub_neg_eq_add, sub_neg_eq_add] at h2
    have par : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * r ^ 2 + 2 := by
      simp only [Complex.sq_norm, hr, Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.sub_im,
        Complex.add_im, Complex.one_re, Complex.one_im]
      ring
    rw [h1, h2, ← add_div, par]
    field_simp
  have rle : r ≤ H + Real.sqrt (H ^ 2 - 1) := by
    have h1 : r + r⁻¹ ≤ 2 * H := sum ▸ hz
    have h2 : r ^ 2 + 1 ≤ 2 * H * r := by
      have := mul_le_mul_of_nonneg_right h1 r0.le
      rw [add_mul, inv_mul_cancel₀ r0.ne'] at this
      linarith
    have h3 : (r - H) ^ 2 ≤ H ^ 2 - 1 := by nlinarith only [h2]
    have h4 := Real.abs_le_sqrt h3
    linarith [(abs_le.1 h4).2]
  have ri : r⁻¹ ≤ r := le_trans (inv_le_one_of_one_le₀ w1) w1
  have ev : (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval z = (w ^ k + w⁻¹ ^ k) / 2 := by
    conv_lhs => rw [ez]
    exact T_joukowsky w0 k
  rw [ev]
  refine le_trans ?_ (pow_le_pow_left₀ r0.le rle k)
  have h1 := norm_add_le (w ^ k) (w⁻¹ ^ k)
  rw [norm_pow, norm_pow, ni, ← hr] at h1
  have h2 := pow_le_pow_left₀ (inv_nonneg.2 r0.le) ri k
  rw [norm_div, Complex.norm_two]
  linarith

private lemma nni_one : NonNegOrInf float64One := ⟨by simp [float64One], fun _ => by simp [float64One, Float64Val.val]⟩

private lemma nni_of {x : Float64Val} (f : x.IsFin) (h : 0 ≤ x.val) : NonNegOrInf x := nonNegOrInf_of_fin f h

private lemma nni_lit (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 ^ 100) : NonNegOrInf (lit M x) := by
  obtain ⟨f, v⟩ := lit_ok M (x := x) (by rwa [abs_of_nonneg h0])
  exact nni_of f (v ▸ rn_nonneg M h0)

private lemma nni_roundUp (M : ArithModel) : NonNegOrInf (roundUp M) := by
  obtain ⟨f, v⟩ := roundUp_val M
  exact nni_of f (by rw [v]; linarith [u_nonneg])

private lemma nni_up (M : ArithModel) {x : Float64Val} (h : NonNegOrInf x) : NonNegOrInf (_up M x) :=
  nonNegOrInf_mul_rn M h (nni_roundUp M)

private lemma nni_half (M : ArithModel) {x : Float64Val} (h : NonNegOrInf x) : NonNegOrInf (M.div_rn x (lit M 2)) := by
  obtain ⟨tf, tv⟩ := lit_ok M (x := 2) (by norm_num)
  have rn2 : M.rn 2 = 2 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
    simpa using h
  rw [rn2] at tv
  obtain ⟨t, ht, et⟩ := exists_finite_of_isFin tf
  have t2 : t = 2 := by rw [et] at tv; exact tv
  cases x with
  | finite y hy =>
    have y0 : 0 ≤ y := h.2 trivial
    rw [div_rn_finite M (a := .finite y hy) trivial tf (by rw [tv]; norm_num), tv]
    have y2 : 0 ≤ y / 2 := by linarith
    change NonNegOrInf (lit M (y / 2))
    unfold lit roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M y2⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have z : y / 2 = 0 := le_antisymm (le_of_not_gt h2) y2
      rw [z, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  | posInf =>
    rw [et, M.div_rn_posInf_fin_ne t ht (by rw [t2]; norm_num), if_pos (by rw [t2]; norm_num)]
    exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact absurd rfl h.1
  | nan =>
    rw [M.div_rn_nan_left]
    exact ⟨by simp, fun h => h.elim⟩

private lemma nni_sqrt (M : ArithModel) (x : Float64Val) : NonNegOrInf (M.sqrt_rn x) := by
  rw [M.sqrt_rn_eq]
  cases x with
  | finite y hy =>
    dsimp only
    split_ifs with h
    · have s0 := Real.sqrt_nonneg y
      unfold roundRNVal
      split_ifs with h1 h2
      · exact ⟨by simp, fun _ => rn_nonneg M s0⟩
      · exact ⟨by simp, fun h => h.elim⟩
      · have z : Real.sqrt y = 0 := le_antisymm (le_of_not_gt h2) s0
        rw [z, rn_zero, abs_zero] at h1
        exact absurd omegaMax_nonneg h1
    · exact ⟨by simp, fun h => h.elim⟩
  | posInf => exact ⟨by simp, fun h => h.elim⟩
  | negInf => exact ⟨by simp, fun h => h.elim⟩
  | nan => exact ⟨by simp, fun h => h.elim⟩

/-- A result of the maximum with 1 that is finite is at least 1 and at least the other value. -/
private lemma maximum_one {a h : Float64Val} (ha : NonNegOrInf a) (m : h ∈ Assume.torch.maximum a float64One) :
    NonNegOrInf h ∧ (h.IsFin → a.IsFin ∧ a.val ≤ h.val ∧ 1 ≤ h.val) := by
  obtain ⟨⟨i, hi⟩, hm⟩ := m
  have nn : NonNegOrInf h := by
    rw [hi]; fin_cases i
    exacts [ha, nni_one]
  refine ⟨nn, fun f => ?_⟩
  rcases hm with hm | hm
  · rw [hm] at f; exact f.elim
  have h0 : a.le h := hm 0
  have h1 : float64One.le h := hm 1
  obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin f
  rw [ev] at h0 h1 ⊢
  have one : (1 : ℝ) ≤ v := by simpa [float64One, Float64Val.le] using h1
  cases a with
  | finite y hy => exact ⟨trivial, h0, one⟩
  | posInf => exact h0.elim
  | negInf => exact absurd rfl ha.1
  | nan => exact h0.elim

private lemma double_pos_ge {x : ℝ} (hx : IsFloat64Unbounded x) (x0 : 0 < x) : (2 : ℝ) ^ (-1074 : ℤ) ≤ x := by
  obtain ⟨n, e, _, he, hx⟩ := hx
  have p : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have n0 : (0 : ℝ) < n := by
    rw [hx] at x0; exact pos_of_mul_pos_left x0 p.le
  have n1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by exact_mod_cast n0
    exact_mod_cast (show 1 ≤ n by omega)
  rw [hx]
  exact (zpow_le_zpow_right₀ one_le_two he).trans (le_mul_of_one_le_left p.le n1)

/-- **Contract of `bernstein_radius`** for one entry, `radius ≥ 0`, `+∞` or not a number. The result `ℓ` is never
below 0. If it is finite, then so are the arguments, `ℓ ≥ 1`, and `|T_k(z)| ≤ ℓ^k` for **all** `k` and **all** complex
`z` with `|z-1| + |z+1| ≤ |c-1| + |c+1| + 2 r`, in particular for all `z` with `|z - c| ≤ r` (last part). -/
theorem bernstein_radius.contract (M : ArithModel) {c : ComplexF} {r out : Float64Val} (r0 : NonNegOrInf r)
    (returned : out ∈ bernstein_radius M c r) :
    NonNegOrInf out ∧ (out.IsFin → ComplexF.IsFin c ∧ r.IsFin ∧ 1 ≤ out.val ∧
      (∀ z : ℂ, ‖z - 1‖ + ‖z + 1‖ ≤ ‖ComplexF.val c - 1‖ + ‖ComplexF.val c + 1‖ + 2 * r.val →
        ∀ k : ℕ, ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval z‖ ≤ out.val ^ k) ∧
      ∀ z : ℂ, ‖z - ComplexF.val c‖ ≤ r.val →
        ∀ k : ℕ, ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval z‖ ≤ out.val ^ k) := by
  have u0 := u_pos
  have us := u_small
  rw [bernstein_radius_def] at returned
  obtain ⟨m1, h1, m2, h2, h, hh, eo⟩ := returned
  set half := M.add_rn (M.div_rn (M.add_rn m1 m2) (lit M 2)) r with hhalf
  have eo' : out = _up M (M.add_rn h (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One))) := eo
  have nhalf : NonNegOrInf half :=
    nonNegOrInf_add_rn M (nni_half M (nonNegOrInf_add_rn M h1.1 h2.1)) r0
  obtain ⟨nh, hfin⟩ := maximum_one (nni_up M nhalf) hh
  have nout : NonNegOrInf out := by
    rw [eo']; exact nni_up M (nonNegOrInf_add_rn M nh (nni_sqrt M _))
  refine ⟨nout, fun of => ?_⟩
  have sumfin : (M.add_rn h (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One))).IsFin := by
    rw [eo'] at of; exact (_up.contract M _).1 of
  obtain ⟨fh, fsq⟩ := add_rn_isFin_args M sumfin
  have fd := (sqrt_rn_isFin_args M fsq).1
  have fp := (sub_rn_isFin_args M fd).1
  obtain ⟨fup, hup, h1le⟩ := hfin fh
  have halffin : half.IsFin := (_up.contract M _).1 fup
  obtain ⟨fdiv, rf⟩ := add_rn_isFin_args M halffin
  have fsum : (M.add_rn m1 m2).IsFin := div_rn_isFin_left M fdiv
  obtain ⟨f1, f2⟩ := add_rn_isFin_args M fsum
  obtain ⟨z1, e1⟩ := h1.2.1 f1
  obtain ⟨z2, e2⟩ := h2.2.1 f2
  have cf : ComplexF.IsFin c := ⟨(sub_rn_isFin_args M z1.1).1, z1.2⟩
  have r0' : 0 ≤ r.val := r0.2 rf
  refine ⟨cf, rf, ?_⟩
  -- the two moduli
  set cv := ComplexF.val c with hcv
  set w1 := ComplexF.val (M.sub_rn c.1 float64One, c.2) with hw1
  set w2 := ComplexF.val (M.add_rn c.1 float64One, c.2) with hw2
  set d1 := ‖cv - 1‖ with hd1
  set d2 := ‖cv + 1‖ with hd2
  have near : ∀ (w e : ℂ), w.im = e.im → |w.re - e.re| ≤ u * |e.re| → |‖w‖ - ‖e‖| ≤ u * ‖e‖ := by
    intro w e hi hr
    refine (abs_norm_sub_norm_le w e).trans ?_
    have d : w - e = ((w.re - e.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hi]
    rw [d, Complex.norm_real, Real.norm_eq_abs]
    exact hr.trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm e) u0.le)
  have n1 : |‖w1‖ - d1| ≤ u * d1 := by
    refine near w1 (cv - 1) (by simp [hw1, hcv, ComplexF.val]) ?_
    have h := sub_rn_rel_err M z1.1
    rw [one_fin.2] at h
    simpa [hw1, hcv, ComplexF.val] using h
  have n2 : |‖w2‖ - d2| ≤ u * d2 := by
    refine near w2 (cv + 1) (by simp [hw2, hcv, ComplexF.val]) ?_
    have h := add_rn_rel_err M z2.1
    rw [one_fin.2] at h
    simpa [hw2, hcv, ComplexF.val] using h
  have two : 2 ≤ d1 + d2 := by
    have h := norm_sub_le (cv + 1) (cv - 1)
    rw [show (cv + 1) - (cv - 1) = 2 by ring, Complex.norm_two] at h
    linarith
  have d10 : 0 ≤ d1 := norm_nonneg _
  have d20 : 0 ≤ d2 := norm_nonneg _
  have m10 : 0 ≤ m1.val := h1.1.2 f1
  have m20 : 0 ≤ m2.val := h2.1.2 f2
  -- one side: a modulus of size at least 1/10^149 is good, a smaller one is covered by the other
  have side : ∀ (m : Float64Val) (w : ℂ) (d : ℝ), 0 ≤ d → |‖w‖ - d| ≤ u * d → 0 ≤ m.val →
      (1 / 10 ^ 150 ≤ ‖w‖ → |m.val - ‖w‖| ≤ 1000 * u * ‖w‖) → (1 - 1002 * u) * d - 1 / 10 ^ 149 ≤ m.val := by
    intro m w d d0 n m0 e
    have nn := abs_le.1 n
    have k : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    have q : (1 - 1002 * u) * d ≤ (1 - 1000 * u) * ((1 - u) * d) := by
      refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ d0) (mul_assoc _ _ _)
      have e : (1 - 1000 * u) * (1 - u) = 1 - 1001 * u + 1000 * (u * u) := by ring
      rw [e]; linarith [mul_nonneg u0.le u0.le]
    have wl : (1 - u) * d ≤ ‖w‖ := by linarith [nn.1]
    have c0 : 0 ≤ 1 - 1000 * u := by linarith
    by_cases big : 1 / 10 ^ 150 ≤ ‖w‖
    · have h := (abs_le.1 (e big)).1
      have := mul_le_mul_of_nonneg_left wl c0
      have p : (0 : ℝ) ≤ 1 / 10 ^ 149 := by positivity
      linarith
    · have big' : ‖w‖ < 1 / 10 ^ 150 := lt_of_not_ge big
      have h3 := mul_le_mul_of_nonneg_left wl c0
      have h4 : (1 - 1000 * u) * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have p : (1 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 149 := by norm_num
      linarith
  have s1 := side m1 w1 d1 d10 n1 m10 e1
  have s2 := side m2 w2 d2 d20 n2 m20 e2
  have low : (1 - 1004 * u) * (d1 + d2) ≤ m1.val + m2.val := by
    have tiny : (2 : ℝ) / 10 ^ 149 ≤ 4 * u := by rw [two_u_nat]; norm_num
    have h1 := mul_le_mul_of_nonneg_left two (show 0 ≤ 2 * u by linarith)
    linarith
  have s1' : 1.5 ≤ m1.val + m2.val := by
    refine le_trans ?_ low
    have h := mul_le_mul_of_nonneg_left two (show 0 ≤ 1 - 1004 * u by linarith)
    norm_num at h ⊢
    linarith
  have sv := (abs_le.1 (add_rn_rel_err M fsum)).1
  rw [abs_of_nonneg (by linarith : 0 ≤ m1.val + m2.val)] at sv
  set s := (M.add_rn m1 m2).val with hs
  have s15 : 1 ≤ s := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (show 0 ≤ m1.val + m2.val by linarith)
    norm_num at s1' ⊢; linarith
  obtain ⟨tf, tv⟩ := lit_ok M (x := 2) (by norm_num)
  have rn2 : M.rn 2 = 2 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
    simpa using h
  rw [rn2] at tv
  have dv := div_rn_val M fsum tf fdiv
  rw [← hs, tv] at dv
  have dr := (rn_between M (x := s / 2) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2) (by linarith))).1
  rw [← dv] at dr
  set q := (M.div_rn (M.add_rn m1 m2) (lit M 2)).val with hq
  have q0 : 1 / 4 ≤ q := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (show 0 ≤ s / 2 by linarith)
    linarith
  have tr := (abs_le.1 (add_rn_rel_err M halffin)).1
  rw [← hhalf, ← hq, abs_of_nonneg (by linarith : 0 ≤ q + r.val)] at tr
  set t := half.val with ht
  have t0' : 1 / 8 ≤ t := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (show 0 ≤ q + r.val by linarith)
    linarith
  set H := (d1 + d2) / 2 + r.val with hH
  have H1 : 1 ≤ H := by rw [hH]; linarith
  have tH : (1 - 1007 * u) * H ≤ t := by
    have w0 : 0 ≤ 1 - u := by linarith
    have a1 : (1 - u) * (1 - 1004 * u) * ((d1 + d2) / 2) ≤ s / 2 := by
      have h1 := mul_le_mul_of_nonneg_left low w0
      have h2 : (1 - u) * (m1.val + m2.val) ≤ s := by linarith
      have h3 := h1.trans h2
      linarith
    have a2 : (1 - u) * ((1 - u) * (1 - 1004 * u) * ((d1 + d2) / 2)) ≤ q :=
      le_trans (mul_le_mul_of_nonneg_left a1 w0) dr
    have a3 : (1 - u) * ((1 - u) * ((1 - u) * (1 - 1004 * u) * ((d1 + d2) / 2)) + r.val) ≤ t := by
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add a2 le_rfl) w0) ?_
      linarith
    have k0 : 1 - 1007 * u ≤ (1 - u) * (1 - u) * (1 - u) * (1 - 1004 * u) := by
      have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      have q3 : u * u * u ≤ u * u := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) (mul_nonneg u0.le u0.le)
        linarith
      have q4 : u * u * u * u ≤ u * u * u := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) (mul_nonneg (mul_nonneg u0.le u0.le) u0.le)
        linarith
      have e : (1 - u) * (1 - u) * (1 - u) * (1 - 1004 * u)
          = 1 - 1007 * u + 3015 * (u * u) - 3013 * (u * u * u) + 1004 * (u * u * u * u) := by ring
      rw [e]
      linarith [mul_nonneg (mul_nonneg (mul_nonneg u0.le u0.le) u0.le) u0.le, mul_nonneg u0.le u0.le]
    have k1 : 1 - 1007 * u ≤ 1 - u := by linarith
    have p0 : 0 ≤ (d1 + d2) / 2 := by linarith
    have m1' := mul_le_mul_of_nonneg_right k0 p0
    have m2' := mul_le_mul_of_nonneg_right k1 r0'
    rw [hH]
    linarith
  -- the raise and the maximum
  have upf := (_up.contract M half).2.1 halffin (by rw [← ht]; linarith) fup
  have upb : (1 + 9006 * u) * t ≤ h.val := by
    have big : (2 : ℝ) ^ (-1021 : ℤ) ≤ half.val := by
      rw [← ht]
      refine le_trans ?_ t0'
      exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1021 : ℤ) ≤ -3)).trans (by norm_num)
    exact ((upf.2 big).1).trans hup
  have hH' : (1 + 7000 * u) * H ≤ h.val := by
    refine le_trans ?_ upb
    have k : 1 + 7000 * u ≤ (1 + 9006 * u) * (1 - 1007 * u) := by
      have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      have e : (1 + 9006 * u) * (1 - 1007 * u) = 1 + 7999 * u - 9069042 * (u * u) := by ring
      rw [e]; linarith
    have := mul_le_mul_of_nonneg_right k (show 0 ≤ H by linarith)
    have := mul_le_mul_of_nonneg_left tH (show 0 ≤ 1 + 9006 * u by linarith)
    linarith
  -- the root
  set hv := h.val with hhv
  have hvH : H ≤ hv := le_trans (le_mul_of_one_le_left (by linarith) (by linarith)) hH'
  have pv := mul_rn_val M fp
  rw [← hhv] at pv
  have hv1 : 1 ≤ hv * hv := by
    have := mul_le_mul h1le h1le zero_le_one (le_trans zero_le_one h1le)
    linarith
  have pr := (rn_between M (x := hv * hv) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1) hv1)).1
  rw [← pv] at pr
  set p := (M.mul_rn h h).val with hp
  have p1 : 1 ≤ p := by
    rw [pv]
    have := rn_mono M hv1
    rwa [rn_one] at this
  have dr' := (abs_le.1 (sub_rn_rel_err M fd)).1
  rw [one_fin.2, ← hp, abs_of_nonneg (by linarith : 0 ≤ p - 1)] at dr'
  set d := (M.sub_rn (M.mul_rn h h) float64One).val with hd
  have d0 : 0 ≤ d := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith) (show 0 ≤ p - 1 by linarith)
    linarith
  set X := H ^ 2 - 1 with hX
  have X0 : 0 ≤ X := by
    have := pow_le_pow_left₀ zero_le_one H1 2
    rw [one_pow] at this; linarith
  have Xp : X ≤ p - 1 := by
    have h2 := pow_le_pow_left₀ (by positivity) hH' 2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - u by linarith)
    have k : 1 ≤ (1 - u) * (1 + 7000 * u) ^ 2 := by
      have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      have q3 : u * u * u ≤ u * u := by
        have := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) (mul_nonneg u0.le u0.le)
        linarith
      have e : (1 - u) * (1 + 7000 * u) ^ 2 = 1 + 13999 * u + 48986000 * (u * u) - 49000000 * (u * u * u) := by ring
      rw [e]; linarith
    have h4 := mul_le_mul_of_nonneg_right k (sq_nonneg H)
    have e : (1 - u) * ((1 + 7000 * u) * H) ^ 2 = (1 - u) * (1 + 7000 * u) ^ 2 * H ^ 2 := by ring
    have e' : (1 - u) * (hv * hv) = (1 - u) * hv ^ 2 := by ring
    linarith
  have dX : (1 - u) * X ≤ d := by
    have := mul_le_mul_of_nonneg_left Xp (show 0 ≤ 1 - u by linarith)
    linarith
  have sqv := sqrt_rn_val M fsq
  rw [← hd] at sqv
  have sq : (1 - 2 * u) * Real.sqrt X ≤ (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One)).val := by
    have w0 : 0 ≤ 1 - u := by linarith
    have s1 : (1 - u) * Real.sqrt X ≤ Real.sqrt d := by
      refine Real.le_sqrt_of_sq_le ?_
      have h1 : (1 - u) ^ 2 ≤ 1 - u := by
        rw [pow_two]; exact mul_le_of_le_one_left w0 (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 X0
      rw [mul_pow, Real.sq_sqrt X0]; linarith
    have s2 : (1 - u) * Real.sqrt d ≤ M.rn (Real.sqrt d) := by
      rcases eq_or_lt_of_le d0 with hz | hz
      · rw [← hz]; simp [rn_zero]
      have dbl : IsFloat64Unbounded d := hd ▸ isFloat64Unbounded_val fd
      have dlow := double_pos_ge dbl hz
      have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ Real.sqrt d := by
        refine Real.le_sqrt_of_sq_le (le_trans ?_ dlow)
        rw [← zpow_natCast, ← zpow_mul]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have := (abs_le.1 (rn_rel_err_pos M big)).1
      linarith
    rw [sqv]
    refine le_trans ?_ s2
    have k : 1 - 2 * u ≤ (1 - u) * (1 - u) := by
      have e : (1 - u) * (1 - u) = 1 - 2 * u + u * u := by ring
      linarith [mul_nonneg u0.le u0.le]
    have h1 := mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg X)
    have h2 := mul_le_mul_of_nonneg_left s1 w0
    linarith
  set sqv' := (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One)).val with hsq
  have sq0 : 0 ≤ sqv' := le_trans (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) sq
  have av := (abs_le.1 (add_rn_rel_err M sumfin)).1
  rw [← hhv, ← hsq, abs_of_nonneg (by linarith : 0 ≤ hv + sqv')] at av
  set A := (M.add_rn h (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One))).val with hA
  have A1 : 1 / 2 ≤ A := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith) (show 0 ≤ hv + sqv' by linarith)
    linarith
  have upa := (_up.contract M (M.add_rn h (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One)))).2.1 sumfin
    (by rw [← hA]; linarith) (by rw [← eo']; exact of)
  have big : (2 : ℝ) ^ (-1021 : ℤ) ≤ A := by
    refine le_trans ?_ A1
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1021 : ℤ) ≤ -1)).trans (by norm_num)
  have L : H + Real.sqrt X ≤ out.val := by
    rw [eo']
    refine (upa.2 (by rw [← hA]; exact big)).2 _ (by positivity) ?_
    rw [← hA]
    have w0 : 0 ≤ 1 - u := by linarith
    have s0 := Real.sqrt_nonneg X
    have c1 : (1 - u) * (H + (1 - 2 * u) * Real.sqrt X) ≤ A := by
      have := mul_le_mul_of_nonneg_left (add_le_add hvH sq) w0
      linarith
    have k : (1 - 9000 * u) ≤ (1 - u) * (1 - 2 * u) := by
      have e : (1 - u) * (1 - 2 * u) = 1 - 3 * u + 2 * (u * u) := by ring
      linarith [mul_nonneg u0.le u0.le]
    have m1' := mul_le_mul_of_nonneg_right k s0
    have m2' := mul_le_mul_of_nonneg_right (show 1 - 9000 * u ≤ 1 - u by linarith) (show 0 ≤ H by linarith)
    linarith
  have L1 : 1 ≤ out.val := by linarith [Real.sqrt_nonneg X]
  have foci : ∀ z : ℂ, ‖z - 1‖ + ‖z + 1‖ ≤ d1 + d2 + 2 * r.val →
      ∀ k : ℕ, ‖(Polynomial.Chebyshev.T ℂ (k : ℤ)).eval z‖ ≤ out.val ^ k := by
    intro z hz k
    refine (norm_T_le_of_foci H1 (hz.trans (by rw [hH]; linarith)) k).trans ?_
    exact pow_le_pow_left₀ (by positivity) L k
  refine ⟨L1, foci, fun z hz => foci z ?_⟩
  have a1 := norm_sub_le_norm_sub_add_norm_sub z cv 1
  have a2 := norm_sub_le_norm_sub_add_norm_sub z cv (-1)
  rw [sub_neg_eq_add, sub_neg_eq_add] at a2
  linarith

private lemma tiny_le : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 150 := by
  have h : (1 : ℝ) / 2 ^ 200 ≤ 1 / 10 ^ 50 := by norm_num
  have h3 := pow_le_pow_left₀ (by positivity) h 3
  rw [div_pow, div_pow, one_pow, ← pow_mul, ← pow_mul] at h3
  refine le_trans ?_ h3
  rw [show (1 : ℝ) / 2 ^ (200 * 3) = 2 ^ (-600 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

/-- There is a result for a finite centre of moderate size and a finite radius. -/
theorem bernstein_radius.exists_result (M : ArithModel) (c : ComplexF) (r : Float64Val) :
    ∃ out, out ∈ bernstein_radius M c r := by
  rw [bernstein_radius_def]
  have ex : ∀ z : ComplexF, ∃ m, m ∈ numpy_abs z := by
    intro z
    obtain ⟨M'⟩ := arith_exists
    by_cases hz : ComplexF.IsFin z ∧ ‖ComplexF.val z‖ ≤ 2 ^ 100
    swap
    · refine ⟨.posInf, ⟨by simp, fun h => h.elim⟩, fun h => h.elim, fun a b => absurd ⟨a, b⟩ hz⟩
    have n0 := norm_nonneg (ComplexF.val z)
    obtain ⟨f, v⟩ := lit_ok M' (x := ‖ComplexF.val z‖) (by rw [abs_of_nonneg n0]; exact hz.2)
    refine ⟨lit M' ‖ComplexF.val z‖, nni_of f (v ▸ rn_nonneg M' n0), fun _ => ⟨hz.1, fun big => ?_⟩, fun _ _ => f⟩
    rw [v]
    have h := rn_rel_err_pos M' (x := ‖ComplexF.val z‖) (le_trans tiny_le big)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ n0)
    linarith [u_nonneg]
  exact Prog.exists_bind (ex _) fun _ _ => Prog.exists_bind (ex _) fun _ _ =>
    Prog.exists_bind (Assume.torch.exists_maximum _ _) fun _ _ => Prog.exists_pure _

/-! ### `_floor_at_zero`, lines 85-88 -/

/-- NumPy's minimum: one of the entries and not above any other; not a number if an entry is one. -/
noncomputable def numpy_min {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => (∃ i, r = x i) ∧ (r = .nan ∨ ∀ i, r.le (x i))

private lemma exists_numpy_min {n : ℕ} (hn : 0 < n) (x : Fin n → Float64Val) : ∃ r, r ∈ numpy_min x := by
  by_cases hnan : ∃ i, x i = .nan
  · obtain ⟨i, hi⟩ := hnan
    exact ⟨x i, ⟨i, rfl⟩, Or.inl hi⟩
  · let e : Float64Val → EReal := fun | .finite v _ => (v : EReal) | .posInf => ⊤ | .negInf => ⊥ | .nan => ⊥
    have he : ∀ a b : Float64Val, a ≠ .nan → b ≠ .nan → e a ≤ e b → a.le b := by
      intro a b ha hb h
      rcases a with ⟨v, hv⟩ | _ | _ | _ <;> rcases b with ⟨w, hw⟩ | _ | _ | _ <;>
        simp_all [e, Float64Val.le]
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_min fun i => e (x i)
    exact ⟨x i, ⟨i, rfl⟩, Or.inr fun j => he _ _ (fun h => hnan ⟨i, h⟩) (fun h => hnan ⟨j, h⟩) (hi j)⟩

open Classical in
/-- `_floor_at_zero(gap)`, lines 87-88, for one row of `n` entries: the minimum is taken twice; the first where it is
above 0 in the second, else 0; divided by the factor of line 21. -/
noncomputable irreducible_def _floor_at_zero (M : ArithModel) {n : ℕ} (gap : Fin n → Float64Val) : Prog Float64Val := do
  let least ← numpy_min gap
  let again ← numpy_min gap
  pure (M.div_rn (if Float64Val.lt float64Zero again then least else float64Zero) (roundUp M))

private lemma le_antisymm_val {a b : Float64Val} (h1 : a.le b) (h2 : b.le a) (f : a.IsFin) :
    b.IsFin ∧ a.val = b.val := by
  rcases a with ⟨v, hv⟩ | _ | _ | _ <;> rcases b with ⟨w, hw⟩ | _ | _ | _ <;>
    first
    | exact f.elim
    | exact ⟨trivial, le_antisymm h1 h2⟩
    | exact h1.elim
    | exact h2.elim

/-- **Contract of `_floor_at_zero`** for one row with at least one entry. The result `g` is a number `≥ 0` or `+∞`.
If `γ ≥ 2^-1000` and some entry is at most `(1 + 9000 u) γ`, then `g` is finite and at most `γ`. If some entry is not a
number or is `≤ 0`, then `g = 0`. -/
theorem _floor_at_zero.contract (M : ArithModel) {n : ℕ} {gap : Fin n → Float64Val} {g : Float64Val}
    (returned : g ∈ _floor_at_zero M gap) :
    NonNegOrInf g ∧ g ≠ .nan ∧
    (∀ γ : ℝ, (2 : ℝ) ^ (-1000 : ℤ) ≤ γ → (∃ k, (gap k).IsFin ∧ (gap k).val ≤ (1 + 9000 * u) * γ) →
      g.IsFin ∧ g.val ≤ γ) ∧
    ∀ k, gap k = .nan ∨ gap k = .negInf ∨ ((gap k).IsFin ∧ (gap k).val ≤ 0) → g = float64Zero := by
  classical
  have u0 := u_pos
  have us := u_small
  obtain ⟨cf, cv⟩ := roundUp_val M
  have c0 : (0 : ℝ) < (roundUp M).val := by rw [cv]; linarith
  rw [_floor_at_zero_def] at returned
  obtain ⟨least, ⟨⟨i, hi⟩, hl⟩, again, ⟨⟨j, hj⟩, ha⟩, eg⟩ := returned
  have eg' : g = M.div_rn (if Float64Val.lt float64Zero again then least else float64Zero) (roundUp M) := eg
  have zero : M.div_rn float64Zero (roundUp M) = float64Zero := by
    rw [div_rn_finite M (a := float64Zero) trivial cf c0.ne']
    have : (float64Zero.val / (roundUp M).val) = 0 := by
      rw [show float64Zero.val = 0 from rfl, zero_div]
    rw [this]
    exact roundRNVal_eq_self M isFloat64_zero
  by_cases c : Float64Val.lt float64Zero again
  swap
  · rw [if_neg c, zero] at eg'
    subst eg'
    refine ⟨nni_of trivial le_rfl, by simp [float64Zero], fun γ hγ _ => ⟨trivial, ?_⟩, fun _ _ => rfl⟩
    exact le_trans (zpow_nonneg zero_le_two _) hγ
  rw [if_pos c] at eg'
  have an : again ≠ .nan := by
    intro h; rw [h] at c; exact c
  have alow : ∀ k, again.le (gap k) := by
    rcases ha with h | h
    · exact absurd h an
    · exact h
  have nonan : ∀ k, gap k ≠ .nan := by
    intro k h
    have h1 := alow k
    rw [h] at h1
    rcases again with _ | _ | _ | _ <;> exact h1
  have ln : least ≠ .nan := hi ▸ nonan i
  have llow : ∀ k, least.le (gap k) := by
    rcases hl with h | h
    · exact absurd h ln
    · exact h
  have la : least.le again := hj ▸ llow j
  have al : again.le least := hi ▸ alow i
  -- the minimum is above 0
  have lpos : least = .posInf ∨ (least.IsFin ∧ 0 < least.val) := by
    rcases again with ⟨v, hv⟩ | _ | _ | _
    · have v0 : 0 < v := c
      obtain ⟨lf, lv⟩ := le_antisymm_val (a := .finite v hv) al la trivial
      exact Or.inr ⟨lf, by rw [← lv]; exact v0⟩
    · left
      rcases least with _ | _ | _ | _
      exacts [al.elim, rfl, al.elim, al.elim]
    · exact c.elim
    · exact c.elim
  have zk : ∀ k, gap k = .nan ∨ gap k = .negInf ∨ ((gap k).IsFin ∧ (gap k).val ≤ 0) → False := by
    intro k h
    have h1 := llow k
    rcases h with h | h | ⟨hf, hv⟩
    · exact nonan k h
    · rw [h] at h1
      rcases lpos with e | ⟨lf, _⟩
      · rw [e] at h1; exact h1
      · obtain ⟨v, hv, e⟩ := exists_finite_of_isFin lf
        rw [e] at h1; exact h1
    · obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin hf
      rw [ew] at h1 hv
      rcases lpos with e | ⟨lf, lp⟩
      · rw [e] at h1; exact h1
      · obtain ⟨v, hv', e⟩ := exists_finite_of_isFin lf
        rw [e] at h1 lp
        have h2 : v ≤ w := h1
        have h3 : (0 : ℝ) < v := lp
        have h4 : w ≤ 0 := hv
        linarith
  rcases lpos with e | ⟨lf, lp⟩
  · have gv : g = .posInf := by
      rw [eg', e]
      obtain ⟨c', hc', ec⟩ := exists_finite_of_isFin cf
      have c'0 : 0 < c' := by rw [ec] at c0; exact c0
      rw [ec, M.div_rn_posInf_fin_ne c' hc' c'0.ne', if_pos c'0]
    refine ⟨by rw [gv]; exact ⟨by simp, fun h => h.elim⟩, by rw [gv]; simp, fun γ _ ⟨k, kf, _⟩ => ?_,
      fun k h => (zk k h).elim⟩
    have h1 := llow k
    obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin kf
    rw [e, ew] at h1
    exact h1.elim
  set μ := least.val with hμ
  have dv : M.div_rn least (roundUp M) = lit M (μ / (roundUp M).val) := by
    rw [div_rn_finite M lf cf c0.ne']; rfl
  have q0 : 0 ≤ μ / (roundUp M).val := div_nonneg lp.le c0.le
  have gn : NonNegOrInf g ∧ g ≠ .nan := by
    rw [eg', dv]
    unfold lit roundRNVal
    split_ifs with h1 h2
    · exact ⟨⟨by simp, fun _ => rn_nonneg M q0⟩, by simp⟩
    · exact ⟨⟨by simp, fun h => h.elim⟩, by simp⟩
    · have z : μ / (roundUp M).val = 0 := le_antisymm (le_of_not_gt h2) q0
      rw [z, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  refine ⟨gn.1, gn.2, fun γ hγ ⟨k, kf, kv⟩ => ?_, fun k h => (zk k h).elim⟩
  have μk : μ ≤ (gap k).val := by
    have h1 := llow k
    obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin kf
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin lf
    have e1 : μ = v := by rw [hμ, ev]; rfl
    have e2 : (gap k).val = w := by rw [ew]; rfl
    rw [ev, ew] at h1
    rw [e1, e2]
    exact h1
  have γ0 : 0 < γ := lt_of_lt_of_le (zpow_pos two_pos _) hγ
  have μγ : μ ≤ (1 + 9000 * u) * γ := μk.trans kv
  have le : μ / (roundUp M).val ≤ (1 - 7 * u) * γ := by
    rw [div_le_iff₀ c0, cv]
    refine μγ.trans ?_
    have k1 : 1 + 9000 * u ≤ (1 - 7 * u) * (1 + 9008 * u) := by
      have q2 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      have e : (1 - 7 * u) * (1 + 9008 * u) = 1 + 9001 * u - 63056 * (u * u) := by ring
      rw [e]; linarith
    have := mul_le_mul_of_nonneg_right k1 γ0.le
    linarith
  have rn : M.rn (μ / (roundUp M).val) ≤ γ := by
    have h1 := (abs_le.1 (abs_rn_sub_le M (μ / (roundUp M).val))).2
    rw [abs_of_nonneg q0] at h1
    have h2 := mul_le_mul_of_nonneg_left le (show 0 ≤ 1 + u by linarith)
    have eta : etaMin / 2 ≤ 6 * u * γ := by
      have e1 : etaMin ≤ u * (2 : ℝ) ^ (-1000 : ℤ) := by
        unfold etaMin; rw [u_eq, ← zpow_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have e2 := mul_le_mul_of_nonneg_left hγ u0.le
      linarith [etaMin_nonneg, mul_nonneg u0.le γ0.le]
    have e : (1 + u) * ((1 - 7 * u) * γ) = γ - 6 * u * γ - 7 * (u * u) * γ := by ring
    have : 0 ≤ 7 * (u * u) * γ := by
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg u0.le u0.le)) γ0.le
    linarith
  have gf : g.IsFin := by
    rw [eg', dv]
    refine (roundRNVal_isFin_iff M).2 ?_
    have lf' : μ / (roundUp M).val ≤ μ := by
      refine div_le_self lp.le ?_
      rw [cv]; linarith
    have bound : |M.rn (μ / (roundUp M).val)| ≤ omegaMax := by
      rw [abs_of_nonneg (rn_nonneg M q0)]
      have h1 : M.rn (μ / (roundUp M).val) ≤ M.rn μ := rn_mono M lf'
      have h2 : M.rn μ = μ := hμ ▸ rn_of_unbounded M (isFloat64Unbounded_val lf)
      have h3 : μ ≤ omegaMax := by
        obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin lf
        rw [hμ, ev]
        exact (le_abs_self _).trans hv.2
      linarith
    exact bound
  refine ⟨gf, ?_⟩
  have : g.val = M.rn (μ / (roundUp M).val) := by
    rw [eg', dv] at gf ⊢
    exact roundRNVal_val M gf
  rw [this]; exact rn

/-- There is a result for every row with an entry. -/
theorem _floor_at_zero.exists_result (M : ArithModel) {n : ℕ} (hn : 0 < n) (gap : Fin n → Float64Val) :
    ∃ g, g ∈ _floor_at_zero M gap := by
  rw [_floor_at_zero_def]
  exact Prog.exists_bind (exists_numpy_min hn _) fun _ _ => Prog.exists_bind (exists_numpy_min hn _) fun _ _ =>
    Prog.exists_pure _

/-! ### `chebyshev_values`, lines 181-187 -/

/-- Entry `k` of `chebyshev_values`, lines 183-186: `1`, `y`, then `T_(k+1) = (2y) T_k - T_(k-1)`, the product and the
difference rounded; `2y` is formed once. -/
noncomputable def chebyshev_values.entry (M : ArithModel) (y : Float64Val) : ℕ → Float64Val
  | 0 => float64One
  | 1 => y
  | k + 2 => M.sub_rn (M.mul_rn (M.mul_rn (lit M 2) y) (chebyshev_values.entry M y (k + 1)))
      (chebyshev_values.entry M y k)

/-- `chebyshev_values(x, n)` for one entry `y` of `x`: the first `n` values. -/
noncomputable def chebyshev_values (M : ArithModel) (y : Float64Val) (n : ℕ) : Fin n → Float64Val :=
  fun k => chebyshev_values.entry M y k

/-- Growth of `T_n` and `U_n` a little outside of `[-1, 1]`. -/
private lemma T_U_bound {y : ℝ} (hy : |y| ≤ 1 + 4 / 10 ^ 6) : ∀ n : ℕ, n ≤ 99 →
    |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval y| ≤ 1 + 6 / 10 ^ 6 * (n : ℝ) ^ 2 ∧
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval y| ≤ 11 / 10 * ((n : ℝ) + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro n99
    have ya := abs_nonneg y
    have Tb : |(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval y| ≤ 1 + 6 / 10 ^ 6 * (n : ℝ) ^ 2 := by
      by_cases h1 : |y| ≤ 1
      · refine (Polynomial.Chebyshev.abs_eval_T_real_le_one (n : ℤ) h1).trans ?_
        have : 0 ≤ (6 : ℝ) / 10 ^ 6 * (n : ℝ) ^ 2 := by positivity
        linarith
      match n, ih, n99 with
      | 0, _, _ => simp
      | 1, _, _ =>
        have e : (Polynomial.Chebyshev.T ℝ ((1 : ℕ) : ℤ)).eval y = y := by simp
        rw [e]; norm_num at hy ⊢; linarith
      | m + 2, ih, n99 =>
        have i1 := (ih (m + 1) (by omega) (by omega)).1
        have i0 := (ih m (by omega) (by omega)).2
        have e : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
        have e1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [e1] at i1
        rw [e, Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_pow]
        have big : 1 < |y| := lt_of_not_ge h1
        have y2 : |1 - y ^ 2| ≤ 801 / 100 / 10 ^ 6 := by
          have s : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
          have s1 : 1 ≤ |y| ^ 2 := by
            have := pow_le_pow_left₀ zero_le_one big.le 2; simpa using this
          have s2 := pow_le_pow_left₀ ya hy 2
          rw [s, abs_sub_comm, abs_of_nonneg (by linarith)]
          norm_num at s2 ⊢; linarith
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have m98 : (m : ℝ) ≤ 97 := by exact_mod_cast (show m ≤ 97 by omega)
        have m0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
        have t1 := mul_le_mul hy i1 (abs_nonneg _) (by norm_num)
        have t2 := mul_le_mul y2 i0 (abs_nonneg _) (by norm_num)
        refine (add_le_add t1 t2).trans ?_
        push_cast
        have mm : (m : ℝ) * m ≤ 97 * m := mul_le_mul_of_nonneg_right m98 m0
        nlinarith only [mm, m0, m98]
    refine ⟨Tb, ?_⟩
    match n, ih, n99, Tb with
    | 0, _, _, _ => norm_num
    | m + 1, ih, n99, Tb =>
      have i0 := (ih m (by omega) (by omega)).2
      have e : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [e] at Tb ⊢
      rw [Polynomial.Chebyshev.U_eq_X_mul_U_add_T]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have m98 : (m : ℝ) ≤ 98 := by exact_mod_cast (show m ≤ 98 by omega)
      have m0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have t1 := mul_le_mul hy i0 (abs_nonneg _) (by norm_num)
      refine (add_le_add t1 Tb).trans ?_
      push_cast
      have mm : ((m : ℝ) + 1) * ((m : ℝ) + 1) ≤ 99 * 99 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      nlinarith only [mm, m0, m98]

/-- Errors `δ` of a three-term recursion, carried forward by `U`. -/
private lemma recursion_error {y : ℝ} {e δ : ℕ → ℝ} (e0 : e 0 = 0) (e1 : e 1 = δ 0) (d0 : δ 0 = 0)
    (step : ∀ m, e (m + 2) = 2 * y * e (m + 1) - e m + δ (m + 1)) :
    ∀ m, e m = ∑ j ∈ Finset.range m, δ j * (Polynomial.Chebyshev.U ℝ ((m - 1 - j : ℕ) : ℤ)).eval y := by
  set S : ℕ → ℝ := fun m => ∑ j ∈ Finset.range m, δ j * (Polynomial.Chebyshev.U ℝ ((m - 1 - j : ℕ) : ℤ)).eval y with hS
  have S0 : S 0 = 0 := by simp [hS]
  have S1 : S 1 = δ 0 := by simp [hS]
  have rec' : ∀ m, S (m + 2) = 2 * y * S (m + 1) - S m + δ (m + 1) := by
    intro m
    have a : S (m + 2) = ∑ j ∈ Finset.range m, δ j * (Polynomial.Chebyshev.U ℝ (((m - 1 - j : ℕ) : ℤ) + 2)).eval y
        + δ m * (2 * y) + δ (m + 1) := by
      simp only [hS]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.1 hj
          rw [show (((m + 2 - 1 - j : ℕ)) : ℤ) = ((m - 1 - j : ℕ) : ℤ) + 2 by omega]
        · rw [show m + 2 - 1 - m = 1 by omega]; simp
      · rw [show m + 2 - 1 - (m + 1) = 0 by omega]; simp
    have b : S (m + 1) = ∑ j ∈ Finset.range m, δ j * (Polynomial.Chebyshev.U ℝ (((m - 1 - j : ℕ) : ℤ) + 1)).eval y
        + δ m := by
      simp only [hS]
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        rw [show (((m + 1 - 1 - j : ℕ)) : ℤ) = ((m - 1 - j : ℕ) : ℤ) + 1 by omega]
      · rw [show m + 1 - 1 - m = 0 by omega]; simp
    have c : ∑ j ∈ Finset.range m, δ j * (Polynomial.Chebyshev.U ℝ (((m - 1 - j : ℕ) : ℤ) + 2)).eval y
        = 2 * y * (∑ j ∈ Finset.range m, δ j * (Polynomial.Chebyshev.U ℝ (((m - 1 - j : ℕ) : ℤ) + 1)).eval y)
          - S m := by
      simp only [hS]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.Chebyshev.U_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring
    rw [a, b, c]; ring
  have both : ∀ m, e m = S m ∧ e (m + 1) = S (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨by rw [e0, S0], by rw [e1, S1]⟩
    | succ m ih => exact ⟨ih.2, by rw [step m, rec' m, ih.1, ih.2]⟩
  exact fun m => (both m).1

private lemma weight_sum (m : ℕ) :
    ∑ j ∈ Finset.range m, (if j = 0 then (0 : ℝ) else ((m - j : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ∑ j ∈ Finset.range m, (if j = 0 then (0 : ℝ) else ((m + 1 - j : ℕ) : ℝ))
        = ∑ j ∈ Finset.range m, (if j = 0 then (0 : ℝ) else ((m - j : ℕ) : ℝ))
          + ∑ j ∈ Finset.range m, (if j = 0 then (0 : ℝ) else 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      split_ifs
      · simp
      · rw [show m + 1 - j = (m - j) + 1 by omega]; push_cast; ring
    have ones : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (if j = 0 then (0 : ℝ) else 1) = k := by
      intro k
      rw [Finset.sum_range_succ']
      simp
    rw [Finset.sum_range_succ, e, ih]
    rcases m with _ | k
    · simp
    · rw [ones k, if_neg (Nat.succ_ne_zero k), show k + 1 + 1 - (k + 1) = 1 by omega]
      push_cast; ring

/-- **Contract of `chebyshev_values`.** For a finite `y` with `|y| ≤ 1 + 4·10⁻⁶` and `n ≤ 100` entry `k` is finite
and within `2 u k²` of `T_k(y)`. -/
theorem chebyshev_values.contract (M : ArithModel) {y : Float64Val} (yf : y.IsFin) (hy : |y.val| ≤ 1 + 4 / 10 ^ 6)
    {n : ℕ} (hn : n ≤ 100) (k : Fin n) :
    (chebyshev_values M y n k).IsFin ∧
      |(chebyshev_values M y n k).val - (Polynomial.Chebyshev.T ℝ ((k : ℕ) : ℤ)).eval y.val|
        ≤ 2 * u * ((k : ℕ) : ℝ) ^ 2 := by
  have u0 := u_pos
  have us := u_small
  set x := y.val with hx
  set z := chebyshev_values.entry M y with hz
  set T : ℕ → ℝ := fun j => (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval x with hT
  set e : ℕ → ℝ := fun j => (z j).val - T j with he
  set δ : ℕ → ℝ := fun j => if j = 0 then 0 else e (j + 1) - 2 * x * e j + e (j - 1) with hδ
  have T0 : T 0 = 1 := by simp [hT]
  have T1 : T 1 = x := by simp [hT]
  have Trec : ∀ m, T (m + 2) = 2 * x * T (m + 1) - T m := by
    intro m
    have a : ((m + 2 : ℕ) : ℤ) = (m : ℤ) + 2 := by push_cast; ring
    have b : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    simp only [hT]
    rw [a, b, Polynomial.Chebyshev.T_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  have z0 : z 0 = float64One := rfl
  have z1 : z 1 = y := rfl
  have e0 : e 0 = 0 := by
    simp only [he, z0, T0]
    rw [one_fin.2]; ring
  have e1 : e 1 = 0 := by
    simp only [he, z1, T1, ← hx]; ring
  have err := recursion_error (y := x) (e := e) (δ := δ) e0 (by rw [e1]; simp [hδ]) (by simp [hδ])
    (fun m => by
      have : δ (m + 1) = e (m + 2) - 2 * x * e (m + 1) + e m := by
        simp only [hδ, if_neg (Nat.succ_ne_zero m)]
        rfl
      rw [this]; ring)
  -- the doubled argument is exact
  obtain ⟨tf, tv⟩ := lit_ok M (x := 2) (by norm_num)
  have rn2 : M.rn 2 = 2 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
    simpa using h
  rw [rn2] at tv
  have x2 : |x| ≤ 2 := by norm_num at hy; linarith
  have dbl : IsFloat64Unbounded (2 * x) := by
    obtain ⟨m, ex, hm, hex, h⟩ := isFloat64Unbounded_val yf
    refine ⟨m, ex + 1, hm, by omega, ?_⟩
    rw [hx, h, zpow_add_one₀ two_ne_zero]; ring
  obtain ⟨wf, wv⟩ := mul_ok M tf yf (by
    rw [tv, ← hx, abs_mul, abs_two]; linarith [show (4 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [tv, ← hx, rn_of_unbounded M dbl] at wv
  have all : ∀ m, m ≤ 99 → (z m).IsFin ∧ |e m| ≤ 2 * u * (m : ℝ) ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro m99
      match m, ih, m99 with
      | 0, _, _ => exact ⟨by rw [z0]; exact one_fin.1, by rw [e0]; simp⟩
      | 1, _, _ => exact ⟨by rw [z1]; exact yf, by rw [e1]; simp; positivity⟩
      | q + 2, ih, q99 =>
        -- the stored values up to `q + 1` are moderate
        have small : ∀ j, j ≤ q + 1 → (z j).IsFin ∧ |e j| ≤ 1 / 10 ^ 9 ∧ |(z j).val| ≤ 107 / 100 := by
          intro j hj
          obtain ⟨jf, je⟩ := ih j (by omega) (by omega)
          have j99 : (j : ℝ) ≤ 99 := by exact_mod_cast (show j ≤ 99 by omega)
          have j2 := pow_le_pow_left₀ (Nat.cast_nonneg j) j99 2
          have e9 : |e j| ≤ 1 / 10 ^ 9 := by
            refine je.trans ?_
            have := mul_le_mul_of_nonneg_left j2 (show 0 ≤ 2 * u by linarith)
            have h2 : 2 * u * 99 ^ 2 ≤ 1 / 10 ^ 9 := by rw [two_u_nat]; norm_num
            linarith
          refine ⟨jf, e9, ?_⟩
          have tb := (T_U_bound hy j (by omega)).1
          have : |(z j).val| ≤ |e j| + |T j| := by
            have h := abs_add_le (e j) (T j)
            have h2 : e j + T j = (z j).val := by simp only [he]; ring
            rwa [h2] at h
          change |T j| ≤ _ at tb
          norm_num at j2 tb e9 ⊢
          linarith
        have δb : ∀ j, j ≤ q + 1 → |δ j| ≤ if j = 0 then 0 else 33 / 10 * u := by
          intro j hj
          by_cases j0 : j = 0
          · simp [hδ, j0]
          rw [if_neg j0]
          obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
          have zz : z (p + 2) = M.sub_rn (M.mul_rn (M.mul_rn (lit M 2) y) (z (p + 1))) (z p) := rfl
          obtain ⟨af, _, av⟩ := small (p + 1) hj
          obtain ⟨bf, _, bv⟩ := small p (by omega)
          have prodb : |2 * x * (z (p + 1)).val| ≤ 215 / 100 := by
            rw [abs_mul, abs_mul, abs_two]
            have := mul_le_mul hy av (abs_nonneg _) (by norm_num)
            norm_num at this ⊢; linarith
          obtain ⟨pf, pv⟩ := mul_ok M wf af (by
            rw [wv]; exact prodb.trans (by norm_num))
          rw [wv] at pv
          have pr := abs_rn_sub_le M (2 * x * (z (p + 1)).val)
          rw [← pv] at pr
          set pp := (M.mul_rn (M.mul_rn (lit M 2) y) (z (p + 1))).val with hpp
          have pabs : |pp| ≤ 216 / 100 := by
            have h := abs_sub_abs_le_abs_sub pp (2 * x * (z (p + 1)).val)
            have h1 : u * |2 * x * (z (p + 1)).val| ≤ u * 3 :=
              mul_le_mul_of_nonneg_left (prodb.trans (by norm_num)) u0.le
            have h2 : etaMin ≤ u := by
              unfold etaMin; rw [u_eq]
              exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
            linarith
          obtain ⟨sf, sv⟩ := sub_ok M pf bf (by
            refine (abs_sub _ _).trans ?_
            rw [← hpp]
            linarith [show (4 : ℝ) ≤ 2 ^ 100 by norm_num])
          rw [← hpp] at sv
          have sr := sub_rn_rel_err M sf
          rw [← hpp] at sr
          set s := (z (p + 2)).val with hs
          have sr' : |s - (pp - (z p).val)| ≤ u * |pp - (z p).val| := sr
          -- the difference is the next value up to the errors
          have expand : pp - (z p).val = T (p + 2) + (2 * x * e (p + 1) - e p) + (pp - 2 * x * (z (p + 1)).val) := by
            rw [Trec p]; simp only [he]; ring
          have dsize : |pp - (z p).val| ≤ 107 / 100 := by
            have tb := (T_U_bound hy (p + 2) (by omega)).1
            change |T (p + 2)| ≤ _ at tb
            have p97 : ((p + 2 : ℕ) : ℝ) ≤ 99 := by exact_mod_cast (show p + 2 ≤ 99 by omega)
            have p2 := pow_le_pow_left₀ (Nat.cast_nonneg _) p97 2
            have h1 : |2 * x * e (p + 1) - e p| ≤ 5 / 10 ^ 9 := by
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_mul, abs_two]
              have a1 := (small (p + 1) hj).2.1
              have a0 := (small p (by omega)).2.1
              have := mul_le_mul x2 a1 (abs_nonneg _) zero_le_two
              linarith
            have h2 : |pp - 2 * x * (z (p + 1)).val| ≤ 4 * u := by
              refine pr.trans ?_
              have h1 : u * |2 * x * (z (p + 1)).val| ≤ u * 3 :=
                mul_le_mul_of_nonneg_left (prodb.trans (by norm_num)) u0.le
              have h2 : etaMin ≤ u := by
                unfold etaMin; rw [u_eq]
                exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans
                  (le_of_eq (by norm_num))
              linarith
            have h3 : 4 * u ≤ 1 / 10 ^ 9 := by rw [two_u_nat]; norm_num
            rw [expand]
            have t1 := abs_add_le (T (p + 2) + (2 * x * e (p + 1) - e p)) (pp - 2 * x * (z (p + 1)).val)
            have t2 := abs_add_le (T (p + 2)) (2 * x * e (p + 1) - e p)
            norm_num at p2 tb h1 h3 ⊢
            linarith
          have dp : δ (p + 1) = (s - (pp - (z p).val)) + (pp - 2 * x * (z (p + 1)).val) := by
            simp only [hδ, if_neg (Nat.succ_ne_zero p), he, hs, Nat.add_sub_cancel]
            rw [show p + 1 + 1 = p + 2 from rfl, Trec p]; ring
          rw [dp]
          refine (abs_add_le _ _).trans ?_
          have h1 : u * |pp - (z p).val| ≤ u * (107 / 100) := mul_le_mul_of_nonneg_left dsize u0.le
          have h2 : u * |2 * x * (z (p + 1)).val| ≤ u * (215 / 100) := mul_le_mul_of_nonneg_left prodb u0.le
          have h3 : etaMin / 2 ≤ u / 100 := by
            unfold etaMin; rw [u_eq]
            have : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-53 : ℤ) * 2 ^ (-10 : ℤ) := by
              rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
            have c : (2 : ℝ) ^ (-10 : ℤ) ≤ 1 / 100 := by norm_num
            have := mul_le_mul_of_nonneg_left c (zpow_nonneg zero_le_two (-53 : ℤ))
            have s0 := zpow_nonneg (zero_le_two (α := ℝ)) (-53 : ℤ)
            have s1 := zpow_nonneg (zero_le_two (α := ℝ)) (-1074 : ℤ)
            generalize (2 : ℝ) ^ (-10 : ℤ) = c10 at *
            generalize (2 : ℝ) ^ (-53 : ℤ) = a53 at *
            generalize (2 : ℝ) ^ (-1074 : ℤ) = b1074 at *
            linarith
          linarith
        -- finite
        have fin : (z (q + 2)).IsFin := by
          have zz : z (q + 2) = M.sub_rn (M.mul_rn (M.mul_rn (lit M 2) y) (z (q + 1))) (z q) := rfl
          obtain ⟨af, _, av⟩ := small (q + 1) le_rfl
          obtain ⟨bf, _, bv⟩ := small q (by omega)
          have prodb : |2 * x * (z (q + 1)).val| ≤ 215 / 100 := by
            rw [abs_mul, abs_mul, abs_two]
            have := mul_le_mul hy av (abs_nonneg _) (by norm_num)
            norm_num at this ⊢; linarith
          obtain ⟨pf, pv⟩ := mul_ok M wf af (by rw [wv]; exact prodb.trans (by norm_num))
          rw [wv] at pv
          have pr := abs_rn_sub_le M (2 * x * (z (q + 1)).val)
          rw [← pv] at pr
          have pabs : |(M.mul_rn (M.mul_rn (lit M 2) y) (z (q + 1))).val| ≤ 216 / 100 := by
            have h := abs_sub_abs_le_abs_sub (M.mul_rn (M.mul_rn (lit M 2) y) (z (q + 1))).val
              (2 * x * (z (q + 1)).val)
            have h1 : u * |2 * x * (z (q + 1)).val| ≤ u * 3 :=
              mul_le_mul_of_nonneg_left (prodb.trans (by norm_num)) u0.le
            have h2 : etaMin ≤ u := by
              unfold etaMin; rw [u_eq]
              exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
            linarith
          rw [zz]
          refine (sub_ok M pf bf ?_).1
          refine (abs_sub _ _).trans ?_
          linarith [show (4 : ℝ) ≤ 2 ^ 100 by norm_num]
        refine ⟨fin, ?_⟩
        rw [err (q + 2)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have term : ∀ j ∈ Finset.range (q + 2),
            |δ j * (Polynomial.Chebyshev.U ℝ ((q + 2 - 1 - j : ℕ) : ℤ)).eval x|
              ≤ 33 / 10 * u * (11 / 10) * (if j = 0 then (0 : ℝ) else ((q + 2 - j : ℕ) : ℝ)) := by
          intro j hj
          have jq := Finset.mem_range.1 hj
          have d := δb j (by omega)
          have ub := (T_U_bound hy (q + 2 - 1 - j) (by omega)).2
          rw [abs_mul]
          by_cases j0 : j = 0
          · rw [if_pos j0] at d
            rw [if_pos j0, le_antisymm d (abs_nonneg _)]; simp
          rw [if_neg j0] at d
          rw [if_neg j0]
          have c : (((q + 2 - 1 - j : ℕ) : ℝ) + 1) = ((q + 2 - j : ℕ) : ℝ) := by
            exact_mod_cast (show q + 2 - 1 - j + 1 = q + 2 - j by omega)
          rw [c] at ub
          refine (mul_le_mul d ub (abs_nonneg _) (by linarith)).trans (le_of_eq (by ring))
        refine (Finset.sum_le_sum term).trans ?_
        rw [← Finset.mul_sum, weight_sum]
        have q0 : (0 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have q1 : (1 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q + 2 by omega)
        set N := ((q + 2 : ℕ) : ℝ) with hN
        have a1 : 0 ≤ N * (N - 1) := mul_nonneg q0 (by linarith)
        have a2 : N * (N - 1) ≤ N ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith) q0
        have := mul_le_mul_of_nonneg_left a2 u0.le
        have := mul_nonneg u0.le a1
        linarith
  have kn := k.isLt
  obtain ⟨f, b⟩ := all k (by omega)
  exact ⟨f, b⟩

/-! ### `_Cell.__init__`, the step of lines 238-241 -/

open Classical in
/-- `_Cell.__init__`, lines 238-241, for one pair `left`, `right` of neighbouring grid points in `x`: the outward
rounded angles `(ha, hb)`. NumPy's arccos has an absolute error of at most `9·10⁻¹⁴` (L7). -/
noncomputable irreducible_def _Cell.__init__ (M : ArithModel) (left right : Float64Val) :
    Prog (Float64Val × Float64Val) := do
  let e := lit M (1 / 10 ^ 13)
  let xr ← numpy_min ![right, float64One]
  let cr ← Lib.approx (xr.IsFin ∧ |xr.val| ≤ 1) 0 (9 / 10 ^ 14) (Real.arccos xr.val)
  let low ← Assume.torch.maximum (M.sub_rn (M.mul_rn cr (M.sub_rn float64One e)) e) float64Zero
  let cl ← Lib.approx (left.IsFin ∧ |left.val| ≤ 1) 0 (9 / 10 ^ 14) (Real.arccos left.val)
  let high ← numpy_min ![M.add_rn (M.mul_rn cl (M.add_rn float64One e)) e,
    M.add_rn (M.div_rn (lit M Real.pi) (lit M 2)) (lit M (1 / 10 ^ 12))]
  pure (if right = float64One then float64Zero else low, high)

private lemma rn_abs_small (M : ArithModel) {z : ℝ} (hz : |z| ≤ 2) : |M.rn z - z| ≤ 3 * u := by
  have h := abs_rn_sub_le M z
  have h1 : u * |z| ≤ u * 2 := mul_le_mul_of_nonneg_left hz u_nonneg
  have h2 : etaMin ≤ u := by
    unfold etaMin; rw [u_eq]
    exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
  linarith [u_nonneg]

private lemma cell_step (M : ArithModel) {c S k : ℝ} (S0 : 0 ≤ S) (S1 : S ≤ 1.5708) (cS : |c - S| ≤ 9 / 10 ^ 14)
    (kk : |k - 1| ≤ 2 / 10 ^ 13) :
    |c * k| ≤ 16 / 10 ∧ |M.rn (c * k) - c * k| ≤ 3 * u ∧ |c * k - (c + S * (k - 1))| ≤ 1 / 10 ^ 25 := by
  have cc := abs_le.1 cS
  have kk' := abs_le.1 kk
  have cabs : |c| ≤ 1.5709 := by
    rw [abs_le]; norm_num at S1 cc ⊢; constructor <;> linarith [cc.1, cc.2]
  have kabs : |k| ≤ 1 + 2 / 10 ^ 13 := by
    rw [abs_le]; constructor <;> norm_num at kk' ⊢ <;> linarith [kk'.1, kk'.2]
  have ck : |c * k| ≤ 16 / 10 := by
    rw [abs_mul]
    refine (mul_le_mul cabs kabs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨ck, rn_abs_small M (ck.trans (by norm_num)), ?_⟩
  rw [show c * k - (c + S * (k - 1)) = (c - S) * (k - 1) by ring, abs_mul]
  exact (mul_le_mul cS kk (abs_nonneg _) (by norm_num)).trans (by norm_num)
/-- The stored constant `10⁻¹³` and the two factors `1 ∓ 10⁻¹³` of lines 239 and 240. -/
private lemma cell_factors (M : ArithModel) :
    let e := lit M (1 / 10 ^ 13)
    let ε := M.rn (1 / 10 ^ 13)
    e.IsFin ∧ e.val = ε ∧ (1 / 10 ^ 13 - 1 / 10 ^ 28 ≤ ε ∧ ε ≤ 1 / 10 ^ 13 + 1 / 10 ^ 28) ∧
    (M.sub_rn float64One e).IsFin ∧ (M.sub_rn float64One e).val = M.rn (1 - ε) ∧
    (M.add_rn float64One e).IsFin ∧ (M.add_rn float64One e).val = M.rn (1 + ε) ∧
    (|M.rn (1 - ε) - (1 - ε)| ≤ 3 * u) ∧ |M.rn (1 + ε) - (1 + ε)| ≤ 3 * u := by
  intro e' ε'
  have u0 := u_pos
  -- the constant
  obtain ⟨ef, ev⟩ := lit_ok M (x := 1 / 10 ^ 13) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have er := abs_le.1 (rn_rel_err_pos M (small_le_etaBound (x := 1 / 10 ^ 13) (by norm_num)))
  set ε := M.rn (1 / 10 ^ 13) with hε
  have ue : u * (1 / 10 ^ 13) ≤ 1 / 10 ^ 28 := by rw [two_u_nat]; norm_num
  have εlo : 1 / 10 ^ 13 - 1 / 10 ^ 28 ≤ ε := by linarith [er.1]
  have εhi : ε ≤ 1 / 10 ^ 13 + 1 / 10 ^ 28 := by linarith [er.2]
  have u16 : u ≤ 12 / 10 ^ 17 := by rw [two_u_nat]; norm_num
  have ε0 : 0 ≤ ε := by
    have : (0 : ℝ) ≤ 1 / 10 ^ 13 - 1 / 10 ^ 28 := by norm_num
    linarith
  have ε1 : ε ≤ 1 / 100 := by
    have : (1 : ℝ) / 10 ^ 13 + 1 / 10 ^ 28 ≤ 1 / 100 := by norm_num
    linarith
  -- the two factors
  have factor : ∀ (s : ℝ), |s - 1| ≤ 1 / 100 → |M.rn s - s| ≤ 3 * u := by
    intro s hs
    have := abs_le.1 hs
    refine rn_abs_small M (abs_le.2 ?_)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨k1f, k1v⟩ := sub_ok M one_fin.1 ef (by
    rw [one_fin.2, ev, abs_of_nonneg (by linarith)]; linarith [show (2 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [one_fin.2, ev] at k1v
  obtain ⟨k2f, k2v⟩ := add_ok M one_fin.1 ef (by
    rw [one_fin.2, ev, abs_of_nonneg (by linarith)]; linarith [show (2 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [one_fin.2, ev] at k2v
  have k1r := abs_le.1 (factor (1 - ε) (by rw [show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_nonneg ε0]; exact ε1))
  have k2r := abs_le.1 (factor (1 + ε) (by rw [show 1 + ε - 1 = ε by ring, abs_of_nonneg ε0]; exact ε1))
  exact ⟨ef, ev, ⟨εlo, εhi⟩, k1f, k1v, k2f, k2v, abs_le.2 k1r, abs_le.2 k2r⟩

/-- The lower end `ha` before the case `right = 1`. -/
private lemma cell_low (M : ArithModel) {cr low : Float64Val} {A : ℝ} (A0 : 0 ≤ A) (Au : A ≤ 1.5708) (crf : cr.IsFin)
    (cre : |cr.val - A| ≤ 9 / 10 ^ 14)
    (hlow : low ∈ Assume.torch.maximum (M.sub_rn (M.mul_rn cr (M.sub_rn float64One (lit M (1 / 10 ^ 13))))
      (lit M (1 / 10 ^ 13))) float64Zero) :
    low.IsFin ∧ 0 ≤ low.val ∧ low.val ≤ A ∧ A - 35 / 10 ^ 14 ≤ low.val := by
  have u0 := u_pos
  have us := u_small
  have u16 : u ≤ 12 / 10 ^ 17 := by rw [two_u_nat]; norm_num
  obtain ⟨ef, ev, ⟨εlo, εhi⟩, k1f, k1v, k2f, k2v, k1r', k2r'⟩ := cell_factors M
  set ε := M.rn (1 / 10 ^ 13) with hε
  have k1r := abs_le.1 k1r'
  have k2r := abs_le.1 k2r'
  have ε0 : 0 ≤ ε := by
    have : (0 : ℝ) ≤ 1 / 10 ^ 13 - 1 / 10 ^ 28 := by norm_num
    linarith
  set k1 := M.rn (1 - ε) with hk1
  set k2 := M.rn (1 + ε) with hk2
  have kk1 : |k1 - 1| ≤ 2 / 10 ^ 13 := by
    rw [abs_le]; norm_num at εlo εhi u16 ⊢; constructor <;> linarith [k1r.1, k1r.2]
  obtain ⟨c1, r1', d1⟩ := cell_step M A0 Au cre kk1
  obtain ⟨mf, mv⟩ := mul_ok M crf k1f (by rw [k1v]; exact c1.trans (by norm_num))
  rw [k1v] at mv
  set m := M.rn (cr.val * k1) with hm
  have mm := abs_le.1 r1'
  have m2 : |m - ε| ≤ 2 := by
    have c1' := abs_le.1 c1
    have h3 : 3 * u ≤ 1 / 100 := by linarith
    rw [abs_le]; constructor <;> linarith [mm.1, mm.2, c1'.1, c1'.2]
  obtain ⟨nf, nv⟩ := sub_ok M mf ef (by rw [mv, ev]; exact m2.trans (by norm_num))
  rw [mv, ev] at nv
  have nr := abs_le.1 (rn_abs_small M m2)
  set n := M.rn (m - ε) with hn
  have nlo : A - 35 / 10 ^ 14 ≤ n := by
    have k := abs_le.1 kk1
    have cc := abs_le.1 cre
    have dd := abs_le.1 d1
    have AA : -(1.5708 * (1 / 10 ^ 13 + 4 / 10 ^ 16)) ≤ A * (k1 - 1) := by
      have h1 : -(1 / 10 ^ 13 + 4 / 10 ^ 16) ≤ k1 - 1 := by
        norm_num at εhi u16 ⊢; linarith [k1r.1]
      have h2 := mul_le_mul_of_nonneg_left h1 A0
      have h3 := mul_le_mul_of_nonneg_right Au (show (0 : ℝ) ≤ 1 / 10 ^ 13 + 4 / 10 ^ 16 by norm_num)
      linarith
    norm_num at AA εhi u16 cc dd ⊢
    linarith [nr.1, mm.1, cc.1, dd.1]
  have nhi : n ≤ A ∨ n ≤ 0 := by
    left
    have cc := abs_le.1 cre
    have dd := abs_le.1 d1
    have AA : A * (k1 - 1) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos A0 ?_
      norm_num at εlo u16 ⊢; linarith [k1r.2]
    norm_num at εlo u16 cc dd ⊢
    linarith [nr.2, mm.2, cc.2, dd.2]
  have lowv : low.IsFin ∧ 0 ≤ low.val ∧ low.val ≤ A ∧ A - 35 / 10 ^ 14 ≤ low.val := by
    obtain ⟨⟨i, hi⟩, hmx⟩ := hlow
    have nfin : (M.sub_rn (M.mul_rn cr (M.sub_rn float64One (lit M (1 / 10 ^ 13)))) (lit M (1 / 10 ^ 13))).IsFin := nf
    have nval : (M.sub_rn (M.mul_rn cr (M.sub_rn float64One (lit M (1 / 10 ^ 13)))) (lit M (1 / 10 ^ 13))).val = n := nv
    set N := M.sub_rn (M.mul_rn cr (M.sub_rn float64One (lit M (1 / 10 ^ 13)))) (lit M (1 / 10 ^ 13)) with hN
    have lf' : low.IsFin ∧ (low = N ∨ low = float64Zero) := by
      rw [hi]; fin_cases i
      · exact ⟨nfin, Or.inl rfl⟩
      · exact ⟨trivial, Or.inr rfl⟩
    have nn : low ≠ .nan := by
      intro h; have := lf'.1; rw [h] at this; exact this
    rcases hmx with h | h
    · exact absurd h nn
    have h0 : N.le low := h 0
    have h1 : float64Zero.le low := h 1
    obtain ⟨v, hv, el⟩ := exists_finite_of_isFin lf'.1
    obtain ⟨w, hw, en⟩ := exists_finite_of_isFin nfin
    have wn : w = n := by rw [← nval, en]; rfl
    rw [el, en] at h0
    rw [el] at h1
    have h0' : w ≤ v := h0
    have h1' : (0 : ℝ) ≤ v := h1
    have lv : low.val = v := by rw [el]; rfl
    refine ⟨lf'.1, lv ▸ h1', ?_, ?_⟩
    · rcases lf'.2 with e | e
      · rw [e, nval]
        rcases nhi with h | h
        · exact h
        · exact h.trans A0
      · rw [e]; exact A0
    · rw [lv]; linarith
  exact lowv

/-- The upper end `hb`. -/
private lemma cell_high (M : ArithModel) {cl high : Float64Val} {B : ℝ} (B0 : 0 ≤ B) (B2 : B ≤ Real.pi / 2)
    (clf : cl.IsFin) (cle : |cl.val - B| ≤ 9 / 10 ^ 14)
    (hhigh : high ∈ numpy_min ![M.add_rn (M.mul_rn cl (M.add_rn float64One (lit M (1 / 10 ^ 13))))
      (lit M (1 / 10 ^ 13)), M.add_rn (M.div_rn (lit M Real.pi) (lit M 2)) (lit M (1 / 10 ^ 12))]) :
    high.IsFin ∧ B ≤ high.val ∧ high.val ≤ B + 35 / 10 ^ 14 := by
  have u0 := u_pos
  have us := u_small
  have u16 : u ≤ 12 / 10 ^ 17 := by rw [two_u_nat]; norm_num
  obtain ⟨ef, ev, ⟨εlo, εhi⟩, k1f, k1v, k2f, k2v, k1r', k2r'⟩ := cell_factors M
  set ε := M.rn (1 / 10 ^ 13) with hε
  have k1r := abs_le.1 k1r'
  have k2r := abs_le.1 k2r'
  have ε0 : 0 ≤ ε := by
    have : (0 : ℝ) ≤ 1 / 10 ^ 13 - 1 / 10 ^ 28 := by norm_num
    linarith
  set k1 := M.rn (1 - ε) with hk1
  set k2 := M.rn (1 + ε) with hk2
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  have Bu : B ≤ 1.5708 := by norm_num at pi4 ⊢; linarith
  have kk2 : |k2 - 1| ≤ 2 / 10 ^ 13 := by
    rw [abs_le]; norm_num at εlo εhi u16 ⊢; constructor <;> linarith [k2r.1, k2r.2]
  obtain ⟨c2, r2', d2⟩ := cell_step M B0 Bu cle kk2
  obtain ⟨pf, pv⟩ := mul_ok M clf k2f (by rw [k2v]; exact c2.trans (by norm_num))
  rw [k2v] at pv
  set p := M.rn (cl.val * k2) with hp
  have pp := abs_le.1 r2'
  have p2 : |p + ε| ≤ 2 := by
    have c2' := abs_le.1 c2
    have h3 : 3 * u ≤ 1 / 100 := by linarith
    rw [abs_le]; constructor <;> linarith [pp.1, pp.2, c2'.1, c2'.2]
  obtain ⟨qf, qv⟩ := add_ok M pf ef (by rw [pv, ev]; exact p2.trans (by norm_num))
  rw [pv, ev] at qv
  have qr := abs_le.1 (rn_abs_small M p2)
  set q := M.rn (p + ε) with hq
  have qlo : B ≤ q := by
    have cc := abs_le.1 cle
    have dd := abs_le.1 d2
    have BB : 0 ≤ B * (k2 - 1) := by
      refine mul_nonneg B0 ?_
      norm_num at εlo u16 ⊢; linarith [k2r.1]
    norm_num at εlo u16 cc dd ⊢
    linarith [qr.1, pp.1, cc.1, dd.1]
  have qhi : q ≤ B + 35 / 10 ^ 14 := by
    have cc := abs_le.1 cle
    have dd := abs_le.1 d2
    have BB : B * (k2 - 1) ≤ 1.5708 * (1 / 10 ^ 13 + 4 / 10 ^ 16) := by
      have h1 : k2 - 1 ≤ 1 / 10 ^ 13 + 4 / 10 ^ 16 := by
        norm_num at εhi u16 ⊢; linarith [k2r.2]
      have h2 := mul_le_mul_of_nonneg_left h1 B0
      have h3 := mul_le_mul_of_nonneg_right Bu (show (0 : ℝ) ≤ 1 / 10 ^ 13 + 4 / 10 ^ 16 by norm_num)
      linarith
    norm_num at BB εhi u16 cc dd ⊢
    linarith [qr.2, pp.2, cc.2, dd.2]
  -- the cut
  obtain ⟨_, ppv, ppe, pplo, pphi⟩ := pi_stored M
  obtain ⟨pif, _⟩ := pi_stored M
  obtain ⟨tf, tv⟩ := lit_ok M (x := 2) (by norm_num)
  have rn2 : M.rn 2 = 2 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
    simpa using h
  rw [rn2] at tv
  set π' := M.rn Real.pi with hπ
  obtain ⟨hf1, hv1⟩ := div_ok M pif tf (by rw [tv]; norm_num) (by
    rw [ppv, tv, abs_of_nonneg (by linarith)]; linarith [show (2 : ℝ) ≤ 2 ^ 100 by norm_num])
  rw [ppv, tv] at hv1
  have halfd : IsFloat64Unbounded (π' / 2) := by
    obtain ⟨mm', ex, hmm, hex, h⟩ := M.rn_mem Real.pi
    rw [← hπ] at h
    have : -1073 ≤ ex := by
      by_contra c
      have c' : ex ≤ -1074 := by omega
      have p1 : (2 : ℝ) ^ ex ≤ 2 ^ (-1074 : ℤ) := zpow_le_zpow_right₀ one_le_two c'
      have n1 : (mm' : ℝ) ≤ 2 ^ 53 := by
        have : mm' ≤ 2 ^ 53 := (le_abs_self mm').trans (hmm.trans (by norm_num))
        exact_mod_cast this
      have : π' ≤ 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
        rw [h]; exact mul_le_mul n1 p1 (zpow_nonneg zero_le_two _) (by positivity)
      have : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) ≤ 1 := by
        rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_cast, ← zpow_add₀ two_ne_zero]
        exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
      linarith
    refine ⟨mm', ex - 1, hmm, by omega, ?_⟩
    rw [h, zpow_sub_one₀ two_ne_zero]; ring
  rw [rn_of_unbounded M halfd] at hv1
  obtain ⟨wf', wv'⟩ := lit_ok M (x := 1 / 10 ^ 12) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have wr := abs_le.1 (rn_rel_err_pos M (small_le_etaBound (x := 1 / 10 ^ 12) (by norm_num)))
  set w := M.rn (1 / 10 ^ 12) with hw
  have uw : u * (1 / 10 ^ 12) ≤ 1 / 10 ^ 27 := by rw [two_u_nat]; norm_num
  have wlo : 1 / 10 ^ 12 - 1 / 10 ^ 27 ≤ w := by linarith [wr.1]
  have whi : w ≤ 1 / 10 ^ 12 + 1 / 10 ^ 27 := by linarith [wr.2]
  have πb := abs_le.1 ppe
  have sum2 : |π' / 2 + w| ≤ 2 + 1 / 10 := by
    have w0 : 0 ≤ w := le_trans (by norm_num) wlo
    have w1 : w ≤ 1 / 100 := whi.trans (by norm_num)
    rw [abs_of_nonneg (by linarith)]
    have := πb.2
    norm_num at pi4; linarith
  obtain ⟨Pf, Pv⟩ := add_ok M hf1 wf' (by rw [hv1, wv']; exact sum2.trans (by norm_num))
  rw [hv1, wv'] at Pv
  have Plo : Real.pi / 2 ≤ M.rn (π' / 2 + w) := by
    have h := abs_le.1 (abs_rn_sub_le M (π' / 2 + w))
    have h1 : u * |π' / 2 + w| ≤ u * 3 := mul_le_mul_of_nonneg_left (sum2.trans (by norm_num)) u0.le
    have h2 : etaMin ≤ u := by
      unfold etaMin; rw [u_eq]
      exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
    have h3 : 6 * u ≤ 1 / 10 ^ 13 := by rw [two_u_nat]; norm_num
    norm_num at h3 wlo
    linarith [h.1, πb.1]
  have highv : high.IsFin ∧ B ≤ high.val ∧ high.val ≤ q := by
    obtain ⟨⟨i, hi⟩, hmn⟩ := hhigh
    set Q := M.add_rn (M.mul_rn cl (M.add_rn float64One (lit M (1 / 10 ^ 13)))) (lit M (1 / 10 ^ 13)) with hQ
    set P := M.add_rn (M.div_rn (lit M Real.pi) (lit M 2)) (lit M (1 / 10 ^ 12)) with hP
    have Qf : Q.IsFin := qf
    have Qv : Q.val = q := qv
    have PPf : P.IsFin := Pf
    have PPv : P.val = M.rn (π' / 2 + w) := Pv
    have cases' : high = Q ∨ high = P := by
      rw [hi]; fin_cases i
      exacts [Or.inl rfl, Or.inr rfl]
    have hf : high.IsFin := by
      rcases cases' with e | e <;> rw [e] <;> assumption
    have nn : high ≠ .nan := by
      intro h; rw [h] at hf; exact hf
    rcases hmn with h | h
    · exact absurd h nn
    have h0 : high.le Q := h 0
    obtain ⟨v, hv, eh⟩ := exists_finite_of_isFin hf
    obtain ⟨z, hz, eQ⟩ := exists_finite_of_isFin Qf
    rw [eh, eQ] at h0
    have h0' : v ≤ z := h0
    have zq : z = q := by rw [← Qv, eQ]; rfl
    have hvv : high.val = v := by rw [eh]; rfl
    refine ⟨hf, ?_, by rw [hvv, ← zq]; exact h0'⟩
    rcases cases' with e | e
    · rw [e, Qv]; exact qlo
    · rw [e, PPv]; exact B2.trans Plo
  exact ⟨highv.1, highv.2.1, highv.2.2.trans qhi⟩

/-- **Contract of the step of `_Cell.__init__`.** `left ≤ right` are finite numbers in `[0, 1]`. Then `ha` and `hb`
are finite, `0 ≤ ha`, `[arccos right, arccos left] ⊂ [ha, hb]`, each end is moved by at most `3.5·10⁻¹³`,
`hb ≤ π/2 + 3.5·10⁻¹³`, `ha = 0` if `right = 1`, and **every** angle `θ ∈ [0, π]` whose cosine lies in
`[left, right]` lies in `[ha, hb]`. -/
theorem _Cell.__init__.contract (M : ArithModel) {left right : Float64Val} (lf : left.IsFin) (rf : right.IsFin)
    (l0 : 0 ≤ left.val) (lr : left.val ≤ right.val) (r1 : right.val ≤ 1) {out : Float64Val × Float64Val}
    (returned : out ∈ _Cell.__init__ M left right) :
    out.1.IsFin ∧ out.2.IsFin ∧ 0 ≤ out.1.val ∧
    out.1.val ≤ Real.arccos right.val ∧ Real.arccos left.val ≤ out.2.val ∧
    Real.arccos right.val - 35 / 10 ^ 14 ≤ out.1.val ∧ out.2.val ≤ Real.arccos left.val + 35 / 10 ^ 14 ∧
    out.2.val ≤ Real.pi / 2 + 35 / 10 ^ 14 ∧ (right.val = 1 → out.1.val = 0) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, left.val ≤ Real.cos θ → Real.cos θ ≤ right.val →
      out.1.val ≤ θ ∧ θ ≤ out.2.val := by
  classical
  have u0 := u_pos
  have us := u_small
  have pi3 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have pi4 : Real.pi < 3.1416 := Real.pi_lt_d4
  rw [_Cell.__init___def] at returned
  obtain ⟨xr, hxr, cr, hcr, low, hlow, cl, hcl, high, hhigh, eo⟩ := returned
  have eo' : out = (if right = float64One then float64Zero else low, high) := eo
  set L := left.val with hL
  set R := right.val with hR
  have L1 : L ≤ 1 := lr.trans r1
  have R0 : 0 ≤ R := l0.trans lr
  -- the minimum with 1
  have exr : xr.IsFin ∧ xr.val = R := by
    obtain ⟨⟨i, hi⟩, hm⟩ := hxr
    have nn : xr ≠ .nan := by
      rw [hi]
      fin_cases i
      · change right ≠ .nan
        intro h; rw [h] at rf; exact rf
      · simp [float64One]
    rcases hm with h | h
    · exact absurd h nn
    have h0 : xr.le right := h 0
    have h1 : xr.le float64One := h 1
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin rf
    have Rv : R = v := by rw [hR, ev]; rfl
    fin_cases i
    · have e : xr = right := hi
      rw [e]; exact ⟨rf, rfl⟩
    · have e : xr = float64One := hi
      rw [e] at h0 ⊢
      refine ⟨one_fin.1, ?_⟩
      rw [ev] at h0
      have : (1 : ℝ) ≤ v := h0
      rw [one_fin.2]; linarith
  have big : ∀ z : ℝ, 0 ≤ Real.arccos z → Real.arccos z ≤ Real.pi → |Real.arccos z| ≤ omegaMax / 2 := by
    intro z a b
    rw [abs_of_nonneg a]
    have h1 : (8 : ℝ) ≤ omegaMax := by
      refine le_trans ?_ big_le_omega
      exact le_big (by norm_num)
    linarith
  obtain ⟨crf, cre⟩ := hcr ⟨exr.1, by rw [exr.2, abs_of_nonneg R0]; exact r1⟩
    (big _ (Real.arccos_nonneg _) (Real.arccos_le_pi _))
  obtain ⟨clf, cle⟩ := hcl ⟨lf, by rw [abs_of_nonneg l0]; exact L1⟩
    (big _ (Real.arccos_nonneg _) (Real.arccos_le_pi _))
  rw [zero_mul, zero_add, exr.2] at cre
  rw [zero_mul, zero_add] at cle
  set A := Real.arccos R with hA
  set B := Real.arccos L with hB
  have A0 : 0 ≤ A := Real.arccos_nonneg _
  have B0 : 0 ≤ B := Real.arccos_nonneg _
  have A2 : A ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 R0
  have B2 : B ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 l0
  have Au : A ≤ 1.5708 := by norm_num; linarith
  have Bu : B ≤ 1.5708 := by norm_num; linarith
  have lowv := cell_low M A0 Au crf cre hlow
  have highv := cell_high M B0 B2 clf cle hhigh
  -- the result
  have h1fin : out.1.IsFin ∧ 0 ≤ out.1.val ∧ out.1.val ≤ A ∧ A - 35 / 10 ^ 14 ≤ out.1.val ∧
      (R = 1 → out.1.val = 0) := by
    rw [eo']
    change (if right = float64One then float64Zero else low).IsFin ∧ _
    by_cases h : right = float64One
    · have R1 : R = 1 := by rw [hR, h]; exact one_fin.2
      have A00 : A = 0 := by rw [hA, R1, Real.arccos_one]
      simp only [if_pos h]
      have z : float64Zero.val = 0 := rfl
      refine ⟨trivial, by rw [z], by rw [z]; exact A0, by rw [z, A00]; norm_num, fun _ => z⟩
    · have R1 : R ≠ 1 := by
        intro c
        obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin rf
        have v1 : v = 1 := by rw [← c, hR, ev]; rfl
        apply h
        rw [ev]; subst v1; rfl
      simp only [if_neg h]
      exact ⟨lowv.1, lowv.2.1, lowv.2.2.1, lowv.2.2.2, fun c => absurd c R1⟩
  have e2 : out.2 = high := by rw [eo']
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1fin
  obtain ⟨b1, b2, b4⟩ := highv
  rw [e2]
  refine ⟨a1, b1, a2, a3, b2, a4, b4, by linarith, a5, fun θ hθ cl1 cl2 => ?_⟩
  have e : Real.arccos (Real.cos θ) = θ := Real.arccos_cos hθ.1 hθ.2
  have m1 : A ≤ θ := by
    rw [← e, hA]; exact Real.arccos_le_arccos cl2
  have m2 : θ ≤ B := by
    rw [← e, hB]; exact Real.arccos_le_arccos cl1
  exact ⟨a3.trans m1, m2.trans b2⟩

/-- There is a result. -/
theorem _Cell.__init__.exists_result (M : ArithModel) (left right : Float64Val) :
    ∃ out, out ∈ _Cell.__init__ M left right := by
  rw [_Cell.__init___def]
  have he : (2 : ℝ) * u ≤ 9 / 10 ^ 14 := by rw [two_u_nat]; norm_num
  have ac : ∀ (ok : Prop) (z : ℝ), ∃ f, f ∈ Lib.approx ok 0 (9 / 10 ^ 14) (Real.arccos z) := by
    intro ok z
    obtain ⟨M'⟩ := arith_exists
    refine ⟨lit M' (Real.arccos z), fun _ _ => ?_⟩
    have a0 := Real.arccos_nonneg z
    have a4 : Real.arccos z ≤ 4 := (Real.arccos_le_pi z).trans Real.pi_le_four
    obtain ⟨f, v⟩ := lit_ok M' (x := Real.arccos z) (by
      rw [abs_of_nonneg a0]; exact a4.trans (by norm_num))
    refine ⟨f, ?_⟩
    rw [v, zero_mul, zero_add]
    have h := abs_rn_sub_le M' (Real.arccos z)
    rw [abs_of_nonneg a0] at h
    have h1 : u * Real.arccos z ≤ u * 4 := mul_le_mul_of_nonneg_left a4 u_nonneg
    have h2 : etaMin ≤ u := by
      unfold etaMin; rw [u_eq]
      exact (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1074 : ℤ) ≤ -53)).trans (le_of_eq (by norm_num))
    have h3 : 5 * u ≤ 9 / 10 ^ 14 := by rw [two_u_nat]; norm_num
    linarith [u_nonneg, etaMin_nonneg]
  exact Prog.exists_bind (exists_numpy_min (by norm_num) _) fun _ _ => Prog.exists_bind (ac _ _) fun _ _ =>
    Prog.exists_bind (Assume.torch.exists_maximum _ _) fun _ _ => Prog.exists_bind (ac _ _) fun _ _ =>
    Prog.exists_bind (exists_numpy_min (by norm_num) _) fun _ _ => Prog.exists_pure _

/-! ### `t_bounds` and `theta_bounds`, lines 91-171: the calls -/

/-- `ELLIPSES`, the seven numbers of the text; the program holds the nearest doubles. -/
noncomputable def ellipses : Fin 7 → ℝ := ![135 / 100, 17 / 10, 23 / 10, 32 / 10, 5, 8, 14]

/-- The factor `_WIDEN`: one plus `10⁻⁹` in double arithmetic. -/
noncomputable def widen (M : ArithModel) : Float64Val := M.add_rn float64One (lit M (1 / 10 ^ 9))

/-- One part of the quotient of a complex array by a real number. NumPy forms `1/d` and then a product (two
roundings; Python's own quotient rounds once): relative error at most `4 u`, and `η` near 0 (`Assumptions.md`, section
8, L7). Nothing is claimed outside `2^-1000 ≤ |d| ≤ 2^1000`, nor for a quotient above `2^100`: for `d = ±∞` NumPy
gives 0, and for a very small `d` the number `1/d` overflows. -/
noncomputable def numpy_div (x y : Float64Val) : Prog Float64Val := Prog.any fun f =>
  x.IsFin → y.IsFin → 1 / 2 ^ 1000 ≤ |y.val| → |y.val| ≤ 2 ^ 1000 → |x.val / y.val| ≤ 2 ^ 100 →
    f.IsFin ∧ |f.val - x.val / y.val| ≤ 4 * u * |x.val / y.val| + etaMin

/-- A complex number divided by a real one, part by part. Nothing is claimed if a part is not finite: NumPy's method
takes each part of the quotient from both parts. -/
noncomputable def numpy_cdiv (z : ComplexF) (d : Float64Val) : Prog ComplexF := Prog.any fun c =>
  z.IsFin → c.1 ∈ numpy_div z.1 d ∧ c.2 ∈ numpy_div z.2 d

open Classical in
/-- `1 / g`: `+∞` at 0 (the quotient of IEEE 754 by `+0`; the model keeps no sign of zero). -/
noncomputable def inverse (M : ArithModel) (g : Float64Val) : Float64Val :=
  if g.IsFin ∧ g.val = 0 then .posInf else M.div_rn float64One g

/-- `centre + spread * arc`: a real number times a complex one rounds each part once (L7), and a real number is added
to the real part only. -/
noncomputable def arc_point (M : ArithModel) (g σ : Float64Val) (w : ComplexF) : ComplexF :=
  (M.add_rn g (M.mul_rn σ w.1), M.mul_rn σ w.2)

/-- The modulus as `t_bounds` and `theta_bounds` need it: `numpy_abs`, and a modulus below `10⁻¹⁵⁰` gives at most
`2·10⁻¹⁵⁰`. This follows from `Assumptions.md`, section 8, L7 (`≤ 3.25 u`, and an absolute error `≤ 2 η` below
`2⁻¹⁰²²`). -/
noncomputable def numpy_abs_small (z : ComplexF) : Prog Float64Val := Prog.any fun r => r ∈ numpy_abs z ∧
  (r.IsFin → ‖ComplexF.val z‖ < 1 / 10 ^ 150 → r.val ≤ 2 / 10 ^ 150)

/-- `bernstein_radius`, lines 80-82, with that modulus. Its results are results of `bernstein_radius`. -/
noncomputable irreducible_def bernstein_radius_small (M : ArithModel) (centre : ComplexF) (radius : Float64Val) :
    Prog Float64Val := do
  let m1 ← numpy_abs_small (M.sub_rn centre.1 float64One, centre.2)
  let m2 ← numpy_abs_small (M.add_rn centre.1 float64One, centre.2)
  let half := M.add_rn (M.div_rn (M.add_rn m1 m2) (lit M 2)) radius
  let h ← Assume.torch.maximum (_up M half) float64One
  pure (_up M (M.add_rn h (M.sqrt_rn (M.sub_rn (M.mul_rn h h) float64One))))

private lemma bernstein_small_sub (M : ArithModel) {c : ComplexF} {r out : Float64Val}
    (h : out ∈ bernstein_radius_small M c r) : out ∈ bernstein_radius M c r := by
  rw [bernstein_radius_small_def] at h
  obtain ⟨m1, h1, m2, h2, w, hw, eo⟩ := h
  rw [bernstein_radius_def]
  exact ⟨m1, h1.1, m2, h2.1, w, hw, eo⟩

/-- The six numbers of `t_bounds` for one sub-cell (and one ellipse). -/
structure RadialRow where
  ellR : Float64Val
  t_up : Float64Val
  s_up : Float64Val
  t_inv : Float64Val
  s_inv : Float64Val
  d_inv : Float64Val

open Classical in
/-- `t_bounds`, lines 107-126, for one ellipse `ρ` and one sub-cell. `g`, `σ` are `centre`, `spread`; `mid`, `half` are
`mid_cell`, `half_cell`; `(pre, pim)` is `pole`. -/
noncomputable irreducible_def t_bounds.row (M : ArithModel) (g σ mid half c2 pre pim ρ : Float64Val) :
    Prog RadialRow := do
  let arc ← ellipse_arcs M ρ 32
  let T : Fin 32 → ComplexF := fun k => arc_point M g σ (arc.1 k)
  let R := M.mul_rn σ arc.2
  let total := M.add_rn ρ (M.div_rn float64One ρ)
  let A := M.mul_rn (M.div_rn total (lit M 2)) (widen M)
  let zre ← numpy_div (M.sub_rn pre g) σ
  let zim ← numpy_div pim σ
  let modT ← Prog.each fun k => numpy_abs_small (T k)
  let mod1T ← Prog.each fun k => numpy_abs_small (M.sub_rn float64One (T k).1, (T k).2.neg)
  let ell ← Prog.each fun k => do
    let c ← numpy_cdiv (M.sub_rn (T k).1 mid, (T k).2) half
    bernstein_radius_small M c (M.div_rn R half)
  let ellMax ← Assume.torch.max ell
  let tMax ← Assume.torch.max fun k => M.add_rn (modT k) R
  let sMax ← Assume.torch.max fun k => M.add_rn (mod1T k) R
  let gT ← _floor_at_zero M fun k => M.sub_rn (modT k) R
  let gS ← _floor_at_zero M fun k => M.sub_rn (mod1T k) R
  let z1 ← numpy_abs_small (M.sub_rn zre float64One, zim)
  let z2 ← numpy_abs_small (M.add_rn zre float64One, zim)
  let m1 ← Prog.each fun k => numpy_abs_small (M.sub_rn (T k).1 pre, M.sub_rn (T k).2 pim)
  let m2 ← Prog.each fun k => numpy_abs_small (M.sub_rn (T k).1 pre, M.add_rn (T k).2 pim)
  let g1 ← _floor_at_zero M fun k => M.sub_rn (m1 k) R
  let g2 ← _floor_at_zero M fun k => M.sub_rn (m2 k) R
  pure
    { ellR := ellMax
      t_up := _up M tMax
      s_up := _up M sMax
      t_inv := _up M (if Float64Val.lt float64Zero (M.sub_rn g (M.mul_rn σ A)) then inverse M gT else .posInf)
      s_inv := _up M (if Float64Val.lt (M.add_rn g (M.mul_rn σ A)) float64One then inverse M gS else .posInf)
      d_inv := _up M (if Float64Val.lt (M.mul_rn total (widen M)) (M.add_rn z1 z2)
        then inverse M (M.mul_rn (M.mul_rn c2 g1) g2) else .posInf) }

open Classical in
/-- `np.clip(pre, ta, tb)`: exact. -/
noncomputable def clip (x lo hi : Float64Val) : Float64Val :=
  if Float64Val.lt x lo then lo else if Float64Val.lt hi x then hi else x

open Classical in
/-- `t_bounds`, lines 129-136: the same numbers on the interval `[ta, tb]`. -/
noncomputable def t_bounds.interval (M : ArithModel) (ta tb L0 rc pre : Float64Val) : RadialRow :=
  let ts := clip pre ta tb
  let s := M.sub_rn float64One ts
  let least := M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) ts) ts) (M.mul_rn (M.mul_rn rc rc) (M.mul_rn s s))
  { ellR := M.mul_rn float64One (widen M)
    t_up := _up M tb
    s_up := _up M (M.sub_rn float64One ta)
    t_inv := _up M (if Float64Val.lt float64Zero ta then inverse M ta else .posInf)
    s_inv := _up M (if Float64Val.lt tb float64One then inverse M (M.sub_rn float64One tb) else .posInf)
    d_inv := _up M (inverse M least) }

/-- `t_bounds(ta, tb, t0, t1, L0, rc)`, lines 91-137, for one sub-cell: the table (seven ellipses) and the numbers on
the interval. -/
noncomputable irreducible_def t_bounds (M : ArithModel) (ta tb t0 t1 L0 rc : Float64Val) :
    Prog ((Fin 7 → RadialRow) × RadialRow) := do
  let g := M.div_rn (M.add_rn ta tb) (lit M 2)
  let σ := _up M (M.div_rn (M.sub_rn tb ta) (lit M 2))
  let mid := M.div_rn (M.add_rn t0 t1) (lit M 2)
  let half := M.div_rn (M.sub_rn t1 t0) (lit M 2)
  let c2 := M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc)
  let pre ← numpy_div (M.mul_rn rc rc) c2
  let pim ← numpy_div (M.mul_rn rc L0) c2
  let table ← Prog.each fun j : Fin 7 => t_bounds.row M g σ mid half c2 pre pim (lit M (ellipses j))
  pure (table, t_bounds.interval M ta tb L0 rc pre)

/-! #### `theta_bounds` -/

/-- NumPy's complex sine and cosine (L7: at most `9 u` in each part; `1000 u` is used), for moderate arguments. -/
noncomputable def numpy_cfun (f : ℂ → ℂ) (z : ComplexF) : Prog ComplexF := Prog.any fun s =>
  z.IsFin → |z.1.val| ≤ 2 ^ 5 → |z.2.val| ≤ 2 ^ 5 → ComplexF.IsFin s ∧
    |s.1.val - (f (ComplexF.val z)).re| ≤ 1000 * u * |(f (ComplexF.val z)).re| + etaMin ∧
    |s.2.val - (f (ComplexF.val z)).im| ≤ 1000 * u * |(f (ComplexF.val z)).im| + etaMin

/-- NumPy's real `cosh`, `sin`, `cos` of a double (L7). -/
noncomputable def numpy_real (f : ℝ → ℝ) (y : Float64Val) : Prog Float64Val :=
  Lib.approx (y.IsFin ∧ |y.val| ≤ 2 ^ 10) (1000 * u) etaMin (f y.val)

/-- A sine that is not below 0 is not computed below 0 (`Assumptions.md`, section 8, L7). -/
noncomputable def numpy_sin (y : Float64Val) : Prog Float64Val := Prog.any fun s =>
  s ∈ numpy_real Real.sin y ∧ (0 ≤ Real.sin y.val → 0 ≤ s.val)

/-- The four numbers of `theta_bounds` for one sub-cell (and one ellipse). -/
structure AngularRow where
  ellR : Float64Val
  q_up : Float64Val
  q_inv : Float64Val
  x_up : Float64Val

open Classical in
/-- `theta_bounds`, lines 148-163, for one ellipse and one sub-cell. -/
noncomputable irreducible_def theta_bounds.row (M : ArithModel) (g σ mid half ρ : Float64Val) : Prog AngularRow := do
  let arc ← ellipse_arcs M ρ 32
  let TH : Fin 32 → ComplexF := fun k => arc_point M g σ (arc.1 k)
  let R := M.mul_rn σ arc.2
  let ch ← Prog.each fun k => numpy_real Real.cosh (M.add_rn (TH k).2.abs R)
  let RX : Fin 32 → Float64Val := fun k => _up M (M.mul_rn R (ch k))
  let total := M.add_rn ρ (M.div_rn float64One ρ)
  let A := M.mul_rn (M.div_rn total (lit M 2)) (widen M)
  let sn ← Prog.each fun k => numpy_cfun Complex.sin (TH k)
  let q ← Prog.each fun k => numpy_abs_small (sn k)
  let cs ← Prog.each fun k => numpy_cfun Complex.cos (TH k)
  let ell ← Prog.each fun k => do
    let c ← numpy_cdiv (M.sub_rn (cs k).1 mid, (cs k).2) half
    bernstein_radius_small M c (M.add_rn (M.div_rn (RX k) half) (lit M (1 / 10 ^ 14)))
  let ellMax ← Assume.torch.max ell
  let qMax ← Assume.torch.max fun k => M.add_rn (q k) (RX k)
  let modc ← Prog.each fun k => numpy_abs_small (cs k)
  let xMax ← Assume.torch.max fun k => M.add_rn (modc k) (RX k)
  let gq ← _floor_at_zero M fun k => M.sub_rn (q k) (RX k)
  pure
    { ellR := ellMax
      q_up := _up M qMax
      x_up := _up M xMax
      q_inv := _up M (if Float64Val.lt float64Zero (M.sub_rn g (M.mul_rn σ A)) ∧
          Float64Val.lt (M.add_rn g (M.mul_rn σ A)) (lit M Real.pi) then inverse M gq else .posInf) }

open Classical in
/-- `theta_bounds`, lines 164-169: the numbers on the interval `[ha, hb]`. -/
noncomputable irreducible_def theta_bounds.interval (M : ArithModel) (ha hb : Float64Val) : Prog AngularRow := do
  let half_pi := M.div_rn (lit M Real.pi) (lit M 2)
  let s ← numpy_sin (if Float64Val.lt half_pi hb then half_pi else hb)
  let sa ← numpy_sin ha
  let ca ← numpy_real Real.cos ha
  pure
    { ellR := M.mul_rn float64One (widen M)
      q_up := M.add_rn (_up M s) (lit M (1 / 10 ^ 300))
      q_inv := _up M (if Float64Val.lt float64Zero ha then inverse M sa else .posInf)
      x_up := _up M ca }

/-- `theta_bounds(ha, hb, x0, x1)`, lines 140-171, for one sub-cell. -/
noncomputable irreducible_def theta_bounds (M : ArithModel) (ha hb x0 x1 : Float64Val) :
    Prog ((Fin 7 → AngularRow) × AngularRow) := do
  let g := M.div_rn (M.add_rn ha hb) (lit M 2)
  let σ := _up M (M.div_rn (M.sub_rn hb ha) (lit M 2))
  let mid := M.div_rn (M.add_rn x0 x1) (lit M 2)
  let half := M.div_rn (M.sub_rn x1 x0) (lit M 2)
  let table ← Prog.each fun j : Fin 7 => theta_bounds.row M g σ mid half (lit M (ellipses j))
  let seg ← theta_bounds.interval M ha hb
  pure (table, seg)

/-! ### What the numbers mean -/

/-- A finite double that is at least `x`. -/
def IsUp (v : Float64Val) (x : ℝ) : Prop := v.IsFin ∧ x ≤ v.val

/-- A bound of `1/x` that may be `+∞`: never "not a number", never below 0; if it is finite, `x > 0` and `1/x ≤ v`. -/
def IsInv (v : Float64Val) (x : ℝ) : Prop :=
  NonNegOrInf v ∧ v ≠ .nan ∧ (v.IsFin → 0 < x ∧ 1 / x ≤ v.val)

/-- The ellipse region of a double `ρ`: foci `±1`, sum of the half axes `ρ`. -/
def InEllipse (ρ : ℝ) (z : ℂ) : Prop := ‖z - 1‖ + ‖z + 1‖ ≤ ρ + 1 / ρ

/-- The conclusions of `t_bounds` for the six numbers `e`, at the point `T` and at the point `v` of the mesh cell. -/
structure RadialHolds (L0 rc : ℝ) (e : RadialRow) (T v : ℂ) : Prop where
  t_up : IsUp e.t_up ‖T‖
  s_up : IsUp e.s_up ‖1 - T‖
  t_inv : IsInv e.t_inv ‖T‖
  s_inv : IsInv e.s_inv ‖1 - T‖
  d_inv : IsInv e.d_inv ‖(L0 : ℂ) ^ 2 * T ^ 2 + (rc : ℂ) ^ 2 * (1 - T) ^ 2‖
  ellR : e.ellR.IsFin ∧ ∀ n : ℕ, ‖(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval v‖ ≤ e.ellR.val ^ n

/-- What `t_bounds` needs: the sub-cell `[ta, tb]` lies in the mesh cell `[t0, t1]` of `[0, 1]`, its half width is at
least `1.25·10⁻⁷` (test `:413-415` of the caller), `10 ≤ L₀ ≤ 100`, `10 ≤ r_c ≤ 200`. -/
structure t_bounds.Arguments (ta tb t0 t1 L0 rc : Float64Val) : Prop where
  fin : ta.IsFin ∧ tb.IsFin ∧ t0.IsFin ∧ t1.IsFin ∧ L0.IsFin ∧ rc.IsFin
  t0_nonneg : 0 ≤ t0.val
  lower : t0.val ≤ ta.val
  wide : 125 / 10 ^ 9 ≤ (tb.val - ta.val) / 2
  upper : tb.val ≤ t1.val
  t1_le : t1.val ≤ 1
  L0_range : 10 ≤ L0.val ∧ L0.val ≤ 100
  rc_range : 10 ≤ rc.val ∧ rc.val ≤ 200

/-! ### Rounding -/

private lemma two_spec (M : ArithModel) : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
  obtain ⟨f, v⟩ := lit_ok M (x := 2) (by norm_num)
  have h : M.rn 2 = 2 := by
    have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
    simpa using h
  exact ⟨f, v.trans h⟩

private lemma tiny200 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 10 ^ 60 := by
  rw [show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by rw [zpow_neg, one_div]; norm_cast]
  exact one_div_le_one_div_of_le (by positivity) (by norm_num)

private lemma normal_of {x : ℝ} (h : 1 / 10 ^ 60 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x :=
  le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -200)) (tiny200.trans h)

private lemma rn_two_sided (M : ArithModel) {x : ℝ} (h : 1 / 10 ^ 60 ≤ x) :
    (1 - u) * x ≤ M.rn x ∧ M.rn x ≤ (1 + u) * x := by
  have := abs_le.1 (rn_rel_err_pos M (normal_of h))
  constructor <;> linarith [this.1, this.2]

private lemma rn_above (M : ArithModel) {x : ℝ} (h : 0 ≤ x) : M.rn x ≤ (1 + u) * x + etaMin := by
  have := (abs_le.1 (abs_rn_sub_le_of_nonneg M h)).2
  linarith [etaMin_nonneg]

private lemma etaMin_tiny : etaMin ≤ 1 / 10 ^ 300 := by
  unfold etaMin
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = (1 / 2 ^ 10) ^ 107 * (1 / 2 ^ 4) by
    rw [div_pow, one_pow, ← pow_mul, div_mul_div_comm, one_mul, ← pow_add,
      show (-1074 : ℤ) = -((1074 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]]
  have h1 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 10 ^ 3 := by norm_num
  have h2 := pow_le_pow_left₀ (by positivity) h1 107
  have h3 : ((1 : ℝ) / 10 ^ 3) ^ 107 ≤ 1 / 10 ^ 300 := by
    rw [div_pow, one_pow, ← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h4 : ((1 : ℝ) / 2 ^ 4) ≤ 1 := by norm_num
  calc (1 / 2 ^ 10 : ℝ) ^ 107 * (1 / 2 ^ 4) ≤ (1 / 2 ^ 10) ^ 107 * 1 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ 1 / 10 ^ 300 := by rw [mul_one]; exact h2.trans h3

/-- The half of a double that is not very small is a double. -/
private lemma half_double {y : ℝ} (hy : IsFloat64Unbounded y) (h : 1 / 10 ^ 60 ≤ y) :
    IsFloat64Unbounded (y / 2) := by
  obtain ⟨n, e, hn, _, hx⟩ := hy
  have p : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have e0 : -300 ≤ e := by
    by_contra c
    have c' : e ≤ -301 := by omega
    have n1 : (n : ℝ) ≤ 2 ^ 53 := by
      have : n ≤ 2 ^ 53 := by
        have := (le_abs_self n).trans hn
        omega
      exact_mod_cast this
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-301 : ℤ) := zpow_le_zpow_right₀ one_le_two c'
    have h2 : y ≤ 2 ^ (53 : ℤ) * 2 ^ (-301 : ℤ) := by
      rw [hx]; exact mul_le_mul (by exact_mod_cast n1) h1 p.le (by positivity)
    rw [← zpow_add₀ two_ne_zero] at h2
    have h3 : (2 : ℝ) ^ (53 + -301 : ℤ) < 2 ^ (-200 : ℤ) := zpow_lt_zpow_right₀ one_lt_two (by norm_num)
    exact absurd (h.trans_lt (h2.trans_lt (h3.trans_le tiny200))) (lt_irrefl _)
  refine ⟨n, e - 1, hn, by omega, ?_⟩
  rw [hx, zpow_sub_one₀ two_ne_zero]; ring

private lemma fin_of_bound (M : ArithModel) {x : ℝ} (h : |x| ≤ 2 ^ 300) : |M.rn x| ≤ omegaMax := by
  refine abs_rn_le_omegaMax M (h.trans ?_)
  rw [show (2 : ℝ) ^ 300 = 2 ^ (300 : ℤ) by norm_cast]
  exact two_zpow_le_omegaMax (by norm_num)

private lemma add2 (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ 2 ^ 300) : (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have f := (add_rn_isFin_iff M).2 ⟨ha, hb, fin_of_bound M h⟩
  exact ⟨f, add_rn_val M f⟩

private lemma sub2 (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| ≤ 2 ^ 300) : (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  have f := (sub_rn_isFin_iff M).2 ⟨ha, hb, fin_of_bound M h⟩
  exact ⟨f, sub_rn_val M f⟩

private lemma mul2 (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ 2 ^ 300) : (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have f := (mul_rn_isFin_iff M).2 ⟨ha, hb, fin_of_bound M h⟩
  exact ⟨f, mul_rn_val M f⟩

private lemma big60 : (10 : ℝ) ^ 60 ≤ 2 ^ 300 :=
  (show (10 : ℝ) ^ 60 ≤ 2 ^ 200 by norm_num).trans (pow_le_pow_right₀ one_le_two (by norm_num))

private lemma abs_le300 {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 10 ^ 60) : |x| ≤ 2 ^ 300 := by
  rw [abs_of_nonneg h0]; exact h.trans big60

private lemma abs_le300' {x : ℝ} (h : |x| ≤ 10 ^ 60) : |x| ≤ 2 ^ 300 := h.trans big60

/-- The half of a rounded sum: one rounding in all. -/
private lemma halve (M : ArithModel) {s : Float64Val} {x : ℝ} (sf : s.IsFin) (sv : s.val = M.rn x)
    (x0 : 1 / 10 ^ 50 ≤ x) (x1 : x ≤ 10 ^ 9) :
    (M.div_rn s (lit M 2)).IsFin ∧ |(M.div_rn s (lit M 2)).val - x / 2| ≤ u * (x / 2) := by
  have u0 := u_pos
  have us := u_small
  obtain ⟨tf, tv⟩ := two_spec M
  have x60 : (1 : ℝ) / 10 ^ 60 ≤ x := le_trans (by norm_num) x0
  have r := rn_two_sided M x60
  have s0 : 1 / 10 ^ 60 ≤ s.val := by
    rw [sv]
    refine le_trans ?_ r.1
    have h : (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 * (1 / 10 ^ 50) := by norm_num
    refine h.trans (mul_le_mul (by linarith) x0 (by positivity) (by linarith))
  have s2 : s.val ≤ 2 * 10 ^ 9 := by
    rw [sv]; refine r.2.trans ?_
    exact mul_le_mul (by linarith) x1 (le_trans (by positivity) x60) (by norm_num)
  have dbl : IsFloat64Unbounded (s.val / 2) := half_double (isFloat64Unbounded_val sf) s0
  have s00 : 0 ≤ s.val := le_trans (by positivity) s0
  obtain ⟨f, v⟩ := div_ok M sf tf (by rw [tv]; norm_num)
    (by rw [tv, abs_of_nonneg (by linarith)]; exact le_trans (by linarith : s.val / 2 ≤ 10 ^ 9) (by norm_num))
  refine ⟨f, ?_⟩
  rw [v, tv, rn_of_unbounded M dbl, sv]
  have e := abs_le.1 (rn_rel_err_pos M (normal_of x60))
  rw [abs_le]
  constructor <;> linarith [e.1, e.2]

/-- `_up` of a number that is not very small. -/
private lemma up_spec (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (v0 : 1 / 10 ^ 60 ≤ v.val)
    (v1 : v.val ≤ 10 ^ 50) :
    (_up M v).IsFin ∧ (1 + 9006 * u) * v.val ≤ (_up M v).val ∧ (_up M v).val ≤ (1 + 9010 * u) * v.val := by
  have u0 := u_pos
  have us := u_small
  obtain ⟨cf, cv⟩ := roundUp_val M
  have p : 0 < v.val := lt_of_lt_of_le (by positivity) v0
  have c2 : (roundUp M).val ≤ 2 := by rw [cv]; linarith
  have c0 : 0 ≤ (roundUp M).val := by rw [cv]; linarith
  have prod : v.val * (roundUp M).val ≤ 10 ^ 50 * 2 := mul_le_mul v1 c2 c0 (by positivity)
  obtain ⟨f, e⟩ := mul2 M vf cf (abs_le300 (mul_nonneg p.le c0) (prod.trans (by norm_num)))
  have big : 1 / 10 ^ 60 ≤ v.val * (roundUp M).val :=
    v0.trans (le_mul_of_one_le_right p.le (by rw [cv]; linarith))
  have r := rn_two_sided M big
  refine ⟨f, ?_, ?_⟩
  · have h := (_up.contract M v).2.1 vf p.le f
    have n1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ v.val :=
      le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1021 : ℤ) ≤ -200)) (tiny200.trans v0)
    exact (h.2 n1).1
  · have e' : (_up M v).val = M.rn (v.val * (roundUp M).val) := e
    rw [e']
    refine r.2.trans ?_
    rw [cv]
    have k : (1 + u) * (1 + 9008 * u) ≤ 1 + 9010 * u := by
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      nlinarith
    have := mul_le_mul_of_nonneg_right k p.le
    linarith

/-- `_up` of a finite number `≥ 0` of moderate size is finite and not below it. -/
private lemma up_le (M : ArithModel) {v : Float64Val} (vf : v.IsFin) (v0 : 0 ≤ v.val) (v1 : v.val ≤ 10 ^ 50) :
    (_up M v).IsFin ∧ v.val ≤ (_up M v).val := by
  have u0 := u_pos
  have us := u_small
  obtain ⟨cf, cv⟩ := roundUp_val M
  have c2 : (roundUp M).val ≤ 2 := by rw [cv]; linarith
  have c0 : 0 ≤ (roundUp M).val := by rw [cv]; linarith
  have prod : v.val * (roundUp M).val ≤ 10 ^ 50 * 2 := mul_le_mul v1 c2 c0 (by positivity)
  obtain ⟨f, -⟩ := mul2 M vf cf (abs_le300 (mul_nonneg v0 c0) (prod.trans (by norm_num)))
  have f' : (_up M v).IsFin := f
  exact ⟨f', ((_up.contract M v).2.1 vf v0 f').1⟩

private lemma nni_posInf : NonNegOrInf .posInf := ⟨by simp, fun h => h.elim⟩

private lemma up_posInf (M : ArithModel) : _up M .posInf = .posInf := (_up.contract M .posInf).2.2.1 rfl

private lemma isInv_posInf (M : ArithModel) (x : ℝ) : IsInv (_up M .posInf) x := by
  rw [up_posInf]
  exact ⟨nni_posInf, by simp, fun h => h.elim⟩

/-- **The raised reciprocal.** `s ≥ 0` is a double that is at most `(1 + 1100 u) x`, as far as `s` is not so small that
`1/s` overflows. Then `_up(1/s)` bounds `1/x`. -/
private lemma inv_up (M : ArithModel) {s : Float64Val} {x : ℝ} (sf : s.IsFin) (s0 : 0 ≤ s.val)
    (x1 : x ≤ 10 ^ 40) (sx : (2 : ℝ) ^ (-1025 : ℤ) ≤ s.val → s.val ≤ (1 + 1100 * u) * x) :
    IsInv (_up M (inverse M s)) x := by
  classical
  have u0 := u_pos
  have us := u_small
  by_cases z : s.val = 0
  · have e : inverse M s = .posInf := by unfold inverse; rw [if_pos ⟨sf, z⟩]
    rw [e]; exact isInv_posInf M x
  have sp : 0 < s.val := lt_of_le_of_ne s0 (Ne.symm z)
  have e : inverse M s = M.div_rn float64One s := by
    unfold inverse; rw [if_neg (fun h => z h.2)]
  have ev : M.div_rn float64One s = roundRNVal M.rn M.rn_mem (1 / s.val) := by
    rw [div_rn_finite M one_fin.1 sf z, one_fin.2]
  have q0 : 0 ≤ 1 / s.val := by positivity
  rw [e, ev]
  by_cases f : (roundRNVal M.rn M.rn_mem (1 / s.val)).IsFin
  swap
  · have : roundRNVal M.rn M.rn_mem (1 / s.val) = .posInf := by
      have h1 : ¬ |M.rn (1 / s.val)| ≤ omegaMax := fun h => f ((roundRNVal_isFin_iff M).2 h)
      unfold roundRNVal
      rw [dif_neg h1, if_pos]
      exact div_pos one_pos sp
    rw [this]; exact isInv_posInf M x
  have fv := roundRNVal_val M f
  have fin := (roundRNVal_isFin_iff M).1 f
  have small : (2 : ℝ) ^ (-1025 : ℤ) ≤ s.val := by
    by_contra c
    have h1 : (2 : ℝ) ^ (1025 : ℤ) ≤ 1 / s.val := by
      rw [le_one_div (zpow_pos two_pos _) sp, one_div, ← zpow_neg]
      exact le_of_lt (not_le.1 c)
    have d : IsFloat64Unbounded ((2 : ℝ) ^ (1025 : ℤ)) := isFloat64Unbounded_zpow (by norm_num)
    have h2 := rn_mono M h1
    rw [rn_of_unbounded M d] at h2
    have h3 := omegaMax_lt_two_zpow
    have h4 : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ (1025 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact absurd (h4.trans (h2.trans ((le_abs_self _).trans fin))) (not_le.2 h3)
  have sx' := sx small
  have xp : 0 < x := by
    by_contra c
    have : (1 + 1100 * u) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 c)
    linarith
  have sbig : s.val ≤ 2 * 10 ^ 40 := sx'.trans (mul_le_mul (by linarith) x1 xp.le (by norm_num))
  have q1 : 1 / 10 ^ 41 ≤ 1 / s.val := one_div_le_one_div_of_le sp (sbig.trans (by norm_num))
  have r := rn_two_sided M (x := 1 / s.val) (le_trans (by norm_num) q1)
  set w := roundRNVal M.rn M.rn_mem (1 / s.val) with hw
  have wv : w.val = M.rn (1 / s.val) := fv
  have wlo : 1 / 10 ^ 60 ≤ w.val := by
    rw [wv]
    refine le_trans ?_ r.1
    have h : (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 * (1 / 10 ^ 41) := by norm_num
    exact h.trans (mul_le_mul (by linarith) q1 (by positivity) (by linarith))
  have w0 : 0 ≤ w.val := le_trans (by positivity) wlo
  obtain ⟨cf, cv⟩ := roundUp_val M
  have nn : NonNegOrInf (_up M w) := nonNegOrInf_mul_rn M (nni_of f w0) (nni_of cf (by rw [cv]; linarith))
  have nan : _up M w ≠ .nan := by
    intro h
    have le := _up.le M w f w0
    rw [h] at le
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f
    rw [ey] at le
    exact le
  refine ⟨nn, nan, fun uf => ⟨xp, ?_⟩⟩
  have n1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ w.val :=
    le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1021 : ℤ) ≤ -200)) (tiny200.trans wlo)
  have h := (((_up.contract M w).2.1 f w0 uf).2 n1).1
  refine le_trans ?_ h
  have h1 : (1 + 9006 * u) * ((1 - u) * (1 / s.val)) ≤ (1 + 9006 * u) * w.val :=
    mul_le_mul_of_nonneg_left (wv ▸ r.1) (by linarith)
  refine le_trans ?_ h1
  have k : 1 + 1100 * u ≤ (1 + 9006 * u) * (1 - u) := by
    have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    nlinarith
  have h2 : s.val ≤ (1 + 9006 * u) * (1 - u) * x := sx'.trans (mul_le_mul_of_nonneg_right k xp.le)
  have h3 : (1 + 9006 * u) * ((1 - u) * (1 / s.val)) = (1 + 9006 * u) * (1 - u) / s.val := by ring
  rw [h3, div_le_div_iff₀ xp sp, one_mul]
  exact h2

/-! ### Cells and ellipses -/

private lemma val_le_of_le {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.le b) : a.val ≤ b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact h

private lemma val_lt_of_lt {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.lt b) : a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact h

private lemma zero_fin : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, rfl⟩

private lemma max_spec {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ Assume.torch.max x)
    (xf : ∀ k, (x k).IsFin) : r.IsFin ∧ (∃ i, r = x i) ∧ ∀ k, (x k).val ≤ r.val := by
  obtain ⟨⟨i, e⟩, o⟩ := h
  have rf : r.IsFin := e ▸ xf i
  refine ⟨rf, ⟨i, e⟩, fun k => ?_⟩
  rcases o with o | o
  · rw [o] at rf; exact rf.elim
  · exact val_le_of_le (xf k) rf (o k)

private lemma mod_spec {z : ComplexF} {f : Float64Val} (h : f ∈ numpy_abs_small z) (zf : z.IsFin) (zb : ‖z.val‖ ≤ 2 ^ 100) :
    f.IsFin ∧ 0 ≤ f.val ∧ (1 - 1000 * u) * ‖z.val‖ - 1 / 10 ^ 150 ≤ f.val ∧
      f.val ≤ (1 + 1000 * u) * ‖z.val‖ + 2 / 10 ^ 150 := by
  have u0 := u_pos
  have us := u_small
  have n0 := norm_nonneg (ComplexF.val z)
  have ff := h.1.2.2 zf zb
  have f0 := h.1.1.2 ff
  have t : (0 : ℝ) ≤ 1 / 10 ^ 150 := by positivity
  have p : 0 ≤ 1000 * u * ‖z.val‖ := mul_nonneg (by linarith) n0
  refine ⟨ff, f0, ?_⟩
  by_cases big : 1 / 10 ^ 150 ≤ ‖z.val‖
  · have a := abs_le.1 ((h.1.2.1 ff).2 big)
    have e : (2 : ℝ) / 10 ^ 150 = 1 / 10 ^ 150 + 1 / 10 ^ 150 := by ring
    constructor <;> linarith [a.1, a.2]
  · have s := h.2 ff (not_le.1 big)
    have small := not_le.1 big
    have e : (1 - 1000 * u) * ‖z.val‖ ≤ ‖z.val‖ := mul_le_of_le_one_left n0 (by linarith)
    constructor
    · linarith
    · have : 0 ≤ (1 + 1000 * u) * ‖z.val‖ := mul_nonneg (by linarith) n0
      linarith

/-- `mid` and `half` of an interval: each within a relative `u`. -/
private lemma mid_half (M : ArithModel) {lo hi : Float64Val} (lf : lo.IsFin) (hf : hi.IsFin) (l0 : 0 ≤ lo.val)
    (h2 : hi.val ≤ 2) (wide : 1 / 10 ^ 21 ≤ (hi.val - lo.val) / 2) :
    (M.div_rn (M.add_rn lo hi) (lit M 2)).IsFin ∧
      |(M.div_rn (M.add_rn lo hi) (lit M 2)).val - (lo.val + hi.val) / 2| ≤ u * ((lo.val + hi.val) / 2) ∧
      (M.div_rn (M.sub_rn hi lo) (lit M 2)).IsFin ∧
      |(M.div_rn (M.sub_rn hi lo) (lit M 2)).val - (hi.val - lo.val) / 2| ≤ u * ((hi.val - lo.val) / 2) := by
  have sx : |lo.val + hi.val| ≤ 2 ^ 300 := abs_le300 (by linarith) (le_trans (by linarith : lo.val + hi.val ≤ 4) (by norm_num))
  have dx : |hi.val - lo.val| ≤ 2 ^ 300 := abs_le300 (by linarith) (le_trans (by linarith : hi.val - lo.val ≤ 2) (by norm_num))
  obtain ⟨sf, sv⟩ := add2 M lf hf sx
  obtain ⟨df, dv⟩ := sub2 M hf lf dx
  have small : (1 : ℝ) / 10 ^ 50 ≤ 2 / 10 ^ 21 := by norm_num
  have a := halve M sf sv (le_trans small (by linarith)) (le_trans (by linarith : lo.val + hi.val ≤ 4) (by norm_num))
  have b := halve M df dv (le_trans small (by linarith)) (le_trans (by linarith : hi.val - lo.val ≤ 2) (by norm_num))
  exact ⟨a.1, a.2, b.1, b.2⟩

/-- `centre` and `spread` of a sub-cell. -/
private lemma centre_spread (M : ArithModel) {lo hi : Float64Val} (lf : lo.IsFin) (hf : hi.IsFin) (l0 : 0 ≤ lo.val)
    (h2 : hi.val ≤ 2) (wide : 1 / 10 ^ 7 ≤ (hi.val - lo.val) / 2) :
    (M.div_rn (M.add_rn lo hi) (lit M 2)).IsFin ∧
      |(M.div_rn (M.add_rn lo hi) (lit M 2)).val - (lo.val + hi.val) / 2| ≤ u * ((lo.val + hi.val) / 2) ∧
      (_up M (M.div_rn (M.sub_rn hi lo) (lit M 2))).IsFin ∧
      (1 + 9000 * u) * ((hi.val - lo.val) / 2) ≤ (_up M (M.div_rn (M.sub_rn hi lo) (lit M 2))).val ∧
      (_up M (M.div_rn (M.sub_rn hi lo) (lit M 2))).val ≤ (1 + 9012 * u) * ((hi.val - lo.val) / 2) := by
  have u0 := u_pos
  have us := u_small
  obtain ⟨gf, ge, df, de⟩ := mid_half M lf hf l0 h2 (le_trans (by norm_num) wide)
  refine ⟨gf, ge, ?_⟩
  set d := M.div_rn (M.sub_rn hi lo) (lit M 2)
  set h := (hi.val - lo.val) / 2 with hh
  have h0 : 0 ≤ h := le_trans (by positivity) wide
  have d' := abs_le.1 de
  have uh : u * h ≤ 1 / 9000000000000000 * h := mul_le_mul_of_nonneg_right us h0
  have d0 : 1 / 10 ^ 60 ≤ d.val := by
    refine le_trans (show (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 * (1 / 10 ^ 7) by norm_num) ?_
    linarith [d'.1]
  have d1 : d.val ≤ 10 ^ 50 := by
    refine le_trans (show d.val ≤ 2 by linarith [d'.2]) (by norm_num)
  obtain ⟨sf, slo, shi⟩ := up_spec M df d0 d1
  have uu : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  refine ⟨sf, le_trans ?_ slo, shi.trans ?_⟩
  · have k : 1 + 9000 * u ≤ (1 + 9006 * u) * (1 - u) := by nlinarith
    have := mul_le_mul_of_nonneg_right k h0
    have m := mul_le_mul_of_nonneg_left (show (1 - u) * h ≤ d.val by linarith [d'.1])
      (show (0 : ℝ) ≤ 1 + 9006 * u by linarith)
    linarith
  · have k : (1 + 9010 * u) * (1 + u) ≤ 1 + 9012 * u := by nlinarith
    have := mul_le_mul_of_nonneg_right k h0
    have m := mul_le_mul_of_nonneg_left (show d.val ≤ (1 + u) * h by linarith [d'.2])
      (show (0 : ℝ) ≤ 1 + 9010 * u by linarith)
    linarith

/-- The doubles of `ELLIPSES`. -/
private lemma rho_bounds (M : ArithModel) (j : Fin 7) : (lit M (ellipses j)).IsFin ∧
    13 / 10 ≤ (lit M (ellipses j)).val ∧ (lit M (ellipses j)).val ≤ 14 := by
  have u0 := u_pos
  have us := u_small
  have b : 135 / 100 ≤ ellipses j ∧ ellipses j ≤ 14 := by
    fin_cases j <;> constructor <;> norm_num [ellipses]
  obtain ⟨f, v⟩ := lit_ok M (x := ellipses j) (by
    rw [abs_of_nonneg (by linarith [b.1])]; exact b.2.trans (by norm_num))
  have r := rn_two_sided M (x := ellipses j) (le_trans (by norm_num) b.1)
  have d14 : IsFloat64Unbounded (14 : ℝ) := ⟨14, 0, by norm_num, by norm_num, by norm_num⟩
  refine ⟨f, ?_, ?_⟩
  · rw [v]
    refine le_trans ?_ r.1
    have h : (13 : ℝ) / 10 ≤ (1 - 1 / 100) * (135 / 100) := by norm_num
    exact h.trans (mul_le_mul (by linarith) b.1 (by norm_num) (by linarith))
  · rw [v, ← rn_of_unbounded M d14]
    exact rn_mono M b.2

private lemma widen_spec (M : ArithModel) : (widen M).IsFin ∧ 1 + 1 / 10 ^ 9 - 2 * u ≤ (widen M).val ∧
    (widen M).val ≤ 1 + 1 / 10 ^ 8 + 3 * u ∧ 1 ≤ (widen M).val ∧ (widen M).val ≤ 2 := by
  have u0 := u_pos
  have us := u_small
  have widen_def : widen M = M.add_rn float64One (lit M (1 / 10 ^ 9)) := rfl
  rw [widen_def]
  obtain ⟨ef, ev⟩ := lit_ok M (x := 1 / 10 ^ 9) (by rw [abs_of_nonneg (by positivity)]; norm_num)
  have e' := rn_two_sided M (x := 1 / 10 ^ 9) (by norm_num)
  rw [← ev] at e'
  generalize lit M (1 / 10 ^ 9) = E at ef ev e' ⊢
  have e0 : 0 ≤ E.val := le_trans (mul_nonneg (by linarith) (by positivity)) e'.1
  have e1 : E.val ≤ 1 / 10 ^ 8 :=
    e'.2.trans (le_trans (mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith) (by positivity)) (by norm_num))
  obtain ⟨wf, wv⟩ := add2 M one_fin.1 ef (by
    rw [one_fin.2]; exact abs_le300 (by linarith) (le_trans (by linarith : 1 + E.val ≤ 2) (by norm_num)))
  rw [one_fin.2] at wv
  have wr := rn_two_sided M (x := 1 + E.val) (le_trans (by norm_num) (show (1 : ℝ) ≤ 1 + E.val by linarith))
  rw [← wv] at wr
  generalize M.add_rn float64One E = W at wf wv wr ⊢
  have wlo : 1 + 1 / 10 ^ 9 - 2 * u ≤ W.val := by
    refine le_trans ?_ wr.1
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) e'.1) (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h2
    have e2 : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9))
        = 1 + 1 / 10 ^ 9 - u - 2 * u * (1 / 10 ^ 9) + u * u * (1 / 10 ^ 9) := by ring
    have h3 : u * (1 / 10 ^ 9) ≤ u * (1 / 4) := mul_le_mul_of_nonneg_left (by norm_num) u0.le
    have h4 : 0 ≤ u * u * (1 / 10 ^ 9) := mul_nonneg (mul_nonneg u0.le u0.le) (by positivity)
    have h5 : 2 * u * (1 / 10 ^ 9) = 2 * (u * (1 / 10 ^ 9)) := by ring
    rw [e2, h5]
    linarith
  have whi : W.val ≤ 1 + 1 / 10 ^ 8 + 3 * u := by
    refine wr.2.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) e1) (show (0 : ℝ) ≤ 1 + u by linarith)
    have h3 : u * (1 / 10 ^ 8) ≤ u * 1 := mul_le_mul_of_nonneg_left (by norm_num) u0.le
    have e2 : (1 + u) * (1 + 1 / 10 ^ 8) = 1 + 1 / 10 ^ 8 + u + u * (1 / 10 ^ 8) := by ring
    linarith
  refine ⟨wf, wlo, whi, ?_, ?_⟩
  · have h6 : u ≤ 1 / 10 ^ 12 := le_trans us (by norm_num)
    have h7 : (2 : ℝ) * (1 / 10 ^ 12) ≤ 1 / 10 ^ 9 := by norm_num
    linarith
  · have h8 : (1 : ℝ) / 10 ^ 8 ≤ 1 / 2 := by norm_num
    linarith

private lemma total_spec (M : ArithModel) {ρ : Float64Val} (rf : ρ.IsFin) (r1 : 13 / 10 ≤ ρ.val)
    (r14 : ρ.val ≤ 14) :
    206 / 100 ≤ ρ.val + 1 / ρ.val ∧ ρ.val + 1 / ρ.val ≤ 15 ∧
    (M.add_rn ρ (M.div_rn float64One ρ)).IsFin ∧
    (1 - 2 * u) * (ρ.val + 1 / ρ.val) ≤ (M.add_rn ρ (M.div_rn float64One ρ)).val ∧
    (M.add_rn ρ (M.div_rn float64One ρ)).val ≤ (1 + 3 * u) * (ρ.val + 1 / ρ.val) ∧
    2 ≤ (M.add_rn ρ (M.div_rn float64One ρ)).val ∧ (M.add_rn ρ (M.div_rn float64One ρ)).val ≤ 16 := by
  have u0 := u_pos
  have us := u_small
  have uu : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  have r0 : 0 < ρ.val := by linarith
  have q1 : 1 / ρ.val ≤ 10 / 13 := by
    rw [div_le_iff₀ r0]; linarith
  have q0 : 1 / 14 ≤ 1 / ρ.val := one_div_le_one_div_of_le r0 r14
  have S1 : 206 / 100 ≤ ρ.val + 1 / ρ.val := by
    have h : 206 / 100 * ρ.val ≤ ρ.val * ρ.val + 1 := by nlinarith
    have e : ρ.val + 1 / ρ.val = (ρ.val * ρ.val + 1) / ρ.val := by
      rw [add_div, mul_div_assoc, div_self r0.ne', mul_one]
    rw [e, le_div_iff₀ r0]; exact h
  have S2 : ρ.val + 1 / ρ.val ≤ 15 := by linarith
  have S0 : 0 ≤ ρ.val + 1 / ρ.val := by linarith
  refine ⟨S1, S2, ?_⟩
  obtain ⟨qf, qv⟩ := div_ok M one_fin.1 rf r0.ne' (by
    rw [one_fin.2, abs_of_nonneg (by positivity)]
    exact q1.trans (by norm_num))
  rw [one_fin.2] at qv
  have qr := rn_two_sided M (x := 1 / ρ.val) (le_trans (by norm_num) q0)
  rw [← qv] at qr
  generalize M.div_rn float64One ρ = D at qf qv qr ⊢
  have d0 : 0 ≤ D.val := le_trans (mul_nonneg (by linarith) (by positivity)) qr.1
  have d1 : D.val ≤ 1 := by
    refine qr.2.trans (le_trans (mul_le_mul (show 1 + u ≤ 13 / 10 by linarith) q1 (by positivity) (by norm_num)) ?_)
    norm_num
  obtain ⟨tf, tv⟩ := add2 M rf qf
    (abs_le300 (by linarith) (le_trans (by linarith : ρ.val + D.val ≤ 15) (by norm_num)))
  have sr := rn_two_sided M (x := ρ.val + D.val) (le_trans (by norm_num) (show (1 : ℝ) ≤ ρ.val + D.val by linarith))
  rw [← tv] at sr
  generalize M.add_rn ρ D = T at tf tv sr ⊢
  have tlo : (1 - 2 * u) * (ρ.val + 1 / ρ.val) ≤ T.val := by
    refine le_trans ?_ sr.1
    have h1 : (1 - u) * (ρ.val + 1 / ρ.val) ≤ ρ.val + D.val := by
      have e1 : (1 - u) * (ρ.val + 1 / ρ.val) = (1 - u) * ρ.val + (1 - u) * (1 / ρ.val) := by ring
      have : (1 - u) * ρ.val ≤ ρ.val := mul_le_of_le_one_left r0.le (by linarith)
      linarith [qr.1]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - u by linarith)
    have k : 1 - 2 * u ≤ (1 - u) * (1 - u) := by nlinarith [mul_nonneg u0.le u0.le]
    have h3 := mul_le_mul_of_nonneg_right k S0
    rw [mul_assoc] at h3
    exact h3.trans h2
  have thi : T.val ≤ (1 + 3 * u) * (ρ.val + 1 / ρ.val) := by
    refine sr.2.trans ?_
    have h1 : ρ.val + D.val ≤ (1 + u) * (ρ.val + 1 / ρ.val) := by
      have e1 : (1 + u) * (ρ.val + 1 / ρ.val) = (1 + u) * ρ.val + (1 + u) * (1 / ρ.val) := by ring
      have : ρ.val ≤ (1 + u) * ρ.val := le_mul_of_one_le_left r0.le (by linarith)
      linarith [qr.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
    have k : (1 + u) * (1 + u) ≤ 1 + 3 * u := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right k S0
    rw [mul_assoc] at h3
    exact h2.trans h3
  refine ⟨tf, tlo, thi, ?_, ?_⟩
  · have : 2 ≤ (1 - 2 * u) * (206 / 100) := by linarith
    exact this.trans (le_trans (mul_le_mul_of_nonneg_left S1 (by linarith)) tlo)
  · refine thi.trans (le_trans (mul_le_mul (show 1 + 3 * u ≤ 16 / 15 by linarith) S2 S0 (by norm_num)) ?_)
    norm_num

private lemma widen_key : 1 + 999 / 10 ^ 12 ≤ (1 - 4 * u) * (1 + 1 / 10 ^ 9 - 2 * u) := by
  have u0 := u_pos
  have h1 : u ≤ 1 / 10 ^ 14 := le_trans u_small (by norm_num)
  have e1 : (1 - 4 * u) * (1 + 1 / 10 ^ 9 - 2 * u)
      = 1 + 1 / 10 ^ 9 - 6 * u - u * (4 / 10 ^ 9) + 8 * (u * u) := by ring
  have h2 : u * (4 / 10 ^ 9) ≤ u * 1 := mul_le_mul_of_nonneg_left (by norm_num) u0.le
  have h3 : (1 : ℝ) + 999 / 10 ^ 12 ≤ 1 + 1 / 10 ^ 9 - 7 / 10 ^ 14 := by norm_num
  have h4 : (7 : ℝ) / 10 ^ 14 = 7 * (1 / 10 ^ 14) := by ring
  have h5 := mul_nonneg u0.le u0.le
  rw [e1]
  linarith

/-- `rho + 1/rho`, `A` and `rho_sum * _WIDEN`. -/
private lemma ellipse_numbers (M : ArithModel) {ρ : Float64Val} (rf : ρ.IsFin) (r1 : 13 / 10 ≤ ρ.val)
    (r14 : ρ.val ≤ 14) :
    103 / 100 ≤ (ρ.val + 1 / ρ.val) / 2 ∧ (ρ.val + 1 / ρ.val) / 2 ≤ 8 ∧
    (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)).IsFin ∧
    (1 + 999 / 10 ^ 12) * ((ρ.val + 1 / ρ.val) / 2)
      ≤ (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)).val ∧
    (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)).val
      ≤ 2 * ((ρ.val + 1 / ρ.val) / 2) ∧
    (M.mul_rn (M.add_rn ρ (M.div_rn float64One ρ)) (widen M)).IsFin ∧
    (1 + 999 / 10 ^ 12) * (2 * ((ρ.val + 1 / ρ.val) / 2))
      ≤ (M.mul_rn (M.add_rn ρ (M.div_rn float64One ρ)) (widen M)).val := by
  have u0 := u_pos
  have us := u_small
  have uu : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  obtain ⟨S1, S2, tf, tlo, thi, t2, t16⟩ := total_spec M rf r1 r14
  obtain ⟨wf, wlo, whi, w1, w2⟩ := widen_spec M
  have key := widen_key
  generalize widen M = W at wf wlo whi w1 w2 ⊢
  generalize M.add_rn ρ (M.div_rn float64One ρ) = T at tf tlo thi t2 t16 ⊢
  generalize ρ.val + 1 / ρ.val = S at S1 S2 tlo thi ⊢
  have S0 : 0 ≤ S := by linarith
  have a0 : 0 ≤ S / 2 := by linarith
  have w0 : 0 ≤ W.val := by linarith
  obtain ⟨lf, lv⟩ := two_spec M
  obtain ⟨hf, hv⟩ := div_ok M tf lf (by rw [lv]; norm_num) (by
    rw [lv, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith : T.val / 2 ≤ 8) (by norm_num))
  rw [lv] at hv
  have hr := rn_two_sided M (x := T.val / 2) (le_trans (by norm_num) (show (1 : ℝ) ≤ T.val / 2 by linarith))
  rw [← hv] at hr
  generalize M.div_rn T (lit M 2) = H at hf hv hr ⊢
  have hlo : (1 - 3 * u) * (S / 2) ≤ H.val := by
    refine le_trans ?_ hr.1
    have h2 := mul_le_mul_of_nonneg_left tlo (show (0 : ℝ) ≤ 1 - u by linarith)
    have k : 1 - 3 * u ≤ (1 - u) * (1 - 2 * u) := by nlinarith [mul_nonneg u0.le u0.le]
    have h3 := mul_le_mul_of_nonneg_right k S0
    have e : (1 - u) * (1 - 2 * u) * S = (1 - u) * ((1 - 2 * u) * S) := by ring
    linarith
  have hup : H.val ≤ 9 := by
    refine hr.2.trans (le_trans (mul_le_mul (show 1 + u ≤ 9 / 8 by linarith) (show T.val / 2 ≤ 8 by linarith)
      (by linarith) (by norm_num)) (by norm_num))
  have hup' : H.val ≤ (1 + 5 * u) * (S / 2) := by
    refine hr.2.trans ?_
    have h2 := mul_le_mul_of_nonneg_left thi (show (0 : ℝ) ≤ 1 + u by linarith)
    have k : (1 + u) * (1 + 3 * u) ≤ 1 + 5 * u := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right k S0
    have e : (1 + u) * (1 + 3 * u) * S = (1 + u) * ((1 + 3 * u) * S) := by ring
    linarith
  have h0 : 1 ≤ H.val := by
    have : 1 ≤ (1 - 3 * u) * (206 / 100 / 2) := by linarith
    exact this.trans (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hlo)
  obtain ⟨Af, Av⟩ := mul2 M hf wf (abs_le300 (mul_nonneg (by linarith) w0)
    (le_trans (mul_le_mul hup w2 w0 (by norm_num)) (by norm_num)))
  have Ar := rn_two_sided M (x := H.val * W.val) (le_trans (by norm_num) (one_le_mul_of_one_le_of_one_le h0 w1))
  rw [← Av] at Ar
  obtain ⟨Tf, Tv⟩ := mul2 M tf wf (abs_le300 (mul_nonneg (by linarith) w0)
    (le_trans (mul_le_mul t16 w2 w0 (by norm_num)) (by norm_num)))
  have Tr := rn_two_sided M (x := T.val * W.val) (le_trans (by norm_num)
    (one_le_mul_of_one_le_of_one_le (le_trans one_le_two t2) w1))
  rw [← Tv] at Tr
  generalize M.mul_rn H W = A at Af Av Ar ⊢
  generalize M.mul_rn T W = B at Tf Tv Tr ⊢
  have p9 : (0 : ℝ) ≤ 1 + 1 / 10 ^ 9 - 2 * u := by
    have h9 : (0 : ℝ) ≤ 1 / 10 ^ 9 := by positivity
    linarith
  refine ⟨by linarith, by linarith, Af, ?_, ?_, Tf, ?_⟩
  · refine le_trans ?_ Ar.1
    have h1 : (1 - u) * ((1 - 3 * u) * (S / 2) * W.val) ≤ (1 - u) * (H.val * W.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo w0) (by linarith)
    refine le_trans ?_ h1
    have k : 1 - 4 * u ≤ (1 - u) * (1 - 3 * u) := by nlinarith [mul_nonneg u0.le u0.le]
    have h2 : (1 + 999 / 10 ^ 12) ≤ (1 - u) * (1 - 3 * u) * W.val :=
      key.trans (mul_le_mul k wlo p9 (mul_nonneg (by linarith) (by linarith)))
    have h3 := mul_le_mul_of_nonneg_right h2 a0
    have e : (1 - u) * (1 - 3 * u) * W.val * (S / 2) = (1 - u) * ((1 - 3 * u) * (S / 2) * W.val) := by ring
    linarith
  · refine Ar.2.trans ?_
    have h1 : H.val * W.val ≤ (1 + 5 * u) * (S / 2) * (1 + 1 / 10 ^ 8 + 3 * u) :=
      mul_le_mul hup' whi w0 (mul_nonneg (by linarith) a0)
    have k : (1 + u) * ((1 + 5 * u) * (1 + 1 / 10 ^ 8 + 3 * u)) ≤ 2 := by
      have h2 : u ≤ 1 / 100 := by linarith
      have h3 : (1 : ℝ) / 10 ^ 8 ≤ 1 / 100 := by norm_num
      have h9 : (0 : ℝ) ≤ 1 / 10 ^ 8 := by positivity
      have h4 : (1 + 5 * u) * (1 + 1 / 10 ^ 8 + 3 * u) ≤ (105 / 100) * (105 / 100) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      exact le_trans (mul_le_mul (show 1 + u ≤ 101 / 100 by linarith) h4
        (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right k a0
    have h6 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + u by linarith)
    have e : (1 + u) * ((1 + 5 * u) * (1 + 1 / 10 ^ 8 + 3 * u)) * (S / 2)
        = (1 + u) * ((1 + 5 * u) * (S / 2) * (1 + 1 / 10 ^ 8 + 3 * u)) := by ring
    linarith
  · refine le_trans ?_ Tr.1
    have h1 : (1 - u) * ((1 - 2 * u) * S * W.val) ≤ (1 - u) * (T.val * W.val) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tlo w0) (by linarith)
    refine le_trans ?_ h1
    have k : 1 - 4 * u ≤ (1 - u) * (1 - 2 * u) := by nlinarith [mul_nonneg u0.le u0.le]
    have h2 : (1 + 999 / 10 ^ 12) ≤ (1 - u) * (1 - 2 * u) * W.val :=
      key.trans (mul_le_mul k wlo p9 (mul_nonneg (by linarith) (by linarith)))
    have h3 := mul_le_mul_of_nonneg_right h2 S0
    have e : (1 - u) * (1 - 2 * u) * W.val * S = (1 - u) * ((1 - 2 * u) * S * W.val) := by ring
    have e1 : (1 + 999 / 10 ^ 12) * (2 * (S / 2)) = (1 + 999 / 10 ^ 12) * S := by ring
    linarith

/-- One of the points `centre + spread * arc_c[k]`: finite, of moderate size, within `40 u` of its exact value. -/
private lemma point_spec (M : ArithModel) {g σ : Float64Val} {Z : ComplexF} (gf : g.IsFin) (gb : |g.val| ≤ 21 / 10)
    (sf : σ.IsFin) (s0 : 0 ≤ σ.val) (s1 : σ.val ≤ 101 / 100) (Zf : Z.IsFin) (zr : |Z.1.val| ≤ 81 / 10)
    (zi : |Z.2.val| ≤ 81 / 10) :
    (arc_point M g σ Z).IsFin ∧ |(arc_point M g σ Z).1.val| ≤ 20 ∧ |(arc_point M g σ Z).2.val| ≤ 10 ∧
    ‖(g.val : ℂ) + (σ.val : ℂ) * Z.val - (arc_point M g σ Z).val‖ ≤ 40 * u := by
  have u0 := u_pos
  have us := u_small
  have ηu : etaMin ≤ u / 10 := by
    have h1 := etaMin_tiny
    have h2 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 30 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 : (1 : ℝ) / 10 ^ 30 ≤ u / 10 := by rw [two_u_nat]; norm_num
    exact h1.trans (h2.trans h3)
  have pr : |σ.val * Z.1.val| ≤ 82 / 10 := by
    rw [abs_mul, abs_of_nonneg s0]
    exact le_trans (mul_le_mul s1 zr (abs_nonneg _) (by norm_num)) (by norm_num)
  have pim : |σ.val * Z.2.val| ≤ 82 / 10 := by
    rw [abs_mul, abs_of_nonneg s0]
    exact le_trans (mul_le_mul s1 zi (abs_nonneg _) (by norm_num)) (by norm_num)
  obtain ⟨m1f, m1v⟩ := mul2 M sf Zf.1 (abs_le300' (pr.trans (by norm_num)))
  obtain ⟨m2f, m2v⟩ := mul2 M sf Zf.2 (abs_le300' (pim.trans (by norm_num)))
  have e1 : |(M.mul_rn σ Z.1).val - σ.val * Z.1.val| ≤ 9 * u := by
    rw [m1v]
    refine (abs_rn_sub_le M _).trans ?_
    have := mul_le_mul_of_nonneg_left pr u0.le
    linarith
  have e2 : |(M.mul_rn σ Z.2).val - σ.val * Z.2.val| ≤ 9 * u := by
    rw [m2v]
    refine (abs_rn_sub_le M _).trans ?_
    have := mul_le_mul_of_nonneg_left pim u0.le
    linarith
  have val_eq : (arc_point M g σ Z).val
      = ⟨(M.add_rn g (M.mul_rn σ Z.1)).val, (M.mul_rn σ Z.2).val⟩ := rfl
  have exact_eq : (g.val : ℂ) + (σ.val : ℂ) * Z.val = ⟨g.val + σ.val * Z.1.val, σ.val * Z.2.val⟩ := by
    apply Complex.ext <;> simp [ComplexF.val]
  have fin_eq : (arc_point M g σ Z).IsFin
      = ((M.add_rn g (M.mul_rn σ Z.1)).IsFin ∧ (M.mul_rn σ Z.2).IsFin) := rfl
  have e3' : (arc_point M g σ Z).1 = M.add_rn g (M.mul_rn σ Z.1) := rfl
  have e4' : (arc_point M g σ Z).2 = M.mul_rn σ Z.2 := rfl
  rw [fin_eq, val_eq, exact_eq, e3', e4']
  generalize M.mul_rn σ Z.1 = P at m1f e1 ⊢
  generalize M.mul_rn σ Z.2 = Q at m2f e2 ⊢
  have v1 : |P.val| ≤ 83 / 10 := by
    have := abs_sub_abs_le_abs_sub P.val (σ.val * Z.1.val)
    linarith
  have v2 : |Q.val| ≤ 83 / 10 := by
    have := abs_sub_abs_le_abs_sub Q.val (σ.val * Z.2.val)
    linarith
  have gv : |g.val + P.val| ≤ 11 := (abs_add_le _ _).trans (by linarith)
  obtain ⟨af, av⟩ := add2 M gf m1f (abs_le300' (gv.trans (by norm_num)))
  have e3 : |(M.add_rn g P).val - (g.val + P.val)| ≤ 12 * u := by
    rw [av]
    refine (abs_rn_sub_le M _).trans ?_
    have := mul_le_mul_of_nonneg_left gv u0.le
    linarith
  generalize M.add_rn g P = S at af e3 ⊢
  have t1 : |S.val - (g.val + σ.val * Z.1.val)| ≤ 21 * u := by
    have := abs_sub_le S.val (g.val + P.val) (g.val + σ.val * Z.1.val)
    have e4 : g.val + P.val - (g.val + σ.val * Z.1.val) = P.val - σ.val * Z.1.val := by ring
    rw [e4] at this
    linarith
  refine ⟨⟨af, m2f⟩, ?_, by linarith, ?_⟩
  · have := abs_sub_abs_le_abs_sub S.val (g.val + P.val)
    linarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |g.val + σ.val * Z.1.val - S.val| + |σ.val * Z.2.val - Q.val| ≤ 40 * u
    rw [abs_sub_comm, abs_sub_comm (σ.val * Z.2.val)]
    linarith

/-- The arithmetic of the margin: `h` is the half width, `σ` the computed one, `q` the radius of the arcs. -/
private lemma margin {a h q R : ℝ} {σ m gv : ℝ} {P Z T : ℂ} (a1 : 103 / 100 ≤ a) (h0 : 125 / 10 ^ 9 ≤ h)
    (hs : h ≤ σ) (dsh : σ - h ≤ 9012 * u * h) (m0 : 0 ≤ m) (m2 : m ≤ 2) (gm : |gv - m| ≤ u * m)
    (hk : ‖P - Z‖ ≤ q - 49 / 10 ^ 7 * a) (Zn : ‖Z‖ ≤ 17) (n4 : ‖(gv : ℂ) + (σ : ℂ) * Z - T‖ ≤ 40 * u)
    (R_lo : σ * q - u / 2 ≤ R) : ‖(m : ℂ) + (h : ℂ) * P - T‖ ≤ R - 6 / 10 ^ 13 := by
  have u0 := u_pos
  have us := u_small
  have h00 : 0 ≤ h := le_trans (by positivity) h0
  have s0 : 0 ≤ σ := h00.trans hs
  have split : (m : ℂ) + h * P - T
      = ((m - gv : ℝ) : ℂ) + (h : ℂ) * (P - Z) - ((σ - h : ℝ) : ℂ) * Z + ((gv : ℂ) + (σ : ℂ) * Z - T) := by
    push_cast; ring
  have n1 : ‖((m - gv : ℝ) : ℂ)‖ ≤ 2 * u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left m2 u0.le
    linarith
  have n2 : ‖(h : ℂ) * (P - Z)‖ ≤ σ * (q - 49 / 10 ^ 7 * a) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h00]
    exact mul_le_mul hs hk (norm_nonneg _) s0
  have n3 : ‖((σ - h : ℝ) : ℂ) * Z‖ ≤ 160000 * u * σ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 : σ - h ≤ 9012 * u * σ := dsh.trans (mul_le_mul_of_nonneg_left hs (by linarith))
    have h3 := mul_le_mul h2 Zn (norm_nonneg _) (mul_nonneg (by linarith) s0)
    have h4 : 0 ≤ u * σ := mul_nonneg u0.le s0
    linarith
  have total : ‖(m : ℂ) + h * P - T‖ ≤ 2 * u + σ * (q - 49 / 10 ^ 7 * a) + 160000 * u * σ + 40 * u := by
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add ?_ n4)
    refine (norm_sub_le _ _).trans (add_le_add ?_ n3)
    exact (norm_add_le _ _).trans (add_le_add n1 n2)
  refine total.trans ?_
  have big : σ * (50 / 10 ^ 7) ≤ σ * (49 / 10 ^ 7 * a) := by
    refine mul_le_mul_of_nonneg_left ?_ s0
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left a1 (by norm_num))
  have small : 160000 * u * σ ≤ 1 / 10 ^ 9 * σ := by
    refine mul_le_mul_of_nonneg_right ?_ s0
    exact le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
  have s125 : 125 / 10 ^ 9 ≤ σ := h0.trans hs
  have fin : (6 : ℝ) / 10 ^ 13 + 43 * u ≤ σ * (50 / 10 ^ 7 - 1 / 10 ^ 9) := by
    have h2 : (125 : ℝ) / 10 ^ 9 * (50 / 10 ^ 7 - 1 / 10 ^ 9) ≤ σ * (50 / 10 ^ 7 - 1 / 10 ^ 9) :=
      mul_le_mul_of_nonneg_right s125 (by norm_num)
    refine le_trans ?_ h2
    have h3 : u ≤ 2 / 10 ^ 16 := le_trans us (by norm_num)
    have h4 : (6 : ℝ) / 10 ^ 13 + 43 * (2 / 10 ^ 16) ≤ 125 / 10 ^ 9 * (50 / 10 ^ 7 - 1 / 10 ^ 9) := by norm_num
    linarith
  have e1 : σ * (q - 49 / 10 ^ 7 * a) = σ * q - σ * (49 / 10 ^ 7 * a) := by ring
  have e2 : σ * (50 / 10 ^ 7 - 1 / 10 ^ 9) = σ * (50 / 10 ^ 7) - 1 / 10 ^ 9 * σ := by ring
  linarith

/-- The points `centre + spread * arc_c` and the radius `spread * arc_r`: every boundary point of the ellipse of the
sub-cell is within `R - 6·10⁻¹³` of one of the 32 points. -/
private lemma cover (M : ArithModel) {ρ : Float64Val} (rf : ρ.IsFin) (r1 : 13 / 10 ≤ ρ.val) (r14 : ρ.val ≤ 14)
    {arc : (Fin 32 → ComplexF) × Float64Val} (harc : arc ∈ ellipse_arcs M ρ 32)
    {g σ : Float64Val} {m h : ℝ} (gf : g.IsFin) (gm : |g.val - m| ≤ u * m) (m0 : 0 ≤ m) (m2 : m ≤ 2)
    (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1) (sl : (1 + 9000 * u) * h ≤ σ.val)
    (su : σ.val ≤ (1 + 9012 * u) * h) :
    (∀ k, (arc_point M g σ (arc.1 k)).IsFin) ∧ (M.mul_rn σ arc.2).IsFin ∧
    1 / 10 ^ 9 ≤ (M.mul_rn σ arc.2).val ∧ (M.mul_rn σ arc.2).val ≤ 1 / 2 ∧
    (∀ k, |(arc_point M g σ (arc.1 k)).1.val| ≤ 20 ∧ |(arc_point M g σ (arc.1 k)).2.val| ≤ 10) ∧
    (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖((m : ℂ) + h * ellipse.point ((ρ.val + 1 / ρ.val) / 2) φ) - (arc_point M g σ (arc.1 k)).val‖
        ≤ (M.mul_rn σ arc.2).val - 6 / 10 ^ 13) := by
  have u0 := u_pos
  have us := u_small
  have r0 : 0 < ρ.val := by linarith
  have c := ellipse_arcs.contract M rf (le_trans (by norm_num) r1) r14 harc
  obtain ⟨Zf, qf, cov, Zb, qlo, qhi⟩ := c
  have an := ellipse_numbers M rf r1 r14
  have a1 := an.1
  have a8 := an.2.1
  have bdef : 0 ≤ (ρ.val - 1 / ρ.val) / 2 ∧
      ((ρ.val + 1 / ρ.val) / 2) ^ 2 - 1 = ((ρ.val - 1 / ρ.val) / 2) ^ 2 := by
    constructor
    · have : 1 / ρ.val ≤ ρ.val :=
        le_trans (show 1 / ρ.val ≤ 1 by rw [div_le_one r0]; linarith) (by linarith : (1 : ℝ) ≤ ρ.val)
      linarith
    · have e : ρ.val * (1 / ρ.val) = 1 := by rw [mul_one_div, div_self r0.ne']
      have e' : ((ρ.val + 1 / ρ.val) / 2) ^ 2 - ((ρ.val - 1 / ρ.val) / 2) ^ 2 = ρ.val * (1 / ρ.val) := by ring
      linarith
  have pe : ∀ φ, ellipse.point ((ρ.val + 1 / ρ.val) / 2) φ
      = (⟨(ρ.val + 1 / ρ.val) / 2 * Real.cos φ, (ρ.val - 1 / ρ.val) / 2 * Real.sin φ⟩ : ℂ) := by
    intro φ
    unfold ellipse.point
    rw [bdef.2, Real.sqrt_sq bdef.1]
  simp only [pe]
  generalize (ρ.val - 1 / ρ.val) / 2 = b at cov ⊢
  generalize (ρ.val + 1 / ρ.val) / 2 = a at cov Zb qlo qhi a1 a8 ⊢
  have a0 : 0 < a := by linarith
  have q_lo : 49 / 1000 * a ≤ arc.2.val := by
    refine le_trans ?_ qlo
    have k : (49 : ℝ) / 1000 ≤ Real.pi / 64 * (1 - 100 * u) := by
      have p := Real.pi_gt_d2
      have h2 : 1 - 1 / 10 ^ 10 ≤ 1 - 100 * u := by
        have h5 : u ≤ 1 / 10 ^ 12 := le_trans us (by norm_num)
        have e : (1 : ℝ) / 10 ^ 10 = 100 * (1 / 10 ^ 12) := by norm_num
        linarith
      have h3 : (314 : ℝ) / 100 / 64 * (1 - 1 / 10 ^ 10) ≤ Real.pi / 64 * (1 - 100 * u) :=
        mul_le_mul (by linarith) h2 (by norm_num) (by positivity)
      exact le_trans (by norm_num) h3
    have e : a * Real.pi / 64 * (1 - 100 * u) = Real.pi / 64 * (1 - 100 * u) * a := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right k a0.le
  have q_hi : arc.2.val ≤ 2 / 5 := qhi.trans (by linarith)
  have q0 : 0 ≤ arc.2.val := le_trans (mul_nonneg (by norm_num) a0.le) q_lo
  have h00 : 0 ≤ h := le_trans (by positivity) h0
  have uh : u * h ≤ u := mul_le_of_le_one_right u0.le h1
  have hs : h ≤ σ.val := le_trans (le_mul_of_one_le_left h00 (by linarith)) sl
  have s0 : 0 ≤ σ.val := h00.trans hs
  have s_small : σ.val ≤ 101 / 100 := by
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 9012 * u by linarith)
    linarith
  have sq : σ.val * arc.2.val ≤ 41 / 100 :=
    le_trans (mul_le_mul s_small q_hi q0 (by norm_num)) (by norm_num)
  have sq0 : 0 ≤ σ.val * arc.2.val := mul_nonneg s0 q0
  have sq_lo : 6 / 10 ^ 9 ≤ σ.val * arc.2.val := by
    have h2 : (125 : ℝ) / 10 ^ 9 * (49 / 1000 * (103 / 100)) ≤ σ.val * arc.2.val :=
      mul_le_mul (h0.trans hs) (le_trans (mul_le_mul_of_nonneg_left a1 (by norm_num)) q_lo) (by norm_num) s0
    exact le_trans (by norm_num) h2
  obtain ⟨Rf, Rv⟩ := mul2 M sf qf (abs_le300 sq0 (sq.trans (by norm_num)))
  have Rr := rn_two_sided M (x := σ.val * arc.2.val) (le_trans (by norm_num) sq_lo)
  rw [← Rv] at Rr
  have usq : u * (σ.val * arc.2.val) ≤ u / 2 := by
    have := mul_le_mul_of_nonneg_left (show σ.val * arc.2.val ≤ 1 / 2 by linarith) u0.le
    linarith
  have R_lo : σ.val * arc.2.val - u / 2 ≤ (M.mul_rn σ arc.2).val := by
    have := Rr.1; linarith
  have R_hi : (M.mul_rn σ arc.2).val ≤ 1 / 2 := by
    have := Rr.2; linarith
  have R_lo' : 1 / 10 ^ 9 ≤ (M.mul_rn σ arc.2).val := by
    have h2 : u ≤ 1 / 10 ^ 9 := le_trans us (by norm_num)
    have h3 : (6 : ℝ) / 10 ^ 9 = 6 * (1 / 10 ^ 9) := by ring
    have h4 : (0 : ℝ) ≤ 1 / 10 ^ 9 := by positivity
    linarith
  have gb : |g.val| ≤ 21 / 10 := by
    have h2 := abs_sub_abs_le_abs_sub g.val m
    rw [abs_of_nonneg m0] at h2
    have um : u * m ≤ u * 2 := mul_le_mul_of_nonneg_left m2 u0.le
    linarith
  have point := fun k => point_spec M gf gb sf s0 s_small (Zf k)
    ((Zb k).1.trans (by linarith : 101 / 100 * a ≤ 81 / 10))
    ((Zb k).2.trans (by linarith : 101 / 100 * a ≤ 81 / 10))
  refine ⟨fun k => (point k).1, Rf, R_lo', R_hi, fun k => ⟨(point k).2.1, (point k).2.2.1⟩, fun φ hφ => ?_⟩
  obtain ⟨k, hk⟩ := cov φ hφ
  refine ⟨k, margin a1 h0 hs (by linarith) m0 m2 gm hk ?_ (point k).2.2.2 R_lo⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h2 := (Zb k).1
  have h3 := (Zb k).2
  change |(arc.1 k).1.val| + |(arc.1 k).2.val| ≤ 17
  linarith

/-! ### Maxima, floors and quotients -/

private lemma neg_spec {x : Float64Val} (h : x.IsFin) : x.neg.IsFin ∧ x.neg.val = -x.val := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin h
  exact ⟨trivial, rfl⟩

private lemma abs_rn_le2 (M : ArithModel) (x : ℝ) : |M.rn x| ≤ 2 * |x| + 1 := by
  have h1 := abs_rn_sub_le M x
  have h2 := abs_sub_abs_le_abs_sub (M.rn x) x
  have h3 := mul_le_mul_of_nonneg_right (show u ≤ 1 by linarith [u_small]) (abs_nonneg x)
  have h4 : etaMin ≤ 1 := etaMin_tiny.trans
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
  linarith

/-- The largest of `|z_k| + r_k`, raised. -/
private lemma upper (M : ArithModel) {z : Fin 32 → ComplexF} {r f : Fin 32 → Float64Val} {x : Float64Val}
    (hm : ∀ k, f k ∈ numpy_abs_small (z k)) (zf : ∀ k, (z k).IsFin) (zb : ∀ k, ‖(z k).val‖ ≤ 1000)
    (rf : ∀ k, (r k).IsFin) (r0 : ∀ k, 1 / 10 ^ 30 ≤ (r k).val) (r1 : ∀ k, (r k).val ≤ 10 ^ 6)
    (hx : x ∈ Assume.torch.max fun k => M.add_rn (f k) (r k)) :
    (_up M x).IsFin ∧ ∀ k, (1 + 7000 * u) * (‖(z k).val‖ + (r k).val) - 1 / 10 ^ 100 ≤ (_up M x).val := by
  have u0 := u_pos
  have us := u_small
  have uu : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  have entry : ∀ k, (M.add_rn (f k) (r k)).IsFin ∧
      (1 - u) * (((1 - 1000 * u) * ‖(z k).val‖ - 1 / 10 ^ 150) + (r k).val) ≤ (M.add_rn (f k) (r k)).val ∧
      1 / 10 ^ 31 ≤ (M.add_rn (f k) (r k)).val ∧ (M.add_rn (f k) (r k)).val ≤ 10 ^ 7 := by
    intro k
    obtain ⟨ff, f0, flo, fhi⟩ := mod_spec (hm k) (zf k) ((zb k).trans (by norm_num))
    have fb : (f k).val ≤ 3000 := by
      have h1 := mul_le_mul (show 1 + 1000 * u ≤ 2 by linarith) (zb k) (norm_nonneg _) (by norm_num)
      have h2 : (2 : ℝ) / 10 ^ 150 ≤ 1 :=
        (div_le_one (by positivity)).2 (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
          (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      linarith
    have r0' := r0 k
    have r1' := r1 k
    have rp : 0 ≤ (r k).val := le_trans (by positivity) r0'
    obtain ⟨af, av⟩ := add2 M ff (rf k) (abs_le300 (by linarith)
      (le_trans (by linarith : (f k).val + (r k).val ≤ 3000 + 10 ^ 6) (by norm_num)))
    have big : 1 / 10 ^ 60 ≤ (f k).val + (r k).val := by
      refine le_trans ?_ (r0'.trans (le_add_of_nonneg_left f0))
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have rr := rn_two_sided M big
    rw [← av] at rr
    refine ⟨af, ?_, ?_, ?_⟩
    · refine le_trans ?_ rr.1
      exact mul_le_mul_of_nonneg_left (add_le_add flo le_rfl) (by linarith)
    · refine le_trans ?_ rr.1
      have h1 : (1 : ℝ) / 10 ^ 31 ≤ 1 / 2 * (1 / 10 ^ 30) := by norm_num
      refine h1.trans (mul_le_mul (by linarith) (r0'.trans (le_add_of_nonneg_left f0)) (by positivity) (by linarith))
    · refine rr.2.trans (le_trans (mul_le_mul (show 1 + u ≤ 2 by linarith)
        (show (f k).val + (r k).val ≤ 3000 + 10 ^ 6 by linarith) (by linarith) (by norm_num)) (by norm_num))
  obtain ⟨xf, ⟨i, ei⟩, hi⟩ := max_spec hx fun k => (entry k).1
  have x0 : 1 / 10 ^ 60 ≤ x.val := by
    rw [ei]
    refine le_trans ?_ (entry i).2.2.1
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have x1 : x.val ≤ 10 ^ 50 := by
    rw [ei]; exact (entry i).2.2.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨uf, ulo, -⟩ := up_spec M xf x0 x1
  refine ⟨uf, fun k => ?_⟩
  refine le_trans ?_ ulo
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((entry k).2.1.trans (hi k)) (by linarith))
  have Z0 := norm_nonneg (z k).val
  have r0' : 0 ≤ (r k).val := le_trans (by positivity) (r0 k)
  generalize ‖(z k).val‖ = Z at Z0 ⊢
  generalize (r k).val = R at r0' ⊢
  have K1 : 1 + 9000 * u ≤ (1 + 9006 * u) * (1 - u) := by nlinarith
  have K2 : (1 + 9006 * u) * (1 - u) ≤ 2 := by nlinarith
  have K3 : 1 + 7000 * u ≤ (1 + 9006 * u) * (1 - u) * (1 - 1000 * u) := by
    have h1 := mul_le_mul_of_nonneg_right K1 (show (0 : ℝ) ≤ 1 - 1000 * u by linarith)
    nlinarith
  have t : (1 + 9006 * u) * (1 - u) * (1 / 10 ^ 150) ≤ 1 / 10 ^ 100 := by
    refine le_trans (mul_le_mul_of_nonneg_right K2 (by positivity)) ?_
    have h1 : (1 : ℝ) / 10 ^ 150 = 1 / 10 ^ 100 * (1 / 10 ^ 50) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]
    have h2 : (1 : ℝ) / 10 ^ 50 ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 10 ^ 100 by positivity)
    rw [h1]
    linarith
  have m1 := mul_le_mul_of_nonneg_right K3 Z0
  have m2 := mul_le_mul_of_nonneg_right (show 1 + 7000 * u ≤ (1 + 9006 * u) * (1 - u) by linarith) r0'
  have e : (1 + 9006 * u) * ((1 - u) * ((1 - 1000 * u) * Z - 1 / 10 ^ 150 + R))
      = (1 + 9006 * u) * (1 - u) * (1 - 1000 * u) * Z - (1 + 9006 * u) * (1 - u) * (1 / 10 ^ 150)
        + (1 + 9006 * u) * (1 - u) * R := by ring
  rw [e, mul_add]
  linarith

/-- A computed difference near `T - c` is at most `|w - c| + R - 5·10⁻¹³`, for `w` within `R - 6·10⁻¹³` of `T`. -/
private lemma near {w T c z : ℂ} {R : ℝ} (cov : ‖w - T‖ ≤ R - 6 / 10 ^ 13) (e : ‖z - (T - c)‖ ≤ 100 * u) :
    ‖z‖ + 5 / 10 ^ 13 ≤ ‖w - c‖ + R := by
  have h1 := norm_le_norm_add_norm_sub' z (T - c)
  have h2 := norm_sub_le_norm_sub_add_norm_sub T w c
  rw [norm_sub_rev T w] at h2
  have h3 : 100 * u ≤ 1 / 10 ^ 13 := le_trans (mul_le_mul_of_nonneg_left u_small (by norm_num)) (by norm_num)
  have e1 : (6 : ℝ) / 10 ^ 13 = 5 / 10 ^ 13 + 1 / 10 ^ 13 := by ring
  linarith

/-- `_floor_at_zero(f - R)` is a lower bound of `x`, if one `f_k - R_k` is at most `(1 + 3002 u) x - 4·10⁻¹³`. -/
private lemma floor_core (M : ArithModel) {f R : Fin 32 → Float64Val} {g : Float64Val} {x : ℝ}
    (ff : ∀ k, (f k).IsFin) (Rf : ∀ k, (R k).IsFin) (b : ∀ k, |(f k).val - (R k).val| ≤ 10 ^ 9) (x0 : 0 ≤ x)
    (close : ∃ k, (f k).val - (R k).val ≤ (1 + 3002 * u) * x - 4 / 10 ^ 13)
    (hg : g ∈ _floor_at_zero M fun k => M.sub_rn (f k) (R k)) :
    g.IsFin ∧ 0 ≤ g.val ∧ g.val ≤ x ∧ (g.val = 0 ∨ 1 / 10 ^ 13 ≤ x) := by
  have u0 := u_pos
  have us := u_small
  obtain ⟨nn, -, low, zero⟩ := _floor_at_zero.contract M hg
  obtain ⟨k, hk⟩ := close
  obtain ⟨sf, sv⟩ := sub2 M (ff k) (Rf k) (abs_le300' ((b k).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  by_cases hx : x < 1 / 10 ^ 13
  · have dn : (f k).val - (R k).val ≤ 0 := by
      have h1 := mul_le_mul (show 1 + 3002 * u ≤ 2 by linarith) hx.le x0 (by norm_num)
      have e : (2 : ℝ) * (1 / 10 ^ 13) - 4 / 10 ^ 13 ≤ 0 := by norm_num
      linarith
    have gz : g = float64Zero :=
      zero k (Or.inr (Or.inr ⟨sf, by rw [sv]; exact rn_nonpos M dn⟩))
    rw [gz]
    exact ⟨zero_fin.1, le_of_eq zero_fin.2.symm, by rw [zero_fin.2]; exact x0, Or.inl zero_fin.2⟩
  · have hx' : 1 / 10 ^ 13 ≤ x := not_lt.1 hx
    have dx : (f k).val - (R k).val ≤ (1 + 3002 * u) * x := by
      have e : (0 : ℝ) ≤ 4 / 10 ^ 13 := by positivity
      linarith
    have big : 1 / 10 ^ 60 ≤ (1 + 3002 * u) * x := by
      refine le_trans (le_trans ?_ hx') (le_mul_of_one_le_left x0 (by linarith))
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have gap : (M.sub_rn (f k) (R k)).val ≤ (1 + 9000 * u) * x := by
      rw [sv]
      refine (rn_mono M dx).trans ((rn_two_sided M big).2.trans ?_)
      have k1 : (1 + u) * (1 + 3002 * u) ≤ 1 + 9000 * u := by
        have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
        nlinarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right k1 x0
    have small : (2 : ℝ) ^ (-1000 : ℤ) ≤ x := by
      refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1000 : ℤ) ≤ -200)) (tiny200.trans ?_)
      refine le_trans ?_ hx'
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    obtain ⟨gf, gx⟩ := low x small ⟨k, sf, gap⟩
    exact ⟨gf, nn.2 gf, gx, Or.inr hx'⟩

private lemma tiny150 : (2 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 20 := by
  have h1 : (2 : ℝ) / 10 ^ 150 = 2 * (1 / 10 ^ 130) * (1 / 10 ^ 20) := by
    rw [mul_assoc, div_mul_div_comm, one_mul, ← pow_add, mul_one_div]
  have h3 : (1 : ℝ) / 10 ^ 130 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [h1]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

/-- `_floor_at_zero(|z| - R)` is a lower bound of `x`, if one `z_k` is at most `x + R - 5·10⁻¹³`. -/
private lemma floor_le (M : ArithModel) {z : Fin 32 → ComplexF} {f : Fin 32 → Float64Val} {R g : Float64Val} {x : ℝ}
    (hm : ∀ k, f k ∈ numpy_abs_small (z k)) (zf : ∀ k, (z k).IsFin) (zb : ∀ k, ‖(z k).val‖ ≤ 1000)
    (Rf : R.IsFin) (R0 : 0 ≤ R.val) (R1 : R.val ≤ 1 / 2) (x0 : 0 ≤ x)
    (close : ∃ k, ‖(z k).val‖ + 5 / 10 ^ 13 ≤ x + R.val)
    (hg : g ∈ _floor_at_zero M fun k => M.sub_rn (f k) R) :
    g.IsFin ∧ 0 ≤ g.val ∧ g.val ≤ x ∧ (g.val = 0 ∨ 1 / 10 ^ 13 ≤ x) := by
  have u0 := u_pos
  have us := u_small
  have facts := fun k => mod_spec (hm k) (zf k) ((zb k).trans (by norm_num))
  have fb : ∀ k, (f k).val ≤ 3000 := by
    intro k
    have h1 := mul_le_mul (show 1 + 1000 * u ≤ 2 by linarith) (zb k) (norm_nonneg _) (by norm_num)
    have h3 : (1 : ℝ) / 10 ^ 20 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
    linarith [(facts k).2.2.2, tiny150]
  obtain ⟨k, hk⟩ := close
  refine floor_core M (R := fun _ => R) (fun k => (facts k).1) (fun _ => Rf) (fun k => ?_) x0 ⟨k, ?_⟩ hg
  · show |(f k).val - R.val| ≤ 10 ^ 9
    have := (facts k).2.1
    have := fb k
    refine le_trans (abs_le.2 ⟨show -3000 ≤ (f k).val - R.val by linarith,
      show (f k).val - R.val ≤ 3000 by linarith⟩) (by norm_num)
  · show (f k).val - R.val ≤ (1 + 3002 * u) * x - 4 / 10 ^ 13
    have h1 : ‖(z k).val‖ ≤ x + R.val - 5 / 10 ^ 13 := by linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 1000 * u by linarith)
    have h4 : u * R.val ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left R1 u0.le
    have h5 : (0 : ℝ) ≤ u * (5 / 10 ^ 13) := mul_nonneg u0.le (by positivity)
    have e : (1 + 1000 * u) * (x + R.val - 5 / 10 ^ 13)
        = (1 + 1000 * u) * x + R.val + 1000 * (u * R.val) - 5 / 10 ^ 13 - 1000 * (u * (5 / 10 ^ 13)) := by ring
    have h6 := mul_le_mul_of_nonneg_right (show 1 + 1000 * u ≤ 1 + 3002 * u by linarith) x0
    have u5 : 500 * u ≤ 6 / 10 / 10 ^ 13 := le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
    have e5 : (6 : ℝ) / 10 / 10 ^ 13 - 5 / 10 ^ 13 + 1 / 10 ^ 20 ≤ -(4 / 10 ^ 13) := by norm_num
    linarith [(facts k).2.2.2, tiny150]

private lemma moderate {a : ℝ} (h1 : 1 / 10 ^ 30 ≤ a) (h2 : a ≤ 10 ^ 30) : 1 / 2 ^ 1000 ≤ a ∧ a ≤ 2 ^ 1000 := by
  have p : (10 : ℝ) ^ 30 ≤ 2 ^ 1000 :=
    (show (10 : ℝ) ^ 30 ≤ 2 ^ 100 by norm_num).trans (pow_le_pow_right₀ one_le_two (by norm_num))
  exact ⟨(one_div_le_one_div_of_le (by positivity) p).trans h1, h2.trans p⟩

private lemma div_close {x y f : Float64Val} (h : f ∈ numpy_div x y) (xf : x.IsFin) (yf : y.IsFin)
    (y1 : 1 / 10 ^ 30 ≤ |y.val|) (y2 : |y.val| ≤ 10 ^ 30)
    (b : |x.val / y.val| ≤ 2 ^ 100) : f.IsFin ∧ |f.val - x.val / y.val| ≤ 4 * u * |x.val / y.val| + etaMin :=
  h xf yf (moderate y1 y2).1 (moderate y1 y2).2 b

private lemma eta_u : etaMin ≤ u := by
  have h1 := etaMin_tiny
  have h2 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h3 : (1 : ℝ) / 10 ^ 30 ≤ u := by rw [two_u_nat]; norm_num
  exact h1.trans (h2.trans h3)

/-- `(x - mid) / half` of a complex array. -/
private lemma cdiv_close (M : ArithModel) {x c : ComplexF} {mid half : Float64Val} {mc hc B : ℝ} (xf : x.IsFin)
    (xr : |x.1.val| ≤ B) (xi : |x.2.val| ≤ B) (B2 : 10 ≤ B) (B3 : B ≤ 200) (mf : mid.IsFin)
    (me : |mid.val - mc| ≤ u * mc) (mc0 : 0 ≤ mc) (mc1 : mc ≤ 1) (hf : half.IsFin) (he : |half.val - hc| ≤ u * hc)
    (h0 : 1 / 10 ^ 21 ≤ hc) (h1 : hc ≤ 1) (h : c ∈ numpy_cdiv (M.sub_rn x.1 mid, x.2) half) :
    c.IsFin ∧ ‖c.val‖ ≤ 2 ^ 90 ∧ ‖c.val - (x.val - (mc : ℂ)) / (hc : ℂ)‖ ≤ (16 * B + 16) * u / hc := by
  have u0 := u_pos
  have us := u_small
  obtain ⟨a, b⟩ := c
  have hc0 : 0 < hc := lt_of_lt_of_le (by positivity) h0
  have he' := abs_le.1 he
  have uh : u * hc ≤ u := mul_le_of_le_one_right u0.le h1
  have um : u * mc ≤ u := mul_le_of_le_one_right u0.le mc1
  have me' := abs_le.1 me
  have d0 : 0 < half.val := by
    have : u * hc ≤ 1 / 2 * hc := mul_le_mul_of_nonneg_right (by linarith) hc0.le
    linarith [he'.1]
  have midb : |mid.val| ≤ 1 + u := abs_le.2 ⟨by linarith [me'.1], by linarith [me'.2]⟩
  have db : |x.1.val - mid.val| ≤ B + 2 := (abs_sub _ _).trans (by linarith)
  obtain ⟨sf, sv⟩ := sub2 M xf.1 mf (abs_le300' (db.trans (le_trans (by linarith : B + 2 ≤ 202) (by norm_num))))
  have se : |(M.sub_rn x.1 mid).val - (x.1.val - mc)| ≤ (B + 4) * u := by
    have r : |M.rn (x.1.val - mid.val) - (x.1.val - mid.val)| ≤ u * (B + 2) + etaMin := by
      refine (abs_rn_sub_le M _).trans ?_
      have := mul_le_mul_of_nonneg_left db u0.le
      linarith [etaMin_nonneg]
    have t := abs_sub_le (M.sub_rn x.1 mid).val (x.1.val - mid.val) (x.1.val - mc)
    have e : x.1.val - mid.val - (x.1.val - mc) = mc - mid.val := by ring
    rw [e, abs_sub_comm mc] at t
    rw [sv] at t ⊢
    have := eta_u
    linarith
  obtain ⟨ha, hb⟩ := h ⟨sf, xf.2⟩
  change a ∈ numpy_div (M.sub_rn x.1 mid) half at ha
  change b ∈ numpy_div x.2 half at hb
  generalize M.sub_rn x.1 mid = S at ha sf se
  have xm : |x.1.val - mc| ≤ B + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg mc0]; linarith)
  have Bu : (B + 4) * u ≤ 1 := by
    have := mul_le_mul (show B + 4 ≤ 204 by linarith) us u0.le (by norm_num)
    exact this.trans (by norm_num)
  have Sb : |S.val| ≤ B + 2 := by
    have := abs_sub_abs_le_abs_sub S.val (x.1.val - mc)
    linarith
  -- the reciprocal of the computed half width
  set K := 1 / hc with hK
  have K1 : 1 ≤ K := by rw [hK, le_div_iff₀ hc0, one_mul]; exact h1
  have K0 : 0 ≤ K := le_trans zero_le_one K1
  have K7 : K ≤ 10 ^ 21 := by
    rw [hK, div_le_iff₀ hc0]
    have := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 10 ^ 21 by positivity)
    rw [mul_one_div_cancel (by positivity)] at this
    exact this
  set k := 1 / half.val with hk
  have k0 : 0 ≤ k := by positivity
  have kK : k ≤ (1 + 2 * u) * K := by
    rw [hk, hK, mul_one_div, div_le_div_iff₀ d0 hc0, one_mul]
    have h2 := mul_le_mul_of_nonneg_left (show (1 - u) * hc ≤ half.val by linarith [he'.1])
      (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
    refine le_trans ?_ h2
    have h3 : 1 ≤ (1 + 2 * u) * (1 - u) := by
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      nlinarith
    have := le_mul_of_one_le_left hc0.le h3
    linarith
  have kd : |k - K| ≤ u * k := by
    have e : k - K = (hc - half.val) * (k * K) := by
      rw [hk, hK]; field_simp
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg k0 K0), abs_sub_comm]
    have h2 := mul_le_mul_of_nonneg_right he (mul_nonneg k0 K0)
    have e2 : u * hc * (k * K) = u * k := by
      rw [hK]; field_simp
    linarith
  have uk : u * k ≤ u * ((1 + 2 * u) * K) := mul_le_mul_of_nonneg_left kK u0.le
  have u2 : (1 + 2 * u) ≤ 101 / 100 := by linarith
  have uKK : (0 : ℝ) ≤ u * K := mul_nonneg u0.le K0
  have etaK : etaMin ≤ u * K := eta_u.trans (le_mul_of_one_le_right u0.le K1)
  -- the two quotients
  have qa : S.val / half.val = S.val * k := by rw [hk, mul_one_div]
  have qb : x.2.val / half.val = x.2.val * k := by rw [hk, mul_one_div]
  have k2 : k ≤ 101 / 100 * K := kK.trans (mul_le_mul_of_nonneg_right u2 K0)
  have qab : |S.val * k| ≤ (B + 3) * K := by
    rw [abs_mul, abs_of_nonneg k0]
    refine (mul_le_mul Sb kK k0 (by linarith)).trans ?_
    have h2 : (B + 2) * (1 + 2 * u) ≤ B + 3 := by
      have := mul_le_mul (show 2 * (B + 2) ≤ 404 by linarith) us u0.le (by norm_num)
      have h3 : (404 : ℝ) * (1 / 9000000000000000) ≤ 1 := by norm_num
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 K0
  have qbb : |x.2.val * k| ≤ (B + 3) * K := by
    rw [abs_mul, abs_of_nonneg k0]
    refine (mul_le_mul xi kK k0 (by linarith)).trans ?_
    have h2 : B * (1 + 2 * u) ≤ B + 3 := by
      have := mul_le_mul (show 2 * B ≤ 400 by linarith) us u0.le (by norm_num)
      have h3 : (400 : ℝ) * (1 / 9000000000000000) ≤ 1 := by norm_num
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 K0
  have big : (B + 6) * K ≤ 2 ^ 80 := by
    have := mul_le_mul (show B + 6 ≤ 206 by linarith) K7 K0 (by norm_num)
    exact this.trans (by norm_num)
  have big' : (B + 3) * K ≤ 2 ^ 100 := by
    have h2 := mul_le_mul_of_nonneg_right (show B + 3 ≤ B + 6 by linarith) K0
    exact h2.trans (big.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  have hlo : 1 / 10 ^ 30 ≤ |half.val| := by
    rw [abs_of_pos d0]
    have h2 : u * hc ≤ 1 / 2 * hc := mul_le_mul_of_nonneg_right (by linarith) hc0.le
    have h3 : (1 : ℝ) / 10 ^ 30 ≤ 1 / 2 * (1 / 10 ^ 21) := by norm_num
    linarith [he'.1]
  have hhi : |half.val| ≤ 10 ^ 30 := by
    rw [abs_of_pos d0]
    have h3 : (2 : ℝ) ≤ 10 ^ 30 := by norm_num
    linarith [he'.2]
  obtain ⟨af, ae⟩ := div_close ha sf hf hlo hhi (by rw [qa]; exact qab.trans big')
  obtain ⟨bf, be⟩ := div_close hb xf.2 hf hlo hhi (by rw [qb]; exact qbb.trans big')
  rw [qa] at ae
  rw [qb] at be
  have re : |a.val - (x.1.val - mc) * K| ≤ (6 * B + 23) * u * K := by
    have t1 : |S.val * k - (x.1.val - mc) * K| ≤ (2 * B + 8) * u * K := by
      have e : S.val * k - (x.1.val - mc) * K = (S.val - (x.1.val - mc)) * k + (x.1.val - mc) * (k - K) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg k0]
      have h2 := mul_le_mul_of_nonneg_right se k0
      have h3 := mul_le_mul xm kd (abs_nonneg _) (by linarith)
      have h4 : (2 * B + 5) * (u * k) ≤ (2 * B + 5) * (u * ((1 + 2 * u) * K)) :=
        mul_le_mul_of_nonneg_left uk (by linarith)
      have h5 : (2 * B + 5) * (1 + 2 * u) ≤ 2 * B + 8 := by
        have := mul_le_mul (show 2 * (2 * B + 5) ≤ 810 by linarith) us u0.le (by norm_num)
        have h6 : (810 : ℝ) * (1 / 9000000000000000) ≤ 3 := by norm_num
        linarith
      have h7 := mul_le_mul_of_nonneg_right h5 uKK
      have e1 : (2 * B + 5) * (u * ((1 + 2 * u) * K)) = (2 * B + 5) * (1 + 2 * u) * (u * K) := by ring
      have e2 : (B + 4) * u * k + (B + 1) * (u * k) = (2 * B + 5) * (u * k) := by ring
      have e3 : (2 * B + 8) * u * K = (2 * B + 8) * (u * K) := by ring
      linarith
    have t2 := abs_sub_le a.val (S.val * k) ((x.1.val - mc) * K)
    have h6 := mul_le_mul_of_nonneg_left qab (show (0 : ℝ) ≤ 4 * u by linarith)
    have e1 : 4 * u * ((B + 3) * K) = (4 * B + 12) * (u * K) := by ring
    have e2 : (6 * B + 23) * u * K = (2 * B + 8) * u * K + (4 * B + 12) * (u * K) + 3 * (u * K) := by ring
    linarith
  have im : |b.val - x.2.val * K| ≤ (6 * B + 23) * u * K := by
    have t1 : |x.2.val * k - x.2.val * K| ≤ (B + 1) * (u * K) := by
      rw [← mul_sub, abs_mul]
      have h3 := mul_le_mul xi kd (abs_nonneg _) (by linarith)
      have h4 : B * (u * k) ≤ B * (u * ((1 + 2 * u) * K)) := mul_le_mul_of_nonneg_left uk (by linarith)
      have h5 : B * (1 + 2 * u) ≤ B + 1 := by
        have := mul_le_mul (show 2 * B ≤ 400 by linarith) us u0.le (by norm_num)
        have h6 : (400 : ℝ) * (1 / 9000000000000000) ≤ 1 := by norm_num
        linarith
      have h7 := mul_le_mul_of_nonneg_right h5 uKK
      have e1 : B * (u * ((1 + 2 * u) * K)) = B * (1 + 2 * u) * (u * K) := by ring
      linarith
    have t2 := abs_sub_le b.val (x.2.val * k) (x.2.val * K)
    have h6 := mul_le_mul_of_nonneg_left qbb (show (0 : ℝ) ≤ 4 * u by linarith)
    have e1 : 4 * u * ((B + 3) * K) = (4 * B + 12) * (u * K) := by ring
    have e2 : (6 * B + 23) * u * K = (B + 1) * (u * K) + (4 * B + 12) * (u * K) + (B + 10) * (u * K) := by ring
    have h8 := mul_le_mul_of_nonneg_right (show 1 ≤ B + 10 by linarith) uKK
    linarith
  have val_c : ComplexF.val ((a, b) : ComplexF) = ⟨a.val, b.val⟩ := rfl
  refine ⟨⟨af, bf⟩, ?_, ?_⟩
  · have small : (6 * B + 23) * u ≤ 1 := by
      have := mul_le_mul (show 6 * B + 23 ≤ 1223 by linarith) us u0.le (by norm_num)
      exact this.trans (by norm_num)
    have s2 := mul_le_mul_of_nonneg_right small K0
    have an : |a.val| ≤ (B + 3) * K := by
      have h2 := abs_sub_abs_le_abs_sub a.val ((x.1.val - mc) * K)
      rw [abs_mul (x.1.val - mc), abs_of_nonneg K0] at h2
      have h3 := mul_le_mul_of_nonneg_right xm K0
      have e : (B + 3) * K = (B + 1) * K + 1 * K + K := by ring
      linarith
    have bn : |b.val| ≤ (B + 3) * K := by
      have h2 := abs_sub_abs_le_abs_sub b.val (x.2.val * K)
      rw [abs_mul x.2.val, abs_of_nonneg K0] at h2
      have h3 := mul_le_mul_of_nonneg_right xi K0
      have e : (B + 3) * K = B * K + 1 * K + 2 * K := by ring
      linarith
    rw [val_c]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |a.val| + |b.val| ≤ 2 ^ 90
    have h2 := mul_le_mul_of_nonneg_right (show B + 3 ≤ B + 6 by linarith) K0
    have h3 : (2 : ℝ) ^ 80 + 2 ^ 80 ≤ 2 ^ 90 := by norm_num
    linarith
  · rw [val_c]
    have e : (x.val - (mc : ℂ)) / (hc : ℂ) = ⟨(x.1.val - mc) * K, x.2.val * K⟩ := by
      apply Complex.ext
      · rw [Complex.div_ofReal_re, hK]; simp [ComplexF.val]; ring
      · rw [Complex.div_ofReal_im, hK]; simp [ComplexF.val]; ring
    rw [e]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |a.val - (x.1.val - mc) * K| + |b.val - x.2.val * K| ≤ (16 * B + 16) * u / hc
    have e : (16 * B + 16) * u / hc = (6 * B + 23) * u * K + (6 * B + 23) * u * K + (4 * B - 30) * (u * K) := by
      rw [hK]; ring
    have h8 := mul_nonneg (show 0 ≤ 4 * B - 30 by linarith) uKK
    linarith

/-! ### `bernstein_radius` of moderate arguments is finite -/

private lemma bernstein_fin (M : ArithModel) {c : ComplexF} {r out : Float64Val} (cf : c.IsFin)
    (cb : ‖c.val‖ ≤ 2 ^ 90) (rf : r.IsFin) (r0 : 0 ≤ r.val) (r1 : r.val ≤ 2 ^ 90)
    (h : out ∈ bernstein_radius_small M c r) : out.IsFin := by
  have u0 := u_pos
  have us := u_small
  rw [bernstein_radius_small_def] at h
  obtain ⟨m1, h1, m2, h2, w, hw, eo⟩ := h
  have eo' : out = _up M (M.add_rn w (M.sqrt_rn (M.sub_rn (M.mul_rn w w) float64One))) := eo
  have lift : ∀ {x : ℝ}, |x| ≤ 2 ^ 250 → |x| ≤ 2 ^ 300 := fun h =>
    h.trans (pow_le_pow_right₀ one_le_two (by norm_num))
  have cr : |c.1.val| ≤ 2 ^ 90 := (Complex.abs_re_le_norm c.val).trans cb
  have ci : |c.2.val| ≤ 2 ^ 90 := (Complex.abs_im_le_norm c.val).trans cb
  have rnb : ∀ {x B : ℝ}, |x| ≤ B → |M.rn x| ≤ 2 * B + 1 := fun {x B} hx =>
    (abs_rn_le2 M x).trans (by linarith)
  have modb : ∀ (s : Float64Val) (m : Float64Val), s.IsFin → |s.val| ≤ 2 ^ 92 →
      m ∈ numpy_abs_small (s, c.2) → m.IsFin ∧ 0 ≤ m.val ∧ m.val ≤ 2 ^ 94 := by
    intro s m sf sb hm
    have n : ‖ComplexF.val (s, c.2)‖ ≤ 2 ^ 93 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |s.val| + |c.2.val| ≤ 2 ^ 93
      have e : (2 : ℝ) ^ 92 + 2 ^ 90 ≤ 2 ^ 93 := by norm_num
      linarith
    obtain ⟨mf, m0, -, mhi⟩ := mod_spec hm ⟨sf, cf.2⟩ (n.trans (by norm_num))
    refine ⟨mf, m0, mhi.trans ?_⟩
    have h3 := mul_le_mul (show 1 + 1000 * u ≤ 3 / 2 by linarith) n (norm_nonneg _) (by norm_num)
    have h4 : (2 : ℝ) / 10 ^ 150 ≤ 1 :=
      (div_le_one (by positivity)).2 (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have e : (3 : ℝ) / 2 * 2 ^ 93 + 1 ≤ 2 ^ 94 := by norm_num
    linarith
  have s1d0 : |c.1.val - float64One.val| ≤ 2 ^ 90 + 1 := by
    rw [one_fin.2]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    linarith
  have s1d : |c.1.val - float64One.val| ≤ 2 ^ 91 := s1d0.trans (by norm_num)
  have s2d0 : |c.1.val + float64One.val| ≤ 2 ^ 90 + 1 := by
    rw [one_fin.2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith
  have s2d : |c.1.val + float64One.val| ≤ 2 ^ 91 := s2d0.trans (by norm_num)
  obtain ⟨s1f, s1v⟩ := sub2 M cf.1 one_fin.1 (lift (s1d.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  obtain ⟨s2f, s2v⟩ := add2 M cf.1 one_fin.1 (lift (s2d.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have s1b : |(M.sub_rn c.1 float64One).val| ≤ 2 ^ 92 := by
    rw [s1v]; exact (rnb s1d0).trans (by norm_num)
  have s2b : |(M.add_rn c.1 float64One).val| ≤ 2 ^ 92 := by
    rw [s2v]; exact (rnb s2d0).trans (by norm_num)
  obtain ⟨m1f, m10, m1b⟩ := modb _ m1 s1f s1b h1
  obtain ⟨m2f, m20, m2b⟩ := modb _ m2 s2f s2b h2
  have sumd : |m1.val + m2.val| ≤ 2 ^ 95 := by
    rw [abs_of_nonneg (by linarith)]
    have e : (2 : ℝ) ^ 94 + 2 ^ 94 = 2 ^ 95 := by norm_num
    linarith
  obtain ⟨af, av⟩ := add2 M m1f m2f (lift (sumd.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have ab : |(M.add_rn m1 m2).val| ≤ 2 ^ 97 := by
    rw [av]; exact (rnb sumd).trans (by norm_num)
  obtain ⟨tf, tv⟩ := two_spec M
  have qd : |(M.add_rn m1 m2).val / (lit M 2).val| ≤ 2 ^ 97 := by
    rw [tv, abs_div, abs_two]; linarith [abs_nonneg (M.add_rn m1 m2).val]
  obtain ⟨qf, qv⟩ := div_ok M af tf (by rw [tv]; norm_num) (qd.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  have qb : |(M.div_rn (M.add_rn m1 m2) (lit M 2)).val| ≤ 2 ^ 99 := by
    rw [qv]; exact (rnb qd).trans (by norm_num)
  have hd : |(M.div_rn (M.add_rn m1 m2) (lit M 2)).val + r.val| ≤ 2 ^ 100 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg r0]
    have e : (2 : ℝ) ^ 99 + 2 ^ 90 ≤ 2 ^ 100 := by norm_num
    linarith
  obtain ⟨hf, hv⟩ := add2 M qf rf (lift (hd.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have hb : |(M.add_rn (M.div_rn (M.add_rn m1 m2) (lit M 2)) r).val| ≤ 2 ^ 102 := by
    rw [hv]; exact (rnb hd).trans (by norm_num)
  generalize M.add_rn (M.div_rn (M.add_rn m1 m2) (lit M 2)) r = H at hw hf hb
  obtain ⟨cof, cov⟩ := roundUp_val M
  have co2 : |(roundUp M).val| ≤ 2 := by
    rw [cov, abs_of_nonneg (by linarith)]; linarith
  have ud : |H.val * (roundUp M).val| ≤ 2 ^ 103 := by
    rw [abs_mul]
    refine (mul_le_mul hb co2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨upf, upv⟩ := mul2 M hf cof (lift (ud.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have upf' : (_up M H).IsFin := upf
  have upb : |(_up M H).val| ≤ 2 ^ 105 := by
    have e : (_up M H).val = M.rn (H.val * (roundUp M).val) := upv
    rw [e]; exact (rnb ud).trans (by norm_num)
  obtain ⟨wf, ⟨i, wi⟩, wge⟩ := max_spec (x := ![_up M H, float64One]) hw
    (fun k => by fin_cases k <;> first | exact upf' | exact one_fin.1)
  have w1 : 1 ≤ w.val := by
    have := wge 1
    simpa [one_fin.2] using this
  have wb : w.val ≤ 2 ^ 105 := by
    rw [wi]
    fin_cases i
    · exact (le_abs_self _).trans upb
    · change float64One.val ≤ 2 ^ 105
      rw [one_fin.2]; exact one_le_pow₀ one_le_two
  have wa : |w.val| ≤ 2 ^ 105 := by rw [abs_of_nonneg (by linarith)]; exact wb
  have w2d : |w.val * w.val| ≤ 2 ^ 210 := by
    rw [abs_mul]
    refine (mul_le_mul wa wa (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])
  obtain ⟨pf, pv⟩ := mul2 M wf wf (lift (w2d.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have p1 : 1 ≤ (M.mul_rn w w).val := by
    rw [pv]
    have h1' : M.rn 1 = 1 := rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    exact h1' ▸ rn_mono M (one_le_mul_of_one_le_of_one_le w1 w1)
  have pb : |(M.mul_rn w w).val| ≤ 2 ^ 212 := by
    rw [pv]; exact (rnb w2d).trans (by norm_num)
  have dd : |(M.mul_rn w w).val - float64One.val| ≤ 2 ^ 213 := by
    rw [one_fin.2]
    refine (abs_sub _ _).trans ?_
    rw [abs_one]
    have e : (2 : ℝ) ^ 212 + 1 ≤ 2 ^ 213 := by norm_num
    linarith
  obtain ⟨df, dv⟩ := sub2 M pf one_fin.1 (lift (dd.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have d0 : 0 ≤ (M.sub_rn (M.mul_rn w w) float64One).val := by
    rw [dv, one_fin.2]; exact rn_nonneg M (by linarith)
  have db : |(M.sub_rn (M.mul_rn w w) float64One).val| ≤ 2 ^ 215 := by
    rw [dv]; exact (rnb dd).trans (by norm_num)
  generalize M.sub_rn (M.mul_rn w w) float64One = D at eo' df d0 db
  have sd : |Real.sqrt D.val| ≤ 2 ^ 216 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by positivity)]
    refine (le_abs_self _).trans (db.trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  have sqf : (M.sqrt_rn D).IsFin := by
    rw [sqrt_rn_finite M df d0, roundRNVal_isFin_iff]
    exact fin_of_bound M (lift (sd.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have sqb : |(M.sqrt_rn D).val| ≤ 2 ^ 218 := by
    rw [sqrt_rn_val M sqf]; exact (rnb sd).trans (by norm_num)
  generalize M.sqrt_rn D = Q at eo' sqf sqb
  have td : |w.val + Q.val| ≤ 2 ^ 219 := by
    refine (abs_add_le _ _).trans ?_
    have e : (2 : ℝ) ^ 105 + 2 ^ 218 ≤ 2 ^ 219 := by norm_num
    linarith
  obtain ⟨ef, ev⟩ := add2 M wf sqf (lift (td.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  have eb : |(M.add_rn w Q).val| ≤ 2 ^ 221 := by
    rw [ev]; exact (rnb td).trans (by norm_num)
  generalize M.add_rn w Q = E at eo' ef eb
  have fd : |E.val * (roundUp M).val| ≤ 2 ^ 222 := by
    rw [abs_mul]
    refine (mul_le_mul eb co2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨ff, -⟩ := mul2 M ef cof (lift (fd.trans (pow_le_pow_right₀ one_le_two (by norm_num))))
  rw [eo']
  exact ff

/-! ### The point `π₀` -/

private lemma quot_close {n' c' n C : ℝ} (n0 : 0 ≤ n) (nC : n ≤ C) (C0 : 0 < C) (en : |n' - n| ≤ u * n)
    (ec : |c' - C| ≤ 3 * u * C) : |n' / c' - n / C| ≤ 5 * u := by
  have u0 := u_pos
  have us := u_small
  have u3 : 3 * u * C ≤ 1 / 100 * C := mul_le_mul_of_nonneg_right (by linarith) C0.le
  have c0 : 0 < c' := by
    have := (abs_le.1 ec).1
    linarith
  have e : n' / c' - n / C = ((n' - n) * C - n * (c' - C)) / (c' * C) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (mul_pos c0 C0), div_le_iff₀ (mul_pos c0 C0)]
  have h1 : |(n' - n) * C - n * (c' - C)| ≤ 4 * u * n * C := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos C0, abs_of_nonneg n0]
    have a := mul_le_mul_of_nonneg_right en C0.le
    have b := mul_le_mul_of_nonneg_left ec n0
    linarith
  refine h1.trans ?_
  have h2 : 4 * u * n * C ≤ 4 * u * C * C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left nC (by linarith)) C0.le
  have h3 : (99 / 100) * C ≤ c' := by
    have := (abs_le.1 ec).1
    linarith
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 C0.le) (show 0 ≤ 5 * u by linarith)
  have h5 : (0 : ℝ) ≤ u * (C * C) := mul_nonneg u0.le (mul_nonneg C0.le C0.le)
  have e1 : 5 * u * (99 / 100 * C * C) = 4 * u * C * C + 95 / 100 * (u * (C * C)) := by ring
  linarith

private lemma pole_sum (M : ArithModel) {A B : Float64Val} {x y : ℝ} (C0 : 0 < x + y) (ae : |A.val - x| ≤ u * x)
    (be : |B.val - y| ≤ u * y) (sv : (M.add_rn A B).val = M.rn (A.val + B.val))
    (se : |(M.add_rn A B).val - (A.val + B.val)| ≤ u * (A.val + B.val)) :
    |(M.add_rn A B).val - (x + y)| ≤ 3 * u * (x + y) := by
  have u0 := u_pos
  have us := u_small
  have ae' := abs_le.1 ae
  have be' := abs_le.1 be
  have t := abs_sub_le (M.add_rn A B).val (A.val + B.val) (x + y)
  have t2 : |A.val + B.val - (x + y)| ≤ u * (x + y) := by
    rw [abs_le]
    constructor <;> linarith [ae'.1, ae'.2, be'.1, be'.2]
  have t3 : u * (A.val + B.val) ≤ u * ((1 + u) * (x + y)) := by
    refine mul_le_mul_of_nonneg_left ?_ u0.le
    have := (abs_le.1 t2).2
    linarith
  have t4 : u * ((1 + u) * (x + y)) ≤ 2 * u * (x + y) := by
    have h1 : u * (1 + u) ≤ 2 * u := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 C0.le
    linarith
  linarith

private lemma pole_ratios {L r : ℝ} (L1 : 10 ≤ L) (L2 : L ≤ 100) (r1 : 10 ≤ r) (r2 : r ≤ 200) :
    0 ≤ r ^ 2 / (L ^ 2 + r ^ 2) ∧ r ^ 2 / (L ^ 2 + r ^ 2) ≤ 1 ∧ 1 / 21 ≤ r * L / (L ^ 2 + r ^ 2) ∧
      r * L / (L ^ 2 + r ^ 2) ≤ 1 / 2 := by
  have C0 : 0 < L ^ 2 + r ^ 2 := add_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)
  refine ⟨div_nonneg (sq_nonneg _) C0.le, ?_, ?_, ?_⟩
  · rw [div_le_one C0]; linarith [sq_nonneg L]
  · rw [le_div_iff₀ C0]
    have h1 : 0 ≤ 20 * L - r := by linarith
    have h2 : 0 ≤ 20 * r - L := by linarith
    nlinarith [mul_nonneg h1 h2]
  · rw [div_le_iff₀ C0]; nlinarith [sq_nonneg (L - r)]

private lemma pole_one (M : ArithModel) {S : Float64Val} (sf : S.IsFin) (S1 : 1 ≤ S.val) (S2 : S.val ≤ 10 ^ 30)
    (n : Float64Val) (t : ℝ)
    (f : Float64Val) : n.IsFin → 0 ≤ t → t ≤ 1 → |n.val / S.val - t| ≤ 5 * u → f ∈ numpy_div n S →
      f.IsFin ∧ |f.val - t| ≤ 10 * u := by
  have u0 := u_pos
  have us := u_small
  intro nf' t0 t1 close hf
  have qb : |n.val / S.val| ≤ 101 / 100 := by
    have := abs_sub_abs_le_abs_sub (n.val / S.val) t
    rw [abs_of_nonneg t0] at this
    linarith
  have Sa : |S.val| = S.val := abs_of_nonneg (zero_le_one.trans S1)
  have Slo : (1 : ℝ) / 10 ^ 30 ≤ |S.val| := by
    rw [Sa]
    exact le_trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) S1
  obtain ⟨ff, fe⟩ := div_close hf nf' sf Slo (Sa.le.trans S2) (qb.trans (le_trans (by norm_num : (101 : ℝ) / 100 ≤ 2 ^ 1)
    (pow_le_pow_right₀ one_le_two (by norm_num))))
  refine ⟨ff, ?_⟩
  have t2 := abs_sub_le f.val (n.val / S.val) t
  have h1 := mul_le_mul_of_nonneg_left qb (show (0 : ℝ) ≤ 4 * u by linarith)
  have : etaMin ≤ u / 2 := by
    refine etaMin_tiny.trans ?_
    have h2 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 30 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h2.trans (by rw [two_u_nat]; norm_num)
  linarith

/-- `c2` and `pole` of `t_bounds`. -/
private lemma pole_spec (M : ArithModel) {L0 rc pre pim : Float64Val} (Lf : L0.IsFin) (rf : rc.IsFin)
    (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100) (r1 : 10 ≤ rc.val) (r2 : rc.val ≤ 200)
    (hre : pre ∈ numpy_div (M.mul_rn rc rc) (M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc)))
    (him : pim ∈ numpy_div (M.mul_rn rc L0) (M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc))) :
    let C := L0.val ^ 2 + rc.val ^ 2
    (M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc)).IsFin ∧
    |(M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc)).val - C| ≤ 3 * u * C ∧ 200 ≤ C ∧ C ≤ 50000 ∧
    pre.IsFin ∧ |pre.val - rc.val ^ 2 / C| ≤ 10 * u ∧ pim.IsFin ∧ |pim.val - rc.val * L0.val / C| ≤ 10 * u ∧
    1 / 21 ≤ rc.val * L0.val / C ∧ rc.val * L0.val / C ≤ 1 / 2 ∧ 0 ≤ rc.val ^ 2 / C ∧ rc.val ^ 2 / C ≤ 1 := by
  intro C
  have u0 := u_pos
  have us := u_small
  have uu : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  have CL : C = L0.val ^ 2 + rc.val ^ 2 := rfl
  have L00 : 0 ≤ L0.val := by linarith
  have r00 : 0 ≤ rc.val := by linarith
  have LL : 100 ≤ L0.val * L0.val ∧ L0.val * L0.val ≤ 10000 :=
    ⟨le_trans (by norm_num) (mul_le_mul L1 L1 (by norm_num) L00),
      (mul_le_mul L2 L2 L00 (by norm_num)).trans (by norm_num)⟩
  have rr : 100 ≤ rc.val * rc.val ∧ rc.val * rc.val ≤ 40000 :=
    ⟨le_trans (by norm_num) (mul_le_mul r1 r1 (by norm_num) r00),
      (mul_le_mul r2 r2 r00 (by norm_num)).trans (by norm_num)⟩
  have rL : 100 ≤ rc.val * L0.val ∧ rc.val * L0.val ≤ 20000 :=
    ⟨le_trans (by norm_num) (mul_le_mul r1 L1 (by norm_num) r00),
      (mul_le_mul r2 L2 L00 (by norm_num)).trans (by norm_num)⟩
  have C1 : 200 ≤ C := by rw [CL, sq, sq]; linarith [LL.1, rr.1]
  have C2 : C ≤ 50000 := by rw [CL, sq, sq]; linarith [LL.2, rr.2]
  have C0 : 0 < C := by linarith
  have big : ∀ {x : ℝ}, 100 ≤ x → 1 / 10 ^ 60 ≤ x := fun h =>
    le_trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))) (le_trans (by norm_num) h)
  have mulr : ∀ (a b : Float64Val), a.IsFin → b.IsFin → 100 ≤ a.val * b.val → a.val * b.val ≤ 40000 →
      (M.mul_rn a b).IsFin ∧ |(M.mul_rn a b).val - a.val * b.val| ≤ u * (a.val * b.val) := by
    intro a b af bf lo hi
    obtain ⟨f, v⟩ := mul2 M af bf (abs_le300 (le_trans (by norm_num) lo) (hi.trans (by norm_num)))
    refine ⟨f, ?_⟩
    rw [v]
    exact rn_rel_err_pos M (normal_of (big lo))
  obtain ⟨af, ae⟩ := mulr L0 L0 Lf Lf LL.1 (LL.2.trans (by norm_num))
  obtain ⟨bf, be⟩ := mulr rc rc rf rf rr.1 rr.2
  obtain ⟨nf, ne⟩ := mulr rc L0 rf Lf rL.1 (rL.2.trans (by norm_num))
  generalize M.mul_rn L0 L0 = A at hre him af ae ⊢
  generalize M.mul_rn rc rc = B at hre him bf be ⊢
  generalize M.mul_rn rc L0 = N at him nf ne
  have ae' := abs_le.1 ae
  have be' := abs_le.1 be
  have uL : u * (L0.val * L0.val) ≤ 1 / 100 * (L0.val * L0.val) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [LL.1])
  have ur : u * (rc.val * rc.val) ≤ 1 / 100 * (rc.val * rc.val) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [rr.1])
  have sumlo : 100 ≤ A.val + B.val := by linarith [LL.1, rr.1]
  have sumhi : A.val + B.val ≤ 60000 := by linarith [LL.2, rr.2]
  obtain ⟨sf, sv⟩ := add2 M af bf (abs_le300 (le_trans (by norm_num) sumlo) (sumhi.trans (by norm_num)))
  have se := rn_rel_err_pos M (normal_of (big sumlo))
  rw [← sv] at se
  have ce : |(M.add_rn A B).val - C| ≤ 3 * u * C := by
    rw [CL, sq, sq]
    rw [CL, sq, sq] at C0
    exact pole_sum M C0 ae be sv se
  refine ⟨sf, ce, C1, C2, ?_⟩
  generalize M.add_rn A B = S at hre him sf ce
  obtain ⟨S1, S2⟩ : 1 ≤ S.val ∧ S.val ≤ 10 ^ 30 := by
    have h1 := (abs_le.1 ce).1
    have h1' := (abs_le.1 ce).2
    have h2 : 3 * u * C ≤ 1 / 100 * C := mul_le_mul_of_nonneg_right (by linarith) C0.le
    have h3 : (100000 : ℝ) ≤ 10 ^ 30 := by norm_num
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p0, p1, q0, q1⟩ : 0 ≤ rc.val ^ 2 / C ∧ rc.val ^ 2 / C ≤ 1 ∧ 1 / 21 ≤ rc.val * L0.val / C ∧
      rc.val * L0.val / C ≤ 1 / 2 := by rw [CL]; exact pole_ratios L1 L2 r1 r2
  have eb : |B.val - rc.val ^ 2| ≤ u * rc.val ^ 2 := by rw [sq]; exact be
  have c1 := quot_close (sq_nonneg _) (by rw [CL]; linarith [sq_nonneg L0.val]) C0 eb ce
  have c2 := quot_close (le_trans (by norm_num) rL.1)
    (show rc.val * L0.val ≤ C by rw [CL]; nlinarith [sq_nonneg (L0.val - rc.val), rL.1]) C0 ne ce
  have one : ∀ (n : Float64Val) (t : ℝ) (f : Float64Val), n.IsFin → 0 ≤ t → t ≤ 1 → |n.val / S.val - t| ≤ 5 * u →
      f ∈ numpy_div n S → f.IsFin ∧ |f.val - t| ≤ 10 * u :=
    fun n t f => pole_one M sf S1 S2 n t f
  obtain ⟨o1, o2⟩ := one B _ pre bf p0 p1 c1 hre
  obtain ⟨o3, o4⟩ := one N _ pim nf (le_trans (by norm_num) q0) (q1.trans (by norm_num)) c2 him
  exact ⟨o1, o2, o3, o4, q0, q1, p0, p1⟩

private lemma two_le_foci (z : ℂ) : 2 ≤ ellipse.foci z := by
  unfold ellipse.foci
  have h := norm_sub_le (z + 1) (z - 1)
  have e : z + 1 - (z - 1) = 2 := by ring
  rw [e, Complex.norm_two] at h
  linarith

private lemma foci_scale {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : ellipse.foci ((t : ℂ) * z) ≤ ellipse.foci z := by
  have two := two_le_foci z
  have one : ∀ e : ℂ, ‖e‖ = 1 → ‖(t : ℂ) * z - e‖ ≤ t * ‖z - e‖ + (1 - t) := by
    intro e he
    have d : (t : ℂ) * z - e = (t : ℂ) * (z - e) - ((1 - t : ℝ) : ℂ) * e := by push_cast; ring
    rw [d]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, he, Real.norm_of_nonneg t0,
      Real.norm_of_nonneg (by linarith), mul_one]
  have a := one 1 norm_one
  have b := one (-1) (by rw [norm_neg, norm_one])
  rw [sub_neg_eq_add, sub_neg_eq_add] at b
  unfold ellipse.foci at two ⊢
  have h := mul_le_mul_of_nonneg_left two (show 0 ≤ 1 - t by linarith)
  linarith

private lemma foci_near (p q : ℂ) : ellipse.foci p ≤ ellipse.foci q + 2 * ‖p - q‖ := by
  unfold ellipse.foci
  have a := norm_le_norm_add_norm_sub' (p - 1) (q - 1)
  have b := norm_le_norm_add_norm_sub' (p + 1) (q + 1)
  have e1 : p - 1 - (q - 1) = p - q := by ring
  have e2 : p + 1 - (q + 1) = p - q := by ring
  rw [e1] at a
  rw [e2] at b
  linarith

/-- The test `outside` of `t_bounds`: if it holds, `π₀` is not the image of a point of the region. -/
private lemma pole_out (M : ArithModel) {g σ pre pim zre zim z1 z2 T : Float64Val} {m h p q a : ℝ}
    (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8) (gf : g.IsFin) (gm : |g.val - m| ≤ u * m) (m0 : 0 ≤ m) (m1 : m ≤ 1)
    (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1) (sl : (1 + 9000 * u) * h ≤ σ.val)
    (su : σ.val ≤ (1 + 9012 * u) * h) (pref : pre.IsFin) (prep : |pre.val - p| ≤ 10 * u) (pimf : pim.IsFin)
    (pimp : |pim.val - q| ≤ 10 * u) (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 1 / 21 ≤ q) (q1 : q ≤ 1 / 2)
    (hre : zre ∈ numpy_div (M.sub_rn pre g) σ) (him : zim ∈ numpy_div pim σ)
    (hz1 : z1 ∈ numpy_abs_small (M.sub_rn zre float64One, zim)) (hz2 : z2 ∈ numpy_abs_small (M.add_rn zre float64One, zim))
    (Tf : T.IsFin) (Tlo : (1 + 999 / 10 ^ 12) * (2 * a) ≤ T.val) (test : Float64Val.lt T (M.add_rn z1 z2))
    (ζ : ℂ) (hz : ellipse.foci ζ ≤ 2 * a) : (m : ℂ) + h * ζ ≠ ⟨p, q⟩ := by
  intro e
  have u0 := u_pos
  have us := u_small
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have re : ζ.re = (p - m) / h := by
    have := congrArg Complex.re e
    simp at this
    rw [eq_div_iff h00.ne']; linarith
  have im : ζ.im = q / h := by
    have := congrArg Complex.im e
    simp at this
    rw [eq_div_iff h00.ne']; linarith
  have q00 : 0 < q := lt_of_lt_of_le (by norm_num) q0
  have big : 1 / 168 ≤ h := by
    have s := ellipse.im_sq_le_of_foci hz
    rw [im] at s
    have s2 : (q / h) ^ 2 ≤ a ^ 2 := s.trans (by linarith)
    have s3 := (sq_le_sq₀ (div_nonneg q00.le h00.le) (by linarith)).1 s2
    rw [div_le_iff₀ h00] at s3
    have s4 := mul_le_mul_of_nonneg_right a8 h00.le
    linarith
  have hs : h ≤ σ.val := le_trans (le_mul_of_one_le_left h00.le (by linarith)) sl
  have s168 : 1 / 168 ≤ σ.val := big.trans hs
  have s0 : 0 < σ.val := lt_of_lt_of_le h00 hs
  have s2 : σ.val ≤ 2 := by
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 9012 * u by linarith)
    linarith
  set k := 1 / σ.val with hk
  have k0 : 0 ≤ k := by positivity
  have k168 : k ≤ 168 := by
    rw [hk, div_le_iff₀ s0]
    linarith
  have um : u * m ≤ u := mul_le_of_le_one_right u0.le m1
  have gm' := abs_le.1 gm
  have prep' := abs_le.1 prep
  have pimp' := abs_le.1 pimp
  have gb : |g.val| ≤ 2 := abs_le.2 ⟨by linarith [gm'.1], by linarith [gm'.2]⟩
  have preb : |pre.val| ≤ 2 := abs_le.2 ⟨by linarith [prep'.1], by linarith [prep'.2]⟩
  have db : |pre.val - g.val| ≤ 4 := (abs_sub _ _).trans (by linarith)
  obtain ⟨df, dv⟩ := sub2 M pref gf (abs_le300' (db.trans (by norm_num)))
  have de : |(M.sub_rn pre g).val - (p - m)| ≤ 16 * u := by
    have r : |M.rn (pre.val - g.val) - (pre.val - g.val)| ≤ u * 4 + etaMin := by
      refine (abs_rn_sub_le M _).trans ?_
      have := mul_le_mul_of_nonneg_left db u0.le
      linarith [etaMin_nonneg]
    have t := abs_sub_le (M.sub_rn pre g).val (pre.val - g.val) (p - m)
    have t2 : |pre.val - g.val - (p - m)| ≤ 11 * u := abs_le.2
      ⟨by linarith [gm'.2, prep'.1], by linarith [gm'.1, prep'.2]⟩
    rw [dv] at t ⊢
    have := eta_u
    linarith
  generalize M.sub_rn pre g = D at hre df de
  have u16 : 16 * u ≤ 1 := by linarith
  have Db : |D.val| ≤ 2 := by
    have t := abs_sub_abs_le_abs_sub D.val (p - m)
    have pm : |p - m| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have u10 : 16 * u ≤ 1 / 2 := by linarith
    linarith
  have q1' : |D.val / σ.val| ≤ 336 := by
    rw [div_eq_mul_one_div, ← hk, abs_mul, abs_of_nonneg k0]
    exact (mul_le_mul Db k168 k0 (by norm_num)).trans (by norm_num)
  have pimb : |pim.val| ≤ 51 / 100 := abs_le.2 ⟨by linarith [pimp'.1], by linarith [pimp'.2]⟩
  have q2' : |pim.val / σ.val| ≤ 90 := by
    rw [div_eq_mul_one_div, ← hk, abs_mul, abs_of_nonneg k0]
    exact (mul_le_mul pimb k168 k0 (by norm_num)).trans (by norm_num)
  have p9 : (336 : ℝ) ≤ 2 ^ 100 := le_trans (by norm_num : (336 : ℝ) ≤ 2 ^ 9)
    (pow_le_pow_right₀ one_le_two (by norm_num))
  have slo : (1 : ℝ) / 10 ^ 30 ≤ |σ.val| := by
    rw [abs_of_pos s0]
    exact le_trans (by norm_num) s168
  have shi : |σ.val| ≤ 10 ^ 30 := by
    rw [abs_of_pos s0]
    exact s2.trans (by norm_num)
  obtain ⟨xf, xe⟩ := div_close hre df sf slo shi (q1'.trans p9)
  obtain ⟨yf, ye⟩ := div_close him pimf sf slo shi (q2'.trans (le_trans (by norm_num) p9))
  have xe' : |zre.val - (p - m) / σ.val| ≤ 4200 * u := by
    have t := abs_sub_le zre.val (D.val / σ.val) ((p - m) / σ.val)
    have t2 : |D.val / σ.val - (p - m) / σ.val| ≤ 16 * u * 168 := by
      rw [← sub_div, div_eq_mul_one_div, ← hk, abs_mul, abs_of_nonneg k0]
      exact mul_le_mul de k168 k0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left q1' (show (0 : ℝ) ≤ 4 * u by linarith)
    have := eta_u
    linarith
  have ye' : |zim.val - q / σ.val| ≤ 2100 * u := by
    have t := abs_sub_le zim.val (pim.val / σ.val) (q / σ.val)
    have t2 : |pim.val / σ.val - q / σ.val| ≤ 10 * u * 168 := by
      rw [← sub_div, div_eq_mul_one_div, ← hk, abs_mul, abs_of_nonneg k0]
      exact mul_le_mul pimp k168 k0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left q2' (show (0 : ℝ) ≤ 4 * u by linarith)
    have := eta_u
    linarith
  set P : ℂ := ⟨zre.val, zim.val⟩ with hP
  set t := h / σ.val with ht
  have t0 : 0 ≤ t := div_nonneg h00.le s0.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one s0]; exact hs
  have scaled : ‖P - (t : ℂ) * ζ‖ ≤ 6300 * u := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have r1 : (P - (t : ℂ) * ζ).re = zre.val - (p - m) / σ.val := by
      simp [hP, re, ht]
      field_simp
    have r2 : (P - (t : ℂ) * ζ).im = zim.val - q / σ.val := by
      simp [hP, im, ht]
      field_simp
    rw [r1, r2]
    linarith
  have fP : ellipse.foci P ≤ 2 * a + 12600 * u := by
    have a' := foci_near P ((t : ℂ) * ζ)
    have b' := foci_scale (z := ζ) t0 t1
    linarith
  have zreb : |zre.val| ≤ 400 := by
    have t' := abs_sub_abs_le_abs_sub zre.val (p - m)
    have t2 := abs_sub_abs_le_abs_sub zre.val ((p - m) / σ.val)
    have pm : |(p - m) / σ.val| ≤ 168 := by
      rw [div_eq_mul_one_div, ← hk, abs_mul, abs_of_nonneg k0]
      have pm1 : |p - m| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      exact (mul_le_mul pm1 k168 k0 (by norm_num)).trans (by norm_num)
    have : 4200 * u ≤ 1 := by linarith
    linarith
  have zimb : |zim.val| ≤ 100 := by
    have t2 := abs_sub_abs_le_abs_sub zim.val (q / σ.val)
    have pm : |q / σ.val| ≤ 90 := by
      rw [div_eq_mul_one_div, ← hk, abs_mul, abs_of_nonneg k0, abs_of_pos q00]
      exact (mul_le_mul q1 k168 k0 (by norm_num)).trans (by norm_num)
    have : 2100 * u ≤ 1 := by linarith
    linarith
  -- the two moduli
  have side : ∀ (s z : Float64Val) (c : ℝ), |c| = 1 → s.IsFin → s.val = M.rn (zre.val + c) →
      z ∈ numpy_abs_small (s, zim) → z.IsFin ∧ z.val ≤ (1 + 1000 * u) * (‖P + (c : ℂ)‖ + 450 * u) + 2 / 10 ^ 150 := by
    intro s z c hc sf' sv hzm
    have cb : |zre.val + c| ≤ 401 := (abs_add_le _ _).trans (by linarith)
    have se : |s.val - (zre.val + c)| ≤ 450 * u := by
      rw [sv]
      refine (abs_rn_sub_le M _).trans ?_
      have h1' := mul_le_mul_of_nonneg_left cb u0.le
      have := eta_u
      have := etaMin_nonneg
      linarith
    have sb : |s.val| ≤ 402 := by
      have := abs_sub_abs_le_abs_sub s.val (zre.val + c)
      have : 450 * u ≤ 1 := by linarith
      linarith
    have nb : ‖ComplexF.val (s, zim)‖ ≤ 600 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |s.val| + |zim.val| ≤ 600
      linarith
    obtain ⟨zf, -, -, zhi⟩ := mod_spec hzm ⟨sf', yf⟩ (nb.trans (le_trans (by norm_num : (600 : ℝ) ≤ 2 ^ 10)
      (pow_le_pow_right₀ one_le_two (by norm_num))))
    refine ⟨zf, zhi.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith)) le_rfl)⟩
    have d := norm_le_norm_add_norm_sub' (ComplexF.val (s, zim)) (P + (c : ℂ))
    have d2 : ‖ComplexF.val (s, zim) - (P + (c : ℂ))‖ ≤ 450 * u := by
      have e' : ComplexF.val (s, zim) - (P + (c : ℂ)) = ((s.val - (zre.val + c) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ComplexF.val, hP]
      rw [e', Complex.norm_real, Real.norm_eq_abs]
      exact se
    linarith
  have s1d : |zre.val - float64One.val| ≤ 2 ^ 300 := by
    rw [one_fin.2]
    exact abs_le300' (((abs_sub _ _).trans (by rw [abs_one]; linarith : _ ≤ (401 : ℝ))).trans (by norm_num))
  have s2d : |zre.val + float64One.val| ≤ 2 ^ 300 := by
    rw [one_fin.2]
    exact abs_le300' (((abs_add_le _ _).trans (by rw [abs_one]; linarith : _ ≤ (401 : ℝ))).trans (by norm_num))
  obtain ⟨s1f, s1v⟩ := sub2 M xf one_fin.1 s1d
  obtain ⟨s2f, s2v⟩ := add2 M xf one_fin.1 s2d
  rw [one_fin.2] at s1v s2v
  obtain ⟨z1f, z1b⟩ := side _ z1 (-1) (by rw [abs_neg, abs_one]) s1f (by rw [s1v, sub_eq_add_neg]) hz1
  obtain ⟨z2f, z2b⟩ := side _ z2 1 abs_one s2f s2v hz2
  have z10 := hz1.1.1.2 z1f
  have z20 := hz2.1.1.2 z2f
  have c1 : P + ((-1 : ℝ) : ℂ) = P - 1 := by push_cast; ring
  have c2 : P + ((1 : ℝ) : ℂ) = P + 1 := by push_cast; ring
  rw [c1] at z1b
  rw [c2] at z2b
  have tiny : (2 : ℝ) / 10 ^ 150 ≤ u := by
    have h1' : (2 : ℝ) / 10 ^ 150 ≤ 1 / 10 ^ 30 := by
      have e1 : (2 : ℝ) / 10 ^ 150 = 2 * (1 / 10 ^ 120) * (1 / 10 ^ 30) := by
        rw [mul_assoc, div_mul_div_comm, one_mul, ← pow_add, mul_one_div]
      have e2 : (1 : ℝ) / 10 ^ 120 ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
          (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      rw [e1]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    exact h1'.trans (by rw [two_u_nat]; norm_num)
  have fsum : ‖P - 1‖ + ‖P + 1‖ ≤ 2 * a + 12600 * u := fP
  have sumb : z1.val + z2.val ≤ 2 * a + 31000 * u := by
    have n1 := norm_nonneg (P - 1)
    have n2 := norm_nonneg (P + 1)
    have h2 : (1 + 1000 * u) * (‖P - 1‖ + 450 * u) + (1 + 1000 * u) * (‖P + 1‖ + 450 * u)
        ≤ (1 + 1000 * u) * (2 * a + 13500 * u) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (1 + 1000 * u) * (2 * a + 13500 * u)
        = 2 * a + 13500 * u + 2000 * u * a + 13500000 * (u * u) := by ring
    have h4 : 2000 * u * a ≤ 2000 * u * 8 := mul_le_mul_of_nonneg_left a8 (by linarith)
    have h5 : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    linarith
  obtain ⟨tf, tv⟩ := add2 M z1f z2f (abs_le300 (by linarith)
    (le_trans (sumb.trans (by linarith : 2 * a + 31000 * u ≤ 17)) (by norm_num)))
  have r : (M.add_rn z1 z2).val ≤ 2 * a + 34000 * u := by
    rw [tv]
    refine (rn_above M (by linarith)).trans ?_
    have h1' := mul_le_mul_of_nonneg_left (show z1.val + z2.val ≤ 17 by linarith) u0.le
    have := eta_u
    linarith
  have lt := val_lt_of_lt Tf tf test
  have margin : 2 * a + 34000 * u ≤ (1 + 999 / 10 ^ 12) * (2 * a) := by
    have h1' : 34000 * u ≤ 999 / 10 ^ 12 * (2 * (103 / 100)) :=
      le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left (show 2 * (103 / 100) ≤ 2 * a by linarith)
      (show (0 : ℝ) ≤ 999 / 10 ^ 12 by positivity)
    have e1 : (1 + 999 / 10 ^ 12) * (2 * a) = 2 * a + 999 / 10 ^ 12 * (2 * a) := by ring
    linarith
  linarith

/-! ### `t_bounds`: what one row of the table holds -/

private lemma conj_line (c d : ℝ) (z : ℂ) : ‖(c : ℂ) + (d : ℂ) * conj z‖ = ‖(c : ℂ) + (d : ℂ) * z‖ := by
  have e : (c : ℂ) + (d : ℂ) * conj z = conj ((c : ℂ) + (d : ℂ) * z) := by
    simp [map_add, map_mul, Complex.conj_ofReal]
  rw [e, Complex.norm_conj]

/-- A lower bound on the boundary is one on the region, if there is no zero or the bound is 0. -/
private lemma inside {a g : ℝ} (a1 : 1 < a) {F : ℂ → ℂ} (diff : ∀ z, DifferentiableAt ℂ F z)
    (sym : ∀ z, ‖F (conj z)‖ = ‖F z‖) (g0 : 0 ≤ g) (ne : g ≠ 0 → ∀ z, ellipse.foci z ≤ 2 * a → F z ≠ 0)
    (up : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, g ≤ ‖F (ellipse.point a φ)‖) {ζ : ℂ} (hz : ellipse.foci ζ ≤ 2 * a) :
    g ≤ ‖F ζ‖ := by
  by_cases h : g = 0
  · rw [h]; exact norm_nonneg _
  exact ellipse.le_norm_on a1 (fun z _ => diff z) sym (ne h) (lt_of_le_of_ne g0 (Ne.symm h)) up hz

/-- The computed `spread * A` of the two tests `inner_t`, `inner_s`: at least `(1 + 999·10⁻¹²)` times `h a`. -/
private lemma reach (M : ArithModel) {σ A : Float64Val} {h a : ℝ} (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h)
    (h1 : h ≤ 1) (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h) (Af : A.IsFin)
    (Alo : (1 + 999 / 10 ^ 12) * a ≤ A.val) (Ahi : A.val ≤ 2 * a) (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8) :
    (M.mul_rn σ A).IsFin ∧ (1 + 999 / 10 ^ 12) * ((1 + u) * (h * a)) ≤ (M.mul_rn σ A).val ∧
      (M.mul_rn σ A).val ≤ 20 := by
  have u0 := u_pos
  have us := u_small
  have uu : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  have a0 : 0 ≤ a := by linarith
  have h00 : 0 ≤ h := le_trans (by positivity) h0
  have ha : 0 ≤ h * a := mul_nonneg h00 a0
  have k9 : (1 : ℝ) ≤ 1 + 999 / 10 ^ 12 := le_add_of_nonneg_right (by positivity)
  have hs : h ≤ σ.val := le_trans (le_mul_of_one_le_left h00 (by linarith)) sl
  have s0 : 0 ≤ σ.val := h00.trans hs
  have s1 : σ.val ≤ 101 / 100 := by
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 9012 * u by linarith)
    linarith
  have aA : a ≤ A.val := le_trans (le_mul_of_one_le_left a0 k9) Alo
  have A0 : 0 ≤ A.val := a0.trans aA
  have sA : σ.val * A.val ≤ 17 :=
    le_trans (mul_le_mul s1 (by linarith : A.val ≤ 16) A0 (by norm_num)) (by norm_num)
  have sA0 : 0 ≤ σ.val * A.val := mul_nonneg s0 A0
  obtain ⟨vf, vv⟩ := mul2 M sf Af (abs_le300 sA0 (sA.trans (by norm_num)))
  have big : 1 / 10 ^ 60 ≤ σ.val * A.val := by
    have p : (125 : ℝ) / 10 ^ 9 * (103 / 100) ≤ σ.val * A.val :=
      mul_le_mul (h0.trans hs) (a1.trans aA) (by norm_num) s0
    refine le_trans ?_ p
    have : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 9 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (by norm_num)
  have r := rn_two_sided M big
  rw [← vv] at r
  refine ⟨vf, le_trans ?_ r.1, r.2.trans ?_⟩
  · have p : (1 + 9000 * u) * h * ((1 + 999 / 10 ^ 12) * a) ≤ σ.val * A.val :=
      mul_le_mul sl Alo (mul_nonneg (le_trans zero_le_one k9) a0) s0
    have k : 1 + u ≤ (1 - u) * (1 + 9000 * u) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right k (mul_nonneg (le_trans zero_le_one k9) ha)
    have h3 := mul_le_mul_of_nonneg_left p (show (0 : ℝ) ≤ 1 - u by linarith)
    have e1 : (1 + 999 / 10 ^ 12) * ((1 + u) * (h * a)) = (1 + u) * ((1 + 999 / 10 ^ 12) * (h * a)) := by ring
    have e2 : (1 - u) * (1 + 9000 * u) * ((1 + 999 / 10 ^ 12) * (h * a))
        = (1 - u) * ((1 + 9000 * u) * h * ((1 + 999 / 10 ^ 12) * a)) := by ring
    linarith
  · exact (mul_le_mul (show 1 + u ≤ 11 / 10 by linarith) sA sA0 (by norm_num)).trans (by norm_num)

/-- The test `inner_t` of the program: if it holds, the ellipse of the sub-cell stays right of 0. -/
private lemma inner_t (M : ArithModel) {g σ A : Float64Val} {m h a : ℝ} (gf : g.IsFin) (gm : |g.val - m| ≤ u * m)
    (m0 : 0 ≤ m) (m1 : m ≤ 2) (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h) (Af : A.IsFin)
    (Alo : (1 + 999 / 10 ^ 12) * a ≤ A.val) (Ahi : A.val ≤ 2 * a) (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8)
    (test : Float64Val.lt float64Zero (M.sub_rn g (M.mul_rn σ A))) : h * a < m := by
  by_contra c
  have c' : m ≤ h * a := not_lt.1 c
  have u0 := u_pos
  have us := u_small
  obtain ⟨vf, vlo, vhi⟩ := reach M sf h0 h1 sl su Af Alo Ahi a1 a8
  have ha : 0 ≤ h * a := mul_nonneg (le_trans (by positivity) h0) (by linarith)
  have um : u * m ≤ u * (h * a) := mul_le_mul_of_nonneg_left c' u0.le
  have um1 : u * m ≤ u * 2 := mul_le_mul_of_nonneg_left m1 u0.le
  have gm' := abs_le.1 gm
  have gv : g.val ≤ (M.mul_rn σ A).val := by
    refine le_trans ?_ vlo
    have h2 : (1 + u) * (h * a) ≤ (1 + 999 / 10 ^ 12) * ((1 + u) * (h * a)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) ha) (le_add_of_nonneg_right (by positivity))
    linarith [gm'.2]
  have v0 : 0 ≤ (M.mul_rn σ A).val :=
    le_trans (mul_nonneg (by positivity) (mul_nonneg (by linarith) ha)) vlo
  have g0 : -1 ≤ g.val := by linarith [gm'.1]
  have g2 : g.val ≤ 3 := by linarith [gm'.2]
  obtain ⟨df, dv⟩ := sub2 M gf vf (abs_le300' (le_trans (abs_le.2
    ⟨show -30 ≤ g.val - (M.mul_rn σ A).val by linarith, show g.val - (M.mul_rn σ A).val ≤ 30 by linarith⟩)
    (by norm_num)))
  have t := val_lt_of_lt zero_fin.1 df test
  rw [zero_fin.2, dv] at t
  have := rn_nonpos M (show g.val - (M.mul_rn σ A).val ≤ 0 by linarith)
  linarith

/-- The test `inner_s`: if it holds, the ellipse of the sub-cell stays left of 1. -/
private lemma inner_s (M : ArithModel) {g σ A : Float64Val} {m h a : ℝ} (gf : g.IsFin) (gm : |g.val - m| ≤ u * m)
    (m0 : 0 ≤ m) (m1 : m ≤ 1) (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h) (Af : A.IsFin)
    (Alo : (1 + 999 / 10 ^ 12) * a ≤ A.val) (Ahi : A.val ≤ 2 * a) (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8)
    (test : Float64Val.lt (M.add_rn g (M.mul_rn σ A)) float64One) : m + h * a < 1 := by
  by_contra c
  have c' : 1 ≤ m + h * a := not_lt.1 c
  have u0 := u_pos
  have us := u_small
  obtain ⟨vf, vlo, vhi⟩ := reach M sf h0 h1 sl su Af Alo Ahi a1 a8
  have h00 : 0 ≤ h := le_trans (by positivity) h0
  have ha : 0 ≤ h * a := mul_nonneg h00 (by linarith)
  have um : u * m ≤ u := mul_le_of_le_one_right u0.le m1
  have gm' := abs_le.1 gm
  have v0 : 0 ≤ (M.mul_rn σ A).val :=
    le_trans (mul_nonneg (by positivity) (mul_nonneg (by linarith) ha)) vlo
  have vlo' : h * a + 999 / 10 ^ 12 * (h * a) ≤ (M.mul_rn σ A).val := by
    refine le_trans ?_ vlo
    have h2 : h * a ≤ (1 + u) * (h * a) := le_mul_of_one_le_left ha (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 999 / 10 ^ 12 by positivity)
    have e : (1 + 999 / 10 ^ 12) * (h * a) = h * a + 999 / 10 ^ 12 * (h * a) := by ring
    linarith
  have gap : u ≤ 999 / 10 ^ 12 * (h * a) := by
    have p : (125 : ℝ) / 10 ^ 9 * (103 / 100) ≤ h * a := mul_le_mul h0 a1 (by norm_num) h00
    have h2 := mul_le_mul_of_nonneg_left p (show (0 : ℝ) ≤ 999 / 10 ^ 12 by positivity)
    refine le_trans ?_ h2
    rw [two_u_nat]; norm_num
  have sum : 1 ≤ g.val + (M.mul_rn σ A).val := by linarith [gm'.1]
  have g0 : -1 ≤ g.val := by linarith [gm'.1]
  have g2 : g.val ≤ 3 := by linarith [gm'.2]
  obtain ⟨df, dv⟩ := add2 M gf vf (abs_le300' (le_trans (abs_le.2
    ⟨show -30 ≤ g.val + (M.mul_rn σ A).val by linarith, show g.val + (M.mul_rn σ A).val ≤ 30 by linarith⟩)
    (by norm_num)))
  have t := val_lt_of_lt df one_fin.1 test
  rw [one_fin.2, dv] at t
  have h1' : M.rn 1 = 1 := rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  have := rn_mono M sum
  rw [h1'] at this
  linarith

private lemma row_tinv (M : ArithModel) {g σ R A gT : Float64Val} {T : Fin 32 → ComplexF}
    {modT : Fin 32 → Float64Val} {m h a : ℝ} (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8) (gf : g.IsFin)
    (gm : |g.val - m| ≤ u * m) (m0 : 0 ≤ m) (m1 : m ≤ 1) (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h)
    (Af : A.IsFin) (Alo : (1 + 999 / 10 ^ 12) * a ≤ A.val) (Ahi : A.val ≤ 2 * a)
    (Tf : ∀ k, (T k).IsFin) (Tb : ∀ k, |(T k).1.val| ≤ 20 ∧ |(T k).2.val| ≤ 10) (Rf : R.IsFin)
    (R00 : 0 ≤ R.val) (R1 : R.val ≤ 1 / 2)
    (cov : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖((m : ℂ) + (h : ℂ) * ellipse.point a φ) - (T k).val‖ ≤ R.val - 6 / 10 ^ 13)
    (hmodT : ∀ k, modT k ∈ numpy_abs_small (T k)) (hgT : gT ∈ _floor_at_zero M fun k => M.sub_rn (modT k) R)
    (test : Float64Val.lt float64Zero (M.sub_rn g (M.mul_rn σ A))) {ζ : ℂ} (hz' : ellipse.foci ζ ≤ 2 * a) :
    IsInv (_up M (inverse M gT)) ‖(m : ℂ) + (h : ℂ) * ζ‖ := by
  classical
  have u0 := u_pos
  have us := u_small
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have a1' : 1 < a := lt_of_lt_of_le (by norm_num) a1
  have a0 : 0 < a := one_pos.trans a1'
  have m2 : m ≤ 2 := m1.trans one_le_two
  have wn : ∀ z : ℂ, ellipse.foci z ≤ 2 * a → ‖(m : ℂ) + (h : ℂ) * z‖ ≤ m + h * a := by
    intro z hz''
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg m0, Real.norm_of_nonneg h00.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ellipse.norm_le_of_foci hz'') h00.le)
  have ha8 : h * a ≤ 8 := (mul_le_mul h1 a8 a0.le zero_le_one).trans (by norm_num)
  have line_d : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) + (h : ℂ) * z) z := fun z => by fun_prop
  have one_d : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => 1 - ((m : ℂ) + (h : ℂ) * z)) z := fun z => by fun_prop
  have line_s : ∀ z : ℂ, ‖(m : ℂ) + (h : ℂ) * conj z‖ = ‖(m : ℂ) + (h : ℂ) * z‖ := conj_line m h
  have one_s : ∀ z : ℂ, ‖1 - ((m : ℂ) + (h : ℂ) * conj z)‖ = ‖1 - ((m : ℂ) + (h : ℂ) * z)‖ := by
    intro z
    have e' : 1 - ((m : ℂ) + (h : ℂ) * conj z) = conj (1 - ((m : ℂ) + (h : ℂ) * z)) := by
      simp [map_add, map_mul, Complex.conj_ofReal]
    rw [e', Complex.norm_conj]
  have Tn : ∀ k, ‖(T k).val‖ ≤ 30 := by
    intro k
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(T k).1.val| + |(T k).2.val| ≤ 30
    linarith [(Tb k).1, (Tb k).2]
  have Tn' : ∀ k, ‖(T k).val‖ ≤ 1000 := fun k => (Tn k).trans (by norm_num)
  have inner := inner_t M gf gm m0 m2 sf h0 h1 sl su Af Alo Ahi a1 a8 test
  have fl : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, gT.IsFin ∧ 0 ≤ gT.val ∧
      gT.val ≤ ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ‖ ∧
      (gT.val = 0 ∨ 1 / 10 ^ 13 ≤ ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ‖) := by
    intro φ hφ
    obtain ⟨k, hk⟩ := cov φ hφ
    refine floor_le M hmodT Tf Tn' Rf R00 R1 (norm_nonneg _) ⟨k, ?_⟩ hgT
    have := near (c := 0) (z := (T k).val) hk (by rw [sub_zero, sub_self, norm_zero]; positivity)
    rwa [sub_zero] at this
  have f0 := fl 0 ⟨le_rfl, Real.pi_pos.le⟩
  have le : gT.val ≤ ‖(m : ℂ) + (h : ℂ) * ζ‖ := by
    refine inside a1' line_d line_s f0.2.1 (fun _ z hz'' e' => ?_) (fun φ hφ => (fl φ hφ).2.2.1) hz'
    have e2 : ‖(h : ℂ) * z‖ ≤ h * a := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h00.le]
      exact mul_le_mul_of_nonneg_left (ellipse.norm_le_of_foci hz'') h00.le
    have e3 : (h : ℂ) * z = -(m : ℂ) := by linear_combination e'
    rw [e3, norm_neg, Complex.norm_real, Real.norm_of_nonneg m0] at e2
    linarith
  refine inv_up M f0.1 f0.2.1 ((wn ζ hz').trans (le_trans (by linarith : m + h * a ≤ 10) (by norm_num)))
    (fun _ => le.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))

private lemma row_sinv (M : ArithModel) {g σ R A gS : Float64Val} {T : Fin 32 → ComplexF}
    {mod1T : Fin 32 → Float64Val} {m h a : ℝ} (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8) (gf : g.IsFin)
    (gm : |g.val - m| ≤ u * m) (m0 : 0 ≤ m) (m1 : m ≤ 1) (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h)
    (Af : A.IsFin) (Alo : (1 + 999 / 10 ^ 12) * a ≤ A.val) (Ahi : A.val ≤ 2 * a)
    (Tf : ∀ k, (T k).IsFin) (Tb : ∀ k, |(T k).1.val| ≤ 20 ∧ |(T k).2.val| ≤ 10) (Rf : R.IsFin)
    (R00 : 0 ≤ R.val) (R1 : R.val ≤ 1 / 2)
    (cov : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖((m : ℂ) + (h : ℂ) * ellipse.point a φ) - (T k).val‖ ≤ R.val - 6 / 10 ^ 13)
    (sT : ∀ k, ComplexF.IsFin ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) ∧
      ‖ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) - (1 - (T k).val)‖ ≤ 100 * u ∧
      ‖ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF)‖ ≤ 32)
    (hmod1T : ∀ k, mod1T k ∈ numpy_abs_small (M.sub_rn float64One (T k).1, (T k).2.neg))
    (hgS : gS ∈ _floor_at_zero M fun k => M.sub_rn (mod1T k) R)
    (test : Float64Val.lt (M.add_rn g (M.mul_rn σ A)) float64One) {ζ : ℂ} (hz' : ellipse.foci ζ ≤ 2 * a) :
    IsInv (_up M (inverse M gS)) ‖1 - ((m : ℂ) + (h : ℂ) * ζ)‖ := by
  classical
  have u0 := u_pos
  have us := u_small
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have a1' : 1 < a := lt_of_lt_of_le (by norm_num) a1
  have a0 : 0 < a := one_pos.trans a1'
  have m2 : m ≤ 2 := m1.trans one_le_two
  have wn : ∀ z : ℂ, ellipse.foci z ≤ 2 * a → ‖(m : ℂ) + (h : ℂ) * z‖ ≤ m + h * a := by
    intro z hz''
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg m0, Real.norm_of_nonneg h00.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ellipse.norm_le_of_foci hz'') h00.le)
  have ha8 : h * a ≤ 8 := (mul_le_mul h1 a8 a0.le zero_le_one).trans (by norm_num)
  have line_d : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) + (h : ℂ) * z) z := fun z => by fun_prop
  have one_d : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => 1 - ((m : ℂ) + (h : ℂ) * z)) z := fun z => by fun_prop
  have line_s : ∀ z : ℂ, ‖(m : ℂ) + (h : ℂ) * conj z‖ = ‖(m : ℂ) + (h : ℂ) * z‖ := conj_line m h
  have one_s : ∀ z : ℂ, ‖1 - ((m : ℂ) + (h : ℂ) * conj z)‖ = ‖1 - ((m : ℂ) + (h : ℂ) * z)‖ := by
    intro z
    have e' : 1 - ((m : ℂ) + (h : ℂ) * conj z) = conj (1 - ((m : ℂ) + (h : ℂ) * z)) := by
      simp [map_add, map_mul, Complex.conj_ofReal]
    rw [e', Complex.norm_conj]
  have inner := inner_s M gf gm m0 m1 sf h0 h1 sl su Af Alo Ahi a1 a8 test
  have fl : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, gS.IsFin ∧ 0 ≤ gS.val ∧
      gS.val ≤ ‖1 - ((m : ℂ) + (h : ℂ) * ellipse.point a φ)‖ ∧
      (gS.val = 0 ∨ 1 / 10 ^ 13 ≤ ‖1 - ((m : ℂ) + (h : ℂ) * ellipse.point a φ)‖) := by
    intro φ hφ
    obtain ⟨k, hk⟩ := cov φ hφ
    refine floor_le M hmod1T (fun k => (sT k).1) (fun k => (sT k).2.2.trans (by norm_num)) Rf R00 R1
      (norm_nonneg _) ⟨k, ?_⟩ hgS
    have := near (c := 1) (z := -ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF)) hk (by
      have e2 : -ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) - ((T k).val - 1)
          = -(ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) - (1 - (T k).val)) := by ring
      rw [e2, norm_neg]; exact (sT k).2.1)
    rw [norm_neg, norm_sub_rev] at this
    exact this
  have f0 := fl 0 ⟨le_rfl, Real.pi_pos.le⟩
  have le : gS.val ≤ ‖1 - ((m : ℂ) + (h : ℂ) * ζ)‖ := by
    refine inside a1' one_d one_s f0.2.1 (fun _ z hz'' e' => ?_) (fun φ hφ => (fl φ hφ).2.2.1) hz'
    have e2 : ‖(h : ℂ) * z‖ ≤ h * a := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h00.le]
      exact mul_le_mul_of_nonneg_left (ellipse.norm_le_of_foci hz'') h00.le
    have e3 : (h : ℂ) * z = ((1 - m : ℝ) : ℂ) := by push_cast; linear_combination -e'
    rw [e3, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at e2
    linarith
  have sn : ‖1 - ((m : ℂ) + (h : ℂ) * ζ)‖ ≤ 10 ^ 40 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    exact (add_le_add le_rfl (wn ζ hz')).trans (le_trans (by linarith : 1 + (m + h * a) ≤ 11) (by norm_num))
  exact inv_up M f0.1 f0.2.1 sn (fun _ => le.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))

private lemma row_ellR (M : ArithModel) {mid half R ellMax : Float64Val} {T : Fin 32 → ComplexF}
    {ell : Fin 32 → Float64Val} {m h mc hc a : ℝ} (a1 : 103 / 100 ≤ a) (h0 : 125 / 10 ^ 9 ≤ h)
    (mf : mid.IsFin) (me : |mid.val - mc| ≤ u * mc) (mc0 : 0 ≤ mc) (mc1 : mc ≤ 1) (hf : half.IsFin)
    (he : |half.val - hc| ≤ u * hc) (hhc : h ≤ hc) (hc1 : hc ≤ 1) (Tf : ∀ k, (T k).IsFin)
    (Tb : ∀ k, |(T k).1.val| ≤ 20 ∧ |(T k).2.val| ≤ 10) (Rf : R.IsFin) (R0 : 1 / 10 ^ 9 ≤ R.val)
    (R1 : R.val ≤ 1 / 2)
    (cov : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖((m : ℂ) + (h : ℂ) * ellipse.point a φ) - (T k).val‖ ≤ R.val - 6 / 10 ^ 13)
    (hell : ∀ k, ∃ c, c ∈ numpy_cdiv (M.sub_rn (T k).1 mid, (T k).2) half ∧
      ell k ∈ bernstein_radius_small M c (M.div_rn R half))
    (hellMax : ellMax ∈ Assume.torch.max ell) {ζ : ℂ} (hz' : ellipse.foci ζ ≤ 2 * a) :
    ellMax.IsFin ∧ ∀ n : ℕ, ‖(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval
      (((m : ℂ) + (h : ℂ) * ζ - (mc : ℂ)) / (hc : ℂ))‖ ≤ ellMax.val ^ n := by
  have u0 := u_pos
  have us := u_small
  have a1' : 1 < a := lt_of_lt_of_le (by norm_num) a1
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have hc7 : 1 / 10 ^ 7 ≤ hc := le_trans (le_trans (by norm_num) h0) hhc
  have hc0 : 0 < hc := h00.trans_le hhc
  have R00 : 0 ≤ R.val := le_trans (by positivity) R0
  have up_of : ∀ (F : ℂ → ℂ), (∀ z, DifferentiableAt ℂ F z) → (∀ z, ‖F (conj z)‖ = ‖F z‖) → ∀ B : ℝ,
      (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ‖F (ellipse.point a φ)‖ ≤ B) → ‖F ζ‖ ≤ B :=
    fun F d s B up => ellipse.norm_le_on a1' (fun z _ => d z) s up hz'
  have ellk : ∀ k, (ell k).IsFin ∧ 1 ≤ (ell k).val ∧ ∀ z : ℂ,
      ‖z - ((T k).val - (mc : ℂ)) / (hc : ℂ)‖ ≤ (R.val - 5 / 10 ^ 13) / hc →
      ∀ n : ℕ, ‖(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval z‖ ≤ (ell k).val ^ n := by
    intro k
    obtain ⟨c, hcd, hb⟩ := hell k
    obtain ⟨cf, cn, ce⟩ := cdiv_close M (B := 20) (Tf k) (Tb k).1 ((Tb k).2.trans (by norm_num)) (by norm_num)
      (by norm_num) mf me mc0 mc1 hf he (le_trans (by norm_num) hc7) hc1 hcd
    have he' := abs_le.1 he
    have uhc : u * hc ≤ 1 / 100 * hc := mul_le_mul_of_nonneg_right (by linarith) hc0.le
    have d0 : 0 < half.val := by linarith [he'.1]
    have dlo : 99 / 100 * hc ≤ half.val := by linarith [he'.1]
    have dhi : half.val ≤ (1 + u) * hc := by linarith [he'.2]
    have qb : |R.val / half.val| ≤ 10 ^ 8 := by
      rw [abs_of_nonneg (div_nonneg R00 d0.le), div_le_iff₀ d0]
      have h2 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hc7 (by norm_num : (0 : ℝ) ≤ 99 / 100)) dlo)
        (show (0 : ℝ) ≤ 10 ^ 8 by positivity)
      refine R1.trans (le_trans ?_ h2)
      norm_num
    obtain ⟨rf', rv⟩ := div_ok M Rf hf d0.ne' (qb.trans (le_trans (by norm_num : (10 : ℝ) ^ 8 ≤ 2 ^ 30)
      (pow_le_pow_right₀ one_le_two (by norm_num))))
    have qlo : 1 / 10 ^ 60 ≤ R.val / half.val := by
      rw [le_div_iff₀ d0]
      have hu : half.val ≤ 2 := by
        have h2 := mul_le_mul (show 1 + u ≤ 2 by linarith) hc1 hc0.le (by norm_num)
        linarith
      have h3 := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 1 / 10 ^ 60 by positivity)
      refine h3.trans (le_trans ?_ R0)
      have h4 : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 10 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 2 by norm_num)
      exact h5.trans (by norm_num)
    have rr := rn_two_sided M qlo
    rw [← rv] at rr
    have r0 : 0 ≤ (M.div_rn R half).val := le_trans (mul_nonneg (by linarith) (div_nonneg R00 d0.le)) rr.1
    have r40 : (M.div_rn R half).val ≤ 2 ^ 40 := by
      refine rr.2.trans (le_trans (mul_le_mul (show 1 + u ≤ 2 by linarith) ((le_abs_self _).trans qb)
        (div_nonneg R00 d0.le) (by norm_num)) ?_)
      norm_num
    have rlo : (1 - 2 * u) * R.val / hc ≤ (M.div_rn R half).val := by
      refine le_trans ?_ rr.1
      have h2 : R.val / ((1 + u) * hc) ≤ R.val / half.val := div_le_div_of_nonneg_left R00 d0 dhi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by linarith))
      have k1 : (1 - 2 * u) * (1 + u) ≤ 1 - u := by nlinarith [mul_nonneg u0.le u0.le]
      rw [mul_div_assoc', div_le_div_iff₀ hc0 (mul_pos (by linarith) hc0)]
      have h3 := mul_le_mul_of_nonneg_right k1 (mul_nonneg R00 hc0.le)
      linarith
    have ef := bernstein_fin M cf cn rf' r0 (r40.trans (by norm_num)) hb
    obtain ⟨-, -, e1, -, disc⟩ := (bernstein_radius.contract M (nni_of rf' r0) (bernstein_small_sub M hb)).2 ef
    refine ⟨ef, e1, fun z hz'' n => disc z ?_ n⟩
    refine (norm_sub_le_norm_sub_add_norm_sub z (((T k).val - (mc : ℂ)) / (hc : ℂ)) c.val).trans ?_
    rw [norm_sub_rev (((T k).val - (mc : ℂ)) / (hc : ℂ))]
    refine (add_le_add hz'' ce).trans (le_trans ?_ rlo)
    rw [← add_div, div_le_div_iff_of_pos_right hc0]
    have u2 : 2 * u * R.val ≤ u := by
      have := mul_le_mul_of_nonneg_left R1 (show 0 ≤ 2 * u by linarith)
      linarith
    have u5 : (16 * 20 + 16) * u + u ≤ 5 / 10 ^ 13 := by
      have : 337 * u ≤ 5 / 10 ^ 13 := le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
      linarith
    linarith
  obtain ⟨ef, ⟨i, ei⟩, ege⟩ := max_spec hellMax fun k => (ellk k).1
  refine ⟨ef, fun n => ?_⟩
  refine up_of (fun z => (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (((m : ℂ) + (h : ℂ) * z - (mc : ℂ)) / (hc : ℂ)))
    (fun z => ?_) (fun z => ?_) _ (fun φ hφ => ?_)
  · have inner : DifferentiableAt ℂ (fun w : ℂ => ((m : ℂ) + (h : ℂ) * w - (mc : ℂ)) / (hc : ℂ)) z := by fun_prop
    exact ((Polynomial.Chebyshev.T ℂ (n : ℤ)).differentiableAt).comp z inner
  · have e' : ((m : ℂ) + (h : ℂ) * conj z - (mc : ℂ)) / (hc : ℂ)
        = conj (((m : ℂ) + (h : ℂ) * z - (mc : ℂ)) / (hc : ℂ)) := by
      simp [map_add, map_mul, map_sub, map_div₀, Complex.conj_ofReal]
    rw [e']
    exact ellipse.norm_T_conj _ _
  · obtain ⟨k, hk⟩ := cov φ hφ
    have e1 := (ellk k).2.1
    refine ((ellk k).2.2 _ ?_ n).trans (pow_le_pow_left₀ (zero_le_one.trans e1) (ege k) n)
    have e' : ((m : ℂ) + (h : ℂ) * ellipse.point a φ - (mc : ℂ)) / (hc : ℂ) - ((T k).val - (mc : ℂ)) / (hc : ℂ)
        = (((m : ℂ) + (h : ℂ) * ellipse.point a φ) - (T k).val) / (hc : ℂ) := by ring
    rw [e', norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le, div_le_div_iff_of_pos_right hc0]
    have : (5 : ℝ) / 10 ^ 13 ≤ 6 / 10 ^ 13 := by norm_num
    linarith

private lemma row_dinv (M : ArithModel) {g σ c2 pre pim ρ R zre zim z1 z2 g1 g2 : Float64Val}
    {T : Fin 32 → ComplexF} {mm1 mm2 : Fin 32 → Float64Val} {m h p q a C L0 rc : ℝ} (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8) (gf : g.IsFin)
    (gm : |g.val - m| ≤ u * m) (m0 : 0 ≤ m) (m1 : m ≤ 1) (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h)
    (pref : pre.IsFin) (prep : |pre.val - p| ≤ 10 * u) (pimf : pim.IsFin) (pimp : |pim.val - q| ≤ 10 * u)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 1 / 21 ≤ q) (q1 : q ≤ 1 / 2) (C1 : 200 ≤ C) (C2 : C ≤ 50000)
    (c2f : c2.IsFin) (c2e : |c2.val - C| ≤ 3 * u * C)
    (dfac : ∀ T : ℂ, (L0 : ℂ) ^ 2 * T ^ 2 + (rc : ℂ) ^ 2 * (1 - T) ^ 2
      = (C : ℂ) * ((T - ⟨p, q⟩) * (T - ⟨p, -q⟩)))
    (hzre : zre ∈ numpy_div (M.sub_rn pre g) σ) (hzim : zim ∈ numpy_div pim σ)
    (hz1 : z1 ∈ numpy_abs_small (M.sub_rn zre float64One, zim)) (hz2 : z2 ∈ numpy_abs_small (M.add_rn zre float64One, zim))
    (Tf : ∀ k, (T k).IsFin) (Tb : ∀ k, |(T k).1.val| ≤ 20 ∧ |(T k).2.val| ≤ 10) (Rf : R.IsFin)
    (R00 : 0 ≤ R.val) (R1 : R.val ≤ 1 / 2)
    (cov : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖((m : ℂ) + (h : ℂ) * ellipse.point a φ) - (T k).val‖ ≤ R.val - 6 / 10 ^ 13)
    (hmm1 : ∀ k, mm1 k ∈ numpy_abs_small (M.sub_rn (T k).1 pre, M.sub_rn (T k).2 pim))
    (hmm2 : ∀ k, mm2 k ∈ numpy_abs_small (M.sub_rn (T k).1 pre, M.add_rn (T k).2 pim))
    (hg1 : g1 ∈ _floor_at_zero M fun k => M.sub_rn (mm1 k) R)
    (hg2 : g2 ∈ _floor_at_zero M fun k => M.sub_rn (mm2 k) R)
    (Wf : (M.mul_rn (M.add_rn ρ (M.div_rn float64One ρ)) (widen M)).IsFin)
    (Wlo : (1 + 999 / 10 ^ 12) * (2 * a) ≤ (M.mul_rn (M.add_rn ρ (M.div_rn float64One ρ)) (widen M)).val)
    (test : Float64Val.lt (M.mul_rn (M.add_rn ρ (M.div_rn float64One ρ)) (widen M)) (M.add_rn z1 z2))
    {ζ : ℂ} (hz' : ellipse.foci ζ ≤ 2 * a) :
    IsInv (_up M (inverse M (M.mul_rn (M.mul_rn c2 g1) g2)))
      ‖(L0 : ℂ) ^ 2 * ((m : ℂ) + (h : ℂ) * ζ) ^ 2 + (rc : ℂ) ^ 2 * (1 - ((m : ℂ) + (h : ℂ) * ζ)) ^ 2‖ := by
  classical
  have u0 := u_pos
  have us := u_small
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have a1' : 1 < a := lt_of_lt_of_le (by norm_num) a1
  have a0 : 0 < a := one_pos.trans a1'
  have m2 : m ≤ 2 := m1.trans one_le_two
  have wn : ∀ z : ℂ, ellipse.foci z ≤ 2 * a → ‖(m : ℂ) + (h : ℂ) * z‖ ≤ m + h * a := by
    intro z hz''
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg m0, Real.norm_of_nonneg h00.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ellipse.norm_le_of_foci hz'') h00.le)
  have ha8 : h * a ≤ 8 := (mul_le_mul h1 a8 a0.le zero_le_one).trans (by norm_num)
  have Tn : ∀ k, ‖(T k).val‖ ≤ 30 := by
    intro k
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(T k).1.val| + |(T k).2.val| ≤ 30
    linarith [(Tb k).1, (Tb k).2]
  have wp : ∀ φ, ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ‖ ≤ 9 := by
    intro φ
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg m0, Real.norm_of_nonneg h00.le]
    have := mul_le_mul_of_nonneg_left (ellipse.norm_point_le (φ := φ) a1') h00.le
    linarith
  have out : ∀ z, ellipse.foci z ≤ 2 * a → (m : ℂ) + (h : ℂ) * z ≠ ⟨p, q⟩ := fun z hz'' =>
    pole_out M a1 a8 gf gm m0 m1 sf h0 h1 sl su pref prep pimf pimp p0 p1 q0 q1 hzre hzim hz1 hz2 Wf Wlo test z
      hz''
  have out' : ∀ z, ellipse.foci z ≤ 2 * a → (m : ℂ) + (h : ℂ) * z ≠ ⟨p, -q⟩ := by
    intro z hz'' e'
    refine out (conj z) (by rwa [ellipse.foci_conj]) ?_
    have c := congrArg conj e'
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at c
    rw [c]
    apply Complex.ext <;> simp
  set F : ℂ → ℂ := fun z => ((m : ℂ) + (h : ℂ) * z - ⟨p, q⟩) * ((m : ℂ) + (h : ℂ) * z - ⟨p, -q⟩) with hF
  have dn : ∀ z : ℂ, ‖(L0 : ℂ) ^ 2 * ((m : ℂ) + (h : ℂ) * z) ^ 2
      + (rc : ℂ) ^ 2 * (1 - ((m : ℂ) + (h : ℂ) * z)) ^ 2‖ = C * ‖F z‖ := by
    intro z
    rw [dfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [dn]
  have Fd : ∀ z : ℂ, DifferentiableAt ℂ F z := fun z => by rw [hF]; fun_prop
  have Fs : ∀ z : ℂ, ‖F (conj z)‖ = ‖F z‖ := by
    intro z
    have c1 : conj (⟨p, q⟩ : ℂ) = ⟨p, -q⟩ := by apply Complex.ext <;> simp
    have c2' : conj (⟨p, -q⟩ : ℂ) = ⟨p, q⟩ := by apply Complex.ext <;> simp
    have e' : F (conj z) = conj (F z) := by
      simp only [hF, map_mul, map_sub, map_add, Complex.conj_ofReal, c1, c2']
      ring
    rw [e', Complex.norm_conj]
  -- the two factors on the boundary
  have zk : ∀ (k : Fin 32) (s : Float64Val) (qv : ℝ), s.IsFin → |s.val - ((T k).2.val - qv)| ≤ 40 * u →
      |qv| ≤ 1 / 2 → ComplexF.IsFin ((M.sub_rn (T k).1 pre, s) : ComplexF) ∧
      ‖ComplexF.val ((M.sub_rn (T k).1 pre, s) : ComplexF) - ((T k).val - ⟨p, qv⟩)‖ ≤ 100 * u ∧
      ‖ComplexF.val ((M.sub_rn (T k).1 pre, s) : ComplexF)‖ ≤ 1000 := by
    intro k s qv sf' se qb
    have prep' := abs_le.1 prep
    have u10 : 10 * u ≤ 1 := by linarith
    have preb : |pre.val| ≤ 2 := abs_le.2 ⟨by linarith [prep'.1], by linarith [prep'.2]⟩
    have d : |(T k).1.val - pre.val| ≤ 22 := (abs_sub _ _).trans (by linarith [(Tb k).1])
    obtain ⟨xf, xv⟩ := sub2 M (Tf k).1 pref (abs_le300' (d.trans (by norm_num)))
    have xe : |(M.sub_rn (T k).1 pre).val - ((T k).1.val - p)| ≤ 40 * u := by
      have r : |M.rn ((T k).1.val - pre.val) - ((T k).1.val - pre.val)| ≤ u * 22 + etaMin := by
        refine (abs_rn_sub_le M _).trans ?_
        have := mul_le_mul_of_nonneg_left d u0.le
        linarith [etaMin_nonneg]
      have t := abs_sub_le (M.sub_rn (T k).1 pre).val ((T k).1.val - pre.val) ((T k).1.val - p)
      have e2 : (T k).1.val - pre.val - ((T k).1.val - p) = p - pre.val := by ring
      rw [e2, abs_sub_comm p] at t
      rw [xv] at t ⊢
      have := eta_u
      linarith
    have close : ‖ComplexF.val ((M.sub_rn (T k).1 pre, s) : ComplexF) - ((T k).val - ⟨p, qv⟩)‖ ≤ 100 * u := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |(M.sub_rn (T k).1 pre).val - ((T k).1.val - p)| + |s.val - ((T k).2.val - qv)| ≤ 100 * u
      linarith
    refine ⟨⟨xf, sf'⟩, close, ?_⟩
    have t := norm_le_norm_add_norm_sub' (ComplexF.val ((M.sub_rn (T k).1 pre, s) : ComplexF)) ((T k).val - ⟨p, qv⟩)
    have t2 := norm_sub_le (T k).val (⟨p, qv⟩ : ℂ)
    have t3 : ‖(⟨p, qv⟩ : ℂ)‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |p| + |qv| ≤ 2
      rw [abs_of_nonneg p0]; linarith
    have : 100 * u ≤ 1 := by linarith
    linarith [Tn k]
  have im_close : ∀ (k : Fin 32) (s : Float64Val) (w qv : ℝ), s.val = M.rn ((T k).2.val + w) →
      |w + qv| ≤ 10 * u → |(T k).2.val + w| ≤ 11 → |s.val - ((T k).2.val - qv)| ≤ 40 * u := by
    intro k s w qv sv we wb
    have r : |M.rn ((T k).2.val + w) - ((T k).2.val + w)| ≤ u * 11 + etaMin := by
      refine (abs_rn_sub_le M _).trans ?_
      have := mul_le_mul_of_nonneg_left wb u0.le
      linarith [etaMin_nonneg]
    have t := abs_sub_le s.val ((T k).2.val + w) ((T k).2.val - qv)
    have e2 : (T k).2.val + w - ((T k).2.val - qv) = w + qv := by ring
    rw [e2] at t
    rw [sv] at t ⊢
    have := eta_u
    linarith
  have pimp' := abs_le.1 pimp
  have u10 : 10 * u ≤ 1 / 4 := by linarith
  have q00 : 0 ≤ q := le_trans (by norm_num) q0
  have pimb : |pim.val| ≤ 1 := abs_le.2 ⟨by linarith [pimp'.1], by linarith [pimp'.2]⟩
  have m1k : ∀ k, ComplexF.IsFin ((M.sub_rn (T k).1 pre, M.sub_rn (T k).2 pim) : ComplexF) ∧
      ‖ComplexF.val ((M.sub_rn (T k).1 pre, M.sub_rn (T k).2 pim) : ComplexF) - ((T k).val - ⟨p, q⟩)‖ ≤ 100 * u ∧
      ‖ComplexF.val ((M.sub_rn (T k).1 pre, M.sub_rn (T k).2 pim) : ComplexF)‖ ≤ 1000 := by
    intro k
    have d : |(T k).2.val - pim.val| ≤ 11 := (abs_sub _ _).trans (by linarith [(Tb k).2])
    obtain ⟨yf, yv⟩ := sub2 M (Tf k).2 pimf (abs_le300' (d.trans (by norm_num)))
    refine zk k _ q yf (im_close k _ (-pim.val) q (by rw [yv, sub_eq_add_neg]) ?_ (by rw [← sub_eq_add_neg]; exact d))
      (by rw [abs_of_nonneg q00]; exact q1)
    rw [neg_add_eq_sub, abs_sub_comm]; exact pimp
  have m2k : ∀ k, ComplexF.IsFin ((M.sub_rn (T k).1 pre, M.add_rn (T k).2 pim) : ComplexF) ∧
      ‖ComplexF.val ((M.sub_rn (T k).1 pre, M.add_rn (T k).2 pim) : ComplexF) - ((T k).val - ⟨p, -q⟩)‖ ≤ 100 * u ∧
      ‖ComplexF.val ((M.sub_rn (T k).1 pre, M.add_rn (T k).2 pim) : ComplexF)‖ ≤ 1000 := by
    intro k
    have d : |(T k).2.val + pim.val| ≤ 11 := (abs_add_le _ _).trans (by linarith [(Tb k).2])
    obtain ⟨yf, yv⟩ := add2 M (Tf k).2 pimf (abs_le300' (d.trans (by norm_num)))
    refine zk k _ (-q) yf (im_close k _ pim.val (-q) yv ?_ d) (by rw [abs_neg, abs_of_nonneg q00]; exact q1)
    rw [← sub_eq_add_neg]; exact pimp
  have fl1 : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, g1.IsFin ∧ 0 ≤ g1.val ∧
      g1.val ≤ ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ - ⟨p, q⟩‖ ∧
      (g1.val = 0 ∨ 1 / 10 ^ 13 ≤ ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ - ⟨p, q⟩‖) := by
    intro φ hφ
    obtain ⟨k, hk⟩ := cov φ hφ
    exact floor_le M hmm1 (fun k => (m1k k).1) (fun k => (m1k k).2.2) Rf R00 R1 (norm_nonneg _)
      ⟨k, near hk (m1k k).2.1⟩ hg1
  have fl2 : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, g2.IsFin ∧ 0 ≤ g2.val ∧
      g2.val ≤ ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ - ⟨p, -q⟩‖ ∧
      (g2.val = 0 ∨ 1 / 10 ^ 13 ≤ ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ - ⟨p, -q⟩‖) := by
    intro φ hφ
    obtain ⟨k, hk⟩ := cov φ hφ
    exact floor_le M hmm2 (fun k => (m2k k).1) (fun k => (m2k k).2.2) Rf R00 R1 (norm_nonneg _)
      ⟨k, near hk (m2k k).2.1⟩ hg2
  have zero_in : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have pn : ∀ qv : ℝ, |qv| ≤ 1 / 2 → ∀ w : ℂ, ‖w‖ ≤ 9 → ‖w - ⟨p, qv⟩‖ ≤ 11 := by
    intro qv qb w wb
    refine (norm_sub_le _ _).trans ?_
    have t3 : ‖(⟨p, qv⟩ : ℂ)‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |p| + |qv| ≤ 2
      rw [abs_of_nonneg p0]; linarith
    linarith
  have g1b : g1.val ≤ 11 := (fl1 0 zero_in).2.2.1.trans (pn q (by rw [abs_of_nonneg q00]; exact q1) _ (wp 0))
  have g2b : g2.val ≤ 11 :=
    (fl2 0 zero_in).2.2.1.trans (pn (-q) (by rw [abs_neg, abs_of_nonneg q00]; exact q1) _ (wp 0))
  have g1f := (fl1 0 zero_in).1
  have g2f := (fl2 0 zero_in).1
  have g10 := (fl1 0 zero_in).2.1
  have g20 := (fl2 0 zero_in).2.1
  have c2e' := abs_le.1 c2e
  have uC : 3 * u * C ≤ 1 / 100 * C := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have c20 : 0 ≤ c2.val := by linarith [c2e'.1]
  have c2b : c2.val ≤ 60000 := by linarith [c2e'.2]
  have cg : c2.val * g1.val ≤ 660000 := (mul_le_mul c2b g1b g10 (by norm_num)).trans (by norm_num)
  have cg0 : 0 ≤ c2.val * g1.val := mul_nonneg c20 g10
  obtain ⟨t1f, t1v⟩ := mul2 M c2f g1f (abs_le300 cg0 (cg.trans (by norm_num)))
  have t10 : 0 ≤ (M.mul_rn c2 g1).val := by rw [t1v]; exact rn_nonneg M cg0
  have t1a : (M.mul_rn c2 g1).val ≤ (1 + u) * (c2.val * g1.val) + etaMin := by
    rw [t1v]; exact rn_above M cg0
  have t1b : (M.mul_rn c2 g1).val ≤ 10 ^ 6 := by
    refine t1a.trans ?_
    have h2 := mul_le_mul (show 1 + u ≤ 101 / 100 by linarith) cg cg0 (by norm_num)
    have h3 := eta_u
    have h4 : u ≤ 1 := by linarith
    have e2 : (101 : ℝ) / 100 * 660000 + 1 ≤ 10 ^ 6 := by norm_num
    linarith
  have tg0 : 0 ≤ (M.mul_rn c2 g1).val * g2.val := mul_nonneg t10 g20
  obtain ⟨s'f, s'v⟩ := mul2 M t1f g2f (abs_le300 tg0 ((mul_le_mul t1b g2b g20 (by positivity)).trans (by norm_num)))
  have s'0 : 0 ≤ (M.mul_rn (M.mul_rn c2 g1) g2).val := by rw [s'v]; exact rn_nonneg M tg0
  have xb : C * ‖F ζ‖ ≤ 10 ^ 40 := by
    have w9 : ‖(m : ℂ) + (h : ℂ) * ζ‖ ≤ 9 := (wn ζ hz').trans (by linarith)
    have f1 := pn q (by rw [abs_of_nonneg q00]; exact q1) _ w9
    have f2 := pn (-q) (by rw [abs_neg, abs_of_nonneg q00]; exact q1) _ w9
    have : ‖F ζ‖ ≤ 121 := by
      simp only [hF]
      rw [norm_mul]
      exact (mul_le_mul f1 f2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
    exact (mul_le_mul C2 this (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine inv_up M s'f s'0 xb (fun big => ?_)
  have spos : 0 < (M.mul_rn (M.mul_rn c2 g1) g2).val := lt_of_lt_of_le (zpow_pos two_pos _) big
  have g1ne : g1.val ≠ 0 := by
    intro e'
    have z : (M.mul_rn c2 g1).val = 0 := by rw [t1v, e', mul_zero, rn_zero]
    rw [s'v, z, zero_mul, rn_zero] at spos
    exact lt_irrefl _ spos
  have g2ne : g2.val ≠ 0 := by
    intro e'
    rw [s'v, e', mul_zero, rn_zero] at spos
    exact lt_irrefl _ spos
  have Fne : g1.val * g2.val ≠ 0 → ∀ z, ellipse.foci z ≤ 2 * a → F z ≠ 0 := by
    intro _ z hz''
    simp only [hF]
    exact mul_ne_zero (sub_ne_zero.2 (out z hz'')) (sub_ne_zero.2 (out' z hz''))
  have low1 : g1.val * g2.val ≤ ‖F ζ‖ := by
    refine inside a1' Fd Fs (mul_nonneg g10 g20) Fne (fun φ hφ => ?_) hz'
    simp only [hF]
    rw [norm_mul]
    exact mul_le_mul (fl1 φ hφ).2.2.1 (fl2 φ hφ).2.2.1 g20 (norm_nonneg _)
  have low2 : (1 : ℝ) / 10 ^ 13 * (1 / 10 ^ 13) ≤ ‖F ζ‖ := by
    refine inside a1' Fd Fs (by positivity) (fun _ => Fne (mul_ne_zero g1ne g2ne)) (fun φ hφ => ?_) hz'
    simp only [hF]
    rw [norm_mul]
    exact mul_le_mul ((fl1 φ hφ).2.2.2.resolve_left g1ne) ((fl2 φ hφ).2.2.2.resolve_left g2ne) (by positivity)
      (norm_nonneg _)
  have Z0 := norm_nonneg (F ζ)
  generalize ‖F ζ‖ = Z at Z0 low1 low2 ⊢
  have C0 : 0 ≤ C := by linarith
  have sa : (M.mul_rn (M.mul_rn c2 g1) g2).val ≤ (1 + u) * ((M.mul_rn c2 g1).val * g2.val) + etaMin := by
    rw [s'v]; exact rn_above M tg0
  have h2 : (M.mul_rn c2 g1).val * g2.val ≤ (1 + u) * (c2.val * (g1.val * g2.val)) + etaMin * 11 := by
    have h3 := mul_le_mul_of_nonneg_right t1a g20
    have h4 := mul_le_mul_of_nonneg_left g2b etaMin_nonneg
    have e2 : ((1 + u) * (c2.val * g1.val) + etaMin) * g2.val
        = (1 + u) * (c2.val * (g1.val * g2.val)) + etaMin * g2.val := by ring
    linarith
  have h5 : c2.val * (g1.val * g2.val) ≤ (1 + 3 * u) * (C * Z) := by
    have h6 := mul_le_mul (show c2.val ≤ (1 + 3 * u) * C by linarith [c2e'.2]) low1 (mul_nonneg g10 g20)
      (mul_nonneg (by linarith) C0)
    rw [mul_assoc] at h6
    exact h6
  have CZ : 200 * (1 / 10 ^ 13 * (1 / 10 ^ 13)) ≤ C * Z := mul_le_mul C1 low2 (by positivity) C0
  have CZ0 : 0 ≤ C * Z := mul_nonneg C0 Z0
  have η : 23 * etaMin ≤ u * (C * Z) := by
    have h6 : 23 * etaMin ≤ 23 * (1 / 10 ^ 300) := mul_le_mul_of_nonneg_left etaMin_tiny (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left CZ u0.le
    refine h6.trans (le_trans ?_ h7)
    have h8 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 60 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    refine (mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℝ) ≤ 23)).trans ?_
    rw [two_u_nat]; norm_num
  have u1 : (1 + u) ≤ 2 := by linarith
  have s1 : (M.mul_rn (M.mul_rn c2 g1) g2).val
      ≤ (1 + u) * ((1 + u) * ((1 + 3 * u) * (C * Z))) + 23 * etaMin := by
    refine sa.trans ?_
    have h6 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + u by linarith)
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1 + u by linarith))
      (show (0 : ℝ) ≤ 1 + u by linarith)
    have h8 := mul_le_mul_of_nonneg_right u1 (mul_nonneg etaMin_nonneg (show (0 : ℝ) ≤ 11 by norm_num))
    have e2 : (1 + u) * ((1 + u) * (c2.val * (g1.val * g2.val)) + etaMin * 11)
        = (1 + u) * ((1 + u) * (c2.val * (g1.val * g2.val))) + (1 + u) * (etaMin * 11) := by ring
    linarith
  refine s1.trans ?_
  have k : (1 + u) * ((1 + u) * (1 + 3 * u)) + u ≤ 1 + 1100 * u := by
    have h6 : u ≤ 1 / 1000 := by linarith
    have h7 : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left h6 u0.le
    have h8 : u * u * u ≤ u * u * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg u0.le u0.le)
    have e2 : (1 + u) * ((1 + u) * (1 + 3 * u)) + u = 1 + 6 * u + 7 * (u * u) + 3 * (u * u * u) := by ring
    linarith
  have h9 := mul_le_mul_of_nonneg_right k CZ0
  have e3 : ((1 + u) * ((1 + u) * (1 + 3 * u)) + u) * (C * Z)
      = (1 + u) * ((1 + u) * ((1 + 3 * u) * (C * Z))) + u * (C * Z) := by ring
  linarith

/-- One row of the table of `t_bounds`: the six numbers hold on the ellipse of the sub-cell. -/
private lemma row_holds (M : ArithModel) {g σ mid half c2 pre pim ρ : Float64Val} {m h mc hc C p q L0 rc : ℝ}
    (ρf : ρ.IsFin) (ρ1 : 13 / 10 ≤ ρ.val) (ρ2 : ρ.val ≤ 14) (gf : g.IsFin) (gm : |g.val - m| ≤ u * m)
    (mlo : h ≤ m) (mhi : m + h ≤ 1) (sf : σ.IsFin) (h0 : 125 / 10 ^ 9 ≤ h) (sl : (1 + 9000 * u) * h ≤ σ.val)
    (su : σ.val ≤ (1 + 9012 * u) * h) (mf : mid.IsFin) (me : |mid.val - mc| ≤ u * mc) (mc0 : 0 ≤ mc) (mc1 : mc ≤ 1)
    (hf : half.IsFin) (he : |half.val - hc| ≤ u * hc) (hhc : h ≤ hc) (hc1 : hc ≤ 1) (c2f : c2.IsFin)
    (c2e : |c2.val - C| ≤ 3 * u * C) (C1 : 200 ≤ C) (C2 : C ≤ 50000) (pref : pre.IsFin)
    (prep : |pre.val - p| ≤ 10 * u) (pimf : pim.IsFin) (pimp : |pim.val - q| ≤ 10 * u) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (q0 : 1 / 21 ≤ q) (q1 : q ≤ 1 / 2)
    (dfac : ∀ T : ℂ, (L0 : ℂ) ^ 2 * T ^ 2 + (rc : ℂ) ^ 2 * (1 - T) ^ 2
      = (C : ℂ) * ((T - ⟨p, q⟩) * (T - ⟨p, -q⟩)))
    {e : RadialRow} (hrow : e ∈ t_bounds.row M g σ mid half c2 pre pim ρ) {ζ : ℂ} (hz : InEllipse ρ.val ζ) :
    RadialHolds L0 rc e ((m : ℂ) + (h : ℂ) * ζ) (((m : ℂ) + (h : ℂ) * ζ - (mc : ℂ)) / (hc : ℂ)) := by
  classical
  have u0 := u_pos
  have us := u_small
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have h1 : h ≤ 1 := hhc.trans hc1
  have m0 : 0 ≤ m := h00.le.trans mlo
  have m1 : m ≤ 1 := by linarith
  have m2 : m ≤ 2 := m1.trans one_le_two
  have hc7 : 1 / 10 ^ 7 ≤ hc := le_trans (le_trans (by norm_num) h0) hhc
  have hc0 : 0 < hc := h00.trans_le hhc
  rw [t_bounds.row_def] at hrow
  obtain ⟨arc, harc, zre, hzre, zim, hzim, modT, hmodT, mod1T, hmod1T, ell, hell, ellMax, hellMax, tMax, htMax,
    sMax, hsMax, gT, hgT, gS, hgS, z1, hz1, z2, hz2, mm1, hmm1, mm2, hmm2, g1, hg1, g2, hg2, eo⟩ := hrow
  rw [Prog.mem_pure] at eo
  obtain ⟨Tf, Rf, R0, R1, Tb, cov⟩ := cover M ρf ρ1 ρ2 harc gf gm m0 m2 sf h0 h1 sl su
  obtain ⟨a1, a8, Af, Alo, Ahi, Wf, Wlo⟩ := ellipse_numbers M ρf ρ1 ρ2
  have hz' : ellipse.foci ζ ≤ 2 * ((ρ.val + 1 / ρ.val) / 2) := by
    unfold ellipse.foci
    unfold InEllipse at hz
    linarith
  generalize (ρ.val + 1 / ρ.val) / 2 = a at a1 a8 Alo Ahi Wlo cov hz'
  obtain ⟨T, hT⟩ : ∃ T : Fin 32 → ComplexF, T = fun k => arc_point M g σ (arc.1 k) := ⟨_, rfl⟩
  have eT : ∀ k, arc_point M g σ (arc.1 k) = T k := fun k => by rw [hT]
  simp only [eT] at Tf Tb cov hmodT hmod1T hell hmm1 hmm2
  generalize M.mul_rn σ arc.2 = R at Rf R0 R1 cov htMax hsMax hgT hgS hell hg1 hg2
  have a1' : 1 < a := lt_of_lt_of_le (by norm_num) a1
  have a0 : 0 < a := one_pos.trans a1'
  have R00 : 0 ≤ R.val := le_trans (by positivity) R0
  have R30 : 1 / 10 ^ 30 ≤ R.val :=
    le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) R0
  have R6 : R.val ≤ 10 ^ 6 := R1.trans (le_trans (by norm_num : (1 : ℝ) / 2 ≤ 10 ^ 0) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have Tn : ∀ k, ‖(T k).val‖ ≤ 30 := by
    intro k
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(T k).1.val| + |(T k).2.val| ≤ 30
    linarith [(Tb k).1, (Tb k).2]
  have Tn' : ∀ k, ‖(T k).val‖ ≤ 1000 := fun k => (Tn k).trans (by norm_num)
  -- the point `T` of the ellipse
  have wn : ∀ z : ℂ, ellipse.foci z ≤ 2 * a → ‖(m : ℂ) + (h : ℂ) * z‖ ≤ m + h * a := by
    intro z hz''
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg m0, Real.norm_of_nonneg h00.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ellipse.norm_le_of_foci hz'') h00.le)
  have ha8 : h * a ≤ 8 := (mul_le_mul h1 a8 a0.le zero_le_one).trans (by norm_num)
  have wp : ∀ φ, ‖(m : ℂ) + (h : ℂ) * ellipse.point a φ‖ ≤ 9 := by
    intro φ
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg m0, Real.norm_of_nonneg h00.le]
    have := mul_le_mul_of_nonneg_left (ellipse.norm_point_le (φ := φ) a1') h00.le
    linarith
  have up_of : ∀ (F : ℂ → ℂ), (∀ z, DifferentiableAt ℂ F z) → (∀ z, ‖F (conj z)‖ = ‖F z‖) → ∀ B : ℝ,
      (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ‖F (ellipse.point a φ)‖ ≤ B) → ‖F ζ‖ ≤ B :=
    fun F d s B up => ellipse.norm_le_on a1' (fun z _ => d z) s up hz'
  have line_d : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => (m : ℂ) + (h : ℂ) * z) z := fun z => by fun_prop
  have one_d : ∀ z : ℂ, DifferentiableAt ℂ (fun z : ℂ => 1 - ((m : ℂ) + (h : ℂ) * z)) z := fun z => by fun_prop
  have line_s : ∀ z : ℂ, ‖(m : ℂ) + (h : ℂ) * conj z‖ = ‖(m : ℂ) + (h : ℂ) * z‖ := conj_line m h
  have one_s : ∀ z : ℂ, ‖1 - ((m : ℂ) + (h : ℂ) * conj z)‖ = ‖1 - ((m : ℂ) + (h : ℂ) * z)‖ := by
    intro z
    have e' : 1 - ((m : ℂ) + (h : ℂ) * conj z) = conj (1 - ((m : ℂ) + (h : ℂ) * z)) := by
      simp [map_add, map_mul, Complex.conj_ofReal]
    rw [e', Complex.norm_conj]
  -- `1 - T`
  have sT : ∀ k, ComplexF.IsFin ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) ∧
      ‖ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) - (1 - (T k).val)‖ ≤ 100 * u ∧
      ‖ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF)‖ ≤ 32 := by
    intro k
    have d : |float64One.val - (T k).1.val| ≤ 21 := by
      rw [one_fin.2]
      refine (abs_sub _ _).trans ?_
      rw [abs_one]; linarith [(Tb k).1]
    obtain ⟨sf', sv⟩ := sub2 M one_fin.1 (Tf k).1 (abs_le300' (d.trans (by norm_num)))
    obtain ⟨nf, nv⟩ := neg_spec (Tf k).2
    have close : ‖ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) - (1 - (T k).val)‖
        ≤ 100 * u := by
      have e' : ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF) - (1 - (T k).val)
          = (((M.sub_rn float64One (T k).1).val - (1 - (T k).1.val) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ComplexF.val, nv]
      rw [e', Complex.norm_real, Real.norm_eq_abs, sv, one_fin.2]
      rw [one_fin.2] at d
      refine (abs_rn_sub_le M _).trans ?_
      have := mul_le_mul_of_nonneg_left d u0.le
      have := eta_u
      have := etaMin_nonneg
      linarith
    refine ⟨⟨sf', nf⟩, close, ?_⟩
    have t := norm_le_norm_add_norm_sub' (ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF))
      (1 - (T k).val)
    have t2 := norm_sub_le (1 : ℂ) (T k).val
    rw [norm_one] at t2
    have : 100 * u ≤ 1 := by linarith
    linarith [Tn k]
  -- the upper bounds
  obtain ⟨tf, tb⟩ := upper M (z := T) (r := fun _ => R) (f := modT) hmodT Tf Tn' (fun _ => Rf) (fun _ => R30)
    (fun _ => R6) htMax
  obtain ⟨sf2, sb⟩ := upper M (z := fun k => (M.sub_rn float64One (T k).1, (T k).2.neg)) (r := fun _ => R)
    (f := mod1T) hmod1T (fun k => (sT k).1) (fun k => (sT k).2.2.trans (by norm_num)) (fun _ => Rf) (fun _ => R30)
    (fun _ => R6) hsMax
  have slack : ∀ X : ℝ, 0 ≤ X → X + R.val - 5 / 10 ^ 13 ≤ (1 + 7000 * u) * (X + R.val) - 1 / 10 ^ 100 := by
    intro X X0
    have h2 : (1 : ℝ) / 10 ^ 100 ≤ 5 / 10 ^ 13 := by
      have : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 13 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact this.trans (by norm_num)
    have h3 : X + R.val ≤ (1 + 7000 * u) * (X + R.val) :=
      le_mul_of_one_le_left (add_nonneg X0 R00) (by linarith)
    linarith
  have t_up : IsUp (_up M tMax) ‖(m : ℂ) + (h : ℂ) * ζ‖ := by
    refine ⟨tf, up_of _ line_d line_s _ fun φ hφ => ?_⟩
    obtain ⟨k, hk⟩ := cov φ hφ
    have h2 := norm_le_norm_add_norm_sub' ((m : ℂ) + (h : ℂ) * ellipse.point a φ) (T k).val
    refine le_trans ?_ (tb k)
    have := slack ‖(T k).val‖ (norm_nonneg _)
    have e' : (5 : ℝ) / 10 ^ 13 ≤ 6 / 10 ^ 13 := by norm_num
    linarith
  have s_up : IsUp (_up M sMax) ‖1 - ((m : ℂ) + (h : ℂ) * ζ)‖ := by
    refine ⟨sf2, up_of _ one_d one_s _ fun φ hφ => ?_⟩
    obtain ⟨k, hk⟩ := cov φ hφ
    have h2 := norm_le_norm_add_norm_sub' (1 - ((m : ℂ) + (h : ℂ) * ellipse.point a φ)) (1 - (T k).val)
    have e2 : 1 - ((m : ℂ) + (h : ℂ) * ellipse.point a φ) - (1 - (T k).val)
        = -(((m : ℂ) + (h : ℂ) * ellipse.point a φ) - (T k).val) := by ring
    rw [e2, norm_neg] at h2
    have h3 := norm_le_norm_add_norm_sub (ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF))
      (1 - (T k).val)
    refine le_trans ?_ (sb k)
    have := slack ‖ComplexF.val ((M.sub_rn float64One (T k).1, (T k).2.neg) : ComplexF)‖ (norm_nonneg _)
    have h4 := (sT k).2.1
    have e' : 100 * u + 5 / 10 ^ 13 ≤ 6 / 10 ^ 13 := by
      have : 100 * u ≤ 1 / 10 ^ 13 := le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
      have e3 : (6 : ℝ) / 10 ^ 13 = 1 / 10 ^ 13 + 5 / 10 ^ 13 := by ring
      linarith
    linarith
  -- `1/|T|`
  have t_inv : IsInv (_up M (if Float64Val.lt float64Zero (M.sub_rn g (M.mul_rn σ
        (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)))) then inverse M gT
        else .posInf)) ‖(m : ℂ) + (h : ℂ) * ζ‖ := by
    split_ifs with test
    swap
    · exact isInv_posInf M _
    exact row_tinv M a1 a8 gf gm m0 m1 sf h0 h1 sl su Af Alo Ahi Tf Tb Rf R00 R1 cov hmodT hgT test hz'
  -- `1/|1 - T|`
  have s_inv : IsInv (_up M (if Float64Val.lt (M.add_rn g (M.mul_rn σ
        (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)))) float64One
        then inverse M gS else .posInf)) ‖1 - ((m : ℂ) + (h : ℂ) * ζ)‖ := by
    split_ifs with test
    swap
    · exact isInv_posInf M _
    exact row_sinv M a1 a8 gf gm m0 m1 sf h0 h1 sl su Af Alo Ahi Tf Tb Rf R00 R1 cov sT hmod1T hgS test hz'
  have ellR := row_ellR M a1 h0 mf me mc0 mc1 hf he hhc hc1 Tf Tb Rf R0 R1 cov hell hellMax hz'
  -- `1/|d(T)|`
  have d_inv : IsInv (_up M (if Float64Val.lt
        (M.mul_rn (M.add_rn ρ (M.div_rn float64One ρ)) (widen M)) (M.add_rn z1 z2)
        then inverse M (M.mul_rn (M.mul_rn c2 g1) g2) else .posInf))
      ‖(L0 : ℂ) ^ 2 * ((m : ℂ) + (h : ℂ) * ζ) ^ 2 + (rc : ℂ) ^ 2 * (1 - ((m : ℂ) + (h : ℂ) * ζ)) ^ 2‖ := by
    split_ifs with test
    swap
    · exact isInv_posInf M _
    exact row_dinv M a1 a8 gf gm m0 m1 sf h0 h1 sl su pref prep pimf pimp p0 p1 q0 q1 C1 C2 c2f c2e dfac
      hzre hzim hz1 hz2 Tf Tb Rf R00 R1 cov hmm1 hmm2 hg1 hg2 Wf Wlo test hz'
  rw [eo]
  exact ⟨t_up, s_up, t_inv, s_inv, d_inv, ellR⟩

/-! ### `t_bounds`: the interval, and the theorem -/

private lemma lt_iff_val {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : a.lt b ↔ a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact Iff.rfl

private lemma clip_spec {x lo hi : Float64Val} (xf : x.IsFin) (lf : lo.IsFin) (hf : hi.IsFin) (lh : lo.val ≤ hi.val) :
    (clip x lo hi).IsFin ∧ lo.val ≤ (clip x lo hi).val ∧ (clip x lo hi).val ≤ hi.val ∧
      ∀ t, lo.val ≤ t → t ≤ hi.val → |(clip x lo hi).val - x.val| ≤ |t - x.val| := by
  unfold clip
  rw [lt_iff_val xf lf, lt_iff_val hf xf]
  split_ifs with h1 h2
  · refine ⟨lf, le_rfl, lh, fun t t1 _ => ?_⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · refine ⟨hf, lh, le_rfl, fun t _ t2 => ?_⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · refine ⟨xf, not_lt.1 h1, not_lt.1 h2, fun t _ _ => ?_⟩
    rw [sub_self, abs_zero]
    exact abs_nonneg _

/-- A double in `[10⁻⁹, 1)` stays away from 1. -/
private lemma one_sub_ge {x : ℝ} (hx : IsFloat64Unbounded x) (x0 : 1 / 10 ^ 9 ≤ x) (x1 : x < 1) :
    1 / 10 ^ 60 ≤ 1 - x := by
  obtain ⟨n, e, hn, -, hx⟩ := hx
  have p : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have n0 : (0 : ℝ) < n := by
    have h : 0 < (n : ℝ) * 2 ^ e := hx ▸ xp
    exact pos_of_mul_pos_left h p.le
  have n1 : (n : ℝ) ≤ 2 ^ 53 := by
    have : n ≤ 2 ^ 53 := by
      have := (le_abs_self n).trans hn
      omega
    exact_mod_cast this
  have elo : -90 ≤ e := by
    by_contra c
    have c' : e ≤ -91 := by omega
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-91 : ℤ) := zpow_le_zpow_right₀ one_le_two c'
    have h2 : x ≤ 2 ^ 53 * 2 ^ (-91 : ℤ) := by
      rw [hx]; exact mul_le_mul n1 h1 p.le (by positivity)
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-91 : ℤ) = 1 / 2 ^ 38 := by
      rw [show (-91 : ℤ) = -((91 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
        show (2 : ℝ) ^ 91 = 2 ^ 53 * 2 ^ 38 by rw [← pow_add]]
      field_simp
    have h4 : (1 : ℝ) / 2 ^ 38 < 1 / 10 ^ 9 := by norm_num
    exact absurd (x0.trans (h2.trans h3.le)) (not_le.2 h4)
  have eneg : e < 0 := by
    by_contra c
    have c' : 0 ≤ e := not_lt.1 c
    have h1 : (1 : ℝ) ≤ 2 ^ e := one_le_zpow₀ one_le_two c'
    have h2 : (1 : ℝ) ≤ n := by
      have : (0 : ℤ) < n := by exact_mod_cast n0
      exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    have h3 := one_le_mul_of_one_le_of_one_le h2 h1
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, e = -(k : ℤ) := ⟨(-e).toNat, by omega⟩
  have k90 : k ≤ 90 := by omega
  have pk : (0 : ℝ) < 2 ^ k := by positivity
  have xk : x = n / 2 ^ k := by rw [hx, hk, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have nk : n < 2 ^ k := by
    have h : (n : ℝ) < 2 ^ k := by
      rw [xk, div_lt_one pk] at x1; exact x1
    exact_mod_cast h
  have nk' : (n : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast (show n + 1 ≤ 2 ^ k by omega)
  have h1 : 1 / 2 ^ k ≤ 1 - x := by
    rw [xk, le_sub_iff_add_le, ← add_div, div_le_one pk]
    linarith
  refine le_trans ?_ h1
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ 90 := pow_le_pow_right₀ one_le_two k90
  exact one_div_le_one_div_of_le pk (h2.trans (by norm_num))

/-- The reciprocal of `|L0² t² + rc² (1 - t)²|`. -/
private lemma interval_dinv (M : ArithModel) {ta tb L0 rc pre : Float64Val} {C p q t : ℝ} (af : ta.IsFin)
    (bf : tb.IsFin) (ta0 : 0 ≤ ta.val) (wide : 125 / 10 ^ 9 ≤ (tb.val - ta.val) / 2) (tb1 : tb.val ≤ 1)
    (Lf : L0.IsFin) (rf : rc.IsFin) (L2 : |L0.val| ≤ 100) (r2 : |rc.val| ≤ 200)
    (CL : C = L0.val ^ 2 + rc.val ^ 2) (C1 : 200 ≤ C) (pref : pre.IsFin) (prep : |pre.val - p| ≤ 10 * u)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 1 / 21 ≤ q)
    (dfac : ∀ s : ℝ, L0.val ^ 2 * s ^ 2 + rc.val ^ 2 * (1 - s) ^ 2 = C * ((s - p) ^ 2 + q ^ 2))
    (t1 : ta.val ≤ t) (t2 : t ≤ tb.val) :
    IsInv (_up M (inverse M (M.add_rn
        (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) (clip pre ta tb)) (clip pre ta tb))
        (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One (clip pre ta tb))
          (M.sub_rn float64One (clip pre ta tb)))))))
      ‖(L0.val : ℂ) ^ 2 * (t : ℂ) ^ 2 + (rc.val : ℂ) ^ 2 * (1 - (t : ℂ)) ^ 2‖ := by
  classical
  have u0 := u_pos
  have us := u_small
  have t0 : 0 ≤ t := ta0.trans t1
  have t11 : t ≤ 1 := t2.trans tb1
  have nt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg t0]
  have n1t : ‖1 - (t : ℂ)‖ = 1 - t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨kf, k1, k2, kc⟩ := clip_spec pref af bf (show ta.val ≤ tb.val by
    have : (0 : ℝ) ≤ 125 / 10 ^ 9 := by positivity
    linarith)
  have kc' := kc t t1 t2
  generalize clip pre ta tb = K at kf k1 k2 kc'
  have k0 : 0 ≤ K.val := ta0.trans k1
  have k11 : K.val ≤ 1 := k2.trans tb1
  set D := C * ((t - p) ^ 2 + q ^ 2) with hD
  have nd : ‖(L0.val : ℂ) ^ 2 * (t : ℂ) ^ 2 + (rc.val : ℂ) ^ 2 * (1 - (t : ℂ)) ^ 2‖ = D := by
    have e : (L0.val : ℂ) ^ 2 * (t : ℂ) ^ 2 + (rc.val : ℂ) ^ 2 * (1 - (t : ℂ)) ^ 2
        = ((L0.val ^ 2 * t ^ 2 + rc.val ^ 2 * (1 - t) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, dfac, Real.norm_of_nonneg]
    exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [nd]
  -- the minimiser
  have q00 : 0 < q := lt_of_lt_of_le (by norm_num) q0
  have close : |K.val - p| ≤ |t - p| + 20 * u := by
    have h1 := abs_sub_le K.val pre.val p
    have h2 := abs_sub_le t p pre.val
    rw [abs_sub_comm p] at h2
    linarith
  have dK : (K.val - p) ^ 2 + q ^ 2 ≤ (1 + 425 * u) * ((t - p) ^ 2 + q ^ 2) := by
    set y := |t - p| with hy
    have y0 : 0 ≤ y := abs_nonneg _
    have y2 : (t - p) ^ 2 = y ^ 2 := (sq_abs _).symm
    have h1 : (K.val - p) ^ 2 ≤ (y + 20 * u) ^ 2 := by
      rw [← sq_abs (K.val - p)]
      exact pow_le_pow_left₀ (abs_nonneg _) close 2
    have h2 : 40 * u * y ≤ 420 * u * (y ^ 2 + q ^ 2) := by
      have h3 : 2 * q * y ≤ y ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (y - q)]
      have h4 : 2 / 21 * y ≤ 2 * q * y := mul_le_mul_of_nonneg_right (by linarith) y0
      have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) (show (0 : ℝ) ≤ 420 * u by linarith)
      linarith
    have h6 : 400 * u ^ 2 ≤ 5 * u * (y ^ 2 + q ^ 2) := by
      have h7 : (1 : ℝ) / 441 ≤ y ^ 2 + q ^ 2 := by
        have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 21) q0 2
        have e : ((1 : ℝ) / 21) ^ 2 = 1 / 441 := by norm_num
        linarith [sq_nonneg y]
      have h9 : 400 * u ≤ 5 * (1 / 441) :=
        le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
      have h10 := mul_le_mul_of_nonneg_right (h9.trans (mul_le_mul_of_nonneg_left h7 (by norm_num))) u0.le
      have e : 400 * u ^ 2 = 400 * u * u := by ring
      linarith
    have e : (y + 20 * u) ^ 2 = y ^ 2 + 40 * u * y + 400 * u ^ 2 := by ring
    rw [y2]
    linarith
  have dKt : C * ((K.val - p) ^ 2 + q ^ 2) ≤ (1 + 425 * u) * D := by
    have h := mul_le_mul_of_nonneg_left dK (show (0 : ℝ) ≤ C by linarith)
    have e : C * ((1 + 425 * u) * ((t - p) ^ 2 + q ^ 2)) = (1 + 425 * u) * D := by rw [hD]; ring
    linarith
  rw [← dfac] at dKt
  have DK : 200 / 441 ≤ L0.val ^ 2 * K.val ^ 2 + rc.val ^ 2 * (1 - K.val) ^ 2 := by
    rw [dfac]
    have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 21) q0 2
    have e : ((1 : ℝ) / 21) ^ 2 = 1 / 441 := by norm_num
    have h9 : 200 * (1 / 441) ≤ C * ((K.val - p) ^ 2 + q ^ 2) :=
      mul_le_mul C1 (by linarith [sq_nonneg (K.val - p)]) (by norm_num) (by linarith)
    linarith
  -- the rounded value
  have η : etaMin ≤ 1 / 10 ^ 300 := etaMin_tiny
  have η0 := etaMin_nonneg
  have η1 : etaMin ≤ 1 := eta_u.trans (by linarith)
  have LL : L0.val * L0.val ≤ 10000 := by
    have := mul_le_mul L2 L2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_mul_self] at this
    exact this.trans (by norm_num)
  have rr : rc.val * rc.val ≤ 40000 := by
    have := mul_le_mul r2 r2 (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_mul_self] at this
    exact this.trans (by norm_num)
  have L00 := mul_self_nonneg L0.val
  have r00 := mul_self_nonneg rc.val
  have step : ∀ (a b : Float64Val), a.IsFin → b.IsFin → 0 ≤ a.val → 0 ≤ b.val → a.val * b.val ≤ 10 ^ 9 →
      (M.mul_rn a b).IsFin ∧ 0 ≤ (M.mul_rn a b).val ∧
        (M.mul_rn a b).val ≤ (1 + u) * (a.val * b.val) + etaMin := by
    intro a b af' bf' a0 b0 ab
    have p0' := mul_nonneg a0 b0
    obtain ⟨f, v⟩ := mul2 M af' bf' (abs_le300 p0' (ab.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    rw [v]
    exact ⟨f, rn_nonneg M p0', rn_above M p0'⟩
  have u2 : 1 + u ≤ 2 := by linarith
  have L2f : (M.mul_rn L0 L0).IsFin ∧ (M.mul_rn L0 L0).val ≤ (1 + u) * (L0.val * L0.val) + etaMin ∧
      0 ≤ (M.mul_rn L0 L0).val := by
    obtain ⟨f, v⟩ := mul2 M Lf Lf (abs_le300 L00 (LL.trans (le_trans (by norm_num : (10000 : ℝ) ≤ 10 ^ 4)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
    rw [v]; exact ⟨f, rn_above M L00, rn_nonneg M L00⟩
  have r2f : (M.mul_rn rc rc).IsFin ∧ (M.mul_rn rc rc).val ≤ (1 + u) * (rc.val * rc.val) + etaMin ∧
      0 ≤ (M.mul_rn rc rc).val := by
    obtain ⟨f, v⟩ := mul2 M rf rf (abs_le300 r00 (rr.trans (le_trans (by norm_num : (40000 : ℝ) ≤ 10 ^ 5)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
    rw [v]; exact ⟨f, rn_above M r00, rn_nonneg M r00⟩
  have small : ∀ {y B : ℝ}, 0 ≤ y → y ≤ B → (1 + u) * y + etaMin ≤ 2 * B + 1 := by
    intro y B y0 yB
    have := mul_le_mul u2 yB y0 (by norm_num)
    linarith
  obtain ⟨s'f, sv⟩ := sub2 M one_fin.1 kf (by
    rw [one_fin.2]
    exact abs_le300 (by linarith) (le_trans (by linarith : 1 - K.val ≤ 1) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))))
  rw [one_fin.2] at sv
  have v0 : 0 ≤ (M.sub_rn float64One K).val := by rw [sv]; exact rn_nonneg M (by linarith)
  have va : (M.sub_rn float64One K).val ≤ (1 + u) * (1 - K.val) + etaMin := by
    rw [sv]; exact rn_above M (by linarith)
  have vb : (M.sub_rn float64One K).val ≤ 3 :=
    va.trans ((small (B := 1) (by linarith) (by linarith)).trans (by norm_num))
  have B1 : (M.mul_rn L0 L0).val ≤ 20001 := L2f.2.1.trans ((small L00 LL).trans (by norm_num))
  obtain ⟨af1, a10, a1a⟩ := step _ K L2f.1 kf L2f.2.2 k0
    ((mul_le_mul B1 k11 k0 (by norm_num)).trans (by norm_num))
  have B2 : (M.mul_rn (M.mul_rn L0 L0) K).val ≤ 40003 :=
    a1a.trans ((small (mul_nonneg L2f.2.2 k0) (mul_le_mul B1 k11 k0 (by norm_num))).trans (by norm_num))
  obtain ⟨af2, a20, a2a⟩ := step _ K af1 kf a10 k0 ((mul_le_mul B2 k11 k0 (by norm_num)).trans (by norm_num))
  obtain ⟨wf1, w10, w1a⟩ := step _ _ s'f s'f v0 v0 ((mul_le_mul vb vb v0 (by norm_num)).trans (by norm_num))
  have W1 : (M.mul_rn (M.sub_rn float64One K) (M.sub_rn float64One K)).val ≤ 19 :=
    w1a.trans ((small (mul_nonneg v0 v0) (mul_le_mul vb vb v0 (by norm_num))).trans (by norm_num))
  have B3 : (M.mul_rn rc rc).val ≤ 80001 := r2f.2.1.trans ((small r00 rr).trans (by norm_num))
  obtain ⟨wf2, w20, w2a⟩ := step _ _ r2f.1 wf1 r2f.2.2 w10
    ((mul_le_mul B3 W1 w10 (by norm_num)).trans (by norm_num))
  have B4 : (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) K) K).val ≤ 10 ^ 6 :=
    a2a.trans ((small (mul_nonneg a10 k0) (mul_le_mul B2 k11 k0 (by norm_num))).trans (by norm_num))
  have B5 : (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One K) (M.sub_rn float64One K))).val
      ≤ 10 ^ 7 :=
    w2a.trans ((small (mul_nonneg r2f.2.2 w10) (mul_le_mul B3 W1 w10 (by norm_num))).trans (by norm_num))
  have sum0 := add_nonneg a20 w20
  obtain ⟨ef, ev⟩ := add2 M af2 wf2 (abs_le300 sum0 ((add_le_add B4 B5).trans (by norm_num)))
  have least0 : 0 ≤ (M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) K) K)
      (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One K) (M.sub_rn float64One K)))).val := by
    rw [ev]; exact rn_nonneg M sum0
  refine inv_up M ef least0 ?_ (fun _ => ?_)
  · rw [← nd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, nt, n1t, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq, sq, sq]
    have h1 := mul_le_mul LL (mul_le_mul t11 t11 t0 zero_le_one) (mul_nonneg t0 t0) (by norm_num)
    have h2 := mul_le_mul rr (mul_le_mul (show 1 - t ≤ 1 by linarith) (show 1 - t ≤ 1 by linarith)
      (by linarith) zero_le_one) (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    exact (add_le_add h1 h2).trans (le_trans (by norm_num : (10000 : ℝ) * (1 * 1) + 40000 * (1 * 1) ≤ 10 ^ 5)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  · -- every step loses at most `1 + u` and `η`
    set e := etaMin with he
    set w := 1 + u with hw
    have w0 : 0 ≤ w := by linarith
    have w1' : 1 ≤ w := by linarith
    have vv : (M.sub_rn float64One K).val * (M.sub_rn float64One K).val
        ≤ w ^ 2 * ((1 - K.val) * (1 - K.val)) + 13 * e := by
      have h1 := mul_le_mul va va v0 (add_nonneg (mul_nonneg w0 (by linarith)) η0)
      have h2 : w * (1 - K.val) ≤ 2 := by
        have := mul_le_mul u2 (show 1 - K.val ≤ 1 by linarith) (by linarith) (by norm_num)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 η0
      have h4 := mul_le_mul_of_nonneg_right η1 η0
      have e1 : (w * (1 - K.val) + e) * (w * (1 - K.val) + e)
          = w ^ 2 * ((1 - K.val) * (1 - K.val)) + 2 * (w * (1 - K.val) * e) + e * e := by ring
      linarith
    have g1 : (M.mul_rn (M.mul_rn L0 L0) K).val ≤ w ^ 2 * (L0.val * L0.val * K.val) + 3 * e := by
      refine a1a.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2f.2.1 k0) w0
      have h2 : w * K.val ≤ 2 := by
        have := mul_le_mul u2 k11 k0 (by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h2 η0
      have e1 : w * ((w * (L0.val * L0.val) + e) * K.val)
          = w ^ 2 * (L0.val * L0.val * K.val) + w * K.val * e := by ring
      linarith
    have g2 : (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) K) K).val
        ≤ w ^ 3 * (L0.val * L0.val * K.val * K.val) + 7 * e := by
      refine a2a.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g1 k0) w0
      have h2 : w * K.val ≤ 2 := by
        have := mul_le_mul u2 k11 k0 (by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 3 * e by linarith)
      have e1 : w * ((w ^ 2 * (L0.val * L0.val * K.val) + 3 * e) * K.val)
          = w ^ 3 * (L0.val * L0.val * K.val * K.val) + w * K.val * (3 * e) := by ring
      linarith
    have g3 : (M.mul_rn (M.sub_rn float64One K) (M.sub_rn float64One K)).val
        ≤ w ^ 3 * ((1 - K.val) * (1 - K.val)) + 27 * e := by
      refine w1a.trans ?_
      have h1 := mul_le_mul_of_nonneg_left vv w0
      have h3 := mul_le_mul_of_nonneg_right u2 (show (0 : ℝ) ≤ 13 * e by linarith)
      have e1 : w * (w ^ 2 * ((1 - K.val) * (1 - K.val)) + 13 * e)
          = w ^ 3 * ((1 - K.val) * (1 - K.val)) + w * (13 * e) := by ring
      linarith
    have k2' : (1 - K.val) * (1 - K.val) ≤ 1 :=
      (mul_le_mul (show 1 - K.val ≤ 1 by linarith) (show 1 - K.val ≤ 1 by linarith) (by linarith)
        zero_le_one).trans (by norm_num)
    have g4 : (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One K) (M.sub_rn float64One K))).val
        ≤ w ^ 5 * (rc.val * rc.val * ((1 - K.val) * (1 - K.val))) + 5000000 * e := by
      refine w2a.trans ?_
      have s2 := mul_self_nonneg (1 - K.val)
      have h1 := mul_le_mul r2f.2.1 g3 w10 (add_nonneg (mul_nonneg w0 r00) η0)
      have h2 : (w * (rc.val * rc.val) + e) * (w ^ 3 * ((1 - K.val) * (1 - K.val)) + 27 * e)
          ≤ w ^ 4 * (rc.val * rc.val * ((1 - K.val) * (1 - K.val))) + 2200000 * e := by
        have e1 : (w * (rc.val * rc.val) + e) * (w ^ 3 * ((1 - K.val) * (1 - K.val)) + 27 * e)
            = w ^ 4 * (rc.val * rc.val * ((1 - K.val) * (1 - K.val))) + 27 * (w * (rc.val * rc.val)) * e
              + w ^ 3 * ((1 - K.val) * (1 - K.val)) * e + 27 * (e * e) := by ring
        have h3 : w * (rc.val * rc.val) ≤ 80000 := by
          have := mul_le_mul u2 rr r00 (by norm_num); linarith
        have h4 : w ^ 3 * ((1 - K.val) * (1 - K.val)) ≤ 8 := by
          have := mul_le_mul (pow_le_pow_left₀ w0 u2 3) k2' s2 (by positivity)
          exact this.trans (by norm_num)
        have h5 := mul_le_mul_of_nonneg_right h3 η0
        have h6 := mul_le_mul_of_nonneg_right h4 η0
        have h7 := mul_le_mul_of_nonneg_right η1 η0
        rw [e1]
        linarith
      have h8 := mul_le_mul_of_nonneg_left (h1.trans h2) w0
      have h9 := mul_le_mul_of_nonneg_right u2 (show (0 : ℝ) ≤ 2200000 * e by linarith)
      have e2 : w * (w ^ 4 * (rc.val * rc.val * ((1 - K.val) * (1 - K.val))) + 2200000 * e)
          = w ^ 5 * (rc.val * rc.val * ((1 - K.val) * (1 - K.val))) + w * (2200000 * e) := by ring
      linarith
    set X := L0.val * L0.val * K.val * K.val with hX
    set Y := rc.val * rc.val * ((1 - K.val) * (1 - K.val)) with hY
    have X0 : 0 ≤ X := mul_nonneg (mul_nonneg L00 k0) k0
    have Y0 : 0 ≤ Y := mul_nonneg r00 (mul_self_nonneg _)
    have XY : X + Y = L0.val ^ 2 * K.val ^ 2 + rc.val ^ 2 * (1 - K.val) ^ 2 := by rw [hX, hY]; ring
    rw [← XY] at dKt DK
    have w35 : w ^ 3 ≤ w ^ 5 := pow_le_pow_right₀ w1' (by norm_num)
    have sum : (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) K) K).val
        + (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One K) (M.sub_rn float64One K))).val
        ≤ w ^ 5 * (X + Y) + 6000000 * e := by
      have h1 := mul_le_mul_of_nonneg_right w35 X0
      have e1 : w ^ 5 * (X + Y) = w ^ 5 * X + w ^ 5 * Y := by ring
      linarith
    have least : (M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) K) K)
        (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One K) (M.sub_rn float64One K)))).val
        ≤ w ^ 6 * (X + Y) + 13000000 * e := by
      rw [ev]
      refine (rn_above M sum0).trans ?_
      have h1 := mul_le_mul_of_nonneg_left sum w0
      have h2 := mul_le_mul_of_nonneg_right u2 (show (0 : ℝ) ≤ 6000000 * e by linarith)
      have e1 : w * (w ^ 5 * (X + Y) + 6000000 * e) = w ^ 6 * (X + Y) + w * (6000000 * e) := by ring
      linarith
    have w6 : w ^ 6 ≤ 1 + 7 * u := by
      have h1 : u ≤ 1 / 1000 := by linarith
      have h2 : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left h1 u0.le
      have h3 : w ^ 2 ≤ 1 + 201 / 100 * u := by
        have e1 : w ^ 2 = 1 + 2 * u + u * u := by rw [hw]; ring
        linarith
      have h4 := pow_le_pow_left₀ (sq_nonneg w) h3 3
      have h5 : (1 + 201 / 100 * u) ^ 3 = 1 + 603 / 100 * u + 121203 / 10000 * (u * u)
          + 8120601 / 1000000 * (u * u) * u := by ring
      have h6 : u * u * u ≤ u * u * (1 / 1000) := mul_le_mul_of_nonneg_left h1 (mul_nonneg u0.le u0.le)
      rw [← pow_mul] at h4
      linarith
    have eu : 13000000 * e ≤ u * (X + Y) := by
      have h1 : 13000000 * e ≤ 13000000 * (1 / 10 ^ 300) := mul_le_mul_of_nonneg_left η (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left DK u0.le
      refine h1.trans (le_trans ?_ h2)
      have h3 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 40 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 13000000)).trans ?_
      rw [two_u_nat]; norm_num
    have D0 : 0 ≤ D := mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine least.trans ?_
    have h1 := mul_le_mul_of_nonneg_right w6 (add_nonneg X0 Y0)
    have h2 := mul_le_mul_of_nonneg_left dKt (show (0 : ℝ) ≤ 1 + 8 * u by linarith)
    have h3 : (1 + 8 * u) * (1 + 425 * u) ≤ 1 + 1100 * u := by
      have h4 : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) u0.le
      have e1 : (1 + 8 * u) * (1 + 425 * u) = 1 + 433 * u + 3400 * (u * u) := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 D0
    have e1 : (1 + 8 * u) * ((1 + 425 * u) * D) = (1 + 8 * u) * (1 + 425 * u) * D := by ring
    have e2 : (1 + 7 * u) * (X + Y) + u * (X + Y) = (1 + 8 * u) * (X + Y) := by ring
    linarith

private lemma interval_holds (M : ArithModel) {ta tb L0 rc pre : Float64Val} {C p q t x : ℝ} (af : ta.IsFin)
    (bf : tb.IsFin) (ta0 : 0 ≤ ta.val) (wide : 125 / 10 ^ 9 ≤ (tb.val - ta.val) / 2) (tb1 : tb.val ≤ 1)
    (Lf : L0.IsFin) (rf : rc.IsFin) (L2 : |L0.val| ≤ 100) (r2 : |rc.val| ≤ 200)
    (CL : C = L0.val ^ 2 + rc.val ^ 2) (C1 : 200 ≤ C) (pref : pre.IsFin) (prep : |pre.val - p| ≤ 10 * u)
    (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 1 / 21 ≤ q)
    (dfac : ∀ s : ℝ, L0.val ^ 2 * s ^ 2 + rc.val ^ 2 * (1 - s) ^ 2 = C * ((s - p) ^ 2 + q ^ 2))
    (t1 : ta.val ≤ t) (t2 : t ≤ tb.val) (x1 : |x| ≤ 1) :
    RadialHolds L0.val rc.val (t_bounds.interval M ta tb L0 rc pre) (t : ℂ) (x : ℂ) := by
  classical
  have u0 := u_pos
  have us := u_small
  have t0 : 0 ≤ t := ta0.trans t1
  have t11 : t ≤ 1 := t2.trans tb1
  have nt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg t0]
  have n1t : ‖1 - (t : ℂ)‖ = 1 - t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have tiny9 : (1 : ℝ) / 10 ^ 60 ≤ 125 / 10 ^ 9 := by
    have : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 9 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (by norm_num)
  have big50 : (1 : ℝ) ≤ 10 ^ 50 := one_le_pow₀ (by norm_num)
  have big40 : (10 : ℝ) ^ 0 ≤ 10 ^ 40 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [pow_zero] at big40
  have widen1 : (M.mul_rn float64One (widen M)).IsFin ∧ 1 ≤ (M.mul_rn float64One (widen M)).val := by
    obtain ⟨wf, -, -, w1, w2⟩ := widen_spec M
    obtain ⟨f, v⟩ := mul2 M one_fin.1 wf (by
      rw [one_fin.2, one_mul]
      exact abs_le300 (by linarith) (w2.trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
    refine ⟨f, ?_⟩
    rw [v, one_fin.2, one_mul]
    have h1' : M.rn 1 = 1 := rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    exact h1' ▸ rn_mono M w1
  have ellR : (M.mul_rn float64One (widen M)).IsFin ∧ ∀ n : ℕ,
      ‖(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval (x : ℂ)‖ ≤ (M.mul_rn float64One (widen M)).val ^ n := by
    refine ⟨widen1.1, fun n => ?_⟩
    have x' := abs_le.1 x1
    have f : ‖(x : ℂ) - 1‖ + ‖(x : ℂ) + 1‖ ≤ 2 * 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonpos (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
    have h := norm_T_le_of_foci le_rfl f n
    have e : (1 : ℝ) + Real.sqrt (1 ^ 2 - 1) = 1 := by norm_num
    rw [e, one_pow] at h
    exact h.trans (one_le_pow₀ widen1.2)
  -- `t_up`, `s_up`
  have tbpos : 1 / 10 ^ 60 ≤ tb.val := tiny9.trans (by linarith)
  have t_up : IsUp (_up M tb) ‖(t : ℂ)‖ := by
    obtain ⟨f, le⟩ := up_le M bf (le_trans (by positivity) tbpos) (tb1.trans big50)
    exact ⟨f, by rw [nt]; exact t2.trans le⟩
  have s_up : IsUp (_up M (M.sub_rn float64One ta)) ‖1 - (t : ℂ)‖ := by
    have d0 : 125 / 10 ^ 9 ≤ 1 - ta.val := by
      have : (0 : ℝ) ≤ 125 / 10 ^ 9 := by positivity
      linarith
    obtain ⟨sf, sv⟩ := sub2 M one_fin.1 af (by
      rw [one_fin.2]
      exact abs_le300 (le_trans (by positivity) d0) (le_trans (by linarith : 1 - ta.val ≤ 1)
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))))
    rw [one_fin.2] at sv
    have r := rn_two_sided M (x := 1 - ta.val) (tiny9.trans d0)
    rw [← sv] at r
    have slo : 1 / 10 ^ 60 ≤ (M.sub_rn float64One ta).val := by
      refine le_trans ?_ r.1
      have h1 : (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 * (125 / 10 ^ 9) := by
        have : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 9 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        exact this.trans (by norm_num)
      exact h1.trans (mul_le_mul (by linarith) d0 (by positivity) (by linarith))
    have shi : (M.sub_rn float64One ta).val ≤ 10 ^ 50 := by
      refine r.2.trans (le_trans (mul_le_mul (show 1 + u ≤ 2 by linarith) (show 1 - ta.val ≤ 1 by linarith)
        (le_trans (by positivity) d0) (by norm_num)) (le_trans (by norm_num : (2 : ℝ) * 1 ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    obtain ⟨f, lo, -⟩ := up_spec M sf slo shi
    refine ⟨f, ?_⟩
    rw [n1t]
    refine le_trans ?_ lo
    have k : 1 ≤ (1 + 9006 * u) * (1 - u) := by
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      nlinarith
    have h1 := le_mul_of_one_le_left (le_trans (by positivity) d0) k
    have h2 := mul_le_mul_of_nonneg_left r.1 (show (0 : ℝ) ≤ 1 + 9006 * u by linarith)
    linarith
  -- `t_inv`, `s_inv`
  have t_inv : IsInv (_up M (if Float64Val.lt float64Zero ta then inverse M ta else .posInf)) ‖(t : ℂ)‖ := by
    split_ifs with test
    swap
    · exact isInv_posInf M _
    rw [nt]
    exact inv_up M af ta0 (t11.trans big40) (fun _ => t1.trans (le_mul_of_one_le_left t0 (by linarith)))
  have s_inv : IsInv (_up M (if Float64Val.lt tb float64One then inverse M (M.sub_rn float64One tb) else .posInf))
      ‖1 - (t : ℂ)‖ := by
    split_ifs with test
    swap
    · exact isInv_posInf M _
    have tb1' := val_lt_of_lt bf one_fin.1 test
    rw [one_fin.2] at tb1'
    have tb9 : 1 / 10 ^ 9 ≤ tb.val := le_trans (by norm_num : (1 : ℝ) / 10 ^ 9 ≤ 125 / 10 ^ 9) (by linarith)
    have d0 := one_sub_ge (isFloat64Unbounded_val bf) tb9 tb1'
    have d1 : 1 - tb.val ≤ 1 := by
      have : (0 : ℝ) ≤ tb.val := le_trans (by positivity) tb9
      linarith
    obtain ⟨sf, sv⟩ := sub2 M one_fin.1 bf (by
      rw [one_fin.2]
      exact abs_le300 (le_trans (by positivity) d0) (d1.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))))
    rw [one_fin.2] at sv
    have r := rn_two_sided M (x := 1 - tb.val) d0
    rw [← sv] at r
    have s0 : 0 ≤ (M.sub_rn float64One tb).val :=
      le_trans (mul_nonneg (by linarith) (le_trans (by positivity) d0)) r.1
    rw [n1t]
    refine inv_up M sf s0 ((show 1 - t ≤ 1 by linarith).trans big40) (fun _ => r.2.trans ?_)
    exact mul_le_mul (by linarith) (by linarith) (le_trans (by positivity) d0) (by linarith)
  have d_inv := interval_dinv M af bf ta0 wide tb1 Lf rf L2 r2 CL C1 pref prep p0 p1 q0 dfac t1 t2
  exact ⟨t_up, s_up, t_inv, s_inv, d_inv, ellR⟩

/-- **`t_bounds`** (page: conclusions of `t_bounds`). For every ellipse `ρ` of `ELLIPSES` (the double the program
holds) and every `ζ` of its region, the six numbers of the table hold at `T = centre + half * ζ`; the second group of
numbers holds at every real `t` of the sub-cell, and its reciprocals are `+∞` at the ends 0 and 1. -/
theorem t_bounds.contract (M : ArithModel) {ta tb t0 t1 L0 rc : Float64Val}
    (h : t_bounds.Arguments ta tb t0 t1 L0 rc) {out : (Fin 7 → RadialRow) × RadialRow}
    (returned : out ∈ t_bounds M ta tb t0 t1 L0 rc) :
    (∀ (j : Fin 7) (ζ : ℂ), InEllipse (lit M (ellipses j)).val ζ →
      RadialHolds L0.val rc.val (out.1 j) (((ta.val + tb.val) / 2 : ℝ) + ((tb.val - ta.val) / 2 : ℝ) * ζ)
        ((((ta.val + tb.val) / 2 : ℝ) + ((tb.val - ta.val) / 2 : ℝ) * ζ - ((t0.val + t1.val) / 2 : ℝ))
          / ((t1.val - t0.val) / 2 : ℝ))) ∧
    (∀ t ∈ Set.Icc ta.val tb.val, RadialHolds L0.val rc.val out.2 (t : ℂ)
      (((t - (t0.val + t1.val) / 2) / ((t1.val - t0.val) / 2) : ℝ) : ℂ)) ∧
    (ta.val = 0 → out.2.t_inv = .posInf) ∧ (tb.val = 1 → out.2.s_inv = .posInf) := by
  classical
  have u0 := u_pos
  have us := u_small
  obtain ⟨⟨af, bf, f0, f1, Lf, rf⟩, t00, lower, wide, upper', t11, ⟨L1, L2⟩, ⟨r1, r2⟩⟩ := h
  have ta0 : 0 ≤ ta.val := t00.trans lower
  have tb1 : tb.val ≤ 1 := upper'.trans t11
  have w7 : (1 : ℝ) / 10 ^ 7 ≤ (tb.val - ta.val) / 2 := le_trans (by norm_num) wide
  have w9 : (0 : ℝ) < 125 / 10 ^ 9 := by positivity
  rw [t_bounds_def] at returned
  obtain ⟨pre, hpre, pim, hpim, table, htable, eo⟩ := returned
  rw [Prog.mem_pure] at eo
  subst eo
  obtain ⟨gf, gm, sf, sl, su⟩ := centre_spread M af bf ta0 (tb1.trans one_le_two) w7
  obtain ⟨mf, me, hf, he⟩ := mid_half M f0 f1 t00 (t11.trans one_le_two)
    (le_trans (by norm_num : (1 : ℝ) / 10 ^ 21 ≤ 1 / 10 ^ 7) (le_trans w7 (by linarith)))
  obtain ⟨c2f, c2e, C1, C2, pref, prep, pimf, pimp, q0, q1, p0, p1⟩ :=
    pole_spec M Lf rf L1 L2 r1 r2 hpre hpim
  set C := L0.val ^ 2 + rc.val ^ 2 with CL
  have C0 : 0 < C := by linarith
  set p := rc.val ^ 2 / C with hp
  set q := rc.val * L0.val / C with hq
  have Cp : C * p = rc.val ^ 2 := by rw [hp]; field_simp
  have pq : p ^ 2 + q ^ 2 = p := by
    rw [hp, hq]
    field_simp
    rw [CL]; ring
  have dreal : ∀ s : ℝ, L0.val ^ 2 * s ^ 2 + rc.val ^ 2 * (1 - s) ^ 2 = C * ((s - p) ^ 2 + q ^ 2) := by
    intro s
    have e : C * ((s - p) ^ 2 + q ^ 2) = C * s ^ 2 - 2 * s * (C * p) + C * (p ^ 2 + q ^ 2) := by ring
    rw [e, pq, Cp, CL]; ring
  have dfac : ∀ T : ℂ, (L0.val : ℂ) ^ 2 * T ^ 2 + (rc.val : ℂ) ^ 2 * (1 - T) ^ 2
      = (C : ℂ) * ((T - ⟨p, q⟩) * (T - ⟨p, -q⟩)) := by
    intro T
    have e1 : (⟨p, q⟩ : ℂ) = (p : ℂ) + (q : ℂ) * Complex.I := by apply Complex.ext <;> simp
    have e2 : (⟨p, -q⟩ : ℂ) = (p : ℂ) - (q : ℂ) * Complex.I := by apply Complex.ext <;> simp
    have e3 : (T - ⟨p, q⟩) * (T - ⟨p, -q⟩) = T ^ 2 - 2 * T * (p : ℂ) + ((p ^ 2 + q ^ 2 : ℝ) : ℂ) := by
      rw [e1, e2]
      push_cast
      linear_combination (-(q : ℂ) ^ 2) * Complex.I_sq
    have Cp' : (C : ℂ) * (p : ℂ) = (rc.val : ℂ) ^ 2 := by exact_mod_cast Cp
    have CL' : (C : ℂ) = (L0.val : ℂ) ^ 2 + (rc.val : ℂ) ^ 2 := by rw [CL]; push_cast; ring
    rw [e3, pq]
    linear_combination (2 * T - 1) * Cp' - T ^ 2 * CL'
  have mm : (ta.val + tb.val) / 2 - (tb.val - ta.val) / 2 = ta.val := by ring
  have mp : (ta.val + tb.val) / 2 + (tb.val - ta.val) / 2 = tb.val := by ring
  have mce : |(M.div_rn (M.add_rn t0 t1) (lit M 2)).val - (t0.val + t1.val) / 2| ≤ u * ((t0.val + t1.val) / 2) := me
  have t01 : t0.val ≤ t1.val := by linarith
  refine ⟨fun j ζ hz => ?_, fun t ht => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨ρf, ρ1, ρ2⟩ := rho_bounds M j
    exact row_holds M ρf ρ1 ρ2 gf gm (by linarith) (by linarith) sf wide sl su mf mce (by linarith)
      (by linarith) hf he (by linarith) (by linarith) c2f c2e C1 C2 pref prep pimf pimp p0 p1 q0 q1 dfac
      (htable j) hz
  · have hc0 : 0 < (t1.val - t0.val) / 2 := by linarith
    have x1 : |(t - (t0.val + t1.val) / 2) / ((t1.val - t0.val) / 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hc0, div_le_one hc0, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    exact interval_holds M af bf ta0 wide tb1 Lf rf
      (by rw [abs_of_nonneg (by linarith)]; exact L2) (by rw [abs_of_nonneg (by linarith)]; exact r2) CL C1 pref prep
      p0 p1 q0 dreal ht.1 ht.2 x1
  · change _up M (if Float64Val.lt float64Zero ta then inverse M ta else .posInf) = .posInf
    rw [if_neg, up_posInf]
    rw [lt_iff_val zero_fin.1 af, zero_fin.2, e]
    exact lt_irrefl _
  · change _up M (if Float64Val.lt tb float64One then inverse M (M.sub_rn float64One tb) else .posInf) = .posInf
    rw [if_neg, up_posInf]
    rw [lt_iff_val bf one_fin.1, one_fin.2, e]
    exact lt_irrefl _

/-! #### A result exists, and the hypotheses can hold -/

private lemma exists_mod (z : ComplexF) : ∃ m, m ∈ numpy_abs_small z := by
  obtain ⟨M⟩ := arith_exists
  by_cases hz : ComplexF.IsFin z ∧ ‖ComplexF.val z‖ ≤ 2 ^ 100
  swap
  · exact ⟨.posInf, ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim, fun a b => absurd ⟨a, b⟩ hz⟩, fun h => h.elim⟩
  have n0 := norm_nonneg (ComplexF.val z)
  obtain ⟨f, v⟩ := lit_ok M (x := ‖ComplexF.val z‖) (by rw [abs_of_nonneg n0]; exact hz.2)
  refine ⟨lit M ‖ComplexF.val z‖, ⟨nni_of f (v ▸ rn_nonneg M n0), fun _ => ⟨hz.1, fun big => ?_⟩, fun _ _ => f⟩,
    fun _ small => ?_⟩
  · rw [v]
    have h := rn_rel_err_pos M (x := ‖ComplexF.val z‖) (le_trans tiny_le big)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ n0)
    linarith [u_nonneg]
  · rw [v]
    have h := (abs_le.1 (abs_rn_sub_le_of_nonneg M n0)).2
    have h1 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 10 by linarith [u_small]) n0
    have h2 : etaMin ≤ 1 / 10 ^ 150 := le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) tiny_le
    linarith

private lemma exists_small (M : ArithModel) (c : ComplexF) (r : Float64Val) :
    ∃ out, out ∈ bernstein_radius_small M c r := by
  rw [bernstein_radius_small_def]
  exact Prog.exists_bind (exists_mod _) fun _ _ => Prog.exists_bind (exists_mod _) fun _ _ =>
    Prog.exists_bind (Assume.torch.exists_maximum _ _) fun _ _ => Prog.exists_pure _

private lemma exists_div (x y : Float64Val) : ∃ f, f ∈ numpy_div x y := by
  obtain ⟨M⟩ := arith_exists
  by_cases h : x.IsFin ∧ y.IsFin ∧ 1 / 2 ^ 1000 ≤ |y.val| ∧ |y.val| ≤ 2 ^ 1000 ∧ |x.val / y.val| ≤ 2 ^ 100
  swap
  · exact ⟨.posInf, fun a b c d e => absurd ⟨a, b, c, d, e⟩ h⟩
  obtain ⟨xf, yf, y1, _, b⟩ := h
  have y0 : y.val ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) y1)
  obtain ⟨f, v⟩ := div_ok M xf yf y0 b
  refine ⟨M.div_rn x y, fun _ _ _ _ _ => ⟨f, ?_⟩⟩
  rw [v]
  refine (abs_rn_sub_le M _).trans ?_
  have h1 := mul_nonneg u_nonneg (abs_nonneg (x.val / y.val))
  have h2 := etaMin_nonneg
  linarith

private lemma exists_cdiv (z : ComplexF) (d : Float64Val) : ∃ c, c ∈ numpy_cdiv z d := by
  obtain ⟨a, ha⟩ := exists_div z.1 d
  obtain ⟨b, hb⟩ := exists_div z.2 d
  exact ⟨(a, b), fun _ => ⟨ha, hb⟩⟩

private lemma exists_row (M : ArithModel) (g σ mid half c2 pre pim ρ : Float64Val) :
    ∃ e, e ∈ t_bounds.row M g σ mid half c2 pre pim ρ := by
  rw [t_bounds.row_def]
  refine Prog.exists_bind (ellipse_arcs.exists_result M ρ 32) fun _ _ => ?_
  refine Prog.exists_bind (exists_div _ _) fun _ _ => Prog.exists_bind (exists_div _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_mod _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_mod _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ =>
    Prog.exists_bind (exists_cdiv _ _) fun _ _ => exists_small M _ _) fun _ _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (_floor_at_zero.exists_result M (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (_floor_at_zero.exists_result M (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (exists_mod _) fun _ _ => Prog.exists_bind (exists_mod _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_mod _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_mod _) fun _ _ => ?_
  refine Prog.exists_bind (_floor_at_zero.exists_result M (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (_floor_at_zero.exists_result M (by norm_num) _) fun _ _ => ?_
  exact Prog.exists_pure _

theorem t_bounds.exists_result (M : ArithModel) (ta tb t0 t1 L0 rc : Float64Val) :
    ∃ out, out ∈ t_bounds M ta tb t0 t1 L0 rc := by
  rw [t_bounds_def]
  refine Prog.exists_bind (exists_div _ _) fun _ _ => Prog.exists_bind (exists_div _ _) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun _ => exists_row M _ _ _ _ _ _ _ _) fun _ _ => Prog.exists_pure _

/-- The hypotheses of `t_bounds` can hold. -/
example : ∃ ta tb t0 t1 L0 rc, t_bounds.Arguments ta tb t0 t1 L0 rc := by
  obtain ⟨M⟩ := arith_exists
  obtain ⟨tf, tv⟩ := lit_ok M (x := 10) (by norm_num)
  have h10 : M.rn 10 = 10 := rn_of_unbounded M ⟨10, 0, by norm_num, by norm_num, by norm_num⟩
  rw [h10] at tv
  refine ⟨float64Zero, float64One, float64Zero, float64One, lit M 10, lit M 10,
    ⟨⟨zero_fin.1, one_fin.1, zero_fin.1, one_fin.1, tf, tf⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [zero_fin.2, one_fin.2, tv]
  all_goals norm_num


/-! ### `theta_bounds`: the sub-cell in the angle -/

/-- The conclusions of `theta_bounds` for the four numbers `e`, at the angle `Θ` and at the point `v` of the mesh
cell. -/
structure AngularHolds (e : AngularRow) (Θ v : ℂ) : Prop where
  q_up : IsUp e.q_up ‖Complex.sin Θ‖
  x_up : IsUp e.x_up ‖Complex.cos Θ‖
  q_inv : IsInv e.q_inv ‖Complex.sin Θ‖
  ellR : e.ellR.IsFin ∧ ∀ n : ℕ, ‖(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval v‖ ≤ e.ellR.val ^ n

/-- What `theta_bounds` needs: the sub-cell `[ha, hb]` of `[0, π/2 + 10⁻¹²]` has half width at least `2.5·10⁻⁷`
(`h_θ ≥ 2.5·10⁻⁷`), and the mesh cell `[x0, x1]` of `[0, 1]` has width at least `10⁻²⁰`. The page asks
the same. The width is needed for a finite `ellR`; `x0 < x1` alone is not enough. The caller has `h_x ≥ 3.6·10⁻⁹`. -/
structure theta_bounds.Arguments (ha hb x0 x1 : Float64Val) : Prop where
  fin : ha.IsFin ∧ hb.IsFin ∧ x0.IsFin ∧ x1.IsFin
  ha_nonneg : 0 ≤ ha.val
  wide : 250 / 10 ^ 9 ≤ (hb.val - ha.val) / 2
  hb_le : hb.val ≤ Real.pi / 2 + 1 / 10 ^ 12
  x0_nonneg : 0 ≤ x0.val
  cell : 1 / 10 ^ 20 ≤ x1.val - x0.val
  x1_le : x1.val ≤ 1

private lemma abs_spec {x : Float64Val} (h : x.IsFin) : x.abs.IsFin ∧ x.abs.val = |x.val| := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin h
  exact ⟨trivial, rfl⟩

private lemma cosh_le_three {x : ℝ} {n : ℕ} (h : |x| ≤ n) : Real.cosh x ≤ 3 ^ n := by
  have h1 : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    have a := Real.exp_le_exp.2 (le_abs_self x)
    have b := Real.exp_le_exp.2 (neg_le_abs x)
    linarith
  have h2 : Real.exp |x| ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 h
  have h3 : Real.exp 1 ≤ 3 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
  exact h1.trans (h2.trans (pow_le_pow_left₀ (Real.exp_pos 1).le h3 n))

private lemma cosh57 : Real.cosh (57 / 10) ≤ 151 := by
  have e : Real.exp (57 / 10) ≤ 300 := by
    have h1 : Real.exp (57 / 10) ^ 10 = Real.exp 1 ^ 57 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 1 ≤ 272 / 100 := (le_of_lt Real.exp_one_lt_d9).trans (by norm_num)
    have h3 : Real.exp 1 ^ 57 ≤ 300 ^ 10 :=
      (pow_le_pow_left₀ (Real.exp_pos 1).le h2 57).trans (by norm_num)
    rw [← h1] at h3
    exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 h3
  have f : Real.exp (-(57 / 10)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [Real.cosh_eq]
  linarith

private lemma om_big {x : ℝ} (h : |x| ≤ 10 ^ 40) : |x| ≤ omegaMax / 2 := by
  have h1 : (2 : ℝ) ^ (300 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
  have h2 : (10 : ℝ) ^ 40 ≤ 2 ^ 200 / 2 := by norm_num
  have h3 : (2 : ℝ) ^ 200 ≤ 2 ^ (300 : ℤ) := by
    rw [show (2 : ℝ) ^ (300 : ℤ) = 2 ^ (300 : ℕ) by norm_cast]
    exact pow_le_pow_right₀ one_le_two (by norm_num)
  exact h.trans (h2.trans (div_le_div_of_nonneg_right (h3.trans h1) zero_le_two))

/-- The radius of the discs that contain the images: `R` times a hyperbolic cosine, raised. -/
private lemma rx_spec (M : ArithModel) {R c : Float64Val} {Z : ComplexF} (Rf : R.IsFin) (R0 : 1 / 10 ^ 9 ≤ R.val)
    (R1 : R.val ≤ 1 / 2) (Zf : Z.IsFin) (zi : |Z.2.val| ≤ 6)
    (hc : c ∈ numpy_real Real.cosh (M.add_rn Z.2.abs R)) :
    (_up M (M.mul_rn R c)).IsFin ∧
    (1 + 7000 * u) * (R.val * Real.cosh (|Z.2.val| + R.val)) ≤ (_up M (M.mul_rn R c)).val ∧
    (_up M (M.mul_rn R c)).val ≤ 10 ^ 4 := by
  have u0 := u_pos
  have us := u_small
  have uu : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
  obtain ⟨af, av⟩ := abs_spec Zf.2
  have R00 : 0 ≤ R.val := le_trans (by positivity) R0
  set Y := |Z.2.val| + R.val with hY
  have Y0 : 0 ≤ Y := add_nonneg (abs_nonneg _) R00
  have Y7 : Y ≤ 13 / 2 := by linarith
  have Ya : |Z.2.abs.val + R.val| ≤ 10 ^ 60 := by
    rw [av, ← hY, abs_of_nonneg Y0]
    exact Y7.trans (le_trans (by norm_num : (13 : ℝ) / 2 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  obtain ⟨yf, yv⟩ := add2 M af Rf (abs_le300' Ya)
  rw [av, ← hY] at yv
  generalize M.add_rn Z.2.abs R = y at hc yf yv
  have yY : |y.val - Y| ≤ 7 * u := by
    rw [yv]
    refine (abs_rn_sub_le M Y).trans ?_
    rw [abs_of_nonneg Y0]
    have := mul_le_mul_of_nonneg_left Y7 u0.le
    have := eta_u
    linarith
  have y7 : |y.val| ≤ 7 := by
    have := abs_sub_abs_le_abs_sub y.val Y
    rw [abs_of_nonneg Y0] at this
    have : 7 * u ≤ 1 / 2 := by linarith
    linarith
  have ch7 : Real.cosh y.val ≤ 2187 := (cosh_le_three (n := 7) (by exact_mod_cast y7)).trans (by norm_num)
  have ch1 : 1 ≤ Real.cosh y.val := Real.one_le_cosh _
  have acc := hc ⟨yf, y7.trans (by norm_num)⟩ (om_big (by
    rw [abs_of_nonneg (by linarith)]
    exact ch7.trans (le_trans (by norm_num : (2187 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
  obtain ⟨cf, ce⟩ := acc
  rw [abs_of_nonneg (show 0 ≤ Real.cosh y.val by linarith)] at ce
  have ce' := abs_le.1 ce
  have η : etaMin ≤ u * Real.cosh y.val := eta_u.trans (le_mul_of_one_le_right u0.le ch1)
  have clo : (1 - 1001 * u) * Real.cosh y.val ≤ c.val := by linarith [ce'.1]
  have chi : c.val ≤ 3000 := by
    have h1 := mul_le_mul (show 1001 * u ≤ 1 / 10 by linarith) ch7 (by linarith) (by norm_num)
    linarith [ce'.2]
  have c2 : 1 / 2 ≤ c.val := by
    refine le_trans ?_ clo
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - 1001 * u by linarith) ch1 zero_le_one (by linarith)
    linarith
  have Rc : |R.val * c.val| ≤ 1500 := by
    rw [abs_of_nonneg (mul_nonneg R00 (by linarith))]
    exact (mul_le_mul R1 chi (by linarith) (by norm_num)).trans (by norm_num)
  obtain ⟨pf, pv⟩ := mul2 M Rf cf (abs_le300' (Rc.trans
    (le_trans (by norm_num : (1500 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
  have low : 1 / 10 ^ 10 ≤ R.val * c.val := by
    have h1 := mul_le_mul R0 c2 (by norm_num) R00
    exact le_trans (by norm_num) h1
  have r := rn_two_sided M (x := R.val * c.val)
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) low)
  rw [← pv] at r
  generalize M.mul_rn R c = P at pf r ⊢
  have P0 : 1 / 10 ^ 60 ≤ P.val := by
    refine le_trans ?_ r.1
    have h1 : (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 * (1 / 10 ^ 10) := by
      have : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 11 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact this.trans (by norm_num)
    exact h1.trans (mul_le_mul (by linarith) low (by positivity) (by linarith))
  have P1 : P.val ≤ 3000 := by
    refine r.2.trans ?_
    have := mul_le_mul (show 1 + u ≤ 2 by linarith) ((le_abs_self _).trans Rc)
      (mul_nonneg R00 (by linarith)) (by norm_num)
    linarith
  obtain ⟨uf, ulo, uhi⟩ := up_spec M pf P0 (P1.trans (le_trans (by norm_num : (3000 : ℝ) ≤ 10 ^ 4)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨uf, ?_, ?_⟩
  swap
  · refine uhi.trans ?_
    have := mul_le_mul (show 1 + 9010 * u ≤ 2 by linarith) P1 (le_trans (by positivity) P0) (by norm_num)
    exact this.trans (by norm_num)
  refine le_trans ?_ ulo
  -- `cosh` of the rounded argument
  have cY : (1 - 7 * u) * Real.cosh Y ≤ Real.cosh y.val := by
    have h1 := ellipse.cosh_le_mul_exp Y y.val
    rw [abs_sub_comm] at h1
    have h2 : Real.exp |y.val - Y| ≤ Real.exp (7 * u) := Real.exp_le_exp.2 yY
    have h3 : Real.exp (7 * u) ≤ 1 / (1 - 7 * u) :=
      Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
    have h4 := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith))
    rw [mul_one_div, le_div_iff₀ (by linarith)] at h4
    linarith
  have cY0 : 0 ≤ Real.cosh Y := (Real.cosh_pos _).le
  have k : 1 + 7000 * u ≤ (1 + 9006 * u) * (1 - u) * (1 - 1001 * u) * (1 - 7 * u) := by
    have h1 : 1 + 8000 * u ≤ (1 + 9006 * u) * (1 - u) * (1 - 1001 * u) := by
      have a : 1 + 9004 * u ≤ (1 + 9006 * u) * (1 - u) := by nlinarith
      have b := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ 1 - 1001 * u by linarith)
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 - 7 * u by linarith)
    nlinarith
  have m1 := mul_le_mul_of_nonneg_right k (mul_nonneg R00 cY0)
  have m2 : (1 - 1001 * u) * ((1 - 7 * u) * Real.cosh Y) ≤ c.val :=
    (mul_le_mul_of_nonneg_left cY (by linarith)).trans clo
  have m3 := mul_le_mul_of_nonneg_left m2 R00
  have m4 := mul_le_mul_of_nonneg_left m3 (show (0 : ℝ) ≤ 1 - u by linarith)
  have m5 := mul_le_mul_of_nonneg_left (m4.trans r.1) (show (0 : ℝ) ≤ 1 + 9006 * u by linarith)
  have e : (1 + 9006 * u) * (1 - u) * (1 - 1001 * u) * (1 - 7 * u) * (R.val * Real.cosh Y)
      = (1 + 9006 * u) * ((1 - u) * (R.val * ((1 - 1001 * u) * ((1 - 7 * u) * Real.cosh Y)))) := by ring
  linarith

/-- The complex sine or cosine of one point. -/
private lemma trig_spec {F : ℂ → ℂ} (bound : ∀ w, ‖F w‖ ≤ Real.cosh w.im) {Z s : ComplexF} (Zf : Z.IsFin)
    (zr : |Z.1.val| ≤ 20) (zi : |Z.2.val| ≤ 57 / 10) (hs : s ∈ numpy_cfun F Z) :
    s.IsFin ∧ ‖s.val - F Z.val‖ ≤ 2000 * u * ‖F Z.val‖ + 2 * etaMin ∧ ‖s.val‖ ≤ 200 ∧ |s.1.val| ≤ 200 ∧
      ‖F Z.val‖ ≤ 151 := by
  have u0 := u_pos
  have us := u_small
  have Fb : ‖F Z.val‖ ≤ 151 := by
    refine (bound _).trans (le_trans (Real.cosh_le_cosh.2 ?_) cosh57)
    change |Z.2.val| ≤ |(57 : ℝ) / 10|
    rw [abs_of_pos (show (0 : ℝ) < 57 / 10 by norm_num)]
    exact zi
  obtain ⟨sf, re, im⟩ := hs Zf (zr.trans (by norm_num)) (zi.trans (by norm_num))
  have d : ‖s.val - F Z.val‖ ≤ 2000 * u * ‖F Z.val‖ + 2 * etaMin := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |s.1.val - (F Z.val).re| + |s.2.val - (F Z.val).im| ≤ _
    have a := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (F Z.val)) (show (0 : ℝ) ≤ 1000 * u by linarith)
    have b := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (F Z.val)) (show (0 : ℝ) ≤ 1000 * u by linarith)
    linarith
  have s2 : ‖s.val‖ ≤ 200 := by
    have h1 := norm_le_norm_add_norm_sub' s.val (F Z.val)
    have h2 := mul_le_mul (show 2000 * u ≤ 1 / 10 by linarith) Fb (norm_nonneg _) (by norm_num)
    have h3 := eta_u
    have h4 : u ≤ 1 := by linarith
    linarith
  exact ⟨sf, d, s2, (Complex.abs_re_le_norm s.val).trans s2, Fb⟩

/-- The image of a disc `|w - T| ≤ R - δ` under a function whose derivative is bounded by `cosh` of the imaginary
part. -/
private lemma lip_disc {F : ℂ → ℂ} (lip : ∀ p q, ‖F p - F q‖ ≤ ‖p - q‖ * Real.cosh (|q.im| + ‖p - q‖)) {w : ℂ}
    {T : ComplexF} {R δ : ℝ} (R0 : 0 ≤ R) (δ0 : 0 ≤ δ) (h : ‖w - T.val‖ ≤ R - δ) :
    ‖F w - F T.val‖ ≤ (R - δ) * Real.cosh (|T.2.val| + R) := by
  refine (lip w T.val).trans (mul_le_mul h ?_ (Real.cosh_pos _).le (le_trans (norm_nonneg _) h))
  refine Real.cosh_le_cosh.2 ?_
  have e : T.val.im = T.2.val := rfl
  rw [e, abs_of_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)), abs_of_nonneg (add_nonneg (abs_nonneg _) R0)]
  linarith

/-- The upper bound `_up(max(|F(TH)| + RX))` of `|F|` on the ellipse, `F` the sine or the cosine. -/
private lemma trig_up (M : ArithModel) {F : ℂ → ℂ} (diff : Differentiable ℂ F)
    (lip : ∀ p q, ‖F p - F q‖ ≤ ‖p - q‖ * Real.cosh (|q.im| + ‖p - q‖)) {m h a : ℝ} (a1 : 1 < a)
    (sym : ∀ z : ℂ, ‖F ((m : ℂ) + (h : ℂ) * conj z)‖ = ‖F ((m : ℂ) + (h : ℂ) * z)‖)
    {T s : Fin 32 → ComplexF} {f RX : Fin 32 → Float64Val} {R x : Float64Val} (Tf : ∀ k, (T k).IsFin)
    (R0 : 1 / 10 ^ 9 ≤ R.val)
    (cov : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖((m : ℂ) + h * ellipse.point a φ) - (T k).val‖ ≤ R.val - 6 / 10 ^ 13)
    (sf : ∀ k, (s k).IsFin) (se : ∀ k, ‖(s k).val - F (T k).val‖ ≤ 2000 * u * ‖F (T k).val‖ + 2 * etaMin)
    (sb : ∀ k, ‖(s k).val‖ ≤ 200) (hf : ∀ k, f k ∈ numpy_abs_small (s k)) (Xf : ∀ k, (RX k).IsFin)
    (Xlo : ∀ k, (1 + 7000 * u) * (R.val * Real.cosh (|(T k).2.val| + R.val)) ≤ (RX k).val)
    (Xhi : ∀ k, (RX k).val ≤ 10 ^ 4) (hx : x ∈ Assume.torch.max fun k => M.add_rn (f k) (RX k))
    {ζ : ℂ} (hz : ellipse.foci ζ ≤ 2 * a) : IsUp (_up M x) ‖F ((m : ℂ) + (h : ℂ) * ζ)‖ := by
  have u0 := u_pos
  have us := u_small
  have R00 : 0 ≤ R.val := le_trans (by positivity) R0
  have X30 : ∀ k, 1 / 10 ^ 30 ≤ (RX k).val := by
    intro k
    refine le_trans ?_ (Xlo k)
    have h1 := Real.one_le_cosh (|(T k).2.val| + R.val)
    have h2 : R.val ≤ R.val * Real.cosh (|(T k).2.val| + R.val) := le_mul_of_one_le_right R00 h1
    have h3 := le_mul_of_one_le_left (R00.trans h2) (show (1 : ℝ) ≤ 1 + 7000 * u by linarith)
    have h4 : (1 : ℝ) / 10 ^ 30 ≤ 1 / 10 ^ 9 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith
  obtain ⟨uf, ub⟩ := upper M (z := s) (r := RX) (f := f) hf sf (fun k => (sb k).trans (by norm_num)) Xf X30
    (fun k => (Xhi k).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hx
  refine ⟨uf, ellipse.norm_le_on a1 (f := fun z => F ((m : ℂ) + (h : ℂ) * z))
    (fun z _ => diff.differentiableAt.comp z (by fun_prop)) sym (fun φ hφ => ?_) hz⟩
  obtain ⟨k, hk⟩ := cov φ hφ
  refine le_trans ?_ (ub k)
  set w := (m : ℂ) + h * ellipse.point a φ with hw
  set C := Real.cosh (|(T k).2.val| + R.val) with hC
  have C1 : 1 ≤ C := Real.one_le_cosh _
  have d : ‖F w - F (T k).val‖ ≤ (R.val - 6 / 10 ^ 13) * C := lip_disc lip R00 (by positivity) hk
  have h1 := norm_le_norm_add_norm_sub' (F w) (F (T k).val)
  have h2 := norm_le_norm_add_norm_sub (s k).val (F (T k).val)
  have h3 := se k
  have S0 := norm_nonneg (F (T k).val)
  generalize ‖F (T k).val‖ = S at h1 h2 h3 S0
  have Z0 := norm_nonneg (s k).val
  generalize ‖(s k).val‖ = Z at h2 Z0 ⊢
  have X := Xlo k
  rw [← hC] at X
  have RC : 0 ≤ R.val * C := mul_nonneg R00 (zero_le_one.trans C1)
  have X1 : R.val * C ≤ (RX k).val := le_trans (le_mul_of_one_le_left RC (by linarith)) X
  have k1 : 1 ≤ (1 + 7000 * u) * (1 - 2000 * u) := by
    have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    nlinarith
  have Zlo : (1 - 2000 * u) * S - 2 * etaMin ≤ Z := by linarith
  have m1 := mul_le_mul_of_nonneg_left (add_le_add Zlo (le_refl (RX k).val)) (show (0 : ℝ) ≤ 1 + 7000 * u by linarith)
  have m2 := mul_le_mul_of_nonneg_right k1 S0
  have m3 := le_mul_of_one_le_left (show 0 ≤ (RX k).val from RC.trans X1) (show (1 : ℝ) ≤ 1 + 7000 * u by linarith)
  have m4 : (1 + 7000 * u) * (2 * etaMin) ≤ 4 * etaMin := by
    have := mul_le_mul_of_nonneg_right (show 1 + 7000 * u ≤ 2 by linarith)
      (show 0 ≤ 2 * etaMin by linarith [etaMin_nonneg])
    linarith
  have tiny : 4 * etaMin + 1 / 10 ^ 100 ≤ 6 / 10 ^ 13 := by
    have a1' : etaMin ≤ 1 / 10 ^ 30 := etaMin_tiny.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have a2 : (1 : ℝ) / 10 ^ 100 ≤ 1 / 10 ^ 30 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have a3 : (5 : ℝ) * (1 / 10 ^ 30) ≤ 6 / 10 ^ 13 := by norm_num
    linarith
  have m5 : 6 / 10 ^ 13 ≤ 6 / 10 ^ 13 * C := le_mul_of_one_le_right (by positivity) C1
  have e1 : (1 + 7000 * u) * ((1 - 2000 * u) * S - 2 * etaMin + (RX k).val)
      = (1 + 7000 * u) * (1 - 2000 * u) * S - (1 + 7000 * u) * (2 * etaMin) + (1 + 7000 * u) * (RX k).val := by
    ring
  have e2 : (R.val - 6 / 10 ^ 13) * C = R.val * C - 6 / 10 ^ 13 * C := by ring
  linarith

/-- The test `away`: if the second half holds, the ellipse of the sub-cell stays left of `π`. -/
private lemma below_pi (M : ArithModel) {g σ A : Float64Val} {m h a : ℝ} (gf : g.IsFin) (gm : |g.val - m| ≤ u * m)
    (m0 : 0 ≤ m) (m2 : m ≤ 8 / 5) (sf : σ.IsFin) (h0 : 250 / 10 ^ 9 ≤ h) (h1 : h ≤ 1)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h) (Af : A.IsFin)
    (Alo : (1 + 999 / 10 ^ 12) * a ≤ A.val) (Ahi : A.val ≤ 2 * a) (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8)
    (test : Float64Val.lt (M.add_rn g (M.mul_rn σ A)) (lit M Real.pi)) : m + h * a < Real.pi := by
  by_contra c
  have c' : Real.pi ≤ m + h * a := not_lt.1 c
  have u0 := u_pos
  have us := u_small
  have h125 : 125 / 10 ^ 9 ≤ h := le_trans (by norm_num) h0
  obtain ⟨vf, vlo, vhi⟩ := reach M sf h125 h1 sl su Af Alo Ahi a1 a8
  have h00 : 0 ≤ h := le_trans (by positivity) h0
  have ha : 0 ≤ h * a := mul_nonneg h00 (by linarith)
  have um : u * m ≤ u * (8 / 5) := mul_le_mul_of_nonneg_left m2 u0.le
  have gm' := abs_le.1 gm
  have v0 : 0 ≤ (M.mul_rn σ A).val :=
    le_trans (mul_nonneg (by positivity) (mul_nonneg (by linarith) ha)) vlo
  have vlo' : h * a + 999 / 10 ^ 12 * (h * a) ≤ (M.mul_rn σ A).val := by
    refine le_trans ?_ vlo
    have h2 : h * a ≤ (1 + u) * (h * a) := le_mul_of_one_le_left ha (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 + 999 / 10 ^ 12 by positivity)
    have e : (1 + 999 / 10 ^ 12) * (h * a) = h * a + 999 / 10 ^ 12 * (h * a) := by ring
    linarith
  have gap : u * (8 / 5) ≤ 999 / 10 ^ 12 * (h * a) := by
    have p : (250 : ℝ) / 10 ^ 9 * (103 / 100) ≤ h * a := mul_le_mul h0 a1 (by norm_num) h00
    have h2 := mul_le_mul_of_nonneg_left p (show (0 : ℝ) ≤ 999 / 10 ^ 12 by positivity)
    refine le_trans ?_ h2
    rw [two_u_nat]; norm_num
  have sum : Real.pi ≤ g.val + (M.mul_rn σ A).val := by linarith [gm'.1]
  have g0 : -1 ≤ g.val := by
    have : u * (8 / 5) ≤ 1 := by linarith
    linarith [gm'.1]
  have g2 : g.val ≤ 3 := by
    have : u * (8 / 5) ≤ 1 := by linarith
    linarith [gm'.2]
  obtain ⟨df, dv⟩ := add2 M gf vf (abs_le300' (le_trans (abs_le.2
    ⟨show -30 ≤ g.val + (M.mul_rn σ A).val by linarith, show g.val + (M.mul_rn σ A).val ≤ 30 by linarith⟩)
    (by norm_num)))
  obtain ⟨pf, pv⟩ := lit_ok M (x := Real.pi) (by
    rw [abs_of_pos Real.pi_pos]
    exact Real.pi_le_four.trans (by norm_num))
  have t := val_lt_of_lt df pf test
  rw [dv, pv] at t
  exact absurd (rn_mono M sum) (not_le.2 t)

open Classical in
private lemma angular_qinv (M : ArithModel) {g σ ρ gq R : Float64Val} {m h a : ℝ} {T sn : Fin 32 → ComplexF}
    {RX q : Fin 32 → Float64Val} {ζ : ℂ} (gf : g.IsFin) (gm : |g.val - m| ≤ u * m) (m0 : 0 ≤ m)
    (m16 : m ≤ 8 / 5) (m2 : m ≤ 2) (sf : σ.IsFin) (h0 : 250 / 10 ^ 9 ≤ h) (h125 : 125 / 10 ^ 9 ≤ h) (h1 : h ≤ 1)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h)
    (Af : (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)).IsFin)
    (Alo : (1 + 999 / 10 ^ 12) * a ≤ (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)).val)
    (Ahi : (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)).val ≤ 2 * a)
    (a1 : 103 / 100 ≤ a) (a8 : a ≤ 8) (R00 : 0 ≤ R.val)
    (X : ∀ k, (RX k).IsFin ∧
      (1 + 7000 * u) * (R.val * Real.cosh (|(T k).2.val| + R.val)) ≤ (RX k).val ∧ (RX k).val ≤ 10 ^ 4)
    (S : ∀ k, (sn k).IsFin ∧
      ‖(sn k).val - Complex.sin (T k).val‖ ≤ 2000 * u * ‖Complex.sin (T k).val‖ + 2 * etaMin ∧
      ‖(sn k).val‖ ≤ 200 ∧ |(sn k).1.val| ≤ 200 ∧ ‖Complex.sin (T k).val‖ ≤ 151)
    (hq' : ∀ k, q k ∈ numpy_abs_small (sn k))
    (cov : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ k,
      ‖((m : ℂ) + h * ellipse.point a φ) - (T k).val‖ ≤ R.val - 6 / 10 ^ 13)
    (hgq : gq ∈ _floor_at_zero M fun k => M.sub_rn (q k) (RX k)) (hz' : ellipse.foci ζ ≤ 2 * a) :
    IsInv (_up M (if Float64Val.lt float64Zero (M.sub_rn g (M.mul_rn σ
        (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)))) ∧
        Float64Val.lt (M.add_rn g (M.mul_rn σ
        (M.mul_rn (M.div_rn (M.add_rn ρ (M.div_rn float64One ρ)) (lit M 2)) (widen M)))) (lit M Real.pi)
        then inverse M gq else .posInf)) ‖Complex.sin ((m : ℂ) + (h : ℂ) * ζ)‖ := by
  classical
  have u0 := u_pos
  have us := u_small
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have a1' : 1 < a := lt_of_lt_of_le (by norm_num) a1
  have a0 : 0 < a := one_pos.trans a1'
  have ha8 : h * a ≤ 8 := (mul_le_mul h1 a8 a0.le zero_le_one).trans (by norm_num)
  have esin : ∀ z : ℂ, (m : ℂ) + (h : ℂ) * conj z = conj ((m : ℂ) + (h : ℂ) * z) := by
    intro z
    simp [map_add, map_mul, Complex.conj_ofReal]
  split_ifs with test
  swap
  · exact isInv_posInf M _
  have inner := inner_t M gf gm m0 m2 sf h125 h1 sl su Af Alo Ahi a1 a8 test.1
  have pib := below_pi M gf gm m0 m16 sf h0 h1 sl su Af Alo Ahi a1 a8 test.2
  have fl : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, gq.IsFin ∧ 0 ≤ gq.val ∧
      gq.val ≤ ‖Complex.sin ((m : ℂ) + (h : ℂ) * ellipse.point a φ)‖ ∧
      (gq.val = 0 ∨ 1 / 10 ^ 13 ≤ ‖Complex.sin ((m : ℂ) + (h : ℂ) * ellipse.point a φ)‖) := by
    intro φ hφ
    obtain ⟨k, hk⟩ := cov φ hφ
    have facts := fun k => mod_spec (hq' k) (S k).1 ((S k).2.2.1.trans (by norm_num))
    refine floor_core M (f := q) (R := RX) (fun k => (facts k).1) (fun k => (X k).1) (fun k => ?_)
      (norm_nonneg _) ⟨k, ?_⟩ hgq
    · have h2 := mul_le_mul (show 1 + 1000 * u ≤ 2 by linarith) (S k).2.2.1 (norm_nonneg _) (by norm_num)
      have h3 := (facts k).2.2.2
      have h4 := (facts k).2.1
      have h5 := (X k).2.2
      have h6 : 0 ≤ (RX k).val :=
        le_trans (mul_nonneg (by linarith) (mul_nonneg R00 (Real.cosh_pos _).le)) (X k).2.1
      have h7 : (2 : ℝ) / 10 ^ 150 ≤ 1 := tiny150.trans
        ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
      refine le_trans (abs_le.2 ⟨show -(2 * 10 ^ 4) ≤ (q k).val - (RX k).val by linarith,
        show (q k).val - (RX k).val ≤ 2 * 10 ^ 4 by linarith⟩) (by norm_num)
    set w := (m : ℂ) + h * ellipse.point a φ with hw
    set C := Real.cosh (|(T k).2.val| + R.val) with hC
    have C1 : 1 ≤ C := Real.one_le_cosh _
    have d : ‖Complex.sin w - Complex.sin (T k).val‖ ≤ (R.val - 6 / 10 ^ 13) * C :=
      lip_disc (fun p q => ellipse.norm_sin_sub_le p q) R00 (by positivity) hk
    have Sx := norm_le_norm_add_norm_sub' (Complex.sin (T k).val) (Complex.sin w)
    rw [norm_sub_rev] at Sx
    have h3 := (S k).2.1
    have h4 := norm_le_norm_add_norm_sub' (sn k).val (Complex.sin (T k).val)
    have h5 := (facts k).2.2.2
    have h6 := (X k).2.1
    rw [← hC] at h6
    have V0 := norm_nonneg (Complex.sin (T k).val)
    generalize ‖Complex.sin (T k).val‖ = V at Sx h3 h4 V0
    generalize ‖Complex.sin w‖ = W at Sx ⊢
    generalize ‖(sn k).val‖ = Z at h4 h5
    have RC0 : 0 ≤ R.val * C := mul_nonneg R00 (zero_le_one.trans C1)
    have hV : V ≤ W + (R.val * C - 6 / 10 ^ 13 * C) := by
      have e : (R.val - 6 / 10 ^ 13) * C = R.val * C - 6 / 10 ^ 13 * C := by ring
      linarith
    have hZ : Z ≤ (1 + 2000 * u) * V + 2 * etaMin := by linarith
    have k1 : (1 + 1000 * u) * (1 + 2000 * u) ≤ 1 + 3002 * u := by
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      nlinarith
    have m1 := mul_le_mul_of_nonneg_left hZ (show (0 : ℝ) ≤ 1 + 1000 * u by linarith)
    have m2 := mul_le_mul_of_nonneg_right k1 V0
    have m3 := mul_le_mul_of_nonneg_left hV (show (0 : ℝ) ≤ 1 + 3002 * u by linarith)
    have m4 := mul_le_mul_of_nonneg_right (show 1 + 3002 * u ≤ 1 + 7000 * u by linarith) RC0
    have m5 : 6 / 10 ^ 13 ≤ (1 + 3002 * u) * (6 / 10 ^ 13 * C) :=
      (le_mul_of_one_le_right (by positivity) C1).trans
        (le_mul_of_one_le_left (mul_nonneg (by positivity) (zero_le_one.trans C1)) (by linarith))
    have m6 : (1 + 1000 * u) * (2 * etaMin) ≤ 4 * etaMin := by
      have := mul_le_mul_of_nonneg_right (show 1 + 1000 * u ≤ 2 by linarith)
        (show 0 ≤ 2 * etaMin by linarith [etaMin_nonneg])
      linarith
    have tiny : 4 * etaMin + 2 / 10 ^ 150 + 4 / 10 ^ 13 ≤ 6 / 10 ^ 13 := by
      have a1' : etaMin ≤ 1 / 10 ^ 20 := etaMin_tiny.trans
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      have a2 : (5 : ℝ) * (1 / 10 ^ 20) + 4 / 10 ^ 13 ≤ 6 / 10 ^ 13 := by norm_num
      linarith [tiny150]
    have e1 : (1 + 1000 * u) * ((1 + 2000 * u) * V + 2 * etaMin)
        = (1 + 1000 * u) * (1 + 2000 * u) * V + (1 + 1000 * u) * (2 * etaMin) := by ring
    have e2 : (1 + 3002 * u) * (W + (R.val * C - 6 / 10 ^ 13 * C))
        = (1 + 3002 * u) * W + (1 + 3002 * u) * (R.val * C) - (1 + 3002 * u) * (6 / 10 ^ 13 * C) := by ring
    linarith
  have f0 := fl 0 ⟨le_rfl, Real.pi_pos.le⟩
  have le : gq.val ≤ ‖Complex.sin ((m : ℂ) + (h : ℂ) * ζ)‖ := by
    by_cases z0 : gq.val = 0
    · rw [z0]; exact norm_nonneg _
    refine ellipse.le_norm_on a1' (f := fun z => Complex.sin ((m : ℂ) + (h : ℂ) * z)) (fun z _ => ?_)
      (fun z => by rw [esin, Complex.sin_conj, Complex.norm_conj]) (fun z hz'' e => ?_)
      (lt_of_le_of_ne f0.2.1 (Ne.symm z0)) (fun φ hφ => (fl φ hφ).2.2.1) hz'
    · exact Complex.differentiable_sin.differentiableAt.comp z (by fun_prop)
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 e
    have ez : (h : ℂ) * z = ((n * Real.pi - m : ℝ) : ℂ) := by push_cast; linear_combination hn
    have nz : ‖(h : ℂ) * z‖ ≤ h * a := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h00.le]
      exact mul_le_mul_of_nonneg_left (ellipse.norm_le_of_foci hz'') h00.le
    rw [ez, Complex.norm_real, Real.norm_eq_abs] at nz
    have nz' := abs_le.1 nz
    rcases le_or_gt n 0 with c | c
    · have c' : (n : ℝ) ≤ 0 := by exact_mod_cast c
      have := mul_nonpos_of_nonpos_of_nonneg c' Real.pi_pos.le
      linarith [nz'.1]
    · have c' : (1 : ℝ) ≤ n := by exact_mod_cast c
      have := le_mul_of_one_le_left Real.pi_pos.le c'
      linarith [nz'.2]
  have x40 : ‖Complex.sin ((m : ℂ) + (h : ℂ) * ζ)‖ ≤ 10 ^ 40 := by
    refine (ellipse.norm_sin_le _).trans ((cosh_le_three (n := 8) ?_).trans (by norm_num))
    have e : ((m : ℂ) + (h : ℂ) * ζ).im = h * ζ.im := by simp
    rw [e, abs_mul, abs_of_nonneg h00.le]
    have := mul_le_mul h1 ((Complex.abs_im_le_norm ζ).trans (ellipse.norm_le_of_foci hz')) (abs_nonneg _)
      zero_le_one
    push_cast
    linarith
  exact inv_up M f0.1 f0.2.1 x40 (fun _ => le.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))

/-- The Chebyshev radius of the mesh variable on the 32 discs. -/
private lemma angular_ell (M : ArithModel) {mid half R : Float64Val} {mc hc : ℝ} {T cs : Fin 32 → ComplexF}
    {RX ell : Fin 32 → Float64Val} (mf : mid.IsFin) (me : |mid.val - mc| ≤ u * mc) (mc0 : 0 ≤ mc) (mc1 : mc ≤ 1)
    (hf : half.IsFin) (he : |half.val - hc| ≤ u * hc) (hc7 : 1 / 10 ^ 21 ≤ hc) (hc1 : hc ≤ 1)
    (R0 : 1 / 10 ^ 9 ≤ R.val)
    (X : ∀ k, (RX k).IsFin ∧
      (1 + 7000 * u) * (R.val * Real.cosh (|(T k).2.val| + R.val)) ≤ (RX k).val ∧ (RX k).val ≤ 10 ^ 4)
    (Cc : ∀ k, (cs k).IsFin ∧
      ‖(cs k).val - Complex.cos (T k).val‖ ≤ 2000 * u * ‖Complex.cos (T k).val‖ + 2 * etaMin ∧
      ‖(cs k).val‖ ≤ 200 ∧ |(cs k).1.val| ≤ 200 ∧ ‖Complex.cos (T k).val‖ ≤ 151)
    (hell : ∀ k, ∃ c, c ∈ numpy_cdiv (M.sub_rn (cs k).1 mid, (cs k).2) half ∧
      ell k ∈ bernstein_radius_small M c (M.add_rn (M.div_rn (RX k) half) (lit M (1 / 10 ^ 14)))) :
    ∀ k, (ell k).IsFin ∧ 1 ≤ (ell k).val ∧ ∀ w : ℂ, ‖w - (T k).val‖ ≤ R.val - 6 / 10 ^ 13 →
      ∀ n : ℕ, ‖(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval ((Complex.cos w - (mc : ℂ)) / (hc : ℂ))‖
        ≤ (ell k).val ^ n := by
  have u0 := u_pos
  have us := u_small
  have R00 : 0 ≤ R.val := le_trans (by positivity) R0
  have hc0 : 0 < hc := lt_of_lt_of_le (by positivity) hc7
  intro k
  obtain ⟨c, hcd, hb⟩ := hell k
  obtain ⟨cf, cn, ce⟩ := cdiv_close M (B := 200) (Cc k).1 (Cc k).2.2.2.1
    ((Complex.abs_im_le_norm (cs k).val).trans (Cc k).2.2.1) (by norm_num) (by norm_num) mf me mc0 mc1 hf he
    hc7 hc1 hcd
  have he' := abs_le.1 he
  have uhc : u * hc ≤ 1 / 100 * hc := mul_le_mul_of_nonneg_right (by linarith) hc0.le
  have d0 : 0 < half.val := by linarith [he'.1]
  have dlo : 99 / 100 * hc ≤ half.val := by linarith [he'.1]
  have dhi : half.val ≤ (1 + u) * hc := by linarith [he'.2]
  have X1 := (X k).2.1
  have X2 := (X k).2.2
  have Xf := (X k).1
  set C := Real.cosh (|(T k).2.val| + R.val) with hC
  have C1 : 1 ≤ C := Real.one_le_cosh _
  have RC0 : 0 ≤ R.val * C := mul_nonneg R00 (zero_le_one.trans C1)
  have RCX : R.val * C ≤ (RX k).val := le_trans (le_mul_of_one_le_left RC0 (by linarith)) X1
  have X0 : 0 ≤ (RX k).val := RC0.trans RCX
  have Xlow : 1 / 10 ^ 9 ≤ (RX k).val := R0.trans (le_trans (le_mul_of_one_le_right R00 C1) RCX)
  have qb : |(RX k).val / half.val| ≤ 2 ^ 85 := by
    rw [abs_of_nonneg (div_nonneg X0 d0.le), div_le_iff₀ d0]
    refine X2.trans ?_
    have h2 := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left hc7 (by norm_num : (0 : ℝ) ≤ 99 / 100)) dlo)
      (show (0 : ℝ) ≤ 2 ^ 85 by positivity)
    refine le_trans ?_ h2
    norm_num
  obtain ⟨rf1, rv1⟩ := div_ok M Xf hf d0.ne' (qb.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  have qlo : 1 / 10 ^ 60 ≤ (RX k).val / half.val := by
    rw [le_div_iff₀ d0]
    have hu : half.val ≤ 2 := by
      have h2 := mul_le_mul (show 1 + u ≤ 2 by linarith) hc1 hc0.le (by norm_num)
      linarith
    have h3 := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ 1 / 10 ^ 60 by positivity)
    refine h3.trans (le_trans ?_ Xlow)
    have h4 : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 10 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 2 by norm_num)
    exact h5.trans (by norm_num)
  have rr := rn_two_sided M qlo
  rw [← rv1] at rr
  obtain ⟨lf, lv⟩ := lit_ok M (x := 1 / 10 ^ 14) (by
    rw [abs_of_nonneg (by positivity)]
    exact ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))).trans (one_le_pow₀ one_le_two))
  have l0 : 0 ≤ (lit M (1 / 10 ^ 14)).val := lv ▸ rn_nonneg M (by positivity)
  have l1 : (lit M (1 / 10 ^ 14)).val ≤ 1 := by
    rw [lv]
    have h1' : M.rn 1 = 1 := rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    rw [← h1']
    exact rn_mono M ((div_le_one (by positivity)).2 (h1'.le.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))))
  have q10 : 0 ≤ (M.div_rn (RX k) half).val :=
    le_trans (mul_nonneg (by linarith) (div_nonneg X0 d0.le)) rr.1
  have q11 : (M.div_rn (RX k) half).val ≤ 2 ^ 86 := by
    refine rr.2.trans (le_trans (mul_le_mul (show 1 + u ≤ 2 by linarith) ((le_abs_self _).trans qb)
      (div_nonneg X0 d0.le) (by norm_num)) ?_)
    exact le_of_eq (by norm_num)
  have sm : |(M.div_rn (RX k) half).val + (lit M (1 / 10 ^ 14)).val| ≤ 2 ^ 87 := by
    rw [abs_of_nonneg (add_nonneg q10 l0)]
    have e : (2 : ℝ) ^ 86 + 1 ≤ 2 ^ 87 := by norm_num
    linarith
  obtain ⟨rf2, rv2⟩ := add_ok M rf1 lf (sm.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  have r0 : 0 ≤ (M.add_rn (M.div_rn (RX k) half) (lit M (1 / 10 ^ 14))).val := by
    rw [rv2]; exact rn_nonneg M (add_nonneg q10 l0)
  have r99 : (M.add_rn (M.div_rn (RX k) half) (lit M (1 / 10 ^ 14))).val ≤ 2 ^ 90 := by
    rw [rv2]
    have h2 := rn_above M (add_nonneg q10 l0)
    have h3 := mul_le_mul (show 1 + u ≤ 2 by linarith) ((le_abs_self _).trans sm) (add_nonneg q10 l0) (by norm_num)
    have h4 := eta_u
    have h5 : u ≤ 1 := by linarith
    have e : (2 : ℝ) * 2 ^ 87 + 1 ≤ 2 ^ 90 := by norm_num
    linarith
  have rlo : R.val * C / hc ≤ (M.add_rn (M.div_rn (RX k) half) (lit M (1 / 10 ^ 14))).val := by
    have h2 : (1 + 7000 * u) * (R.val * C) / ((1 + u) * hc) ≤ (RX k).val / half.val := by
      refine le_trans ?_ (div_le_div_of_nonneg_left X0 d0 dhi)
      exact div_le_div_of_nonneg_right X1 (mul_pos (by linarith) hc0).le
    have h3 := (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 - u by linarith)).trans rr.1
    have h4 : (1 - u) * (M.div_rn (RX k) half).val
        ≤ (M.add_rn (M.div_rn (RX k) half) (lit M (1 / 10 ^ 14))).val := by
      rw [rv2]
      have h6 : (1 - u) * (M.div_rn (RX k) half).val
          ≤ (1 - u) * ((M.div_rn (RX k) half).val + (lit M (1 / 10 ^ 14)).val) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right l0) (by linarith)
      refine h6.trans (rn_two_sided M (le_trans ?_ (le_add_of_nonneg_left q10))).1
      rw [lv]
      have big : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 14 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine le_trans ?_ (rn_two_sided M big).1
      have h7 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ 1 / 10 ^ 14 by positivity)
      refine le_trans ?_ h7
      have h8 : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 15 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact h8.trans (by norm_num)
    refine le_trans ?_ h4
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 - u by linarith))
    have k1 : (1 + u) ≤ (1 - u) * (1 - u) * (1 + 7000 * u) := by
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      have h6 : 1 - 2 * u ≤ (1 - u) * (1 - u) := by nlinarith [mul_nonneg u0.le u0.le]
      have h7 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ 1 + 7000 * u by linarith)
      nlinarith
    have e : (1 - u) * ((1 - u) * ((1 + 7000 * u) * (R.val * C) / ((1 + u) * hc)))
        = ((1 - u) * (1 - u) * (1 + 7000 * u)) / (1 + u) * (R.val * C / hc) := by
      field_simp
    rw [e]
    refine le_mul_of_one_le_left (div_nonneg RC0 hc0.le) ?_
    rw [le_div_iff₀ (by linarith), one_mul]
    exact k1
  have ef := bernstein_fin M cf cn rf2 r0 r99 hb
  obtain ⟨-, -, e1, -, disc⟩ := (bernstein_radius.contract M (nni_of rf2 r0) (bernstein_small_sub M hb)).2 ef
  refine ⟨ef, e1, fun w hw n => disc _ ?_ n⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (((cs k).val - (mc : ℂ)) / (hc : ℂ)) c.val).trans ?_
  rw [norm_sub_rev (((cs k).val - (mc : ℂ)) / (hc : ℂ))]
  refine (add_le_add le_rfl ce).trans (le_trans ?_ rlo)
  have e' : (Complex.cos w - (mc : ℂ)) / (hc : ℂ) - ((cs k).val - (mc : ℂ)) / (hc : ℂ)
      = (Complex.cos w - (cs k).val) / (hc : ℂ) := by ring
  rw [e', norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le, ← add_div, div_le_div_iff_of_pos_right hc0]
  have d1 : ‖Complex.cos w - Complex.cos (T k).val‖ ≤ (R.val - 6 / 10 ^ 13) * C :=
    lip_disc (fun p q => ellipse.norm_cos_sub_le p q) R00 (by positivity) hw
  have d2 : ‖Complex.cos (T k).val‖ ≤ C := by
    refine (ellipse.norm_cos_le _).trans (Real.cosh_le_cosh.2 ?_)
    have e : (T k).val.im = (T k).2.val := rfl
    rw [e, abs_of_nonneg (add_nonneg (abs_nonneg _) R00)]
    exact le_add_of_nonneg_right R00
  have d3 := (Cc k).2.1
  rw [norm_sub_rev] at d3
  have t := norm_sub_le_norm_sub_add_norm_sub (Complex.cos w) (Complex.cos (T k).val) (cs k).val
  have d4 := mul_le_mul_of_nonneg_left d2 (show (0 : ℝ) ≤ 2000 * u by linarith)
  have d5 : (16 * 200 + 16) * u + 2000 * u + 2 * etaMin ≤ 6 / 10 ^ 13 := by
    have h2 : 5216 * u ≤ 58 / 10 ^ 14 := by rw [two_u_nat]; norm_num
    have h3 : etaMin ≤ 1 / 10 ^ 15 := etaMin_tiny.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have e : (58 : ℝ) / 10 ^ 14 + 2 * (1 / 10 ^ 15) ≤ 6 / 10 ^ 13 := by norm_num
    linarith
  have d6 := mul_le_mul_of_nonneg_right d5 (zero_le_one.trans C1)
  have d7 : (16 * 200 + 16) * u + 2 * etaMin ≤ ((16 * 200 + 16) * u + 2 * etaMin) * C :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (by norm_num) u0.le) (mul_nonneg zero_le_two etaMin_nonneg)) C1
  have e1' : (R.val - 6 / 10 ^ 13) * C = R.val * C - 6 / 10 ^ 13 * C := by ring
  have e2' : ((16 * 200 + 16) * u + 2000 * u + 2 * etaMin) * C
      = ((16 * 200 + 16) * u + 2 * etaMin) * C + 2000 * u * C := by ring
  linarith

/-- One row of the table of `theta_bounds`. -/
private lemma angular_row (M : ArithModel) {g σ mid half ρ : Float64Val} {m h mc hc : ℝ} (ρf : ρ.IsFin)
    (ρ1 : 13 / 10 ≤ ρ.val) (ρ2 : ρ.val ≤ 14) (gf : g.IsFin) (gm : |g.val - m| ≤ u * m) (mlo : h ≤ m)
    (mhi : m + h ≤ Real.pi / 2 + 1 / 10 ^ 12) (sf : σ.IsFin) (h0 : 250 / 10 ^ 9 ≤ h)
    (sl : (1 + 9000 * u) * h ≤ σ.val) (su : σ.val ≤ (1 + 9012 * u) * h) (mf : mid.IsFin)
    (me : |mid.val - mc| ≤ u * mc) (mc0 : 0 ≤ mc) (mc1 : mc ≤ 1) (hf : half.IsFin)
    (he : |half.val - hc| ≤ u * hc) (hc7 : 1 / 10 ^ 21 ≤ hc) (hc1 : hc ≤ 1)
    {e : AngularRow} (hrow : e ∈ theta_bounds.row M g σ mid half ρ) {ζ : ℂ} (hz : InEllipse ρ.val ζ) :
    AngularHolds e ((m : ℂ) + (h : ℂ) * ζ) ((Complex.cos ((m : ℂ) + (h : ℂ) * ζ) - (mc : ℂ)) / (hc : ℂ)) := by
  have u0 := u_pos
  have us := u_small
  have h00 : 0 < h := lt_of_lt_of_le (by positivity) h0
  have pi2 : Real.pi / 2 + 1 / 10 ^ 12 ≤ 1571 / 1000 := by
    have := Real.pi_lt_d4
    have e : (31416 : ℝ) / 10000 / 2 + 1 / 10 ^ 12 ≤ 1571 / 1000 := by norm_num
    linarith
  have m16 : m ≤ 8 / 5 := by
    have : m ≤ 1571 / 1000 := by linarith
    exact this.trans (by norm_num)
  have h786 : h ≤ 786 / 1000 := by linarith
  have h1 : h ≤ 1 := h786.trans (by norm_num)
  have m0 : 0 ≤ m := h00.le.trans mlo
  have m2 : m ≤ 2 := m16.trans (by norm_num)
  have h125 : 125 / 10 ^ 9 ≤ h := le_trans (by norm_num) h0
  have hc0 : 0 < hc := lt_of_lt_of_le (by positivity) hc7
  rw [theta_bounds.row_def] at hrow
  obtain ⟨arc, harc, ch, hch, sn, hsn, q, hq, cs, hcs, ell, hell, ellMax, hellMax, qMax, hqMax, modc, hmodc, xMax,
    hxMax, gq, hgq, eo⟩ := hrow
  rw [Prog.mem_pure] at eo
  obtain ⟨Tf, Rf, R0, R1, Tb, cov⟩ := cover M ρf ρ1 ρ2 harc gf gm m0 m2 sf h125 h1 sl su
  obtain ⟨a1, a8, Af, Alo, Ahi, Wf, Wlo⟩ := ellipse_numbers M ρf ρ1 ρ2
  have a71 : (ρ.val + 1 / ρ.val) / 2 ≤ 71 / 10 := by
    have r0 : 0 < ρ.val := by linarith
    have h2 : ρ.val + 1 / ρ.val ≤ 142 / 10 := by
      have e' : ρ.val + 1 / ρ.val = (ρ.val * ρ.val + 1) / ρ.val := by
        rw [add_div, mul_div_assoc, div_self r0.ne', mul_one]
      rw [e', div_le_iff₀ r0]
      nlinarith [mul_nonneg (show 0 ≤ ρ.val - 13 / 10 by linarith) (show 0 ≤ 14 - ρ.val by linarith)]
    linarith
  have hz' : ellipse.foci ζ ≤ 2 * ((ρ.val + 1 / ρ.val) / 2) := by
    unfold ellipse.foci
    unfold InEllipse at hz
    linarith
  obtain ⟨Zf, -, -, Zb, -, -⟩ := ellipse_arcs.contract M ρf (le_trans (by norm_num) ρ1) ρ2 harc
  generalize (ρ.val + 1 / ρ.val) / 2 = a at a1 a8 Alo Ahi Wlo cov hz' a71 Zb
  obtain ⟨T, hT⟩ : ∃ T : Fin 32 → ComplexF, T = fun k => arc_point M g σ (arc.1 k) := ⟨_, rfl⟩
  have eT : ∀ k, arc_point M g σ (arc.1 k) = T k := fun k => by rw [hT]
  simp only [eT] at Tf Tb cov hch hsn hcs hell
  have a1' : 1 < a := lt_of_lt_of_le (by norm_num) a1
  have a0 : 0 < a := one_pos.trans a1'
  have s00 : 0 ≤ σ.val := le_trans (mul_nonneg (by linarith) h00.le) sl
  have Ti : ∀ k, |(T k).2.val| ≤ 57 / 10 := by
    intro k
    rw [← eT k]
    change |(M.mul_rn σ (arc.1 k).2).val| ≤ 57 / 10
    have s787 : σ.val ≤ 787 / 1000 := by
      refine su.trans ?_
      have h2 := mul_le_mul (show 1 + 9012 * u ≤ 1 + 1 / 10 ^ 9 by
        have : 9012 * u ≤ 1 / 10 ^ 9 := le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
        linarith) h786 h00.le (by positivity)
      exact h2.trans (by norm_num)
    have w : |(arc.1 k).2.val| ≤ 7171 / 1000 := by
      refine (Zb k).2.trans ?_
      linarith
    have p : |σ.val * (arc.1 k).2.val| ≤ 565 / 100 := by
      rw [abs_mul, abs_of_nonneg s00]
      exact (mul_le_mul s787 w (abs_nonneg _) (by norm_num)).trans (by norm_num)
    obtain ⟨-, ev⟩ := mul2 M sf (Zf k).2 (abs_le300' (p.trans (le_trans (by norm_num : (565 : ℝ) / 100 ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))))
    rw [ev]
    have r := abs_rn_sub_le M (σ.val * (arc.1 k).2.val)
    have t := abs_sub_abs_le_abs_sub (M.rn (σ.val * (arc.1 k).2.val)) (σ.val * (arc.1 k).2.val)
    have h3 := mul_le_mul_of_nonneg_left p u0.le
    have h4 := eta_u
    have h5 : 7 * u ≤ 1 / 100 := by linarith
    linarith
  have Tr : ∀ k, |(T k).1.val| ≤ 20 := fun k => (Tb k).1
  generalize M.mul_rn σ arc.2 = R at Rf R0 R1 cov hch hqMax hxMax hgq hell
  have R00 : 0 ≤ R.val := le_trans (by positivity) R0
  have X := fun k => rx_spec M Rf R0 R1 (Tf k) ((Ti k).trans (by norm_num)) ((Prog.mem_each.1 hch) k)
  obtain ⟨RX, hRX⟩ : ∃ RX : Fin 32 → Float64Val, RX = fun k => _up M (M.mul_rn R (ch k)) := ⟨_, rfl⟩
  have eX : ∀ k, _up M (M.mul_rn R (ch k)) = RX k := fun k => by rw [hRX]
  simp only [eX] at hell hqMax hxMax hgq X
  have S := fun k => trig_spec ellipse.norm_sin_le (Tf k) (Tr k) (Ti k) ((Prog.mem_each.1 hsn) k)
  have Cc := fun k => trig_spec ellipse.norm_cos_le (Tf k) (Tr k) (Ti k) ((Prog.mem_each.1 hcs) k)
  have hq' := Prog.mem_each.1 hq
  have hm' := Prog.mem_each.1 hmodc
  have esin : ∀ z : ℂ, (m : ℂ) + (h : ℂ) * conj z = conj ((m : ℂ) + (h : ℂ) * z) := by
    intro z
    simp [map_add, map_mul, Complex.conj_ofReal]
  have q_up : IsUp (_up M qMax) ‖Complex.sin ((m : ℂ) + (h : ℂ) * ζ)‖ :=
    trig_up M Complex.differentiable_sin (fun p q => ellipse.norm_sin_sub_le p q) a1'
      (fun z => by rw [esin, Complex.sin_conj, Complex.norm_conj]) Tf R0 cov (fun k => (S k).1) (fun k => (S k).2.1)
      (fun k => (S k).2.2.1) hq' (fun k => (X k).1) (fun k => (X k).2.1) (fun k => (X k).2.2) hqMax hz'
  have x_up : IsUp (_up M xMax) ‖Complex.cos ((m : ℂ) + (h : ℂ) * ζ)‖ :=
    trig_up M Complex.differentiable_cos (fun p q => ellipse.norm_cos_sub_le p q) a1'
      (fun z => by rw [esin, Complex.cos_conj, Complex.norm_conj]) Tf R0 cov (fun k => (Cc k).1)
      (fun k => (Cc k).2.1) (fun k => (Cc k).2.2.1) hm' (fun k => (X k).1) (fun k => (X k).2.1)
      (fun k => (X k).2.2) hxMax hz'
  have q_inv := angular_qinv M (ρ := ρ) (ζ := ζ) gf gm m0 m16 m2 sf h0 h125 h1 sl su Af Alo Ahi a1 a8 R00 X S hq' cov
    hgq hz'
  -- the Chebyshev radius of the mesh variable
  have ellk := angular_ell M mf me mc0 mc1 hf he hc7 hc1 R0 X Cc fun k => (Prog.mem_each.1 hell) k
  obtain ⟨ef, ⟨i, ei⟩, ege⟩ := max_spec hellMax fun k => (ellk k).1
  have ellR : ellMax.IsFin ∧ ∀ n : ℕ, ‖(Polynomial.Chebyshev.T ℂ (n : ℤ)).eval
      ((Complex.cos ((m : ℂ) + (h : ℂ) * ζ) - (mc : ℂ)) / (hc : ℂ))‖ ≤ ellMax.val ^ n := by
    refine ⟨ef, fun n => ?_⟩
    refine ellipse.norm_le_on a1' (f := fun z => (Polynomial.Chebyshev.T ℂ (n : ℤ)).eval
      ((Complex.cos ((m : ℂ) + (h : ℂ) * z) - (mc : ℂ)) / (hc : ℂ))) (fun z _ => ?_) (fun z => ?_)
      (fun φ hφ => ?_) hz'
    · have inner : DifferentiableAt ℂ (fun w : ℂ => (Complex.cos ((m : ℂ) + (h : ℂ) * w) - (mc : ℂ)) / (hc : ℂ)) z := by fun_prop
      exact ((Polynomial.Chebyshev.T ℂ (n : ℤ)).differentiableAt).comp z inner
    · have e' : (Complex.cos ((m : ℂ) + (h : ℂ) * conj z) - (mc : ℂ)) / (hc : ℂ)
          = conj ((Complex.cos ((m : ℂ) + (h : ℂ) * z) - (mc : ℂ)) / (hc : ℂ)) := by
        rw [esin, Complex.cos_conj, map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
      rw [e']
      exact ellipse.norm_T_conj _ _
    · obtain ⟨k, hk⟩ := cov φ hφ
      have e1 := (ellk k).2.1
      exact ((ellk k).2.2 _ hk n).trans (pow_le_pow_left₀ (zero_le_one.trans e1) (ege k) n)
  rw [eo]
  exact ⟨q_up, x_up, q_inv, ellR⟩

/-! ### `theta_bounds`: the interval, and the theorem -/

/-- An approximate library value of a number that is not tiny, raised. -/
private lemma approx_up (M : ArithModel) {v : ℝ} {s : Float64Val} (v1 : 1 / 10 ^ 7 ≤ v) (v2 : v ≤ 1)
    (sf : s.IsFin) (e : |s.val - v| ≤ 1000 * u * |v| + etaMin) :
    (1 - 1001 * u) * v ≤ s.val ∧ (_up M s).IsFin ∧ (1 + 9006 * u) * s.val ≤ (_up M s).val ∧
      (_up M s).val ≤ 2 := by
  have u0 := u_pos
  have us := u_small
  have v0 : 0 ≤ v := le_trans (by positivity) v1
  rw [abs_of_nonneg v0] at e
  have e' := abs_le.1 e
  have η : etaMin ≤ u * v := by
    have h1 : (1 : ℝ) / 10 ^ 300 ≤ 1 / 10 ^ 30 * (1 / 10 ^ 7) := by
      rw [div_mul_div_comm, one_mul, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h2 : (1 : ℝ) / 10 ^ 30 ≤ u := by rw [two_u_nat]; norm_num
    exact etaMin_tiny.trans (h1.trans (mul_le_mul h2 v1 (by positivity) u0.le))
  have lo : (1 - 1001 * u) * v ≤ s.val := by linarith [e'.1]
  have s6 : 1 / 10 ^ 60 ≤ s.val := by
    refine le_trans ?_ lo
    have h1 := mul_le_mul (show 1 / 2 ≤ 1 - 1001 * u by linarith) v1 (by positivity) (by linarith)
    refine le_trans ?_ h1
    have h2 : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 8 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact h2.trans (by norm_num)
  have s2 : s.val ≤ 3 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left v2 (show (0 : ℝ) ≤ 1001 * u by linarith)
    have h2 := mul_le_mul_of_nonneg_left v2 u0.le
    linarith [e'.2]
  obtain ⟨uf, ulo, uhi⟩ := up_spec M sf s6 (s2.trans (le_trans (by norm_num : (3 : ℝ) / 2 ≤ 10 ^ 1)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  refine ⟨lo, uf, ulo, uhi.trans ?_⟩
  have h1 := mul_le_mul (show 1 + 9010 * u ≤ 101 / 100 by linarith) s2 (le_trans (by positivity) s6) (by norm_num)
  exact h1.trans (by norm_num)

/-- `(1 + 7000 u) v ≤ (1 + 9006 u)(1 - 1001 u) v`. -/
private lemma raise_pays {v w : ℝ} (v0 : 0 ≤ v) (h : (1 - 1001 * u) * v ≤ w) :
    (1 + 7000 * u) * v ≤ (1 + 9006 * u) * w := by
  have u0 := u_pos
  have us := u_small
  have k : 1 + 7000 * u ≤ (1 + 9006 * u) * (1 - 1001 * u) := by
    have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right k v0
  have h2 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 + 9006 * u by linarith)
  rw [mul_assoc] at h1
  exact h1.trans h2

open Classical in
/-- The point `y = min(hb, π/2)` of line 164 and what it says about the sine and the cosine on the interval. -/
private lemma interval_point (M : ArithModel) {ha hb : Float64Val} (af : ha.IsFin) (bf : hb.IsFin)
    (a0 : 0 ≤ ha.val) (b1 : hb.val ≤ Real.pi / 2 + 1 / 10 ^ 12) (w5 : ha.val + 5 / 10 ^ 7 ≤ hb.val)
    (gap : ha.val ≤ Real.pi / 2 - 49 / 10 ^ 8) :
    ∃ y : Float64Val, y = (if Float64Val.lt (M.div_rn (lit M Real.pi) (lit M 2)) hb
        then M.div_rn (lit M Real.pi) (lit M 2) else hb) ∧ y.IsFin ∧ |y.val| ≤ 2 ^ 10 ∧
      1 / 10 ^ 7 ≤ Real.sin y.val ∧
      ∀ Θ ∈ Set.Icc ha.val hb.val, 0 ≤ Real.sin Θ ∧ Real.sin Θ ≤ (1 + 2 * u) * Real.sin y.val ∧
        |Real.cos Θ| ≤ Real.cos ha.val ∧ Real.sin ha.val ≤ Real.sin Θ := by
  classical
  have u0 := u_pos
  have us := u_small
  have pi0 := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  have big12 : (1 : ℝ) / 10 ^ 12 ≤ 1 / 10 ^ 7 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- the point `y = min(hb, π/2)` of the computed `π/2`
  obtain ⟨pf, pv⟩ := lit_ok M (x := Real.pi) (by
    rw [abs_of_pos pi0]; exact pi4.trans (by norm_num))
  obtain ⟨tf, tv⟩ := lit_ok M (x := 2) (by norm_num)
  have h2 : M.rn 2 = 2 := rn_of_unbounded M ⟨2, 0, by norm_num, by norm_num, by norm_num⟩
  rw [h2] at tv
  have pr := rn_two_sided M (x := Real.pi) (le_trans (by
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))) (by linarith))
  rw [← pv] at pr
  have pq : |(lit M Real.pi).val / (lit M 2).val| ≤ 2 ^ 100 := by
    rw [tv, abs_of_nonneg (div_nonneg (le_trans (mul_nonneg (by linarith) pi0.le) pr.1) (by norm_num))]
    have h1 := mul_le_mul (show 1 + u ≤ 2 by linarith) pi4 pi0.le (by norm_num)
    have e : (2 : ℝ) * 4 / 2 ≤ 2 ^ 100 := le_trans (by norm_num : (2 : ℝ) * 4 / 2 ≤ 2 ^ 2)
      (pow_le_pow_right₀ one_le_two (by norm_num))
    linarith [pr.2]
  obtain ⟨hf, hv⟩ := div_ok M pf tf (by rw [tv]; norm_num) pq
  rw [tv] at hv
  have hr : |(M.div_rn (lit M Real.pi) (lit M 2)).val - Real.pi / 2| ≤ 10 * u := by
    have big : 1 / 10 ^ 60 ≤ (lit M Real.pi).val / 2 := by
      have h1 := mul_le_mul (show 1 / 2 ≤ 1 - u by linarith) pi3.le (by norm_num) (by linarith)
      have e : (1 : ℝ) / 10 ^ 60 ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity)
        (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      linarith [pr.1]
    have r := rn_two_sided M big
    rw [← hv] at r
    have m1 := mul_le_mul_of_nonneg_left pi4 u0.le
    have m2 := mul_le_mul_of_nonneg_left (show (lit M Real.pi).val ≤ 5 by
      have h1 := mul_le_mul (show 1 + u ≤ 5 / 4 by linarith) pi4 pi0.le (by norm_num)
      linarith [pr.2]) u0.le
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith [r.1, pr.1]
    · linarith [r.2, pr.2]
  have hr' := abs_le.1 hr
  obtain ⟨y, hy0⟩ : ∃ y : Float64Val, y = (if Float64Val.lt (M.div_rn (lit M Real.pi) (lit M 2)) hb
      then M.div_rn (lit M Real.pi) (lit M 2) else hb) := ⟨_, rfl⟩
  have hy := hy0
  generalize e0 : M.div_rn (lit M Real.pi) (lit M 2) = hp at hf hr' hy
  have u10 : 10 * u ≤ 1 / 10 ^ 12 := le_trans (mul_le_mul_of_nonneg_left us (by norm_num)) (by norm_num)
  have yf : y.IsFin := by rw [hy]; split_ifs <;> assumption
  have small : (1 : ℝ) / 10 ^ 12 ≤ 1 / 1000 := le_trans big12
    (le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) :
      (10 : ℝ) ^ 3 ≤ 10 ^ 7)) (by norm_num))
  have ycase : (y.val = hb.val ∧ hb.val ≤ hp.val) ∨ (y.val = hp.val ∧ hp.val < hb.val) := by
    by_cases c : Float64Val.lt hp hb
    · right
      rw [if_pos c] at hy
      exact ⟨by rw [hy], val_lt_of_lt hf bf c⟩
    · left
      rw [if_neg c] at hy
      exact ⟨by rw [hy], not_lt.1 fun l => c ((lt_iff_val hf bf).2 l)⟩
  have ylo : 5 / 10 ^ 7 ≤ y.val := by
    rcases ycase with ⟨c, -⟩ | ⟨c, -⟩
    · linarith
    · have e : (5 : ℝ) / 10 ^ 7 ≤ 1 := by norm_num
      linarith [hr'.1]
  have yhi : y.val ≤ Real.pi / 2 + 1 / 10 ^ 12 := by
    rcases ycase with ⟨c, -⟩ | ⟨c, -⟩
    · linarith
    · linarith [hr'.2]
  have y2 : y.val ≤ 3 := by linarith
  have y0 : 0 ≤ y.val := le_trans (by positivity) ylo
  have sy : 1 / 10 ^ 7 ≤ Real.sin y.val := by
    rcases le_or_gt y.val (Real.pi / 2) with c | c
    · have h1 := Real.mul_le_sin y0 c
      have h3 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) pi0]; linarith
      have h4 := mul_le_mul h3 ylo (by positivity) (by positivity)
      have e : (1 : ℝ) / 10 ^ 7 ≤ 1 / 2 * (5 / 10 ^ 7) := by norm_num
      linarith
    · have h1 : (1 : ℝ) / 2 ≤ Real.sin y.val := by
        rw [← Real.cos_sub_pi_div_two]
        have d0 : 0 ≤ y.val - Real.pi / 2 := by linarith
        have d1 : y.val - Real.pi / 2 ≤ 1 / 1000 := by linarith
        have h2 := Real.one_sub_sq_div_two_le_cos (x := y.val - Real.pi / 2)
        have h3 := mul_le_mul d1 d1 d0 (by norm_num)
        rw [← pow_two] at h3
        have e : (1 : ℝ) / 2 ≤ 1 - 1 / 1000 * (1 / 1000) / 2 := by norm_num
        linarith
      refine le_trans ?_ h1
      exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
        (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have ysmall : |y.val| ≤ 2 ^ 10 := by
    rw [abs_of_nonneg y0]; exact y2.trans (by norm_num)
  refine ⟨y, hy, yf, ysmall, sy, ?_⟩
  have cha : 1 / 10 ^ 7 ≤ Real.cos ha.val := by
    rw [← Real.sin_pi_div_two_sub]
    have h1 := Real.mul_le_sin (x := Real.pi / 2 - ha.val)
      (by have : (0 : ℝ) ≤ 49 / 10 ^ 8 := (by positivity); linarith) (by linarith)
    have h3 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) pi0]; linarith
    have h4 := mul_le_mul h3 (show 49 / 10 ^ 8 ≤ Real.pi / 2 - ha.val by linarith) (by positivity)
      (by positivity)
    have e : (1 : ℝ) / 10 ^ 7 ≤ 1 / 2 * (49 / 10 ^ 8) := by norm_num
    linarith
  intro Θ hΘ
  have Θ0 : 0 ≤ Θ := a0.trans hΘ.1
  have Θ1 : Θ ≤ Real.pi / 2 + 1 / 10 ^ 12 := hΘ.2.trans b1
  have Θp : Θ ≤ Real.pi := by linarith
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi Θ0 Θp, ?_, ?_, ?_⟩
  · have sy0 : 0 ≤ Real.sin y.val := le_trans (by positivity) sy
    by_cases c : Θ ≤ y.val ∧ y.val ≤ Real.pi / 2
    · refine (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) c.2 c.1).trans ?_
      exact le_mul_of_one_le_left sy0 (by linarith)
    · have near : |y.val - Real.pi / 2| ≤ 1 / 10 ^ 12 := by
        refine abs_le.2 ⟨?_, by linarith⟩
        rcases not_and_or.1 c with d | d
        · rcases ycase with ⟨e1, -⟩ | ⟨e1, -⟩
          · exact absurd (by rw [e1]; exact hΘ.2) d
          · linarith [hr'.1]
        · have : (0 : ℝ) ≤ 1 / 10 ^ 12 := by positivity
          linarith [not_le.1 d]
      have h1 : 1 - u ≤ Real.sin y.val := by
        rw [← Real.cos_sub_pi_div_two]
        refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x := y.val - Real.pi / 2))
        have h2 := mul_le_mul near near (abs_nonneg _) (by positivity)
        rw [← pow_two, sq_abs] at h2
        have h3 : (1 : ℝ) / 10 ^ 12 * (1 / 10 ^ 12) ≤ u := by
          rw [two_u_nat, div_mul_div_comm, one_mul, ← pow_add]; norm_num
        linarith
      have h4 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 + 2 * u by linarith)
      refine (Real.sin_le_one Θ).trans (le_trans ?_ h4)
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      nlinarith
  · have up : Real.cos Θ ≤ Real.cos ha.val := Real.cos_le_cos_of_nonneg_of_le_pi a0 Θp hΘ.1
    refine abs_le.2 ⟨?_, up⟩
    have small7 : (1 : ℝ) / 10 ^ 12 ≤ 1 / 10 ^ 7 := big12
    have h1 : Real.cos (Real.pi / 2 + 1 / 10 ^ 12) ≤ Real.cos Θ :=
      Real.cos_le_cos_of_nonneg_of_le_pi Θ0 (by linarith) Θ1
    have h2 : -(1 / 10 ^ 12) ≤ Real.cos (Real.pi / 2 + 1 / 10 ^ 12) := by
      rw [add_comm, Real.cos_add_pi_div_two]
      exact neg_le_neg (Real.sin_le (by positivity))
    linarith
  · rcases le_or_gt Θ (Real.pi / 2) with c | c
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) c hΘ.1
    · rw [← Real.sin_pi_sub Θ]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) ?_
      have e : (1 : ℝ) / 10 ^ 12 ≤ 49 / 10 ^ 8 := by norm_num
      linarith

/-- The four numbers on the interval `[ha, hb]`. -/
private lemma angular_interval (M : ArithModel) {ha hb : Float64Val} (af : ha.IsFin) (bf : hb.IsFin)
    (a0 : 0 ≤ ha.val) (wide : 250 / 10 ^ 9 ≤ (hb.val - ha.val) / 2)
    (b1 : hb.val ≤ Real.pi / 2 + 1 / 10 ^ 12) {e : AngularRow} (he : e ∈ theta_bounds.interval M ha hb) :
    (∀ Θ ∈ Set.Icc ha.val hb.val, IsUp e.q_up |Real.sin Θ| ∧ IsUp e.x_up |Real.cos Θ| ∧
      IsInv e.q_inv |Real.sin Θ|) ∧ (ha.val = 0 → e.q_inv = .posInf) := by
  classical
  have u0 := u_pos
  have us := u_small
  have pi0 := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  have big12 : (1 : ℝ) / 10 ^ 12 ≤ 1 / 10 ^ 7 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have w5 : ha.val + 5 / 10 ^ 7 ≤ hb.val := by
    have e : (250 : ℝ) / 10 ^ 9 * 2 = 5 / 10 ^ 7 := by norm_num
    linarith
  have gap : ha.val ≤ Real.pi / 2 - 49 / 10 ^ 8 := by
    have e : (1 : ℝ) / 10 ^ 12 + 49 / 10 ^ 8 ≤ 5 / 10 ^ 7 := by norm_num
    linarith
  rw [theta_bounds.interval_def] at he
  obtain ⟨s, hs, sa, hsa, ca, hca, eo⟩ := he
  rw [Prog.mem_pure] at eo
  obtain ⟨y, hy0, yf, ysmall, sy, facts⟩ := interval_point M af bf a0 b1 w5 gap
  rw [← hy0] at hs
  have om : ∀ z : ℝ, |z| ≤ 1 → |z| ≤ omegaMax / 2 := fun z h =>
    om_big (h.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
  obtain ⟨sf, se⟩ := hs.1 ⟨yf, ysmall⟩ (om _ (Real.abs_sin_le_one _))
  obtain ⟨slo, usf, usl, ush⟩ := approx_up M sy (Real.sin_le_one _) sf se
  -- the cosine at `ha`
  have ha2 : |ha.val| ≤ 2 ^ 10 := by
    rw [abs_of_nonneg a0]
    have : (0 : ℝ) ≤ 49 / 10 ^ 8 := by positivity
    linarith [show (4 : ℝ) / 2 ≤ 2 ^ 10 by norm_num]
  have cha : 1 / 10 ^ 7 ≤ Real.cos ha.val := by
    rw [← Real.sin_pi_div_two_sub]
    have h1 := Real.mul_le_sin (x := Real.pi / 2 - ha.val)
      (by have : (0 : ℝ) ≤ 49 / 10 ^ 8 := (by positivity); linarith) (by linarith)
    have h3 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) pi0]; linarith
    have h4 := mul_le_mul h3 (show 49 / 10 ^ 8 ≤ Real.pi / 2 - ha.val by linarith) (by positivity)
      (by positivity)
    have e : (1 : ℝ) / 10 ^ 7 ≤ 1 / 2 * (49 / 10 ^ 8) := by norm_num
    linarith
  obtain ⟨cf, ce⟩ := hca ⟨af, ha2⟩ (om _ (Real.abs_cos_le_one _))
  obtain ⟨clo, ucf, ucl, uch⟩ := approx_up M cha (Real.cos_le_one _) cf ce
  -- the raised sine plus `10⁻³⁰⁰`
  obtain ⟨lf, lv⟩ := lit_ok M (x := 1 / 10 ^ 300) (by
    rw [abs_of_nonneg (by positivity)]
    exact ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))).trans (one_le_pow₀ one_le_two))
  have l0 : 0 ≤ (lit M (1 / 10 ^ 300)).val := lv ▸ rn_nonneg M (by positivity)
  have l1 : (lit M (1 / 10 ^ 300)).val ≤ 1 := by
    rw [lv]
    have h1' : M.rn 1 = 1 := rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
    rw [← h1']
    exact rn_mono M ((div_le_one (by positivity)).2 (h1'.le.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))))
  have sv0 : 0 ≤ s.val := le_trans (mul_nonneg (by linarith) (le_trans (by positivity) sy)) slo
  have U0 : 1 / 10 ^ 60 ≤ (_up M s).val := by
    refine le_trans ?_ ((raise_pays (le_trans (by positivity) sy) slo).trans usl)
    have h1 := le_mul_of_one_le_left (le_trans (by positivity) sy) (show (1 : ℝ) ≤ 1 + 7000 * u by linarith)
    refine le_trans ?_ (sy.trans h1)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have sum3 : |(_up M s).val + (lit M (1 / 10 ^ 300)).val| ≤ 2 ^ 100 := by
    rw [abs_of_nonneg (add_nonneg (le_trans (by positivity) U0) l0)]
    have e : (2 : ℝ) + 1 ≤ 2 ^ 100 := le_trans (by norm_num : (2 : ℝ) + 1 ≤ 2 ^ 2)
      (pow_le_pow_right₀ one_le_two (by norm_num))
    linarith
  obtain ⟨qf, qv⟩ := add_ok M usf lf sum3
  have qlo : (1 - u) * (_up M s).val ≤ (M.add_rn (_up M s) (lit M (1 / 10 ^ 300))).val := by
    rw [qv]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right l0) (show (0 : ℝ) ≤ 1 - u by linarith)).trans ?_
    exact (rn_two_sided M (U0.trans (le_add_of_nonneg_right l0))).1
  refine ⟨fun Θ hΘ => ?_, fun z => ?_⟩
  swap
  · have nt : ¬ Float64Val.lt float64Zero ha := by
      intro t
      have := val_lt_of_lt zero_fin.1 af t
      rw [zero_fin.2, z] at this
      exact lt_irrefl _ this
    rw [eo]
    change _up M (if Float64Val.lt float64Zero ha then inverse M sa else .posInf) = .posInf
    rw [if_neg nt]
    exact up_posInf M
  obtain ⟨sn0, snle, cle, sge⟩ := facts Θ hΘ
  have q_up : IsUp (M.add_rn (_up M s) (lit M (1 / 10 ^ 300))) |Real.sin Θ| := by
    refine ⟨qf, ?_⟩
    rw [abs_of_nonneg sn0]
    refine snle.trans (le_trans ?_ qlo)
    have sy0 : 0 ≤ Real.sin y.val := le_trans (by positivity) sy
    have h1 := mul_le_mul_of_nonneg_left ((raise_pays sy0 slo).trans usl) (show (0 : ℝ) ≤ 1 - u by linarith)
    refine le_trans ?_ h1
    have k : 1 + 2 * u ≤ (1 - u) * (1 + 7000 * u) := by
      have : u * u ≤ u * (1 / 9000000000000000) := mul_le_mul_of_nonneg_left us u0.le
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right k sy0
  have x_up : IsUp (_up M ca) |Real.cos Θ| := by
    refine ⟨ucf, cle.trans ?_⟩
    have c0 : 0 ≤ Real.cos ha.val := le_trans (by positivity) cha
    refine le_trans ?_ ((raise_pays c0 clo).trans ucl)
    exact le_mul_of_one_le_left c0 (by linarith)
  have q_inv : IsInv (_up M (if Float64Val.lt float64Zero ha then inverse M sa else .posInf)) |Real.sin Θ| := by
    split_ifs with test
    swap
    · exact isInv_posInf M _
    have apos := val_lt_of_lt zero_fin.1 af test
    rw [zero_fin.2] at apos
    have shp : 0 ≤ Real.sin ha.val := Real.sin_nonneg_of_nonneg_of_le_pi a0 (by
      have : (0 : ℝ) ≤ 49 / 10 ^ 8 := by positivity
      linarith)
    obtain ⟨saf, sae⟩ := hsa.1 ⟨af, ha2⟩ (om _ (Real.abs_sin_le_one _))
    have sa0 := hsa.2 shp
    rw [abs_of_nonneg shp] at sae
    have sae' := abs_le.1 sae
    rw [abs_of_nonneg sn0]
    refine inv_up M saf sa0 ((Real.sin_le_one Θ).trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))) (fun big => ?_)
    have big' : (2 : ℝ) ^ (-1025 : ℤ) ≤ sa.val := big
    have two : (2 : ℝ) ^ (-1025 : ℤ) = 2 ^ 49 * etaMin := by
      unfold etaMin
      rw [← zpow_natCast (2 : ℝ) 49, ← zpow_add₀ two_ne_zero]
      norm_num
    have η : etaMin ≤ 40 * u * Real.sin ha.val := by
      have h1 : sa.val ≤ 2 * Real.sin ha.val + etaMin := by
        have h2 := mul_le_mul_of_nonneg_right (show 1000 * u ≤ 1 by linarith) shp
        linarith [sae'.2]
      have h3 : (2 ^ 49 - 1) * etaMin ≤ 2 * Real.sin ha.val := by
        have : (2 ^ 49 - 1) * etaMin = 2 ^ 49 * etaMin - etaMin := by ring
        linarith
      have h4 : (2 : ℝ) / (2 ^ 49 - 1) ≤ 40 * u := by rw [two_u_nat]; norm_num
      have h5 : etaMin ≤ 2 / (2 ^ 49 - 1) * Real.sin ha.val := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_comm]
        exact h3
      exact h5.trans (mul_le_mul_of_nonneg_right h4 shp)
    have h6 : sa.val ≤ (1 + 1100 * u) * Real.sin ha.val := by
      have h7 := mul_le_mul_of_nonneg_right (show 1 + 1040 * u ≤ 1 + 1100 * u by linarith) shp
      linarith [sae'.2]
    exact h6.trans (mul_le_mul_of_nonneg_left sge (by linarith))
  rw [eo]
  exact ⟨q_up, x_up, q_inv⟩

/-- `theta_bounds(ha, hb, x0, x1)`, lines 140-171, for one sub-cell. Here `m = (ha+hb)/2`, `h = (hb-ha)/2`, and
`mc`, `hc` are the centre and the half width of the mesh cell in `x = cos θ`. First: for each of the seven ellipses
`D_ρ` and each `ζ` in it the four numbers bound what they stand for at `Θ = m + h ζ`. Second: the numbers on the
interval do so for real `Θ ∈ [ha, hb]`, except `ellR`, about which nothing is said, as on the page:
the cosine of `[ha, hb]` need not lie in the mesh cell. Third: `q_inv` is `+∞` at `ha = 0`.
No bound is "not a number": a number that satisfies `IsUp` or `IsInv` is none. -/
theorem theta_bounds.contract (M : ArithModel) {ha hb x0 x1 : Float64Val}
    (A : theta_bounds.Arguments ha hb x0 x1)
    {out : (Fin 7 → AngularRow) × AngularRow} (returned : out ∈ theta_bounds M ha hb x0 x1) :
    (∀ (j : Fin 7) (ζ : ℂ), InEllipse (lit M (ellipses j)).val ζ →
      AngularHolds (out.1 j)
        ((((ha.val + hb.val) / 2 : ℝ) : ℂ) + (((hb.val - ha.val) / 2 : ℝ) : ℂ) * ζ)
        ((Complex.cos ((((ha.val + hb.val) / 2 : ℝ) : ℂ) + (((hb.val - ha.val) / 2 : ℝ) : ℂ) * ζ)
          - (((x0.val + x1.val) / 2 : ℝ) : ℂ)) / (((x1.val - x0.val) / 2 : ℝ) : ℂ))) ∧
    (∀ Θ ∈ Set.Icc ha.val hb.val, IsUp out.2.q_up |Real.sin Θ| ∧ IsUp out.2.x_up |Real.cos Θ| ∧
      IsInv out.2.q_inv |Real.sin Θ|) ∧
    (ha.val = 0 → out.2.q_inv = .posInf) := by
  have u0 := u_pos
  have us := u_small
  obtain ⟨⟨af, bf, f0, f1⟩, a0, wide, b1, x00, cell, x11⟩ := A
  have big12 : (1 : ℝ) / 10 ^ 12 ≤ 1 / 100 :=
    le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num) :
      (10 : ℝ) ^ 2 ≤ 10 ^ 12)) (by norm_num)
  have b2 : hb.val ≤ 2 := by
    have := Real.pi_lt_d2
    linarith
  have w7 : 1 / 10 ^ 7 ≤ (hb.val - ha.val) / 2 := le_trans (by norm_num) wide
  obtain ⟨gf, ge, sf, sl, su⟩ := centre_spread M af bf a0 b2 w7
  have c0 : (0 : ℝ) ≤ 1 / 10 ^ 20 := by positivity
  have x1p : 0 ≤ x1.val := by linarith
  have w21 : 1 / 10 ^ 21 ≤ (x1.val - x0.val) / 2 := by
    have e : (1 : ℝ) / 10 ^ 21 * 2 ≤ 1 / 10 ^ 20 := by
      rw [pow_succ (10 : ℝ) 20, div_mul_eq_mul_div, one_mul, ← div_div]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 10), div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      norm_num
    linarith
  obtain ⟨mf, me, hf, he⟩ := mid_half M f0 f1 x00 (x11.trans one_le_two) w21
  rw [theta_bounds_def] at returned
  obtain ⟨table, htable, seg, hseg, eo⟩ := returned
  rw [Prog.mem_pure] at eo
  rw [eo]
  have I := angular_interval M af bf a0 wide b1 hseg
  refine ⟨fun j ζ hz => ?_, I.1, I.2⟩
  obtain ⟨rf, r1, r14⟩ := rho_bounds M j
  have row := (Prog.mem_each.1 htable) j
  exact angular_row M rf r1 r14 gf ge (by linarith) (by linarith) sf wide sl su mf me (by linarith)
    (by linarith) hf he w21 (by linarith) row hz

private lemma exists_real (f : ℝ → ℝ) (y : Float64Val) : ∃ s, s ∈ numpy_real f y := by
  obtain ⟨M⟩ := arith_exists
  by_cases h : |f y.val| ≤ omegaMax / 2
  swap
  · exact ⟨.posInf, fun _ b => absurd b h⟩
  have hom : (0 : ℝ) ≤ omegaMax := omegaMax_nonneg
  obtain ⟨sf, sv⟩ := lit_val M (x := f y.val) (h.trans (by linarith))
  refine ⟨lit M (f y.val), fun _ _ => ⟨sf, ?_⟩⟩
  rw [sv]
  refine (abs_rn_sub_le M _).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (by linarith [etaMin_nonneg]))
  linarith [u_nonneg]

private lemma exists_sin (y : Float64Val) : ∃ s, s ∈ numpy_sin y := by
  obtain ⟨M⟩ := arith_exists
  have b : |Real.sin y.val| ≤ 2 ^ 100 := (Real.abs_sin_le_one _).trans (one_le_pow₀ one_le_two)
  obtain ⟨sf, sv⟩ := lit_ok M (x := Real.sin y.val) b
  refine ⟨lit M (Real.sin y.val), fun _ _ => ⟨sf, ?_⟩, fun h => sv ▸ rn_nonneg M h⟩
  rw [sv]
  refine (abs_rn_sub_le M _).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (by linarith [etaMin_nonneg]))
  linarith [u_nonneg]

private lemma exists_cfun (f : ℂ → ℂ) (bound : ∀ w, ‖f w‖ ≤ Real.cosh w.im) (z : ComplexF) :
    ∃ s, s ∈ numpy_cfun f z := by
  obtain ⟨M⟩ := arith_exists
  by_cases h : |z.2.val| ≤ 2 ^ 5
  swap
  · exact ⟨(.posInf, .posInf), fun _ _ b => absurd b h⟩
  have fb : ‖f (ComplexF.val z)‖ ≤ 2 ^ 100 := by
    refine (bound _).trans ((cosh_le_three (n := 32) ?_).trans ?_)
    · exact h.trans (le_of_eq (by norm_num))
    · exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 2 ^ 2) 32)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num))
  have part : ∀ x : ℝ, |x| ≤ 2 ^ 100 → (lit M x).IsFin ∧ |(lit M x).val - x| ≤ 1000 * u * |x| + etaMin := by
    intro x hx
    obtain ⟨sf, sv⟩ := lit_ok M hx
    refine ⟨sf, ?_⟩
    rw [sv]
    refine (abs_rn_sub_le M _).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (by linarith [etaMin_nonneg]))
    linarith [u_nonneg]
  have a := part _ ((Complex.abs_re_le_norm (f (ComplexF.val z))).trans fb)
  have b := part _ ((Complex.abs_im_le_norm (f (ComplexF.val z))).trans fb)
  exact ⟨(lit M (f (ComplexF.val z)).re, lit M (f (ComplexF.val z)).im),
    fun _ _ _ => ⟨⟨a.1, b.1⟩, a.2, b.2⟩⟩

private lemma exists_angular_row (M : ArithModel) (g σ mid half ρ : Float64Val) :
    ∃ e, e ∈ theta_bounds.row M g σ mid half ρ := by
  rw [theta_bounds.row_def]
  refine Prog.exists_bind (ellipse_arcs.exists_result M ρ 32) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_real _ _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_cfun _ ellipse.norm_sin_le _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_mod _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_cfun _ ellipse.norm_cos_le _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ =>
    Prog.exists_bind (exists_cdiv _ _) fun _ _ => exists_small M _ _) fun _ _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_mod _) fun _ _ => ?_
  refine Prog.exists_bind (Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
  refine Prog.exists_bind (_floor_at_zero.exists_result M (by norm_num) _) fun _ _ => ?_
  exact Prog.exists_pure _

theorem theta_bounds.exists_result (M : ArithModel) (ha hb x0 x1 : Float64Val) :
    ∃ out, out ∈ theta_bounds M ha hb x0 x1 := by
  rw [theta_bounds_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => exists_angular_row M _ _ _ _ _) fun _ _ => ?_
  have seg : ∃ e, e ∈ theta_bounds.interval M ha hb := by
    rw [theta_bounds.interval_def]
    refine Prog.exists_bind (exists_sin _) fun _ _ => Prog.exists_bind (exists_sin _) fun _ _ => ?_
    exact Prog.exists_bind (exists_real _ _) fun _ _ => Prog.exists_pure _
  exact Prog.exists_bind seg fun _ _ => Prog.exists_pure _

/-- The hypotheses of `theta_bounds` can hold. -/
example : ∃ ha hb x0 x1, theta_bounds.Arguments ha hb x0 x1 := by
  refine ⟨float64Zero, float64One, float64Zero, float64One,
    ⟨⟨zero_fin.1, one_fin.1, zero_fin.1, one_fin.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp only [zero_fin.2, one_fin.2]
  · exact le_rfl
  · rw [sub_zero, div_le_div_iff₀ (by positivity) two_pos]
    norm_num
  · have h := Real.pi_gt_three
    have e : (0 : ℝ) ≤ 1 / 10 ^ 12 := by positivity
    linarith
  · exact le_rfl
  · rw [sub_zero]
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
  · exact le_rfl

/-! ## `extreme_eigenvalues`

The function acts entry by entry on six tensors. This is one entry, in the order `s11, s12, s13, s22, s23, s33`.
The single steps (`eig.mean`, `eig.off`, `eig.scale`, `eig.det`, `eig.clamp`, `eig.acos`, `eig.cos`, `eig.turn`,
`eig.value`) stand in `second_model_suprema_eigen.lean`. The monitor event is not modelled. -/

/-- Lines 202 to 213. -/
noncomputable def extreme_eigenvalues (M : ArithModel) (s11 s12 s13 s22 s23 s33 : Float64Val) :
    Prog (Float64Val × Float64Val) :=
  let m := eig.mean M s11 s22 s33
  let e11 := M.sub_rn s11 m
  let e22 := M.sub_rn s22 m
  let e33 := M.sub_rn s33 m
  let p := eig.scale M e11 e22 e33 (eig.off M s12 s13 s23)
  let detB := eig.det M (M.div_rn e11 p) (M.div_rn e22 p) (M.div_rn e33 p) (M.div_rn s12 p) (M.div_rn s13 p)
    (M.div_rn s23 p)
  eig.acos (eig.clamp (eig.divBy M detB 2)) >>= fun a =>
  eig.cos (eig.divBy M a 3) >>= fun v1 =>
  eig.cos (M.add_rn (eig.divBy M a 3) (eig.turn M)) >>= fun v2 =>
  pure (eig.value M m p v1, eig.value M m p v2)

/-- The two results, `out.1` for the largest and `out.2` for the smallest eigenvalue.
In order: a "not a number" entry gives two of them; both results are finite or neither is; a result that is
not finite is `+∞` or `nan` for the first and `-∞` or `nan` for the second; finite results come from finite
entries and are within `5.3e-8 · max |λ| + 1e-139` of the largest and smallest eigenvalue. -/
theorem extreme_eigenvalues.contract (M : ArithModel) {s11 s12 s13 s22 s23 s33 : Float64Val}
    {out : Float64Val × Float64Val} (returned : out ∈ extreme_eigenvalues M s11 s12 s13 s22 s23 s33) :
    (s11 = .nan ∨ s12 = .nan ∨ s13 = .nan ∨ s22 = .nan ∨ s23 = .nan ∨ s33 = .nan →
      out.1 = .nan ∧ out.2 = .nan) ∧
    (out.1.IsFin ↔ out.2.IsFin) ∧
    (¬ out.1.IsFin → (out.1 = .posInf ∨ out.1 = .nan) ∧ (out.2 = .negInf ∨ out.2 = .nan)) ∧
    (out.1.IsFin → (s11.IsFin ∧ s12.IsFin ∧ s13.IsFin ∧ s22.IsFin ∧ s23.IsFin ∧ s33.IsFin) ∧
      ∃ top bot : ℝ,
        IsGreatest (eig.eigenvalues (eig.sym s11.val s12.val s13.val s22.val s23.val s33.val)) top ∧
        IsLeast (eig.eigenvalues (eig.sym s11.val s12.val s13.val s22.val s23.val s33.val)) bot ∧
        |out.1.val - top| ≤ 53 / 10 ^ 9 * max |top| |bot| + 1 / 10 ^ 139 ∧
        |out.2.val - bot| ≤ 53 / 10 ^ 9 * max |top| |bot| + 1 / 10 ^ 139) := by
  unfold extreme_eigenvalues at returned
  simp only [Prog.mem_bind, Prog.mem_pure] at returned
  obtain ⟨a, ha, v1, h1, v2, h2, rfl⟩ := returned
  have c := eig.run M (s11 := s11) (s12 := s12) (s13 := s13) (s22 := s22) (s23 := s23) (s33 := s33) ha h1 h2
  exact ⟨c.nan, c.both, c.notFin, c.fin⟩

/-- A run exists for every input. -/
theorem extreme_eigenvalues.exists_result (M : ArithModel) (s11 s12 s13 s22 s23 s33 : Float64Val) :
    ∃ out, out ∈ extreme_eigenvalues M s11 s12 s13 s22 s23 s33 := by
  unfold extreme_eigenvalues
  simp only [Prog.mem_bind, Prog.mem_pure]
  obtain ⟨a, ha⟩ := eig.exists_acos M (eig.yOf M s11 s12 s13 s22 s23 s33)
  obtain ⟨v1, h1⟩ := eig.exists_cos M (eig.divBy M a 3)
  obtain ⟨v2, h2⟩ := eig.exists_cos M (M.add_rn (eig.divBy M a 3) (eig.turn M))
  exact ⟨_, a, ha, v1, h1, v2, h2, rfl⟩

end bounds.second_model_suprema
#print axioms bounds.second_model_suprema.chebyshev_zeros.contract
#print axioms bounds.second_model_suprema.suprema_of_rows.contract
#print axioms bounds.second_model_suprema._up.contract
#print axioms bounds.second_model_suprema._up.le
#print axioms bounds.second_model_suprema.ellipse_arcs.contract
#print axioms bounds.second_model_suprema.bernstein_radius.contract
#print axioms bounds.second_model_suprema._floor_at_zero.contract
#print axioms bounds.second_model_suprema.chebyshev_values.contract
#print axioms bounds.second_model_suprema._Cell.__init__.contract
#print axioms bounds.second_model_suprema.t_bounds.contract
#print axioms bounds.second_model_suprema.t_bounds.exists_result
#print axioms bounds.second_model_suprema.theta_bounds.contract
#print axioms bounds.second_model_suprema.theta_bounds.exists_result
#print axioms bounds.second_model_suprema.extreme_eigenvalues.contract
#print axioms bounds.second_model_suprema.extreme_eigenvalues.exists_result
