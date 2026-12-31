import Audit.adjoint.AdjointCellTwoStep
import Audit.adjoint.AdjointBoundsHardyProof
import Audit.arith.fma_products

/-!
# `adjoint/adjoint_defect.py`: the inner function `analysis` of `cell_bounds` (lines 396-402)

Page: `adjoint_defect.md`, section `cell_bounds`: `analysis` and Why (c).

`cell_bounds.analysis.contract`: from samples `|y| <= Y` the held modes `c'_h` of the keys of the half torus satisfy
`(sum mult |c'_h - c_h|^2)^(1/2) <= (g_A - 66 u) Y + 10^7 eta` (more than the page asks: the `60 u` in `g_A` and
the factor `1.1` on it are not used here), `c_h` the exact finite Fourier coefficient of the held samples,
`g_A = 1.1 u ((N2 + 8) sqrt N2 + (2 N1 + 8) 2 sqrt N1 + 60)`, the exact number. The term `10^7 eta` is the loss of
numbers below `2^-1022` (Why (m)).

Model. The two products are `product` of `arith/fma_products.py`, with the bound (P). The real product has one row for
each pair (sample in `a1`, node), as `reshape(-1, N2)` gives. The tables `back2`, `back1` are arguments, and it is a HYPOTHESIS of the contract that each entry is within
`4.0001 u / N` of the root of unity divided by `N`. This is not proved here from the entries of `twiddle` and the
quotient that lines 383-395 form.
Not in Lean: these two bounds on the tables (for `back1` they use that torch takes the complex quotient with two
roundings in each part, L5); that the program's `source` and `negative` are `src` and `neg` of the statement
(read off lines 383-385).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts arith.fma_products arith.kernels.fma_product

/-- Lines 396-402. `back2 n k p` is part `p` of entry `(n, k)` of the real table, `back1 i n` the complex table,
`src` and `neg` the numbers `source` and `negative` of each key. -/
noncomputable def cell_bounds.analysis (M : ArithModel) (lastError : List Bool → Prog ℤ) {N1 nn N2 J1 J2 K : ℕ}
    (F : Fin N1 → Fin nn → Fin N2 → Float64Val) (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val)
    (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF) (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1))
    (neg : Fin K → Bool) : Prog (Fin nn → Fin K → ComplexF) := do
  let P ← product M lastError (k := .real) (rows := N1 * nn) (inner := N2) (cols := (J2 + 1) * 2)
    (fun r n2 => F (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 n2)
    (fun n2 c => back2 n2 (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2)
  let Q ← product M lastError (k := .complex) (rows := 2 * J1 + 1) (inner := N1) (cols := nn * (J2 + 1))
    back1
    (fun n1 c =>
      ((P (finProdFinEquiv (n1, (finProdFinEquiv.symm c).1)) (finProdFinEquiv ((finProdFinEquiv.symm c).2, 0)) :
          Float64Val),
        (P (finProdFinEquiv (n1, (finProdFinEquiv.symm c).1)) (finProdFinEquiv ((finProdFinEquiv.symm c).2, 1)) :
          Float64Val)))
  pure fun nd k =>
    let z : ComplexF := Q (src k).1 (finProdFinEquiv (nd, (src k).2))
    if neg k then (z.1, z.2.neg) else z

/-- The exact `g_A` of the page. -/
noncomputable def cell_bounds.gA (N1 N2 : ℕ) : ℝ :=
  11 / 10 * u * (((N2 : ℝ) + 8) * Real.sqrt N2 + (2 * (N1 : ℝ) + 8) * (2 * Real.sqrt N1) + 60)

/-- With `N1, N2 <= 403`, `2 J_i + 1 <= N_i`, distinct keys of the half torus with `|h_i| <= J_i`, tables within
`4.0001 u / N`, and launches that report their failures: if the held modes of a node are finite, they differ from the
exact coefficients of the held samples of this node by at most `(g_A - 66 u) Y + 10^7 eta` in the norm with `mult`. -/
def cell_bounds.analysis.Contract : Prop :=
  ∀ (M : ArithModel) (lastError : List Bool → Prog ℤ) (N1 nn N2 J1 J2 K : ℕ)
    (F : Fin N1 → Fin nn → Fin N2 → Float64Val) (back2 : Fin N2 → Fin (J2 + 1) → Fin 2 → Float64Val)
    (back1 : Fin (2 * J1 + 1) → Fin N1 → ComplexF) (src : Fin K → Fin (2 * J1 + 1) × Fin (J2 + 1))
    (neg : Fin K → Bool) (keys : Fin K → ℤ × ℤ),
    N1 ≤ 403 → N2 ≤ 403 → 2 * J1 + 1 ≤ N1 → 2 * J2 + 1 ≤ N2 →
    Function.Injective keys →
    (∀ k, 0 < (keys k).1 + (keys k).2 ∨ ((keys k).1 + (keys k).2 = 0 ∧ 0 ≤ (keys k).1)) →
    (∀ k, neg k = decide ((keys k).2 < 0)) →
    (∀ k, (((src k).1 : ℕ) : ℤ) - (J1 : ℤ) = (if (keys k).2 < 0 then -(keys k).1 else (keys k).1) ∧
      (((src k).2 : ℕ) : ℤ) = |(keys k).2|) →
    (∀ n k, (back2 n k 0).IsFin ∧ (back2 n k 1).IsFin ∧
      ‖(⟨(back2 n k 0).val, (back2 n k 1).val⟩ : ℂ) -
          TwoStep.rt N2 (-(((k : ℕ) : ℤ) * ((n : ℕ) : ℤ))) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2) →
    (∀ i n, (back1 i n).IsFin ∧
      ‖(back1 i n).val - TwoStep.rt N1 (-((((i : ℕ) : ℤ) - (J1 : ℤ)) * ((n : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤
        40001 / 10000 * u / N1) →
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    ∀ G ∈ cell_bounds.analysis M lastError F back2 back1 src neg,
    ∀ (nd : Fin nn) (Y : ℝ), 0 ≤ Y → (∀ n1 n2, |(F n1 nd n2).val| ≤ Y) → (∀ k, (G nd k).IsFin) →
      (Nonempty (Fin K) → ∀ n1 n2, (F n1 nd n2).IsFin) ∧
      Real.sqrt (∑ k, (if keys k = 0 then (1 : ℝ) else 2) *
          ‖(G nd k).val - TwoStep.coeff (fun n1 n2 => (F n1 nd n2).val) (keys k).1 (keys k).2‖ ^ 2) ≤
        (cell_bounds.gA N1 N2 - 66 * u) * Y + 10 ^ 7 * etaMin

/-! ### Proof -/

namespace cell_bounds

lemma rt_eq (N : ℕ) (a : ℤ) : TwoStep.rt N a = Complex.exp (((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I) := rfl

lemma rt_norm (N : ℕ) (a : ℤ) : ‖TwoStep.rt N a‖ = 1 := by rw [rt_eq]; exact Complex.norm_exp_ofReal_mul_I _

lemma rt_conj (N : ℕ) (a : ℤ) : starRingEnd ℂ (TwoStep.rt N a) = TwoStep.rt N (-a) := by
  rw [rt_eq, rt_eq, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The coefficients of real samples: those of `-h` are the conjugates. -/
lemma coeff_neg {N1 N2 : ℕ} (y : Fin N1 → Fin N2 → ℝ) (h k : ℤ) :
    TwoStep.coeff y (-h) (-k) = starRingEnd ℂ (TwoStep.coeff y h k) := by
  unfold TwoStep.coeff TwoStep.part1
  simp only [map_mul, map_sum, map_inv₀, map_natCast, Complex.conj_ofReal, rt_conj, neg_mul, neg_neg]

lemma gamma_small {n : ℕ} (hn : n ≤ 806) : 0 ≤ gamma n ∧ gamma n ≤ 100001 / 100000 * n * u := by
  have u0 := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have n8 : (n : ℝ) ≤ 806 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have nu : (n : ℝ) * u ≤ 1 / 10 ^ 12 := by
    have := mul_le_mul n8 uu u0 (by norm_num)
    exact this.trans (by norm_num)
  have nu0 : 0 ≤ (n : ℝ) * u := mul_nonneg n0 u0
  have den : (0 : ℝ) < 1 - n * u := by
    have : (1 : ℝ) / 10 ^ 12 < 1 := by norm_num
    linarith
  unfold gamma
  refine ⟨div_nonneg nu0 den.le, ?_⟩
  rw [div_le_iff₀ den]
  have k : (1 : ℝ) ≤ 100001 / 100000 * (1 - n * u) := by
    have : (100001 : ℝ) / 100000 * (1 - 1 / 10 ^ 12) ≥ 1 := by norm_num
    nlinarith
  have := mul_le_mul_of_nonneg_left k nu0
  nlinarith

/-- A complex number whose parts are each at most `v_p + d`, `v` the sum of the moduli by parts of `w_i` times `t_i`. -/
lemma norm_parts_le {ι : Type} [Fintype ι] {e : ℂ} {t : ι → ℝ} {w : ι → ℂ} {g d : ℝ} (g0 : 0 ≤ g) (d0 : 0 ≤ d)
    (hr : |e.re| ≤ g * (∑ i, |t i| * |(w i).re|) + d) (hi : |e.im| ≤ g * (∑ i, |t i| * |(w i).im|) + d) :
    ‖e‖ ≤ g * (∑ i, |t i| * ‖w i‖) + 2 * d := by
  refine (norm_le_of_parts hr hi).trans ?_
  have spl : (⟨g * (∑ i, |t i| * |(w i).re|) + d, g * (∑ i, |t i| * |(w i).im|) + d⟩ : ℂ) =
      (g : ℂ) * (∑ i, ((|t i| : ℝ) : ℂ) * ⟨|(w i).re|, |(w i).im|⟩) + ⟨d, d⟩ := by
    rw [Complex.ext_iff]
    constructor <;> simp [Complex.re_sum, Complex.im_sum]
  rw [spl]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_of_nonneg g0]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) g0
    rw [norm_mul, Complex.norm_of_nonneg (abs_nonneg _), norm_abs_parts]
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    change |d| + |d| = 2 * d
    rw [abs_of_nonneg d0]; ring

/-- The real product of one row with the two parts of a table, against the exact first transform. -/
lemma first_step {N2 : ℕ} (hN : 1 ≤ N2) (N4 : N2 ≤ 403) (y : Fin N2 → ℝ) (T : Fin N2 → ℂ) (R : Fin N2 → ℂ) (w : ℂ)
    (Y : ℝ) (Y0 : 0 ≤ Y) (hy : ∀ n, |y n| ≤ Y) (hR : ∀ n, ‖R n‖ = 1)
    (hT : ∀ n, ‖T n - R n / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2)
    (hr : |w.re - ∑ n, y n * (T n).re| ≤ gamma N2 * (∑ n, |y n| * |(T n).re|) + 2 * N2 * etaMin)
    (hi : |w.im - ∑ n, y n * (T n).im| ≤ gamma N2 * (∑ n, |y n| * |(T n).im|) + 2 * N2 * etaMin) :
    ‖w - (N2 : ℂ)⁻¹ * ∑ n, (y n : ℂ) * R n‖ ≤ (1002 / 1000 * N2 + 41 / 10) * u * Y + 4 * N2 * etaMin := by
  have u0 := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  obtain ⟨g0, g1⟩ := gamma_small (show N2 ≤ 806 by omega)
  have Np : (0 : ℝ) < N2 := by exact_mod_cast hN
  have N0 : (N2 : ℂ) ≠ 0 := by exact_mod_cast Np.ne'
  have d0 : (0 : ℝ) ≤ 2 * N2 * etaMin := by positivity
  set S : ℂ := ∑ n, (y n : ℂ) * T n with hS
  have Sre : S.re = ∑ n, y n * (T n).re := by rw [hS, Complex.re_sum]; simp
  have Sim : S.im = ∑ n, y n * (T n).im := by rw [hS, Complex.im_sum]; simp
  have h1 := norm_parts_le (e := w - S) (t := y) (w := T) g0 d0 (by rw [Complex.sub_re, Sre]; exact hr)
    (by rw [Complex.sub_im, Sim]; exact hi)
  have Tn : ∀ n, ‖T n‖ ≤ (1 + 40001 / 10000 * u) / N2 := fun n => by
    have a := norm_le_norm_add_norm_sub' (T n) (R n / (N2 : ℂ))
    have b : ‖R n / (N2 : ℂ)‖ = 1 / N2 := by rw [norm_div, hR, Complex.norm_natCast]
    have c : (1 + 40001 / 10000 * u) / N2 = 1 / N2 + 40001 / 10000 * u / N2 := by ring
    linarith [hT n]
  have h2 : ∑ n, |y n| * ‖T n‖ ≤ Y * (1 + 40001 / 10000 * u) := by
    refine (Finset.sum_le_sum fun n _ => mul_le_mul (hy n) (Tn n) (norm_nonneg _) Y0).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h3 : ‖S - (N2 : ℂ)⁻¹ * ∑ n, (y n : ℂ) * R n‖ ≤ 40001 / 10000 * u * Y := by
    have e : S - (N2 : ℂ)⁻¹ * ∑ n, (y n : ℂ) * R n = ∑ n, (y n : ℂ) * (T n - R n / (N2 : ℂ)) := by
      rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Finset.univ, ‖(y n : ℂ) * (T n - R n / (N2 : ℂ))‖ ≤ Y * (40001 / 10000 * u / N2) := fun n _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hy n) (hT n) (norm_nonneg _) Y0
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have tri := norm_sub_le_norm_sub_add_norm_sub w S ((N2 : ℂ)⁻¹ * ∑ n, (y n : ℂ) * R n)
  have h4 : gamma N2 * (∑ n, |y n| * ‖T n‖) ≤ 1002 / 1000 * N2 * u * Y := by
    have a := mul_le_mul g1 h2 (Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (by positivity)
    have k : 100001 / 100000 * (1 + 40001 / 10000 * u) ≤ (1002 : ℝ) / 1000 := by
      have : 100001 / 100000 * (1 + 40001 / 10000 * (1 / 10 ^ 15)) ≤ (1002 : ℝ) / 1000 := by norm_num
      linarith
    have b := mul_le_mul_of_nonneg_left k (show 0 ≤ (N2 : ℝ) * u * Y by positivity)
    linarith
  linarith [mul_nonneg u0 Y0]

/-- The complex product of the second table with one column, against the exact table. -/
lemma second_step {N1 : ℕ} (hN : 1 ≤ N1) (N4 : N1 ≤ 403) (T R A : Fin N1 → ℂ) (w : ℂ) (hR : ∀ n, ‖R n‖ = 1)
    (hT : ∀ n, ‖T n - R n / (N1 : ℂ)‖ ≤ 40001 / 10000 * u / N1)
    (hr : |w.re - (∑ n, T n * A n).re| ≤ gamma (2 * N1) * (∑ n, ‖T n‖ * ‖A n‖) + 4 * N1 * etaMin)
    (hi : |w.im - (∑ n, T n * A n).im| ≤ gamma (2 * N1) * (∑ n, ‖T n‖ * ‖A n‖) + 4 * N1 * etaMin) :
    ‖w - (N1 : ℂ)⁻¹ * ∑ n, R n * A n‖ ≤
      (285 / 100 * N1 + 41 / 10) * u * Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n, ‖A n‖ ^ 2) + 6 * N1 * etaMin := by
  have u0 := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  obtain ⟨g0, g1⟩ := gamma_small (show 2 * N1 ≤ 806 by omega)
  have Np : (0 : ℝ) < N1 := by exact_mod_cast hN
  have N0 : (N1 : ℂ) ≠ 0 := by exact_mod_cast Np.ne'
  set p := Real.sqrt ((N1 : ℝ)⁻¹ * ∑ n, ‖A n‖ ^ 2) with hp
  have p0 : 0 ≤ p := Real.sqrt_nonneg _
  set s := ∑ n, ‖A n‖ with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have sp : s ≤ N1 * p := by
    have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun n : Fin N1 => ‖A n‖)
    rw [Finset.card_univ, Fintype.card_fin] at cs
    have e : (N1 : ℝ) * p = Real.sqrt ((N1 : ℝ) * ∑ n, ‖A n‖ ^ 2) := by
      have a : (N1 : ℝ) * ∑ n, ‖A n‖ ^ 2 = (N1 : ℝ) ^ 2 * ((N1 : ℝ)⁻¹ * ∑ n, ‖A n‖ ^ 2) := by
        field_simp
      rw [a, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Np.le]
    rw [e]
    exact Real.le_sqrt_of_sq_le cs
  have Tn : ∀ n, ‖T n‖ ≤ (1 + 40001 / 10000 * u) / N1 := fun n => by
    have a := norm_le_norm_add_norm_sub' (T n) (R n / (N1 : ℂ))
    have b : ‖R n / (N1 : ℂ)‖ = 1 / N1 := by rw [norm_div, hR, Complex.norm_natCast]
    have c : (1 + 40001 / 10000 * u) / N1 = 1 / N1 + 40001 / 10000 * u / N1 := by ring
    linarith [hT n]
  have h2 : ∑ n, ‖T n‖ * ‖A n‖ ≤ (1 + 40001 / 10000 * u) * p := by
    refine (Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (Tn n) (norm_nonneg _)).trans ?_
    rw [← Finset.mul_sum, ← hs, div_mul_eq_mul_div, div_le_iff₀ Np]
    have := mul_le_mul_of_nonneg_left sp (show (0 : ℝ) ≤ 1 + 40001 / 10000 * u by positivity)
    linarith
  set S := ∑ n, T n * A n with hS
  set E := gamma (2 * N1) * (∑ n, ‖T n‖ * ‖A n‖) + 4 * N1 * etaMin with hE
  have E0 : 0 ≤ E := add_nonneg (mul_nonneg g0 (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)
  have h1 : ‖w - S‖ ≤ 1415 / 1000 * E := by
    have a := norm_le_of_parts (z := w - S) (a := E) (b := E) (by rwa [Complex.sub_re]) (by rwa [Complex.sub_im])
    refine a.trans ?_
    rw [Complex.norm_def, Complex.normSq_mk]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    nlinarith [sq_nonneg E]
  have h3 : ‖S - (N1 : ℂ)⁻¹ * ∑ n, R n * A n‖ ≤ 40001 / 10000 * u * p := by
    have e : S - (N1 : ℂ)⁻¹ * ∑ n, R n * A n = ∑ n, (T n - R n / (N1 : ℂ)) * A n := by
      rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Finset.univ, ‖(T n - R n / (N1 : ℂ)) * A n‖ ≤ (40001 / 10000 * u / N1) * ‖A n‖ := fun n _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _)
    refine (Finset.sum_le_sum this).trans ?_
    rw [← Finset.mul_sum, ← hs, div_mul_eq_mul_div, div_le_iff₀ Np]
    have := mul_le_mul_of_nonneg_left sp (show (0 : ℝ) ≤ 40001 / 10000 * u by positivity)
    linarith
  have h4 : 1415 / 1000 * E ≤ (285 / 100 * N1) * u * p + 6 * N1 * etaMin := by
    have a := mul_le_mul g1 h2 (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity)
    have k : 1415 / 1000 * (100001 / 100000 * 2 * (1 + 40001 / 10000 * u)) ≤ (285 : ℝ) / 100 := by
      have : 1415 / 1000 * (100001 / 100000 * 2 * (1 + 40001 / 10000 * (1 / 10 ^ 15))) ≤ (285 : ℝ) / 100 := by
        norm_num
      linarith
    have b := mul_le_mul_of_nonneg_left k (show 0 ≤ (N1 : ℝ) * u * p by positivity)
    have c : (0 : ℝ) ≤ N1 * etaMin := by positivity
    push_cast at a
    rw [hE]
    linarith
  have tri := norm_sub_le_norm_sub_add_norm_sub w S ((N1 : ℂ)⁻¹ * ∑ n, R n * A n)
  linarith [mul_nonneg u0 p0]

/-- The last numbers: the two errors together are below `g_A Y`. -/
lemma constants {N1 N2 J1 J2 : ℕ} (h1 : 1 ≤ N1) (h2 : 1 ≤ N2) (N14 : N1 ≤ 403) (N24 : N2 ≤ 403)
    (hJ1 : 2 * J1 + 1 ≤ N1) (hJ2 : 2 * J2 + 1 ≤ N2) (Y : ℝ) (Y0 : 0 ≤ Y) :
    Real.sqrt (2 * J2 + 2) * ((1002 / 1000 * N2 + 41 / 10) * u * Y + 4 * N2 * etaMin) +
        (285 / 100 * N1 + 41 / 10) * u * Real.sqrt N1 *
          (Y + Real.sqrt (2 * J2 + 1) * ((1002 / 1000 * N2 + 41 / 10) * u * Y + 4 * N2 * etaMin)) +
      Real.sqrt (2 * (2 * J1 + 1) * (J2 + 1)) * (6 * N1 * etaMin) ≤
        (cell_bounds.gA N1 N2 - 66 * u) * Y + 10 ^ 7 * etaMin := by
  have u0 := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  unfold cell_bounds.gA
  generalize etaMin = η at eta ⊢
  generalize u = v at u0 uu ⊢
  set s1 := Real.sqrt N1 with hs1
  set s2 := Real.sqrt N2 with hs2
  have e1 : s1 ^ 2 = N1 := Real.sq_sqrt (Nat.cast_nonneg _)
  have e2 : s2 ^ 2 = N2 := Real.sq_sqrt (Nat.cast_nonneg _)
  have n1 : (1 : ℝ) ≤ N1 := by exact_mod_cast h1
  have n2 : (1 : ℝ) ≤ N2 := by exact_mod_cast h2
  have n14 : (N1 : ℝ) ≤ 403 := by exact_mod_cast N14
  have n24 : (N2 : ℝ) ≤ 403 := by exact_mod_cast N24
  have j1 : 2 * (J1 : ℝ) + 1 ≤ N1 := by exact_mod_cast hJ1
  have j2 : 2 * (J2 : ℝ) + 1 ≤ N2 := by exact_mod_cast hJ2
  have a1 : 1 ≤ s1 := by rw [hs1]; exact Real.one_le_sqrt.2 n1
  have a2 : 1 ≤ s2 := by rw [hs2]; exact Real.one_le_sqrt.2 n2
  have b1 : s1 ≤ 21 := by nlinarith
  have b2 : s2 ≤ 21 := by nlinarith
  have r1 : Real.sqrt (2 * J2 + 2) ≤ s2 + 1 / 2 :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have r2 : Real.sqrt (2 * J2 + 1) ≤ s2 := by rw [hs2]; exact Real.sqrt_le_sqrt j2
  have r3 : Real.sqrt (2 * (2 * J1 + 1) * (J2 + 1)) ≤ 600 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    have a : 2 * (J1 : ℝ) + 1 ≤ 403 := j1.trans n14
    have b : (J2 : ℝ) + 1 ≤ 202 := by linarith
    have := mul_le_mul a b (by positivity) (by norm_num)
    nlinarith
  set β := (1002 : ℝ) / 1000 * N2 + 41 / 10 with hβ
  set α := (285 : ℝ) / 100 * N1 + 41 / 10 with hα
  have β0 : 0 ≤ β := by positivity
  have α0 : 0 ≤ α := by positivity
  have β1 : β ≤ 408 := by rw [hβ]; linarith
  have α1 : α ≤ 1153 := by rw [hα]; linarith
  set e := 4 * (N2 : ℝ) * η with he
  have e0 : 0 ≤ e := by positivity
  have e3 : e ≤ 1612 * η := by
    rw [he]; exact mul_le_mul_of_nonneg_right (by linarith) eta
  set b := β * v * Y + e with hb
  have bpos : 0 ≤ b := by positivity
  have main1 : (s2 + 1 / 2) * β ≤ 11 / 10 * s2 * (N2 + 8) := by
    rw [hβ, ← e2]
    nlinarith [mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (s2 - 6)), sq_nonneg (s2 - 5), sq_nonneg (s2 - 1),
      mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (s2 - 3))]
  have small : s2 * β * v ≤ 1 / 10 ^ 10 := by
    have a := mul_le_mul (mul_le_mul b2 β1 β0 (by norm_num)) uu u0 (by norm_num)
    exact a.trans (by norm_num)
  have main2 : α * s1 * (1 + 1 / 10 ^ 10) ≤ 11 / 10 * (4 * s1 * (N1 + 4)) := by
    have a : α * (1 + 1 / 10 ^ 10) ≤ 11 / 10 * (4 * (N1 + 4)) := by rw [hα]; nlinarith
    have := mul_le_mul_of_nonneg_right a (show 0 ≤ s1 by linarith)
    linarith
  have t1 : Real.sqrt (2 * J2 + 2) * b ≤ (s2 + 1 / 2) * b := mul_le_mul_of_nonneg_right r1 bpos
  have t2 : α * v * s1 * (Y + Real.sqrt (2 * J2 + 1) * b) ≤ α * v * s1 * (Y + s2 * b) := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg α0 u0) (by linarith))
    linarith [mul_le_mul_of_nonneg_right r2 bpos]
  have t3 : Real.sqrt (2 * (2 * J1 + 1) * (J2 + 1)) * (6 * N1 * η) ≤ 600 * (2418 * η) := by
    refine mul_le_mul r3 ?_ (mul_nonneg (by positivity) eta) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) eta
  clear_value s1 s2 β α e b
  have w1 : (s2 + 1 / 2) * b ≤ 11 / 10 * s2 * (N2 + 8) * (v * Y) + 22 * e := by
    have a := mul_le_mul_of_nonneg_right main1 (mul_nonneg u0 Y0)
    have c := mul_le_mul_of_nonneg_right (show s2 + 1 / 2 ≤ 22 by linarith) e0
    rw [hb]; linarith
  have w2 : α * v * s1 * (Y + s2 * b) ≤ 11 / 10 * (4 * s1 * (N1 + 4)) * (v * Y) + e := by
    have id : α * v * s1 * (Y + s2 * b) = α * s1 * (1 + s2 * β * v) * (v * Y) + (α * v * s1 * s2) * e := by
      rw [hb]; ring
    have a : α * s1 * (1 + s2 * β * v) ≤ α * s1 * (1 + 1 / 10 ^ 10) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg α0 (by linarith))
    have c := mul_le_mul_of_nonneg_right (a.trans main2) (mul_nonneg u0 Y0)
    have d : α * v * s1 * s2 ≤ 1 := by
      have := mul_le_mul (mul_le_mul (mul_le_mul α1 uu u0 (by norm_num)) b1 (by linarith) (by positivity)) b2
        (by linarith) (by positivity)
      exact this.trans (by norm_num)
    have f := mul_le_mul_of_nonneg_right d e0
    linarith
  have G : 11 / 10 * s2 * (N2 + 8) * (v * Y) + 11 / 10 * (4 * s1 * (N1 + 4)) * (v * Y) ≤
      (11 / 10 * v * (((N2 : ℝ) + 8) * s2 + (2 * (N1 : ℝ) + 8) * (2 * s1) + 60) - 66 * v) * Y := by
    exact le_of_eq (by ring)
  linarith

end cell_bounds

end adjoint.adjoint_defect
