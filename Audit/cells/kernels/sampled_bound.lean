import Audit.Common.Float
import Audit.Common.Prog
import Audit.Common.Assumptions
import Audit.Common.Ball
import NSOrbit.Proofs.Rnd233Main
import NSOrbit.Proofs.Rnd245Main

/-!
# `cells/kernels/sampled_bound.cu`: the largest values of a Fourier sum at sample points

Page: `sampled_bound.md`. `M` is the rounded arithmetic of the card; the kernel is compiled without merging products
and sums, so each operation of the text is one rounded operation. `eigen_range` (first pass only, a proposal),
`sampled_bound_launch` and `launch_shape` have no Lean; the grid of blocks of the launch is part of the definition
(glue, `Assumptions.md` N27).

`hermitian_positive` uses the old proofs RND-233 and RND-245. All proofs for `sampled_extremes` are new.

How the contract of `sampled_extremes` differs from the page:
* (K1): "`err` is finite" (`err` belongs to `sampled_bound`) is replaced by what the page draws from it for one point
  and component, `Moderate`.
* (K2), vector: the bound is stated for finite `U` (the value of `+inf` is 0 here). For the other shapes `U` (and `L`)
  are proved finite.
* Not needed and not assumed: `G >= 1`, `n >= 1`, `N1, N2 >= 1`, `N2 = 1` for a complex field, zeros in the result
  array.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace cells.kernels.sampled_bound

/-! ## `hermitian_positive` -/

/-- `hermitian_positive`, lines 23-43: the answer of the test for the Hermitian matrix with diagonal `d1, d2, d3` and
entries `e12, e13, e23` above it. The first two lines are `modulus_sq` (line 15) and `modulus_l1` (line 17).
The constants `5u` and `16u` are exact. -/
noncomputable irreducible_def hermitian_positive (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : ComplexF) :
    Prop :=
  let modulus_sq := fun z : ComplexF => M.add_rn (M.mul_rn z.1 z.1) (M.mul_rn z.2 z.2)
  let modulus_l1 := fun z : ComplexF => M.add_rn z.1.abs z.2.abs
  let m12 := modulus_sq e12
  let m13 := modulus_sq e13
  let m23 := modulus_sq e23
  let d12 := M.mul_rn d1 d2
  let minor2 := M.sub_rn d12 m12
  let triple := M.add_rn (M.mul_rn (M.sub_rn (M.mul_rn e12.1 e23.1) (M.mul_rn e12.2 e23.2)) e13.1)
    (M.mul_rn (M.add_rn (M.mul_rn e12.1 e23.2) (M.mul_rn e12.2 e23.1)) e13.2)
  let d123 := M.mul_rn d12 d3
  let w1 := M.mul_rn d1 m23
  let w2 := M.mul_rn d2 m13
  let w3 := M.mul_rn d3 m12
  let minor3 := M.sub_rn (M.sub_rn (M.sub_rn (M.add_rn d123 (M.add_rn triple triple)) w1) w2) w3
  let scale := M.add_rn (M.add_rn (M.add_rn (M.add_rn d123.abs
    (M.mul_rn (M.mul_rn (M.mul_rn float64Two (modulus_l1 e12)) (modulus_l1 e13)) (modulus_l1 e23))) w1.abs) w2.abs) w3.abs
  let two := (M.fma_rn (M.add_rn d12.abs m12) (lit M (5 * u)) (lit M (1 / 10 ^ 290))).lt minor2
  let three := (M.fma_rn scale (lit M (16 * u)) (lit M (1 / 10 ^ 290))).lt minor3
  float64Zero.lt d1 ∧ two ∧ three

private lemma lt_iff_old (a b : Float64Val) : a.lt b ↔ NSOrbit.Rnd3a.flt a b := by
  cases a <;> cases b <;> rfl

/-- The steps are those of the supporting definition. Only for proofs that use a supporting theorem. -/
theorem hermitian_positive_eq_old (M : ArithModel) (d1 d2 d3 : Float64Val) (e12 e13 e23 : ComplexF) :
    hermitian_positive M d1 d2 d3 e12 e13 e23 ↔ NSOrbit.Rnd3a.HermitianPositive M d1 d2 d3 e12 e13 e23 := by
  rw [hermitian_positive_def]
  simp only [lt_iff_old]
  rfl

/-- `x* H x` for the Hermitian matrix with diagonal `d1, d2, d3` and entries `e12, e13, e23` above it. -/
noncomputable def hermitianForm (d1 d2 d3 : ℝ) (e12 e13 e23 : ℂ) (x : Fin 3 → ℂ) : ℝ :=
  d1 * ‖x 0‖ ^ 2 + d2 * ‖x 1‖ ^ 2 + d3 * ‖x 2‖ ^ 2
    + 2 * (starRingEnd ℂ (x 0) * e12 * x 1 + starRingEnd ℂ (x 0) * e13 * x 2 + starRingEnd ℂ (x 1) * e23 * x 2).re

/-- `Y` of the page: the largest of `|d_i|` and `|e_ij|_1`. -/
noncomputable def entrySize (d1 d2 d3 : Float64Val) (e12 e13 e23 : ComplexF) : ℝ :=
  max (max (max |d1.val| |d2.val|) |d3.val|)
    (max (max (|e12.1.val| + |e12.2.val|) (|e13.1.val| + |e13.2.val|)) (|e23.1.val| + |e23.2.val|))

/-- **`hermitian_positive`.** Nothing is assumed about the nine numbers. If the answer is true: all nine are finite;
`d1 > 0` and `d1 d2 > |e12|^2`; and `x* H x ≥ -10^-32 Y |x|^2` for all `x`. If it is false, nothing is claimed. -/
theorem hermitian_positive.contract (M : ArithModel) {d1 d2 d3 : Float64Val} {e12 e13 e23 : ComplexF}
    (yes : hermitian_positive M d1 d2 d3 e12 e13 e23) :
    (d1.IsFin ∧ d2.IsFin ∧ d3.IsFin ∧ e12.IsFin ∧ e13.IsFin ∧ e23.IsFin) ∧
    (0 < d1.val ∧ ‖e12.val‖ ^ 2 < d1.val * d2.val) ∧
    ∀ x : Fin 3 → ℂ, -(entrySize d1 d2 d3 e12 e13 e23) * (∑ i, ‖x i‖ ^ 2) / 10 ^ 32 ≤
      hermitianForm d1.val d2.val d3.val e12.val e13.val e23.val x := by
  have old := (hermitian_positive_eq_old M d1 d2 d3 e12 e13 e23).1 yes
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rnd_245.2.2 M d1 d2 d3 e12 e13 e23 old
  have pos := rnd_245.1 M d1 d2 d3 e12 e13 e23 h1 h2 h3 h4 h5 h6 old.1 old.2.1
  have form := rnd_233 M d1 d2 d3 e12 e13 e23 h1 h2 h3 h4 h5 h6 old
  refine ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨?_, ?_⟩, fun x => form x⟩
  · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h1
    exact old.1
  · have h : 0 < d1.val * d2.val - ‖e12.val‖ ^ 2 := pos.2.2.2.2.2.1
    linarith

/-! ### Small facts about rounded numbers -/

private lemma ten_pow_le : (10 : ℝ) ^ 306 ≤ 2 ^ 1023 := by
  have h : ((10 : ℝ) ^ 3) ^ 102 ≤ ((2 : ℝ) ^ 10) ^ 102 := pow_le_pow_left₀ (by norm_num) (by norm_num) 102
  rw [← pow_mul, ← pow_mul] at h
  exact h.trans (pow_le_pow_right₀ one_le_two (by norm_num))

private lemma le_omega {x : ℝ} (h : x ≤ 10 ^ 306) : x ≤ omegaMax :=
  le_omegaMax_of_le_two_zpow (h.trans (ten_pow_le.trans (le_of_eq (zpow_natCast 2 1023).symm)))

private lemma abs_rn_le (M : ArithModel) (x : ℝ) : |M.rn x| ≤ (1 + u) * |x| + etaMin / 2 := by
  have h := abs_rn_sub_le M x
  have t := abs_sub_abs_le_abs_sub (M.rn x) x
  linarith

private lemma pow_u_le {n : ℕ} (hn : (n : ℝ) * u ≤ 1) : (1 + u) ^ n ≤ 1 + n * u + (n : ℝ) ^ 2 * u ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u0 := u_nonneg
    have hn' : (n : ℝ) * u ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) u0) hn
    have h := mul_le_mul_of_nonneg_right (ih hn') (by linarith : (0 : ℝ) ≤ 1 + u)
    rw [pow_succ]
    refine h.trans ?_
    have key : (n : ℝ) ^ 2 * u ^ 3 ≤ ((n : ℝ) + 1) * u ^ 2 := by
      have : (n : ℝ) ^ 2 * u ^ 3 = ((n : ℝ) * u) * ((n : ℝ) * u ^ 2) := by ring
      rw [this]
      refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_
      nlinarith [sq_nonneg u]
    push_cast
    nlinarith

/-- `(1+u)^n - 1 ≤ n u (1 + 2^-31)` for `n ≤ 2^21`. -/
private lemma pow_u_sub_one {n : ℕ} (hn : n ≤ 2 ^ 21) : (1 + u) ^ n - 1 ≤ n * u * (1 + 1 / 2 ^ 31) := by
  have u0 := u_nonneg
  have h1 : (n : ℝ) * u ≤ 1 / 2 ^ 32 := by
    have : (n : ℝ) ≤ 2 ^ 21 := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_right this u0).trans ?_
    norm_num [u]
  have h2 := pow_u_le (h1.trans (by norm_num))
  have h3 : (n : ℝ) ^ 2 * u ^ 2 ≤ n * u * (1 / 2 ^ 32) := by
    have : (n : ℝ) ^ 2 * u ^ 2 = (n * u) * (n * u) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (0 : ℝ) ≤ n * u := by positivity
  nlinarith

/-! ### A chain of fused operations -/

private noncomputable def fmaFold (M : ArithModel) (ts : List (Float64Val × Float64Val)) (acc : Float64Val) :
    Float64Val :=
  ts.foldl (fun g p => M.fma_rn p.1 p.2 g) acc

/-- A chain of fused operations whose terms are moderate stays finite; its error. -/
private lemma fmaFold_bound (M : ArithModel) : ∀ (ts : List (Float64Val × Float64Val)) (acc : Float64Val),
    acc.IsFin → (∀ p ∈ ts, p.1.IsFin ∧ p.2.IsFin) →
    (1 + u) ^ ts.length * (|acc.val| + (ts.map fun p => |p.1.val * p.2.val|).sum + ts.length * etaMin) ≤ 10 ^ 306 →
    (fmaFold M ts acc).IsFin ∧
    |(fmaFold M ts acc).val - (acc.val + (ts.map fun p => p.1.val * p.2.val).sum)| ≤
      ((1 + u) ^ ts.length - 1) * (|acc.val| + (ts.map fun p => |p.1.val * p.2.val|).sum)
        + ts.length * etaMin * (1 + u) ^ ts.length := by
  intro ts
  induction ts with
  | nil => intro acc h _ _; simpa [fmaFold] using h
  | cons p ts ih =>
    intro acc hacc hts hsize
    have u0 := u_nonneg
    have e0 := etaMin_nonneg
    obtain ⟨hp1, hp2⟩ := hts p List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one] at hsize ⊢
    set n := ts.length with hn
    set A := (ts.map fun p => |p.1.val * p.2.val|).sum with hA
    set S := (ts.map fun p => p.1.val * p.2.val).sum with hS
    have A0 : 0 ≤ A := List.sum_nonneg (by
      intro x hx; obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
    set P : ℝ := (1 + u) ^ n with hP
    have P1 : 1 ≤ P := one_le_pow₀ (by linarith)
    set ab := p.1.val * p.2.val with hab
    set c := acc.val with hc
    have Y0 : 0 ≤ |ab| + |c| := by positivity
    have pow1 : (1 + u) ^ (n + 1) = P * (1 + u) := by rw [pow_succ]
    rw [pow1] at hsize ⊢
    have exact_le : |ab + c| ≤ |ab| + |c| := abs_add_le _ _
    have rnd := abs_rn_le M (ab + c)
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have small : |M.rn (ab + c)| ≤ (1 + u) * (|ab| + |c|) + etaMin / 2 :=
      rnd.trans (by nlinarith)
    have total : (1 + u) * (|ab| + |c|) + etaMin / 2 + A + n * etaMin ≤
        (1 + u) * (|c| + (|ab| + A) + (n + 1) * etaMin) := by
      nlinarith [mul_nonneg u0 A0, mul_nonneg u0 (mul_nonneg n0 e0), mul_nonneg u0 e0]
    have total' : P * ((1 + u) * (|ab| + |c|) + etaMin / 2 + A + n * etaMin) ≤
        P * (1 + u) * (|c| + (|ab| + A) + (n + 1) * etaMin) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left total (by linarith)
    have T0 : 0 ≤ (1 + u) * (|ab| + |c|) + etaMin / 2 + A + n * etaMin := by
      have := mul_nonneg n0 e0
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) Y0
      linarith
    have fin : (M.fma_rn p.1 p.2 acc).IsFin ∧ (M.fma_rn p.1 p.2 acc).val = M.rn (ab + c) := by
      rw [fma_rn_finite M hp1 hp2 hacc]
      have h : (roundRNVal M.rn M.rn_mem (ab + c)).IsFin := by
        refine (roundRNVal_isFin_iff M).2 (le_omega ?_)
        have h1 : |M.rn (ab + c)| ≤ (1 + u) * (|ab| + |c|) + etaMin / 2 + A + n * etaMin := by
          have := mul_nonneg n0 e0
          linarith
        have h2 : (1 + u) * (|ab| + |c|) + etaMin / 2 + A + n * etaMin ≤
            P * ((1 + u) * (|ab| + |c|) + etaMin / 2 + A + n * etaMin) := le_mul_of_one_le_left T0 P1
        exact h1.trans (h2.trans (total'.trans hsize))
      exact ⟨h, roundRNVal_val M h⟩
    have acc' : |(M.fma_rn p.1 p.2 acc).val| ≤ (1 + u) * (|ab| + |c|) + etaMin / 2 := by rw [fin.2]; exact small
    have step : |(M.fma_rn p.1 p.2 acc).val - (ab + c)| ≤ u * (|ab| + |c|) + etaMin / 2 := by
      rw [fin.2]
      exact (abs_rn_sub_le M _).trans (by nlinarith)
    have rest := ih (M.fma_rn p.1 p.2 acc) fin.1 (fun q hq => hts q (List.mem_cons_of_mem _ hq))
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith : (0 : ℝ) ≤ P)) (total'.trans hsize))
    refine ⟨rest.1, ?_⟩
    have hfold : fmaFold M (p :: ts) acc = fmaFold M ts (M.fma_rn p.1 p.2 acc) := rfl
    rw [hfold]
    set r := fmaFold M ts (M.fma_rn p.1 p.2 acc) with hr
    set a' := (M.fma_rn p.1 p.2 acc).val with ha'
    have tri : |r.val - (c + (ab + S))| ≤ |r.val - (a' + S)| + |a' - (ab + c)| := by
      have : r.val - (c + (ab + S)) = (r.val - (a' + S)) + (a' - (ab + c)) := by ring
      rw [this]; exact abs_add_le _ _
    have m1 : (P - 1) * (|a'| + A) ≤ (P - 1) * ((1 + u) * (|ab| + |c|) + etaMin / 2 + A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine tri.trans ((add_le_add rest.2 step).trans ?_)
    have e1 : (P - 1) * (etaMin / 2) + etaMin / 2 + n * etaMin * P ≤ (n + 1) * etaMin * (P * (1 + u)) := by
      have h1 : (n + 1) * etaMin * P ≤ (n + 1) * etaMin * (P * (1 + u)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) (by linarith)) (by positivity)
      nlinarith [mul_nonneg e0 (by linarith : (0 : ℝ) ≤ P)]
    have e2 : (P - 1) * A ≤ (P * (1 + u) - 1) * A :=
      mul_le_mul_of_nonneg_right (by nlinarith) A0
    have key : (P - 1) * ((1 + u) * (|ab| + |c|) + etaMin / 2 + A) + u * (|ab| + |c|) =
        (P * (1 + u) - 1) * (|ab| + |c|) + (P - 1) * (etaMin / 2) + (P - 1) * A := by ring
    have goal_eq : (P * (1 + u) - 1) * (|c| + (|ab| + A)) =
        (P * (1 + u) - 1) * (|ab| + |c|) + (P * (1 + u) - 1) * A := by ring
    rw [goal_eq]
    linarith

/-- The same for `n ≤ 2^21` operations from 0, in the form used below. -/
private lemma fmaFold_zero (M : ArithModel) (ts : List (Float64Val × Float64Val)) {B : ℝ}
    (fin : ∀ p ∈ ts, p.1.IsFin ∧ p.2.IsFin) (len : ts.length ≤ 2 ^ 21)
    (size : (ts.map fun p => |p.1.val * p.2.val|).sum ≤ B) (hB : B ≤ 10 ^ 300) :
    (fmaFold M ts float64Zero).IsFin ∧
    |(fmaFold M ts float64Zero).val - (ts.map fun p => p.1.val * p.2.val).sum| ≤
      ts.length * u * (1 + 1 / 2 ^ 31) * B + 2 * ts.length * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  set n := ts.length with hn
  set A := (ts.map fun p => |p.1.val * p.2.val|).sum with hA
  have A0 : 0 ≤ A := List.sum_nonneg (by
    intro x hx; obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _)
  have n' : (n : ℝ) ≤ 2 ^ 21 := by exact_mod_cast len
  have p1 := pow_u_sub_one len
  have p2 : (1 + u) ^ n ≤ 2 := by
    have : (n : ℝ) * u * (1 + 1 / 2 ^ 31) ≤ 1 := by
      have h : (n : ℝ) * u ≤ 2 ^ 21 * u := mul_le_mul_of_nonneg_right n' u0
      have : (n : ℝ) * u * (1 + 1 / 2 ^ 31) ≤ 2 ^ 21 * u * (1 + 1 / 2 ^ 31) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      exact this.trans (by norm_num [u])
    linarith
  have P0 : (0 : ℝ) ≤ (1 + u) ^ n := by positivity
  have tiny : (n : ℝ) * etaMin ≤ 1 := by
    have h : (n : ℝ) * etaMin ≤ 2 ^ 21 * etaMin := mul_le_mul_of_nonneg_right n' e0
    have e : etaMin ≤ 2 ^ (-21 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans (by norm_num))
  have z : float64Zero.val = 0 := rfl
  have h := fmaFold_bound M ts float64Zero trivial fin (by
    rw [z, abs_zero, zero_add]
    have : (1 + u) ^ n * (A + n * etaMin) ≤ 2 * (10 ^ 300 + 1) :=
      mul_le_mul p2 (add_le_add (size.trans hB) tiny) (by positivity) (by norm_num)
    refine this.trans ?_
    have one : (1 : ℝ) ≤ 10 ^ 300 := one_le_pow₀ (by norm_num)
    rw [show (10 : ℝ) ^ 306 = 10 ^ 300 * 10 ^ 6 by rw [← pow_add]]
    generalize (10 : ℝ) ^ 300 = K at one ⊢
    norm_num
    linarith)
  rw [z, abs_zero, zero_add, zero_add] at h
  refine ⟨h.1, h.2.trans (add_le_add ?_ ?_)⟩
  · exact mul_le_mul p1 size A0 (by positivity)
  · have : (n : ℝ) * etaMin * (1 + u) ^ n ≤ (n : ℝ) * etaMin * 2 := mul_le_mul_of_nonneg_left p2 (by positivity)
    linarith

/-! ### The two sums of the kernel -/

private lemma cauchy_pair (z w : ℂ) : |z.re * w.re| + |z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have h : (|z.re| * |w.re| + |z.im| * |w.im|) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg (|z.re| * |w.im| - |z.im| * |w.re|), sq_abs z.re, sq_abs z.im, sq_abs w.re, sq_abs w.im]
  rw [abs_mul, abs_mul]
  exact le_of_sq_le_sq h (by positivity)

private lemma cauchy_cross (z w : ℂ) : |z.im * w.re| + |z.re * w.im| ≤ ‖z‖ * ‖w‖ := by
  have h : (|z.im| * |w.re| + |z.re| * |w.im|) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply]
    nlinarith [sq_nonneg (|z.im| * |w.im| - |z.re| * |w.re|), sq_abs z.re, sq_abs z.im, sq_abs w.re, sq_abs w.im]
  rw [abs_mul, abs_mul]
  exact le_of_sq_le_sq h (by positivity)

/-- The two fused operations of the real part for one term `(z, w)` (lines 99, 121). -/
private def reOps (t : ComplexF × ComplexF) : List (Float64Val × Float64Val) := [(t.1.1, t.2.1), (t.1.2.neg, t.2.2)]

/-- The two fused operations of the imaginary part (line 100). -/
private def imOps (t : ComplexF × ComplexF) : List (Float64Val × Float64Val) := [(t.1.1, t.2.2), (t.1.2, t.2.1)].reverse

private lemma ops_facts : ∀ ts : List (ComplexF × ComplexF), (∀ t ∈ ts, t.1.IsFin ∧ t.2.IsFin) →
    ((ts.flatMap reOps).length = 2 * ts.length ∧ (ts.flatMap imOps).length = 2 * ts.length) ∧
    (∀ p ∈ ts.flatMap reOps, p.1.IsFin ∧ p.2.IsFin) ∧ (∀ p ∈ ts.flatMap imOps, p.1.IsFin ∧ p.2.IsFin) ∧
    ((ts.flatMap reOps).map fun p => p.1.val * p.2.val).sum = (ts.map fun t : ComplexF × ComplexF => t.1.val * t.2.val).sum.re ∧
    ((ts.flatMap imOps).map fun p => p.1.val * p.2.val).sum = (ts.map fun t : ComplexF × ComplexF => t.1.val * t.2.val).sum.im ∧
    ((ts.flatMap reOps).map fun p => |p.1.val * p.2.val|).sum ≤ (ts.map fun t : ComplexF × ComplexF => ‖t.1.val‖ * ‖t.2.val‖).sum ∧
    ((ts.flatMap imOps).map fun p => |p.1.val * p.2.val|).sum ≤ (ts.map fun t : ComplexF × ComplexF => ‖t.1.val‖ * ‖t.2.val‖).sum := by
  intro ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro h
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := h t List.mem_cons_self
    obtain ⟨⟨l1, l2⟩, f1, f2, s1, s2, b1, b2⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [reOps, List.flatMap_cons] at l1 ⊢; omega
    · simp [imOps, List.flatMap_cons] at l2 ⊢; omega
    · intro p hp
      rw [List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [reOps, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨a, c⟩
        · exact ⟨isFin_neg_iff.2 b, d⟩
      · exact f1 p hp
    · intro p hp
      rw [List.flatMap_cons, List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [imOps, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨b, c⟩
        · exact ⟨a, d⟩
      · exact f2 p hp
    · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Complex.add_re, s1]
      simp [reOps, val_neg, ComplexF.val, Complex.mul_re]; ring
    · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, Complex.add_im, s2]
      simp [imOps, ComplexF.val, Complex.mul_im]; ring
    · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      refine add_le_add ?_ b1
      simpa [reOps, val_neg, ComplexF.val, neg_mul, abs_neg] using cauchy_pair t.1.val t.2.val
    · simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      refine add_le_add ?_ b2
      simpa [imOps, ComplexF.val] using cauchy_cross t.1.val t.2.val

/-- One pass of the loop over the harmonics (lines 97-100): `v` the value, `w` the entry of the table. -/
private noncomputable def innerStep (M : ArithModel) (acc : ComplexF) (t : ComplexF × ComplexF) : ComplexF :=
  (M.fma_rn t.1.2.neg t.2.2 (M.fma_rn t.1.1 t.2.1 acc.1), M.fma_rn t.1.1 t.2.2 (M.fma_rn t.1.2 t.2.1 acc.2))

private lemma inner_ops (M : ArithModel) : ∀ (ts : List (ComplexF × ComplexF)) (acc : ComplexF),
    ts.foldl (innerStep M) acc = (fmaFold M (ts.flatMap reOps) acc.1, fmaFold M (ts.flatMap imOps) acc.2) := by
  intro ts
  induction ts with
  | nil => intro acc; rfl
  | cons t ts ih => intro acc; rw [List.foldl_cons, ih]; rfl

private lemma outer_ops (M : ArithModel) : ∀ (ts : List (ComplexF × ComplexF)) (acc : Float64Val),
    ts.foldl (fun g t => M.fma_rn t.1.2.neg t.2.2 (M.fma_rn t.1.1 t.2.1 g)) acc = fmaFold M (ts.flatMap reOps) acc := by
  intro ts
  induction ts with
  | nil => intro acc; rfl
  | cons t ts ih => intro acc; rw [List.foldl_cons, ih]; rfl

/-! ## The kernel `sampled_extremes` -/

/-- The template number `SHAPE`: vector (0), matrix (1), symmetric matrix (2). -/
inductive Shape
  | vector
  | matrix
  | symmetric

/-- `NC`: the number of components. -/
def Shape.nc : Shape → ℕ
  | .vector => 3
  | _ => 9

/-- The template numbers, the arguments and the grid of one launch of `sampled_extremes`. An array is the map from a
place to the number there. `n_points` is `gridDim.x`; `gridDim.y` is `⌈N1/16⌉` (glue, `sampled_bound_launch`, lines
197-218, `Assumptions.md` N27). `mode`: 0 the first pass, 1 the second. -/
structure Arguments where
  shape : Shape
  complex : Bool
  V : ℕ → ComplexF
  roots1 : ℕ → ComplexF
  roots2 : ℕ → ComplexF
  group_start : ℕ → ℕ
  n_harm : ℕ
  n_groups : ℕ
  N1 : ℕ
  N2 : ℕ
  mode : ℕ
  upper : Float64Val
  lower : Float64Val
  n_points : ℕ

namespace sampled_extremes

variable (M : ArithModel) (A : Arguments)

/-- `slots`, line 82. -/
def slots : ℕ := A.n_groups * A.shape.nc

/-- The numbers that thread `k` takes in one of the two loops: `k`, `k + 128`, ... below `bound`. -/
def turns (k bound : ℕ) : List ℕ := (List.range bound).filter fun t => t % 128 = k

/-- Lines 95-101: the sum over the harmonics of group `j`, at point `x`, angle `a` (counted from 0), component `c`. -/
noncomputable def groupSum (x a j c : ℕ) : ComplexF :=
  ((List.range' (A.group_start j) (A.group_start (j + 1) - A.group_start j)).map fun n =>
      (A.V (x * A.n_harm * A.shape.nc + (n * A.shape.nc + c)), A.roots1 (n * A.N1 + a))).foldl
    (innerStep M) (float64Zero, float64Zero)

/-- Lines 89-103: what thread `k` writes into the shared array: the place and the number. -/
noncomputable def firstLoop (x a0 n_angles k : ℕ) : List (ℕ × ComplexF) :=
  (turns k (16 * slots A)).filterMap fun t =>
    let a := t % 16
    let slot := t / 16
    let j := slot / A.shape.nc
    let c := slot - j * A.shape.nc
    if a < n_angles then some (a * slots A + slot, groupSum M A x (a0 + a) j c) else none

/-- Line 104, `Assumptions.md` section 3: after the barrier a place that some thread wrote holds one of the numbers
written there; nothing is known about the other places. -/
def afterBarrier (writes : ℕ → List (ℕ × ComplexF)) : Prog (ℕ → ComplexF) :=
  Prog.any fun P => ∀ p, (∃ k < 128, ∃ v, (p, v) ∈ writes k) → ∃ k < 128, (p, P p) ∈ writes k

/-- Lines 109-124: the pair `(g[c], gi[c])` from the sums `S` of one angle `a`, for the angle `b`. -/
noncomputable def sample (S : ℕ → ComplexF) (b c : ℕ) : ComplexF :=
  if A.complex then S c
  else (((List.range A.n_groups).map fun j => (S (j * A.shape.nc + c), A.roots2 (j * A.N2 + b))).foldl
    (fun g t => M.fma_rn t.1.2.neg t.2.2 (M.fma_rn t.1.1 t.2.1 g)) float64Zero, float64Zero)

/-- Lines 146-153: the entry `(r, s)` of `g* g`; the matrix entry `(row, col)` is the component `3 row + col`. -/
noncomputable def gramEntry (g : ℕ → ComplexF) (r s : ℕ) : ComplexF :=
  [0, 3, 6].foldl (fun acc row =>
    let re := M.add_rn acc.1 (M.mul_rn (g (row + r)).1 (g (row + s)).1)
    if A.complex then
      (M.add_rn re (M.mul_rn (g (row + r)).2 (g (row + s)).2),
       M.add_rn acc.2 (M.sub_rn (M.mul_rn (g (row + r)).1 (g (row + s)).2) (M.mul_rn (g (row + r)).2 (g (row + s)).1)))
    else (re, acc.2)) (float64Zero, float64Zero)

/-- Lines 128-129: the rounded sum of the squares of a vector. -/
noncomputable def squareSum (g : ℕ → ComplexF) : Float64Val :=
  [0, 1, 2].foldl (fun hi c => M.add_rn hi (M.add_rn (M.mul_rn (g c).1 (g c).1) (M.mul_rn (g c).2 (g c).2))) float64Zero

/-- Lines 126-161 for `mode = 1`: the test of one sample `g`. -/
noncomputable def test (g : ℕ → ComplexF) : Prop :=
  match A.shape with
  | .vector => (squareSum M g).lt (M.mul_rn A.upper A.upper)
  | .symmetric =>
      hermitian_positive M (M.sub_rn (g 0).1 A.lower) (M.sub_rn (g 4).1 A.lower) (M.sub_rn (g 8).1 A.lower)
        ((g 1).1, float64Zero) ((g 2).1, float64Zero) ((g 5).1, float64Zero) ∧
      hermitian_positive M (M.sub_rn A.upper (g 0).1) (M.sub_rn A.upper (g 4).1) (M.sub_rn A.upper (g 8).1)
        ((g 1).1.neg, float64Zero) ((g 2).1.neg, float64Zero) ((g 5).1.neg, float64Zero)
  | .matrix =>
      let G := fun r s => ((gramEntry M A g r s).1.neg, (gramEntry M A g r s).2.neg)
      let uu := M.mul_rn A.upper A.upper
      hermitian_positive M (M.add_rn uu (G 0 0).1) (M.add_rn uu (G 1 1).1) (M.add_rn uu (G 2 2).1)
        (G 0 1) (G 0 2) (G 1 2)

/-- Lines 106-169: thread `k` of the block with first angle `a0` keeps `holds`. -/
noncomputable def holds (P : ℕ → ComplexF) (n_angles k : ℕ) : Prop :=
  ∀ t ∈ turns k (n_angles * A.N2),
    let a := t / A.N2
    let b := t - a * A.N2
    test M A (sample M A (fun s => P (a * slots A + s)) b)

/-- `gridDim.y`, line 202. -/
def blocksY : ℕ := (A.N1 + 15) / 16

end sampled_extremes

open sampled_extremes in
open Classical in
/-- `sampled_extremes`, lines 66-183, all blocks of one launch; `out` is the result array before the call.
Mode 1: the shared array of each block is filled (first loop), each thread tests its samples (second loop), and a
thread with a failed test writes 1 into place 0. That several threads may write the same 1 there is
`Assumptions.md` section 8, L17 (open on the page).
Mode 0 writes only proposals (with `eigen_range`, no Lean): nothing is said about the array. -/
noncomputable irreducible_def sampled_extremes (M : ArithModel) (A : Arguments) (out : ℕ → Float64Val) :
    Prog (ℕ → Float64Val) := do
  let P ← Prog.each fun block : Fin A.n_points × Fin (blocksY A) =>
    afterBarrier (firstLoop M A block.1.val (16 * block.2.val) (min 16 (A.N1 - 16 * block.2.val)))
  if A.mode = 1 then
    pure (if ∃ block : Fin A.n_points × Fin (blocksY A), ∃ k < 128,
        ¬ holds M A (P block) (min 16 (A.N1 - 16 * block.2.val)) k
      then Function.update out 0 (lit M 1) else out)
  else Prog.any fun _ => True

namespace sampled_extremes

variable (M : ArithModel) (A : Arguments)

/-- The number `(g[c], gi[c])` that the kernel computes at the sample `(x, a, b)`. -/
noncomputable def value (x a b c : ℕ) : ComplexF :=
  sample M A (fun s => groupSum M A x a (s / A.shape.nc) (s % A.shape.nc)) b c

private lemma nc_pos : 0 < A.shape.nc := by cases A.shape <;> decide

private lemma mem_turns {k bound t : ℕ} : t ∈ turns k bound ↔ t < bound ∧ t % 128 = k := by
  simp [turns]

/-- A result of a shared array that the first loop has filled. -/
private lemma shared_value {x a0 n_angles : ℕ} (na : n_angles ≤ 16) {P : ℕ → ComplexF}
    (hP : P ∈ afterBarrier (firstLoop M A x a0 n_angles)) {a s : ℕ} (ha : a < n_angles) (hs : s < slots A) :
    P (a * slots A + s) = groupSum M A x (a0 + a) (s / A.shape.nc) (s % A.shape.nc) := by
  have a16 : a < 16 := lt_of_lt_of_le ha na
  -- every write to this place has this number
  have only : ∀ k v, (a * slots A + s, v) ∈ firstLoop M A x a0 n_angles k →
      v = groupSum M A x (a0 + a) (s / A.shape.nc) (s % A.shape.nc) := by
    intro k v hv
    obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hv
    dsimp only at e
    split_ifs at e with h
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨place, rfl⟩ := e
    have tlt := (mem_turns.1 ht).1
    have slotlt : t / 16 < slots A := by omega
    have e1 : t % 16 = a ∧ t / 16 = s := by
      have d := congrArg (· / slots A) place
      have m := congrArg (· % slots A) place
      have S0 : 0 < slots A := lt_of_le_of_lt (Nat.zero_le _) hs
      simp only [Nat.mul_comm _ (slots A), Nat.mul_add_div S0, Nat.mul_add_mod] at d m
      rw [Nat.div_eq_of_lt slotlt, Nat.div_eq_of_lt hs] at d
      rw [Nat.mod_eq_of_lt slotlt, Nat.mod_eq_of_lt hs] at m
      exact ⟨by omega, m⟩
    rw [e1.1, e1.2]
    congr 1
    rw [Nat.mod_eq_sub_div_mul]
  -- one thread writes it
  have written : (a * slots A + s, groupSum M A x (a0 + a) (s / A.shape.nc) (s % A.shape.nc)) ∈
      firstLoop M A x a0 n_angles ((s * 16 + a) % 128) := by
    refine List.mem_filterMap.2 ⟨s * 16 + a, mem_turns.2 ⟨by omega, rfl⟩, ?_⟩
    have m : (s * 16 + a) % 16 = a := by omega
    have d : (s * 16 + a) / 16 = s := by omega
    dsimp only
    rw [m, d, if_pos ha, Nat.mod_eq_sub_div_mul]
  obtain ⟨k, -, hk⟩ := hP (a * slots A + s) ⟨_, Nat.mod_lt _ (by norm_num), _, written⟩
  exact only k _ hk

/-- `test` looks only at the components below `NC`. -/
private lemma test_congr {g h : ℕ → ComplexF} (e : ∀ c < A.shape.nc, g c = h c) : test M A g ↔ test M A h := by
  unfold test
  cases hs : A.shape with
  | vector =>
    rw [hs] at e
    have : squareSum M g = squareSum M h := by
      simp only [squareSum, List.foldl_cons, List.foldl_nil, e 0 (by decide), e 1 (by decide), e 2 (by decide)]
    simp only [this]
  | symmetric =>
    rw [hs] at e
    simp only [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 4 (by decide), e 5 (by decide), e 8 (by decide)]
  | matrix =>
    rw [hs] at e
    have G : ∀ r < 3, ∀ s < 3, gramEntry M A g r s = gramEntry M A h r s := by
      intro r hr s hs'
      have h9 : Shape.matrix.nc = 9 := rfl
      simp only [gramEntry, List.foldl_cons, List.foldl_nil]
      rw [e (0 + r) (by omega), e (0 + s) (by omega), e (3 + r) (by omega), e (3 + s) (by omega),
        e (6 + r) (by omega), e (6 + s) (by omega)]
    simp only [G 0 (by norm_num) 0 (by norm_num), G 1 (by norm_num) 1 (by norm_num), G 2 (by norm_num) 2 (by norm_num),
      G 0 (by norm_num) 1 (by norm_num), G 0 (by norm_num) 2 (by norm_num), G 1 (by norm_num) 2 (by norm_num)]

/-- With the shared array of the block, a sample of the second loop is `value`. -/
private lemma sample_shared {x a0 n_angles : ℕ} (na : n_angles ≤ 16) {P : ℕ → ComplexF}
    (hP : P ∈ afterBarrier (firstLoop M A x a0 n_angles)) (one : A.complex = true → A.n_groups = 1)
    {a b c : ℕ} (ha : a < n_angles) (hc : c < A.shape.nc) :
    sample M A (fun s => P (a * slots A + s)) b c = value M A x (a0 + a) b c := by
  have S : ∀ s < slots A, P (a * slots A + s) = groupSum M A x (a0 + a) (s / A.shape.nc) (s % A.shape.nc) :=
    fun s hs => shared_value M A na hP ha hs
  unfold value sample
  split_ifs with h
  · exact S c (by unfold slots; rw [one h]; omega)
  · congr 1
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 hj
    have : j * A.shape.nc + c < slots A := by
      unfold slots
      calc j * A.shape.nc + c < (j + 1) * A.shape.nc := by rw [add_mul, one_mul]; omega
        _ ≤ A.n_groups * A.shape.nc := Nat.mul_le_mul_right _ hj'
    dsimp only
    rw [S _ this]

/-- The test of the sample `(x, a, b)`. -/
noncomputable def passes (x a b : ℕ) : Prop := test M A (value M A x a b)

/-- Every sample passes. -/
def allPass : Prop := ∀ x < A.n_points, ∀ a < A.N1, ∀ b < A.N2, passes M A x a b

/-- **Coverage** (the two loops, the grid): the threads keep `holds` if and only if every sample passes. -/
private lemma holds_iff_allPass (one : A.complex = true → A.n_groups = 1)
    {P : Fin A.n_points × Fin (blocksY A) → ℕ → ComplexF}
    (hP : ∀ block : Fin A.n_points × Fin (blocksY A),
      P block ∈ afterBarrier (firstLoop M A block.1.val (16 * block.2.val) (min 16 (A.N1 - 16 * block.2.val)))) :
    (¬ ∃ block : Fin A.n_points × Fin (blocksY A), ∃ k < 128,
        ¬ holds M A (P block) (min 16 (A.N1 - 16 * block.2.val)) k) ↔ allPass M A := by
  constructor
  · intro h x hx a ha b hb
    have N2 : 0 < A.N2 := lt_of_le_of_lt (Nat.zero_le _) hb
    have hy : a / 16 < blocksY A := by unfold blocksY; omega
    set block : Fin A.n_points × Fin (blocksY A) := (⟨x, hx⟩, ⟨a / 16, hy⟩) with hblock
    set na := min 16 (A.N1 - 16 * (a / 16)) with hna
    have ha' : a % 16 < na := by omega
    set t := (a % 16) * A.N2 + b with ht
    have tlt : t < na * A.N2 := by
      calc t < (a % 16 + 1) * A.N2 := by rw [add_mul, one_mul]; omega
        _ ≤ na * A.N2 := Nat.mul_le_mul_right _ ha'
    have H : holds M A (P block) na (t % 128) := by
      by_contra hne
      exact h ⟨block, t % 128, Nat.mod_lt _ (by norm_num), hne⟩
    have T := H t (mem_turns.2 ⟨tlt, rfl⟩)
    have td : t / A.N2 = a % 16 := by
      rw [ht, Nat.mul_comm, Nat.mul_add_div N2, Nat.div_eq_of_lt hb, Nat.add_zero]
    have tm : t - a % 16 * A.N2 = b := by omega
    dsimp only at T
    rw [td, tm] at T
    refine (test_congr M A fun c hc => ?_).1 T
    have := sample_shared M A (min_le_left _ _) (hP block) one (b := b) ha' hc
    rw [this]
    have : 16 * (a / 16) + a % 16 = a := by omega
    simp only [hblock, this]
  · rintro h ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, k, -, hne⟩
    refine hne fun t ht => ?_
    have tlt := (mem_turns.1 ht).1
    set na := min 16 (A.N1 - 16 * y) with hna
    have N2 : 0 < A.N2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at tlt; omega
    have ha' : t / A.N2 < na := (Nat.div_lt_iff_lt_mul N2).2 tlt
    have hb : t - t / A.N2 * A.N2 < A.N2 := by
      rw [← Nat.mod_eq_sub_div_mul]; exact Nat.mod_lt _ N2
    have inside : t / A.N2 < A.N1 - 16 * y := lt_of_lt_of_le ha' (min_le_right _ _)
    have place : 16 * y + t / A.N2 < A.N1 := by
      generalize t / A.N2 = q at inside ⊢
      omega
    have S := h x hx (16 * y + t / A.N2) place _ hb
    dsimp only
    refine (test_congr M A fun c hc => ?_).2 S
    exact sample_shared M A (min_le_left _ _) (hP (⟨x, hx⟩, ⟨y, hy⟩)) one ha' hc

/-- A call has a result. -/
theorem exists_result (out : ℕ → Float64Val) : ∃ r, r ∈ sampled_extremes M A out := by
  classical
  rw [sampled_extremes_def]
  refine Prog.exists_bind (Prog.exists_each fun block => ?_) fun P _ => ?_
  · set w := firstLoop M A block.1.val (16 * block.2.val) (min 16 (A.N1 - 16 * block.2.val)) with hw
    refine ⟨fun p => if h : ∃ k < 128, ∃ v, (p, v) ∈ w k then h.choose_spec.2.choose
      else (float64Zero, float64Zero), fun p hp => ?_⟩
    refine ⟨hp.choose, hp.choose_spec.1, ?_⟩
    simp only [dif_pos hp]
    exact hp.choose_spec.2.choose_spec
  · split_ifs
    all_goals first
      | exact Prog.exists_pure _
      | exact ⟨out, trivial⟩

/-- What the second pass writes. -/
private lemma result_eq (one : A.complex = true → A.n_groups = 1) (mode : A.mode = 1) {out out' : ℕ → Float64Val}
    (ran : out' ∈ sampled_extremes M A out) :
    (allPass M A → out' = out) ∧ (¬ allPass M A → out' = Function.update out 0 (lit M 1)) := by
  classical
  rw [sampled_extremes_def] at ran
  obtain ⟨P, hP, ran⟩ := Prog.mem_bind.1 ran
  rw [if_pos mode, Prog.mem_pure] at ran
  have cover := holds_iff_allPass M A one (Prog.mem_each.1 hP)
  constructor
  · intro h
    rw [ran, if_neg (cover.2 h)]
  · intro h
    rw [ran, if_pos (not_not.1 fun hn => h (cover.1 hn))]

end sampled_extremes

/-! ### What the three tests give -/

open sampled_extremes

/-- The last step of the norm bounds. -/
private lemma sqrt_le_bound {S U : ℝ} (hU : 0 ≤ U) (h : S ≤ (1 + 1000 * u) * U ^ 2 + 1 / 10 ^ 300) :
    Real.sqrt S ≤ U * (1 + 1000 * u) + 1 / 10 ^ 150 := by
  have u0 := u_nonneg
  have e : (0 : ℝ) ≤ 1 / 10 ^ 150 := by positivity
  have b0 : 0 ≤ U * (1 + 1000 * u) + 1 / 10 ^ 150 := by positivity
  rw [Real.sqrt_le_left b0]
  refine h.trans ?_
  have e2 : ((1 : ℝ) / 10 ^ 150) ^ 2 = 1 / 10 ^ 300 := by rw [div_pow, one_pow, ← pow_mul]
  have h1 : (1 + 1000 * u) * U ^ 2 ≤ (U * (1 + 1000 * u)) ^ 2 := by
    rw [mul_pow, mul_comm (U ^ 2)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg U)
  have h2 : 0 ≤ U * (1 + 1000 * u) * (1 / 10 ^ 150) := by positivity
  rw [add_sq, e2]
  linarith

private lemma ten_pow_300 : (10 : ℝ) ^ 300 ≤ 2 ^ 1000 := by
  have h : ((10 : ℝ) ^ 3) ^ 100 ≤ ((2 : ℝ) ^ 10) ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
  rw [← pow_mul, ← pow_mul] at h
  exact h

private lemma tiny_1000 : 1000 * etaMin ≤ 1 / 10 ^ 300 := by
  have h1 : etaMin ≤ 1 / 2 ^ 1064 * (1 / 2 ^ 10) := by
    refine le_of_eq ?_
    rw [etaMin_eq, show (-1074 : ℤ) = -((1064 : ℕ) : ℤ) + -((10 : ℕ) : ℤ) by norm_num, zpow_add₀ two_ne_zero,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_div, one_div]
  have h2 : (1 : ℝ) / 2 ^ 1064 ≤ 1 / 10 ^ 300 :=
    one_div_le_one_div_of_le (by positivity) (ten_pow_300.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  have h3 : (1000 : ℝ) * (1 / 2 ^ 10) ≤ 1 := by norm_num
  have h4 : (0 : ℝ) ≤ 1 / 2 ^ 1064 := by positivity
  calc 1000 * etaMin ≤ 1000 * (1 / 2 ^ 1064 * (1 / 2 ^ 10)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 1 / 2 ^ 1064 * (1000 * (1 / 2 ^ 10)) := by ring
    _ ≤ 1 / 2 ^ 1064 := mul_le_of_le_one_right h4 h3
    _ ≤ 1 / 10 ^ 300 := h2

/-- `rn (U^2)` when the product is formed: also if it overflows. -/
private lemma square_upper (M : ArithModel) {U h : Float64Val} (hU : U.IsFin) (hh : h.IsFin)
    (less : h.lt (M.mul_rn U U)) : h.val ≤ (1 + u) * U.val ^ 2 + etaMin / 2 := by
  have sq : 0 ≤ U.val * U.val := mul_self_nonneg _
  have r : M.rn (U.val * U.val) ≤ (1 + u) * U.val ^ 2 + etaMin / 2 := by
    rw [← pow_two]; exact rn_le M (sq_nonneg _)
  refine le_trans ?_ r
  rw [mul_rn_finite M hU hU] at less
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
  unfold roundRNVal at less
  split_ifs at less with h1 h2
  · exact le_of_lt less
  · have r0 := rn_nonneg M sq
    rw [abs_of_nonneg r0, not_le] at h1
    exact (le_of_abs_le hv.2).trans h1.le
  · exact less.elim


/-! #### Vectors -/

private lemma nni_square (M : ArithModel) (a : Float64Val) : NonNegOrInf (M.mul_rn a a) := by
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · rw [mul_rn_finite M (show (Float64Val.finite x hx).IsFin from trivial) (show (Float64Val.finite x hx).IsFin from trivial)]
    have sq : 0 ≤ x * x := mul_self_nonneg x
    change NonNegOrInf (roundRNVal M.rn M.rn_mem (x * x))
    unfold roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M sq⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have h0 : x * x = 0 := le_antisymm (le_of_not_gt h2) sq
      rw [h0, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  all_goals rw [M.mul_rn_eq]; simp [ieeeMul, NonNegOrInf, Float64Val.IsFin]

private lemma isFin_of_lt {a b : Float64Val} (h : a.lt b) (nn : NonNegOrInf a) : a.IsFin := by
  rcases a with ⟨x, hx⟩ | _ | _ | _
  · trivial
  · cases b <;> exact h.elim
  · exact absurd rfl nn.1
  · cases b <;> exact h.elim

private lemma square_ge (M : ArithModel) {a : Float64Val} (h : (M.mul_rn a a).IsFin) :
    (1 - u) * a.val ^ 2 - etaMin / 2 ≤ (M.mul_rn a a).val ∧ 0 ≤ (M.mul_rn a a).val := by
  rw [mul_rn_val M h, ← pow_two]
  exact ⟨rn_ge M (sq_nonneg _), rn_nonneg M (sq_nonneg _)⟩

private lemma add_ge (M : ArithModel) {a b : Float64Val} (h : (M.add_rn a b).IsFin) (ha : 0 ≤ a.val)
    (hb : 0 ≤ b.val) : (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val ∧ 0 ≤ (M.add_rn a b).val := by
  have f := add_rn_isFin_args M h
  rw [add_rn_val M h]
  exact ⟨rn_add_ge M (isFloat64Unbounded_val f.1) (isFloat64Unbounded_val f.2) (add_nonneg ha hb),
    rn_nonneg M (add_nonneg ha hb)⟩

private lemma norm_sq_val (z : ComplexF) : ‖z.val‖ ^ 2 = z.1.val ^ 2 + z.2.val ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [ComplexF.val, pow_two]

/-- Lines 128-129: a vector that passes. -/
private lemma vector_passes (M : ArithModel) (g : ℕ → ComplexF) {U : Float64Val}
    (pass : (squareSum M g).lt (M.mul_rn U U)) :
    (∀ c < 3, (g c).IsFin) ∧ (U.IsFin → 0 ≤ U.val →
      Real.sqrt (∑ c ∈ Finset.range 3, ‖(g c).val‖ ^ 2) ≤ U.val * (1 + 1000 * u) + 1 / 10 ^ 150) := by
  set t : ℕ → Float64Val := fun c => M.add_rn (M.mul_rn (g c).1 (g c).1) (M.mul_rn (g c).2 (g c).2) with ht
  set s1 := M.add_rn float64Zero (t 0) with hs1
  set s2 := M.add_rn s1 (t 1) with hs2
  set s3 := M.add_rn s2 (t 2) with hs3
  have eq : squareSum M g = s3 := rfl
  rw [eq] at pass
  have nnt : ∀ c, NonNegOrInf (t c) := fun c =>
    nonNegOrInf_add_rn M (nni_square M _) (nni_square M _)
  have nn3 : NonNegOrInf s3 :=
    nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M nonNegOrInf_zero (nnt 0)) (nnt 1)) (nnt 2)
  have f3 : s3.IsFin := isFin_of_lt pass nn3
  have f2 := (add_rn_isFin_args M f3).1
  have f1 := (add_rn_isFin_args M f2).1
  have ft : ∀ c < 3, (t c).IsFin := by
    intro c hc
    interval_cases c
    · exact (add_rn_isFin_args M f1).2
    · exact (add_rn_isFin_args M f2).2
    · exact (add_rn_isFin_args M f3).2
  have fm : ∀ c < 3, (M.mul_rn (g c).1 (g c).1).IsFin ∧ (M.mul_rn (g c).2 (g c).2).IsFin :=
    fun c hc => add_rn_isFin_args M (ft c hc)
  refine ⟨fun c hc => ⟨(mul_rn_isFin_args M (fm c hc).1).1, (mul_rn_isFin_args M (fm c hc).2).1⟩, fun hU U0 => ?_⟩
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have u1 : u ≤ 1 / 100 := by norm_num [u]
  have v0 : (0 : ℝ) ≤ 1 - u := by linarith
  have T : ∀ c < 3, (1 - u) ^ 2 * ‖(g c).val‖ ^ 2 - etaMin ≤ (t c).val ∧ 0 ≤ (t c).val := by
    intro c hc
    obtain ⟨a1, a0⟩ := square_ge M (fm c hc).1
    obtain ⟨b1, b0⟩ := square_ge M (fm c hc).2
    obtain ⟨s, s0⟩ := add_ge M (ft c hc) a0 b0
    refine ⟨le_trans ?_ s, s0⟩
    have h := mul_le_mul_of_nonneg_left (add_le_add a1 b1) v0
    rw [norm_sq_val]
    nlinarith
  obtain ⟨c1, n1⟩ := add_ge M f1 (le_of_eq rfl) (T 0 (by norm_num)).2
  obtain ⟨c2, n2⟩ := add_ge M f2 n1 (T 1 (by norm_num)).2
  obtain ⟨c3, -⟩ := add_ge M f3 n2 (T 2 (by norm_num)).2
  have z : float64Zero.val = 0 := rfl
  rw [z, zero_add] at c1
  set S := ∑ c ∈ Finset.range 3, ‖(g c).val‖ ^ 2 with hS
  have Ssum : S = ‖(g 0).val‖ ^ 2 + ‖(g 1).val‖ ^ 2 + ‖(g 2).val‖ ^ 2 := by
    simp [hS, Finset.sum_range_succ]
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have low : (1 - u) ^ 3 * ((t 0).val + (t 1).val + (t 2).val) ≤ s3.val := by
    have v1 : (1 - u : ℝ) ≤ 1 := by linarith
    have t0 := (T 0 (by norm_num)).2
    have t1 := (T 1 (by norm_num)).2
    have t2 := (T 2 (by norm_num)).2
    have d1 : (1 - u) * ((1 - u) * (t 0).val + (t 1).val) ≤ s2.val :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) v0) c2
    have d2 : (1 - u) * ((1 - u) * ((1 - u) * (t 0).val + (t 1).val) + (t 2).val) ≤ s3.val :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) v0) c3
    refine le_trans ?_ d2
    have k1 : (1 - u) ^ 2 * (t 1).val ≤ (1 - u) * (1 - u) * (t 1).val := le_of_eq (by ring)
    have k2 : (1 - u) ^ 3 * (t 2).val ≤ (1 - u) * (t 2).val := by
      refine mul_le_mul_of_nonneg_right ?_ t2
      calc (1 - u) ^ 3 ≤ (1 - u) ^ 1 := pow_le_pow_of_le_one v0 v1 (by norm_num)
        _ = 1 - u := pow_one _
    have k3 : (1 - u) ^ 3 * (t 1).val ≤ (1 - u) ^ 2 * (t 1).val :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v0 v1 (by norm_num)) t1
    nlinarith
  have mid : (1 - u) ^ 2 * S - 3 * etaMin ≤ (t 0).val + (t 1).val + (t 2).val := by
    rw [Ssum]
    linarith [(T 0 (by norm_num)).1, (T 1 (by norm_num)).1, (T 2 (by norm_num)).1]
  have up := square_upper M hU f3 pass
  have v3 : (0 : ℝ) ≤ (1 - u) ^ 3 := pow_nonneg v0 3
  have all : (1 - u) ^ 3 * ((1 - u) ^ 2 * S - 3 * etaMin) ≤ (1 + u) * U.val ^ 2 + etaMin / 2 :=
    le_trans (mul_le_mul_of_nonneg_left mid v3) (low.trans up)
  have five : 1 - 5 * u ≤ (1 - u) ^ 5 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) 5
    simpa [sub_eq_add_neg] using this
  have v31 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ v0 (by linarith)
  have main : (1 - 5 * u) * S ≤ (1 + u) * U.val ^ 2 + 4 * etaMin := by
    have h1 := mul_le_mul_of_nonneg_right five S0
    have h2 : (1 - u) ^ 3 * (3 * etaMin) ≤ 3 * etaMin := mul_le_of_le_one_left (by linarith) v31
    have h3 : (1 - u) ^ 3 * ((1 - u) ^ 2 * S - 3 * etaMin) = (1 - u) ^ 5 * S - (1 - u) ^ 3 * (3 * etaMin) := by ring
    linarith
  refine sqrt_le_bound U0 ?_
  have U2 : 0 ≤ U.val ^ 2 := sq_nonneg _
  have key : S ≤ (1 + 10 * u) * U.val ^ 2 + 8 * etaMin := by
    have pos : (0 : ℝ) < 1 - 5 * u := by linarith
    refine le_of_mul_le_mul_left (main.trans ?_) pos
    have k1 : (1 + u) ≤ (1 - 5 * u) * (1 + 10 * u) := by
      have : u ≤ 1 / 1000 := by norm_num [u]
      nlinarith
    have k2 : (4 : ℝ) ≤ (1 - 5 * u) * 8 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right k1 U2, mul_le_mul_of_nonneg_right k2 e0]
  have := tiny_1000
  nlinarith [mul_le_mul_of_nonneg_right (show 1 + 10 * u ≤ 1 + 1000 * u by linarith) U2]

/-! #### Matrices: the entries of `g* g` -/

/-- A computed number `t` (finite) for the exact `x` of size `X`, after `k` roundings, with loss `l` by underflow. -/
private def Appr (t : Float64Val) (x X : ℝ) (k : ℕ) (l : ℝ) : Prop :=
  |t.val - x| ≤ ((1 + u) ^ k - 1) * X + l ∧ |x| ≤ X

private lemma appr_zero : Appr float64Zero 0 0 0 0 := by
  unfold Appr; simp [float64Zero, Float64Val.val]

private lemma appr_mul (M : ArithModel) {a b : Float64Val} (h : (M.mul_rn a b).IsFin) :
    Appr (M.mul_rn a b) (a.val * b.val) |a.val * b.val| 1 (etaMin / 2) := by
  refine ⟨?_, le_rfl⟩
  rw [mul_rn_val M h, pow_one, add_sub_cancel_left]
  exact abs_rn_sub_le M _

private lemma appr_step {x y X Y p q ea eb r : ℝ} {m : ℕ} (_hx : |x| ≤ X) (_hy : |y| ≤ Y)
    (ha : ea ≤ ((1 + u) ^ m - 1) * X + p) (hb : eb ≤ ((1 + u) ^ m - 1) * Y + q)
    (hr : r ≤ u * (X + Y + ea + eb) + ea + eb) : r ≤ ((1 + u) ^ (m + 1) - 1) * (X + Y) + (1 + u) * (p + q) := by
  have u0 := u_nonneg
  have h := mul_le_mul_of_nonneg_left (add_le_add ha hb) (by linarith : (0 : ℝ) ≤ 1 + u)
  have e : ((1 + u) ^ (m + 1) - 1) * (X + Y) + (1 + u) * (p + q)
      = u * (X + Y) + (1 + u) * (((1 + u) ^ m - 1) * X + p + (((1 + u) ^ m - 1) * Y + q)) := by
    rw [pow_succ]; ring
  rw [e]
  nlinarith

private lemma appr_grow {e X p : ℝ} {j m : ℕ} (h : j ≤ m) (hX : 0 ≤ X) (he : e ≤ ((1 + u) ^ j - 1) * X + p) :
    e ≤ ((1 + u) ^ m - 1) * X + p := by
  have u0 := u_nonneg
  have : (1 + u) ^ j ≤ (1 + u) ^ m := pow_le_pow_right₀ (by linarith) h
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) hX) le_rfl)

private lemma appr_add (M : ArithModel) {a b : Float64Val} {x y X Y p q : ℝ} {j k m : ℕ} (h : (M.add_rn a b).IsFin)
    (ha : Appr a x X j p) (hb : Appr b y Y k q) (hj : j ≤ m) (hk : k ≤ m) :
    Appr (M.add_rn a b) (x + y) (X + Y) (m + 1) ((1 + u) * (p + q)) := by
  have u0 := u_nonneg
  have f := add_rn_isFin_args M h
  have X0 : 0 ≤ X := le_trans (abs_nonneg _) ha.2
  have Y0 : 0 ≤ Y := le_trans (abs_nonneg _) hb.2
  refine ⟨appr_step ha.2 hb.2 (appr_grow hj X0 ha.1) (appr_grow hk Y0 hb.1) ?_,
    (abs_add_le _ _).trans (add_le_add ha.2 hb.2)⟩
  have r := rn_add_err M (isFloat64Unbounded_val f.1) (isFloat64Unbounded_val f.2)
  rw [← add_rn_val M h] at r
  have t1 : |(M.add_rn a b).val - (x + y)| ≤ |(M.add_rn a b).val - (a.val + b.val)| + |a.val - x| + |b.val - y| := by
    have e : (M.add_rn a b).val - (x + y) =
        ((M.add_rn a b).val - (a.val + b.val)) + (a.val - x) + (b.val - y) := by ring
    rw [e]; exact (abs_add_three _ _ _)
  have t2 : |a.val + b.val| ≤ X + Y + |a.val - x| + |b.val - y| := by
    have e : a.val + b.val = x + y + (a.val - x) + (b.val - y) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have := (abs_add_le x y).trans (add_le_add ha.2 hb.2)
    have := abs_add_three (x + y) (a.val - x) (b.val - y)
    have e2 : |x + y| ≤ X + Y := by linarith [abs_add_le x y, ha.2, hb.2]
    exact add_le_add (add_le_add e2 le_rfl) le_rfl
  have := mul_le_mul_of_nonneg_left t2 u0
  linarith

private lemma appr_sub (M : ArithModel) {a b : Float64Val} {x y X Y p q : ℝ} {j k m : ℕ} (h : (M.sub_rn a b).IsFin)
    (ha : Appr a x X j p) (hb : Appr b y Y k q) (hj : j ≤ m) (hk : k ≤ m) :
    Appr (M.sub_rn a b) (x - y) (X + Y) (m + 1) ((1 + u) * (p + q)) := by
  have e := sub_rn_eq_add_rn_neg M (a := a) (b := b)
  rw [e] at h ⊢
  have hb' : Appr b.neg (-y) Y k q := by
    refine ⟨?_, by rw [abs_neg]; exact hb.2⟩
    rw [val_neg, show -b.val - -y = -(b.val - y) by ring, abs_neg]; exact hb.1
  rw [sub_eq_add_neg]
  exact appr_add M h ha hb' hj hk

private lemma appr_final {t : Float64Val} {x X l : ℝ} {k : ℕ} (h : Appr t x X k l) (hk : k ≤ 7)
    (hl : l ≤ 12 * etaMin) : |t.val - x| ≤ 8 * u * X + 12 * etaMin := by
  have u0 := u_nonneg
  have X0 : 0 ≤ X := le_trans (abs_nonneg _) h.2
  have h1 := appr_grow hk X0 h.1
  have h2 : (1 + u) ^ 7 - 1 ≤ 8 * u := by
    have := pow_u_sub_one (n := 7) (by norm_num)
    push_cast at this
    linarith
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right h2 X0) hl)

private lemma six_etas {l : ℝ} (h : l ≤ (1 + u) ^ 6 * (6 * (etaMin / 2))) : l ≤ 12 * etaMin := by
  have e0 := etaMin_nonneg
  have p : (1 + u) ^ 6 ≤ 2 := by
    have := pow_u_sub_one (n := 6) (by norm_num)
    have : (6 : ℝ) * u * (1 + 1 / 2 ^ 31) ≤ 1 := by norm_num [u]
    push_cast at *
    linarith
  have := mul_le_mul_of_nonneg_right p (by linarith : (0 : ℝ) ≤ 6 * (etaMin / 2))
  linarith

private lemma gram_err (M : ArithModel) (A : Arguments) (g : ℕ → ComplexF) (r s : ℕ)
    (real : A.complex = false → ∀ i ∈ [0, 3, 6], (g (i + r)).2 = float64Zero ∧ (g (i + s)).2 = float64Zero) :
    let W := ‖(g (0 + r)).val‖ * ‖(g (0 + s)).val‖ + ‖(g (3 + r)).val‖ * ‖(g (3 + s)).val‖ +
      ‖(g (6 + r)).val‖ * ‖(g (6 + s)).val‖
    let G := starRingEnd ℂ (g (0 + r)).val * (g (0 + s)).val + starRingEnd ℂ (g (3 + r)).val * (g (3 + s)).val +
      starRingEnd ℂ (g (6 + r)).val * (g (6 + s)).val
    ((gramEntry M A g r s).1.IsFin → |(gramEntry M A g r s).1.val - G.re| ≤ 8 * u * W + 12 * etaMin ∧
      ∀ i ∈ [0, 3, 6], (g (i + r)).IsFin ∧ (g (i + s)).IsFin) ∧
    ((gramEntry M A g r s).2.IsFin → |(gramEntry M A g r s).2.val - G.im| ≤ 8 * u * W + 12 * etaMin) := by
  intro W G
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have P1 : (1 : ℝ) ≤ 1 + u := by linarith
  have ReG : G.re = ((g (0 + r)).1.val * (g (0 + s)).1.val + (g (0 + r)).2.val * (g (0 + s)).2.val) +
      ((g (3 + r)).1.val * (g (3 + s)).1.val + (g (3 + r)).2.val * (g (3 + s)).2.val) +
      ((g (6 + r)).1.val * (g (6 + s)).1.val + (g (6 + r)).2.val * (g (6 + s)).2.val) := by
    simp [G, ComplexF.val, Complex.mul_re]
  have ImG : G.im = ((g (0 + r)).1.val * (g (0 + s)).2.val - (g (0 + r)).2.val * (g (0 + s)).1.val) +
      ((g (3 + r)).1.val * (g (3 + s)).2.val - (g (3 + r)).2.val * (g (3 + s)).1.val) +
      ((g (6 + r)).1.val * (g (6 + s)).2.val - (g (6 + r)).2.val * (g (6 + s)).1.val) := by
    simp [G, ComplexF.val, Complex.mul_im]; ring
  have sizeRe : ∀ i, |(g (i + r)).1.val * (g (i + s)).1.val| + |(g (i + r)).2.val * (g (i + s)).2.val| ≤
      ‖(g (i + r)).val‖ * ‖(g (i + s)).val‖ := fun i => by
    simpa [ComplexF.val] using cauchy_pair (g (i + r)).val (g (i + s)).val
  have sizeIm : ∀ i, |(g (i + r)).1.val * (g (i + s)).2.val| + |(g (i + r)).2.val * (g (i + s)).1.val| ≤
      ‖(g (i + r)).val‖ * ‖(g (i + s)).val‖ := fun i => by
    have := cauchy_cross (g (i + r)).val (g (i + s)).val
    simp only [ComplexF.val] at this ⊢
    linarith
  cases hc : A.complex
  · -- real field
    have z : float64Zero.val = 0 := rfl
    have Z := real hc
    have z0r := (Z 0 (by simp)).1
    have z3r := (Z 3 (by simp)).1
    have z6r := (Z 6 (by simp)).1
    have z0s := (Z 0 (by simp)).2
    have z3s := (Z 3 (by simp)).2
    have z6s := (Z 6 (by simp)).2
    have e : gramEntry M A g r s = (M.add_rn (M.add_rn (M.add_rn float64Zero
        (M.mul_rn (g (0 + r)).1 (g (0 + s)).1)) (M.mul_rn (g (3 + r)).1 (g (3 + s)).1))
        (M.mul_rn (g (6 + r)).1 (g (6 + s)).1), float64Zero) := by
      simp [gramEntry, hc]
    rw [e]
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · have h2 := (add_rn_isFin_args M h)
      have h1 := (add_rn_isFin_args M h2.1)
      have h0 := (add_rn_isFin_args M h1.1)
      have m0 := h0.2
      have m3 := h1.2
      have m6 := h2.2
      have a1 := appr_add M h1.1 appr_zero (appr_mul M m0) (show 0 ≤ 1 by norm_num) le_rfl
      have a2 := appr_add M h2.1 a1 (appr_mul M m3) le_rfl (show 1 ≤ 2 by norm_num)
      have a3 := appr_add M h a2 (appr_mul M m6) le_rfl (show 1 ≤ 3 by norm_num)
      constructor
      · have fin := appr_final a3 (by norm_num) (six_etas (by
          have P0 : (0 : ℝ) ≤ 1 + u := by linarith
          have l1 : (1 + u) * (0 + etaMin / 2) ≤ (1 + u) ^ 6 * (1 * (etaMin / 2)) := by
            rw [zero_add, one_mul]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ P1 (by norm_num)) (by linarith)
          have p2 : (1 + u) ^ 3 ≤ (1 + u) ^ 6 := pow_le_pow_right₀ P1 (by norm_num)
          have e : (1 + u) * ((1 + u) * ((1 + u) * (0 + etaMin / 2) + etaMin / 2) + etaMin / 2)
              = (1 + u) ^ 3 * (etaMin / 2) + (1 + u) ^ 2 * (etaMin / 2) + (1 + u) * (etaMin / 2) := by ring
          rw [e]
          have q2 : (1 + u) ^ 2 ≤ (1 + u) ^ 6 := pow_le_pow_right₀ P1 (by norm_num)
          have q1 : (1 + u) ≤ (1 + u) ^ 6 := le_self_pow₀ P1 (by norm_num)
          have h2 : (0 : ℝ) ≤ etaMin / 2 := by linarith
          have r1 := mul_le_mul_of_nonneg_right p2 h2
          have r2 := mul_le_mul_of_nonneg_right q2 h2
          have r3 := mul_le_mul_of_nonneg_right q1 h2
          have r0 : 0 ≤ (1 + u) ^ 6 * (etaMin / 2) := mul_nonneg (pow_nonneg P0 6) h2
          linarith))
        have ex : G.re = 0 + (g (0 + r)).1.val * (g (0 + s)).1.val + (g (3 + r)).1.val * (g (3 + s)).1.val
            + (g (6 + r)).1.val * (g (6 + s)).1.val := by
          rw [ReG, z0r, z3r, z6r, z]; ring
        rw [ex]
        refine fin.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
        have s0 := sizeRe 0
        have s3 := sizeRe 3
        have s6 := sizeRe 6
        rw [z0r, z, zero_mul, abs_zero, add_zero] at s0
        rw [z3r, z, zero_mul, abs_zero, add_zero] at s3
        rw [z6r, z, zero_mul, abs_zero, add_zero] at s6
        simp only [W, zero_add] at s0 s3 s6 ⊢
        linarith
      · intro i hi
        have fz : ∀ w : ℂ, True := fun _ => trivial
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨⟨(mul_rn_isFin_args M m0).1, by rw [z0r]; trivial⟩, (mul_rn_isFin_args M m0).2, by rw [z0s]; trivial⟩
        · exact ⟨⟨(mul_rn_isFin_args M m3).1, by rw [z3r]; trivial⟩, (mul_rn_isFin_args M m3).2, by rw [z3s]; trivial⟩
        · exact ⟨⟨(mul_rn_isFin_args M m6).1, by rw [z6r]; trivial⟩, (mul_rn_isFin_args M m6).2, by rw [z6s]; trivial⟩
    · have ex : G.im = 0 := by rw [ImG, z0r, z3r, z6r, z0s, z3s, z6s, z]; ring
      have W0 : 0 ≤ W := by positivity
      change |float64Zero.val - G.im| ≤ _
      rw [z, ex, sub_zero, abs_zero]
      positivity
  · -- complex field
    set mr := fun i => M.mul_rn (g (i + r)).1 (g (i + s)).1 with hmr
    set mi := fun i => M.mul_rn (g (i + r)).2 (g (i + s)).2 with hmi
    set d := fun i => M.sub_rn (M.mul_rn (g (i + r)).1 (g (i + s)).2) (M.mul_rn (g (i + r)).2 (g (i + s)).1) with hd
    have e : gramEntry M A g r s = (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn float64Zero
        (mr 0)) (mi 0)) (mr 3)) (mi 3)) (mr 6)) (mi 6),
        M.add_rn (M.add_rn (M.add_rn float64Zero (d 0)) (d 3)) (d 6)) := by
      simp [gramEntry, hc, hmr, hmi, hd]
    rw [e]
    have P0 : (0 : ℝ) ≤ 1 + u := by linarith
    have h2 : (0 : ℝ) ≤ etaMin / 2 := by linarith
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h5 := (add_rn_isFin_args M h)
      have h4 := (add_rn_isFin_args M h5.1)
      have h3 := (add_rn_isFin_args M h4.1)
      have h2' := (add_rn_isFin_args M h3.1)
      have h1 := (add_rn_isFin_args M h2'.1)
      have h0 := (add_rn_isFin_args M h1.1)
      have a1 := appr_add M h1.1 appr_zero (appr_mul M h0.2) (show 0 ≤ 1 by norm_num) le_rfl
      have a2 := appr_add M h2'.1 a1 (appr_mul M h1.2) le_rfl (show 1 ≤ 2 by norm_num)
      have a3 := appr_add M h3.1 a2 (appr_mul M h2'.2) le_rfl (show 1 ≤ 3 by norm_num)
      have a4 := appr_add M h4.1 a3 (appr_mul M h3.2) le_rfl (show 1 ≤ 4 by norm_num)
      have a5 := appr_add M h5.1 a4 (appr_mul M h4.2) le_rfl (show 1 ≤ 5 by norm_num)
      have a6 := appr_add M h a5 (appr_mul M h5.2) le_rfl (show 1 ≤ 6 by norm_num)
      constructor
      · have fin := appr_final a6 (by norm_num) (six_etas (by
          have q : ∀ n ≤ 6, (1 + u) ^ n * (etaMin / 2) ≤ (1 + u) ^ 6 * (etaMin / 2) := fun n hn =>
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P1 hn) h2
          have ex : (1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * ((1 + u) * (0 + etaMin / 2)
              + etaMin / 2) + etaMin / 2) + etaMin / 2) + etaMin / 2) + etaMin / 2)
              = (1 + u) ^ 6 * (etaMin / 2) + (1 + u) ^ 5 * (etaMin / 2) + (1 + u) ^ 4 * (etaMin / 2)
                + (1 + u) ^ 3 * (etaMin / 2) + (1 + u) ^ 2 * (etaMin / 2) + (1 + u) ^ 1 * (etaMin / 2) := by ring
          rw [ex]
          linarith [q 5 (by norm_num), q 4 (by norm_num), q 3 (by norm_num), q 2 (by norm_num), q 1 (by norm_num)]))
        have ex : G.re = 0 + (g (0 + r)).1.val * (g (0 + s)).1.val + (g (0 + r)).2.val * (g (0 + s)).2.val
            + (g (3 + r)).1.val * (g (3 + s)).1.val + (g (3 + r)).2.val * (g (3 + s)).2.val
            + (g (6 + r)).1.val * (g (6 + s)).1.val + (g (6 + r)).2.val * (g (6 + s)).2.val := by rw [ReG]; ring
        rw [ex]
        refine fin.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
        have s0 := sizeRe 0
        have s3 := sizeRe 3
        have s6 := sizeRe 6
        simp only [W] at s0 s3 s6 ⊢
        linarith
      · intro i hi
        have f : ∀ j, (mr j).IsFin → (mi j).IsFin → (g (j + r)).IsFin ∧ (g (j + s)).IsFin := fun j a b =>
          ⟨⟨(mul_rn_isFin_args M a).1, (mul_rn_isFin_args M b).1⟩,
            (mul_rn_isFin_args M a).2, (mul_rn_isFin_args M b).2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · exact f 0 h0.2 h1.2
        · exact f 3 h2'.2 h3.2
        · exact f 6 h4.2 h5.2
    · have k2 := (add_rn_isFin_args M h)
      have k1 := (add_rn_isFin_args M k2.1)
      have k0 := (add_rn_isFin_args M k1.1)
      have dd : ∀ i, (d i).IsFin → Appr (d i)
          ((g (i + r)).1.val * (g (i + s)).2.val - (g (i + r)).2.val * (g (i + s)).1.val)
          (|(g (i + r)).1.val * (g (i + s)).2.val| + |(g (i + r)).2.val * (g (i + s)).1.val|) 2
          ((1 + u) * (etaMin / 2 + etaMin / 2)) := fun i hi =>
        have f := sub_rn_isFin_args M hi
        appr_sub M hi (appr_mul M f.1) (appr_mul M f.2) le_rfl le_rfl
      have a1 := appr_add M k1.1 appr_zero (dd 0 k0.2) (show 0 ≤ 2 by norm_num) le_rfl
      have a2 := appr_add M k2.1 a1 (dd 3 k1.2) le_rfl (show 2 ≤ 3 by norm_num)
      have a3 := appr_add M h a2 (dd 6 k2.2) le_rfl (show 2 ≤ 4 by norm_num)
      have fin := appr_final a3 (by norm_num) (six_etas (by
        have q : ∀ n ≤ 6, (1 + u) ^ n * (etaMin / 2) ≤ (1 + u) ^ 6 * (etaMin / 2) := fun n hn =>
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ P1 hn) h2
        have ex : (1 + u) * ((1 + u) * ((1 + u) * (0 + (1 + u) * (etaMin / 2 + etaMin / 2))
            + (1 + u) * (etaMin / 2 + etaMin / 2)) + (1 + u) * (etaMin / 2 + etaMin / 2))
            = 2 * ((1 + u) ^ 4 * (etaMin / 2)) + 2 * ((1 + u) ^ 3 * (etaMin / 2))
              + 2 * ((1 + u) ^ 2 * (etaMin / 2)) := by ring
        rw [ex]
        linarith [q 4 (by norm_num), q 3 (by norm_num), q 2 (by norm_num)]))
      have ex : G.im = 0 + ((g (0 + r)).1.val * (g (0 + s)).2.val - (g (0 + r)).2.val * (g (0 + s)).1.val)
          + ((g (3 + r)).1.val * (g (3 + s)).2.val - (g (3 + r)).2.val * (g (3 + s)).1.val)
          + ((g (6 + r)).1.val * (g (6 + s)).2.val - (g (6 + r)).2.val * (g (6 + s)).1.val) := by rw [ImG]; ring
      change |_ - G.im| ≤ _
      rw [ex]
      refine fin.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
      have s0 := sizeIm 0
      have s3 := sizeIm 3
      have s6 := sizeIm 6
      simp only [W] at s0 s3 s6 ⊢
      linarith


/-! #### Matrices: the two quadratic forms -/

/-- The form at the unit vectors. -/
private lemma form_unit (d0 d1 d2 : ℝ) (e01 e02 e12 : ℂ) :
    hermitianForm d0 d1 d2 e01 e02 e12 ![1, 0, 0] = d0 ∧ hermitianForm d0 d1 d2 e01 e02 e12 ![0, 1, 0] = d1 ∧
    hermitianForm d0 d1 d2 e01 e02 e12 ![0, 0, 1] = d2 := by
  simp [hermitianForm]

/-- The sizes in a form `uu - g* g` that has passed. `n r` is the length of the column `r`, `R r` the computed
`(g* g)_rr`, `E` the computed entries above the diagonal, `G` the exact ones, `l` the loss by underflow. -/
private lemma gram_sizes {uu l Y : ℝ} (huu : 0 ≤ uu) (hl : 0 ≤ l) (d R n : Fin 3 → ℝ) (e E G : Fin 3 → ℂ)
    (_n0 : ∀ r, 0 ≤ n r)
    (hd : ∀ r, |d r - (uu - R r)| ≤ u * |uu - R r|) (hR : ∀ r, |R r - n r ^ 2| ≤ 8 * u * n r ^ 2 + l)
    (he : ∀ k, e k = -E k)
    (hE : ‖E 0 - G 0‖ ≤ 16 * u * (n 0 * n 1) + 2 * l ∧ ‖E 1 - G 1‖ ≤ 16 * u * (n 0 * n 2) + 2 * l ∧
      ‖E 2 - G 2‖ ≤ 16 * u * (n 1 * n 2) + 2 * l)
    (hG : ‖G 0‖ ≤ n 0 * n 1 ∧ ‖G 1‖ ≤ n 0 * n 2 ∧ ‖G 2‖ ≤ n 1 * n 2)
    (Y0 : 0 ≤ Y) (hY : ∀ B, (∀ r, |d r| ≤ B) → (∀ k, |(e k).re| + |(e k).im| ≤ B) → Y ≤ B)
    (dlow : ∀ r, -(Y / 10 ^ 32) ≤ d r) :
    (∀ r, n r ^ 2 ≤ (1 + 13 * u) * uu + 4 * l) ∧ (∀ r, |uu - R r| ≤ 3 * uu + 3 * l) ∧ Y / 10 ^ 32 ≤ u * uu + l := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by norm_num [u]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 10 ^ 32 := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have εu : 10 * ε ≤ u := by rw [hε]; norm_num [u]
  have ε6 : ε ≤ 1 / 600 := by rw [hε]; norm_num
  have eY : Y / 10 ^ 32 = ε * Y := by rw [hε]; ring
  rw [eY]
  rw [eY] at dlow
  have εY0 : 0 ≤ ε * Y := mul_nonneg ε0 Y0
  have Rhigh : ∀ r, R r ≤ uu + 2 * (ε * Y) := by
    intro r
    by_contra h
    push Not at h
    have neg : uu - R r ≤ 0 := by linarith only [h, εY0]
    have a := hd r
    rw [abs_of_nonpos neg] at a
    have b := (abs_le.1 a).2
    have c := dlow r
    have k : 0 ≤ (1 / 2 - u) * (R r - uu) :=
      mul_nonneg (by linarith only [u1]) (by linarith only [neg])
    linarith only [b, c, k, h]
  have Rlow : ∀ r, -l ≤ R r := by
    intro r
    have a := (abs_le.1 (hR r)).1
    have k : 0 ≤ (1 - 8 * u) * n r ^ 2 := mul_nonneg (by linarith only [u1]) (sq_nonneg _)
    linarith only [a, k]
  have nhigh : ∀ r, n r ^ 2 ≤ (1 + 10 * u) * (uu + 2 * (ε * Y) + l) := by
    intro r
    have a := (abs_le.1 (hR r)).1
    have b : (1 - 8 * u) * n r ^ 2 ≤ uu + 2 * (ε * Y) + l := by linarith only [a, Rhigh r]
    have c : 1 ≤ (1 - 8 * u) * (1 + 10 * u) := by nlinarith only [u0, u1]
    calc n r ^ 2 ≤ (1 - 8 * u) * (1 + 10 * u) * n r ^ 2 := le_mul_of_one_le_left (sq_nonneg _) c
      _ = (1 + 10 * u) * ((1 - 8 * u) * n r ^ 2) := by ring
      _ ≤ (1 + 10 * u) * (uu + 2 * (ε * Y) + l) := mul_le_mul_of_nonneg_left b (by linarith only [u0])
  have diff : ∀ r, |uu - R r| ≤ uu + 2 * (ε * Y) + l := by
    intro r
    rw [abs_le]
    exact ⟨by linarith only [Rhigh r, huu, hl], by linarith only [Rlow r, εY0]⟩
  have dhigh : ∀ r, |d r| ≤ 2 * uu + 4 * (ε * Y) + 2 * l := by
    intro r
    have t : |d r| ≤ |d r - (uu - R r)| + |uu - R r| := by
      have := abs_add_le (d r - (uu - R r)) (uu - R r)
      simpa using this
    have a := mul_le_mul_of_nonneg_left (diff r) u0
    have b : u * (uu + 2 * (ε * Y) + l) ≤ uu + 2 * (ε * Y) + l :=
      mul_le_of_le_one_left (by linarith only [huu, εY0, hl]) (by linarith only [u1])
    linarith only [t, a, b, hd r, diff r]
  have ehigh : ∀ k, |(e k).re| + |(e k).im| ≤ 3 * uu + 6 * (ε * Y) + 8 * l := by
    have one : ∀ k, ∀ a b : Fin 3, ‖G k‖ ≤ n a * n b → ‖E k - G k‖ ≤ 16 * u * (n a * n b) + 2 * l →
        |(e k).re| + |(e k).im| ≤ 3 * uu + 6 * (ε * Y) + 8 * l := by
      intro k a b g1 g2
      obtain ⟨N, hN⟩ : ∃ N, N = (1 + 10 * u) * (uu + 2 * (ε * Y) + l) := ⟨_, rfl⟩
      have m : n a * n b ≤ N := by
        have h1 := nhigh a
        have h2 := nhigh b
        rw [← hN] at h1 h2
        nlinarith only [sq_nonneg (n a - n b), h1, h2]
      have En : ‖E k‖ ≤ (1 + 16 * u) * N + 2 * l := by
        have t : ‖E k‖ ≤ ‖E k - G k‖ + ‖G k‖ := by
          have := norm_add_le (E k - G k) (G k)
          simpa using this
        have := mul_le_mul_of_nonneg_left m (by linarith only [u0] : (0 : ℝ) ≤ 16 * u)
        linarith only [t, this, g1, g2, m]
      have r1 := Complex.abs_re_le_norm (E k)
      have r2 := Complex.abs_im_le_norm (E k)
      rw [he k, Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]
      have c : 2 * ((1 + 16 * u) * (1 + 10 * u)) ≤ 3 := by nlinarith only [u0, u1]
      have c' := mul_le_mul_of_nonneg_right c (by linarith only [huu, εY0, hl] : (0 : ℝ) ≤ uu + 2 * (ε * Y) + l)
      rw [hN] at En
      linarith only [r1, r2, En, c', hl]
    intro k
    fin_cases k
    · exact one 0 0 1 hG.1 hE.1
    · exact one 1 0 2 hG.2.1 hE.2.1
    · exact one 2 1 2 hG.2.2 hE.2.2
  have Yb : Y ≤ 3 * uu + 6 * (ε * Y) + 8 * l :=
    hY _ (fun r => le_trans (dhigh r) (by linarith only [huu, εY0, hl])) ehigh
  have Ys : Y ≤ 4 * uu + 10 * l := by
    have h6 : ε * Y ≤ Y / 600 := by
      have := mul_le_mul_of_nonneg_right ε6 Y0
      linarith only [this]
    linarith only [h6, Yb, huu, hl]
  have εY : ε * Y ≤ u * uu + l := by
    have h := mul_le_mul_of_nonneg_left Ys ε0
    have a : 4 * ε * uu ≤ u * uu := mul_le_mul_of_nonneg_right (by linarith only [εu, ε0]) huu
    have b : 10 * ε * l ≤ 1 * l := mul_le_mul_of_nonneg_right (by linarith only [εu, u1]) hl
    linarith only [h, a, b]
  have base : uu + 2 * (ε * Y) + l ≤ (1 + 2 * u) * uu + 3 * l := by linarith only [εY]
  refine ⟨fun r => ?_, fun r => ?_, εY⟩
  · refine (nhigh r).trans ?_
    refine (mul_le_mul_of_nonneg_left base (by linarith only [u0])).trans ?_
    have a : (1 + 10 * u) * (1 + 2 * u) ≤ 1 + 13 * u := by nlinarith only [u0, u1]
    have b : (1 + 10 * u) * 3 ≤ 4 := by linarith only [u1]
    have a' := mul_le_mul_of_nonneg_right a huu
    have b' := mul_le_mul_of_nonneg_right b hl
    linarith only [a', b']
  · refine (diff r).trans (base.trans ?_)
    have := mul_le_mul_of_nonneg_right (by linarith only [u1] : (1 + 2 * u) ≤ 3) huu
    linarith only [this]

private lemma cs3 (a b c n0 n1 n2 : ℝ) :
    2 * (a * b * (n0 * n1)) + 2 * (a * c * (n0 * n2)) + 2 * (b * c * (n1 * n2))
      ≤ (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith only [sq_nonneg (n0 * b - n1 * a), sq_nonneg (n0 * c - n2 * a), sq_nonneg (n1 * c - n2 * b),
    sq_nonneg (n0 * a), sq_nonneg (n1 * b), sq_nonneg (n2 * c)]

/-- The last sum of the matrix case, in real numbers. -/
private lemma gram_sum {uu l p a b c m0 m1 m2 d0 d1 d2 q g01 g02 g12 e01 e02 e12 : ℝ} (_huu : 0 ≤ uu) (hl : 0 ≤ l)
    (_a0 : 0 ≤ a) (_b0 : 0 ≤ b) (_c0 : 0 ≤ c)
    (form : -p * (a ^ 2 + b ^ 2 + c ^ 2) ≤ d0 * a ^ 2 + d1 * b ^ 2 + d2 * c ^ 2 - 2 * (e01 + e02 + e12))
    (h0 : d0 - uu + m0 ^ 2 ≤ q) (h1 : d1 - uu + m1 ^ 2 ≤ q) (h2 : d2 - uu + m2 ^ 2 ≤ q)
    (c01 : g01 - e01 ≤ a * b * (16 * u * (m0 * m1) + 2 * l))
    (c02 : g02 - e02 ≤ a * c * (16 * u * (m0 * m2) + 2 * l))
    (c12 : g12 - e12 ≤ b * c * (16 * u * (m1 * m2) + 2 * l))
    (T : m0 ^ 2 + m1 ^ 2 + m2 ^ 2 ≤ 4 * uu + 12 * l)
    (small : p + q + 16 * u * (4 * uu + 12 * l) + 4 * l ≤ 100 * u * uu + 20 * l) :
    m0 ^ 2 * a ^ 2 + m1 ^ 2 * b ^ 2 + m2 ^ 2 * c ^ 2 + 2 * (g01 + g02 + g12)
      ≤ (uu * (1 + 100 * u) + 20 * l) * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have u0 := u_nonneg
  obtain ⟨S, hS⟩ : ∃ S, S = a ^ 2 + b ^ 2 + c ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have C := cs3 a b c m0 m1 m2
  rw [← hS] at C form ⊢
  have T' : (m0 ^ 2 + m1 ^ 2 + m2 ^ 2) * S ≤ (4 * uu + 12 * l) * S := mul_le_mul_of_nonneg_right T S0
  have P : 2 * (a * b) + 2 * (a * c) + 2 * (b * c) ≤ 2 * S := by
    rw [hS]; nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have k1 := mul_le_mul_of_nonneg_left (C.trans T') (by linarith only [u0] : (0 : ℝ) ≤ 16 * u)
  have k2 := mul_le_mul_of_nonneg_left P (by linarith only [hl] : (0 : ℝ) ≤ 2 * l)
  have q0 := mul_le_mul_of_nonneg_right h0 (sq_nonneg a)
  have q1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
  have q2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg c)
  have sum : m0 ^ 2 * a ^ 2 + m1 ^ 2 * b ^ 2 + m2 ^ 2 * c ^ 2 + 2 * (g01 + g02 + g12)
      ≤ (uu + (p + q + 16 * u * (4 * uu + 12 * l) + 4 * l)) * S := by
    have e1 : (uu + (p + q + 16 * u * (4 * uu + 12 * l) + 4 * l)) * S
        = uu * a ^ 2 + uu * b ^ 2 + uu * c ^ 2 + p * S + (q * a ^ 2 + q * b ^ 2 + q * c ^ 2)
          + 16 * u * ((4 * uu + 12 * l) * S) + 2 * l * (2 * S) := by rw [hS]; ring
    rw [e1]
    linarith only [form, q0, q1, q2, c01, c02, c12, k1, k2]
  refine sum.trans (mul_le_mul_of_nonneg_right ?_ S0)
  linarith only [small]

/-- `|g v|^2` for a `g` whose form `uu - g* g`, as computed, has passed the test. -/
private lemma gram_bound {uu l Y : ℝ} (huu : 0 ≤ uu) (hl : 0 ≤ l) (d R n : Fin 3 → ℝ) (e E G : Fin 3 → ℂ)
    (n0 : ∀ r, 0 ≤ n r)
    (hd : ∀ r, |d r - (uu - R r)| ≤ u * |uu - R r|) (hR : ∀ r, |R r - n r ^ 2| ≤ 8 * u * n r ^ 2 + l)
    (he : ∀ k, e k = -E k)
    (hE : ‖E 0 - G 0‖ ≤ 16 * u * (n 0 * n 1) + 2 * l ∧ ‖E 1 - G 1‖ ≤ 16 * u * (n 0 * n 2) + 2 * l ∧
      ‖E 2 - G 2‖ ≤ 16 * u * (n 1 * n 2) + 2 * l)
    (hG : ‖G 0‖ ≤ n 0 * n 1 ∧ ‖G 1‖ ≤ n 0 * n 2 ∧ ‖G 2‖ ≤ n 1 * n 2)
    (Y0 : 0 ≤ Y) (hY : ∀ B, (∀ r, |d r| ≤ B) → (∀ k, |(e k).re| + |(e k).im| ≤ B) → Y ≤ B)
    (form : ∀ x : Fin 3 → ℂ, -Y * (∑ i, ‖x i‖ ^ 2) / 10 ^ 32 ≤
      hermitianForm (d 0) (d 1) (d 2) (e 0) (e 1) (e 2) x)
    (v : Fin 3 → ℂ) :
    n 0 ^ 2 * ‖v 0‖ ^ 2 + n 1 ^ 2 * ‖v 1‖ ^ 2 + n 2 ^ 2 * ‖v 2‖ ^ 2
      + 2 * ((starRingEnd ℂ (v 0) * G 0 * v 1).re + (starRingEnd ℂ (v 0) * G 1 * v 2).re
        + (starRingEnd ℂ (v 1) * G 2 * v 2).re)
      ≤ (uu * (1 + 100 * u) + 20 * l) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by norm_num [u]
  have form' : ∀ x : Fin 3 → ℂ, -(Y / 10 ^ 32) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) ≤
      hermitianForm (d 0) (d 1) (d 2) (e 0) (e 1) (e 2) x := by
    intro x
    have h := form x
    rw [Fin.sum_univ_three] at h
    refine le_trans (le_of_eq ?_) h
    ring
  have dlow : ∀ r, -(Y / 10 ^ 32) ≤ d r := by
    intro r
    obtain ⟨f0, f1, f2⟩ := form_unit (d 0) (d 1) (d 2) (e 0) (e 1) (e 2)
    fin_cases r
    · have h := form' ![1, 0, 0]; rw [f0] at h; simpa using h
    · have h := form' ![0, 1, 0]; rw [f1] at h; simpa using h
    · have h := form' ![0, 0, 1]; rw [f2] at h; simpa using h
  obtain ⟨nfine, diff, εY⟩ := gram_sizes huu hl d R n e E G n0 hd hR he hE hG Y0 hY dlow
  have diag : ∀ r, d r - uu + n r ^ 2 ≤ u * (3 * uu + 3 * l) + 8 * u * ((1 + 13 * u) * uu + 4 * l) + l := by
    intro r
    have a := (abs_le.1 (hd r)).2
    have b := (abs_le.1 (hR r)).1
    have c' := mul_le_mul_of_nonneg_left (diff r) u0
    have e' := mul_le_mul_of_nonneg_left (nfine r) (by linarith only [u0] : (0 : ℝ) ≤ 8 * u)
    linarith only [a, b, c', e']
  have cross : ∀ (k : Fin 3) (i j : Fin 3) (m : ℝ), ‖E k - G k‖ ≤ 16 * u * m + 2 * l →
      (starRingEnd ℂ (v i) * G k * v j).re - (starRingEnd ℂ (v i) * E k * v j).re
        ≤ ‖v i‖ * ‖v j‖ * (16 * u * m + 2 * l) := by
    intro k i j m h
    rw [← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ?_
    have e1 : starRingEnd ℂ (v i) * G k * v j - starRingEnd ℂ (v i) * E k * v j
        = starRingEnd ℂ (v i) * (G k - E k) * v j := by ring
    rw [e1, norm_mul, norm_mul, RCLike.norm_conj, norm_sub_rev]
    have := mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg (v i)) (norm_nonneg (v j)))
    refine le_trans (le_of_eq ?_) this
    ring
  have f := form' v
  have fe : hermitianForm (d 0) (d 1) (d 2) (e 0) (e 1) (e 2) v = d 0 * ‖v 0‖ ^ 2 + d 1 * ‖v 1‖ ^ 2
      + d 2 * ‖v 2‖ ^ 2 - 2 * ((starRingEnd ℂ (v 0) * E 0 * v 1).re + (starRingEnd ℂ (v 0) * E 1 * v 2).re
        + (starRingEnd ℂ (v 1) * E 2 * v 2).re) := by
    unfold hermitianForm
    rw [he 0, he 1, he 2]
    simp only [mul_neg, neg_mul, Complex.add_re, Complex.neg_re]
    ring
  rw [fe] at f
  have T : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≤ 4 * uu + 12 * l := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [u1] : 3 * (1 + 13 * u) ≤ 4) huu
    linarith only [nfine 0, nfine 1, nfine 2, h]
  refine gram_sum huu hl (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) f (diag 0) (diag 1) (diag 2)
    (cross 0 0 1 _ hE.1) (cross 1 0 2 _ hE.2.1) (cross 2 1 2 _ hE.2.2) T ?_
  have k1 : u + 3 * u + 8 * u * (1 + 13 * u) + 64 * u ≤ 100 * u := by
    have : 104 * u * u ≤ u := by
      have := mul_le_mul_of_nonneg_right (by linarith only [u1] : 104 * u ≤ 1) u0
      linarith only [this]
    linarith only [this, u0]
  have k2 : 3 * u + 32 * u + 1 + 192 * u + 4 ≤ (19 : ℝ) := by linarith only [u1]
  have k1' := mul_le_mul_of_nonneg_right k1 huu
  have k2' := mul_le_mul_of_nonneg_right k2 hl
  linarith only [εY, k1', k2', hl]

/-- Lines 144-161, `mode = 1`: a matrix that passes. -/
private lemma matrix_passes (M : ArithModel) (A : Arguments) (g : ℕ → ComplexF)
    (real : A.complex = false → ∀ c < 9, (g c).2 = float64Zero)
    (pass : let G := fun r s => ((gramEntry M A g r s).1.neg, (gramEntry M A g r s).2.neg)
      let uu := M.mul_rn A.upper A.upper
      hermitian_positive M (M.add_rn uu (G 0 0).1) (M.add_rn uu (G 1 1).1) (M.add_rn uu (G 2 2).1)
        (G 0 1) (G 0 2) (G 1 2)) :
    (∀ c < 9, (g c).IsFin) ∧ A.upper.IsFin ∧ (0 ≤ A.upper.val → ∀ v : Fin 3 → ℂ,
      Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, (g (3 * r.val + s.val)).val * v s‖ ^ 2)
        ≤ (A.upper.val * (1 + 1000 * u) + 1 / 10 ^ 150) * Real.sqrt (∑ s, ‖v s‖ ^ 2)) := by
  dsimp only at pass
  set U := A.upper with hU
  set uu := M.mul_rn U U with huu
  obtain ⟨⟨f0, f1, f2, f01, f02, f12⟩, -, form⟩ := hermitian_positive.contract M pass
  have a0 := add_rn_isFin_args M f0
  have a1 := add_rn_isFin_args M f1
  have a2 := add_rn_isFin_args M f2
  have r0 : (gramEntry M A g 0 0).1.IsFin := isFin_neg_iff.1 a0.2
  have r1 : (gramEntry M A g 1 1).1.IsFin := isFin_neg_iff.1 a1.2
  have r2 : (gramEntry M A g 2 2).1.IsFin := isFin_neg_iff.1 a2.2
  have re01 : (gramEntry M A g 0 1).1.IsFin := isFin_neg_iff.1 f01.1
  have im01 : (gramEntry M A g 0 1).2.IsFin := isFin_neg_iff.1 f01.2
  have re02 : (gramEntry M A g 0 2).1.IsFin := isFin_neg_iff.1 f02.1
  have im02 : (gramEntry M A g 0 2).2.IsFin := isFin_neg_iff.1 f02.2
  have re12 : (gramEntry M A g 1 2).1.IsFin := isFin_neg_iff.1 f12.1
  have im12 : (gramEntry M A g 1 2).2.IsFin := isFin_neg_iff.1 f12.2
  have zz : ∀ r s : ℕ, r < 3 → s < 3 → A.complex = false →
      ∀ i ∈ [0, 3, 6], (g (i + r)).2 = float64Zero ∧ (g (i + s)).2 = float64Zero := by
    intro r s hr hs hc i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> exact ⟨real hc _ (by omega), real hc _ (by omega)⟩
  have g00 := gram_err M A g 0 0 (zz 0 0 (by norm_num) (by norm_num))
  have g11 := gram_err M A g 1 1 (zz 1 1 (by norm_num) (by norm_num))
  have g22 := gram_err M A g 2 2 (zz 2 2 (by norm_num) (by norm_num))
  have g01 := gram_err M A g 0 1 (zz 0 1 (by norm_num) (by norm_num))
  have g02 := gram_err M A g 0 2 (zz 0 2 (by norm_num) (by norm_num))
  have g12 := gram_err M A g 1 2 (zz 1 2 (by norm_num) (by norm_num))
  dsimp only at g00 g11 g22 g01 g02 g12
  have allfin : ∀ c < 9, (g c).IsFin := by
    intro c hc
    have h0 := (g00.1 r0).2
    have h1 := (g11.1 r1).2
    have h2 := (g22.1 r2).2
    have m0 : (0 : ℕ) ∈ [0, 3, 6] := by simp
    have m3 : (3 : ℕ) ∈ [0, 3, 6] := by simp
    have m6 : (6 : ℕ) ∈ [0, 3, 6] := by simp
    interval_cases c
    exacts [(h0 0 m0).1, (h1 0 m0).1, (h2 0 m0).1, (h0 3 m3).1, (h1 3 m3).1, (h2 3 m3).1,
      (h0 6 m6).1, (h1 6 m6).1, (h2 6 m6).1]
  have fuu : uu.IsFin := a0.1
  have fU : U.IsFin := (mul_rn_isFin_args M fuu).1
  refine ⟨allfin, fU, fun U0 v => ?_⟩
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  -- the columns
  set z : Fin 3 → Fin 3 → ℂ := fun i r => (g (3 * i.val + r.val)).val with hz
  set n : Fin 3 → ℝ := fun r => Real.sqrt (‖z 0 r‖ ^ 2 + ‖z 1 r‖ ^ 2 + ‖z 2 r‖ ^ 2) with hn
  have n0 : ∀ r, 0 ≤ n r := fun r => Real.sqrt_nonneg _
  have nsq : ∀ r, n r ^ 2 = ‖z 0 r‖ ^ 2 + ‖z 1 r‖ ^ 2 + ‖z 2 r‖ ^ 2 := fun r => Real.sq_sqrt (by positivity)
  have CS : ∀ r s, ‖z 0 r‖ * ‖z 0 s‖ + ‖z 1 r‖ * ‖z 1 s‖ + ‖z 2 r‖ * ‖z 2 s‖ ≤ n r * n s := by
    intro r s
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖z i r‖) (fun i => ‖z i s‖)
    simpa [Fin.sum_univ_three, hn] using h
  set G : Fin 3 → Fin 3 → ℂ := fun r s => starRingEnd ℂ (z 0 r) * z 0 s + starRingEnd ℂ (z 1 r) * z 1 s
    + starRingEnd ℂ (z 2 r) * z 2 s with hG
  have Gle : ∀ r s, ‖G r s‖ ≤ n r * n s := by
    intro r s
    refine le_trans ?_ (CS r s)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      simp
  have Gdiag : ∀ r, (G r r).re = n r ^ 2 := by
    intro r
    have : ∀ w : ℂ, (starRingEnd ℂ w * w).re = ‖w‖ ^ 2 := by
      intro w; rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]
    rw [nsq]; simp only [hG, Complex.add_re, this]
  set R : Fin 3 → ℝ := fun r => (gramEntry M A g r.val r.val).1.val with hR
  set E : ℕ → ℕ → ℂ := fun r s => (gramEntry M A g r s).val with hE
  have diagerr : ∀ (r : Fin 3), (gramEntry M A g r.val r.val).1.IsFin →
      (|(gramEntry M A g r.val r.val).1.val - (G r r).re| ≤
        8 * u * (‖z 0 r‖ * ‖z 0 r‖ + ‖z 1 r‖ * ‖z 1 r‖ + ‖z 2 r‖ * ‖z 2 r‖) + 12 * etaMin) →
      |R r - n r ^ 2| ≤ 8 * u * n r ^ 2 + 12 * etaMin := by
    intro r _ h
    rw [Gdiag] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)) le_rfl)
    rw [nsq]; ring
  have hRb : ∀ r, |R r - n r ^ 2| ≤ 8 * u * n r ^ 2 + 12 * etaMin := by
    intro r
    fin_cases r
    · exact diagerr 0 r0 (g00.1 r0).1
    · exact diagerr 1 r1 (g11.1 r1).1
    · exact diagerr 2 r2 (g22.1 r2).1
  have offerr : ∀ r s : Fin 3, ∀ x : ℂ, ∀ w : ℂ,
      |x.re - w.re| ≤ 8 * u * (‖z 0 r‖ * ‖z 0 s‖ + ‖z 1 r‖ * ‖z 1 s‖ + ‖z 2 r‖ * ‖z 2 s‖) + 12 * etaMin →
      |x.im - w.im| ≤ 8 * u * (‖z 0 r‖ * ‖z 0 s‖ + ‖z 1 r‖ * ‖z 1 s‖ + ‖z 2 r‖ * ‖z 2 s‖) + 12 * etaMin →
      ‖x - w‖ ≤ 16 * u * (n r * n s) + 2 * (12 * etaMin) := by
    intro r s x w h1 h2
    have t := Complex.norm_le_abs_re_add_abs_im (x - w)
    rw [Complex.sub_re, Complex.sub_im] at t
    have := mul_le_mul_of_nonneg_left (CS r s) (by positivity : (0 : ℝ) ≤ 8 * u)
    linarith
  have E01 : ‖E 0 1 - G 0 1‖ ≤ 16 * u * (n 0 * n 1) + 2 * (12 * etaMin) :=
    offerr 0 1 _ _ (g01.1 re01).1 (g01.2 im01)
  have E02 : ‖E 0 2 - G 0 2‖ ≤ 16 * u * (n 0 * n 2) + 2 * (12 * etaMin) :=
    offerr 0 2 _ _ (g02.1 re02).1 (g02.2 im02)
  have E12 : ‖E 1 2 - G 1 2‖ ≤ 16 * u * (n 1 * n 2) + 2 * (12 * etaMin) :=
    offerr 1 2 _ _ (g12.1 re12).1 (g12.2 im12)
  set d : Fin 3 → ℝ := fun r => (M.add_rn uu (gramEntry M A g r.val r.val).1.neg).val with hd
  have dval : ∀ r : Fin 3, (M.add_rn uu (gramEntry M A g r.val r.val).1.neg).IsFin →
      |d r - (uu.val - R r)| ≤ u * |uu.val - R r| := by
    intro r h
    have f := add_rn_isFin_args M h
    have k := rn_add_err M (isFloat64Unbounded_val f.1) (isFloat64Unbounded_val f.2)
    rw [← add_rn_val M h, val_neg, ← sub_eq_add_neg] at k
    exact k
  have hdb : ∀ r, |d r - (uu.val - R r)| ≤ u * |uu.val - R r| := by
    intro r
    fin_cases r
    exacts [dval 0 f0, dval 1 f1, dval 2 f2]
  set e : Fin 3 → ℂ := ![-E 0 1, -E 0 2, -E 1 2] with he
  have negval : ∀ r s : ℕ, ComplexF.val ((gramEntry M A g r s).1.neg, (gramEntry M A g r s).2.neg) = -E r s := by
    intro r s
    apply Complex.ext <;> simp [ComplexF.val, hE, val_neg]
  have uu0 : 0 ≤ uu.val := by
    rw [huu, mul_rn_val M fuu]; exact rn_nonneg M (mul_self_nonneg _)
  set Y := entrySize (M.add_rn uu (gramEntry M A g 0 0).1.neg) (M.add_rn uu (gramEntry M A g 1 1).1.neg)
    (M.add_rn uu (gramEntry M A g 2 2).1.neg) ((gramEntry M A g 0 1).1.neg, (gramEntry M A g 0 1).2.neg)
    ((gramEntry M A g 0 2).1.neg, (gramEntry M A g 0 2).2.neg)
    ((gramEntry M A g 1 2).1.neg, (gramEntry M A g 1 2).2.neg) with hY
  have Y0 : 0 ≤ Y := by
    rw [hY]; unfold entrySize
    exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have Yb : ∀ B, (∀ r, |d r| ≤ B) → (∀ k, |(e k).re| + |(e k).im| ≤ B) → Y ≤ B := by
    intro B h1 h2
    have k : ∀ r s : ℕ, |(-E r s).re| + |(-E r s).im| =
        |((gramEntry M A g r s).1.neg).val| + |((gramEntry M A g r s).2.neg).val| := by
      intro r s; simp [hE, ComplexF.val, val_neg]
    rw [hY]
    exact max_le (max_le (max_le (h1 0) (h1 1)) (h1 2))
      (max_le (max_le (k 0 1 ▸ h2 0) (k 0 2 ▸ h2 1)) (k 1 2 ▸ h2 2))
  have formb : ∀ x : Fin 3 → ℂ, -Y * (∑ i, ‖x i‖ ^ 2) / 10 ^ 32 ≤
      hermitianForm (d 0) (d 1) (d 2) (e 0) (e 1) (e 2) x := by
    intro x
    have h := form x
    rw [negval, negval, negval] at h
    exact h
  have B := gram_bound (uu := uu.val) (l := 12 * etaMin) uu0 (by positivity) d R n e ![E 0 1, E 0 2, E 1 2]
    ![G 0 1, G 0 2, G 1 2] n0 hdb hRb (fun k => by fin_cases k <;> rfl)
    ⟨E01, E02, E12⟩ ⟨Gle 0 1, Gle 0 2, Gle 1 2⟩ Y0 Yb formb v
  have expand : ∑ r : Fin 3, ‖∑ s : Fin 3, (g (3 * r.val + s.val)).val * v s‖ ^ 2
      = n 0 ^ 2 * ‖v 0‖ ^ 2 + n 1 ^ 2 * ‖v 1‖ ^ 2 + n 2 ^ 2 * ‖v 2‖ ^ 2
        + 2 * ((starRingEnd ℂ (v 0) * G 0 1 * v 1).re + (starRingEnd ℂ (v 0) * G 0 2 * v 2).re
          + (starRingEnd ℂ (v 1) * G 1 2 * v 2).re) := by
    have row : ∀ i : Fin 3, ∑ s : Fin 3, (g (3 * i.val + s.val)).val * v s
        = z i 0 * v 0 + z i 1 * v 1 + z i 2 * v 2 := fun i => by rw [Fin.sum_univ_three]
    simp only [row]
    rw [Fin.sum_univ_three, nsq, nsq, nsq]
    simp only [hG, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have B' : ∑ r : Fin 3, ‖∑ s : Fin 3, (g (3 * r.val + s.val)).val * v s‖ ^ 2
      ≤ (uu.val * (1 + 100 * u) + 20 * (12 * etaMin)) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
    rw [expand]; exact B
  clear B
  have uub : uu.val ≤ (1 + u) * U.val ^ 2 + etaMin / 2 := by
    rw [huu, mul_rn_val M fuu, ← pow_two]; exact rn_le M (sq_nonneg _)
  have S3 : ∑ s : Fin 3, ‖v s‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := Fin.sum_univ_three _
  rw [← S3] at B'
  have S0 : 0 ≤ ∑ s : Fin 3, ‖v s‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have K : uu.val * (1 + 100 * u) + 20 * (12 * etaMin) ≤ (1 + 1000 * u) * U.val ^ 2 + 1 / 10 ^ 300 := by
    have u1 : u ≤ 1 / 10 ^ 6 := by norm_num [u]
    have h := mul_le_mul_of_nonneg_right uub (by linarith : (0 : ℝ) ≤ 1 + 100 * u)
    have k1 : (1 + u) * (1 + 100 * u) ≤ 1 + 1000 * u := by nlinarith
    have k1' := mul_le_mul_of_nonneg_right k1 (sq_nonneg U.val)
    have k2 : etaMin / 2 * (1 + 100 * u) ≤ etaMin := by
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + 100 * u ≤ 2) (by linarith : (0 : ℝ) ≤ etaMin / 2)
      linarith
    have := tiny_1000
    nlinarith
  have final := B'.trans (mul_le_mul_of_nonneg_right K S0)
  refine (Real.sqrt_le_sqrt final).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right (sqrt_le_bound U0 le_rfl) (Real.sqrt_nonneg _)

/-! #### Symmetric matrices -/

private lemma sub_err (M : ArithModel) {a b : Float64Val} (h : (M.sub_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ |(M.sub_rn a b).val - (a.val - b.val)| ≤ u * |a.val - b.val| := by
  have e := sub_rn_eq_add_rn_neg M (a := a) (b := b)
  have f := sub_rn_isFin_args M h
  refine ⟨f.1, f.2, ?_⟩
  rw [e] at h ⊢
  have g := add_rn_isFin_args M h
  have k := rn_add_err M (isFloat64Unbounded_val g.1) (isFloat64Unbounded_val g.2)
  rw [← add_rn_val M h, val_neg, ← sub_eq_add_neg] at k
  exact k

/-- The form of a real symmetric matrix at a real vector. -/
private lemma form_real (d0 d1 d2 e01 e02 e12 v0 v1 v2 : ℝ) :
    hermitianForm d0 d1 d2 (e01 : ℂ) (e02 : ℂ) (e12 : ℂ) ![(v0 : ℂ), (v1 : ℂ), (v2 : ℂ)]
      = d0 * v0 ^ 2 + d1 * v1 ^ 2 + d2 * v2 ^ 2 + 2 * (e01 * v0 * v1 + e02 * v0 * v2 + e12 * v1 * v2) := by
  simp only [hermitianForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.conj_ofReal]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

/-- The two forms that line 134-137 has found nonnegative up to `ε`, in real numbers. `a` is the diagonal of the
matrix, `b01, b02, b12` what is above it, `d` and `c` the computed diagonals of `g'' - L` and `U - g''`. -/
private lemma two_forms {L U ε Y a0 a1 a2 b01 b02 b12 d0 d1 d2 c0 c1 c2 : ℝ}
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ u / 100) (Y0 : 0 ≤ Y)
    (hd0 : |d0 - (a0 - L)| ≤ u * |a0 - L|) (hd1 : |d1 - (a1 - L)| ≤ u * |a1 - L|)
    (hd2 : |d2 - (a2 - L)| ≤ u * |a2 - L|)
    (hc0 : |c0 - (U - a0)| ≤ u * |U - a0|) (hc1 : |c1 - (U - a1)| ≤ u * |U - a1|)
    (hc2 : |c2 - (U - a2)| ≤ u * |U - a2|)
    (F : ∀ x y z : ℝ, -(ε * Y) * (x ^ 2 + y ^ 2 + z ^ 2) ≤
      d0 * x ^ 2 + d1 * y ^ 2 + d2 * z ^ 2 + 2 * (b01 * x * y + b02 * x * z + b12 * y * z))
    (G : ∀ x y z : ℝ, -(ε * Y) * (x ^ 2 + y ^ 2 + z ^ 2) ≤
      c0 * x ^ 2 + c1 * y ^ 2 + c2 * z ^ 2 + 2 * ((-b01) * x * y + (-b02) * x * z + (-b12) * y * z))
    (hY : ∀ B, |d0| ≤ B → |d1| ≤ B → |d2| ≤ B → |c0| ≤ B → |c1| ≤ B → |c2| ≤ B →
      |b01| ≤ B → |b02| ≤ B → |b12| ≤ B → Y ≤ B)
    (x y z : ℝ) (unit : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    let q := a0 * x ^ 2 + a1 * y ^ 2 + a2 * z ^ 2 + 2 * (b01 * x * y + b02 * x * z + b12 * y * z)
    L - 4 * u * (|U| + |L|) ≤ q ∧ q ≤ U + 4 * u * (|U| + |L|) := by
  intro q
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by norm_num [u]
  obtain ⟨S, hS⟩ : ∃ S, S = |U| + |L| := ⟨_, rfl⟩
  rw [← hS]
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have UL : U - L ≤ S := by
    rw [hS]; linarith only [le_abs_self U, neg_le_abs L]
  have εY0 : 0 ≤ ε * Y := mul_nonneg ε0 Y0
  -- unit vectors
  have d0l : -(ε * Y) ≤ d0 := by have h := F 1 0 0; norm_num at h; linarith only [h]
  have d1l : -(ε * Y) ≤ d1 := by have h := F 0 1 0; norm_num at h; linarith only [h]
  have d2l : -(ε * Y) ≤ d2 := by have h := F 0 0 1; norm_num at h; linarith only [h]
  have c0l : -(ε * Y) ≤ c0 := by have h := G 1 0 0; norm_num at h; linarith only [h]
  have c1l : -(ε * Y) ≤ c1 := by have h := G 0 1 0; norm_num at h; linarith only [h]
  have c2l : -(ε * Y) ≤ c2 := by have h := G 0 0 1; norm_num at h; linarith only [h]
  -- the diagonal lies between `L` and `U`
  have low : ∀ a d : ℝ, |d - (a - L)| ≤ u * |a - L| → -(ε * Y) ≤ d → -(2 * (ε * Y)) ≤ a - L := by
    intro a d h l
    by_contra hn
    push Not at hn
    have neg : a - L ≤ 0 := by linarith only [hn, εY0]
    rw [abs_of_nonpos neg] at h
    have h2 := (abs_le.1 h).2
    have k : 0 ≤ (1 / 2 - u) * (L - a) := mul_nonneg (by linarith only [u1]) (by linarith only [neg])
    linarith only [h2, k, l, hn]
  have upp : ∀ a c : ℝ, |c - (U - a)| ≤ u * |U - a| → -(ε * Y) ≤ c → -(2 * (ε * Y)) ≤ U - a := by
    intro a c h l
    by_contra hn
    push Not at hn
    have neg : U - a ≤ 0 := by linarith only [hn, εY0]
    rw [abs_of_nonpos neg] at h
    have h2 := (abs_le.1 h).2
    have k : 0 ≤ (1 / 2 - u) * (a - U) := mul_nonneg (by linarith only [u1]) (by linarith only [neg])
    linarith only [h2, k, l, hn]
  have size : ∀ a d c : ℝ, |d - (a - L)| ≤ u * |a - L| → |c - (U - a)| ≤ u * |U - a| → -(ε * Y) ≤ d →
      -(ε * Y) ≤ c → |a - L| ≤ S + 2 * (ε * Y) ∧ |U - a| ≤ S + 2 * (ε * Y) ∧ d + c ≤ S + u * S + 8 * u * (ε * Y) := by
    intro a d c h k l m
    have p := low a d h l
    have q := upp a c k m
    have A : |a - L| ≤ (a - L) + 4 * (ε * Y) := abs_le.2 ⟨by linarith only [p, εY0], by linarith only [εY0]⟩
    have B : |U - a| ≤ (U - a) + 4 * (ε * Y) := abs_le.2 ⟨by linarith only [q, εY0], by linarith only [εY0]⟩
    refine ⟨abs_le.2 ⟨by linarith only [p, S0, εY0], by linarith only [q, UL]⟩,
      abs_le.2 ⟨by linarith only [q, S0, εY0], by linarith only [p, UL]⟩, ?_⟩
    have s : |a - L| + |U - a| ≤ S + 8 * (ε * Y) := by linarith only [A, B, UL]
    have s' := mul_le_mul_of_nonneg_left s u0
    linarith only [(abs_le.1 h).2, (abs_le.1 k).2, s', UL]
  obtain ⟨A0, B0, s0⟩ := size a0 d0 c0 hd0 hc0 d0l c0l
  obtain ⟨A1, B1, s1⟩ := size a1 d1 c1 hd1 hc1 d1l c1l
  obtain ⟨A2, B2, s2⟩ := size a2 d2 c2 hd2 hc2 d2l c2l
  -- what is above the diagonal
  have off : ∀ b p q r s : ℝ, -(2 * (ε * Y)) ≤ p + q + 2 * b → -(2 * (ε * Y)) ≤ p + q - 2 * b →
      -(2 * (ε * Y)) ≤ r + s - 2 * b → -(2 * (ε * Y)) ≤ r + s + 2 * b → p + r ≤ S + u * S + 8 * u * (ε * Y) →
      q + s ≤ S + u * S + 8 * u * (ε * Y) → |b| ≤ 2 * S + 2 * (ε * Y) := by
    intro b p q r s h1 h2 h3 h4 h5 h6
    have k : u * (ε * Y) ≤ 1 / 10 ^ 6 * (ε * Y) := mul_le_mul_of_nonneg_right u1 εY0
    have k' : u * S ≤ 1 / 10 ^ 6 * S := mul_le_mul_of_nonneg_right u1 S0
    rw [abs_le]
    exact ⟨by linarith only [h1, h4, h5, h6, k, k', S0, εY0], by linarith only [h2, h3, h5, h6, k, k', S0, εY0]⟩
  have e01 : |b01| ≤ 2 * S + 2 * (ε * Y) := by
    have f1 := F 1 1 0
    have f2 := F 1 (-1) 0
    have g1 := G 1 1 0
    have g2 := G 1 (-1) 0
    norm_num at f1 f2 g1 g2
    exact off b01 d0 d1 c0 c1 (by linarith only [f1]) (by linarith only [f2]) (by linarith only [g1])
      (by linarith only [g2]) s0 s1
  have e02 : |b02| ≤ 2 * S + 2 * (ε * Y) := by
    have f1 := F 1 0 1
    have f2 := F 1 0 (-1)
    have g1 := G 1 0 1
    have g2 := G 1 0 (-1)
    norm_num at f1 f2 g1 g2
    exact off b02 d0 d2 c0 c2 (by linarith only [f1]) (by linarith only [f2]) (by linarith only [g1])
      (by linarith only [g2]) s0 s2
  have e12 : |b12| ≤ 2 * S + 2 * (ε * Y) := by
    have f1 := F 0 1 1
    have f2 := F 0 1 (-1)
    have g1 := G 0 1 1
    have g2 := G 0 1 (-1)
    norm_num at f1 f2 g1 g2
    exact off b12 d1 d2 c1 c2 (by linarith only [f1]) (by linarith only [f2]) (by linarith only [g1])
      (by linarith only [g2]) s1 s2
  have dsize : ∀ d c : ℝ, -(ε * Y) ≤ d → -(ε * Y) ≤ c → d + c ≤ S + u * S + 8 * u * (ε * Y) →
      |d| ≤ 2 * S + 2 * (ε * Y) := by
    intro d c l m h
    have k : u * (ε * Y) ≤ 1 / 10 ^ 6 * (ε * Y) := mul_le_mul_of_nonneg_right u1 εY0
    have k' : u * S ≤ 1 / 10 ^ 6 * S := mul_le_mul_of_nonneg_right u1 S0
    exact abs_le.2 ⟨by linarith only [l, S0, εY0], by linarith only [m, h, k, k', S0, εY0]⟩
  have Yb : Y ≤ 2 * S + 2 * (ε * Y) :=
    hY _ (dsize d0 c0 d0l c0l s0) (dsize d1 c1 d1l c1l s1) (dsize d2 c2 d2l c2l s2)
      (dsize c0 d0 c0l d0l (by linarith only [s0])) (dsize c1 d1 c1l d1l (by linarith only [s1]))
      (dsize c2 d2 c2l d2l (by linarith only [s2])) e01 e02 e12
  have εsmall : ε ≤ 1 / 100 := by linarith only [ε1, u1]
  have Ys : Y ≤ 4 * S := by
    have := mul_le_mul_of_nonneg_right εsmall Y0
    linarith only [this, Yb, S0]
  have εY : ε * Y ≤ u * S / 10 := by
    have h1 := mul_le_mul_of_nonneg_left Ys ε0
    have h2 := mul_le_mul_of_nonneg_right ε1 (by linarith only [S0] : (0 : ℝ) ≤ 4 * S)
    have := mul_nonneg u0 S0
    linarith only [h1, h2, this]
  -- the rounding of the differences
  have uS : u * S ≤ 1 / 10 ^ 6 * S := mul_le_mul_of_nonneg_right u1 S0
  have del : ∀ e t : ℝ, |e - t| ≤ u * |t| → |t| ≤ S + 2 * (ε * Y) → |e - t| ≤ 2 * u * S := by
    intro e t h s
    refine h.trans ?_
    have : |t| ≤ 2 * S := by linarith only [s, εY, uS, S0]
    have := mul_le_mul_of_nonneg_left this u0
    linarith only [this]
  have mean : ∀ e0 e1 e2 : ℝ, |e0| ≤ 2 * u * S → |e1| ≤ 2 * u * S → |e2| ≤ 2 * u * S →
      |e0 * x ^ 2 + e1 * y ^ 2 + e2 * z ^ 2| ≤ 2 * u * S := by
    intro e0 e1 e2 h0 h1 h2
    have m : ∀ e t : ℝ, |e| ≤ 2 * u * S → |e * t ^ 2| ≤ 2 * u * S * t ^ 2 := by
      intro e t h
      rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg t)
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (m e0 x h0) (m e1 y h1)) (m e2 z h2)).trans
      (le_of_eq ?_))
    rw [← mul_add, ← mul_add, unit, mul_one]
  have md := mean _ _ _ (del d0 _ hd0 A0) (del d1 _ hd1 A1) (del d2 _ hd2 A2)
  have mc := mean _ _ _ (del c0 _ hc0 B0) (del c1 _ hc1 B1) (del c2 _ hc2 B2)
  have f := F x y z
  have g := G x y z
  rw [unit, mul_one] at f g
  have ed : (d0 - (a0 - L)) * x ^ 2 + (d1 - (a1 - L)) * y ^ 2 + (d2 - (a2 - L)) * z ^ 2
      = d0 * x ^ 2 + d1 * y ^ 2 + d2 * z ^ 2 - (a0 * x ^ 2 + a1 * y ^ 2 + a2 * z ^ 2) + L := by
    linear_combination L * unit
  have ec : (c0 - (U - a0)) * x ^ 2 + (c1 - (U - a1)) * y ^ 2 + (c2 - (U - a2)) * z ^ 2
      = c0 * x ^ 2 + c1 * y ^ 2 + c2 * z ^ 2 + (a0 * x ^ 2 + a1 * y ^ 2 + a2 * z ^ 2) - U := by
    linear_combination (-U) * unit
  rw [ed] at md
  rw [ec] at mc
  have uS0 := mul_nonneg u0 S0
  exact ⟨by simp only [q]; linarith only [(abs_le.1 md).2, f, εY, uS0],
    by simp only [q]; linarith only [(abs_le.1 mc).2, g, εY, uS0]⟩

/-- Lines 132-137, `mode = 1`: a symmetric matrix that passes. -/
private lemma symmetric_passes (M : ArithModel) (g : ℕ → ComplexF) {U L : Float64Val}
    (first : hermitian_positive M (M.sub_rn (g 0).1 L) (M.sub_rn (g 4).1 L) (M.sub_rn (g 8).1 L)
      ((g 1).1, float64Zero) ((g 2).1, float64Zero) ((g 5).1, float64Zero))
    (second : hermitian_positive M (M.sub_rn U (g 0).1) (M.sub_rn U (g 4).1) (M.sub_rn U (g 8).1)
      ((g 1).1.neg, float64Zero) ((g 2).1.neg, float64Zero) ((g 5).1.neg, float64Zero)) :
    (∀ c ∈ [0, 1, 2, 4, 5, 8], (g c).1.IsFin) ∧ U.IsFin ∧ L.IsFin ∧ ∀ v : Fin 3 → ℝ, ∑ r, v r ^ 2 = 1 →
      let q := ∑ r : Fin 3, ∑ s : Fin 3, v r * (g (3 * min r.val s.val + max r.val s.val)).1.val * v s
      let t := 500 * u * (|U.val| + |L.val|) + 1 / 10 ^ 150
      L.val - t ≤ q ∧ q ≤ U.val + t := by
  obtain ⟨⟨f0, f1, f2, f01, f02, f12⟩, -, F⟩ := hermitian_positive.contract M first
  obtain ⟨⟨k0, k1, k2, -, -, -⟩, -, G⟩ := hermitian_positive.contract M second
  have a0 := sub_err M f0
  have a1 := sub_err M f1
  have a2 := sub_err M f2
  have c0 := sub_err M k0
  have c1 := sub_err M k1
  have c2 := sub_err M k2
  have fin : ∀ c ∈ [0, 1, 2, 4, 5, 8], (g c).1.IsFin := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a0.1, f01.1, f02.1, a1.1, f12.1, a2.1]
  refine ⟨fin, c0.1, a0.2.1, fun v unit => ?_⟩
  intro q t
  have u0 := u_nonneg
  set Y1 := entrySize (M.sub_rn (g 0).1 L) (M.sub_rn (g 4).1 L) (M.sub_rn (g 8).1 L)
    ((g 1).1, float64Zero) ((g 2).1, float64Zero) ((g 5).1, float64Zero) with hY1
  set Y2 := entrySize (M.sub_rn U (g 0).1) (M.sub_rn U (g 4).1) (M.sub_rn U (g 8).1)
    ((g 1).1.neg, float64Zero) ((g 2).1.neg, float64Zero) ((g 5).1.neg, float64Zero) with hY2
  have z : float64Zero.val = 0 := rfl
  have Y10 : 0 ≤ Y1 := by
    rw [hY1]; unfold entrySize
    exact le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  set ε : ℝ := 1 / 10 ^ 32 with hε
  have ε0 : 0 ≤ ε := by positivity
  have ε1 : ε ≤ u / 100 := by norm_num [hε, u]
  have v1 : ∀ w : ℂ, ∀ b : Float64Val, w = ComplexF.val (b, float64Zero) → w = (b.val : ℂ) := by
    intro w b h
    rw [h]
    apply Complex.ext <;> simp [ComplexF.val, z]
  have real3 : ∀ x y w : ℝ, ∑ i : Fin 3, ‖(![(x : ℂ), (y : ℂ), (w : ℂ)] : Fin 3 → ℂ) i‖ ^ 2 = x ^ 2 + y ^ 2 + w ^ 2 := by
    intro x y w
    simp [Fin.sum_univ_three, Complex.norm_real, sq_abs]
  have weaken : ∀ Y S : ℝ, Y ≤ max Y1 Y2 → 0 ≤ S → -(ε * max Y1 Y2) * S ≤ -Y * S / 10 ^ 32 := by
    intro Y S h S0
    have := mul_le_mul_of_nonneg_right h (mul_nonneg ε0 S0)
    have e : -Y * S / 10 ^ 32 = -(Y * (ε * S)) := by rw [hε]; ring
    rw [e]
    linarith only [this]
  have FF : ∀ x y w : ℝ, -(ε * max Y1 Y2) * (x ^ 2 + y ^ 2 + w ^ 2) ≤
      (M.sub_rn (g 0).1 L).val * x ^ 2 + (M.sub_rn (g 4).1 L).val * y ^ 2 + (M.sub_rn (g 8).1 L).val * w ^ 2
        + 2 * ((g 1).1.val * x * y + (g 2).1.val * x * w + (g 5).1.val * y * w) := by
    intro x y w
    have h := F ![(x : ℂ), (y : ℂ), (w : ℂ)]
    rw [real3, v1 _ (g 1).1 rfl, v1 _ (g 2).1 rfl, v1 _ (g 5).1 rfl, form_real] at h
    exact (weaken Y1 _ (le_max_left _ _) (by positivity)).trans h
  have GG : ∀ x y w : ℝ, -(ε * max Y1 Y2) * (x ^ 2 + y ^ 2 + w ^ 2) ≤
      (M.sub_rn U (g 0).1).val * x ^ 2 + (M.sub_rn U (g 4).1).val * y ^ 2 + (M.sub_rn U (g 8).1).val * w ^ 2
        + 2 * ((-(g 1).1.val) * x * y + (-(g 2).1.val) * x * w + (-(g 5).1.val) * y * w) := by
    intro x y w
    have h := G ![(x : ℂ), (y : ℂ), (w : ℂ)]
    rw [real3, v1 _ (g 1).1.neg rfl, v1 _ (g 2).1.neg rfl, v1 _ (g 5).1.neg rfl, form_real] at h
    simp only [val_neg] at h
    exact (weaken Y2 _ (le_max_right _ _) (by positivity)).trans h
  have hY : ∀ B, |(M.sub_rn (g 0).1 L).val| ≤ B → |(M.sub_rn (g 4).1 L).val| ≤ B → |(M.sub_rn (g 8).1 L).val| ≤ B →
      |(M.sub_rn U (g 0).1).val| ≤ B → |(M.sub_rn U (g 4).1).val| ≤ B → |(M.sub_rn U (g 8).1).val| ≤ B →
      |(g 1).1.val| ≤ B → |(g 2).1.val| ≤ B → |(g 5).1.val| ≤ B → max Y1 Y2 ≤ B := by
    intro B h0 h1 h2 h3 h4 h5 h6 h7 h8
    refine max_le ?_ ?_
    · rw [hY1]
      unfold entrySize
      simp only [z, abs_zero, add_zero]
      exact max_le (max_le (max_le h0 h1) h2) (max_le (max_le h6 h7) h8)
    · rw [hY2]
      unfold entrySize
      simp only [z, abs_zero, add_zero, val_neg, abs_neg]
      exact max_le (max_le (max_le h3 h4) h5) (max_le (max_le h6 h7) h8)
  have unit' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← unit, Fin.sum_univ_three]
  have main := two_forms (L := L.val) (U := U.val) ε0 ε1 (le_trans Y10 (le_max_left _ _)) a0.2.2 a1.2.2 a2.2.2
    c0.2.2 c1.2.2 c2.2.2 FF GG hY (v 0) (v 1) (v 2) unit'
  have eq : q = (g 0).1.val * v 0 ^ 2 + (g 4).1.val * v 1 ^ 2 + (g 8).1.val * v 2 ^ 2
      + 2 * ((g 1).1.val * v 0 * v 1 + (g 2).1.val * v 0 * v 2 + (g 5).1.val * v 1 * v 2) := by
    simp only [q, Fin.sum_univ_three]
    norm_num
    ring
  have size : 4 * u * (|U.val| + |L.val|) ≤ t := by
    have h : 0 ≤ u * (|U.val| + |L.val|) := mul_nonneg u0 (by positivity)
    have h' : (0 : ℝ) ≤ 1 / 10 ^ 150 := by positivity
    simp only [t]
    linarith only [h, h']
  rw [eq]
  exact ⟨by linarith only [main.1, size], by linarith only [main.2, size]⟩

/-! #### (K1): the computed field against the exact one -/

/-- `e^{2 pi i k / N}`. -/
noncomputable def root (N : ℕ) (k : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ))

/-- The exact numbers behind the arrays: coefficients `V x h c`, low words and radii of their balls, the labels
`n h`, `l h` of the harmonics. -/
structure Field where
  V : ℕ → ℕ → ℕ → ℂ
  lo : ℕ → ℕ → ℕ → ComplexF
  rad : ℕ → ℕ → ℕ → Float64Val
  n : ℕ → ℤ
  l : ℕ → ℤ

/-- The place of `(x, h, c)` in the array of values: point, harmonic, component, without gaps (line 97). -/
def Arguments.place (A : Arguments) (x h c : ℕ) : ℕ := x * A.n_harm * A.shape.nc + (h * A.shape.nc + c)

/-- What the page assumes of the arguments (`cells/suprema.py:111-125, 132`). -/
structure Assumed (A : Arguments) (F : Field) : Prop where
  groups_le : A.n_groups ≤ 16
  n_lt : A.n_harm < 2 ^ 20
  /-- the list of groups holds the first place of each value of `l`, then `n` -/
  start_zero : A.group_start 0 = 0
  start_last : A.group_start A.n_groups = A.n_harm
  start_lt : ∀ j < A.n_groups, A.group_start j < A.group_start (j + 1)
  complex_one : A.complex = true → A.n_groups = 1
  symmetric_real : A.shape = .symmetric → A.complex = false
  table1 : ∀ h < A.n_harm, ∀ a < A.N1, (A.roots1 (h * A.N1 + a)).IsFin ∧
    ‖(A.roots1 (h * A.N1 + a)).val - root A.N1 (F.n h * a)‖ ≤ u * (1 + 1 / 2 ^ 40)
  table2 : ∀ j < A.n_groups, ∀ b < A.N2, (A.roots2 (j * A.N2 + b)).IsFin ∧
    ∀ h ∈ Finset.Ico (A.group_start j) (A.group_start (j + 1)),
      ‖(A.roots2 (j * A.N2 + b)).val - root A.N2 (F.l h * b)‖ ≤ u * (1 + 1 / 2 ^ 40)
  /-- the balls with high words from the array enclose the coefficients (`CellSuprema.values_at_nodes`, no fault) -/
  balls : ∀ x < A.n_points, ∀ h < A.n_harm, ∀ c < A.shape.nc,
    EnclosesC ⟨(A.V (A.place x h c)).1, (F.lo x h c).1, (A.V (A.place x h c)).2, (F.lo x h c).2, F.rad x h c⟩ (F.V x h c)
  /-- the second pass of a norm: `U >= 0` (`cells/suprema.py:152-156`) -/
  upper_nonneg : A.mode = 1 → A.shape ≠ .symmetric → 0 ≤ A.upper.val

/-- `|h|_1` of the high word at `(x, h, c)`. -/
noncomputable def highSize (A : Arguments) (x h c : ℕ) : ℝ :=
  |(A.V (A.place x h c)).1.val| + |(A.V (A.place x h c)).2.val|

/-- What the page draws from "`err` is finite" (`cells/suprema.py:142-145`): the high words and radii of this point and
component are finite and `sum_h |h|_1 <= 10^170`. `err` belongs to `sampled_bound`; the supplier is its page,
`cells/suprema.md`, section `sampled_bound`, (K1): "a finite `p_c^2` gives `sum_h |h|_1 < 10^170`". -/
def Moderate (A : Arguments) (F : Field) (x c : ℕ) : Prop :=
  (∀ h < A.n_harm, (A.V (A.place x h c)).IsFin ∧ (F.rad x h c).IsFin) ∧
    ∑ h ∈ Finset.range A.n_harm, highSize A x h c ≤ 10 ^ 170

/-- The exact sum `g(x, a, b)`, component `c`. -/
noncomputable def exactSum (A : Arguments) (F : Field) (x a b c : ℕ) : ℂ :=
  if A.complex then ∑ h ∈ Finset.range A.n_harm, F.V x h c * root A.N1 (F.n h * a)
  else ((∑ h ∈ Finset.range A.n_harm, F.V x h c * root A.N1 (F.n h * a) * root A.N2 (F.l h * b)).re : ℂ)

private lemma norm_root (N : ℕ) (k : ℤ) : ‖root N k‖ = 1 := by
  have e : root N k = Complex.exp (((2 * Real.pi * k / N : ℝ) : ℂ) * Complex.I) := by
    unfold root; congr 1; push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

private lemma tiny_big : 2 ^ 40 * etaMin ≤ 1 / 10 ^ 300 := by
  have h1 : etaMin = 1 / 2 ^ 1034 * (1 / 2 ^ 40) := by
    rw [etaMin_eq, show (-1074 : ℤ) = -((1034 : ℕ) : ℤ) + -((40 : ℕ) : ℤ) by norm_num, zpow_add₀ two_ne_zero,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_div, one_div]
  have h2 : (1 : ℝ) / 2 ^ 1034 ≤ 1 / 10 ^ 300 :=
    one_div_le_one_div_of_le (by positivity) (ten_pow_300.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  refine le_trans (le_of_eq ?_) h2
  have c : (2 : ℝ) ^ 40 * (1 / 2 ^ 40) = 1 := by
    rw [one_div, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
  rw [h1, mul_left_comm, c, mul_one]

private lemma list_range'_sum {β : Type*} [AddCommMonoid β] (f : ℕ → β) (a m : ℕ) :
    ((List.range' a m).map f).sum = ∑ n ∈ Finset.Ico a (a + m), f n := by
  rw [← List.sum_toFinset f List.nodup_range']
  congr 1
  ext n
  simp [List.mem_range'_1]

private lemma list_range_sum {β : Type*} [AddCommMonoid β] (f : ℕ → β) (m : ℕ) :
    ((List.range m).map f).sum = ∑ n ∈ Finset.range m, f n := by
  rw [List.range_eq_range', list_range'_sum, Finset.range_eq_Ico, zero_add]

/-- The first chain (lines 95-101): finite, and its error. -/
private lemma group_sum_bound (M : ArithModel) (s : List ℕ) (v w : ℕ → ComplexF) (vfin : ∀ n ∈ s, (v n).IsFin)
    (wfin : ∀ n ∈ s, (w n).IsFin) (wn : ∀ n ∈ s, ‖(w n).val‖ ≤ 1 + 2 * u) (len : s.length ≤ 2 ^ 20) {T : ℝ}
    (hT : (s.map fun n => |(v n).1.val| + |(v n).2.val|).sum ≤ T) (small : T ≤ 10 ^ 170) :
    let z := (s.map fun n => (v n, w n)).foldl (innerStep M) (float64Zero, float64Zero)
    z.IsFin ∧ ‖z.val - (s.map fun n => (v n).val * (w n).val).sum‖ ≤
      4 * s.length * u * (1 + 1 / 2 ^ 31) * ((1 + 2 * u) * T) + 8 * s.length * etaMin := by
  intro z
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by norm_num [u]
  set ts := s.map fun n => (v n, w n) with hts
  have fin : ∀ t ∈ ts, t.1.IsFin ∧ t.2.IsFin := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ht
    exact ⟨vfin n hn, wfin n hn⟩
  obtain ⟨⟨l1, l2⟩, f1, f2, s1, s2, b1, b2⟩ := ops_facts ts fin
  have T0 : 0 ≤ T := le_trans (List.sum_nonneg (by
    intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
    positivity)) hT
  have size : (ts.map fun t : ComplexF × ComplexF => ‖t.1.val‖ * ‖t.2.val‖).sum ≤ (1 + 2 * u) * T := by
    rw [hts, List.map_map]
    have : ∀ n ∈ s, ‖(v n).val‖ * ‖(w n).val‖ ≤ (1 + 2 * u) * (|(v n).1.val| + |(v n).2.val|) := by
      intro n hn
      have a : ‖(v n).val‖ ≤ |(v n).1.val| + |(v n).2.val| := Complex.norm_le_abs_re_add_abs_im _
      rw [mul_comm (1 + 2 * u)]
      exact mul_le_mul a (wn n hn) (norm_nonneg _) (by positivity)
    refine (List.sum_le_sum this).trans ?_
    rw [List.sum_map_mul_left]
    exact mul_le_mul_of_nonneg_left hT (by linarith only [u0])
  have B : (1 + 2 * u) * T ≤ 10 ^ 300 := by
    have h2 : (1 + 2 * u) ≤ 10 := by linarith only [u1]
    have h3 : (1 + 2 * u) * T ≤ 10 * 10 ^ 170 := mul_le_mul h2 small T0 (by norm_num)
    refine h3.trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have tl : ts.length = s.length := by simp [hts]
  have len' : 2 * s.length ≤ 2 ^ 21 := by
    have : 2 ^ 21 = 2 * 2 ^ 20 := by norm_num
    omega
  have re := fmaFold_zero M (ts.flatMap reOps) f1 (by rw [l1, tl]; exact len') (b1.trans size) B
  have im := fmaFold_zero M (ts.flatMap imOps) f2 (by rw [l2, tl]; exact len') (b2.trans size) B
  rw [l1, tl, s1] at re
  rw [l2, tl, s2] at im
  have ze : z = (fmaFold M (ts.flatMap reOps) float64Zero, fmaFold M (ts.flatMap imOps) float64Zero) :=
    inner_ops M ts _
  rw [ze]
  refine ⟨⟨re.1, im.1⟩, ?_⟩
  have sum : (s.map fun n => (v n).val * (w n).val).sum = (ts.map fun t : ComplexF × ComplexF => t.1.val * t.2.val).sum := by
    rw [hts, List.map_map]; rfl
  rw [sum]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  refine (add_le_add re.2 im.2).trans (le_of_eq ?_)
  push_cast
  ring

/-- **(K1).** -/
private lemma field_error (M : ArithModel) (A : Arguments) (F : Field) (given : Assumed A F) {x a b c : ℕ}
    (hx : x < A.n_points) (ha : a < A.N1) (hb : b < A.N2) (hc : c < A.shape.nc) (moderate : Moderate A F x c) :
    (value M A x a b c).IsFin ∧ ‖(value M A x a b c).val - exactSum A F x a b c‖ ≤
      (1 + 1 / 2 ^ 29) * (∑ h ∈ Finset.range A.n_harm,
        ((4 * A.n_harm + 3 * A.n_groups + 16) * u * highSize A x h c + 2 * (F.rad x h c).val)) + 1 / 10 ^ 300 := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have u1 : u ≤ 1 / 10 ^ 6 := by norm_num [u]
  set G := A.n_groups with hG
  set N := A.n_harm with hN
  set s := A.group_start with hs
  have G16 : G ≤ 16 := given.groups_le
  have Nlt : N < 2 ^ 20 := given.n_lt
  have mono : ∀ k ≤ G, ∀ j ≤ k, s j ≤ s k := by
    intro k
    induction k with
    | zero => intro _ j hj; rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro hk j hj
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact (ih (by omega) j (by omega)).trans (given.start_lt k (by omega)).le
      · rw [le_antisymm hj h]
  have top : ∀ j < G, s (j + 1) ≤ N := by
    intro j hj
    have := mono G le_rfl (j + 1) hj
    exact this.trans_eq given.start_last
  have split : ∀ {β : Type} [AddCommMonoid β] (f : ℕ → β),
      ∑ j ∈ Finset.range G, ∑ h ∈ Finset.Ico (s j) (s (j + 1)), f h = ∑ h ∈ Finset.range N, f h := by
    intro β _ f
    have upto : ∀ k ≤ G, ∑ j ∈ Finset.range k, ∑ h ∈ Finset.Ico (s j) (s (j + 1)), f h = ∑ h ∈ Finset.Ico 0 (s k), f h := by
      intro k
      induction k with
      | zero => intro _; rw [Finset.sum_range_zero, show s 0 = 0 from given.start_zero, Finset.Ico_self,
          Finset.sum_empty]
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega), Finset.sum_Ico_consecutive _ (Nat.zero_le _)
          (given.start_lt k (by omega)).le]
    rw [upto G le_rfl, show s G = N from given.start_last, Finset.range_eq_Ico]
  set v : ℕ → ComplexF := fun h => A.V (A.place x h c) with hv
  set w : ℕ → ComplexF := fun h => A.roots1 (h * A.N1 + a) with hw
  set e1 : ℕ → ℂ := fun h => root A.N1 (F.n h * a) with he1
  set ρ : ℕ → ℝ := fun h => (F.rad x h c).val with hρ
  set S : ℕ → ℝ := fun h => highSize A x h c with hS
  have S0 : ∀ h, 0 ≤ S h := fun h => by simp only [hS, highSize]; positivity
  set T : ℝ := ∑ h ∈ Finset.range N, S h with hT
  set R : ℝ := ∑ h ∈ Finset.range N, ρ h with hR
  have T0 : 0 ≤ T := Finset.sum_nonneg fun h _ => S0 h
  have Tsmall : T ≤ 10 ^ 170 := moderate.2
  -- one harmonic
  have word : ∀ h < N, (v h).IsFin ∧ ‖F.V x h c - (v h).val‖ ≤ ρ h + 2 * u * S h ∧ 0 ≤ ρ h := by
    intro h hh
    have fin := moderate.1 h hh
    have q := (given.balls x hx h hh c hc).finite fin.2 fin.1.1 fin.1.2
    refine ⟨fin.1, ?_, le_trans (norm_nonneg _) q.2.2.2.2⟩
    have mid : (⟨(v h).1.val + (F.lo x h c).1.val, (v h).2.val + (F.lo x h c).2.val⟩ : ℂ) - (v h).val
        = (F.lo x h c).val := by
      apply Complex.ext <;> simp [ComplexF.val]
    have low : ‖(F.lo x h c).val‖ ≤ 2 * u * S h := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      refine (add_le_add q.2.2.1 q.2.2.2.1).trans (le_of_eq ?_)
      simp only [hS, highSize]
      ring
    have t := norm_add_le (F.V x h c - ⟨(v h).1.val + (F.lo x h c).1.val, (v h).2.val + (F.lo x h c).2.val⟩)
      ((F.lo x h c).val)
    have ee : F.V x h c - (v h).val = (F.V x h c - ⟨(v h).1.val + (F.lo x h c).1.val, (v h).2.val + (F.lo x h c).2.val⟩)
        + (F.lo x h c).val := by rw [← mid]; ring
    rw [ee]
    exact t.trans (add_le_add q.2.2.2.2 low)
  set u' : ℝ := u * (1 + 1 / 2 ^ 40) with hu'
  have u'0 : 0 ≤ u' := by positivity
  have u'u : u' ≤ 2 * u := by rw [hu']; nlinarith only [u0]
  have vS : ∀ h, ‖(v h).val‖ ≤ S h := fun h => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    rfl
  have w1 : ∀ h < N, (w h).IsFin ∧ ‖(w h).val - e1 h‖ ≤ u' ∧ ‖(w h).val‖ ≤ 1 + 2 * u := by
    intro h hh
    have t : (w h).IsFin ∧ ‖(w h).val - e1 h‖ ≤ u' := given.table1 h hh a ha
    refine ⟨t.1, t.2, ?_⟩
    have n := norm_add_le ((w h).val - e1 h) (e1 h)
    rw [sub_add_cancel] at n
    have n1 : ‖e1 h‖ = 1 := norm_root _ _
    linarith only [n, n1, t.2, u'u]
  set Tj : ℕ → ℝ := fun j => ∑ h ∈ Finset.Ico (s j) (s (j + 1)), S h with hTj
  have Tj0 : ∀ j, 0 ≤ Tj j := fun j => Finset.sum_nonneg fun h _ => S0 h
  have TjT : ∑ j ∈ Finset.range G, Tj j = T := split S
  have Tjle : ∀ j < G, Tj j ≤ T := fun j hj =>
    TjT ▸ Finset.single_le_sum (f := Tj) (fun i _ => Tj0 i) (Finset.mem_range.2 hj)
  set z : ℕ → ComplexF := fun j => groupSum M A x a j c with hz
  set k : ℝ := 4 * N * u * (1 + 1 / 2 ^ 31) with hk
  have k0 : 0 ≤ k := by positivity
  have Nr : (N : ℝ) ≤ 2 ^ 20 := by exact_mod_cast Nlt.le
  have Nr0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have Gr : (G : ℝ) ≤ 16 := by exact_mod_cast G16
  have Gr0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have ksmall : k ≤ 1 / 2 ^ 30 := by
    have h : k ≤ 4 * 2 ^ 20 * u * (1 + 1 / 2 ^ 31) := by
      rw [hk]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left Nr (by norm_num)) u0) (by positivity)
    exact h.trans (by norm_num [u])
  have k4 : k ≤ 4 * N * u + u / 2 := by
    have h : 4 * (N : ℝ) * (1 / 2 ^ 31) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right Nr (by norm_num : (0 : ℝ) ≤ 4 * (1 / 2 ^ 31))
      norm_num at this ⊢
      linarith only [this]
    have h' := mul_le_mul_of_nonneg_right h u0
    rw [hk]
    linarith only [h']
  have group : ∀ j < G, (z j).IsFin ∧
      ‖(z j).val - ∑ h ∈ Finset.Ico (s j) (s (j + 1)), (v h).val * (w h).val‖ ≤
        k * ((1 + 2 * u) * Tj j) + 8 * N * etaMin := by
    intro j hj
    set m := s (j + 1) - s j with hm
    have le := (given.start_lt j hj).le
    have le' : s j ≤ s (j + 1) := le
    have end_ : s j + m = s (j + 1) := by omega
    have mN : m ≤ N := by have := top j hj; omega
    have inside : ∀ h ∈ List.range' (s j) m, h < N := by
      intro h hh
      rw [List.mem_range'_1] at hh
      have := top j hj
      omega
    have B := group_sum_bound M (List.range' (s j) m) v w (fun h hh => (word h (inside h hh)).1)
      (fun h hh => (w1 h (inside h hh)).1) (fun h hh => (w1 h (inside h hh)).2.2)
      (by rw [List.length_range']; omega) (T := Tj j)
      (by
        rw [list_range'_sum, end_]
        exact le_of_eq rfl)
      ((Tjle j hj).trans Tsmall)
    have zz : z j = ((List.range' (s j) m).map fun h => (v h, w h)).foldl (innerStep M) (float64Zero, float64Zero) := rfl
    dsimp only at B
    rw [← zz, list_range'_sum, end_, List.length_range'] at B
    refine ⟨B.1, B.2.trans ?_⟩
    have mr : (m : ℝ) ≤ N := by exact_mod_cast mN
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith only [mr]) e0)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith only [u0]) (Tj0 j))
    rw [hk]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left mr (by norm_num)) u0) (by positivity)
  have tinyN : 2 ^ 32 * etaMin ≤ 1 / 10 ^ 300 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by norm_num)) e0) tiny_big
  have value_eq : value M A x a b c = sample M A (fun s' => groupSum M A x a (s' / A.shape.nc) (s' % A.shape.nc)) b c := rfl
  have goal_sum : ∑ h ∈ Finset.range N, ((4 * N + 3 * G + 16) * u * highSize A x h c + 2 * (F.rad x h c).val)
      = (4 * N + 3 * G + 16) * u * T + 2 * R := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [goal_sum]
  have R0 : 0 ≤ R := Finset.sum_nonneg fun h hh => (word h (Finset.mem_range.1 hh)).2.2
  have uT : 0 ≤ u * T := mul_nonneg u0 T0
  have last : ∀ X : ℝ, X ≤ (4 * N + 3 * G + 16) * u * T + 2 * R + 2 ^ 32 * etaMin →
      X ≤ (1 + 1 / 2 ^ 29) * ((4 * N + 3 * G + 16) * u * T + 2 * R) + 1 / 10 ^ 300 := by
    intro X h
    refine h.trans (add_le_add (le_mul_of_one_le_left ?_ (by norm_num)) tinyN)
    have : 0 ≤ (4 * (N : ℝ) + 3 * G + 16) * u * T :=
      mul_nonneg (mul_nonneg (by positivity) u0) T0
    linarith only [this, R0]
  cases hcx : A.complex
  · -- real field
    set w2 : ℕ → ComplexF := fun j => A.roots2 (j * A.N2 + b) with hw2
    set ts : List (ComplexF × ComplexF) := (List.range G).map fun j => (z j, w2 j) with hts
    have val_eq : value M A x a b c = (fmaFold M (ts.flatMap reOps) float64Zero, float64Zero) := by
      have nc0 := nc_pos A
      have d : ∀ j, (j * A.shape.nc + c) / A.shape.nc = j := fun j => by
        rw [Nat.mul_comm, Nat.mul_add_div nc0, Nat.div_eq_of_lt hc, Nat.add_zero]
      have md : ∀ j, (j * A.shape.nc + c) % A.shape.nc = c := fun j => by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      rw [value_eq]
      unfold sample
      rw [hcx]
      simp only [Bool.false_eq_true, if_false, d, md]
      rw [outer_ops]
    have w2f : ∀ j < G, (w2 j).IsFin := fun j hj => (given.table2 j hj b hb).1
    have w2c : ∀ j < G, ∀ h ∈ Finset.Ico (s j) (s (j + 1)), ‖(w2 j).val - root A.N2 (F.l h * b)‖ ≤ u' :=
      fun j hj h hh => (given.table2 j hj b hb).2 h hh
    have w2n : ∀ j < G, ‖(w2 j).val‖ ≤ 1 + 2 * u := by
      intro j hj
      have mem : s j ∈ Finset.Ico (s j) (s (j + 1)) := Finset.mem_Ico.2 ⟨le_rfl, given.start_lt j hj⟩
      have t := w2c j hj (s j) mem
      have n := norm_add_le ((w2 j).val - root A.N2 (F.l (s j) * b)) (root A.N2 (F.l (s j) * b))
      rw [sub_add_cancel] at n
      have n1 : ‖root A.N2 (F.l (s j) * b)‖ = 1 := norm_root _ _
      linarith only [n, n1, t, u'u]
    have fin : ∀ t ∈ ts, t.1.IsFin ∧ t.2.IsFin := by
      intro t ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
      rw [List.mem_range] at hj
      exact ⟨(group j hj).1, w2f j hj⟩
    obtain ⟨⟨l1, -⟩, f1, -, s1, -, b1, -⟩ := ops_facts ts fin
    have tl : ts.length = G := by simp [hts]
    have znorm : ∀ j < G, ‖(z j).val‖ ≤ (1 + 2 * u) * (1 + k) * Tj j + 8 * N * etaMin := by
      intro j hj
      have ex : ‖∑ h ∈ Finset.Ico (s j) (s (j + 1)), (v h).val * (w h).val‖ ≤ (1 + 2 * u) * Tj j := by
        refine (norm_sum_le _ _).trans ?_
        rw [hTj, Finset.mul_sum]
        refine Finset.sum_le_sum fun h hh => ?_
        have hN' : h < N := lt_of_lt_of_le (Finset.mem_Ico.1 hh).2 (top j hj)
        rw [norm_mul, mul_comm (1 + 2 * u)]
        exact mul_le_mul (vS h) (w1 h hN').2.2 (norm_nonneg _) (S0 h)
      have t := norm_add_le ((z j).val - ∑ h ∈ Finset.Ico (s j) (s (j + 1)), (v h).val * (w h).val)
        (∑ h ∈ Finset.Ico (s j) (s (j + 1)), (v h).val * (w h).val)
      rw [sub_add_cancel] at t
      refine t.trans ((add_le_add (group j hj).2 ex).trans (le_of_eq ?_))
      ring
    set B : ℝ := ∑ j ∈ Finset.range G, ‖(z j).val‖ * ‖(w2 j).val‖ with hB
    have Bsum : (ts.map fun t : ComplexF × ComplexF => ‖t.1.val‖ * ‖t.2.val‖).sum = B := by
      rw [hts, List.map_map]; exact list_range_sum _ G
    have Ble : B ≤ (1 + 2 * u) * ((1 + 2 * u) * (1 + k) * T + 2 ^ 27 * etaMin) := by
      have each : ∀ j ∈ Finset.range G, ‖(z j).val‖ * ‖(w2 j).val‖ ≤
          (1 + 2 * u) * ((1 + 2 * u) * (1 + k) * Tj j + 8 * N * etaMin) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [mul_comm (1 + 2 * u)]
        refine mul_le_mul (znorm j hj) (w2n j hj) (norm_nonneg _) ?_
        exact add_nonneg (mul_nonneg (mul_nonneg (by linarith only [u0]) (by linarith only [k0])) (Tj0 j))
          (mul_nonneg (by positivity) e0)
      refine (Finset.sum_le_sum each).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, TjT, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith only [u0])
      have h1 : (G : ℝ) * (8 * N) ≤ 2 ^ 27 := by
        have := mul_le_mul Gr (mul_le_mul_of_nonneg_left Nr (by norm_num : (0 : ℝ) ≤ 8)) (by positivity)
          (by norm_num : (0 : ℝ) ≤ 16)
        exact this.trans (by norm_num)
      have := mul_le_mul_of_nonneg_right h1 e0
      linarith only [this]
    have Bfine : B ≤ (1 + 1 / 2 ^ 28) * T + 2 ^ 28 * etaMin := by
      refine Ble.trans ?_
      have c1 : (1 + 2 * u) * ((1 + 2 * u) * (1 + k)) ≤ 1 + 1 / 2 ^ 28 := by
        have h1 : (1 + k) ≤ 1 + 1 / 2 ^ 30 := by linarith only [ksmall]
        have h2 : (1 + 2 * u) * ((1 + 2 * u) * (1 + k)) ≤ (1 + 2 * u) * ((1 + 2 * u) * (1 + 1 / 2 ^ 30)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by linarith only [u0])) (by linarith only [u0])
        exact h2.trans (by norm_num [u])
      have c2 : (1 + 2 * u) * 2 ^ 27 ≤ 2 ^ 28 := by
        have : (1 + 2 * u) ≤ 2 := by linarith only [u1]
        calc (1 + 2 * u) * 2 ^ 27 ≤ 2 * 2 ^ 27 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = 2 ^ 28 := by norm_num
      have a1 := mul_le_mul_of_nonneg_right c1 T0
      have a2 := mul_le_mul_of_nonneg_right c2 e0
      linarith only [a1, a2]
    have Bbig : B ≤ 10 ^ 300 := by
      have h1 : (2 : ℝ) ^ 28 * etaMin ≤ 1 := by
        have := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by norm_num : 28 ≤ 40)) e0) tiny_big
        refine this.trans ?_
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      have h2 : (1 + 1 / 2 ^ 28) * T ≤ 2 * 10 ^ 170 :=
        mul_le_mul (by norm_num) Tsmall T0 (by norm_num)
      have h3 : (2 : ℝ) * 10 ^ 170 + 1 ≤ 10 ^ 171 := by
        have one : (1 : ℝ) ≤ 10 ^ 170 := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        generalize (10 : ℝ) ^ 170 = P at one ⊢
        linarith only [one]
      exact Bfine.trans ((add_le_add h2 h1).trans (h3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    have len : (ts.flatMap reOps).length ≤ 2 ^ 21 := by
      rw [l1, tl]
      have : 2 * 16 ≤ 2 ^ 21 := by norm_num
      omega
    have outer := fmaFold_zero M (ts.flatMap reOps) f1 len (b1.trans (le_of_eq Bsum)) Bbig
    rw [l1, tl, s1] at outer
    have sum : (ts.map fun t : ComplexF × ComplexF => t.1.val * t.2.val).sum
        = ∑ j ∈ Finset.range G, (z j).val * (w2 j).val := by
      rw [hts, List.map_map]; exact list_range_sum _ G
    rw [sum] at outer
    rw [val_eq]
    refine ⟨⟨outer.1, trivial⟩, ?_⟩
    set r := fmaFold M (ts.flatMap reOps) float64Zero with hr
    set W := ∑ j ∈ Finset.range G, (z j).val * (w2 j).val with hW
    set E := ∑ h ∈ Finset.range N, F.V x h c * root A.N1 (F.n h * a) * root A.N2 (F.l h * b) with hE
    have rv : ComplexF.val (r, float64Zero) = (r.val : ℂ) := by
      apply Complex.ext <;> simp [ComplexF.val, float64Zero, Float64Val.val]
    have ev : exactSum A F x a b c = (E.re : ℂ) := by
      unfold exactSum
      rw [hcx]
      rfl
    rw [rv, ev, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine last _ ?_
    have diff : ‖W - E‖ ≤ (1 + 2 * u) * (k * ((1 + 2 * u) * T) + 2 ^ 27 * etaMin) + 5 * u * T + R := by
      have E' : E = ∑ j ∈ Finset.range G, ∑ h ∈ Finset.Ico (s j) (s (j + 1)),
          F.V x h c * e1 h * root A.N2 (F.l h * b) := (split _).symm
      have dec : W - E = ∑ j ∈ Finset.range G,
          (((z j).val - ∑ h ∈ Finset.Ico (s j) (s (j + 1)), (v h).val * (w h).val) * (w2 j).val
            + ∑ h ∈ Finset.Ico (s j) (s (j + 1)),
              ((v h).val * (w h).val * (w2 j).val - F.V x h c * e1 h * root A.N2 (F.l h * b))) := by
        rw [hW, E', ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]
        ring
      have each : ∀ j ∈ Finset.range G,
          ‖((z j).val - ∑ h ∈ Finset.Ico (s j) (s (j + 1)), (v h).val * (w h).val) * (w2 j).val
            + ∑ h ∈ Finset.Ico (s j) (s (j + 1)),
              ((v h).val * (w h).val * (w2 j).val - F.V x h c * e1 h * root A.N2 (F.l h * b))‖
          ≤ (1 + 2 * u) * (k * ((1 + 2 * u) * Tj j) + 8 * N * etaMin)
            + ∑ h ∈ Finset.Ico (s j) (s (j + 1)), (5 * u * S h + ρ h) := by
        intro j hj
        rw [Finset.mem_range] at hj
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, mul_comm (1 + 2 * u)]
          refine mul_le_mul (group j hj).2 (w2n j hj) (norm_nonneg _) ?_
          exact add_nonneg (mul_nonneg k0 (mul_nonneg (by linarith only [u0]) (Tj0 j)))
            (mul_nonneg (by positivity) e0)
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
          have hN' : h < N := lt_of_lt_of_le (Finset.mem_Ico.1 hh).2 (top j hj)
          set e2 := root A.N2 (F.l h * b) with he2
          have n2 : ‖e2‖ = 1 := norm_root _ _
          have n1 : ‖e1 h‖ = 1 := norm_root _ _
          have d2 : ‖(w2 j).val - e2‖ ≤ u' := w2c j hj h hh
          have three : (v h).val * (w h).val * (w2 j).val - F.V x h c * e1 h * e2
              = (v h).val * (w h).val * ((w2 j).val - e2) + (v h).val * ((w h).val - e1 h) * e2
                + ((v h).val - F.V x h c) * (e1 h * e2) := by ring
          rw [three]
          refine (norm_add₃_le).trans ?_
          have p1 : ‖(v h).val * (w h).val * ((w2 j).val - e2)‖ ≤ S h * (1 + 2 * u) * u' := by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul (vS h) (w1 h hN').2.2 (norm_nonneg _) (S0 h)) d2 (norm_nonneg _)
              (mul_nonneg (S0 h) (by linarith only [u0]))
          have p2 : ‖(v h).val * ((w h).val - e1 h) * e2‖ ≤ S h * u' := by
            rw [norm_mul, norm_mul, n2, mul_one]
            exact mul_le_mul (vS h) (w1 h hN').2.1 (norm_nonneg _) (S0 h)
          have p3 : ‖((v h).val - F.V x h c) * (e1 h * e2)‖ ≤ ρ h + 2 * u * S h := by
            rw [norm_mul, norm_mul, n1, n2, mul_one, mul_one, norm_sub_rev]
            exact (word h hN').2.1
          have c : (1 + 2 * u) * u' + u' ≤ 3 * u := by
            have h1 : u' ≤ (1 + 1 / 2 ^ 40) * u := le_of_eq (by rw [hu']; ring)
            have h2 : (2 + 2 * u) * u' ≤ (2 + 2 * u) * ((1 + 1 / 2 ^ 40) * u) :=
              mul_le_mul_of_nonneg_left h1 (by linarith only [u0])
            have h3 : (2 + 2 * u) * (1 + 1 / 2 ^ 40) ≤ 3 := by
              have : (2 + 2 * u) ≤ 2 + 2 / 10 ^ 6 := by linarith only [u1]
              exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
            have h4 := mul_le_mul_of_nonneg_right h3 u0
            linarith only [h2, h4]
          have c' := mul_le_mul_of_nonneg_left c (S0 h)
          linarith only [p1, p2, p3, c']
      rw [dec]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum each).trans ?_)
      rw [Finset.sum_add_distrib, split, Finset.sum_add_distrib (s := Finset.range N), ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_add_distrib (s := Finset.range G), ← Finset.mul_sum, ← Finset.mul_sum, TjT,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hT, ← hR]
      have h1 : (G : ℝ) * (8 * N * etaMin) ≤ 2 ^ 27 * etaMin := by
        have := mul_le_mul Gr (mul_le_mul_of_nonneg_left Nr (by norm_num : (0 : ℝ) ≤ 8)) (by positivity)
          (by norm_num : (0 : ℝ) ≤ 16)
        have := mul_le_mul_of_nonneg_right (this.trans (by norm_num : (16 : ℝ) * (8 * 2 ^ 20) ≤ 2 ^ 27)) e0
        linarith only [this]
      have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (k * ((1 + 2 * u) * T))) h1)
        (by linarith only [u0] : (0 : ℝ) ≤ 1 + 2 * u)
      linarith only [h2]
    have coef : (1 + 2 * u) * ((1 + 2 * u) * k) ≤ 4 * N * u + u := by
      have h1 : (1 + 2 * u) * ((1 + 2 * u) * k) = k + (4 * u + 4 * u * u) * k := by ring
      have h2 : (4 * u + 4 * u * u) * k ≤ u / 2 := by
        have a : 4 * u + 4 * u * u ≤ 8 * u := by
          have := mul_le_mul_of_nonneg_left (by linarith only [u1] : u ≤ 1) u0
          linarith only [this]
        have b' := mul_le_mul a ksmall k0 (by linarith only [u0])
        exact b'.trans (by norm_num [u])
      linarith only [h1, h2, k4]
    have out_err : 2 * (G : ℝ) * u * (1 + 1 / 2 ^ 31) * B ≤ (2 * G + 1) * u * T + 2 ^ 28 * etaMin := by
      have g1 : 2 * (G : ℝ) * u * (1 + 1 / 2 ^ 31) ≤ 1 := by
        have h1 : 2 * (G : ℝ) * u ≤ 2 * 16 * u :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Gr (by norm_num)) u0
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by norm_num [u])
      have g2 : 2 * (G : ℝ) * (1 + 1 / 2 ^ 31) * (1 + 1 / 2 ^ 28) ≤ 2 * G + 1 := by
        have h1 : (1 + 1 / 2 ^ 31) * (1 + 1 / 2 ^ 28) ≤ (1 : ℝ) + 1 / 2 ^ 27 := by norm_num
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * G)
        linarith only [h2, Gr]
      have s1' := mul_le_mul_of_nonneg_left Bfine
        (by positivity : (0 : ℝ) ≤ 2 * (G : ℝ) * u * (1 + 1 / 2 ^ 31))
      have s2' := mul_le_mul_of_nonneg_right g2 uT
      have s3' := mul_le_mul_of_nonneg_right g1 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 28) e0)
      linarith only [s1', s2', s3']
    have tri : |r.val - E.re| ≤ |r.val - W.re| + ‖W - E‖ := by
      have h1 := abs_add_le (r.val - W.re) (W.re - E.re)
      rw [sub_add_sub_cancel] at h1
      have h2 := Complex.abs_re_le_norm (W - E)
      rw [Complex.sub_re] at h2
      exact h1.trans (add_le_add le_rfl h2)
    refine tri.trans ((add_le_add outer.2 diff).trans ?_)
    have c1 := mul_le_mul_of_nonneg_right coef T0
    have c2 : (1 + 2 * u) * (2 ^ 27 * etaMin) ≤ 2 ^ 28 * etaMin := by
      have : (1 + 2 * u) ≤ 2 := by linarith only [u1]
      have := mul_le_mul_of_nonneg_right this (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ 27) e0)
      linarith only [this]
    have c3 : 2 * (2 * (G : ℝ)) * etaMin ≤ 64 * etaMin :=
      mul_le_mul_of_nonneg_right (by linarith only [Gr]) e0
    have c4 : (0 : ℝ) ≤ u * T * (G + 9) := mul_nonneg uT (by positivity)
    push_cast
    linarith only [out_err, c1, c2, c3, c4, R0, e0]
  · -- complex field: one group
    have G1 : G = 1 := given.complex_one hcx
    have s0 : s 0 = 0 := given.start_zero
    have s1 : s 1 = N := by rw [← G1]; exact given.start_last
    have val_eq : value M A x a b c = z 0 := by
      rw [value_eq]
      unfold sample
      rw [hcx]
      simp only [if_true, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc, hz]
    have g0 := group 0 (by omega)
    rw [val_eq]
    refine ⟨g0.1, ?_⟩
    have ev : exactSum A F x a b c = ∑ h ∈ Finset.range N, F.V x h c * e1 h := by
      unfold exactSum
      rw [hcx]
      rfl
    have I0 : Finset.Ico (s 0) (s (0 + 1)) = Finset.range N := by
      rw [zero_add, s0, s1, Finset.range_eq_Ico]
    have T00 : Tj 0 = T := by simp only [hTj, I0, hT]
    rw [ev]
    refine last _ ?_
    have g2 := g0.2
    rw [I0, T00] at g2
    have rest : ‖∑ h ∈ Finset.range N, (v h).val * (w h).val - ∑ h ∈ Finset.range N, F.V x h c * e1 h‖
        ≤ 4 * u * T + R := by
      rw [← Finset.sum_sub_distrib]
      have each : ∀ h ∈ Finset.range N, ‖(v h).val * (w h).val - F.V x h c * e1 h‖ ≤ 4 * u * S h + ρ h := by
        intro h hh
        rw [Finset.mem_range] at hh
        have two : (v h).val * (w h).val - F.V x h c * e1 h
            = (v h).val * ((w h).val - e1 h) + ((v h).val - F.V x h c) * e1 h := by ring
        rw [two]
        refine (norm_add_le _ _).trans ?_
        have n1 : ‖e1 h‖ = 1 := norm_root _ _
        have p1 : ‖(v h).val * ((w h).val - e1 h)‖ ≤ S h * u' := by
          rw [norm_mul]
          exact mul_le_mul (vS h) (w1 h hh).2.1 (norm_nonneg _) (S0 h)
        have p2 : ‖((v h).val - F.V x h c) * e1 h‖ ≤ ρ h + 2 * u * S h := by
          rw [norm_mul, n1, mul_one, norm_sub_rev]
          exact (word h hh).2.1
        have c' := mul_le_mul_of_nonneg_left u'u (S0 h)
        linarith only [p1, p2, c']
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum each).trans (le_of_eq ?_))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have coef : k * (1 + 2 * u) ≤ 4 * N * u + u := by
      have h2 : k * (2 * u) ≤ u / 2 := by
        have := mul_le_mul_of_nonneg_right ksmall (by linarith only [u0] : (0 : ℝ) ≤ 2 * u)
        have e : (1 : ℝ) / 2 ^ 30 * (2 * u) ≤ u / 2 := by
          have h := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 30 * 2 ≤ 1 / 2) u0
          linarith only [h]
        exact this.trans e
      have h1 : k * (1 + 2 * u) = k + k * (2 * u) := by ring
      linarith only [h1, h2, k4]
    have c1 := mul_le_mul_of_nonneg_right coef T0
    have tri := norm_add_le ((z 0).val - ∑ h ∈ Finset.range N, (v h).val * (w h).val)
      (∑ h ∈ Finset.range N, (v h).val * (w h).val - ∑ h ∈ Finset.range N, F.V x h c * e1 h)
    rw [sub_add_sub_cancel] at tri
    refine tri.trans ((add_le_add g2 rest).trans ?_)
    have c2 : 8 * (N : ℝ) * etaMin ≤ 2 ^ 32 * etaMin :=
      mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left Nr (by norm_num)) (by norm_num)) e0
    have c4 : (0 : ℝ) ≤ u * T * (3 * G + 11) := mul_nonneg uT (by positivity)
    linarith only [c1, c2, c4, R0]

/-! ## The contract of `sampled_extremes` -/

private lemma value_real (M : ArithModel) (A : Arguments) (h : A.complex = false) (x a b c : ℕ) :
    (value M A x a b c).2 = float64Zero := by
  unfold value sample
  rw [h]
  rfl

private lemma lit_one_ne (M : ArithModel) : lit M 1 ≠ float64Zero := by
  intro h
  have one : (lit M 1).val = 1 := by
    rw [(lit_val M (x := 1) (by rw [abs_one]; exact le_omega (one_le_pow₀ (by norm_num)))).2, rn_one]
  rw [h] at one
  exact zero_ne_one one

/-- **`sampled_extremes`.**

(K1), any pass: where `err` is finite (`Moderate`), the computed field `value` is finite and differs from the exact sum
by at most `(1 + 2^-29) sum_h ((4n + 3G + 16) u |h|_1 + 2 rho) + 10^-300`.

`mode = 1`: the first entry becomes 1 if some sample fails, otherwise the array stays as it was. If a zero is left,
then at every sample the tested components are finite and (K2) holds: `|g'| <= U (1 + 1000 u) + 10^-150` for a vector
(length; `U` finite) and for a matrix (operator norm; `U` is then finite), and for a symmetric matrix
`L - t <= v g'' v <= U + t` for unit `v`, with `t = 500 u (|U| + |L|) + 10^-150` (`U`, `L` are then finite).

`mode = 0` writes only proposals: nothing is claimed.

Where a zero is read: the page says that the array holds zeros at the start; then `out' 0 = float64Zero` says that no
thread has written. The proof needs no assumption on `out`. -/
theorem sampled_extremes.contract (M : ArithModel) (A : Arguments) (F : Field) (given : Assumed A F)
    {out out' : ℕ → Float64Val} (ran : out' ∈ sampled_extremes M A out) :
    (∀ x < A.n_points, ∀ c < A.shape.nc, Moderate A F x c → ∀ a < A.N1, ∀ b < A.N2,
      (value M A x a b c).IsFin ∧ ‖(value M A x a b c).val - exactSum A F x a b c‖ ≤
        (1 + 1 / 2 ^ 29) * (∑ h ∈ Finset.range A.n_harm,
          ((4 * A.n_harm + 3 * A.n_groups + 16) * u * highSize A x h c + 2 * (F.rad x h c).val)) + 1 / 10 ^ 300) ∧
    (A.mode = 1 →
      (allPass M A → out' = out) ∧ (¬ allPass M A → out' = Function.update out 0 (lit M 1)) ∧
      (out' 0 = float64Zero → ∀ x < A.n_points, ∀ a < A.N1, ∀ b < A.N2,
        let g := value M A x a b
        (A.shape = .vector → (∀ c < 3, (g c).IsFin) ∧ (A.upper.IsFin →
          Real.sqrt (∑ c ∈ Finset.range 3, ‖(g c).val‖ ^ 2) ≤ A.upper.val * (1 + 1000 * u) + 1 / 10 ^ 150)) ∧
        (A.shape = .matrix → (∀ c < 9, (g c).IsFin) ∧ A.upper.IsFin ∧ ∀ v : Fin 3 → ℂ,
          Real.sqrt (∑ r : Fin 3, ‖∑ s : Fin 3, (g (3 * r.val + s.val)).val * v s‖ ^ 2)
            ≤ (A.upper.val * (1 + 1000 * u) + 1 / 10 ^ 150) * Real.sqrt (∑ s, ‖v s‖ ^ 2)) ∧
        (A.shape = .symmetric → (∀ c ∈ [0, 1, 2, 4, 5, 8], (g c).IsFin) ∧ A.upper.IsFin ∧ A.lower.IsFin ∧
          ∀ v : Fin 3 → ℝ, ∑ r, v r ^ 2 = 1 →
            let q := ∑ r : Fin 3, ∑ s : Fin 3, v r * (g (3 * min r.val s.val + max r.val s.val)).1.val * v s
            let t := 500 * u * (|A.upper.val| + |A.lower.val|) + 1 / 10 ^ 150
            A.lower.val - t ≤ q ∧ q ≤ A.upper.val + t))) := by
  refine ⟨fun x hx c hc moderate a ha b hb => field_error M A F given hx ha hb hc moderate, fun mode => ?_⟩
  have res := result_eq M A given.complex_one mode ran
  refine ⟨res.1, res.2, fun stays x hx a ha b hb => ?_⟩
  intro g
  have all : allPass M A := by
    by_contra h
    rw [res.2 h, Function.update_self] at stays
    exact lit_one_ne M stays
  have T : test M A g := all x hx a ha b hb
  unfold test at T
  refine ⟨fun shape => ?_, fun shape => ?_, fun shape => ?_⟩
  · rw [shape] at T
    have h := vector_passes M g T
    exact ⟨h.1, fun fu => h.2 fu (given.upper_nonneg mode (by rw [shape]; exact fun h => nomatch h))⟩
  · rw [shape] at T
    have h := matrix_passes M A g (fun real c _ => value_real M A real x a b c) T
    exact ⟨h.1, h.2.1, h.2.2 (given.upper_nonneg mode (by rw [shape]; exact fun h => nomatch h))⟩
  · rw [shape] at T
    have h := symmetric_passes M g T.1 T.2
    have real := value_real M A (given.symmetric_real shape) x a b
    exact ⟨fun c hc => ⟨h.1 c hc, by rw [real c]; trivial⟩, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## All assumptions at once -/

private lemma add_exact (M : ArithModel) {a b c : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin)
    (h : a.val + b.val = c.val) : M.add_rn a b = c := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hc
  rw [add_rn_finite M ha hb, h]
  exact roundRNVal_eq_finite_of_rn_eq M hv (rn_of_isFloat64 M hv)

private lemma sub_exact (M : ArithModel) {a b c : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin)
    (h : a.val - b.val = c.val) : M.sub_rn a b = c := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hc
  rw [sub_rn_finite M ha hb, h]
  exact roundRNVal_eq_finite_of_rn_eq M hv (rn_of_isFloat64 M hv)

private lemma mul_exact (M : ArithModel) {a b c : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin)
    (h : a.val * b.val = c.val) : M.mul_rn a b = c := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hc
  rw [mul_rn_finite M ha hb, h]
  exact roundRNVal_eq_finite_of_rn_eq M hv (rn_of_isFloat64 M hv)

private lemma fma_exact (M : ArithModel) {a b c d : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin)
    (hd : d.IsFin) (h : a.val * b.val + c.val = d.val) : M.fma_rn a b c = d := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hd
  rw [fma_rn_finite M ha hb hc, h]
  exact roundRNVal_eq_finite_of_rn_eq M hv (rn_of_isFloat64 M hv)

private lemma zero_val : float64Zero.val = 0 := rfl

private lemma zero_neg : float64Zero.neg.IsFin ∧ float64Zero.neg.val = 0 :=
  ⟨isFin_neg_iff.2 trivial, by rw [val_neg, zero_val, neg_zero]⟩

private lemma small_const (M : ArithModel) {k : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1 / 4) :
    (lit M k).IsFin ∧ 0 ≤ (lit M k).val ∧ (lit M k).val ≤ 1 / 3 := by
  have h := lit_val M (x := k) (by
    rw [abs_of_nonneg k0]
    exact le_omega (k1.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))))
  refine ⟨h.1, h.2 ▸ rn_nonneg M k0, h.2 ▸ ?_⟩
  have r := rn_le M k0
  have e : etaMin ≤ 1 / 100 := by
    have : etaMin ≤ 2 ^ (-7 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact this.trans (by norm_num)
  have u1 : u ≤ 1 / 100 := by norm_num [u]
  have := mul_le_mul (show 1 + u ≤ 101 / 100 by linarith only [u1]) k1 k0 (by norm_num)
  linarith only [r, this, e]

/-- The two tests of `hermitian_positive` at the unit matrix: the right-hand sides are below 1. -/
private lemma below_one (M : ArithModel) {k t : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1 / 4) (t0 : 0 ≤ t) (t1 : t ≤ 1 / 4) :
    (M.fma_rn float64One (lit M k) (lit M t)).lt float64One := by
  obtain ⟨fk, k0', k1'⟩ := small_const M k0 k1
  obtain ⟨ft, t0', t1'⟩ := small_const M t0 t1
  have one : float64One.val = 1 := val_float64One
  set x := float64One.val * (lit M k).val + (lit M t).val with hx
  have x0 : 0 ≤ x := by rw [hx, one]; linarith only [k0', t0']
  have x1 : x ≤ 2 / 3 := by rw [hx, one]; linarith only [k1', t1']
  have r : M.rn x ≤ 3 / 4 := by
    have r := rn_le M x0
    have e : etaMin ≤ 1 / 100 := by
      have : etaMin ≤ 2 ^ (-7 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact this.trans (by norm_num)
    have u1 : u ≤ 1 / 100 := by norm_num [u]
    have := mul_le_mul (show 1 + u ≤ 101 / 100 by linarith only [u1]) x1 x0 (by norm_num)
    linarith only [r, this, e]
  have fin : (M.fma_rn float64One (lit M k) (lit M t)).IsFin := by
    rw [fma_rn_finite M isFin_float64One fk ft, ← hx]
    refine (roundRNVal_isFin_iff M).2 (le_omega ?_)
    rw [abs_of_nonneg (rn_nonneg M x0)]
    exact r.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))
  have v := fma_rn_val M fin
  rw [← hx] at v
  obtain ⟨y, hy, e⟩ := exists_finite_of_isFin fin
  rw [e] at v ⊢
  change y < 1
  change y = M.rn x at v
  linarith only [v, r]

/-- The unit matrix passes, with any rounding. -/
theorem hermitian_positive.example (M : ArithModel) :
    hermitian_positive M float64One float64One float64One (float64Zero, float64Zero) (float64Zero, float64Zero)
      (float64Zero, float64Zero) := by
  have z : float64Zero.IsFin := trivial
  have o : float64One.IsFin := isFin_float64One
  have t : float64Two.IsFin := isFin_float64Two
  have zv : float64Zero.val = 0 := rfl
  have ov : float64One.val = 1 := val_float64One
  have tv : float64Two.val = 2 := val_float64Two
  have m00 : M.mul_rn float64Zero float64Zero = float64Zero := mul_exact M z z z (by simp [zv])
  have m10 : M.mul_rn float64One float64Zero = float64Zero := mul_exact M o z z (by simp [zv])
  have m11 : M.mul_rn float64One float64One = float64One := mul_exact M o o o (by simp [ov])
  have m20 : M.mul_rn float64Two float64Zero = float64Zero := mul_exact M t z z (by simp [zv])
  have a00 : M.add_rn float64Zero float64Zero = float64Zero := add_exact M z z z (by simp [zv])
  have a10 : M.add_rn float64One float64Zero = float64One := add_exact M o z o (by simp [zv])
  have s00 : M.sub_rn float64Zero float64Zero = float64Zero := sub_exact M z z z (by simp [zv])
  have s10 : M.sub_rn float64One float64Zero = float64One := sub_exact M o z o (by simp [zv])
  have az : float64Zero.abs = float64Zero := by simp [float64Zero, Float64Val.abs]
  have ao : float64One.abs = float64One := by simp [float64One, Float64Val.abs]
  rw [hermitian_positive_def]
  dsimp only
  simp only [m00, m10, m11, m20, a00, a10, s00, s10, az, ao]
  refine ⟨?_, below_one M (mul_nonneg (by norm_num) u_nonneg) (by norm_num [u]) (by positivity) ?_,
    below_one M (mul_nonneg (by norm_num) u_nonneg) (by norm_num [u]) (by positivity) ?_⟩
  · have : float64Zero.val < float64One.val := by rw [zv, ov]; norm_num
    exact this
  all_goals
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-- A real vector field, one harmonic and one group, one point and one angle of each kind; everything is 0, `U = 1`. -/
private def exampleArguments : Arguments where
  shape := .vector
  complex := false
  V := fun _ => (float64Zero, float64Zero)
  roots1 := fun _ => (float64One, float64Zero)
  roots2 := fun _ => (float64One, float64Zero)
  group_start := fun j => j
  n_harm := 1
  n_groups := 1
  N1 := 1
  N2 := 1
  mode := 1
  upper := float64One
  lower := float64Zero
  n_points := 1

private def exampleField : Field where
  V := fun _ _ _ => 0
  lo := fun _ _ _ => (float64Zero, float64Zero)
  rad := fun _ _ _ => float64Zero
  n := fun _ => 0
  l := fun _ => 0

open NSOrbit.Rnd1b in
private lemma example_ball :
    EnclosesC ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩ 0 := by
  refine ⟨nonNegOrInf_zero, ?_⟩
  have d : Real.sqrt (partErrSq float64Zero float64Zero (0 : ℂ).re + partErrSq float64Zero float64Zero (0 : ℂ).im) = 0 := by
    simp [partErrSq, float64Zero]
  have s : ∀ dl, WideSizeCond 0 0 0 dl := fun dl =>
    ⟨isFloat64_zero, isFloat64_zero, isFloat64_zero, le_rfl, Or.inl (by simp)⟩
  change (0 : ℝ) ≤ 0 ∧ Real.sqrt (partErrSq float64Zero float64Zero (0 : ℂ).re
      + partErrSq float64Zero float64Zero (0 : ℂ).im) ≤ 0 ∧ WideSizeCond 0 0 0 _ ∧ WideSizeCond 0 0 0 _
  exact ⟨le_rfl, d.le, s _, s _⟩

private lemma example_root : ComplexF.IsFin (float64One, float64Zero) ∧
    ‖ComplexF.val (float64One, float64Zero) - root 1 (0 * (0 : ℕ))‖ ≤ u * (1 + 1 / 2 ^ 40) := by
  refine ⟨⟨isFin_float64One, trivial⟩, ?_⟩
  have v : ComplexF.val (float64One, float64Zero) = 1 := by
    apply Complex.ext <;> simp [ComplexF.val, val_float64One, zero_val]
  have r : root 1 (0 * (0 : ℕ)) = 1 := by simp [root]
  rw [v, r, sub_self, norm_zero]
  exact mul_nonneg u_nonneg (by positivity)

private lemma example_assumed : Assumed exampleArguments exampleField where
  groups_le := by decide
  n_lt := by norm_num [exampleArguments]
  start_zero := rfl
  start_last := rfl
  start_lt := fun j _ => Nat.lt_succ_self j
  complex_one := fun _ => rfl
  symmetric_real := fun _ => rfl
  table1 := by
    intro h hh a ha
    obtain rfl : h = 0 := Nat.lt_one_iff.1 hh
    obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
    exact example_root
  table2 := by
    intro j hj b hb
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    obtain rfl : b = 0 := Nat.lt_one_iff.1 hb
    exact ⟨example_root.1, fun _ _ => example_root.2⟩
  balls := fun _ _ _ _ _ _ => example_ball
  upper_nonneg := fun _ _ => by
    change (0 : ℝ) ≤ float64One.val
    rw [val_float64One]; norm_num

private lemma example_value (M : ArithModel) : ∀ c < 3,
    value M exampleArguments 0 0 0 c = (float64Zero, float64Zero) := by
  intro c hc
  have z : float64Zero.IsFin := trivial
  have o : float64One.IsFin := isFin_float64One
  have ov : float64One.val = 1 := val_float64One
  have f1 : M.fma_rn float64Zero float64One float64Zero = float64Zero := fma_exact M z o z z (by simp [zero_val])
  have f2 : M.fma_rn float64Zero.neg float64Zero float64Zero = float64Zero :=
    fma_exact M zero_neg.1 z z z (by simp [zero_val])
  have f3 : M.fma_rn float64Zero float64Zero float64Zero = float64Zero := fma_exact M z z z z (by simp [zero_val])
  have group : groupSum M exampleArguments 0 0 0 c = (float64Zero, float64Zero) := by
    change innerStep M (float64Zero, float64Zero) ((float64Zero, float64Zero), (float64One, float64Zero))
      = (float64Zero, float64Zero)
    simp only [innerStep, f1, f2, f3]
  have d : (0 * 3 + c) / 3 = 0 := by omega
  have md : (0 * 3 + c) % 3 = c := by omega
  change (M.fma_rn (groupSum M exampleArguments 0 0 ((0 * 3 + c) / 3) ((0 * 3 + c) % 3)).2.neg float64Zero
      (M.fma_rn (groupSum M exampleArguments 0 0 ((0 * 3 + c) / 3) ((0 * 3 + c) % 3)).1 float64One float64Zero),
    float64Zero) = (float64Zero, float64Zero)
  rw [d, md, group]
  simp only [f1, f2]

/-- All assumptions hold at once, also `Moderate`, and the second pass of this launch leaves the zero. -/
theorem sampled_extremes.example (M : ArithModel) :
    Assumed exampleArguments exampleField ∧ Moderate exampleArguments exampleField 0 0 ∧
    exampleArguments.mode = 1 ∧
    (fun _ => float64Zero) ∈ sampled_extremes M exampleArguments (fun _ => float64Zero) := by
  have z : float64Zero.IsFin := trivial
  refine ⟨example_assumed, ⟨fun _ _ => ⟨⟨z, z⟩, z⟩, ?_⟩, rfl, ?_⟩
  · have : ∀ h, highSize exampleArguments 0 h 0 = 0 := fun h => by
      change |float64Zero.val| + |float64Zero.val| = 0
      simp [zero_val]
    simp only [this, Finset.sum_const_zero]
    positivity
  · obtain ⟨r, hr⟩ := exists_result M exampleArguments (fun _ => float64Zero)
    have all : allPass M exampleArguments := by
      intro x hx a ha b hb
      obtain rfl : x = 0 := Nat.lt_one_iff.1 hx
      obtain rfl : a = 0 := Nat.lt_one_iff.1 ha
      obtain rfl : b = 0 := Nat.lt_one_iff.1 hb
      have m00 : M.mul_rn float64Zero float64Zero = float64Zero := mul_exact M z z z (by simp [zero_val])
      have a00 : M.add_rn float64Zero float64Zero = float64Zero := add_exact M z z z (by simp [zero_val])
      have m11 : M.mul_rn float64One float64One = float64One :=
        mul_exact M isFin_float64One isFin_float64One isFin_float64One (by simp [val_float64One])
      have s : squareSum M (value M exampleArguments 0 0 0) = float64Zero := by
        simp only [squareSum, List.foldl_cons, List.foldl_nil, example_value M 0 (by norm_num),
          example_value M 1 (by norm_num), example_value M 2 (by norm_num), m00, a00]
      change (squareSum M (value M exampleArguments 0 0 0)).lt (M.mul_rn float64One float64One)
      rw [s, m11]
      change float64Zero.val < float64One.val
      rw [zero_val, val_float64One]
      norm_num
    have := (result_eq M exampleArguments (fun _ => rfl) rfl hr).1 all
    rwa [this] at hr

end cells.kernels.sampled_bound
