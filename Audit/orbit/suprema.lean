import Audit.orbit.box
import NSOrbit.Proofs.Sup04Main

/-! `orbit/suprema.py`: the step of `cell_lp` (lines 203-213, the numbers of samples, and 238-239, the sum of the upper
ends) and of `cell_suprema` (lines 78-94, 107-108, 117-119 and 124), in this order. The page is `suprema.md`.
The card is taken as in `Audit/Common`: the modulus with `4u`, square and root rounded once. -/

namespace orbit.suprema

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common orbit.box
open FmaLemmas (ProductNonNeg)
open arith.kernels.fma_product (width)

/-! ## `cell_lp`, lines 203-213: the numbers of samples -/

/-- Lines 207-213: the numbers of samples of a family `l` whose keys have `|j1| ≤ k1` and `|j2| ≤ k2`: the number of
values of the first angle, the second entry of the call of `torus_matrix`, and the third. -/
def torus_n (l : ℤ) (k1 k2 : ℕ) : ℕ × ℕ × ℕ :=
  if l = 0 then (4 * k1 + 1, 1, 1) else if l < 0 then (1, 4 * k2 + 1, 4 * k2 + 1) else (4 * k1 + 1, 4 * l.toNat, 2)

/-- Lines 214, 215, 223: the number of values of the one angle: half of the number of samples if the family has
`l ≥ 1` (two values of the other angle), else the whole number. -/
def n_phi (l : ℤ) (k1 k2 : ℕ) : ℕ := (torus_n l k1 k2).1 * (torus_n l k1 k2).2.2 / (1 + if 0 < l then 1 else 0)

/-- The one angle of a family has more than `4 k` values, `k` its largest key in that angle; for `l ≥ 1` the two values
of the other angle give `l a2 = 0` and `π/2`. -/
theorem cell_lp.numbers (l : ℤ) (k1 k2 : ℕ) :
    (l = 0 → n_phi l k1 k2 = 4 * k1 + 1) ∧ (l < 0 → n_phi l k1 k2 = 4 * k2 + 1) ∧
    (0 < l → n_phi l k1 k2 = 4 * k1 + 1 ∧ (torus_n l k1 k2).2.2 = 2 ∧
      ∀ s2 : Fin 2, (l : ℝ) * (2 * Real.pi * s2.val / (torus_n l k1 k2).2.1) = s2.val * (Real.pi / 2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; simp [n_phi, torus_n]
  · have h0 : l ≠ 0 := h.ne
    have h1 : ¬ 0 < l := not_lt.2 h.le
    simp [n_phi, torus_n, h, h0, h1]
  · have h0 : l ≠ 0 := h.ne'
    have h1 : ¬ l < 0 := not_lt.2 h.le
    refine ⟨?_, by simp [torus_n, h0, h1], fun s2 => ?_⟩
    · simp only [n_phi, torus_n, if_neg h0, if_neg h1, if_pos h]
      omega
    · have e : (torus_n l k1 k2).2.1 = 4 * l.toNat := by simp [torus_n, h0, h1]
      have c : ((l.toNat : ℕ) : ℝ) = (l : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h.le
      have l0 : (l : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [e]
      push_cast [c]
      field_simp
      ring

/-- A trigonometric polynomial of degree at most `n`: the mean over `N > n` equidistant values is the mean over the
circle. With `n = 4 k` and `N = 4 k + 1` this covers `G` and `G²` of `lp_program`. -/
theorem cell_lp.mean_exact (c : ℤ → ℂ) {n N : ℕ} (h : n < N) :
    (∑ s : Fin N, ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
        c m * Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi * s.val / N : ℝ) : ℂ))) / N
      = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ a in (0 : ℝ)..2 * Real.pi,
          ∑ m ∈ Finset.Icc (-(n : ℤ)) n, c m * Complex.exp (Complex.I * (m : ℂ) * (a : ℂ)) := by
  have N0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have zero : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by simp
  have sampled : ∑ s : Fin N, ∑ m ∈ Finset.Icc (-(n : ℤ)) n,
      c m * Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi * s.val / N : ℝ) : ℂ)) = c 0 * N := by
    rw [Finset.sum_comm]
    have each : ∀ m ∈ Finset.Icc (-(n : ℤ)) n,
        ∑ s : Fin N, c m * Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi * s.val / N : ℝ) : ℂ))
          = if m = 0 then c m * N else 0 := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have small : |(-m)| < (N : ℤ) := by
        rw [abs_neg]; exact abs_lt.2 ⟨by omega, by omega⟩
      have term : ∀ s : Fin N, Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi * s.val / N : ℝ) : ℂ))
          = Complex.exp (-(((2 * Real.pi * (((-m : ℤ) : ℝ) * s.val) / N : ℝ) : ℂ) * Complex.I)) := by
        intro s
        congr 1; push_cast; ring
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun s _ => term s, root_sum N (-m) small]
      simp only [neg_eq_zero, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl each, Finset.sum_ite_eq' _ (0 : ℤ) fun m => c m * N, if_pos zero]
  have whole : ∫ a in (0 : ℝ)..2 * Real.pi,
      ∑ m ∈ Finset.Icc (-(n : ℤ)) n, c m * Complex.exp (Complex.I * (m : ℂ) * (a : ℂ))
        = c 0 * ((2 * Real.pi : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_finsetSum]
    · have each : ∀ m ∈ Finset.Icc (-(n : ℤ)) n,
          ∫ a in (0 : ℝ)..2 * Real.pi, c m * Complex.exp (Complex.I * (m : ℂ) * (a : ℂ))
            = if m = 0 then c m * ((2 * Real.pi : ℝ) : ℂ) else 0 := by
        intro m _
        rw [intervalIntegral.integral_const_mul, exp_integral]
        simp only [mul_ite, mul_zero]
      rw [Finset.sum_congr rfl each, Finset.sum_ite_eq' _ (0 : ℤ) fun m => c m * ((2 * Real.pi : ℝ) : ℂ),
        if_pos zero]
    · intro m _
      exact (by fun_prop : Continuous fun a : ℝ => c m * Complex.exp (Complex.I * (m : ℂ) * (a : ℂ))).intervalIntegrable
        _ _
  rw [sampled, whole]
  have p0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  rw [mul_div_assoc, div_self N0, mul_one, Complex.ofReal_inv, mul_comm (c 0), inv_mul_cancel_left₀ p0]

/-! ## `cell_lp`, lines 238-239: the sum of the upper ends -/

/-- Line 238-239 for one of the two powers, one family and one piece of the nodes: `r` the balls of the kernel (for each
field, the `n` pairs of node and sample), `nphi` the number of values of the one angle, `acc` the entry of the cell
before. The division is that of a tensor by a number of Python (L5). -/
noncomputable irreducible_def cell_lp (M : ArithModel) {F n : ℕ} (r : Fin F → Fin n → RealBall) (nphi : ℕ)
    (acc : Fin F → Float64Val) : Prog (Fin F → Float64Val) := do
  let s ← Prog.each fun i => Assume.torch.sum M fun k => upper_end M (r i k)
  let q ← Prog.each fun i => torch_div_number M (s i) (lit M nphi)
  pure fun i => M.add_rn (acc i) (q i)

theorem cell_lp.exists_result (M : ArithModel) {F n : ℕ} (r : Fin F → Fin n → RealBall) (nphi : ℕ)
    (acc : Fin F → Float64Val) : ∃ a, a ∈ cell_lp M r nphi acc := by
  rw [cell_lp_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun _ => torch_div_number.exists_result M _ _) fun _ _ =>
    Prog.exists_pure _

private lemma nni_lit (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (lit M x) := by
  unfold lit roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => rn_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · have h0 : x = 0 := le_antisymm (le_of_not_gt h2) hx
    subst h0; rw [rn_zero, abs_zero] at h1
    exact absurd omegaMax_nonneg h1

/-- The quotient by a number of samples keeps the sign. -/
private lemma nni_quotient (M : ArithModel) {x q : Float64Val} {m : ℕ} (hm : 0 < m) (hm' : m ≤ 2 ^ 52)
    (hx : NonNegOrInf x) (h : q ∈ torch_div_number M x (lit M m)) : NonNegOrInf q := by
  have mR : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨lf, lv⟩ := lit_exact M (x := (m : ℝ)) (isFloat64_natCast (by omega))
  obtain ⟨v, hv, el⟩ := exists_finite_of_isFin lf
  have vm : v = m := by rw [el] at lv; exact lv
  have v0 : v ≠ 0 := by rw [vm]; exact mR.ne'
  rcases h with rfl | rfl
  · refine nonNegOrInf_mul_rn M hx ?_
    obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin (show float64One.IsFin from trivial)
    have w1 : w = 1 := by
      have h1 : float64One.val = 1 := rfl
      rw [ew] at h1; exact h1
    rw [el, ew, M.div_rn_fin _ _ _ _ v0]
    exact nni_lit M (by rw [vm, w1]; positivity)
  · rw [el]
    cases x with
    | finite a ha =>
      rw [M.div_rn_fin _ _ _ _ v0]
      exact nni_lit M (div_nonneg (hx.2 trivial) (by rw [vm]; positivity))
    | posInf =>
      rw [M.div_rn_posInf_fin_ne _ _ v0, if_pos (by rw [vm]; exact mR)]
      exact ⟨by simp, fun h => h.elim⟩
    | negInf => exact absurd rfl hx.1
    | nan =>
      rw [M.div_rn_nan_left]
      exact ⟨by simp, fun h => h.elim⟩

/-- The real part of the bound: the sum `s` of the `n` upper ends `v`, its quotient `q` and the new entry `o`. -/
private lemma sum_chain {n : ℕ} {m V X s q a o t : ℝ} (short : n ≤ 2 * 10 ^ 7) (n1 : 1 ≤ n) (m0 : 0 < m)
    (mn : m ≤ n) (X0 : 0 ≤ X) (a0 : 0 ≤ a) (t0 : t = (2 : ℝ) ^ (-1000 : ℤ)) (VX : (1 + 4 * u) * X ≤ V)
    (Vt : n * t ≤ V) (sV : (1 - u) ^ (n - 1) * V ≤ s)
    (qs : |q - s / m| ≤ (2 * u + u ^ 2) * |s / m| + etaMin) (oq : (1 - u) * (a + q) ≤ o) :
    (1 - u) * a + (1 - u) ^ (n + 1) * (X / m) ≤ o ∧ (2 : ℝ) ^ (-1002 : ℤ) ≤ o := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have one : 0 ≤ 1 - u := one_sub_u_nonneg
  have half : ∀ k : ℕ, k ≤ 3 * 10 ^ 7 → (1 : ℝ) / 2 ≤ (1 - u) ^ k := by
    intro k hk
    have h1 := one_add_mul_le_pow (a := -u) (show (-2 : ℝ) ≤ -u by unfold u; norm_num) k
    rw [← sub_eq_add_neg] at h1
    refine le_trans ?_ h1
    have h2 : (k : ℝ) ≤ 3 * 10 ^ 7 := by exact_mod_cast hk
    have h3 := mul_le_mul_of_nonneg_right h2 u0
    have h4 : (3 * 10 ^ 7 : ℝ) * u ≤ 1 / 2 := by unfold u; norm_num
    linarith only [h3, h4]
  have t_pos : 0 < t := by rw [t0]; positivity
  have nR : (0 : ℝ) < n := by exact_mod_cast n1
  have V0 : 0 ≤ V := le_trans (mul_nonneg nR.le t_pos.le) Vt
  have pw : 0 ≤ (1 - u) ^ (n - 1) := pow_nonneg one _
  have s0 : 0 ≤ s := le_trans (mul_nonneg pw V0) sV
  have y0 : 0 ≤ s / m := div_nonneg s0 m0.le
  have y_V : (1 - u) ^ (n - 1) * (V / m) ≤ s / m := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right sV m0.le
  have y_t : (1 - u) ^ (n - 1) * t ≤ s / m := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ pw) y_V
    rw [le_div_iff₀ m0, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right mn t_pos.le) Vt
  have y_big : (1 / 2) * t ≤ s / m :=
    le_trans (mul_le_mul_of_nonneg_right (half _ (by omega)) t_pos.le) y_t
  have eta : etaMin ≤ u * (s / m) := by
    have h1 : etaMin ≤ u * ((1 / 2) * t) := by
      have e : u * ((1 / 2) * t) = (2 : ℝ) ^ (-1054 : ℤ) := by
        rw [t0, show (-1054 : ℤ) = -54 + -1000 by norm_num, pow2_add, ← mul_assoc]
        congr 1
        unfold u; norm_num
      rw [e, etaMin]; exact pow2_le (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left y_big u0)
  have q_y : (1 - u) ^ 4 * (s / m) ≤ q := by
    rw [abs_of_nonneg y0] at qs
    have h1 := (abs_le.mp qs).1
    have k : (1 - u) ^ 4 ≤ 1 - 3 * u - u ^ 2 := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right k y0
    linarith only [h1, h2, eta]
  have p4 : 0 ≤ (1 - u) ^ 4 := pow_nonneg one _
  have q0 : 0 ≤ q := le_trans (mul_nonneg p4 y0) q_y
  have split : (1 - u) ^ 4 * (1 - u) ^ (n - 1) = (1 - u) ^ n * (1 - u) ^ 3 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have q_X : (1 - u) ^ n * (X / m) ≤ q := by
    have h1 := mul_le_mul_of_nonneg_left y_V p4
    have h2 : (1 + 4 * u) * (X / m) ≤ V / m := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right VX m0.le
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg p4 pw)
    have k : 1 ≤ (1 - u) ^ 3 * (1 + 4 * u) := by unfold u; norm_num
    have h4 : (1 - u) ^ n * (X / m) ≤ (1 - u) ^ 4 * (1 - u) ^ (n - 1) * ((1 + 4 * u) * (X / m)) := by
      have e : (1 - u) ^ 4 * (1 - u) ^ (n - 1) * ((1 + 4 * u) * (X / m))
          = (1 - u) ^ n * (X / m) * ((1 - u) ^ 3 * (1 + 4 * u)) := by rw [split]; ring
      rw [e]
      exact le_mul_of_one_le_right (mul_nonneg (pow_nonneg one _) (div_nonneg X0 m0.le)) k
    refine h4.trans (h3.trans (le_trans (le_of_eq (by ring)) (h1.trans q_y)))
  constructor
  · have h1 := mul_le_mul_of_nonneg_left q_X one
    rw [pow_succ']
    linarith only [h1, oq]
  · have q_t : (1 - u) ^ (n + 3) * t ≤ q := by
      have e : (1 - u) ^ (n + 3) = (1 - u) ^ 4 * (1 - u) ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e, mul_assoc]
      exact (mul_le_mul_of_nonneg_left y_t p4).trans q_y
    have h1 := mul_le_mul_of_nonneg_left q_t one
    have h2 : (1 - u) * ((1 - u) ^ (n + 3) * t) = (1 - u) ^ (n + 4) * t := by
      rw [← mul_assoc, ← pow_succ']
    have h3 := mul_le_mul_of_nonneg_right (half (n + 4) (by omega)) t_pos.le
    have h4 := mul_nonneg one a0
    have h5 : (2 : ℝ) ^ (-1002 : ℤ) ≤ (1 / 2) * t := by
      have e : (1 / 2) * t = (2 : ℝ) ^ (-1001 : ℤ) := by
        rw [t0, show (-1001 : ℤ) = -1 + -1000 by norm_num, pow2_add]; norm_num
      rw [e]; exact pow2_le (by norm_num)
    linarith only [h1, h2, h3, h4, h5, oq]

/-- `cell_lp`, the sum. `x i k` is the exact value that the ball `r i k` encloses; it is `W⁺ G` or `W⁺ G²`, so it is not
negative. `pieces`: every node has `nphi` samples. `short`: page, "Count". `floor`: the balls are products of a kernel
(`arith/kernels/balls.cuh:118-123`). `acc_nn`: a new entry is 0 (line 231) and this theorem keeps the property.
A finite result has finite balls, grows by the mean of the exact values up to the roundings, and is at least `2^-1002`.
The sum over the slabs of nodes is the repetition of this step. -/
theorem cell_lp.contract (M : ArithModel) {F n nphi : ℕ} (r : Fin F → Fin n → RealBall) (x : Fin F → Fin n → ℝ)
    (acc : Fin F → Float64Val) (samples : 0 < nphi) (pieces : nphi ≤ n) (short : n ≤ 2 * 10 ^ 7)
    (encl : ∀ i k, Encloses (r i k) (x i k)) (x_nonneg : ∀ i k, 0 ≤ x i k)
    (floor : ∀ i k, (r i k).rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (r i k).rad.val)
    (acc_nn : ∀ i, NonNegOrInf (acc i)) {acc' : Fin F → Float64Val} (result : acc' ∈ cell_lp M r nphi acc)
    (i : Fin F) :
    NonNegOrInf (acc' i) ∧ ((acc' i).IsFin →
      (acc i).IsFin ∧ (∀ k, (r i k).lo.IsFin ∧ (r i k).rad.IsFin) ∧
      (1 - u) * (acc i).val + (1 - u) ^ (n + 1) * ((∑ k, x i k) / nphi) ≤ (acc' i).val ∧
      (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc' i).val) := by
  rw [cell_lp_def] at result
  obtain ⟨s, hs, result⟩ := Prog.mem_bind.1 result
  obtain ⟨q, hq, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  have up := fun k => upper_end.contract M (r i k) (x i k) (encl i k)
  have vnn : ∀ k, NonNegOrInf (upper_end M (r i k)) := fun k => (up k).1
  obtain ⟨snn, sfin⟩ := Assume.torch.sum_lower M (Prog.mem_each.1 hs i) vnn
  have n52 : nphi ≤ 2 ^ 52 := le_trans pieces (le_trans short (by norm_num))
  have qi := Prog.mem_each.1 hq i
  have qnn := nni_quotient M samples n52 snn qi
  refine ⟨nonNegOrInf_add_rn M (acc_nn i) qnn, fun of => ?_⟩
  have parts := add_rn_isFin_args M of
  obtain ⟨sf, qs⟩ := div_number M samples n52 qi parts.2
  obtain ⟨vf, sV⟩ := sfin sf
  have words : ∀ k, (r i k).lo.IsFin ∧ (r i k).rad.IsFin := by
    intro k
    by_contra c
    rw [not_and_or] at c
    exact (up k).2.2.1 (c.imp_right Or.inl) (vf k)
  refine ⟨parts.1, words, ?_⟩
  have big : ∀ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ (r i k).rad.val := fun k => floor i k (words k).2
  have VX : (1 + 4 * u) * ∑ k, x i k ≤ ∑ k, (upper_end M (r i k)).val := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have p : (2 : ℝ) ^ (-1022 : ℤ) ≤ max (r i k).hi.val 0 + |(r i k).lo.val| + (r i k).rad.val := by
      have h1 : (0 : ℝ) ≤ max (r i k).hi.val 0 + |(r i k).lo.val| :=
        add_nonneg (le_max_right _ _) (abs_nonneg _)
      exact (pow2_le (show (-1022 : ℤ) ≤ -1000 by norm_num)).trans ((big k).trans (le_add_of_nonneg_left h1))
    have h2 := ((up k).2.1 (vf k)).2.2.2 p
    rwa [max_eq_left (x_nonneg i k)] at h2
  have Vt : (n : ℝ) * 2 ^ (-1000 : ℤ) ≤ ∑ k, (upper_end M (r i k)).val := by
    have h1 := Finset.card_nsmul_le_sum Finset.univ (fun k => (upper_end M (r i k)).val) ((2 : ℝ) ^ (-1000 : ℤ))
      fun k _ => (big k).trans ((up k).2.1 (vf k)).2.1
    rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have a0 : 0 ≤ (acc i).val := (acc_nn i).2 parts.1
  have oq : (1 - u) * ((acc i).val + (q i).val) ≤ (M.add_rn (acc i) (q i)).val :=
    one_sub_mul_le_add_rn M of (add_nonneg a0 (qnn.2 parts.2))
  exact sum_chain short (le_trans samples pieces) (by exact_mod_cast samples) (by exact_mod_cast pieces)
    (Finset.sum_nonneg fun k _ => x_nonneg i k) a0 rfl VX Vt sV qs oq

/-- The assumptions of `cell_lp.contract` hold for one field, one node, one sample and a zero ball of radius `2^-1000`. -/
example : ∃ (r : RealBall) (a : Float64Val), Encloses r (0 : ℝ) ∧
    (r.rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ r.rad.val) ∧ NonNegOrInf a ∧ 0 < 1 ∧ 1 ≤ 1 := by
  have h : IsFloat64 ((2 : ℝ) ^ (-1000 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  refine ⟨⟨float64Zero, float64Zero, .finite _ h⟩, float64Zero, ?_, fun _ => le_rfl, nonNegOrInf_zero,
    Nat.one_pos, le_rfl⟩
  refine Encloses.of_finite trivial trivial trivial (by simp [float64Zero, Float64Val.val]) ?_
  simp only [float64Zero, Float64Val.val, add_zero, sub_zero, abs_zero]
  positivity

/-! ## `cell_suprema`, lines 78-94, 107-108, 117-119 and 124

One slab of one ring-and-interval cell. `Φ(t,x) = R^ρ Σ_k m_k (Σ_i c_i(x) |A_{k,i}(t,x)|²)^{1/2}`, with `m_k = mult_k |w_k|^n`.
`sampling` is the step from the nodes to the cell; `contract` is the rounding; `over_cell` joins them. The cell is written in the coordinates `(y1, y2) ∈ [-1,1]²` with the nodes at `(cos θ_t, cos θ_x)`. -/

/-! ### Small powers of two against powers of ten -/

private lemma etaMin_small : etaMin ≤ 1 / (10 ^ 160) ^ 2 := by
  have e : etaMin = 1 / ((2 : ℝ) ^ 179) ^ 6 := by
    rw [etaMin, show (-1074 : ℤ) = -((179 * 6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_mul, one_div]
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (by norm_num)

private lemma etaMin_tiny : etaMin ≤ 5 / (10 ^ 108) ^ 3 := by
  have e : etaMin = 1 / ((2 : ℝ) ^ 179) ^ 6 := by
    rw [etaMin, show (-1074 : ℤ) = -((179 * 6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_mul, one_div]
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

private lemma two_997 : (2 : ℝ) ^ (-997 : ℤ) ≤ 1 / (10 ^ 100) ^ 3 := by
  rw [show (-997 : ℤ) = -((199 * 5 + 2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_add, pow_mul, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (by norm_num)

private lemma two_537 : (2 : ℝ) ^ (-537 : ℤ) ≤ 223 / 10 ^ 164 := by
  rw [show (-537 : ℤ) = -((179 * 3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_mul, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-! ### The smallest `d` on the cell, lines 82-84 -/

/-- `d(t) = L0² t² + rc² (1-t)²`. -/
noncomputable def cell_d (L0 rc t : ℝ) : ℝ := L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2

/-- Lines 82-84. The number used for `d_min` is `d(a)` if the cell is certainly right of the minimum `t*`, `d(b)` if it
is certainly left of it, and `d(t*)` else (also if Arb cannot decide). In each case it is positive and not above `d` on
the cell. So `(d / d_min)^P ≥ 1`. -/
theorem cell_suprema.d_min {L0 rc a b v : ℝ} (L : 0 < L0) (r : 0 < rc)
    (chosen : (v = cell_d L0 rc a ∧ rc ^ 2 / (L0 ^ 2 + rc ^ 2) < a) ∨
      (v = cell_d L0 rc b ∧ b < rc ^ 2 / (L0 ^ 2 + rc ^ 2)) ∨
      v = cell_d L0 rc (rc ^ 2 / (L0 ^ 2 + rc ^ 2))) :
    0 < v ∧ ∀ t ∈ Set.Icc a b, v ≤ cell_d L0 rc t := by
  set m := rc ^ 2 / (L0 ^ 2 + rc ^ 2) with hm
  have s0 : 0 < L0 ^ 2 + rc ^ 2 := by positivity
  have e : ∀ t, cell_d L0 rc t = (L0 ^ 2 + rc ^ 2) * (t - m) ^ 2 + cell_d L0 rc m := by
    intro t
    have h : (L0 ^ 2 + rc ^ 2) * m = rc ^ 2 := by rw [hm]; field_simp
    unfold cell_d
    linear_combination (2 * t - 2 * m) * h
  have pos : ∀ t, 0 < cell_d L0 rc t := by
    intro t
    unfold cell_d
    by_cases h : t = 0
    · subst h; simpa using pow_pos r 2
    · have : 0 < L0 ^ 2 * t ^ 2 := mul_pos (pow_pos L 2) (by positivity)
      exact add_pos_of_pos_of_nonneg this (by positivity)
  have mono : ∀ s t : ℝ, (s - m) ^ 2 ≤ (t - m) ^ 2 → cell_d L0 rc s ≤ cell_d L0 rc t := by
    intro s t h
    rw [e s, e t]
    exact add_le_add (mul_le_mul_of_nonneg_left h s0.le) le_rfl
  rcases chosen with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
  · refine ⟨pos a, fun t ht => mono a t ?_⟩
    have := ht.1
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · refine ⟨pos b, fun t ht => mono b t ?_⟩
    have := ht.2
    have h1 : (m - b) ^ 2 ≤ (m - t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [h1]
  · refine ⟨pos m, fun t _ => mono m t ?_⟩
    rw [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]; positivity

/-! ### From the nodes to the cell -/

/-- A polynomial in two variables of degrees `nt`, `nx` with complex coefficients. -/
noncomputable def poly2 {nt nx : ℕ} (c : Fin (nt + 1) → Fin (nx + 1) → ℂ) (y1 y2 : ℝ) : ℂ :=
  ∑ α, ∑ β, c α β * (y1 : ℂ) ^ (α : ℕ) * (y2 : ℂ) ^ (β : ℕ)

private lemma re_poly2 {nt nx : ℕ} (w : ℂ) (c : Fin (nt + 1) → Fin (nx + 1) → ℂ) (y1 y2 : ℝ) :
    (w * poly2 c y1 y2).re = ∑ α, ∑ β, (w * c α β).re * y1 ^ (α : ℕ) * y2 ^ (β : ℕ) := by
  unfold poly2
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : w * (c α β * (y1 : ℂ) ^ (α : ℕ) * (y2 : ℂ) ^ (β : ℕ))
      = (w * c α β) * ((y1 ^ (α : ℕ) * y2 ^ (β : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.re_mul_ofReal, mul_assoc]

/-- A real combination `T` of such polynomials, bounded by `B` at the product of the two sets of nodes, is bounded by
`B / (cos(nt dt) cos(nx dx))` on the square. `dt`, `dx`: each angle of `[0, π]` is that close to a node (old SUP-04, once
for each variable). -/
private lemma two_variables {K J Nt Nx nt nx : ℕ} (w : Fin K → Fin J → ℂ)
    (c : Fin K → Fin J → Fin (nt + 1) → Fin (nx + 1) → ℂ) (θt : Fin Nt → ℝ) (θx : Fin Nx → ℝ) (dt dx B : ℝ)
    (range_t : ∀ i, θt i ∈ Set.Icc 0 Real.pi) (range_x : ∀ i, θx i ∈ Set.Icc 0 Real.pi)
    (dt0 : 0 ≤ dt) (dx0 : 0 ≤ dx)
    (cover_t : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θt i| ≤ dt)
    (cover_x : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θx i| ≤ dx)
    (fine_t : (nt : ℝ) * dt < Real.pi / 2) (fine_x : (nx : ℝ) * dx < Real.pi / 2)
    (nodes : ∀ τ ξ, |∑ k, ∑ i, (w k i * poly2 (c k i) (Real.cos (θt τ)) (Real.cos (θx ξ))).re| ≤ B)
    {y1 y2 : ℝ} (h1 : y1 ∈ Set.Icc (-1 : ℝ) 1) (h2 : y2 ∈ Set.Icc (-1 : ℝ) 1) :
    |∑ k, ∑ i, (w k i * poly2 (c k i) y1 y2).re|
      ≤ B / Real.cos ((nt : ℝ) * dt) / Real.cos ((nx : ℝ) * dx) := by
  set T : ℝ → ℝ → ℝ := fun z1 z2 => ∑ k, ∑ i, (w k i * poly2 (c k i) z1 z2).re with hT
  have Te : ∀ z1 z2, T z1 z2 = ∑ k, ∑ i, ∑ α : Fin (nt + 1), ∑ β : Fin (nx + 1),
      (w k i * c k i α β).re * z1 ^ (α : ℕ) * z2 ^ (β : ℕ) := fun z1 z2 =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => re_poly2 _ _ _ _
  let p : ℝ → Polynomial ℝ := fun z2 => ∑ α : Fin (nt + 1),
    Polynomial.monomial (α : ℕ) (∑ k, ∑ i, ∑ β : Fin (nx + 1), (w k i * c k i α β).re * z2 ^ (β : ℕ))
  let q : ℝ → Polynomial ℝ := fun z1 => ∑ β : Fin (nx + 1),
    Polynomial.monomial (β : ℕ) (∑ k, ∑ i, ∑ α : Fin (nt + 1), (w k i * c k i α β).re * z1 ^ (α : ℕ))
  have pe : ∀ z1 z2, (p z2).eval z1 = T z1 z2 := by
    intro z1 z2
    rw [Te]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have qe : ∀ z1 z2, (q z1).eval z2 = T z1 z2 := by
    intro z1 z2
    rw [Te]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have pdeg : ∀ z2, (p z2).natDegree ≤ nt := fun z2 =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun α _ =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 α.2)
  have qdeg : ∀ z1, (q z1).natDegree ≤ nx := fun z1 =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 β.2)
  have some_t : 1 ≤ Nt := by
    obtain ⟨i, -⟩ := cover_t 0 ⟨le_rfl, Real.pi_pos.le⟩
    exact Nat.one_le_of_lt i.2
  have some_x : 1 ≤ Nx := by
    obtain ⟨i, -⟩ := cover_x 0 ⟨le_rfl, Real.pi_pos.le⟩
    exact Nat.one_le_of_lt i.2
  have first : ∀ z1 ∈ Set.Icc (-1 : ℝ) 1, ∀ ξ, |T z1 (Real.cos (θx ξ))| ≤ B / Real.cos ((nt : ℝ) * dt) := by
    intro z1 hz ξ
    rw [← pe]
    refine sup_04 nt Nt _ θt dt B some_t (pdeg _) range_t dt0 cover_t fine_t (fun τ => ?_) z1 hz
    rw [pe]; exact nodes τ ξ
  change |T y1 y2| ≤ _
  rw [← qe]
  refine sup_04 nx Nx _ θx dx _ some_x (qdeg _) range_x dx0 cover_x fine_x (fun ξ => ?_) y2 h2
  rw [qe]; exact first y1 h1 ξ

/-- Weighted Cauchy-Schwarz. -/
private lemma weighted_cs {J : ℕ} (C a b : Fin J → ℝ) (C0 : ∀ i, 0 ≤ C i) :
    ∑ i, C i * (a i * b i) ≤ Real.sqrt (∑ i, C i * a i ^ 2) * Real.sqrt (∑ i, C i * b i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (C i) * a i)
    (fun i => Real.sqrt (C i) * b i)
  have e : ∀ i, Real.sqrt (C i) * a i * (Real.sqrt (C i) * b i) = C i * (a i * b i) := fun i => by
    have := Real.mul_self_sqrt (C0 i)
    linear_combination (a i * b i) * this
  have e2 : ∀ x : Fin J → ℝ, ∀ i, (Real.sqrt (C i) * x i) ^ 2 = C i * x i ^ 2 := fun x i => by
    rw [mul_pow, Real.sq_sqrt (C0 i)]
  simp only [e, e2] at h
  exact h

/-- **The sampling step.** For polynomials `G k i`: if `Σ_k m_k (Σ_i C_i |G k i|²)^{1/2} ≤ B` at all nodes, then it is
at most `B / (cos(nt dt) cos(nx dx))` on the whole square. -/
theorem cell_suprema.sampling {K J Nt Nx nt nx : ℕ} (m : Fin K → ℝ) (C : Fin J → ℝ) (m0 : ∀ k, 0 ≤ m k)
    (C0 : ∀ i, 0 ≤ C i) (c : Fin K → Fin J → Fin (nt + 1) → Fin (nx + 1) → ℂ) (θt : Fin Nt → ℝ) (θx : Fin Nx → ℝ)
    (dt dx B : ℝ) (range_t : ∀ i, θt i ∈ Set.Icc 0 Real.pi) (range_x : ∀ i, θx i ∈ Set.Icc 0 Real.pi)
    (dt0 : 0 ≤ dt) (dx0 : 0 ≤ dx) (cover_t : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θt i| ≤ dt)
    (cover_x : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θx i| ≤ dx)
    (fine_t : (nt : ℝ) * dt < Real.pi / 2) (fine_x : (nx : ℝ) * dx < Real.pi / 2)
    (nodes : ∀ τ ξ, ∑ k, m k * Real.sqrt (∑ i, C i * ‖poly2 (c k i) (Real.cos (θt τ)) (Real.cos (θx ξ))‖ ^ 2) ≤ B)
    {y1 y2 : ℝ} (h1 : y1 ∈ Set.Icc (-1 : ℝ) 1) (h2 : y2 ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ k, m k * Real.sqrt (∑ i, C i * ‖poly2 (c k i) y1 y2‖ ^ 2)
      ≤ B / Real.cos ((nt : ℝ) * dt) / Real.cos ((nx : ℝ) * dx) := by
  set G : Fin K → Fin J → ℂ := fun k i => poly2 (c k i) y1 y2 with hG
  set S : Fin K → ℝ := fun k => Real.sqrt (∑ i, C i * ‖G k i‖ ^ 2) with hS
  set w : Fin K → Fin J → ℂ := fun k i => ((m k * C i / S k : ℝ) : ℂ) * (starRingEnd ℂ) (G k i) with hw
  have S0 : ∀ k, 0 ≤ S k := fun k => Real.sqrt_nonneg _
  have sq : ∀ k, S k ^ 2 = ∑ i, C i * ‖G k i‖ ^ 2 := fun k =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (C0 i) (sq_nonneg _))
  have here : ∑ k, ∑ i, (w k i * poly2 (c k i) y1 y2).re = ∑ k, m k * S k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have each : ∀ i, (w k i * poly2 (c k i) y1 y2).re = m k / S k * (C i * ‖G k i‖ ^ 2) := by
      intro i
      have e : w k i * G k i = ((m k * C i / S k * ‖G k i‖ ^ 2 : ℝ) : ℂ) := by
        rw [hw]
        dsimp only
        rw [mul_assoc, Complex.conj_mul']
        push_cast; ring
      change (w k i * G k i).re = _
      rw [e, Complex.ofReal_re]; ring
    rw [Finset.sum_congr rfl fun i _ => each i, ← Finset.mul_sum, ← sq]
    by_cases h : S k = 0
    · rw [h]; simp
    · field_simp
  have at_nodes : ∀ τ ξ, |∑ k, ∑ i, (w k i * poly2 (c k i) (Real.cos (θt τ)) (Real.cos (θx ξ))).re| ≤ B := by
    intro τ ξ
    refine le_trans ?_ (nodes τ ξ)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    set H : Fin J → ℂ := fun i => poly2 (c k i) (Real.cos (θt τ)) (Real.cos (θx ξ)) with hH
    have each : ∀ i, |(w k i * H i).re| ≤ m k / S k * (C i * (‖G k i‖ * ‖H i‖)) := by
      intro i
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      have p : 0 ≤ m k * C i / S k := div_nonneg (mul_nonneg (m0 k) (C0 i)) (S0 k)
      rw [norm_mul, hw]
      dsimp only
      rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg p]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => each i).trans ?_)
    rw [← Finset.mul_sum]
    have cs := weighted_cs C (fun i => ‖G k i‖) (fun i => ‖H i‖) C0
    refine (mul_le_mul_of_nonneg_left cs (div_nonneg (m0 k) (S0 k))).trans ?_
    change m k / S k * (S k * Real.sqrt (∑ i, C i * ‖H i‖ ^ 2)) ≤ m k * Real.sqrt (∑ i, C i * ‖H i‖ ^ 2)
    have le1 : m k / S k * S k ≤ m k := by
      by_cases h : S k = 0
      · rw [h]; simpa using m0 k
      · rw [div_mul_cancel₀ _ h]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right le1 (Real.sqrt_nonneg _)
  have top := two_variables w c θt θx dt dx B range_t range_x dt0 dx0 cover_t cover_x fine_t fine_x at_nodes h1 h2
  rw [here] at top
  exact (le_abs_self _).trans top

/-! ### The rounding -/

/-- `cell_suprema`, the rounded steps for one slab: `Nt × Nx` nodes, `nf` fields, `K` keys, `J` slots of one group.
`uf τ`, `uz`, `uq`: the upper ends of the Arb balls of the node factor (line 88), of `1/(cos cos)` (line 92) and of
`1 - x_a²` (line 94); `none` if the ball is not finite. `a`: the balls of the slots (an entry that a slot does not have
is a zero ball). `mk = mult |w|^n`, exact (lines 111-113). `old`: the entry of `acc`.
Lines 107-108: the bound `(|h| + |l|) + r`, its square times `q_max` or 1, added slot by slot. Lines 117-119: the root,
the product `@` of `arith/fma_products.py`, the node factor, the maximum over the nodes, the factor
`riesz (1 + 1e-9)`, the summand `1e-140`. Line 124: the maximum with the old entry, plus `0 v`.
Result: the node factors (kept in the grid) and the new entries. -/
noncomputable irreducible_def cell_suprema (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {Nt Nx nf K J : ℕ}
    (uf : Fin Nt → Option ℝ) (uz uq : Option ℝ) (weighted : Fin J → Bool)
    (a : Fin J → Fin Nt → Fin Nx → Fin nf → Fin K → ComplexBall) (mk : Fin K → Float64Val)
    (old : Fin nf → Float64Val) : Prog ((Fin Nt → Float64Val) × (Fin nf → Float64Val)) := do
  let f ← Prog.each fun τ => orbit.torus.up_double M (uf τ)
  let z ← orbit.torus.up_double M uz
  let q ← orbit.torus.up_double M uq
  let high ← Prog.each fun i => Prog.each fun τ => Prog.each fun ξ => Prog.each fun F => Prog.each fun k =>
    Assume.cuda.abs M ((a i τ ξ F k).hi, (a i τ ξ F k).ihi)
  let low ← Prog.each fun i => Prog.each fun τ => Prog.each fun ξ => Prog.each fun F => Prog.each fun k =>
    Assume.cuda.abs M ((a i τ ξ F k).lo, (a i τ ξ F k).ilo)
  let bound := fun i τ ξ F k => M.add_rn (M.add_rn (high i τ ξ F k) (low i τ ξ F k)) (a i τ ξ F k).rad
  let squares := fun τ ξ F k => (List.finRange J).foldl (fun acc i => M.add_rn acc
    (M.mul_rn (M.mul_rn (bound i τ ξ F k) (bound i τ ξ F k)) (if weighted i then q else float64One))) float64Zero
  let w ← arith.fma_products.matrix_vector M0 lastError (k := .real) (rows := Nt * Nx * nf)
    (fun row k => (M.sqrt_rn (squares (finProdFinEquiv.symm (finProdFinEquiv.symm row).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm row).1).2 (finProdFinEquiv.symm row).2 k) : Float64Val)) mk
  let top ← Prog.each fun F : Fin nf => Assume.torch.max fun ν : Fin (Nt * Nx) =>
    M.mul_rn (w (finProdFinEquiv (ν, F)) : Float64Val) (f (finProdFinEquiv.symm ν).1)
  let factor := M.mul_rn z (M.add_rn float64One (lit M (1 / 10 ^ 9)))
  let v := fun F => M.add_rn (M.mul_rn (top F) factor) (lit M (1 / 10 ^ 140))
  let m ← Prog.each fun F => Assume.torch.maximum (old F) (v F)
  pure (f, fun F => M.add_rn (m F) (M.mul_rn float64Zero (v F)))

theorem cell_suprema.exists_result (M M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {Nt Nx nf K J : ℕ}
    (uf : Fin Nt → Option ℝ) (uz uq : Option ℝ) (weighted : Fin J → Bool)
    (a : Fin J → Fin Nt → Fin Nx → Fin nf → Fin K → ComplexBall) (mk : Fin K → Float64Val)
    (old : Fin nf → Float64Val) (nodes : 0 < Nt * Nx)
    (room : arith.fma_products.ceil_div (Nt * Nx * nf) 64 < 2 ^ 31) :
    ∃ r, r ∈ cell_suprema M M0 lastError uf uz uq weighted a mk old := by
  rw [cell_suprema_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => orbit.torus.up_double.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (orbit.torus.up_double.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (orbit.torus.up_double.exists_result M _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.cuda.exists_abs M _) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
    Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.cuda.exists_abs M _) fun _ _ => ?_
  refine Prog.exists_bind (arith.fma_products.exists_matrix_vector M0 one two (k := .real) _ _ room) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_max nodes _) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_maximum _ _) fun _ _ => Prog.exists_pure _

/-- A computed modulus. -/
private lemma abs_low (M : ArithModel) {z : ComplexF} {r : Float64Val} (h : r ∈ Assume.cuda.abs M z) (f : r.IsFin) :
    z.IsFin ∧ 0 ≤ r.val ∧ (1 - 5 * u) * ‖z.val‖ - 2 ^ (-999 : ℤ) ≤ r.val := by
  obtain ⟨zf, d⟩ := h.2 f
  refine ⟨zf, h.1.2 f, ?_⟩
  have u0 := u_nonneg
  have n0 : 0 ≤ ‖z.val‖ := norm_nonneg _
  have h1 := (abs_le.mp d).1
  have h2 := rn_ge M ‖z.val‖ n0
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 4 * u by unfold u; norm_num)
  have h4 : (1 - 5 * u) * ‖z.val‖ ≤ (1 - 4 * u) * ((1 - u) * ‖z.val‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) n0
  have h5 : (1 - 4 * u) * (etaMin / 2) ≤ etaMin / 2 :=
    mul_le_of_le_one_left (by linarith [etaMin_pos]) (by linarith)
  have h6 : etaMin / 2 + 2 ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-999 : ℤ) := by
    have e : (2 : ℝ) ^ (-999 : ℤ) = 2 * 2 ^ (-1000 : ℤ) := by
      rw [show (-999 : ℤ) = 1 + -1000 by norm_num, pow2_add, zpow_one]
    have h : etaMin ≤ (2 : ℝ) ^ (-1000 : ℤ) := by rw [etaMin]; exact pow2_le (by norm_num)
    rw [e]; linarith [etaMin_pos]
  linarith

/-- Lines 107: the bound `(|h| + |l|) + r` of one slot. -/
private lemma bound_low (M : ArithModel) {b : ComplexBall} {A : ℂ} (enc : EnclosesC b A) {r1 r2 : Float64Val}
    (h1 : r1 ∈ Assume.cuda.abs M (b.hi, b.ihi)) (h2 : r2 ∈ Assume.cuda.abs M (b.lo, b.ilo))
    (f : (M.add_rn (M.add_rn r1 r2) b.rad).IsFin) :
    0 ≤ (M.add_rn (M.add_rn r1 r2) b.rad).val ∧
      ‖A‖ ≤ (1 + 9 * u) * (M.add_rn (M.add_rn r1 r2) b.rad).val + 2 ^ (-997 : ℤ) := by
  have u0 := u_nonneg
  have a1 := add_rn_isFin_args M f
  have a2 := add_rn_isFin_args M a1.1
  obtain ⟨hf, p1, l1⟩ := abs_low M h1 a2.1
  obtain ⟨lf, p2, l2'⟩ := abs_low M h2 a2.2
  have rf := a1.2
  obtain ⟨-, -, -, -, dist⟩ := enc.finite rf hf.1 hf.2
  have r0 : 0 ≤ b.rad.val := enc.1.2 rf
  have s1 := one_sub_mul_le_add_rn M a1.1 (add_nonneg p1 p2)
  have s10 : 0 ≤ (M.add_rn r1 r2).val := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg p1 p2)) s1
  have s2 := one_sub_mul_le_add_rn M f (add_nonneg s10 r0)
  set s := (M.add_rn (M.add_rn r1 r2) b.rad).val with hs
  have s0 : 0 ≤ s := le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg s10 r0)) s2
  refine ⟨s0, ?_⟩
  set H := ‖ComplexF.val (b.hi, b.ihi)‖ with hH
  set L := ‖ComplexF.val (b.lo, b.ilo)‖ with hL
  have H0 : 0 ≤ H := norm_nonneg _
  have L0 : 0 ≤ L := norm_nonneg _
  have near : ‖A‖ ≤ H + L + b.rad.val := by
    have e : A = ComplexF.val (b.hi, b.ihi) + ComplexF.val (b.lo, b.ilo)
        + (A - ⟨b.hi.val + b.lo.val, b.ihi.val + b.ilo.val⟩) := by
      apply Complex.ext <;> simp [ComplexF.val]
    calc ‖A‖ = ‖ComplexF.val (b.hi, b.ihi) + ComplexF.val (b.lo, b.ilo)
          + (A - ⟨b.hi.val + b.lo.val, b.ihi.val + b.ilo.val⟩)‖ := by rw [← e]
      _ ≤ H + L + b.rad.val := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) dist)
  have s3 : (1 - u) * ((1 - u) * (r1.val + r2.val) + b.rad.val) ≤ s :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add s1 le_rfl) one_sub_u_nonneg) s2
  have e998 : (2 : ℝ) ^ (-998 : ℤ) = 2 * 2 ^ (-999 : ℤ) := by
    rw [show (-998 : ℤ) = 1 + -999 by norm_num, pow2_add, zpow_one]
  have sum : (1 - 5 * u) * (H + L) - 2 ^ (-998 : ℤ) ≤ r1.val + r2.val := by rw [e998]; linarith
  have s4 : (1 - u) * ((1 - u) * ((1 - 5 * u) * (H + L) - 2 ^ (-998 : ℤ)) + b.rad.val) ≤ s :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left sum one_sub_u_nonneg) le_rfl)
      one_sub_u_nonneg) s3
  have main : (1 - 8 * u) * (H + L + b.rad.val) ≤ s + 2 ^ (-998 : ℤ) := by
    have k1 : 1 - 8 * u ≤ (1 - u) ^ 2 * (1 - 5 * u) := by unfold u; norm_num
    have k2 : 1 - 8 * u ≤ 1 - u := by linarith
    have h3 := mul_le_mul_of_nonneg_right k1 (add_nonneg H0 L0)
    have h4 := mul_le_mul_of_nonneg_right k2 r0
    have h5 : (1 - u) ^ 2 * 2 ^ (-998 : ℤ) ≤ (2 : ℝ) ^ (-998 : ℤ) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ one_sub_u_nonneg (by linarith))
    nlinarith [s4, h3, h4, h5]
  have k : 1 ≤ (1 + 9 * u) * (1 - 8 * u) := by unfold u; norm_num
  have c9 : (0 : ℝ) ≤ 1 + 9 * u := by positivity
  have h6 := mul_le_mul_of_nonneg_left main c9
  have h7 := mul_le_mul_of_nonneg_right k (add_nonneg (add_nonneg H0 L0) r0)
  have h8 : (1 + 9 * u) * 2 ^ (-998 : ℤ) ≤ (2 : ℝ) ^ (-997 : ℤ) := by
    have e : (2 : ℝ) ^ (-997 : ℤ) = 2 * 2 ^ (-998 : ℤ) := by
      rw [show (-997 : ℤ) = 1 + -998 by norm_num, pow2_add, zpow_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by unfold u; norm_num) (by positivity)
  nlinarith [near, h6, h7, h8]

/-- Line 108: the square of a bound, times its weight. -/
private lemma term_low (M : ArithModel) {b C : Float64Val} {Cx : ℝ} (C0 : 0 ≤ Cx) (C1 : Cx ≤ 1)
    (le : C.IsFin → Cx ≤ C.val) (f : (M.mul_rn (M.mul_rn b b) C).IsFin) :
    0 ≤ (M.mul_rn (M.mul_rn b b) C).val ∧
      (1 - u) ^ 2 * (Cx * b.val ^ 2) - etaMin ≤ (M.mul_rn (M.mul_rn b b) C).val := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have a1 := mul_rn_isFin_args M f
  have v1 := mul_rn_val M a1.1
  have v2 := mul_rn_val M f
  have sq0 : 0 ≤ (M.mul_rn b b).val := by
    rw [v1]; exact rn_nonneg M (mul_self_nonneg _)
  have C0' : 0 ≤ C.val := le_trans C0 (le a1.2)
  refine ⟨by rw [v2]; exact rn_nonneg M (mul_nonneg sq0 C0'), ?_⟩
  set s := (M.mul_rn b b).val with hs
  have s1 : (1 - u) * b.val ^ 2 - etaMin / 2 ≤ s := by
    rw [v1, ← sq]; exact rn_ge M _ (sq_nonneg _)
  have t1 : (1 - u) * (s * Cx) - etaMin / 2 ≤ (M.mul_rn (M.mul_rn b b) C).val := by
    rw [v2]
    exact (rn_ge M (s * Cx) (mul_nonneg sq0 C0)).trans (rn_mono M (mul_le_mul_of_nonneg_left (le a1.2) sq0))
  have h1 := mul_le_mul_of_nonneg_right s1 C0
  have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
  have h3 : (1 - u) * (etaMin / 2 * Cx) ≤ etaMin / 2 := by
    have h4 : etaMin / 2 * Cx ≤ etaMin / 2 := mul_le_of_le_one_right (by linarith) C1
    have h5 : (1 - u) * (etaMin / 2 * Cx) ≤ etaMin / 2 * Cx :=
      mul_le_of_le_one_left (mul_nonneg (by linarith) C0) (by linarith)
    linarith
  nlinarith [t1, h2, h3]

/-- A loop `acc += t i`: if the result is finite, so are all terms, and it is at least `(1-u)^n` times their sum. -/
private lemma loop_low (M : ArithModel) {α : Type} (t : α → Float64Val) (l : List α)
    (nn : ∀ i ∈ l, (t i).IsFin → 0 ≤ (t i).val) (s0 : Float64Val) (h0 : s0.IsFin → 0 ≤ s0.val)
    (f : (l.foldl (fun acc i => M.add_rn acc (t i)) s0).IsFin) :
    s0.IsFin ∧ (∀ i ∈ l, (t i).IsFin) ∧ 0 ≤ (l.foldl (fun acc i => M.add_rn acc (t i)) s0).val ∧
      (1 - u) ^ l.length * (s0.val + (l.map fun i => (t i).val).sum)
        ≤ (l.foldl (fun acc i => M.add_rn acc (t i)) s0).val := by
  induction l generalizing s0 with
  | nil => exact ⟨f, by simp, h0 f, by simp⟩
  | cons x l ih =>
    have nx := nn x (by simp)
    have step0 : (M.add_rn s0 (t x)).IsFin → 0 ≤ (M.add_rn s0 (t x)).val := by
      intro g
      have a := add_rn_isFin_args M g
      exact le_trans (mul_nonneg one_sub_u_nonneg (add_nonneg (h0 a.1) (nx a.2)))
        (one_sub_mul_le_add_rn M g (add_nonneg (h0 a.1) (nx a.2)))
    rw [List.foldl_cons] at f ⊢
    obtain ⟨sf, rest, pos, low⟩ := ih (fun i hi => nn i (List.mem_cons_of_mem _ hi)) _ step0 f
    have a := add_rn_isFin_args M sf
    refine ⟨a.1, ?_, pos, ?_⟩
    · intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact a.2
      · exact rest i hi
    · refine le_trans ?_ low
      have step := one_sub_mul_le_add_rn M sf (add_nonneg (h0 a.1) (nx a.2))
      have sum0 : 0 ≤ (l.map fun i => (t i).val).sum := List.sum_nonneg fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        exact nn i (List.mem_cons_of_mem _ hi) (rest i hi)
      rw [List.length_cons, List.map_cons, List.sum_cons, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg one_sub_u_nonneg _)
      have h1 : (1 - u) * (l.map fun i => (t i).val).sum ≤ (l.map fun i => (t i).val).sum :=
        mul_le_of_le_one_left sum0 (by linarith [u_nonneg])
      rw [← add_assoc, mul_add]
      exact add_le_add step h1

/-- Lines 108 and 117: the computed root of the sum of squares of one key, against the exact amplitudes. -/
private lemma key_low (M : ArithModel) {J : ℕ} (small : J ≤ 9) (b C : Fin J → Float64Val) (Cx : Fin J → ℝ)
    (A : Fin J → ℂ) (C0 : ∀ i, 0 ≤ Cx i) (C1 : ∀ i, Cx i ≤ 1) (le : ∀ i, (C i).IsFin → Cx i ≤ (C i).val)
    (amp : ∀ i, (b i).IsFin → 0 ≤ (b i).val ∧ ‖A i‖ ≤ (1 + 9 * u) * (b i).val + 2 ^ (-997 : ℤ))
    (f : (M.sqrt_rn ((List.finRange J).foldl (fun acc i => M.add_rn acc (M.mul_rn (M.mul_rn (b i) (b i)) (C i)))
      float64Zero)).IsFin) :
    Real.sqrt (∑ i, Cx i * ‖A i‖ ^ 2) ≤ (1 + 20 * u) * (M.sqrt_rn ((List.finRange J).foldl
      (fun acc i => M.add_rn acc (M.mul_rn (M.mul_rn (b i) (b i)) (C i))) float64Zero)).val + 7 / 10 ^ 162 := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  set t := fun i => M.mul_rn (M.mul_rn (b i) (b i)) (C i) with ht
  set S := (List.finRange J).foldl (fun acc i => M.add_rn acc (t i)) float64Zero with hS
  have Sf := (sqrt_rn_isFin_args M f).1
  have tnn : ∀ i ∈ List.finRange J, (t i).IsFin → 0 ≤ (t i).val := fun i _ g =>
    (term_low M (C0 i) (C1 i) (le i) g).1
  obtain ⟨-, tf, S0, Slow⟩ := loop_low M t (List.finRange J) tnn float64Zero (fun _ => le_rfl) Sf
  rw [← hS] at S0 Slow
  have tfin : ∀ i, (t i).IsFin := fun i => tf i (List.mem_finRange i)
  have bfin : ∀ i, (b i).IsFin := fun i => (mul_rn_isFin_args M (mul_rn_isFin_args M (tfin i)).1).1
  set X := ∑ i, Cx i * (b i).val ^ 2 with hX
  have X0 : 0 ≤ X := Finset.sum_nonneg fun i _ => mul_nonneg (C0 i) (sq_nonneg _)
  have sumt : ((List.finRange J).map fun i => (t i).val).sum = ∑ i, (t i).val := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have Tlow : (1 - u) ^ 2 * X - J * etaMin ≤ ∑ i, (t i).val := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      (term_low M (C0 i) (C1 i) (le i) (tfin i)).2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    exact h
  have zero : float64Zero.val = 0 := rfl
  rw [List.length_finRange, zero, zero_add, sumt] at Slow
  have S11 : (1 - u) ^ 11 * X - 9 * etaMin ≤ S.val := by
    have h1 := mul_le_mul_of_nonneg_left Tlow (pow_nonneg one_sub_u_nonneg J)
    have h2 : (1 - u) ^ 11 * X ≤ (1 - u) ^ J * ((1 - u) ^ 2 * X) := by
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_right (one_sub_u_pow_anti (by omega)) X0
    have h3 : (1 - u) ^ J * (J * etaMin) ≤ 9 * etaMin := by
      have h4 : (1 - u) ^ J * (J * etaMin) ≤ J * etaMin :=
        mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) e0.le) (pow_le_one₀ one_sub_u_nonneg (by linarith))
      have h5 : (J : ℝ) ≤ 9 := by exact_mod_cast small
      exact h4.trans (mul_le_mul_of_nonneg_right h5 e0.le)
    rw [mul_sub] at h1
    linarith only [h1, h2, h3, Slow]
  have rootX : Real.sqrt X ≤ (1 + 7 * u) * (Real.sqrt S.val + 3 * 2 ^ (-537 : ℤ)) := by
    have k : 1 ≤ (1 - u) ^ 11 * (1 + 7 * u) ^ 2 := by unfold u; norm_num
    have h1 : (1 - u) ^ 11 * X ≤ S.val + 9 * etaMin := by linarith
    have h2 : X ≤ (1 + 7 * u) ^ 2 * (S.val + 9 * etaMin) := by
      calc X ≤ ((1 - u) ^ 11 * (1 + 7 * u) ^ 2) * X := le_mul_of_one_le_left X0 k
        _ = (1 + 7 * u) ^ 2 * ((1 - u) ^ 11 * X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have c0 : (0 : ℝ) ≤ 1 + 7 * u := by positivity
    have h3 : Real.sqrt (S.val + 9 * etaMin) ≤ Real.sqrt S.val + 3 * 2 ^ (-537 : ℤ) := by
      have t0 : (0 : ℝ) ≤ 2 ^ (-537 : ℤ) := by positivity
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (by positivity)), add_sq, Real.sq_sqrt S0,
        etaMin_eq_sq]
      nlinarith [mul_nonneg (Real.sqrt_nonneg S.val) t0]
    calc Real.sqrt X ≤ Real.sqrt ((1 + 7 * u) ^ 2 * (S.val + 9 * etaMin)) := Real.sqrt_le_sqrt h2
      _ = (1 + 7 * u) * Real.sqrt (S.val + 9 * etaMin) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c0]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 c0
  set r := (M.sqrt_rn S).val with hr
  have rv : r = M.rn (Real.sqrt S.val) := sqrt_rn_val M f
  have r0 : 0 ≤ r := by rw [rv]; exact rn_nonneg M (Real.sqrt_nonneg _)
  have rootS : Real.sqrt S.val ≤ (1 + 2 * u) * (r + etaMin / 2) := by
    have h1 := rn_ge M (Real.sqrt S.val) (Real.sqrt_nonneg _)
    rw [← rv] at h1
    have k : 1 ≤ (1 + 2 * u) * (1 - u) := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg S.val)
    have h3 := mul_le_mul_of_nonneg_left (show (1 - u) * Real.sqrt S.val ≤ r + etaMin / 2 by linarith)
      (show 0 ≤ 1 + 2 * u by positivity)
    nlinarith [h2, h3]
  have N : Real.sqrt (∑ i, Cx i * ‖A i‖ ^ 2) ≤ (1 + 9 * u) * Real.sqrt X + 3 * 2 ^ (-997 : ℤ) := by
    have e1 : Real.sqrt (∑ i, Cx i * ‖A i‖ ^ 2) = l2 (fun i => Real.sqrt (Cx i) * ‖A i‖) := by
      unfold l2
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (C0 i)])
    have e2 : Real.sqrt X = l2 (fun i => Real.sqrt (Cx i) * (b i).val) := by
      unfold l2
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (C0 i)])
    rw [e1, e2]
    have h := l2_le_add_const (f := fun i => Real.sqrt (Cx i) * ‖A i‖) (g := fun i => Real.sqrt (Cx i) * (b i).val)
      (c := 1 + 9 * u) (d := 2 ^ (-997 : ℤ)) (by positivity) (by positivity) (fun i => by
        have s0 := Real.sqrt_nonneg (Cx i)
        have s1 : Real.sqrt (Cx i) ≤ 1 := by
          rw [Real.sqrt_le_left zero_le_one, one_pow]; exact C1 i
        rw [abs_of_nonneg (mul_nonneg s0 (norm_nonneg _))]
        have h1 := mul_le_mul_of_nonneg_left (amp i (bfin i)).2 s0
        have h2 : Real.sqrt (Cx i) * 2 ^ (-997 : ℤ) ≤ (2 : ℝ) ^ (-997 : ℤ) :=
          mul_le_of_le_one_left (by positivity) s1
        nlinarith [h1, h2])
    refine h.trans (add_le_add le_rfl ?_)
    rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.sqrt_le_left (by norm_num)]
    have : (J : ℝ) ≤ 9 := by exact_mod_cast small
    linarith
  have c9 : (0 : ℝ) ≤ 1 + 9 * u := by positivity
  have c7 : (0 : ℝ) ≤ 1 + 7 * u := by positivity
  have h1 := rootX.trans (mul_le_mul_of_nonneg_left (add_le_add rootS le_rfl) c7)
  have h2 := N.trans (add_le_add (mul_le_mul_of_nonneg_left h1 c9) le_rfl)
  have k : (1 + 9 * u) * (1 + 7 * u) * (1 + 2 * u) ≤ 1 + 20 * u := by unfold u; norm_num
  have h3 := mul_le_mul_of_nonneg_right k r0
  have tiny : (1 + 9 * u) * (1 + 7 * u) * (1 + 2 * u) * (etaMin / 2)
      + (1 + 9 * u) * (1 + 7 * u) * (3 * 2 ^ (-537 : ℤ)) + 3 * 2 ^ (-997 : ℤ) ≤ 7 / 10 ^ 162 := by
    have t1 := two_537
    have t2 : etaMin ≤ 1 / (10 ^ 100) ^ 3 := etaMin_small.trans (by norm_num)
    have t3 := two_997
    have k1 : (1 + 9 * u) * (1 + 7 * u) * (1 + 2 * u) ≤ 1001 / 1000 := by unfold u; norm_num
    have k2 : (1 + 9 * u) * (1 + 7 * u) ≤ 1001 / 1000 := by unfold u; norm_num
    have h1 := mul_le_mul k1 (show etaMin / 2 ≤ 1 / (10 ^ 100) ^ 3 by linarith) (by linarith) (by norm_num)
    have h2 := mul_le_mul k2 (show 3 * (2 : ℝ) ^ (-537 : ℤ) ≤ 3 * (223 / 10 ^ 164) by linarith)
      (by positivity) (by norm_num)
    have s : (1001 : ℝ) / 1000 * (1 / (10 ^ 100) ^ 3) + 1001 / 1000 * (3 * (223 / 10 ^ 164)) + 3 * (1 / (10 ^ 100) ^ 3)
        ≤ 7 / 10 ^ 162 := by norm_num
    linarith only [h1, h2, t3, s]
  nlinarith [h2, h3, tiny]

/-- Line 117: the product with the multiplicities. -/
private lemma product_low (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {rows K : ℕ} (small : K ≤ 40401)
    {a : Fin rows → Fin K → Float64Val} {mk : Fin K → Float64Val} {w : Fin rows → Float64Val}
    (result : w ∈ arith.fma_products.matrix_vector M0 lastError (k := .real) a mk)
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    (roots : ∀ row k, NonNegOrInf (a row k : Float64Val)) (mk_fin : ∀ k, (mk k).IsFin) (mk0 : ∀ k, 0 ≤ (mk k).val)
    (row : Fin rows) :
    NonNegOrInf (w row) ∧ ((w row).IsFin → (∀ k, (a row k : Float64Val).IsFin) ∧
      ∑ k, (a row k : Float64Val).val * (mk k).val ≤ (1 + 5 / 10 ^ 12) * ((w row).val + 2 * K * etaMin)) := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have facts := arith.fma_products.matrix_vector.contract M0 lastError result (lt_of_le_of_lt small (by norm_num))
    last kept row 0 (by decide)
  have nn : NonNegOrInf (w row) := by
    refine facts.sign fun k s _ => ?_
    change ProductNonNeg (a row k : Float64Val) (mk k)
    have h := roots row k
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin (mk_fin k)
    have y0 : 0 ≤ y := by have := mk0 k; rw [ey] at this; exact this
    rcases hx : (a row k : Float64Val) with ⟨x, x'⟩ | _ | _ | _
    · rw [ey]
      have x0 : 0 ≤ x := by
        have h2 := h.2
        rw [hx] at h2; exact h2 trivial
      exact mul_nonneg x0 y0
    · rw [ey]
      change NonNegOrInf (ieeeMul _ _ _)
      simp only [ieeeMul]
      split_ifs with c1 c2
      · exact ⟨by simp, fun h => h.elim⟩
      · exact ⟨by simp, fun h => h.elim⟩
      · exact absurd (lt_of_le_of_ne y0 (Ne.symm c1)) c2
    · exact absurd hx h.1
    · rw [ey]
      change NonNegOrInf (ieeeMul _ _ _)
      exact ⟨by simp [ieeeMul], fun h => by simp [ieeeMul, Float64Val.IsFin] at h⟩
  refine ⟨nn, fun f => ?_⟩
  have fin := facts.finite f
  refine ⟨fun k => (fin k).1.1, ?_⟩
  have err := facts.error f
  have ex : arith.fma_products.exact_sum (arith.fma_products.is_complex_of .real) 0
      (fun q => arith.fma_products.as_complex (k := .real) (a row q))
      (fun q => arith.fma_products.as_complex (k := .real) (mk q))
      = ∑ k, (a row k : Float64Val).val * (mk k).val := arith.fma_products.exact_sum_real _ _
  have sz : arith.fma_products.size_sum (arith.fma_products.is_complex_of .real) 0
      (fun q => arith.fma_products.as_complex (k := .real) (a row q))
      (fun q => arith.fma_products.as_complex (k := .real) (mk q))
      = ∑ k, (a row k : Float64Val).val * (mk k).val := by
    unfold arith.fma_products.size_sum
    refine Finset.sum_congr rfl fun k _ => ?_
    have a0 : 0 ≤ (a row k : Float64Val).val := (roots row k).2 (fin k).1.1
    change ∑ s ∈ Finset.range 1, |(a row k : Float64Val).val * (mk k).val| = _
    rw [Finset.sum_range_one, abs_of_nonneg (mul_nonneg a0 (mk0 k))]
  have wd : width (arith.fma_products.is_complex_of .real) * K = K := by
    change 1 * K = K
    exact one_mul K
  rw [ex, sz, wd] at err
  change |(w row).val - ∑ k, (a row k : Float64Val).val * (mk k).val| ≤ _ at err
  set Stot := ∑ k, (a row k : Float64Val).val * (mk k).val with hStot
  have Stot0 : 0 ≤ Stot := Finset.sum_nonneg fun k _ => mul_nonneg ((roots row k).2 (fin k).1.1) (mk0 k)
  have KR : (K : ℝ) ≤ 40401 := by exact_mod_cast small
  have Ku : (K : ℝ) * u ≤ 45 / 10 ^ 13 :=
    le_trans (mul_le_mul_of_nonneg_right KR u0) (by unfold u; norm_num)
  have g : arith.fma_products.gamma K ≤ 46 / 10 ^ 13 := by
    unfold arith.fma_products.gamma
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h1 := (abs_le.mp err).1
  have h2 := mul_le_mul_of_nonneg_right g Stot0
  have w0 : 0 ≤ (w row).val := nn.2 f
  have h3 : (1 - 46 / 10 ^ 13) * Stot ≤ (w row).val + 2 * K * etaMin := by nlinarith
  have k : (1 : ℝ) ≤ (1 + 5 / 10 ^ 12) * (1 - 46 / 10 ^ 13) := by norm_num
  have h4 := mul_le_mul_of_nonneg_right k Stot0
  have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 5 / 10 ^ 12 by norm_num)
  nlinarith [h4, h5]

/-- Lines 118, 119: the factor `riesz (1 + 1e-9)`. -/
private lemma factor_low (M : ArithModel) {z : Float64Val} {zx : ℝ} (z1 : 1 ≤ zx) (le : z.IsFin → zx ≤ z.val)
    (f : (M.mul_rn z (M.add_rn float64One (lit M (1 / 10 ^ 9)))).IsFin) :
    (1 + 9 / 10 ^ 10) * zx ≤ (M.mul_rn z (M.add_rn float64One (lit M (1 / 10 ^ 9)))).val := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have a1 := mul_rn_isFin_args M f
  have a2 := add_rn_isFin_args M a1.2
  have c : |(1 : ℝ) / 10 ^ 9| ≤ omegaMax := by
    rw [abs_of_pos (by norm_num)]
    exact le_omegaMax_of_le (le_trans (by norm_num) (one_le_zpow₀ one_le_two (by norm_num : (0 : ℤ) ≤ 600)))
  obtain ⟨cf, cv⟩ := lit_val M c
  have c0 : (1 - u) * (1 / 10 ^ 9) - etaMin / 2 ≤ (lit M (1 / 10 ^ 9)).val := by
    rw [cv]; exact rn_ge M _ (by norm_num)
  have tiny : etaMin ≤ 1 / (10 ^ 100) ^ 3 := etaMin_small.trans (by norm_num)
  have c1 : (999 : ℝ) / 10 ^ 12 ≤ (lit M (1 / 10 ^ 9)).val := by
    refine le_trans ?_ c0
    have h : (999 : ℝ) / 10 ^ 12 + 1 / (10 ^ 100) ^ 3 ≤ (1 - u) * (1 / 10 ^ 9) := by unfold u; norm_num
    linarith
  have one : float64One.val = 1 := rfl
  have l0 : 0 ≤ (lit M (1 / 10 ^ 9)).val := le_trans (by norm_num) c1
  have s := one_sub_mul_le_add_rn M a1.2 (show 0 ≤ float64One.val + (lit M (1 / 10 ^ 9)).val by
    rw [one]; linarith)
  rw [one] at s
  have s1 : 1 + 99 / 10 ^ 11 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 9))).val := by
    refine le_trans ?_ s
    have h : (1 : ℝ) + 99 / 10 ^ 11 ≤ (1 - u) * (1 + 999 / 10 ^ 12) := by unfold u; norm_num
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg)
  have zz := le a1.1
  have p : zx * (1 + 99 / 10 ^ 11) ≤ z.val * (M.add_rn float64One (lit M (1 / 10 ^ 9))).val :=
    mul_le_mul zz s1 (by norm_num) (le_trans (by linarith) zz)
  rw [mul_rn_val M f]
  refine le_trans ?_ (rn_mono M p)
  have h := rn_ge M (zx * (1 + 99 / 10 ^ 11)) (mul_nonneg (by linarith) (by norm_num))
  refine le_trans ?_ h
  have k : (1 + 9 / 10 ^ 10 : ℝ) + 1 / (10 ^ 100) ^ 3 ≤ (1 - u) * (1 + 99 / 10 ^ 11) := by unfold u; norm_num
  have h1 := mul_le_mul_of_nonneg_left k (show 0 ≤ zx by linarith)
  have h2 : (1 : ℝ) / (10 ^ 100) ^ 3 ≤ zx * (1 / (10 ^ 100) ^ 3) := le_mul_of_one_le_left (by norm_num) z1
  nlinarith [h1, h2, tiny]

/-- The end of the bound: `w` the product at the node, `f` the node factor, `top` the maximum, `p` its product with the
factor, `v` the result. -/
private lemma sup_chain {zx fx φ w t top p c v Y Mt Fb : ℝ} (z1 : 1 ≤ zx) (z2 : zx ≤ 201) (f0 : 0 ≤ fx)
    (fF : fx ≤ Fb) (F : Fb ≤ 10 ^ 22) (M0 : 0 ≤ Mt) (w0 : 0 ≤ w) (top0 : 0 ≤ top)
    (Yw : Y ≤ (1 + 6 / 10 ^ 12) * w + (7 / 10 ^ 162 * Mt + 1 / (10 ^ 159) ^ 2))
    (φlow : (1 + 9 / 10 ^ 10) * zx ≤ φ) (tw : (1 - u) * (w * fx) - etaMin / 2 ≤ t) (tt : t ≤ top)
    (pt : (1 - u) * (top * φ) - etaMin / 2 ≤ p) (cl : (1 - u) * (1 / 10 ^ 140) - etaMin / 2 ≤ c)
    (vp : (1 - u) * (p + c) ≤ v) :
    (1 + 5 / 10 ^ 10) * (zx * fx * Y) + 1 / 10 ^ 140 / 2 - Mt * Fb * (3 / 2) / 10 ^ 159 ≤ v := by
  have u0 := u_nonneg
  have e0 := etaMin_pos
  have e1 := etaMin_small
  have one := one_sub_u_nonneg
  set φx := (1 + 9 / 10 ^ 10) * zx with hφ
  have φ0 : 0 ≤ φx := mul_nonneg (by norm_num) (by linarith)
  have φ1 : φx ≤ 202 := by
    refine (mul_le_mul_of_nonneg_left z2 (by norm_num)).trans ?_
    norm_num
  have p1 : (1 - u) * (((1 - u) * (w * fx) - etaMin / 2) * φx) - etaMin / 2 ≤ p := by
    refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ one) _) pt
    exact mul_le_mul (tw.trans tt) φlow φ0 top0
  have v1 : (1 - u) * ((1 - u) * (((1 - u) * (w * fx) - etaMin / 2) * φx) - etaMin / 2
      + ((1 - u) * (1 / 10 ^ 140) - etaMin / 2)) ≤ v :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add p1 cl) one) vp
  have v2 : (1 - u) ^ 3 * (w * fx * φx) + (1 - u) ^ 2 * (1 / 10 ^ 140) - 102 * etaMin ≤ v := by
    refine le_trans ?_ v1
    have h1 : (1 - u) ^ 2 * (etaMin / 2 * φx) ≤ etaMin / 2 * 202 := by
      have h2 : (1 - u) ^ 2 * (etaMin / 2 * φx) ≤ etaMin / 2 * φx :=
        mul_le_of_le_one_left (mul_nonneg (by linarith) φ0) (pow_le_one₀ one (by linarith))
      exact h2.trans (mul_le_mul_of_nonneg_left φ1 (by linarith))
    have h3 : (1 - u) * etaMin ≤ etaMin := mul_le_of_le_one_left e0.le (by linarith)
    nlinarith [h1, h3]
  have wf : 0 ≤ zx * fx := mul_nonneg (by linarith) f0
  have κ : (1 + 5 / 10 ^ 10) * (1 + 6 / 10 ^ 12) ≤ (1 - u) ^ 3 * (1 + 9 / 10 ^ 10) := by unfold u; norm_num
  have v3 : (1 + 5 / 10 ^ 10) * (zx * fx) * ((1 + 6 / 10 ^ 12) * w) ≤ (1 - u) ^ 3 * (w * fx * φx) := by
    have h := mul_le_mul_of_nonneg_right κ (mul_nonneg w0 wf)
    have e : (1 - u) ^ 3 * (w * fx * φx) = (1 - u) ^ 3 * (1 + 9 / 10 ^ 10) * (w * (zx * fx)) := by
      rw [hφ]; ring
    rw [e]
    refine le_trans (le_of_eq (by ring)) h
  set L := 7 / 10 ^ 162 * Mt + 1 / (10 ^ 159) ^ 2 with hL
  have L0 : 0 ≤ L := add_nonneg (mul_nonneg (by norm_num) M0) (by norm_num)
  have v4 : (1 + 5 / 10 ^ 10) * (zx * fx) * (Y - L) ≤ (1 + 5 / 10 ^ 10) * (zx * fx) * ((1 + 6 / 10 ^ 12) * w) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) wf)
  have Fb0 : 0 ≤ Fb := f0.trans fF
  have loss : (1 + 5 / 10 ^ 10) * (zx * fx) * L ≤ Mt * Fb * (3 / 2) / 10 ^ 159 + 1 / (10 ^ 145) ^ 2 := by
    have h1 : (1 + 5 / 10 ^ 10) * (zx * fx) ≤ (1 + 5 / 10 ^ 10) * (201 * Fb) :=
      mul_le_mul_of_nonneg_left (mul_le_mul z2 fF f0 (by norm_num)) (by norm_num)
    refine (mul_le_mul_of_nonneg_right h1 L0).trans ?_
    have e : (1 + 5 / 10 ^ 10) * (201 * Fb) * L
        = ((1 + 5 / 10 ^ 10) * 201 * (7 / 10 ^ 162)) * (Mt * Fb)
          + ((1 + 5 / 10 ^ 10) * 201 * (1 / (10 ^ 159) ^ 2)) * Fb := by rw [hL]; ring
    rw [e]
    have k1 : (1 + 5 / 10 ^ 10 : ℝ) * 201 * (7 / 10 ^ 162) ≤ 3 / 2 / 10 ^ 159 := by norm_num
    have k2 : (1 + 5 / 10 ^ 10 : ℝ) * 201 * (1 / (10 ^ 159) ^ 2) * 10 ^ 22 ≤ 1 / (10 ^ 145) ^ 2 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right k1 (mul_nonneg M0 Fb0)
    have h3 := mul_le_mul_of_nonneg_left F (show (0 : ℝ) ≤ (1 + 5 / 10 ^ 10) * 201 * (1 / (10 ^ 159) ^ 2) by norm_num)
    refine add_le_add (h2.trans (le_of_eq (by ring))) (h3.trans k2)
  have c140 : (1 : ℝ) / 10 ^ 140 / 2 + 1 / (10 ^ 145) ^ 2 + 102 * (1 / (10 ^ 160) ^ 2) ≤ (1 - u) ^ 2 * (1 / 10 ^ 140) := by
    unfold u; norm_num
  have split : (1 + 5 / 10 ^ 10) * (zx * fx) * (Y - L)
      = (1 + 5 / 10 ^ 10) * (zx * fx * Y) - (1 + 5 / 10 ^ 10) * (zx * fx) * L := by ring
  linarith only [v2, v3, v4, loss, c140, split, e1]

private lemma riesz_range {δt δx : ℝ} (t0 : 0 ≤ δt) (t1 : δt ≤ 3 / 2) (x0 : 0 ≤ δx) (x1 : δx ≤ 3 / 2) :
    1 ≤ 1 / (Real.cos δt * Real.cos δx) ∧ 1 / (Real.cos δt * Real.cos δx) ≤ 201 := by
  have p3 := Real.pi_gt_d4
  have p4 := Real.pi_lt_d4
  have low : ∀ d : ℝ, 0 ≤ d → d ≤ 3 / 2 → 706 / 10000 ≤ Real.cos d ∧ Real.cos d ≤ 1 := by
    intro d d0 d1
    refine ⟨?_, Real.cos_le_one d⟩
    have h1 : Real.cos (3 / 2) ≤ Real.cos d :=
      Real.cos_le_cos_of_nonneg_of_le_pi d0 (by linarith) d1
    have h2 : Real.cos (3 / 2) = Real.sin (Real.pi / 2 - 3 / 2) := by rw [Real.sin_pi_div_two_sub]
    set y := Real.pi / 2 - 3 / 2 with hy
    have y0 : 707 / 10000 ≤ y := by rw [hy]; linarith
    have y1 : y ≤ 708 / 10000 := by rw [hy]; linarith
    have h3 : y - y ^ 3 / 4 < Real.sin y := by
      have h := Real.sin_gt_sub_cube (x := y) (by linarith)
      have c : 0 ≤ y ^ 3 := pow_nonneg (by linarith) 3
      linarith
    have h4 : y ^ 3 ≤ (708 / 10000) ^ 3 := pow_le_pow_left₀ (by linarith) y1 3
    have h5 : (706 : ℝ) / 10000 ≤ 707 / 10000 - (708 / 10000) ^ 3 / 4 := by norm_num
    linarith
  obtain ⟨a1, a2⟩ := low δt t0 t1
  obtain ⟨b1, b2⟩ := low δx x0 x1
  have pos : 0 < Real.cos δt * Real.cos δx := mul_pos (by linarith) (by linarith)
  constructor
  · rw [le_div_iff₀ pos, one_mul]
    exact mul_le_one₀ a2 (by linarith) b2
  · rw [div_le_iff₀ pos]
    have h := mul_le_mul a1 b1 (by norm_num) (by linarith)
    nlinarith

/-- **`cell_suprema`**, the rounding, for one slab. `δt = n_t δ_t`, `δx = n_x δ_x`: below 1.5 (test line 90).
`fx τ ≥ (d(t_τ)/d_min)^P R^ρ`, `qx = 1 - x_a²`: the exact numbers of the Arb balls (spec Arb: the upper end is not below
them; `up_double`, sizes of the page). `floats_nn`: `float()` of the upper end of a ball of a number `≥ 0` is not
negative (it follows from the page's assumption on `up_double`: the result is not below its argument). `J ≤ 9`, `K ≤ 40401` (data check `defect/ranges.py:80`), `Fb ≤ 10^22` (page, "Small numbers").
`encl`: `evaluate_batch`. `mk`: exact and finite (lines 111-113). `old_nn`: a new entry is 0 (line 122) and the step keeps
this. `last`, `kept`: `cudaGetLastError` (contract of `product`).
A new entry is never plus infinity, if the old one is not (an infinite bound becomes "not a number" through `0 v`).
A finite new entry `s` has a finite old entry below it, is at least the double `1e-140`, and is at least `(1 + 5e-10)`
times the exact number of every node of the slab, plus `1e-140 / 2`, up to the loss by small numbers. -/
theorem cell_suprema.contract (M M0 : ArithModel) (lastError : List Bool → Prog ℤ) {Nt Nx nf K J : ℕ}
    (uf : Fin Nt → Option ℝ) (uz uq : Option ℝ) (weighted : Fin J → Bool)
    (a : Fin J → Fin Nt → Fin Nx → Fin nf → Fin K → ComplexBall) (mk : Fin K → Float64Val)
    (old : Fin nf → Float64Val) (A : Fin J → Fin Nt → Fin Nx → Fin nf → Fin K → ℂ)
    (fx : Fin Nt → ℝ) (qx δt δx Mt Fb : ℝ)
    (t0 : 0 ≤ δt) (t1 : δt ≤ 3 / 2) (x0 : 0 ≤ δx) (x1 : δx ≤ 3 / 2) (q0 : 0 ≤ qx) (q1 : qx ≤ 1)
    (f0 : ∀ τ, 0 ≤ fx τ) (fF : ∀ τ, fx τ ≤ Fb) (F_le : Fb ≤ 10 ^ 22) (slots : J ≤ 9) (keys : K ≤ 40401)
    (uf_ok : ∀ τ y, uf τ = some y → fx τ ≤ y ∧ (y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ y))
    (uz_ok : ∀ y, uz = some y → 1 / (Real.cos δt * Real.cos δx) ≤ y ∧ (y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ y))
    (uq_ok : ∀ y, uq = some y → qx ≤ y ∧ (y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ y))
    (encl : ∀ i τ ξ F k, EnclosesC (a i τ ξ F k) (A i τ ξ F k))
    (mk_fin : ∀ k, (mk k).IsFin) (mk0 : ∀ k, 0 ≤ (mk k).val) (mkM : ∑ k, (mk k).val ≤ Mt)
    (old_nn : ∀ F, NonNegOrInf (old F))
    (last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {f : Fin Nt → Float64Val} {new : Fin nf → Float64Val}
    (result : (f, new) ∈ cell_suprema M M0 lastError uf uz uq weighted a mk old)
    (floats_nn : ∀ τ, NonNegOrInf (f τ)) (F : Fin nf) :
    NonNegOrInf (new F) ∧ (old F ≠ .posInf → new F ≠ .posInf) ∧ ((new F).IsFin →
      (old F).IsFin ∧ (old F).val ≤ (new F).val ∧ (lit M (1 / 10 ^ 140)).val ≤ (new F).val ∧
      ∀ τ ξ, (1 + 5 / 10 ^ 10) * (1 / (Real.cos δt * Real.cos δx) * fx τ *
          ∑ k, (mk k).val * Real.sqrt (∑ i, (if weighted i then qx else 1) * ‖A i τ ξ F k‖ ^ 2))
          + 1 / 10 ^ 140 / 2 - Mt * Fb * (3 / 2) / 10 ^ 159 ≤ (new F).val) := by
  rw [cell_suprema_def] at result
  obtain ⟨f', hf, result⟩ := Prog.mem_bind.1 result
  obtain ⟨z, hz, result⟩ := Prog.mem_bind.1 result
  obtain ⟨q, hq, result⟩ := Prog.mem_bind.1 result
  obtain ⟨high, hhigh, result⟩ := Prog.mem_bind.1 result
  obtain ⟨low, hlow, result⟩ := Prog.mem_bind.1 result
  obtain ⟨w, hw, result⟩ := Prog.mem_bind.1 result
  change Fin (Nt * Nx * nf) → Float64Val at w
  obtain ⟨top, htop, result⟩ := Prog.mem_bind.1 result
  obtain ⟨mx, hmx, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  simp only [Prod.mk.injEq] at result
  obtain ⟨rfl, rfl⟩ := result
  have u0 := u_nonneg
  have e0 := etaMin_pos
  set zx := 1 / (Real.cos δt * Real.cos δx) with hzx
  obtain ⟨z1, z2⟩ := riesz_range t0 t1 x0 x1
  rw [← hzx] at z1 z2
  set factor := M.mul_rn z (M.add_rn float64One (lit M (1 / 10 ^ 9))) with hfactor
  set c := lit M (1 / 10 ^ 140) with hc
  set v := M.add_rn (M.mul_rn (top F) factor) c with hv
  have c140 : |(1 : ℝ) / 10 ^ 140| ≤ omegaMax := by
    rw [abs_of_pos (by norm_num)]
    exact le_omegaMax_of_le (le_trans (by norm_num) (one_le_zpow₀ one_le_two (by norm_num : (0 : ℤ) ≤ 600)))
  obtain ⟨cf, cv⟩ := lit_val M c140
  rw [← hc] at cf cv
  have c0 : 0 ≤ c.val := by rw [cv]; exact rn_nonneg M (by norm_num)
  have cnn : NonNegOrInf c := nonNegOrInf_of_fin cf c0
  -- the value of the rounded riesz factor, if it is finite
  have zle : z.IsFin → zx ≤ z.val := by
    intro zf
    have h := orbit.torus.up_double.contract M uz z hz
    rcases huz : uz with _ | y
    · exact absurd zf (h.1 huz)
    · obtain ⟨le, size⟩ := uz_ok y huz
      exact h.2 y zx huz (by linarith) le size zf
  have facnn : factor.IsFin → 0 ≤ factor.val := fun g =>
    le_trans (mul_nonneg (by norm_num) (by linarith)) (factor_low M z1 zle g)
  -- the product
  set bnd := fun i τ ξ F k => M.add_rn (M.add_rn (high i τ ξ F k) (low i τ ξ F k)) (a i τ ξ F k).rad with hbnd
  set sq := fun τ ξ F k => (List.finRange J).foldl (fun acc i => M.add_rn acc
    (M.mul_rn (M.mul_rn (bnd i τ ξ F k) (bnd i τ ξ F k)) (if weighted i then q else float64One)))
    float64Zero with hsq
  have rootnn : ∀ s : Float64Val, NonNegOrInf (M.sqrt_rn s) := by
    intro s
    rw [M.sqrt_rn_eq]
    cases s with
    | finite x hx =>
      dsimp only
      split_ifs with h
      · have r0 : 0 ≤ M.rn (Real.sqrt x) := rn_nonneg M (Real.sqrt_nonneg _)
        unfold roundRNVal
        split_ifs with h1 h2
        · exact ⟨by simp, fun _ => r0⟩
        · exact ⟨by simp, fun h => h.elim⟩
        · have z0 : Real.sqrt x = 0 := le_antisymm (le_of_not_gt h2) (Real.sqrt_nonneg _)
          rw [z0, rn_zero, abs_zero] at h1
          exact absurd omegaMax_nonneg h1
      · exact ⟨by simp, fun h => h.elim⟩
    | posInf => exact ⟨by simp, fun h => h.elim⟩
    | negInf => exact ⟨by simp, fun h => h.elim⟩
    | nan => exact ⟨by simp, fun h => h.elim⟩
  have prod := fun row => product_low M0 lastError keys hw last kept (fun _ _ => rootnn _) mk_fin mk0 row
  have wnn : ∀ ν : Fin (Nt * Nx), NonNegOrInf (w (finProdFinEquiv (ν, F)) : Float64Val) := fun ν => (prod _).1
  set t := fun ν : Fin (Nt * Nx) => M.mul_rn (w (finProdFinEquiv (ν, F)) : Float64Val)
    (f (finProdFinEquiv.symm ν).1) with ht
  have tnn : ∀ ν, NonNegOrInf (t ν) := fun ν => nonNegOrInf_mul_rn M (wnn ν) (floats_nn _)
  have topm := htop F
  have topnn : NonNegOrInf (top F) := by
    obtain ⟨⟨i, hi⟩, -⟩ := topm
    rw [hi]; exact tnn i
  have vfacts : v.IsFin → (top F).IsFin ∧ factor.IsFin ∧ (1 - u) * ((M.mul_rn (top F) factor).val + c.val) ≤ v.val ∧
      0 ≤ (M.mul_rn (top F) factor).val ∧ c.val ≤ v.val ∧
      (1 - u) * ((top F).val * factor.val) - etaMin / 2 ≤ (M.mul_rn (top F) factor).val := by
    intro g
    have a1 := add_rn_isFin_args M g
    have a2 := mul_rn_isFin_args M a1.1
    have top0 := topnn.2 a2.1
    have fac0 := facnn a2.2
    have pv := mul_rn_val M a1.1
    have p0 : 0 ≤ (M.mul_rn (top F) factor).val := by rw [pv]; exact rn_nonneg M (mul_nonneg top0 fac0)
    refine ⟨a2.1, a2.2, one_sub_mul_le_add_rn M g (add_nonneg p0 c0), p0, ?_, ?_⟩
    · have h : M.rn c.val ≤ v.val := by
        rw [hv, add_rn_val M g]; exact rn_mono M (by linarith)
      rwa [rn_of_unbounded M (isFloat64Unbounded_val cf)] at h
    · rw [pv]; exact rn_ge M _ (mul_nonneg top0 fac0)
  have vnn : v.IsFin → 0 ≤ v.val := fun g => c0.trans (vfacts g).2.2.2.2.1
  -- the maximum with the old entry, and `0 v`
  have mxm := hmx F
  change mx F ∈ Assume.torch.maximum (old F) v at mxm
  obtain ⟨⟨j, hj⟩, hle⟩ := mxm
  have newval : ∀ g : (M.add_rn (mx F) (M.mul_rn float64Zero v)).IsFin,
      v.IsFin ∧ (mx F).IsFin ∧ (M.add_rn (mx F) (M.mul_rn float64Zero v)).val = (mx F).val := by
    intro g
    have a1 := add_rn_isFin_args M g
    have a2 := mul_rn_isFin_args M a1.2
    refine ⟨a2.2, a1.1, ?_⟩
    have zv : (M.mul_rn float64Zero v).val = 0 := by
      have z : float64Zero.val = 0 := rfl
      rw [mul_rn_val M a1.2, z, zero_mul, rn_zero]
    rw [add_rn_val M g, zv, add_zero, rn_of_unbounded M (isFloat64Unbounded_val a1.1)]
  have mxnn : v.IsFin → NonNegOrInf (mx F) := by
    intro g
    rw [hj]
    fin_cases j
    · exact old_nn F
    · exact nonNegOrInf_of_fin g (vnn g)
  have zn : ¬v.IsFin → M.mul_rn float64Zero v = .nan := by
    intro g
    rw [M.mul_rn_eq]
    cases hv' : v with
    | finite x hx => exact absurd (show v.IsFin by rw [hv']; trivial) g
    | posInf => simp [float64Zero, ieeeMul]
    | negInf => simp [float64Zero, ieeeMul]
    | nan => simp [float64Zero, ieeeMul]
  have dead : ¬v.IsFin → M.add_rn (mx F) (M.mul_rn float64Zero v) = .nan := by
    intro g
    rw [zn g, M.add_rn_eq]
    cases mx F <;> simp [ieeeAdd]
  have newnn : NonNegOrInf (M.add_rn (mx F) (M.mul_rn float64Zero v)) := by
    by_cases g : v.IsFin
    · exact nonNegOrInf_add_rn M (mxnn g) (nonNegOrInf_mul_rn M nonNegOrInf_zero (nonNegOrInf_of_fin g (vnn g)))
    · rw [dead g]; exact ⟨by simp, fun h => h.elim⟩
  have stays : old F ≠ .posInf → M.add_rn (mx F) (M.mul_rn float64Zero v) ≠ .posInf := by
    intro no
    by_cases g : v.IsFin
    · have mx_no : mx F ≠ .posInf := by
        rw [hj]
        fin_cases j
        · exact no
        · intro h
          change v = .posInf at h
          rw [h] at g; exact g
      have zv : M.mul_rn float64Zero v = float64Zero := by
        rw [M.mul_rn_eq]
        cases hv' : v with
        | finite x hx => simp [float64Zero, ieeeMul, roundRNVal, rn_zero M, omegaMax_nonneg]
        | posInf => rw [hv'] at g; exact g.elim
        | negInf => rw [hv'] at g; exact g.elim
        | nan => rw [hv'] at g; exact g.elim
      rw [zv, M.add_rn_eq]
      cases hm : mx F with
      | finite x hx => simp [float64Zero, ieeeAdd, roundRNVal, rn_of_isFloat64 M hx, hx.2]
      | posInf => exact absurd hm mx_no
      | negInf => simp [float64Zero, ieeeAdd]
      | nan => simp [ieeeAdd]
    · rw [dead g]; simp
  refine ⟨newnn, stays, fun nf => ?_⟩
  obtain ⟨vf, mxf, nv⟩ := newval nf
  have both : ∀ i : Fin 2, (![old F, v] i).le (mx F) := by
    rcases hle with h | h
    · rw [h] at mxf; exact mxf.elim
    · exact h
  have le_fin : ∀ x y : Float64Val, x.le y → x.IsFin → y.IsFin → x.val ≤ y.val := by
    intro x y h hx hy
    obtain ⟨p, hp, rfl⟩ := exists_finite_of_isFin hx
    obtain ⟨s, hs, rfl⟩ := exists_finite_of_isFin hy
    exact h
  have le_is_fin : ∀ x y : Float64Val, x.le y → y.IsFin → NonNegOrInf x → x.IsFin := by
    intro x y h hy nn
    obtain ⟨s, hs, rfl⟩ := exists_finite_of_isFin hy
    rcases x with ⟨p, hp⟩ | _ | _ | _
    · trivial
    · exact h.elim
    · exact absurd rfl nn.1
    · exact h.elim
  have oldf : (old F).IsFin := le_is_fin _ _ (both 0) mxf (old_nn F)
  have oldle : (old F).val ≤ (mx F).val := le_fin _ _ (both 0) oldf mxf
  have vle : v.val ≤ (mx F).val := le_fin _ _ (both 1) vf mxf
  obtain ⟨topf, facf, vlow, p0, cv_le, plow⟩ := vfacts vf
  rw [nv]
  refine ⟨oldf, oldle, cv_le.trans vle, fun τ ξ => le_trans ?_ vle⟩
  -- the node `(τ, ξ)`
  set ν : Fin (Nt * Nx) := finProdFinEquiv (τ, ξ) with hν
  have ντ : finProdFinEquiv.symm ν = (τ, ξ) := by rw [hν, Equiv.symm_apply_apply]
  have tle : (t ν).le (top F) := by
    obtain ⟨-, h⟩ := topm
    rcases h with h | h
    · rw [h] at topf; exact topf.elim
    · exact h ν
  have tf : (t ν).IsFin := le_is_fin _ _ tle topf (tnn ν)
  have tv : (t ν).val ≤ (top F).val := le_fin _ _ tle tf topf
  have args := mul_rn_isFin_args M tf
  have wf : (w (finProdFinEquiv (ν, F)) : Float64Val).IsFin := args.1
  have ff : (f τ).IsFin := by have := args.2; rwa [ντ] at this
  have fle : fx τ ≤ (f τ).val := by
    have h := orbit.torus.up_double.contract M (uf τ) (f τ) (hf τ)
    rcases huf : uf τ with _ | y
    · exact absurd ff (h.1 huf)
    · obtain ⟨le, size⟩ := uf_ok τ y huf
      exact h.2 y (fx τ) huf (f0 τ) le size ff
  have w0 : 0 ≤ (w (finProdFinEquiv (ν, F)) : Float64Val).val := (wnn ν).2 wf
  have tlow : (1 - u) * ((w (finProdFinEquiv (ν, F)) : Float64Val).val * fx τ) - etaMin / 2 ≤ (t ν).val := by
    have e : (t ν).val = M.rn ((w (finProdFinEquiv (ν, F)) : Float64Val).val * (f τ).val) := by
      have et : t ν = M.mul_rn (w (finProdFinEquiv (ν, F)) : Float64Val) (f τ) := by
        change M.mul_rn _ (f (finProdFinEquiv.symm ν).1) = _
        rw [ντ]
      have g := tf
      rw [et] at g ⊢
      exact mul_rn_val M g
    rw [e]
    exact (rn_ge M _ (mul_nonneg w0 (f0 τ))).trans (rn_mono M (mul_le_mul_of_nonneg_left fle w0))
  -- the row of the node
  obtain ⟨rf, rsum⟩ := (prod (finProdFinEquiv (ν, F))).2 wf
  have row1 : finProdFinEquiv.symm (finProdFinEquiv (ν, F)) = (ν, F) := Equiv.symm_apply_apply _ _
  set r : Fin K → Float64Val := fun k => M.sqrt_rn (sq τ ξ F k) with hr
  have rowr : ∀ k, (M.sqrt_rn (sq (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (ν, F))).1).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv (ν, F))).1).2
      (finProdFinEquiv.symm (finProdFinEquiv (ν, F))).2 k)) = r k := by
    intro k
    rw [row1]
    dsimp only
    rw [ντ]
  have rf' : ∀ k, (r k).IsFin := fun k => by rw [← rowr]; exact rf k
  have rsum' : ∑ k, (r k).val * (mk k).val
      ≤ (1 + 5 / 10 ^ 12) * ((w (finProdFinEquiv (ν, F)) : Float64Val).val + 2 * K * etaMin) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) rsum
    rw [← rowr]
  set N : Fin K → ℝ := fun k => Real.sqrt (∑ i, (if weighted i then qx else 1) * ‖A i τ ξ F k‖ ^ 2) with hN
  have keyb : ∀ k, N k ≤ (1 + 20 * u) * (r k).val + 7 / 10 ^ 162 := by
    intro k
    refine key_low M slots (fun i => bnd i τ ξ F k) (fun i => if weighted i then q else float64One)
      (fun i => if weighted i then qx else 1) (fun i => A i τ ξ F k) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (rf' k)
    · split_ifs
      · exact q0
      · exact zero_le_one
    · split_ifs
      · exact q1
      · exact le_rfl
    · intro g
      split_ifs at g ⊢
      · have h := orbit.torus.up_double.contract M uq q hq
        rcases huq : uq with _ | y
        · exact absurd g (h.1 huq)
        · obtain ⟨le, size⟩ := uq_ok y huq
          exact h.2 y qx huq q0 le size g
      · exact le_rfl
    · intro g
      exact bound_low M (encl i τ ξ F k) (hhigh i τ ξ F k) (hlow i τ ξ F k) g
  have Mt0 : 0 ≤ Mt := le_trans (Finset.sum_nonneg fun k _ => mk0 k) mkM
  have Yw : ∑ k, (mk k).val * N k ≤ (1 + 6 / 10 ^ 12) * (w (finProdFinEquiv (ν, F)) : Float64Val).val
      + (7 / 10 ^ 162 * Mt + 1 / (10 ^ 159) ^ 2) := by
    have h1 : ∑ k, (mk k).val * N k
        ≤ (1 + 20 * u) * ∑ k, (r k).val * (mk k).val + 7 / 10 ^ 162 * ∑ k, (mk k).val := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (mul_le_mul_of_nonneg_left (keyb k) (mk0 k)).trans_eq ?_
      ring
    have h2 := mul_le_mul_of_nonneg_left rsum' (show (0 : ℝ) ≤ 1 + 20 * u by positivity)
    have h3 := mul_le_mul_of_nonneg_left mkM (show (0 : ℝ) ≤ 7 / 10 ^ 162 by norm_num)
    have k1 : (1 + 20 * u) * (1 + 5 / 10 ^ 12) ≤ 1 + 6 / 10 ^ 12 := by unfold u; norm_num
    have h4 := mul_le_mul_of_nonneg_right k1 w0
    have KR : (K : ℝ) ≤ 40401 := by exact_mod_cast keys
    have h5 : (1 + 20 * u) * (1 + 5 / 10 ^ 12) * (2 * K * etaMin) ≤ 1 / (10 ^ 159) ^ 2 := by
      have h6 : (1 + 20 * u) * (1 + 5 / 10 ^ 12) ≤ 2 := by unfold u; norm_num
      have h7 : 2 * (K : ℝ) * etaMin ≤ 80802 * etaMin := mul_le_mul_of_nonneg_right (by linarith) e0.le
      have h8 := mul_le_mul h6 h7 (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) e0.le) zero_le_two
      refine h8.trans ?_
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left etaMin_tiny (by norm_num)).trans (by norm_num)
    nlinarith [h1, h2, h3, h4, h5]
  have cl : (1 - u) * (1 / 10 ^ 140) - etaMin / 2 ≤ c.val := by
    rw [cv]; exact rn_ge M _ (by norm_num)
  have φlow : (1 + 9 / 10 ^ 10) * zx ≤ factor.val := factor_low M z1 zle facf
  exact sup_chain z1 z2 (f0 τ) (fF τ) F_le Mt0 w0 (topnn.2 topf) Yw φlow tlow tv plow cl vlow

/-! ### Over the cell -/

/-- **`cell_suprema`**, conclusion 2 of the page, from the numbers of the nodes. `g k i` is the exact `R^ρ A_{k,i}` and
`h = (d/d_min)^P ≥ 1` in the coordinates of the cell; `h g` is a polynomial of the degrees of the plan
(`plan_suprema`); `θt`, `θx`: the nodes, with covering radii `dt`, `dx` (`covering_radius`); `cw i ≤ C i`: the weight
`c_i(x)` on the cell. `nodes`: what `cell_suprema.contract` says for every node of every slab of the cell (the entry only
grows from slab to slab). `poly`: `plan_suprema`. `Mt`, `Fb`: sizes of `Σ_k m_k` and of the node factors, from the page,
"Small numbers": `Σ_k m_k ≤ 80802·200` and factors `≤ 401³·6·10¹³`; for `ρ = n = 0`, `80802` and `401³`. -/
theorem cell_suprema.over_cell {K J Nt Nx nt nx : ℕ} (m : Fin K → ℝ) (C : Fin J → ℝ) (m0 : ∀ k, 0 ≤ m k)
    (C0 : ∀ i, 0 ≤ C i) (g : Fin K → Fin J → ℝ → ℝ → ℂ) (h : ℝ → ℝ) (cw : Fin J → ℝ → ℝ)
    (c : Fin K → Fin J → Fin (nt + 1) → Fin (nx + 1) → ℂ) (θt : Fin Nt → ℝ) (θx : Fin Nx → ℝ) (dt dx : ℝ)
    (A : Fin J → Fin Nt → Fin Nx → Fin K → ℂ) (Rρ fx : Fin Nt → ℝ) (s Mt Fb : ℝ)
    (range_t : ∀ i, θt i ∈ Set.Icc 0 Real.pi) (range_x : ∀ i, θx i ∈ Set.Icc 0 Real.pi)
    (dt0 : 0 ≤ dt) (dx0 : 0 ≤ dx) (cover_t : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θt i| ≤ dt)
    (cover_x : ∀ a ∈ Set.Icc 0 Real.pi, ∃ i, |a - θx i| ≤ dx)
    (test_t : (nt : ℝ) * dt ≤ 3 / 2) (test_x : (nx : ℝ) * dx ≤ 3 / 2)
    (h1 : ∀ y1 ∈ Set.Icc (-1 : ℝ) 1, 1 ≤ h y1)
    (poly : ∀ k i, ∀ y1 ∈ Set.Icc (-1 : ℝ) 1, ∀ y2 ∈ Set.Icc (-1 : ℝ) 1,
      (h y1 : ℂ) * g k i y1 y2 = poly2 (c k i) y1 y2)
    (weight : ∀ i, ∀ y2 ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ cw i y2 ∧ cw i y2 ≤ C i)
    (at_node : ∀ k i τ ξ, g k i (Real.cos (θt τ)) (Real.cos (θx ξ)) = (Rρ τ : ℂ) * A i τ ξ k)
    (R0 : ∀ τ, 0 ≤ Rρ τ) (factor : ∀ τ, h (Real.cos (θt τ)) * Rρ τ ≤ fx τ)
    (nodes : ∀ τ ξ, (1 + 5 / 10 ^ 10) * (1 / (Real.cos ((nt : ℝ) * dt) * Real.cos ((nx : ℝ) * dx)) * fx τ *
        ∑ k, m k * Real.sqrt (∑ i, C i * ‖A i τ ξ k‖ ^ 2)) + 1 / 10 ^ 140 / 2 - Mt * Fb * (3 / 2) / 10 ^ 159 ≤ s)
    {y1 y2 : ℝ} (hy1 : y1 ∈ Set.Icc (-1 : ℝ) 1) (hy2 : y2 ∈ Set.Icc (-1 : ℝ) 1) :
    let Φ := ∑ k, m k * Real.sqrt (∑ i, cw i y2 * ‖g k i y1 y2‖ ^ 2)
    (Mt * Fb ≤ 3 * 10 ^ 18 → Φ ≤ s) ∧
    (Mt * Fb ≤ 65 * 10 ^ 27 → Φ - 1 / 10 ^ 130 ≤ s ∧ (1 / 10 ^ 120 ≤ Φ → Φ ≤ s)) := by
  intro Φ
  set N : Fin Nt → Fin Nx → ℝ := fun τ ξ => ∑ k, m k * Real.sqrt (∑ i, C i * ‖A i τ ξ k‖ ^ 2) with hN
  set zx := 1 / (Real.cos ((nt : ℝ) * dt) * Real.cos ((nx : ℝ) * dx)) with hzx
  have nonempty_t : Nonempty (Fin Nt) := by
    obtain ⟨i, -⟩ := cover_t 0 ⟨le_rfl, Real.pi_pos.le⟩; exact ⟨i⟩
  have nonempty_x : Nonempty (Fin Nx) := by
    obtain ⟨i, -⟩ := cover_x 0 ⟨le_rfl, Real.pi_pos.le⟩; exact ⟨i⟩
  obtain ⟨⟨τ, ξ⟩, big⟩ := Finite.exists_max fun p : Fin Nt × Fin Nx => fx p.1 * N p.1 p.2
  have N0 : ∀ τ ξ, 0 ≤ N τ ξ := fun τ ξ => Finset.sum_nonneg fun k _ => mul_nonneg (m0 k) (Real.sqrt_nonneg _)
  have h0 : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h y := fun y hy => le_trans zero_le_one (h1 y hy)
  have cosmem : ∀ x : ℝ, Real.cos x ∈ Set.Icc (-1 : ℝ) 1 := fun x => ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have scale : ∀ (k : Fin K) (i : Fin J) (lam : ℝ), 0 ≤ lam → ∀ z : ℂ, ‖(lam : ℂ) * z‖ = lam * ‖z‖ := by
    intro _ _ lam l z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg l]
  have atn : ∀ τ' ξ', ∑ k, m k * Real.sqrt (∑ i, C i *
      ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2) ≤ fx τ * N τ ξ := by
    intro τ' ξ'
    refine le_trans ?_ (big (τ', ξ'))
    have lam0 : 0 ≤ h (Real.cos (θt τ')) * Rρ τ' := mul_nonneg (h0 _ (cosmem _)) (R0 _)
    have each : ∀ k i, ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖
        = h (Real.cos (θt τ')) * Rρ τ' * ‖A i τ' ξ' k‖ := by
      intro k i
      rw [← poly k i _ (cosmem _) _ (cosmem _), at_node, ← mul_assoc, ← Complex.ofReal_mul]
      exact scale k i _ lam0 _
    have key : ∀ k, Real.sqrt (∑ i, C i * ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2)
        = h (Real.cos (θt τ')) * Rρ τ' * Real.sqrt (∑ i, C i * ‖A i τ' ξ' k‖ ^ 2) := by
      intro k
      have e : ∑ i, C i * ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2
          = (h (Real.cos (θt τ')) * Rρ τ') ^ 2 * ∑ i, C i * ‖A i τ' ξ' k‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [each]; ring
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq lam0]
    have e : ∑ k, m k * Real.sqrt (∑ i, C i * ‖poly2 (c k i) (Real.cos (θt τ')) (Real.cos (θx ξ'))‖ ^ 2)
        = h (Real.cos (θt τ')) * Rρ τ' * N τ' ξ' := by
      rw [hN]
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [key]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (factor τ') (N0 _ _)
  have p3 := Real.pi_gt_three
  have samp := cell_suprema.sampling m C m0 C0 c θt θx dt dx _ range_t range_x dt0 dx0 cover_t cover_x
    (lt_of_le_of_lt test_t (by linarith)) (lt_of_le_of_lt test_x (by linarith)) atn hy1 hy2
  have low : Φ ≤ ∑ k, m k * Real.sqrt (∑ i, C i * ‖poly2 (c k i) y1 y2‖ ^ 2) := by
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => ?_)) (m0 k)
    have w := weight i y2 hy2
    have e : ‖g k i y1 y2‖ ≤ ‖poly2 (c k i) y1 y2‖ := by
      rw [← poly k i y1 hy1 y2 hy2, scale k i _ (h0 y1 hy1)]
      exact le_mul_of_one_le_left (norm_nonneg _) (h1 y1 hy1)
    exact mul_le_mul w.2 (pow_le_pow_left₀ (norm_nonneg _) e 2) (sq_nonneg _) (C0 i)
  have Φle : Φ ≤ zx * fx τ * N τ ξ := by
    refine (low.trans samp).trans_eq ?_
    rw [hzx, div_div]; ring
  have Φ0 : 0 ≤ Φ := Finset.sum_nonneg fun k _ => mul_nonneg (m0 k) (Real.sqrt_nonneg _)
  have main : (1 + 5 / 10 ^ 10) * Φ + 1 / 10 ^ 140 / 2 - Mt * Fb * (3 / 2) / 10 ^ 159 ≤ s := by
    refine le_trans ?_ (nodes τ ξ)
    exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left Φle (by norm_num)) le_rfl) _
  have loss : ∀ B : ℝ, Mt * Fb ≤ B → Mt * Fb * (3 / 2) / 10 ^ 159 ≤ B * (3 / 2) / 10 ^ 159 := fun B hB =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by norm_num)) (by norm_num)
  refine ⟨fun small => ?_, fun size => ?_⟩
  · have h2 := loss _ small
    have k : (3 * 10 ^ 18 : ℝ) * (3 / 2) / 10 ^ 159 ≤ 1 / 10 ^ 140 / 2 := by norm_num
    linarith only [main, h2, k, Φ0]
  · have h2 := loss _ size
    have k : (65 * 10 ^ 27 : ℝ) * (3 / 2) / 10 ^ 159 ≤ 1 / 10 ^ 130 := by norm_num
    have c0 : (0 : ℝ) ≤ 1 / 10 ^ 140 / 2 := by norm_num
    refine ⟨by linarith only [main, h2, k, c0, Φ0], fun big' => ?_⟩
    have k2 : (65 * 10 ^ 27 : ℝ) * (3 / 2) / 10 ^ 159 ≤ 5 / 10 ^ 10 * (1 / 10 ^ 120) := by norm_num
    have h3 := mul_le_mul_of_nonneg_left big' (show (0 : ℝ) ≤ 5 / 10 ^ 10 by norm_num)
    linarith only [main, h2, k2, h3, c0]

/-! ### The assumptions can hold together -/

private lemma exists_bind_with {α β : Type} {p : Prog α} {g : α → Prog β} {Q : β → Prop} (hp : ∃ a, a ∈ p)
    (hg : ∀ a ∈ p, ∃ b, b ∈ g a ∧ Q b) : ∃ b, b ∈ (p >>= g) ∧ Q b := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb, q⟩ := hg a ha
  exact ⟨b, Prog.mem_bind.2 ⟨a, ha, hb⟩, q⟩

private lemma exists_bind_at {α β : Type} {p : Prog α} {g : α → Prog β} {Q : β → Prop} (a : α) (ha : a ∈ p)
    (hg : ∃ b, b ∈ g a ∧ Q b) : ∃ b, b ∈ (p >>= g) ∧ Q b := by
  obtain ⟨b, hb, q⟩ := hg
  exact ⟨b, Prog.mem_bind.2 ⟨a, ha, hb⟩, q⟩

/-- The assumptions of `cell_suprema.contract` can hold together: one node, one field, one key, one weighted slot with
a ball that is exactly 0; all upper ends, the multiplicity and the node factor are 1. There is a result with a node
factor that is not negative, and the contract applies to it. -/
example (M M0 : ArithModel) : ∃ (lastError : List Bool → Prog ℤ) (f new : Fin 1 → Float64Val),
    (f, new) ∈ cell_suprema M M0 lastError (Nt := 1) (Nx := 1) (nf := 1) (K := 1) (J := 1) (fun _ => some 1) (some 1)
      (some 1) (fun _ => true) (fun _ _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩)
      (fun _ => float64One) (fun _ => float64Zero) ∧
    NonNegOrInf (new 0) := by
  set lastError : List Bool → Prog ℤ :=
    fun l => Prog.any fun s => if l = [true] ∨ l = [true, true] then s = 0 else s = 1 with hl
  have one : (0 : ℤ) ∈ lastError [true] := by
    rw [hl]; exact Prog.mem_any.2 (by simp)
  have two : (0 : ℤ) ∈ lastError [true, true] := by
    rw [hl]; exact Prog.mem_any.2 (by simp)
  have last : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0 := by
    intro l s h
    have n1 : l ++ [false] ≠ [true] := fun e => by
      have := congrArg List.getLast? e; simp at this
    have n2 : l ++ [false] ≠ [true, true] := fun e => by
      have := congrArg List.getLast? e; simp at this
    have h' : s = 1 := by simpa [hl, n1, n2] using h
    omega
  have kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0 := by
    intro s h
    have h' : s = 1 := by simpa [hl] using h
    omega
  -- the node factor: `float()` returns 1
  set w := M.mul_rn float64One (lit M (1 + 2 ^ (-50 : ℤ))) with hw
  have wnn : NonNegOrInf w := nonNegOrInf_mul_rn M nonNegOrInf_one (nni_lit M (by positivity))
  have up : w ∈ orbit.torus.up_double M (some 1) := by
    rw [orbit.torus.up_double_def]
    refine Prog.mem_bind.2 ⟨float64One, ?_, Prog.mem_pure.2 rfl⟩
    refine Prog.mem_any.2 ?_
    change float64One.IsFin → |float64One.val - 1| ≤ 6 * u * |(1 : ℝ)|
    intro _
    have o : float64One.val = 1 := rfl
    rw [o, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u_nonneg) (abs_nonneg _)
  have run : ∃ r, r ∈ cell_suprema M M0 lastError (Nt := 1) (Nx := 1) (nf := 1) (K := 1) (J := 1) (fun _ => some 1)
      (some 1) (some 1) (fun _ => true)
      (fun _ _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩)
      (fun _ => float64One) (fun _ => float64Zero) ∧ r.1 = fun _ => w := by
    rw [cell_suprema_def]
    have first : (fun _ => w) ∈ Prog.each (fun _ : Fin 1 => orbit.torus.up_double M (some 1)) :=
      Prog.mem_each.2 fun _ => up
    refine exists_bind_at _ first ?_
    refine exists_bind_with (orbit.torus.up_double.exists_result M _) fun _ _ => ?_
    refine exists_bind_with (orbit.torus.up_double.exists_result M _) fun _ _ => ?_
    refine exists_bind_with (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
      Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.cuda.exists_abs M _) fun _ _ => ?_
    refine exists_bind_with (Prog.exists_each fun _ => Prog.exists_each fun _ => Prog.exists_each fun _ =>
      Prog.exists_each fun _ => Prog.exists_each fun _ => Assume.cuda.exists_abs M _) fun _ _ => ?_
    refine exists_bind_with (arith.fma_products.exists_matrix_vector M0 one two (k := .real) _ _
      (by norm_num [arith.fma_products.ceil_div])) fun _ _ => ?_
    refine exists_bind_with (Prog.exists_each fun _ => Assume.torch.exists_max (by norm_num) _) fun _ _ => ?_
    refine exists_bind_with (Prog.exists_each fun _ => Assume.torch.exists_maximum _ _) fun _ _ => ?_
    exact ⟨_, Prog.mem_pure.2 rfl, rfl⟩
  obtain ⟨⟨f, new⟩, result, ef⟩ := run
  change f = fun _ => w at ef
  have enc : EnclosesC ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩ 0 := by
    refine ⟨nonNegOrInf_zero, ?_⟩
    have z : IsFloat64 (0 : ℝ) := isFloat64_zero
    simp [WideValidComplex, float64Zero, WidePart, WideSizeCond, partErrSq, z]
  have size : ∀ y : ℝ, y = 1 → y = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ y := fun y h => by
    subst h; exact Or.inr (zpow_le_one_of_nonpos₀ one_le_two (by norm_num))
  have flat : (1 : ℝ) / (Real.cos 0 * Real.cos 0) ≤ 1 := by simp
  have o1 : float64One.val = 1 := rfl
  have c := cell_suprema.contract M M0 lastError (Nt := 1) (Nx := 1) (nf := 1) (K := 1) (J := 1) (fun _ => some 1)
    (some 1) (some 1) (fun _ => true)
    (fun _ _ _ _ _ => ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩) (fun _ => float64One)
    (fun _ => float64Zero) (fun _ _ _ _ _ => 0) (fun _ => 1) 1 0 0 1 1 le_rfl (by norm_num) le_rfl (by norm_num)
    zero_le_one le_rfl (fun _ => zero_le_one) (fun _ => le_rfl) (by norm_num) (by norm_num) (by norm_num)
    (fun _ y h => by
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl, size _ rfl⟩)
    (fun y h => by
      obtain rfl := Option.some.inj h
      exact ⟨flat, size _ rfl⟩)
    (fun y h => by
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl, size _ rfl⟩)
    (fun _ _ _ _ _ => enc) (fun _ => trivial) (fun _ => by rw [o1]; norm_num) (by simp [o1])
    (fun _ => nonNegOrInf_zero) last kept result (fun _ => by rw [ef]; exact wnn) 0
  exact ⟨lastError, f, new, result, c.1⟩

/-- The assumptions of `cell_suprema.over_cell` can hold together: one node in each direction, covering radius `π/2`,
degree 0, a field that is 0, the entry 1. -/
example : (0 : ℝ) ≤ 1 := by
  have cover : ∀ a ∈ Set.Icc 0 Real.pi, ∃ _ : Fin 1, |a - Real.pi / 2| ≤ Real.pi / 2 := fun a ha =>
    ⟨0, abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩
  have mid : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have half : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have h := cell_suprema.over_cell (K := 1) (J := 1) (Nt := 1) (Nx := 1) (nt := 0) (nx := 0) (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ _ _ _ => 0) (fun _ => 1) (fun _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ => Real.pi / 2) (fun _ => Real.pi / 2) (Real.pi / 2) (Real.pi / 2) (fun _ _ _ _ => 0) (fun _ => 0)
    (fun _ => 1) 1 1 1 (fun _ => mid) (fun _ => mid) half half cover cover (by norm_num) (by norm_num)
    (fun _ _ => le_rfl) (fun _ _ _ _ _ _ => by simp [poly2]) (fun _ _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun _ _ _ _ => by simp) (fun _ => le_rfl) (fun _ => by norm_num) (fun _ _ => by norm_num)
    (y1 := 0) (y2 := 0) h0 h0
  exact le_of_eq_of_le (by simp) (h.1 (by norm_num))

end orbit.suprema
