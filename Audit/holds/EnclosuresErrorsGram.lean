import Audit.holds.EnclosuresErrorsDefs
import Audit.models.cell_models
import Mathlib.Analysis.Complex.Exponential

/-!
# `holds/enclosures.py`: `HoldErrors._quadrature`, the tail, the combinations and the Gram matrix

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

namespace HoldErrors._quadrature

/-! ## The tail, line 752 -/

private lemma watched_mul (M : ArithModel) (a b : Float64Val) (h : (M.mul_rn a b).IsFin)
    (q : Monitor.small (a.val * b.val) (M.mul_rn a b) = false) (h0 : 0 ≤ a.val * b.val) :
    (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val := by
  have hv := mul_rn_val M h
  rcases eq_or_ne (a.val * b.val) 0 with hp | hp
  · rw [hv, hp, mul_zero, rn_zero]
  rw [Monitor.small_eq_false] at q
  have big : (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.mul_rn a b).val := by
    refine le_of_not_gt fun hc => hp (q h ?_)
    rw [abs_of_nonneg (by rw [hv]; exact rn_nonneg M h0)]
    exact hc
  rw [hv]
  refine rn_ge_of_normal M (le_of_not_gt fun hc => ?_)
  have h1 : M.rn (a.val * b.val) ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
    (rn_mono M hc.le).trans (le_of_eq (rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))))
  rw [← hv] at h1
  exact absurd (le_trans big h1) (not_le.2 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))

theorem tail.contract : tail.Contract := by
  intro M n nm old rem W mu hnm hold hr hW hmu quiet out hout hf
  have u0 := u_nonneg
  have hu0 := one_sub_u_nonneg
  have hu1 := one_sub_u_le_one
  unfold tail at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨sm, hsm, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  set term : Fin (n * nm) → Float64Val := fun k =>
    tail_term M (rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (W (finProdFinEquiv.symm k).1)
      (mu (finProdFinEquiv.symm k).2) with hterm
  have tn : ∀ k, NonNegOrInf (term k) := fun k =>
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (hr _ _) (hr _ _)) (hW _)) (hmu _)
  have sl := torch.sum_lower M hsm tn
  have a := add_rn_isFin_args M hf
  have tf := (sl.2 a.2).1
  have ssum := (sl.2 a.2).2
  have s0 : 0 ≤ sm.val := sl.1.2 a.2
  have o0 : 0 ≤ old.val := hold.2 a.1
  have per : ∀ k, (1 - u) ^ 3 * ((rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).val ^ 2
      * (W (finProdFinEquiv.symm k).1).val * (mu (finProdFinEquiv.symm k).2).val) ≤ (term k).val := by
    intro k
    set p := (finProdFinEquiv.symm k).1 with hp
    set b := (finProdFinEquiv.symm k).2 with hb
    have q := quiet p b
    have f3 : (tail_term M (rem p b) (W p) (mu b)).IsFin := tf k
    have f2 := mul_rn_isFin_args M f3
    have f1 := mul_rn_isFin_args M f2.1
    have r0 : 0 ≤ (rem p b).val := (hr p b).2 (mul_rn_isFin_args M f1.1).1
    have W0 : 0 ≤ (W p).val := (hW p).2 f1.2
    have m0 : 0 ≤ (mu b).val := (hmu b).2 f2.2
    have q1 := watched_mul M _ _ f1.1 q.1 (mul_nonneg r0 r0)
    have n1 : 0 ≤ (M.mul_rn (rem p b) (rem p b)).val := by
      rw [mul_rn_val M f1.1]; exact rn_nonneg M (mul_nonneg r0 r0)
    have q2 := watched_mul M _ _ f2.1 q.2.1 (mul_nonneg n1 W0)
    have n2 : 0 ≤ (M.mul_rn (M.mul_rn (rem p b) (rem p b)) (W p)).val := by
      rw [mul_rn_val M f2.1]; exact rn_nonneg M (mul_nonneg n1 W0)
    have q3 := watched_mul M _ _ f3 q.2.2 (mul_nonneg n2 m0)
    have e : (term k).val = (M.mul_rn (M.mul_rn (M.mul_rn (rem p b) (rem p b)) (W p)) (mu b)).val := rfl
    rw [e]
    refine le_trans ?_ q3
    have c1 := mul_le_mul_of_nonneg_right q1 W0
    have c2 := le_trans (mul_le_mul_of_nonneg_left c1 hu0) q2
    have c3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 m0) hu0
    refine le_trans (le_of_eq ?_) c3
    ring
  set E := ∑ p, ∑ b, (rem p b).val ^ 2 * (W p).val * (mu b).val with hE
  have split : ∑ k : Fin (n * nm), ((rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).val ^ 2
      * (W (finProdFinEquiv.symm k).1).val * (mu (finProdFinEquiv.symm k).2).val) = E := by
    rw [hE, ← finProdFinEquiv.sum_comp (fun k : Fin (n * nm) =>
      (rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).val ^ 2
        * (W (finProdFinEquiv.symm k).1).val * (mu (finProdFinEquiv.symm k).2).val)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
  have E0 : 0 ≤ E := by
    rw [← split]
    refine Finset.sum_nonneg fun k _ => ?_
    have f3 : (tail_term M (rem (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (W (finProdFinEquiv.symm k).1)
      (mu (finProdFinEquiv.symm k).2)).IsFin := tf k
    have f2 := mul_rn_isFin_args M f3
    have f1 := mul_rn_isFin_args M f2.1
    exact mul_nonneg (mul_nonneg (sq_nonneg _) ((hW _).2 f1.2)) ((hmu _).2 f2.2)
  have sumt : (1 - u) ^ 3 * E ≤ ∑ k, (term k).val := by
    rw [← split, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => per k
  have s1 : (1 - u) ^ (n * nm - 1) * ((1 - u) ^ 3 * E) ≤ sm.val :=
    le_trans (mul_le_mul_of_nonneg_left sumt (pow_nonneg hu0 _)) ssum
  have outv : (M.add_rn old sm).val = M.rn (old.val + sm.val) := add_rn_val M hf
  have outge : (1 - u) * (old.val + sm.val) ≤ (M.add_rn old sm).val := by
    rw [outv]
    exact rn_add_ge M (isFloat64Unbounded_val a.1) (isFloat64Unbounded_val a.2) (add_nonneg o0 s0)
  refine le_trans ?_ outge
  set N := n * nm - 1 + 3 with hN
  have s2 : (1 - u) ^ N * E ≤ sm.val := by rw [hN, pow_add, mul_assoc]; exact s1
  have o2 : (1 - u) ^ N * old.val ≤ old.val := mul_le_of_le_one_left o0 (pow_le_one₀ hu0 hu1)
  have s3 : (1 - u) ^ (N + 1) * (old.val + E) ≤ (1 - u) * (old.val + sm.val) := by
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu0
    rw [mul_add]; exact add_le_add o2 s2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg o0 E0)) s3
  have b := bernoulli_one_sub_u (N + 1)
  refine le_trans ?_ b
  have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * 10 ^ 12 + 3 := by
    have : N + 1 ≤ 2 * 10 ^ 12 + 4 - 1 := by omega
    have : N + 1 ≤ 2 * 10 ^ 12 + 3 := by omega
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right h1 u0
  have c : (2 * 10 ^ 12 + 3 : ℝ) * u ≤ 1 / 10 ^ 3 := by unfold u; norm_num
  linarith

/-- The hypotheses of the statement on the tail can hold together (no piece). -/
example (M : ArithModel) : ∃ (rem : Fin 0 → Fin 0 → Float64Val) (W : Fin 0 → Float64Val) (mu : Fin 0 → Float64Val),
    0 * 0 ≤ 2 * 10 ^ 12 ∧ NonNegOrInf float64Zero ∧ (∀ p a, NonNegOrInf (rem p a)) ∧ (∀ p, NonNegOrInf (W p)) :=
  ⟨fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, by norm_num, nonNegOrInf_zero, fun p => p.elim0,
    fun p => p.elim0⟩

/-! ## Item 7: a combination of the holds -/

theorem combination.contract : combination.Contract := by
  intro n H I X W r y hX hW hr hI
  set Y := Real.sqrt (∑ h, y h ^ 2) with hY
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  set a : Fin n → ℝ := fun p => Real.sqrt (X p) with ha
  set b : Fin n → ℝ := fun p => r p * Real.sqrt (W p) with hb
  have A : ∑ p, X p = ∑ p, a p ^ 2 := Finset.sum_congr rfl fun p _ => (Real.sq_sqrt (hX p)).symm
  have B : ∑ p, r p ^ 2 * W p = ∑ p, b p ^ 2 := Finset.sum_congr rfl fun p _ => by
    rw [hb]; simp only; rw [mul_pow, Real.sq_sqrt (hW p)]
  rw [A, B]
  set P := Real.sqrt (∑ p, a p ^ 2) with hP
  set Q := Real.sqrt (∑ p, b p ^ 2) with hQ
  have P0 : 0 ≤ P := Real.sqrt_nonneg _
  have Q0 : 0 ≤ Q := Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.2 ⟨add_nonneg P0 (mul_nonneg Y0 Q0), ?_⟩
  have h1 : ∑ p, I p ≤ ∑ p, (a p + Y * b p) ^ 2 := by
    refine Finset.sum_le_sum fun p _ => (hI p).trans (le_of_eq ?_)
    rw [ha, hb]; simp only; rw [mul_assoc Y]
  refine h1.trans ?_
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  rw [← hP, ← hQ] at cs
  have e : ∑ p, (a p + Y * b p) ^ 2 = (∑ p, a p ^ 2) + 2 * Y * (∑ p, a p * b p) + Y ^ 2 * ∑ p, b p ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have sa : P ^ 2 = ∑ p, a p ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)
  have sb : Q ^ 2 = ∑ p, b p ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)
  rw [e, ← sa, ← sb, add_sq, mul_pow]
  have := mul_le_mul_of_nonneg_left cs (show 0 ≤ 2 * Y by linarith)
  linarith

/-! ## `gram`, lines 739-741 -/

private lemma eta323 : etaMin ≤ 1 / 10 ^ 323 := by
  have h : (10 : ℝ) ^ 323 ≤ 2 ^ 1074 := by
    -- `norm_num` does not evaluate exponents above 256, so the powers are split
    have a : (10 : ℝ) ^ 323 = (10 ^ 59) ^ 5 * 10 ^ 28 := by rw [← pow_mul, ← pow_add]
    have b : (2 : ℝ) ^ 1074 = (2 ^ 196) ^ 5 * 2 ^ 94 := by rw [← pow_mul, ← pow_add]
    rw [a, b]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num) 5) (by norm_num) (by positivity)
      (by positivity)
  unfold etaMin
  rw [zpow_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast h

/-- The absolute part of the error of one block. -/
private noncomputable def eblock {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∑ c, (2 * etaMin * (|x c| + |y c|) + 3 * etaMin)

private lemma eblock_nonneg {N : ℕ} (x y : Fin N → ℝ) : 0 ≤ eblock x y :=
  Finset.sum_nonneg fun c _ => by
    have := etaMin_pos
    have := abs_nonneg (x c)
    have := abs_nonneg (y c)
    positivity

/-- One block: the product of the held rows against the exact products. -/
private lemma block_err (M : ArithModel) {N : ℕ} (a b : Fin N → Float64Val) (x y : Fin N → ℝ) (p : Float64Val)
    {diag : Prop} (hp : p ∈ err.cublas diag a b) (pf : p.IsFin) (hN : (N : ℝ) * u ≤ 1 / 10 ^ 9)
    (ha : ∀ c, |(a c).val - x c| ≤ u * |x c| + etaMin / 2)
    (hb : ∀ c, |(b c).val - y c| ≤ u * |y c| + etaMin / 2) :
    |p.val - ∑ c, x c * y c| ≤ ((1 + u) ^ (N + 3) - 1) * (∑ c, |x c * y c|) + eblock x y := by
  have u0 := u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have one : (1 : ℝ) ≤ 1 + u := by linarith
  have me : |p.val - ∑ c, (a c).val * (b c).val|
      ≤ ((1 + u) ^ (N + 1) - 1) * (∑ c, |(a c).val * (b c).val|) + (N : ℝ) * etaMin * (1 + u) ^ N := by
    refine ((Prog.mem_any.1 hp).1.err_succ pf).2.trans (add_le_add le_rfl ?_)
    have h : 0 ≤ (1 + u) ^ N * (N : ℝ) * (etaMin / 2) :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith)
    linarith
  set T := ∑ c, |x c * y c| with hT
  set F := ∑ c, (etaMin / 2 * (1 + u) * (|x c| + |y c|) + etaMin ^ 2 / 4) with hF
  have T0 : 0 ≤ T := Finset.sum_nonneg fun c _ => abs_nonneg _
  have F0 : 0 ≤ F := Finset.sum_nonneg fun c _ => by
    have := abs_nonneg (x c); have := abs_nonneg (y c); positivity
  have diff : ∀ c, |(a c).val * (b c).val - x c * y c|
      ≤ ((1 + u) ^ 2 - 1) * |x c * y c| + (etaMin / 2 * (1 + u) * (|x c| + |y c|) + etaMin ^ 2 / 4) := by
    intro c
    have h1 := ha c
    have h2 := hb c
    have bb : |(b c).val| ≤ (1 + u) * |y c| + etaMin / 2 := by
      have := abs_sub_abs_le_abs_sub (b c).val (y c)
      linarith
    have e : (a c).val * (b c).val - x c * y c
        = ((a c).val - x c) * (b c).val + x c * ((b c).val - y c) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have c1 := mul_le_mul h1 bb (abs_nonneg _)
      (add_nonneg (mul_nonneg u0 (abs_nonneg _)) (by linarith))
    have c2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (x c))
    refine (add_le_add c1 c2).trans ?_
    have X := abs_nonneg (x c)
    have e2 : (u * |x c| + etaMin / 2) * ((1 + u) * |y c| + etaMin / 2) + |x c| * (u * |y c| + etaMin / 2)
        = ((1 + u) ^ 2 - 1) * (|x c| * |y c|) + (u * |x c| * (etaMin / 2) + |x c| * (etaMin / 2))
          + etaMin / 2 * (1 + u) * |y c| + etaMin ^ 2 / 4 := by ring
    have e3 : u * |x c| * (etaMin / 2) + |x c| * (etaMin / 2) = etaMin / 2 * (1 + u) * |x c| := by ring
    rw [e2, e3]
    exact le_of_eq (by ring)
  have sumd : ∑ c, |(a c).val * (b c).val - x c * y c| ≤ ((1 + u) ^ 2 - 1) * T + F := by
    rw [hT, hF, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => diff c
  have sumh : ∑ c, |(a c).val * (b c).val| ≤ (1 + u) ^ 2 * T + F := by
    have : ∑ c, |(a c).val * (b c).val| ≤ ∑ c, (|x c * y c| + |(a c).val * (b c).val - x c * y c|) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have := abs_sub_abs_le_abs_sub ((a c).val * (b c).val) (x c * y c)
      linarith
    rw [Finset.sum_add_distrib, ← hT] at this
    have e : (1 + u) ^ 2 * T + F = T + (((1 + u) ^ 2 - 1) * T + F) := by ring
    rw [e]; linarith
  have sume : |∑ c, (a c).val * (b c).val - ∑ c, x c * y c| ≤ ((1 + u) ^ 2 - 1) * T + F := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans sumd
  have pN : 0 ≤ (1 + u) ^ (N + 1) - 1 := by
    have := one_le_pow₀ one (n := N + 1)
    linarith
  have main : |p.val - ∑ c, x c * y c| ≤ ((1 + u) ^ (N + 3) - 1) * T + (1 + u) ^ (N + 1) * (F + N * etaMin) := by
    have t := abs_sub_le p.val (∑ c, (a c).val * (b c).val) (∑ c, x c * y c)
    have h1 := le_trans me (add_le_add (mul_le_mul_of_nonneg_left sumh pN) le_rfl)
    have e : ((1 + u) ^ (N + 1) - 1) * ((1 + u) ^ 2 * T + F) + (N : ℝ) * etaMin * (1 + u) ^ N
        + (((1 + u) ^ 2 - 1) * T + F)
          = ((1 + u) ^ (N + 3) - 1) * T + (1 + u) ^ (N + 1) * F + (N : ℝ) * etaMin * (1 + u) ^ N := by
      rw [show N + 3 = (N + 1) + 2 by omega, pow_add _ (N + 1) 2]
      generalize (1 + u) ^ (N + 1) = P
      ring
    have le : (N : ℝ) * etaMin * (1 + u) ^ N ≤ (1 + u) ^ (N + 1) * ((N : ℝ) * etaMin) := by
      rw [mul_comm ((1 + u) ^ (N + 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (Nat.le_succ N))
        (mul_nonneg (Nat.cast_nonneg _) eta0)
    have g := t.trans (add_le_add h1 sume)
    rw [e] at g
    rw [mul_add]
    linarith
  refine main.trans (add_le_add le_rfl ?_)
  have P2 : (1 + u) ^ (N + 1) ≤ 101 / 100 := by
    have s : ((N + 1 : ℕ) : ℝ) * u ≤ 2 / 10 ^ 9 := by
      have c : u ≤ 1 / 10 ^ 9 := by unfold u; norm_num
      push_cast
      linarith
    have h := one_add_u_pow_le (N + 1) (le_trans s (by norm_num))
    linarith
  have FN0 : 0 ≤ F + (N : ℝ) * etaMin := add_nonneg F0 (mul_nonneg (Nat.cast_nonneg _) eta0)
  refine (mul_le_mul_of_nonneg_right P2 FN0).trans ?_
  have Ne : (N : ℝ) * etaMin = ∑ _c : Fin N, etaMin := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hF, Ne, ← Finset.sum_add_distrib, Finset.mul_sum, eblock]
  refine Finset.sum_le_sum fun c _ => ?_
  have X := abs_nonneg (x c)
  have Y := abs_nonneg (y c)
  have small : etaMin ^ 2 / 4 ≤ etaMin / 4 := by
    have e1 : etaMin ≤ 1 := by
      refine eta323.trans ?_
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have := mul_le_of_le_one_left eta0 e1
    rw [sq]; linarith
  have k : 101 / 100 * (etaMin / 2 * (1 + u)) ≤ 2 * etaMin := by
    have c : (101 : ℝ) / 100 * ((1 + u) / 2) ≤ 2 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right c eta0
    linarith
  have k2 := mul_le_mul_of_nonneg_right k (add_nonneg X Y)
  have e : 101 / 100 * (etaMin / 2 * (1 + u) * (|x c| + |y c|) + etaMin ^ 2 / 4 + etaMin)
      = 101 / 100 * (etaMin / 2 * (1 + u)) * (|x c| + |y c|) + 101 / 100 * (etaMin ^ 2 / 4 + etaMin) := by ring
  rw [e]
  exact add_le_add k2 (by linarith)

/-- The blocks one after another, for one entry. -/
private lemma gram_acc (M : ArithModel) {H : ℕ} (n1 : ℕ) (hn1 : (n1 : ℝ) * u ≤ 1 / 10 ^ 9) (i j : Fin H) :
    ∀ (l : List ((N : ℕ) × (Fin H → Fin N → Float64Val)))
      (Y : (b : Fin l.length) → Fin H → Fin (l.get b).1 → ℝ) (g r : Fin H → Fin H → Float64Val),
      (∀ b ∈ l, b.1 ≤ n1) →
      (∀ b i col, |((l.get b).2 i col).val - Y b i col| ≤ u * |Y b i col| + etaMin / 2) →
      r ∈ gram M g l → (r i j).IsFin →
      (g i j).IsFin ∧ (i = j → 0 ≤ (g i j).val → 0 ≤ (r i j).val) ∧
      ∀ (S T E : ℝ) (m : ℕ), n1 + 3 ≤ m → |(g i j).val - S| ≤ ((1 + u) ^ m - 1) * T + E → |S| ≤ T →
        |(r i j).val - (S + ∑ b, ∑ col, Y b i col * Y b j col)|
          ≤ ((1 + u) ^ (m + l.length) - 1) * (T + ∑ b, ∑ col, |Y b i col * Y b j col|)
            + (1 + u) ^ l.length * (E + ∑ b, eblock (Y b i) (Y b j)) := by
  have u0 := u_nonneg
  have one : (1 : ℝ) ≤ 1 + u := by linarith
  intro l
  induction l with
  | nil =>
    intro Y g r _ _ hr rf
    have e : r = g := by simpa [gram, Prog.mem_pure] using hr
    subst e
    refine ⟨rf, fun _ h => h, fun S T E m _ h _ => ?_⟩
    simpa using h
  | cons x l ih =>
    intro Y g r hN herr hr rf
    unfold gram at hr
    rw [List.foldlM_cons, Prog.mem_bind] at hr
    obtain ⟨g1, hg1, hr⟩ := hr
    rw [Prog.mem_bind] at hg1
    obtain ⟨p, hp, hg1⟩ := hg1
    rw [Prog.mem_pure] at hg1
    have g1e : g1 i j = M.add_rn (g i j) (p i j) := by rw [hg1]
    rw [Prog.mem_each] at hp
    have pij : p i j ∈ err.cublas (i = j) (x.2 i) (x.2 j) := by
      have := hp i
      rw [Prog.mem_each] at this
      exact this j
    obtain ⟨g1f, g1nn, g1b⟩ := ih (fun b => Y b.succ) g1 r (fun b hb => hN b (List.mem_cons_of_mem _ hb))
      (fun b => herr b.succ) hr rf
    have af := add_rn_isFin_args M (g1e ▸ g1f)
    have xN : x.1 ≤ n1 := hN x List.mem_cons_self
    have NuN : (x.1 : ℝ) * u ≤ 1 / 10 ^ 9 :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast xN) u0) hn1
    have be := block_err M (x.2 i) (x.2 j) (Y 0 i) (Y 0 j) (p i j) pij af.2 NuN (herr 0 i) (herr 0 j)
    have v : (g1 i j).val = M.rn ((g i j).val + (p i j).val) := by rw [g1e, add_rn_val M (g1e ▸ g1f)]
    refine ⟨af.1, fun hij hg => ?_, fun S T E m hm hS hST => ?_⟩
    · refine g1nn hij ?_
      rw [v]
      refine rn_nonneg M (add_nonneg hg ?_)
      subst hij
      exact (Prog.mem_any.1 pij).2 rfl af.2
    set Sb := ∑ col, Y 0 i col * Y 0 j col with hSb
    set Tb := ∑ col, |Y 0 i col * Y 0 j col| with hTb
    set eb := eblock (Y 0 i) (Y 0 j) with heb
    have Tb0 : 0 ≤ Tb := Finset.sum_nonneg fun c _ => abs_nonneg _
    have SbT : |Sb| ≤ Tb := Finset.abs_sum_le_sum_abs _ _
    have T0 : 0 ≤ T := le_trans (abs_nonneg _) hST
    have eb0 : 0 ≤ eb := eblock_nonneg _ _
    have Pm : (1 + u) ^ (x.1 + 3) ≤ (1 + u) ^ m := pow_le_pow_right₀ one (by omega)
    have S' : |S + Sb| ≤ T + Tb := (abs_add_le _ _).trans (add_le_add hST SbT)
    have gp : |(g i j).val + (p i j).val - (S + Sb)| ≤ ((1 + u) ^ m - 1) * (T + Tb) + (E + eb) := by
      have e : (g i j).val + (p i j).val - (S + Sb) = ((g i j).val - S) + ((p i j).val - Sb) := by ring
      rw [e]
      have h2 : |(p i j).val - Sb| ≤ ((1 + u) ^ m - 1) * Tb + eb :=
        be.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith) Tb0) le_rfl)
      refine (abs_add_le _ _).trans ((add_le_add hS h2).trans (le_of_eq (by ring)))
    have new : |(g1 i j).val - (S + Sb)| ≤ ((1 + u) ^ (m + 1) - 1) * (T + Tb) + (1 + u) * (E + eb) := by
      have r1 := rn_add_err M (isFloat64Unbounded_val af.1) (isFloat64Unbounded_val af.2)
      rw [← v] at r1
      have h3 : |(g i j).val + (p i j).val| ≤ (1 + u) ^ m * (T + Tb) + (E + eb) := by
        have := abs_sub_abs_le_abs_sub ((g i j).val + (p i j).val) (S + Sb)
        have e : (1 + u) ^ m * (T + Tb) + (E + eb) = (T + Tb) + (((1 + u) ^ m - 1) * (T + Tb) + (E + eb)) := by
          ring
        rw [e]; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 u0
      have t := abs_sub_le (g1 i j).val ((g i j).val + (p i j).val) (S + Sb)
      have e : ((1 + u) ^ (m + 1) - 1) * (T + Tb) + (1 + u) * (E + eb)
          = u * ((1 + u) ^ m * (T + Tb) + (E + eb)) + (((1 + u) ^ m - 1) * (T + Tb) + (E + eb)) := by
        rw [pow_succ]
        generalize (1 + u) ^ m = P
        ring
      rw [e]
      exact t.trans (add_le_add (r1.trans h4) gp)
    have res := g1b (S + Sb) (T + Tb) ((1 + u) * (E + eb)) (m + 1) (by omega) new S'
    have es : ∑ b : Fin (x :: l).length, ∑ col, Y b i col * Y b j col
        = Sb + ∑ b : Fin l.length, ∑ col, Y b.succ i col * Y b.succ j col := Fin.sum_univ_succ (n := l.length) _
    have et : ∑ b : Fin (x :: l).length, ∑ col, |Y b i col * Y b j col|
        = Tb + ∑ b : Fin l.length, ∑ col, |Y b.succ i col * Y b.succ j col| := Fin.sum_univ_succ (n := l.length) _
    have ee : ∑ b : Fin (x :: l).length, eblock (Y b i) (Y b j)
        = eb + ∑ b : Fin l.length, eblock (Y b.succ i) (Y b.succ j) := Fin.sum_univ_succ (n := l.length) _
    rw [es, et, ee, ← add_assoc S, ← add_assoc T]
    refine res.trans (add_le_add (le_of_eq ?_) ?_)
    · rw [List.length_cons, show m + 1 + l.length = m + (l.length + 1) by omega]
      rfl
    have Z : 0 ≤ ∑ b : Fin l.length, eblock (Y b.succ i) (Y b.succ j) :=
      Finset.sum_nonneg fun b _ => eblock_nonneg _ _
    rw [List.length_cons, pow_succ]
    have h5 := mul_le_mul_of_nonneg_left
      (show (1 + u) * (E + eb) + ∑ b : Fin l.length, eblock (Y b.succ i) (Y b.succ j)
        ≤ (1 + u) * (E + (eb + ∑ b : Fin l.length, eblock (Y b.succ i) (Y b.succ j))) by
          have := le_mul_of_one_le_left Z one
          linarith) (pow_nonneg (le_trans zero_le_one one) l.length)
    refine h5.trans (le_of_eq (by ring))

private lemma quad_form {ι κ : Type} [Fintype ι] [Fintype κ] (y : ι → ℝ) (Z : ι → κ → ℝ) :
    ∑ i, ∑ j, y i * y j * (∑ c, Z i c * Z j c) = ∑ c, (∑ i, y i * Z i c) ^ 2 := by
  have e : ∀ c, (∑ i, y i * Z i c) ^ 2 = ∑ i, ∑ j, y i * y j * (Z i c * Z j c) := by
    intro c
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem gram.contract : gram.Contract := by
  intro M H n1 n2 blocks Y hH hlen hN hu herr out hout hf G trG
  have u0 := u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_pos.le
  have one : (1 : ℝ) ≤ 1 + u := by linarith
  have n1u : (n1 : ℝ) * u ≤ 1 / 10 ^ 9 :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) u0) hu
  have n2u : (n2 : ℝ) * u ≤ 1 / 10 ^ 9 :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) u0) hu
  have small_nat : ∀ k : ℕ, (k : ℝ) * u ≤ 1 / 10 ^ 9 → (k : ℝ) ≤ 10 ^ 7 := by
    intro k hk
    have c : (1 : ℝ) / 10 ^ 9 ≤ 10 ^ 7 * u := by unfold u; norm_num
    exact le_of_mul_le_mul_right (hk.trans c) (by unfold u; norm_num : (0 : ℝ) < u)
  have n17 := small_nat n1 n1u
  have n27 := small_nat n2 n2u
  -- the exact columns as one index set
  let κ := Σ b : Fin blocks.length, Fin (blocks.get b).1
  let Z : Fin H → κ → ℝ := fun i c => Y c.1 i c.2
  have GZ : ∀ i j, G i j = ∑ c : κ, Z i c * Z j c := fun i j =>
    (Fintype.sum_sigma (fun c : κ => Z i c * Z j c)).symm
  set s : Fin H → ℝ := fun i => Real.sqrt (G i i) with hs
  have Gii : ∀ i, G i i = ∑ c : κ, Z i c ^ 2 := fun i => by
    rw [GZ]; exact Finset.sum_congr rfl fun c _ => (sq _).symm
  have Gii0 : ∀ i, 0 ≤ G i i := fun i => by rw [Gii]; exact Finset.sum_nonneg fun c _ => sq_nonneg _
  have s0 : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have trs : ∑ i, s i ^ 2 = trG := Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Gii0 i)
  have trG0 : 0 ≤ trG := by rw [← trs]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have cs : ∀ i j, ∑ c : κ, |Z i c * Z j c| ≤ s i * s j := by
    intro i j
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun c => |Z i c|) fun c => |Z j c|
    simp only [sq_abs, ← abs_mul] at h
    rw [← Gii, ← Gii] at h
    exact h
  -- the number of columns
  have card : (Fintype.card κ : ℝ) ≤ 10 ^ 14 := by
    have h1 : Fintype.card κ ≤ blocks.length * n1 := by
      rw [Fintype.card_sigma]
      refine (Finset.sum_le_sum fun b _ => ?_).trans_eq
        (show ∑ _b : Fin blocks.length, n1 = blocks.length * n1 by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
      rw [Fintype.card_fin]
      exact hN _ (List.get_mem _ _)
    have h2 : Fintype.card κ ≤ n2 * n1 := h1.trans (Nat.mul_le_mul_right _ hlen)
    have h3 : (Fintype.card κ : ℝ) ≤ n2 * n1 := by exact_mod_cast h2
    refine h3.trans ((mul_le_mul n27 n17 (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_))
    norm_num
  have l1 : ∀ i, ∑ c : κ, |Z i c| ≤ 10 ^ 7 * s i := by
    intro i
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : κ => (1 : ℝ)) fun c => |Z i c|
    simp only [one_mul, one_pow, sq_abs] at h
    rw [← Gii, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (s0 i))
    refine Real.sqrt_le_iff.2 ⟨by positivity, card.trans (le_of_eq ?_)⟩
    norm_num
  -- the entries
  have acc := fun i j => gram_acc M n1 n1u i j blocks Y (fun _ _ => float64Zero) out hN herr hout (hf i j)
  set K : ℝ := (n1 : ℝ) + n2 + 61 / 10 with hK
  set a : ℝ := 1 / 10 ^ 314 with ha
  set b : ℝ := 1 / 10 ^ 300 with hb
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have etaS : etaMin ≤ 1 / 10 ^ 323 := eta323
  have entry : ∀ i j, |(out i j).val - G i j| ≤ K * u * (s i * s j) + a * (s i + s j) + b := by
    intro i j
    have h := (acc i j).2.2 0 0 0 (n1 + 3) le_rfl (by simp [val_float64Zero]) (by simp)
    have S1 : ∑ x, ∑ col, Y x i col * Y x j col = G i j := rfl
    have S2 : ∑ x, ∑ col, |Y x i col * Y x j col| = ∑ c : κ, |Z i c * Z j c| :=
      (Fintype.sum_sigma (fun c : κ => |Z i c * Z j c|)).symm
    have S3 : ∑ x, eblock (Y x i) (Y x j) = ∑ c : κ, (2 * etaMin * (|Z i c| + |Z j c|) + 3 * etaMin) :=
      (Fintype.sum_sigma (fun c : κ => 2 * etaMin * (|Z i c| + |Z j c|) + 3 * etaMin)).symm
    rw [zero_add, zero_add, zero_add, S1, S2, S3] at h
    refine h.trans ?_
    set k := n1 + 3 + blocks.length with hk
    have kle : (k : ℝ) ≤ n1 + n2 + 3 := by
      have : k ≤ n1 + n2 + 3 := by omega
      exact_mod_cast this
    have ku : (k : ℝ) * u ≤ 21 / 10 ^ 10 := by
      have h1 := mul_le_mul_of_nonneg_right kle u0
      have e : ((n1 : ℝ) + n2 + 3) * u = (n1 + n2) * u + 3 * u := by ring
      have c : 3 * u ≤ 11 / 10 ^ 10 := by unfold u; norm_num
      linarith
    have ku0 : 0 ≤ (k : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) u0
    have pk : (1 + u) ^ k - 1 ≤ K * u := by
      have h1 : (1 + u) ^ k ≤ Real.exp ((k : ℝ) * u) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (le_trans zero_le_one one) (by rw [add_comm]; exact Real.add_one_le_exp u) _
      have h2 := Real.abs_exp_sub_one_sub_id_le (x := (k : ℝ) * u)
        (by rw [abs_of_nonneg ku0]; exact ku.trans (by norm_num))
      have h3 := (abs_le.1 h2).2
      have h4 : ((k : ℝ) * u) ^ 2 ≤ u := by
        have c : (21 : ℝ) / 10 ^ 10 * (21 / 10 ^ 10) ≤ u := by unfold u; norm_num
        rw [sq]
        exact (mul_le_mul ku ku ku0 (by positivity)).trans c
      have h5 := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ K by rw [hK]; linarith) u0
      linarith
    have pk0 : 0 ≤ (1 + u) ^ k - 1 := by
      have := one_le_pow₀ one (n := k)
      linarith
    have T0 : 0 ≤ ∑ c : κ, |Z i c * Z j c| := Finset.sum_nonneg fun c _ => abs_nonneg _
    have K0 : 0 ≤ K := by rw [hK]; positivity
    have first := mul_le_mul pk (cs i j) T0 (mul_nonneg K0 u0)
    have P2 : (1 + u) ^ blocks.length ≤ 101 / 100 := by
      have h1 : (blocks.length : ℝ) * u ≤ 1 / 10 ^ 9 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) u0) n2u
      have h := one_add_u_pow_le blocks.length (le_trans h1 (by norm_num))
      linarith
    have esum : ∑ c : κ, (2 * etaMin * (|Z i c| + |Z j c|) + 3 * etaMin)
        ≤ 2 * etaMin * (10 ^ 7 * s i + 10 ^ 7 * s j) + 3 * etaMin * 10 ^ 14 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (l1 i) (l1 j)) (by linarith)) ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left card (by linarith)
    have esum0 : 0 ≤ ∑ c : κ, (2 * etaMin * (|Z i c| + |Z j c|) + 3 * etaMin) :=
      Finset.sum_nonneg fun c _ => by
        have := abs_nonneg (Z i c); have := abs_nonneg (Z j c); positivity
    have second := mul_le_mul P2 esum esum0 (by norm_num)
    have last : 101 / 100 * (2 * etaMin * (10 ^ 7 * s i + 10 ^ 7 * s j) + 3 * etaMin * 10 ^ 14)
        ≤ a * (s i + s j) + b := by
      have c1 : 101 / 100 * 2 * etaMin * 10 ^ 7 ≤ a := by
        refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left etaS (by norm_num))
          (by positivity)) ?_
        rw [ha, show (323 : ℕ) = 314 + 9 from rfl, pow_add]
        have e : (101 : ℝ) / 100 * 2 * (1 / (10 ^ 314 * 10 ^ 9)) * 10 ^ 7 = (202 / 10 ^ 4) * (1 / 10 ^ 314) := by
          generalize (10 : ℝ) ^ 314 = B
          ring
        rw [e]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
      have c2 : 101 / 100 * 3 * etaMin * 10 ^ 14 ≤ b := by
        refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left etaS (by norm_num))
          (by positivity)) ?_
        rw [hb, show (323 : ℕ) = 300 + 23 from rfl, pow_add]
        have e : (101 : ℝ) / 100 * 3 * (1 / (10 ^ 300 * 10 ^ 23)) * 10 ^ 14 = (303 / 10 ^ 11) * (1 / 10 ^ 300) := by
          generalize (10 : ℝ) ^ 300 = B
          ring
        rw [e]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right c1 (add_nonneg (s0 i) (s0 j))
      have e : 101 / 100 * (2 * etaMin * (10 ^ 7 * s i + 10 ^ 7 * s j) + 3 * etaMin * 10 ^ 14)
          = 101 / 100 * 2 * etaMin * 10 ^ 7 * (s i + s j) + 101 / 100 * 3 * etaMin * 10 ^ 14 := by ring
      rw [e]; exact add_le_add h1 c2
    have := second.trans last
    linarith
  -- sums over the rows
  have Gabs : ∀ i j, |G i j| ≤ s i * s j := fun i j => by
    rw [GZ]; exact (Finset.abs_sum_le_sum_abs _ _).trans (cs i j)
  have bil : ∀ (p q : Fin H → ℝ), ∑ i, ∑ j, p i * q j = (∑ i, p i) * ∑ j, q j := fun p q =>
    (Finset.sum_mul_sum _ _ _ _).symm
  have cs2 : ∀ y : Fin H → ℝ, (∑ i, |y i| * s i) ^ 2 ≤ (∑ i, y i ^ 2) * trG := by
    intro y
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |y i|) s
    simp only [sq_abs] at h
    rw [trs] at h
    exact h
  have cs1 : ∀ y : Fin H → ℝ, (∑ i, |y i|) ^ 2 ≤ 1000 * ∑ i, y i ^ 2 := by
    intro y
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin H => (1 : ℝ)) fun i => |y i|
    simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have diff : ∀ y : Fin H → ℝ, ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val|
      ≤ (((n1 : ℝ) + n2 + 8) * u * trG + 1 / 10 ^ 290) * ∑ i, y i ^ 2 := by
    intro y
    set Y2 := ∑ i, y i ^ 2 with hY2
    have Y20 : 0 ≤ Y2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    set A := ∑ i, |y i| * s i with hA
    set B := ∑ i, |y i| with hB
    have A0 : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (s0 i)
    have B0 : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
    have step : ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val|
        ≤ K * u * (A * A) + a * (A * B + B * A) + b * (B * B) := by
      have h1 : ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val|
          ≤ ∑ i, ∑ j, (K * u * ((|y i| * s i) * (|y j| * s j))
            + a * ((|y i| * s i) * |y j| + |y i| * (|y j| * s j)) + b * (|y i| * |y j|)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h2 : |G i j - (out i j).val| ≤ K * u * (s i * s j) + a * (s i + s j) + b := by
          rw [abs_sub_comm]; exact entry i j
        refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (le_of_eq (by ring))
      refine h1.trans (le_of_eq ?_)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hA, ← hB]
    refine step.trans ?_
    have AA : A * A ≤ Y2 * trG := by rw [← sq]; exact cs2 y
    have BB : B * B ≤ 1000 * Y2 := by rw [← sq]; exact cs1 y
    have AB : A * B + B * A ≤ Y2 * trG + 1000 * Y2 := by
      have := two_mul_le_add_sq A B
      have e1 : A ^ 2 = A * A := sq A
      have e2 : B ^ 2 = B * B := sq B
      have e3 : A * B + B * A = 2 * A * B := by ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left AA (mul_nonneg K0 u0)
    have h2 := mul_le_mul_of_nonneg_left AB a0
    have h3 := mul_le_mul_of_nonneg_left BB b0
    have au : a ≤ u := by
      rw [ha]
      refine le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) (show 16 ≤ 314 by norm_num))) ?_
      unfold u; norm_num
    have ab : 1000 * a + 1000 * b ≤ 1 / 10 ^ 290 := by
      have h4 : a ≤ b := by
        rw [ha, hb]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) (by norm_num))
      have h5 : 2000 * b ≤ 1 / 10 ^ 290 := by
        rw [hb, show (300 : ℕ) = 290 + 10 from rfl, pow_add]
        have e : (2000 : ℝ) * (1 / (10 ^ 290 * 10 ^ 10)) = (2000 / 10 ^ 10) * (1 / 10 ^ 290) := by
          generalize (10 : ℝ) ^ 290 = C
          ring
        rw [e]
        exact mul_le_of_le_one_left (by positivity) (by norm_num)
      linarith
    have trY : 0 ≤ Y2 * trG := mul_nonneg Y20 trG0
    have h6 := mul_le_mul_of_nonneg_right au trY
    have h7 := mul_le_mul_of_nonneg_right ab Y20
    have h8 : K * u + u ≤ ((n1 : ℝ) + n2 + 8) * u := by
      have : K + 1 ≤ (n1 : ℝ) + n2 + 8 := by rw [hK]; linarith
      have := mul_le_mul_of_nonneg_right this u0
      linarith
    have h9 := mul_le_mul_of_nonneg_right h8 trY
    have e : (((n1 : ℝ) + n2 + 8) * u * trG + 1 / 10 ^ 290) * Y2
        = ((n1 : ℝ) + n2 + 8) * u * (Y2 * trG) + 1 / 10 ^ 290 * Y2 := by ring
    rw [e]
    have e4 : (K * u + u) * (Y2 * trG) = K * u * (Y2 * trG) + u * (Y2 * trG) := by ring
    linarith
  refine ⟨fun y => ?_, fun i => ?_, fun i j => entry i j, fun y => ?_, diff, fun y => ?_⟩
  · simp only [GZ]
    rw [quad_form y Z]
    exact Finset.sum_nonneg fun c _ => sq_nonneg _
  · exact (acc i i).2.1 rfl (by rw [val_float64Zero])
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => le_of_eq ?_)
    rw [abs_mul, abs_mul]
  · set Y2 := ∑ i, y i ^ 2 with hY2
    have Y20 : 0 ≤ Y2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    set A := ∑ i, |y i| * s i with hA
    have h1 : ∑ i, ∑ j, |y i| * |y j| * |(out i j).val|
        ≤ (∑ i, ∑ j, (|y i| * s i) * (|y j| * s j))
          + ∑ i, ∑ j, |y i| * |y j| * |G i j - (out i j).val| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2 : |(out i j).val| ≤ s i * s j + |G i j - (out i j).val| := by
        have := abs_sub_abs_le_abs_sub (out i j).val (G i j)
        rw [abs_sub_comm] at this
        linarith [Gabs i j]
      refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans (le_of_eq (by ring))
    rw [bil, ← hA] at h1
    have AA : A * A ≤ Y2 * trG := by rw [← sq]; exact cs2 y
    have d := diff y
    rw [← hY2] at d
    have k : ((n1 : ℝ) + n2 + 8) * u ≤ 1 / 1000 := by
      have e : ((n1 : ℝ) + n2 + 8) * u = (n1 + n2) * u + 8 * u := by ring
      have c : 1 / 10 ^ 9 + 8 * u ≤ 1 / 1000 := by unfold u; norm_num
      linarith
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k trG0) Y20
    have e : (1001 / 1000 * trG + 1 / 10 ^ 290) * Y2 = Y2 * trG + 1 / 1000 * trG * Y2 + 1 / 10 ^ 290 * Y2 := by ring
    have e2 : (((n1 : ℝ) + n2 + 8) * u * trG + 1 / 10 ^ 290) * Y2
        = ((n1 : ℝ) + n2 + 8) * u * trG * Y2 + 1 / 10 ^ 290 * Y2 := by ring
    rw [e]
    rw [e2] at d
    linarith

/-- The hypotheses of the statement on `gram` can hold together (no block). -/
example : ∃ (blocks : List ((N : ℕ) × (Fin 0 → Fin N → Float64Val))), blocks.length ≤ 0 ∧ (∀ b ∈ blocks, b.1 ≤ 0) ∧
    (((0 : ℕ) : ℝ) + (0 : ℕ)) * u ≤ 1 / 10 ^ 9 :=
  ⟨[], by simp, by simp, by simp⟩

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.tail.contract
#print axioms holds.enclosures.HoldErrors._quadrature.combination.contract
#print axioms holds.enclosures.HoldErrors._quadrature.gram.contract
