import Audit.holds.EnclosuresCellEntries

/-!
# `holds/enclosures.py`, `HoldErrors.cell`: one product of matrices

Helper file of `enclosures.lean`. One entry of a product of real matrices with numbers `>= 0` (the majorants), one
entry of a product with a complex factor (the values), and "zero or not a number".
-/

open NSOrbit NSOrbit.KitFloat Common Assume
open holds.enclosures.celltree

namespace holds.enclosures.cellproof

/-! ## The majorants -/

/-- A product whose held factors are within `eu`, `ev` of numbers `U`, `V`. The result is within `delta` of
`sum U V`, and this sum is 0 term by term or not tiny. -/
lemma majStage (M : ArithModel) {N : ℕ} (hN : N ≤ 49) {a b : Fin N → Float64Val} {r : Float64Val}
    (h : CheckedSigned a b r) (na : ∀ k, NonNegOrInf (a k)) (nb : ∀ k, NonNegOrInf (b k))
    (quiet : ∀ k, (a k).val * (b k).val = 0 ∨ (2 : ℝ) ^ (-1003 : ℤ) ≤ |(a k).val * (b k).val|) (rf : r.IsFin)
    (U V : Fin N → ℝ) (U0 : ∀ k, 0 ≤ U k) (V0 : ∀ k, 0 ≤ V k) {eu ev δ : ℝ} (eu0 : 0 ≤ eu) (eu1 : eu ≤ 1 / 1000)
    (ev0 : 0 ≤ ev) (ev1 : ev ≤ 1 / 1000)
    (hu : ∀ k, (a k).IsFin → (1 - eu) * U k ≤ (a k).val ∧ (a k).val ≤ (1 + eu) * U k)
    (hv : ∀ k, (b k).IsFin → (1 - ev) * V k ≤ (b k).val ∧ (b k).val ≤ (1 + ev) * V k)
    (n1 : 1 - δ ≤ (1 - 491 / 10 * u) * ((1 - eu) * (1 - ev)))
    (n2 : (1 + 491 / 10 * u) * ((1 + eu) * (1 + ev)) ≤ 1 + δ) :
    (∀ k, (a k).IsFin ∧ (b k).IsFin) ∧ (1 - δ) * ∑ k, U k * V k ≤ r.val ∧ r.val ≤ (1 + δ) * ∑ k, U k * V k ∧
      ((∀ k, U k * V k = 0) ∨ (2 : ℝ) ^ (-1004 : ℤ) ≤ ∑ k, U k * V k) := by
  have hu' : u ≤ 1 / 10 ^ 15 := u_le
  have hu0 := u_nonneg
  have fin := h.checked.finite rf
  obtain ⟨lo, hi⟩ := mm_rel M h hN (fun k => val_nonneg (na k)) (fun k => val_nonneg (nb k)) quiet rf
  set S := ∑ k, U k * V k with hS
  set T := ∑ k, (a k).val * (b k).val with hT
  have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (U0 k) (V0 k)
  have T0 : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (val_nonneg (na k)) (val_nonneg (nb k))
  have eu' : 0 ≤ 1 - eu := by linarith
  have ev' : 0 ≤ 1 - ev := by linarith
  have low : (1 - eu) * (1 - ev) * S ≤ T := by
    rw [hS, hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := mul_le_mul (hu k (fin k).1).1 (hv k (fin k).2).1 (mul_nonneg ev' (V0 k)) (val_nonneg (na k))
    refine le_trans (le_of_eq (by ring)) h1
  have high : T ≤ (1 + eu) * (1 + ev) * S := by
    rw [hS, hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := mul_le_mul (hu k (fin k).1).2 (hv k (fin k).2).2 (val_nonneg (nb k))
      (mul_nonneg (by linarith) (U0 k))
    refine le_trans h1 (le_of_eq (by ring))
  have c1 : (0 : ℝ) ≤ 1 - 491 / 10 * u := by linarith
  refine ⟨fin, ?_, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right n1 S0) (le_trans ?_ lo)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left low c1
  · refine hi.trans (le_trans ?_ (mul_le_mul_of_nonneg_right n2 S0))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left high (by linarith)
  · by_cases all : ∀ k, U k * V k = 0
    · exact Or.inl all
    refine Or.inr ?_
    obtain ⟨k, hk⟩ := not_forall.1 all
    obtain ⟨u0, v0⟩ := mul_ne_zero_iff.1 hk
    have Uk : 0 < U k := lt_of_le_of_ne (U0 k) (Ne.symm u0)
    have Vk : 0 < V k := lt_of_le_of_ne (V0 k) (Ne.symm v0)
    have ak : 0 < (a k).val := lt_of_lt_of_le (mul_pos (by linarith) Uk) (hu k (fin k).1).1
    have bk : 0 < (b k).val := lt_of_lt_of_le (mul_pos (by linarith) Vk) (hv k (fin k).2).1
    have big := (quiet k).resolve_left (mul_pos ak bk).ne'
    rw [abs_of_pos (mul_pos ak bk)] at big
    have up := mul_le_mul (hu k (fin k).1).2 (hv k (fin k).2).2 bk.le (mul_nonneg (by linarith) (U0 k))
    have two : (1 + eu) * (1 + ev) ≤ 2 := by
      have := mul_le_mul (show 1 + eu ≤ 1001 / 1000 by linarith) (show 1 + ev ≤ 1001 / 1000 by linarith)
        (by linarith) (by norm_num)
      exact this.trans (by norm_num)
    have UV : 0 ≤ U k * V k := mul_nonneg (U0 k) (V0 k)
    have h1 : (2 : ℝ) ^ (-1003 : ℤ) ≤ 2 * (U k * V k) := by
      refine big.trans (up.trans ?_)
      have := mul_le_mul_of_nonneg_right two UV
      refine le_trans (le_of_eq (by ring)) this
    have e : (2 : ℝ) ^ (-1003 : ℤ) = 2 * 2 ^ (-1004 : ℤ) := by
      rw [show (-1003 : ℤ) = 1 + -1004 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have h2 : (2 : ℝ) ^ (-1004 : ℤ) ≤ U k * V k := by linarith
    exact h2.trans (Finset.single_le_sum (fun i _ => mul_nonneg (U0 i) (V0 i)) (Finset.mem_univ k))

/-! ## The values -/

/-- The exact sum is not larger than the majorant. -/
lemma vExact {N : ℕ} (a P : Fin N → ℝ) (Y : Fin N → ℂ) {α : ℝ} (hY : ∀ k, ‖Y k‖ ≤ α * P k) :
    ‖∑ k, (a k : ℂ) * Y k‖ ≤ α * ∑ k, |a k| * P k := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (hY k) (abs_nonneg _)).trans (le_of_eq (by ring))

/-- A real factor stored as complex: the factors are finite, the error against the exact entry is that of `2 n`
real products, and zero products give 0. -/
lemma realComplex_facts {N : ℕ} (hN : N ≤ 49) {x : Fin N → Float64Val} {y : Fin N → ComplexF} {z : ComplexF}
    (h : RealComplexEntry x y z) (zf : z.IsFin) :
    (∀ k, (x k).IsFin ∧ (y k).IsFin) ∧
    ‖z.val - ∑ k, ((x k).val : ℂ) * (y k).val‖
      ≤ 981 / 10 * u * (∑ k, |(x k).val| * ‖(y k).val‖) + 6 * N * etaMin ∧
    ((∀ k, (x k).val = 0 ∨ (y k).val = 0) → z.val = 0) := by
  have hu0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  obtain ⟨all, er⟩ := h.re.err_succ zf.1
  obtain ⟨_, ei⟩ := h.im.err_succ zf.2
  have fins : ∀ k, (x k).IsFin ∧ (y k).IsFin := fun k => by
    have a := all (Fin.castAdd N k)
    have b := all (Fin.natAdd N k)
    simp only [reLeft, reRight, Fin.append_left, Fin.append_right] at a b
    exact ⟨a.1, a.2, b.2⟩
  have re' := (h.re.error zf.1)
  have im' := (h.im.error zf.2)
  simp only [reLeft, reRight, imLeft, imRight, Fin.sum_univ_add, Fin.append_left, Fin.append_right, val_neg,
    val_float64Zero, neg_zero, zero_mul, abs_zero, Finset.sum_const_zero, add_zero] at re' im'
  have zz : (∀ k, (x k).val = 0 ∨ (y k).val = 0) → z.val = 0 := by
    intro w
    have part : ∀ k, (x k).val * (y k).1.val = 0 ∧ (x k).val * (y k).2.val = 0 := by
      intro k
      rcases w k with w | w
      · rw [w, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
      · have w1 : (y k).1.val = 0 := congrArg Complex.re w
        have w2 : (y k).2.val = 0 := congrArg Complex.im w
        rw [w1, w2, mul_zero]; exact ⟨rfl, rfl⟩
    have r0 : z.1 = float64Zero := h.re.zero_of fun k => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
        simp only [reLeft, reRight, Fin.append_left, Fin.append_right]
      · exact ⟨(fins k).1, (fins k).2.1, (part k).1⟩
      · exact ⟨isFin_neg_iff.2 isFin_float64Zero, (fins k).2.2, by rw [val_neg, val_float64Zero, neg_zero, zero_mul]⟩
    have i0 : z.2 = float64Zero := h.im.zero_of fun k => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
        simp only [imLeft, imRight, Fin.append_left, Fin.append_right]
      · exact ⟨(fins k).1, (fins k).2.2, (part k).2⟩
      · exact ⟨isFin_float64Zero, (fins k).2.1, by rw [val_float64Zero, zero_mul]⟩
    have e : z.val = ⟨z.1.val, z.2.val⟩ := rfl
    rw [e, r0, i0, val_float64Zero]
    rfl
  refine ⟨fins, ?_, zz⟩
  set c : ℝ := ((N + N : ℕ) + 1 / 20 : ℝ) * u with hc
  set lam := productLoss true (N + N) with hl
  have c0 : 0 ≤ c := mul_nonneg (by positivity) hu0
  have l0 : 0 ≤ lam := productLoss_nonneg _ _
  set w : ℂ := ∑ k, ((|(x k).val| : ℝ) : ℂ) * ⟨|(y k).1.val|, |(y k).2.val|⟩ with hw
  have wre : w.re = ∑ k, |(x k).val * (y k).1.val| := by
    rw [hw, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, abs_mul]
  have wim : w.im = ∑ k, |(x k).val * (y k).2.val| := by
    rw [hw, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Complex.im_ofReal_mul, abs_mul]
  have wn : ‖w‖ ≤ ∑ k, |(x k).val| * ‖(y k).val‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (abs_nonneg _)
    have e : (y k).val = ⟨(y k).1.val, (y k).2.val⟩ := rfl
    rw [e, Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk, abs_mul_abs_self,
      abs_mul_abs_self]
  set d := z.val - ∑ k, ((x k).val : ℂ) * (y k).val with hd
  have dre : |d.re| ≤ c * w.re + lam := by
    have e : d.re = z.1.val - ∑ k, (x k).val * (y k).1.val := by
      rw [hd, Complex.sub_re, Complex.re_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => Complex.re_ofReal_mul _ _)
    rw [e, wre]
    exact re'
  have dim : |d.im| ≤ c * w.im + lam := by
    have e : d.im = z.2.val - ∑ k, (x k).val * (y k).2.val := by
      rw [hd, Complex.sub_im, Complex.im_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => Complex.im_ofReal_mul _ _)
    rw [e, wim]
    exact im'
  have dn : ‖d‖ ≤ c * ‖w‖ + 2 * lam := by
    have h1 : ‖d‖ ≤ ‖(c : ℂ) * w + ⟨lam, lam⟩‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      have sq : ∀ a b : ℝ, |a| ≤ b → a * a ≤ b * b := fun a b h => by
        rw [← abs_mul_abs_self a]; exact mul_self_le_mul_self (abs_nonneg _) h
      exact add_le_add (sq _ _ dre) (sq _ _ dim)
    have h2 : ‖(⟨lam, lam⟩ : ℂ)‖ ≤ 2 * lam := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
      change |lam| + |lam| = 2 * lam
      rw [abs_of_nonneg l0]; ring
    refine h1.trans ((norm_add_le _ _).trans (add_le_add (le_of_eq ?_) h2))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0]
  have c1 : c ≤ 981 / 10 * u := by
    have n : ((N + N : ℕ) : ℝ) ≤ 98 := by exact_mod_cast (by omega : N + N ≤ 98)
    exact mul_le_mul_of_nonneg_right (by linarith) hu0
  have l1 : 2 * lam ≤ 6 * N * etaMin := by
    have p : (1 + u) ^ (N + N) ≤ 2 := by
      have := one_add_u_pow_le (N + N) (by
        have n : ((N + N : ℕ) : ℝ) ≤ 98 := by exact_mod_cast (by omega : N + N ≤ 98)
        exact (mul_le_mul_of_nonneg_right n hu0).trans (by unfold u; norm_num))
      have n : ((N + N : ℕ) : ℝ) ≤ 98 := by exact_mod_cast (by omega : N + N ≤ 98)
      have s := mul_le_mul_of_nonneg_right n hu0
      linarith
    have e : 2 * lam = (1 + u) ^ (N + N) * (2 * N * etaMin) := by
      rw [hl]; unfold productLoss; rw [if_pos rfl]; push_cast; ring
    have nn : 0 ≤ 2 * (N : ℝ) * etaMin := mul_nonneg (by positivity) etaMin_pos.le
    have := mul_le_mul_of_nonneg_right p nn
    have n6 : 0 ≤ (N : ℝ) * etaMin := mul_nonneg (by positivity) etaMin_pos.le
    linarith
  refine dn.trans (add_le_add ?_ l1)
  exact mul_le_mul c1 wn (norm_nonneg _) (mul_nonneg (by norm_num) hu0)

/-- One entry of a product with a complex factor, against the exact entry. -/
lemma vStage {N : ℕ} (hN : N ≤ 49) {x : Fin N → Float64Val} {y : Fin N → ComplexF} {z : ComplexF}
    (h : RealComplexEntry x y z) (zf : z.IsFin) (a P : Fin N → ℝ) (Y : Fin N → ℂ) {ε β γ : ℝ} (ε0 : 0 ≤ ε)
    (β0 : 0 ≤ β) (hx : ∀ k, (x k).IsFin → |(x k).val - a k| ≤ ε * |a k|) (P0 : ∀ k, 0 ≤ P k)
    (hY : ∀ k, ‖Y k‖ ≤ (1 + 8 * u) * P k) (hy : ∀ k, (y k).IsFin → ‖(y k).val - Y k‖ ≤ β * P k)
    (hγ : 981 / 10 * u ≤ γ)
    (hQ : (∀ k, |a k| * P k = 0) ∨ (2 : ℝ) ^ (-1010 : ℤ) ≤ ∑ k, |a k| * P k) :
    ‖z.val - ∑ k, (a k : ℂ) * Y k‖
      ≤ (γ * (1 + ε) * (1 + 8 * u + β) + ε * (1 + 8 * u + β) + β + u) * ∑ k, |a k| * P k := by
  have hu0 := u_nonneg
  obtain ⟨fins, err, zero⟩ := realComplex_facts hN h zf
  set S := ∑ k, |a k| * P k with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (P0 k)
  have α0 : (0 : ℝ) ≤ 1 + 8 * u + β := by linarith
  have γ0 : 0 ≤ γ := (mul_nonneg (by norm_num) hu0 : (0 : ℝ) ≤ 981 / 10 * u).trans hγ
  have K0 : 0 ≤ γ * (1 + ε) * (1 + 8 * u + β) + ε * (1 + 8 * u + β) + β + u := by
    have h1 := mul_nonneg (mul_nonneg γ0 (show 0 ≤ 1 + ε by linarith)) α0
    have h2 := mul_nonneg ε0 α0
    linarith
  rcases hQ with all | big
  · have az : ∀ k, (a k : ℂ) * Y k = 0 := by
      intro k
      rcases mul_eq_zero.1 (all k) with w | w
      · rw [abs_eq_zero.1 w, Complex.ofReal_zero, zero_mul]
      · have := hY k
        rw [w, mul_zero] at this
        rw [norm_le_zero_iff.1 this, mul_zero]
    have zz : z.val = 0 := by
      refine zero fun k => ?_
      rcases mul_eq_zero.1 (all k) with w | w
      · refine Or.inl ?_
        have := hx k (fins k).1
        rw [abs_eq_zero.1 w, abs_zero, mul_zero, sub_zero] at this
        exact abs_nonpos_iff.1 this
      · refine Or.inr ?_
        have h1 := hY k
        have h2 := hy k (fins k).2
        rw [w, mul_zero] at h1 h2
        rw [norm_le_zero_iff.1 h1, sub_zero] at h2
        exact norm_le_zero_iff.1 h2
    rw [zz, Finset.sum_eq_zero fun k _ => az k, sub_zero, norm_zero]
    exact mul_nonneg K0 S0
  · have yb : ∀ k, ‖(y k).val‖ ≤ (1 + 8 * u + β) * P k := by
      intro k
      have h1 := norm_le_norm_add_norm_sub' (y k).val (Y k)
      have h2 := hy k (fins k).2
      have h3 := hY k
      rw [add_mul]
      linarith
    have xb : ∀ k, |(x k).val| ≤ (1 + ε) * |a k| := by
      intro k
      have h1 := hx k (fins k).1
      have h2 := abs_sub_abs_le_abs_sub (x k).val (a k)
      linarith
    have first : ‖z.val - ∑ k, ((x k).val : ℂ) * (y k).val‖ ≤ γ * ((1 + ε) * (1 + 8 * u + β) * S) + u * S := by
      refine err.trans (add_le_add ?_ ?_)
      · refine mul_le_mul hγ ?_ (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) γ0
        rw [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul (xb k) (yb k) (norm_nonneg _)
          (mul_nonneg (by linarith) (abs_nonneg _))).trans (le_of_eq (by ring))
      · have n49 : (N : ℝ) ≤ 49 := by exact_mod_cast hN
        have h1 : 6 * (N : ℝ) * etaMin ≤ 294 * etaMin :=
          mul_le_mul_of_nonneg_right (by linarith) etaMin_pos.le
        have h2 : 294 * etaMin ≤ u * 2 ^ (-1010 : ℤ) := by
          have e1 : u * (2 : ℝ) ^ (-1010 : ℤ) = 2 ^ (-1063 : ℤ) := by
            unfold u; rw [← zpow_add₀ two_ne_zero]; norm_num
          have e2 : etaMin = 2 ^ (-1074 : ℤ) := rfl
          have e3 : (2 : ℝ) ^ (-1063 : ℤ) = 2 ^ (11 : ℤ) * 2 ^ (-1074 : ℤ) := by
            rw [← zpow_add₀ two_ne_zero]; norm_num
          rw [e1, e2, e3]
          exact mul_le_mul_of_nonneg_right (by norm_num) (zpow_nonneg zero_le_two _)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left big hu0))
    have second : ‖∑ k, ((x k).val : ℂ) * (y k).val - ∑ k, (a k : ℂ) * Y k‖
        ≤ (ε * (1 + 8 * u + β) + β) * S := by
      rw [← Finset.sum_sub_distrib, hS, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have e : ((x k).val : ℂ) * (y k).val - (a k : ℂ) * Y k
          = (((x k).val - a k : ℝ) : ℂ) * (y k).val + (a k : ℂ) * ((y k).val - Y k) := by
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := mul_le_mul (hx k (fins k).1) (yb k) (norm_nonneg _) (mul_nonneg ε0 (abs_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (hy k (fins k).2) (abs_nonneg (a k))
      refine (add_le_add h1 h2).trans (le_of_eq (by ring))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ k, ((x k).val : ℂ) * (y k).val) _).trans
      ((add_le_add first second).trans (le_of_eq (by ring)))

/-- The relative error of the held power. -/
noncomputable def epsD (e : ℕ) : ℝ := if e = 0 then 0 else if e = 1 then 4 * u else 65 * u

/-- What one derivative matrix adds to the relative error, in units of the majorant. -/
noncomputable def stepD (e : ℕ) : ℝ := if e = 0 then 100 * u else if e = 1 then 154 * u else 215 * u

lemma stepD_bound {e : ℕ} (he : e ≤ 2) {β : ℝ} (β0 : 0 ≤ β) (β1 : β ≤ 700 * u) :
    (if e = 0 then 981 / 10 * u else 148 * u) * (1 + epsD e) * (1 + 8 * u + β) + epsD e * (1 + 8 * u + β) + β + u
      ≤ β + stepD e := by
  have hu0 := u_nonneg
  have key : ∀ γ ε Δ : ℝ, 0 ≤ γ → 0 ≤ ε → γ * (1 + ε) * (1 + 8 * u + 700 * u) + ε * (1 + 8 * u + 700 * u) + u ≤ Δ →
      γ * (1 + ε) * (1 + 8 * u + β) + ε * (1 + 8 * u + β) + β + u ≤ β + Δ := by
    intro γ ε Δ γ0 ε0 h
    have m : 1 + 8 * u + β ≤ 1 + 8 * u + 700 * u := by linarith
    have h1 := mul_le_mul_of_nonneg_left m (mul_nonneg γ0 (show 0 ≤ 1 + ε by linarith))
    have h2 := mul_le_mul_of_nonneg_left m ε0
    linarith
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  · have a : epsD 0 = 0 := if_pos rfl
    have b : stepD 0 = 100 * u := if_pos rfl
    rw [a, b, if_pos rfl]
    exact key _ _ _ (by linarith) le_rfl (by unfold u; norm_num)
  · have a : epsD 1 = 4 * u := by unfold epsD; rw [if_neg (by norm_num), if_pos rfl]
    have b : stepD 1 = 154 * u := by unfold stepD; rw [if_neg (by norm_num), if_pos rfl]
    rw [a, b, if_neg (by norm_num)]
    exact key _ _ _ (by linarith) (by linarith) (by unfold u; norm_num)
  · have a : epsD 2 = 65 * u := by unfold epsD; rw [if_neg (by norm_num), if_neg (by norm_num)]
    have b : stepD 2 = 215 * u := by unfold stepD; rw [if_neg (by norm_num), if_neg (by norm_num)]
    rw [a, b, if_neg (by norm_num)]
    exact key _ _ _ (by linarith) (by linarith) (by unfold u; norm_num)

lemma epsD_range (e : ℕ) : 0 ≤ epsD e ∧ epsD e ≤ 65 * u := by
  have := u_nonneg
  unfold epsD
  split_ifs <;> constructor <;> linarith

/-! ## Zero or not a number -/

def ZN (x : Float64Val) : Prop := x = float64Zero ∨ x = .nan

lemma zn_mul (M : ArithModel) {a b : Float64Val} (h : ZN a ∨ ZN b) : ZN (M.mul_rn a b) := by
  have z : ∀ x : ℝ, x = 0 → ZN (roundRNVal M.rn M.rn_mem x) := fun x hx => by
    rw [hx, round_zero]; exact Or.inl rfl
  rw [M.mul_rn_eq]
  rcases h with (rfl | rfl) | (rfl | rfl)
  · cases b with
    | finite y hy => exact z _ (zero_mul y)
    | posInf => exact Or.inr (by simp [ieeeMul, float64Zero])
    | negInf => exact Or.inr (by simp [ieeeMul, float64Zero])
    | nan => exact Or.inr rfl
  · exact Or.inr (by cases b <;> rfl)
  · cases a with
    | finite y hy => exact z _ (mul_zero y)
    | posInf => exact Or.inr (by simp [ieeeMul, float64Zero])
    | negInf => exact Or.inr (by simp [ieeeMul, float64Zero])
    | nan => exact Or.inr rfl
  · exact Or.inr (by cases a <;> rfl)

lemma zn_add (M : ArithModel) {a b : Float64Val} (ha : ZN a) (hb : ZN b) : ZN (M.add_rn a b) := by
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · refine Or.inl ?_
      rw [add_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, add_zero, round_zero]
    · exact Or.inr (by rw [M.add_rn_eq]; rfl)
  · exact Or.inr (by rw [M.add_rn_eq]; cases b <;> rfl)

lemma zn_fma (M : ArithModel) {a b c : Float64Val} (h : ZN a ∨ ZN b) (hc : ZN c) : ZN (M.fma_rn a b c) := by
  have pm := zn_mul M h
  rcases hc with rfl | rfl
  · by_cases f : a.IsFin ∧ b.IsFin
    · have z : a.val * b.val = 0 := by
        rcases h with (w | w) | (w | w)
        · rw [w, val_float64Zero, zero_mul]
        · rw [w] at f; exact f.1.elim
        · rw [w, val_float64Zero, mul_zero]
        · rw [w] at f; exact f.2.elim
      refine Or.inl ?_
      rw [fma_rn_finite M f.1 f.2 isFin_float64Zero, z, val_float64Zero, add_zero, round_zero]
    · refine Or.inr ?_
      rw [M.fma_rn_eq]
      unfold ZN at h
      cases a <;> cases b <;> simp_all [ieeeFma, ieeeAdd, ieeeMul, float64Zero, Float64Val.IsFin]
  · refine Or.inr ?_
    rw [M.fma_rn_eq]
    cases a <;> cases b <;> rfl

/-- One number of a product of cuBLAS: if each of its products is 0, then the value held is 0 (a number that is not
finite counts as 0 here). For a file that asked for a result that is 0 or "not a number". -/
lemma val_zero_entry {N : ℕ} {a b : Fin N → Float64Val} {r : Float64Val} (h : CheckedSigned a b r)
    (z : ∀ k, (a k).val * (b k).val = 0) : r.val = 0 := by
  by_cases rf : r.IsFin
  · exact h.checked.zero rf (Finset.sum_eq_zero fun k _ => by rw [z k, abs_zero])
  · cases r <;> first | exact absurd trivial rf | rfl

end holds.enclosures.cellproof
