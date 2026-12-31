import Audit.orbit.SupremaL3Help

/-!
# `orbit/suprema.py`: `l3_bounds`

Page: `suprema.md`. The definitions and the statement are in `SupremaL3Defs.lean`. The step of lines 248-253, for one
cell and one field (the arrays are handled entry by entry), and the inequality of Hölder that turns the sums of `cell_lp`
into the bound of the integral of the third power.

`L` counts the families of the pass. `acc2 l`, `acc4 l` are the entries of `acc[2, l]`, `acc[4, l]`.

Outside Lean: `raise_if_fault` (line 246), the loop over cells and fields, and the triangle inequality `|∇W| ≤ Σ_l |∇H_l|`.
The hypotheses `sums` and `absent` are conclusions 1 and 2 of `cell_lp`, and the hypotheses on `g` are its conclusion 3.
`SupremaL3Sums.lean` gives `sums` from the steps of `cell_lp`, the mean over the samples and the weight rule, and the
integral over the azimuth of conclusion 3; the rest of conclusion 3 and `absent` are by hand (page of `cell_lp`). `families` (at most 102)
comes from a data check.

`l3_bounds.contract` is the statement above. `l3_bounds.exists_result` shows that a result exists if there are at most 102
families and all sums are finite, not negative and at most `2^900`; this limit is not on the page. The roots are a relation
with a lower bound only, so this does not say that every run returns.
-/

open NSOrbit NSOrbit.KitFloat Common MeasureTheory
open scoped ENNReal

namespace orbit.suprema

theorem l3_bounds.contract : l3_bounds.Contract := by
  intro M L acc2 acc4 present I2 I4 families h2 h4 accnn sums absent out result
  unfold l3_bounds at result
  obtain ⟨r2, hr2, result⟩ := Prog.mem_bind.1 result
  obtain ⟨r4, hr4, result⟩ := Prog.mem_bind.1 result
  dsimp only at result
  obtain ⟨_, ofin, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_require] at ofin
  rw [Prog.mem_pure] at result
  set a2 := (List.ofFn r2).foldl M.add_rn float64Zero with ha2
  set a4 := (List.ofFn r4).foldl M.add_rn float64Zero with ha4
  set f := M.add_rn float64One (lit M (1 / 10 ^ 8)) with hf
  set o := M.mul_rn (M.mul_rn (M.mul_rn a2 a4) a4) f with ho
  obtain rfl := result
  have R2 : ∀ l, _ := fun l => Prog.mem_any.1 (Prog.mem_each.1 hr2 l)
  have R4 : ∀ l, _ := fun l => Prog.mem_any.1 (Prog.mem_each.1 hr4 l)
  have u0 := u_nonneg
  -- all words are finite
  have F1 := mul_rn_isFin_args M ofin
  have F2 := mul_rn_isFin_args M F1.1
  have F3 := mul_rn_isFin_args M F2.1
  obtain ⟨r2f, s2⟩ := sum_roots M r2 (fun l => (R2 l).1) F3.1
  obtain ⟨r4f, s4⟩ := sum_roots M r4 (fun l => (R4 l).1) F3.2
  rw [← ha2] at s2
  rw [← ha4] at s4
  set ε : ℝ := 181 * 10 ^ 5 * u with hε
  set δ : ℝ := 2 / 10 ^ 9 with hδ
  have ε1 : 0 ≤ 1 - ε := by rw [hε, u_eq]; norm_num
  have δ1 : 0 ≤ 1 - δ := by rw [hδ]; norm_num
  have ε0 : 0 ≤ ε := by positivity
  set s := Real.sqrt (1 - ε) with hs
  set q := Real.sqrt s with hq
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have qq : q * q = s := Real.mul_self_sqrt s0
  have ss : s * s = 1 - ε := Real.mul_self_sqrt ε1
  -- the roots, one by one
  have root2 : ∀ l, (1 - δ) * s * Real.sqrt (I2 l) ≤ (r2 l).val := by
    intro l
    have h := (R2 l).2 (r2f l)
    by_cases p : present l
    · have a := ((sums l p).1 h.1).1
      refine le_trans ?_ h.2.1
      rw [mul_assoc, hs, ← Real.sqrt_mul ε1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a) δ1
    · obtain ⟨z, -, i, -⟩ := absent l p
      rw [i, Real.sqrt_zero, mul_zero]
      exact (R2 l).1.2 (r2f l)
  have root4 : ∀ l, (1 - δ) * q * Real.sqrt (Real.sqrt (I4 l)) ≤ (r4 l).val := by
    intro l
    have h := (R4 l).2 (r4f l)
    by_cases p : present l
    · have a := ((sums l p).2 h.1).1
      refine le_trans ?_ h.2.1
      rw [mul_assoc, hq, ← Real.sqrt_mul s0, hs, ← Real.sqrt_mul ε1]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt a)) δ1
    · obtain ⟨-, z, -, i⟩ := absent l p
      rw [i, Real.sqrt_zero, Real.sqrt_zero, mul_zero]
      exact (R4 l).1.2 (r4f l)
  set S2 := ∑ l, Real.sqrt (I2 l) with hS2
  set S4 := ∑ l, Real.sqrt (Real.sqrt (I4 l)) with hS4
  have S20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have S40 : 0 ≤ S4 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  set w : ℝ := (1 - u) ^ L with hw
  have w0 : 0 ≤ w := pow_nonneg one_sub_u_nonneg _
  have w102 : 1 - 102 * u ≤ w := by
    have h1 : 1 + (L : ℝ) * (-u) ≤ (1 + -u) ^ L :=
      one_add_mul_le_pow (by have := u_lt_one; linarith) L
    have h2 : (L : ℝ) * u ≤ 102 * u := mul_le_mul_of_nonneg_right (by exact_mod_cast families) u0
    rw [hw, sub_eq_add_neg 1 u]
    linarith
  have wp : 0 ≤ 1 - 102 * u := by rw [u_eq]; norm_num
  have A2 : w * ((1 - δ) * s * S2) ≤ a2.val := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ w0) s2
    rw [hS2, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => root2 l
  have A4 : w * ((1 - δ) * q * S4) ≤ a4.val := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ w0) s4
    rw [hS4, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => root4 l
  have x20 : 0 ≤ w * ((1 - δ) * s * S2) := mul_nonneg w0 (mul_nonneg (mul_nonneg δ1 s0) S20)
  have x40 : 0 ≤ w * ((1 - δ) * q * S4) := mul_nonneg w0 (mul_nonneg (mul_nonneg δ1 q0) S40)
  have a20 : 0 ≤ a2.val := x20.trans A2
  have a40 : 0 ≤ a4.val := x40.trans A4
  -- the factor 1 + 1e-8
  have c8 : |(1 : ℝ) / 10 ^ 8| ≤ omegaMax :=
    le_trans (by rw [abs_of_nonneg (by positivity)]; norm_num) one_le_omegaMax
  obtain ⟨cf, cv⟩ := lit_val M c8
  have cge : (1 - u) * (1 / 10 ^ 8) ≤ (lit M (1 / 10 ^ 8)).val := by
    rw [cv]
    refine rn_ge_of_normal M (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -100 by norm_num)) ?_)
    rw [zpow_neg]; norm_num
  have c0 : 0 ≤ (lit M (1 / 10 ^ 8)).val := by rw [cv]; exact rn_nonneg M (by positivity)
  have one : float64One.val = 1 := rfl
  have fge : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)) ≤ f.val := by
    have h := Common.one_sub_mul_le_add_rn M F1.2 (by rw [one]; linarith)
    rw [one] at h
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl cge) one_sub_u_nonneg) h
  have f1 : 1 ≤ f.val := by
    refine le_trans ?_ fge
    rw [u_eq]; norm_num
  -- the products, if both sums are large
  have normal : (∃ l, present l) → (2 : ℝ) ^ (-1003 : ℤ) ≤ o.val ∧
      (1 - u) ^ 3 * (a2.val * a4.val * a4.val * f.val) ≤ o.val := by
    rintro ⟨l, p⟩
    have h2' := (R2 l).2 (r2f l)
    have h4' := (R4 l).2 (r4f l)
    have m2 := ((sums l p).1 h2'.1).2
    have m4 := ((sums l p).2 h4'.1).2
    have root : Real.sqrt ((2 : ℝ) ^ (-1002 : ℤ)) = 2 ^ (-501 : ℤ) := by
      rw [show (-1002 : ℤ) = -501 + -501 by norm_num, zpow_add₀ two_ne_zero]
      exact Real.sqrt_mul_self (by positivity)
    have e2 : (1 - δ) * 2 ^ (-501 : ℤ) ≤ (r2 l).val := by
      refine le_trans ?_ h2'.2.1
      rw [← root]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt m2) δ1
    set t : ℝ := Real.sqrt ((2 : ℝ) ^ (-501 : ℤ)) with ht
    have tt : t * t = 2 ^ (-501 : ℤ) := Real.mul_self_sqrt (by positivity)
    have t0 : 0 ≤ t := Real.sqrt_nonneg _
    have e4 : (1 - δ) * t ≤ (r4 l).val := by
      refine le_trans ?_ h4'.2.1
      rw [ht, ← root]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt m4)) δ1
    have one_term : ∀ r : Fin L → Float64Val, (∀ l, NonNegOrInf (r l)) → (∀ l, (r l).IsFin) →
        (r l).val ≤ ∑ l, (r l).val := fun r nn fin =>
      Finset.single_le_sum (f := fun l => (r l).val) (fun i _ => (nn i).2 (fin i)) (Finset.mem_univ l)
    have B2 : w * ((1 - δ) * 2 ^ (-501 : ℤ)) ≤ a2.val :=
      le_trans (mul_le_mul_of_nonneg_left (e2.trans (one_term r2 (fun l => (R2 l).1) r2f)) w0) s2
    have B4 : w * ((1 - δ) * t) ≤ a4.val :=
      le_trans (mul_le_mul_of_nonneg_left (e4.trans (one_term r4 (fun l => (R4 l).1) r4f)) w0) s4
    -- the lower bounds without the powers of two
    set k : ℝ := (1 - 102 * u) * (1 - δ) with hk
    have k0 : 0 ≤ k := mul_nonneg wp δ1
    have kw : k ≤ w * (1 - δ) := mul_le_mul_of_nonneg_right w102 δ1
    have khalf : 9 / 10 ≤ k := by rw [hk, hδ, u_eq]; norm_num
    have C2 : k * 2 ^ (-501 : ℤ) ≤ a2.val := by
      refine le_trans ?_ B2
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right kw (by positivity)
    have C4 : k * t ≤ a4.val := by
      refine le_trans ?_ B4
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right kw t0
    have pw : (2 : ℝ) ^ (-1002 : ℤ) = 2 ^ (-501 : ℤ) * 2 ^ (-501 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; norm_num
    have half501 : (0 : ℝ) < 2 ^ (-501 : ℤ) := by positivity
    have thalf : (2 : ℝ) ^ (-251 : ℤ) ≤ t := by
      rw [ht]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← zpow_natCast, ← zpow_mul]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ a2.val * a4.val := by
      have h1 : (9 / 10) * 2 ^ (-501 : ℤ) ≤ a2.val := (mul_le_mul_of_nonneg_right khalf half501.le).trans C2
      have h2 : (9 / 10) * 2 ^ (-251 : ℤ) ≤ a4.val :=
        (mul_le_mul khalf thalf (by positivity) k0).trans C4
      refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) a20)
      have e : (2 : ℝ) ^ (-501 : ℤ) * 2 ^ (-251 : ℤ) = 2 ^ (-1022 : ℤ) * 2 ^ (270 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; norm_num
      have big270 : (100 : ℝ) / 81 ≤ 2 ^ (270 : ℤ) :=
        le_trans (show (100 : ℝ) / 81 ≤ 2 ^ (10 : ℤ) by norm_num)
          (zpow_le_zpow_right₀ one_le_two (show (10 : ℤ) ≤ 270 by norm_num))
      have gen : ∀ a b c d : ℝ, a * b = c * d → 0 ≤ c → 100 / 81 ≤ d → c ≤ 9 / 10 * a * (9 / 10 * b) := by
        intro a b c d e c0 h
        have h1 : (1 : ℝ) ≤ 81 / 100 * d := by linarith only [h]
        exact (le_mul_of_one_le_right c0 h1).trans (le_of_eq (by linear_combination (-(81 / 100 : ℝ)) * e))
      exact gen _ _ _ _ e (by positivity) big270
    have m1f : (M.mul_rn a2 a4).IsFin := F2.1
    have M1 : (1 - u) * (a2.val * a4.val) ≤ (M.mul_rn a2 a4).val :=
      mul_ge M m1f a20 a40 le_rfl le_rfl (Or.inr n1)
    have n2 : (2 : ℝ) ^ (-1003 : ℤ) * (6 / 5) ≤ (1 - u) * (a2.val * a4.val) * a4.val := by
      have h1 : (1 - u) * (k * 2 ^ (-501 : ℤ) * (k * t)) * (k * t) ≤ (1 - u) * (a2.val * a4.val) * a4.val :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul C2 C4 (mul_nonneg k0 t0) a20) one_sub_u_nonneg) C4
          (mul_nonneg k0 t0) (mul_nonneg one_sub_u_nonneg (mul_nonneg a20 a40))
      have e : (1 - u) * (k * 2 ^ (-501 : ℤ) * (k * t)) * (k * t) = ((1 - u) * k ^ 3) * 2 ^ (-1002 : ℤ) := by
        rw [pw, ← tt]; ring
      have h2 : (3 : ℝ) / 5 ≤ (1 - u) * k ^ 3 := by rw [hk, hδ, u_eq]; norm_num
      have e' : (2 : ℝ) ^ (-1003 : ℤ) * (6 / 5) = 3 / 5 * 2 ^ (-1002 : ℤ) := by
        rw [show (-1002 : ℤ) = -1003 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
      rw [e'] at *
      rw [e] at h1
      exact le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) h1
    have big : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (a2.val * a4.val) * a4.val := by
      refine le_trans ?_ n2
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1003 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h2 : (0 : ℝ) ≤ 2 ^ (-1003 : ℤ) := by positivity
      linarith
    have y10 : 0 ≤ (1 - u) * (a2.val * a4.val) := mul_nonneg one_sub_u_nonneg (mul_nonneg a20 a40)
    have M2 : (1 - u) * ((1 - u) * (a2.val * a4.val) * a4.val) ≤ (M.mul_rn (M.mul_rn a2 a4) a4).val :=
      mul_ge M F1.1 y10 a40 M1 le_rfl (Or.inr big)
    set y2 := (1 - u) * (a2.val * a4.val) * a4.val with hy2
    have y20 : 0 ≤ y2 := mul_nonneg y10 a40
    have half2 : (2 : ℝ) ^ (-1003 : ℤ) * (11 / 10) ≤ (1 - u) * y2 := by
      have h1 := mul_le_mul_of_nonneg_left n2 one_sub_u_nonneg
      refine le_trans ?_ h1
      have h2 : (11 : ℝ) / 10 ≤ (1 - u) * (6 / 5) := by rw [u_eq]; norm_num
      have h3 : (0 : ℝ) ≤ 2 ^ (-1003 : ℤ) := by positivity
      refine le_trans (mul_le_mul_of_nonneg_left h2 h3) (le_of_eq (by ring))
    have big2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * y2 * 1 := by
      rw [mul_one]
      refine le_trans ?_ half2
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1003 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      have h2 : (0 : ℝ) ≤ 2 ^ (-1003 : ℤ) := by positivity
      linarith
    have y30 : 0 ≤ (1 - u) * y2 := mul_nonneg one_sub_u_nonneg y20
    have big3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * y2 * f.val :=
      big2.trans (mul_le_mul_of_nonneg_left f1 y30)
    have M3 : (1 - u) * ((1 - u) * y2 * f.val) ≤ o.val :=
      mul_ge M ofin y30 (by linarith) M2 le_rfl (Or.inr big3)
    constructor
    · refine le_trans ?_ M3
      have h1 : (1 - u) * y2 ≤ (1 - u) * y2 * f.val := le_mul_of_one_le_right y30 f1
      have h2 := mul_le_mul_of_nonneg_left (half2.trans h1) one_sub_u_nonneg
      refine le_trans ?_ h2
      have h3 : (1 : ℝ) ≤ (1 - u) * (11 / 10) := by rw [u_eq]; norm_num
      have h4 : (0 : ℝ) ≤ 2 ^ (-1003 : ℤ) := by positivity
      refine le_trans (le_mul_of_one_le_right h4 h3) (le_of_eq (by ring))
    · refine le_trans (le_of_eq ?_) M3
      rw [hy2]; ring
  -- no family: everything is 0
  have none : (∀ l, ¬ present l) → a2.val = 0 ∧ a4.val = 0 ∧ o.val = 0 := by
    intro np
    have z0 : float64Zero.val = 0 := rfl
    have zero : ∀ (r : Fin L → Float64Val), (∀ l, (r l).IsFin) → (∀ l, (r l).val = 0) →
        ((List.ofFn r).foldl M.add_rn float64Zero).val = 0 := fun r fin z =>
      (foldl_add_zero M _ _ (show float64Zero.IsFin from trivial) z0 fun v hv => by
        obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hv; exact ⟨fin l, z l⟩).2
    have z2 : a2.val = 0 := zero r2 r2f fun l =>
      ((R2 l).2 (r2f l)).2.2 (by rw [(absent l (np l)).1]; exact z0)
    have z4 : a4.val = 0 := zero r4 r4f fun l =>
      ((R4 l).2 (r4f l)).2.2 (by rw [(absent l (np l)).2.1]; exact z0)
    refine ⟨z2, z4, ?_⟩
    have e1 : (M.mul_rn a2 a4).val = 0 := by rw [mul_rn_val M F2.1, z2, zero_mul, rn_zero]
    have e2 : (M.mul_rn (M.mul_rn a2 a4) a4).val = 0 := by rw [mul_rn_val M F1.1, e1, zero_mul, rn_zero]
    rw [ho, mul_rn_val M ofin, e2, zero_mul, rn_zero]
  have lower : (1 - u) ^ 3 * (a2.val * a4.val * a4.val * f.val) ≤ o.val := by
    by_cases p : ∃ l, present l
    · exact (normal p).2
    · obtain ⟨z2, -, zo⟩ := none fun l hl => p ⟨l, hl⟩
      simp [z2, zo]
  -- the bound
  have main : S2 * S4 ^ 2 ≤ o.val := by
    refine le_trans ?_ lower
    have prod : (w * ((1 - δ) * s * S2)) * (w * ((1 - δ) * q * S4)) * (w * ((1 - δ) * q * S4))
        * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8))) ≤ a2.val * a4.val * a4.val * f.val :=
      mul_le_mul (mul_le_mul (mul_le_mul A2 A4 x40 a20) A4 x40 (mul_nonneg a20 a40)) fge
        (by rw [u_eq]; norm_num) (mul_nonneg (mul_nonneg a20 a40) a40)
    have e : (w * ((1 - δ) * s * S2)) * (w * ((1 - δ) * q * S4)) * (w * ((1 - δ) * q * S4))
        * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)))
        = (w ^ 3 * (1 - δ) ^ 3 * (1 - ε) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)))) * (S2 * S4 ^ 2) := by
      rw [← ss]
      linear_combination (w ^ 3 * (1 - δ) ^ 3 * s * S2 * S4 ^ 2 * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)))) * qq
    rw [e] at prod
    have K : 1 ≤ (1 - u) ^ 3 * ((1 - 102 * u) ^ 3 * (1 - δ) ^ 3 * (1 - ε)
        * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)))) := by
      rw [hε, hδ, u_eq]; norm_num
    have mono : (1 - 102 * u) ^ 3 * (1 - δ) ^ 3 * (1 - ε) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)))
        ≤ w ^ 3 * (1 - δ) ^ 3 * (1 - ε) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8))) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ wp w102 3) (pow_nonneg δ1 3)) ε1) ?_
      rw [u_eq]; norm_num
    have u3 : 0 ≤ (1 - u) ^ 3 := pow_nonneg one_sub_u_nonneg 3
    have S0 : 0 ≤ S2 * S4 ^ 2 := mul_nonneg S20 (sq_nonneg _)
    calc S2 * S4 ^ 2 ≤ ((1 - u) ^ 3 * (w ^ 3 * (1 - δ) ^ 3 * (1 - ε)
            * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8))))) * (S2 * S4 ^ 2) :=
          le_mul_of_one_le_left S0 (K.trans (mul_le_mul_of_nonneg_left mono u3))
      _ = (1 - u) ^ 3 * ((w ^ 3 * (1 - δ) ^ 3 * (1 - ε)
            * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 8)))) * (S2 * S4 ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left prod u3
  have second : (1 - 1 / 10 ^ 8) * S2 ≤ a2.val := by
    refine le_trans ?_ A2
    have s1 : 1 - ε ≤ s := by
      rw [← ss]
      exact mul_le_of_le_one_left s0 (by
        rw [hs]; exact Real.sqrt_le_one.2 (by linarith))
    have K : 1 - 1 / 10 ^ 8 ≤ (1 - 102 * u) * ((1 - δ) * (1 - ε)) := by rw [hε, hδ, u_eq]; norm_num
    have e : w * ((1 - δ) * s * S2) = (w * ((1 - δ) * s)) * S2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (K.trans (mul_le_mul w102 (mul_le_mul_of_nonneg_left s1 δ1) (mul_nonneg δ1 ε1) w0)) S20
  refine ⟨ofin, main, fun np => (none np).2.2, fun p => (normal p).1, ?_, F3.1, second⟩
  intro Ω _ ν g hg b2 b4
  exact integral_bound ν g hg h2 h4 b2 b4 main

/-- A result exists, also for a cell with families, if every sum is finite, not negative and at most `2^900`. -/
theorem l3_bounds.exists_result (M : ArithModel) {L : ℕ} (families : L ≤ 102) {acc2 acc4 : Fin L → Float64Val}
    (bounded : ∀ l, ((acc2 l).IsFin ∧ 0 ≤ (acc2 l).val ∧ (acc2 l).val ≤ 2 ^ 900) ∧
      ((acc4 l).IsFin ∧ 0 ≤ (acc4 l).val ∧ (acc4 l).val ≤ 2 ^ 900)) :
    ∃ out, out ∈ l3_bounds M acc2 acc4 := by
  have rep : ∀ e k : ℕ, e ≤ 971 → k ≤ 102 → IsFloat64 ((k : ℝ) * 2 ^ e) := by
    intro e k he hk
    have h := isFloat64_dyadic (m := (k : ℤ)) (e := (e : ℤ))
      (by rw [Nat.abs_cast]; exact le_trans (by exact_mod_cast hk : (k : ℤ) ≤ 102) (by norm_num))
      (by omega) (by exact_mod_cast he)
    simpa using h
  have two : ∀ e : ℕ, e ≤ 971 → IsFloat64 ((2 : ℝ) ^ e) := fun e he => by
    have h := rep e 1 he (by norm_num)
    rwa [Nat.cast_one, one_mul] at h
  -- a finite root exists: the exact root rounded upwards
  have root : ∀ (v : Float64Val) (y : ℝ) (B : ℕ), B ≤ 971 → v.IsFin → 0 ≤ y → y ≤ 2 ^ B → (v.val = 0 → y = 0) →
      ∃ r, r ∈ torch_root v y ∧ r.IsFin ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ B := by
    intro v y B hB vf y0 yB yz
    have le : M.ru y ≤ 2 ^ B := ru_le_of_le M (two B hB).1 yB
    have nn : 0 ≤ M.ru y := y0.trans (M.ru_ge y)
    have big : |M.ru y| ≤ omegaMax := by
      rw [abs_of_nonneg nn]; exact le.trans ((le_abs_self _).trans (two B hB).2)
    have zero : IsFloat64Unbounded (0 : ℝ) := by
      have h := isFloat64Unbounded_val (isFin_float64Zero)
      rwa [val_float64Zero] at h
    refine ⟨.finite (M.ru y) ⟨M.ru_mem y, big⟩,
      ⟨nonNegOrInf_of_fin trivial nn, fun _ => ⟨vf, ?_, fun z => ?_⟩⟩, trivial, nn, le⟩
    · exact (mul_le_of_le_one_left y0 (by norm_num)).trans (M.ru_ge y)
    · exact le_antisymm (ru_le_of_le M zero (yz z).le) nn
  have rootb : ∀ x : ℝ, ∀ n : ℕ, x ≤ 2 ^ (n + n) → Real.sqrt x ≤ 2 ^ n := by
    intro x n h
    rw [Real.sqrt_le_left (by positivity), sq, ← pow_add]
    exact h
  have h2 : ∀ l, ∃ r, r ∈ torch_root (acc2 l) (Real.sqrt (acc2 l).val) ∧ r.IsFin ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 450 := by
    intro l
    obtain ⟨vf, _, vb⟩ := (bounded l).1
    exact root _ _ 450 (by norm_num) vf (Real.sqrt_nonneg _) (rootb _ 450 vb) fun z => by rw [z, Real.sqrt_zero]
  have h4 : ∀ l, ∃ r, r ∈ torch_root (acc4 l) (Real.sqrt (Real.sqrt (acc4 l).val)) ∧
      r.IsFin ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 225 := by
    intro l
    obtain ⟨vf, _, vb⟩ := (bounded l).2
    exact root _ _ 225 (by norm_num) vf (Real.sqrt_nonneg _) (rootb _ 225 (rootb _ 450 vb))
      fun z => by rw [z, Real.sqrt_zero, Real.sqrt_zero]
  choose r2 m2 f2 n2 b2 using h2
  choose r4 m4 f4 n4 b4 using h4
  have sum : ∀ (r : Fin L → Float64Val) (e : ℕ), e ≤ 971 → (∀ l, (r l).IsFin) → (∀ l, 0 ≤ (r l).val) →
      (∀ l, (r l).val ≤ 2 ^ e) → ((List.ofFn r).foldl M.add_rn float64Zero).IsFin ∧
        0 ≤ ((List.ofFn r).foldl M.add_rn float64Zero).val ∧
        ((List.ofFn r).foldl M.add_rn float64Zero).val ≤ 2 ^ (e + 7) := by
    intro r e he fin nn le
    have h := foldl_add_upper M (2 ^ e) (fun k hk => rep e k he hk) (List.ofFn r) float64Zero 0
      isFin_float64Zero (le_of_eq val_float64Zero.symm) (le_of_eq (by rw [val_float64Zero, Nat.cast_zero, zero_mul]))
      (fun v hv => by obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hv; exact ⟨fin l, nn l, le l⟩)
      (by rw [List.length_ofFn]; omega)
    rw [List.length_ofFn, Nat.zero_add] at h
    refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
    have c : (L : ℝ) ≤ 2 ^ 7 := le_trans (by exact_mod_cast families : (L : ℝ) ≤ 102) (by norm_num)
    rw [pow_add, mul_comm ((2 : ℝ) ^ e)]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  have mul : ∀ (a b : Float64Val) (i j : ℕ), i + j ≤ 971 → a.IsFin → 0 ≤ a.val → a.val ≤ 2 ^ i →
      b.IsFin → 0 ≤ b.val → b.val ≤ 2 ^ j →
      (M.mul_rn a b).IsFin ∧ 0 ≤ (M.mul_rn a b).val ∧ (M.mul_rn a b).val ≤ 2 ^ (i + j) := by
    intro a b i j hij af a0 ai bf b0 bj
    have r := two (i + j) hij
    have s : a.val * b.val ≤ 2 ^ (i + j) := by
      rw [pow_add]; exact mul_le_mul ai bj b0 (by positivity)
    have le : M.rn (a.val * b.val) ≤ 2 ^ (i + j) := rn_le_of_le M r.1 s
    have nn : 0 ≤ M.rn (a.val * b.val) := rn_nonneg M (mul_nonneg a0 b0)
    have big : |M.rn (a.val * b.val)| ≤ omegaMax := by
      rw [abs_of_nonneg nn]; exact le.trans ((le_abs_self _).trans r.2)
    have fin : (M.mul_rn a b).IsFin := by
      rw [mul_rn_finite M af bf, roundRNVal_isFin_iff]; exact big
    rw [mul_rn_val M fin]
    exact ⟨fin, nn, le⟩
  obtain ⟨af2, an2, ab2⟩ := sum r2 450 (by norm_num) f2 n2 b2
  obtain ⟨af4, an4, ab4⟩ := sum r4 225 (by norm_num) f4 n4 b4
  have ff : (M.add_rn float64One (lit M (1 / 10 ^ 8))).IsFin ∧
      0 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 8))).val ∧
      (M.add_rn float64One (lit M (1 / 10 ^ 8))).val ≤ 2 ^ 1 := by
    have c8 : |(1 : ℝ) / 10 ^ 8| ≤ omegaMax :=
      le_trans (by rw [abs_of_nonneg (by positivity)]; norm_num) one_le_omegaMax
    obtain ⟨cf, cv⟩ := lit_val M c8
    have c0 : 0 ≤ (lit M (1 / 10 ^ 8)).val := by rw [cv]; exact rn_nonneg M (by positivity)
    have c1 : (lit M (1 / 10 ^ 8)).val ≤ 1 := by
      rw [cv]; exact rn_le_of_le M isFloat64Unbounded_one (by norm_num)
    have one : float64One.val = 1 := rfl
    have onef : float64One.IsFin := trivial
    have s : float64One.val + (lit M (1 / 10 ^ 8)).val ≤ 2 ^ 1 := by rw [one, pow_one]; linarith only [c1]
    have r := two 1 (by norm_num)
    have le : M.rn (float64One.val + (lit M (1 / 10 ^ 8)).val) ≤ 2 ^ 1 := rn_le_of_le M r.1 s
    have nn : 0 ≤ M.rn (float64One.val + (lit M (1 / 10 ^ 8)).val) :=
      rn_nonneg M (by rw [one]; linarith only [c0])
    have big : |M.rn (float64One.val + (lit M (1 / 10 ^ 8)).val)| ≤ omegaMax := by
      rw [abs_of_nonneg nn]; exact le.trans ((le_abs_self _).trans r.2)
    have fin : (M.add_rn float64One (lit M (1 / 10 ^ 8))).IsFin := by
      rw [add_rn_finite M onef cf, roundRNVal_isFin_iff]; exact big
    rw [add_rn_val M fin]
    exact ⟨fin, nn, le⟩
  have p1 := mul _ _ _ _ (by norm_num) af2 an2 ab2 af4 an4 ab4
  have p2 := mul _ _ _ _ (by norm_num) p1.1 p1.2.1 p1.2.2 af4 an4 ab4
  have p3 := mul _ _ _ _ (by norm_num) p2.1 p2.2.1 p2.2.2 ff.1 ff.2.1 ff.2.2
  unfold l3_bounds
  exact ⟨_, Prog.mem_bind.2 ⟨r2, Prog.mem_each.2 m2, Prog.mem_bind.2 ⟨r4, Prog.mem_each.2 m4,
    Prog.mem_bind.2 ⟨(), Prog.mem_require.2 p3.1, Prog.mem_pure.2 rfl⟩⟩⟩⟩

/-- The hypotheses of the contract can hold, and then a result exists: one family that the cell has, with
`I_2 = I_4 = 1` and both sums 1. -/
example (M : ArithModel) : ∃ (acc2 acc4 : Fin 1 → Float64Val) (present : Fin 1 → Prop) (I2 I4 : Fin 1 → ℝ),
    (∃ l, present l) ∧
    (∀ l, 0 ≤ I2 l) ∧ (∀ l, 0 ≤ I4 l) ∧ (∀ l, NonNegOrInf (acc2 l) ∧ NonNegOrInf (acc4 l)) ∧
    (∀ l, present l →
      ((acc2 l).IsFin → (1 - 181 * 10 ^ 5 * u) * I2 l ≤ (acc2 l).val ∧ (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc2 l).val) ∧
      ((acc4 l).IsFin → (1 - 181 * 10 ^ 5 * u) * I4 l ≤ (acc4 l).val ∧ (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc4 l).val)) ∧
    (∀ l, ¬ present l → acc2 l = float64Zero ∧ acc4 l = float64Zero ∧ I2 l = 0 ∧ I4 l = 0) ∧
    ∃ out, out ∈ l3_bounds M acc2 acc4 := by
  have one : float64One.val = 1 := rfl
  have h : (1 - 181 * 10 ^ 5 * u) * 1 ≤ float64One.val ∧ (2 : ℝ) ^ (-1002 : ℤ) ≤ float64One.val := by
    rw [one, mul_one]
    exact ⟨sub_le_self _ (mul_nonneg (by norm_num) u_nonneg), zpow_le_one_of_nonpos₀ one_le_two (by norm_num)⟩
  have b : float64One.IsFin ∧ 0 ≤ float64One.val ∧ float64One.val ≤ 2 ^ 900 :=
    ⟨trivial, by rw [one]; exact zero_le_one, by rw [one]; exact one_le_pow₀ one_le_two⟩
  exact ⟨fun _ => float64One, fun _ => float64One, fun _ => True, fun _ => 1, fun _ => 1, ⟨0, trivial⟩,
    fun _ => zero_le_one, fun _ => zero_le_one, fun _ => ⟨nonNegOrInf_one, nonNegOrInf_one⟩,
    fun _ _ => ⟨fun _ => h, fun _ => h⟩, fun _ n => (n trivial).elim,
    l3_bounds.exists_result M (by norm_num) fun _ => ⟨b, b⟩⟩

end orbit.suprema

#print axioms orbit.suprema.l3_bounds.contract
#print axioms orbit.suprema.l3_bounds.exists_result
