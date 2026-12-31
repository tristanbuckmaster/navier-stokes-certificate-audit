import Audit.adjoint.AdjointBoundsNorms

/-!
# `dual_norm_bounds`: steps of the proof, first part

Small facts, the norms `N` (line 671), `spread`, `shift` and the root of line 675.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect.dnb

open adjoint.adjoint_defect
open scoped Classical

/-- `(1-u)^n` for large `n`. Kept closed: `linarith` would expand the power. -/
noncomputable def pw (n : ℕ) : ℝ := (1 - u) ^ n

lemma pw_eq (n : ℕ) : pw n = (1 - u) ^ n := rfl
lemma pw_nonneg (n : ℕ) : 0 ≤ pw n := pow_nonneg one_sub_u_nonneg _
lemma pw_anti {m n : ℕ} (h : m ≤ n) : pw n ≤ pw m :=
  pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one h
lemma pw_le_pow {m n : ℕ} (h : m ≤ n) : pw n ≤ (1 - u) ^ m := pw_anti h
lemma pw_add (a b : ℕ) : pw (a + b) = pw a * pw b := pow_add _ _ _
lemma pw_low (n : ℕ) : 1 - (n : ℝ) * u ≤ pw n := bernoulli_one_sub_u n

attribute [local irreducible] pw

/-! ### Small facts -/

/-- The two limits of the data check give that the sum under the root of `spread` is 0 or a normal number. -/
lemma normal_of_data {d : ℕ} {radius rho : Fin d → ℝ} (hr : ∀ i, 0 < rho i ∧ rho i ≤ 1)
    (low : ∀ i, 1 / 10 ^ 12 ≤ radius i) :
    ∑ i, radius i ^ 2 / rho i = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ ∑ i, radius i ^ 2 / rho i := by
  rcases isEmpty_or_nonempty (Fin d) with h | ⟨⟨i⟩⟩
  · exact Or.inl (by simp)
  right
  have one : (1 : ℝ) / 10 ^ 200 ≤ radius i ^ 2 / rho i := by
    have sq : ((1 : ℝ) / 10 ^ 12) ^ 2 ≤ radius i ^ 2 := pow_le_pow_left₀ (by positivity) (low i) 2
    refine le_trans (show (1 : ℝ) / 10 ^ 200 ≤ (1 / 10 ^ 12) ^ 2 by norm_num) (sq.trans ?_)
    rw [le_div_iff₀ (hr i).1]
    exact mul_le_of_le_one_right (sq_nonneg _) (hr i).2
  exact small_normal (one.trans (Finset.single_le_sum (f := fun i => radius i ^ 2 / rho i)
    (fun j _ => div_nonneg (sq_nonneg _) (hr j).1.le) (Finset.mem_univ i)))

/-- `(a^2 + b^2)^(1/2)`. -/
noncomputable def hyp (a b : ℝ) : ℝ := Real.sqrt (a ^ 2 + b ^ 2)

lemma hyp_norm (a b : ℝ) : hyp a b = ‖(⟨a, b⟩ : ℂ)‖ := by
  rw [Complex.norm_def, Complex.normSq_mk, hyp, sq, sq]

lemma hyp_nonneg (a b : ℝ) : 0 ≤ hyp a b := Real.sqrt_nonneg _

lemma hyp_add (a b c d : ℝ) : hyp (a + c) (b + d) ≤ hyp a b + hyp c d := by
  rw [hyp_norm, hyp_norm, hyp_norm]
  exact norm_add_le (⟨a, b⟩ : ℂ) ⟨c, d⟩

lemma hyp_mono {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) : hyp a b ≤ hyp c d :=
  Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ ha hac 2) (pow_le_pow_left₀ hb hbd 2))

lemma hyp_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : hyp a b ≤ a + b := by
  unfold hyp
  rw [Real.sqrt_le_left (add_nonneg ha hb)]
  nlinarith [mul_nonneg ha hb]

lemma hyp_smul {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) : hyp (c * a) (c * b) = c * hyp a b := by
  unfold hyp
  rw [show (c * a) ^ 2 + (c * b) ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) by ring, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

lemma sqrt_sub (a b : ℝ) (hb : 0 ≤ b) : Real.sqrt a - Real.sqrt b ≤ Real.sqrt (a - b) := by
  rcases le_or_gt b a with h | h
  · have e : Real.sqrt a ≤ Real.sqrt (a - b) + Real.sqrt b := by
      rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      have h1 := Real.sq_sqrt (show 0 ≤ a - b by linarith)
      have h2 := Real.sq_sqrt hb
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a - b)) (Real.sqrt_nonneg b)]
    linarith
  · have := Real.sqrt_le_sqrt h.le
    linarith [Real.sqrt_nonneg (a - b)]

lemma eta_tiny : etaMin ≤ 1 / 10 ^ 200 := by
  rw [etaMin_eq]
  exact two_neg_le (n := 1074) (by norm_num)

lemma pow_eta' {e : ℕ} (he : e ≤ 540) : (2 : ℝ) ^ e * etaMin ≤ 1 / 10 ^ 150 := by
  have t : (10 : ℝ) ^ 150 ≤ 2 ^ 500 := by
    have : ((10 : ℝ) ^ 3) ^ 50 ≤ (2 ^ 10) ^ 50 := pow_le_pow_left₀ (by positivity) (by norm_num) 50
    rwa [← pow_mul, ← pow_mul] at this
  have v : etaMin = ((2 : ℝ) ^ (540 + 534))⁻¹ := by
    rw [etaMin_eq, zpow_neg, show (1074 : ℤ) = ((540 + 534 : ℕ) : ℤ) from rfl, zpow_natCast]
  have small : (2 : ℝ) ^ e * etaMin ≤ (2 ^ 534 : ℝ)⁻¹ := by
    rw [v, pow_add, mul_inv, ← mul_assoc]
    refine mul_le_of_le_one_left (inv_nonneg.2 (pow_nonneg zero_le_two _)) ?_
    rw [← div_eq_mul_inv, div_le_one (pow_pos two_pos _)]
    exact pow_le_pow_right₀ one_le_two he
  refine small.trans ?_
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) (t.trans (pow_le_pow_right₀ one_le_two (by norm_num)))

/-- `2^n` for large `n`. Kept closed: `linarith` would compute the power. -/
noncomputable def bg (n : ℕ) : ℝ := 2 ^ n

lemma bg_pos (n : ℕ) : 0 < bg n := by unfold bg; positivity
lemma bg_nonneg (n : ℕ) : 0 ≤ bg n := (bg_pos n).le
lemma bg_add (a b : ℕ) : bg (a + b) = bg a * bg b := pow_add _ _ _
lemma bg_mono {a b : ℕ} (h : a ≤ b) : bg a ≤ bg b := pow_le_pow_right₀ one_le_two h
lemma one_le_bg (n : ℕ) : 1 ≤ bg n := one_le_pow₀ one_le_two
lemma bg_zpow (n : ℕ) : (2 : ℝ) ^ (n : ℤ) = bg n := zpow_natCast 2 n
lemma bg_one : bg 1 = 2 := by unfold bg; norm_num
lemma bg_two : bg 2 = 4 := by unfold bg; norm_num
lemma bg_ten : bg 10 = 1024 := by unfold bg; norm_num

attribute [local irreducible] bg

lemma pow_eta {e : ℕ} (he : e ≤ 540) : bg e * etaMin ≤ 1 / 10 ^ 150 := by
  unfold bg; exact pow_eta' he

lemma int_exact (M : ArithModel) (n : ℤ) (hn : |n| ≤ 2 ^ 53 - 1) :
    (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = n := by
  unfold lit
  rw [roundRNVal_eq_self M (isFloat64_int hn)]
  exact ⟨trivial, rfl⟩

lemma le_two_pow_of_rn (M : ArithModel) {x : ℝ} {e : ℤ} (he : -1074 ≤ e) (h0 : 0 ≤ x)
    (h : x ≤ (2 : ℝ) ^ e) : M.rn x ≤ (2 : ℝ) ^ e :=
  rn_le_of_le M (isFloat64Unbounded_zpow he) h

/-! ### The norms `N` -/

/-- A finite `N` comes from a finite sum, is between 0 and `2^512`, and is large enough for every `T` below the sum
of at most `100016` rounded additions. -/
lemma norm_facts (M : ArithModel) {S : Float64Val} (hS : NonNegOrInf S)
    (fin : (dual_norm_bounds.norm M S).IsFin) :
    S.IsFin ∧ 0 ≤ (dual_norm_bounds.norm M S).val ∧ (dual_norm_bounds.norm M S).val ≤ bg 512 ∧
    ∀ T : ℝ, 0 ≤ T → pw 100016 * T ≤ S.val →
      Real.sqrt (4 * Real.pi * (1 + 1 / 10 ^ 9) * T) ≤ (dual_norm_bounds.norm M S).val + 2 / 10 ^ 100 := by
  unfold dual_norm_bounds.norm at fin ⊢
  set fourpi := M.mul_rn (lit M 4) (lit M Real.pi) with hfp
  set cc := M.add_rn (lit M 1) (lit M (1 / 10 ^ 6)) with hcc
  set X1 := M.mul_rn fourpi S with hX1
  set X2 := M.mul_rn X1 cc with hX2
  have ul := u_le
  have un := u_nonneg
  have uu : u ≤ 1 / 100 := ul.trans (by norm_num)
  obtain ⟨f2, n2⟩ := sqrt_rn_isFin_args M fin
  have v := sqrt_rn_val M fin
  obtain ⟨f1, fc⟩ := mul_rn_isFin_args M f2
  obtain ⟨ffp, fS⟩ := mul_rn_isFin_args M f1
  have S0 : 0 ≤ S.val := hS.2 fS
  -- the factor 4 pi
  have pi3 := Real.pi_gt_three
  have pi4 := Real.pi_le_four
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have h := int_exact M 4 (by norm_num)
    push_cast at h
    exact h
  have pifit : |Real.pi| ≤ omegaMax := by
    rw [abs_of_nonneg Real.pi_pos.le]
    refine pi4.trans (le_trans ?_ (two_zpow_le_omegaMax (le_refl 2 |>.trans (by norm_num : (2 : ℤ) ≤ 1023))))
    norm_num
  obtain ⟨pf, pv⟩ := lit_val M pifit
  have plow := rn_ge_of_normal M (small_normal (x := Real.pi) (le_trans (by norm_num) pi3.le))
  rw [← pv] at plow
  have fpv : fourpi.val = M.rn (4 * (lit M Real.pi).val) := by
    rw [hfp, mul_rn_val M (hfp ▸ ffp), four.2]
  have p0 : 0 ≤ (lit M Real.pi).val := le_trans (mul_nonneg one_sub_u_nonneg Real.pi_pos.le) plow
  have fplow : (1 - u) * (1 - u) * (4 * Real.pi) ≤ fourpi.val := by
    have h1 := rn_ge_of_normal M (small_normal (x := 4 * (lit M Real.pi).val) (by
      have : 99 / 100 * 3 ≤ (lit M Real.pi).val :=
        le_trans (mul_le_mul (by linarith) pi3.le (by norm_num) one_sub_u_nonneg) plow
      exact le_trans (show (1 : ℝ) / 10 ^ 200 ≤ 1 by norm_num) (by linarith)))
    rw [← fpv] at h1
    refine le_trans ?_ h1
    have := mul_le_mul_of_nonneg_left plow (mul_nonneg one_sub_u_nonneg (by norm_num : (0 : ℝ) ≤ 4))
    nlinarith
  have fp0 : 0 ≤ fourpi.val := le_trans (mul_nonneg (mul_nonneg one_sub_u_nonneg one_sub_u_nonneg)
    (by positivity)) fplow
  -- the factor 1 + 1e-6
  have one : lit M 1 = float64One := roundRNVal_eq_self M isFloat64_one
  have six : |(1 : ℝ) / 10 ^ 6| ≤ omegaMax := by
    rw [abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨ef, ev⟩ := lit_val M six
  have elow := rn_ge_of_normal M (small_normal (x := 1 / 10 ^ 6) (by norm_num))
  have ehigh := rn_le_of_normal M (small_normal (x := 1 / 10 ^ 6) (by norm_num))
  rw [← ev] at elow ehigh
  have e0 : 0 ≤ (lit M (1 / 10 ^ 6)).val := le_trans (mul_nonneg one_sub_u_nonneg (by norm_num)) elow
  have e1 : (lit M (1 / 10 ^ 6)).val ≤ 1 / 100 := ehigh.trans (by nlinarith)
  have ccv : cc.val = M.rn (1 + (lit M (1 / 10 ^ 6)).val) := by
    rw [hcc, add_rn_val M (hcc ▸ fc), one, val_float64One]
  have cn : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 + (lit M (1 / 10 ^ 6)).val :=
    small_normal (le_trans (by norm_num) (le_add_of_nonneg_right e0))
  have cclow : (1 - u) * (1 + (1 - u) * (1 / 10 ^ 6)) ≤ cc.val := by
    rw [ccv]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg) (rn_ge_of_normal M cn)
    linarith
  have cchigh : cc.val ≤ 2 := by
    rw [ccv]
    refine (rn_le_of_normal M cn).trans ?_
    have := mul_le_mul (show 1 + u ≤ 101 / 100 by linarith)
      (show 1 + (lit M (1 / 10 ^ 6)).val ≤ 101 / 100 by linarith) (by linarith) (by norm_num)
    exact this.trans (by norm_num)
  have cc0 : 0 ≤ cc.val := le_trans (mul_nonneg one_sub_u_nonneg
    (add_nonneg zero_le_one (mul_nonneg one_sub_u_nonneg (by norm_num)))) cclow
  -- the two products and the root
  have v1 : X1.val = M.rn (fourpi.val * S.val) := by rw [hX1, mul_rn_val M (hX1 ▸ f1)]
  have v2 : X2.val = M.rn (X1.val * cc.val) := by rw [hX2, mul_rn_val M (hX2 ▸ f2)]
  have l1 := rn_ge M (mul_nonneg fp0 S0)
  rw [← v1] at l1
  have x10 : 0 ≤ X1.val := v1 ▸ rn_nonneg M (mul_nonneg fp0 S0)
  have l2 := rn_ge M (mul_nonneg x10 cc0)
  rw [← v2] at l2
  set A := (1 - u) * (1 - u) * (fourpi.val * cc.val * S.val) with hA
  have eta := etaMin_nonneg
  have low2 : A - 2 * etaMin ≤ X2.val := by
    have h1 := mul_le_mul_of_nonneg_right l1 cc0
    have h2 := mul_le_mul_of_nonneg_left h1 one_sub_u_nonneg
    have h3 : (1 - u) * (etaMin / 2 * cc.val) ≤ etaMin := by
      have := mul_le_mul_of_nonneg_left cchigh (div_nonneg eta zero_le_two)
      have h4 := mul_le_of_le_one_left (mul_nonneg (div_nonneg eta zero_le_two) cc0) one_sub_u_le_one
      linarith
    have e : (1 - u) * (((1 - u) * (fourpi.val * S.val) - etaMin / 2) * cc.val) =
        A - (1 - u) * (etaMin / 2 * cc.val) := by rw [hA]; ring
    linarith
  have v3 : (M.sqrt_rn X2).val = M.rn (Real.sqrt X2.val) := v
  have l3 := rn_ge M (Real.sqrt_nonneg X2.val)
  rw [← v3] at l3
  have rootlow : Real.sqrt A - 1 / 10 ^ 100 ≤ Real.sqrt X2.val := by
    have h1 := sqrt_sub A (2 * etaMin) (by positivity)
    have h2 := Real.sqrt_le_sqrt low2
    have h3 : Real.sqrt (2 * etaMin) ≤ 1 / 10 ^ 100 := by
      rw [Real.sqrt_le_left (by positivity)]
      have e : 2 * etaMin = (2 : ℝ) ^ (-((1073 : ℕ) : ℤ)) := by
        rw [etaMin_eq, show (-((1073 : ℕ) : ℤ)) = 1 + (-1074 : ℤ) by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      rw [e]
      refine (two_neg_le (n := 1073) (by norm_num)).trans (le_of_eq ?_)
      rw [div_pow, one_pow, ← pow_mul]
    linarith
  refine ⟨fS, v3 ▸ rn_nonneg M (Real.sqrt_nonneg _), ?_, ?_⟩
  · have h : Real.sqrt X2.val ≤ (2 : ℝ) ^ (512 : ℤ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have h1 := (le_abs_self _).trans (abs_val_le_omegaMax f2)
      refine h1.trans (omegaMax_lt_two_zpow.le.trans_eq ?_)
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    rw [v3]
    exact (le_two_pow_of_rn M (by norm_num) (Real.sqrt_nonneg _) h).trans_eq (bg_zpow 512)
  · intro T T0 hT
    have key : 4 * Real.pi * (1 + 1 / 10 ^ 9) * T ≤ (1 - u) ^ 2 * A := by
      have factor : 1 + 1 / 10 ^ 9 ≤ pw 7 * pw 100016 * (1 + (1 - u) * (1 / 10 ^ 6)) := by
        have b' : 1 - 2 / 10 ^ 10 ≤ pw 100023 := by
          refine le_trans ?_ (pw_low 100023)
          push_cast
          have := mul_le_mul_of_nonneg_left ul (show (0 : ℝ) ≤ 100023 by norm_num)
          linarith
        have c : 1 + 9 / 10 ^ 7 ≤ 1 + (1 - u) * (1 / 10 ^ 6) := by linarith
        rw [← pw_add]
        refine le_trans ?_ (mul_le_mul b' c (by norm_num) (pw_nonneg _))
        norm_num
      have chain : (1 - u) ^ 7 * (1 + (1 - u) * (1 / 10 ^ 6)) * (4 * Real.pi) * S.val ≤ (1 - u) ^ 2 * A := by
        have h := mul_le_mul fplow cclow (mul_nonneg one_sub_u_nonneg
          (add_nonneg zero_le_one (mul_nonneg one_sub_u_nonneg (by norm_num)))) fp0
        have h' := mul_le_mul_of_nonneg_right h (mul_nonneg (pow_nonneg one_sub_u_nonneg 4) S0)
        have e1 : (1 - u) ^ 2 * A = fourpi.val * cc.val * ((1 - u) ^ 4 * S.val) := by rw [hA]; ring
        have e2 : (1 - u) ^ 7 * (1 + (1 - u) * (1 / 10 ^ 6)) * (4 * Real.pi) * S.val =
            (1 - u) * (1 - u) * (4 * Real.pi) * ((1 - u) * (1 + (1 - u) * (1 / 10 ^ 6))) *
              ((1 - u) ^ 4 * S.val) := by ring
        rw [e1, e2]; exact h'
      refine le_trans ?_ chain
      have c0 : (0 : ℝ) ≤ 1 + (1 - u) * (1 / 10 ^ 6) :=
        add_nonneg zero_le_one (mul_nonneg one_sub_u_nonneg (by norm_num))
      have s := mul_le_mul_of_nonneg_left hT
        (mul_nonneg (mul_nonneg (pow_nonneg one_sub_u_nonneg 7) c0) (show (0 : ℝ) ≤ 4 * Real.pi by positivity))
      refine le_trans ?_ s
      have f := mul_le_mul_of_nonneg_right factor (mul_nonneg (show (0 : ℝ) ≤ 4 * Real.pi by positivity) T0)
      rw [pw_eq 7] at f
      generalize pw 100016 = Z at f ⊢
      nlinarith [f]
    have h1 := Real.sqrt_le_sqrt key
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq one_sub_u_nonneg] at h1
    have h2 := mul_le_mul_of_nonneg_left rootlow one_sub_u_nonneg
    have h3 : (1 - u) * (1 / 10 ^ 100) ≤ 1 / 10 ^ 100 := mul_le_of_le_one_left (by norm_num) one_sub_u_le_one
    have h4 : etaMin / 2 ≤ 1 / 10 ^ 100 := by
      have := eta_tiny
      have : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 100 := by norm_num
      linarith [etaMin_nonneg]
    have e : (1 - u) * (Real.sqrt A - 1 / 10 ^ 100) = (1 - u) * Real.sqrt A - (1 - u) * (1 / 10 ^ 100) := by
      ring
    linarith only [h1, h2, h3, h4, e, l3]

/-! ### The first term -/

lemma w_facts (M : ArithModel) {w0 : ℝ} (hw : w0 = 39 / 50) :
    (lit M w0).IsFin ∧ (1 - u) * w0 ≤ (lit M w0).val ∧ (lit M w0).val ≤ (1 + u) * w0 ∧
      1 / 2 ≤ (lit M w0).val ∧ (lit M w0).val ≤ 1 := by
  have fit : |w0| ≤ omegaMax := by
    rw [hw, abs_of_nonneg (by norm_num)]; exact le_trans (by norm_num) one_le_omegaMax
  obtain ⟨f, v⟩ := lit_val M fit
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ w0 := small_normal (by rw [hw]; norm_num)
  have l := rn_ge_of_normal M n
  have h := rn_le_of_normal M n
  rw [← v] at l h
  have uu : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have un := u_nonneg
  refine ⟨f, l, h, le_trans ?_ l, h.trans ?_⟩ <;> rw [hw] <;> linarith

/-- The last three steps of `base`: the sum of the two squares, the root, and the product with `UP`. -/
lemma base_root (M : ArithModel) {t q : Float64Val} {x0 L w0 wv : ℝ} (w00 : 0 ≤ w0) (hw : 0 < w0)
    (wpos : 0 < wv) (whigh : wv ≤ (1 + u) * w0) (t0 : 0 ≤ t.val) (q0' : 0 ≤ q.val)
    (l7 : (1 - u) * x0 ^ 2 - etaMin / 2 ≤ t.val)
    (qlow : (1 - u) ^ 2 * (((1 - u) ^ 5 * L) ^ 2 / wv) - 1 / 10 ^ 150 ≤ q.val)
    (sf : (M.add_rn t q).IsFin) (rf : (M.sqrt_rn (M.add_rn t q)).IsFin)
    (fin : (M.mul_rn (M.sqrt_rn (M.add_rn t q)) (prepare.UP M)).IsFin) :
    0 ≤ (M.mul_rn (M.sqrt_rn (M.add_rn t q)) (prepare.UP M)).val ∧
    Real.sqrt (x0 ^ 2 + L ^ 2 / w0) - 1 / 10 ^ 60 ≤ (M.mul_rn (M.sqrt_rn (M.add_rn t q)) (prepare.UP M)).val := by
  have un := u_nonneg
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  have eta := etaMin_nonneg
  -- the sum and the root
  set s := M.add_rn t q with hs
  set r := M.sqrt_rn s with hr
  set a := (1 - u) ^ 5 * L with ha
  have l8 := one_sub_mul_le_add_rn M (show (M.add_rn t q).IsFin from sf) (add_nonneg t0 q0')
  rw [← hs] at l8
  set B := x0 ^ 2 + a ^ 2 / wv with hB
  have slow : (1 - u) ^ 3 * B - 2 / 10 ^ 150 ≤ s.val := by
    have h1 := l7
    have h2 : (1 - u) ^ 2 * x0 ^ 2 ≤ (1 - u) * x0 ^ 2 := by
      have : (1 - u) ^ 2 ≤ 1 - u := by
        rw [sq]; exact mul_le_of_le_one_left c0 c1
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h3 : (1 - u) ^ 2 * B - (etaMin / 2 + 1 / 10 ^ 150) ≤ t.val + q.val := by
      rw [hB, mul_add]; linarith
    have h4 := mul_le_mul_of_nonneg_left h3 c0
    have h5 : (1 - u) * (etaMin / 2 + 1 / 10 ^ 150) ≤ etaMin / 2 + 1 / 10 ^ 150 :=
      mul_le_of_le_one_left (add_nonneg (div_nonneg eta zero_le_two) (by norm_num)) c1
    have e : (1 - u) * ((1 - u) ^ 2 * B - (etaMin / 2 + 1 / 10 ^ 150)) =
        (1 - u) ^ 3 * B - (1 - u) * (etaMin / 2 + 1 / 10 ^ 150) := by ring
    have h6 : etaMin / 2 ≤ 1 / 10 ^ 150 := by
      have : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 150 := by norm_num
      linarith [eta_tiny]
    have two : (2 : ℝ) / 10 ^ 150 = 1 / 10 ^ 150 + 1 / 10 ^ 150 := by ring
    linarith
  have vr : r.val = M.rn (Real.sqrt s.val) := by rw [hr, sqrt_rn_val M (show (M.sqrt_rn s).IsFin from rf)]
  have l9 := rn_ge M (Real.sqrt_nonneg s.val)
  rw [← vr] at l9
  have r0 : 0 ≤ r.val := vr ▸ rn_nonneg M (Real.sqrt_nonneg _)
  set K := Real.sqrt (x0 ^ 2 + L ^ 2 / w0) with hK
  have K0 : 0 ≤ K := Real.sqrt_nonneg _
  have wp0 : 0 < w0 := hw
  have BK : (1 - u) ^ 11 * K ^ 2 ≤ B := by
    have e1 : K ^ 2 = x0 ^ 2 + L ^ 2 / w0 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) w00))
    have h1 : (1 - u) ^ 11 * x0 ^ 2 ≤ x0 ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ c0 c1)
    have h2 : (1 - u) ^ 11 * (L ^ 2 / w0) ≤ a ^ 2 / wv := by
      have inv : (1 - u) / w0 ≤ 1 / wv := by
        rw [div_le_div_iff₀ wp0 wpos, one_mul]
        have h3 := mul_le_mul_of_nonneg_left whigh c0
        have h4 : (1 - u) * ((1 + u) * w0) ≤ w0 := by
          have : (1 - u) * (1 + u) ≤ 1 := by nlinarith [sq_nonneg u]
          rw [← mul_assoc]; exact mul_le_of_le_one_left w00 this
        linarith
      have h5 := mul_le_mul_of_nonneg_left inv (sq_nonneg a)
      have e2 : a ^ 2 * (1 / wv) = a ^ 2 / wv := by ring
      have e3 : a ^ 2 * ((1 - u) / w0) = (1 - u) ^ 11 * (L ^ 2 / w0) := by rw [ha]; ring
      linarith
    rw [e1, hB, mul_add]
    linarith
  have rootlow : (1 - u) ^ 7 * K - 1 / 10 ^ 70 ≤ Real.sqrt s.val := by
    have h1 := sqrt_sub ((1 - u) ^ 3 * B) (2 / 10 ^ 150) (by norm_num)
    have h2 := Real.sqrt_le_sqrt slow
    have h3 : (1 - u) ^ 7 * K ≤ Real.sqrt ((1 - u) ^ 3 * B) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h4 := mul_le_mul_of_nonneg_left BK (pow_nonneg c0 3)
      have e : ((1 - u) ^ 7 * K) ^ 2 = (1 - u) ^ 3 * ((1 - u) ^ 11 * K ^ 2) := by ring
      linarith
    have h5 : Real.sqrt (2 / 10 ^ 150) ≤ 1 / 10 ^ 70 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have v10 : (M.mul_rn r (prepare.UP M)).val = M.rn (r.val * (prepare.UP M).val) := mul_rn_val M fin
  obtain ⟨-, ulow, uhigh⟩ := up_facts M
  set U := (prepare.UP M).val with hU
  have U0 : 0 ≤ U := le_trans (by norm_num) ulow
  have l10 := rn_ge M (mul_nonneg r0 U0)
  rw [← v10] at l10
  refine ⟨v10 ▸ rn_nonneg M (mul_nonneg r0 U0), ?_⟩
  have rlow : (1 - u) ^ 8 * K - 2 / 10 ^ 70 ≤ r.val := by
    have h1 := mul_le_mul_of_nonneg_left rootlow c0
    have e : (1 - u) * ((1 - u) ^ 7 * K - 1 / 10 ^ 70) = (1 - u) ^ 8 * K - (1 - u) * (1 / 10 ^ 70) := by ring
    have h2 : (1 - u) * (1 / 10 ^ 70) ≤ 1 / 10 ^ 70 := mul_le_of_le_one_left (by norm_num) c1
    have h3 : etaMin / 2 ≤ 1 / 10 ^ 70 := by
      have : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 70 := by norm_num
      linarith [eta_tiny]
    have two : (2 : ℝ) / 10 ^ 70 = 1 / 10 ^ 70 + 1 / 10 ^ 70 := by ring
    linarith
  have cU : 1 ≤ (1 - u) ^ 9 * U := by
    have b : 1 - 1 / 10 ^ 14 ≤ (1 - u) ^ 9 := by
      refine le_trans ?_ (bernoulli_one_sub_u 9)
      push_cast
      have := u_le
      linarith
    refine le_trans ?_ (mul_le_mul b ulow (by norm_num) (pow_nonneg c0 _))
    norm_num
  have h1 := mul_le_mul_of_nonneg_right rlow (mul_nonneg c0 U0)
  have h2 : ((1 - u) ^ 8 * K - 2 / 10 ^ 70) * ((1 - u) * U) =
      (1 - u) ^ 9 * U * K - 2 / 10 ^ 70 * ((1 - u) * U) := by ring
  have h3 := le_mul_of_one_le_left K0 cU
  have h4 : (1 - u) * U ≤ 2 := (mul_le_of_le_one_left U0 c1).trans (uhigh.trans (by norm_num))
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 / 10 ^ 70 by norm_num)
  have h6 : etaMin / 2 ≤ 1 / 10 ^ 70 := by
    have : (1 : ℝ) / 10 ^ 200 ≤ 1 / 10 ^ 70 := by norm_num
    linarith [eta_tiny]
  have h7 : 2 / 10 ^ 70 * 2 + 1 / 10 ^ 70 ≤ (1 : ℝ) / 10 ^ 60 := by norm_num
  have e : (1 - u) * (r.val * U) = r.val * ((1 - u) * U) := by ring
  linarith

lemma spread_facts (M : ArithModel) {d : ℕ} (hd : d ≤ 1000) {x : Fin d → ℝ} (x0 : ∀ i, 0 ≤ x i)
    (fits : ∀ i, |M.rn (x i)| ≤ omegaMax) (total : ∑ i, x i ≤ 10 ^ 6)
    (normal : ∑ i, x i = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ ∑ i, x i) {s : Float64Val}
    (call : s ∈ python_sum fun i => lit M (x i)) (fin : (M.sqrt_rn s).IsFin) :
    0 ≤ (M.sqrt_rn s).val ∧ (1 - 1200 * u) * Real.sqrt (∑ i, x i) - etaMin / 2 ≤ (M.sqrt_rn s).val := by
  have un := u_nonneg
  have ul := u_le
  have c0 := one_sub_u_nonneg
  have eta := etaMin_nonneg
  obtain ⟨sf, s0⟩ := sqrt_rn_isFin_args M fin
  have v := sqrt_rn_val M fin
  obtain ⟨-, err⟩ := call.2 sf
  have terms : ∀ i, (lit M (x i)).val = M.rn (x i) :=
    fun i => roundRNVal_val M ((roundRNVal_isFin_iff M).2 (fits i))
  simp only [terms] at err
  set X := ∑ i, x i with hX
  set Y := ∑ i, M.rn (x i) with hY
  have X0 : 0 ≤ X := Finset.sum_nonneg fun i _ => x0 i
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => rn_nonneg M (x0 i)
  refine ⟨v ▸ rn_nonneg M (Real.sqrt_nonneg _), ?_⟩
  have l := rn_ge M (Real.sqrt_nonneg s.val)
  rw [← v] at l
  have ylow : (1 - u) * X - 500 * etaMin ≤ Y := by
    have h : ∑ i, ((1 - u) * x i - etaMin / 2) ≤ Y := Finset.sum_le_sum fun i _ => rn_ge M (x0 i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have d' : (d : ℝ) ≤ 1000 := by exact_mod_cast hd
    have := mul_le_mul_of_nonneg_right d' (div_nonneg eta zero_le_two)
    linarith
  have coef : u + (d : ℝ) ^ 2 * u ^ 2 ≤ 2 * u := by
    have d' : (d : ℝ) ≤ 1000 := by exact_mod_cast hd
    have d2 := pow_le_pow_left₀ (Nat.cast_nonneg d) d' 2
    have h : (d : ℝ) ^ 2 * u ≤ 1 :=
      (mul_le_mul d2 ul un (by norm_num)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_right h un
    nlinarith
  have slow : (1 - 2 * u) * Y ≤ s.val := by
    have h1 := (abs_le.1 err).1
    have h2 := mul_le_mul_of_nonneg_right coef Y0
    linarith
  have key : (1 - 1100 * u) * X ≤ s.val := by
    rcases normal with h | h
    · rw [h, mul_zero]; exact s0
    have small : 500 * etaMin ≤ 1000 * u * X := by
      have e : etaMin / 2 = u * (2 : ℝ) ^ (-1022 : ℤ) := etaMin_half_eq_u_mul
      generalize (2 : ℝ) ^ (-1022 : ℤ) = mn at h e
      have := mul_le_mul_of_nonneg_left h un
      linarith
    have y2 : (1 - 1001 * u) * X ≤ Y := by linarith
    have two : (0 : ℝ) ≤ 1 - 2 * u := by
      have : u ≤ 1 / 4 := ul.trans (by norm_num)
      linarith
    have h3 := mul_le_mul_of_nonneg_left y2 two
    refine le_trans (mul_le_mul_of_nonneg_right ?_ X0) (le_trans (le_of_eq (mul_assoc _ _ _)) (h3.trans slow))
    nlinarith [mul_nonneg un un]
  have a0 : (0 : ℝ) ≤ 1 - 1100 * u := by
    have := mul_le_mul_of_nonneg_left ul (show (0 : ℝ) ≤ 1100 by norm_num)
    linarith [show (1100 : ℝ) * (1 / 10 ^ 15) ≤ 1 by norm_num]
  have root : (1 - 1100 * u) * Real.sqrt X ≤ Real.sqrt s.val := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt X0]
    have h : (1 - 1100 * u) ^ 2 ≤ 1 - 1100 * u := by
      rw [sq]; exact mul_le_of_le_one_left a0 (by linarith)
    exact (mul_le_mul_of_nonneg_right h X0).trans key
  have h1 := mul_le_mul_of_nonneg_left root c0
  have h2 : (1 - 1200 * u) * Real.sqrt X ≤ (1 - u) * ((1 - 1100 * u) * Real.sqrt X) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    nlinarith [mul_nonneg un un]
  linarith

lemma shift_facts (M : ArithModel) {d : ℕ} (hd : d ≤ 1000) {x : Fin d → ℝ}
    (fits : ∀ i, |M.rn (x i)| ≤ omegaMax) {t : Float64Val}
    (call : t ∈ python_sum fun i => (lit M (x i)).abs) (fin : (M.div_rn t float64Two).IsFin) :
    0 ≤ (M.div_rn t float64Two).val ∧
      (1 - 5 * u) * ((∑ i, |x i|) / 2) - 600 * etaMin ≤ (M.div_rn t float64Two).val := by
  have un := u_nonneg
  have ul := u_le
  have c0 := one_sub_u_nonneg
  have eta := etaMin_nonneg
  have tf : t.IsFin := div_rn_isFin_left M fin
  have v : (M.div_rn t float64Two).val = M.rn (t.val / 2) := by
    rw [div_rn_val M tf isFin_float64Two fin, val_float64Two]
  obtain ⟨-, err⟩ := call.2 tf
  have terms : ∀ i, ((lit M (x i)).abs).val = M.rn |x i| := fun i => by
    rw [val_abs, rn_abs]
    exact congrArg abs (roundRNVal_val M ((roundRNVal_isFin_iff M).2 (fits i)))
  simp only [terms] at err
  set X := ∑ i, |x i| with hX
  set Y := ∑ i, M.rn |x i| with hY
  have X0 : 0 ≤ X := Finset.sum_nonneg fun i _ => abs_nonneg _
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => rn_nonneg M (abs_nonneg _)
  have d' : (d : ℝ) ≤ 1000 := by exact_mod_cast hd
  have ylow : (1 - u) * X - 500 * etaMin ≤ Y := by
    have h : ∑ i, ((1 - u) * |x i| - etaMin / 2) ≤ Y := Finset.sum_le_sum fun i _ => rn_ge M (abs_nonneg _)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have := mul_le_mul_of_nonneg_right d' (div_nonneg eta zero_le_two)
    linarith
  have coef : u + (d : ℝ) ^ 2 * u ^ 2 ≤ 2 * u := by
    have d2 := pow_le_pow_left₀ (Nat.cast_nonneg d) d' 2
    have h : (d : ℝ) ^ 2 * u ≤ 1 := (mul_le_mul d2 ul un (by norm_num)).trans (by norm_num)
    have := mul_le_mul_of_nonneg_right h un
    nlinarith
  have two : (0 : ℝ) ≤ 1 - 2 * u := by
    have : u ≤ 1 / 4 := ul.trans (by norm_num)
    linarith
  have tlow : (1 - 2 * u) * Y ≤ t.val := by
    have h1 := (abs_le.1 err).1
    have h2 := mul_le_mul_of_nonneg_right coef Y0
    linarith
  have t0 : 0 ≤ t.val := (mul_nonneg two Y0).trans tlow
  refine ⟨v ▸ rn_nonneg M (div_nonneg t0 zero_le_two), ?_⟩
  have l := rn_ge M (div_nonneg t0 zero_le_two)
  rw [← v] at l
  have h1 := mul_le_mul_of_nonneg_left ylow two
  have h2 : (1 - 4 * u) * X - 500 * etaMin ≤ (1 - 2 * u) * ((1 - u) * X - 500 * etaMin) := by
    have e : (1 - 2 * u) * ((1 - u) * X - 500 * etaMin) =
        (1 - 3 * u) * X + 2 * u ^ 2 * X - 500 * etaMin + 1000 * (u * etaMin) := by ring
    have p1 := mul_nonneg (sq_nonneg u) X0
    have p2 := mul_nonneg un eta
    have p3 := mul_nonneg un X0
    linarith
  have h3 : (1 - 5 * u) * (X / 2) ≤ (1 - u) * (((1 - 4 * u) * X) / 2) := by
    have e : (1 - u) * (((1 - 4 * u) * X) / 2) = (1 - 5 * u) * (X / 2) + 2 * u ^ 2 * X := by ring
    have p1 := mul_nonneg (sq_nonneg u) X0
    linarith
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h2.trans (h1.trans tlow)) zero_le_two) c0
  have e : (1 - u) * (((1 - 4 * u) * X - 500 * etaMin) / 2) =
      (1 - u) * (((1 - 4 * u) * X) / 2) - (1 - u) * (250 * etaMin) := by ring
  have h5 : (1 - u) * (250 * etaMin) ≤ 250 * etaMin :=
    mul_le_of_le_one_left (by positivity) one_sub_u_le_one
  linarith

end adjoint.adjoint_defect.dnb
