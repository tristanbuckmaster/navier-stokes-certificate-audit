import Audit.Common.FunctionCheck.Rows

/-!
# The rows of the complex exponential, of the complex sine and cosine, and of the complex root

`row_cexp` and `row_csin` join Theorems E and SC by products of pairs. `row_csqrt` goes from `y²` near `c` and the test of
the side to `y` near the principal root. The propositions are those of `Kernel.lean`.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

variable {M : ArithModel}

/-! ### Points of the plane -/

lemma norm_up (x y : ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖(⟨x * s, y * s⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ * s := by
  have e : (⟨x * s, y * s⟩ : ℂ) = ⟨x, y⟩ * (s : ℂ) := Complex.ext (by simp) (by simp)
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs]

lemma norm_le_parts (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := Complex.norm_le_abs_re_add_abs_im ⟨x, y⟩

/-- The product of two pairs that are near two numbers of moderate size. -/
lemma prod_near {A B : Pr} {a b : ℝ} (oA : A.Ok) (oB : B.Ok) (ea : |A.val - a| ≤ (2 : ℝ) ^ (-88 : ℤ))
    (eb : |B.val - b| ≤ (2 : ℝ) ^ (-88 : ℤ)) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    (pmul M A B).Ok ∧ |(pmul M A B).val - a * b| ≤ (2 : ℝ) ^ (-84 : ℤ) := by
  have e88 : (2 : ℝ) ^ (-88 : ℤ) ≤ 1 := by norm_num
  have us := u_small
  have A3 : |A.val| ≤ 3 := by have := tri_diff A.val a; zlin
  have B3 : |B.val| ≤ 3 := by have := tri_diff B.val b; zlin
  have hh : ∀ p : Pr, p.Ok → |p.val| ≤ 3 → |p.h.val| ≤ 6 := by
    intro p ok h
    have h1 := h_le ok.small
    have := mul_le_mul (show 1 + 2 * u ≤ 2 by zlin) h (abs_nonneg _) (by norm_num)
    zlin
  have b36 : (36 : ℝ) ≤ big := by
    have := le2 (show (6 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num] at this
    exact le_trans (by norm_num) this
  have s : |A.h.val * B.h.val| ≤ big := by
    rw [abs_mul]
    have := mul_le_mul (hh A oA A3) (hh B oB B3) (abs_nonneg _) (by norm_num)
    zlin
  obtain ⟨ok, err⟩ := pmul_ok (M := M) oA oB s
  refine ⟨ok, ?_⟩
  have h1 := abs_sub_le (pmul M A B).val (A.val * B.val) (a * b)
  have h2 : |A.val * B.val - a * b| ≤ 5 * (2 : ℝ) ^ (-88 : ℤ) := by
    rw [show A.val * B.val - a * b = (A.val - a) * B.val + a * (B.val - b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul ea B3 (abs_nonneg _) (pos2 _).le
    have := mul_le_mul ha eb (abs_nonneg _) (by norm_num)
    zlin
  have h3 : |A.val * B.val| ≤ 9 := by
    rw [abs_mul]
    have := mul_le_mul A3 B3 (abs_nonneg _) (by norm_num)
    zlin
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * u ^ 2 by positivity)
  have h5 := eta_tiny
  have h6 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := le2 (by norm_num)
  have h7 : 8 * u ^ 2 * 9 + 2 * (2 : ℝ) ^ (-90 : ℤ) + 5 * (2 : ℝ) ^ (-88 : ℤ) ≤ (2 : ℝ) ^ (-84 : ℤ) := by
    unfold u; norm_num
  zlin

/-- The first number of a pair near a positive number of moderate size. -/
lemma h_near {R : Pr} {T : ℝ} (ok : R.Ok) (e : |R.val - T| ≤ (2 : ℝ) ^ (-88 : ℤ)) (lo : 3 / 10 ≤ T) :
    0 < R.h.val ∧ R.h.val ≤ T * (1 + 3 * u) := by
  have us := u_small
  have u0 := u_nonneg
  have e88 : (2 : ℝ) ^ (-88 : ℤ) ≤ u * (1 / 100) := by unfold u; norm_num
  obtain ⟨b1, b2⟩ := abs_le.1 e
  have h1 := (abs_le.1 (h_sub_val ok.small)).1
  have h2 := u_umul (abs_nonneg R.h.val)
  have pos : 0 < R.h.val := by
    by_contra c
    push Not at c
    rw [abs_of_nonpos c] at h1 h2
    zlin
  refine ⟨pos, ?_⟩
  have h3 := h_le ok.small
  rw [abs_of_pos pos, abs_of_pos (by zlin : 0 < R.val)] at h3
  have h4 := mul_le_mul_of_nonneg_left (show R.val ≤ T + u * (1 / 100) by zlin) (show 0 ≤ 1 + 2 * u by zlin)
  have h5 := mul_le_mul_of_nonneg_left lo u0
  have h6 := mul_le_mul_of_nonneg_left us u0
  zlin

/-- `fc_left` against the scaled value of the card: the distance to a true number `t`. -/
lemma plane_dist {R0 R1 : Pr} {Y : ComplexF} {k : ℤ} {t : ℂ} (hk : |k| ≤ 1077) (o0 : R0.Ok) (o1 : R1.Ok)
    (e0 : |R0.val - t.re * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (e1 : |R1.val - t.im * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (hp : |t.re * (2 : ℝ) ^ (-k)| ≤ 4) (hq : |t.im * (2 : ℝ) ^ (-k)| ≤ 4)
    (h : (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))).IsFin) :
    0 ≤ (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))).val ∧
      ‖Y.val - t‖ * (2 : ℝ) ^ (-k) ≤ (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))).val
        * (1 + (2 : ℝ) ^ (-44 : ℤ)) + (2 : ℝ) ^ (-80 : ℤ) := by
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  obtain ⟨-, -, f0, f1, l0, d⟩ := left_spec o0.small o1.small h
  refine ⟨l0, ?_⟩
  have y0 := (ldexp_fin (M := M) (y := Y.1) (n := -k) (by omega) (by omega) f0).2.2
  have y1 := (ldexp_fin (M := M) (y := Y.2) (n := -k) (by omega) (by omega) f1).2.2
  set l := (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))).val
  set w0 := (fc_ldexp M Y.1 (-k)).val
  set w1 := (fc_ldexp M Y.2 (-k)).val
  set p := t.re * (2 : ℝ) ^ (-k) with hp'
  set q := t.im * (2 : ℝ) ^ (-k) with hq'
  have n : ‖Y.val - t‖ * (2 : ℝ) ^ (-k)
      = ‖(⟨Y.1.val * (2 : ℝ) ^ (-k) - p, Y.2.val * (2 : ℝ) ^ (-k) - q⟩ : ℂ)‖ := by
    rw [hp', hq', ← sub_mul, ← sub_mul, norm_up _ _ (pos2 _).le]
    rfl
  rw [n]
  have split : (⟨Y.1.val * (2 : ℝ) ^ (-k) - p, Y.2.val * (2 : ℝ) ^ (-k) - q⟩ : ℂ)
      = -⟨R0.val - w0, R1.val - w1⟩
        + ⟨(R0.val - p) - (w0 - Y.1.val * (2 : ℝ) ^ (-k)), (R1.val - q) - (w1 - Y.2.val * (2 : ℝ) ^ (-k))⟩ := by
    apply Complex.ext <;> simp <;> ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have h1 := norm_le_parts ((R0.val - p) - (w0 - Y.1.val * (2 : ℝ) ^ (-k)))
    ((R1.val - q) - (w1 - Y.2.val * (2 : ℝ) ^ (-k)))
  have h2 := tri_sub (R0.val - p) (w0 - Y.1.val * (2 : ℝ) ^ (-k))
  have h3 := tri_sub (R1.val - q) (w1 - Y.2.val * (2 : ℝ) ^ (-k))
  have e84 : (2 : ℝ) ^ (-84 : ℤ) ≤ 1 := by norm_num
  have a0 := tri_diff R0.val p
  have a1 := tri_diff R1.val q
  have h4 := mul_le_mul_of_nonneg_left (show |R0.val| + |R1.val| ≤ 10 by zlin) (pos2 (-100)).le
  have h5 := eta_tiny
  have h6 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := le2 (by norm_num)
  have h7 : (2 : ℝ) ^ (-497 : ℤ) ≤ (2 : ℝ) ^ (-90 : ℤ) := le2 (by norm_num)
  have h8 : 3 * (2 : ℝ) ^ (-90 : ℤ) + (2 : ℝ) ^ (-100 : ℤ) * 10 + 2 * (2 : ℝ) ^ (-84 : ℤ) ≤ (2 : ℝ) ^ (-80 : ℤ) := by
    norm_num
  zlin

/-- Claim (V) for a value in the plane, measured against `T`. -/
lemma plane_claim {R0 R1 : Pr} {Y : ComplexF} {k : ℤ} {t : ℂ} {D lim : Float64Val} {T : ℝ} (hl : Lim lim)
    (hk : |k| ≤ 1077) (o0 : R0.Ok) (o1 : R1.Ok)
    (e0 : |R0.val - t.re * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (e1 : |R1.val - t.im * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (hp : |t.re * (2 : ℝ) ^ (-k)| ≤ 4) (hq : |t.im * (2 : ℝ) ^ (-k)| ≤ 4)
    (fD : D.IsFin) (D0 : 0 < D.val) (DT : D.val ≤ T * (2 : ℝ) ^ (-k) * (1 + 3 * u)) (T0 : 3 / 10 ≤ T * (2 : ℝ) ^ (-k))
    (h : (judge (M.div_rn (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))) D) lim).code = .pass) :
    Claim (judge (M.div_rn (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))) D) lim).v lim
      ‖Y.val - t‖ T := by
  obtain ⟨fl, ev, fv, v0, vl, l0, lb⟩ := vq hl (show NonNegOrInf (fc_left M R0 R1 _ _) from nni_sqrt _) fD D0 h
  rw [ev]
  obtain ⟨-, d⟩ := plane_dist (M := M) hk o0 o1 e0 e1 hp hq fl
  set L := fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))
  set v := M.div_rn L D
  have u0 := u_nonneg
  have η0 := etaMin_pos
  set τ := T * (2 : ℝ) ^ (-k) with hτ
  have T1 : 0 ≤ T := by
    by_contra c
    push Not at c
    have := mul_neg_of_neg_of_pos c (pos2 (-k))
    zlin
  have key : ‖Y.val - t‖ * (2 : ℝ) ^ (-k) ≤ (v.val * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-70 : ℤ)) * τ := by
    have c1 : (1 + 2 * u) * (1 + 3 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) := by unfold u; norm_num
    have w0 : 0 ≤ (v.val + etaMin) * (1 + 2 * u) := mul_nonneg (by zlin) (by zlin)
    have h1 := lb.trans (mul_le_mul_of_nonneg_left DT w0)
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + (2 : ℝ) ^ (-44 : ℤ) by zlin [pos2 (-44)])
    have h3 : 0 ≤ (v.val + etaMin) * τ := mul_nonneg (by zlin) (by zlin)
    have h4 := mul_le_mul_of_nonneg_left c1 h3
    have h5 : (2 : ℝ) ^ (-80 : ℤ) + 2 * (2 : ℝ) ^ (-90 : ℤ) * (3 / 10) ≤ (2 : ℝ) ^ (-70 : ℤ) * (3 / 10) := by norm_num
    have h6 : etaMin * (1 + (2 : ℝ) ^ (-40 : ℤ)) ≤ 2 * (2 : ℝ) ^ (-90 : ℤ) := by
      have a1 : etaMin ≤ (2 : ℝ) ^ (-90 : ℤ) := eta_tiny.trans (le2 (by norm_num))
      have := mul_le_mul a1 (show 1 + (2 : ℝ) ^ (-40 : ℤ) ≤ 2 by norm_num) (by positivity) (pos2 _).le
      zlin
    have h7 : (2 : ℝ) ^ (-80 : ℤ) ≤ ((2 : ℝ) ^ (-70 : ℤ) - 2 * (2 : ℝ) ^ (-90 : ℤ)) * τ := by
      have a1 : 0 ≤ (2 : ℝ) ^ (-70 : ℤ) - 2 * (2 : ℝ) ^ (-90 : ℤ) := by norm_num
      have := mul_le_mul_of_nonneg_left T0 a1
      zlin
    have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ τ by zlin)
    refine d.trans ((add_le_add h2 h7).trans ?_)
    have h9 : (v.val + etaMin) * (1 + 2 * u) * (τ * (1 + 3 * u)) * (1 + (2 : ℝ) ^ (-44 : ℤ))
        = (v.val + etaMin) * τ * ((1 + 2 * u) * (1 + 3 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ))) := by ring
    rw [h9]
    zlin
  have fin : ‖Y.val - t‖ ≤ (v.val * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-70 : ℤ)) * T := by
    refine le_of_mul_le_mul_right ?_ (pos2 (-k))
    rw [mul_assoc]; exact key
  exact mkClaim fv v0 vl fin T1 (le2 (by norm_num)) (le2 (by norm_num))

/-- A part that the kernel finds beyond the doubles. -/
lemma plane_huge {R : Pr} {k : ℤ} {x T : ℝ} (hk : |k| ≤ 1077) (ok : R.Ok)
    (e : |R.val - x * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ)) (hx : |x * (2 : ℝ) ^ (-k)| ≤ 4)
    (T0 : 3 / 10 ≤ T * (2 : ℝ) ^ (-k)) (h : above M R.h.abs k) : Huge (|x| + (2 : ℝ) ^ (-64 : ℤ) * T) := by
  have us := u_small
  have e84 : (2 : ℝ) ^ (-84 : ℤ) ≤ 1 := by norm_num
  have h1 := h_le ok.small
  have h2 := tri_diff R.val (x * (2 : ℝ) ^ (-k))
  have h3 : |R.h.val| ≤ 10 := by
    have := mul_le_mul (show 1 + 2 * u ≤ 2 by zlin) (show |R.val| ≤ 5 by zlin) (abs_nonneg _) (by norm_num)
    zlin
  have H := above_huge h (isFin_abs_iff.2 ok.fh) (by rw [val_abs]; exact abs_nonneg _) (by rw [val_abs]; zlin)
    (le_trans (le_abs_self k) (hk.trans (by norm_num)))
  rw [val_abs] at H
  refine huge_from (w := |x * (2 : ℝ) ^ (-k)| + (2 : ℝ) ^ (-64 : ℤ) * (T * (2 : ℝ) ^ (-k))) (k := k) H ?_ ?_
  · set X := |x * (2 : ℝ) ^ (-k)|
    have X0 : 0 ≤ X := abs_nonneg _
    have h4 := mul_le_mul_of_nonneg_left (show |R.val| ≤ X + (2 : ℝ) ^ (-84 : ℤ) by zlin)
      (show 0 ≤ 1 + 2 * u by have := u_nonneg; zlin)
    have h5 := mul_le_mul_of_nonneg_left T0 (pos2 (-64)).le
    have c1 : 1 + 2 * u ≤ 1 + (2 : ℝ) ^ (-45 : ℤ) := by unfold u; norm_num
    have c2 : (1 + 2 * u) * (2 : ℝ) ^ (-84 : ℤ) ≤ (2 : ℝ) ^ (-64 : ℤ) * (3 / 10) := by unfold u; norm_num
    have h6 := mul_le_mul_of_nonneg_left c1 X0
    have h7 : 0 ≤ (2 : ℝ) ^ (-64 : ℤ) * (T * (2 : ℝ) ^ (-k)) * (2 : ℝ) ^ (-45 : ℤ) :=
      mul_nonneg (mul_nonneg (pos2 _).le (by zlin)) (pos2 _).le
    zlin
  · have one : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k = 1 := by rw [mul2, neg_add_cancel, zpow_zero]
    rw [abs_mul, abs2]
    linear_combination (-(|x| + (2 : ℝ) ^ (-64 : ℤ) * T)) * one

/-- Theorem SC with one absolute bound. -/
lemma SC_near (hS : TheoremSC M) {x : Float64Val} (fx : x.IsFin) (s : |x.val| ≤ 2 ^ 20) {S C : Pr}
    (e : fc_SC M x = some (S, C)) : S.Ok ∧ C.Ok ∧ |S.val - Real.sin x.val| ≤ (2 : ℝ) ^ (-88 : ℤ) ∧
      |C.val - Real.cos x.val| ≤ (2 : ℝ) ^ (-88 : ℤ) := by
  obtain ⟨sok, cok, es, ec, -⟩ := hS x fx s S C e
  have h : (2 : ℝ) ^ (-100 : ℤ) + (2 : ℝ) ^ (-130 : ℤ) ≤ (2 : ℝ) ^ (-88 : ℤ) := by norm_num
  have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x.val) (pos2 (-100)).le
  have h2 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x.val) (pos2 (-100)).le
  exact ⟨sok, cok, by zlin, by zlin⟩

/-! ### The complex exponential -/

lemma sin_or_cos (x : ℝ) : 1 / 2 ≤ |Real.cos x| ∨ 1 / 2 ≤ |Real.sin x| := by
  by_contra c
  push Not at c
  have h := Real.sin_sq_add_cos_sq x
  have h1 := mul_lt_mul'' c.1 c.1 (abs_nonneg _) (abs_nonneg _)
  have h2 := mul_lt_mul'' c.2 c.2 (abs_nonneg _) (abs_nonneg _)
  rw [abs_mul_abs_self] at h1 h2
  linarith

theorem row_cexp (hE : TheoremE M) (hS : TheoremSC M) : RowCexp M := by
  intro a Y lim hl
  have L746 := lit_n M 746 746 (by norm_num) (by norm_num)
  have L746' := lit_n M (-746) (-746) (by norm_num) (by norm_num)
  have tre : (Complex.exp a.val).re = Real.exp a.1.val * Real.cos a.2.val := Complex.exp_re _
  have tim : (Complex.exp a.val).im = Real.exp a.1.val * Real.sin a.2.val := Complex.exp_im _
  have tn : ‖Complex.exp a.val‖ = Real.exp a.1.val := Complex.norm_exp _
  unfold o_cexp
  by_cases c1 : ¬ a.IsFin
  · simp only [if_pos c1]
    refine ⟨fun h => ?_, fun _ fa => absurd fa c1⟩
    split_ifs at h <;> first | exact absurd h accept_not_pass | cases h
  simp only [if_neg c1]
  push Not at c1
  obtain ⟨f1, f2⟩ := c1
  by_cases c2 : (lit M 1048576).lt a.2.abs ∨ a.1.lt (lit M (-746))
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  rw [not_or] at c2
  obtain ⟨c2, c3⟩ := c2
  have s := small20 f2 c2
  rw [lt_fin f1 L746'.1, L746'.2] at c3
  by_cases c4 : (lit M 746).lt a.1
  · simp only [if_pos c4]
    refine ⟨fun h => absurd h accept_not_pass, fun h _ => ⟨accept_nf h, ?_⟩⟩
    rw [lt_fin L746.1 f1, L746.2] at c4
    have h1 := huge_exp (a := a.1.val) (by zlin)
    have h2 : (2 : ℝ) ^ (1025 : ℤ) = 2 * (2 : ℝ) ^ (1024 : ℤ) := by
      rw [show (1025 : ℤ) = 1 + 1024 by norm_num, ← mul2, zpow_one]
    have E0 := Real.exp_pos a.1.val
    have h3 := mul_pos (pos2 (-64)) E0
    unfold HugePart
    rw [tn, tre, tim, abs_mul, abs_mul, abs_of_pos E0]
    rcases sin_or_cos a.2.val with c | c
    · left
      have := mul_le_mul_of_nonneg_left c E0.le
      exact huge_le (by zlin)
    · right
      have := mul_le_mul_of_nonneg_left c E0.le
      exact huge_le (by zlin)
  simp only [if_neg c4]
  rw [lt_fin L746.1 f1, L746.2] at c4
  have F := E_facts hE (Pr.ok_of f1) (show |a.1.val| ≤ 746 by rw [abs_le]; constructor <;> zlin)
  rw [Pr.val_of] at F
  obtain ⟨Pok, hk, Pe, lo, hi⟩ := F
  cases e : fc_SC M a.2 with
  | none => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | some p =>
    obtain ⟨S, C⟩ := p
    dsimp only
    obtain ⟨sok, cok, es, ec⟩ := SC_near hS f2 s e
    set k := (fc_E M (Pr.of a.1)).1
    set P := onePlus M (fc_E M (Pr.of a.1)).2
    set T := Real.exp a.1.val * (2 : ℝ) ^ (-k) with hT
    have Pe' : |P.val - T| ≤ (2 : ℝ) ^ (-88 : ℤ) := Pe.trans (le2 (by norm_num))
    have aT : |T| ≤ 2 := by rw [abs_of_pos (by zlin)]; zlin
    have c1' := Real.abs_cos_le_one a.2.val
    have s1' := Real.abs_sin_le_one a.2.val
    obtain ⟨o0, e0⟩ := prod_near (M := M) Pok cok Pe' ec aT (by zlin)
    obtain ⟨o1, e1⟩ := prod_near (M := M) Pok sok Pe' es aT (by zlin)
    have re' : T * Real.cos a.2.val = (Complex.exp a.val).re * (2 : ℝ) ^ (-k) := by rw [tre, hT]; ring
    have im' : T * Real.sin a.2.val = (Complex.exp a.val).im * (2 : ℝ) ^ (-k) := by rw [tim, hT]; ring
    have hp : |T * Real.cos a.2.val| ≤ 4 := by
      rw [abs_mul]; have := mul_le_mul aT c1' (abs_nonneg _) (by norm_num); zlin
    have hq : |T * Real.sin a.2.val| ≤ 4 := by
      rw [abs_mul]; have := mul_le_mul aT s1' (abs_nonneg _) (by norm_num); zlin
    rw [re'] at e0 hp
    rw [im'] at e1 hq
    by_cases c5 : ¬ Y.IsFin
    · simp only [if_pos c5]
      refine ⟨fun h => absurd h accept_not_pass, fun h _ => ⟨c5, ?_⟩⟩
      unfold HugePart
      rw [tn]
      rcases accept_nf h with h | h
      · exact Or.inl (plane_huge hk o0 e0 hp (by zlin) h)
      · exact Or.inr (plane_huge hk o1 e1 hq (by zlin) h)
    simp only [if_neg c5]
    push Not at c5
    refine ⟨fun h => ⟨⟨f1, f2⟩, c5, ?_⟩, fun h => absurd h judge_not_nf⟩
    obtain ⟨D0, DT⟩ := h_near Pok Pe' (by zlin)
    rw [tn]
    exact plane_claim hl hk o0 o1 e0 e1 hp hq Pok.fh D0 DT (by zlin) h

/-! ### The complex sine and cosine -/

/-- `size_of` does not overflow for numbers of moderate size. -/
lemma size_ok {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (ha : |a.val| ≤ 16) (hb : |b.val| ≤ 16) :
    (size_of M a b).IsFin := by
  have us := u_small
  have η1 := eta_le_one
  have sq : ∀ c : Float64Val, c.IsFin → |c.val| ≤ 16 →
      (M.mul_rn c c).IsFin ∧ 0 ≤ (M.mul_rn c c).val ∧ (M.mul_rn c c).val ≤ 300 := by
    intro c fc hc
    have h1 := mul_le_mul hc hc (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h1
    have h0 := mul_self_nonneg c.val
    have f : (M.mul_rn c c).IsFin :=
      mul_fin fc fc (by rw [abs_of_nonneg h0]; exact h1.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))
    have e := mul_rn_abs_err M f
    rw [abs_of_nonneg h0] at e
    have h2 := u_umul h0
    refine ⟨f, by rw [mul_rn_val M f]; exact rn_nonneg M h0, ?_⟩
    have := (abs_le.1 e).2
    zlin
  obtain ⟨fA, A0, A1⟩ := sq a fa ha
  obtain ⟨fB, B0, B1⟩ := sq b fb hb
  unfold size_of
  set A := M.mul_rn a a
  set B := M.mul_rn b b
  have s0 : 0 ≤ A.val + B.val := by zlin
  have fs : (M.add_rn A B).IsFin :=
    add_fin fA fB (by
      rw [abs_of_nonneg s0]
      exact le_trans (show A.val + B.val ≤ 10 ^ 100 by zlin [show (600 : ℝ) ≤ 10 ^ 100 by norm_num])
        ten_pow_100_le_omegaMax)
  have es := (abs_le.1 (add_rn_rel_err M fs)).2
  rw [abs_of_nonneg s0] at es
  have h3 := u_umul s0
  have t0 : 0 ≤ (M.add_rn A B).val := by rw [add_rn_val M fs]; exact rn_nonneg M s0
  rw [sqrt_rn_finite M fs t0, roundRNVal_isFin_iff]
  refine abs_rn_le_omegaMax M ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have : Real.sqrt (M.add_rn A B).val ≤ 30 := Real.sqrt_le_iff.2 ⟨by norm_num, by zlin⟩
  exact this.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax)

/-- `ref_sinh` is near `sinh x 2^-k`. -/
lemma sinh_facts (hE : TheoremE M) {x : Float64Val} (hx : x.IsFin) (s : |x.val| ≤ 746) :
    (ref_sinh M x).Ok ∧
      |(ref_sinh M x).val - Real.sinh x.val * (2 : ℝ) ^ (-(ref_cosh M x).1)| ≤ (2 : ℝ) ^ (-88 : ℤ) := by
  obtain ⟨cok, -, ce, clo, chi⟩ := cosh_facts hE hx s
  have fa : x.abs.IsFin := isFin_abs_iff.2 hx
  have va : x.abs.val = |x.val| := val_abs x
  have o2 : (Pr.of x.abs.neg).Ok := Pr.ok_of (isFin_neg_iff.2 fa)
  have h1 : |(Pr.of x.abs).h.val| ≤ 746 := by
    change |x.abs.val| ≤ 746
    rw [va, abs_abs]; exact s
  have h2 : |(Pr.of x.abs.neg).h.val| ≤ 746 := by
    change |x.abs.neg.val| ≤ 746
    rw [val_neg, abs_neg, va, abs_abs]; exact s
  have n := fc_E_neg_fst (M := M) fa (by rw [va, abs_abs]; exact s)
  have F2 := E_facts hE o2 h2
  rw [Pr.val_of, val_neg, va, n, neg_neg] at F2
  have k0 : 0 ≤ (fc_E M (Pr.of x.abs)).1 := by
    obtain ⟨-, -, -, -, e3, -⟩ := hE _ (Pr.ok_of fa) h1
    rw [Pr.val_of, va] at e3
    by_contra c
    have c' : (fc_E M (Pr.of x.abs)).1 ≤ -1 := by omega
    have c2 : (((fc_E M (Pr.of x.abs)).1 : ℤ) : ℝ) ≤ -1 := by exact_mod_cast c'
    have l := log2_lo
    have := mul_le_mul_of_nonneg_right c2 (show 0 ≤ Real.log 2 by zlin)
    have := (abs_le.1 e3).2
    have := abs_nonneg x.val
    zlin
  have ke : (ref_cosh M x).1 = (fc_E M (Pr.of x.abs)).1 := rfl
  unfold ref_sinh
  dsimp only
  rw [ke] at ce clo chi ⊢
  set k := (fc_E M (Pr.of x.abs)).1
  set Q := onePlus M (fc_E M (Pr.of x.abs.neg)).2
  set R := (ref_cosh M x).2
  obtain ⟨ok2, -, e2, lo2, hi2⟩ := F2
  set w := Real.exp (-|x.val|) * (2 : ℝ) ^ (-k) with hw
  have w0 : 0 ≤ w := mul_nonneg (Real.exp_pos _).le (pos2 _).le
  have we : Real.exp (-|x.val|) ≤ 1 := by
    have := Real.exp_le_exp.2 (show -|x.val| ≤ 0 by have := abs_nonneg x.val; zlin)
    rwa [Real.exp_zero] at this
  have e94 : (2 : ℝ) ^ (-94 : ℤ) ≤ 1 / 100 := by norm_num
  have e90 : (2 : ℝ) ^ (-90 : ℤ) ≤ 1 / 100 := by norm_num
  have us := u_small
  have w1 : w ≤ 1 := by
    have h3 : (2 : ℝ) ^ (-k) ≤ 1 := by
      have := le2 (show -k ≤ 0 by omega); rwa [zpow_zero] at this
    have := mul_le_mul we h3 (pos2 _).le zero_le_one
    zlin
  have big8 : (8 : ℝ) ≤ big := by
    have := le2 (show (3 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] at this; exact this
  have hh : ∀ p : Pr, p.Ok → |p.val| ≤ 3 → |p.h.val| ≤ 8 := by
    intro p ok h
    have h3 := h_le ok.small
    have := mul_le_mul (show 1 + 2 * u ≤ 2 by zlin) h (abs_nonneg _) (by norm_num)
    zlin
  -- the small part
  have main : ∃ H : Pr, (if k ≤ 100 then pneg (pscale M Q (-2 * k)) else ⟨float64Zero, float64Zero⟩) = H ∧
      H.Ok ∧ |H.val - -w| ≤ (2 : ℝ) ^ (-92 : ℤ) := by
    refine ⟨_, rfl, ?_⟩
    by_cases c : k ≤ 100
    · rw [if_pos c]
      have v2 : 1 / 2 ≤ |Q.val| ∧ |Q.val| ≤ 2 := by
        obtain ⟨b1, b2⟩ := abs_le.1 e2
        rw [abs_of_pos (by zlin : 0 < Q.val)]; constructor <;> zlin
      have r2 := h_range ok2.small v2.1 v2.2
      have p1 : (2 : ℝ) ^ (-2 * k) ≤ 1 := by
        have := le2 (show -2 * k ≤ 0 by omega); rwa [zpow_zero] at this
      have p2 : (2 : ℝ) ^ (-200 : ℤ) ≤ (2 : ℝ) ^ (-2 * k) := le2 (by omega)
      have s1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |Q.h.val * (2 : ℝ) ^ (-2 * k)| := by
        rw [abs_mul, abs2]
        have := mul_le_mul (show (2 : ℝ) ^ (-2 : ℤ) ≤ |Q.h.val| by
          rw [show (2 : ℝ) ^ (-2 : ℤ) = 1 / 2 / 2 by norm_num]; exact r2.1) p2 (pos2 _).le (abs_nonneg _)
        rw [mul2] at this
        exact le_trans (le2 (by norm_num)) this
      have s2 : |Q.h.val * (2 : ℝ) ^ (-2 * k)| ≤ (2 : ℝ) ^ (999 : ℤ) := by
        rw [abs_mul, abs2]
        have := mul_le_mul r2.2 p1 (pos2 _).le (by norm_num)
        refine this.trans (le_trans ?_ (le2 (show (2 : ℤ) ≤ 999 by norm_num)))
        norm_num
      obtain ⟨sok, -, serr⟩ := pscale_ok (M := M) ok2 (n := -2 * k) (by omega) (by omega) s1 s2
      refine ⟨pneg_ok sok, ?_⟩
      rw [pneg_val]
      set P := pscale M Q (-2 * k)
      have t2e : Real.exp (-|x.val|) * (2 : ℝ) ^ k * (2 : ℝ) ^ (-2 * k) = w := by
        rw [mul_assoc, mul2, hw, show k + -2 * k = -k by ring]
      have h3 := abs_sub_le P.val (Q.val * (2 : ℝ) ^ (-2 * k)) w
      have h4 : |Q.val * (2 : ℝ) ^ (-2 * k) - w| ≤ (2 : ℝ) ^ (-94 : ℤ) := by
        rw [← t2e, ← sub_mul, abs_mul, abs2]
        have := mul_le_mul e2 p1 (pos2 _).le (pos2 _).le
        zlin
      have h5 : etaMin ≤ (2 : ℝ) ^ (-94 : ℤ) := eta_tiny.trans (le2 (by norm_num))
      have h6 : 2 * (2 : ℝ) ^ (-94 : ℤ) ≤ (2 : ℝ) ^ (-92 : ℤ) := by norm_num
      rw [show -P.val - -w = -(P.val - w) by ring, abs_neg]
      zlin
    · rw [if_neg c]
      refine ⟨Pr.ok_of isFin_float64Zero, ?_⟩
      change |(Pr.of float64Zero).val - -w| ≤ _
      rw [Pr.val_of, val_float64Zero, zero_sub, neg_neg, abs_of_nonneg w0]
      have := mul_le_mul we (le2 (show -k ≤ -92 by omega)) (pos2 _).le zero_le_one
      zlin
  obtain ⟨H, He, Hok, Herr⟩ := main
  rw [He]
  have e92 : (2 : ℝ) ^ (-92 : ℤ) ≤ 1 / 100 := by norm_num
  set T := Real.cosh x.val * (2 : ℝ) ^ (-k) with hT
  have R3 : |R.val| ≤ 3 := by
    have := tri_diff R.val T
    rw [abs_of_pos (show 0 < T by zlin)] at this
    zlin
  have H3 : |H.val| ≤ 3 := by
    have := tri_diff H.val (-w)
    rw [abs_neg, abs_of_nonneg w0] at this
    zlin
  obtain ⟨ok, err⟩ := padd_ok (M := M) cok Hok ((hh _ cok R3).trans big8) ((hh _ Hok H3).trans big8)
  set G := padd M R H
  have Gerr : |G.val - Real.sinh |x.val| * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-88 : ℤ) := by
    have e : Real.sinh |x.val| * (2 : ℝ) ^ (-k) = T - w := by
      rw [hT, hw, ← Real.cosh_abs x.val, ← Real.cosh_sub_sinh]; ring
    rw [e]
    have h3 := abs_sub_le G.val (R.val + H.val) (T - w)
    have h4 : |R.val + H.val - (T - w)| ≤ (2 : ℝ) ^ (-90 : ℤ) + (2 : ℝ) ^ (-92 : ℤ) := by
      rw [show R.val + H.val - (T - w) = (R.val - T) + (H.val - -w) by ring]
      exact (abs_add_le _ _).trans (add_le_add ce Herr)
    have h5 := mul_le_mul_of_nonneg_left (show |R.val| + |H.val| ≤ 6 by zlin) (show 0 ≤ 4 * u ^ 2 by positivity)
    have h6 : 4 * u ^ 2 * 6 + (2 : ℝ) ^ (-90 : ℤ) + (2 : ℝ) ^ (-92 : ℤ) ≤ (2 : ℝ) ^ (-88 : ℤ) := by unfold u; norm_num
    zlin
  by_cases c : ¬ float64Zero.le x
  · rw [if_pos c]
    rw [le_fin isFin_float64Zero hx, val_float64Zero] at c
    refine ⟨pneg_ok ok, ?_⟩
    rw [abs_of_neg (not_le.1 c), Real.sinh_neg] at Gerr
    rw [pneg_val, show -G.val - Real.sinh x.val * (2 : ℝ) ^ (-k) = -(G.val - -Real.sinh x.val * (2 : ℝ) ^ (-k)) by ring,
      abs_neg]
    exact Gerr
  · rw [if_neg c]
    rw [le_fin isFin_float64Zero hx, val_float64Zero] at c
    rw [abs_of_nonneg (not_not.1 c)] at Gerr
    exact ⟨ok, Gerr⟩

/-- The second test: `9u cosh b + 20u |value|`. -/
lemma plane_alt {R0 R1 Pc : Pr} {Y : ComplexF} {k : ℤ} {t : ℂ} {T : ℝ}
    (hk : |k| ≤ 1077) (o0 : R0.Ok) (o1 : R1.Ok)
    (e0 : |R0.val - t.re * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (e1 : |R1.val - t.im * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (hp : |t.re * (2 : ℝ) ^ (-k)| ≤ 4) (hq : |t.im * (2 : ℝ) ^ (-k)| ≤ 4)
    (Pok : Pc.Ok) (Pe : |Pc.val - T * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-88 : ℤ)) (T0 : 3 / 10 ≤ T * (2 : ℝ) ^ (-k))
    (T2 : T * (2 : ℝ) ^ (-k) ≤ 2)
    (h1 : (M.div_rn (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))) Pc.h).le (fc_pow2 M (-45)))
    (h2 : (M.div_rn (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k)))
      (M.add_rn (M.mul_rn (M.mul_rn (lit M 9) (fc_pow2 M (-53))) Pc.h)
        (M.mul_rn (M.mul_rn (lit M 20) (fc_pow2 M (-53))) (size_of M R0.h R1.h)))).le
          (M.sub_rn float64One (fc_pow2 M (-10)))) :
    ‖Y.val - t‖ ≤ 9 * u * T + 20 * u * ‖t‖ := by
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_pos
  have η1 : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := eta_tiny.trans (le2 (by norm_num))
  obtain ⟨D0, DT⟩ := h_near Pok Pe T0
  obtain ⟨f45, -⟩ := fc_pow2_exact (M := M) (n := -45) (by norm_num) (by norm_num)
  obtain ⟨f53, v53⟩ := fc_pow2_exact (M := M) (n := -53) (by norm_num) (by norm_num)
  obtain ⟨f10, v10⟩ := fc_pow2_exact (M := M) (n := -10) (by norm_num) (by norm_num)
  rw [← u_eq] at v53
  have nn : NonNegOrInf (fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))) := nni_sqrt _
  obtain ⟨fl, -⟩ := quotient_of_le (M := M) nn Pok.fh D0 f45 h1
  obtain ⟨l0, d⟩ := plane_dist (M := M) hk o0 o1 e0 e1 hp hq fl
  set L := fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))
  -- the limit 1 - 2^-10
  have x10 : IsFloat64 (1 - (2 : ℝ) ^ (-10 : ℤ)) := by
    have h := isFloat64_dyadic (m := 1023) (e := -10) (by norm_num) (by norm_num) (by norm_num)
    have e : ((1023 : ℤ) : ℝ) * (2 : ℝ) ^ (-10 : ℤ) = 1 - (2 : ℝ) ^ (-10 : ℤ) := by norm_num
    rwa [e] at h
  have fc : (M.sub_rn float64One (fc_pow2 M (-10))).IsFin :=
    sub_fin isFin_float64One f10 (by rw [v10, val_float64One]; exact x10.2)
  have vc : (M.sub_rn float64One (fc_pow2 M (-10))).val = 1 - (2 : ℝ) ^ (-10 : ℤ) := by
    rw [sub_rn_val M fc, v10, val_float64One, rn_of_isFloat64 M x10]
  -- the two units
  have unit : ∀ (n : ℤ) (c : ℝ), c = (n : ℝ) → 0 ≤ n → n ≤ 20 →
      (M.mul_rn (lit M c) (fc_pow2 M (-53))).IsFin ∧ (M.mul_rn (lit M c) (fc_pow2 M (-53))).val = c * u := by
    intro n c hc n0 n1
    have a1 : |n| ≤ 2 ^ 53 - 1 := by rw [abs_of_nonneg n0]; omega
    obtain ⟨f, v⟩ := lit_n M c n hc a1
    have x := isFloat64_dyadic (m := n) (e := -53) a1 (by norm_num) (by norm_num)
    rw [← hc, ← u_eq] at x
    have g : (M.mul_rn (lit M c) (fc_pow2 M (-53))).IsFin := mul_fin f f53 (by rw [v, v53]; exact x.2)
    exact ⟨g, by rw [mul_rn_val M g, v, v53, rn_of_isFloat64 M x]⟩
  obtain ⟨f9, v9⟩ := unit 9 9 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f20, v20⟩ := unit 20 20 (by norm_num) (by norm_num) (by norm_num)
  set τ := T * (2 : ℝ) ^ (-k) with hτ
  set p := t.re * (2 : ℝ) ^ (-k) with hp'
  set q := t.im * (2 : ℝ) ^ (-k) with hq'
  have e84 : (2 : ℝ) ^ (-84 : ℤ) ≤ 1 := by norm_num
  have near : ∀ (R : Pr) (r : ℝ), R.Ok → |R.val - r| ≤ (2 : ℝ) ^ (-84 : ℤ) → |r| ≤ 4 →
      |R.h.val| ≤ 10 ∧ |R.h.val - r| ≤ 10 * u + (2 : ℝ) ^ (-84 : ℤ) := by
    intro R r ok e hr
    have a1 := tri_diff R.val r
    have a2 := h_le ok.small
    have a3 : |R.h.val| ≤ 10 := by
      have := mul_le_mul (show 1 + 2 * u ≤ 2 by zlin) (show |R.val| ≤ 5 by zlin) (abs_nonneg _) (by norm_num)
      zlin
    have a4 := h_sub_val ok.small
    have a5 := mul_le_mul_of_nonneg_left a3 u0
    have a6 := abs_sub_le R.h.val R.val r
    exact ⟨a3, by zlin⟩
  obtain ⟨n0, m0⟩ := near R0 p o0 e0 hp
  obtain ⟨n1, m1⟩ := near R1 q o1 e1 hq
  have fV := size_ok (M := M) o0.fh o1.fh (n0.trans (by norm_num)) (n1.trans (by norm_num))
  obtain ⟨-, -, V0, Ve⟩ := size_spec fV
  set V := size_of M R0.h R1.h
  set N := ‖(⟨p, q⟩ : ℂ)‖ with hN
  have tN : ‖t‖ * (2 : ℝ) ^ (-k) = N := by rw [hN, hp', hq', norm_up _ _ (pos2 _).le]
  have N0 : 0 ≤ N := norm_nonneg _
  have N8 : N ≤ 8 := (norm_le_parts p q).trans (by zlin)
  have VN : V.val ≤ N + (2 : ℝ) ^ (-44 : ℤ) := by
    have a0 : Real.sqrt (R0.h.val ^ 2 + R1.h.val ^ 2) = ‖(⟨R0.h.val, R1.h.val⟩ : ℂ)‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
    rw [a0] at Ve
    have a1 := norm_le_insert' (⟨R0.h.val, R1.h.val⟩ : ℂ) ⟨p, q⟩
    have a2 := Complex.norm_le_abs_re_add_abs_im ((⟨R0.h.val, R1.h.val⟩ : ℂ) - ⟨p, q⟩)
    simp only [Complex.sub_re, Complex.sub_im] at a2
    have a3 := norm_le_parts R0.h.val R1.h.val
    have a4 := mul_le_mul_of_nonneg_left (a3.trans (add_le_add n0 n1)) (show 0 ≤ 4 * u by zlin)
    have a5 := (abs_le.1 Ve).2
    have a6 : (2 : ℝ) ^ (-500 : ℤ) ≤ (2 : ℝ) ^ (-84 : ℤ) := le2 (by norm_num)
    have a7 : 100 * u + 3 * (2 : ℝ) ^ (-84 : ℤ) ≤ (2 : ℝ) ^ (-44 : ℤ) := by unfold u; norm_num
    zlin
  have e44 : (2 : ℝ) ^ (-44 : ℤ) ≤ 1 := by norm_num
  have hP : Pc.h.val ≤ τ + 6 * u := by
    have := mul_le_mul_of_nonneg_left T2 (show 0 ≤ 3 * u by zlin)
    zlin
  have hP3 : Pc.h.val ≤ 3 := by zlin
  have hP1 : 1 / 5 ≤ Pc.h.val := by
    have a1 := (abs_le.1 (h_sub_val Pok.small)).1
    rw [abs_of_pos D0] at a1
    have a2 := u_umul D0.le
    have a3 := (abs_le.1 Pe).1
    have a4 : (2 : ℝ) ^ (-88 : ℤ) ≤ 1 / 100 := by norm_num
    zlin
  -- the room
  have product : ∀ (A B : Float64Val) (c b : ℝ), A.IsFin → B.IsFin → A.val = c * u → 0 ≤ c → c ≤ 20 → 0 ≤ B.val →
      B.val ≤ b → b ≤ 9 →
      (M.mul_rn A B).IsFin ∧ |(M.mul_rn A B).val - c * u * B.val| ≤ 180 * u ^ 2 + etaMin := by
    intro A B c b fA fB vA c0 c1 B0 B1 b9
    have a1 : 0 ≤ c * u * B.val := mul_nonneg (mul_nonneg c0 u0) B0
    have a2 : c * u * B.val ≤ 180 * u := by
      have := mul_le_mul c1 (B1.trans b9) B0 (by norm_num)
      have := mul_le_mul_of_nonneg_right this u0
      zlin
    have f : (M.mul_rn A B).IsFin := mul_fin fA fB (by
      rw [vA, abs_of_nonneg a1]
      exact le_trans (show c * u * B.val ≤ 10 ^ 100 by zlin [show (1 : ℝ) ≤ 10 ^ 100 by norm_num]) ten_pow_100_le_omegaMax)
    refine ⟨f, ?_⟩
    have e := mul_rn_abs_err M f
    rw [vA, abs_of_nonneg a1] at e
    have := mul_le_mul_of_nonneg_left a2 u0
    zlin
  obtain ⟨fα, eα⟩ := product _ Pc.h 9 3 f9 Pok.fh v9 (by norm_num) (by norm_num) D0.le hP3 (by norm_num)
  obtain ⟨fβ, eβ⟩ := product _ V 20 9 f20 fV v20 (by norm_num) (by norm_num) V0 (by zlin) le_rfl
  set α := M.mul_rn (M.mul_rn (lit M 9) (fc_pow2 M (-53))) Pc.h
  set β := M.mul_rn (M.mul_rn (lit M 20) (fc_pow2 M (-53))) V
  have uu : u ^ 2 ≤ u * (1 / 10 ^ 15) := by have := mul_le_mul_of_nonneg_left us u0; zlin
  have ηu : etaMin ≤ u * (1 / 10 ^ 10) := by
    refine η1.trans ?_
    unfold u; norm_num
  have uV := mul_nonneg u0 V0
  have uP := mul_le_mul_of_nonneg_left hP1 u0
  have uP' := mul_le_mul_of_nonneg_left hP u0
  have uV' := mul_le_mul_of_nonneg_left VN u0
  obtain ⟨α1, α2⟩ := abs_le.1 eα
  obtain ⟨β1, β2⟩ := abs_le.1 eβ
  have αβ0 : u ≤ α.val + β.val := by zlin
  have αβ1 : α.val + β.val ≤ 9 * u * τ + 20 * u * N + u * (2 : ℝ) ^ (-39 : ℤ) := by
    have c : 54 * u ^ 2 + 20 * u * (2 : ℝ) ^ (-44 : ℤ) + 360 * u ^ 2 + 2 * (2 : ℝ) ^ (-100 : ℤ)
        ≤ u * (2 : ℝ) ^ (-39 : ℤ) := by unfold u; norm_num
    zlin
  have uN := mul_le_mul_of_nonneg_left N8 u0
  have uτ := mul_le_mul_of_nonneg_left T2 u0
  have uτ' := mul_le_mul_of_nonneg_left T0 u0
  have e39 : u * (2 : ℝ) ^ (-39 : ℤ) ≤ u := by unfold u; norm_num
  have αβ2 : α.val + β.val ≤ 200 * u := by zlin
  have froom : (M.add_rn α β).IsFin := add_fin fα fβ (by
    rw [abs_of_nonneg (by zlin)]
    exact le_trans (show α.val + β.val ≤ 10 ^ 100 by zlin [show (1 : ℝ) ≤ 10 ^ 100 by norm_num]) ten_pow_100_le_omegaMax)
  have eroom := add_rn_rel_err M froom
  rw [abs_of_nonneg (show 0 ≤ α.val + β.val by zlin)] at eroom
  obtain ⟨g1, g2⟩ := abs_le.1 eroom
  have g3 := mul_le_mul_of_nonneg_left αβ2 u0
  set room := M.add_rn α β
  have room0 : 0 < room.val := by have := u_pos; zlin
  have room1 : room.val ≤ 9 * u * τ + 20 * u * N + u * (2 : ℝ) ^ (-38 : ℤ) := by
    have c : 200 * u ^ 2 + u * (2 : ℝ) ^ (-39 : ℤ) ≤ u * (2 : ℝ) ^ (-38 : ℤ) := by unfold u; norm_num
    zlin
  obtain ⟨-, -, z0, z1, ze⟩ := quotient_of_le (M := M) nn froom room0 fc h2
  rw [vc] at z1
  set z := (M.div_rn L room).val
  have Lr : L.val ≤ (1 - (2 : ℝ) ^ (-11 : ℤ)) * room.val := by
    rw [← div_le_iff₀ room0]
    set Q := L.val / room.val
    by_contra c
    push Not at c
    have a1 := (abs_le.1 ze).1
    have a2 := mul_lt_mul_of_pos_left c (show 0 < 1 - u by zlin)
    have a3 : 1 - (2 : ℝ) ^ (-10 : ℤ) + (2 : ℝ) ^ (-100 : ℤ) ≤ (1 - u) * (1 - (2 : ℝ) ^ (-11 : ℤ)) := by unfold u; norm_num
    zlin
  -- the end
  set Z := 9 * u * τ + 20 * u * N with hZ
  have Zlo : 27 / 10 * u ≤ Z := by zlin [mul_nonneg u0 N0]
  have key : ‖Y.val - t‖ * (2 : ℝ) ^ (-k) ≤ Z := by
    have c0 : (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-11 : ℤ) := by norm_num
    have a1 := Lr.trans (mul_le_mul_of_nonneg_left room1 c0)
    have a2 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 1 + (2 : ℝ) ^ (-44 : ℤ) by zlin [pos2 (-44)])
    have c1 : (1 - (2 : ℝ) ^ (-11 : ℤ)) * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ 1 - (2 : ℝ) ^ (-12 : ℤ) := by norm_num
    have a3 : 0 ≤ Z + u * (2 : ℝ) ^ (-38 : ℤ) := add_nonneg (by zlin) (mul_nonneg u0 (pos2 _).le)
    have a4 := mul_le_mul_of_nonneg_left c1 a3
    have c2 : u * (2 : ℝ) ^ (-38 : ℤ) + (2 : ℝ) ^ (-80 : ℤ) ≤ (2 : ℝ) ^ (-12 : ℤ) * (27 / 10 * u) := by unfold u; norm_num
    have a5 := mul_le_mul_of_nonneg_left Zlo (pos2 (-12)).le
    have a6 : 0 ≤ u * (2 : ℝ) ^ (-38 : ℤ) * (2 : ℝ) ^ (-12 : ℤ) := mul_nonneg (mul_nonneg u0 (pos2 _).le) (pos2 _).le
    refine d.trans ?_
    have a7 : (1 - (2 : ℝ) ^ (-11 : ℤ)) * (Z + u * (2 : ℝ) ^ (-38 : ℤ)) * (1 + (2 : ℝ) ^ (-44 : ℤ))
        = (Z + u * (2 : ℝ) ^ (-38 : ℤ)) * ((1 - (2 : ℝ) ^ (-11 : ℤ)) * (1 + (2 : ℝ) ^ (-44 : ℤ))) := by ring
    rw [a7] at a2
    zlin
  refine le_of_mul_le_mul_right ?_ (pos2 (-k))
  refine key.trans (le_of_eq ?_)
  rw [hZ, ← tN, hτ]; ring

open Classical in
/-- The end of `o_csin`, from the reference `(R0, R1)` on. -/
noncomputable def csinEnd (M : ArithModel) (R0 R1 Pc : Pr) (k : ℤ) (a Y : ComplexF) (lim limB0 : Float64Val)
    (alt : Bool) : Res :=
  if ¬ Y.IsFin then accept M (above M R0.h.abs k ∨ above M R1.h.abs k) else
  if feq a.2 float64Zero ∧ ¬ feq Y.2 float64Zero then failed else
  let l := fc_left M R0 R1 (fc_ldexp M Y.1 (-k)) (fc_ldexp M Y.2 (-k))
  let v := M.div_rn l Pc.h
  if alt then
    let val := size_of M R0.h R1.h
    let room := M.add_rn (M.mul_rn (M.mul_rn (lit M 9) (fc_pow2 M (-53))) Pc.h)
      (M.mul_rn (M.mul_rn (lit M 20) (fc_pow2 M (-53))) val)
    ⟨(judge v lim).v, if v.le (fc_pow2 M (-45)) ∧
      (M.div_rn l room).le (M.sub_rn float64One (fc_pow2 M (-10))) then .pass else .fail⟩
  else judge v (if feq a.2 float64Zero then limB0 else lim)

lemma csin_end {R0 R1 Pc : Pr} {a Y : ComplexF} {k : ℤ} {t : ℂ} {T : ℝ} {lim limB0 : Float64Val} {alt : Bool}
    (hl : Lim lim) (hl0 : Lim limB0) (f2 : a.2.IsFin) (hk : |k| ≤ 1077) (o0 : R0.Ok) (o1 : R1.Ok)
    (e0 : |R0.val - t.re * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (e1 : |R1.val - t.im * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ))
    (hp : |t.re * (2 : ℝ) ^ (-k)| ≤ 4) (hq : |t.im * (2 : ℝ) ^ (-k)| ≤ 4)
    (Pok : Pc.Ok) (Pe : |Pc.val - T * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-88 : ℤ)) (T0 : 3 / 10 ≤ T * (2 : ℝ) ^ (-k))
    (T2 : T * (2 : ℝ) ^ (-k) ≤ 2) :
    ((csinEnd M R0 R1 Pc k a Y lim limB0 alt).code = .pass → Y.IsFin ∧ (a.2.val = 0 → Y.2.val = 0) ∧
      (alt = false → Claim (csinEnd M R0 R1 Pc k a Y lim limB0 alt).v (if a.2.val = 0 then limB0 else lim)
        ‖Y.val - t‖ T) ∧
      (alt = true → ‖Y.val - t‖ ≤ 9 * u * T + 20 * u * ‖t‖)) ∧
    ((csinEnd M R0 R1 Pc k a Y lim limB0 alt).code = .notFinite → ¬ Y.IsFin ∧ HugePart t T) := by
  unfold csinEnd
  by_cases c5 : ¬ Y.IsFin
  · simp only [if_pos c5]
    refine ⟨fun h => absurd h accept_not_pass, fun h => ⟨c5, ?_⟩⟩
    rcases accept_nf h with h | h
    · exact Or.inl (plane_huge hk o0 e0 hp T0 h)
    · exact Or.inr (plane_huge hk o1 e1 hq T0 h)
  simp only [if_neg c5]
  push Not at c5
  by_cases c6 : feq a.2 float64Zero ∧ ¬ feq Y.2 float64Zero
  · simp only [if_pos c6]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c6]
  have real : a.2.val = 0 → Y.2.val = 0 := by
    intro h0
    by_contra c
    exact c6 ⟨feq_zero_iff.2 ⟨f2, h0⟩, fun h => c (feq_zero_iff.1 h).2⟩
  obtain ⟨D0, DT⟩ := h_near Pok Pe T0
  cases alt with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine ⟨fun h => ⟨c5, real, fun _ => ?_, fun h => absurd h (by simp)⟩, fun h => absurd h judge_not_nf⟩
    by_cases c : a.2.val = 0
    · have c' : feq a.2 float64Zero := feq_zero_iff.2 ⟨f2, c⟩
      simp only [if_pos c'] at h ⊢
      simp only [if_pos c]
      exact plane_claim hl0 hk o0 o1 e0 e1 hp hq Pok.fh D0 DT T0 h
    · have c' : ¬ feq a.2 float64Zero := fun h => c (feq_zero_iff.1 h).2
      simp only [if_neg c'] at h ⊢
      simp only [if_neg c]
      exact plane_claim hl hk o0 o1 e0 e1 hp hq Pok.fh D0 DT T0 h
  | true =>
    simp only [if_true]
    refine ⟨fun h => ⟨c5, real, fun h => absurd h (by simp), fun _ => ?_⟩, fun h => ?_⟩
    · split_ifs at h with c
      exact plane_alt hk o0 o1 e0 e1 hp hq Pok Pe T0 T2 c.1 c.2
    · split_ifs at h

lemma csin_parts (a : ℂ) : (Complex.sin a).re = Real.sin a.re * Real.cosh a.im ∧
    (Complex.sin a).im = Real.cos a.re * Real.sinh a.im ∧
    (Complex.cos a).re = Real.cos a.re * Real.cosh a.im ∧
    (Complex.cos a).im = -(Real.sin a.re * Real.sinh a.im) := by
  rw [Complex.sin_eq a, Complex.cos_eq a, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

theorem row_csin (hE : TheoremE M) (hS : TheoremSC M) : RowCsin M := by
  intro cosine a Y lim limB0 alt hl hl0
  dsimp only
  have L746 := lit_n M 746 746 (by norm_num) (by norm_num)
  unfold o_csin
  by_cases c1 : ¬ a.IsFin
  · simp only [if_pos c1]
    refine ⟨fun h => ?_, fun _ fa => absurd fa c1⟩
    split_ifs at h <;> first | exact absurd h accept_not_pass | cases h
  simp only [if_neg c1]
  push Not at c1
  obtain ⟨f1, f2⟩ := c1
  by_cases c0 : alt = true ∧ ¬ Y.IsFin ∧ (lit M 700).lt a.2.abs
  · simp only [if_pos c0]
    refine ⟨fun h => absurd h accept_not_pass, fun _ _ => ⟨c0.2.1, Or.inr ⟨c0.1, ?_⟩⟩⟩
    have L700 := lit_n M 700 700 (by norm_num) (by norm_num)
    have h := (lt_fin L700.1 (isFin_abs_iff.2 f2)).1 c0.2.2
    rwa [L700.2, val_abs] at h
  simp only [if_neg c0]
  by_cases c2 : (lit M 1048576).lt a.1.abs ∨ (lit M 746).lt a.2.abs
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  rw [not_or] at c2
  obtain ⟨c2, c3⟩ := c2
  have s := small20 f1 c2
  rw [lt_fin L746.1 (isFin_abs_iff.2 f2), L746.2, val_abs] at c3
  have s2 := not_lt.1 c3
  obtain ⟨Pok, hk, Pe, T0, T2⟩ := cosh_facts hE f2 s2
  obtain ⟨Hok, He⟩ := sinh_facts hE f2 s2
  cases e : fc_SC M a.1 with
  | none => exact ⟨fun h => (by cases h), fun h => by cases h⟩
  | some p =>
    obtain ⟨S, C⟩ := p
    dsimp only
    obtain ⟨sok, cok, es, ec⟩ := SC_near hS f1 s e
    set k := (ref_cosh M a.2).1
    set P := (ref_cosh M a.2).2
    set H := ref_sinh M a.2
    have Pe' : |P.val - Real.cosh a.2.val * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-88 : ℤ) := Pe.trans (le2 (by norm_num))
    have aT : |Real.cosh a.2.val * (2 : ℝ) ^ (-k)| ≤ 2 := by rw [abs_of_pos (by zlin)]; exact T2
    have aH : |Real.sinh a.2.val * (2 : ℝ) ^ (-k)| ≤ 2 := by
      have h1 : |Real.sinh a.2.val| ≤ Real.cosh a.2.val := by
        rw [Real.abs_sinh, ← Real.cosh_abs a.2.val]; exact (Real.sinh_lt_cosh _).le
      rw [abs_mul, abs2]
      exact (mul_le_mul_of_nonneg_right h1 (pos2 _).le).trans T2
    have c1' := Real.abs_cos_le_one a.1.val
    have s1' := Real.abs_sin_le_one a.1.val
    have le4 : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → |x * y| ≤ 4 := by
      intro x y hx hy
      rw [abs_mul]; have := mul_le_mul hx hy (abs_nonneg _) (by norm_num); zlin
    obtain ⟨t1, t2, t3, t4⟩ := csin_parts a.val
    change _ = Real.sin a.1.val * Real.cosh a.2.val at t1
    change _ = Real.cos a.1.val * Real.sinh a.2.val at t2
    change _ = Real.cos a.1.val * Real.cosh a.2.val at t3
    change _ = -(Real.sin a.1.val * Real.sinh a.2.val) at t4
    have wrap : ∀ {R0 R1 : Pr} {t : ℂ}, R0.Ok → R1.Ok →
        |R0.val - t.re * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ) →
        |R1.val - t.im * (2 : ℝ) ^ (-k)| ≤ (2 : ℝ) ^ (-84 : ℤ) →
        |t.re * (2 : ℝ) ^ (-k)| ≤ 4 → |t.im * (2 : ℝ) ^ (-k)| ≤ 4 →
        ((csinEnd M R0 R1 P k a Y lim limB0 alt).code = .pass → a.IsFin ∧ Y.IsFin ∧ (a.2.val = 0 → Y.2.val = 0) ∧
          (alt = false → Claim (csinEnd M R0 R1 P k a Y lim limB0 alt).v (if a.2.val = 0 then limB0 else lim)
            ‖Y.val - t‖ (Real.cosh a.2.val)) ∧
          (alt = true → ‖Y.val - t‖ ≤ 9 * u * Real.cosh a.2.val + 20 * u * ‖t‖)) ∧
        ((csinEnd M R0 R1 P k a Y lim limB0 alt).code = .notFinite → a.IsFin →
          ¬ Y.IsFin ∧ (HugePart t (Real.cosh a.2.val) ∨ (alt = true ∧ 700 < |a.2.val|))) := by
      intro R0 R1 t o0 o1 e0 e1 hp hq
      have r := csin_end (M := M) (Y := Y) (alt := alt) hl hl0 f2 hk o0 o1 e0 e1 hp hq Pok Pe' T0 T2
      exact ⟨fun h => ⟨⟨f1, f2⟩, r.1 h⟩, fun h _ => ⟨(r.2 h).1, Or.inl (r.2 h).2⟩⟩
    cases cosine with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      obtain ⟨o0, e0⟩ := prod_near (M := M) sok Pok es Pe' (by zlin) aT
      obtain ⟨o1, e1⟩ := prod_near (M := M) cok Hok ec He (by zlin) aH
      have hp := le4 _ _ s1' aT
      have hq := le4 _ _ c1' aH
      rw [← mul_assoc, ← t1] at e0 hp
      rw [← mul_assoc, ← t2] at e1 hq
      exact wrap o0 o1 e0 e1 hp hq
    | true =>
      simp only [if_true]
      obtain ⟨o0, e0⟩ := prod_near (M := M) cok Pok ec Pe' (by zlin) aT
      obtain ⟨o1, e1⟩ := prod_near (M := M) sok Hok es He (by zlin) aH
      have hp := le4 _ _ c1' aT
      have hq := le4 _ _ s1' aH
      rw [← mul_assoc, ← t3] at e0 hp
      have im' : (Complex.cos a.val).im * (2 : ℝ) ^ (-k)
          = -(Real.sin a.1.val * (Real.sinh a.2.val * (2 : ℝ) ^ (-k))) := by rw [t4]; ring
      refine wrap o0 (pneg_ok o1) e0 ?_ hp ?_
      · rw [pneg_val, im', ← neg_sub', abs_neg]; exact e1
      · rw [im', abs_neg]; exact hq

/-! ### The complex root -/

/-- The square of the true root, and the part of it that is not small, by the side. -/
lemma root_facts (c : ℂ) (s : Bool) :
    trueRoot c s * trueRoot c s = c ∧
    (0 < c.re → ‖trueRoot c s‖ / 2 ≤ (trueRoot c s).re) ∧
    (c.re ≤ 0 → 0 < c.im → ‖trueRoot c s‖ / 2 ≤ (trueRoot c s).im) ∧
    (c.re ≤ 0 → c.im < 0 → ‖trueRoot c s‖ / 2 ≤ -(trueRoot c s).im) ∧
    (c.re < 0 → c.im = 0 → s = false → ‖trueRoot c s‖ / 2 ≤ (trueRoot c s).im) ∧
    (c.re < 0 → c.im = 0 → s = true → ‖trueRoot c s‖ / 2 ≤ -(trueRoot c s).im) := by
  set w := c ^ (2⁻¹ : ℂ) with hw
  have ww : w * w = c := by rw [← sq]; exact Complex.cpow_ofNat_inv_pow c 2
  have nw : ‖w‖ * ‖w‖ = ‖c‖ := by rw [← norm_mul, ww]
  have nw4 : (‖w‖ / 2) ^ 2 = ‖c‖ / 4 := by rw [← nw]; ring
  have nn := norm_nonneg c
  have wre : 0 < c.re → ‖w‖ / 2 ≤ w.re := by
    intro h
    rw [hw, Complex.cpow_inv_two_re, ← hw]
    exact Real.le_sqrt_of_sq_le (by rw [nw4]; linarith)
  have wim : c.re ≤ 0 → 0 ≤ c.im → ‖w‖ / 2 ≤ w.im := by
    intro h h1
    rw [hw, Complex.cpow_inv_two_im_eq_sqrt h1, ← hw]
    exact Real.le_sqrt_of_sq_le (by rw [nw4]; linarith)
  have wim' : c.re ≤ 0 → c.im < 0 → ‖w‖ / 2 ≤ -w.im := by
    intro h h1
    rw [hw, Complex.cpow_inv_two_im_eq_neg_sqrt h1, ← hw, neg_neg]
    exact Real.le_sqrt_of_sq_le (by rw [nw4]; linarith)
  unfold trueRoot
  rw [one_div, ← hw]
  by_cases h : c.re < 0 ∧ c.im = 0 ∧ s = true
  · rw [if_pos h]
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨by rw [neg_mul_neg, ww], fun h => absurd h (by linarith), fun _ h => absurd h (by rw [h2]; exact lt_irrefl _),
      fun _ h => absurd h (by rw [h2]; exact lt_irrefl _), fun _ _ h => absurd h (by rw [h3]; simp), fun _ _ _ => ?_⟩
    rw [norm_neg, Complex.neg_im, neg_neg]
    exact wim h1.le h2.ge
  · rw [if_neg h]
    exact ⟨ww, wre, fun h1 h2 => wim h1 h2.le, wim', fun h1 h2 _ => wim h1.le h2.ge, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩

/-- `y²` near `r²`, and `y` not near `-r`: then `y` is near `r`, with half the relative error. -/
lemma near_root {y r : ℂ} {δ : ℝ} (r0 : 0 < ‖r‖) (d1 : δ ≤ 1 / 100)
    (h : ‖y * y - r * r‖ ≤ δ * (‖r‖ * ‖r‖)) (side : ‖r‖ * (3 / 8) ≤ ‖y + r‖) :
    ‖y - r‖ ≤ δ / 2 * (1 + 2 * δ) * ‖r‖ := by
  rw [show y * y - r * r = (y - r) * (y + r) by ring, norm_mul] at h
  have tri : 2 * ‖r‖ ≤ ‖y + r‖ + ‖y - r‖ := by
    have := norm_sub_le (y + r) (y - r)
    rw [show y + r - (y - r) = (2 : ℂ) * r by ring, norm_mul, Complex.norm_ofNat] at this
    exact this
  set X := ‖y - r‖
  set Z := ‖y + r‖
  set R := ‖r‖
  have X0 : 0 ≤ X := norm_nonneg _
  have h1 : X ≤ 8 / 3 * δ * R := by
    refine le_of_mul_le_mul_right ?_ (show 0 < R * (3 / 8) by linarith)
    have := mul_le_mul_of_nonneg_left side X0
    linarith
  have h2 : X * (2 - 8 / 3 * δ) ≤ δ * R := by
    refine le_of_mul_le_mul_right ?_ r0
    have := mul_le_mul_of_nonneg_left (show (2 - 8 / 3 * δ) * R ≤ Z by linarith) X0
    linarith
  refine le_of_mul_le_mul_right (h2.trans ?_) (show 0 < 2 - 8 / 3 * δ by linarith)
  have h3 : 0 ≤ δ * δ * (2 / 3 - 8 / 3 * δ) := mul_nonneg (mul_self_nonneg δ) (by linarith)
  have := mul_nonneg h3 r0.le
  linarith

/-- Scaling by `2^-m` twice. -/
lemma twice {x : Float64Val} {m : ℤ} (fx : x.IsFin) (lo : -600 ≤ m) (hi : m ≤ 600)
    (h : |x.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m)| ≤ 4) :
    (fc_ldexp M (fc_ldexp M x (-m)) (-m)).IsFin ∧
      |(fc_ldexp M (fc_ldexp M x (-m)) (-m)).val - x.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m)| ≤ 2 * etaMin := by
  have one : (2 : ℝ) ^ (-m) * (2 : ℝ) ^ m = 1 := by rw [mul2, neg_add_cancel, zpow_zero]
  have η0 := etaMin_nonneg
  have η1 := eta_le_one
  have h1 : |x.val * (2 : ℝ) ^ (-m)| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have e : x.val * (2 : ℝ) ^ (-m) = x.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ m := by
      rw [mul_assoc _ _ ((2 : ℝ) ^ m), one, mul_one]
    rw [e, abs_mul, abs2]
    have := mul_le_mul_of_nonneg_right h (pos2 m).le
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, mul2] at this
    exact this.trans (le2 (by omega))
  have g1 := ldexp_ok (M := M) (y := x) (n := -m) (by omega) (by omega) fx h1
  obtain ⟨-, ex, er⟩ := ldexp_fin (M := M) (by omega) (by omega) g1
  set w := fc_ldexp M x (-m)
  have d : |w.val * (2 : ℝ) ^ (-m) - x.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m)| ≤ etaMin := by
    by_cases c : m ≤ 0
    · rw [ex (unb_up (isFloat64Unbounded_val fx) (by omega)), sub_self, abs_zero]; exact η0
    · rw [← sub_mul, abs_mul, abs2]
      have p1 : (2 : ℝ) ^ (-m) ≤ 1 := by
        have := le2 (show -m ≤ 0 by omega); rwa [zpow_zero] at this
      have := mul_le_mul er p1 (pos2 _).le η0
      linarith
  have h2 : |w.val * (2 : ℝ) ^ (-m)| ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have a1 := tri_diff (w.val * (2 : ℝ) ^ (-m)) (x.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m))
    have a2 := le2 (show (3 : ℤ) ≤ 1000 by norm_num)
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num] at a2
    zlin
  have g2 := ldexp_ok (M := M) (y := w) (n := -m) (by omega) (by omega) g1 h2
  refine ⟨g2, ?_⟩
  have er2 := (ldexp_fin (M := M) (by omega) (by omega) g2).2.2
  have := abs_sub_le (fc_ldexp M w (-m)).val (w.val * (2 : ℝ) ^ (-m)) (x.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m))
  linarith

lemma padd_h_args {a b : Pr} (h : (padd M a b).h.IsFin) : a.h.IsFin ∧ b.h.IsFin := by
  rw [padd_eq, fc_sum_h] at h
  have h1 := (add_rn_isFin_args M h).1
  rw [fc_sum_h] at h1
  exact add_rn_isFin_args M h1

/-- The square of a point as two pairs, from a finite result. -/
lemma square_near {y0 y1 : Float64Val} (h0 : (times M y0 y1 y0 y1).1.h.IsFin) (h1 : (times M y0 y1 y0 y1).2.h.IsFin) :
    y0.IsFin ∧ y1.IsFin ∧ (times M y0 y1 y0 y1).1.Ok ∧ (times M y0 y1 y0 y1).2.Ok ∧
    |(times M y0 y1 y0 y1).1.val - (y0.val * y0.val - y1.val * y1.val)|
      ≤ 4 * u ^ 2 * (y0.val * y0.val + y1.val * y1.val) + 2 * etaMin ∧
    |(times M y0 y1 y0 y1).2.val - (y0.val * y1.val + y1.val * y0.val)|
      ≤ 4 * u ^ 2 * (y0.val * y0.val + y1.val * y1.val) + 2 * etaMin := by
  unfold times at h0 h1 ⊢
  dsimp only at h0 h1 ⊢
  obtain ⟨a0, a1⟩ := padd_h_args h0
  obtain ⟨b0, b1⟩ := padd_h_args h1
  have a1' : (fc_prod M y1 y1).h.IsFin := isFin_neg_iff.1 a1
  obtain ⟨fy0, -, o1, e1, -⟩ := fc_prod_of_fin a0
  obtain ⟨fy1, -, o2, e2, -⟩ := fc_prod_of_fin a1'
  obtain ⟨-, -, o3, e3, -⟩ := fc_prod_of_fin b0
  obtain ⟨-, -, o4, e4, -⟩ := fc_prod_of_fin b1
  obtain ⟨-, -, ok1, d1⟩ := padd_of_fin (M := M) o1.small (pneg_ok o2).small h0
  obtain ⟨-, -, ok2, d2⟩ := padd_of_fin (M := M) o3.small o4.small h1
  refine ⟨fy0, fy1, ok1, ok2, ?_, ?_⟩
  all_goals
    have η0 := etaMin_nonneg
    have uu : 4 * u ^ 2 ≤ 1 / 10 := by unfold u; norm_num
    have uu0 : 0 ≤ 4 * u ^ 2 := by positivity
    have n0 := mul_self_nonneg y0.val
    have n1 := mul_self_nonneg y1.val
  · rw [pneg_val, abs_neg] at d1
    have g1 := tri_diff (fc_prod M y0 y0).val (y0.val * y0.val)
    have g2 := tri_diff (fc_prod M y1 y1).val (y1.val * y1.val)
    rw [abs_of_nonneg n0] at g1
    rw [abs_of_nonneg n1] at g2
    have g3 := mul_le_mul_of_nonneg_left (show |(fc_prod M y0 y0).val| + |(fc_prod M y1 y1).val|
      ≤ y0.val * y0.val + y1.val * y1.val + etaMin by linarith) uu0
    have g4 := mul_le_mul_of_nonneg_right uu η0
    have g5 := abs_sub_le (padd M (fc_prod M y0 y0) (pneg (fc_prod M y1 y1))).val
      ((fc_prod M y0 y0).val + -(fc_prod M y1 y1).val) (y0.val * y0.val - y1.val * y1.val)
    have g6 : |(fc_prod M y0 y0).val + -(fc_prod M y1 y1).val - (y0.val * y0.val - y1.val * y1.val)| ≤ etaMin := by
      rw [show (fc_prod M y0 y0).val + -(fc_prod M y1 y1).val - (y0.val * y0.val - y1.val * y1.val)
        = ((fc_prod M y0 y0).val - y0.val * y0.val) - ((fc_prod M y1 y1).val - y1.val * y1.val) by ring]
      exact (tri_sub _ _).trans (by linarith)
    linarith
  · have g1 := tri_diff (fc_prod M y0 y1).val (y0.val * y1.val)
    have g2 := tri_diff (fc_prod M y1 y0).val (y1.val * y0.val)
    have am : |y0.val * y1.val| ≤ (y0.val * y0.val + y1.val * y1.val) / 2 := by
      rw [abs_le]
      constructor
      · have := mul_self_nonneg (y0.val + y1.val); linarith
      · have := mul_self_nonneg (y0.val - y1.val); linarith
    rw [mul_comm y1.val y0.val] at g2 e4 ⊢
    have g3 := mul_le_mul_of_nonneg_left (show |(fc_prod M y0 y1).val| + |(fc_prod M y1 y0).val|
      ≤ y0.val * y0.val + y1.val * y1.val + etaMin by linarith) uu0
    have g4 := mul_le_mul_of_nonneg_right uu η0
    have g5 := abs_sub_le (padd M (fc_prod M y0 y1) (fc_prod M y1 y0)).val
      ((fc_prod M y0 y1).val + (fc_prod M y1 y0).val) (y0.val * y1.val + y0.val * y1.val)
    have g6 : |(fc_prod M y0 y1).val + (fc_prod M y1 y0).val - (y0.val * y1.val + y0.val * y1.val)| ≤ etaMin := by
      rw [show (fc_prod M y0 y1).val + (fc_prod M y1 y0).val - (y0.val * y1.val + y0.val * y1.val)
        = ((fc_prod M y0 y1).val - y0.val * y1.val) + ((fc_prod M y1 y0).val - y0.val * y1.val) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    linarith

/-- What a passed entry says of `y²`, against a point `c` with a modulus between 1 and 8. -/
lemma square_pass {y0 y1 z0 z1 lim : Float64Val} {c0 c1 : ℝ} (hl : Lim lim) (fz0 : z0.IsFin) (fz1 : z1.IsFin)
    (e0 : |z0.val - c0| ≤ 2 * etaMin) (e1 : |z1.val - c1| ≤ 2 * etaMin) (hc0 : |c0| ≤ 4) (hc1 : |c1| ≤ 4)
    (N1 : 1 ≤ ‖(⟨c0, c1⟩ : ℂ)‖)
    (h : (judge (M.div_rn (fc_left M (times M y0 y1 y0 y1).1 (times M y0 y1 y0 y1).2 z0 z1)
      (M.mul_rn float64Two (size_of M z0 z1))) lim).code = .pass) :
    ∃ v : Float64Val, (judge (M.div_rn (fc_left M (times M y0 y1 y0 y1).1 (times M y0 y1 y0 y1).2 z0 z1)
      (M.mul_rn float64Two (size_of M z0 z1))) lim).v = v ∧ v.IsFin ∧ 0 ≤ v.val ∧ v.val ≤ lim.val ∧
      y0.IsFin ∧ y1.IsFin ∧
      ‖(⟨y0.val, y1.val⟩ : ℂ) * ⟨y0.val, y1.val⟩ - ⟨c0, c1⟩‖
        ≤ 2 * (v.val * (1 + (2 : ℝ) ^ (-42 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ)) * ‖(⟨c0, c1⟩ : ℂ)‖ := by
  have u0 := u_nonneg
  have us := u_small
  have η0 := etaMin_nonneg
  have η1 : etaMin ≤ (2 : ℝ) ^ (-120 : ℤ) := eta_tiny.trans (le2 (by norm_num))
  have e120 : (2 : ℝ) ^ (-120 : ℤ) ≤ 1 / 100 := by norm_num
  have e500 : (2 : ℝ) ^ (-500 : ℤ) ≤ (2 : ℝ) ^ (-120 : ℤ) := le2 (by norm_num)
  have e497 : (2 : ℝ) ^ (-497 : ℤ) ≤ (2 : ℝ) ^ (-120 : ℤ) := le2 (by norm_num)
  set N := ‖(⟨c0, c1⟩ : ℂ)‖ with hN
  -- the divisor
  have fs := size_ok (M := M) fz0 fz1 (by have := tri_diff z0.val c0; zlin) (by have := tri_diff z1.val c1; zlin)
  obtain ⟨-, -, s0, se⟩ := size_spec fs
  set s := size_of M z0 z1
  have zn : Real.sqrt (z0.val ^ 2 + z1.val ^ 2) = ‖(⟨z0.val, z1.val⟩ : ℂ)‖ := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  rw [zn] at se
  set Nz := ‖(⟨z0.val, z1.val⟩ : ℂ)‖
  have dz : ‖(⟨z0.val, z1.val⟩ : ℂ) - ⟨c0, c1⟩‖ ≤ 4 * etaMin := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  have dN := abs_le.1 ((abs_norm_sub_norm_le (⟨z0.val, z1.val⟩ : ℂ) ⟨c0, c1⟩).trans dz)
  have N8 : N ≤ 8 := (norm_le_parts c0 c1).trans (by linarith)
  obtain ⟨se1, se2⟩ := abs_le.1 se
  have uNz := u_umul (show 0 ≤ Nz from norm_nonneg _)
  have s1 : 1 / 2 ≤ s.val := by zlin [dN.1, dN.2]
  have s2 : s.val ≤ N * (1 + 5 * u) := by
    have a1 := mul_le_mul_of_nonneg_left (show Nz ≤ N + 4 * etaMin by zlin [dN.2]) (show 0 ≤ 1 + 4 * u by linarith)
    have a2 := mul_le_mul_of_nonneg_left N1 u0
    have a3 : 10 * (2 : ℝ) ^ (-120 : ℤ) ≤ u := by unfold u; norm_num
    have a4 := mul_le_mul_of_nonneg_right (show 4 * u ≤ 1 by linarith) η0
    zlin
  have s9 : s.val ≤ 9 := by
    have := mul_le_mul N8 (show 1 + 5 * u ≤ 9 / 8 by linarith) (by linarith) (by norm_num)
    linarith
  have fD : (M.mul_rn float64Two s).IsFin := mul_fin isFin_float64Two fs (by
    rw [val_float64Two, abs_of_nonneg (by linarith)]
    exact le_trans (show 2 * s.val ≤ 10 ^ 100 by linarith [show (18 : ℝ) ≤ 10 ^ 100 by norm_num]) ten_pow_100_le_omegaMax)
  have eD := mul_rn_abs_err M fD
  rw [val_float64Two, abs_of_nonneg (show 0 ≤ 2 * s.val by linarith)] at eD
  obtain ⟨eD1, eD2⟩ := abs_le.1 eD
  have us' := u_umul s0
  set D := M.mul_rn float64Two s
  have D0 : 0 < D.val := by zlin
  have D2 : D.val ≤ 2 * N * (1 + 8 * u) := by
    have a1 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 1 + u by linarith)
    have a2 := mul_le_mul_of_nonneg_left N1 u0
    have a3 : 10 * (2 : ℝ) ^ (-120 : ℤ) ≤ u := by unfold u; norm_num
    have a4 : (1 + u) * (1 + 5 * u) ≤ 1 + 7 * u := by unfold u; norm_num
    have a5 := mul_le_mul_of_nonneg_left a4 (show 0 ≤ N by linarith)
    zlin
  -- the distance
  obtain ⟨fl, ev, fv, v0, vl, l0, lb⟩ := vq hl (show NonNegOrInf (fc_left M _ _ z0 z1) from nni_sqrt _) fD D0 h
  refine ⟨_, ev, fv, v0, vl, ?_⟩
  have fl' := fl
  unfold fc_left at fl'
  obtain ⟨g0, g1, -⟩ := size_spec fl'
  obtain ⟨fy0, fy1, ok0, ok1, d0, d1⟩ := square_near (padd_h_args g0).1 (padd_h_args g1).1
  refine ⟨fy0, fy1, ?_⟩
  obtain ⟨-, -, -, -, -, dl⟩ := left_spec ok0.small ok1.small fl
  set l := (fc_left M (times M y0 y1 y0 y1).1 (times M y0 y1 y0 y1).2 z0 z1).val
  set v := (M.div_rn (fc_left M (times M y0 y1 y0 y1).1 (times M y0 y1 y0 y1).2 z0 z1) D).val
  set A := (times M y0 y1 y0 y1).1.val
  set B := (times M y0 y1 y0 y1).2.val
  set P := y0.val * y0.val - y1.val * y1.val with hP
  set Q := y0.val * y1.val + y1.val * y0.val with hQ
  have yy : (⟨y0.val, y1.val⟩ : ℂ) * ⟨y0.val, y1.val⟩ = ⟨P, Q⟩ := Complex.ext (by simp [hP]) (by simp [hQ])
  set W := y0.val * y0.val + y1.val * y1.val with hW
  have W0 : 0 ≤ W := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have nyy : ‖(⟨P, Q⟩ : ℂ)‖ = W := by
    rw [← yy, norm_mul, Complex.norm_eq_sqrt_sq_add_sq, Real.mul_self_sqrt (by positivity), hW]; ring
  have PW : |P| ≤ W := by rw [← nyy]; exact Complex.abs_re_le_norm ⟨P, Q⟩
  have QW : |Q| ≤ W := by rw [← nyy]; exact Complex.abs_im_le_norm ⟨P, Q⟩
  rw [yy]
  set F := ‖(⟨P, Q⟩ : ℂ) - ⟨c0, c1⟩‖ with hF
  have F0 : 0 ≤ F := norm_nonneg _
  have WF : W ≤ N + F := by
    have := norm_le_insert' (⟨P, Q⟩ : ℂ) ⟨c0, c1⟩
    rw [nyy] at this; exact this
  have split : (⟨P, Q⟩ : ℂ) - ⟨c0, c1⟩ = ⟨A - z0.val, B - z1.val⟩ + ⟨(z0.val - c0) - (A - P), (z1.val - c1) - (B - Q)⟩ := by
    apply Complex.ext <;> simp <;> ring
  have F1 : F ≤ l * (1 + (2 : ℝ) ^ (-44 : ℤ)) + 20 * (2 : ℝ) ^ (-120 : ℤ) + (2 : ℝ) ^ (-98 : ℤ) * W := by
    rw [hF, split]
    refine (norm_add_le _ _).trans ?_
    have a1 := norm_le_parts ((z0.val - c0) - (A - P)) ((z1.val - c1) - (B - Q))
    have a2 := tri_sub (z0.val - c0) (A - P)
    have a3 := tri_sub (z1.val - c1) (B - Q)
    have a4 := tri_diff A P
    have a5 := tri_diff B Q
    have a6 : 4 * u ^ 2 * W ≤ 1 / 10 * W := mul_le_mul_of_nonneg_right (by unfold u; norm_num) W0
    have a7 := mul_le_mul_of_nonneg_left (show |A| + |B| ≤ 3 * W + 4 * etaMin by linarith) (pos2 (-100)).le
    have a8 : 8 * u ^ 2 + 3 * (2 : ℝ) ^ (-100 : ℤ) ≤ (2 : ℝ) ^ (-98 : ℤ) := by unfold u; norm_num
    have a9 := mul_le_mul_of_nonneg_right a8 W0
    have a10 : (2 : ℝ) ^ (-100 : ℤ) * etaMin ≤ etaMin :=
      mul_le_of_le_one_left η0 (by norm_num)
    zlin
  set t := (2 : ℝ) ^ (-98 : ℤ) with ht
  have t0 : 0 < t := pos2 _
  have t1 : t ≤ 1 / 100 := by rw [ht]; norm_num
  have L1 : l ≤ (v + etaMin) * (1 + 2 * u) * (2 * N * (1 + 8 * u)) :=
    lb.trans (mul_le_mul_of_nonneg_left D2 (mul_nonneg (by linarith) (by linarith)))
  have L2 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + (2 : ℝ) ^ (-44 : ℤ) by zlin [pos2 (-44)])
  have F2 : F * (1 - t) ≤ (v + etaMin) * (2 * N) * ((1 + 2 * u) * (1 + 8 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ)))
      + 20 * (2 : ℝ) ^ (-120 : ℤ) + t * N := by
    have := mul_le_mul_of_nonneg_left WF t0.le
    zlin
  refine le_of_mul_le_mul_right (F2.trans ?_) (sub_pos.2 (lt_of_le_of_lt t1 (by norm_num)))
  have c1 : (1 + 2 * u) * (1 + 8 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ (1 + (2 : ℝ) ^ (-42 : ℤ)) * (1 - t) := by
    rw [ht]; unfold u; norm_num
  have c2 : (1 + 2 * u) * (1 + 8 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ)) ≤ 2 := by unfold u; norm_num
  have c3 : 4 * (2 : ℝ) ^ (-120 : ℤ) + 20 * (2 : ℝ) ^ (-120 : ℤ) + t ≤ 2 * (2 : ℝ) ^ (-90 : ℤ) * (1 - t) := by
    rw [ht]; norm_num
  have N0 : 0 ≤ N := by linarith
  have b1 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ v * (2 * N) from mul_nonneg v0 (by linarith))
  have b2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ etaMin * (2 * N) from mul_nonneg η0 (by linarith))
  have b3 := mul_le_mul_of_nonneg_right c3 N0
  have b4 := mul_le_mul_of_nonneg_right η1 N0
  have b5 := mul_le_mul_of_nonneg_left N1 (pos2 (-120)).le
  set K := (1 + 2 * u) * (1 + 8 * u) * (1 + (2 : ℝ) ^ (-44 : ℤ))
  set x120 := (2 : ℝ) ^ (-120 : ℤ)
  set x90 := (2 : ℝ) ^ (-90 : ℤ)
  set x42 := (2 : ℝ) ^ (-42 : ℤ)
  clear_value K x120 x90 x42 t
  linarith

/-- The exponent of the root is half of that of the argument, rounded down. -/
lemma half_exp (e : ℤ) : 0 ≤ e - 2 * (if 0 ≤ e then e / 2 else -((-e + 1) / 2)) ∧
    e - 2 * (if 0 ≤ e then e / 2 else -((-e + 1) / 2)) ≤ 1 := by
  split_ifs <;> constructor <;> omega

lemma res_ite {c : Prop} {_ : Decidable c} {x y : Res} {P : Res → Prop} (h1 : c → P x) (h2 : ¬ c → P y) :
    P (if c then x else y) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

theorem row_csqrt : RowCsqrt M := by
  intro a Y lim sa sy hl hsa hsy
  unfold o_csqrt
  by_cases c1 : ¬ a.IsFin
  · simp only [if_pos c1]
    refine ⟨fun h => ?_, fun _ => c1⟩
    split_ifs at h <;> first | exact absurd h accept_not_pass | cases h
  simp only [if_neg c1]
  push Not at c1
  obtain ⟨f1, f2⟩ := c1
  by_cases c2 : feq a.1 float64Zero ∧ feq a.2 float64Zero
  · simp only [if_pos c2]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨⟨h1, h2⟩, b⟩ := exactly_pass h
    obtain ⟨g1, v1⟩ := feq_zero_iff.1 h1
    obtain ⟨g2, v2⟩ := feq_zero_iff.1 h2
    refine ⟨⟨f1, f2⟩, ⟨g1, g2⟩, ?_⟩
    rw [b]
    have a0 : a.val = 0 := Complex.ext (feq_zero_iff.1 c2.1).2 (feq_zero_iff.1 c2.2).2
    have y0 : Y.val = 0 := Complex.ext v1 v2
    have r0 : trueRoot a.val sa = 0 := by
      unfold trueRoot
      rw [a0, if_neg (by simp), Complex.zero_cpow (by norm_num)]
    exact claim_zero hl (by rw [y0, r0, sub_zero, norm_zero]) (norm_nonneg _)
  simp only [if_neg c2]
  by_cases c3 : ¬ Y.IsFin
  · simp only [if_pos c3]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c3]
  push Not at c3
  obtain ⟨fY1, fY2⟩ := c3
  have h0 : a.1.val ≠ 0 ∨ a.2.val ≠ 0 := by
    by_contra c
    push Not at c
    exact c2 ⟨feq_zero_iff.2 ⟨f1, c.1⟩, feq_zero_iff.2 ⟨f2, c.2⟩⟩
  obtain ⟨e, ee, elo, ehi, -, -, -, -, ba, bb, one⟩ := scaled (M := M) f1 f2 h0
  rw [ee]
  obtain ⟨m0, m1⟩ := half_exp e
  generalize (if 0 ≤ e then e / 2 else -((-e + 1) / 2)) = m at m0 m1 ⊢
  have mlo : -600 ≤ m := by omega
  have mhi : m ≤ 600 := by omega
  -- the scaled argument
  have re2 : ∀ x : ℝ, x * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m) = x * (2 : ℝ) ^ (-e) * (2 : ℝ) ^ (e - 2 * m) := by
    intro x
    rw [mul_assoc, mul_assoc, mul2, mul2, show -m + -m = -e + (e - 2 * m) by ring]
  have p1 : 1 ≤ (2 : ℝ) ^ (e - 2 * m) := by
    have := le2 m0; rwa [zpow_zero] at this
  have p2 : (2 : ℝ) ^ (e - 2 * m) ≤ 2 := by
    have := le2 m1; rwa [zpow_one] at this
  have up : ∀ x : ℝ, |x * (2 : ℝ) ^ (-e)| ≤ 2 → |x * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m)| ≤ 4 := by
    intro x hx
    rw [re2, abs_mul, abs2]
    have := mul_le_mul hx p2 (pos2 _).le (by norm_num)
    linarith
  have dn : ∀ x : ℝ, 1 ≤ |x * (2 : ℝ) ^ (-e)| → 1 ≤ |x * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m)| := by
    intro x hx
    rw [re2, abs_mul, abs2]
    have := mul_le_mul hx p1 zero_le_one (abs_nonneg _)
    linarith
  obtain ⟨fz0, ez0⟩ := twice (M := M) f1 mlo mhi (up _ ba)
  obtain ⟨fz1, ez1⟩ := twice (M := M) f2 mlo mhi (up _ bb)
  set z0 := fc_ldexp M (fc_ldexp M a.1 (-m)) (-m)
  set z1 := fc_ldexp M (fc_ldexp M a.2 (-m)) (-m)
  set y0 := fc_ldexp M Y.1 (-m) with hy0
  set y1 := fc_ldexp M Y.2 (-m) with hy1
  set c0 := a.1.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m) with hc0
  set c1 := a.2.val * (2 : ℝ) ^ (-m) * (2 : ℝ) ^ (-m) with hc1
  have N1 : 1 ≤ ‖(⟨c0, c1⟩ : ℂ)‖ := by
    rcases one with h | h
    · exact (dn _ h).trans (Complex.abs_re_le_norm ⟨c0, c1⟩)
    · exact (dn _ h).trans (Complex.abs_im_le_norm ⟨c0, c1⟩)
  refine res_ite (P := fun r => (r.code = .pass → a.IsFin ∧ Y.IsFin ∧
    Claim r.v lim ‖Y.val - trueRoot a.val sa‖ ‖trueRoot a.val sa‖) ∧ (r.code = .notFinite → ¬ a.IsFin))
    (fun _ => ⟨fun h => (by cases h), fun h => by cases h⟩) fun side => ?_
  replace side := not_not.1 side
  refine ⟨fun h => ?_, fun h => absurd h judge_not_nf⟩
  refine ⟨⟨f1, f2⟩, ⟨fY1, fY2⟩, ?_⟩
  obtain ⟨v, ev, fv, v0, vl, fy0, fy1, sq⟩ := square_pass hl fz0 fz1 ez0 ez1 (up _ ba) (up _ bb) N1 h
  rw [ev]
  have η0 := etaMin_nonneg
  have η1 : etaMin ≤ (2 : ℝ) ^ (-120 : ℤ) := eta_tiny.trans (le2 (by norm_num))
  have e120 : (2 : ℝ) ^ (-120 : ℤ) ≤ 1 / 100 := by norm_num
  have ey0 := (ldexp_fin (M := M) (y := Y.1) (n := -m) (by omega) (by omega) fy0).2.2
  have ey1 := (ldexp_fin (M := M) (y := Y.2) (n := -m) (by omega) (by omega) fy1).2.2
  rw [← hy0] at ey0
  rw [← hy1] at ey1
  -- the true root and the scaled one
  obtain ⟨rr, s1, s2, s3, s4, s5⟩ := root_facts a.val sa
  change a.val.re ≤ 0 → 0 < a.2.val → _ at s2
  change 0 < a.1.val → _ at s1
  change a.1.val ≤ 0 → _ at s2
  change a.1.val ≤ 0 → a.2.val < 0 → _ at s3
  change a.1.val < 0 → a.2.val = 0 → _ at s4
  change a.1.val < 0 → a.2.val = 0 → _ at s5
  set r := trueRoot a.val sa
  set σ := (2 : ℝ) ^ (-m) with hσ
  have σ0 : 0 < σ := pos2 _
  set r' : ℂ := ⟨r.re * σ, r.im * σ⟩ with hr'
  have nr : ‖r'‖ = ‖r‖ * σ := norm_up r.re r.im σ0.le
  have rr' : r' * r' = ⟨c0, c1⟩ := by
    have h1 : r.re * r.re - r.im * r.im = a.1.val := by
      have := congrArg Complex.re rr; rwa [Complex.mul_re] at this
    have h2 : r.re * r.im + r.im * r.re = a.2.val := by
      have := congrArg Complex.im rr; rwa [Complex.mul_im] at this
    apply Complex.ext
    · rw [Complex.mul_re, hc0]
      change r.re * σ * (r.re * σ) - r.im * σ * (r.im * σ) = a.1.val * σ * σ
      rw [← h1]; ring
    · rw [Complex.mul_im, hc1]
      change r.re * σ * (r.im * σ) + r.im * σ * (r.re * σ) = a.2.val * σ * σ
      rw [← h2]; ring
  have nn : ‖(⟨c0, c1⟩ : ℂ)‖ = ‖r'‖ * ‖r'‖ := by rw [← rr', norm_mul]
  have r1 : 1 ≤ ‖r'‖ := by
    rw [nn] at N1
    by_contra c
    push Not at c
    have := mul_lt_mul'' c c (norm_nonneg _) (norm_nonneg _)
    linarith
  -- the side
  have re_side : 0 ≤ y0.val → ‖r‖ / 2 ≤ r.re → ‖r'‖ * (3 / 8) ≤ ‖(⟨y0.val, y1.val⟩ : ℂ) + r'‖ := by
    intro h1 h2
    have h3 := mul_le_mul_of_nonneg_right h2 σ0.le
    have h4 := (le_abs_self _).trans (Complex.abs_re_le_norm ((⟨y0.val, y1.val⟩ : ℂ) + r'))
    rw [Complex.add_re] at h4
    change y0.val + r.re * σ ≤ _ at h4
    linarith
  have up_side : -etaMin ≤ y1.val → ‖r‖ / 2 ≤ r.im → ‖r'‖ * (3 / 8) ≤ ‖(⟨y0.val, y1.val⟩ : ℂ) + r'‖ := by
    intro h1 h2
    have h3 := mul_le_mul_of_nonneg_right h2 σ0.le
    have h4 := (le_abs_self _).trans (Complex.abs_im_le_norm ((⟨y0.val, y1.val⟩ : ℂ) + r'))
    rw [Complex.add_im] at h4
    change y1.val + r.im * σ ≤ _ at h4
    zlin
  have dn_side : y1.val ≤ etaMin → ‖r‖ / 2 ≤ -r.im → ‖r'‖ * (3 / 8) ≤ ‖(⟨y0.val, y1.val⟩ : ℂ) + r'‖ := by
    intro h1 h2
    have h3 := mul_le_mul_of_nonneg_right h2 σ0.le
    have h4 := (neg_le_abs _).trans (Complex.abs_im_le_norm ((⟨y0.val, y1.val⟩ : ℂ) + r'))
    rw [Complex.add_im] at h4
    change -(y1.val + r.im * σ) ≤ _ at h4
    zlin
  have z_fin := isFin_float64Zero
  have far : ‖r'‖ * (3 / 8) ≤ ‖(⟨y0.val, y1.val⟩ : ℂ) + r'‖ := by
    split_ifs at side with d1 d2
    · rw [lt_fin z_fin f1, val_float64Zero] at d1
      rw [lt_fin z_fin fy0, val_float64Zero] at side
      exact re_side side.le (s1 d1)
    · rw [lt_fin z_fin f1, val_float64Zero] at d1
      have d2' : a.2.val = 0 := (feq_zero_iff.1 d2).2
      have d3 : a.1.val < 0 := by
        rcases h0 with h | h
        · exact lt_of_le_of_ne (not_lt.1 d1) h
        · exact absurd d2' h
      obtain ⟨-, eq⟩ := side
      obtain ⟨q1, q2⟩ := abs_le.1 ey1
      cases hs : sa with
      | true =>
        have h1 : Y.2.val ≤ 0 := by
          by_contra h
          have := hsy.2 (not_le.1 h)
          rw [eq, hs] at this; cases this
        have h2 := mul_nonneg (neg_nonneg.2 h1) σ0.le
        exact dn_side (by linarith) (s5 d3 d2' hs)
      | false =>
        have h1 : 0 ≤ Y.2.val := by
          by_contra h
          have := hsy.1 (not_le.1 h)
          rw [eq, hs] at this; cases this
        have h2 := mul_nonneg h1 σ0.le
        exact up_side (by linarith) (s4 d3 d2' hs)
    · rw [lt_fin z_fin f1, val_float64Zero] at d1
      have d2' : a.2.val ≠ 0 := fun h => d2 (feq_zero_iff.2 ⟨f2, h⟩)
      obtain ⟨-, -, iff⟩ := side
      rw [lt_fin z_fin fy1, lt_fin z_fin f2, val_float64Zero] at iff
      rcases lt_or_gt_of_ne d2' with h | h
      · have : ¬ 0 < y1.val := fun h' => absurd (iff.1 h') (not_lt.2 h.le)
        exact dn_side (by linarith) (s3 (not_lt.1 d1) h)
      · exact up_side (by linarith [iff.2 h]) (s2 (not_lt.1 d1) h)
  -- from the square to the root
  have v45 : v.val ≤ (2 : ℝ) ^ (-45 : ℤ) := vl.trans hl.near
  set w := v.val * (1 + (2 : ℝ) ^ (-42 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ) with hw
  have w0 : 0 ≤ w := by positivity
  have w1 : w ≤ (2 : ℝ) ^ (-44 : ℤ) := by
    have h1 := mul_le_mul_of_nonneg_right v45 (show 0 ≤ 1 + (2 : ℝ) ^ (-42 : ℤ) by positivity)
    have h2 : (2 : ℝ) ^ (-45 : ℤ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) + (2 : ℝ) ^ (-90 : ℤ) ≤ (2 : ℝ) ^ (-44 : ℤ) := by norm_num
    zlin
  have e44 : (2 : ℝ) ^ (-44 : ℤ) ≤ 1 / 200 := by norm_num
  rw [← rr', norm_mul] at sq
  have res := near_root (δ := 2 * w) (by linarith) (by zlin) sq far
  have main : ‖Y.val - r‖ * σ ≤ (v.val * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-70 : ℤ)) * (‖r‖ * σ) := by
    rw [← nr]
    have split : (⟨(Y.1.val - r.re) * σ, (Y.2.val - r.im) * σ⟩ : ℂ)
        = ((⟨y0.val, y1.val⟩ : ℂ) - r') + ⟨-(y0.val - Y.1.val * σ), -(y1.val - Y.2.val * σ)⟩ := by
      apply Complex.ext
      · simp [hr']; ring
      · simp [hr']; ring
    have n : ‖Y.val - r‖ * σ = ‖(⟨(Y.1.val - r.re) * σ, (Y.2.val - r.im) * σ⟩ : ℂ)‖ := by
      rw [norm_up _ _ σ0.le]; rfl
    rw [n, split]
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_le_parts (-(y0.val - Y.1.val * σ)) (-(y1.val - Y.2.val * σ))
    rw [abs_neg, abs_neg] at h1
    have h2 : 2 * w / 2 * (1 + 2 * (2 * w)) ≤ v.val * (1 + (2 : ℝ) ^ (-40 : ℤ)) + (2 : ℝ) ^ (-80 : ℤ) := by
      have g1 := mul_le_mul_of_nonneg_left (show 1 + 4 * w ≤ 1 + 4 * (2 : ℝ) ^ (-44 : ℤ) by zlin) w0
      have g2 : (1 + (2 : ℝ) ^ (-42 : ℤ)) * (1 + 4 * (2 : ℝ) ^ (-44 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) := by norm_num
      have g3 : (2 : ℝ) ^ (-90 : ℤ) * (1 + 4 * (2 : ℝ) ^ (-44 : ℤ)) ≤ (2 : ℝ) ^ (-80 : ℤ) := by norm_num
      have g4 := mul_le_mul_of_nonneg_left g2 v0
      have g5 : w * (1 + 4 * (2 : ℝ) ^ (-44 : ℤ))
          = v.val * ((1 + (2 : ℝ) ^ (-42 : ℤ)) * (1 + 4 * (2 : ℝ) ^ (-44 : ℤ)))
            + (2 : ℝ) ^ (-90 : ℤ) * (1 + 4 * (2 : ℝ) ^ (-44 : ℤ)) := by rw [hw]; ring
      have g6 : 2 * w / 2 * (1 + 2 * (2 * w)) = w * (1 + 4 * w) := by ring
      rw [g6]
      rw [g5] at g1
      zlin
    have h3 := res.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg r'))
    have h4 := mul_le_mul_of_nonneg_left r1 (pos2 (-120)).le
    have h5 : (2 : ℝ) ^ (-80 : ℤ) + 2 * (2 : ℝ) ^ (-120 : ℤ) ≤ (2 : ℝ) ^ (-70 : ℤ) := by norm_num
    have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg r')
    zlin
  refine mkClaim fv v0 vl (a := (2 : ℝ) ^ (-40 : ℤ)) (b := (2 : ℝ) ^ (-70 : ℤ)) ?_ (norm_nonneg _)
    (le2 (by norm_num)) (le2 (by norm_num))
  refine le_of_mul_le_mul_right ?_ σ0
  rw [mul_assoc]; exact main

end Common.FunctionCheck

#print axioms Common.FunctionCheck.row_cexp
#print axioms Common.FunctionCheck.row_csin
#print axioms Common.FunctionCheck.row_csqrt
