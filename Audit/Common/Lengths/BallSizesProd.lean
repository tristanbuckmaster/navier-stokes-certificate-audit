import Audit.Common.Lengths.BallSizesOps

/-!
# Sizes: the operations without growth, the product, the product with a number, the inverse

`Common/Lengths.md`, section 3.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

private lemma zs (m n : ℤ) : (2 : ℝ) ^ m * 2 ^ n = 2 ^ (m + n) := (zpow_add₀ two_ne_zero m n).symm

/-! ### Sign, conjugate, parts, factor `i`: no growth -/

private lemma fin_neg {x : Float64Val} (h : x.IsFin) : x.neg.IsFin ∧ |x.neg.val| = |x.val| :=
  ⟨isFin_neg_iff.2 h, by rw [val_neg, abs_neg]⟩

private lemma zero_abs : |float64Zero.val| = 0 := by
  change |(0 : ℝ)| = 0; simp

lemma neg_R_size {a : RealBall} {A : ℝ} (ha : BoundR a A) : BoundR (ball_neg_R a) A := by
  obtain ⟨f1, f2, f3, r0, hs⟩ := ha
  rw [ball_neg_R_def]
  refine ⟨(fin_neg f1).1, (fin_neg f2).1, f3, r0, ?_⟩
  unfold sizeR at hs ⊢
  rwa [(fin_neg f1).2, (fin_neg f2).2]

lemma neg_C_size {a : ComplexBall} {A : ℝ} (ha : BoundC a A) : BoundC (ball_neg_C a) A := by
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  rw [ball_neg_C_def]
  refine ⟨(fin_neg f1).1, (fin_neg f2).1, (fin_neg f3).1, (fin_neg f4).1, f5, r0, ?_⟩
  unfold sizeC at hs ⊢
  rwa [(fin_neg f1).2, (fin_neg f2).2, (fin_neg f3).2, (fin_neg f4).2]

lemma conj_C_size {a : ComplexBall} {A : ℝ} (ha : BoundC a A) : BoundC (ball_conj_C a) A := by
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  rw [ball_conj_C_def]
  refine ⟨f1, f2, (fin_neg f3).1, (fin_neg f4).1, f5, r0, ?_⟩
  unfold sizeC at hs ⊢
  rwa [(fin_neg f3).2, (fin_neg f4).2]

lemma re_R_size {a : RealBall} {A : ℝ} (ha : BoundR a A) : BoundR (ball_re_R a) A := by
  rwa [ball_re_R_def]

lemma re_C_size {a : ComplexBall} {A : ℝ} (ha : BoundC a A) : BoundR (ball_re_C a) A := by
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  rw [ball_re_C_def]
  refine ⟨f1, f2, f5, r0, ?_⟩
  unfold sizeC at hs
  unfold sizeR
  have := abs_nonneg a.ihi.val
  have := abs_nonneg a.ilo.val
  dsimp only
  linarith

lemma im_size {a : ComplexBall} {A : ℝ} (ha : BoundC a A) : BoundR (ball_im a) A := by
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  rw [ball_im_def]
  refine ⟨f3, f4, f5, r0, ?_⟩
  unfold sizeC at hs
  unfold sizeR
  have := abs_nonneg a.hi.val
  have := abs_nonneg a.lo.val
  dsimp only
  linarith

lemma times_i_R_size {a : RealBall} {A : ℝ} (ha : BoundR a A) : BoundC (ball_times_i_R a) A := by
  obtain ⟨f1, f2, f3, r0, hs⟩ := ha
  rw [ball_times_i_R_def]
  refine ⟨trivial, trivial, f1, f2, f3, r0, ?_⟩
  unfold sizeR at hs
  unfold sizeC
  dsimp only
  rw [zero_abs]; linarith

lemma times_i_C_size {a : ComplexBall} {A : ℝ} (ha : BoundC a A) : BoundC (ball_times_i_C a) A := by
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  rw [ball_times_i_C_def]
  refine ⟨(fin_neg f3).1, (fin_neg f4).1, f1, f2, f5, r0, ?_⟩
  unfold sizeC at hs ⊢
  dsimp only
  rw [(fin_neg f3).2, (fin_neg f4).2]; linarith

lemma to_complex_C_size {a : ComplexBall} {A : ℝ} (ha : BoundC a A) : BoundC (ball_to_complex_C a) A := by
  rwa [ball_to_complex_C_def]

lemma to_complex_R_size {a : RealBall} {A : ℝ} (ha : BoundR a A) : BoundC (ball_to_complex_R a) A := by
  obtain ⟨f1, f2, f3, r0, hs⟩ := ha
  rw [ball_to_complex_R_def]
  refine ⟨f1, f2, trivial, trivial, f3, r0, ?_⟩
  unfold sizeR at hs
  unfold sizeC
  dsimp only
  rw [zero_abs]; linarith

/-! ### The radius of a product -/

lemma mid_bound_le (M : ArithModel) {m : Float64Val} {Mm : ℝ} (hm : Up m Mm) (h : Mm ≤ P500) :
    Up (mid_bound M m) ((1 + 5 * u) * (Mm + etaMin)) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have m0 := hm.nonneg
  have c : Up float64Pow2Neg52 (2 * u) := by
    have e : float64Pow2Neg52.val = 2 * u := by
      change (2 : ℝ) ^ (-52 : ℤ) = 2 * (2 : ℝ) ^ (-53 : ℤ)
      rw [show (-52 : ℤ) = 1 + -53 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    exact ⟨trivial, by rw [e]; linarith, e.le⟩
  have p500 := P500_pos
  have big500 := four_P500_le_big
  have x : Mm * (2 * u) ≤ P500 * 1 := mul_le_mul h (by linarith only [u1]) (by positivity) p500.le
  obtain ⟨t, -⟩ := fma_ru_up M hm c hm (by linarith only [x, h, big500, p500])
  rw [mid_bound_def]
  refine t.mono ?_
  have k : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 5 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
  have e : (1 + 2 * u) * (Mm * (2 * u) + Mm) = (1 + 2 * u) * (1 + 2 * u) * Mm := by ring
  rw [e]
  have a := mul_le_mul_of_nonneg_right k m0
  have b : (1 : ℝ) * etaMin ≤ (1 + 5 * u) * etaMin := mul_le_mul_of_nonneg_right (by linarith only [u0]) η0.le
  linarith only [a, b]

lemma product_radius_le (M : ArithModel) {ma ra mb rb c : Float64Val} {Ma Ra Mb Rb C : ℝ} (h1 : Up ma Ma)
    (h2 : Up ra Ra) (h3 : Up mb Mb) (h4 : Up rb Rb) (h5 : Up c C) (b1 : Ma ≤ 4 * P400) (b2 : Ra ≤ 4 * P400)
    (b3 : Mb ≤ 4 * P400) (b4 : Rb ≤ 4 * P400) (b5 : C ≤ 2 ^ (-100 : ℤ)) :
    Up (product_radius M ma ra mb rb c) ((1 + 20 * u) * (Ma * Mb * C + Ma * Rb + Mb * Ra + Ra * Rb)
      + Q998 * (1 + Ma + Mb + Ra + Rb)) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have η1 := eta_le_one
  have m0 := h1.nonneg
  have r0 := h2.nonneg
  have n0 := h3.nonneg
  have s0 := h4.nonneg
  have c0 := h5.nonneg
  have C1 : C ≤ 1 := b5.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  have p400 := one_le_P400
  have p400' := P400_pos
  have sq := P400_sq
  have p800 := P800_pos
  have p400800 := P400_le_P800
  have big800 := mul_P800_le_big
  have b500 := four_P400_le_P500
  set k := 1 + 2 * u with hk
  set t := 1 + 5 * u with ht
  set Ma' := Ma + etaMin with hMa
  set Mb' := Mb + etaMin with hMb
  set Rb' := Rb + etaMin with hRb
  set τ := Q1000 + etaMin with hτ
  have k1 : 1 ≤ k := by linarith only [hk, u0]
  have k2 : k ≤ 2 := by linarith only [hk, u1]
  have t1 : 1 ≤ t := by linarith only [ht, u0]
  have t2 : t ≤ 2 := by linarith only [ht, u1]
  have Ma'0 : 0 ≤ Ma' := add_nonneg m0 η0.le
  have Mb'0 : 0 ≤ Mb' := add_nonneg n0 η0.le
  have Rb'0 : 0 ≤ Rb' := add_nonneg s0 η0.le
  have Ma'1 : Ma' ≤ 5 * P400 := by linarith only [hMa, b1, η1, p400]
  have Mb'1 : Mb' ≤ 5 * P400 := by linarith only [hMb, b3, η1, p400]
  have Rb'1 : Rb' ≤ 5 * P400 := by linarith only [hRb, b4, η1, p400]
  have A := mid_bound_le M h1 (b1.trans b500)
  have B := mid_bound_le M h3 (b3.trans b500)
  rw [← ht, ← hMa] at A
  rw [← ht, ← hMb] at B
  have tM : t * Mb' ≤ 10 * P400 := by
    have := mul_le_mul t2 Mb'1 Mb'0 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this]
  have tMa : t * Ma' ≤ 10 * P400 := by
    have := mul_le_mul t2 Ma'1 Ma'0 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this]
  have tM0 : 0 ≤ t * Mb' := mul_nonneg (by linarith only [t1]) Mb'0
  have tMa0 : 0 ≤ t * Ma' := mul_nonneg (by linarith only [t1]) Ma'0
  -- `fma_ru B c rb`
  have x1 : t * Mb' * C ≤ 10 * P400 := by
    have := mul_le_mul tM C1 c0 (by linarith only [p400'] : (0 : ℝ) ≤ 10 * P400)
    linarith only [this]
  have X := (fma_ru_up M B h5 h4 (by linarith only [x1, b4, big800, p400800, p800])).1
  have X' : Up (M.fma_ru (mid_bound M mb) c rb) (k * (t * Mb' * C + Rb')) := by
    refine X.mono ?_
    rw [← hk, hRb]
    have : 1 * etaMin ≤ k * etaMin := mul_le_mul_of_nonneg_right k1 η0.le
    linarith only [this]
  -- `add_ru B rb`
  have Y := (add_ru_up M B h4 (by linarith only [tM, b4, big800, p400800, p800])).1
  have Y' : Up (M.add_ru (mid_bound M mb) rb) (k * (t * Mb' + Rb')) := by
    refine Y.mono ?_
    rw [← hk, hRb]
    have : 1 * etaMin ≤ k * etaMin := mul_le_mul_of_nonneg_right k1 η0.le
    linarith only [this]
  -- `fma_ru Y ra 2^-1000`
  have c1000 : Up float64Pow2Neg1000 Q1000 := ⟨trivial, Q1000_pos.le, le_rfl⟩
  have q1000 := Q1000_le_one
  have Yb : k * (t * Mb' + Rb') ≤ 30 * P400 := by
    have := mul_le_mul k2 (show t * Mb' + Rb' ≤ 15 * P400 by linarith only [tM, Rb'1])
      (add_nonneg tM0 Rb'0) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this]
  have x2 : k * (t * Mb' + Rb') * Ra ≤ 120 * P800 := by
    have := mul_le_mul Yb b2 r0 (by linarith only [p400'] : (0 : ℝ) ≤ 30 * P400)
    rw [show 30 * P400 * (4 * P400) = 120 * (P400 * P400) by ring, sq] at this
    exact this
  have Z := (fma_ru_up M Y' h2 c1000 (by linarith only [x2, q1000, p400800, p400, big800, p800])).1
  have Z' : Up (M.fma_ru (M.add_ru (mid_bound M mb) rb) ra float64Pow2Neg1000) (k * (k * (t * Mb' + Rb') * Ra + τ)) := by
    refine Z.mono ?_
    rw [← hk, hτ]
    have : 1 * etaMin ≤ k * etaMin := mul_le_mul_of_nonneg_right k1 η0.le
    linarith only [this]
  -- the outer operation
  have xb : k * (t * Mb' * C + Rb') ≤ 30 * P400 := by
    have := mul_le_mul k2 (show t * Mb' * C + Rb' ≤ 15 * P400 by linarith only [x1, Rb'1])
      (add_nonneg (mul_nonneg tM0 c0) Rb'0) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this]
  have x3 : t * Ma' * (k * (t * Mb' * C + Rb')) ≤ 300 * P800 := by
    have := mul_le_mul tMa xb (mul_nonneg (by linarith only [k1]) (add_nonneg (mul_nonneg tM0 c0) Rb'0))
      (by linarith only [p400'] : (0 : ℝ) ≤ 10 * P400)
    rw [show 10 * P400 * (30 * P400) = 300 * (P400 * P400) by ring, sq] at this
    exact this
  have x4 : k * (k * (t * Mb' + Rb') * Ra + τ) ≤ 244 * P800 := by
    have τ1 : τ ≤ 2 := by linarith only [hτ, q1000, η1]
    have p1 : (1 : ℝ) ≤ P800 := p400.trans p400800
    have := mul_le_mul k2 (show k * (t * Mb' + Rb') * Ra + τ ≤ 122 * P800 by linarith only [x2, τ1, p1])
      (add_nonneg (mul_nonneg (mul_nonneg (by linarith only [k1]) (add_nonneg tM0 Rb'0)) r0)
        (by rw [hτ]; exact add_nonneg Q1000_pos.le η0.le)) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this]
  have R := (fma_ru_up M A X' Z' (by linarith only [x3, x4, big800, p800])).1
  rw [product_radius_def]
  refine R.mono ?_
  -- the arithmetic
  set main := Ma * Mb * C + Ma * Rb + Mb * Ra + Ra * Rb with hmain
  set S := 1 + Ma + Mb + Ra + Rb with hS
  have main0 : 0 ≤ main := by rw [hmain]; positivity
  have S1 : 1 ≤ S := by linarith only [hS, m0, n0, r0, s0]
  set W := Ma' * Mb' * C + Ma' * Rb' + (Mb' + Rb') * Ra + τ + etaMin with hW
  have τ0 : 0 ≤ τ := by rw [hτ]; exact add_nonneg Q1000_pos.le η0.le
  have step : k * (t * Ma' * (k * (t * Mb' * C + Rb')) + k * (k * (t * Mb' + Rb') * Ra + τ)) + etaMin
      ≤ k ^ 3 * t ^ 2 * W := by
    have k0 : 0 ≤ k := by linarith only [k1]
    have t0 : 0 ≤ t := by linarith only [t1]
    have e1 : k * (t * Ma' * (k * (t * Mb' * C + Rb'))) ≤ k ^ 3 * t ^ 2 * (Ma' * Mb' * C + Ma' * Rb') := by
      have inner : t * Mb' * C + Rb' ≤ t * (Mb' * C + Rb') := by
        have := mul_le_mul_of_nonneg_right t1 Rb'0
        linarith only [this, show t * (Mb' * C + Rb') = t * Mb' * C + t * Rb' by ring]
      have h1 : k * (t * Ma' * (k * (t * Mb' * C + Rb'))) ≤ k * (t * Ma' * (k * (t * (Mb' * C + Rb')))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inner k0) tMa0) k0
      refine h1.trans ?_
      have h2 : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ k1 (by norm_num)
      have h3 : 0 ≤ t ^ 2 * (Ma' * Mb' * C + Ma' * Rb') :=
        mul_nonneg (sq_nonneg t) (add_nonneg (mul_nonneg (mul_nonneg Ma'0 Mb'0) c0) (mul_nonneg Ma'0 Rb'0))
      have := mul_le_mul_of_nonneg_right h2 h3
      refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
    have e2 : k * (k * (k * (t * Mb' + Rb') * Ra + τ)) + etaMin
        ≤ k ^ 3 * t ^ 2 * ((Mb' + Rb') * Ra + τ + etaMin) := by
      have inner : t * Mb' + Rb' ≤ t * (Mb' + Rb') := by
        have := mul_le_mul_of_nonneg_right t1 Rb'0
        linarith only [this, show t * (Mb' + Rb') = t * Mb' + t * Rb' by ring]
      have h1 : k * (k * (k * (t * Mb' + Rb') * Ra + τ)) ≤ k * (k * (k * (t * (Mb' + Rb')) * Ra + τ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) k0) k0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left inner k0) r0
      have h2 : k * (k * (k * (t * (Mb' + Rb')) * Ra + τ)) = k ^ 3 * t * ((Mb' + Rb') * Ra) + k ^ 2 * τ := by ring
      have h3 : k ^ 3 * t ≤ k ^ 3 * t ^ 2 :=
        mul_le_mul_of_nonneg_left (by have := pow_le_pow_right₀ t1 (show 1 ≤ 2 by norm_num); simpa using this)
          (pow_nonneg k0 3)
      have h4 : k ^ 2 ≤ k ^ 3 * t ^ 2 := by
        have a : k ^ 2 ≤ k ^ 3 := pow_le_pow_right₀ k1 (by norm_num)
        exact a.trans (le_mul_of_one_le_right (pow_nonneg k0 3) (one_le_pow₀ t1))
      have h5 : 1 ≤ k ^ 3 * t ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ k1) (one_le_pow₀ t1)
      have q1 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (add_nonneg Mb'0 Rb'0) r0)
      have q2 := mul_le_mul_of_nonneg_right h4 τ0
      have q3 := mul_le_mul_of_nonneg_right h5 η0.le
      have e : k ^ 3 * t ^ 2 * ((Mb' + Rb') * Ra + τ + etaMin)
          = k ^ 3 * t ^ 2 * ((Mb' + Rb') * Ra) + k ^ 3 * t ^ 2 * τ + k ^ 3 * t ^ 2 * etaMin := by ring
      rw [e]
      linarith only [h1, h2, q1, q2, q3]
    have e : k ^ 3 * t ^ 2 * W = k ^ 3 * t ^ 2 * (Ma' * Mb' * C + Ma' * Rb')
        + k ^ 3 * t ^ 2 * ((Mb' + Rb') * Ra + τ + etaMin) := by rw [hW]; ring
    rw [e, mul_add]
    linarith only [e1, e2]
  refine le_trans step ?_
  have extra : W ≤ main + Q999 * S := by
    have a : Ma' * Mb' * C ≤ Ma * Mb * C + etaMin * (Ma + Mb + 1) := by
      have e : Ma' * Mb' * C = Ma * Mb * C + etaMin * (C * (Ma + Mb + etaMin)) := by rw [hMa, hMb]; ring
      have : C * (Ma + Mb + etaMin) ≤ 1 * (Ma + Mb + 1) :=
        mul_le_mul C1 (by linarith only [η1]) (add_nonneg (add_nonneg m0 n0) η0.le) zero_le_one
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [this]) η0.le)
    have b : Ma' * Rb' ≤ Ma * Rb + etaMin * (Ma + Rb + 1) := by
      have e : Ma' * Rb' = Ma * Rb + etaMin * (Ma + Rb + etaMin) := by rw [hMa, hRb]; ring
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [η1]) η0.le)
    have d : (Mb' + Rb') * Ra = Mb * Ra + Ra * Rb + etaMin * (2 * Ra) := by rw [hMb, hRb]; ring
    have f : etaMin * (Ma + Mb + 1) + etaMin * (Ma + Rb + 1) + etaMin * (2 * Ra) + etaMin + etaMin
        ≤ etaMin * (4 * S) := by
      have e : etaMin * (Ma + Mb + 1) + etaMin * (Ma + Rb + 1) + etaMin * (2 * Ra) + etaMin + etaMin
          = etaMin * (2 * Ma + Mb + Rb + 2 * Ra + 4) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith only [hS, m0, n0, r0, s0]) η0.le
    have g : etaMin * (4 * S) + Q1000 ≤ Q999 * S := by
      have h3 := mul_le_mul_of_nonneg_right mul_eta_le_Q1000 (show 0 ≤ S by linarith only [S1])
      have h4 := mul_le_mul_of_nonneg_left S1 Q1000_pos.le
      rw [Q999_eq]
      linarith only [h3, h4]
    rw [hW, hτ, d]
    linarith only [a, b, f, g, hmain]
  have W0 : 0 ≤ W := by
    rw [hW]
    have := mul_nonneg (mul_nonneg Ma'0 Mb'0) c0
    have := mul_nonneg Ma'0 Rb'0
    have := mul_nonneg (add_nonneg Mb'0 Rb'0) r0
    linarith
  have K : k ^ 3 * t ^ 2 ≤ 1 + 20 * u := by
    rw [hk, ht]
    nlinarith only [u0, u1, mul_nonneg u0 u0, pow_le_pow_left₀ u0 u1 2, pow_le_pow_left₀ u0 u1 3,
      pow_le_pow_left₀ u0 u1 4, pow_le_pow_left₀ u0 u1 5, pow_nonneg u0 3, pow_nonneg u0 4, pow_nonneg u0 5]
  refine (mul_le_mul K extra W0 (by linarith only [u0])).trans ?_
  have e : (1 + 20 * u) * (main + Q999 * S) = (1 + 20 * u) * main + ((1 + 20 * u) * Q999) * S := by ring
  rw [e]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith only [S1]))
  rw [Q998_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [u1]) Q999_pos.le

/-! ### Product -/

/-- The last step of all products: midpoint and radius together. -/
lemma product_total {Pa Pb Ma Mb ra rb A B C mid rad : ℝ} (hA : Pa + ra ≤ A) (hB : Pb + rb ≤ B)
    (ha : Ma ≤ (1 + 3 * u) * Pa + etaMin) (hb : Mb ≤ (1 + 3 * u) * Pb + etaMin) (Pa0 : 0 ≤ Pa) (Pb0 : 0 ≤ Pb)
    (Ma0 : 0 ≤ Ma) (Mb0 : 0 ≤ Mb) (ra0 : 0 ≤ ra) (rb0 : 0 ≤ rb) (C0 : 0 ≤ C) (C1 : C ≤ 2 ^ (-100 : ℤ))
    (hmid : mid ≤ (1 + 20 * u) * (Pa * Pb) + 50 * etaMin)
    (hrad : rad ≤ (1 + 20 * u) * (Ma * Mb * C + Ma * rb + Mb * ra + ra * rb)
      + Q998 * (1 + Ma + Mb + ra + rb)) :
    mid + rad ≤ grow * (A * B) + tiny * (1 + A + B) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have η1 := eta_le_one
  have A0 : 0 ≤ A := le_trans (add_nonneg Pa0 ra0) hA
  have B0 : 0 ≤ B := le_trans (add_nonneg Pb0 rb0) hB
  have PaA : Pa ≤ A := by linarith only [hA, ra0]
  have PbB : Pb ≤ B := by linarith only [hB, rb0]
  have raA : ra ≤ A := by linarith only [hA, Pa0]
  have rbB : rb ≤ B := by linarith only [hB, Pb0]
  have Ma2 : Ma ≤ 2 * Pa + etaMin :=
    ha.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [u1]) Pa0) le_rfl)
  have Mb2 : Mb ≤ 2 * Pb + etaMin :=
    hb.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [u1]) Pb0) le_rfl)
  have q4 : 4 * (2 : ℝ) ^ (-100 : ℤ) ≤ u := by
    unfold u; rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, zs]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have mc : Ma * Mb * C ≤ u * (Pa * Pb) + etaMin * (A + B + 1) := by
    have m : Ma * Mb ≤ (2 * Pa + etaMin) * (2 * Pb + etaMin) :=
      mul_le_mul Ma2 Mb2 Mb0 (by linarith only [Pa0, η0])
    have h1 := mul_le_mul m C1 C0 (mul_nonneg (by linarith only [Pa0, η0]) (by linarith only [Pb0, η0]))
    have e : (2 * Pa + etaMin) * (2 * Pb + etaMin) * 2 ^ (-100 : ℤ)
        = (4 * 2 ^ (-100 : ℤ)) * (Pa * Pb) + etaMin * ((2 * Pa + 2 * Pb + etaMin) * 2 ^ (-100 : ℤ)) := by ring
    have h2 := mul_le_mul_of_nonneg_right q4 (mul_nonneg Pa0 Pb0)
    have h3 : (2 * Pa + 2 * Pb + etaMin) * 2 ^ (-100 : ℤ) ≤ A + B + 1 := by
      have x : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 / 2 := by
        refine le_trans (zpow_le_zpow_right₀ one_le_two (show (-100 : ℤ) ≤ -1 by norm_num)) (by norm_num)
      have := mul_le_mul_of_nonneg_left x (show 0 ≤ 2 * Pa + 2 * Pb + etaMin by linarith only [Pa0, Pb0, η0])
      refine this.trans ?_
      linarith only [PaA, PbB, η1, A0, B0]
    have h4 := mul_le_mul_of_nonneg_left h3 η0.le
    linarith only [h1, e, h2, h4]
  have mr : Ma * rb ≤ (1 + 3 * u) * (Pa * rb) + etaMin * B := by
    refine (mul_le_mul_of_nonneg_right ha rb0).trans ?_
    have := mul_le_mul_of_nonneg_left rbB η0.le
    linarith only [this, show ((1 + 3 * u) * Pa + etaMin) * rb = (1 + 3 * u) * (Pa * rb) + etaMin * rb by ring]
  have ms : Mb * ra ≤ (1 + 3 * u) * (Pb * ra) + etaMin * A := by
    refine (mul_le_mul_of_nonneg_right hb ra0).trans ?_
    have := mul_le_mul_of_nonneg_left raA η0.le
    linarith only [this, show ((1 + 3 * u) * Pb + etaMin) * ra = (1 + 3 * u) * (Pb * ra) + etaMin * ra by ring]
  have inner : Ma * Mb * C + Ma * rb + Mb * ra + ra * rb
      ≤ (1 + 3 * u) * (Pa * rb + Pb * ra + ra * rb) + u * (Pa * Pb) + etaMin * (2 * A + 2 * B + 1) := by
    have h1 : ra * rb ≤ (1 + 3 * u) * (ra * rb) :=
      le_mul_of_one_le_left (mul_nonneg ra0 rb0) (by linarith only [u0])
    linarith only [mc, mr, ms, h1,
      show (1 + 3 * u) * (Pa * rb + Pb * ra + ra * rb)
        = (1 + 3 * u) * (Pa * rb) + (1 + 3 * u) * (Pb * ra) + (1 + 3 * u) * (ra * rb) by ring,
      show etaMin * (2 * A + 2 * B + 1) = etaMin * (A + B + 1) + etaMin * B + etaMin * A by ring]
  set Q := Pa * rb + Pb * ra + ra * rb with hQ
  have Q0 : 0 ≤ Q := by positivity
  have PP0 : 0 ≤ Pa * Pb := mul_nonneg Pa0 Pb0
  have prod : Pa * Pb + Q ≤ A * B := by
    have e : Pa * Pb + Q = (Pa + ra) * (Pb + rb) := by rw [hQ]; ring
    rw [e]; exact mul_le_mul hA hB (add_nonneg Pb0 rb0) A0
  have main : (1 + 20 * u) * (Pa * Pb) + (1 + 20 * u) * ((1 + 3 * u) * Q + u * (Pa * Pb))
      ≤ grow * (A * B) := by
    have k1 : (1 + 20 * u) + (1 + 20 * u) * u ≤ 1 + 30 * u := by
      nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
    have k2 : (1 + 20 * u) * (1 + 3 * u) ≤ 1 + 30 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
    have a := mul_le_mul_of_nonneg_right k1 PP0
    have b := mul_le_mul_of_nonneg_right k2 Q0
    have c := mul_le_mul (u_grow (k := 30) (by norm_num)) prod (add_nonneg PP0 Q0) grow_pos.le
    linarith only [a, b, c,
      show (1 + 20 * u) * (Pa * Pb) + (1 + 20 * u) * ((1 + 3 * u) * Q + u * (Pa * Pb))
        = ((1 + 20 * u) + (1 + 20 * u) * u) * (Pa * Pb) + ((1 + 20 * u) * (1 + 3 * u)) * Q by ring,
      show (1 + 30 * u) * (Pa * Pb + Q) = (1 + 30 * u) * (Pa * Pb) + (1 + 30 * u) * Q by ring]
  set S := 1 + A + B with hS
  have S1 : 1 ≤ S := by linarith only [hS, A0, B0]
  have small : (1 + 20 * u) * (etaMin * (2 * A + 2 * B + 1)) + 50 * etaMin
      + Q998 * (1 + Ma + Mb + ra + rb) ≤ tiny * S := by
    have a : (1 + 20 * u) * (etaMin * (2 * A + 2 * B + 1)) ≤ 2 * (etaMin * (2 * S)) :=
      mul_le_mul (by linarith only [u1]) (mul_le_mul_of_nonneg_left (by linarith only [hS, A0, B0]) η0.le)
        (mul_nonneg η0.le (by linarith only [A0, B0])) (by norm_num)
    have b : 50 * etaMin ≤ 50 * (etaMin * S) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right η0.le S1) (by norm_num)
    have c : 1 + Ma + Mb + ra + rb ≤ 6 * S := by
      linarith only [hS, Ma2, Mb2, PaA, PbB, raA, rbB, A0, B0, η1]
    have d := mul_le_mul_of_nonneg_left c Q998_pos.le
    have e : 54 * etaMin + 6 * Q998 ≤ tiny := by
      have h2 : 7 * Q998 ≤ tiny := zpow_mul_le 3 (-998) (-990) (by norm_num) (by norm_num)
      linarith only [mul_eta_le_Q998, h2]
    have f := mul_le_mul_of_nonneg_right e (show 0 ≤ S by linarith only [S1])
    linarith only [a, b, d, f]
  have r := hrad.trans (add_le_add (mul_le_mul_of_nonneg_left inner (by linarith only [u0])) le_rfl)
  have e : (1 + 20 * u) * ((1 + 3 * u) * Q + u * (Pa * Pb) + etaMin * (2 * A + 2 * B + 1))
      = (1 + 20 * u) * ((1 + 3 * u) * Q + u * (Pa * Pb)) + (1 + 20 * u) * (etaMin * (2 * A + 2 * B + 1)) := by ring
  rw [e] at r
  linarith only [hmid, r, main, small]

lemma two900 {Pa Pb A B : ℝ} (hA : Pa ≤ A) (hB : Pb ≤ B) (Pb0 : 0 ≤ Pb) (A0 : 0 ≤ A) (a : A ≤ P400)
    (b : B ≤ P400) : Pa * Pb ≤ P900 := by
  refine (mul_le_mul hA hB Pb0 A0).trans ((mul_le_mul a b (le_trans Pb0 hB) P400_pos.le).trans ?_)
  unfold P400 P900; rw [zs]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private lemma c_up {e : ℤ} (he : -1074 ≤ e) (he' : e ≤ 1023) :
    Up (.finite ((2 : ℝ) ^ e) (isFloat64_zpow he he')) (2 ^ e) :=
  ⟨trivial, show (0 : ℝ) ≤ 2 ^ e by positivity, le_rfl⟩

private lemma c103 : Up float64Pow2Neg103 (2 ^ (-103 : ℤ)) :=
  ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-103 : ℤ) by positivity, le_rfl⟩

private lemma c102 : Up float64Pow2Neg102 (2 ^ (-102 : ℤ)) :=
  ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-102 : ℤ) by positivity, le_rfl⟩

lemma mul_RR_size (M : ArithModel) {a b : RealBall} {A B : ℝ} (ha : BoundR a A) (hb : BoundR b B)
    (hA : A ≤ P400) (hB : B ≤ P400) :
    BoundR (ball_mul_RR M a b) (grow * (A * B) + tiny * (1 + A + B)) := by
  have A0 := ha.nonneg
  have B0 := hb.nonneg
  obtain ⟨f1, f2, f3, r0, hs⟩ := ha
  obtain ⟨g1, g2, g3, s0, ht⟩ := hb
  unfold sizeR at hs ht
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg b.hi.val
  have n4 := abs_nonneg b.lo.val
  set Pa := |a.hi.val| + |a.lo.val| with hPa
  set Pb := |b.hi.val| + |b.lo.val| with hPb
  have Pa0 : 0 ≤ Pa := add_nonneg n1 n2
  have Pb0 : 0 ≤ Pb := add_nonneg n3 n4
  have PaA : Pa ≤ A := by linarith only [hs, r0]
  have PbB : Pb ≤ B := by linarith only [ht, s0]
  have PP := two900 PaA PbB Pb0 A0 hA hB
  obtain ⟨p1, p2, pv⟩ := pair_prod_le M (le_self f1) (le_self f2) (le_self g1) (le_self g2) (by rw [← hPa, ← hPb]; exact PP)
  rw [← hPa, ← hPb] at pv
  rcases hp : pair_prod M a.hi a.lo b.hi b.lo with ⟨p, e⟩
  rw [hp] at p1 p2 pv
  dsimp only at p1 p2 pv
  have pe : |p.val| + |e.val| ≤ P990 := by
    refine pv.trans ?_
    have h1 : (1 + 8 * u) * (Pa * Pb) ≤ 2 * P900 :=
      mul_le_mul (by linarith only [u1]) PP (mul_nonneg Pa0 Pb0) (by norm_num)
    linarith only [h1, mul_eta_le_P900, mul_P900_le_P990, P900_pos, η0]
  obtain ⟨q1, q2, qv⟩ := sum_exact_ordered_le M (le_self p1) (le_self p2) pe
  rcases hq : arith.kernels.exact_arith.sum_exact_ordered M p e with ⟨hi, lo⟩
  rw [hq] at q1 q2 qv
  dsimp only at q1 q2 qv
  have rr := product_radius_le M (up_abs (le_self f1)) (up_self f3 r0) (up_abs (le_self g1)) (up_self g3 s0) c103
    (by linarith only [hPa, PaA, n2, hA, P400_pos]) (by linarith only [hs, Pa0, hA, P400_pos])
    (by linarith only [hPb, PbB, n4, hB, P400_pos]) (by linarith only [ht, Pb0, hB, P400_pos])
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hdef : ball_mul_RR M a b = ⟨hi, lo,
      product_radius M a.hi.abs a.rad b.hi.abs b.rad float64Pow2Neg103⟩ := by
    rw [ball_mul_RR_def, hp]
    dsimp only
    rw [hq, mag_R_def, mag_R_def]
  rw [hdef]
  refine ⟨q1, q2, rr.1, rr.2.1, ?_⟩
  unfold sizeR
  dsimp only
  refine product_total (Pa := Pa) (Pb := Pb) (Ma := |a.hi.val|) (Mb := |b.hi.val|) (ra := a.rad.val) (rb := b.rad.val)
    hs ht ?_ ?_ Pa0 Pb0 n1 n3 r0 s0 (by positivity : (0 : ℝ) ≤ 2 ^ (-103 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ?_ rr.2.2
  · have := mul_nonneg u0 Pa0
    linarith only [this, hPa, n2, η0]
  · have := mul_nonneg u0 Pb0
    linarith only [this, hPb, n4, η0]
  · refine qv.trans ?_
    refine (mul_le_mul_of_nonneg_left pv (by linarith only [u0])).trans ?_
    have k : (1 + 4 * u) * (1 + 8 * u) ≤ 1 + 20 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
    have a1 := mul_le_mul_of_nonneg_right k (mul_nonneg Pa0 Pb0)
    have a2 : (1 + 4 * u) * (10 * etaMin) ≤ 2 * (10 * etaMin) :=
      mul_le_mul_of_nonneg_right (by linarith only [u1]) (by positivity)
    linarith only [a1, a2, η0, show (1 + 4 * u) * ((1 + 8 * u) * (Pa * Pb) + 10 * etaMin)
      = (1 + 4 * u) * (1 + 8 * u) * (Pa * Pb) + (1 + 4 * u) * (10 * etaMin) by ring]

end Common.Lengths
