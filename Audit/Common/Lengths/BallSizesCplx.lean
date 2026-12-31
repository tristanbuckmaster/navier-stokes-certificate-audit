import Audit.Common.Lengths.BallSizesProd

/-!
# Sizes: complex sums and products, the product with a number, the inverse

`Common/Lengths.md`, section 3.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

/-- `mag` of a complex ball from above. -/
private lemma mag_C_up (M : ArithModel) {a : ComplexBall} (h1 : a.hi.IsFin) (h2 : a.ihi.IsFin)
    (h : |a.hi.val| + |a.ihi.val| ≤ P990) :
    Up (mag_C M a) ((1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + etaMin) := by
  rw [mag_C_def]
  exact (add_ru_up M (up_abs (le_self h1)) (up_abs (le_self h2)) (h.trans P990_le_big)).1

/-! ### Complex sums -/

/-- One part of a complex sum, and the three radius steps. -/
private lemma sum_total_C {Pa Pb Ma Mb ra rb A B mid rad : ℝ} (hA : Pa + ra ≤ A) (hB : Pb + rb ≤ B)
    (ha : Ma ≤ (1 + 2 * u) * Pa + etaMin) (hb : Mb ≤ (1 + 2 * u) * Pb + etaMin) (Pa0 : 0 ≤ Pa) (Pb0 : 0 ≤ Pb)
    (ra0 : 0 ≤ ra) (rb0 : 0 ≤ rb) (hmid : mid ≤ (1 + 20 * u) * (Pa + Pb))
    (hrad : rad ≤ (1 + 8 * u) * (ra + rb) + 2 ^ (-100 : ℤ) * (Ma + Mb) + 8 * etaMin) :
    mid + rad ≤ grow * (A + B) + tiny := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have q : (2 : ℝ) ^ (-100 : ℤ) ≤ u := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have m1 : 2 ^ (-100 : ℤ) * (Ma + Mb) ≤ 2 * u * (Pa + Pb) + 2 * etaMin := by
    have h1 : Ma + Mb ≤ 2 * (Pa + Pb) + 2 * etaMin := by
      have x : (1 + 2 * u) * Pa ≤ 2 * Pa := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pa0
      have y : (1 + 2 * u) * Pb ≤ 2 * Pb := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pb0
      linarith only [ha, hb, x, y]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have x : (2 : ℝ) ^ (-100 : ℤ) * (Pa + Pb) ≤ u * (Pa + Pb) :=
      mul_le_mul_of_nonneg_right q (add_nonneg Pa0 Pb0)
    have y : (2 : ℝ) ^ (-100 : ℤ) * etaMin ≤ 1 * etaMin :=
      mul_le_mul_of_nonneg_right (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) η0.le
    linarith only [x, y]
  have r1 : (1 + 8 * u) * (ra + rb) ≤ (1 + 22 * u) * (ra + rb) :=
    mul_le_mul_of_nonneg_right (by linarith only [u0]) (add_nonneg ra0 rb0)
  have g := u_grow (k := 22) (by norm_num)
  have s : (1 + 22 * u) * ((Pa + Pb) + (ra + rb)) ≤ grow * (A + B) :=
    mul_le_mul g (by linarith only [hA, hB]) (by positivity) grow_pos.le
  have e := eta_tiny
  linarith only [hmid, hrad, m1, r1, s, e, η0]

/-- The radius of a complex sum with `m = add_ru ma mb`. -/
private lemma radius_C (M : ArithModel) {ma mb ra rb : Float64Val} {Pa Pb Ra Rb : ℝ}
    (hm : Up ma ((1 + 2 * u) * Pa + etaMin)) (hn : Up mb ((1 + 2 * u) * Pb + etaMin)) (ha : Up ra Ra) (hb : Up rb Rb)
    (Pa0 : 0 ≤ Pa) (Pb0 : 0 ≤ Pb) (h : Pa + Ra + Pb + Rb ≤ P900) :
    ∃ Ma Mb : ℝ, Ma ≤ (1 + 5 * u) * Pa + 2 * etaMin ∧ Mb ≤ (1 + 5 * u) * Pb + 2 * etaMin ∧
      Up (M.fma_ru (M.add_ru ma mb) float64Pow2Neg104 (M.add_ru ra rb))
        ((1 + 8 * u) * (Ra + Rb) + 2 ^ (-100 : ℤ) * (Ma + Mb + 2 * etaMin) + 8 * etaMin) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have a0 := ha.nonneg
  have b0 := hb.nonneg
  have s900 := mul_P900_le_P990
  have e900 := mul_eta_le_P900
  have p900 := P900_pos
  have x : (1 + 2 * u) * Pa ≤ 2 * Pa := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pa0
  have y : (1 + 2 * u) * Pb ≤ 2 * Pb := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pb0
  have big990 := P990_le_big
  obtain ⟨s, -⟩ := add_ru_up M hm hn (by linarith only [x, y, h, a0, b0, s900, e900, big990, p900])
  set S := (1 + 2 * u) * (((1 + 2 * u) * Pa + etaMin) + ((1 + 2 * u) * Pb + etaMin)) + etaMin with hS
  have S0 : 0 ≤ S := s.nonneg
  have Sle : S ≤ (1 + 5 * u) * (Pa + Pb) + 4 * etaMin + etaMin := by
    have k : (1 + 2 * u) * (1 + 2 * u) ≤ 1 + 5 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
    have a := mul_le_mul_of_nonneg_right k (add_nonneg Pa0 Pb0)
    have b : (1 + 2 * u) * (2 * etaMin) ≤ 2 * (2 * etaMin) :=
      mul_le_mul_of_nonneg_right (by linarith only [u1]) (by positivity)
    have e : S = (1 + 2 * u) * (1 + 2 * u) * (Pa + Pb) + (1 + 2 * u) * (2 * etaMin) + etaMin := by rw [hS]; ring
    linarith only [e, a, b]
  have Sbig : S ≤ P990 := by
    have c : (1 + 5 * u) * (Pa + Pb) ≤ 2 * (Pa + Pb) :=
      mul_le_mul_of_nonneg_right (by linarith only [u1]) (add_nonneg Pa0 Pb0)
    linarith only [Sle, c, h, a0, b0, s900, e900, p900]
  have c' : (1 + 5 * u) * (Pa + Pb) ≤ 2 * (Pa + Pb) :=
    mul_le_mul_of_nonneg_right (by linarith only [u1]) (add_nonneg Pa0 Pb0)
  have hr : S + Ra + Rb ≤ P990 := by linarith only [Sle, c', h, a0, b0, s900, e900, p900]
  have r := add_radius_le M s ha hb hr
  refine ⟨(1 + 5 * u) * Pa + 2 * etaMin, (1 + 5 * u) * Pb + 2 * etaMin, le_rfl, le_rfl, r.mono ?_⟩
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))) le_rfl
  linarith only [Sle, η0,
    show (1 + 5 * u) * Pa + 2 * etaMin + ((1 + 5 * u) * Pb + 2 * etaMin) + 2 * etaMin
      = (1 + 5 * u) * (Pa + Pb) + 6 * etaMin by ring]

/-- The arithmetic of a complex sum, with the bounds that `radius_C` gives. -/
private lemma sum_end {Pa Pb Ma Mb ra rb A B mid rad : ℝ} (hA : Pa + ra ≤ A) (hB : Pb + rb ≤ B)
    (ha : Ma ≤ (1 + 5 * u) * Pa + 2 * etaMin) (hb : Mb ≤ (1 + 5 * u) * Pb + 2 * etaMin) (Pa0 : 0 ≤ Pa)
    (Pb0 : 0 ≤ Pb) (ra0 : 0 ≤ ra) (rb0 : 0 ≤ rb) (hmid : mid ≤ (1 + 20 * u) * (Pa + Pb))
    (hrad : rad ≤ (1 + 8 * u) * (ra + rb) + 2 ^ (-100 : ℤ) * (Ma + Mb + 2 * etaMin) + 8 * etaMin) :
    mid + rad ≤ grow * (A + B) + tiny := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have q : (2 : ℝ) ^ (-100 : ℤ) ≤ u := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have m1 : 2 ^ (-100 : ℤ) * (Ma + Mb + 2 * etaMin) ≤ 2 * u * (Pa + Pb) + 8 * etaMin := by
    have h1 : Ma + Mb + 2 * etaMin ≤ 2 * (Pa + Pb) + 6 * etaMin := by
      have x : (1 + 5 * u) * Pa ≤ 2 * Pa := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pa0
      have y : (1 + 5 * u) * Pb ≤ 2 * Pb := mul_le_mul_of_nonneg_right (by linarith only [u1]) Pb0
      linarith only [ha, hb, x, y]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    have x : (2 : ℝ) ^ (-100 : ℤ) * (Pa + Pb) ≤ u * (Pa + Pb) :=
      mul_le_mul_of_nonneg_right q (add_nonneg Pa0 Pb0)
    have y : (2 : ℝ) ^ (-100 : ℤ) * etaMin ≤ 1 * etaMin :=
      mul_le_mul_of_nonneg_right (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) η0.le
    linarith only [x, y, η0]
  have r1 : (1 + 8 * u) * (ra + rb) ≤ (1 + 22 * u) * (ra + rb) :=
    mul_le_mul_of_nonneg_right (by linarith only [u0]) (add_nonneg ra0 rb0)
  have g := u_grow (k := 22) (by norm_num)
  have s : (1 + 22 * u) * ((Pa + Pb) + (ra + rb)) ≤ grow * (A + B) :=
    mul_le_mul g (by linarith only [hA, hB]) (by positivity) grow_pos.le
  have e := eta_tiny
  linarith only [hmid, hrad, m1, r1, s, e, η0]

lemma add_CC_size (M : ArithModel) {a b : ComplexBall} {A B : ℝ} (ha : BoundC a A) (hb : BoundC b B)
    (h : A + B ≤ P900) : BoundC (ball_add_CC M a b) (grow * (A + B) + tiny) := by
  have hA0 := ha.nonneg
  have hB0 := hb.nonneg
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  obtain ⟨g1, g2, g3, g4, g5, s0, ht⟩ := hb
  unfold sizeC at hs ht
  have u0 := u_pos'
  have s900 := mul_P900_le_P990
  have p900 := P900_pos
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg a.ihi.val
  have n4 := abs_nonneg a.ilo.val
  have m1 := abs_nonneg b.hi.val
  have m2 := abs_nonneg b.lo.val
  have m3 := abs_nonneg b.ihi.val
  have m4 := abs_nonneg b.ilo.val
  obtain ⟨h1, h2, hv⟩ := pair_sum_le M (le_self f1) (le_self f2) (le_self g1) (le_self g2)
    (by linarith only [hs, ht, r0, s0, s900, p900, h, n3, n4, m3, m4])
  obtain ⟨i1, i2, iv⟩ := pair_sum_le M (le_self f3) (le_self f4) (le_self g3) (le_self g4)
    (by linarith only [hs, ht, r0, s0, s900, p900, h, n1, n2, m1, m2])
  have ma := mag_C_up M f1 f3 (by linarith only [hs, r0, s900, p900, h, n2, n4, hB0])
  have mb := mag_C_up M g1 g3 (by linarith only [ht, s0, s900, p900, h, m2, m4, hA0])
  obtain ⟨Ma, Mb, x, y, rr⟩ := radius_C M ma mb (up_self f5 r0) (up_self g5 s0) (add_nonneg n1 n3)
    (add_nonneg m1 m3) (by linarith only [hs, ht, h, n2, n4, m2, m4])
  have hdef : ball_add_CC M a b = ⟨(pair_sum M a.hi a.lo b.hi b.lo).1, (pair_sum M a.hi a.lo b.hi b.lo).2,
      (pair_sum M a.ihi a.ilo b.ihi b.ilo).1, (pair_sum M a.ihi a.ilo b.ihi b.ilo).2,
      M.fma_ru (M.add_ru (mag_C M a) (mag_C M b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)⟩ := by
    rw [ball_add_CC_def]
  rw [hdef]
  refine ⟨h1, h2, i1, i2, rr.1, rr.2.1, ?_⟩
  unfold sizeC
  dsimp only
  refine sum_end (Pa := |a.hi.val| + |a.lo.val| + (|a.ihi.val| + |a.ilo.val|))
    (Pb := |b.hi.val| + |b.lo.val| + (|b.ihi.val| + |b.ilo.val|)) (Ma := Ma) (Mb := Mb)
    (ra := a.rad.val) (rb := b.rad.val) (by linarith only [hs]) (by linarith only [ht]) ?_ ?_
    (by positivity) (by positivity) r0 s0 ?_ rr.2.2
  · refine x.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith only [u0])) le_rfl)
    linarith only [n2, n4]
  · refine y.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith only [u0])) le_rfl)
    linarith only [m2, m4]
  · have k : (1 : ℝ) + 8 * u ≤ 1 + 20 * u := by linarith only [u0]
    have a1 := mul_le_mul_of_nonneg_right k (show 0 ≤ |a.hi.val| + |a.lo.val| + |b.hi.val| + |b.lo.val| by positivity)
    have a2 := mul_le_mul_of_nonneg_right k
      (show 0 ≤ |a.ihi.val| + |a.ilo.val| + |b.ihi.val| + |b.ilo.val| by positivity)
    have e : (1 + 20 * u) * (|a.hi.val| + |a.lo.val| + (|a.ihi.val| + |a.ilo.val|)
          + (|b.hi.val| + |b.lo.val| + (|b.ihi.val| + |b.ilo.val|)))
        = (1 + 20 * u) * (|a.hi.val| + |a.lo.val| + |b.hi.val| + |b.lo.val|)
          + (1 + 20 * u) * (|a.ihi.val| + |a.ilo.val| + |b.ihi.val| + |b.ilo.val|) := by ring
    linarith only [hv, iv, a1, a2, e]

/-- A complex plus a real ball. -/
lemma add_CR_size (M : ArithModel) {a : ComplexBall} {b : RealBall} {A B : ℝ} (ha : BoundC a A) (hb : BoundR b B)
    (h : A + B ≤ P900) : BoundC (ball_add_CR M a b) (grow * (A + B) + tiny) := by
  have hA0 := ha.nonneg
  have hB0 := hb.nonneg
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  obtain ⟨g1, g2, g5, s0, ht⟩ := hb
  unfold sizeC at hs
  unfold sizeR at ht
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have s900 := mul_P900_le_P990
  have p900 := P900_pos
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg a.ihi.val
  have n4 := abs_nonneg a.ilo.val
  have m1 := abs_nonneg b.hi.val
  have m2 := abs_nonneg b.lo.val
  obtain ⟨h1, h2, hv⟩ := pair_sum_le M (le_self f1) (le_self f2) (le_self g1) (le_self g2)
    (by linarith only [hs, ht, r0, s0, s900, p900, h, n3, n4])
  have big990 := P990_le_big
  have ma : Up a.hi.abs ((1 + 2 * u) * |a.hi.val| + etaMin) :=
    (up_abs (le_self f1)).mono (by have := mul_nonneg u0 n1; linarith only [this, η0])
  have mb : Up (mag_R b) ((1 + 2 * u) * |b.hi.val| + etaMin) := by
    rw [mag_R_def]
    exact (up_abs (le_self g1)).mono (by have := mul_nonneg u0 m1; linarith only [this, η0])
  obtain ⟨Ma, Mb, x, y, rr⟩ := radius_C M ma mb (up_self f5 r0) (up_self g5 s0) n1 m1
    (by linarith only [hs, ht, h, n2, n3, n4, m2])
  have hdef : ball_add_CR M a b = ⟨(pair_sum M a.hi a.lo b.hi b.lo).1, (pair_sum M a.hi a.lo b.hi b.lo).2,
      a.ihi, a.ilo, M.fma_ru (M.add_ru a.hi.abs (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)⟩ := by
    rw [ball_add_CR_def]
  rw [hdef]
  refine ⟨h1, h2, f3, f4, rr.1, rr.2.1, ?_⟩
  unfold sizeC
  dsimp only
  have key := sum_end (Pa := |a.hi.val| + |a.lo.val|) (Pb := |b.hi.val| + |b.lo.val|) (Ma := Ma) (Mb := Mb)
    (ra := a.rad.val) (rb := b.rad.val) (A := A - (|a.ihi.val| + |a.ilo.val|)) (B := B)
    (mid := |(pair_sum M a.hi a.lo b.hi b.lo).1.val| + |(pair_sum M a.hi a.lo b.hi b.lo).2.val|)
    (rad := (M.fma_ru (M.add_ru a.hi.abs (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)).val)
    (by linarith only [hs]) (by linarith only [ht])
    (x.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [n2]) (by linarith only [u0])) le_rfl))
    (y.trans (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [m2]) (by linarith only [u0])) le_rfl))
    (by positivity) (by positivity) r0 s0
    (by
      have k : (1 : ℝ) + 8 * u ≤ 1 + 20 * u := by linarith only [u0]
      have a1 := mul_le_mul_of_nonneg_right k
        (show 0 ≤ |a.hi.val| + |a.lo.val| + |b.hi.val| + |b.lo.val| by positivity)
      have e : (1 + 20 * u) * (|a.hi.val| + |a.lo.val| + (|b.hi.val| + |b.lo.val|))
          = (1 + 20 * u) * (|a.hi.val| + |a.lo.val| + |b.hi.val| + |b.lo.val|) := by ring
      linarith only [hv, a1, e]) rr.2.2
  have g1' : (1 : ℝ) ≤ grow := by have := u_grow (k := 0) (by norm_num); simpa using this
  have i := mul_le_mul_of_nonneg_right g1' (add_nonneg n3 n4)
  have e : grow * (A - (|a.ihi.val| + |a.ilo.val|) + B) = grow * (A + B) - grow * (|a.ihi.val| + |a.ilo.val|) := by ring
  linarith only [key, i, e]

lemma add_RC_size (M : ArithModel) {a : RealBall} {b : ComplexBall} {A B : ℝ} (ha : BoundR a A) (hb : BoundC b B)
    (h : A + B ≤ P900) : BoundC (ball_add_RC M a b) (grow * (A + B) + tiny) := by
  rw [ball_add_RC_def, add_comm A]
  exact add_CR_size M hb ha (by rwa [add_comm])

/-! ### Complex products -/

private lemma prod_le_990 {p x : ℝ} (h : p ≤ (1 + 8 * u) * x + 10 * etaMin) (hx : x ≤ P900) (x0 : 0 ≤ x) :
    p ≤ 3 * P900 := by
  have u1 := u_tiny
  have h1 : (1 + 8 * u) * x ≤ 2 * P900 := mul_le_mul (by linarith only [u1]) hx x0 (by norm_num)
  linarith only [h, h1, mul_eta_le_P900, eta_pos']

lemma mul_CC_size (M : ArithModel) {a b : ComplexBall} {A B : ℝ} (ha : BoundC a A) (hb : BoundC b B)
    (hA : A ≤ P400) (hB : B ≤ P400) :
    BoundC (ball_mul_CC M a b) (grow * (A * B) + tiny * (1 + A + B)) := by
  have A0 := ha.nonneg
  have B0 := hb.nonneg
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  obtain ⟨g1, g2, g3, g4, g5, s0, ht⟩ := hb
  unfold sizeC at hs ht
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg a.ihi.val
  have n4 := abs_nonneg a.ilo.val
  have m1 := abs_nonneg b.hi.val
  have m2 := abs_nonneg b.lo.val
  have m3 := abs_nonneg b.ihi.val
  have m4 := abs_nonneg b.ilo.val
  have s900 := mul_P900_le_P990
  have p900 := P900_pos
  set P1 := |a.hi.val| + |a.lo.val| with hP1
  set P2 := |a.ihi.val| + |a.ilo.val| with hP2
  set Q1 := |b.hi.val| + |b.lo.val| with hQ1
  set Q2 := |b.ihi.val| + |b.ilo.val| with hQ2
  have P10 : 0 ≤ P1 := add_nonneg n1 n2
  have P20 : 0 ≤ P2 := add_nonneg n3 n4
  have Q10 : 0 ≤ Q1 := add_nonneg m1 m2
  have Q20 : 0 ≤ Q2 := add_nonneg m3 m4
  have P1A : P1 ≤ A := by linarith only [hs, r0, n3, n4, hP1]
  have P2A : P2 ≤ A := by linarith only [hs, r0, n1, n2, hP2]
  have Q1B : Q1 ≤ B := by linarith only [ht, s0, m3, m4, hQ1]
  have Q2B : Q2 ≤ B := by linarith only [ht, s0, m1, m2, hQ2]
  have q11 := two900 P1A Q1B Q10 A0 hA hB
  have q22 := two900 P2A Q2B Q20 A0 hA hB
  have q12 := two900 P1A Q2B Q20 A0 hA hB
  have q21 := two900 P2A Q1B Q10 A0 hA hB
  -- the four products
  have one : ∀ (ah al bh bl : Float64Val), ah.IsFin → al.IsFin → bh.IsFin → bl.IsFin →
      (|ah.val| + |al.val|) * (|bh.val| + |bl.val|) ≤ P900 →
      (pair_prod M ah al bh bl).1.IsFin ∧ (pair_prod M ah al bh bl).2.IsFin ∧
        |(pair_prod M ah al bh bl).1.val| + |(pair_prod M ah al bh bl).2.val| ≤
          (1 + 8 * u) * ((|ah.val| + |al.val|) * (|bh.val| + |bl.val|)) + 10 * etaMin :=
    fun ah al bh bl h1 h2 h3 h4 hh => pair_prod_le M (le_self h1) (le_self h2) (le_self h3) (le_self h4) hh
  obtain ⟨p1f, p2f, pv⟩ := one _ _ _ _ f1 f2 g1 g2 q11
  obtain ⟨c1f, c2f, cv⟩ := one _ _ _ _ f3 f4 g3 g4 q22
  obtain ⟨d1f, d2f, dv⟩ := one _ _ _ _ f1 f2 g3 g4 q12
  obtain ⟨e1f, e2f, ev⟩ := one _ _ _ _ f3 f4 g1 g2 q21
  rw [← hP1, ← hQ1] at pv
  rw [← hP2, ← hQ2] at cv
  rw [← hP1, ← hQ2] at dv
  rw [← hP2, ← hQ1] at ev
  have pb := prod_le_990 pv q11 (mul_nonneg P10 Q10)
  have cb := prod_le_990 cv q22 (mul_nonneg P20 Q20)
  have db := prod_le_990 dv q12 (mul_nonneg P10 Q20)
  have eb := prod_le_990 ev q21 (mul_nonneg P20 Q10)
  have hdef : ball_mul_CC M a b =
      let p := pair_prod M a.hi a.lo b.hi b.lo
      let q := pair_prod M a.ihi a.ilo b.ihi b.ilo
      let d := pair_prod M a.hi a.lo b.ihi b.ilo
      let e := pair_prod M a.ihi a.ilo b.hi b.lo
      let re := pair_sum M p.1 p.2 q.1.neg q.2.neg
      let im := pair_sum M d.1 d.2 e.1 e.2
      ⟨re.1, re.2, im.1, im.2, product_radius M (mag_C M a) a.rad (mag_C M b) b.rad float64Pow2Neg102⟩ := by
    rw [ball_mul_CC_def]
  rcases hp : pair_prod M a.hi a.lo b.hi b.lo with ⟨p, pe⟩
  rcases hq : pair_prod M a.ihi a.ilo b.ihi b.ilo with ⟨q, qe⟩
  rcases hd : pair_prod M a.hi a.lo b.ihi b.ilo with ⟨d, de⟩
  rcases he : pair_prod M a.ihi a.ilo b.hi b.lo with ⟨e, ee⟩
  rw [hp] at p1f p2f pv pb
  rw [hq] at c1f c2f cv cb
  rw [hd] at d1f d2f dv db
  rw [he] at e1f e2f ev eb
  rw [hp, hq, hd, he] at hdef
  dsimp only at p1f p2f pv pb c1f c2f cv cb d1f d2f dv db e1f e2f ev eb hdef
  have nq1 := le_neg (le_self c1f)
  have nq2 := le_neg (le_self c2f)
  obtain ⟨h1, h2, hv⟩ := pair_sum_le M (le_self p1f) (le_self p2f) nq1 nq2
    (by linarith only [pb, cb, s900, p900])
  obtain ⟨i1, i2, iv⟩ := pair_sum_le M (le_self d1f) (le_self d2f) (le_self e1f) (le_self e2f)
    (by linarith only [db, eb, s900, p900])
  have p4 := one_le_P400
  have ma := mag_C_up M f1 f3 (by linarith only [hs, r0, n2, n4, hA, P400_le_P990])
  have mb := mag_C_up M g1 g3 (by linarith only [ht, s0, m2, m4, hB, P400_le_P990])
  have mab : (1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + etaMin ≤ (1 + 3 * u) * (P1 + P2) + etaMin :=
    add_le_add (mul_le_mul (by linarith only [u0]) (by linarith only [hP1, hP2, n2, n4]) (add_nonneg n1 n3)
      (by linarith only [u0])) le_rfl
  have mbb : (1 + 2 * u) * (|b.hi.val| + |b.ihi.val|) + etaMin ≤ (1 + 3 * u) * (Q1 + Q2) + etaMin :=
    add_le_add (mul_le_mul (by linarith only [u0]) (by linarith only [hQ1, hQ2, m2, m4]) (add_nonneg m1 m3)
      (by linarith only [u0])) le_rfl
  have small : ∀ x : ℝ, 0 ≤ x → x ≤ P400 → (1 + 2 * u) * x + etaMin ≤ 4 * P400 := fun x x0 hx => by
    have h1 : (1 + 2 * u) * x ≤ 2 * P400 := mul_le_mul (by linarith only [u1]) hx x0 (by norm_num)
    linarith only [h1, eta_le_one, p4]
  have mA : (1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + etaMin ≤ 4 * P400 :=
    small _ (add_nonneg n1 n3) (by linarith only [hs, r0, n2, n4, hA])
  have mB : (1 + 2 * u) * (|b.hi.val| + |b.ihi.val|) + etaMin ≤ 4 * P400 :=
    small _ (add_nonneg m1 m3) (by linarith only [ht, s0, m2, m4, hB])
  have rr := product_radius_le M (up_self ma.1 ma.2.1) (up_self f5 r0) (up_self mb.1 mb.2.1) (up_self g5 s0)
    (c := float64Pow2Neg102) (C := 2 ^ (-102 : ℤ))
    ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-102 : ℤ) by positivity, le_rfl⟩ (ma.2.2.trans mA)
    (by linarith only [hs, n1, n2, n3, n4, hA, p4]) (mb.2.2.trans mB)
    (by linarith only [ht, m1, m2, m3, m4, hB, p4]) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [hdef]
  refine ⟨h1, h2, i1, i2, rr.1, rr.2.1, ?_⟩
  unfold sizeC
  dsimp only
  refine product_total (Pa := P1 + P2) (Pb := Q1 + Q2) (Ma := (mag_C M a).val) (Mb := (mag_C M b).val)
    (ra := a.rad.val) (rb := b.rad.val) (by linarith only [hs, hP1, hP2]) (by linarith only [ht, hQ1, hQ2])
    (ma.2.2.trans mab) (mb.2.2.trans mbb) (add_nonneg P10 P20) (add_nonneg Q10 Q20) ma.2.1 mb.2.1 r0 s0
    (by positivity : (0 : ℝ) ≤ 2 ^ (-102 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ?_ rr.2.2
  have nv1 : |q.neg.val| = |q.val| := by rw [val_neg, abs_neg]
  have nv2 : |qe.neg.val| = |qe.val| := by rw [val_neg, abs_neg]
  have re : |(pair_sum M p pe q.neg qe.neg).1.val| + |(pair_sum M p pe q.neg qe.neg).2.val|
      ≤ (1 + 8 * u) * ((1 + 8 * u) * (P1 * Q1 + P2 * Q2) + 20 * etaMin) := by
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [u0]))
    linarith only [pv, cv]
  have im : |(pair_sum M d de e ee).1.val| + |(pair_sum M d de e ee).2.val|
      ≤ (1 + 8 * u) * ((1 + 8 * u) * (P1 * Q2 + P2 * Q1) + 20 * etaMin) := by
    refine iv.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [u0]))
    linarith only [dv, ev]
  have k : (1 + 8 * u) * (1 + 8 * u) ≤ 1 + 20 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
  have PQ : 0 ≤ (P1 + P2) * (Q1 + Q2) := mul_nonneg (add_nonneg P10 P20) (add_nonneg Q10 Q20)
  have a1 := mul_le_mul_of_nonneg_right k PQ
  have a2 : (1 + 8 * u) * (40 * etaMin) ≤ (5 / 4) * (40 * etaMin) :=
    mul_le_mul_of_nonneg_right (by linarith only [u1]) (by positivity)
  have e : (1 + 8 * u) * ((1 + 8 * u) * (P1 * Q1 + P2 * Q2) + 20 * etaMin)
        + (1 + 8 * u) * ((1 + 8 * u) * (P1 * Q2 + P2 * Q1) + 20 * etaMin)
      = (1 + 8 * u) * (1 + 8 * u) * ((P1 + P2) * (Q1 + Q2)) + (1 + 8 * u) * (40 * etaMin) := by ring
  linarith only [re, im, a1, a2, e]

end Common.Lengths
