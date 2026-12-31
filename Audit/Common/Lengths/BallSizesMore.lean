import Audit.Common.Lengths.BallSizesCplx

/-!
# Sizes: the mixed products, the product with a number, the inverse

`Common/Lengths.md`, section 3.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

private lemma mag_C_up' (M : ArithModel) {a : ComplexBall} (h1 : a.hi.IsFin) (h2 : a.ihi.IsFin)
    (h : |a.hi.val| + |a.ihi.val| ≤ P990) :
    Up (mag_C M a) ((1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + etaMin) := by
  rw [mag_C_def]
  exact (add_ru_up M (up_abs (le_self h1)) (up_abs (le_self h2)) (h.trans P990_le_big)).1

private lemma mag_small {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ P400) : (1 + 2 * u) * x + etaMin ≤ 4 * P400 := by
  have u1 := u_tiny
  have h1 : (1 + 2 * u) * x ≤ 2 * P400 := mul_le_mul (by linarith only [u1]) hx x0 (by norm_num)
  linarith only [h1, eta_le_one, one_le_P400]

/-! ### A complex times a real ball -/

lemma mul_CR_size (M : ArithModel) {a : ComplexBall} {b : RealBall} {A B : ℝ} (ha : BoundC a A) (hb : BoundR b B)
    (hA : A ≤ P400) (hB : B ≤ P400) :
    BoundC (ball_mul_CR M a b) (grow * (A * B) + tiny * (1 + A + B)) := by
  have A0 := ha.nonneg
  have B0 := hb.nonneg
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  obtain ⟨g1, g2, g5, s0, ht⟩ := hb
  unfold sizeC at hs
  unfold sizeR at ht
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg a.ihi.val
  have n4 := abs_nonneg a.ilo.val
  have m1 := abs_nonneg b.hi.val
  have m2 := abs_nonneg b.lo.val
  have p400 := one_le_P400
  set P1 := |a.hi.val| + |a.lo.val| with hP1
  set P2 := |a.ihi.val| + |a.ilo.val| with hP2
  set Q := |b.hi.val| + |b.lo.val| with hQ
  have P10 : 0 ≤ P1 := add_nonneg n1 n2
  have P20 : 0 ≤ P2 := add_nonneg n3 n4
  have Q0 : 0 ≤ Q := add_nonneg m1 m2
  have P1A : P1 ≤ A := by linarith only [hs, r0, n3, n4, hP1]
  have P2A : P2 ≤ A := by linarith only [hs, r0, n1, n2, hP2]
  have QB : Q ≤ B := by linarith only [ht, s0]
  have one : ∀ (ah al : Float64Val), ah.IsFin → al.IsFin → |ah.val| + |al.val| ≤ A →
      (arith.kernels.exact_arith.sum_exact_ordered M (pair_prod M ah al b.hi b.lo).1
          (pair_prod M ah al b.hi b.lo).2).1.IsFin ∧
        (arith.kernels.exact_arith.sum_exact_ordered M (pair_prod M ah al b.hi b.lo).1
          (pair_prod M ah al b.hi b.lo).2).2.IsFin ∧
        |(arith.kernels.exact_arith.sum_exact_ordered M (pair_prod M ah al b.hi b.lo).1
          (pair_prod M ah al b.hi b.lo).2).1.val| +
        |(arith.kernels.exact_arith.sum_exact_ordered M (pair_prod M ah al b.hi b.lo).1
          (pair_prod M ah al b.hi b.lo).2).2.val| ≤
          (1 + 4 * u) * ((1 + 8 * u) * ((|ah.val| + |al.val|) * Q) + 10 * etaMin) := by
    intro ah al h1 h2 hle
    have P0 : 0 ≤ |ah.val| + |al.val| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have PQ := two900 hle QB Q0 A0 hA hB
    obtain ⟨p1, p2, pv⟩ := pair_prod_le M (le_self h1) (le_self h2) (le_self g1) (le_self g2)
      (by rw [← hQ]; exact PQ)
    rw [← hQ] at pv
    have pe : |(pair_prod M ah al b.hi b.lo).1.val| + |(pair_prod M ah al b.hi b.lo).2.val| ≤ P990 := by
      have h1 : (1 + 8 * u) * ((|ah.val| + |al.val|) * Q) ≤ 2 * P900 :=
        mul_le_mul (by linarith only [u1]) PQ (mul_nonneg P0 Q0) (by norm_num)
      linarith only [pv, h1, mul_eta_le_P900, mul_P900_le_P990, P900_pos, η0]
    obtain ⟨q1, q2, qv⟩ := sum_exact_ordered_le M (le_self p1) (le_self p2) pe
    exact ⟨q1, q2, qv.trans (mul_le_mul_of_nonneg_left pv (by linarith only [u0]))⟩
  obtain ⟨r1, r2, rv⟩ := one a.hi a.lo f1 f2 P1A
  obtain ⟨i1, i2, iv⟩ := one a.ihi a.ilo f3 f4 P2A
  rw [← hP1] at rv
  rw [← hP2] at iv
  have ma := mag_C_up' M f1 f3 (by linarith only [hs, r0, n2, n4, hA, P400_le_P990])
  have mA : (1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + etaMin ≤ 4 * P400 :=
    mag_small (add_nonneg n1 n3) (by linarith only [hs, r0, n2, n4, hA])
  have rr := product_radius_le M (up_self ma.1 ma.2.1) (up_self f5 r0) (up_abs (le_self g1)) (up_self g5 s0)
    (c := float64Pow2Neg103) (C := 2 ^ (-103 : ℤ))
    ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-103 : ℤ) by positivity, le_rfl⟩ (ma.2.2.trans mA)
    (by linarith only [hs, n1, n2, n3, n4, hA, p400]) (by linarith only [ht, m2, s0, hB, p400])
    (by linarith only [ht, m1, m2, hB, p400]) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have mab : (1 + 2 * u) * (|a.hi.val| + |a.ihi.val|) + etaMin ≤ (1 + 3 * u) * (P1 + P2) + etaMin :=
    add_le_add (mul_le_mul (by linarith only [u0]) (by linarith only [hP1, hP2, n2, n4]) (add_nonneg n1 n3)
      (by linarith only [u0])) le_rfl
  have hdef : ball_mul_CR M a b =
      let p := pair_prod M a.hi a.lo b.hi b.lo
      let re := arith.kernels.exact_arith.sum_exact_ordered M p.1 p.2
      let q := pair_prod M a.ihi a.ilo b.hi b.lo
      let im := arith.kernels.exact_arith.sum_exact_ordered M q.1 q.2
      ⟨re.1, re.2, im.1, im.2, product_radius M (mag_C M a) a.rad b.hi.abs b.rad float64Pow2Neg103⟩ := by
    rw [ball_mul_CR_def, mag_R_def]
  rw [hdef]
  refine ⟨r1, r2, i1, i2, rr.1, rr.2.1, ?_⟩
  unfold sizeC
  dsimp only
  refine product_total (Pa := P1 + P2) (Pb := Q) (Ma := (mag_C M a).val) (Mb := |b.hi.val|)
    (ra := a.rad.val) (rb := b.rad.val) (by linarith only [hs, hP1, hP2]) (by linarith only [ht])
    (ma.2.2.trans mab) ?_ (add_nonneg P10 P20) Q0 ma.2.1 m1 r0 s0
    (by positivity : (0 : ℝ) ≤ 2 ^ (-103 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) ?_ rr.2.2
  · have := mul_le_mul_of_nonneg_left (show |b.hi.val| ≤ Q by linarith only [m2, hQ]) u0
    have := mul_nonneg u0 Q0
    linarith only [hQ, m2, this, η0]
  · have k : (1 + 4 * u) * (1 + 8 * u) ≤ 1 + 20 * u := by nlinarith only [u0, u1, pow_le_pow_left₀ u0 u1 2]
    have PQ : 0 ≤ (P1 + P2) * Q := mul_nonneg (add_nonneg P10 P20) Q0
    have a1 := mul_le_mul_of_nonneg_right k PQ
    have a2 : (1 + 4 * u) * (20 * etaMin) ≤ 2 * (20 * etaMin) :=
      mul_le_mul_of_nonneg_right (by linarith only [u1]) (by linarith only [η0])
    have e : (1 + 4 * u) * ((1 + 8 * u) * (P1 * Q) + 10 * etaMin)
          + (1 + 4 * u) * ((1 + 8 * u) * (P2 * Q) + 10 * etaMin)
        = (1 + 4 * u) * (1 + 8 * u) * ((P1 + P2) * Q) + (1 + 4 * u) * (20 * etaMin) := by ring
    linarith only [rv, iv, a1, a2, e, η0]

/-- A real times a complex ball. -/
lemma mul_RC_size (M : ArithModel) {a : RealBall} {b : ComplexBall} {A B : ℝ} (ha : BoundR a A) (hb : BoundC b B)
    (hA : A ≤ P400) (hB : B ≤ P400) :
    BoundC (ball_mul_RC M a b) (grow * (A * B) + tiny * (1 + A + B)) := by
  rw [ball_mul_RC_def, mul_comm A B, show 1 + A + B = 1 + B + A by ring]
  exact mul_CR_size M hb ha hB hA

/-! ### The product with a number -/

/-- One word `lo` of a scaled ball: `lo * f`, or 0. -/
private lemma low_part_le (M : ArithModel) (keepLow : Bool) (h : Float64Val) {lo f : Float64Val} {L F : ℝ}
    (hl : Le lo L) (hf : Le f F) (hb : L * F ≤ big) :
    Le (scaled_low_part M keepLow h lo f) ((1 + u) * (L * F) + etaMin) := by
  have u0 := u_pos'
  have zero : Le float64Zero ((1 + u) * (L * F) + etaMin) :=
    le_zero.mono (add_nonneg (mul_nonneg (by linarith only [u0]) (mul_nonneg hl.nonneg hf.nonneg)) eta_pos'.le)
  rw [scaled_low_part_def]
  split_ifs
  exacts [mul_rn_le M hl hf hb, zero, mul_rn_le M hl hf hb]

/-- The radius of a scaled ball. -/
private lemma scale_radius_le (M : ArithModel) {r f : Float64Val} {R F : ℝ} (hr : Up r R) (hf : Le f F)
    (h : R * F ≤ P900) : Up (M.fma_ru r f.abs float64Pow2Neg1000) ((1 + 2 * u) * (R * F + Q1000) + etaMin) := by
  have c : Up float64Pow2Neg1000 Q1000 := ⟨trivial, Q1000_pos.le, le_rfl⟩
  exact (fma_ru_up M hr (up_abs hf) c (by
    linarith only [h, Q1000_le_one, mul_P900_le_P990, P990_le_big, P900_pos,
      show (1 : ℝ) ≤ P900 from one_le_zpow₀ (by norm_num) (by norm_num)])).1

/-- The arithmetic of a scaled ball with `n` words. -/
private lemma scale_total {P r F B mid rad : ℝ} {n : ℝ} (hB : P + r ≤ B) (P0 : 0 ≤ P) (r0 : 0 ≤ r) (F0 : 0 ≤ F)
    (n4 : n ≤ 4) (hmid : mid ≤ (1 + u) * (P * F) + n * etaMin)
    (hrad : rad ≤ (1 + 2 * u) * (r * F + Q1000) + etaMin) : mid + rad ≤ grow * (F * B) + tiny := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have a : (1 + u) * (P * F) ≤ (1 + 2 * u) * (P * F) :=
    mul_le_mul_of_nonneg_right (by linarith only [u0]) (mul_nonneg P0 F0)
  have b : (1 + 2 * u) * (P * F + r * F) ≤ grow * (F * B) := by
    have e : P * F + r * F = F * (P + r) := by ring
    rw [e]
    exact mul_le_mul (u_grow (by norm_num)) (mul_le_mul_of_nonneg_left hB F0)
      (mul_nonneg F0 (add_nonneg P0 r0)) grow_pos.le
  have c : (1 + 2 * u) * Q1000 ≤ 2 * Q1000 :=
    mul_le_mul_of_nonneg_right (by linarith only [u1]) Q1000_pos.le
  have d : n * etaMin ≤ 4 * etaMin := mul_le_mul_of_nonneg_right n4 η0.le
  have e : 2 * Q1000 + 8 * etaMin ≤ tiny := by
    have h1 : 8 * Q1000 ≤ tiny := zpow_mul_le 3 (-1000) (-990) (by norm_num) (by norm_num)
    have h2 := mul_eta_le_Q1000
    linarith only [h1, h2, Q1000_pos]
  linarith only [hmid, hrad, a, b, c, d, e, η0,
    show (1 + 2 * u) * (r * F + Q1000) = (1 + 2 * u) * (r * F) + (1 + 2 * u) * Q1000 by ring,
    show (1 + 2 * u) * (P * F + r * F) = (1 + 2 * u) * (P * F) + (1 + 2 * u) * (r * F) by ring]

private lemma prod_P900 {P F B : ℝ} (hP : P ≤ B) (hF : F ≤ P400) (F0 : 0 ≤ F) (B0 : 0 ≤ B) (hB : B ≤ P400) :
    P * F ≤ P900 := two900 hP hF F0 B0 hB le_rfl

lemma scale2_R_size (M : ArithModel) (keepLow : Bool) {a : RealBall} {f : Float64Val} {B : ℝ} (ha : BoundR a B)
    (hf : f.IsFin) (hF : |f.val| ≤ P400) (hB : B ≤ P400) :
    BoundR (ball_scale2_R M keepLow a f) (grow * (|f.val| * B) + tiny) := by
  have B0 := ha.nonneg
  obtain ⟨f1, f2, f3, r0, hs⟩ := ha
  unfold sizeR at hs
  have u0 := u_pos'
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have F0 := abs_nonneg f.val
  have q1 := prod_P900 (P := |a.hi.val|) (by linarith only [hs, r0, n2]) hF F0 B0 hB
  have q2 := prod_P900 (P := |a.lo.val|) (by linarith only [hs, r0, n1]) hF F0 B0 hB
  have q3 := prod_P900 (P := a.rad.val) (by linarith only [hs, n1, n2]) hF F0 B0 hB
  have hi := mul_rn_le M (le_self f1) (le_self hf) (q1.trans P900_le_big)
  have lo := low_part_le M keepLow (M.mul_rn a.hi f) (le_self f2) (le_self hf) (q2.trans P900_le_big)
  have rad := scale_radius_le M (up_self f3 r0) (le_self hf) q3
  rw [ball_scale2_R_def]
  refine ⟨hi.1, lo.1, rad.1, rad.2.1, ?_⟩
  unfold sizeR
  dsimp only
  refine scale_total (P := |a.hi.val| + |a.lo.val|) (r := a.rad.val) (n := 2) hs (add_nonneg n1 n2) r0 F0 (by norm_num)
    ?_ rad.2.2
  have e : (1 + u) * ((|a.hi.val| + |a.lo.val|) * |f.val|) + 2 * etaMin
      = (1 + u) * (|a.hi.val| * |f.val|) + etaMin + ((1 + u) * (|a.lo.val| * |f.val|) + etaMin) := by ring
  rw [e]
  exact add_le_add hi.2 lo.2

lemma scale2_C_size (M : ArithModel) (keepLow : Bool) {a : ComplexBall} {f : Float64Val} {B : ℝ} (ha : BoundC a B)
    (hf : f.IsFin) (hF : |f.val| ≤ P400) (hB : B ≤ P400) :
    BoundC (ball_scale2_C M keepLow a f) (grow * (|f.val| * B) + tiny) := by
  have B0 := ha.nonneg
  obtain ⟨f1, f2, f3, f4, f5, r0, hs⟩ := ha
  unfold sizeC at hs
  have u0 := u_pos'
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg a.ihi.val
  have n4 := abs_nonneg a.ilo.val
  have F0 := abs_nonneg f.val
  have q1 := prod_P900 (P := |a.hi.val|) (by linarith only [hs, r0, n2, n3, n4]) hF F0 B0 hB
  have q2 := prod_P900 (P := |a.lo.val|) (by linarith only [hs, r0, n1, n3, n4]) hF F0 B0 hB
  have q3 := prod_P900 (P := |a.ihi.val|) (by linarith only [hs, r0, n1, n2, n4]) hF F0 B0 hB
  have q4 := prod_P900 (P := |a.ilo.val|) (by linarith only [hs, r0, n1, n2, n3]) hF F0 B0 hB
  have q5 := prod_P900 (P := a.rad.val) (by linarith only [hs, n1, n2, n3, n4]) hF F0 B0 hB
  have hi := mul_rn_le M (le_self f1) (le_self hf) (q1.trans P900_le_big)
  have lo := low_part_le M keepLow (M.mul_rn a.hi f) (le_self f2) (le_self hf) (q2.trans P900_le_big)
  have ihi := mul_rn_le M (le_self f3) (le_self hf) (q3.trans P900_le_big)
  have ilo := low_part_le M keepLow (M.mul_rn a.ihi f) (le_self f4) (le_self hf) (q4.trans P900_le_big)
  have rad := scale_radius_le M (up_self f5 r0) (le_self hf) q5
  rw [ball_scale2_C_def]
  refine ⟨hi.1, lo.1, ihi.1, ilo.1, rad.1, rad.2.1, ?_⟩
  unfold sizeC
  dsimp only
  refine scale_total (P := |a.hi.val| + |a.ihi.val| + |a.lo.val| + |a.ilo.val|) (r := a.rad.val) (n := 4) hs
    (by positivity) r0 F0 le_rfl ?_ rad.2.2
  have e : (1 + u) * ((|a.hi.val| + |a.ihi.val| + |a.lo.val| + |a.ilo.val|) * |f.val|) + 4 * etaMin
      = ((1 + u) * (|a.hi.val| * |f.val|) + etaMin) + ((1 + u) * (|a.ihi.val| * |f.val|) + etaMin)
        + ((1 + u) * (|a.lo.val| * |f.val|) + etaMin) + ((1 + u) * (|a.ilo.val| * |f.val|) + etaMin) := by ring
  rw [e]
  exact add_le_add (add_le_add (add_le_add hi.2 ihi.2) lo.2) ilo.2

/-! ### The inverse -/

/-- A finite result of rounding upwards a number that is not negative. -/
private lemma ru_le_fin (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) (fin : (roundRUVal M.ru M.ru_mem x).IsFin) :
    (roundRUVal M.ru M.ru_mem x).val ≤ (1 + 2 * u) * x + etaMin := by
  have om : (0 : ℝ) ≤ omegaMax :=
    le_trans (by positivity : (0 : ℝ) ≤ 2 ^ (0 : ℤ)) (two_zpow_le_omegaMax (by norm_num))
  rw [roundRUVal_val M (le_trans (neg_nonpos.2 om) hx) fin]
  exact ru_le' M hx

/-- `ball_inv`: if `a` encloses `x` and the returned radius is finite, the size of the result is at most `3.1/|x|`. -/
theorem inv_size (M : ArithModel) {a : RealBall} {x : ℝ} (enc : Encloses a x) (fin : (ball_inv M a).rad.IsFin) :
    x ≠ 0 ∧ BoundR (ball_inv M a) (31 / 10 / |x|) := by
  classical
  obtain ⟨-, con⟩ := ball_inv.contract M enc
  obtain ⟨hx, fhi, flo, hlow⟩ := con.1 fin
  refine ⟨hx, ?_⟩
  obtain ⟨hi, lo, E, hE, hr⟩ : ∃ hi lo E,
      E = ball_bound_R M (ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩
        (ball_neg_R (ball_mul_RR M a ⟨hi, lo, float64Zero⟩))) ∧
      ball_inv M a = ⟨hi, lo, if E.ltReal (1 / 2) then M.mul_ru (M.mul_ru float64Two (mid_bound M hi.abs)) E
        else .posInf⟩ := ⟨_, _, _, rfl, by rw [ball_inv_def]⟩
  rw [hr] at fin fhi flo hlow ⊢
  dsimp only at fin fhi flo hlow
  set one : RealBall := ⟨float64One, float64Zero, float64Zero⟩ with hone
  set p := ball_mul_RR M a ⟨hi, lo, float64Zero⟩ with hp
  obtain ⟨p1, p2, p3, -⟩ := ball_mul_RR.contract M a ⟨hi, lo, float64Zero⟩
  obtain ⟨⟨-, -, n3⟩, n4⟩ := ball_neg_R.contract p
  obtain ⟨s1, s2, s3, -⟩ := ball_add_RR.contract M one (ball_neg_R p)
  obtain ⟨b1, b2, b3⟩ := ball_bound_R.contract M (ball_add_RR M one (ball_neg_R p))
  obtain ⟨c1, c2, -⟩ := mid_bound.contract M (nonNegOrInf_abs hi)
  rw [← hE] at b1 b2 b3
  have E0 : NonNegOrInf E := b1 (s2 nonNegOrInf_zero (n3 ▸ p2 enc.1 nonNegOrInf_zero))
  by_cases hlt : E.ltReal (1 / 2)
  swap
  · rw [if_neg hlt] at fin
    exact fin.elim
  rw [if_pos hlt] at fin ⊢
  obtain ⟨f1, fE⟩ := mul_ru_isFin_args M fin
  obtain ⟨f0, f2⟩ := mul_ru_isFin_args M f1
  have f3 := (c2 f2).1
  obtain ⟨-, f4, -, -⟩ := s3 (b2 fE).2
  obtain ⟨fr, -, fah, -⟩ := p3 (n3 ▸ f4)
  set y := hi.val + lo.val with hy
  have q_encloses : Encloses ⟨hi, lo, float64Zero⟩ y :=
    .of_finite fhi flo trivial hlow (by simp [hy, val_float64Zero])
  have err : |1 + -(x * y)| ≤ E.val :=
    b3 _ (s1 1 _ (encloses_point isFin_float64One) (n4 _ (p1 _ _ enc q_encloses))) fE
  have half : E.val < 1 / 2 := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fE
    exact hlt
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have Ev0 := E0.2 fE
  have hxpos : 0 < |x| := abs_pos.2 hx
  -- `x` is not larger than three times the largest double
  have xsmall : |x| ≤ (2 : ℝ) ^ (1030 : ℤ) := by
    obtain ⟨flo_a, -, dist⟩ := enc.finite fr fah
    have h1 := abs_val_le_omegaMax fah
    have h2 := abs_val_le_omegaMax flo_a
    have h3 := abs_val_le_omegaMax fr
    have h4 := abs_sub_abs_le_abs_sub x (a.hi.val + a.lo.val)
    have h5 := abs_add_le a.hi.val a.lo.val
    have h6 := le_abs_self a.rad.val
    have om : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := omegaMax_lt_two_zpow.le
    have four : 4 * (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ (1030 : ℤ) := zpow_mul_le 2 1024 1030 (by norm_num) (by norm_num)
    have pos : (0 : ℝ) ≤ 2 ^ (1024 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (1030 : ℤ) = T at *
    generalize (2 : ℝ) ^ (1024 : ℤ) = S at *
    linarith only [h1, h2, h3, h4, h5, h6, dist, om, four, pos]
  have yx : |y| * |x| ≤ 3 / 2 := by
    have h1 := abs_le.1 (err.trans half.le)
    have h2 := le_abs_self (x * y)
    rw [abs_mul] at h2
    have h3 := neg_abs_le (x * y)
    rw [abs_mul] at h3
    have h4 : |x * y| ≤ 3 / 2 := abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
    rwa [abs_mul, mul_comm] at h4
  -- the high word against `y`
  have hiy : |hi.val| ≤ (1 + 2 * u) * |y| := by
    have h1 : |hi.val| - |lo.val| ≤ |y| := by
      have := abs_sub_abs_le_abs_sub hi.val (-lo.val)
      rwa [abs_neg, sub_neg_eq_add, ← hy] at this
    have h2 : (1 - u) * |hi.val| ≤ |y| := by linarith only [h1, hlow]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 2 * u by linarith only [u0])
    have h4 : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith only [u0, u1]
    have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg hi.val)
    linarith only [h3, h5]
  -- the radius against the high word
  set mb := mid_bound M hi.abs with hmb
  have mb0 : 0 ≤ mb.val := c1.2 f2
  have mbv : mb.val ≤ (1 + 2 * u) * ((1 + 2 * u) * |hi.val|) + etaMin := by
    have c52 : float64Pow2Neg52.val = 2 * u := by
      change (2 : ℝ) ^ (-52 : ℤ) = 2 * (2 : ℝ) ^ (-53 : ℤ)
      rw [show (-52 : ℤ) = 1 + -53 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have fc : float64Pow2Neg52.IsFin := trivial
    have e : mb = roundRUVal M.ru M.ru_mem (hi.abs.val * float64Pow2Neg52.val + hi.abs.val) := by
      rw [hmb, mid_bound_def, fma_ru_finite M f3 fc f3]
    have le := ru_le_fin M (x := hi.abs.val * float64Pow2Neg52.val + hi.abs.val) (by
      rw [val_abs, c52]
      exact add_nonneg (mul_nonneg (abs_nonneg _) (by linarith only [u0])) (abs_nonneg _)) (e ▸ f2)
    rw [← e, val_abs, c52] at le
    have x1 : |hi.val| * (2 * u) + |hi.val| = (1 + 2 * u) * |hi.val| := by ring
    rwa [x1] at le
  set t := M.mul_ru float64Two mb with ht
  have two : float64Two.IsFin := trivial
  have et : t = roundRUVal M.ru M.ru_mem (2 * mb.val) := by
    rw [ht, mul_ru_finite M two f2, val_float64Two]
  have tv : t.val ≤ (1 + 2 * u) * (2 * mb.val) + etaMin := by
    have le := ru_le_fin M (x := 2 * mb.val) (by linarith only [mb0]) (et ▸ f1)
    rwa [← et] at le
  have t0 : 0 ≤ t.val := by
    have h1 := le_mul_ru_val M f1
    rw [val_float64Two] at h1
    linarith only [h1, mb0, ht]
  have er : M.mul_ru t E = roundRUVal M.ru M.ru_mem (t.val * E.val) := mul_ru_finite M f1 fE
  have rv : (M.mul_ru t E).val ≤ (1 + 2 * u) * (t.val * E.val) + etaMin := by
    have le := ru_le_fin M (x := t.val * E.val) (mul_nonneg t0 Ev0) (er ▸ fin)
    rwa [← er] at le
  have r0 : 0 ≤ (M.mul_ru t E).val := by
    have h1 := le_mul_ru_val M fin
    exact (mul_nonneg t0 Ev0).trans h1
  refine ⟨fhi, flo, fin, r0, ?_⟩
  unfold sizeR
  dsimp only
  have radle : (M.mul_ru t E).val ≤ (1 + 10 * u) * |hi.val| + 4 * etaMin := by
    have h1 : t.val * E.val ≤ ((1 + 2 * u) * (2 * mb.val) + etaMin) * (1 / 2) :=
      mul_le_mul tv half.le Ev0 (add_nonneg (mul_nonneg (by linarith only [u0]) (by linarith only [mb0])) η0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + 2 * u by linarith only [u0])
    have h3 := mul_le_mul_of_nonneg_left mbv (show 0 ≤ (1 + 2 * u) * (1 + 2 * u) by positivity)
    have h4 : (1 + 2 * u) * (1 + 2 * u) * ((1 + 2 * u) * (1 + 2 * u)) ≤ 1 + 10 * u := by
      nlinarith only [u0, u1, mul_nonneg u0 u0, pow_le_pow_left₀ u0 u1 2, pow_le_pow_left₀ u0 u1 3,
        pow_le_pow_left₀ u0 u1 4]
    have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg hi.val)
    have h6 : (1 + 2 * u) * (1 + 2 * u) * etaMin + (1 + 2 * u) * (etaMin / 2) + etaMin ≤ 4 * etaMin := by
      have a : (1 + 2 * u) * (1 + 2 * u) ≤ 3 / 2 := by nlinarith only [u0, u1]
      have b : 1 + 2 * u ≤ 2 := by linarith only [u1]
      have c := mul_le_mul_of_nonneg_right a η0.le
      have d := mul_le_mul_of_nonneg_right b (show 0 ≤ etaMin / 2 by linarith only [η0])
      linarith only [c, d, η0]
    linarith only [rv, h2, h3, h5, h6,
      show (1 + 2 * u) * (((1 + 2 * u) * (2 * mb.val) + etaMin) * (1 / 2))
        = (1 + 2 * u) * (1 + 2 * u) * mb.val + (1 + 2 * u) * (etaMin / 2) by ring,
      show (1 + 2 * u) * (1 + 2 * u) * ((1 + 2 * u) * ((1 + 2 * u) * |hi.val|) + etaMin)
        = (1 + 2 * u) * (1 + 2 * u) * ((1 + 2 * u) * (1 + 2 * u)) * |hi.val|
          + (1 + 2 * u) * (1 + 2 * u) * etaMin by ring]
  have total : |hi.val| + |lo.val| + (M.mul_ru t E).val ≤ (2 + 11 * u) * |hi.val| + 4 * etaMin := by
    linarith only [radle, hlow]
  refine total.trans ?_
  rw [le_div_iff₀ hxpos]
  have h1 : (2 + 11 * u) * |hi.val| ≤ (2 + 16 * u) * |y| := by
    have a := mul_le_mul_of_nonneg_left hiy (show 0 ≤ 2 + 11 * u by linarith only [u0])
    have b : (2 + 11 * u) * (1 + 2 * u) ≤ 2 + 16 * u := by nlinarith only [u0, u1]
    have c := mul_le_mul_of_nonneg_right b (abs_nonneg y)
    linarith only [a, c]
  have h2 : (2 + 11 * u) * |hi.val| * |x| ≤ (2 + 16 * u) * (3 / 2) := by
    refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg x)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left yx (by linarith only [u0])
  have h3 : 4 * etaMin * |x| ≤ 1 / 100 := by
    have a := mul_le_mul_of_nonneg_left xsmall (show 0 ≤ 4 * etaMin by linarith only [η0])
    have b : 4 * etaMin * (2 : ℝ) ^ (1030 : ℤ) ≤ 1 / 100 := by
      have c : etaMin * (2 : ℝ) ^ (1030 : ℤ) = 2 ^ (-44 : ℤ) := by
        unfold etaMin; rw [← zpow_add₀ two_ne_zero]; norm_num
      rw [mul_assoc, c]; norm_num
    exact a.trans b
  have e : ((2 + 11 * u) * |hi.val| + 4 * etaMin) * |x|
      = (2 + 11 * u) * |hi.val| * |x| + 4 * etaMin * |x| := by ring
  rw [e]
  linarith only [h2, h3, u1]

end Common.Lengths
