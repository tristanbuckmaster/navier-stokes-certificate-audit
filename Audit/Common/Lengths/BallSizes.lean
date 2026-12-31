import Audit.Common.Lengths.BallSizesShort
import Audit.Common.Lengths.BallSizesTorus
import Audit.Common.Lengths.BallSizesTree

/-!
# `Common.Lengths.ball_sizes` (`Common/Lengths.md`, section 3)

The size of a ball is `sizeR` / `sizeC` of `BallSizesRound.lean`: the moduli of the stored words plus the radius.
`BoundR a B` says that the words and the radius of `a` are finite, the radius is not below 0 and the size is at most `B`.

Differences from the page. `grow = 1 + 2^-40` and `tiny = 2^-990`.

* A sum has the absolute term `2^-990` and a product has `2^-990 (1 + A + B)`. The page has no absolute term for a sum
  and `2^-999` for a product. Both of its statements are false for subnormal numbers: `sum_page_bound_false`,
  `product_page_bound_false`.
* A sum of products has the factor `wide = 1 + 2^-30`.
* The factor `G = 4·10^6` is the page's. Two things are assumed there and not derived. `MiddlesAbove`
  (`BallSizesTorus.lean`): the computed `norm`, `rest` and norms of the radii are not much larger than the norms of the
  rows, because no Lean file defines the matrix product inside `ball_product`. And the radii of the torus matrix are at
  most 1/100 (L4). `BallSizesExample.lean`: all assumptions can hold together.
* `ball_widen` and a whole formula (`SizeRule`) are added; the later steps use them.

Factors of a product must be at most `2^400` (`P400`), so that nothing overflows.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

/-! ### The constants of `band_apply` and of the short products -/

private lemma q_small {x : ℝ} (h : |x| ≤ 1) : |x| ≤ big :=
  h.trans (one_le_zpow₀ (by norm_num) (by norm_num))

private lemma cterm_up (M : ArithModel) {n : ℕ} (hn : n ≤ 4095) : Up (arith.balls.cterm M n) (2 ^ (-80 : ℤ)) := by
  have h : onePassXnNat n ≤ 2 ^ 26 := by
    have h : n * (n + 1) / 2 ≤ 4095 * 4096 / 2 := Nat.div_le_div_right (Nat.mul_le_mul hn (by omega))
    unfold onePassXnNat
    omega
  have hr : (onePassXnNat n : ℝ) ≤ 2 ^ (26 : ℤ) := by exact_mod_cast h
  have v : (onePassXnNat n : ℝ) * (2 : ℝ) ^ (-106 : ℤ) ≤ 2 ^ (-80 : ℤ) := by
    have := mul_le_mul_of_nonneg_right hr (show (0 : ℝ) ≤ 2 ^ (-106 : ℤ) by positivity)
    rwa [← zpow_add₀ two_ne_zero] at this
  rw [arith.balls.cterm_exact M hn]
  exact ⟨trivial, show (0 : ℝ) ≤ (onePassXnNat n : ℝ) * (2 : ℝ) ^ (-106 : ℤ) from
    mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _), v⟩

/-- `c_rel = mul_rn (add_rn (cterm d) kappa) (1 + 2^-39)` is at most `2^-50`. -/
private lemma c_rel_up (M : ArithModel) {d : ℕ} (hd : d ≤ 4095) {kappa : Float64Val} (k : Up kappa (2 ^ (-60 : ℤ))) :
    Up (M.mul_rn (M.add_rn (arith.balls.cterm M d) kappa) float64OneAddPow2Neg39) (2 ^ (-50 : ℤ)) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have c := cterm_up M hd
  have q60 : 100 * (2 : ℝ) ^ (-60 : ℤ) ≤ 1 := by norm_num
  have q80 : (2 : ℝ) ^ (-80 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h := add_rn_le M ⟨c.1, by rw [abs_of_nonneg c.2.1]; exact c.2.2⟩ ⟨k.1, by rw [abs_of_nonneg k.2.1]; exact k.2.2⟩
    (show (2 : ℝ) ^ (-80 : ℤ) + 2 ^ (-60 : ℤ) ≤ big from
      (show (2 : ℝ) ^ (-80 : ℤ) + 2 ^ (-60 : ℤ) ≤ 1 by linarith only [q60, q80]).trans
        (one_le_zpow₀ (by norm_num) (by norm_num)))
  have s0 : 0 ≤ (M.add_rn (arith.balls.cterm M d) kappa).val := by
    have fin := h.1.1
    rw [add_rn_finite M c.1 k.1] at fin ⊢
    rw [roundRNVal_val M fin]
    have := rn_mono M (add_nonneg c.2.1 k.2.1)
    rwa [rn_zero M] at this
  have f : Le float64OneAddPow2Neg39 (1 + 2 ^ (-39 : ℤ)) := ⟨trivial, by
    change |1 + (2 : ℝ) ^ (-39 : ℤ)| ≤ 1 + 2 ^ (-39 : ℤ)
    rw [abs_of_nonneg (by positivity)]⟩
  have q39 : 100 * (2 : ℝ) ^ (-39 : ℤ) ≤ 1 := by norm_num
  have q390 : (0 : ℝ) ≤ 2 ^ (-39 : ℤ) := by positivity
  have S : (1 + u) * (2 ^ (-80 : ℤ) + 2 ^ (-60 : ℤ)) ≤ 4 * 2 ^ (-60 : ℤ) := by
    have := mul_le_mul (show 1 + u ≤ 2 by linarith only [u1])
      (show (2 : ℝ) ^ (-80 : ℤ) + 2 ^ (-60 : ℤ) ≤ 2 * 2 ^ (-60 : ℤ) by linarith only [q80])
      (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [this]
  have S0 : 0 ≤ (1 + u) * ((2 : ℝ) ^ (-80 : ℤ) + 2 ^ (-60 : ℤ)) :=
    mul_nonneg (by linarith only [u0]) (by positivity)
  have P : (1 + u) * (2 ^ (-80 : ℤ) + 2 ^ (-60 : ℤ)) * (1 + 2 ^ (-39 : ℤ)) ≤ 8 * 2 ^ (-60 : ℤ) := by
    have := mul_le_mul S (show 1 + (2 : ℝ) ^ (-39 : ℤ) ≤ 2 by linarith only [q39]) (by positivity) (by positivity)
    linarith only [this]
  have m := mul_rn_le M h.1 f (P.trans (le_trans (by linarith only [q60]) (one_le_zpow₀ (by norm_num) (by norm_num))))
  have m0 : 0 ≤ (M.mul_rn (M.add_rn (arith.balls.cterm M d) kappa) float64OneAddPow2Neg39).val := by
    have fin := m.1
    rw [mul_rn_finite M h.1.1 f.1] at fin ⊢
    rw [roundRNVal_val M fin]
    have := rn_mono M (mul_nonneg s0 (show 0 ≤ float64OneAddPow2Neg39.val by
      change (0 : ℝ) ≤ 1 + 2 ^ (-39 : ℤ); positivity))
    rwa [rn_zero M] at this
  refine ⟨m.1, m0, (le_abs_self _).trans (m.2.trans ?_)⟩
  have e : (1 + u) * (8 * (2 : ℝ) ^ (-60 : ℤ)) ≤ 16 * 2 ^ (-60 : ℤ) := by
    have := mul_le_mul_of_nonneg_right (show 1 + u ≤ 2 by linarith only [u1])
      (show (0 : ℝ) ≤ 8 * 2 ^ (-60 : ℤ) by positivity)
    linarith only [this]
  have h60 : 17 * (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ (-50 : ℤ) := by norm_num
  have h74 : etaMin ≤ (2 : ℝ) ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have P2 := mul_le_mul_of_nonneg_left P (show 0 ≤ 1 + u by linarith only [u0])
  linarith only [P2, e, h60, h74]

/-- **`band_apply`**: the entries of the band product with the three constants of `band_apply`. `E` bounds `eta`. -/
lemma band_apply_size (M : ArithModel) {d n : ℕ} (hd : d ≤ 4095) (hn : n ≤ 4095) {kappa eta : Float64Val}
    (k : Up kappa (2 ^ (-60 : ℤ))) {th tl : ℕ → Float64Val} {c : ℕ → ComplexBall} {T B : ℕ → ℝ} {E : ℝ}
    (ht : ∀ k < n, (th k).IsFin ∧ (tl k).IsFin ∧ |(tl k).val| ≤ 2 * u * |(th k).val| ∧
      |(th k).val| + |(tl k).val| ≤ T k)
    (hc : ∀ k < n, BoundC (c k) (B k) ∧ SmallWords (c k)) (hT : ∀ k < n, T k ≤ P400) (hB : ∀ k < n, B k ≤ P400)
    (he : Up eta E) (hE : E ≤ P400 / 4) :
    let a := arith.balls.band_apply M d kappa eta
    BoundC (bandBall M n th tl c a.1 a.2.1 a.2.2)
      (wide * ((∑ k ∈ Finset.range n, T k * B k) + (grow * E + etaMin) * ∑ k ∈ Finset.range n, B k) + tiny) := by
  intro a
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p400 := P400_pos
  have E0 := he.nonneg
  have q50 : 100 * (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := by norm_num
  have q500 : (0 : ℝ) ≤ 2 ^ (-50 : ℤ) := by positivity
  have cr : Up a.1 (2 ^ (-50 : ℤ)) := c_rel_up M hd k
  have cd : Up a.2.1 (1 + 2 ^ (-50 : ℤ)) := by
    refine ⟨trivial, ?_, ?_⟩
    · change (0 : ℝ) ≤ 1 + 2 ^ (-51 : ℤ); positivity
    · change 1 + (2 : ℝ) ^ (-51 : ℤ) ≤ 1 + 2 ^ (-50 : ℤ)
      exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have f : Le float64OneAddPow2Neg50 (1 + 2 ^ (-50 : ℤ)) := ⟨trivial, by
    change |1 + (2 : ℝ) ^ (-50 : ℤ)| ≤ 1 + 2 ^ (-50 : ℤ)
    rw [abs_of_nonneg (by positivity)]⟩
  have m := mul_rn_le M ⟨he.1, by rw [abs_of_nonneg he.2.1]; exact he.2.2⟩ f (show E * (1 + 2 ^ (-50 : ℤ)) ≤ big by
    have := mul_le_mul hE (show 1 + (2 : ℝ) ^ (-50 : ℤ) ≤ 2 by linarith only [q50]) (by positivity)
      (show (0 : ℝ) ≤ P400 / 4 by linarith only [p400])
    have this' : E * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ P400 := this.trans (by linarith only [p400])
    exact this'.trans (P400_le_P990.trans P990_le_big))
  have m0 : 0 ≤ (M.mul_rn eta float64OneAddPow2Neg50).val := by
    have fin := m.1
    rw [mul_rn_finite M he.1 f.1] at fin ⊢
    rw [roundRNVal_val M fin]
    have := rn_mono M (mul_nonneg he.2.1 (show 0 ≤ float64OneAddPow2Neg50.val by
      change (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ); positivity))
    rwa [rn_zero M] at this
  have et : Up a.2.2 (grow * E + etaMin) := by
    refine ⟨m.1, m0, (le_abs_self _).trans (m.2.trans (add_le_add ?_ le_rfl))⟩
    have g : (1 + u) * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ grow := by unfold grow u; norm_num
    have := mul_le_mul_of_nonneg_right g E0
    linarith only [this]
  have g2 : grow ≤ 2 := by unfold grow; norm_num
  refine band_size M hn ht hc hT hB cr cd et ?_
  have := mul_le_mul_of_nonneg_right g2 E0
  have e : 100 * etaMin ≤ P400 := zpow_mul_le 7 (-1074) 400 (by norm_num) (by norm_num)
  linarith only [this, hE, e, η0]

/-- **A short product** with the constant `_short_constant(n)`. -/
lemma short_apply_size (M : ArithModel) (ca cb : Bool) {K n : ℕ} (hK : K ≤ 2047) (hn : n ≤ 4095)
    {a c : ℕ → ComplexBall} {A C : ℕ → ℝ}
    (ha : ∀ k < K, BoundC (a k) (A k) ∧ SmallWords (a k)) (hc : ∀ k < K, BoundC (c k) (C k) ∧ SmallWords (c k))
    (hA : ∀ k < K, A k ≤ P400) (hC : ∀ k < K, C k ≤ P400) :
    BoundC (shortBall M ca cb K a c (arith.balls._short_constant M n))
      (wide * (∑ k ∈ Finset.range K, A k * C k)
        + tiny * (1 + (∑ k ∈ Finset.range K, A k) + ∑ k ∈ Finset.range K, C k)) := by
  refine short_size M ca cb hK ha hc hA hC ?_
  have z : M.add_rn (arith.balls.cterm M n) float64Zero = arith.balls.cterm M n := by
    have cf : (arith.balls.cterm M n).IsFin := by rw [arith.balls.cterm_exact M hn]; trivial
    have v : (arith.balls.cterm M n).val + float64Zero.val = (arith.balls.cterm M n).val := by
      change _ + (0 : ℝ) = _; rw [add_zero]
    rw [add_rn_of_exact M cf (by trivial) (by rw [v]; exact isFloat64_val cf)]
    exact eq_of_isFin_val (by trivial) cf v
  have h := c_rel_up M hn (kappa := float64Zero) (up_zero.mono (by positivity))
  rwa [z] at h

/-! ### The two statements of the page that are false -/

private lemma eta_float : IsFloat64 ((2 : ℝ) ^ (-1074 : ℤ)) := isFloat64_zpow le_rfl (by norm_num)

private lemma float_pos_ge_eta {x : Float64Val} (hx : x.IsFin) (h0 : 0 < x.val) : etaMin ≤ x.val := by
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val hx)
  have η0 := eta_pos'
  have n0 : (0 : ℝ) < n := by
    rw [hn] at h0
    exact pos_of_mul_pos_left h0 η0.le
  have n1 : (1 : ℝ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast n0
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  rw [hn]
  exact le_mul_of_one_le_left η0.le n1

/-- **The page's bound of a product is false.** `a = 2^332`, `b = 2^-1074` (the smallest double), no radius: the radius
of the product is at least `2^332 · 2^-1074`, because `B c` in `product_radius` is rounded up to the smallest double.
So the size is about twice `B(a) B(b)`. -/
theorem product_page_bound_false (M : ArithModel) : ∃ a b : RealBall, ∃ A B : ℝ, BoundR a A ∧ BoundR b B ∧
    A = sizeR a ∧ B = sizeR b ∧ A ≤ P400 ∧ B ≤ P400 ∧
    ¬ sizeR (ball_mul_RR M a b) ≤ (1 + 2 ^ (-40 : ℤ)) * (A * B) + 2 ^ (-999 : ℤ) := by
  have h332 : IsFloat64 ((2 : ℝ) ^ (332 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  set a : RealBall := ⟨.finite _ h332, float64Zero, float64Zero⟩ with ha
  set b : RealBall := ⟨.finite _ eta_float, float64Zero, float64Zero⟩ with hb
  have η0 := eta_pos'
  have sa : sizeR a = 2 ^ (332 : ℤ) := by
    change |(2 : ℝ) ^ (332 : ℤ)| + |(0 : ℝ)| + 0 = _
    rw [abs_of_nonneg (by positivity), abs_zero, add_zero, add_zero]
  have sb : sizeR b = etaMin := by
    change |(2 : ℝ) ^ (-1074 : ℤ)| + |(0 : ℝ)| + 0 = _
    rw [abs_of_nonneg (by positivity), abs_zero, add_zero, add_zero]
    rfl
  have Ba : BoundR a (2 ^ (332 : ℤ)) := ⟨trivial, trivial, trivial, le_rfl, sa.le⟩
  have Bb : BoundR b etaMin := ⟨trivial, trivial, trivial, le_rfl, sb.le⟩
  have A4 : (2 : ℝ) ^ (332 : ℤ) ≤ P400 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have B4 : etaMin ≤ P400 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨a, b, _, _, Ba, Bb, sa.symm, sb.symm, A4, B4, fun hle => ?_⟩
  have big_ := mul_RR_size M Ba Bb A4 B4
  obtain ⟨fhi, flo, frad, r0, -⟩ := big_
  -- the radius is at least `2^332 η`
  have rad_ge : (2 : ℝ) ^ (332 : ℤ) * etaMin ≤ (ball_mul_RR M a b).rad.val := by
    have e : (ball_mul_RR M a b).rad = product_radius M (mag_R a) a.rad (mag_R b) b.rad float64Pow2Neg103 := by
      rw [ball_mul_RR_def]
    rw [e] at frad ⊢
    rw [product_radius_def] at frad ⊢
    dsimp only at frad ⊢
    obtain ⟨fA, finner, frest⟩ := fma_ru_isFin_args M frad
    obtain ⟨fB, -, -⟩ := fma_ru_isFin_args M finner
    have mb : NonNegOrInf (mag_R b) := (mag_R.contract b).1
    have ma : NonNegOrInf (mag_R a) := (mag_R.contract a).1
    obtain ⟨-, lA, -⟩ := mid_bound.contract M ma
    obtain ⟨-, lB, -⟩ := mid_bound.contract M mb
    have Av : (2 : ℝ) ^ (332 : ℤ) ≤ (mid_bound M (mag_R a)).val := by
      have h := (lA fA).2
      rw [(mag_R.contract a).2.2] at h
      have : |a.hi.val| = 2 ^ (332 : ℤ) := abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (332 : ℤ))
      rw [this] at h
      exact le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [u_pos'])) h
    have Bv : etaMin ≤ (mid_bound M (mag_R b)).val := by
      have h := (lB fB).2
      rw [(mag_R.contract b).2.2] at h
      have : |b.hi.val| = etaMin := abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ))
      rw [this] at h
      exact le_trans (le_mul_of_one_le_left η0.le (by linarith only [u_pos'])) h
    have c103 : float64Pow2Neg103.val = 2 ^ (-103 : ℤ) := rfl
    have inner := le_fma_ru_val M finner
    have zb : b.rad.val = 0 := rfl
    rw [c103, zb, add_zero] at inner
    have ipos : 0 < (M.fma_ru (mid_bound M (mag_R b)) float64Pow2Neg103 b.rad).val :=
      lt_of_lt_of_le (mul_pos (lt_of_lt_of_le η0 Bv) (by positivity)) inner
    have ige := float_pos_ge_eta finner ipos
    have outer := le_fma_ru_val M frad
    have rest0 : 0 ≤ (M.fma_ru (M.add_ru (mid_bound M (mag_R b)) b.rad) a.rad float64Pow2Neg1000).val := by
      have h := le_fma_ru_val M frest
      have za : a.rad.val = 0 := rfl
      rw [za, mul_zero, zero_add] at h
      exact le_trans (by change (0 : ℝ) ≤ 2 ^ (-1000 : ℤ); positivity) h
    have m := mul_le_mul Av ige η0.le (le_trans (by positivity) Av)
    linarith only [m, outer, rest0]
  -- the midpoint is near `2^332 η`
  obtain ⟨-, -, -, mid, -⟩ := ball_mul_RR.contract M a b
  have sl : ∀ h : Float64Val, SmallLow h float64Zero := fun h _ => ⟨trivial, by
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (by linarith only [u_pos']) (abs_nonneg _)⟩
  obtain ⟨-, -, -, -, err⟩ := mid (sl _) (sl _) fhi
  set P := (2 : ℝ) ^ (332 : ℤ) * etaMin with hP
  have P0 : 0 < P := mul_pos (by positivity) η0
  have e1 : (a.hi.val + a.lo.val) * (b.hi.val + b.lo.val) = P := by
    change ((2 : ℝ) ^ (332 : ℤ) + 0) * ((2 : ℝ) ^ (-1074 : ℤ) + 0) = _
    rw [add_zero, add_zero]; rfl
  have e2 : |a.hi.val * b.hi.val| = P := by
    change |(2 : ℝ) ^ (332 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ)| = _
    rw [abs_of_nonneg (by positivity)]; rfl
  rw [e1, e2] at err
  have small : 13 * u ^ 2 * P + 2 * etaMin ≤ P / 4 := by
    have h1 : 13 * u ^ 2 ≤ 1 / 8 := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 P0.le
    have h3 : 16 * etaMin ≤ P :=
      mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ 2 ^ (332 : ℤ) from
        le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show (4 : ℤ) ≤ 332 by norm_num)))
        η0.le
    linarith only [h2, h3]
  have mid_ge : 3 / 4 * P ≤ |(ball_mul_RR M a b).hi.val| + |(ball_mul_RR M a b).lo.val| := by
    have h1 := abs_add_le (ball_mul_RR M a b).hi.val (ball_mul_RR M a b).lo.val
    have h2 := abs_sub_abs_le_abs_sub P ((ball_mul_RR M a b).hi.val + (ball_mul_RR M a b).lo.val)
    rw [abs_sub_comm, abs_of_pos P0] at h2
    linarith only [h1, h2, err, small]
  have rhs : (1 + 2 ^ (-40 : ℤ)) * ((2 : ℝ) ^ (332 : ℤ) * etaMin) + 2 ^ (-999 : ℤ) ≤ 3 / 2 * P := by
    rw [← hP]
    have h1 : 1 + (2 : ℝ) ^ (-40 : ℤ) ≤ 5 / 4 := by norm_num
    have h2 := mul_le_mul_of_nonneg_right h1 P0.le
    have h3 : 4 * (2 : ℝ) ^ (-999 : ℤ) ≤ P := by
      have e : P = 2 ^ (-742 : ℤ) := by
        rw [hP]; unfold etaMin; rw [← zpow_add₀ two_ne_zero]; norm_num
      rw [e]
      exact zpow_mul_le 2 (-999) (-742) (by norm_num) (by norm_num)
    linarith only [h2, h3]
  have last := hle.trans rhs
  unfold sizeR at last
  linarith only [last, mid_ge, rad_ge, P0]

/-- **The page's bound of a sum is false** at the smallest double: `a = 2^-1074`, `b = 0`, no radius. The radius of
the sum is rounded up to the smallest double again, so the size is about twice `B(a) + B(b)`. -/
theorem sum_page_bound_false (M : ArithModel) : ∃ a b : RealBall, ∃ A B : ℝ, BoundR a A ∧ BoundR b B ∧
    A = sizeR a ∧ B = sizeR b ∧ A + B ≤ P900 ∧
    ¬ sizeR (ball_add_RR M a b) ≤ (1 + 2 ^ (-40 : ℤ)) * (A + B) := by
  set a : RealBall := ⟨.finite _ eta_float, float64Zero, float64Zero⟩ with ha
  set b : RealBall := ⟨float64Zero, float64Zero, float64Zero⟩ with hb
  have η0 := eta_pos'
  have sa : sizeR a = etaMin := by
    change |(2 : ℝ) ^ (-1074 : ℤ)| + |(0 : ℝ)| + 0 = _
    rw [abs_of_nonneg (by positivity), abs_zero, add_zero, add_zero]
    rfl
  have sb : sizeR b = 0 := by
    change |(0 : ℝ)| + |(0 : ℝ)| + 0 = _
    rw [abs_zero, add_zero, add_zero]
  have Ba : BoundR a etaMin := ⟨trivial, trivial, trivial, le_rfl, sa.le⟩
  have Bb : BoundR b 0 := ⟨trivial, trivial, trivial, le_rfl, sb.le⟩
  have AB : etaMin + 0 ≤ P900 := by
    rw [add_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨a, b, _, _, Ba, Bb, sa.symm, sb.symm, AB, fun hle => ?_⟩
  obtain ⟨fhi, flo, frad, r0, -⟩ := add_RR_size M Ba Bb AB
  have rad_ge : etaMin ≤ (ball_add_RR M a b).rad.val := by
    have e : (ball_add_RR M a b).rad = M.fma_ru (M.add_ru (mag_R a) (mag_R b)) float64Pow2Neg104
        (M.add_ru a.rad b.rad) := by
      rw [ball_add_RR_def]
    rw [e] at frad ⊢
    obtain ⟨fm, -, fr⟩ := fma_ru_isFin_args M frad
    have h := le_fma_ru_val M frad
    have m := le_add_ru_val M fm
    have rr := le_add_ru_val M fr
    rw [(mag_R.contract a).2.2, (mag_R.contract b).2.2] at m
    have ma : |a.hi.val| = etaMin := abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ))
    have mb : |b.hi.val| = 0 := abs_zero
    rw [ma, mb, add_zero] at m
    have za : a.rad.val = 0 := rfl
    have zb : b.rad.val = 0 := rfl
    simp only [za, zb, add_zero] at rr
    have c104 : float64Pow2Neg104.val = 2 ^ (-104 : ℤ) := rfl
    rw [c104] at h
    have pos : 0 < (M.fma_ru (M.add_ru (mag_R a) (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)).val := by
      have := mul_pos (lt_of_lt_of_le η0 m) (show (0 : ℝ) < 2 ^ (-104 : ℤ) by positivity)
      linarith only [this, h, rr]
    exact float_pos_ge_eta frad pos
  obtain ⟨-, -, -, mid, -⟩ := ball_add_RR.contract M a b
  have sl : ∀ h : Float64Val, SmallLow h float64Zero := fun h _ => ⟨trivial, by
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact mul_nonneg (by linarith only [u_pos']) (abs_nonneg _)⟩
  obtain ⟨-, -, -, -, err⟩ := mid (sl _) (sl _) fhi
  have e1 : a.hi.val + a.lo.val + b.hi.val + b.lo.val = etaMin := by
    change (2 : ℝ) ^ (-1074 : ℤ) + 0 + 0 + 0 = _
    rw [add_zero, add_zero, add_zero]; rfl
  have e2 : |a.hi.val| + |b.hi.val| = etaMin := by
    change |(2 : ℝ) ^ (-1074 : ℤ)| + |(0 : ℝ)| = _
    rw [abs_of_nonneg (by positivity), abs_zero, add_zero]; rfl
  rw [e1, e2] at err
  have small : 4 * u ^ 2 * etaMin ≤ etaMin / 4 := by
    have h1 : 4 * u ^ 2 ≤ 1 / 4 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right h1 η0.le
    linarith only [this]
  have mid_ge : 3 / 4 * etaMin ≤ |(ball_add_RR M a b).hi.val| + |(ball_add_RR M a b).lo.val| := by
    have h1 := abs_add_le (ball_add_RR M a b).hi.val (ball_add_RR M a b).lo.val
    have h2 := abs_sub_abs_le_abs_sub etaMin ((ball_add_RR M a b).hi.val + (ball_add_RR M a b).lo.val)
    rw [abs_sub_comm, abs_of_pos η0] at h2
    linarith only [h1, h2, err, small]
  have rhs : (1 + 2 ^ (-40 : ℤ)) * (etaMin + 0) ≤ 3 / 2 * etaMin := by
    rw [add_zero]
    have h1 : 1 + (2 : ℝ) ^ (-40 : ℤ) ≤ 3 / 2 := by norm_num
    exact mul_le_mul_of_nonneg_right h1 η0.le
  have last := hle.trans rhs
  unfold sizeR at last
  linarith only [last, mid_ge, rad_ge, η0]

/-! ### The theorem -/

/-- **How the sizes of the balls grow** (`Common/Lengths.md`, section 3), from the definitions of the operations with
their roundings. In order: sums; products; a product with a number; sign, conjugate, real and imaginary part, factor
`i`; a real as a complex ball and back; the inverse; `band_apply`; a short product; `ball_widen`; a whole formula; the
sum over the keys at one pair of angles (`torus_samples`), with the factor `G`. -/
theorem ball_sizes (M : ArithModel) :
    -- sums
    (∀ (a b : RealBall) (A B : ℝ), BoundR a A → BoundR b B → A + B ≤ P900 →
      BoundR (ball_add_RR M a b) (grow * (A + B) + tiny)) ∧
    (∀ (a b : ComplexBall) (A B : ℝ), BoundC a A → BoundC b B → A + B ≤ P900 →
      BoundC (ball_add_CC M a b) (grow * (A + B) + tiny)) ∧
    (∀ (a : ComplexBall) (b : RealBall) (A B : ℝ), BoundC a A → BoundR b B → A + B ≤ P900 →
      BoundC (ball_add_CR M a b) (grow * (A + B) + tiny)) ∧
    (∀ (a : RealBall) (b : ComplexBall) (A B : ℝ), BoundR a A → BoundC b B → A + B ≤ P900 →
      BoundC (ball_add_RC M a b) (grow * (A + B) + tiny)) ∧
    -- products
    (∀ (a b : RealBall) (A B : ℝ), BoundR a A → BoundR b B → A ≤ P400 → B ≤ P400 →
      BoundR (ball_mul_RR M a b) (grow * (A * B) + tiny * (1 + A + B))) ∧
    (∀ (a b : ComplexBall) (A B : ℝ), BoundC a A → BoundC b B → A ≤ P400 → B ≤ P400 →
      BoundC (ball_mul_CC M a b) (grow * (A * B) + tiny * (1 + A + B))) ∧
    (∀ (a : ComplexBall) (b : RealBall) (A B : ℝ), BoundC a A → BoundR b B → A ≤ P400 → B ≤ P400 →
      BoundC (ball_mul_CR M a b) (grow * (A * B) + tiny * (1 + A + B))) ∧
    (∀ (a : RealBall) (b : ComplexBall) (A B : ℝ), BoundR a A → BoundC b B → A ≤ P400 → B ≤ P400 →
      BoundC (ball_mul_RC M a b) (grow * (A * B) + tiny * (1 + A + B))) ∧
    -- a product with a number
    (∀ (keepLow : Bool) (a : RealBall) (f : Float64Val) (B : ℝ), BoundR a B → f.IsFin → |f.val| ≤ P400 → B ≤ P400 →
      BoundR (ball_scale2_R M keepLow a f) (grow * (|f.val| * B) + tiny)) ∧
    (∀ (keepLow : Bool) (a : ComplexBall) (f : Float64Val) (B : ℝ), BoundC a B → f.IsFin → |f.val| ≤ P400 →
      B ≤ P400 → BoundC (ball_scale2_C M keepLow a f) (grow * (|f.val| * B) + tiny)) ∧
    -- no growth
    (∀ (a : RealBall) (A : ℝ), BoundR a A → BoundR (ball_neg_R a) A) ∧
    (∀ (a : ComplexBall) (A : ℝ), BoundC a A → BoundC (ball_neg_C a) A) ∧
    (∀ (a : ComplexBall) (A : ℝ), BoundC a A → BoundC (ball_conj_C a) A) ∧
    (∀ (a : RealBall) (A : ℝ), BoundR a A → BoundR (ball_re_R a) A) ∧
    (∀ (a : ComplexBall) (A : ℝ), BoundC a A → BoundR (ball_re_C a) A) ∧
    (∀ (a : ComplexBall) (A : ℝ), BoundC a A → BoundR (ball_im a) A) ∧
    (∀ (a : RealBall) (A : ℝ), BoundR a A → BoundC (ball_times_i_R a) A) ∧
    (∀ (a : ComplexBall) (A : ℝ), BoundC a A → BoundC (ball_times_i_C a) A) ∧
    (∀ (a : ComplexBall) (A : ℝ), BoundC a A → BoundC (ball_to_complex_C a) A) ∧
    (∀ (a : RealBall) (A : ℝ), BoundR a A → BoundC (ball_to_complex_R a) A) ∧
    -- the inverse
    (∀ (a : RealBall) (x : ℝ), Encloses a x → (ball_inv M a).rad.IsFin →
      x ≠ 0 ∧ BoundR (ball_inv M a) (31 / 10 / |x|)) ∧
    -- `band_apply`
    (∀ (d n : ℕ) (kappa eta : Float64Val) (th tl : ℕ → Float64Val) (c : ℕ → ComplexBall) (T B : ℕ → ℝ) (E : ℝ),
      d ≤ 4095 → n ≤ 4095 → Up kappa (2 ^ (-60 : ℤ)) →
      (∀ k < n, (th k).IsFin ∧ (tl k).IsFin ∧ |(tl k).val| ≤ 2 * u * |(th k).val| ∧
        |(th k).val| + |(tl k).val| ≤ T k) →
      (∀ k < n, BoundC (c k) (B k) ∧ SmallWords (c k)) → (∀ k < n, T k ≤ P400) → (∀ k < n, B k ≤ P400) →
      Up eta E → E ≤ P400 / 4 →
      let a := arith.balls.band_apply M d kappa eta
      BoundC (bandBall M n th tl c a.1 a.2.1 a.2.2)
        (wide * ((∑ k ∈ Finset.range n, T k * B k) + (grow * E + etaMin) * ∑ k ∈ Finset.range n, B k) + tiny)) ∧
    -- a short product
    (∀ (ca cb : Bool) (K n : ℕ) (a c : ℕ → ComplexBall) (A C : ℕ → ℝ), K ≤ 2047 → n ≤ 4095 →
      (∀ k < K, BoundC (a k) (A k) ∧ SmallWords (a k)) → (∀ k < K, BoundC (c k) (C k) ∧ SmallWords (c k)) →
      (∀ k < K, A k ≤ P400) → (∀ k < K, C k ≤ P400) →
      BoundC (shortBall M ca cb K a c (arith.balls._short_constant M n))
        (wide * (∑ k ∈ Finset.range K, A k * C k)
          + tiny * (1 + (∑ k ∈ Finset.range K, A k) + ∑ k ∈ Finset.range K, C k))) ∧
    -- `ball_widen`
    (∀ (a row1 col1 row2 col2 : RealBall) (A R1 C1 R2 C2 : ℝ), BoundR a A → Up row1.hi R1 → Up col1.hi C1 →
      Up row2.hi R2 → Up col2.hi C2 → A ≤ P400 → R1 * C1 + R2 * C2 ≤ P900 →
      BoundR (ball_widen M a row1 col1 row2 col2) (grow * (A + (R1 * C1 + R2 * C2)) + tiny)) ∧
    (∀ (a : ComplexBall) (row1 col1 row2 col2 : RealBall) (A R1 C1 R2 C2 : ℝ), BoundC a A → Up row1.hi R1 →
      Up col1.hi C1 → Up row2.hi R2 → Up col2.hi C2 → A ≤ P400 → R1 * C1 + R2 * C2 ≤ P900 →
      BoundC (ball_widen M a row1 col1 row2 col2) (grow * (A + (R1 * C1 + R2 * C2)) + tiny)) ∧
    -- a whole formula
    (∀ (keepLow : Bool) (ι : Type) (i : ι) (k : Kind) (e : BallExpr ι k) (C : ℝ), SizeRule M keepLow i e C →
      Bnd (e.eval M keepLow i) C) ∧
    -- the sum over the keys: `G = 4·10^6`
    (∀ (kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall), orbit.torus.KernelContract kernel →
      ∀ (n K N1 N2 n2 : ℕ), K ≤ 40401 →
      ∀ (middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * n2) → Fin K → ComplexBall) →
          Prog (orbit.torus.Middles n (N1 * n2))), orbit.torus.MiddlesContract middles →
      ∀ (N1pos : 0 < N1) (N2pos : 0 < N2) (keys : Fin K → ℤ × ℤ) (roots1 : Fin N1 → ComplexBall)
        (roots2 : Fin N2 → ComplexBall),
      (∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I))) →
      (∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I))) →
      (∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo) →
      (∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo) →
      (∀ T ∈ orbit.torus.torus_matrix M kernel N1pos N2pos keys none n2 roots1 roots2,
        ∀ r k, (T r k).rad.IsFin ∧ (T r k).rad.val ≤ 1 / 100) →
      ∀ (amps : Fin n → Fin K → ComplexBall) (X : Fin n → Fin K → ℂ), (∀ i k, EnclosesC (amps i k) (X i k)) →
      ∀ (A : ℝ), A ≤ P400 / 2 ^ (20 : ℤ) → 0 ≤ A → (∀ i k, BoundC (amps i k) A) →
      (∀ T o, o ∈ middles amps T → T ∈ orbit.torus.torus_matrix M kernel N1pos N2pos keys none n2 roots1 roots2 →
        MiddlesAbove M amps T o) →
      ∀ out ∈ orbit.torus.torus_samples M kernel middles N1pos N2pos keys roots1 roots2 amps,
        ∀ i j, BoundR (out i j) (4 * 10 ^ 6 * A + 2 ^ (-250 : ℤ) * (1 + A))) :=
  ⟨fun _ _ _ _ ha hb h => add_RR_size M ha hb h, fun _ _ _ _ ha hb h => add_CC_size M ha hb h,
    fun _ _ _ _ ha hb h => add_CR_size M ha hb h, fun _ _ _ _ ha hb h => add_RC_size M ha hb h,
    fun _ _ _ _ ha hb hA hB => mul_RR_size M ha hb hA hB, fun _ _ _ _ ha hb hA hB => mul_CC_size M ha hb hA hB,
    fun _ _ _ _ ha hb hA hB => mul_CR_size M ha hb hA hB, fun _ _ _ _ ha hb hA hB => mul_RC_size M ha hb hA hB,
    fun k _ _ _ ha hf hF hB => scale2_R_size M k ha hf hF hB,
    fun k _ _ _ ha hf hF hB => scale2_C_size M k ha hf hF hB,
    fun _ _ h => neg_R_size h, fun _ _ h => neg_C_size h, fun _ _ h => conj_C_size h, fun _ _ h => re_R_size h,
    fun _ _ h => re_C_size h, fun _ _ h => im_size h, fun _ _ h => times_i_R_size h, fun _ _ h => times_i_C_size h,
    fun _ _ h => to_complex_C_size h, fun _ _ h => to_complex_R_size h,
    fun _ _ enc fin => inv_size M enc fin,
    fun _ _ _ _ _ _ _ _ _ _ hd hn k ht hc hT hB he hE => band_apply_size M hd hn k ht hc hT hB he hE,
    fun ca cb _ _ _ _ _ _ hK hn ha hc hA hC => short_apply_size M ca cb hK hn ha hc hA hC,
    fun _ _ _ _ _ _ _ _ _ _ ha h1 h2 h3 h4 hA hE => widen_R_size M ha h1 h2 h3 h4 hA hE,
    fun _ _ _ _ _ _ _ _ _ _ ha h1 h2 h3 h4 hA hE => widen_C_size M ha h1 h2 h3 h4 hA hE,
    fun keepLow _ i _ e C h => tree_size M keepLow i e C h,
    fun _ kc _ _ _ _ _ hK _ mc N1pos N2pos keys roots1 roots2 h1 h2 small1 small2 rad amps X enc _ hA A0 sizes above =>
      torus_size M kc hK mc N1pos N2pos keys roots1 roots2 h1 h2 small1 small2 rad amps X enc hA A0 sizes above⟩

end Common.Lengths
