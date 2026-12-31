import Audit.Common.Lengths.BallSizesRound
import Audit.orbit.torus
import Audit.arith.residue_product

/-!
# Sizes: the factor `G` of the sum over the keys (`orbit.torus.torus_samples`)

`Common/Lengths.md`, section 3. The matrix product inside `ball_product` is not defined in a Lean file. What it computes
upwards (the norms of the rows by the kernels `row_norms` and `row_rests`, then `error_bound`) is the hypothesis
`MiddlesAbove`. The rest is derived: the matrix of the roots of unity, `error_bound`, `ball_product`.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls
open NSOrbit.JoinSec5B (float64OneAddPow2Neg48 float64Pow2Neg145)

namespace Common.Lengths

/-- The square of the sizes of the two parts of the midpoint of a stored ball. -/
noncomputable def wordSq (a : ComplexBall) : ℝ := (|a.hi.val| + |a.lo.val|) ^ 2 + (|a.ihi.val| + |a.ilo.val|) ^ 2

/-- The norm of a row of midpoints, as stored words. -/
noncomputable def wordNorm {K : ℕ} (row : Fin K → ComplexBall) : ℝ := Real.sqrt (∑ t, wordSq (row t))

/-- The norm of the radii of a row. -/
noncomputable def radNorm {K : ℕ} (row : Fin K → ComplexBall) : ℝ := Real.sqrt (∑ t, (row t).rad.val ^ 2)

/-- What `to_integers` and `row_norms` leave for one row whose words have the norm `N`: `norm` is at most `N` and `rest`
(the error of the rounding to integers) at most `2.1 N`, up to `2^-300`. -/
structure NormAbove (norm rest : Float64Val) (N : ℝ) : Prop where
  norm_le : Up norm (1001 / 1000 * N + 2 ^ (-300 : ℤ))
  rest_le : Up rest (21 / 10 * N + 2 ^ (-300 : ℤ))

/-- What the middle of `ball_product` gives upwards. -/
structure MiddlesAbove (M : ArithModel) {n S K : ℕ} (a : Fin n → Fin K → ComplexBall)
    (b : Fin S → Fin K → ComplexBall) (o : orbit.torus.Middles n S) : Prop where
  /-- `product_of_integers` made no report. -/
  finite : ∀ i j, Float64Val.IsFin (o.h i j)
  /-- The bounds of the error are those of `error_bound` with `alpha = 1`, from the norms of the rows. -/
  bounds : ∃ (na ra : Fin n → Float64Val) (nb rb : Fin S → Float64Val),
    (∀ i, NormAbove (na i) (ra i) (wordNorm (a i))) ∧ (∀ j, NormAbove (nb j) (rb j) (wordNorm (b j))) ∧
    o.row1 = (arith.residue_product.error_bound M na ra nb rb float64One).row1 ∧
    o.col1 = (arith.residue_product.error_bound M na ra nb rb float64One).col1 ∧
    o.row2 = (arith.residue_product.error_bound M na ra nb rb float64One).row2 ∧
    o.col2 = (arith.residue_product.error_bound M na ra nb rb float64One).col2
  /-- `row_norms` of the radii. -/
  radA : ∀ i, Up (o.radA i) (1001 / 1000 * radNorm (a i) + 2 ^ (-300 : ℤ))
  radB : ∀ j, Up (o.radB j) (1001 / 1000 * radNorm (b j) + 2 ^ (-300 : ℤ))

private lemma s300 : (0 : ℝ) < 2 ^ (-300 : ℤ) := by positivity

/-- One rounding upwards of `(x + y) f` for the factors `f` of `error_bound` and `ball_product`, both rounded to
nearest. -/
private lemma up_scaled (M : ArithModel) {x y f : Float64Val} {X Y : ℝ} (hx : Up x X) (hy : Up y Y)
    (hf : Up f (1 + 2 ^ (-40 : ℤ))) (hX : X ≤ P400) (hY : Y ≤ P400)
    (hz : 0 ≤ (M.mul_rn (M.add_rn x y) f).val) :
    Up (M.mul_rn (M.add_rn x y) f) ((1 + 2 ^ (-39 : ℤ)) * (X + Y) + etaMin) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p400 := P400_pos
  have X0 := hx.nonneg
  have Y0 := hy.nonneg
  have q40 : (2 : ℝ) ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have p9big := P900_le_big
  have h49 : 10 * P400 ≤ P900 := zpow_mul_le 4 400 900 (by norm_num) (by norm_num)
  have h := add_rn_le M ⟨hx.1, by rw [abs_of_nonneg hx.2.1]; exact hx.2.2⟩
    ⟨hy.1, by rw [abs_of_nonneg hy.2.1]; exact hy.2.2⟩ (show X + Y ≤ big by linarith only [hX, hY, h49, p9big, p400])
  have hf' : Le f (1 + 2 ^ (-40 : ℤ)) := ⟨hf.1, by rw [abs_of_nonneg hf.2.1]; exact hf.2.2⟩
  have A9 : (1 + u) * (X + Y) ≤ 4 * P400 := by
    have a := mul_le_mul (show 1 + u ≤ 2 by linarith only [u1]) (show X + Y ≤ 2 * P400 by linarith only [hX, hY])
      (add_nonneg X0 Y0) (by norm_num)
    linarith only [a]
  have m := mul_rn_le M h.1 hf' (show (1 + u) * (X + Y) * (1 + 2 ^ (-40 : ℤ)) ≤ big by
    have := mul_le_mul A9 (show 1 + (2 : ℝ) ^ (-40 : ℤ) ≤ 2 by linarith only [q40]) (by positivity)
      (by linarith only [p400] : (0 : ℝ) ≤ 4 * P400)
    linarith only [this, h49, p9big, p400])
  refine ⟨m.1, hz, (le_abs_self _).trans (m.2.trans ?_)⟩
  have k : (1 + u) * ((1 + u) * (1 + 2 ^ (-40 : ℤ))) ≤ 1 + 2 ^ (-39 : ℤ) := by unfold u; norm_num
  have a := mul_le_mul_of_nonneg_right k (add_nonneg X0 Y0)
  linarith only [a, show (1 + u) * ((1 + u) * (X + Y) * (1 + 2 ^ (-40 : ℤ)))
    = (1 + u) * ((1 + u) * (1 + 2 ^ (-40 : ℤ))) * (X + Y) by ring]

private lemma nonneg_mul_rn (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) (h : (M.mul_rn a b).IsFin) : 0 ≤ (M.mul_rn a b).val :=
  (Common.nonNegOrInf_mul_rn M (nonNegOrInf_of_fin ha a0) (nonNegOrInf_of_fin hb b0)).2 h

private lemma nonneg_add_rn (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) (h : (M.add_rn a b).IsFin) : 0 ≤ (M.add_rn a b).val :=
  (nonNegOrInf_add_rn M (nonNegOrInf_of_fin ha a0) (nonNegOrInf_of_fin hb b0)).2 h

/-- `mul_rn (add_rn x y) f` with `x`, `y`, `f` not negative. -/
private lemma up_sum_times (M : ArithModel) {x y f : Float64Val} {X Y : ℝ} (hx : Up x X) (hy : Up y Y)
    (hf : Up f (1 + 2 ^ (-40 : ℤ))) (hX : X ≤ P400) (hY : Y ≤ P400) :
    Up (M.mul_rn (M.add_rn x y) f) ((1 + 2 ^ (-39 : ℤ)) * (X + Y) + etaMin) := by
  have u0 := u_pos'
  have p400 := P400_pos
  have p9big := P900_le_big
  have q40 : (2 : ℝ) ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h49 : 10 * P400 ≤ P900 := zpow_mul_le 4 400 900 (by norm_num) (by norm_num)
  have h := add_rn_le M ⟨hx.1, by rw [abs_of_nonneg hx.2.1]; exact hx.2.2⟩
    ⟨hy.1, by rw [abs_of_nonneg hy.2.1]; exact hy.2.2⟩ (show X + Y ≤ big by linarith only [hX, hY, h49, p9big, p400])
  have s0 := nonneg_add_rn M hx.1 hy.1 hx.2.1 hy.2.1 h.1.1
  have hf' : Le f (1 + 2 ^ (-40 : ℤ)) := ⟨hf.1, by rw [abs_of_nonneg hf.2.1]; exact hf.2.2⟩
  have A9 : (1 + u) * (X + Y) ≤ 4 * P400 := by
    have a := mul_le_mul (show 1 + u ≤ 2 by linarith only [u_tiny]) (show X + Y ≤ 2 * P400 by linarith only [hX, hY])
      (add_nonneg hx.nonneg hy.nonneg) (by norm_num)
    linarith only [a]
  have m := mul_rn_le M h.1 hf' (show (1 + u) * (X + Y) * (1 + 2 ^ (-40 : ℤ)) ≤ big by
    have := mul_le_mul A9 (show 1 + (2 : ℝ) ^ (-40 : ℤ) ≤ 2 by linarith only [q40]) (by positivity)
      (by linarith only [p400] : (0 : ℝ) ≤ 4 * P400)
    linarith only [this, h49, p9big, p400])
  exact up_scaled M hx hy hf hX hY (nonneg_mul_rn M h.1.1 hf.1 s0 hf.2.1 m.1)

private lemma up48 : Up float64OneAddPow2Neg48 (1 + 2 ^ (-40 : ℤ)) := by
  refine ⟨trivial, ?_, ?_⟩
  · change (0 : ℝ) ≤ 1 + 2 ^ (-48 : ℤ); positivity
  · change 1 + (2 : ℝ) ^ (-48 : ℤ) ≤ 1 + 2 ^ (-40 : ℤ)
    exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private lemma up50 : Up float64OneAddPow2Neg50 (1 + 2 ^ (-40 : ℤ)) := by
  refine ⟨trivial, ?_, ?_⟩
  · change (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ); positivity
  · change 1 + (2 : ℝ) ^ (-50 : ℤ) ≤ 1 + 2 ^ (-40 : ℤ)
    exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- A product with a factor near 1 and no sum. -/
private lemma up_times (M : ArithModel) {x f : Float64Val} {X F : ℝ} (hx : Up x X) (hf : Up f F) (hX : X ≤ P400)
    (hF : F ≤ 2) : Up (M.mul_rn x f) ((1 + u) * (X * F) + etaMin) := by
  have p400 := P400_pos
  have m := mul_rn_le M ⟨hx.1, by rw [abs_of_nonneg hx.2.1]; exact hx.2.2⟩
    (show Le f F from ⟨hf.1, by rw [abs_of_nonneg hf.2.1]; exact hf.2.2⟩) (show X * F ≤ big by
      have := mul_le_mul hX hF hf.nonneg p400.le
      linarith only [this, show 10 * P400 ≤ P900 from zpow_mul_le 4 400 900 (by norm_num) (by norm_num),
        P900_le_big, p400])
  exact ⟨m.1, nonneg_mul_rn M hx.1 hf.1 hx.2.1 hf.2.1 m.1, (le_abs_self _).trans m.2⟩

/-- **The bounds of `error_bound`** with `alpha = 1`, from `NormAbove`. -/
private lemma error_bound_above (M : ArithModel) {m n : ℕ} {na ra : Fin m → Float64Val} {nb rb : Fin n → Float64Val}
    {i : Fin m} {j : Fin n} {N Q : ℝ} (ha : NormAbove (na i) (ra i) N) (hb : NormAbove (nb j) (rb j) Q)
    (N0 : 0 ≤ N) (Q0 : 0 ≤ Q) (N9 : N ≤ 2 ^ (10 : ℤ) * P400 / 2 ^ (20 : ℤ)) (Q9 : Q ≤ 2 ^ (10 : ℤ)) :
    let E := arith.residue_product.error_bound M na ra nb rb float64One
    Up (E.row1 i) (212 / 100 * N + 2 ^ (-290 : ℤ)) ∧ Up (E.col1 j) (312 / 100 * Q + 2 ^ (-290 : ℤ)) ∧
      Up (E.row2 i) (312 / 100 * N + 2 ^ (-290 : ℤ)) ∧ Up (E.col2 j) (212 / 100 * Q + 2 ^ (-290 : ℤ)) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p400 := P400_pos
  have t300 := s300
  have N4 : N ≤ P400 / 1000 := by
    refine N9.trans ?_
    have e : (2 : ℝ) ^ (10 : ℤ) * P400 / 2 ^ (20 : ℤ) = P400 / 1024 := by
      have h10 : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
      have h20 : (2 : ℝ) ^ (20 : ℤ) = 1024 * 1024 := by norm_num
      rw [h10, h20]; ring
    rw [e]; linarith only [p400]
  have Q4 : Q ≤ 1024 := Q9.trans (by norm_num)
  have big4 : (100000 : ℝ) ≤ P400 := by
    have : (2 : ℝ) ^ (17 : ℤ) ≤ 2 ^ (400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  have t1 : (2 : ℝ) ^ (-300 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have teta : 1000000 * etaMin ≤ (2 : ℝ) ^ (-300 : ℤ) := zpow_mul_le 20 (-1074) (-300) (by norm_num) (by norm_num)
  have t290 : 100 * (2 : ℝ) ^ (-300 : ℤ) ≤ 2 ^ (-290 : ℤ) := zpow_mul_le 7 (-300) (-290) (by norm_num) (by norm_num)
  have q39 : (2 : ℝ) ^ (-39 : ℤ) ≤ 1 / 100000 := by norm_num
  have q390 : (0 : ℝ) ≤ 2 ^ (-39 : ℤ) := by positivity
  set τ := (2 : ℝ) ^ (-300 : ℤ) with hτ
  have nx : 1001 / 1000 * N + τ ≤ P400 := by linarith only [N4, t1, big4, p400]
  have rx : 21 / 10 * N + τ ≤ P400 := by linarith only [N4, t1, big4, p400]
  have ny : 1001 / 1000 * Q + τ ≤ P400 := by linarith only [Q4, t1, big4]
  have ry : 21 / 10 * Q + τ ≤ P400 := by linarith only [Q4, t1, big4]
  have one : Up float64One.abs 1 := ⟨trivial, by rw [val_abs]; exact abs_nonneg _,
    by rw [val_abs]; change |(1 : ℝ)| ≤ 1; simp⟩
  have nau := up_sum_times M ha.norm_le ha.rest_le up48 nx rx
  set NA := (1 + (2 : ℝ) ^ (-39 : ℤ)) * (1001 / 1000 * N + τ + (21 / 10 * N + τ)) + etaMin with hNA
  have NAle : NA ≤ 3102 / 1000 * N + 3 * τ := by
    have h := mul_le_mul_of_nonneg_right (show 1 + (2 : ℝ) ^ (-39 : ℤ) ≤ 1 + 1 / 100000 by linarith only [q39])
      (show 0 ≤ 1001 / 1000 * N + τ + (21 / 10 * N + τ) by linarith only [N0, t300])
    linarith only [h, hNA, N0, t300, teta, η0]
  have nau' := nau.mono NAle
  have NA4 : 3102 / 1000 * N + 3 * τ ≤ P400 := by linarith only [N4, t1, big4, p400]
  have c145 : Up float64Pow2Neg145 (2 ^ (-145 : ℤ)) :=
    ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-145 : ℤ) by positivity, le_rfl⟩
  have q145 : (2 : ℝ) ^ (-145 : ℤ) ≤ 1 / 100000 := by norm_num
  have q1450 : (0 : ℝ) ≤ 2 ^ (-145 : ℤ) := by positivity
  have small := up_times M nau' c145 NA4 (q145.trans (by norm_num))
  set SM := (1 + u) * ((3102 / 1000 * N + 3 * τ) * 2 ^ (-145 : ℤ)) + etaMin with hSM
  have SMle : SM ≤ N / 10000 + τ := by
    have h1 := mul_le_mul_of_nonneg_left q145 (show 0 ≤ 3102 / 1000 * N + 3 * τ by linarith only [N0, t300])
    have h2 := mul_le_mul (show 1 + u ≤ 2 by linarith only [u1]) h1
      (mul_nonneg (by linarith only [N0, t300]) q1450) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h2, hSM, N0, t300, teta, η0]
  have small' := small.mono SMle
  have a48 := up_times M one up48 (le_trans (by norm_num) big4)
    (by have : (2 : ℝ) ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num); linarith)
  set F := (1 + u) * (1 * (1 + (2 : ℝ) ^ (-40 : ℤ))) + etaMin with hF
  have Fle : F ≤ 1 + 1 / 100000 := by
    have h : (1 + u) * (1 * (1 + (2 : ℝ) ^ (-40 : ℤ))) ≤ 1 + 1 / 1000000 := by unfold u; norm_num
    have e6 : etaMin ≤ 1 / 1000000 :=
      (show etaMin ≤ (2 : ℝ) ^ (-20 : ℤ) from zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (by norm_num)
    exact (hF.le.trans (add_le_add h e6)).trans (by norm_num)
  have F0 := a48.nonneg
  have inner : Up (M.add_rn (ra i) (M.mul_rn (M.mul_rn (M.add_rn (na i) (ra i)) float64OneAddPow2Neg48)
      float64Pow2Neg145)) ((1 + u) * ((21 / 10 * N + τ) + (N / 10000 + τ))) := by
    have h := add_rn_le M ⟨ha.rest_le.1, by rw [abs_of_nonneg ha.rest_le.2.1]; exact ha.rest_le.2.2⟩
      ⟨small'.1, by rw [abs_of_nonneg small'.2.1]; exact small'.2.2⟩
      (show (21 / 10 * N + τ) + (N / 10000 + τ) ≤ big by
        linarith only [N4, t1, big4, p400, show 10 * P400 ≤ P900 from
          zpow_mul_le 4 400 900 (by norm_num) (by norm_num), P900_le_big])
    exact ⟨h.1.1, nonneg_add_rn M ha.rest_le.1 small'.1 ha.rest_le.2.1 small'.2.1 h.1.1,
      (le_abs_self _).trans h.1.2⟩
  set IN := (1 + u) * ((21 / 10 * N + τ) + (N / 10000 + τ)) with hIN
  have INle : IN ≤ 2101 / 1000 * N + 3 * τ := by
    have h := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 100000 by linarith only [u1])
      (show 0 ≤ (21 / 10 * N + τ) + (N / 10000 + τ) by linarith only [N0, t300])
    linarith only [h, hIN, N0, t300]
  have inner' := inner.mono INle
  have row1 := up_times M inner' (a48.mono Fle) (show 2101 / 1000 * N + 3 * τ ≤ P400 by
    linarith only [N4, t1, big4, p400]) (by norm_num)
  have col1 := up_sum_times M hb.norm_le hb.rest_le up48 ny ry
  have row2 := up_times M nau' one NA4 (by norm_num)
  refine ⟨row1.mono ?_, col1.mono ?_, row2.mono ?_, hb.rest_le.mono ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 100000 by linarith only [u1])
      (show 0 ≤ (2101 / 1000 * N + 3 * τ) * (1 + 1 / 100000) by
        have := mul_nonneg (show 0 ≤ 2101 / 1000 * N + 3 * τ by linarith only [N0, t300])
          (show (0 : ℝ) ≤ 1 + 1 / 100000 by norm_num)
        exact this)
    linarith only [h1, N0, t300, teta, η0, t290]
  · have h := mul_le_mul_of_nonneg_right (show 1 + (2 : ℝ) ^ (-39 : ℤ) ≤ 1 + 1 / 100000 by linarith only [q39])
      (show 0 ≤ 1001 / 1000 * Q + τ + (21 / 10 * Q + τ) by linarith only [Q0, t300])
    linarith only [h, Q0, t300, teta, η0, t290]
  · have h := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 100000 by linarith only [u1])
      (show 0 ≤ (3102 / 1000 * N + 3 * τ) * 1 by linarith only [N0, t300])
    linarith only [h, N0, t300, teta, η0, t290]
  · linarith only [Q0, t300, t290]

/-- The radius of a real entry of `ball_product`. -/
private lemma entry_eq (M : ArithModel) {n S : ℕ} (h l : Arr .real n S) (row1 row2 radA : Fin n → Float64Val)
    (col1 col2 radB : Fin S → Float64Val) (i : Fin n) (j : Fin S) :
    arith.balls.ball_product M (k := .real) h l row1 row2 radA col1 col2 radB i j =
      (⟨(h i j : Float64Val), (l i j : Float64Val),
        M.fma_ru (M.mul_rn (M.add_rn (row1 i) (radA i)) float64OneAddPow2Neg50) (col1 j)
          (M.fma_ru (M.mul_rn (M.add_rn (row2 i) (radA i)) float64OneAddPow2Neg50)
            (M.mul_rn (M.add_rn (col2 j) (radB j)) float64OneAddPow2Neg50)
            (M.fma_ru (Float64Val.abs (h i j)) float64Pow2Neg105 float64Zero))⟩ : RealBall) := by
  unfold arith.balls.ball_product arith.balls.widenOf arith.balls.leafOf arith.balls.factorUp
  dsimp only
  rw [ball_widen_def]
  change (⟨(h i j : Float64Val), (l i j : Float64Val),
    M.fma_ru (M.mul_rn (M.add_rn (row1 i) (radA i)) float64OneAddPow2Neg50) (col1 j)
      (M.fma_ru (M.mul_rn (M.add_rn (row2 i) (radA i)) float64OneAddPow2Neg50)
        (M.mul_rn (M.add_rn (col2 j) (radB j)) float64OneAddPow2Neg50)
        (M.fma_ru (mag_R ⟨(h i j : Float64Val), (l i j : Float64Val), float64Zero⟩) float64Pow2Neg105
          float64Zero))⟩ : RealBall) = _
  rw [mag_R_def]

lemma norm_entry (N1 N2 : ℕ) (j : ℤ × ℤ) (s1 s2 : ℕ) : ‖orbit.torus.entry N1 N2 j s1 s2‖ = 1 := by
  unfold orbit.torus.entry
  rw [Complex.norm_exp, Complex.neg_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, neg_zero, Real.exp_zero]

/- In the next two lemmas the power `2^-105` is a variable, so that `linarith` sees it as a letter. -/

private lemma high_arith {H L S A X p v : ℝ} (A0 : 0 ≤ A) (X0 : 0 ≤ X) (H0 : 0 ≤ H)
    (e : H - L - S ≤ 1100000 * A + 10000 * X + p * H) (l : L ≤ v * H) (s : S ≤ 40401 * (201 / 100 * A))
    (k : v + p ≤ 1 / 1000000) : H ≤ 1200000 * A + 20000 * X := by
  have m := mul_le_mul_of_nonneg_right k H0
  rw [add_mul] at m
  linarith only [e, l, s, m, A0, X0, H0]

private lemma inner_arith {H p v e τ : ℝ} (H0 : 0 ≤ H) (p0 : 0 ≤ p) (q : H * p ≤ H / 1000000) (v0 : 0 ≤ v)
    (v2 : v ≤ 2) (e0 : 0 ≤ e) (te : 1000000 * e ≤ τ) : v * (H * p + 0) + e ≤ H / 100000 + τ := by
  have h := mul_le_mul v2 q (mul_nonneg H0 p0) (by norm_num : (0 : ℝ) ≤ 2)
  rw [add_zero]
  linarith only [h, te, e0, H0]

/-- **The factor `G`.** Each entry of the result of `torus_samples` has size at most `4·10^6` times the largest size
of an amplitude. `rad_roots`: the radii of the torus matrix are at most 1/100 (the balls of the roots of unity come from
Arb, L4). -/
theorem torus_size (M : ArithModel) {kernel : ComplexBall → ComplexBall → RealBall → Prog ComplexBall}
    (kc : orbit.torus.KernelContract kernel) {n K N1 N2 n2 : ℕ} (hK : K ≤ 40401)
    {middles : (Fin n → Fin K → ComplexBall) → (Fin (N1 * n2) → Fin K → ComplexBall) →
      Prog (orbit.torus.Middles n (N1 * n2))}
    (mc : orbit.torus.MiddlesContract middles) (N1pos : 0 < N1) (N2pos : 0 < N2) (keys : Fin K → ℤ × ℤ)
    (roots1 : Fin N1 → ComplexBall) (roots2 : Fin N2 → ComplexBall)
    (h1 : ∀ a : Fin N1, EnclosesC (roots1 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N1 : ℝ) * Complex.I)))
    (h2 : ∀ a : Fin N2, EnclosesC (roots2 a) (Complex.exp ((2 * Real.pi * (a : ℕ) / N2 : ℝ) * Complex.I)))
    (small1 : ∀ a : Fin N1, SmallLow (roots1 a).hi (roots1 a).lo ∧ SmallLow (roots1 a).ihi (roots1 a).ilo)
    (small2 : ∀ a : Fin N2, SmallLow (roots2 a).hi (roots2 a).lo ∧ SmallLow (roots2 a).ihi (roots2 a).ilo)
    (rad_roots : ∀ T ∈ orbit.torus.torus_matrix M kernel N1pos N2pos keys none n2 roots1 roots2,
      ∀ r k, (T r k).rad.IsFin ∧ (T r k).rad.val ≤ 1 / 100)
    (amps : Fin n → Fin K → ComplexBall) (X : Fin n → Fin K → ℂ) (enc : ∀ i k, EnclosesC (amps i k) (X i k))
    {A : ℝ} (hA : A ≤ P400 / 2 ^ (20 : ℤ)) (A0 : 0 ≤ A) (sizes : ∀ i k, BoundC (amps i k) A)
    (above : ∀ T o, o ∈ middles amps T → T ∈ orbit.torus.torus_matrix M kernel N1pos N2pos keys none n2 roots1 roots2 →
      MiddlesAbove M amps T o) :
    ∀ out ∈ orbit.torus.torus_samples M kernel middles N1pos N2pos keys roots1 roots2 amps,
      ∀ i j, BoundR (out i j) (4 * 10 ^ 6 * A + 2 ^ (-250 : ℤ) * (1 + A)) := by
  intro out hout i j
  unfold orbit.torus.torus_samples at hout
  simp only [Prog.mem_bind] at hout
  obtain ⟨T, hT, o, ho, rfl⟩ := hout
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p400 := P400_pos
  have t300 := s300
  -- the torus matrix
  set B : Fin (N1 * n2) → Fin K → ℂ := fun r k => (orbit.torus.mult (keys k) : ℂ) *
    orbit.torus.entry N1 N2 (keys k) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 with hB
  have Tc := orbit.torus.torus_matrix.contract M kc N1pos N2pos keys none n2 roots1 roots2 h1 h2 small1 small2
    (fun v hv => by cases hv) T hT
  have Tenc : ∀ r k, EnclosesC (T r k) (B r k) ∧ SmallLow (T r k).hi (T r k).lo ∧ SmallLow (T r k).ihi (T r k).ilo := by
    intro r k
    have h := Tc (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 k
    rw [show ((finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2) = finProdFinEquiv.symm r from rfl,
      Equiv.apply_symm_apply, if_pos rfl] at h
    exact h
  have rads := rad_roots T hT
  obtain ⟨fitA, fitB, mid, -, -⟩ := mc amps T o ho X B enc fun r k => (Tenc r k).1
  have ab := above T o ho hT
  obtain ⟨na, ra, nb, rb, hna, hnb, e1, e2, e3, e4⟩ := ab.bounds
  -- sizes of the two rows
  have afin : ∀ i k, (amps i k).hi.IsFin ∧ (amps i k).ihi.IsFin := fun i k =>
    ⟨(sizes i k).1, (sizes i k).2.2.1⟩
  have KR : (K : ℝ) ≤ 40401 := by exact_mod_cast hK
  have aw : ∀ k, wordSq (amps i k) ≤ A ^ 2 ∧ (amps i k).rad.val ^ 2 ≤ A ^ 2 := by
    intro k
    obtain ⟨-, -, -, -, -, r0, hs⟩ := sizes i k
    unfold sizeC at hs
    have n1 := abs_nonneg (amps i k).hi.val
    have n2' := abs_nonneg (amps i k).lo.val
    have n3 := abs_nonneg (amps i k).ihi.val
    have n4 := abs_nonneg (amps i k).ilo.val
    refine ⟨?_, pow_le_pow_left₀ r0 (by linarith only [hs, n1, n2', n3, n4]) 2⟩
    unfold wordSq
    set p := |(amps i k).hi.val| + |(amps i k).lo.val| with hp
    set q := |(amps i k).ihi.val| + |(amps i k).ilo.val| with hq
    have p0 : 0 ≤ p := add_nonneg n1 n2'
    have q0 : 0 ≤ q := add_nonneg n3 n4
    have pq : p + q ≤ A := by linarith only [hs, r0, hp, hq]
    have h := pow_le_pow_left₀ (add_nonneg p0 q0) pq 2
    have c := mul_nonneg p0 q0
    linarith only [h, c, show (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) by ring]
  have sq201 : ∀ (f : Fin K → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c ^ 2) → Real.sqrt (∑ k, f k) ≤ 201 * c := by
    intro f c c0 hf
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by norm_num) c0, ?_⟩
    have h := Finset.sum_le_card_nsmul Finset.univ f (c ^ 2) fun k _ => hf k
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    refine h.trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (KR.trans (by norm_num)) (sq_nonneg _)
  set N := wordNorm (amps i) with hN
  set Q := wordNorm (T j) with hQ
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have Q0 : 0 ≤ Q := Real.sqrt_nonneg _
  have NA : N ≤ 201 * A := sq201 _ A A0 fun k => (aw k).1
  have RA : radNorm (amps i) ≤ 201 * A := sq201 _ A A0 fun k => (aw k).2
  -- the entries of the torus matrix
  have Bnorm : ∀ r k, ‖B r k‖ ≤ 2 := by
    intro r k
    rw [hB]
    dsimp only
    rw [norm_mul, norm_entry, mul_one, Complex.norm_real]
    unfold orbit.torus.mult
    split_ifs <;> norm_num
  have Tmid : ∀ r k, ‖(⟨(T r k).hi.val + (T r k).lo.val, (T r k).ihi.val + (T r k).ilo.val⟩ : ℂ)‖ ≤ 201 / 100 ∧
      (T r k).hi.IsFin ∧ (T r k).ihi.IsFin := by
    intro r k
    have f := fitB.finite r k
    have fi : (T r k).hi.IsFin ∧ (T r k).ihi.IsFin := by
      have g : ComplexF.IsFin ((T r k).hi, (T r k).ihi) := f
      exact g
    obtain ⟨-, -, -, -, d⟩ := (Tenc r k).1.finite (rads r k).1 fi.1 fi.2
    have h := norm_sub_norm_le (⟨(T r k).hi.val + (T r k).lo.val, (T r k).ihi.val + (T r k).ilo.val⟩ : ℂ) (B r k)
    rw [norm_sub_rev] at h
    exact ⟨by linarith only [h, d, (rads r k).2, Bnorm r k], fi⟩
  have word_le : ∀ (h l : Float64Val), |l.val| ≤ 2 * u * |h.val| → |h.val| + |l.val| ≤ (1 + 5 * u) * |h.val + l.val| := by
    intro h l hl
    have a := abs_sub_abs_le_abs_sub h.val (-l.val)
    rw [abs_neg, sub_neg_eq_add] at a
    have a' : (1 - 2 * u) * |h.val| ≤ |h.val + l.val| := by linarith only [a, hl]
    have b := mul_le_mul_of_nonneg_left a' (show 0 ≤ 1 + 5 * u by linarith only [u0])
    have c : 1 + 2 * u ≤ (1 + 5 * u) * (1 - 2 * u) := by nlinarith only [u0, u1]
    have d := mul_le_mul_of_nonneg_right c (abs_nonneg h.val)
    linarith only [hl, b, d]
  have Tw : ∀ r k, wordSq (T r k) ≤ (203 / 100) ^ 2 ∧ (T r k).rad.val ^ 2 ≤ (1 / 100) ^ 2 := by
    intro r k
    obtain ⟨m, fh, fi⟩ := Tmid r k
    have s1 := (Tenc r k).2.1 fh
    have s2 := (Tenc r k).2.2 fi
    have r0 := (Tenc r k).1.1.2 (rads r k).1
    refine ⟨?_, pow_le_pow_left₀ r0 (rads r k).2 2⟩
    have w1 := word_le _ _ s1.2
    have w2 := word_le _ _ s2.2
    have q1 := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) w1 2
    have q2 := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) w2 2
    have ms := pow_le_pow_left₀ (norm_nonneg _) m 2
    rw [Complex.sq_norm, Complex.normSq_mk] at ms
    unfold wordSq
    rw [mul_pow, sq_abs] at q1 q2
    have k5 : (1 + 5 * u) ^ 2 ≤ 1 + 1 / 1000 := by unfold u; norm_num
    have k0 : 0 ≤ (1 + 5 * u) ^ 2 := sq_nonneg _
    have z : 0 ≤ ((T r k).hi.val + (T r k).lo.val) ^ 2 + ((T r k).ihi.val + (T r k).ilo.val) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have prod := mul_le_mul k5 (show ((T r k).hi.val + (T r k).lo.val) ^ 2
        + ((T r k).ihi.val + (T r k).ilo.val) ^ 2 ≤ (201 / 100) ^ 2 by
      linarith only [ms, sq ((T r k).hi.val + (T r k).lo.val), sq ((T r k).ihi.val + (T r k).ilo.val)]) z
      (by norm_num : (0 : ℝ) ≤ 1 + 1 / 1000)
    have num : (1 + 1 / 1000) * (201 / 100 : ℝ) ^ 2 ≤ (203 / 100) ^ 2 := by norm_num
    linarith only [q1, q2, prod, num, show (1 + 5 * u) ^ 2 * (((T r k).hi.val + (T r k).lo.val) ^ 2
      + ((T r k).ihi.val + (T r k).ilo.val) ^ 2) = (1 + 5 * u) ^ 2 * ((T r k).hi.val + (T r k).lo.val) ^ 2
        + (1 + 5 * u) ^ 2 * ((T r k).ihi.val + (T r k).ilo.val) ^ 2 by ring]
  have QA : Q ≤ 201 * (203 / 100) := sq201 _ _ (by norm_num) fun k => (Tw j k).1
  have RB : radNorm (T j) ≤ 201 * (1 / 100) := sq201 _ _ (by norm_num) fun k => (Tw j k).2
  have RA0 : 0 ≤ radNorm (amps i) := Real.sqrt_nonneg _
  have RB0 : 0 ≤ radNorm (T j) := Real.sqrt_nonneg _
  -- the bounds of the error
  have A4 : 201 * A ≤ P400 / 1100 := by
    have e : P400 / 2 ^ (20 : ℤ) = P400 / 1048576 := by norm_num
    linarith only [hA, e, p400]
  have big4 : (100000 : ℝ) ≤ P400 := by
    have : (2 : ℝ) ^ (17 : ℤ) ≤ 2 ^ (400 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num) this
  have E := error_bound_above M (na := na) (ra := ra) (nb := nb) (rb := rb) (i := i) (j := j) (hna i) (hnb j) N0 Q0
    (by
      have e : (2 : ℝ) ^ (10 : ℤ) * P400 / 2 ^ (20 : ℤ) = P400 / 1024 := by
        have h10 : (2 : ℝ) ^ (10 : ℤ) = 1024 := by norm_num
        have h20 : (2 : ℝ) ^ (20 : ℤ) = 1024 * 1024 := by norm_num
        rw [h10, h20]; ring
      rw [← hN, e]; linarith only [NA, A4, p400])
    (by rw [← hQ]; exact QA.trans (by norm_num))
  dsimp only at E
  rw [← e1, ← e2, ← e3, ← e4, ← hN, ← hQ] at E
  obtain ⟨row1, col1, row2, col2⟩ := E
  set τ := (2 : ℝ) ^ (-290 : ℤ) with hτ
  have τ0 : 0 < τ := by positivity
  have τ1 : τ ≤ 1 / 100000 := by
    have : τ ≤ 2 ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have teta : 1000000 * etaMin ≤ τ := zpow_mul_le 20 (-1074) (-290) (by norm_num) (by norm_num)
  have τ3 : (2 : ℝ) ^ (-300 : ℤ) ≤ τ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have radAu := (ab.radA i).mono (show 1001 / 1000 * radNorm (amps i) + 2 ^ (-300 : ℤ)
    ≤ 1001 / 1000 * radNorm (amps i) + τ by linarith only [τ3])
  have radBu := (ab.radB j).mono (show 1001 / 1000 * radNorm (T j) + 2 ^ (-300 : ℤ)
    ≤ 1001 / 1000 * radNorm (T j) + τ by linarith only [τ3])
  have r1 := up_sum_times M row1 radAu up50 (by linarith only [NA, A4, τ1, big4, N0, p400])
    (by linarith only [RA, A4, τ1, big4, p400])
  have r2 := up_sum_times M row2 radAu up50 (by linarith only [NA, A4, τ1, big4, N0, p400])
    (by linarith only [RA, A4, τ1, big4, p400])
  have c2 := up_sum_times M col2 radBu up50 (by linarith only [QA, τ1, big4])
    (by linarith only [RB, τ1, big4])
  have RAA := RA
  have q39 : (2 : ℝ) ^ (-39 : ℤ) ≤ 1 / 100000 := by norm_num
  have scale : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (1 + 2 ^ (-39 : ℤ)) * x + etaMin ≤ (1 + 1 / 100000) * y + etaMin := by
    intro x y x0 xy
    exact add_le_add (mul_le_mul (add_le_add le_rfl q39) xy x0 (by norm_num)) le_rfl
  have r1' : Up (M.mul_rn (M.add_rn (o.row1 i) (o.radA i)) float64OneAddPow2Neg50) (650 * A + 3 * τ) := by
    refine r1.mono ((scale _ (212 / 100 * N + 1001 / 1000 * radNorm (amps i) + 2 * τ)
      (add_nonneg row1.nonneg radAu.nonneg) (by linarith only)).trans ?_)
    linarith only [NA, RAA, N0, RA0, A0, τ0, teta, η0]
  have r2' : Up (M.mul_rn (M.add_rn (o.row2 i) (o.radA i)) float64OneAddPow2Neg50) (850 * A + 3 * τ) := by
    refine r2.mono ((scale _ (312 / 100 * N + 1001 / 1000 * radNorm (amps i) + 2 * τ)
      (add_nonneg row2.nonneg radAu.nonneg) (by linarith only)).trans ?_)
    linarith only [NA, RAA, N0, RA0, A0, τ0, teta, η0]
  have c1' : Up (o.col1 j) 1300 := col1.mono (by linarith only [QA, τ1])
  have c2' : Up (M.mul_rn (M.add_rn (o.col2 j) (o.radB j)) float64OneAddPow2Neg50) 870 := by
    refine c2.mono ((scale _ (212 / 100 * Q + 1001 / 1000 * radNorm (T j) + 2 * τ)
      (add_nonneg col2.nonneg radBu.nonneg) (by linarith only)).trans ?_)
    linarith only [QA, RB, Q0, RB0, τ1, teta, η0]
  -- the middle
  have low := mid.low i j
  have hfin : Float64Val.IsFin (o.h i j) := ab.finite i j
  have err := mid.error i j hfin
  set H := Float64Val.val (o.h i j) with hH
  set L := Float64Val.val (o.l i j) with hL
  have lowL : Float64Val.IsFin (o.l i j) ∧ |L| ≤ u * |H| := low hfin
  -- the exact sum
  set S := ∑ t : Fin K ⊕ Fin K,
    ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (amps i k)).re)
      (fun k => (arith.balls.midpoint (k := .complex) (amps i k)).im) t : ℝ) : ℂ) *
    ((Sum.elim (fun k => (arith.balls.midpoint (k := .complex) (T j k)).re)
      (fun k => (arith.balls.midpoint (k := .complex) (T j k)).im) t : ℝ) : ℂ) with hS
  have mre : ∀ a : ComplexBall, (arith.balls.midpoint (k := .complex) a).re = a.hi.val + a.lo.val ∧
      (arith.balls.midpoint (k := .complex) a).im = a.ihi.val + a.ilo.val := fun a => ⟨rfl, rfl⟩
  have Sle : ‖S‖ ≤ 40401 * (201 / 100 * A) := by
    rw [hS, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans ?_
    have each : ∀ k ∈ Finset.univ, ‖((arith.balls.midpoint (k := .complex) (amps i k)).re : ℂ)
          * ((arith.balls.midpoint (k := .complex) (T j k)).re : ℂ)
        + ((arith.balls.midpoint (k := .complex) (amps i k)).im : ℂ)
          * ((arith.balls.midpoint (k := .complex) (T j k)).im : ℂ)‖ ≤ 201 / 100 * A := by
      intro k _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        (mre _).1, (mre _).2, (mre (T j k)).1, (mre (T j k)).2, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have m := (Tmid j k).1
      have t1 := Complex.abs_re_le_norm (⟨(T j k).hi.val + (T j k).lo.val, (T j k).ihi.val + (T j k).ilo.val⟩ : ℂ)
      have t2 := Complex.abs_im_le_norm (⟨(T j k).hi.val + (T j k).lo.val, (T j k).ihi.val + (T j k).ilo.val⟩ : ℂ)
      dsimp only at t1 t2
      obtain ⟨-, -, -, -, -, r0, hs⟩ := sizes i k
      unfold sizeC at hs
      have s1 := abs_add_le (amps i k).hi.val (amps i k).lo.val
      have s2 := abs_add_le (amps i k).ihi.val (amps i k).ilo.val
      have a1 := mul_le_mul_of_nonneg_left (t1.trans m) (abs_nonneg ((amps i k).hi.val + (amps i k).lo.val))
      have a2 := mul_le_mul_of_nonneg_left (t2.trans m) (abs_nonneg ((amps i k).ihi.val + (amps i k).ilo.val))
      linarith only [a1, a2, s1, s2, hs, r0]
    have h := Finset.sum_le_card_nsmul Finset.univ _ _ each
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right KR (by linarith only [A0]))
  -- the high word
  set W := 214 / 100 * N * (313 / 100 * Q) + 314 / 100 * N * (214 / 100 * Q) with hW
  have errS : |H| - |L| - ‖S‖ ≤ (o.row1 i).val * (o.col1 j).val + (o.row2 i).val * (o.col2 j).val
      + 2 ^ (-105 : ℤ) * |H| := by
    have e : ‖(Float64Val.val (o.h i j) : ℂ) + (Float64Val.val (o.l i j) : ℂ) - S‖
        ≤ (o.row1 i).val * (o.col1 j).val + (o.row2 i).val * (o.col2 j).val + 2 ^ (-105 : ℤ) * |H| := err
    rw [← hH, ← hL, ← Complex.ofReal_add] at e
    have a := norm_sub_norm_le ((H + L : ℝ) : ℂ) S
    rw [Complex.norm_real, Real.norm_eq_abs] at a
    have b := abs_sub_abs_le_abs_sub H (-L)
    rw [abs_neg, sub_neg_eq_add] at b
    linarith only [a, b, e]
  have prods : (o.row1 i).val * (o.col1 j).val + (o.row2 i).val * (o.col2 j).val
      ≤ (212 / 100 * N + τ) * (312 / 100 * Q + τ) + (312 / 100 * N + τ) * (212 / 100 * Q + τ) :=
    add_le_add (mul_le_mul row1.2.2 col1.2.2 col1.2.1 row1.nonneg)
      (mul_le_mul row2.2.2 col2.2.2 col2.2.1 row2.nonneg)
  have NQ : N * Q ≤ 201 * A * (201 * (203 / 100)) := mul_le_mul NA QA Q0 (by linarith only [A0])
  have prods' : (212 / 100 * N + τ) * (312 / 100 * Q + τ) + (312 / 100 * N + τ) * (212 / 100 * Q + τ)
      ≤ 1100000 * A + 10000 * τ * (1 + A) := by
    have e : (212 / 100 * N + τ) * (312 / 100 * Q + τ) + (312 / 100 * N + τ) * (212 / 100 * Q + τ)
        = 2 * (212 / 100 * (312 / 100)) * (N * Q) + τ * (524 / 100 * (N + Q)) + 2 * (τ * τ) := by ring
    have a : τ * (524 / 100 * (N + Q)) ≤ τ * (5000 * (1 + A)) :=
      mul_le_mul_of_nonneg_left (by linarith only [NA, QA, A0]) τ0.le
    have b : τ * τ ≤ τ * 1 := mul_le_mul_of_nonneg_left (by linarith only [τ1]) τ0.le
    have c := mul_nonneg τ0.le A0
    linarith only [e, a, b, c, NQ, A0, τ0, show τ * (5000 * (1 + A)) = 5000 * τ + 5000 * (τ * A) by ring,
      show 10000 * τ * (1 + A) = 10000 * τ + 10000 * (τ * A) by ring]
  have Hle : |H| ≤ 1200000 * A + 20000 * (τ * (1 + A)) := by
    have k : u + 2 ^ (-105 : ℤ) ≤ 1 / 1000000 := by unfold u; norm_num
    have e : |H| - |L| - ‖S‖ ≤ 1100000 * A + 10000 * (τ * (1 + A)) + 2 ^ (-105 : ℤ) * |H| := by
      rw [← mul_assoc (10000 : ℝ)]
      exact errS.trans (add_le_add (prods.trans prods') le_rfl)
    exact high_arith A0 (mul_nonneg τ0.le (by linarith only [A0])) (abs_nonneg H) e lowL.2 Sle k
  -- the radius
  have c105 : Up float64Pow2Neg105 (2 ^ (-105 : ℤ)) :=
    ⟨trivial, show (0 : ℝ) ≤ 2 ^ (-105 : ℤ) by positivity, le_rfl⟩
  have habs : Up (Float64Val.abs (o.h i j)) |H| := up_abs (le_self hfin)
  have Htop : |H| ≤ P400 * 4 := by
    have t20 : τ ≤ 2 ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have n20 : (20000 : ℝ) * 2 ^ (-20 : ℤ) ≤ 1 := by norm_num
    have τ2 : 20000 * τ ≤ 1 := by linarith only [t20, n20]
    have τA := mul_le_mul_of_nonneg_right τ2 (show 0 ≤ 1 + A by linarith only [A0])
    have e : P400 / 2 ^ (20 : ℤ) = P400 / 1048576 := by norm_num
    linarith only [Hle, τA, hA, e, p400, big4, A0,
      show 20000 * τ * (1 + A) = 20000 * (τ * (1 + A)) by ring]
  have h89 : 1000000 * P400 ≤ P900 := zpow_mul_le 20 400 900 (by norm_num) (by norm_num)
  have p9big := P900_le_big
  have q105 : (2 : ℝ) ^ (-105 : ℤ) ≤ 1 / 1000000 := by norm_num
  have q1050 : (0 : ℝ) ≤ 2 ^ (-105 : ℤ) := by positivity
  have Hq : |H| * 2 ^ (-105 : ℤ) ≤ |H| / 1000000 := by
    have := mul_le_mul_of_nonneg_left q105 (abs_nonneg H)
    linarith only [this]
  have in3 := (fma_ru_up M habs c105 up_zero (by
    rw [add_zero]
    refine (mul_le_of_le_one_right (abs_nonneg H) (q105.trans (by norm_num))).trans (Htop.trans ?_)
    rw [mul_comm]
    exact zpow_mul_le 2 400 1000 (by norm_num) (by norm_num))).1
  set I3 := (1 + 2 * u) * (|H| * 2 ^ (-105 : ℤ) + 0) + etaMin with hI3
  have I3le : I3 ≤ |H| / 100000 + τ :=
    inner_arith (abs_nonneg H) q1050 Hq (by linarith only [u0]) (by linarith only [u1]) η0.le teta
  have in3' := in3.mono I3le
  have r24 : (850 * A + 3 * τ) * 870 ≤ P400 * 1000 := by
    have e : P400 / 2 ^ (20 : ℤ) = P400 / 1048576 := by norm_num
    linarith only [hA, e, p400, τ1, big4]
  have in2 := (fma_ru_up M r2' c2' in3' (by
    linarith only [r24, Htop, τ1, h89, p9big, p400, big4])).1
  set I2 := (1 + 2 * u) * ((850 * A + 3 * τ) * 870 + (|H| / 100000 + τ)) + etaMin with hI2
  have I2le : I2 ≤ 740000 * A + |H| / 10000 + 3000 * τ := by
    have h := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 1 + 1 / 1000000 by linarith only [u1])
      (show 0 ≤ (850 * A + 3 * τ) * 870 + (|H| / 100000 + τ) by linarith only [A0, τ0, abs_nonneg H])
    linarith only [h, hI2, A0, τ0, teta, η0, abs_nonneg H]
  have in2' := in2.mono I2le
  have r13 : (650 * A + 3 * τ) * 1300 ≤ P400 * 1000 := by
    have e : P400 / 2 ^ (20 : ℤ) = P400 / 1048576 := by norm_num
    linarith only [hA, e, p400, τ1, big4]
  have in1 := (fma_ru_up M r1' c1' in2' (by
    have e : P400 / 2 ^ (20 : ℤ) = P400 / 1048576 := by norm_num
    linarith only [r13, hA, e, Htop, τ1, h89, p9big, p400, big4])).1
  -- the result
  rw [entry_eq]
  refine ⟨hfin, lowL.1, in1.1, in1.2.1, ?_⟩
  unfold sizeR
  dsimp only
  rw [← hH, ← hL]
  have radle := in1.2.2
  have radle' : (1 + 2 * u) * ((650 * A + 3 * τ) * 1300 + (740000 * A + |H| / 10000 + 3000 * τ)) + etaMin
      ≤ 1600000 * A + |H| / 1000 + 10000 * τ := by
    have h := mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 1 + 1 / 1000000 by linarith only [u1])
      (show 0 ≤ (650 * A + 3 * τ) * 1300 + (740000 * A + |H| / 10000 + 3000 * τ) by
        linarith only [A0, τ0, abs_nonneg H])
    linarith only [h, A0, τ0, teta, η0, abs_nonneg H]
  have fin250 : 100000 * τ ≤ (2 : ℝ) ^ (-250 : ℤ) := zpow_mul_le 17 (-290) (-250) (by norm_num) (by norm_num)
  have fin := mul_le_mul_of_nonneg_right fin250 (show 0 ≤ 1 + A by linarith only [A0])
  have l := lowL.2
  have lH : u * |H| ≤ |H| / 1000 := by
    have := mul_le_mul_of_nonneg_right (show u ≤ 1 / 1000 by linarith only [u1]) (abs_nonneg H)
    linarith only [this]
  have τA := mul_nonneg τ0.le A0
  refine le_trans (b := 4 * 10 ^ 6 * A + 100000 * τ * (1 + A)) ?_ (add_le_add le_rfl fin)
  linarith only [radle, radle', l, lH, Hle, A0, τ0, τA,
    show 100000 * τ * (1 + A) = 100000 * τ + 100000 * (τ * A) by ring,
    show 20000 * (τ * (1 + A)) = 20000 * τ + 20000 * (τ * A) by ring]

end Common.Lengths
