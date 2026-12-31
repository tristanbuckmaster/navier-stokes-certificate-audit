import Mathlib

/-!
Neutral mathematics for `AdjointSharpProof.lean` (no names of the program).
`node_le`: one node of a rounded sum of three products, its square and two products; `blocks_root`, `blocks_plain`:
weighted sums over many blocks against a rounded sequential sum.
-/

namespace BlockSums

open Finset

private lemma tiny_le (c : ℝ) (k m n : ℕ) (h : c ≤ 10 ^ k) (e : k + n ≤ m) : c * (1 / 10 ^ m) ≤ 1 / 10 ^ n := by
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc c * 10 ^ n ≤ 10 ^ k * 10 ^ n := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (10 : ℝ) ^ (k + n) := (pow_add _ _ _).symm
    _ ≤ 10 ^ m := pow_le_pow_right₀ (by norm_num) e

private lemma one_sub_mul_le_pow (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u ≤ (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : (1 - (k : ℝ) * u) * (1 - u) - (1 - ((k : ℝ) + 1) * u) = (k : ℝ) * u ^ 2 := by ring
    have h4 : 0 ≤ (k : ℝ) * u ^ 2 := by positivity
    linarith

private lemma pow_le_one_real (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    a ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h : a ^ k * a ≤ 1 * a := mul_le_mul_of_nonneg_right ih ha0
    linarith

private lemma sqrt_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  have h1 : x + y ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    have hmul : 0 ≤ Real.sqrt x * Real.sqrt y :=
      mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    have hid : (Real.sqrt x + Real.sqrt y) ^ 2 =
        Real.sqrt x ^ 2 + 2 * (Real.sqrt x * Real.sqrt y) + Real.sqrt y ^ 2 := by ring
    linarith
  calc Real.sqrt (x + y)
      ≤ Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt x + Real.sqrt y :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))

private lemma sum_mul_sq_le (T : ℕ) (f g : Fin T → ℝ) :
    (∑ i : Fin T, f i * g i) ^ 2 ≤ (∑ i : Fin T, f i ^ 2) * (∑ i : Fin T, g i ^ 2) := by
  have h0 : 0 ≤ ∑ i : Fin T, ∑ j : Fin T, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have h1 : (∑ i : Fin T, ∑ j : Fin T, (f i * g j - f j * g i) ^ 2) =
      2 * ((∑ i : Fin T, f i ^ 2) * (∑ j : Fin T, g j ^ 2) - (∑ i : Fin T, f i * g i) ^ 2) := by
    have hexp : ∀ i j : Fin T, (f i * g j - f j * g i) ^ 2 =
        f i ^ 2 * g j ^ 2 + g i ^ 2 * f j ^ 2 - 2 * (f i * g i) * (f j * g j) := by
      intro i j; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma sqrt_sum_add_sq_le (T : ℕ) (a b : Fin T → ℝ) :
    Real.sqrt (∑ i : Fin T, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : Fin T, a i ^ 2) + Real.sqrt (∑ i : Fin T, b i ^ 2) := by
  have hA : 0 ≤ ∑ i : Fin T, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i : Fin T, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∑ i : Fin T, a i * b i ≤
      Real.sqrt (∑ i : Fin T, a i ^ 2) * Real.sqrt (∑ i : Fin T, b i ^ 2) := by
    have hsq := sum_mul_sq_le T a b
    have h1 : Real.sqrt ((∑ i : Fin T, a i * b i) ^ 2) ≤
        Real.sqrt ((∑ i : Fin T, a i ^ 2) * (∑ i : Fin T, b i ^ 2)) :=
      Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hA] at h1
    exact le_trans (le_abs_self _) h1
  have hsum : ∑ i : Fin T, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i : Fin T, a i ^ 2) + Real.sqrt (∑ i : Fin T, b i ^ 2)) ^ 2 := by
    have hexp : ∑ i : Fin T, (a i + b i) ^ 2 =
        (∑ i : Fin T, a i ^ 2) + 2 * (∑ i : Fin T, a i * b i) + (∑ i : Fin T, b i ^ 2) := by
      have h' : ∀ i : Fin T, (a i + b i) ^ 2 = a i ^ 2 + 2 * (a i * b i) + b i ^ 2 :=
        fun i => by ring
      simp_rw [h']
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsqA : Real.sqrt (∑ i : Fin T, a i ^ 2) ^ 2 = ∑ i : Fin T, a i ^ 2 := Real.sq_sqrt hA
    have hsqB : Real.sqrt (∑ i : Fin T, b i ^ 2) ^ 2 = ∑ i : Fin T, b i ^ 2 := Real.sq_sqrt hB
    have hid : (Real.sqrt (∑ i : Fin T, a i ^ 2) + Real.sqrt (∑ i : Fin T, b i ^ 2)) ^ 2 =
        Real.sqrt (∑ i : Fin T, a i ^ 2) ^ 2 +
          2 * (Real.sqrt (∑ i : Fin T, a i ^ 2) * Real.sqrt (∑ i : Fin T, b i ^ 2)) +
          Real.sqrt (∑ i : Fin T, b i ^ 2) ^ 2 := by ring
    linarith
  calc Real.sqrt (∑ i : Fin T, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i : Fin T, a i ^ 2) + Real.sqrt (∑ i : Fin T, b i ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ i : Fin T, a i ^ 2) + Real.sqrt (∑ i : Fin T, b i ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma sq_add_three_eta_le (S u η : ℝ) (u0 : 0 ≤ u) (uv : u = 1 / 2 ^ 53)
    (η0 : 0 ≤ η) (η1 : η ≤ 1 / 10 ^ 300) :
    (S + 3 * η) ^ 2 ≤ (1 + u) * S ^ 2 + η := by
  have hu2 : u * (2 : ℝ) ^ 53 = 1 := by rw [uv]; norm_num
  have hid : (1 + u) * S ^ 2 + (9 + 9 * (2 : ℝ) ^ 53) * η ^ 2 - (S + 3 * η) ^ 2 =
      u * (S - 3 * (2 : ℝ) ^ 53 * η) ^ 2 := by
    calc (1 + u) * S ^ 2 + (9 + 9 * (2 : ℝ) ^ 53) * η ^ 2 - (S + 3 * η) ^ 2
        = u * S ^ 2 - 6 * (u * (2 : ℝ) ^ 53) * S * η +
            9 * (u * (2 : ℝ) ^ 53) * (2 : ℝ) ^ 53 * η ^ 2 := by
          rw [hu2]; ring
      _ = u * (S - 3 * (2 : ℝ) ^ 53 * η) ^ 2 := by ring
  have hnonneg : 0 ≤ u * (S - 3 * (2 : ℝ) ^ 53 * η) ^ 2 :=
    mul_nonneg u0 (sq_nonneg _)
  have h9 : (9 + 9 * (2 : ℝ) ^ 53) * η ≤ 1 := by
    calc (9 + 9 * (2 : ℝ) ^ 53) * η
        ≤ (9 + 9 * (2 : ℝ) ^ 53) * (1 / 10 ^ 300) :=
          mul_le_mul_of_nonneg_left η1 (by norm_num)
      _ ≤ 1 / 10 ^ 0 := tiny_le _ 17 300 0 (by norm_num) (by omega)
      _ = 1 := by rw [pow_zero, div_one]
  have h9η : (9 + 9 * (2 : ℝ) ^ 53) * η ^ 2 ≤ η := by
    have h := mul_le_mul_of_nonneg_right h9 η0
    have hid2 : (9 + 9 * (2 : ℝ) ^ 53) * η * η = (9 + 9 * (2 : ℝ) ^ 53) * η ^ 2 := by ring
    linarith
  linarith

private lemma node_chain_le (u η W w S Q m t : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15) (η0 : 0 ≤ η) (W0 : 0 ≤ W) (ww : W ≤ w)
    (Ql : (1 - u) * S ^ 2 - η / 2 ≤ Q)
    (ml : (1 - u) * (12 * Q) - η / 2 ≤ m) (m0 : 0 ≤ m)
    (tl : (1 - u) * (m * w) - η / 2 ≤ t) :
    12 * S ^ 2 * W ≤ (1 + 4 * u) * (t + (7 * W + 1 / 2) * η) := by
  have hu1 : u ≤ 1 := by linarith
  have h1u : 0 ≤ 1 - u := by linarith
  have h1 : (1 - u) * S ^ 2 ≤ Q + η / 2 := by linarith
  have h2 : 12 * (1 - u) ^ 2 * S ^ 2 ≤ m + 7 * η := by
    have hm1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (1 - u) by linarith)
    have hid1 : 12 * (1 - u) * ((1 - u) * S ^ 2) = 12 * (1 - u) ^ 2 * S ^ 2 := by ring
    have hid2 : 12 * (1 - u) * (Q + η / 2) =
        (1 - u) * (12 * Q) + 6 * η - 6 * (u * η) := by ring
    have huη : 0 ≤ u * η := mul_nonneg u0 η0
    linarith
  have h3 : 12 * (1 - u) ^ 3 * S ^ 2 * W ≤ t + (7 * W + 1 / 2) * η := by
    have hm2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1u W0)
    have hid1 : (1 - u) * W * (12 * (1 - u) ^ 2 * S ^ 2) =
        12 * (1 - u) ^ 3 * S ^ 2 * W := by ring
    have hid2 : (1 - u) * W * (m + 7 * η) =
        (1 - u) * (m * W) + 7 * (W * η) - 7 * (u * (W * η)) := by ring
    have hmw : (1 - u) * (m * W) ≤ (1 - u) * (m * w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ww m0) h1u
    have huWη : 0 ≤ u * (W * η) := mul_nonneg u0 (mul_nonneg W0 η0)
    have hid3 : (7 * W + 1 / 2) * η = 7 * (W * η) + η / 2 := by ring
    linarith
  have hbern3 : 1 - 3 * u ≤ (1 - u) ^ 3 := by
    simpa using one_sub_mul_le_pow u u0 hu1 3
  have hSW0 : 0 ≤ 12 * S ^ 2 * W := by positivity
  have h4 : (1 - 3 * u) * (12 * S ^ 2 * W) ≤ t + (7 * W + 1 / 2) * η := by
    have h := mul_le_mul_of_nonneg_right hbern3 hSW0
    have hid : (1 - u) ^ 3 * (12 * S ^ 2 * W) = 12 * (1 - u) ^ 3 * S ^ 2 * W := by ring
    linarith
  have hinv3 : 1 ≤ (1 + 4 * u) * (1 - 3 * u) := by
    have hid : (1 + 4 * u) * (1 - 3 * u) - 1 = u * (1 - 12 * u) := by ring
    have hpos : 0 ≤ u * (1 - 12 * u) := mul_nonneg u0 (by linarith)
    linarith
  have h5 : 12 * S ^ 2 * W ≤ (1 + 4 * u) * ((1 - 3 * u) * (12 * S ^ 2 * W)) := by
    have h := mul_le_mul_of_nonneg_right hinv3 hSW0
    rw [one_mul] at h
    exact h.trans (le_of_eq (by ring))
  exact le_trans h5 (mul_le_mul_of_nonneg_left h4 (by linarith))

private lemma sum_rho_le (T : ℕ) (hT : T ≤ 10 ^ 6) (ρ ρh : Fin T → ℝ)
    (ρ1 : ∀ t, ρ t ≤ ρh t) (ρ2 : ∀ t, ρh t ≤ 2) :
    ∑ t : Fin T, ρ t ≤ 2 * 10 ^ 6 := by
  have h1 : ∑ t : Fin T, ρ t ≤ ∑ _t : Fin T, (2 : ℝ) :=
    Finset.sum_le_sum fun t _ => le_trans (ρ1 t) (ρ2 t)
  have h2 : (∑ _t : Fin T, (2 : ℝ)) = (T : ℝ) * 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT' : (T : ℝ) ≤ 10 ^ 6 := by exact_mod_cast hT
  linarith

private lemma weighted_sum_le_S (T : ℕ) (hT : T ≤ 10 ^ 6) (ρ ρh h y : Fin T → ℝ) (S u η : ℝ)
    (u0 : 0 ≤ u) (uv : u = 1 / 2 ^ 53) (η0 : 0 ≤ η)
    (ρ0 : ∀ t, 0 ≤ ρ t) (ρ1 : ∀ t, ρ t ≤ ρh t) (h0 : ∀ t, 0 ≤ h t)
    (hy : ∀ t, (1 - u) * (ρh t * h t) - η ≤ y t)
    (hS : (1 - u) ^ T * ∑ t, y t - T * η ≤ S) :
    ∑ t : Fin T, ρ t * h t ≤ (1 + 5 / 10 ^ 10) * (S + 2 * 10 ^ 6 * η) := by
  have hu1 : u ≤ 1 := by rw [uv]; norm_num
  have h1u : 0 ≤ 1 - u := by linarith
  have hsum_rh : ∑ t : Fin T, ρ t * h t ≤ ∑ t : Fin T, ρh t * h t :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (ρ1 t) (h0 t)
  have hsum_nonneg : 0 ≤ ∑ t : Fin T, ρ t * h t :=
    Finset.sum_nonneg fun t _ => mul_nonneg (ρ0 t) (h0 t)
  have hsum_y : (1 - u) * (∑ t : Fin T, ρh t * h t) - (T : ℝ) * η ≤ ∑ t : Fin T, y t := by
    have h1 : ∑ t : Fin T, ((1 - u) * (ρh t * h t) - η) ≤ ∑ t : Fin T, y t :=
      Finset.sum_le_sum fun t _ => hy t
    have h2 : ∑ t : Fin T, ((1 - u) * (ρh t * h t) - η) =
        (1 - u) * (∑ t : Fin T, ρh t * h t) - (T : ℝ) * η := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hpow0 : 0 ≤ (1 - u) ^ T := pow_nonneg h1u T
  have hpow1 : (1 - u) ^ T ≤ 1 := pow_le_one_real (1 - u) h1u (by linarith) T
  have hmul : (1 - u) ^ (T + 1) * (∑ t : Fin T, ρh t * h t) - (1 - u) ^ T * ((T : ℝ) * η) ≤
      (1 - u) ^ T * (∑ t : Fin T, y t) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_y hpow0
    have h2 : (1 - u) ^ T * ((1 - u) * (∑ t : Fin T, ρh t * h t) - (T : ℝ) * η) =
        (1 - u) ^ (T + 1) * (∑ t : Fin T, ρh t * h t) - (1 - u) ^ T * ((T : ℝ) * η) := by
      rw [pow_succ]; ring
    linarith
  have hTη0 : 0 ≤ (T : ℝ) * η := mul_nonneg (Nat.cast_nonneg T) η0
  have hpow_Tη : (1 - u) ^ T * ((T : ℝ) * η) ≤ (T : ℝ) * η := by
    have h1 := mul_le_mul_of_nonneg_right hpow1 hTη0
    linarith
  have hT' : (T : ℝ) ≤ 10 ^ 6 := by exact_mod_cast hT
  have hTη_le : (T : ℝ) * η ≤ 10 ^ 6 * η := mul_le_mul_of_nonneg_right hT' η0
  have hpow_bound : (1 - u) ^ (T + 1) * (∑ t : Fin T, ρh t * h t) ≤ S + 2 * 10 ^ 6 * η := by
    linarith
  have hbern : 1 - ((T + 1 : ℕ) : ℝ) * u ≤ (1 - u) ^ (T + 1) :=
    one_sub_mul_le_pow u u0 hu1 (T + 1)
  have hTu : ((T + 1 : ℕ) : ℝ) * u ≤ 2 / 10 ^ 10 := by
    have hT1 : ((T + 1 : ℕ) : ℝ) ≤ 10 ^ 6 + 1 := by
      rw [Nat.cast_succ]; linarith
    have h1 : ((T + 1 : ℕ) : ℝ) * u ≤ (10 ^ 6 + 1) * u := mul_le_mul_of_nonneg_right hT1 u0
    have h2 : (10 ^ 6 + 1) * u ≤ 2 / 10 ^ 10 := by rw [uv]; norm_num
    linarith
  have hcoef : 1 - 2 / 10 ^ 10 ≤ (1 - u) ^ (T + 1) := by linarith
  have hstep1 : (1 - 2 / 10 ^ 10) * (∑ t : Fin T, ρ t * h t) ≤ S + 2 * 10 ^ 6 * η := by
    have h1 : (1 - 2 / 10 ^ 10) * (∑ t : Fin T, ρ t * h t) ≤
        (1 - u) ^ (T + 1) * (∑ t : Fin T, ρ t * h t) :=
      mul_le_mul_of_nonneg_right hcoef hsum_nonneg
    have h2 : (1 - u) ^ (T + 1) * (∑ t : Fin T, ρ t * h t) ≤
        (1 - u) ^ (T + 1) * (∑ t : Fin T, ρh t * h t) :=
      mul_le_mul_of_nonneg_left hsum_rh (pow_nonneg h1u (T + 1))
    linarith
  have hinv : (1 : ℝ) ≤ (1 + 5 / 10 ^ 10) * (1 - 2 / 10 ^ 10) := by norm_num
  have hstep2 : ∑ t : Fin T, ρ t * h t ≤
      (1 + 5 / 10 ^ 10) * ((1 - 2 / 10 ^ 10) * (∑ t : Fin T, ρ t * h t)) := by
    have h1 := mul_le_mul_of_nonneg_right hinv hsum_nonneg
    rw [one_mul, mul_assoc] at h1
    exact h1
  have hstep3 : (1 + 5 / 10 ^ 10) * ((1 - 2 / 10 ^ 10) * (∑ t : Fin T, ρ t * h t)) ≤
      (1 + 5 / 10 ^ 10) * (S + 2 * 10 ^ 6 * η) :=
    mul_le_mul_of_nonneg_left hstep1 (by norm_num)
  linarith

/-- A node: held numbers computed with rounded operations from held data, against the same formula on the data. -/
theorem node_le (u η g W w xa xe xc xd A1 A2 A3 S Q m t : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15) (uv : u = 1 / 2 ^ 53) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 10 ^ 300) (g0 : 0 ≤ g) (g1 : g ≤ 1)
    (W0 : 0 ≤ W) (W1 : W ≤ 10 ^ 88) (ww : W ≤ w)
    (xa0 : 0 ≤ xa) (xe0 : 0 ≤ xe) (xc0 : 0 ≤ xc) (xd0 : 0 ≤ xd)
    -- the three terms: a * e, c * d, (g * a) * d
    (A1l : (1 - u) ^ 29 * (xa * xe) - η / 2 ≤ A1) (A2l : (1 - u) ^ 29 * (xc * xd) - η / 2 ≤ A2)
    (A3l : (1 - u) ^ 29 * (g * xa * xd) - 2 * η ≤ A3) (A10 : 0 ≤ A1) (A20 : 0 ≤ A2) (A30 : 0 ≤ A3)
    -- their sum, the square, the product with 12 and with the weight
    (Sl : (1 - u) * ((1 - u) * (A1 + A2) + A3) ≤ S) (S0 : 0 ≤ S)
    (Ql : (1 - u) * S ^ 2 - η / 2 ≤ Q) (Q0 : 0 ≤ Q) (ml : (1 - u) * (12 * Q) - η / 2 ≤ m) (m0 : 0 ≤ m)
    (tl : (1 - u) * (m * w) - η / 2 ≤ t) (t0 : 0 ≤ t) :
    W * (12 * (xa * xe + xc * xd + g * xa * xd) ^ 2) ≤ (1 + 200 * u) * t + 10 ^ 92 * η := by
  set X : ℝ := xa * xe + xc * xd + g * xa * xd
  have hX0 : 0 ≤ X :=
    add_nonneg (add_nonneg (mul_nonneg xa0 xe0) (mul_nonneg xc0 xd0))
      (mul_nonneg (mul_nonneg g0 xa0) xd0)
  have hu1 : u ≤ 1 := by linarith
  have h1u : 0 ≤ 1 - u := by linarith
  have hA12 : (1 - u) ^ 29 * (xa * xe + xc * xd) - η ≤ A1 + A2 := by
    have hid : (1 - u) ^ 29 * (xa * xe + xc * xd) =
        (1 - u) ^ 29 * (xa * xe) + (1 - u) ^ 29 * (xc * xd) := by ring
    linarith
  have hA12' : (1 - u) ^ 30 * (xa * xe + xc * xd) - η ≤ (1 - u) * (A1 + A2) := by
    have h1 := mul_le_mul_of_nonneg_left hA12 h1u
    have h2 : (1 - u) * ((1 - u) ^ 29 * (xa * xe + xc * xd) - η) =
        (1 - u) ^ 30 * (xa * xe + xc * xd) - η + u * η := by ring
    have h3 : 0 ≤ u * η := mul_nonneg u0 η0
    linarith
  have hA3' : (1 - u) ^ 30 * (g * xa * xd) - 2 * η ≤ A3 := by
    have h1 : (1 - u) ^ 29 * (g * xa * xd) - (1 - u) ^ 30 * (g * xa * xd) =
        u * ((1 - u) ^ 29 * (g * xa * xd)) := by ring
    have h2 : 0 ≤ u * ((1 - u) ^ 29 * (g * xa * xd)) := by positivity
    linarith
  have hA123 : (1 - u) ^ 30 * X - 3 * η ≤ (1 - u) * (A1 + A2) + A3 := by
    have hid : (1 - u) ^ 30 * X =
        (1 - u) ^ 30 * (xa * xe + xc * xd) + (1 - u) ^ 30 * (g * xa * xd) := by
      dsimp only [X]; ring
    linarith
  have hXS : (1 - u) ^ 31 * X ≤ S + 3 * η := by
    have h1 := mul_le_mul_of_nonneg_left hA123 h1u
    have h2 : (1 - u) * ((1 - u) ^ 30 * X - 3 * η) =
        (1 - u) ^ 31 * X - 3 * η + 3 * (u * η) := by ring
    have h3 : 0 ≤ u * η := mul_nonneg u0 η0
    linarith
  have hX_le : X ≤ (1 + 32 * u) * (S + 3 * η) := by
    have hbern : 1 - 31 * u ≤ (1 - u) ^ 31 := by
      simpa using one_sub_mul_le_pow u u0 hu1 31
    have h1 : (1 - 31 * u) * X ≤ S + 3 * η :=
      le_trans (mul_le_mul_of_nonneg_right hbern hX0) hXS
    have hinv : 1 ≤ (1 + 32 * u) * (1 - 31 * u) := by
      have hid : (1 + 32 * u) * (1 - 31 * u) - 1 = u * (1 - 992 * u) := by ring
      have hpos : 0 ≤ u * (1 - 992 * u) := mul_nonneg u0 (by linarith)
      linarith
    have h2 : X ≤ (1 + 32 * u) * ((1 - 31 * u) * X) := by
      have h := mul_le_mul_of_nonneg_right hinv hX0
      rw [one_mul, mul_assoc] at h
      exact h
    exact le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hSη_sq : (S + 3 * η) ^ 2 ≤ (1 + u) * S ^ 2 + η :=
    sq_add_three_eta_le S u η u0 uv η0 η1
  clear η1
  have hX_sq : X ^ 2 ≤ (1 + 65 * u) * ((1 + u) * S ^ 2 + η) := by
    have hsq1 : X ^ 2 ≤ ((1 + 32 * u) * (S + 3 * η)) ^ 2 := by
      have hprod := mul_le_mul hX_le hX_le hX0 (mul_nonneg (by linarith) (by linarith))
      have h1 : X ^ 2 = X * X := by ring
      have h2 : ((1 + 32 * u) * (S + 3 * η)) ^ 2 =
          ((1 + 32 * u) * (S + 3 * η)) * ((1 + 32 * u) * (S + 3 * η)) := by ring
      linarith
    have h32 : (1 + 32 * u) ^ 2 ≤ 1 + 65 * u := by
      have hid : (1 + 65 * u) - (1 + 32 * u) ^ 2 = u * (1 - 1024 * u) := by ring
      have hpos : 0 ≤ u * (1 - 1024 * u) := mul_nonneg u0 (by linarith)
      linarith
    have hsq2 : ((1 + 32 * u) * (S + 3 * η)) ^ 2 ≤ (1 + 65 * u) * (S + 3 * η) ^ 2 := by
      have hid : ((1 + 32 * u) * (S + 3 * η)) ^ 2 =
          (1 + 32 * u) ^ 2 * (S + 3 * η) ^ 2 := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right h32 (sq_nonneg _)
    have hsq3 : (1 + 65 * u) * (S + 3 * η) ^ 2 ≤ (1 + 65 * u) * ((1 + u) * S ^ 2 + η) :=
      mul_le_mul_of_nonneg_left hSη_sq (by linarith)
    linarith
  have h12SW : 12 * S ^ 2 * W ≤ (1 + 4 * u) * (t + (7 * W + 1 / 2) * η) :=
    node_chain_le u η W w S Q m t u0 u1 η0 W0 ww Ql ml m0 tl
  have hC_le : (1 + 65 * u) * (1 + u) * (1 + 4 * u) ≤ 1 + 200 * u := by
    have h1 : (1 + 65 * u) * (1 + u) ≤ 1 + 67 * u := by
      have hid : (1 + 67 * u) - (1 + 65 * u) * (1 + u) = u * (1 - 65 * u) := by ring
      have hpos : 0 ≤ u * (1 - 65 * u) := mul_nonneg u0 (by linarith)
      linarith
    have h2 : (1 + 65 * u) * (1 + u) * (1 + 4 * u) ≤ (1 + 67 * u) * (1 + 4 * u) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : (1 + 67 * u) * (1 + 4 * u) ≤ 1 + 200 * u := by
      have hid : (1 + 200 * u) - (1 + 67 * u) * (1 + 4 * u) = u * (129 - 268 * u) := by ring
      have hpos : 0 ≤ u * (129 - 268 * u) := mul_nonneg u0 (by linarith)
      linarith
    linarith
  have hC_le2 : (1 + 65 * u) * (1 + u) * (1 + 4 * u) ≤ 2 := by linarith
  have h65_le2 : 1 + 65 * u ≤ 2 := by linarith
  have hmain1 : W * (12 * X ^ 2) ≤
      (1 + 65 * u) * (1 + u) * (12 * S ^ 2 * W) + 12 * (1 + 65 * u) * (W * η) := by
    have h := mul_le_mul_of_nonneg_left hX_sq (show 0 ≤ 12 * W by linarith)
    have hid1 : 12 * W * X ^ 2 = W * (12 * X ^ 2) := by ring
    have hid2 : 12 * W * ((1 + 65 * u) * ((1 + u) * S ^ 2 + η)) =
        (1 + 65 * u) * (1 + u) * (12 * S ^ 2 * W) + 12 * (1 + 65 * u) * (W * η) := by ring
    linarith
  have hmain2 : (1 + 65 * u) * (1 + u) * (12 * S ^ 2 * W) ≤
      (1 + 65 * u) * (1 + u) * (1 + 4 * u) * (t + (7 * W + 1 / 2) * η) := by
    have h := mul_le_mul_of_nonneg_left h12SW
      (mul_nonneg (show 0 ≤ 1 + 65 * u by linarith) (show 0 ≤ 1 + u by linarith))
    have hid : (1 + 65 * u) * (1 + u) * ((1 + 4 * u) * (t + (7 * W + 1 / 2) * η)) =
        (1 + 65 * u) * (1 + u) * (1 + 4 * u) * (t + (7 * W + 1 / 2) * η) := by ring
    linarith
  have hCt : (1 + 65 * u) * (1 + u) * (1 + 4 * u) * t ≤ (1 + 200 * u) * t :=
    mul_le_mul_of_nonneg_right hC_le t0
  have hCη : (1 + 65 * u) * (1 + u) * (1 + 4 * u) * ((7 * W + 1 / 2) * η) ≤
      2 * ((7 * W + 1 / 2) * η) :=
    mul_le_mul_of_nonneg_right hC_le2 (mul_nonneg (by linarith) η0)
  have h65η : 12 * (1 + 65 * u) * (W * η) ≤ 24 * (W * η) := by
    have h := mul_le_mul_of_nonneg_right h65_le2 (mul_nonneg W0 η0)
    have hid : 12 * (1 + 65 * u) * (W * η) = 12 * ((1 + 65 * u) * (W * η)) := by ring
    linarith
  have hWη : 2 * ((7 * W + 1 / 2) * η) + 24 * (W * η) ≤ 10 ^ 92 * η := by
    have hid : 2 * ((7 * W + 1 / 2) * η) + 24 * (W * η) = (38 * W + 1) * η := by ring
    have hW38 : 38 * W + 1 ≤ 10 ^ 92 := by
      calc 38 * W + 1 ≤ 38 * 10 ^ 88 + 1 := by linarith
        _ ≤ 10 ^ 92 := by norm_num
    have h := mul_le_mul_of_nonneg_right hW38 η0
    linarith
  have hdist : (1 + 65 * u) * (1 + u) * (1 + 4 * u) * (t + (7 * W + 1 / 2) * η) =
      (1 + 65 * u) * (1 + u) * (1 + 4 * u) * t +
        (1 + 65 * u) * (1 + u) * (1 + 4 * u) * ((7 * W + 1 / 2) * η) := by ring
  linarith

/-- Blocks: each block quantity `E t` is bounded through a number `h t`; `y t` is the rounded product of a weight with
`h t`, and `S` the rounded sequential sum of the `y t`. -/
theorem blocks_root (T : ℕ) (hT : T ≤ 10 ^ 6) (ρ ρh E h y : Fin T → ℝ) (S u η : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15) (uv : u = 1 / 2 ^ 53) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 10 ^ 300)
    (ρ0 : ∀ t, 0 ≤ ρ t) (ρ1 : ∀ t, ρ t ≤ ρh t) (ρ2 : ∀ t, ρh t ≤ 2) (E0 : ∀ t, 0 ≤ E t) (h0 : ∀ t, 0 ≤ h t)
    (hE : ∀ t, Real.sqrt ((1 + 5 / 10 ^ 10) * E t) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * h t) + 1 / 10 ^ 110)
    (hy : ∀ t, (1 - u) * (ρh t * h t) - η ≤ y t)
    (hS : (1 - u) ^ T * ∑ t, y t - T * η ≤ S) (S0 : 0 ≤ S) :
    Real.sqrt (∑ t, ρ t * E t) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S) + 1 / 10 ^ 101 := by
  let α : ℝ := 1 + 5 / 10 ^ 10
  let A : ℝ := 1 + 1 / 10 ^ 9
  let lam : ℝ := 1 / 10 ^ 110
  have hα0 : 0 ≤ α := by dsimp only [α]; norm_num
  have hα1 : 1 ≤ α := by dsimp only [α]; norm_num
  have hA0 : 0 ≤ A := by dsimp only [A]; norm_num
  let a : Fin T → ℝ := fun t => Real.sqrt (ρ t * (A * h t))
  let b : Fin T → ℝ := fun t => lam * Real.sqrt (ρ t)
  have hpt : ∀ t : Fin T, ρ t * (α * E t) ≤ (a t + b t) ^ 2 := by
    intro t
    have h1 : Real.sqrt (ρ t) * Real.sqrt (α * E t) ≤
        Real.sqrt (ρ t) * (Real.sqrt (A * h t) + lam) :=
      mul_le_mul_of_nonneg_left (hE t) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (ρ t * (α * E t)) ≤ a t + b t := by
      have hl : Real.sqrt (ρ t * (α * E t)) = Real.sqrt (ρ t) * Real.sqrt (α * E t) :=
        Real.sqrt_mul (ρ0 t) (α * E t)
      have hr : Real.sqrt (ρ t) * (Real.sqrt (A * h t) + lam) = a t + b t := by
        dsimp only [a, b]
        rw [mul_add, ← Real.sqrt_mul (ρ0 t) (A * h t), mul_comm (Real.sqrt (ρ t)) lam]
      linarith
    have hsq : Real.sqrt (ρ t * (α * E t)) ^ 2 ≤ (a t + b t) ^ 2 := by
      have h0l : 0 ≤ Real.sqrt (ρ t * (α * E t)) := Real.sqrt_nonneg _
      have h0r : 0 ≤ a t + b t := le_trans h0l h2
      have hm := mul_le_mul h2 h2 h0l h0r
      have h1' : Real.sqrt (ρ t * (α * E t)) ^ 2 =
          Real.sqrt (ρ t * (α * E t)) * Real.sqrt (ρ t * (α * E t)) := by ring
      have h2' : (a t + b t) ^ 2 = (a t + b t) * (a t + b t) := by ring
      linarith
    rw [Real.sq_sqrt (mul_nonneg (ρ0 t) (mul_nonneg hα0 (E0 t)))] at hsq
    exact hsq
  have hsumE : α * ∑ t : Fin T, ρ t * E t ≤ ∑ t : Fin T, (a t + b t) ^ 2 := by
    have h1 : ∑ t : Fin T, ρ t * (α * E t) ≤ ∑ t : Fin T, (a t + b t) ^ 2 :=
      Finset.sum_le_sum fun t _ => hpt t
    have h2 : α * ∑ t : Fin T, ρ t * E t = ∑ t : Fin T, ρ t * (α * E t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    linarith
  have hmink : Real.sqrt (α * ∑ t : Fin T, ρ t * E t) ≤
      Real.sqrt (∑ t : Fin T, a t ^ 2) + Real.sqrt (∑ t : Fin T, b t ^ 2) :=
    le_trans (Real.sqrt_le_sqrt hsumE) (sqrt_sum_add_sq_le T a b)
  have hsum_a : ∑ t : Fin T, a t ^ 2 = A * ∑ t : Fin T, ρ t * h t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [a]
    rw [Real.sq_sqrt (mul_nonneg (ρ0 t) (mul_nonneg hA0 (h0 t)))]
    ring
  have hsum_b : ∑ t : Fin T, b t ^ 2 ≤ (1 / 10 ^ 105) ^ 2 := by
    have h1 : ∑ t : Fin T, b t ^ 2 = lam ^ 2 * ∑ t : Fin T, ρ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [b]
      rw [mul_pow, Real.sq_sqrt (ρ0 t)]
    have h2 : ∑ t : Fin T, ρ t ≤ 2 * 10 ^ 6 := sum_rho_le T hT ρ ρh ρ1 ρ2
    calc ∑ t : Fin T, b t ^ 2
        = lam ^ 2 * ∑ t : Fin T, ρ t := h1
      _ ≤ lam ^ 2 * (2 * 10 ^ 6) := mul_le_mul_of_nonneg_left h2 (sq_nonneg lam)
      _ ≤ (1 / 10 ^ 105) ^ 2 := by dsimp only [lam]; norm_num
  have hsqrt_b : Real.sqrt (∑ t : Fin T, b t ^ 2) ≤ 1 / 10 ^ 105 := by
    calc Real.sqrt (∑ t : Fin T, b t ^ 2)
        ≤ Real.sqrt ((1 / 10 ^ 105) ^ 2) := Real.sqrt_le_sqrt hsum_b
      _ = 1 / 10 ^ 105 := Real.sqrt_sq (by norm_num)
  have hwh : ∑ t : Fin T, ρ t * h t ≤ α * (S + 2 * 10 ^ 6 * η) :=
    weighted_sum_le_S T hT ρ ρh h y S u η u0 uv η0 ρ0 ρ1 h0 hy hS
  have hη_tiny : A * (2 * 10 ^ 6 * η) ≤ (1 / 10 ^ 105) ^ 2 := by
    calc A * (2 * 10 ^ 6 * η)
        ≤ A * (2 * 10 ^ 6 * (1 / 10 ^ 300)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left η1 (by norm_num)) hA0
      _ ≤ (1 / 10 ^ 105) ^ 2 := by
          have h := tiny_le (A * (2 * 10 ^ 6)) 7 300 210 (by dsimp only [A]; norm_num) (by omega)
          rw [mul_assoc, mul_assoc] at h
          rw [div_pow, one_pow, ← pow_mul, mul_assoc]
          exact h
  clear η1
  have hsqrt_a : Real.sqrt (∑ t : Fin T, a t ^ 2) ≤
      Real.sqrt α * (Real.sqrt (A * S) + 1 / 10 ^ 105) := by
    have h1 : ∑ t : Fin T, a t ^ 2 ≤ α * (A * S + A * (2 * 10 ^ 6 * η)) := by
      have hm := mul_le_mul_of_nonneg_left hwh hA0
      have hid : A * (α * (S + 2 * 10 ^ 6 * η)) = α * (A * S + A * (2 * 10 ^ 6 * η)) := by ring
      linarith
    have h2 : Real.sqrt (∑ t : Fin T, a t ^ 2) ≤
        Real.sqrt α * Real.sqrt (A * S + A * (2 * 10 ^ 6 * η)) := by
      rw [← Real.sqrt_mul hα0]
      exact Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (A * S + A * (2 * 10 ^ 6 * η)) ≤
        Real.sqrt (A * S) + Real.sqrt (A * (2 * 10 ^ 6 * η)) :=
      sqrt_add_le (A * S) (A * (2 * 10 ^ 6 * η)) (mul_nonneg hA0 S0)
        (mul_nonneg hA0 (mul_nonneg (by norm_num) η0))
    have h4 : Real.sqrt (A * (2 * 10 ^ 6 * η)) ≤ 1 / 10 ^ 105 := by
      calc Real.sqrt (A * (2 * 10 ^ 6 * η))
          ≤ Real.sqrt ((1 / 10 ^ 105) ^ 2) := Real.sqrt_le_sqrt hη_tiny
        _ = 1 / 10 ^ 105 := Real.sqrt_sq (by norm_num)
    have h5 : Real.sqrt α * Real.sqrt (A * S + A * (2 * 10 ^ 6 * η)) ≤
        Real.sqrt α * (Real.sqrt (A * S) + 1 / 10 ^ 105) :=
      mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl h4)) (Real.sqrt_nonneg α)
    exact h2.trans h5
  have hsqrt_α1 : 1 ≤ Real.sqrt α := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt α := Real.sqrt_le_sqrt hα1
  have hsqrt_α0 : 0 < Real.sqrt α := by linarith
  have hfinal_mul : Real.sqrt α * Real.sqrt (∑ t : Fin T, ρ t * E t) ≤
      Real.sqrt α * (Real.sqrt (A * S) + 2 / 10 ^ 105) := by
    have h1 : Real.sqrt α * Real.sqrt (∑ t : Fin T, ρ t * E t) =
        Real.sqrt (α * ∑ t : Fin T, ρ t * E t) := (Real.sqrt_mul hα0 _).symm
    have h2 : 1 / 10 ^ 105 ≤ Real.sqrt α * (1 / 10 ^ 105) := by
      have hm := mul_le_mul_of_nonneg_right hsqrt_α1 (show (0 : ℝ) ≤ 1 / 10 ^ 105 by norm_num)
      linarith
    have hid : Real.sqrt α * (Real.sqrt (A * S) + 1 / 10 ^ 105) + Real.sqrt α * (1 / 10 ^ 105) =
        Real.sqrt α * (Real.sqrt (A * S) + 2 / 10 ^ 105) := by ring
    rw [h1, ← hid]
    exact hmink.trans (add_le_add hsqrt_a (hsqrt_b.trans h2))
  have hfinal : Real.sqrt (∑ t : Fin T, ρ t * E t) ≤ Real.sqrt (A * S) + 2 / 10 ^ 105 :=
    le_of_mul_le_mul_left hfinal_mul hsqrt_α0
  have htiny : (2 : ℝ) / 10 ^ 105 ≤ 1 / 10 ^ 101 := by norm_num
  dsimp only [A] at hfinal
  linarith

/-- The same without a root in the hypothesis: each block quantity is bounded by `(1 + a u) s t` and a tiny loss. -/
theorem blocks_plain (T : ℕ) (hT : T ≤ 10 ^ 6) (ρ ρh R s y : Fin T → ℝ) (S u η : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1 / 10 ^ 15) (uv : u = 1 / 2 ^ 53) (η0 : 0 ≤ η) (η1 : η ≤ 1 / 10 ^ 320)
    (ρ0 : ∀ t, 0 ≤ ρ t) (ρ1 : ∀ t, ρ t ≤ ρh t) (ρ2 : ∀ t, ρh t ≤ 2) (R0 : ∀ t, 0 ≤ R t) (s0 : ∀ t, 0 ≤ s t)
    (hR : ∀ t, R t ≤ (1 + 300000 * u) * s t + 10 ^ 98 * η)
    (hy : ∀ t, (1 - u) * (ρh t * s t) - η ≤ y t)
    (hS : (1 - u) ^ T * ∑ t, y t - T * η ≤ S) (S0 : 0 ≤ S) :
    Real.sqrt (∑ t, ρ t * R t) ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S) + 1 / 10 ^ 101 := by
  have hsum_R : ∑ t : Fin T, ρ t * R t ≤
      (1 + 300000 * u) * (∑ t : Fin T, ρ t * s t) + (10 ^ 98 * η) * (∑ t : Fin T, ρ t) := by
    have h1 : ∑ t : Fin T, ρ t * R t ≤
        ∑ t : Fin T, ((1 + 300000 * u) * (ρ t * s t) + (10 ^ 98 * η) * ρ t) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have hm := mul_le_mul_of_nonneg_left (hR t) (ρ0 t)
      have hid : ρ t * ((1 + 300000 * u) * s t + 10 ^ 98 * η) =
          (1 + 300000 * u) * (ρ t * s t) + (10 ^ 98 * η) * ρ t := by ring
      linarith
    have h2 : ∑ t : Fin T, ((1 + 300000 * u) * (ρ t * s t) + (10 ^ 98 * η) * ρ t) =
        (1 + 300000 * u) * (∑ t : Fin T, ρ t * s t) + (10 ^ 98 * η) * (∑ t : Fin T, ρ t) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hsum_ρ : ∑ t : Fin T, ρ t ≤ 2 * 10 ^ 6 := sum_rho_le T hT ρ ρh ρ1 ρ2
  have hws : ∑ t : Fin T, ρ t * s t ≤ (1 + 5 / 10 ^ 10) * (S + 2 * 10 ^ 6 * η) :=
    weighted_sum_le_S T hT ρ ρh s y S u η u0 uv η0 ρ0 ρ1 s0 hy hS
  have hcoef : (1 + 300000 * u) * (1 + 5 / 10 ^ 10) ≤ 1 + 1 / 10 ^ 9 := by
    rw [uv]; norm_num
  have hterm1 : (1 + 300000 * u) * (∑ t : Fin T, ρ t * s t) ≤
      (1 + 1 / 10 ^ 9) * (S + 2 * 10 ^ 6 * η) := by
    have h1 := mul_le_mul_of_nonneg_left hws (show 0 ≤ 1 + 300000 * u by linarith)
    have h2 := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ S + 2 * 10 ^ 6 * η by linarith)
    have hid : (1 + 300000 * u) * ((1 + 5 / 10 ^ 10) * (S + 2 * 10 ^ 6 * η)) =
        (1 + 300000 * u) * (1 + 5 / 10 ^ 10) * (S + 2 * 10 ^ 6 * η) := by ring
    linarith
  have hterm2 : (10 ^ 98 * η) * (∑ t : Fin T, ρ t) ≤ (10 ^ 98 * η) * (2 * 10 ^ 6) :=
    mul_le_mul_of_nonneg_left hsum_ρ (mul_nonneg (by norm_num) η0)
  have hη_bound : (1 + 1 / 10 ^ 9) * (2 * 10 ^ 6 * η) + (10 ^ 98 * η) * (2 * 10 ^ 6) ≤
      (1 / 10 ^ 101) ^ 2 := by
    have hid : (1 + 1 / 10 ^ 9) * (2 * 10 ^ 6 * η) + (10 ^ 98 * η) * (2 * 10 ^ 6) =
        ((1 + 1 / 10 ^ 9) * (2 * 10 ^ 6) + 2 * 10 ^ 104) * η := by ring
    rw [hid]
    calc ((1 + 1 / 10 ^ 9) * (2 * 10 ^ 6) + 2 * 10 ^ 104) * η
        ≤ ((1 + 1 / 10 ^ 9) * (2 * 10 ^ 6) + 2 * 10 ^ 104) * (1 / 10 ^ 320) :=
          mul_le_mul_of_nonneg_left η1 (by norm_num)
      _ ≤ (1 / 10 ^ 101) ^ 2 := by
          rw [div_pow, one_pow, ← pow_mul]
          exact tiny_le _ 105 320 202 (by norm_num) (by omega)
  clear η1
  have htot : ∑ t : Fin T, ρ t * R t ≤ (1 + 1 / 10 ^ 9) * S + (1 / 10 ^ 101) ^ 2 := by
    have hid : (1 + 1 / 10 ^ 9) * (S + 2 * 10 ^ 6 * η) =
        (1 + 1 / 10 ^ 9) * S + (1 + 1 / 10 ^ 9) * (2 * 10 ^ 6 * η) := by ring
    linarith
  calc Real.sqrt (∑ t : Fin T, ρ t * R t)
      ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S + (1 / 10 ^ 101) ^ 2) := Real.sqrt_le_sqrt htot
    _ ≤ Real.sqrt ((1 + 1 / 10 ^ 9) * S) + Real.sqrt ((1 / 10 ^ 101) ^ 2) :=
        sqrt_add_le _ _ (mul_nonneg (by norm_num) S0) (sq_nonneg _)
    _ = Real.sqrt ((1 + 1 / 10 ^ 9) * S) + 1 / 10 ^ 101 := by
        rw [Real.sqrt_sq (by norm_num)]

end BlockSums
