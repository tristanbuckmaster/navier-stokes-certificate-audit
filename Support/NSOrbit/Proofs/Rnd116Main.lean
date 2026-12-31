import NSOrbit.Statements.Rnd2aB

open scoped BigOperators

namespace NSOrbit

namespace Rnd116Main

private lemma l2_triangle (a0 a1 b0 b1 : ℝ) :
    Real.sqrt ((a0 + b0) ^ 2 + (a1 + b1) ^ 2) ≤
      Real.sqrt (a0 ^ 2 + a1 ^ 2) + Real.sqrt (b0 ^ 2 + b1 ^ 2) := by
  have hS1 : 0 ≤ a0 ^ 2 + a1 ^ 2 := by positivity
  have hS2 : 0 ≤ b0 ^ 2 + b1 ^ 2 := by positivity
  have hcs : a0 * b0 + a1 * b1 ≤
      Real.sqrt (a0 ^ 2 + a1 ^ 2) * Real.sqrt (b0 ^ 2 + b1 ^ 2) := by
    have hsq : (a0 * b0 + a1 * b1) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) := by
      nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
    exact (Real.le_sqrt_of_sq_le hsq).trans (by rw [Real.sqrt_mul hS1])
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hS1
  have h2 := Real.sq_sqrt hS2
  nlinarith

private lemma complex_norm_eq_sqrt (z : ℂ) :
    ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; ring_nf

private lemma pow2_neg151_eq : (2 : ℝ) ^ (-151 : ℤ) = (2 : ℝ) ^ (-45 : ℤ) * u ^ 2 := by
  unfold u
  rw [← zpow_natCast ((2 : ℝ) ^ (-53 : ℤ)) 2, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

private lemma u_pos : (0 : ℝ) < u := by unfold u; positivity

private lemma u_small : u ≤ 1 / 10 ^ 15 := by unfold u; norm_num

private lemma sum_fin_add_one (R : ℕ) :
    (∑ r : Fin R, ((r.val : ℝ) + 1)) = (R : ℝ) * ((R : ℝ) + 1) / 2 := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private def V_of {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (k : Fin (R + 1)) : ℂ :=
  ⟨h k 0 + l k 0, h k 1 + l k 1⟩

private def b0_of {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) : ℝ :=
  |h 0 0| + |l 0 0| + |h 0 1| + |l 0 1|

private noncomputable def eps_of {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ) (r : Fin R) : ℝ :=
  ‖V_of h l r.succ - (V_of h l r.castSucc - Z r)‖

private noncomputable def E_of {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin R => r.val < k), eps_of h l Z r

private lemma E_of_zero {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ) :
    E_of h l Z 0 = 0 := by
  simp [E_of]

private lemma E_of_nonneg {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ) (k : ℕ) :
    0 ≤ E_of h l Z k :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma E_of_succ {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ) (r : Fin R) :
    E_of h l Z (r.val + 1) = E_of h l Z r.val + eps_of h l Z r := by
  unfold E_of
  have hfilt : Finset.univ.filter (fun x : Fin R => x.val < r.val + 1) =
      insert r (Finset.univ.filter (fun x : Fin R => x.val < r.val)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · exact Or.inr (by omega)
    · rintro (rfl | hx) <;> omega
  rw [hfilt, Finset.sum_insert (by simp)]
  ring

private lemma V_norm_le {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ)
    (hZ : ∀ r : Fin R, ‖Z r‖ ≤ 1) (k : Fin (R + 1)) :
    ‖V_of h l k‖ ≤ b0_of h l + (k.val : ℝ) + E_of h l Z k.val := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero =>
    rw [Nat.cast_zero, add_zero, E_of_zero, add_zero, complex_norm_eq_sqrt]
    have hb0_nn : 0 ≤ b0_of h l := by unfold b0_of; positivity
    refine Real.sqrt_le_iff.mpr ⟨hb0_nn, ?_⟩
    have h0 : (V_of h l ⟨0, hkv⟩).re ^ 2 ≤ (|h 0 0| + |l 0 0|) ^ 2 := by
      change (h 0 0 + l 0 0) ^ 2 ≤ (|h 0 0| + |l 0 0|) ^ 2
      have := abs_add_le (h 0 0) (l 0 0)
      nlinarith [sq_abs (h 0 0 + l 0 0), abs_nonneg (h 0 0 + l 0 0)]
    have h1 : (V_of h l ⟨0, hkv⟩).im ^ 2 ≤ (|h 0 1| + |l 0 1|) ^ 2 := by
      change (h 0 1 + l 0 1) ^ 2 ≤ (|h 0 1| + |l 0 1|) ^ 2
      have := abs_add_le (h 0 1) (l 0 1)
      nlinarith [sq_abs (h 0 1 + l 0 1), abs_nonneg (h 0 1 + l 0 1)]
    have hp0 : 0 ≤ |h 0 0| + |l 0 0| := by positivity
    have hp1 : 0 ≤ |h 0 1| + |l 0 1| := by positivity
    have hbeq : b0_of h l = (|h 0 0| + |l 0 0|) + (|h 0 1| + |l 0 1|) := by
      unfold b0_of; ring
    rw [hbeq, add_sq]
    linarith [mul_nonneg hp0 hp1]
  | succ k ih =>
    let r : Fin R := ⟨k, by omega⟩
    have hprev : ‖V_of h l r.castSucc‖ ≤ b0_of h l + (k : ℝ) + E_of h l Z k := ih (by omega)
    have htri : ‖V_of h l r.succ‖ ≤ ‖V_of h l r.castSucc‖ + ‖Z r‖ + eps_of h l Z r := by
      have heq : V_of h l r.succ =
          (V_of h l r.succ - (V_of h l r.castSucc - Z r)) + (V_of h l r.castSucc - Z r) := by ring
      calc ‖V_of h l r.succ‖
          = ‖(V_of h l r.succ - (V_of h l r.castSucc - Z r)) + (V_of h l r.castSucc - Z r)‖ := by
            rw [← heq]
        _ ≤ eps_of h l Z r + ‖V_of h l r.castSucc - Z r‖ := norm_add_le _ _
        _ ≤ eps_of h l Z r + (‖V_of h l r.castSucc‖ + ‖Z r‖) := by
            linarith [norm_sub_le (V_of h l r.castSucc) (Z r)]
        _ = ‖V_of h l r.castSucc‖ + ‖Z r‖ + eps_of h l Z r := by ring
    have hEs : E_of h l Z (k + 1) = E_of h l Z k + eps_of h l Z r := E_of_succ h l Z r
    have hZ1 : ‖Z r‖ ≤ 1 := hZ r
    change ‖V_of h l r.succ‖ ≤ b0_of h l + ((k + 1 : ℕ) : ℝ) + E_of h l Z (k + 1)
    push_cast
    linarith

private lemma eps_step_bound {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ)
    (hZ : ∀ r : Fin R, ‖Z r‖ ≤ 1)
    (hstep : ∀ (r : Fin R) (c : Fin 2),
      let z : ℝ := if c = 0 then (Z r).re else (Z r).im
      let A : ℝ := (201 / 100 : ℝ) * |z| + |h r.castSucc c| + |l r.castSucc c|
      |(h r.succ c + l r.succ c) - ((h r.castSucc c + l r.castSucc c) - z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |h r.succ c| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
        |l r.succ c| ≤ u * |h r.succ c|)
    (r : Fin R) :
    eps_of h l Z r ≤ (6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) * u ^ 2 *
      (b0_of h l + ((r.val : ℝ) + 1) + E_of h l Z (r.val + 1)) := by
  have hu_p : (0 : ℝ) < u := u_pos
  have hu_s : u ≤ 1 / 10 ^ 15 := u_small
  have hb0_nn : 0 ≤ b0_of h l := by unfold b0_of; positivity
  have h0 := hstep r 0
  have h1 := hstep r 1
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
  set z0 : ℝ := (Z r).re
  set z1 : ℝ := (Z r).im
  set A0 : ℝ := (201 / 100 : ℝ) * |z0| + |h r.castSucc 0| + |l r.castSucc 0|
  set A1 : ℝ := (201 / 100 : ℝ) * |z1| + |h r.castSucc 1| + |l r.castSucc 1|
  have hre_le : |(V_of h l r.succ - (V_of h l r.castSucc - Z r)).re| ≤
      (6 / 5 : ℝ) * u ^ 2 * |h r.succ 0| + (2 : ℝ) ^ (-151 : ℤ) * A0 := by
    simpa [V_of, Complex.sub_re] using h0.1
  have him_le : |(V_of h l r.succ - (V_of h l r.castSucc - Z r)).im| ≤
      (6 / 5 : ℝ) * u ^ 2 * |h r.succ 1| + (2 : ℝ) ^ (-151 : ℤ) * A1 := by
    simpa [V_of, Complex.sub_im] using h1.1
  have hmink : eps_of h l Z r ≤
      (6 / 5 : ℝ) * u ^ 2 * Real.sqrt (|h r.succ 0| ^ 2 + |h r.succ 1| ^ 2) +
      (2 : ℝ) ^ (-45 : ℤ) * u ^ 2 * Real.sqrt (A0 ^ 2 + A1 ^ 2) := by
    have hsq : eps_of h l Z r ^ 2 ≤
        ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 0| + (2 : ℝ) ^ (-151 : ℤ) * A0) ^ 2 +
        ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 1| + (2 : ℝ) ^ (-151 : ℤ) * A1) ^ 2 := by
      unfold eps_of
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr2 : (V_of h l r.succ - (V_of h l r.castSucc - Z r)).re ^ 2 ≤
          ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 0| + (2 : ℝ) ^ (-151 : ℤ) * A0) ^ 2 := by
        nlinarith [sq_abs (V_of h l r.succ - (V_of h l r.castSucc - Z r)).re,
          abs_nonneg (V_of h l r.succ - (V_of h l r.castSucc - Z r)).re]
      have hi2 : (V_of h l r.succ - (V_of h l r.castSucc - Z r)).im ^ 2 ≤
          ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 1| + (2 : ℝ) ^ (-151 : ℤ) * A1) ^ 2 := by
        nlinarith [sq_abs (V_of h l r.succ - (V_of h l r.castSucc - Z r)).im,
          abs_nonneg (V_of h l r.succ - (V_of h l r.castSucc - Z r)).im]
      linarith
    have htri := l2_triangle
      ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 0|) ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 1|)
      ((2 : ℝ) ^ (-151 : ℤ) * A0) ((2 : ℝ) ^ (-151 : ℤ) * A1)
    have hsc1 : Real.sqrt (((6 / 5 : ℝ) * u ^ 2 * |h r.succ 0|) ^ 2 +
        ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 1|) ^ 2) =
        (6 / 5 : ℝ) * u ^ 2 * Real.sqrt (|h r.succ 0| ^ 2 + |h r.succ 1| ^ 2) := by
      rw [show ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 0|) ^ 2 +
          ((6 / 5 : ℝ) * u ^ 2 * |h r.succ 1|) ^ 2 =
          ((6 / 5 : ℝ) * u ^ 2) ^ 2 * (|h r.succ 0| ^ 2 + |h r.succ 1| ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsc2 : Real.sqrt (((2 : ℝ) ^ (-151 : ℤ) * A0) ^ 2 +
        ((2 : ℝ) ^ (-151 : ℤ) * A1) ^ 2) =
        (2 : ℝ) ^ (-151 : ℤ) * Real.sqrt (A0 ^ 2 + A1 ^ 2) := by
      rw [show ((2 : ℝ) ^ (-151 : ℤ) * A0) ^ 2 + ((2 : ℝ) ^ (-151 : ℤ) * A1) ^ 2 =
          ((2 : ℝ) ^ (-151 : ℤ)) ^ 2 * (A0 ^ 2 + A1 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hsc1, hsc2] at htri
    exact (Real.le_sqrt_of_sq_le hsq).trans (by rw [← pow2_neg151_eq]; exact htri)
  have hnorm_succ : Real.sqrt (|h r.succ 0| ^ 2 + |h r.succ 1| ^ 2) ≤
      (1 + 2 * u) * ‖V_of h l r.succ‖ := by
    have hcomp : ∀ c : Fin 2, |h r.succ c| ≤ (1 + 2 * u) * |h r.succ c + l r.succ c| := by
      intro c
      have hl : |l r.succ c| ≤ u * |h r.succ c| := (hstep r c).2
      have hlo : (1 - u) * |h r.succ c| ≤ |h r.succ c + l r.succ c| := by
        have := abs_sub_abs_le_abs_sub (h r.succ c) (-l r.succ c)
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
      have hprod : 1 ≤ (1 + 2 * u) * (1 - u) := by
        have : (1 + 2 * u) * (1 - u) - 1 = u * (1 - 2 * u) := by ring
        linarith [mul_nonneg (le_of_lt hu_p) (show (0 : ℝ) ≤ 1 - 2 * u by linarith)]
      have h1' : |h r.succ c| ≤ (1 + 2 * u) * ((1 - u) * |h r.succ c|) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (abs_nonneg _) hprod
      exact h1'.trans (mul_le_mul_of_nonneg_left hlo (by linarith))
    have h0s := pow_le_pow_left₀ (abs_nonneg _) (hcomp 0) 2
    have h1s := pow_le_pow_left₀ (abs_nonneg _) (hcomp 1) 2
    rw [complex_norm_eq_sqrt]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    change |h r.succ 0| ^ 2 + |h r.succ 1| ^ 2 ≤
      (1 + 2 * u) ^ 2 * ((h r.succ 0 + l r.succ 0) ^ 2 + (h r.succ 1 + l r.succ 1) ^ 2)
    rw [sq_abs, sq_abs]
    rw [mul_pow, sq_abs, sq_abs] at h0s h1s
    linarith
  have hA_le : Real.sqrt (A0 ^ 2 + A1 ^ 2) ≤
      (201 / 100 : ℝ) * ‖Z r‖ +
        Real.sqrt ((|h r.castSucc 0| + |l r.castSucc 0|) ^ 2 +
          (|h r.castSucc 1| + |l r.castSucc 1|) ^ 2) := by
    have htri := l2_triangle
      ((201 / 100 : ℝ) * |z0|) ((201 / 100 : ℝ) * |z1|)
      (|h r.castSucc 0| + |l r.castSucc 0|) (|h r.castSucc 1| + |l r.castSucc 1|)
    have hZsc : Real.sqrt (((201 / 100 : ℝ) * |z0|) ^ 2 + ((201 / 100 : ℝ) * |z1|) ^ 2) =
        (201 / 100 : ℝ) * ‖Z r‖ := by
      rw [complex_norm_eq_sqrt]
      rw [show ((201 / 100 : ℝ) * |z0|) ^ 2 + ((201 / 100 : ℝ) * |z1|) ^ 2 =
          (201 / 100 : ℝ) ^ 2 * ((Z r).re ^ 2 + (Z r).im ^ 2) by
          dsimp only [z0, z1]; rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    have heqA0 : A0 = (201 / 100 : ℝ) * |z0| + (|h r.castSucc 0| + |l r.castSucc 0|) := by
      change (201 / 100 : ℝ) * |z0| + |h r.castSucc 0| + |l r.castSucc 0| = _; ring
    have heqA1 : A1 = (201 / 100 : ℝ) * |z1| + (|h r.castSucc 1| + |l r.castSucc 1|) := by
      change (201 / 100 : ℝ) * |z1| + |h r.castSucc 1| + |l r.castSucc 1| = _; ring
    rw [heqA0, heqA1]
    exact htri.trans (by rw [hZsc])
  have hw_le : Real.sqrt ((|h r.castSucc 0| + |l r.castSucc 0|) ^ 2 +
      (|h r.castSucc 1| + |l r.castSucc 1|) ^ 2) ≤
      (1 + 3 * u) * (b0_of h l + (r.val : ℝ) + E_of h l Z r.val) := by
    rcases r with ⟨rv, hrv⟩
    cases rv with
    | zero =>
      change Real.sqrt ((|h 0 0| + |l 0 0|) ^ 2 + (|h 0 1| + |l 0 1|) ^ 2) ≤
        (1 + 3 * u) * (b0_of h l + ((0 : ℕ) : ℝ) + E_of h l Z 0)
      rw [Nat.cast_zero, add_zero, E_of_zero, add_zero]
      have h1 : Real.sqrt ((|h 0 0| + |l 0 0|) ^ 2 + (|h 0 1| + |l 0 1|) ^ 2) ≤ b0_of h l := by
        refine Real.sqrt_le_iff.mpr ⟨hb0_nn, ?_⟩
        set p0 : ℝ := |h 0 0| + |l 0 0|
        set p1 : ℝ := |h 0 1| + |l 0 1|
        have hp0 : 0 ≤ p0 := by dsimp [p0]; positivity
        have hp1 : 0 ≤ p1 := by dsimp [p1]; positivity
        have hb_eq : b0_of h l = p0 + p1 := by unfold b0_of; dsimp [p0, p1]; ring
        rw [hb_eq, add_sq]
        linarith [mul_nonneg hp0 hp1]
      exact h1.trans (le_mul_of_one_le_left hb0_nn (by linarith))
    | succ rv' =>
      let rprev : Fin R := ⟨rv', by omega⟩
      have hcomp : ∀ c : Fin 2,
          |h rprev.succ c| + |l rprev.succ c| ≤
            (1 + 3 * u) * |h rprev.succ c + l rprev.succ c| := by
        intro c
        have hl : |l rprev.succ c| ≤ u * |h rprev.succ c| := (hstep rprev c).2
        have hlo : (1 - u) * |h rprev.succ c| ≤ |h rprev.succ c + l rprev.succ c| := by
          have := abs_sub_abs_le_abs_sub (h rprev.succ c) (-l rprev.succ c)
          rw [abs_neg, sub_neg_eq_add] at this
          linarith
        have hprod : 1 + u ≤ (1 + 3 * u) * (1 - u) := by
          have : (1 + 3 * u) * (1 - u) - (1 + u) = u * (1 - 3 * u) := by ring
          linarith [mul_nonneg (le_of_lt hu_p) (show (0 : ℝ) ≤ 1 - 3 * u by linarith)]
        have h1' : (1 + u) * |h rprev.succ c| ≤
            (1 + 3 * u) * ((1 - u) * |h rprev.succ c|) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        have h2' : |h rprev.succ c| + |l rprev.succ c| ≤ (1 + u) * |h rprev.succ c| := by linarith
        have h3' : (1 + 3 * u) * ((1 - u) * |h rprev.succ c|) ≤
            (1 + 3 * u) * |h rprev.succ c + l rprev.succ c| :=
          mul_le_mul_of_nonneg_left hlo (by linarith)
        exact h2'.trans (h1'.trans h3')
      have hw_V : Real.sqrt ((|h rprev.succ 0| + |l rprev.succ 0|) ^ 2 +
          (|h rprev.succ 1| + |l rprev.succ 1|) ^ 2) ≤ (1 + 3 * u) * ‖V_of h l rprev.succ‖ := by
        have h0s := pow_le_pow_left₀ (by positivity) (hcomp 0) 2
        have h1s := pow_le_pow_left₀ (by positivity) (hcomp 1) 2
        rw [complex_norm_eq_sqrt]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        change (|h rprev.succ 0| + |l rprev.succ 0|) ^ 2 + (|h rprev.succ 1| + |l rprev.succ 1|) ^ 2 ≤
          (1 + 3 * u) ^ 2 * ((h rprev.succ 0 + l rprev.succ 0) ^ 2 + (h rprev.succ 1 + l rprev.succ 1) ^ 2)
        rw [mul_pow, sq_abs] at h0s h1s
        linarith
      exact hw_V.trans (mul_le_mul_of_nonneg_left (V_norm_le h l Z hZ rprev.succ) (by linarith))
  set B : ℝ := b0_of h l + ((r.val : ℝ) + 1) + E_of h l Z (r.val + 1)
  have hB_ge_one : 1 ≤ B := by
    dsimp only [B]; linarith [hb0_nn, E_of_nonneg h l Z (r.val + 1), Nat.cast_nonneg (α := ℝ) r.val]
  have hB_ge_prev : b0_of h l + (r.val : ℝ) + E_of h l Z r.val ≤ B := by
    dsimp only [B]; rw [E_of_succ h l Z r]; linarith [show 0 ≤ eps_of h l Z r from norm_nonneg _]
  have hVs : ‖V_of h l r.succ‖ ≤ B := by
    have := V_norm_le h l Z hZ r.succ
    simpa [B, Nat.cast_add, Nat.cast_one] using this
  have hZr : ‖Z r‖ ≤ B := (hZ r).trans hB_ge_one
  have hcoef : (6 / 5 : ℝ) * (1 + 2 * u) + (2 : ℝ) ^ (-45 : ℤ) * (201 / 100 + (1 + 3 * u)) ≤
      (6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) := by
    unfold u; norm_num
  calc eps_of h l Z r
      ≤ (6 / 5 : ℝ) * u ^ 2 * ((1 + 2 * u) * B) +
        (2 : ℝ) ^ (-45 : ℤ) * u ^ 2 * ((201 / 100 : ℝ) * B + (1 + 3 * u) * B) :=
        hmink.trans (add_le_add
          (mul_le_mul_of_nonneg_left
            (hnorm_succ.trans (mul_le_mul_of_nonneg_left hVs (by linarith))) (by positivity))
          (mul_le_mul_of_nonneg_left
            (hA_le.trans (add_le_add
              (mul_le_mul_of_nonneg_left hZr (by norm_num))
              (hw_le.trans (mul_le_mul_of_nonneg_left hB_ge_prev (by linarith))))) (by positivity)))
    _ = ((6 / 5 : ℝ) * (1 + 2 * u) + (2 : ℝ) ^ (-45 : ℤ) * (201 / 100 + (1 + 3 * u))) *
          u ^ 2 * B := by ring
    _ ≤ (6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) * u ^ 2 * B :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (sq_nonneg u))
          (zero_le_one.trans hB_ge_one)

private lemma E_ind_bound {R : ℕ} (h l : Fin (R + 1) → Fin 2 → ℝ) (Z : Fin R → ℂ)
    (hRhi : R ≤ 2 ^ 24)
    (heps_step : ∀ r : Fin R,
      eps_of h l Z r ≤ (6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) * u ^ 2 *
        (b0_of h l + ((r.val : ℝ) + 1) + E_of h l Z (r.val + 1)))
    (k : ℕ) (hk : k ≤ R) :
    E_of h l Z k ≤ 3 * (k : ℝ) * u ^ 2 * (b0_of h l + (k : ℝ)) := by
  have hb0_nn : 0 ≤ b0_of h l := by unfold b0_of; positivity
  have hc_le_2 : (6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) ≤ 2 := by norm_num
  induction k with
  | zero => rw [E_of_zero]; simp
  | succ k ih =>
    let r : Fin R := ⟨k, by omega⟩
    have hprev := ih (by omega)
    have hB_nn : 0 ≤ b0_of h l + ((k : ℝ) + 1) + E_of h l Z (k + 1) :=
      add_nonneg (add_nonneg hb0_nn (by positivity)) (E_of_nonneg h l Z (k + 1))
    have heps_coarse : eps_of h l Z r ≤ 2 * u ^ 2 * (b0_of h l + ((k : ℝ) + 1) + E_of h l Z (k + 1)) :=
      (heps_step r).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc_le_2 (sq_nonneg u)) hB_nn)
    have hEs : E_of h l Z (k + 1) = E_of h l Z k + eps_of h l Z r := E_of_succ h l Z r
    have h1_sub : (1 - 2 * u ^ 2) * E_of h l Z (k + 1) ≤
        (3 * (k : ℝ) + 2) * u ^ 2 * (b0_of h l + ((k : ℝ) + 1)) := by
      have hmul : 3 * (k : ℝ) * u ^ 2 * (b0_of h l + (k : ℝ)) ≤
          3 * (k : ℝ) * u ^ 2 * (b0_of h l + ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hR_real : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (24 : ℕ) := by
      exact_mod_cast (hk.trans hRhi)
    have hu2 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by
      unfold u; rw [← zpow_natCast ((2 : ℝ) ^ (-53 : ℤ)) 2, ← zpow_mul]; norm_num
    have hsmall : 6 * ((k : ℝ) + 1) * u ^ 2 ≤ 1 := by
      calc 6 * ((k : ℝ) + 1) * u ^ 2
          ≤ 6 * (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ (-106 : ℤ) := by
            rw [hu2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 6 * (2 : ℝ) ^ (-82 : ℤ) := by
            rw [mul_assoc, ← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
        _ ≤ 1 := by norm_num
    have hpos_factor : 0 < 1 - 2 * u ^ 2 := by unfold u; norm_num
    have hrhs_le : (3 * (k : ℝ) + 2) * u ^ 2 * (b0_of h l + ((k : ℝ) + 1)) ≤
        (1 - 2 * u ^ 2) * (3 * ((k : ℝ) + 1) * u ^ 2 * (b0_of h l + ((k : ℝ) + 1))) := by
      have hcoef' : 3 * (k : ℝ) + 2 ≤ (1 - 2 * u ^ 2) * (3 * ((k : ℝ) + 1)) := by linarith
      have hm := mul_le_mul_of_nonneg_right hcoef'
        (mul_nonneg (sq_nonneg u) (add_nonneg hb0_nn (show 0 ≤ (k : ℝ) + 1 by positivity)))
      linarith
    push_cast
    exact le_of_mul_le_mul_left (h1_sub.trans hrhs_le) hpos_factor

end Rnd116Main

open Rnd116Main

theorem rnd_116 : RND_116 := by
  intro R h l Z _hR1 hRhi
  dsimp only
  intro hZ hstep
  have hb0_nn : 0 ≤ b0_of h l := by unfold b0_of; positivity
  have heps_step := eps_step_bound h l Z hZ hstep
  have hE_ind := E_ind_bound h l Z hRhi heps_step
  have hu2 : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by
    unfold u; rw [← zpow_natCast ((2 : ℝ) ^ (-53 : ℤ)) 2, ← zpow_mul]; norm_num
  have hfinal_step : ∀ r : Fin R,
      eps_of h l Z r ≤ (5 / 4 : ℝ) * u ^ 2 * (b0_of h l + ((r.val : ℝ) + 1)) := by
    intro r
    have h1 := hE_ind (r.val + 1) r.isLt
    push_cast at h1
    have hR_real : ((r.val : ℝ) + 1) ≤ (2 : ℝ) ^ (24 : ℕ) := by
      exact_mod_cast ((Nat.succ_le_of_lt r.isLt).trans hRhi)
    have hcoef : 3 * ((r.val : ℝ) + 1) * u ^ 2 ≤ (2 : ℝ) ^ (-50 : ℤ) := by
      calc 3 * ((r.val : ℝ) + 1) * u ^ 2
          ≤ 3 * (2 : ℝ) ^ (24 : ℕ) * (2 : ℝ) ^ (-106 : ℤ) := by
            rw [hu2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 3 * (2 : ℝ) ^ (-82 : ℤ) := by
            rw [mul_assoc, ← zpow_natCast (2 : ℝ) 24, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            norm_num
        _ ≤ (2 : ℝ) ^ (-50 : ℤ) := by norm_num
    have h2 : E_of h l Z (r.val + 1) ≤ (2 : ℝ) ^ (-50 : ℤ) * (b0_of h l + ((r.val : ℝ) + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right hcoef (add_nonneg hb0_nn (by positivity)))
    have hB : b0_of h l + ((r.val : ℝ) + 1) + E_of h l Z (r.val + 1) ≤
        (1 + (2 : ℝ) ^ (-50 : ℤ)) * (b0_of h l + ((r.val : ℝ) + 1)) := by linarith
    have hc : (6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ 5 / 4 := by
      norm_num
    calc eps_of h l Z r
        ≤ (6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) * u ^ 2 *
            ((1 + (2 : ℝ) ^ (-50 : ℤ)) * (b0_of h l + ((r.val : ℝ) + 1))) :=
          (heps_step r).trans (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = ((6 / 5 : ℝ) * (1 + (2 : ℝ) ^ (-42 : ℤ)) * (1 + (2 : ℝ) ^ (-50 : ℤ))) *
            (u ^ 2 * (b0_of h l + ((r.val : ℝ) + 1))) := by ring
      _ ≤ (5 / 4 : ℝ) * (u ^ 2 * (b0_of h l + ((r.val : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg u) (add_nonneg hb0_nn (by positivity)))
      _ = (5 / 4 : ℝ) * u ^ 2 * (b0_of h l + ((r.val : ℝ) + 1)) := by ring
  calc ∑ r : Fin R, eps_of h l Z r
      ≤ ∑ r : Fin R, (5 / 4 : ℝ) * u ^ 2 * (b0_of h l + ((r.val : ℝ) + 1)) :=
        Finset.sum_le_sum fun r _ => hfinal_step r
    _ = (5 / 4 : ℝ) * u ^ 2 * ∑ r : Fin R, (b0_of h l + ((r.val : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
    _ = (5 / 4 : ℝ) * u ^ 2 * ((R : ℝ) * b0_of h l + (R : ℝ) * ((R : ℝ) + 1) / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sum_fin_add_one R]

end NSOrbit
