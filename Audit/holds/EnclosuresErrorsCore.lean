import Audit.holds.EnclosuresErrorsDefs
import Mathlib.LinearAlgebra.Lagrange

/-!
# `holds/enclosures.py`: `HoldErrors._quadrature`, the exact step

Page: `enclosures.md`. The definitions and the statements are in `EnclosuresErrorsDefs.lean`.
-/

open NSOrbit Common Assume

namespace holds.enclosures

namespace HoldErrors._quadrature

open err
open HoldErrors.cell_errors (Piece Good)

/-! ## The exact step -/

private lemma rule_sum {K : ℕ} {x w : Fin K → ℝ} (hR : Rule x w) {ι : Type} [Fintype ι] (co : ι → ℝ)
    (m n : ι → ℕ) (hm : ∀ i, m i ≤ 39) (hn : ∀ i, n i ≤ 39) :
    ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, ∑ i, co i * (s ^ m i * t ^ n i)
      = ∑ a, ∑ b, w a * w b * ∑ i, co i * (x a ^ m i * x b ^ n i) := by
  have inner : ∀ s : ℝ, ∫ t in (-1 : ℝ)..1, ∑ i, co i * (s ^ m i * t ^ n i)
      = ∑ i, (co i * ∫ t in (-1 : ℝ)..1, t ^ n i) * s ^ m i := by
    intro s
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      (by fun_prop : Continuous fun t : ℝ => co i * (s ^ m i * t ^ n i)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  simp only [inner]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (by fun_prop : Continuous fun s : ℝ => (co i * ∫ t in (-1 : ℝ)..1, t ^ n i) * s ^ m i).intervalIntegrable _ _]
  have : ∀ i, ∫ s in (-1 : ℝ)..1, (co i * ∫ t in (-1 : ℝ)..1, t ^ n i) * s ^ m i
      = ∑ a, ∑ b, w a * w b * (co i * (x a ^ m i * x b ^ n i)) := by
    intro i
    rw [intervalIntegral.integral_const_mul, ← hR.2 (m i) (hm i), ← hR.2 (n i) (hn i), mul_assoc,
      Finset.sum_mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]

private lemma young_limit {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → X ≤ (1 + l) * a ^ 2 + (1 + 1 / l) * b ^ 2) : X ≤ (a + b) ^ 2 := by
  have step : ∀ e : ℝ, 0 < e → X ≤ (a + b + 2 * e) ^ 2 := by
    intro e he
    have a' : 0 < a + e := by linarith
    have b' : 0 < b + e := by linarith
    have h1 := h ((b + e) / (a + e)) (div_pos b' a')
    have h2 : (1 + (b + e) / (a + e)) * (a + e) ^ 2 + (1 + 1 / ((b + e) / (a + e))) * (b + e) ^ 2
        = (a + b + 2 * e) ^ 2 := by
      have := a'.ne'
      have := b'.ne'
      field_simp
      ring
    refine h1.trans (le_of_le_of_eq (add_le_add ?_ ?_) h2)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) 2)
        (add_nonneg zero_le_one (div_pos b' a').le)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (by linarith) 2)
        (add_nonneg zero_le_one (div_nonneg zero_le_one (div_pos b' a').le))
  by_contra hc
  have hc' : (a + b) ^ 2 < X := not_le.1 hc
  set D := X - (a + b) ^ 2 with hD
  have Dpos : 0 < D := by rw [hD]; linarith
  set e := min 1 (D / (4 * (a + b) + 8)) with he
  have den : 0 < 4 * (a + b) + 8 := by linarith
  have epos : 0 < e := lt_min one_pos (div_pos Dpos den)
  have e1 : e ≤ 1 := min_le_left _ _
  have e2 : e * (4 * (a + b) + 8) ≤ D := (le_div_iff₀ den).1 (min_le_right _ _)
  have h1 := step e epos
  have h2 : e * e ≤ e := mul_le_of_le_one_left epos.le e1
  have h3 : (a + b + 2 * e) ^ 2 = (a + b) ^ 2 + 4 * (e * (a + b)) + 4 * (e * e) := by ring
  linarith [mul_nonneg epos.le (add_nonneg ha hb)]

private lemma weighted_add {ι : Type} [Fintype ι] (J a : ι → ℝ) (K : ℝ) (hJ : ∀ i, 0 ≤ J i) (ha : ∀ i, 0 ≤ a i)
    (hK : 0 ≤ K) :
    ∑ i, J i * (a i + K) ^ 2 ≤ (Real.sqrt (∑ i, J i * a i ^ 2) + K * Real.sqrt (∑ i, J i)) ^ 2 := by
  have W0 : 0 ≤ ∑ i, J i := Finset.sum_nonneg fun i _ => hJ i
  have Q0 : 0 ≤ ∑ i, J i * a i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (hJ i) (sq_nonneg _)
  have cs : ∑ i, J i * a i ≤ Real.sqrt (∑ i, J i * a i ^ 2) * Real.sqrt (∑ i, J i) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (J i) * a i) fun i => Real.sqrt (J i)
    have e1 : ∀ i, Real.sqrt (J i) * a i * Real.sqrt (J i) = J i * a i := fun i => by
      rw [mul_right_comm, Real.mul_self_sqrt (hJ i)]
    have e2 : ∀ i, (Real.sqrt (J i) * a i) ^ 2 = J i * a i ^ 2 := fun i => by
      rw [mul_pow, Real.sq_sqrt (hJ i)]
    have e3 : ∀ i, Real.sqrt (J i) ^ 2 = J i := fun i => Real.sq_sqrt (hJ i)
    simp only [e1, e2, e3] at h
    exact h
  have e : ∑ i, J i * (a i + K) ^ 2 = (∑ i, J i * a i ^ 2) + 2 * K * (∑ i, J i * a i) + K ^ 2 * ∑ i, J i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, mul_pow, Real.sq_sqrt Q0, Real.sq_sqrt W0]
  have := mul_le_mul_of_nonneg_left cs (show 0 ≤ 2 * K by linarith)
  linarith

theorem core.contract : core.Contract := by
  intro E _ _ K x w c D cf Dh J eps sig hR hq hD heps hsig hcut hsam hJ
  set p := poly cf with hp
  set W := ∑ a, ∑ b, J a b with hW
  set Q := ∑ a, ∑ b, J a b * ‖Dh a b‖ ^ 2 with hQ
  have W0 : 0 ≤ W := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => (hJ a b).1
  have Q0 : 0 ≤ Q := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hJ a b).1 (sq_nonneg _)
  have cq : Continuous (quadratic c) := by unfold quadratic; fun_prop
  have cp : Continuous fun y : ℝ × ℝ => p y.1 y.2 := by
    rw [hp]; unfold poly
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_fst.pow _).mul (continuous_snd.pow _)).smul continuous_const
  -- the rule for the weight alone and for the weight times the square of the polynomial
  have int1 : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic c s = ∑ a, ∑ b, w a * w b * quadratic c (x a) := by
    have e : ∀ s t : ℝ, quadratic c s = ∑ i : Fin 3, c i * (s ^ (i : ℕ) * t ^ (0 : ℕ)) := fun s t => by
      simp only [quadratic, Fin.sum_univ_three, pow_zero, mul_one, Fin.val_zero, Fin.val_one, Fin.val_two, pow_one]
    have h := rule_sum hR (ι := Fin 3) c (fun i => (i : ℕ)) (fun _ => 0) (fun i => by have := i.2; omega)
      (fun _ => by norm_num)
    simp only [← e] at h
    exact h
  have int2 : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic c s * ‖p s t‖ ^ 2
      = ∑ a, ∑ b, w a * w b * (quadratic c (x a) * ‖p (x a) (x b)‖ ^ 2) := by
    let ι := Fin 3 × (Fin 19 × Fin 19) × (Fin 19 × Fin 19)
    let co : ι → ℝ := fun z => c z.1 * inner ℝ (cf z.2.1.1 z.2.1.2) (cf z.2.2.1 z.2.2.2)
    let m : ι → ℕ := fun z => (z.1 : ℕ) + z.2.1.1 + z.2.2.1
    let n : ι → ℕ := fun z => (z.2.1.2 : ℕ) + z.2.2.2
    have e : ∀ s t : ℝ, quadratic c s * ‖p s t‖ ^ 2 = ∑ z, co z * (s ^ m z * t ^ n z) := by
      intro s t
      have ps : p s t = ∑ y : Fin 19 × Fin 19, (s ^ (y.1 : ℕ) * t ^ (y.2 : ℕ)) • cf y.1 y.2 := by
        rw [hp, poly, Fintype.sum_prod_type]
      have qs : quadratic c s = ∑ i : Fin 3, c i * s ^ (i : ℕ) := by
        simp only [quadratic, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one, pow_one]
      have ns : ‖p s t‖ ^ 2 = ∑ y : Fin 19 × Fin 19, ∑ y' : Fin 19 × Fin 19,
          (s ^ (y.1 : ℕ) * t ^ (y.2 : ℕ)) * (s ^ (y'.1 : ℕ) * t ^ (y'.2 : ℕ))
            * inner ℝ (cf y.1 y.2) (cf y'.1 y'.2) := by
        rw [← real_inner_self_eq_norm_sq, ps, sum_inner]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [qs, ns, Finset.sum_mul]
      change _ = ∑ z : Fin 3 × (Fin 19 × Fin 19) × (Fin 19 × Fin 19), co z * (s ^ m z * t ^ n z)
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      simp only [co, m, n, pow_add]; ring
    have hm : ∀ z, m z ≤ 39 := fun z => by
      have h1 := z.1.2; have h2 := z.2.1.1.2; have h3 := z.2.2.1.2
      simp only [m]; omega
    have hn : ∀ z, n z ≤ 39 := fun z => by
      have h2 := z.2.1.2.2; have h3 := z.2.2.2.2
      simp only [n]; omega
    have h := rule_sum hR co m n hm hn
    simp only [← e] at h
    exact h
  -- sizes of the two discrete sums
  have xin : ∀ a, -1 ≤ x a ∧ x a ≤ 1 := fun a => abs_le.1 (hR.1 a)
  have s1 : ∑ a, ∑ b, w a * w b * quadratic c (x a) ≤ W := by
    rw [hW]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => le_of_eq_of_le (by ring) (hJ a b).2
  have pnorm : ∀ a b, ‖p (x a) (x b)‖ ≤ ‖Dh a b‖ + (sig + eps) := by
    intro a b
    have h1 := hcut (x a) (x b) (xin a).1 (xin a).2 (xin b).1 (xin b).2
    have h2 := hsam a b
    have h3 := norm_le_norm_add_norm_sub (D (x a) (x b)) (p (x a) (x b))
    have h4 := norm_le_norm_add_norm_sub (Dh a b) (D (x a) (x b))
    linarith
  set P := Real.sqrt Q + (sig + eps) * Real.sqrt W with hPdef
  have P0 : 0 ≤ P := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have s2 : ∑ a, ∑ b, w a * w b * (quadratic c (x a) * ‖p (x a) (x b)‖ ^ 2) ≤ P ^ 2 := by
    have h1 : ∑ a, ∑ b, w a * w b * (quadratic c (x a) * ‖p (x a) (x b)‖ ^ 2)
        ≤ ∑ z : Fin K × Fin K, J z.1 z.2 * (‖Dh z.1 z.2‖ + (sig + eps)) ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      refine le_trans (le_of_eq (by ring : _ = quadratic c (x a) * w a * w b * ‖p (x a) (x b)‖ ^ 2)) ?_
      exact mul_le_mul (hJ a b).2 (pow_le_pow_left₀ (norm_nonneg _) (pnorm a b) 2) (sq_nonneg _) (hJ a b).1
    refine h1.trans ?_
    have h2 := weighted_add (fun z : Fin K × Fin K => J z.1 z.2) (fun z => ‖Dh z.1 z.2‖) (sig + eps)
      (fun z => (hJ _ _).1) (fun z => norm_nonneg _) (by linarith)
    rw [Fintype.sum_prod_type (f := fun z : Fin K × Fin K => J z.1 z.2 * ‖Dh z.1 z.2‖ ^ 2),
      Fintype.sum_prod_type (f := fun z : Fin K × Fin K => J z.1 z.2)] at h2
    exact h2
  have cD : Continuous fun y : ℝ × ℝ => quadratic c y.1 * ‖D y.1 y.2‖ ^ 2 :=
    (cq.comp continuous_fst).mul ((continuous_norm.comp hD).pow 2)
  have main : ∀ l : ℝ, 0 < l → ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic c s * ‖D s t‖ ^ 2
      ≤ (1 + l) * P ^ 2 + (1 + 1 / l) * (eps * Real.sqrt W) ^ 2 := by
    intro l lpos
    have l1 : 0 ≤ 1 + l := by linarith
    have l2 : 0 ≤ 1 + 1 / l := by have := (div_pos one_pos lpos).le; linarith
    set F := fun s t => (1 + l) * (quadratic c s * ‖p s t‖ ^ 2) + (1 + 1 / l) * eps ^ 2 * quadratic c s with hF
    have cF : Continuous (Function.uncurry F) :=
      (continuous_const.mul ((cq.comp continuous_fst).mul ((continuous_norm.comp cp).pow 2))).add
        (continuous_const.mul (cq.comp continuous_fst))
    have cG : Continuous (Function.uncurry fun s t => quadratic c s * ‖D s t‖ ^ 2) := cD
    have pt : ∀ s t, -1 ≤ s → s ≤ 1 → -1 ≤ t → t ≤ 1 → quadratic c s * ‖D s t‖ ^ 2 ≤ F s t := by
      intro s t s1' s2' t1 t2
      have h1 := hcut s t s1' s2' t1 t2
      have h2 : ‖D s t‖ ≤ ‖p s t‖ + eps := by
        have := norm_le_norm_add_norm_sub' (D s t) (p s t)
        linarith
      have h3 : ‖D s t‖ ^ 2 ≤ (1 + l) * ‖p s t‖ ^ 2 + (1 + 1 / l) * eps ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        have key : 2 * (‖p s t‖ * eps) ≤ l * ‖p s t‖ ^ 2 + 1 / l * eps ^ 2 := by
          have h4 := div_nonneg (sq_nonneg (l * ‖p s t‖ - eps)) lpos.le
          have h5 : (l * ‖p s t‖ - eps) ^ 2 / l = l * ‖p s t‖ ^ 2 + 1 / l * eps ^ 2 - 2 * (‖p s t‖ * eps) := by
            have := lpos.ne'
            field_simp
            ring
          linarith
        have e : (‖p s t‖ + eps) ^ 2 = ‖p s t‖ ^ 2 + 2 * (‖p s t‖ * eps) + eps ^ 2 := by ring
        rw [e]; linarith
      have := mul_le_mul_of_nonneg_left h3 (hq s s1' s2')
      refine this.trans (le_of_eq ?_)
      rw [hF]; ring
    have inner_cont : ∀ G : ℝ → ℝ → ℝ, Continuous (Function.uncurry G) →
        Continuous fun s => ∫ t in (-1 : ℝ)..1, G s t := fun G h =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h (-1) 1
    have sect : ∀ G : ℝ → ℝ → ℝ, Continuous (Function.uncurry G) → ∀ s, Continuous fun t => G s t :=
      fun G h s => h.comp (Continuous.prodMk continuous_const continuous_id)
    have mono : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic c s * ‖D s t‖ ^ 2
        ≤ ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, F s t := by
      refine intervalIntegral.integral_mono_on (by norm_num) ((inner_cont _ cG).intervalIntegrable _ _)
        ((inner_cont _ cF).intervalIntegrable _ _) fun s hs => ?_
      exact intervalIntegral.integral_mono_on (by norm_num) ((sect _ cG s).intervalIntegrable _ _)
        ((sect _ cF s).intervalIntegrable _ _) fun t ht => pt s t hs.1 hs.2 ht.1 ht.2
    have c1 : Continuous (Function.uncurry fun s t => quadratic c s * ‖p s t‖ ^ 2) :=
      (cq.comp continuous_fst).mul ((continuous_norm.comp cp).pow 2)
    have c2 : Continuous (Function.uncurry fun (s _ : ℝ) => quadratic c s) := cq.comp continuous_fst
    have split : ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, F s t
        = (1 + l) * (∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic c s * ‖p s t‖ ^ 2)
          + (1 + 1 / l) * eps ^ 2 * ∫ s in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1, quadratic c s := by
      have e : ∀ s, ∫ t in (-1 : ℝ)..1, F s t = (1 + l) * (∫ t in (-1 : ℝ)..1, quadratic c s * ‖p s t‖ ^ 2)
          + (1 + 1 / l) * eps ^ 2 * ∫ _ in (-1 : ℝ)..1, quadratic c s := by
        intro s
        simp only [hF]
        have i1 : IntervalIntegrable (fun t => (1 + l) * (quadratic c s * ‖p s t‖ ^ 2)) MeasureTheory.volume
            (-1) 1 := (continuous_const.mul (sect _ c1 s)).intervalIntegrable _ _
        have i2 : IntervalIntegrable (fun _ : ℝ => (1 + 1 / l) * eps ^ 2 * quadratic c s) MeasureTheory.volume
            (-1) 1 := (continuous_const.mul (sect _ c2 s)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul (1 + l),
          intervalIntegral.integral_const_mul ((1 + 1 / l) * eps ^ 2)]
      simp only [e]
      have i3 : IntervalIntegrable
          (fun s => (1 + l) * ∫ t in (-1 : ℝ)..1, quadratic c s * ‖p s t‖ ^ 2) MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul (inner_cont _ c1)).intervalIntegrable _ _
      have i4 : IntervalIntegrable
          (fun s => (1 + 1 / l) * eps ^ 2 * ∫ _ in (-1 : ℝ)..1, quadratic c s) MeasureTheory.volume (-1) 1 :=
        (continuous_const.mul (inner_cont _ c2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add i3 i4, intervalIntegral.integral_const_mul (1 + l),
        intervalIntegral.integral_const_mul ((1 + 1 / l) * eps ^ 2)]
    refine mono.trans ?_
    rw [split, int1, int2, mul_pow, Real.sq_sqrt W0]
    refine add_le_add (mul_le_mul_of_nonneg_left s2 l1) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left s1 (mul_nonneg l2 (sq_nonneg _))
  have fin := young_limit P0 (mul_nonneg heps (Real.sqrt_nonneg _)) main
  refine fin.trans (le_of_eq ?_)
  rw [hPdef]; ring

/-- For any 40 distinct nodes there are weights that are exact up to degree 39 (Lagrange). -/
theorem rule_exists : ∃ (x w : Fin 40 → ℝ), Rule x w := by
  set x : Fin 40 → ℝ := fun a => (a : ℝ) / 40 with hx
  have inj : Set.InjOn x (Finset.univ : Finset (Fin 40)) := by
    intro a _ b _ h
    simp only [hx] at h
    have h' : (a : ℝ) = (b : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h')
  refine ⟨x, fun a => ∫ s in (-1 : ℝ)..1, (Lagrange.basis Finset.univ x a).eval s, fun a => ?_, fun n hn => ?_⟩
  · have h1 : ((a : ℕ) : ℝ) ≤ 40 := by exact_mod_cast a.2.le
    rw [abs_of_nonneg (by simp only [hx]; positivity)]
    simp only [hx]
    rw [div_le_one (by norm_num)]; exact h1
  have deg : (Polynomial.X ^ n : Polynomial ℝ).degree < ((Finset.univ : Finset (Fin 40)).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hn
  have interp := Lagrange.eq_interpolate inj deg
  have ev : ∀ s : ℝ, s ^ n = ∑ a, (x a) ^ n * (Lagrange.basis Finset.univ x a).eval s := by
    intro s
    have := congrArg (Polynomial.eval s) interp
    rw [Lagrange.interpolate_apply] at this
    simpa [Polynomial.eval_finsetSum] using this
  symm
  calc ∫ s in (-1 : ℝ)..1, s ^ n
      = ∫ s in (-1 : ℝ)..1, ∑ a, (x a) ^ n * (Lagrange.basis Finset.univ x a).eval s := by simp only [← ev]
    _ = ∑ a, ∫ s in (-1 : ℝ)..1, (x a) ^ n * (Lagrange.basis Finset.univ x a).eval s :=
      intervalIntegral.integral_finsetSum fun a _ =>
        (continuous_const.mul (Lagrange.basis Finset.univ x a).continuous).intervalIntegrable _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_comm]

/-- The hypotheses of the exact step can hold together (with a rule of 40 nodes, not the Gauss rule). -/
example : ∃ (x w : Fin 40 → ℝ), Rule x w ∧ (∀ s : ℝ, -1 ≤ s → s ≤ 1 → 0 ≤ quadratic (fun _ => 0) s) ∧
    (∀ a b : Fin 40, (0 : ℝ) ≤ 0 ∧ quadratic (fun _ => 0) (x a) * w a * w b ≤ 0) := by
  obtain ⟨x, w, h⟩ := rule_exists
  refine ⟨x, w, h, fun s _ _ => by simp [quadratic], fun a b => by simp [quadratic]⟩

end HoldErrors._quadrature

end holds.enclosures

#print axioms holds.enclosures.HoldErrors._quadrature.core.contract
#print axioms holds.enclosures.HoldErrors._quadrature.rule_exists
