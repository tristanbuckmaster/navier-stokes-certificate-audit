import Audit.orbit.SupremaL3

/-!
# `orbit/suprema.py`: the hypotheses of `l3_bounds` from `cell_lp`

Page: `suprema.md`, `cell_lp`, conclusions 1 and 3. `cell_lp.contract` is one step. Here: the steps over the slabs of
nodes (`slabs`), the mean over the samples and the weight rule (`sums`), and the integral over the angle of the
azimuth (`azimuth`).
-/

open NSOrbit NSOrbit.KitFloat Common MeasureTheory
open scoped ENNReal

namespace orbit.suprema

/-- The steps over the slabs `0 .. S-1` of one cell. `count` is the number of roundings of the longest term. -/
theorem cell_lp.slabs (M : ArithModel) {F nphi S : ℕ} (n : ℕ → ℕ) (r : (s : ℕ) → Fin F → Fin (n s) → RealBall)
    (x : (s : ℕ) → Fin F → Fin (n s) → ℝ) (acc : ℕ → Fin F → Float64Val) (samples : 0 < nphi)
    (pieces : ∀ s < S, nphi ≤ n s) (short : ∀ s < S, n s ≤ 2 * 10 ^ 7)
    (encl : ∀ s < S, ∀ i k, Encloses (r s i k) (x s i k)) (x_nonneg : ∀ s < S, ∀ i k, 0 ≤ x s i k)
    (floor : ∀ s < S, ∀ i k, (r s i k).rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (r s i k).rad.val)
    (start : acc 0 = fun _ => float64Zero) (step : ∀ s < S, acc (s + 1) ∈ cell_lp M (r s) nphi (acc s))
    (count : ∑ s ∈ Finset.range S, (n s + 2) ≤ 181 * 10 ^ 5) (i : Fin F) :
    NonNegOrInf (acc S i) ∧ ((acc S i).IsFin →
      (1 - 181 * 10 ^ 5 * u) * ∑ s ∈ Finset.range S, (∑ k, x s i k) / nphi ≤ (acc S i).val ∧
      (0 < S → (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc S i).val)) := by
  have one : 0 ≤ 1 - u := one_sub_u_nonneg
  have le1 : 1 - u ≤ 1 := by linarith [u_nonneg]
  have main : ∀ T ≤ S, NonNegOrInf (acc T i) ∧ ((acc T i).IsFin →
      (1 - u) ^ (∑ s ∈ Finset.range T, (n s + 2)) * ∑ s ∈ Finset.range T, (∑ k, x s i k) / nphi ≤ (acc T i).val ∧
      (0 < T → (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc T i).val)) := by
    intro T
    induction T with
    | zero =>
      intro _
      rw [start]
      refine ⟨nonNegOrInf_zero, fun _ => ⟨?_, fun h => absurd h (lt_irrefl 0)⟩⟩
      simp [float64Zero, Float64Val.val]
    | succ T ih =>
      intro hT
      have h : T < S := by omega
      obtain ⟨nn, old⟩ := ih h.le
      have nnall : ∀ j, NonNegOrInf (acc T j) := by
        intro j
        have : ∀ V ≤ S, NonNegOrInf (acc V j) := by
          intro V
          induction V with
          | zero => intro _; rw [start]; exact nonNegOrInf_zero
          | succ V ihV =>
            intro hV
            have hv : V < S := by omega
            exact (cell_lp.contract M (r V) (x V) (acc V) samples (pieces V hv) (short V hv) (encl V hv)
              (x_nonneg V hv) (floor V hv) (by
                intro a
                clear ihV
                have : ∀ W ≤ V, ∀ b, NonNegOrInf (acc W b) := by
                  intro W
                  induction W with
                  | zero => intro _ b; rw [start]; exact nonNegOrInf_zero
                  | succ W ihW =>
                    intro hW b
                    have hw : W < S := by omega
                    exact (cell_lp.contract M (r W) (x W) (acc W) samples (pieces W hw) (short W hw) (encl W hw)
                      (x_nonneg W hw) (floor W hw) (ihW (by omega)) (step W hw) b).1
                exact this V le_rfl a) (step V hv) j).1
        exact this T h.le
      obtain ⟨nn', new⟩ := cell_lp.contract M (r T) (x T) (acc T) samples (pieces T h) (short T h) (encl T h)
        (x_nonneg T h) (floor T h) nnall (step T h) i
      refine ⟨nn', fun f => ?_⟩
      obtain ⟨fo, _, grow, low⟩ := new f
      refine ⟨?_, fun _ => low⟩
      obtain ⟨prev, _⟩ := old fo
      set N := ∑ s ∈ Finset.range T, (n s + 2) with hN
      set Y := ∑ s ∈ Finset.range T, (∑ k, x s i k) / nphi with hY
      set y := (∑ k, x T i k) / (nphi : ℝ) with hy
      have Y0 : 0 ≤ Y := by
        refine Finset.sum_nonneg fun s hs => div_nonneg (Finset.sum_nonneg fun k _ => ?_) (Nat.cast_nonneg _)
        exact x_nonneg s (by have := Finset.mem_range.1 hs; omega) i k
      have y0 : 0 ≤ y := div_nonneg (Finset.sum_nonneg fun k _ => x_nonneg T h i k) (Nat.cast_nonneg _)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hN, ← hY, ← hy, mul_add]
      have a : (1 - u) ^ (N + (n T + 2)) * Y ≤ (1 - u) * (acc T i).val := by
        refine le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one one le1 (show N + 1 ≤ N + (n T + 2) by omega)) Y0) ?_
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left prev one
      have b : (1 - u) ^ (N + (n T + 2)) * y ≤ (1 - u) ^ (n T + 1) * y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one one le1 (by omega)) y0
      exact (add_le_add a b).trans grow
  obtain ⟨nn, h⟩ := main S le_rfl
  refine ⟨nn, fun f => ?_⟩
  obtain ⟨a, b⟩ := h f
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ ?_) a, b⟩
  · have bern := one_add_mul_le_pow (a := -u) (show (-2 : ℝ) ≤ -u by unfold u; norm_num)
      (∑ s ∈ Finset.range S, (n s + 2))
    rw [← sub_eq_add_neg] at bern
    refine le_trans ?_ bern
    have c : ((∑ s ∈ Finset.range S, (n s + 2) : ℕ) : ℝ) ≤ 181 * 10 ^ 5 := by exact_mod_cast count
    have := mul_le_mul_of_nonneg_right c u_nonneg
    linarith
  · refine Finset.sum_nonneg fun s hs => div_nonneg (Finset.sum_nonneg fun k _ => ?_) (Nat.cast_nonneg _)
    exact x_nonneg s (Finset.mem_range.1 hs) i k

/-- **Conclusion 1 of `cell_lp`.** Slab `s` has the nodes `node s` and each node `nphi` samples; the entry `k` of the
slab is the node and the sample `e s k`. `W` the upper weight of a node, `g a m` the value of `G` or `G^2` of the field
at node `a`, sample `m`; `mean a` its mean over the angle (`cell_lp.mean_exact` gives `same`). `rule` is the weight
rule, conclusion 1 of `CellGrid.weights`: the sum over all nodes of the cell bounds the integral `I`. -/
theorem cell_lp.sums (M : ArithModel) {F nphi S : ℕ} (n : ℕ → ℕ) (r : (s : ℕ) → Fin F → Fin (n s) → RealBall)
    (x : (s : ℕ) → Fin F → Fin (n s) → ℝ) (acc : ℕ → Fin F → Float64Val) (samples : 0 < nphi)
    (pieces : ∀ s < S, nphi ≤ n s) (short : ∀ s < S, n s ≤ 2 * 10 ^ 7)
    (encl : ∀ s < S, ∀ i k, Encloses (r s i k) (x s i k)) (x_nonneg : ∀ s < S, ∀ i k, 0 ≤ x s i k)
    (floor : ∀ s < S, ∀ i k, (r s i k).rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (r s i k).rad.val)
    (start : acc 0 = fun _ => float64Zero) (step : ∀ s < S, acc (s + 1) ∈ cell_lp M (r s) nphi (acc s))
    (count : ∑ s ∈ Finset.range S, (n s + 2) ≤ 181 * 10 ^ 5) (i : Fin F)
    (node : ℕ → ℕ) (e : (s : ℕ) → Fin (n s) ≃ Fin (node s) × Fin nphi)
    (W : (s : ℕ) → Fin (node s) → ℝ) (g : (s : ℕ) → Fin (node s) → Fin nphi → ℝ)
    (mean : (s : ℕ) → Fin (node s) → ℝ) (I : ℝ)
    (value : ∀ s < S, ∀ k, x s i k = W s (e s k).1 * g s (e s k).1 (e s k).2)
    (same : ∀ s < S, ∀ a, (∑ m, g s a m) / nphi = mean s a)
    (rule : I ≤ ∑ s ∈ Finset.range S, ∑ a, W s a * mean s a) :
    NonNegOrInf (acc S i) ∧ ((acc S i).IsFin →
      (1 - 181 * 10 ^ 5 * u) * I ≤ (acc S i).val ∧ (0 < S → (2 : ℝ) ^ (-1002 : ℤ) ≤ (acc S i).val)) := by
  have main : ∀ s ∈ Finset.range S, (∑ k, x s i k) / (nphi : ℝ) = ∑ a, W s a * mean s a := by
    intro s hs
    have h := Finset.mem_range.1 hs
    have a : ∑ k, x s i k = ∑ p : Fin (node s) × Fin nphi, W s p.1 * g s p.1 p.2 :=
      Fintype.sum_equiv (e s) _ _ fun k => value s h k
    rw [a, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← same s h b, ← Finset.mul_sum, mul_div_assoc]
  obtain ⟨nn, h⟩ := cell_lp.slabs M n r x acc samples pieces short encl x_nonneg floor start step count i
  refine ⟨nn, fun f => ?_⟩
  obtain ⟨a, b⟩ := h f
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (rule.trans (le_of_eq (Finset.sum_congr rfl main).symm)) ?_) a, b⟩
  have : 181 * 10 ^ 5 * u ≤ 1 := by unfold u; norm_num
  linarith

/-- The integral of a function of period `2π` of `c + k φ`, `k` a whole number not 0, over `0 .. 2π`. -/
lemma turn {f : ℝ → ℝ} (per : Function.Periodic f (2 * Real.pi)) (fc : Continuous f) (c : ℝ) {k : ℤ} (k0 : k ≠ 0) :
    ∫ φ in (0 : ℝ)..2 * Real.pi, f (c + k * φ) = ∫ a in (0 : ℝ)..2 * Real.pi, f a := by
  have kR : (k : ℝ) ≠ 0 := by exact_mod_cast k0
  have h := intervalIntegral.integral_comp_add_mul (a := 0) (b := 2 * Real.pi) f kR c
  rw [h, mul_zero, add_zero]
  have e : c + (k : ℝ) * (2 * Real.pi) = c + k • (2 * Real.pi) := by rw [zsmul_eq_mul]
  have w : ∫ a in c..c + k • (2 * Real.pi), f a = k • ∫ a in (0 : ℝ)..2 * Real.pi, f a := by
    have z := per.intervalIntegral_add_zsmul_eq k c (fun a b => fc.intervalIntegrable a b)
    have t := per.intervalIntegral_add_eq c 0
    rw [zero_add] at t
    rw [z, t]
  rw [e, w, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ kR, one_mul]

/-- **Conclusion 3 of `cell_lp`, the angle of the azimuth.** At a fixed time and radius, `h φ` is `|∇H_l|^p` at the
azimuth `φ`, and `G (c + k φ)` the bound `G_l^{p/2}` at the angle of the family, `k` its frequency (`≠ 0`). The two
half spaces and the factor `2π` give the `4π` of the page. -/
theorem cell_lp.azimuth {h G : ℝ → ℝ} (per : Function.Periodic G (2 * Real.pi)) (c : ℝ) {k : ℤ} (k0 : k ≠ 0)
    (hi : IntervalIntegrable h volume 0 (2 * Real.pi)) (Gc : Continuous G)
    (le : ∀ φ, h φ ≤ G (c + k * φ)) :
    2 * ∫ φ in (0 : ℝ)..2 * Real.pi, h φ
      ≤ 4 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ a in (0 : ℝ)..2 * Real.pi, G a) := by
  have p : 0 ≤ 2 * Real.pi := by positivity
  have m := intervalIntegral.integral_mono_on p hi
    ((Gc.comp (by fun_prop : Continuous fun φ : ℝ => c + k * φ)).intervalIntegrable _ _) fun φ _ => le φ
  have t := turn per Gc c k0
  simp only [Function.comp_def] at m
  rw [t] at m
  have e : 4 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ a in (0 : ℝ)..2 * Real.pi, G a)
      = 2 * ∫ a in (0 : ℝ)..2 * Real.pi, G a := by
    have : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left m (by norm_num)

/-- `|a cos + b sin|^2 <= |a|^2 + |b|^2`, entry by entry: the second angle of a family `l >= 1`. -/
lemma second_angle (a b θ : ℝ) : (a * Real.cos θ + b * Real.sin θ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a * Real.sin θ - b * Real.cos θ), Real.sin_sq_add_cos_sq θ]

end orbit.suprema

#print axioms orbit.suprema.cell_lp.sums
#print axioms orbit.suprema.cell_lp.azimuth
