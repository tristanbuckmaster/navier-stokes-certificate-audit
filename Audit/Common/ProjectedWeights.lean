import Audit.orbit.tables
import Audit.Common.ProjectedLoss

/-!
# The size of the weights of the nodes and the products lost inside `A` (point DF5)

Page `defect/projected.md`, `projected_bound`, "Why", *Loss*, items 3 and 5. `Audit/Common/ProjectedLoss.lean`
takes as given the majorant errors `e/om` and the angular weights. Here:

* `radial_error`, `radial_error_last`: `e <= 9e22 om` on a ring before the last, `e <= 3e29 om` on the last ring under
  (M), with `om`, `majorant` of `Audit/orbit/tables.lean`. `radial_weight`, `radial_weight_last`: with
  `ProjectedLoss.ring_weight`, `ProjectedLoss.last_ring_weight`, the radial factor is at most `2e49`, `2e75`.
* `angular_weight_M`, `angular_weight_M'`, `angular_weight_end`: the angular factor `1 + 2 e/om` is at most `4e104`,
  at most `4e3` under (M'), below 40 on a cell that ends at 1.
* `lost_in_A`, `entry_one`, `size_low`: the three facts of item 3.

The bound of `e` by the ellipse `rho = 1.2` is a hypothesis: `chebyshev_majorant` keeps the least of the bounds of its
list (line 206), and the model `majorant_call` only says that `e` is not below one of them. The factor `1 + 1e-10` pays
the upper end of the ball.
-/

open NSOrbit NSOrbit.KitFloat Common orbit.tables

namespace ProjWeight

/-! ## The ellipse with `rho = 1.2` -/

/-- The half axes over the half length, for `rho` near 1.2 (the double of line 45 is below `6/5`). -/
lemma axes {ρ : ℝ} (lo : 1199 / 1000 ≤ ρ) (hi : ρ ≤ 12001 / 10000) :
    1 ≤ (ρ + 1 / ρ) / 2 ∧ (ρ + 1 / ρ) / 2 ≤ 101669 / 100000 ∧ 0 ≤ (ρ - 1 / ρ) / 2 ∧
      (ρ - 1 / ρ) / 2 ≤ 1835 / 10000 ∧ 84 / 100 ≤ ρ ^ 8 * (ρ - 1) := by
  have r0 : 0 < ρ := by linarith
  have a : 1 / ρ ≤ 1000 / 1199 := by rw [div_le_iff₀ r0]; linarith
  have b : 10000 / 12001 ≤ 1 / ρ := by rw [le_div_iff₀ r0]; linarith
  have c : 2 ≤ ρ + 1 / ρ := by
    have : ρ + 1 / ρ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
    have : 0 ≤ (ρ - 1) ^ 2 / ρ := by positivity
    linarith
  have m : ρ + 1 / ρ ≤ 12001 / 10000 + 10000 / 12001 := by
    have e : (12001 / 10000 + 10000 / 12001 : ℝ) - (ρ + 1 / ρ) =
        (12001 / 10000 - ρ) * (ρ * (12001 / 10000) - 1) / (ρ * (12001 / 10000)) := by field_simp; ring
    have : 0 ≤ (12001 / 10000 - ρ) * (ρ * (12001 / 10000) - 1) / (ρ * (12001 / 10000)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  have p : (1199 / 1000 : ℝ) ^ 8 * (199 / 1000) ≤ ρ ^ 8 * (ρ - 1) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) lo 8) (by linarith) (by norm_num) (by positivity)
  have n : (84 / 100 : ℝ) ≤ (1199 / 1000) ^ 8 * (199 / 1000) := by norm_num
  have m' : (12001 / 10000 + 10000 / 12001 : ℝ) ≤ 2 * (101669 / 100000) := by norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith, n.trans p⟩

/-- `4 (1+1e-10) M / (rho^n (rho-1)) <= 4.77 M` for `n >= 8`. -/
lemma ellipse_factor {ρ M e : ℝ} {n : ℕ} (lo : 1199 / 1000 ≤ ρ) (hi : ρ ≤ 12001 / 10000) (n8 : 8 ≤ n)
    (M0 : 0 ≤ M) (he : e ≤ 4 * M / (ρ ^ n * (ρ - 1)) * (1 + 1 / 10 ^ 10)) : e ≤ 477 / 100 * M := by
  obtain ⟨-, -, -, -, p⟩ := axes lo hi
  have r1 : 1 ≤ ρ := by linarith
  have q : 84 / 100 ≤ ρ ^ n * (ρ - 1) :=
    p.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r1 n8) (by linarith))
  have d : 4 * M / (ρ ^ n * (ρ - 1)) ≤ 4 * M / (84 / 100) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) q
  refine he.trans ((mul_le_mul_of_nonneg_right d (by positivity)).trans ?_)
  have e' : 4 * M / (84 / 100) * (1 + 1 / 10 ^ 10) = 4 / (84 / 100) * (1 + 1 / 10 ^ 10) * M := by ring
  rw [e']
  exact mul_le_mul_of_nonneg_right (by norm_num) M0

/-! ## The radial weight -/

/-- The zero of `d` has an imaginary part of at least `20/401` (data: `10 <= L0 <= 100`, `10 <= rc <= 200`). -/
lemma pole_im {L0 rc : ℝ} (L1 : 10 ≤ L0) (L2 : L0 ≤ 100) (r1 : 10 ≤ rc) (r2 : rc ≤ 200) :
    20 / 401 ≤ L0 * rc / (L0 ^ 2 + rc ^ 2) := by
  have s : 0 < L0 ^ 2 + rc ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) s]
  have p : 0 ≤ (20 * L0 - rc) * (20 * rc - L0) := mul_nonneg (by linarith) (by linarith)
  have e : (20 * L0 - rc) * (20 * rc - L0) = L0 * rc * 401 - 20 * (L0 ^ 2 + rc ^ 2) := by ring
  linarith

lemma radialDen_split {L0 rc : ℝ} (L00 : 0 < L0) (t : ℝ) :
    radialDen L0 rc t = (L0 ^ 2 + rc ^ 2) *
      ((t - rc ^ 2 / (L0 ^ 2 + rc ^ 2)) ^ 2 + (L0 * rc / (L0 ^ 2 + rc ^ 2)) ^ 2) := by
  have s : L0 ^ 2 + rc ^ 2 ≠ 0 := by positivity
  unfold radialDen
  field_simp
  ring

/-- The distance of a point of the cell from the zero against the distance of the ellipse from it. -/
lemma pole_ratio {t z1 z2 μ A B l c δ K : ℝ} (z2δ : δ ≤ z2 - B) (δ0 : 0 < δ) (B0 : 0 ≤ B)
    (c0 : 0 ≤ c) (near : |t - μ| ≤ l) (ac : A + l ≤ c) (K1 : 1 + (c / δ) ^ 2 + (1 + B / δ) ^ 2 ≤ K) :
    (t - z1) ^ 2 + z2 ^ 2 ≤ K * ((max (|z1 - μ| - A) 0) ^ 2 + (max (z2 - B) 0) ^ 2) := by
  set g := max (|z1 - μ| - A) 0 with hg
  set d := z2 - B with hd
  have g0 : 0 ≤ g := le_max_right _ _
  have d0 : 0 < d := lt_of_lt_of_le δ0 z2δ
  rw [max_eq_left d0.le]
  have l0 : 0 ≤ l := (abs_nonneg _).trans near
  have dist : |t - z1| ≤ g + c := by
    have h1 : |t - z1| ≤ |t - μ| + |z1 - μ| := by
      have := abs_sub_le t μ z1
      rwa [abs_sub_comm μ z1] at this
    have h2 : |z1 - μ| - A ≤ g := le_max_left _ _
    linarith
  have sq : (t - z1) ^ 2 ≤ (g + c) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) dist 2
  have cs : (g + c) ^ 2 ≤ (g ^ 2 + d ^ 2) * (1 + (c / d) ^ 2) := by
    have e : (g ^ 2 + d ^ 2) * (1 + (c / d) ^ 2) - (g + c) ^ 2 = (g * (c / d) - d) ^ 2 := by
      field_simp; ring
    have := sq_nonneg (g * (c / d) - d)
    linarith
  have z2e : z2 = d * (1 + B / d) := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ d0.ne', hd]; ring
  have zz : z2 ^ 2 ≤ (g ^ 2 + d ^ 2) * (1 + B / d) ^ 2 := by
    conv_lhs => rw [z2e, mul_pow]
    exact mul_le_mul_of_nonneg_right (by have := sq_nonneg g; linarith) (sq_nonneg _)
  have m1 : (c / d) ^ 2 ≤ (c / δ) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg c0 d0.le) (div_le_div_of_nonneg_left c0 δ0 z2δ) 2
  have m2 : (1 + B / d) ^ 2 ≤ (1 + B / δ) ^ 2 := by
    refine pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg B0 d0.le)) ?_ 2
    exact add_le_add_right (div_le_div_of_nonneg_left B0 δ0 z2δ) 1
  have tot : (1 + (c / d) ^ 2) + (1 + B / d) ^ 2 ≤ K := by linarith
  have := mul_le_mul_of_nonneg_left tot (show 0 ≤ g ^ 2 + d ^ 2 by positivity)
  rw [mul_add] at this
  linarith

/-- A power with a base below `C`, `1 <= C`, and an exponent at most `K`. -/
lemma pow_cap {x C : ℝ} {k K : ℕ} (x0 : 0 ≤ x) (xC : x ≤ C) (C1 : 1 ≤ C) (kK : k ≤ K) : x ^ k ≤ C ^ K :=
  (pow_le_pow_left₀ x0 xC k).trans (pow_le_pow_right₀ C1 kK)

/-- `majorant <= Ct^2 Cs^6 K^6 om(t)` from the three ratios of the bases. -/
lemma maj_le {L0 rc μ A B t Ct Cs K : ℝ} {kt ks kd : ℕ} (kt2 : kt ≤ 2) (ks6 : ks ≤ 6) (kd6 : kd ≤ 6)
    (Ct1 : 1 ≤ Ct) (Cs1 : 1 ≤ Cs) (K1 : 1 ≤ K)
    (tbase : kt ≠ 0 → 0 < t ∧ 0 < μ - A ∧ t ≤ Ct * (μ - A))
    (sbase : ks ≠ 0 → 0 < 1 - t ∧ 0 < 1 - μ - A ∧ 1 - t ≤ Cs * (1 - μ - A))
    (dbase : 0 < radialDen L0 rc t ∧ 0 < (L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B ∧
      radialDen L0 rc t ≤ K * ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B)) :
    0 < radialOm L0 rc kt ks kd t ∧ 0 ≤ radialMaj L0 rc kt ks kd μ A B ∧
      radialMaj L0 rc kt ks kd μ A B ≤ Ct ^ 2 * Cs ^ 6 * K ^ 6 * radialOm L0 rc kt ks kd t := by
  have one : ∀ (x y C : ℝ) (k n : ℕ), k ≤ n → 1 ≤ C → (k ≠ 0 → 0 < x ∧ 0 < y ∧ x ≤ C * y) →
      0 < x ^ k ∧ 0 < y ^ k ∧ x ^ k ≤ C ^ n * y ^ k := by
    intro x y C k n kn C1 h
    rcases eq_or_ne k 0 with rfl | k0
    · simp only [pow_zero, mul_one]
      exact ⟨one_pos, one_pos, one_le_pow₀ C1⟩
    obtain ⟨x0, y0, le⟩ := h k0
    refine ⟨pow_pos x0 k, pow_pos y0 k, ?_⟩
    refine (pow_le_pow_left₀ x0.le le k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ C1 kn) (pow_nonneg y0.le k)
  obtain ⟨x1, y1, h1⟩ := one t (μ - A) Ct kt 2 kt2 Ct1 tbase
  obtain ⟨x2, y2, h2⟩ := one (1 - t) (1 - μ - A) Cs ks 6 ks6 Cs1 sbase
  obtain ⟨x3, y3, h3⟩ := one (radialDen L0 rc t) ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B) K kd 6 kd6 K1
    (fun _ => dbase)
  have om : radialOm L0 rc kt ks kd t = 1 / (t ^ kt * (1 - t) ^ ks * radialDen L0 rc t ^ kd) := rfl
  have maj : radialMaj L0 rc kt ks kd μ A B = 1 / ((μ - A) ^ kt * (1 - μ - A) ^ ks *
      ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B) ^ kd) := by
    unfold radialMaj
    rw [one_div_mul_one_div, one_div_mul_one_div]
  have X : 0 < t ^ kt * (1 - t) ^ ks * radialDen L0 rc t ^ kd := mul_pos (mul_pos x1 x2) x3
  have Y : 0 < (μ - A) ^ kt * (1 - μ - A) ^ ks * ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B) ^ kd :=
    mul_pos (mul_pos y1 y2) y3
  refine ⟨om ▸ one_div_pos.2 X, maj ▸ (one_div_pos.2 Y).le, ?_⟩
  rw [om, maj, mul_one_div, div_le_div_iff₀ Y X, one_mul]
  have := mul_le_mul (mul_le_mul h1 h2 x2.le (mul_nonneg (by positivity) y1.le)) h3 x3.le
    (mul_nonneg (mul_nonneg (by positivity) y1.le) (mul_nonneg (by positivity) y2.le))
  refine this.trans (le_of_eq ?_)
  ring

/-- **A ring before the last.** The refinement gives `b <= 2a` (or `a = 0` and `kt = 0`) and `1 - a <= 1.5 (1 - b)`, up
to rounding. Then the bound of the ellipse 1.2 is at most `9e22 om` on the whole cell. -/
theorem radial_error {L0 rc a b ρ t e : ℝ} {kt ks kd n : ℕ} (L1 : 10 ≤ L0) (L2 : L0 ≤ 100) (r1 : 10 ≤ rc)
    (r2 : rc ≤ 200) (a0 : 0 ≤ a) (ab : a < b) (b1 : b < 1) (double : kt ≠ 0 → 0 < a ∧ b ≤ 2001 / 1000 * a)
    (near1 : 1 - a ≤ 1501 / 1000 * (1 - b)) (kt2 : kt ≤ 2) (ks6 : ks ≤ 6) (kd6 : kd ≤ 6) (n8 : 8 ≤ n)
    (lo : 1199 / 1000 ≤ ρ) (hi : ρ ≤ 12001 / 10000) (ht : t ∈ Set.Icc a b)
    (he : e ≤ 4 * radialMaj L0 rc kt ks kd ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2)
      ((b - a) / 2 * (ρ - 1 / ρ) / 2) / (ρ ^ n * (ρ - 1)) * (1 + 1 / 10 ^ 10)) :
    e ≤ 9e22 * radialOm L0 rc kt ks kd t := by
  obtain ⟨A1, A2, B0, B2, -⟩ := axes lo hi
  set l := (b - a) / 2 with hl
  set μ := (a + b) / 2 with hμ
  set A := l * (ρ + 1 / ρ) / 2 with hA
  set B := l * (ρ - 1 / ρ) / 2 with hB
  have l0 : 0 < l := by rw [hl]; linarith
  have l1 : l ≤ 167 / 1000 := by rw [hl]; linarith
  have Al : l ≤ A ∧ A ≤ 101669 / 100000 * l := by
    have h1 := mul_le_mul_of_nonneg_left A1 l0.le
    have h2 := mul_le_mul_of_nonneg_left A2 l0.le
    have e : A = l * ((ρ + 1 / ρ) / 2) := by rw [hA]; ring
    constructor <;> linarith
  have Bl : 0 ≤ B ∧ B ≤ 1835 / 10000 * l := by
    have h1 := mul_le_mul_of_nonneg_left B0 l0.le
    have h2 := mul_le_mul_of_nonneg_left B2 l0.le
    have e : B = l * ((ρ - 1 / ρ) / 2) := by rw [hB]; ring
    constructor <;> linarith
  have z2 := pole_im L1 L2 r1 r2
  set z1 := rc ^ 2 / (L0 ^ 2 + rc ^ 2) with hz1
  set z := L0 * rc / (L0 ^ 2 + rc ^ 2) with hz
  have gap : (192 : ℝ) / 10000 ≤ z - B := by linarith
  have S : 0 < L0 ^ 2 + rc ^ 2 := by positivity
  have gq : gapSq L0 rc μ A B = (max (|z1 - μ| - A) 0) ^ 2 + (max (z - B) 0) ^ 2 := rfl
  have gpos : 0 < gapSq L0 rc μ A B := by
    rw [gq, max_eq_left (show 0 ≤ z - B by linarith)]
    have : 0 < z - B := by linarith
    positivity
  have zpos : 0 < z := by linarith
  have nt : |t - μ| ≤ l := by
    rw [abs_le, hμ, hl]; constructor <;> linarith [ht.1, ht.2]
  have ratio : (t - z1) ^ 2 + z ^ 2 ≤ 320 * gapSq L0 rc μ A B := by
    rw [gq]
    refine pole_ratio (l := l) (c := 337 / 1000) (δ := 192 / 10000) gap (by norm_num) Bl.1 (by norm_num) nt (by linarith) ?_
    have m : (1 + B / (192 / 10000)) ^ 2 ≤ (1 + (1835 / 10000 * (167 / 1000)) / (192 / 10000) : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg Bl.1 (by norm_num))) ?_ 2
      exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) (by norm_num)) 1
    have c : 1 + ((337 / 1000) / (192 / 10000) : ℝ) ^ 2 + (1 + (1835 / 10000 * (167 / 1000)) / (192 / 10000)) ^ 2
        ≤ 320 := by norm_num
    linarith
  have den : 0 < radialDen L0 rc t ∧ 0 < (L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B ∧
      radialDen L0 rc t ≤ 320 * ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B) := by
    rw [radialDen_split (by linarith : 0 < L0)]
    refine ⟨mul_pos S (by positivity), mul_pos S gpos, ?_⟩
    rw [mul_left_comm (320 : ℝ)]
    exact mul_le_mul_of_nonneg_left ratio S.le
  have tb : kt ≠ 0 → 0 < t ∧ 0 < μ - A ∧ t ≤ 202 / 100 * (μ - A) := by
    intro k
    obtain ⟨ap, d⟩ := double k
    have m : 9914 / 10000 * a ≤ μ - A := by
      have la : l ≤ 5005 / 10000 * a := by rw [hl]; linarith
      have e : μ = a + l := by rw [hμ, hl]; ring
      linarith
    refine ⟨lt_of_lt_of_le ap ht.1, by linarith, ?_⟩
    linarith [ht.2]
  have sb : ks ≠ 0 → 0 < 1 - t ∧ 0 < 1 - μ - A ∧ 1 - t ≤ 151 / 100 * (1 - μ - A) := by
    intro _
    have lb : l ≤ 2505 / 10000 * (1 - b) := by rw [hl]; linarith
    have e : μ = b - l := by rw [hμ, hl]; ring
    have m : 9957 / 10000 * (1 - b) ≤ 1 - μ - A := by linarith
    refine ⟨by linarith [ht.2], by linarith, ?_⟩
    linarith [ht.1]
  obtain ⟨om0, M0, le⟩ := maj_le (L0 := L0) (rc := rc) (μ := μ) (A := A) (B := B) (t := t) (Ct := 202 / 100)
    (Cs := 151 / 100) (K := 320) kt2 ks6 kd6 (by norm_num) (by norm_num) (by norm_num) tb sb den
  refine (ellipse_factor lo hi n8 M0 he).trans ((mul_le_mul_of_nonneg_left le (by norm_num)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) om0.le

/-- **The last ring under (M).** `b = 1`, `a >= 1/2`, `ks = 0`: the bound of the ellipse 1.2 is at most `3e29 om`. -/
theorem radial_error_last {L0 rc a ρ t e : ℝ} {kt kd n : ℕ} (L1 : 10 ≤ L0) (L2 : L0 ≤ 100) (r1 : 10 ≤ rc)
    (r2 : rc ≤ 200) (a0 : 1 / 2 ≤ a) (a1 : a < 1) (kt2 : kt ≤ 2) (kd6 : kd ≤ 6) (n8 : 8 ≤ n)
    (lo : 1199 / 1000 ≤ ρ) (hi : ρ ≤ 12001 / 10000) (ht : t ∈ Set.Icc a 1)
    (he : e ≤ 4 * radialMaj L0 rc kt 0 kd ((a + 1) / 2) ((1 - a) / 2 * (ρ + 1 / ρ) / 2)
      ((1 - a) / 2 * (ρ - 1 / ρ) / 2) / (ρ ^ n * (ρ - 1)) * (1 + 1 / 10 ^ 10)) :
    e ≤ 3e29 * radialOm L0 rc kt 0 kd t := by
  obtain ⟨A1, A2, B0, B2, -⟩ := axes lo hi
  set l := (1 - a) / 2 with hl
  set μ := (a + 1) / 2 with hμ
  set A := l * (ρ + 1 / ρ) / 2 with hA
  set B := l * (ρ - 1 / ρ) / 2 with hB
  have l0 : 0 < l := by rw [hl]; linarith
  have l1 : l ≤ 1 / 4 := by rw [hl]; linarith
  have Al : l ≤ A ∧ A ≤ 101669 / 100000 * l := by
    have h1 := mul_le_mul_of_nonneg_left A1 l0.le
    have h2 := mul_le_mul_of_nonneg_left A2 l0.le
    have e : A = l * ((ρ + 1 / ρ) / 2) := by rw [hA]; ring
    constructor <;> linarith
  have Bl : 0 ≤ B ∧ B ≤ 1835 / 10000 * l := by
    have h1 := mul_le_mul_of_nonneg_left B0 l0.le
    have h2 := mul_le_mul_of_nonneg_left B2 l0.le
    have e : B = l * ((ρ - 1 / ρ) / 2) := by rw [hB]; ring
    constructor <;> linarith
  have z2 := pole_im L1 L2 r1 r2
  set z1 := rc ^ 2 / (L0 ^ 2 + rc ^ 2) with hz1
  set z := L0 * rc / (L0 ^ 2 + rc ^ 2) with hz
  have gap : (1 : ℝ) / 250 ≤ z - B := by linarith
  have S : 0 < L0 ^ 2 + rc ^ 2 := by positivity
  have gq : gapSq L0 rc μ A B = (max (|z1 - μ| - A) 0) ^ 2 + (max (z - B) 0) ^ 2 := rfl
  have gpos : 0 < gapSq L0 rc μ A B := by
    rw [gq, max_eq_left (show 0 ≤ z - B by linarith)]
    have : 0 < z - B := by linarith
    positivity
  have zpos : 0 < z := by linarith
  have nt : |t - μ| ≤ l := by
    rw [abs_le, hμ, hl]; constructor <;> linarith [ht.1, ht.2]
  have ratio : (t - z1) ^ 2 + z ^ 2 ≤ 16100 * gapSq L0 rc μ A B := by
    rw [gq]
    refine pole_ratio (l := l) (c := 5042 / 10000) (δ := 1 / 250) gap (by norm_num) Bl.1 (by norm_num) nt (by linarith) ?_
    have m : (1 + B / (1 / 250)) ^ 2 ≤ (1 + (1835 / 10000 * (1 / 4)) / (1 / 250) : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg Bl.1 (by norm_num))) ?_ 2
      exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) (by norm_num)) 1
    have c : 1 + ((5042 / 10000) / (1 / 250) : ℝ) ^ 2 + (1 + (1835 / 10000 * (1 / 4)) / (1 / 250)) ^ 2
        ≤ 16100 := by norm_num
    linarith
  have den : 0 < radialDen L0 rc t ∧ 0 < (L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B ∧
      radialDen L0 rc t ≤ 16100 * ((L0 ^ 2 + rc ^ 2) * gapSq L0 rc μ A B) := by
    rw [radialDen_split (by linarith : 0 < L0)]
    refine ⟨mul_pos S (by positivity), mul_pos S gpos, ?_⟩
    rw [mul_left_comm (16100 : ℝ)]
    exact mul_le_mul_of_nonneg_left ratio S.le
  have tb : kt ≠ 0 → 0 < t ∧ 0 < μ - A ∧ t ≤ 202 / 100 * (μ - A) := by
    intro _
    have m : 9914 / 10000 * a ≤ μ - A := by
      have la : l ≤ a / 2 := by rw [hl]; linarith
      have e : μ = a + l := by rw [hμ, hl]; ring
      linarith
    refine ⟨by linarith [ht.1], by linarith, ?_⟩
    linarith [ht.2]
  obtain ⟨om0, M0, le⟩ := maj_le (L0 := L0) (rc := rc) (μ := μ) (A := A) (B := B) (t := t) (Ct := 202 / 100)
    (Cs := 1) (K := 16100) (ks := 0) kt2 (Nat.zero_le _) kd6 (by norm_num) le_rfl (by norm_num) tb
    (fun h => absurd rfl h) den
  refine (ellipse_factor lo hi n8 M0 he).trans ((mul_le_mul_of_nonneg_left le (by norm_num)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) om0.le

/-- The exact weight has `(p + e)/om` with `|p - om| <= e`, so it is at most `1 + 2 e/om`. -/
lemma plus_error {p om e q : ℝ} (om0 : 0 < om) (near : |p - om| ≤ e) (hq : e ≤ q * om) :
    (p + e) / om ≤ 1 + 2 * q := by
  rw [div_le_iff₀ om0]
  have := (abs_le.1 near).2
  linarith

/-- **The radial factor of a ring before the last** is at most `2e49`: volume without `t^2 <= 1`, times
`(p + e)/om`. -/
theorem radial_weight {L0 t p om e : ℝ} (L00 : 0 ≤ L0) (L2 : L0 ≤ 100) (t0 : 0 ≤ t) (t1 : t ≤ 1 - 1e-5)
    (om0 : 0 < om) (near : |p - om| ≤ e) (err : e ≤ 9e22 * om) :
    radialVol L0 t * ((p + e) / om) ≤ 2e49 := by
  have v : radialVol L0 t ≤ L0 ^ 3 * ((1 - t) ^ 4)⁻¹ := by
    unfold radialVol
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (by positivity))
    have : t ^ 2 ≤ 1 := pow_le_one₀ t0 (by linarith [show (0 : ℝ) < 1e-5 by norm_num])
    exact mul_le_of_le_one_right (pow_nonneg L00 3) this
  have v0 : 0 ≤ radialVol L0 t := by unfold radialVol; positivity
  have e0 : 0 ≤ e := (abs_nonneg _).trans near
  have w0 : 0 ≤ (p + e) / om := by
    have := (abs_le.1 near).1
    exact div_nonneg (by linarith) om0.le
  refine (mul_le_mul v (plus_error om0 near err) w0 (v0.trans v)).trans ?_
  exact ProjectedLoss.ring_weight L00 L2 (by linarith) (by norm_num) le_rfl

/-- **The radial factor of the last ring under (M)** is at most `2e75`; a node has `1 - t >= 1e-5/273^2`. -/
theorem radial_weight_last {L0 t p om e : ℝ} (L00 : 0 ≤ L0) (L2 : L0 ≤ 100) (t0 : 0 ≤ t)
    (t1 : t ≤ 1 - 1e-5 / 273 ^ 2) (om0 : 0 < om) (near : |p - om| ≤ e) (err : e ≤ 3e29 * om) :
    radialVol L0 t * ((p + e) / om) ≤ 2e75 := by
  have v : radialVol L0 t ≤ L0 ^ 3 * ((1 - t) ^ 4)⁻¹ := by
    unfold radialVol
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (by positivity))
    have : t ^ 2 ≤ 1 := pow_le_one₀ t0 (by linarith [show (0 : ℝ) < 1e-5 / 273 ^ 2 by positivity])
    exact mul_le_of_le_one_right (pow_nonneg L00 3) this
  have v0 : 0 ≤ radialVol L0 t := by unfold radialVol; positivity
  have e0 : 0 ≤ e := (abs_nonneg _).trans near
  have w0 : 0 ≤ (p + e) / om := by
    have := (abs_le.1 near).1
    exact div_nonneg (by linarith) om0.le
  refine (mul_le_mul v (plus_error om0 near err) w0 (v0.trans v)).trans ?_
  exact ProjectedLoss.last_ring_weight L00 L2 (by linarith) (by norm_num) le_rfl

/-! ## The angular weight -/

/-- `majorant / om <= Cn^2 Cp^2` for the angular weight. -/
lemma angular_maj_le {μ A B x Cn Cp : ℝ} {ky kv : ℕ} (ky2 : ky ≤ 2) (kv2 : kv ≤ 2) (Cn1 : 1 ≤ Cn) (Cp1 : 1 ≤ Cp)
    (nbase : ky ≠ 0 → 0 < 1 - x ∧ 0 < 1 - μ - A ∧ 1 - x ≤ Cn * (1 - μ - A))
    (pbase : 0 < 1 + x ∧ 0 < 1 + μ - A ∧ 1 + x ≤ Cp * (1 + μ - A)) :
    0 < angularOm ky kv x ∧ 0 ≤ angularMaj ky kv μ A B ∧
      angularMaj ky kv μ A B ≤ Cn ^ 2 * Cp ^ 2 * angularOm ky kv x := by
  have one : ∀ (x y C : ℝ) (k : ℕ), k ≤ 2 → 1 ≤ C → (k ≠ 0 → 0 < x ∧ 0 < y ∧ x ≤ C * y) →
      0 < x ^ k ∧ 0 < y ^ k ∧ x ^ k ≤ C ^ 2 * y ^ k := by
    intro x y C k kn C1 h
    rcases eq_or_ne k 0 with rfl | k0
    · simp only [pow_zero, mul_one]
      exact ⟨one_pos, one_pos, one_le_pow₀ C1⟩
    obtain ⟨x0, y0, le⟩ := h k0
    refine ⟨pow_pos x0 k, pow_pos y0 k, ?_⟩
    refine (pow_le_pow_left₀ x0.le le k).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ C1 kn) (pow_nonneg y0.le k)
  obtain ⟨x1, y1, h1⟩ := one (1 - x) (1 - μ - A) Cn ky ky2 Cn1 nbase
  obtain ⟨x2, y2, h2⟩ := one (1 + x) (1 + μ - A) Cp kv kv2 Cp1 (fun _ => pbase)
  have om : angularOm ky kv x = 1 / ((1 - x) ^ ky * (1 + x) ^ kv) := rfl
  have maj : angularMaj ky kv μ A B = 1 / ((1 - μ - A) ^ ky * (1 + μ - A) ^ kv) := by
    unfold angularMaj
    rw [div_div]
  refine ⟨om ▸ one_div_pos.2 (mul_pos x1 x2), maj ▸ (one_div_pos.2 (mul_pos y1 y2)).le, ?_⟩
  rw [om, maj, mul_one_div, div_le_div_iff₀ (mul_pos y1 y2) (mul_pos x1 x2), one_mul]
  have := mul_le_mul h1 h2 x2.le (mul_nonneg (by positivity) y1.le)
  refine this.trans (le_of_eq ?_)
  ring

/-- The common step: `1 + x` against `1 + mu - A`, and the bound of `e` by the ellipse. -/
private lemma angular_core {a b ρ x e Cn : ℝ} {ky kv n : ℕ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) (ky2 : ky ≤ 2)
    (kv2 : kv ≤ 2) (n8 : 8 ≤ n) (lo : 1199 / 1000 ≤ ρ) (hi : ρ ≤ 12001 / 10000) (hx : x ∈ Set.Icc a b)
    (Cn1 : 1 ≤ Cn)
    (nbase : ky ≠ 0 → 0 < 1 - x ∧ 0 < 1 - (a + b) / 2 - (b - a) / 2 * (ρ + 1 / ρ) / 2 ∧
      1 - x ≤ Cn * (1 - (a + b) / 2 - (b - a) / 2 * (ρ + 1 / ρ) / 2))
    (he : e ≤ 4 * angularMaj ky kv ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2)
      ((b - a) / 2 * (ρ - 1 / ρ) / 2) / (ρ ^ n * (ρ - 1)) * (1 + 1 / 10 ^ 10)) :
    e ≤ 477 / 100 * (Cn ^ 2 * (202 / 100) ^ 2) * angularOm ky kv x := by
  obtain ⟨A1, A2, -, -, -⟩ := axes lo hi
  set l := (b - a) / 2 with hl
  have l0 : 0 < l := by rw [hl]; linarith
  have l1 : l ≤ 1 / 2 := by rw [hl]; linarith
  have Al : l * (ρ + 1 / ρ) / 2 ≤ 101669 / 100000 * l := by
    have h2 := mul_le_mul_of_nonneg_left A2 l0.le
    have e : l * (ρ + 1 / ρ) / 2 = l * ((ρ + 1 / ρ) / 2) := by ring
    linarith
  have mu : (a + b) / 2 = a + l := by rw [hl]; ring
  have pb : 0 < 1 + x ∧ 0 < 1 + (a + b) / 2 - l * (ρ + 1 / ρ) / 2 ∧
      1 + x ≤ 202 / 100 * (1 + (a + b) / 2 - l * (ρ + 1 / ρ) / 2) := by
    have m : 991 / 1000 + a ≤ 1 + (a + b) / 2 - l * (ρ + 1 / ρ) / 2 := by rw [mu]; linarith
    refine ⟨by linarith [hx.1], by linarith, ?_⟩
    linarith [hx.2]
  obtain ⟨om0, M0, le⟩ := angular_maj_le (B := l * (ρ - 1 / ρ) / 2) ky2 kv2 Cn1
    (by norm_num : (1 : ℝ) ≤ 202 / 100) nbase pb
  refine (ellipse_factor lo hi n8 M0 he).trans ((mul_le_mul_of_nonneg_left le (by norm_num)).trans (le_of_eq ?_))
  ring

/-- `E = 1 - mu - A` of the page: with `rho = M / 2^52` it is `1 - b - (b - a)(M - 2^52)^2 / (2^54 M)`. -/
lemma end_gap (a b : ℝ) {M : ℝ} (M0 : M ≠ 0) :
    1 - (a + b) / 2 - (b - a) / 2 * (M / 2 ^ 52 + 1 / (M / 2 ^ 52)) / 2 =
      1 - b - (b - a) * (M - 2 ^ 52) ^ 2 / (2 ^ 54 * M) := by
  field_simp
  ring

private lemma two_342 : (2 : ℝ) ^ 342 ≤ 8962 / 1000 * (10 ^ 51) ^ 2 := by
  rw [show (2 : ℝ) ^ 342 = (2 ^ 171) ^ 2 by rw [← pow_mul]]
  norm_num

/-- **Under (M)**, a cell in `x` with `b < 1`: the breaks are whole numbers over `2^64`, `rho = M/2^52`, and the
ellipse is usable (`0 < 1 - mu - A`). Then `1 + 2 e/om <= 4e104`. -/
theorem angular_weight_M {a b x e : ℝ} {ky kv n : ℕ} (Ai Bi M : ℤ) (ha : a = Ai / 2 ^ 64) (hb : b = Bi / 2 ^ 64)
    (M0 : 0 < M) (M1 : M < 2 ^ 53) (lo : 1199 / 1000 ≤ (M : ℝ) / 2 ^ 52) (hi : (M : ℝ) / 2 ^ 52 ≤ 12001 / 10000)
    (a0 : 0 ≤ a) (ab : a < b) (b1 : b < 1) (ky2 : ky ≤ 2) (kv2 : kv ≤ 2) (n8 : 8 ≤ n) (hx : x ∈ Set.Icc a b)
    (usable : 0 < 1 - (a + b) / 2 - (b - a) / 2 * ((M : ℝ) / 2 ^ 52 + 1 / ((M : ℝ) / 2 ^ 52)) / 2)
    (he : e ≤ 4 * angularMaj ky kv ((a + b) / 2) ((b - a) / 2 * ((M : ℝ) / 2 ^ 52 + 1 / ((M : ℝ) / 2 ^ 52)) / 2)
      ((b - a) / 2 * ((M : ℝ) / 2 ^ 52 - 1 / ((M : ℝ) / 2 ^ 52)) / 2)
      / (((M : ℝ) / 2 ^ 52) ^ n * ((M : ℝ) / 2 ^ 52 - 1)) * (1 + 1 / 10 ^ 10)) :
    ∃ q, e ≤ q * angularOm ky kv x ∧ 1 + 2 * q ≤ 4e104 := by
  have Mr : (M : ℝ) ≠ 0 := by exact_mod_cast M0.ne'
  have E : (2 : ℝ) ^ (-171 : ℤ) ≤
      1 - (a + b) / 2 - (b - a) / 2 * ((M : ℝ) / 2 ^ 52 + 1 / ((M : ℝ) / 2 ^ 52)) / 2 := by
    rw [end_gap a b Mr] at usable ⊢
    rw [ha, hb] at usable ⊢
    exact ProjectedLoss.binary_gap Ai Bi M M0 M1 usable
  have big : (1 : ℝ) ≤ 2 ^ 171 := one_le_pow₀ one_le_two
  refine ⟨_, angular_core a0 ab b1.le ky2 kv2 n8 lo hi hx big (fun _ => ?_) he, ?_⟩
  · refine ⟨by linarith [hx.2], usable, ?_⟩
    have h := mul_le_mul_of_nonneg_left E (show (0 : ℝ) ≤ 2 ^ 171 by positivity)
    have one : (2 : ℝ) ^ 171 * 2 ^ (-171 : ℤ) = 1 := by
      rw [zpow_neg]; exact mul_inv_cancel₀ (by positivity)
    rw [one] at h
    linarith [hx.1]
  · have e : ((2 : ℝ) ^ 171) ^ 2 = 2 ^ 342 := by rw [← pow_mul]
    rw [e]
    have h := two_342
    have t : (4e104 : ℝ) = 400 * (10 ^ 51) ^ 2 := by
      have : (4e104 : ℝ) = 4 * 10 ^ 104 := by norm_num
      rw [this, show (10 : ℝ) ^ 104 = (10 ^ 51) ^ 2 * 100 by
        rw [← pow_mul, show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_add]]
      ring
    rw [t]
    have one : (1 : ℝ) ≤ (10 ^ 51) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    generalize (2 : ℝ) ^ 342 = X at h ⊢
    generalize ((10 : ℝ) ^ 51) ^ 2 = Y at h one ⊢
    linarith

/-- **Under (M')**, `b < 1` and the half length at most 4 times `1 - b`: `1 + 2 e/om <= 4e3`. -/
theorem angular_weight_M' {a b ρ x e : ℝ} {ky kv n : ℕ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b < 1)
    (far : (b - a) / 2 ≤ 4 * (1 - b)) (ky2 : ky ≤ 2) (kv2 : kv ≤ 2) (n8 : 8 ≤ n) (lo : 1199 / 1000 ≤ ρ)
    (hi : ρ ≤ 12001 / 10000) (hx : x ∈ Set.Icc a b)
    (he : e ≤ 4 * angularMaj ky kv ((a + b) / 2) ((b - a) / 2 * (ρ + 1 / ρ) / 2)
      ((b - a) / 2 * (ρ - 1 / ρ) / 2) / (ρ ^ n * (ρ - 1)) * (1 + 1 / 10 ^ 10)) :
    ∃ q, e ≤ q * angularOm ky kv x ∧ 1 + 2 * q ≤ 4e3 := by
  obtain ⟨-, A2, -, -, -⟩ := axes lo hi
  refine ⟨_, angular_core a0 ab b1.le ky2 kv2 n8 lo hi hx (by norm_num : (1 : ℝ) ≤ 968 / 100) (fun _ => ?_) he,
    by norm_num⟩
  have l0 : 0 < (b - a) / 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left A2 l0.le
  have e : (b - a) / 2 * (ρ + 1 / ρ) / 2 = (b - a) / 2 * ((ρ + 1 / ρ) / 2) := by ring
  have E : 93 / 100 * (1 - b) ≤ 1 - (a + b) / 2 - (b - a) / 2 * (ρ + 1 / ρ) / 2 := by linarith
  refine ⟨by linarith [hx.2], by linarith, ?_⟩
  linarith [hx.1]

/-- **A cell that ends at 1** has `ky = 0`: `1 + 2 e/om < 40`. -/
theorem angular_weight_end {a ρ x e : ℝ} {kv n : ℕ} (a0 : 0 ≤ a) (a1 : a < 1) (kv2 : kv ≤ 2) (n8 : 8 ≤ n)
    (lo : 1199 / 1000 ≤ ρ) (hi : ρ ≤ 12001 / 10000) (hx : x ∈ Set.Icc a 1)
    (he : e ≤ 4 * angularMaj 0 kv ((a + 1) / 2) ((1 - a) / 2 * (ρ + 1 / ρ) / 2)
      ((1 - a) / 2 * (ρ - 1 / ρ) / 2) / (ρ ^ n * (ρ - 1)) * (1 + 1 / 10 ^ 10)) :
    ∃ q, e ≤ q * angularOm 0 kv x ∧ 1 + 2 * q < 40 := by
  refine ⟨_, angular_core a0 a1 le_rfl (Nat.zero_le _) kv2 n8 lo hi hx le_rfl (fun h => absurd rfl h) he,
    by norm_num⟩

/-! ## Item 3: the products lost inside `A` -/

/-- Entries of `A` that are wrong by at most `1e-200` (lost products) change `A y` by less than
`2e-15 |y|`, which `1e-12 size |C| |y|` pays if `size >= 1/300` and `|C| >= 1`. -/
theorem lost_in_A {p n : ℕ} (p363 : p ≤ 363) (n121 : n ≤ 121) (D : Fin p → Fin n → ℂ) (y : Fin n → ℂ)
    (small : ∀ i j, ‖D i j‖ ≤ 1e-200) {size normC : ℝ} (s : 1 / 300 ≤ size) (c : 1 ≤ normC) :
    √(∑ i, ‖∑ j, D i j * y j‖ ^ 2) ≤ 1 / 10 ^ 12 * size * normC * √(∑ j, ‖y j‖ ^ 2) / 1000 := by
  set Y := √(∑ j, ‖y j‖ ^ 2) with hY
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  have one : ∀ j, ‖y j‖ ≤ Y := fun j => by
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have row : ∀ i, ‖∑ j, D i j * y j‖ ≤ 121 * (1e-200 * Y) := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    have h : ∀ j ∈ Finset.univ, ‖D i j * y j‖ ≤ 1e-200 * Y := fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (small i j) (one j) (norm_nonneg _) (by norm_num)
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast n121) (mul_nonneg (by norm_num) Y0)
  have all : ∑ i, ‖∑ j, D i j * y j‖ ^ 2 ≤ (20 * (121 * (1e-200 * Y))) ^ 2 := by
    have h : ∀ i ∈ Finset.univ, ‖∑ j, D i j * y j‖ ^ 2 ≤ (121 * (1e-200 * Y)) ^ 2 := fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (row i) 2
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow 20]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (p : ℝ) ≤ 363 := by exact_mod_cast p363
    linarith
  have lhs : √(∑ i, ‖∑ j, D i j * y j‖ ^ 2) ≤ 20 * (121 * (1e-200 * Y)) := by
    refine (Real.sqrt_le_sqrt all).trans (le_of_eq ?_)
    exact Real.sqrt_sq (by positivity)
  refine lhs.trans ?_
  have sc : 1 / 300 ≤ size * normC := by
    have := mul_le_mul s c zero_le_one (le_trans (by norm_num) s)
    linarith
  have k : 20 * (121 * (1e-200 : ℝ)) ≤ 1 / 10 ^ 12 * (1 / 300) / 1000 := by norm_num
  have h1 := mul_le_mul_of_nonneg_right k Y0
  have h2 := mul_le_mul_of_nonneg_right sc (show (0 : ℝ) ≤ 1 / 10 ^ 12 * Y / 1000 by positivity)
  linarith

/-- `C_rho = 2/(rho1 - rho0) (D Gamma)` has the entry 1 in the corner: `D` has `D_00 = 0`, `D_01 = sqrt 3`, and
`Gamma` is tridiagonal with `Gamma_10 = (rho1 - rho0)/2 / sqrt 3`. -/
theorem entry_one {m : ℕ} (D G : ℕ → ℕ → ℝ) {r0 r1 : ℝ} (r : r0 < r1) (m2 : 2 ≤ m) (D00 : D 0 0 = 0)
    (D01 : D 0 1 = √3) (G10 : G 1 0 = (r1 - r0) / 2 * (1 / √3)) (far : ∀ k, 2 ≤ k → G k 0 = 0) :
    2 / (r1 - r0) * ∑ k ∈ Finset.range m, D 0 k * G k 0 = 1 := by
  have s : ∑ k ∈ Finset.range m, D 0 k * G k 0 = D 0 1 * G 1 0 := by
    refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by omega)) fun k _ k1 => ?_
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 0 := by omega
      rw [this, D00, zero_mul]
    · rw [far k h, mul_zero]
  have q : √3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have d : r1 - r0 ≠ 0 := (sub_pos.2 r).ne'
  rw [s, D01, G10]
  field_simp

/-- `size >= 1/300`: a row `v` of `L` has length at most `size`, the form of `Gamma` is at most `r1` times the square
of the length (`Gamma` is the Gram matrix for the weight `rho <= r1`), and `(L Gamma L^T)_00 >= 1 - defect`. -/
theorem size_low {size r1 len form defect : ℝ} (size0 : 0 ≤ size) (r1' : r1 ≤ 6e4) (len0 : 0 ≤ len)
    (row : len ≤ size) (gram : form ≤ r1 * len ^ 2) (near : 1 - defect ≤ form) (small : defect ≤ 1e-6) :
    1 / 300 ≤ size := by
  by_contra h
  have h1 : len ≤ 1 / 300 := row.trans (le_of_lt (not_le.1 h))
  have h2 := pow_le_pow_left₀ len0 h1 2
  have h3 : r1 * len ^ 2 ≤ 6e4 * (1 / 300) ^ 2 := mul_le_mul r1' h2 (sq_nonneg _) (by norm_num)
  have n : (6e4 : ℝ) * (1 / 300) ^ 2 < 1 - 1e-6 := by norm_num
  linarith

/-! ## A numerical instance -/

/-- The cell `[0.25, 0.5]` in `t` with `L0 = r_c = 50` meets the hypotheses of `radial_error`, with the bound of the
ellipse 1.2 itself as `e`. -/
example : (4 * radialMaj 50 50 2 6 6 ((1 / 4 + 1 / 2) / 2) ((1 / 2 - 1 / 4) / 2 * (6 / 5 + 1 / (6 / 5)) / 2)
    ((1 / 2 - 1 / 4) / 2 * (6 / 5 - 1 / (6 / 5)) / 2) / ((6 / 5) ^ 8 * (6 / 5 - 1)) * (1 + 1 / 10 ^ 10))
      ≤ 9e22 * radialOm 50 50 2 6 6 (3 / 8) :=
  radial_error (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := 1 / 4) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num) ⟨by norm_num, by norm_num⟩ le_rfl

end ProjWeight

#print axioms ProjWeight.radial_error
#print axioms ProjWeight.radial_error_last
#print axioms ProjWeight.radial_weight
#print axioms ProjWeight.radial_weight_last
#print axioms ProjWeight.angular_weight_M
#print axioms ProjWeight.angular_weight_M'
#print axioms ProjWeight.angular_weight_end
#print axioms ProjWeight.lost_in_A
#print axioms ProjWeight.entry_one
#print axioms ProjWeight.size_low
