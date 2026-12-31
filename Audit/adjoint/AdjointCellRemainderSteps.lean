import Audit.adjoint.AdjointCellRemainder
import Audit.adjoint.AdjointCellAnalysisProof

/-!
The steps of the proof of `cell_bounds.remainder_rounding.contract` (statement in `AdjointCellRemainder.lean`).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra

/-! ### Proof -/

namespace cell_bounds

/-- Minkowski for a weighted sum of squares of norms. -/
lemma mink_norm {ι : Type} [Fintype ι] (w : ι → ℝ) (a b c : ι → ℂ) (w0 : ∀ i, 0 ≤ w i)
    (h : ∀ i, ‖c i‖ ≤ ‖a i‖ + ‖b i‖) :
    Real.sqrt (∑ i, w i * ‖c i‖ ^ 2) ≤
      Real.sqrt (∑ i, w i * ‖a i‖ ^ 2) + Real.sqrt (∑ i, w i * ‖b i‖ ^ 2) := by
  set S := ∑ i, w i * ‖a i‖ ^ 2 with hS
  set T := ∑ i, w i * ‖b i‖ ^ 2 with hT
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
  have T0 : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (sq_nonneg _)
  have cs : ∑ i, w i * (‖a i‖ * ‖b i‖) ≤ Real.sqrt S * Real.sqrt T := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ (r := fun i => w i * (‖a i‖ * ‖b i‖))
      (f := fun i => w i * ‖a i‖ ^ 2) (g := fun i => w i * ‖b i‖ ^ 2)
      (fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (fun i _ => mul_nonneg (w0 i) (sq_nonneg _)) (fun i _ => by ring)
    rw [← Real.sqrt_mul S0]
    exact Real.le_sqrt_of_sq_le h
  refine (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 ?_
  have e : (Real.sqrt S + Real.sqrt T) ^ 2 =
      Real.sqrt S ^ 2 + 2 * (Real.sqrt S * Real.sqrt T) + Real.sqrt T ^ 2 := by ring
  rw [e, Real.sq_sqrt S0, Real.sq_sqrt T0]
  have step : ∑ i, w i * ‖c i‖ ^ 2 ≤ S + 2 * ∑ i, w i * (‖a i‖ * ‖b i‖) + T := by
    rw [hS, hT, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (w0 i)
    refine this.trans (le_of_eq (by ring))
  linarith

/-- One call of `add` at one row, when the result is finite. -/
lemma add_step (M : ArithModel) {s t : ComplexF × Float64Val} {a : Option (ComplexF × Float64Val)} {ex : ℂ}
    (en : cell_bounds.Encl ex a) (sn : NonNegOrInf s.2) (ht : t ∈ cell_bounds.add M s a) :
    NonNegOrInf t.2 ∧ (t.1.IsFin → t.2.IsFin → s.1.IsFin ∧ s.2.IsFin ∧
      ∃ (m : ℂ) (rr : ℝ), ‖t.1.val - (s.1.val + m)‖ ≤ u * ‖s.1.val + m‖ ∧ 0 ≤ rr ∧ ‖ex - m‖ ≤ rr ∧
        (1 - u) * s.2.val + (1 - u) ^ 2 * rr + 6 * u * ‖m‖ - 10 * etaMin ≤ t.2.val) := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  rcases a with _ | ⟨mm, rad⟩
  · have e := Prog.mem_pure.1 ht
    subst e
    refine ⟨sn, fun f1 f2 => ⟨f1, f2, 0, 0, ?_, le_rfl, ?_, ?_⟩⟩
    · rw [add_zero, sub_self, norm_zero]; exact mul_nonneg un (norm_nonneg _)
    · have : ex = 0 := en
      rw [this, sub_self, norm_zero]
    · have s0 : 0 ≤ t.2.val := sn.2 f2
      have := mul_le_of_le_one_left s0 c1
      rw [norm_zero]; linarith
  · unfold cell_bounds.add at ht
    obtain ⟨md, hmd, ht⟩ := Prog.mem_bind.1 ht
    have e := Prog.mem_pure.1 ht
    subst e
    dsimp only
    have u8 : (lit M (8 * u)).IsFin ∧ (lit M (8 * u)).val = 8 * u := by
      have h8 : (8 : ℝ) * u = (2 : ℝ) ^ (-50 : ℤ) := by
        unfold u
        norm_num [zpow_neg]
      have f : IsFloat64Unbounded (8 * u) := by
        rw [h8]; exact ⟨1, -50, by norm_num, by norm_num, by norm_num⟩
      have le : |8 * u| ≤ omegaMax := by
        rw [abs_of_nonneg (by positivity)]
        have : (2 : ℝ) ^ (1 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
        rw [zpow_one] at this
        linarith
      obtain ⟨g1, g2⟩ := lit_val M le
      exact ⟨g1, g2.trans (rn_of_unbounded M f)⟩
    have nlit : NonNegOrInf (lit M (8 * u)) := nonNegOrInf_of_fin u8.1 (by rw [u8.2]; positivity)
    have mdn : NonNegOrInf md := hmd.1
    have p1 := nonNegOrInf_mul_rn M nlit mdn
    have p2 := nonNegOrInf_add_rn M en.1 p1
    refine ⟨nonNegOrInf_add_rn M sn p2, fun f1 f2 => ?_⟩
    obtain ⟨sf2, q2⟩ := add_rn_isFin_args M f2
    obtain ⟨radf, q3⟩ := add_rn_isFin_args M q2
    obtain ⟨-, mdf⟩ := mul_rn_isFin_args M q3
    obtain ⟨sf1, mf, err⟩ := cell_bounds.cadd_err M f1
    obtain ⟨-, md0, big, -⟩ := cell_bounds.modulus_facts hmd mdf
    have s0 : 0 ≤ s.2.val := sn.2 sf2
    have r0 : 0 ≤ rad.val := en.1.2 radf
    refine ⟨sf1, sf2, mm.val, rad.val, err, r0, en.2 mf radf, ?_⟩
    have l1 : (1 - u) * (8 * u * md.val) - etaMin ≤ (M.mul_rn (lit M (8 * u)) md).val := by
      have v := mul_rn_val M q3
      have h := rn_ge M (mul_nonneg (show 0 ≤ (lit M (8 * u)).val by rw [u8.2]; positivity) md0)
      rw [← v, u8.2] at h
      linarith
    have m0 : 0 ≤ (M.mul_rn (lit M (8 * u)) md).val := p1.2 q3
    have l2 := one_sub_mul_le_add_rn M q2 (add_nonneg r0 m0)
    have a0 : 0 ≤ (M.add_rn rad (M.mul_rn (lit M (8 * u)) md)).val := p2.2 q2
    have l3 := one_sub_mul_le_add_rn M f2 (add_nonneg s0 a0)
    have A := mul_le_mul_of_nonneg_left l1 (show 0 ≤ (1 - u) ^ 2 by positivity)
    have B := mul_le_mul_of_nonneg_left l2 c0
    have F : 6 * u * ‖mm.val‖ ≤ (1 - u) ^ 3 * (8 * u * md.val) + 19 * u * etaMin := by
      have p3 : (99 : ℝ) / 100 ≤ (1 - u) ^ 3 := by
        have h := bernoulli_one_sub_u 3
        have : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [this] at h
        linarith
      have h1 := mul_le_mul_of_nonneg_left big (show 0 ≤ 6 * u by positivity)
      have h2 := mul_le_mul_of_nonneg_right p3 (show 0 ≤ 8 * u * md.val by positivity)
      have h3 : 6 * u * (1 + 6 * u) ≤ 99 / 100 * (8 * u) := by
        have := mul_le_mul_of_nonneg_left uu un
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 md0
      have h5 : 6 * u * (3 * etaMin) ≤ 19 * u * etaMin := by
        have := mul_nonneg un eta
        linarith
      linarith
    have G : 19 * u * etaMin ≤ etaMin := by
      have : 19 * u ≤ 1 := by linarith
      exact mul_le_of_le_one_left eta this
    have H : (1 - u) ^ 2 * etaMin ≤ etaMin := mul_le_of_le_one_left eta (pow_le_one₀ c0 c1)
    have I : (1 - u) ^ 2 * ((1 - u) * (8 * u * md.val) - etaMin) =
        (1 - u) ^ 3 * (8 * u * md.val) - (1 - u) ^ 2 * etaMin := by ring
    have J : (1 - u) * ((1 - u) * (rad.val + (M.mul_rn (lit M (8 * u)) md).val)) =
        (1 - u) ^ 2 * rad.val + (1 - u) ^ 2 * (M.mul_rn (lit M (8 * u)) md).val := by ring
    linarith

/-- The arithmetic of the three radii. -/
lemma radius_three {v η r1 r2 r3 M1 M2 M3 S1 S2 S3 : ℝ} (un : 0 ≤ v) (uu : v ≤ 1 / 10 ^ 15) (eta : 0 ≤ η)
    (p1 : 0 ≤ r1) (p2 : 0 ≤ r2) (p3 : 0 ≤ r3) (z1 : 0 ≤ M1) (z2 : 0 ≤ M2) (z3 : 0 ≤ M3) (s30 : 0 ≤ S3)
    (R1 : (1 - v) ^ 2 * r1 + 6 * v * M1 - 10 * η ≤ S1)
    (l2 : (1 - v) * S1 + (1 - v) ^ 2 * r2 + 6 * v * M2 - 10 * η ≤ S2)
    (l3 : (1 - v) * S2 + (1 - v) ^ 2 * r3 + 6 * v * M3 - 10 * η ≤ S3) :
    r1 + r2 + r3 + 4 * v * (M1 + M2 + M3) ≤ (1 + 8 * v) * S3 + 1000 * η := by
  have v1 : v ≤ 1 / 100 := uu.trans (by norm_num)
  have c0 : 0 ≤ 1 - v := by linarith
  have c1 : 1 - v ≤ 1 := by linarith
  have bern : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → y - n * v * y ≤ (1 - v) ^ n * y := by
    intro n y y0
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -v by linarith) n
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at h
    have := mul_le_mul_of_nonneg_right h y0
    linarith
  -- the three lower bounds of the radii, put into one another
  have R2 : (1 - v) * ((1 - v) ^ 2 * r1 + 6 * v * M1 - 10 * η) + (1 - v) ^ 2 * r2 + 6 * v * M2 -
      10 * η ≤ S2 := by
    have := mul_le_mul_of_nonneg_left R1 c0
    linarith only [this, l2]
  have R3 : (1 - v) * ((1 - v) * ((1 - v) ^ 2 * r1 + 6 * v * M1 - 10 * η) + (1 - v) ^ 2 * r2 + 6 * v * M2 -
      10 * η) + (1 - v) ^ 2 * r3 + 6 * v * M3 - 10 * η ≤ S3 := by
    have := mul_le_mul_of_nonneg_left R2 c0
    linarith only [this, l3]
  have c2 : ∀ y : ℝ, 0 ≤ y → (1 - v) ^ 4 * y ≤ (1 - v) ^ 3 * y ∧ (1 - v) ^ 4 * y ≤ (1 - v) ^ 2 * y := by
    intro y y0
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0 c1 (by norm_num)) y0,
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one c0 c1 (by norm_num)) y0⟩
  have m1b : (1 - v) ^ 2 * (6 * v * M1) ≥ 5 * v * M1 := by
    have h := bern 2 (6 * v * M1) (by positivity)
    have k : 5 * v * M1 ≤ 6 * v * M1 - (2 : ℕ) * v * (6 * v * M1) := by
      have e : 6 * v * M1 - (2 : ℕ) * v * (6 * v * M1) - 5 * v * M1 = v * M1 * (1 - 12 * v) := by push_cast; ring
      have := mul_nonneg (mul_nonneg un z1) (show 0 ≤ 1 - 12 * v by linarith)
      linarith
    exact k.trans h
  have m2b : (1 - v) * (6 * v * M2) ≥ 5 * v * M2 := by
    have e : (1 - v) * (6 * v * M2) - 5 * v * M2 = v * M2 * (1 - 6 * v) := by ring
    have := mul_nonneg (mul_nonneg un z2) (show 0 ≤ 1 - 6 * v by linarith)
    linarith
  have h30 : (1 - v) * η ≤ η := mul_le_of_le_one_left eta c1
  have h31 : (1 - v) ^ 2 * η ≤ η := mul_le_of_le_one_left eta (pow_le_one₀ c0 c1)
  have h32 : 5 * v * M3 ≤ 6 * v * M3 := by
    have := mul_nonneg un z3; linarith
  have low : (1 - v) ^ 4 * (r1 + r2 + r3) + 5 * v * (M1 + M2 + M3) - 40 * η ≤ S3 := by
    have a := (c2 r2 p2).1
    have b := (c2 r3 p3).2
    have E : (1 - v) * ((1 - v) * ((1 - v) ^ 2 * r1 + 6 * v * M1 - 10 * η) + (1 - v) ^ 2 * r2 + 6 * v * M2 -
        10 * η) + (1 - v) ^ 2 * r3 + 6 * v * M3 - 10 * η =
        (1 - v) ^ 4 * r1 + (1 - v) ^ 2 * (6 * v * M1) - 10 * ((1 - v) ^ 2 * η) + (1 - v) ^ 3 * r2 +
          (1 - v) * (6 * v * M2) - 10 * ((1 - v) * η) + (1 - v) ^ 2 * r3 + 6 * v * M3 - 10 * η := by ring
    have R3' : (1 - v) * ((1 - v) * ((1 - v) ^ 2 * r1 + 6 * v * M1 - 10 * η) + (1 - v) ^ 2 * r2 + 6 * v * M2 -
        10 * η) + (1 - v) ^ 2 * r3 + 6 * v * M3 - 10 * η ≤ S3 := by
      refine le_trans (le_of_eq ?_) R3
      ring
    rw [E] at R3'
    linarith
  have big : (1 + 8 * v) * ((1 - v) ^ 4 * (r1 + r2 + r3)) ≥ r1 + r2 + r3 := by
    have h := bern 4 (r1 + r2 + r3) (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 8 * v by positivity)
    have k : r1 + r2 + r3 ≤ (1 + 8 * v) * (r1 + r2 + r3 - (4 : ℕ) * v * (r1 + r2 + r3)) := by
      have e : (1 + 8 * v) * (r1 + r2 + r3 - (4 : ℕ) * v * (r1 + r2 + r3)) - (r1 + r2 + r3) =
          (r1 + r2 + r3) * (4 * v) * (1 - 8 * v) := by push_cast; ring
      have := mul_nonneg (mul_nonneg (show 0 ≤ r1 + r2 + r3 by positivity) (show 0 ≤ 4 * v by positivity))
        (show 0 ≤ 1 - 8 * v by linarith)
      linarith
    exact k.trans h'
  have m5 : 4 * v * (M1 + M2 + M3) ≤ (1 + 8 * v) * (5 * v * (M1 + M2 + M3)) := by
    have h0 : 0 ≤ v * (M1 + M2 + M3) := mul_nonneg un (by positivity)
    have := mul_nonneg h0 un
    nlinarith
  have fin := mul_le_mul_of_nonneg_left low (show 0 ≤ 1 + 8 * v by positivity)
  have e40 : (1 + 8 * v) * (40 * η) ≤ 1000 * η := by
    have := mul_le_mul_of_nonneg_right (show 1 + 8 * v ≤ 2 by linarith) (show 0 ≤ 40 * η by positivity)
    linarith
  linarith

/-- The three calls of `add`: the sum of the exact parts is enclosed, up to a part that is `4 u` of the first mode. -/
lemma add_three (M : ArithModel) {G0 : ComplexF} {s1 s2 s3 : ComplexF × Float64Val}
    {a1 a2 a3 : Option (ComplexF × Float64Val)} {x1 x2 x3 : ℂ} (h1 : cell_bounds.Encl x1 a1)
    (h2 : cell_bounds.Encl x2 a2) (h3 : cell_bounds.Encl x3 a3) (t1 : s1 ∈ cell_bounds.add M (G0, float64Zero) a1)
    (t2 : s2 ∈ cell_bounds.add M s1 a2) (t3 : s3 ∈ cell_bounds.add M s2 a3) :
    NonNegOrInf s3.2 ∧ (s3.1.IsFin → s3.2.IsFin → G0.IsFin ∧
      ∃ d : ℂ, ‖d‖ ≤ 4 * u * ‖G0.val‖ ∧
        ‖(G0.val + x1 + x2 + x3 + d) - s3.1.val‖ ≤ (1 + 8 * u) * s3.2.val + 1000 * etaMin) := by
  have un := u_nonneg
  have uu : u ≤ 1 / 10 ^ 15 := u_le
  have eta := etaMin_nonneg
  have c0 := one_sub_u_nonneg
  have c1 := one_sub_u_le_one
  obtain ⟨n1, f1⟩ := add_step M h1 (s := (G0, float64Zero)) nonNegOrInf_zero t1
  obtain ⟨n2, f2⟩ := add_step M h2 n1 t2
  obtain ⟨n3, f3⟩ := add_step M h3 n2 t3
  refine ⟨n3, fun g1 g2 => ?_⟩
  obtain ⟨k1, k2, m3, r3, e3, p3, q3, l3⟩ := f3 g1 g2
  obtain ⟨j1, j2, m2, r2, e2, p2, q2, l2⟩ := f2 k1 k2
  obtain ⟨i1, -, m1, r1, e1, p1, q1, l1⟩ := f1 j1 j2
  dsimp only at i1 e1 l1
  refine ⟨i1, ?_⟩
  rw [val_float64Zero, mul_zero, zero_add] at l1
  set g := G0.val with hg
  set v1 := s1.1.val with hv1
  set v2 := s2.1.val with hv2
  set v3 := s3.1.val with hv3
  set M1 := ‖m1‖ with hM1
  set M2 := ‖m2‖ with hM2
  set M3 := ‖m3‖ with hM3
  have z1 : 0 ≤ M1 := norm_nonneg _
  have z2 : 0 ≤ M2 := norm_nonneg _
  have z3 : 0 ≤ M3 := norm_nonneg _
  have g0 : 0 ≤ ‖g‖ := norm_nonneg _
  -- sizes of the partial sums
  have size : ∀ (a b m : ℂ) (B : ℝ), ‖a‖ ≤ B → ‖b - (a + m)‖ ≤ u * ‖a + m‖ → ‖b‖ ≤ (1 + u) * (B + ‖m‖) := by
    intro a b m B ha hb
    have h4 := norm_le_norm_add_norm_sub' b (a + m)
    have h5 : ‖a + m‖ ≤ B + ‖m‖ := (norm_add_le _ _).trans (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 un
    linarith
  have S1 := size g v1 m1 ‖g‖ le_rfl e1
  have S2 := size v1 v2 m2 _ S1 e2
  have E1 : ‖v1 - (g + m1)‖ ≤ u * (‖g‖ + M1) := e1.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) un)
  have E2 : ‖v2 - (v1 + m2)‖ ≤ u * ((1 + u) * (‖g‖ + M1) + M2) :=
    e2.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) un)
  have E3 : ‖v3 - (v2 + m3)‖ ≤ u * ((1 + u) * ((1 + u) * (‖g‖ + M1) + M2) + M3) :=
    e3.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) un)
  set d0 : ℂ := v3 - (g + m1 + m2 + m3) with hd0
  have D : ‖d0‖ ≤ 4 * u * ‖g‖ + 4 * u * (M1 + M2 + M3) := by
    have e : d0 = (v1 - (g + m1)) + (v2 - (v1 + m2)) + (v3 - (v2 + m3)) := by rw [hd0]; ring
    rw [e]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add E1 E2) E3).trans ?_)
    have k : (1 + u) ^ 2 ≤ 1 + 3 * u := by
      have := mul_le_mul_of_nonneg_left (uu.trans (by norm_num : (1 : ℝ) / 10 ^ 15 ≤ 1)) un
      nlinarith
    have s : u * (‖g‖ + M1) + u * ((1 + u) * (‖g‖ + M1) + M2) +
        u * ((1 + u) * ((1 + u) * (‖g‖ + M1) + M2) + M3) ≤
          u * (1 + (1 + u) + (1 + u) ^ 2) * (‖g‖ + M1 + M2 + M3) := by
      have a2 : u * ((1 + u) * (‖g‖ + M1) + M2) ≤ u * ((1 + u) * (‖g‖ + M1 + M2 + M3)) := by
        refine mul_le_mul_of_nonneg_left ?_ un
        have := mul_nonneg un z2
        have := mul_nonneg un z3
        nlinarith
      have a3 : u * ((1 + u) * ((1 + u) * (‖g‖ + M1) + M2) + M3) ≤ u * ((1 + u) ^ 2 * (‖g‖ + M1 + M2 + M3)) := by
        refine mul_le_mul_of_nonneg_left ?_ un
        have h7 : (1 : ℝ) ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
        have h8 : 1 + u ≤ (1 + u) ^ 2 := by nlinarith
        have h9 := mul_le_mul_of_nonneg_right h8 z2
        have h10 := mul_le_mul_of_nonneg_right h7 z3
        nlinarith
      have a1 : u * (‖g‖ + M1) ≤ u * (‖g‖ + M1 + M2 + M3) := mul_le_mul_of_nonneg_left (by linarith) un
      linarith
    refine s.trans ?_
    have f4 : u * (1 + (1 + u) + (1 + u) ^ 2) ≤ 4 * u := by
      have : 1 + (1 + u) + (1 + u) ^ 2 ≤ 4 := by linarith
      have := mul_le_mul_of_nonneg_left this un
      linarith
    have := mul_le_mul_of_nonneg_right f4 (show 0 ≤ ‖g‖ + M1 + M2 + M3 by positivity)
    linarith
  -- the part that goes with the first mode
  have clip : ∃ d : ℂ, ‖d‖ ≤ 4 * u * ‖g‖ ∧ ‖d0 - d‖ ≤ 4 * u * (M1 + M2 + M3) := by
    have a0 : 0 ≤ 4 * u * ‖g‖ := by positivity
    have b0 : 0 ≤ 4 * u * (M1 + M2 + M3) := by positivity
    rcases le_or_gt ‖d0‖ (4 * u * ‖g‖) with c | c
    · exact ⟨d0, c, by rw [sub_self, norm_zero]; exact b0⟩
    have dp : 0 < ‖d0‖ := lt_of_le_of_lt a0 c
    set t := 4 * u * ‖g‖ / ‖d0‖ with ht
    have t0 : 0 ≤ t := div_nonneg a0 dp.le
    have t1 : t ≤ 1 := (div_le_one dp).2 c.le
    have td : t * ‖d0‖ = 4 * u * ‖g‖ := div_mul_cancel₀ _ dp.ne'
    refine ⟨(t : ℂ) * d0, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_of_nonneg t0, td]
    · have e : d0 - (t : ℂ) * d0 = ((1 - t : ℝ) : ℂ) * d0 := by push_cast; ring
      rw [e, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 t1), sub_mul, one_mul, td]
      linarith
  obtain ⟨d, d1, d2⟩ := clip
  refine ⟨d, d1, ?_⟩
  have e : g + x1 + x2 + x3 + d - v3 = (x1 - m1) + (x2 - m2) + (x3 - m3) - (d0 - d) := by rw [hd0]; ring
  rw [e]
  have T : ‖(x1 - m1) + (x2 - m2) + (x3 - m3) - (d0 - d)‖ ≤ r1 + r2 + r3 + 4 * u * (M1 + M2 + M3) :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add₃_le).trans (add_le_add (add_le_add q1 q2) q3)) d2)
  refine T.trans ?_
  -- the radius
  exact radius_three un uu eta p1 p2 p3 z1 z2 z3 (n3.2 g2) l1 l2 l3

/-- Exactly calculated, a component of `advection_pair` is at most `A_v(z) A_a(w) + A_v(w) A_a(z)`. -/
lemma advection_size {w z AW AZ : Fin 16 → ℝ} {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (wA : ∀ i, |w i| ≤ AW i)
    (zA : ∀ i, |z i| ≤ AZ i) (c : Fin 3) :
    |advection_exact w z q c| ≤ three AZ * all15 AW + three AW * all12 AZ := by
  have AW0 : ∀ i, 0 ≤ AW i := fun i => (abs_nonneg _).trans (wA i)
  have AZ0 : ∀ i, 0 ≤ AZ i := fun i => (abs_nonneg _).trans (zA i)
  have P : ∀ i j, 0 ≤ AZ i * AW j := fun i j => mul_nonneg (AZ0 i) (AW0 j)
  have Q : ∀ i j, 0 ≤ AW i * AZ j := fun i j => mul_nonneg (AW0 i) (AZ0 j)
  have zw : ∀ i j, |z i * w j| ≤ AZ i * AW j := fun i j => by
    rw [abs_mul]; exact mul_le_mul (zA i) (wA j) (abs_nonneg _) (AZ0 i)
  have wz : ∀ i j, |w i * z j| ≤ AW i * AZ j := fun i j => by
    rw [abs_mul]; exact mul_le_mul (wA i) (zA j) (abs_nonneg _) (AW0 i)
  have qq : ∀ x B : ℝ, |x| ≤ B → -B ≤ q * x ∧ q * x ≤ B := fun x B h => by
    have a : |q * x| ≤ B := by
      rw [abs_mul, abs_of_nonneg q0]
      exact (mul_le_of_le_one_left (abs_nonneg _) q1).trans h
    exact abs_le.1 a
  have two : ∀ a b c d : ℝ, |a| ≤ c → |b| ≤ d → |a - b| ≤ c + d := fun a b c d h1 h2 =>
    (abs_sub a b).trans (add_le_add h1 h2)
  have ab : ∀ {a B : ℝ}, |a| ≤ B → -B ≤ a ∧ a ≤ B := fun h => abs_le.1 h
  simp only [three, all15, all12, add_mul, mul_add]
  rw [abs_le]
  match c with
  | 0 =>
    have e : advection_exact w z q 0 = (z 0 * w 1 - q * (z 3 * w 2) + z 6 * w 9) -
        (w 0 * z 1 - q * (w 3 * z 2) + w 6 * z 9) - q * (w 13 * z 6 - w 14 * z 3) := rfl
    rw [e]
    have t1 := ab (zw 0 1)
    have t2 := qq _ _ (zw 3 2)
    have t3 := ab (zw 6 9)
    have t4 := ab (wz 0 1)
    have t5 := qq _ _ (wz 3 2)
    have t6 := ab (wz 6 9)
    have t7 := qq _ _ (two (w 13 * z 6) (w 14 * z 3) (AZ 6 * AW 13) (AZ 3 * AW 14)
      (by rw [mul_comm (w 13)]; exact zw 6 13) (by rw [mul_comm (w 14)]; exact zw 3 14))
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1,
      t7.2, P 0 0, P 0 1, P 0 2, P 0 3, P 0 4, P 0 5, P 0 6, P 0 7, P 0 8, P 0 9, P 0 10, P 0 11, P 0 12, P 0 13,
      P 0 14, P 3 0, P 3 1, P 3 2, P 3 3, P 3 4, P 3 5, P 3 6, P 3 7, P 3 8, P 3 9, P 3 10, P 3 11, P 3 12, P 3 13,
      P 3 14, P 6 0, P 6 1, P 6 2, P 6 3, P 6 4, P 6 5, P 6 6, P 6 7, P 6 8, P 6 9, P 6 10, P 6 11, P 6 12, P 6 13,
      P 6 14, Q 0 0, Q 0 1, Q 0 2, Q 0 3, Q 0 4, Q 0 5, Q 0 6, Q 0 7, Q 0 8, Q 0 9, Q 0 10, Q 0 11, Q 3 0, Q 3 1,
      Q 3 2, Q 3 3, Q 3 4, Q 3 5, Q 3 6, Q 3 7, Q 3 8, Q 3 9, Q 3 10, Q 3 11, Q 6 0, Q 6 1, Q 6 2, Q 6 3, Q 6 4,
      Q 6 5, Q 6 6, Q 6 7, Q 6 8, Q 6 9, Q 6 10, Q 6 11]
  | 1 =>
    have e : advection_exact w z q 1 = (z 0 * w 4 - q * (z 3 * w 5) + z 6 * w 10) -
        (w 0 * z 4 - q * (w 3 * z 5) + w 6 * z 10) + z 3 * w 0 - w 3 * z 0 - (w 14 * z 0 - w 12 * z 6) := rfl
    rw [e]
    have t1 := ab (zw 0 4)
    have t2 := qq _ _ (zw 3 5)
    have t3 := ab (zw 6 10)
    have t4 := ab (wz 0 4)
    have t5 := qq _ _ (wz 3 5)
    have t6 := ab (wz 6 10)
    have t7 := ab (zw 3 0)
    have t8 := ab (wz 3 0)
    have t9 := ab (two (w 14 * z 0) (w 12 * z 6) (AZ 0 * AW 14) (AZ 6 * AW 12)
      (by rw [mul_comm (w 14)]; exact zw 0 14) (by rw [mul_comm (w 12)]; exact zw 6 12))
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1,
      t7.2, t8.1, t8.2, t9.1, t9.2, P 0 0, P 0 1, P 0 2, P 0 3, P 0 4, P 0 5, P 0 6, P 0 7, P 0 8, P 0 9, P 0 10,
      P 0 11, P 0 12, P 0 13, P 0 14, P 3 0, P 3 1, P 3 2, P 3 3, P 3 4, P 3 5, P 3 6, P 3 7, P 3 8, P 3 9, P 3 10,
      P 3 11, P 3 12, P 3 13, P 3 14, P 6 0, P 6 1, P 6 2, P 6 3, P 6 4, P 6 5, P 6 6, P 6 7, P 6 8, P 6 9, P 6 10,
      P 6 11, P 6 12, P 6 13, P 6 14, Q 0 0, Q 0 1, Q 0 2, Q 0 3, Q 0 4, Q 0 5, Q 0 6, Q 0 7, Q 0 8, Q 0 9, Q 0 10,
      Q 0 11, Q 3 0, Q 3 1, Q 3 2, Q 3 3, Q 3 4, Q 3 5, Q 3 6, Q 3 7, Q 3 8, Q 3 9, Q 3 10, Q 3 11, Q 6 0, Q 6 1,
      Q 6 2, Q 6 3, Q 6 4, Q 6 5, Q 6 6, Q 6 7, Q 6 8, Q 6 9, Q 6 10, Q 6 11]
  | 2 =>
    have e : advection_exact w z q 2 = (z 0 * w 7 - q * (z 3 * w 8) + z 6 * w 11) -
        (w 0 * z 7 - q * (w 3 * z 8) + w 6 * z 11) + z 6 * w 0 - w 6 * z 0 - (w 12 * z 3 - w 13 * z 0) := rfl
    rw [e]
    have t1 := ab (zw 0 7)
    have t2 := qq _ _ (zw 3 8)
    have t3 := ab (zw 6 11)
    have t4 := ab (wz 0 7)
    have t5 := qq _ _ (wz 3 8)
    have t6 := ab (wz 6 11)
    have t7 := ab (zw 6 0)
    have t8 := ab (wz 6 0)
    have t9 := ab (two (w 12 * z 3) (w 13 * z 0) (AZ 3 * AW 12) (AZ 0 * AW 13)
      (by rw [mul_comm (w 12)]; exact zw 3 12) (by rw [mul_comm (w 13)]; exact zw 0 13))
    constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1,
      t7.2, t8.1, t8.2, t9.1, t9.2, P 0 0, P 0 1, P 0 2, P 0 3, P 0 4, P 0 5, P 0 6, P 0 7, P 0 8, P 0 9, P 0 10,
      P 0 11, P 0 12, P 0 13, P 0 14, P 3 0, P 3 1, P 3 2, P 3 3, P 3 4, P 3 5, P 3 6, P 3 7, P 3 8, P 3 9, P 3 10,
      P 3 11, P 3 12, P 3 13, P 3 14, P 6 0, P 6 1, P 6 2, P 6 3, P 6 4, P 6 5, P 6 6, P 6 7, P 6 8, P 6 9, P 6 10,
      P 6 11, P 6 12, P 6 13, P 6 14, Q 0 0, Q 0 1, Q 0 2, Q 0 3, Q 0 4, Q 0 5, Q 0 6, Q 0 7, Q 0 8, Q 0 9, Q 0 10,
      Q 0 11, Q 3 0, Q 3 1, Q 3 2, Q 3 3, Q 3 4, Q 3 5, Q 3 6, Q 3 7, Q 3 8, Q 3 9, Q 3 10, Q 3 11, Q 6 0, Q 6 1,
      Q 6 2, Q 6 3, Q 6 4, Q 6 5, Q 6 6, Q 6 7, Q 6 8, Q 6 9, Q 6 10, Q 6 11]

/-- If the column ROUNDING is finite, then all bounds and errors of the two syntheses are finite. -/
lemma rounding_fin (M : ArithModel) {N : ℕ} {A e : Fin 12 → Fin N → Float64Val} {Aw ew : Fin 15 → Fin N → Float64Val}
    {g : Float64Val} {wt : Fin N → Float64Val} (hA : ∀ s n, NonNegOrInf (A s n)) (he : ∀ s n, NonNegOrInf (e s n))
    (hAw : ∀ s n, NonNegOrInf (Aw s n)) (hew : ∀ s n, NonNegOrInf (ew s n)) (gn : NonNegOrInf g)
    (wn : ∀ n, NonNegOrInf (wt n)) {S : Float64Val} (hS : S ∈ cell_bounds.rounding M A e Aw ew g wt) (f : S.IsFin) :
    (∀ s n, (A s n).IsFin ∧ (e s n).IsFin) ∧ (∀ s n, (Aw s n).IsFin ∧ (ew s n).IsFin) ∧ (Nonempty (Fin N) → g.IsFin) := by
  unfold cell_bounds.rounding at hS
  obtain ⟨Av, hAv, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨Aa, hAa, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨ev, hev, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨ea, hea, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨Bv, hBv, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨Ba, hBa, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨dv, hdv, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨da, hda, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨s, hs, hS⟩ := Prog.mem_bind.1 hS
  have hS := Prog.mem_pure.1 hS
  subst hS
  have sAv := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hAv n) fun v => hA _ n
  have sAa := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hAa n) fun v => hA _ n
  have sev := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hev n) fun v => he _ n
  have sea := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hea n) fun v => he _ n
  have sBv := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hBv n) fun v => hAw _ n
  have sBa := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hBa n) fun v => hAw _ n
  have sdv := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hdv n) fun v => hew _ n
  have sda := fun n => Assume.torch.sum_lower M (Prog.mem_each.1 hda n) fun v => hew _ n
  have h12 : NonNegOrInf (lit M 12) := by
    have h := int_lit M (m := 12) (by norm_num)
    have h' : (lit M 12).IsFin ∧ (lit M 12).val = 12 := by simpa using h
    exact nonNegOrInf_of_fin h'.1 (by rw [h'.2]; norm_num)
  obtain ⟨-, sf⟩ := add_rn_isFin_args M f
  have low := Assume.torch.sum_lower M hs fun n => by
    refine nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M h12 ?_) (wn n)
    have AN := nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (sAv n).1 (sBa n).1)
      (nonNegOrInf_mul_rn M (sBv n).1 (sAa n).1)
    have H := nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
      (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M (sAv n).1 (sda n).1) (nonNegOrInf_mul_rn M (sev n).1 (sBa n).1))
      (nonNegOrInf_mul_rn M (sBv n).1 (sea n).1)) (nonNegOrInf_mul_rn M (sdv n).1 (sAa n).1))
      (nonNegOrInf_mul_rn M gn AN)
    exact nonNegOrInf_mul_rn M H H
  have terms := (low.2 sf).1
  have key : ∀ n, (Aa n).IsFin ∧ (ea n).IsFin ∧ (Ba n).IsFin ∧ (da n).IsFin ∧ g.IsFin := by
    intro n
    obtain ⟨mf, -⟩ := mul_rn_isFin_args M (terms n)
    obtain ⟨-, sq⟩ := mul_rn_isFin_args M mf
    obtain ⟨Hf, -⟩ := mul_rn_isFin_args M sq
    obtain ⟨f4, f5⟩ := add_rn_isFin_args M Hf
    obtain ⟨f3, p4⟩ := add_rn_isFin_args M f4
    obtain ⟨f2, p3⟩ := add_rn_isFin_args M f3
    obtain ⟨p1, p2⟩ := add_rn_isFin_args M f2
    exact ⟨(mul_rn_isFin_args M p4).2, (mul_rn_isFin_args M p3).2, (mul_rn_isFin_args M p2).2,
      (mul_rn_isFin_args M p1).2, (mul_rn_isFin_args M f5).1⟩
  refine ⟨fun s n => ⟨((sAa n).2 (key n).1).1 s, ((sea n).2 (key n).2.1).1 s⟩,
    fun s n => ⟨((sBa n).2 (key n).2.2.1).1 s, ((sda n).2 (key n).2.2.2.1).1 s⟩, fun ⟨n⟩ => (key n).2.2.2.2⟩

/-- If the number of `hardy` is finite, then all held modes and radii are finite. -/
lemma hardy_fin (M : ArithModel) {N K : ℕ} {x q : Fin N → Float64Val} {G : Fin 3 → Fin N → Fin K → ComplexF}
    {R : Fin 3 → Fin N → Fin K → Float64Val} {pot : Fin K → Bool} {P : Fin 3 → Fin N → Fin K → ComplexF}
    {Pr : Fin 3 → Fin N → Fin K → Float64Val} {hw : Fin 3 → Fin K → Float64Val} {weight : Fin N → Float64Val}
    {xe qe : Fin N → ℝ} (hx : ∀ n, (x n).IsFin ∧ |xe n| ≤ 1 ∧ |(x n).val - xe n| ≤ 2 * u * |xe n|)
    (hq : ∀ n, (q n).IsFin ∧ 0 ≤ qe n ∧ qe n ≤ 1 ∧ |(q n).val - qe n| ≤ 2 * u * qe n)
    (hR : ∀ i n k, NonNegOrInf (R i n k))
    (hPr : ∀ c n k, pot k = true → NonNegOrInf (Pr c n k))
    (hhw : ∀ c k, NonNegOrInf (hw c k)) (hwe : ∀ n, NonNegOrInf (weight n)) {S : Float64Val}
    (hS : S ∈ cell_bounds.hardy M x q G R pot P Pr hw weight) (f : S.IsFin) :
    ∀ i n k, (G i n k).IsFin ∧ (R i n k).IsFin := by
  unfold cell_bounds.hardy at hS
  obtain ⟨t, ht, hS⟩ := Prog.mem_bind.1 hS
  obtain ⟨cart, hcart, hS⟩ := Prog.mem_bind.1 hS
  have un := u_nonneg
  have eta := etaMin_nonneg
  have nn : ∀ n k c, NonNegOrInf (t n k c) := by
    intro n k c
    have h := key_bound M (xe := xe n) (qe := qe n) (g := fun i => (G i n k).val)
      (p := fun c => (P c n k).val) (h := fun _ => 0) (hx n).1 (hx n).2.1 (hx n).2.2 (hq n).2.1 (hq n).2.2.1
      (hq n).2.2.2 (fun i => ⟨hR i n k, fun _ rf => by
        have r0 : 0 ≤ (R i n k).val := (hR i n k).2 rf
        rw [sub_self, norm_zero]; positivity⟩)
      (fun c pk => ⟨hPr c n k pk, fun _ rf => by
        rw [sub_self, norm_zero]; exact (hPr c n k pk).2 rf⟩)
      (fun c => ⟨hhw c k, le_rfl, by norm_num, fun hf => by rw [mul_zero]; exact (hhw c k).2 hf⟩)
      (Prog.mem_each.1 (Prog.mem_each.1 ht n) k) c
    exact h.1
  have cs := fun c n => Assume.torch.sum_lower M (Prog.mem_each.1 (Prog.mem_each.1 hcart c) n)
    fun k => nn n k c
  have low := Assume.torch.sum_lower M hS fun n => by
    refine nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M ?_ (nonNegOrInf_add_rn M
      (cs 0 n).1 (cs 1 n).1)) (cs 2 n).1) (hwe n)
    refine nonNegOrInf_of_fin (hq n).1 ?_
    have a := abs_le.1 (hq n).2.2.2
    have b := mul_le_mul_of_nonneg_right (show 2 * u ≤ 1 by
      have : u ≤ 1 / 100 := u_le.trans (by norm_num)
      linarith) (hq n).2.1
    linarith [a.1]
  have terms := (low.2 f).1
  intro i n k
  obtain ⟨mf, -⟩ := mul_rn_isFin_args M (terms n)
  obtain ⟨-, c2⟩ := add_rn_isFin_args M mf
  have tf := ((cs 2 n).2 c2).1 k
  have hk := Prog.mem_each.1 (Prog.mem_each.1 ht n) k
  unfold cell_bounds.hardy_key at hk
  obtain ⟨sR, hsR, hk⟩ := Prog.mem_bind.1 hk
  obtain ⟨mu, hmu, hk⟩ := Prog.mem_bind.1 hk
  obtain ⟨sG, hsG, hk⟩ := Prog.mem_bind.1 hk
  obtain ⟨muP, hmuP, hk⟩ := Prog.mem_bind.1 hk
  obtain ⟨m, hm, hk⟩ := Prog.mem_bind.1 hk
  have hk := Prog.mem_pure.1 hk
  rw [hk] at tf
  dsimp only at tf
  obtain ⟨BB, -⟩ := mul_rn_isFin_args M tf
  obtain ⟨Bf, -⟩ := mul_rn_isFin_args M BB
  obtain ⟨-, Rcf⟩ := add_rn_isFin_args M Bf
  have Rsf : (M.add_rn sR (M.mul_rn (lit M (16 * u)) sG)).IsFin := by
    split_ifs at Rcf
    · exact (add_rn_isFin_args M Rcf).1
    · exact Rcf
  have h := (radius_low M (fun i => hR i n k) hsR (fun i => Prog.mem_each.1 hmu i) hsG Rsf).1 i
  exact ⟨h.2, h.1⟩

end cell_bounds

end adjoint.adjoint_defect
