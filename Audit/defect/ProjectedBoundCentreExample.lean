import Audit.defect.ProjectedBoundCentre

/-!
# The hypotheses of the three contracts of `ProjectedBoundCentre.lean` can be met together

`centreEntry.contract`: two zero balls, `n_samples = 1`. `centre_harmonics.entry_enclosed`: one row, one column and one term,
all balls 0. `upperW.contract`: the ball 1 and the number 1.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.balls (MiddleFits)
open arith.kernels.balls (ball_widen ball_widen_def BallType)
open arith.MatrixCallsLow (RowsFitLow LowEncloses)

namespace defect.projected.Bound

private noncomputable def zeroBall : RealBall := ⟨float64Zero, float64Zero, float64Zero⟩

private lemma zz (M : ArithModel) {a b : Float64Val} (a0 : a.IsFin ∧ a.val = 0) (b0 : b.IsFin ∧ b.val = 0) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = 0 := by
  have h : IsFloat64 (a.val + b.val) := by rw [a0.2, b0.2, add_zero, ← val_float64Zero]; exact isFloat64_val isFin_float64Zero
  rw [add_rn_of_exact M a0.1 b0.1 h]
  refine ⟨trivial, ?_⟩
  change a.val + b.val = 0
  rw [a0.2, b0.2, add_zero]

private lemma zero_entry (M : ArithModel) : ∃ (m : CF) (rads : Float64Val),
    _root_.Encloses zeroBall 0 ∧ (m, rads) ∈ centreEntry M 1 zeroBall zeroBall ∧ rads.IsFin := by
  have z : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨isFin_float64Zero, val_float64Zero⟩
  have za : float64Zero.abs.IsFin ∧ float64Zero.abs.val = 0 := by
    have h : float64Zero.abs.IsFin := by
      have := z.1
      revert this
      cases float64Zero <;> intro h <;> first | trivial | exact h.elim
    exact ⟨h, by rw [(abs_facts h).2, z.2, abs_zero]⟩
  have low : (lowRad M zeroBall).IsFin ∧ (lowRad M zeroBall).val = 0 := zz M za z
  have e := zz M low low
  have four := lit_four_u M
  have t : (M.mul_rn (lit M (4 * u)) float64Zero).IsFin ∧ (M.mul_rn (lit M (4 * u)) float64Zero).val = 0 := by
    have om : |(lit M (4 * u)).val * float64Zero.val| ≤ omegaMax := by
      rw [z.2, mul_zero, abs_zero]
      exact le_trans zero_le_two two_le_omegaMax
    rw [mul_rn_finite M four.1 z.1, z.2, mul_zero]
    have o : |(0 : ℝ)| ≤ omegaMax := by
      rw [abs_zero]
      exact le_trans zero_le_two two_le_omegaMax
    obtain ⟨f, v⟩ := lit_val M o
    exact ⟨f, v.trans (rn_of_unbounded M ⟨0, 0, by norm_num, by norm_num, by simp⟩)⟩
  have r := zz M z t
  refine ⟨(float64Zero, float64Zero), M.add_rn float64Zero (M.mul_rn (lit M (4 * u)) float64Zero), ?_, ?_, r.1⟩
  · have h := (BallOf.point_encloses (k := .real) float64Zero).1
    change _root_.Encloses zeroBall (float64Zero.val : ℂ).re at h
    rwa [Complex.ofReal_re, z.2] at h
  · unfold centreEntry
    simp only [Prog.mem_bind, Prog.mem_pure]
    refine ⟨(float64Zero, float64Zero), fun _ => ⟨z.1, z.1, ?_, ?_⟩, float64Zero, fun _ => ⟨e.1, le_of_eq z.2.symm, ?_⟩,
      float64Zero, fun _ => ⟨⟨z.1, z.1⟩, le_of_eq z.2.symm, ?_⟩, rfl⟩
    · have h : zeroBall.hi.val = 0 := z.2
      change |float64Zero.val - zeroBall.hi.val / (1 : ℕ)| ≤ 39 / 10 * u * |zeroBall.hi.val / (1 : ℕ)| + etaMin
      simp only [h, z.2, zero_div, sub_zero, abs_zero, mul_zero, zero_add]
      exact etaMin_nonneg
    · have h : zeroBall.hi.val = 0 := z.2
      change |float64Zero.val - zeroBall.hi.val / (1 : ℕ)| ≤ 39 / 10 * u * |zeroBall.hi.val / (1 : ℕ)| + etaMin
      simp only [h, z.2, zero_div, sub_zero, abs_zero, mul_zero, zero_add]
      exact etaMin_nonneg
    · change (1 - u) ^ 2 * ((M.add_rn (lowRad M zeroBall) (lowRad M zeroBall)).val / (1 : ℕ)) - etaMin ≤ float64Zero.val
      rw [e.2, z.2, zero_div, mul_zero, zero_sub]
      exact neg_nonpos.2 etaMin_nonneg
    · have c : cv (float64Zero, float64Zero) = 0 := Complex.ext z.2 z.2
      rw [c, norm_zero, mul_zero, zero_sub, z.2]
      exact neg_nonpos.2 etaMin_nonneg

/-- `centreEntry.contract` on two zero balls. -/
example (M : ArithModel) : ∃ (m : CF) (rads : Float64Val),
    _root_.Encloses zeroBall 0 ∧ (m, rads) ∈ centreEntry M 1 zeroBall zeroBall ∧ rads.IsFin :=
  zero_entry M

private lemma fma_zero (M : ArithModel) {a b c : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (fc : c.IsFin)
    (h : a.val * b.val + c.val = 0) : (M.fma_ru a b c).IsFin ∧ (M.fma_ru a b c).val = 0 := by
  have e : M.fma_ru a b c = float64Zero := by
    rw [fma_ru_finite M fa fb fc, h, roundRUVal_eq_self M isFloat64_zero]
    rfl
  rw [e]
  exact ⟨isFin_float64Zero, val_float64Zero⟩

/-- All hypotheses of `centre_harmonics.entry_enclosed` together. -/
example (M : ArithModel) : ∃ (mids : CF) (rads : Float64Val), rads.IsFin ∧ CFin mids ∧ 0 ≤ rads.val := by
  obtain ⟨mids, rads, -, out, fin⟩ := zero_entry M
  have z : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨isFin_float64Zero, val_float64Zero⟩
  have v : NumOf.val (k := .real) float64Zero = 0 := by
    change (((0 : ℝ)) : ℂ) = 0; simp
  have enc : (BallOf.point (k := .real) float64Zero).Encloses 0 := v ▸ BallOf.point_encloses (k := .real) float64Zero
  have mid : arith.balls.midpoint (k := .real) (BallOf.point (k := .real) float64Zero) = 0 := by
    change NumOf.val (k := .real) float64Zero + NumOf.val (k := .real) float64Zero = 0
    rw [v, add_zero]
  have rows : RowsFitLow (k := .real) (m := 1) (ι := Fin 1) (fun _ _ => BallOf.point float64Zero) (fun _ _ => 0)
      (fun _ => float64Zero) := by
    refine ⟨fun _ _ => LowEncloses.of_encloses enc, fun _ _ => z.1,
      fun _ => nonNegOrInf_of_fin z.1 (le_of_eq z.2.symm), fun _ _ => ⟨fun _ => z.1, ?_⟩⟩
    change ∑ _t : Fin 1, float64Zero.val ^ 2 ≤ float64Zero.val ^ 2
    simp [z.2]
  have middle : MiddleFits (k := .real) (m := 1) (n := 1) (fun _ _ => float64Zero) (fun _ _ => float64Zero)
      (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero)
      (fun _ _ => 0) := by
    have p : (float64Zero).IsFin ∧ 0 ≤ (float64Zero).val := ⟨z.1, le_of_eq z.2.symm⟩
    refine ⟨fun _ => ⟨p, p⟩, fun _ => ⟨p, p⟩, fun _ _ _ => ⟨z.1, ?_⟩, fun _ _ _ => ?_⟩
    · change |float64Zero.val| ≤ u * |float64Zero.val|
      simp [z.2]
    · rw [v]
      change ‖(0 : ℂ) + 0 - 0‖ ≤ float64Zero.val * float64Zero.val + float64Zero.val * float64Zero.val
        + 2 ^ (-105 : ℤ) * |float64Zero.val|
      simp [z.2]
  have same : arith.balls.ball_product M (k := .real) (m := 1) (n := 1) (fun _ _ => float64Zero)
      (fun _ _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero)
      (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero) 0 0 = zeroBall := by
    have up : float64OneAddPow2Neg50.IsFin := trivial
    have az : M.add_rn float64Zero float64Zero = lit M 0 := by
      rw [add_rn_finite M z.1 z.1, z.2, add_zero]
      rfl
    have o : |(0 : ℝ)| ≤ omegaMax := by
      rw [abs_zero]
      exact le_trans zero_le_two two_le_omegaMax
    have l0 : lit M 0 = float64Zero := by
      obtain ⟨f, w⟩ := lit_val M o
      exact eq_of_isFin_val f z.1 (by rw [w, z.2, rn_of_unbounded M ⟨0, 0, by norm_num, by norm_num, by simp⟩])
    have mz : M.mul_rn float64Zero float64OneAddPow2Neg50 = float64Zero := by
      rw [mul_rn_finite M z.1 up, z.2, zero_mul]
      exact l0
    have f105 : float64Pow2Neg105.IsFin := trivial
    have za : float64Zero.abs = float64Zero :=
      eq_of_isFin_val (isFin_abs_iff.2 z.1) z.1 (by rw [val_abs, z.2, abs_zero])
    have a1 := fma_zero M (a := float64Zero) (b := float64Pow2Neg105) (c := float64Zero) z.1 f105 z.1
      (by rw [z.2, zero_mul, add_zero])
    have e1 : M.fma_ru float64Zero float64Pow2Neg105 float64Zero = float64Zero :=
      eq_of_isFin_val a1.1 z.1 (a1.2.trans z.2.symm)
    have a2 := fma_zero M (a := float64Zero) (b := float64Zero) (c := float64Zero) z.1 z.1 z.1
      (by rw [z.2, mul_zero, add_zero])
    have e2 : M.fma_ru float64Zero float64Zero float64Zero = float64Zero :=
      eq_of_isFin_val a2.1 z.1 (a2.2.trans z.2.symm)
    unfold arith.balls.ball_product
    simp only [arith.balls.factorUp, az, l0, mz, arith.balls.widenOf, arith.balls.leafOf, ball_widen_def,
      BallType.withRad, BallType.mag, BallType.rad, arith.kernels.balls.mag_R_def, za, e1, e2, zeroBall]
    rfl
  have r := centre_harmonics.entry_enclosed M (m := 1) (k := 1) (ι := Fin 1) (by simp)
    (a := fun _ _ => BallOf.point (k := .real) float64Zero)
    (b := fun _ _ => BallOf.point (k := .real) float64Zero) (A := fun _ _ => 0)
    (B := fun _ _ => 0) (h := fun _ _ => float64Zero) (l := fun _ _ => float64Zero) (row1 := fun _ => float64Zero)
    (row2 := fun _ => float64Zero) (radA := fun _ => float64Zero) (col1 := fun _ => float64Zero)
    (col2 := fun _ => float64Zero) (radB := fun _ => float64Zero) rows rows
    (by simpa only [mid, mul_zero, Finset.sum_const_zero] using middle)
    (fun _ => by simp [mid, z.2]) (fun _ => by simp [mid, z.2]) 0 0 0 (mids := mids) (rads := rads)
    (by rw [same, Fintype.card_fin]; exact out) fin
  exact ⟨mids, rads, fin, r.1, r.2.1⟩

/-- All hypotheses of `upperW.contract` together. -/
example (M : ArithModel) : ∃ (s : RealBall) (X : ℝ), (upperW M s).IsFin ∧ 1 / (10 ^ 100) ^ 1 ≤ X ∧
    X ≤ s.hi.val + s.lo.val + s.rad.val ∧ 0 ≤ s.rad.val ∧ (0 ≤ s.hi.val ∨ X ≤ s.hi.val + s.rad.val) := by
  have z : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨isFin_float64Zero, val_float64Zero⟩
  have za : float64Zero.abs = float64Zero :=
    eq_of_isFin_val (isFin_abs_iff.2 z.1) z.1 (by rw [val_abs, z.2, abs_zero])
  have o : |(1 : ℝ)| ≤ omegaMax := by
    rw [abs_one]
    exact le_trans one_le_two two_le_omegaMax
  have l1 : lit M 1 = float64One := by
    obtain ⟨f, w⟩ := lit_val M o
    refine eq_of_isFin_val f isFin_float64One ?_
    rw [w, val_float64One, rn_of_unbounded M ⟨1, 0, by norm_num, by norm_num, by simp⟩]
  have one : M.add_rn float64One float64Zero = float64One := by
    rw [add_rn_finite M isFin_float64One z.1, val_float64One, z.2, add_zero]
    exact l1
  have om : |1 + 8 * u| ≤ omegaMax := by
    rw [abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg (by norm_num) u_nonneg))]
    refine le_trans ?_ two_le_omegaMax
    rw [u_eq]; norm_num
  have up := (lit_val M om).1
  have top : (upperW M ⟨float64One, float64Zero, float64Zero⟩).IsFin := by
    unfold upperW
    change (M.mul_rn (M.add_rn (M.add_rn float64One float64Zero.abs) float64Zero) (lit M (1 + 8 * u))).IsFin
    rw [za, one, one, mul_rn_finite M isFin_float64One up, val_float64One, one_mul]
    refine (lit_val M ?_).1
    rw [(lit_val M om).2]
    exact abs_rn_le_omegaMax M om
  refine ⟨⟨float64One, float64Zero, float64Zero⟩, 1, top, by norm_num, ?_, ?_, Or.inl ?_⟩
  · change 1 ≤ float64One.val + float64Zero.val + float64Zero.val
    rw [val_float64One, z.2, add_zero, add_zero]
  · change 0 ≤ float64Zero.val
    exact le_of_eq z.2.symm
  · change 0 ≤ float64One.val
    rw [val_float64One]
    exact zero_le_one

end defect.projected.Bound
