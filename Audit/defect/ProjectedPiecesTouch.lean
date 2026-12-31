import Audit.defect.ProjectedPiecesRing

/-!
# `defect/projected.py`, `ring_pieces`, conclusion 1: no cell is lost

Page: `projected.md`, `ring_pieces`. `Hit` is the four comparisons of lines 86-87. `ring_pieces.touch_complete`
says that a cell which has a point in the ring and in the polar cell passes them.

Outside Lean: the union of the hits over the polar cells (`touch`).
-/

open NSOrbit NSOrbit.KitFloat Common Real

namespace defect.projected.Pieces

/-! ### Conclusion 1: no cell is lost -/

/-- The four comparisons of lines 86-87 for one cell and one polar cell. -/
def Hit (M : ArithModel) (H : Host) (B : Box) (inner : Float64Val) (outer : Option Float64Val)
    (lo_c hi_c : Float64Val) : Prop :=
  (H.hyp B.r0.val B.z0.val).le (match outer with
    | some o => M.mul_rn o (M.add_rn float64One (lit M (1 / 10 ^ 12)))
    | none => .posInf) ∧
  (M.mul_rn inner (M.sub_rn float64One (lit M (1 / 10 ^ 12)))).le (farH H B) ∧
  (H.atan2 B.r0.val B.z1.val).le (M.add_rn hi_c (lit M (1 / 10 ^ 12))) ∧
  (M.sub_rn lo_c (lit M (1 / 10 ^ 12))).le (H.atan2 B.r1.val B.z0.val)

/-- `TOL` and `1 - TOL` as held. -/
lemma tol_spec (M : ArithModel) :
    (lit M (1 / 10 ^ 12)).IsFin ∧ 1 / 10 ^ 12 * (1 - u) ≤ (lit M (1 / 10 ^ 12)).val ∧
      (lit M (1 / 10 ^ 12)).val ≤ 1 / 10 ^ 12 * (1 + u) := by
  have t := litv M (x := 1 / 10 ^ 12) (by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
  have tr := rn_two M (x := 1 / 10 ^ 12) (by norm_num)
  rw [← t.2] at tr
  exact ⟨t.1, tr⟩

lemma one_side (M : ArithModel) {x : ℝ} (h : |x - 1| ≤ 1 / 2) :
    (lit M x).IsFin ∧ x * (1 - u) ≤ (lit M x).val ∧ (lit M x).val ≤ x * (1 + u) := by
  have a := (abs_le.1 h).1
  have b := (abs_le.1 h).2
  have t := litv M (x := x) (by
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_trans (by norm_num : (3 : ℝ) / 2 ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have tr := rn_two M (x := x) (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 1 / 2) (by linarith))
  rw [← t.2] at tr
  exact ⟨t.1, tr⟩

/-- The inner radius of a cell that passed the test is not past the far corner. -/
lemma inner_of_hit (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {inner} (hin : RadOk inner)
    {outer lo_c hi_c} (h : Hit M H B inner outer lo_c hi_c) : inner.val ≤ B.far * (1 + 101 / 10 ^ 14) := by
  have hu := u_nonneg
  have hu1 := u_hi
  have f1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have f0 := far_nonneg B
  by_cases small : inner.val ≤ 1
  · exact small.trans (f1.trans (le_mul_of_one_le_right f0 (by norm_num)))
  have big : 1 < inner.val := lt_of_not_ge small
  obtain ⟨tf, tl, th⟩ := tol_spec M
  have t1 : (lit M (1 / 10 ^ 12)).val ≤ 2 / 10 ^ 12 := by
    have k : (1 : ℝ) / 10 ^ 12 * (1 + u) ≤ 1 / 10 ^ 12 * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact th.trans (k.trans (by norm_num))
  have t0 : 0 ≤ (lit M (1 / 10 ^ 12)).val :=
    le_trans (mul_nonneg (by positivity) (by linarith)) tl
  have c := one_side M (x := 1 - (lit M (1 / 10 ^ 12)).val) (by
    rw [abs_le]
    have k : (2 : ℝ) / 10 ^ 12 ≤ 1 / 2 := by norm_num
    constructor <;> linarith)
  have ec : M.sub_rn float64One (lit M (1 / 10 ^ 12)) = lit M (1 - (lit M (1 / 10 ^ 12)).val) := by
    rw [sub_lit M isFin_float64One tf, val_float64One]
  have h2 := h.2.1
  rw [ec, mul_lit M hin.1 c.1] at h2
  have clo : 1 - 1 / 10 ^ 12 - 3 * u ≤ (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val := by
    refine le_trans ?_ c.2.1
    have k : (1 - 1 / 10 ^ 12 * (1 + u)) * (1 - u) ≤ (1 - (lit M (1 / 10 ^ 12)).val) * (1 - u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine le_trans ?_ k
    have m := mul_nonneg hu hu
    linarith [show (1 - 1 / 10 ^ 12 * (1 + u)) * (1 - u) = 1 - 1 / 10 ^ 12 - u + (u * u) / 10 ^ 12 by ring]
  have chi : (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val ≤ 2 := by
    refine c.2.2.trans ?_
    have k : (1 - (lit M (1 / 10 ^ 12)).val) * (1 + u) ≤ 1 * 2 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
    linarith
  have c0 : 1 / 2 ≤ (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val := by
    refine le_trans ?_ clo
    have k : (1 : ℝ) / 10 ^ 12 ≤ 1 / 4 := by norm_num
    linarith
  generalize (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val = c' at h2 clo chi c0
  have p0 : 1 / 2 ≤ inner.val * c' := by
    have k := mul_le_mul big.le c0 (by norm_num) hin.nonneg
    linarith
  have p := litv M (x := inner.val * c') (by
    rw [abs_of_nonneg (by linarith)]
    refine (mul_le_mul hin.2.2 chi (by linarith) (by positivity)).trans ?_
    exact le_trans (by norm_num : (10 : ℝ) ^ 100 * 2 ≤ 10 ^ 101) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have pr := rn_two M (x := inner.val * c') (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 1 / 2) p0)
  obtain ⟨ff, -, fh⟩ := farH_spec hH hB
  have k := (le_fin p.1 ff).1 h2
  rw [p.2] at k
  have k2 : inner.val * ((1 - 1 / 10 ^ 12 - 3 * u) * (1 - u)) ≤ B.far * (1 + 5 * u) := by
    have m : inner.val * (1 - 1 / 10 ^ 12 - 3 * u) ≤ inner.val * c' := mul_le_mul_of_nonneg_left clo hin.nonneg
    have m2 := mul_le_mul_of_nonneg_right m (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith [pr.1]
  have fac : (1 : ℝ) + 5 * u ≤ (1 + 101 / 10 ^ 14) * ((1 - 1 / 10 ^ 12 - 3 * u) * (1 - u)) := by
    have k3 : 1 - 1 / 10 ^ 12 - 4 * u ≤ (1 - 1 / 10 ^ 12 - 3 * u) * (1 - u) := by
      have m := mul_nonneg hu hu
      have m2 : (0 : ℝ) ≤ u * (1 / 10 ^ 12) := mul_nonneg hu (by positivity)
      linarith [show (1 - 1 / 10 ^ 12 - 3 * u) * (1 - u) =
        1 - 1 / 10 ^ 12 - 4 * u + u * (1 / 10 ^ 12) + 3 * (u * u) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left k3 (by positivity))
    have m2 : u * (101 / 10 ^ 14) ≤ u * 1 := mul_le_mul_of_nonneg_left (by norm_num) hu
    have m3 : 10 * u ≤ 10 * (1112 / 10 ^ 19) := mul_le_mul_of_nonneg_left hu1 (by norm_num)
    have n : (10 : ℝ) * (1112 / 10 ^ 19) + 101 / 10 ^ 14 * (1 / 10 ^ 12) ≤ 101 / 10 ^ 14 - 1 / 10 ^ 12 := by norm_num
    linarith [show (1 + 101 / 10 ^ 14) * (1 - 1 / 10 ^ 12 - 4 * u) =
      1 - 1 / 10 ^ 12 - 4 * u + 101 / 10 ^ 14 - 101 / 10 ^ 14 * (1 / 10 ^ 12) - 4 * (u * (101 / 10 ^ 14)) by ring]
  have pos : 0 < (1 - 1 / 10 ^ 12 - 3 * u) * (1 - u) := by
    have m : (1 : ℝ) / 10 ^ 12 ≤ 1 / 4 := by norm_num
    exact mul_pos (by linarith) (by linarith)
  refine le_of_mul_le_mul_right (k2.trans ?_) pos
  calc B.far * (1 + 5 * u) ≤ B.far * ((1 + 101 / 10 ^ 14) * ((1 - 1 / 10 ^ 12 - 3 * u) * (1 - u))) :=
        mul_le_mul_of_nonneg_left fac f0
    _ = B.far * (1 + 101 / 10 ^ 14) * ((1 - 1 / 10 ^ 12 - 3 * u) * (1 - u)) := by ring

/-- The held angle of a corner against an exact angle on the right side of the exact corner angle. -/
lemma held_near {H} (hH : HostOk H) (a b : ℝ) (h0 : 0 ≤ angle a b) (h1 : angle a b ≤ π / 2) :
    |(H.atan2 a b).val - angle a b| ≤ 63 / 10 * u + etaMin := by
  have e := (hH.atan2 a b).2
  rw [abs_of_nonneg h0] at e
  have k : angle a b * (4 * u) ≤ 1575 / 1000 * (4 * u) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by linarith [u_nonneg])
  linarith [u_nonneg]

end defect.projected.Pieces

namespace defect.projected

open Pieces

/-- Conclusion 1. A point of the cell at a radius in the ring and an angle in the polar cell (up to the errors of
the held limits) makes the four comparisons true. -/
theorem ring_pieces.touch_complete (M : ArithModel) {H} (hH : HostOk H) {B} (hB : BoxOk B) {inner}
    (hin : RadOk inner) {outer} (hout : ∀ o, outer = some o → RadOk o ∧ 1 / 10 ^ 12 ≤ o.val)
    {lo_c hi_c : Float64Val} (lf : lo_c.IsFin) (hf : hi_c.IsFin) (l0 : 0 ≤ lo_c.val) (l2 : lo_c.val ≤ 2)
    (g0 : 0 ≤ hi_c.val) (g2 : hi_c.val ≤ 2) {θ R inner' : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ π / 2) (R0 : 0 ≤ R)
    (r0 : B.r0.val ≤ R * Real.sin θ) (r1 : R * Real.sin θ ≤ B.r1.val) (z0 : B.z0.val ≤ R * Real.cos θ)
    (z1 : R * Real.cos θ ≤ B.z1.val) (hi' : |inner' - inner.val| ≤ 31 / 10 * u * inner.val) (iR : inner' ≤ R)
    (oR : ∀ o, outer = some o → R ≤ o.val * (1 + 31 / 10 * u))
    (al : lo_c.val - 63 / 10 * u ≤ θ) (ah : θ ≤ hi_c.val + 63 / 10 * u) :
    Hit M H B inner outer lo_c hi_c := by
  have hu := u_nonneg
  have hu1 := u_hi
  have hη := eta_small
  have hη0 := etaMin_nonneg
  have f1 : 1 ≤ B.far := le_trans (by norm_num) hB.far_ge
  have pi0 := Real.pi_pos
  have s0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi θ0 (by linarith)
  have c0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, θ1⟩
  have rr := hB.r0.nonneg
  have zz := hB.z0.nonneg
  have r1p : 0 < B.r1.val := lt_of_lt_of_le (by norm_num) hB.r1_ge
  have z1p : 0 < B.z1.val := lt_of_lt_of_le (by norm_num) hB.z1_ge
  have eR : R ^ 2 = (R * Real.sin θ) ^ 2 + (R * Real.cos θ) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  have nearR : Real.sqrt (B.r0.val ^ 2 + B.z0.val ^ 2) ≤ R := by
    rw [Real.sqrt_le_left R0, eR]
    exact add_le_add (pow_le_pow_left₀ rr r0 2) (pow_le_pow_left₀ zz z0 2)
  have Rfar : R ≤ B.far := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (far_nonneg B) ?_
    rw [eR, far_sq]
    exact add_le_add (pow_le_pow_left₀ (mul_nonneg R0 s0) r1 2) (pow_le_pow_left₀ (mul_nonneg R0 c0) z1 2)
  obtain ⟨tf, tl, th⟩ := tol_spec M
  have t12 : (lit M (1 / 10 ^ 12)).val ≤ 2 / 10 ^ 12 := by
    have k : (1 : ℝ) / 10 ^ 12 * (1 + u) ≤ 1 / 10 ^ 12 * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact th.trans (k.trans (by norm_num))
  have t00 : 0 ≤ (lit M (1 / 10 ^ 12)).val := le_trans (mul_nonneg (by positivity) (by linarith)) tl
  have tlo : 1 / 10 ^ 12 - u / 10 ^ 11 ≤ (lit M (1 / 10 ^ 12)).val := by
    refine le_trans ?_ tl
    have k : (0 : ℝ) ≤ u * (1 / 10 ^ 11 - 1 / 10 ^ 12) := mul_nonneg hu (by norm_num)
    linarith
  have utiny : u / 10 ^ 11 ≤ u / 100 := div_le_div_of_nonneg_left hu (by norm_num) (by norm_num)
  have ηu : etaMin ≤ u / 100 := by
    have k : (1 : ℝ) / 10 ^ 250 ≤ (1110 / 10 ^ 19) / 100 := by norm_num
    exact hη.trans (k.trans (div_le_div_of_nonneg_right u_lo (by norm_num)))
  have T : (80 : ℝ) * (100 * u) ≤ 1 / 10 ^ 12 := by
    have k : (80 : ℝ) * (100 * (1112 / 10 ^ 19)) ≤ 1 / 10 ^ 12 := by norm_num
    exact le_trans (by linarith) k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hyp := hH.hyp B.r0.val B.z0.val (by rw [abs_of_nonneg rr]; exact hB.r0.2.2)
      (by rw [abs_of_nonneg zz]; exact hB.z0.2.2)
    have hy := (abs_le.1 hyp.2).2
    cases houter : outer with
    | none =>
      obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin hyp.1
      show Float64Val.le _ _
      rw [ex]
      trivial
    | some o =>
      obtain ⟨ok, o12⟩ := hout o houter
      have c := one_side M (x := 1 + (lit M (1 / 10 ^ 12)).val) (by
        rw [add_sub_cancel_left, abs_of_nonneg t00]
        exact t12.trans (by norm_num))
      have ec : M.add_rn float64One (lit M (1 / 10 ^ 12)) = lit M (1 + (lit M (1 / 10 ^ 12)).val) := by
        rw [add_lit M isFin_float64One tf, val_float64One]
      show Float64Val.le _ (M.mul_rn o _)
      rw [ec, mul_lit M ok.1 c.1]
      have clo : 1 + 1 / 10 ^ 12 - 2 * u ≤ (lit M (1 + (lit M (1 / 10 ^ 12)).val)).val := by
        refine le_trans ?_ c.2.1
        have k : (1 + (1 / 10 ^ 12 - u / 10 ^ 11)) * (1 - u) ≤ (1 + (lit M (1 / 10 ^ 12)).val) * (1 - u) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        refine le_trans ?_ k
        have m : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by linarith) hu
        have m3 : u * (1 / 10 ^ 12) ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (by norm_num) hu
        have m4 : 0 ≤ u * u / 10 ^ 11 := div_nonneg (mul_nonneg hu hu) (by norm_num)
        linarith [show (1 + (1 / 10 ^ 12 - u / 10 ^ 11)) * (1 - u) =
          1 + 1 / 10 ^ 12 - u / 10 ^ 11 - u - u * (1 / 10 ^ 12) + u * u / 10 ^ 11 by ring]
      have chi : (lit M (1 + (lit M (1 / 10 ^ 12)).val)).val ≤ 2 := by
        refine c.2.2.trans ?_
        have k : (1 + (lit M (1 / 10 ^ 12)).val) * (1 + u) ≤ (1 + 2 / 10 ^ 12) * (1 + 1 / 10 ^ 12) :=
          mul_le_mul (by linarith) (by
            have m : (1112 : ℝ) / 10 ^ 19 ≤ 1 / 10 ^ 12 := by norm_num
            linarith) (by linarith) (by positivity)
        exact k.trans (by norm_num)
      have c1 : 1 ≤ (lit M (1 + (lit M (1 / 10 ^ 12)).val)).val := le_trans (by linarith) clo
      generalize (lit M (1 + (lit M (1 / 10 ^ 12)).val)).val = c' at clo chi c1
      have o0 := ok.nonneg
      have p0 : 1 / 10 ^ 12 ≤ o.val * c' := o12.trans (le_mul_of_one_le_right o0 c1)
      have p := litv M (x := o.val * c') (by
        rw [abs_of_nonneg (mul_nonneg o0 (by linarith))]
        refine (mul_le_mul ok.2.2 chi (by linarith) (by positivity)).trans ?_
        exact le_trans (by norm_num : (10 : ℝ) ^ 100 * 2 ≤ 10 ^ 101) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      have pr := rn_two M (x := o.val * c') (le_trans (by norm_num : (1 : ℝ) / 10 ^ 250 ≤ 1 / 10 ^ 12) p0)
      refine (le_fin hyp.1 p.1).2 ?_
      rw [p.2]
      refine le_trans ?_ pr.1
      have nR := nearR.trans (oR o houter)
      have n0 := Real.sqrt_nonneg (B.r0.val ^ 2 + B.z0.val ^ 2)
      generalize Real.sqrt (B.r0.val ^ 2 + B.z0.val ^ 2) = n at hy nR n0
      have m1 : n * (1 + 4 * u) ≤ o.val * (1 + 31 / 10 * u) * (1 + 4 * u) :=
        mul_le_mul_of_nonneg_right nR (by linarith)
      have m2 : o.val * (1 + 1 / 10 ^ 12 - 2 * u) * (1 - u) ≤ o.val * c' * (1 - u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left clo o0) (by linarith)
      have m3 : etaMin ≤ o.val * u := by
        have k : (1 : ℝ) / 10 ^ 250 ≤ (1 / 10 ^ 12) * (1110 / 10 ^ 19) := by norm_num
        exact hη.trans (k.trans (mul_le_mul o12 u_lo (by positivity) o0))
      have fac : (1 + 31 / 10 * u) * (1 + 4 * u) + u ≤ (1 + 1 / 10 ^ 12 - 2 * u) * (1 - u) := by
        have k1 : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
        have k2 : u * (1 / 10 ^ 12) ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by norm_num) hu
        linarith [show (1 + 31 / 10 * u) * (1 + 4 * u) = 1 + 71 / 10 * u + 124 / 10 * (u * u) by ring,
          show (1 + 1 / 10 ^ 12 - 2 * u) * (1 - u) =
            1 + 1 / 10 ^ 12 - 3 * u - u * (1 / 10 ^ 12) + 2 * (u * u) by ring]
      have m4 := mul_le_mul_of_nonneg_left fac o0
      linarith [show o.val * (1 + 31 / 10 * u) * (1 + 4 * u) + o.val * u =
          o.val * ((1 + 31 / 10 * u) * (1 + 4 * u) + u) by ring,
        show o.val * (1 + 1 / 10 ^ 12 - 2 * u) * (1 - u) = o.val * ((1 + 1 / 10 ^ 12 - 2 * u) * (1 - u)) by ring]
  · have c := one_side M (x := 1 - (lit M (1 / 10 ^ 12)).val) (by
      rw [abs_le]
      have k : (2 : ℝ) / 10 ^ 12 ≤ 1 / 2 := by norm_num
      constructor <;> linarith)
    have ec : M.sub_rn float64One (lit M (1 / 10 ^ 12)) = lit M (1 - (lit M (1 / 10 ^ 12)).val) := by
      rw [sub_lit M isFin_float64One tf, val_float64One]
    rw [ec, mul_lit M hin.1 c.1]
    have chi : (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val ≤ 1 - 1 / 10 ^ 12 + 2 * u := by
      refine c.2.2.trans ?_
      have k : (1 - (lit M (1 / 10 ^ 12)).val) * (1 + u) ≤ (1 - (1 / 10 ^ 12 - u / 10 ^ 11)) * (1 + u) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine k.trans ?_
      have m : u * u / 10 ^ 11 ≤ u * (1 / 100) := by
        have k1 : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu
        exact le_trans (div_le_div_of_nonneg_right k1 (by norm_num)) (by
          rw [mul_one, mul_one_div]
          exact utiny)
      have m3 : 0 ≤ u * (1 / 10 ^ 12) := mul_nonneg hu (by positivity)
      linarith [show (1 - (1 / 10 ^ 12 - u / 10 ^ 11)) * (1 + u) =
        1 - 1 / 10 ^ 12 + u / 10 ^ 11 + u - u * (1 / 10 ^ 12) + u * u / 10 ^ 11 by ring]
    have c0' : 0 ≤ (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val := by
      refine le_trans (mul_nonneg ?_ (by linarith)) c.2.1
      have k : (2 : ℝ) / 10 ^ 12 ≤ 1 := by norm_num
      linarith
    have c1 : (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val ≤ 1 := by
      refine chi.trans ?_
      linarith
    generalize (lit M (1 - (lit M (1 / 10 ^ 12)).val)).val = c' at chi c0' c1
    have i0 := hin.nonneg
    have p0 : 0 ≤ inner.val * c' := mul_nonneg i0 c0'
    have p := litv M (x := inner.val * c') (by
      rw [abs_of_nonneg p0]
      refine (mul_le_mul hin.2.2 c1 c0' (by positivity)).trans ?_
      exact le_trans (by norm_num : (10 : ℝ) ^ 100 * 1 ≤ 10 ^ 101) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    obtain ⟨ff, fl, -⟩ := farH_spec hH hB
    refine (le_fin p.1 ff).2 ?_
    rw [p.2]
    refine le_trans ?_ fl
    by_cases small : inner.val ≤ 1
    · have k : inner.val * c' ≤ 1 := by
        have := mul_le_mul small c1 c0' zero_le_one
        linarith
      have k2 : M.rn (inner.val * c') ≤ 1 := by
        have := rn_mono M k
        rwa [rn_one] at this
      have f2 : (6 : ℝ) / 5 * (9 / 10) ≤ B.far * (1 - 5 * u) :=
        mul_le_mul hB.far_ge (by linarith) (by norm_num) (far_nonneg B)
      linarith
    have big : 1 < inner.val := lt_of_not_ge small
    have iF : inner.val * (1 - 31 / 10 * u) ≤ B.far := by
      have k := (abs_le.1 hi').1
      linarith
    have r := rn_hi M p0
    have m1 : inner.val * c' * (1 + u) ≤ inner.val * (1 - 1 / 10 ^ 12 + 2 * u) * (1 + u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left chi i0) (by linarith)
    have m2 : inner.val * (1 - 31 / 10 * u) * (1 - 5 * u) ≤ B.far * (1 - 5 * u) :=
      mul_le_mul_of_nonneg_right iF (by linarith)
    have m3 : etaMin ≤ inner.val * u := by
      have k := le_mul_of_one_le_left hu big.le
      linarith
    have fac : (1 - 1 / 10 ^ 12 + 2 * u) * (1 + u) + u ≤ (1 - 31 / 10 * u) * (1 - 5 * u) := by
      have k1 : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
      have k2 : u * (1 / 10 ^ 12) ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by norm_num) hu
      have k3 : 0 ≤ u * u := mul_nonneg hu hu
      linarith [show (1 - 1 / 10 ^ 12 + 2 * u) * (1 + u) =
          1 - 1 / 10 ^ 12 + 3 * u - u * (1 / 10 ^ 12) + 2 * (u * u) by ring,
        show (1 - 31 / 10 * u) * (1 - 5 * u) = 1 - 81 / 10 * u + 155 / 10 * (u * u) by ring]
    have m4 := mul_le_mul_of_nonneg_left fac i0
    linarith [show inner.val * (1 - 1 / 10 ^ 12 + 2 * u) * (1 + u) + inner.val * u =
        inner.val * ((1 - 1 / 10 ^ 12 + 2 * u) * (1 + u) + u) by ring,
      show inner.val * (1 - 31 / 10 * u) * (1 - 5 * u) = inner.val * ((1 - 31 / 10 * u) * (1 - 5 * u)) by ring]
  · obtain ⟨a0, a1, sn, cs⟩ := angle_facts rr z1p.le (Or.inr z1p)
    have le : angle B.r0.val B.z1.val ≤ θ := by
      by_contra hc
      have d0 : 0 < Real.sqrt (B.r0.val ^ 2 + B.z1.val ^ 2) :=
        Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos z1p 2))
      have key : 0 ≤ Real.sin (θ - angle B.r0.val B.z1.val) := by
        rw [Real.sin_sub, sn, cs, mul_div_assoc', mul_div_assoc', ← sub_div]
        refine div_nonneg (sub_nonneg.2 ?_) d0.le
        have k1 : Real.cos θ * B.r0.val ≤ Real.cos θ * (R * Real.sin θ) := mul_le_mul_of_nonneg_left r0 c0
        have k2 : Real.sin θ * (R * Real.cos θ) ≤ Real.sin θ * B.z1.val := mul_le_mul_of_nonneg_left z1 s0
        linarith [show Real.cos θ * (R * Real.sin θ) = Real.sin θ * (R * Real.cos θ) by ring]
      have neg : Real.sin (θ - angle B.r0.val B.z1.val) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [lt_of_not_ge hc]) (by linarith)
      linarith
    have near := (abs_le.1 (held_near hH _ _ a0 a1)).2
    have q := litv M (x := hi_c.val + (lit M (1 / 10 ^ 12)).val) (by
      rw [abs_of_nonneg (add_nonneg g0 t00)]
      refine (add_le_add g2 (t12.trans (by norm_num : (2 : ℝ) / 10 ^ 12 ≤ 1))).trans ?_
      exact le_trans (by norm_num : (2 : ℝ) + 1 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [add_lit M hf tf]
    refine (le_fin (hH.atan2 _ _).1 q.1).2 ?_
    rw [q.2]
    have r := rn_lo M (add_nonneg g0 t00)
    have m1 : (hi_c.val + (lit M (1 / 10 ^ 12)).val) * u ≤ (21 / 10) * u :=
      mul_le_mul_of_nonneg_right (by
        have k : (2 : ℝ) / 10 ^ 12 ≤ 1 / 10 := by norm_num
        linarith) hu
    linarith
  · obtain ⟨a0, a1, sn, cs⟩ := angle_facts r1p.le zz (Or.inl r1p)
    have le : θ ≤ angle B.r1.val B.z0.val := by
      by_contra hc
      have d0 : 0 < Real.sqrt (B.r1.val ^ 2 + B.z0.val ^ 2) :=
        Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos r1p 2) (sq_nonneg _))
      have key : 0 ≤ Real.sin (angle B.r1.val B.z0.val - θ) := by
        rw [Real.sin_sub, sn, cs, div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
        refine div_nonneg (sub_nonneg.2 ?_) d0.le
        have k1 : Real.sin θ * B.z0.val ≤ Real.sin θ * (R * Real.cos θ) := mul_le_mul_of_nonneg_left z0 s0
        have k2 : Real.cos θ * (R * Real.sin θ) ≤ Real.cos θ * B.r1.val := mul_le_mul_of_nonneg_left r1 c0
        linarith [show Real.cos θ * (R * Real.sin θ) = Real.sin θ * (R * Real.cos θ) by ring]
      have neg : Real.sin (angle B.r1.val B.z0.val - θ) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [lt_of_not_ge hc]) (by linarith)
      linarith
    have near := (abs_le.1 (held_near hH _ _ a0 a1)).1
    have q := litv M (x := lo_c.val - (lit M (1 / 10 ^ 12)).val) (by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg l0, abs_of_nonneg t00]
      refine (add_le_add l2 (t12.trans (by norm_num : (2 : ℝ) / 10 ^ 12 ≤ 1))).trans ?_
      exact le_trans (by norm_num : (2 : ℝ) + 1 ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    rw [sub_lit M lf tf]
    refine (le_fin q.1 (hH.atan2 _ _).1).2 ?_
    rw [q.2]
    have r := (abs_le.1 (rn_near M (lo_c.val - (lit M (1 / 10 ^ 12)).val))).2
    have ab : |lo_c.val - (lit M (1 / 10 ^ 12)).val| ≤ 21 / 10 := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_of_nonneg l0, abs_of_nonneg t00]
      have k : (2 : ℝ) / 10 ^ 12 ≤ 1 / 10 := by norm_num
      linarith
    have m1 := mul_le_mul_of_nonneg_left ab hu
    linarith

end defect.projected
