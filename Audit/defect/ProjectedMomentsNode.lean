import Audit.defect.ProjectedMomentsSteps
import Audit.defect.ProjectedBoundRun

/-!
# `defect/projected.py`, `piece_moments`: the phase

Page: `projected.md`, `piece_moments`, *Why*, step 5.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd4a Common Real

namespace defect.projected.piece_moments

open Pieces Bound

/-! ### Step 5: the phase -/

lemma log_diff {a b c : ℝ} (c0 : 0 < c) (ha : c ≤ a) (hb : c ≤ b) : |log a - log b| ≤ |a - b| / c := by
  have one : ∀ {x y : ℝ}, c ≤ x → c ≤ y → log x - log y ≤ |x - y| / c := by
    intro x y hx hy
    have x0 : 0 < x := by linarith
    have y0 : 0 < y := by linarith
    rw [← log_div x0.ne' y0.ne']
    refine (log_le_sub_one_of_pos (div_pos x0 y0)).trans ?_
    rw [show x / y - 1 = (x - y) / y by field_simp]
    refine (div_le_div_of_nonneg_right (le_abs_self _) y0.le).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) c0 hy
  refine abs_le.2 ⟨?_, one ha hb⟩
  have := one hb ha
  rw [abs_sub_comm] at this
  linarith

/-- The change of `log (1 + (R/rc)^2)`; `N` is `max (R_n) (2 rc)`. -/
lemma phase_move {r R rc Rn D : ℝ} (R0 : 0 ≤ R) (hr : |r - R| ≤ D) (D1 : D ≤ 1 / 10 ^ 6) (rc0 : 10 ≤ rc) (Rn0 : 0 ≤ Rn)
    (near : Rn - 1 / 10 ^ 6 * (Rn + 100) ≤ R) :
    |log (1 + (r / rc) ^ 2) - log (1 + (R / rc) ^ 2)| ≤ 203 / 100 * (D / max Rn (2 * rc)) := by
  have D0 : 0 ≤ D := (abs_nonneg _).trans hr
  have rcp : 0 < rc := by linarith
  have rc2 : 0 < rc ^ 2 := by positivity
  set Q := rc ^ 2 + R ^ 2 with hQ
  have R2 := sq_nonneg R
  have rc100 : 10 * rc ≤ rc ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right rc0 rcp.le
  have Q0 : 0 < Q := by linarith
  have N0 : 0 < max Rn (2 * rc) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have d : |r ^ 2 - R ^ 2| ≤ D * (2 * R + 1 / 10 ^ 6) := by
    rw [show r ^ 2 - R ^ 2 = (r - R) * (2 * R + (r - R)) by ring, abs_mul]
    refine mul_le_mul hr ?_ (abs_nonneg _) D0
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * R)]
    linarith
  have sm : D * (2 * R + 1 / 10 ^ 6) ≤ 1 / 10 ^ 6 * Q := by
    have a := mul_le_mul_of_nonneg_right D1 (show 0 ≤ 2 * R + 1 / 10 ^ 6 by positivity)
    have b := two_mul_le_add_sq R 1
    linarith
  have db := abs_le.1 d
  have c0 : 0 < (1 - 1 / 10 ^ 6) * Q / rc ^ 2 := by positivity
  have h1 : (1 - 1 / 10 ^ 6) * Q / rc ^ 2 ≤ 1 + (r / rc) ^ 2 := by
    rw [div_le_iff₀ rc2, div_pow, add_mul, div_mul_cancel₀ _ rc2.ne']
    linarith
  have h2 : (1 - 1 / 10 ^ 6) * Q / rc ^ 2 ≤ 1 + (R / rc) ^ 2 := by
    rw [div_le_iff₀ rc2, div_pow, add_mul, div_mul_cancel₀ _ rc2.ne']
    linarith
  refine (log_diff c0 h1 h2).trans ?_
  have e : 1 + (r / rc) ^ 2 - (1 + (R / rc) ^ 2) = (r ^ 2 - R ^ 2) / rc ^ 2 := by rw [div_pow, div_pow]; ring
  rw [e, abs_div, abs_of_pos rc2, div_div_div_cancel_right₀ rc2.ne', div_le_iff₀ (by positivity)]
  refine d.trans ?_
  -- `(2R + 1e-7) N ≤ 2.02 Q`
  have key : (2 * R + 1 / 10 ^ 6) * max Rn (2 * rc) ≤ 202 / 100 * Q := by
    rcases le_total Rn (2 * rc) with h | h
    · rw [max_eq_right h]
      have := two_mul_le_add_sq R rc
      linarith
    · rw [max_eq_left h]
      have a : Rn ≤ 100001 / 100000 * R := by linarith
      have b := mul_le_mul_of_nonneg_left a (show 0 ≤ 2 * R + 1 / 10 ^ 6 by positivity)
      have c := two_mul_le_add_sq R 1
      linarith
  have k2 : 2 * R + 1 / 10 ^ 6 ≤ 202 / 100 * Q / max Rn (2 * rc) := by rw [le_div_iff₀ N0]; exact key
  have k3 := mul_le_mul_of_nonneg_left k2 D0
  have x0 : 0 ≤ D * (202 / 100 * Q / max Rn (2 * rc)) := by positivity
  calc D * (2 * R + 1 / 10 ^ 6) ≤ D * (202 / 100 * Q / max Rn (2 * rc)) := k3
    _ ≤ 203 / 202 * (1 - 1 / 10 ^ 6) * (D * (202 / 100 * Q / max Rn (2 * rc))) := by
        refine le_mul_of_one_le_left x0 (by norm_num)
    _ = _ := by ring

lemma tiny_le (B : ℝ) (hB : 1 / 10 ^ 100 ≤ B) : etaMin ≤ 1 / 10 ^ 100 * B := by
  refine eta_small'.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hB (by positivity)))
  rw [one_div_mul_one_div, ← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- An array divided by a number of Python. -/
lemma tdiv (M : ArithModel) {x c q : Float64Val} (xf : x.IsFin) (cf : c.IsFin) (c1 : 10 ≤ c.val) (c2 : c.val ≤ 10 ^ 3)
    (x1 : |x.val| ≤ 10 ^ 7) (hq : q ∈ torch_div_number M x c) :
    q.IsFin ∧ |q.val - x.val / c.val| ≤ 2002 / 1000 * u * |x.val / c.val| + 1 / 10 ^ 90 := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have cp : 0 < c.val := by linarith
  have η0 := etaMin_nonneg
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ 100 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have ηδ : etaMin ≤ δ := by
    have := tiny_le 1 (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    rw [mul_one] at this; rw [hδ]; exact this
  have δ9 : 10 ^ 10 * δ = 1 / 10 ^ 90 := by
    rw [hδ, show (10 : ℝ) ^ 100 = 10 ^ 10 * 10 ^ 90 by rw [← pow_add]]; field_simp
  rw [← δ9]
  have big : (10 : ℝ) ^ 8 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have z1 : |x.val / c.val| ≤ 10 ^ 7 := by
    rw [abs_div, abs_of_pos cp, div_le_iff₀ cp]
    have := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 10 ^ 7 by positivity)
    linarith
  have z0 := abs_nonneg (x.val / c.val)
  rcases hq with h | h
  · have o1 : |1 / c.val| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one cp]; linarith
    have a := litv M (o1.trans (one_le_pow₀ (by norm_num)))
    have an := rn_near M (1 / c.val)
    rw [← a.2] at an
    rw [div_lit M isFin_float64One cf cp.ne', val_float64One, mul_lit M xf a.1] at h
    set v := (lit M (1 / c.val)).val
    have e : |x.val * v - x.val / c.val| ≤ u * |x.val / c.val| + 10 ^ 7 * δ := by
      rw [show x.val * v - x.val / c.val = x.val * (v - 1 / c.val) by ring, abs_mul]
      have b := mul_le_mul_of_nonneg_left an (abs_nonneg x.val)
      have c' : |x.val| * |1 / c.val| = |x.val / c.val| := by rw [← abs_mul]; congr 1; ring
      have d := mul_le_mul x1 ηδ η0 (by positivity)
      calc |x.val| * |v - 1 / c.val| ≤ |x.val| * (u * |1 / c.val| + etaMin) := b
        _ = u * (|x.val| * |1 / c.val|) + |x.val| * etaMin := by ring
        _ ≤ _ := by rw [c']; linarith
    have uz := mul_le_mul_of_nonneg_right us z0
    have δ1 : δ ≤ 1 / 10 ^ 10 := by
      rw [hδ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have s : |x.val * v| ≤ 10001 / 10000 * |x.val / c.val| + 10 ^ 7 * δ := by
      have := abs_sub_abs_le_abs_sub (x.val * v) (x.val / c.val)
      linarith
    have f := litv M (x := x.val * v) (s.trans (big.trans' (by linarith)))
    have fn := rn_near M (x.val * v)
    rw [← f.2] at fn
    rw [h]
    refine ⟨f.1, ?_⟩
    have := abs_sub_le (lit M (x.val * v)).val (x.val * v) (x.val / c.val)
    have us' := mul_le_mul_of_nonneg_left s hu
    have uδ := mul_le_mul_of_nonneg_right us δ0
    have uz0 := mul_nonneg hu z0
    linarith
  · rw [div_lit M xf cf cp.ne'] at h
    have f := litv M (x := x.val / c.val) (z1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have fn := rn_near M (x.val / c.val)
    rw [← f.2] at fn
    rw [h]
    refine ⟨f.1, ?_⟩
    have := mul_nonneg hu z0
    linarith

/-- Lines 720-721: `Phi`, and the angle of the phase (two products with a complex result). -/
noncomputable def phase_angle (M : ArithModel) (r rc β w : Float64Val) : Prog Float64Val := do
  let q ← torch_div_number M r rc
  let lg ← Lib.approx True (4 * u) etaMin (log (1 + (M.mul_rn q q).val))
  Lib.approx True (7 * u) (4 * etaMin) ((M.mul_rn (M.div_rn β float64Two) lg).val * w.val)

/-- The exact `Φ`. -/
noncomputable def Phi (β rc R : ℝ) : ℝ := β / 2 * log (1 + (R / rc) ^ 2)

set_option maxHeartbeats 1000000 in
/-- The stored angle of the phase against `w Φ(R)`, step 5. -/
lemma phase_step (M : ArithModel) {r rc β w φ : Float64Val} (rf : r.IsFin) (rcf : rc.IsFin) (βf : β.IsFin)
    (hφ : φ ∈ phase_angle M r rc β w) (rc1 : 10 ≤ rc.val) (rc2 : rc.val ≤ 200) (β0 : 0 ≤ β.val) (β1 : β.val ≤ 40)
    (w1 : |w.val| ≤ 10 ^ 12) {R Rn D F : ℝ} (R0 : 0 ≤ R) (hr : |r.val - R| ≤ D) (D1 : D ≤ 1 / 10 ^ 6) (Rn0 : 0 ≤ Rn)
    (near : Rn - 1 / 10 ^ 6 * (Rn + 100) ≤ R) (F1 : F ≤ 10 ^ 6) (hF : |r.val| ≤ 10001 / 10000 * F) :
    φ.IsFin ∧ |φ.val - w.val * Phi β.val rc.val R| ≤
      |w.val| * β.val * (1015 / 1000 * (D / max Rn (2 * rc.val)) + 1707 / 100 * u * log (1 + F / rc.val)) + 1 / 10 ^ 50 := by
  have hu := u_nonneg
  have us : u ≤ 1 / 10 ^ 15 := u_le
  have rcp : 0 < rc.val := by linarith
  have F0 : 0 ≤ F := by
    have := abs_nonneg r.val
    linarith
  obtain ⟨q, hq, h⟩ := Prog.mem_bind.1 hφ
  obtain ⟨lg, hl, h⟩ := Prog.mem_bind.1 h
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 10 ^ 90 := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by rw [hδ]; positivity
  have δ1 : δ ≤ 1 / 10 ^ 60 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have δ40 : 10 ^ 40 * δ = 1 / 10 ^ 50 := by
    rw [hδ, show (10 : ℝ) ^ 90 = 10 ^ 40 * 10 ^ 50 by rw [← pow_add]]; field_simp
  have ηδ : etaMin ≤ δ := by
    have := tiny_le 1 (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    rw [mul_one] at this
    rw [hδ]
    exact this.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have η0 := etaMin_nonneg
  have om : (10 : ℝ) ^ 100 ≤ omegaMax / 2 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans Rel.big_le
  have big : (10 : ℝ) ^ 40 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have om' : (10 : ℝ) ^ 40 ≤ omegaMax / 2 := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans om
  -- the quotient and its square
  obtain ⟨qf, qe⟩ := tdiv M rf rcf rc1 (by linarith) (by linarith) hq
  rw [← hδ] at qe
  set z := |r.val / rc.val| with hz
  have z0 : 0 ≤ z := abs_nonneg _
  have z1 : z ≤ 2 * 10 ^ 5 := by
    rw [hz, abs_div, abs_of_pos rcp, div_le_iff₀ rcp]
    have := mul_le_mul_of_nonneg_left rc1 (show (0 : ℝ) ≤ 2 * 10 ^ 5 by positivity)
    linarith
  set y0 := (r.val / rc.val) ^ 2 with hy0
  have yz : y0 = z * z := by rw [hy0, hz, ← sq, sq_abs]
  have y00 : 0 ≤ y0 := sq_nonneg _
  have uz := mul_le_mul_of_nonneg_right us z0
  have uz0 := mul_nonneg hu z0
  have zz1 : z * z ≤ 2 * 10 ^ 5 * (2 * 10 ^ 5) := mul_le_mul z1 z1 z0 (by positivity)
  have sq1 : |q.val * q.val - y0| ≤ 4005 / 1000 * u * y0 + 10 ^ 6 * δ := by
    obtain ⟨e, he⟩ : ∃ e, e = q.val - r.val / rc.val := ⟨_, rfl⟩
    rw [← he] at qe
    rw [show q.val * q.val - y0 = e * (2 * (r.val / rc.val) + e) by rw [he, hy0]; ring, abs_mul]
    have b : |2 * (r.val / rc.val) + e| ≤ 20001 / 10000 * z + δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two, ← hz]
      linarith
    refine (mul_le_mul qe b (abs_nonneg _) (by positivity)).trans ?_
    have c1 := mul_le_mul_of_nonneg_left z1 δ0
    have c2 := mul_le_mul_of_nonneg_left δ1 δ0
    have c3 := mul_nonneg hu (mul_nonneg z0 z0)
    have c4 := mul_le_mul_of_nonneg_right uz δ0
    have c5 := mul_nonneg uz0 δ0
    rw [yz]
    linarith
  have uy := mul_le_mul_of_nonneg_right us y00
  have uy0 := mul_nonneg hu y00
  have ysz : |q.val * q.val| ≤ 10001 / 10000 * y0 + 10 ^ 6 * δ := by
    have := abs_sub_abs_le_abs_sub (q.val * q.val) y0
    rw [abs_of_nonneg y00] at this
    linarith
  have yl := litv M (x := q.val * q.val) (big.trans' (by rw [yz] at ysz; linarith))
  have yn := rn_near M (q.val * q.val)
  rw [← yl.2] at yn
  rw [mul_lit M qf qf] at hl
  set y := (lit M (q.val * q.val)).val
  have ye : |y - y0| ≤ 501 / 100 * u * y0 + 10 ^ 7 * δ := by
    have a := abs_sub_le y (q.val * q.val) y0
    have b := mul_le_mul_of_nonneg_left ysz hu
    have c := mul_le_mul_of_nonneg_right us δ0
    linarith
  -- the logarithm
  set L1 := log (1 + y0) with hL1
  have L10 : 0 ≤ L1 := log_nonneg (by linarith)
  have L1y : L1 ≤ y0 := by
    have := log_le_sub_one_of_pos (show 0 < 1 + y0 by linarith)
    linarith
  have frac : y0 / (1 + y0) ≤ L1 := by
    have h := log_le_sub_one_of_pos (inv_pos.2 (show 0 < 1 + y0 by linarith))
    rw [log_inv] at h
    have : (1 + y0)⁻¹ - 1 = -(y0 / (1 + y0)) := by
      have : 1 + y0 ≠ 0 := by linarith
      field_simp; ring
    linarith
  have ye' := abs_le.1 ye
  have ld : |log (1 + y) - L1| ≤ 502 / 100 * u * L1 + 10 ^ 8 * δ := by
    have c : 0 < (1 - 1 / 10 ^ 10) * (1 + y0) := by positivity
    refine (log_diff c (by linarith) (by linarith)).trans ?_
    rw [show 1 + y - (1 + y0) = y - y0 by ring, div_le_iff₀ c]
    refine ye.trans ?_
    have f1 : y0 ≤ L1 * (1 + y0) := by rwa [div_le_iff₀ (by linarith)] at frac
    have f2 := mul_le_mul_of_nonneg_left f1 hu
    have f3 := mul_nonneg hu (mul_nonneg L10 (show 0 ≤ 1 + y0 by linarith))
    have f4 := mul_nonneg δ0 y00
    linarith
  have uL := mul_le_mul_of_nonneg_right us L10
  have uL0 := mul_nonneg hu L10
  have uδ := mul_le_mul_of_nonneg_right us δ0
  have L1b : L1 ≤ 10 ^ 11 := by rw [yz] at L1y; linarith
  have lsz : |log (1 + y)| ≤ 10001 / 10000 * L1 + 10 ^ 8 * δ := by
    have := abs_sub_abs_le_abs_sub (log (1 + y)) L1
    rw [abs_of_nonneg L10] at this
    linarith
  obtain ⟨lf, le⟩ := hl trivial (om'.trans' (by linarith))
  have le' : |lg.val - L1| ≤ 904 / 100 * u * L1 + 10 ^ 9 * δ := by
    have a := abs_sub_le lg.val (log (1 + y)) L1
    have b := mul_le_mul_of_nonneg_left lsz (show 0 ≤ 4 * u by linarith)
    linarith
  -- `Phi`
  obtain ⟨bf, be⟩ := halved M βf (by
    rw [abs_of_nonneg β0]; exact β1.trans ((by norm_num : (40 : ℝ) ≤ 10 ^ 40).trans big))
  have be' : |(M.div_rn β float64Two).val - β.val / 2| ≤ δ := by
    refine be.trans ?_
    have a : u * (1 / 10 ^ 250) ≤ 1 * (1 / 10 ^ 250) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [one_mul] at a
    rw [hδ]
    exact a.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  set b := (M.div_rn β float64Two).val
  set B := β.val / 2 with hB
  have B0 : 0 ≤ B := by positivity
  have B1 : B ≤ 20 := by rw [hB]; linarith
  have BL0 := mul_nonneg B0 L10
  have lgs : |lg.val| ≤ 10 ^ 12 := by
    have := abs_sub_abs_le_abs_sub lg.val L1
    rw [abs_of_nonneg L10] at this
    linarith
  have p1 : |b * lg.val - B * L1| ≤ 904 / 100 * u * (B * L1) + 10 ^ 13 * δ := by
    rw [show b * lg.val - B * L1 = (b - B) * lg.val + B * (lg.val - L1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg B0]
    have a1 := mul_le_mul be' lgs (abs_nonneg _) δ0
    have a2 := mul_le_mul_of_nonneg_left le' B0
    have a3 := mul_le_mul_of_nonneg_right B1 δ0
    linarith
  have uBL := mul_le_mul_of_nonneg_right us BL0
  have uBL0 := mul_nonneg hu BL0
  have BLb : B * L1 ≤ 20 * 10 ^ 11 := mul_le_mul B1 L1b L10 (by norm_num)
  have ps : |b * lg.val| ≤ 10001 / 10000 * (B * L1) + 10 ^ 13 * δ := by
    have := abs_sub_abs_le_abs_sub (b * lg.val) (B * L1)
    rw [abs_of_nonneg BL0] at this
    linarith
  have pl := litv M (x := b * lg.val) (big.trans' (by linarith))
  have pn := rn_near M (b * lg.val)
  rw [← pl.2] at pn
  rw [mul_lit M bf lf] at h
  set P := (lit M (b * lg.val)).val
  have pe : |P - B * L1| ≤ 1005 / 100 * u * (B * L1) + 10 ^ 14 * δ := by
    have a := abs_sub_le P (b * lg.val) (B * L1)
    have c := mul_le_mul_of_nonneg_left ps hu
    linarith
  have Ps : |P| ≤ 10001 / 10000 * (B * L1) + 10 ^ 14 * δ := by
    have := abs_sub_abs_le_abs_sub P (B * L1)
    rw [abs_of_nonneg BL0] at this
    linarith
  -- the product with `w`
  have w0 := abs_nonneg w.val
  have ws : |P * w.val| ≤ |w.val| * (10001 / 10000 * (B * L1) + 10 ^ 14 * δ) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left Ps w0
  have wδ := mul_le_mul_of_nonneg_right w1 δ0
  have wBL := mul_le_mul w1 BLb BL0 (by positivity)
  obtain ⟨φf, φe⟩ := h trivial (om'.trans' (by linarith))
  refine ⟨φf, ?_⟩
  have e1 : |φ.val - w.val * (B * L1)| ≤ |w.val| * (1706 / 100 * u * (B * L1)) + 10 ^ 30 * δ := by
    have a := abs_sub_le φ.val (P * w.val) (w.val * (B * L1))
    rw [show P * w.val - w.val * (B * L1) = w.val * (P - B * L1) by ring, abs_mul] at a
    have c := mul_le_mul_of_nonneg_left pe w0
    have d := mul_le_mul_of_nonneg_left ws (show 0 ≤ 7 * u by linarith)
    have wδ0 := mul_nonneg w0 δ0
    have f := mul_le_mul_of_nonneg_right us wδ0
    have g := mul_nonneg w0 uBL0
    linarith
  -- `L1` against `log (1 + F / rc)`
  have Lf : L1 ≤ 2 * (10001 / 10000 * log (1 + F / rc.val)) := by
    have x0 : 0 ≤ F / rc.val := div_nonneg F0 rcp.le
    have zF : z ≤ 10001 / 10000 * (F / rc.val) := by
      rw [hz, abs_div, abs_of_pos rcp, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hF rcp.le
    have a : 1 + y0 ≤ (1 + z) ^ 2 := by rw [yz]; linarith [sq (1 + z), show (1 + z) * (1 + z) = 1 + 2 * z + z * z by ring]
    have b := one_add_mul_self_le_rpow_one_add (s := F / rc.val) (by linarith) (p := 10001 / 10000) (by norm_num)
    have c : log (1 + z) ≤ 10001 / 10000 * log (1 + F / rc.val) := by
      rw [← log_rpow (by linarith)]
      exact log_le_log (by linarith) (le_trans (by linarith) b)
    have d := log_le_log (show 0 < 1 + y0 by linarith) a
    rw [log_pow] at d
    push_cast at d
    linarith
  have Lf' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Lf B0) hu) w0
  have mv := phase_move R0 hr D1 rc1 Rn0 near
  have mv' := mul_le_mul_of_nonneg_left mv (mul_nonneg w0 B0)
  have a := abs_sub_le φ.val (w.val * (B * L1)) (w.val * Phi β.val rc.val R)
  have e2 : |w.val * (B * L1) - w.val * Phi β.val rc.val R| = |w.val| * B * |L1 - log (1 + (R / rc.val) ^ 2)| := by
    unfold Phi
    rw [← hB, show w.val * (B * L1) - w.val * (B * log (1 + (R / rc.val) ^ 2)) =
      w.val * B * (L1 - log (1 + (R / rc.val) ^ 2)) by ring, abs_mul, abs_mul, abs_of_nonneg B0]
  rw [e2] at a
  have Bβ : β.val = 2 * B := by rw [hB]; ring
  have wL : 0 ≤ |w.val| * (u * (B * log (1 + F / rc.val))) :=
    mul_nonneg w0 (mul_nonneg hu (mul_nonneg B0 (log_nonneg (by linarith [div_nonneg F0 rcp.le]))))
  rw [← δ40, show |w.val| * β.val * (1015 / 1000 * (D / max Rn (2 * rc.val)) + 1707 / 100 * u * log (1 + F / rc.val)) =
    |w.val| * (2 * B) * (1015 / 1000 * (D / max Rn (2 * rc.val)) + 1707 / 100 * u * log (1 + F / rc.val)) by rw [← Bβ]]
  linarith

end defect.projected.piece_moments
