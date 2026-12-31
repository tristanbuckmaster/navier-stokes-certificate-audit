import Audit.Common.FunctionCheck.Rows

/-!
# The rows `atan2`, `angle`, `acos`, `asin`

`angle_spec` is the one lemma for `fc_angle`: for pairs `X`, `Y` near `ρ cos θ`, `ρ sin θ` the number `D` is near
`sin (y - θ)`, and a passed entry `y` is near `θ`. The three rows apply it: `atan_at` to the scaled point, `acos` and
`asin` to the points `(x, √((1-x)(1+x)))` and `(√((1-x)(1+x)), x)`.
-/

open NSOrbit NSOrbit.KitFloat

namespace Common.FunctionCheck

variable {M : ArithModel}

/-! ### Real numbers -/

private lemma hu : u = 1 / 2 ^ 53 := by unfold u; norm_num
private lemma hu2 : u ^ 2 = 1 / 2 ^ 106 := by unfold u; norm_num

private lemma eta100 : etaMin ≤ 1 / 2 ^ 100 := by
  have h := eta_tiny.trans (le2 (show (-1000 : ℤ) ≤ -100 by norm_num))
  have e : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
  rwa [e] at h

/-- `η` is nothing beside `2^-900`. -/
private lemma eta900 : etaMin ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by
  have e : (1 : ℝ) / 2 ^ 100 = (2 : ℝ) ^ (-100 : ℤ) := by norm_num
  rw [e, mul2]
  exact eta_tiny.trans (le2 (by norm_num))

private lemma big1000 : 1000 ≤ big := by
  exact (show (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ) by norm_num).trans (le2 (by norm_num))

/-- An angle of size at most 5 with a small sine and a cosine that is not far below 0 is as small as its sine. -/
lemma ang_sin {δ s : ℝ} (h5 : |δ| ≤ 5) (hs : |Real.sin δ| ≤ s) (s1 : s ≤ 1 / 100) (hc : -(1 / 2) < Real.cos δ) :
    |δ| * (1 - s ^ 2) ≤ s := by
  have sa : |Real.sin (|δ|)| = |Real.sin δ| := by
    rcases abs_choice δ with h | h <;> rw [h]
    rw [Real.sin_neg, abs_neg]
  rw [← Real.cos_abs] at hc
  rw [← sa] at hs
  have t0 := abs_nonneg δ
  clear sa
  generalize |δ| = t at hc hs h5 t0 ⊢
  have s0 : 0 ≤ s := (abs_nonneg _).trans hs
  have pl := Real.pi_gt_d2
  have ph := Real.pi_lt_d2
  obtain ⟨s2, s3⟩ := abs_le.1 hs
  have cpos : 0 < Real.cos t := by
    have h1 := Real.sin_sq_add_cos_sq t
    by_contra c
    have c := not_lt.1 c
    have h2 : 0 ≤ (Real.cos t + 1 / 2) * (-Real.cos t) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (s - Real.sin t) * (s + Real.sin t) := mul_nonneg (by linarith) (by linarith)
    have h4 : s * s ≤ 1 / 100 * s := mul_le_mul_of_nonneg_right s1 s0
    nlinarith
  have tp : t ≤ Real.pi / 2 := by
    by_contra c
    push Not at c
    rcases le_total t (Real.pi + Real.pi / 2) with h | h
    · linarith [Real.cos_nonpos_of_pi_div_two_le_of_le c.le h]
    · have e : Real.sin t = -Real.cos (t - (Real.pi + Real.pi / 2)) := by
        rw [← Real.cos_add_pi, ← Real.sin_add_pi_div_two]; congr 1; ring
      have r := Real.one_sub_sq_div_two_le_cos (x := t - (Real.pi + Real.pi / 2))
      have h1 : (t - (Real.pi + Real.pi / 2)) ^ 2 ≤ 1 / 2 := by
        have a0 : 0 ≤ t - (Real.pi + Real.pi / 2) := by linarith
        have a1 : t - (Real.pi + Real.pi / 2) ≤ 1 / 2 := by linarith
        have := mul_le_mul a1 a1 a0 (by norm_num)
        rw [sq]; linarith
      linarith
  rcases eq_or_lt_of_le t0 with z | z
  · rw [← z, zero_mul]; exact s0
  have j := Real.mul_le_sin t0 tp
  have t1 : t ≤ 1.6 * s := by
    have h1 := mul_le_mul_of_nonneg_left (j.trans s3) (show 0 ≤ Real.pi / 2 by linarith)
    have e : Real.pi / 2 * (2 / Real.pi * t) = t := by
      have : Real.pi ≠ 0 := by linarith
      field_simp
    rw [e] at h1
    have := mul_le_mul_of_nonneg_right (show Real.pi / 2 ≤ 1.6 by linarith) s0
    linarith
  have q := Real.sin_gt_sub_cube z
  have c : t ^ 3 ≤ t * (1.6 * s) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0 t1 2) t0
    calc t ^ 3 = t * t ^ 2 := by ring
      _ ≤ _ := this
  have p : 0 ≤ t * s ^ 2 := by positivity
  have e : t * (1.6 * s) ^ 2 = 2.56 * (t * s ^ 2) := by ring
  rw [e] at c
  linarith

/-- The bound of the sine, from the passed quotient. `Y = |y|`, `T = |θ|`. -/
noncomputable def angS (v Y T : ℝ) : ℝ := (v * (1 + 15 / 2 ^ 53) + 1 / 2 ^ 90) * Y + 4 / 2 ^ 68 * (Y + T)

private lemma angS_small {v Y T : ℝ} (v1 : v ≤ 1 / 2 ^ 45) (Y0 : 0 ≤ Y) (Y1 : Y ≤ 13 / 4)
    (T1 : T ≤ 13 / 4) : angS v Y T ≤ 1 / 2 ^ 42 := by
  unfold angS
  have h1 : v * Y ≤ 1 / 2 ^ 45 * (13 / 4) := mul_le_mul v1 Y1 Y0 (by norm_num)
  linarith

private lemma ang_end {v Y T d : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1 / 2 ^ 45) (Y0 : 0 ≤ Y) (Y1 : Y ≤ 13 / 4)
    (T0 : 0 ≤ T) (T1 : T ≤ 13 / 4) (d0 : 0 ≤ d) (tri : Y ≤ T + d) (h : d * (1 - angS v Y T ^ 2) ≤ angS v Y T) :
    d ≤ (v * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 64) * T := by
  have s1 := angS_small (T := T) v1 Y0 Y1 T1
  have s0 : 0 ≤ angS v Y T := by unfold angS; positivity
  have h1 : angS v Y T ^ 2 ≤ 1 / 2 ^ 84 := by
    have := mul_le_mul s1 s1 s0 (by norm_num)
    rw [sq]; linarith
  have h2 := mul_le_mul_of_nonneg_left h1 d0
  have h3 : d * (1 - 1 / 2 ^ 84) ≤ angS v Y T := by linarith
  unfold angS at h3
  clear h h1 h2 s0 s1
  have a1 := mul_le_mul_of_nonneg_left tri v0
  have a2 := mul_le_mul_of_nonneg_right v1 d0
  have a3 := mul_nonneg v0 T0
  have a4 : d * (1 - 1 / 2 ^ 43) ≤ (v * (1 + 15 / 2 ^ 53) + 9 / 2 ^ 68) * T := by linarith
  have a5 := mul_le_mul_of_nonneg_right v1 T0
  linarith

/-- From the rounded quotient `D` back to the sine. -/
private lemma ang_back {N H D z ρ sn v Y T : ℝ} (Y0 : 0 ≤ Y) (T0 : 0 ≤ T) (v0 : 0 ≤ v) (ρ1 : 1 ≤ ρ)
    (hN : |N - ρ * sn| ≤ 2.8 / 2 ^ 68 * (ρ * (Y + T))) (hH : |N| ≤ (1 + 1 / 2 ^ 53) * |H|)
    (z0 : 0 < z) (hz : z ≤ (1 + 5 / 2 ^ 53) * ρ) (hD : |D - H / z| ≤ 1 / 2 ^ 53 * |H / z| + etaMin / 2)
    (hv : |D| ≤ (v + etaMin) * (1 + 2 / 2 ^ 53) * Y) (hη : etaMin ≤ 1 / 2 ^ 100 * Y) : |sn| ≤ angS v Y T := by
  have η0 := etaMin_pos
  have h1 := tri_diff (H / z) D
  rw [abs_sub_comm] at h1
  have h2 := mul_le_mul_of_nonneg_right eta100 Y0
  have vY := mul_nonneg v0 Y0
  have q0 := abs_nonneg (H / z)
  have D0 := abs_nonneg D
  have hq : |H / z| ≤ (v * (1 + 8 / 2 ^ 53) + 1 / 2 ^ 95) * Y := by
    have h3 : |H / z| ≤ (|D| + etaMin / 2) * (1 + 2 / 2 ^ 53) := by linarith
    linarith
  have e : |H| = |H / z| * z := by
    rw [abs_div, abs_of_pos z0, div_mul_cancel₀ _ z0.ne']
  have h4 : |H| ≤ (v * (1 + 8 / 2 ^ 53) + 1 / 2 ^ 95) * Y * ((1 + 5 / 2 ^ 53) * ρ) := by
    rw [e]; exact mul_le_mul hq hz z0.le (by positivity)
  have h5 := tri_diff (ρ * sn) N
  rw [abs_sub_comm] at h5
  have ρ0 : 0 < ρ := by linarith
  refine le_of_mul_le_mul_left (a := ρ) ?_ ρ0
  have e2 : ρ * |sn| = |ρ * sn| := by rw [abs_mul, abs_of_pos ρ0]
  rw [e2]
  unfold angS
  have b1 : 0 ≤ v * Y * ρ := by positivity
  have b2 : 0 ≤ Y * ρ := by positivity
  have b3 : 0 ≤ T * ρ := by positivity
  linarith

/-! ### Products and sums of pairs near given numbers -/

private lemma near_prod {P Q : Pr} (hP : P.Ok) (hQ : Q.Ok) {a b A R : ℝ} (A0 : 0 ≤ A) (R0 : 0 ≤ R)
    (ha : |P.val - a| ≤ 1 / 2 ^ 68 * A) (aA : |a| ≤ A) (hb : |Q.val - b| ≤ 1 / 2 ^ 71 * R) (bR : |b| ≤ R)
    (hi : A * R ≤ 100) (hη : 2 * etaMin ≤ 1 / 2 ^ 80 * (A * R)) :
    (pmul M P Q).Ok ∧ |(pmul M P Q).val - a * b| ≤ 1.3 / 2 ^ 68 * (A * R) ∧
      |(pmul M P Q).val| ≤ 1.1 * (A * R) ∧ |(pmul M P Q).h.val| ≤ big := by
  have G0 := mul_nonneg A0 R0
  have B := big1000
  have Pb : |P.val| ≤ (1 + 1 / 2 ^ 68) * A := by have := tri_diff P.val a; linarith
  have Qb : |Q.val| ≤ (1 + 1 / 2 ^ 71) * R := by have := tri_diff Q.val b; linarith
  have PQ : |P.val * Q.val| ≤ 1.01 * (A * R) := by
    rw [abs_mul]
    have := mul_le_mul Pb Qb (abs_nonneg _) (mul_nonneg (by norm_num) A0)
    linarith
  have err : |P.val * Q.val - a * b| ≤ 1.2 / 2 ^ 68 * (A * R) := by
    have e : P.val * Q.val - a * b = (P.val - a) * Q.val + a * (Q.val - b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ha Qb (abs_nonneg _) (mul_nonneg (by norm_num) A0)
    have h2 := mul_le_mul aA hb (abs_nonneg _) A0
    linarith
  have hh : |P.h.val * Q.h.val| ≤ big := by
    rw [abs_mul]
    have h1 := mul_le_mul (Pr.abs_h_le_val hP.small) (Pr.abs_h_le_val hQ.small) (abs_nonneg _) (by positivity)
    rw [abs_mul] at PQ
    linarith
  obtain ⟨ok, e⟩ := pmul_ok (M := M) hP hQ hh
  rw [hu2] at e
  have ab : |a * b| ≤ A * R := by
    rw [abs_mul]; exact mul_le_mul aA bR (abs_nonneg _) A0
  have near : |(pmul M P Q).val - a * b| ≤ 1.3 / 2 ^ 68 * (A * R) := by
    have := abs_sub_le (pmul M P Q).val (P.val * Q.val) (a * b)
    linarith
  have size : |(pmul M P Q).val| ≤ 1.1 * (A * R) := by
    have := tri_diff (pmul M P Q).val (a * b)
    linarith
  refine ⟨ok, near, size, ?_⟩
  have := Pr.abs_h_le_val ok.small
  linarith

private lemma near_add {m n : Pr} (hm : m.Ok) (hn : n.Ok) (bm : |m.h.val| ≤ big) (bn : |n.h.val| ≤ big)
    {a b G1 G2 : ℝ} (e1 : |m.val - a| ≤ 1.3 / 2 ^ 68 * G1) (s1 : |m.val| ≤ 1.1 * G1)
    (e2 : |n.val - b| ≤ 1.3 / 2 ^ 68 * G2) (s2 : |n.val| ≤ 1.1 * G2) :
    (padd M m n).Ok ∧ |(padd M m n).val - (a + b)| ≤ 1.4 / 2 ^ 68 * (G1 + G2) := by
  obtain ⟨ok, e⟩ := padd_ok (M := M) hm hn bm bn
  rw [hu2] at e
  refine ⟨ok, ?_⟩
  have h1 := abs_nonneg m.val
  have h2 := abs_nonneg n.val
  have h3 : (padd M m n).val - (a + b)
      = ((padd M m n).val - (m.val + n.val)) + ((m.val - a) + (n.val - b)) := by ring
  rw [h3]
  have h4 := abs_add_le ((padd M m n).val - (m.val + n.val)) ((m.val - a) + (n.val - b))
  have h5 := abs_add_le (m.val - a) (n.val - b)
  linarith

/-! ### `fc_angle` -/

/-- The two sums of `fc_angle`: they are near `ρ sin (y - θ)` and `ρ cos (y - θ)`. -/
private lemma angle_sums {X Y S C : Pr} {y θ ρ : ℝ} (Xok : X.Ok) (Yok : Y.Ok) (Sok : S.Ok) (Cok : C.Ok)
    (ρ1 : 1 ≤ ρ) (ρ3 : ρ ≤ 3) (θb : |θ| ≤ 13 / 4) (yb : |y| ≤ 13 / 4) (ylo : (2 : ℝ) ^ (-900 : ℤ) ≤ |y|)
    (eS : |S.val - Real.sin y| ≤ 1 / 2 ^ 68 * |Real.sin y|) (eC : |C.val - Real.cos y| ≤ 1 / 2 ^ 68 * |Real.cos y|)
    (eX : |X.val - ρ * Real.cos θ| ≤ 1 / 2 ^ 71 * ρ) (eY : |Y.val - ρ * Real.sin θ| ≤ 1 / 2 ^ 71 * (ρ * (|y| + |θ|))) :
    ((padd M (pmul M S X) (pneg (pmul M C Y))).Ok ∧
      |(padd M (pmul M S X) (pneg (pmul M C Y))).val - ρ * Real.sin (y - θ)| ≤ 2.8 / 2 ^ 68 * (ρ * (|y| + |θ|))) ∧
    ((padd M (pmul M C X) (pmul M S Y)).Ok ∧
      |(padd M (pmul M C X) (pmul M S Y)).val - ρ * Real.cos (y - θ)| ≤ 1 / 4 * ρ) := by
  have y0 := abs_nonneg y
  have t0 := abs_nonneg θ
  have ρ0 : 0 ≤ ρ := by linarith
  have η9 := eta900
  have η0 := etaMin_pos
  have yρ : |y| ≤ |y| * ρ := by have := mul_le_mul_of_nonneg_left ρ1 y0; linarith
  have tρ : 0 ≤ ρ * |θ| := by positivity
  have yρ' : |y| * ρ ≤ 13 / 4 * 3 := mul_le_mul yb ρ3 ρ0 (by norm_num)
  have tρ' : ρ * |θ| ≤ 3 * (13 / 4) := mul_le_mul ρ3 θb t0 (by norm_num)
  have η1 : 2 * etaMin ≤ 1 / 2 ^ 80 * |y| := by linarith
  have η2 : 2 * etaMin ≤ 1 / 2 ^ 80 := by linarith [eta100]
  have sy : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs
  have sy1 := Real.abs_sin_le_one y
  have cy1 := Real.abs_cos_le_one y
  have xR : |ρ * Real.cos θ| ≤ ρ := by
    rw [abs_mul, abs_of_nonneg ρ0]
    have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) ρ0; linarith
  have yR : |ρ * Real.sin θ| ≤ ρ * (|y| + |θ|) := by
    rw [abs_mul, abs_of_nonneg ρ0]
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_le_abs (x := θ)).trans (by linarith)) ρ0
  have R7 : ρ * (|y| + |θ|) ≤ 7 * ρ := by
    have := mul_le_mul_of_nonneg_left (show |y| + |θ| ≤ 7 by linarith) ρ0; linarith
  constructor
  · obtain ⟨o1, a1, b1, c1⟩ := near_prod (M := M) (P := S) (Q := X) (A := |y|) (R := ρ) Sok Xok y0 ρ0
      (by linarith) sy eX xR (by linarith) (by linarith)
    obtain ⟨o2, a2, b2, c2⟩ := near_prod (M := M) (P := C) (Q := Y) (A := 1) (R := ρ * (|y| + |θ|)) Cok Yok zero_le_one
      (by positivity) (by linarith) cy1 eY yR (by linarith) (by linarith)
    have e : (pneg (pmul M C Y)).val - -(Real.cos y * (ρ * Real.sin θ))
        = -((pmul M C Y).val - Real.cos y * (ρ * Real.sin θ)) := by rw [pneg_val]; ring
    obtain ⟨o3, a3⟩ := near_add (M := M) o1 (pneg_ok o2) c1
      (by change |(pmul M C Y).h.neg.val| ≤ big; rw [val_neg, abs_neg]; exact c2) a1 b1
      (b := -(Real.cos y * (ρ * Real.sin θ))) (by rw [e, abs_neg]; exact a2) (by rw [pneg_val, abs_neg]; exact b2)
    refine ⟨o3, ?_⟩
    have e2 : ρ * Real.sin (y - θ) = Real.sin y * (ρ * Real.cos θ) + -(Real.cos y * (ρ * Real.sin θ)) := by
      rw [Real.sin_sub]; ring
    rw [e2]
    refine a3.trans ?_
    linarith
  · obtain ⟨o1, a1, b1, c1⟩ := near_prod (M := M) (P := C) (Q := X) (A := 1) (R := ρ) Cok Xok zero_le_one ρ0
      (by linarith) cy1 eX xR (by linarith) (by linarith)
    obtain ⟨o2, a2, b2, c2⟩ := near_prod (M := M) (P := S) (Q := Y) (A := 1) (R := 7 * ρ) Sok Yok zero_le_one
      (by linarith) (by linarith) sy1 (by linarith) (yR.trans R7) (by linarith) (by linarith)
    obtain ⟨o3, a3⟩ := near_add (M := M) o1 o2 c1 c2 a1 b1 a2 b2
    refine ⟨o3, ?_⟩
    have e2 : ρ * Real.cos (y - θ) = Real.cos y * (ρ * Real.cos θ) + Real.sin y * (ρ * Real.sin θ) := by
      rw [Real.cos_sub]; ring
    rw [e2]
    refine a3.trans ?_
    linarith

/-- A pair with a positive first number stands for a positive number. -/
private lemma val_pos_of_h {p : Pr} (hp : p.Ok) (h : 0 < p.h.val) : 0 < p.val := by
  have h1 := hp.small
  rw [abs_of_pos h, hu] at h1
  have h2 := (abs_le.1 h1).1
  unfold Pr.val; linarith

/-- **`fc_angle`.** `X`, `Y` are near `ρ cos θ`, `ρ sin θ`, and `size` is near `ρ`. If the entry `y` passes, then it is
near `θ`. The hypothesis `near` shuts out a difference of `2π`. -/
theorem angle_spec (hS : TheoremSC M) {X Y : Pr} {size y lim : Float64Val} {ρ θ : ℝ} (hl : Lim lim) (Xok : X.Ok)
    (Yok : Y.Ok) (ρ1 : 1 ≤ ρ) (ρ3 : ρ ≤ 3) (θb : |θ| ≤ 13 / 4) (fy : y.IsFin)
    (ylo : (2 : ℝ) ^ (-900 : ℤ) ≤ |y.val|) (near : |y.val| ≤ 13 / 4 → |y.val - θ| ≤ 5)
    (eX : |X.val - ρ * Real.cos θ| ≤ 1 / 2 ^ 71 * ρ)
    (eY : |Y.val - ρ * Real.sin θ| ≤ 1 / 2 ^ 71 * (ρ * (|y.val| + |θ|)))
    (fs : size.IsFin) (es : |size.val - ρ| ≤ 5 / 2 ^ 53 * ρ)
    (h : (judge (fc_angle M X Y size y) lim).code = .pass) :
    Claim (judge (fc_angle M X Y size y) lim).v lim |y.val - θ| |θ| := by
  have no : (judge Float64Val.posInf lim).code ≠ .pass := fun h' => not_posInf_le hl.fin (judge_v hl.fin h').1
  revert h
  unfold fc_angle
  by_cases c1 : ¬ y.abs.le (lit M (315 / 100))
  · rw [if_pos c1]; exact fun h => absurd h no
  rw [if_neg c1]
  push Not at c1
  obtain ⟨l1, l2⟩ := Common.lit_val M (x := 315 / 100) (by
    rw [abs_of_pos (by norm_num)]; exact le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have yb : |y.val| ≤ 13 / 4 := by
    refine (abs_le_fin l1 c1).2.trans ((le_abs_self _).trans ?_)
    rw [l2]
    refine abs_rn_le_of_abs_le M ?_ (by rw [abs_of_pos (by norm_num)]; norm_num)
    have h := (isFloat64_dyadic (m := 13) (e := -2) (by norm_num) (by norm_num) (by norm_num)).1
    have e : ((13 : ℤ) : ℝ) * (2 : ℝ) ^ (-2 : ℤ) = 13 / 4 := by norm_num
    rwa [e] at h
  have y0 : 0 < |y.val| := lt_of_lt_of_le (pos2 _) ylo
  cases e : fc_SC M y with
  | none => exact fun h => absurd h no
  | some p =>
    obtain ⟨S, C⟩ := p
    dsimp only
    obtain ⟨Sok, Cok, -, -, rs, rc, -⟩ := hS y fy (yb.trans (by norm_num)) S C e
    have e68 : (2 : ℝ) ^ (-68 : ℤ) = 1 / 2 ^ 68 := by norm_num
    rw [e68] at rs rc
    obtain ⟨⟨Nok, Nerr⟩, ⟨Pok, Perr⟩⟩ := angle_sums (M := M) Xok Yok Sok Cok ρ1 ρ3 θb yb ylo rs rc eX eY
    set N := padd M (pmul M S X) (pneg (pmul M C Y))
    set P := padd M (pmul M C X) (pmul M S Y)
    set D := M.div_rn N.h size with hD
    by_cases c2 : ¬ (float64Zero.lt P.h ∧ D.abs.le (fc_pow2 M (-30)))
    · rw [if_pos c2]; exact fun h => absurd h no
    rw [if_neg c2]
    push Not at c2
    intro h
    obtain ⟨c3, c4⟩ := c2
    have Ppos := val_pos_of_h Pok (by simpa [val_float64Zero] using (lt_fin isFin_float64Zero Pok.fh).1 c3)
    have fD := (abs_le_fin (fc_pow2_exact (M := M) (by norm_num) (by norm_num)).1 c4).1
    have cosb : -(1 / 2) < Real.cos (y.val - θ) := by
      by_contra c
      have := mul_le_mul_of_nonneg_left (not_lt.1 c) (show 0 ≤ ρ by linarith)
      have := (abs_le.1 Perr).2
      linarith
    obtain ⟨s1, s2⟩ := abs_le.1 es
    have z0 : 0 < size.val := by linarith
    have Derr := div_err (M := M) Nok.fh fs fD
    obtain ⟨-, ev, fv, v0, vl, -, q⟩ := vq hl (nonNegOrInf_abs _) (isFin_abs_iff.2 fy) (by rw [val_abs]; exact y0) h
    rw [ev]
    rw [val_abs, val_abs] at q
    set v := (M.div_rn D.abs y.abs).val with hv
    have v1 : v ≤ 1 / 2 ^ 45 := by
      have := vl.trans hl.near
      have e45 : (2 : ℝ) ^ (-45 : ℤ) = 1 / 2 ^ 45 := by norm_num
      rwa [e45] at this
    have hH := val_le Nok.small
    rw [hu] at Derr hH q
    have t0 := abs_nonneg θ
    have T1 : |θ| ≤ 13 / 4 := θb
    have hs : |Real.sin (y.val - θ)| ≤ angS v |y.val| |θ| := by
      refine ang_back (N := N.val) (H := N.h.val) (D := D.val) (z := size.val) (ρ := ρ) y0.le t0 v0 ρ1 Nerr hH z0
        (by linarith) Derr ?_ ?_
      · refine q.trans (le_of_eq ?_); ring
      · have := eta900
        have := mul_le_mul_of_nonneg_left ylo (show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity)
        linarith
    have sm := angS_small (T := |θ|) v1 y0.le yb T1
    have d1 := ang_sin (near yb) hs (sm.trans (by norm_num)) cosb
    have d2 := ang_end v0 v1 y0.le yb t0 T1 (abs_nonneg _) (by have := tri_diff y.val θ; linarith) d1
    refine mkClaim fv v0 vl d2 t0 ?_ ?_
    · have e30 : (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 := by norm_num
      rw [e30]; norm_num
    · have e64 : (2 : ℝ) ^ (-64 : ℤ) = 1 / 2 ^ 64 := by norm_num
      rw [e64]

/-! ### `atan2`, `angle` -/

private lemma size_fwd {a b : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (ha : |a.val| ≤ 3) (hb : |b.val| ≤ 3) :
    (size_of M a b).IsFin := by
  have om : (100 : ℝ) ≤ omegaMax := le_trans (by norm_num) ten_pow_100_le_omegaMax
  have key : ∀ x : Float64Val, x.IsFin → |x.val| ≤ 3 → (M.mul_rn x x).IsFin ∧ |(M.mul_rn x x).val| ≤ 10 := by
    intro x fx hx
    have h1 : |x.val * x.val| ≤ 9 := by
      rw [abs_mul]
      have := mul_le_mul hx hx (abs_nonneg _) (by norm_num)
      linarith
    have f := mul_fin (M := M) fx fx (by linarith)
    refine ⟨f, ?_⟩
    rw [mul_rn_val M f]
    exact abs_rn_le_of_abs_le M (by simpa using isFloat64Unbounded_int (n := 10) (by norm_num)) (by linarith)
  obtain ⟨f1, s1⟩ := key a fa ha
  obtain ⟨f2, s2⟩ := key b fb hb
  have h1 : |(M.mul_rn a a).val + (M.mul_rn b b).val| ≤ 20 := by
    have := abs_add_le (M.mul_rn a a).val (M.mul_rn b b).val
    linarith
  have f3 := add_fin (M := M) f1 f2 (by linarith)
  have p1 : 0 ≤ (M.mul_rn a a).val := by rw [mul_rn_val M f1]; exact rn_nonneg M (mul_self_nonneg _)
  have p2 : 0 ≤ (M.mul_rn b b).val := by rw [mul_rn_val M f2]; exact rn_nonneg M (mul_self_nonneg _)
  have p3 : 0 ≤ (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val := by
    rw [add_rn_val M f3]; exact rn_nonneg M (add_nonneg p1 p2)
  have s3 : (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val ≤ 25 := by
    rw [add_rn_val M f3]
    exact rn_le_of_le M (by simpa using isFloat64Unbounded_int (n := 25) (by norm_num))
      (by have := (abs_le.1 h1).2; linarith)
  unfold size_of
  rw [sqrt_rn_finite M f3 p3, roundRNVal_isFin_iff]
  refine abs_rn_le_omegaMax M ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have : Real.sqrt (M.add_rn (M.mul_rn a a) (M.mul_rn b b)).val ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  linarith

private lemma norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk, sq, sq]

private lemma sqrt_move (a b c d : ℝ) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  rw [← norm_mk, ← norm_mk]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  exact Complex.norm_le_abs_re_add_abs_im _

/-- The angle: its size, and the point in polar form. -/
private lemma trueAngle_facts (X Y : ℝ) (s : Bool) : |trueAngle X Y s| ≤ Real.pi ∧
    Real.sqrt (X ^ 2 + Y ^ 2) * Real.cos (trueAngle X Y s) = X ∧
    Real.sqrt (X ^ 2 + Y ^ 2) * Real.sin (trueAngle X Y s) = Y := by
  have c0 := Complex.norm_mul_cos_arg ⟨X, Y⟩
  have s0 := Complex.norm_mul_sin_arg ⟨X, Y⟩
  rw [norm_mk] at c0 s0
  unfold trueAngle
  by_cases c : Y = 0 ∧ X < 0 ∧ s = true
  · rw [if_pos c]
    obtain ⟨rfl, x0, -⟩ := c
    have e : Complex.arg ⟨X, 0⟩ = Real.pi := Complex.arg_ofReal_of_neg x0
    rw [e] at c0 s0
    refine ⟨by rw [abs_neg, abs_of_pos Real.pi_pos], by rw [Real.cos_neg]; exact c0, ?_⟩
    rw [Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
  · rw [if_neg c]
    exact ⟨Complex.abs_arg_le_pi _, c0, s0⟩

/-- The sign bits of `Y` and `y` agree: then `y` and the angle are on the same side of 0. -/
private lemma same_side {X Y y : Float64Val} {sY sy : Bool} (hY : SignBit sY Y) (hy : SignBit sy y) (e : sy = sY)
    (hX : Y.val = 0 → X.val < 0) :
    (0 ≤ y.val ∧ 0 ≤ trueAngle X.val Y.val sY) ∨ (y.val ≤ 0 ∧ trueAngle X.val Y.val sY ≤ 0) := by
  subst e
  cases sy with
  | true =>
    right
    have h1 : y.val ≤ 0 := by
      by_contra c; exact absurd (hy.2 (not_le.1 c)) (by simp)
    have h2 : Y.val ≤ 0 := by
      by_contra c; exact absurd (hY.2 (not_le.1 c)) (by simp)
    refine ⟨h1, ?_⟩
    unfold trueAngle
    rcases eq_or_lt_of_le h2 with h | h
    · rw [if_pos ⟨h, hX h, rfl⟩]; linarith [Real.pi_pos]
    · rw [if_neg (fun c => h.ne c.1)]
      exact (Complex.arg_neg_iff.2 h).le
  | false =>
    left
    have h1 : 0 ≤ y.val := by
      by_contra c; exact absurd (hy.1 (not_le.1 c)) (by simp)
    have h2 : 0 ≤ Y.val := by
      by_contra c; exact absurd (hY.1 (not_le.1 c)) (by simp)
    refine ⟨h1, ?_⟩
    unfold trueAngle
    rw [if_neg (fun c => by cases c.2.2)]
    exact Complex.arg_nonneg_iff.2 h2

private lemma not_small {y : Float64Val} (fy : y.IsFin) (c : ¬ y.abs.lt (fc_pow2 M (-900))) :
    (2 : ℝ) ^ (-900 : ℤ) ≤ |y.val| := by
  obtain ⟨f, v⟩ := fc_pow2_exact (M := M) (n := -900) (by norm_num) (by norm_num)
  rw [lt_fin (isFin_abs_iff.2 fy) f, v, val_abs] at c
  exact not_lt.1 c

private lemma fin_of {z : Float64Val} (h1 : z ≠ .nan) (h2 : ¬ float64One.lt z.abs) : z.IsFin ∧ |z.val| ≤ 1 := by
  have f : z.IsFin := by
    cases z with
    | finite x hx => trivial
    | posInf => exact absurd (by simp [float64One, Float64Val.abs, Float64Val.lt]) h2
    | negInf => exact absurd (by simp [float64One, Float64Val.abs, Float64Val.lt]) h2
    | nan => exact absurd rfl h1
  rw [lt_fin isFin_float64One (isFin_abs_iff.2 f), val_abs, val_float64One] at h2
  exact ⟨f, not_lt.1 h2⟩

/-- The last step of `atan_at`: the scaled point. -/
private lemma atan_main (hS : TheoremSC M) {X Y y lim : Float64Val} {sY : Bool} (hl : Lim lim) (fX : X.IsFin)
    (fY : Y.IsFin) (fy : y.IsFin) (h0 : X.val ≠ 0 ∨ Y.val ≠ 0) (ylo : (2 : ℝ) ^ (-900 : ℤ) ≤ |y.val|)
    (side : (0 ≤ y.val ∧ 0 ≤ trueAngle X.val Y.val sY) ∨ (y.val ≤ 0 ∧ trueAngle X.val Y.val sY ≤ 0)) {e : ℤ}
    (he : e = fc_ex (fc_max X.abs Y.abs))
    (h : (judge (fc_angle M (Pr.of (fc_ldexp M X (-e))) (Pr.of (fc_ldexp M Y (-e)))
      (size_of M (fc_ldexp M X (-e)) (fc_ldexp M Y (-e))) y) lim).code = .pass) :
    Claim (judge (fc_angle M (Pr.of (fc_ldexp M X (-e))) (Pr.of (fc_ldexp M Y (-e)))
      (size_of M (fc_ldexp M X (-e)) (fc_ldexp M Y (-e))) y) lim).v lim
      |y.val - trueAngle X.val Y.val sY| |trueAngle X.val Y.val sY| := by
  obtain ⟨e', ee, -, -, fa, fb, ea, eb, ba, bb, one⟩ := scaled (M := M) fX fY h0
  obtain rfl : e = e' := he.trans ee
  obtain ⟨tpi, tc, ts⟩ := trueAngle_facts X.val Y.val sY
  rw [hypot_scale X.val Y.val e] at tc ts
  set θ := trueAngle X.val Y.val sY
  set a := fc_ldexp M X (-e)
  set b := fc_ldexp M Y (-e)
  set a0 := X.val * (2 : ℝ) ^ (-e) with ha0
  set b0 := Y.val * (2 : ℝ) ^ (-e) with hb0
  set ρ := Real.sqrt (a0 ^ 2 + b0 ^ 2) with hρ
  have one2 : (2 : ℝ) ^ e * (2 : ℝ) ^ (-e) = 1 := by rw [mul2, add_neg_cancel, zpow_zero]
  have tc' : ρ * Real.cos θ = a0 := by rw [ha0, ← tc]; linear_combination (-(ρ * Real.cos θ)) * one2
  have ts' : ρ * Real.sin θ = b0 := by rw [hb0, ← ts]; linear_combination (-(ρ * Real.sin θ)) * one2
  have ρ1 : 1 ≤ ρ := by
    refine Real.le_sqrt_of_sq_le ?_
    rcases one with h | h
    · have := mul_le_mul h h zero_le_one (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      have := sq_nonneg b0
      nlinarith
    · have := mul_le_mul h h zero_le_one (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      have := sq_nonneg a0
      nlinarith
  have ρ3 : ρ ≤ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h1 := mul_le_mul ba ba (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul bb bb (abs_nonneg _) (by norm_num)
    rw [abs_mul_abs_self] at h1 h2
    nlinarith
  have η0 := etaMin_pos
  have η1 := eta100
  have η9 := eta900
  have t0 := abs_nonneg θ
  have y0 := abs_nonneg y.val
  have pi1 := Real.pi_lt_d2
  have θb : |θ| ≤ 13 / 4 := by linarith
  have sa : |a.val| ≤ 3 := by have := tri_diff a.val a0; linarith
  have sb : |b.val| ≤ 3 := by have := tri_diff b.val b0; linarith
  have fs : (size_of M a b).IsFin := size_fwd fa fb sa sb
  obtain ⟨-, -, -, se⟩ := size_spec fs
  have mv := sqrt_move a.val b.val a0 b0
  rw [← hρ] at mv
  set R := Real.sqrt (a.val ^ 2 + b.val ^ 2)
  have es : |(size_of M a b).val - ρ| ≤ 5 / 2 ^ 53 * ρ := by
    have h1 := abs_sub_le (size_of M a b).val R ρ
    have h2 := (abs_le.1 mv).2
    have h3 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 ^ 100 := by
      have h := le2 (show (-500 : ℤ) ≤ -100 by norm_num)
      have e : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
      rwa [e] at h
    rw [hu] at se
    linarith
  refine angle_spec hS hl (Pr.ok_of fa) (Pr.ok_of fb) ρ1 ρ3 θb fy ylo (fun yb => ?_) ?_ ?_ fs es h
  · obtain ⟨y1, y2⟩ := abs_le.1 yb
    obtain ⟨t1, t2⟩ := abs_le.1 θb
    rw [abs_le]
    rcases side with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [Pr.val_of, tc']; linarith
  · rw [Pr.val_of, ts']
    have h1 := mul_le_mul_of_nonneg_right ρ1 (add_nonneg y0 t0)
    linarith

theorem row_angle (hS : TheoremSC M) : RowAngle M := by
  intro X Y y lim sX sY sy hl _ hY hy
  unfold atan_at
  by_cases c1 : X = .nan ∨ Y = .nan
  · simp only [if_pos c1]
    refine ⟨fun h => absurd h accept_not_pass, fun _ hf => ?_⟩
    rcases c1 with c | c
    · rw [c] at hf; exact hf.1.elim
    · rw [c] at hf; exact hf.2.elim
  simp only [if_neg c1]
  by_cases c2 : ¬ X.IsFin ∨ ¬ Y.IsFin
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  have fX : X.IsFin := by by_contra c; exact c2 (Or.inl c)
  have fY : Y.IsFin := by by_contra c; exact c2 (Or.inr c)
  by_cases c3 : ¬ y.IsFin
  · simp only [if_pos c3]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c3]
  have fy : y.IsFin := not_not.1 c3
  have zero_case : ∀ x : ℝ, 0 ≤ x → trueAngle x 0 sY = 0 := by
    intro x hx
    unfold trueAngle
    rw [if_neg (fun c => not_lt.2 hx c.2.1)]
    exact Complex.arg_ofReal_of_nonneg hx
  have done : 0 ≤ X.val → Y.val = 0 → y.val = 0 →
      Claim float64Zero lim |y.val - trueAngle X.val Y.val sY| |trueAngle X.val Y.val sY| := by
    intro h1 h2 h3
    rw [h2, h3, zero_case _ h1]
    exact claim_zero hl (by rw [sub_self, abs_zero]) (abs_nonneg _)
  by_cases c4 : feq Y float64Zero ∧ feq X float64Zero
  · simp only [if_pos c4]
    by_cases c5 : sX = false ∧ feq y float64Zero
    · simp only [if_pos c5]
      exact ⟨fun _ => ⟨fX, fY, fy, done (feq_zero_iff.1 c4.2).2.ge (feq_zero_iff.1 c4.1).2 (feq_zero_iff.1 c5.2).2⟩,
        fun h => by cases h⟩
    · simp only [if_neg c5]
      exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c4]
  by_cases c5 : feq Y float64Zero ∧ float64Zero.lt X
  · simp only [if_pos c5]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨a, b⟩ := exactly_pass h
    rw [b]
    have x0 := (lt_fin isFin_float64Zero fX).1 c5.2
    rw [val_float64Zero] at x0
    exact ⟨fX, fY, fy, done x0.le (feq_zero_iff.1 c5.1).2 (feq_zero_iff.1 a).2⟩
  simp only [if_neg c5]
  by_cases c6 : y.abs.lt (fc_pow2 M (-900))
  · simp only [if_pos c6]
    split_ifs <;> exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c6]
  by_cases c7 : sy ≠ sY
  · simp only [if_pos c7]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c7]
  refine ⟨fun h => ⟨fX, fY, fy, ?_⟩, fun h => absurd h judge_not_nf⟩
  have h0 : X.val ≠ 0 ∨ Y.val ≠ 0 := by
    by_contra c
    push Not at c
    exact c4 ⟨feq_zero_iff.2 ⟨fY, c.2⟩, feq_zero_iff.2 ⟨fX, c.1⟩⟩
  have hX : Y.val = 0 → X.val < 0 := by
    intro hY0
    by_contra c
    rcases eq_or_lt_of_le (not_lt.1 c) with h1 | h1
    · exact c4 ⟨feq_zero_iff.2 ⟨fY, hY0⟩, feq_zero_iff.2 ⟨fX, h1.symm⟩⟩
    · exact c5 ⟨feq_zero_iff.2 ⟨fY, hY0⟩, (lt_fin isFin_float64Zero fX).2 (by rwa [val_float64Zero])⟩
  exact atan_main hS hl fX fY fy h0 (not_small fy c6) (same_side hY hy (not_not.1 c7) hX) rfl h

/-! ### `acos`, `asin` -/

private lemma pmul_zero {a b : Pr} (ha : a.Ok) (hb : b.Ok) (h1 : a.h.val * b.h.val = 0) (h2 : a.h.val * b.l.val = 0)
    (h3 : a.l.val * b.h.val = 0) : (pmul M a b).h.IsFin ∧ (pmul M a b).h.val = 0 := by
  have om := omegaMax_nonneg
  obtain ⟨pok, -, pv⟩ := fc_prod_ok (M := M) ha.fh hb.fh (by rw [h1, abs_zero]; exact om)
  have pv := pv (Or.inl h1)
  rw [h1] at pv
  have fp := pok.fh
  have ph : (fc_prod M a.h b.h).h.val = 0 := by
    rw [fc_prod_h] at fp ⊢
    rw [mul_rn_val M fp, h1, rn_zero]
  have pl : (fc_prod M a.h b.h).l.val = 0 := by
    unfold Pr.val at pv; linarith
  have f1 := mul_fin (M := M) ha.fh hb.fl (by rw [h2, abs_zero]; exact om)
  have v1 : (M.mul_rn a.h b.l).val = 0 := by rw [mul_rn_val M f1, h2, rn_zero]
  have f2 := fma_fin (M := M) ha.fl hb.fh f1 (by rw [h3, v1, add_zero, abs_zero]; exact om)
  have v2 : (M.fma_rn a.l b.h (M.mul_rn a.h b.l)).val = 0 := by
    rw [fma_rn_val M f2, h3, v1, add_zero, rn_zero]
  have f3 := add_fin (M := M) pok.fl f2 (by rw [pl, v2, add_zero, abs_zero]; exact om)
  have v3 : (M.add_rn (fc_prod M a.h b.h).l (M.fma_rn a.l b.h (M.mul_rn a.h b.l))).val = 0 := by
    rw [add_rn_val M f3, pl, v2, add_zero, rn_zero]
  have f4 := add_fin (M := M) pok.fh f3 (by rw [ph, v3, add_zero, abs_zero]; exact om)
  rw [pmul_eq, fc_sum_h]
  exact ⟨f4, by rw [add_rn_val M f4, ph, v3, add_zero, rn_zero]⟩

/-- A double inside `(-1, 1)` keeps a distance from the ends. -/
private lemma one_sub_lo {x : Float64Val} (fx : x.IsFin) (h : |x.val| < 1) : 1 / 2 ^ 53 ≤ 1 - |x.val| := by
  by_cases c : 1 / 2 ≤ |x.val|
  · have fa := isFin_abs_iff.2 fx
    have r := isFloat64Unbounded_val fa
    rw [val_abs] at r
    obtain ⟨n, hn⟩ := dyad53 r c
    have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [e] at hn
    rw [hn] at h ⊢
    have h1 : (n : ℝ) < ((2 ^ 53 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : n + 1 ≤ 2 ^ 53 := by exact_mod_cast h1
    have h3 : (n : ℝ) + 1 ≤ ((2 ^ 53 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  · push Not at c; linarith

/-- The pair `√((1-x)(1+x))`. -/
private lemma cofactor_spec {x : Float64Val} (fx : x.IsFin) (hx : |x.val| ≤ 1) :
    (cofactor M x).Ok ∧ |(cofactor M x).val - Real.sqrt (1 - x.val ^ 2)| ≤ 1 / 2 ^ 90 * Real.sqrt (1 - x.val ^ 2) := by
  have om : (1000 : ℝ) ≤ omegaMax := le_trans (by norm_num) ten_pow_100_le_omegaMax
  have B := big1000
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨aok, av⟩ := fc_sum_ok (M := M) (a := float64One) (b := x.neg) isFin_float64One (isFin_neg_iff.2 fx)
    (by rw [val_float64One, val_neg, abs_le]; constructor <;> linarith)
    (by rw [val_neg, abs_neg]; linarith)
  obtain ⟨bok, bv⟩ := fc_sum_ok (M := M) (a := float64One) (b := x) isFin_float64One fx
    (by rw [val_float64One, abs_le]; constructor <;> linarith) (by linarith)
  rw [val_float64One, val_neg] at av
  rw [val_float64One] at bv
  unfold cofactor
  set a := fc_sum M float64One x.neg
  set b := fc_sum M float64One x
  have qe : a.val * b.val = 1 - x.val ^ 2 := by rw [av, bv]; ring
  have parts : ∀ p : Pr, p.Ok → p.val = 0 → p.h.val = 0 ∧ p.l.val = 0 := by
    intro p hp h
    have h1 := h_le hp.small
    rw [h, abs_zero, mul_zero] at h1
    have h2 := abs_nonpos_iff.1 h1
    exact ⟨h2, by unfold Pr.val at h; rw [h2, zero_add] at h; exact h⟩
  rcases eq_or_lt_of_le hx with c | c
  · -- an end of the interval
    have q0 : a.val * b.val = 0 := by rw [qe, ← sq_abs, c]; norm_num
    obtain ⟨f, v⟩ : (pmul M a b).h.IsFin ∧ (pmul M a b).h.val = 0 := by
      rcases mul_eq_zero.1 q0 with h | h
      · obtain ⟨h1, h2⟩ := parts a aok h
        exact pmul_zero aok bok (by rw [h1, zero_mul]) (by rw [h1, zero_mul]) (by rw [h2, zero_mul])
      · obtain ⟨h1, h2⟩ := parts b bok h
        exact pmul_zero aok bok (by rw [h1, mul_zero]) (by rw [h2, mul_zero]) (by rw [h1, mul_zero])
    rw [proot_zero f v, ← qe, q0, Real.sqrt_zero, mul_zero]
    refine ⟨Pr.ok_of isFin_float64Zero, ?_⟩
    have e : (⟨float64Zero, float64Zero⟩ : Pr).val = 0 := by
      change float64Zero.val + float64Zero.val = 0
      rw [val_float64Zero, add_zero]
    rw [e, sub_zero, abs_zero]
  · have lo := one_sub_lo fx c
    set q := 1 - x.val ^ 2 with hq
    have qlo : 1 / 2 ^ 53 ≤ q := by
      have h0 := abs_nonneg x.val
      have h1 : q = (1 - |x.val|) * (1 + |x.val|) := by rw [hq, ← sq_abs]; ring
      have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + |x.val| by linarith) (show 0 ≤ 1 - |x.val| by linarith)
      rw [h1]; linarith
    have qhi : q ≤ 1 := by have := sq_nonneg x.val; linarith
    have q0 : 0 < q := lt_of_lt_of_le (by positivity) qlo
    have ab : |a.h.val * b.h.val| ≤ big := by
      rw [abs_mul]
      have h1 := mul_le_mul (Pr.abs_h_le_val aok.small) (Pr.abs_h_le_val bok.small) (abs_nonneg _) (by positivity)
      have h2 : |a.val| * |b.val| = q := by rw [← abs_mul, qe, abs_of_pos q0]
      linarith
    obtain ⟨pok, perr⟩ := pmul_ok (M := M) aok bok ab
    rw [qe, abs_of_pos q0, hu2] at perr
    set p := pmul M a b
    have η := eta_tiny.trans (le2 (show (-1000 : ℤ) ≤ -200 by norm_num))
    have e200 : (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 := by norm_num
    rw [e200] at η
    have perr2 : |p.val - q| ≤ 1 / 2 ^ 100 * q := by linarith
    obtain ⟨p1, p2⟩ := abs_le.1 perr2
    have pp : 0 < p.val := by linarith
    have hh := Pr.abs_h_sub_val pok.small
    rw [abs_of_pos pp, hu] at hh
    obtain ⟨h1, h2⟩ := abs_le.1 hh
    have hlo : (2 : ℝ) ^ (-900 : ℤ) ≤ p.h.val := by
      have h := le2 (show (-900 : ℤ) ≤ -60 by norm_num)
      have e : (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 := by norm_num
      rw [e] at h
      linarith
    obtain ⟨rok, rerr⟩ := proot_ok (M := M) pok hlo (by linarith)
    refine ⟨rok, ?_⟩
    rw [hu2] at rerr
    set r := Real.sqrt q with hr
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have rr : r * r = q := Real.mul_self_sqrt q0.le
    have up : Real.sqrt p.val ≤ r * (1 + 1 / 2 ^ 100) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have e : (r * (1 + 1 / 2 ^ 100)) ^ 2 = q * (1 + 1 / 2 ^ 100) ^ 2 := by rw [← rr]; ring
      rw [e]; linarith
    have down : r * (1 - 1 / 2 ^ 100) ≤ Real.sqrt p.val := by
      refine Real.le_sqrt_of_sq_le ?_
      have e : (r * (1 - 1 / 2 ^ 100)) ^ 2 = q * (1 - 1 / 2 ^ 100) ^ 2 := by rw [← rr]; ring
      rw [e]; linarith
    have near : |Real.sqrt p.val - r| ≤ 1 / 2 ^ 100 * r := by rw [abs_le]; constructor <;> linarith
    have := abs_sub_le (proot M p).val (Real.sqrt p.val) r
    linarith

private lemma one_size : |float64One.val - 1| ≤ 5 / 2 ^ 53 * 1 := by
  rw [val_float64One, sub_self, abs_zero]; positivity

theorem row_acos (hS : TheoremSC M) : RowAcos M := by
  intro x y lim hl
  unfold o_acos
  by_cases c1 : x = .nan ∨ float64One.lt x.abs
  · simp only [if_pos c1]
    refine ⟨fun h => absurd h accept_not_pass, fun h fx => ⟨?_, accept_nf h⟩⟩
    rcases c1 with c | c
    · rw [c] at fx; exact fx.elim
    · have := (lt_fin isFin_float64One (isFin_abs_iff.2 fx)).1 c
      rwa [val_abs, val_float64One] at this
  simp only [if_neg c1]
  obtain ⟨fx, hx⟩ := fin_of (fun h => c1 (Or.inl h)) (fun h => c1 (Or.inr h))
  by_cases c2 : ¬ y.IsFin
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  have fy : y.IsFin := not_not.1 c2
  by_cases c3 : feq x float64One ∨ y.le float64Zero
  · simp only [if_pos c3]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨⟨a1, a2⟩, b⟩ := exactly_pass h
    refine ⟨fx, hx, fy, ?_⟩
    rw [b]
    have v1 := (feq_fin isFin_float64One a1).2
    rw [val_float64One] at v1
    exact claim_zero hl (by rw [v1, (feq_zero_iff.1 a2).2, Real.arccos_one, sub_self, abs_zero])
      (Real.arccos_nonneg _)
  simp only [if_neg c3]
  by_cases c4 : y.lt (fc_pow2 M (-900))
  · simp only [if_pos c4]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c4]
  refine ⟨fun h => ⟨fx, hx, fy, ?_⟩, fun h => absurd h judge_not_nf⟩
  have ylo : (2 : ℝ) ^ (-900 : ℤ) ≤ y.val := by
    obtain ⟨f, v⟩ := fc_pow2_exact (M := M) (n := -900) (by norm_num) (by norm_num)
    rw [lt_fin fy f, v] at c4
    exact not_lt.1 c4
  have yp : 0 < y.val := lt_of_lt_of_le (pos2 _) ylo
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨cok, cerr⟩ := cofactor_spec (M := M) fx hx
  have t0 := Real.arccos_nonneg x.val
  have t1 := Real.arccos_le_pi x.val
  have pi1 := Real.pi_lt_d2
  have sn := Real.sin_arccos x.val
  have cs := Real.cos_arccos x1 x2
  have sl := Real.abs_sin_le_abs (x := Real.arccos x.val)
  rw [sn, abs_of_nonneg (Real.sqrt_nonneg _)] at sl
  have main := angle_spec hS (ρ := 1) (θ := Real.arccos x.val) hl (Pr.ok_of fx) cok le_rfl (by norm_num)
    (by rw [abs_of_nonneg t0]; linarith) fy (by rw [abs_of_pos yp]; exact ylo)
    (fun yb => by
      obtain ⟨y1, y2⟩ := abs_le.1 yb
      rw [abs_le]; constructor <;> linarith)
    (by rw [Pr.val_of, cs, one_mul, sub_self, abs_zero]; positivity)
    (by
      rw [sn, one_mul, one_mul]
      have := abs_nonneg y.val
      have := abs_nonneg (Real.arccos x.val)
      linarith)
    isFin_float64One one_size h
  rwa [abs_of_nonneg t0] at main

theorem row_asin (hS : TheoremSC M) : RowAsin M := by
  intro x y lim hl
  unfold o_asin
  by_cases c1 : x = .nan ∨ float64One.lt x.abs
  · simp only [if_pos c1]
    refine ⟨fun h => absurd h accept_not_pass, fun h fx => ⟨?_, accept_nf h⟩⟩
    rcases c1 with c | c
    · rw [c] at fx; exact fx.elim
    · have := (lt_fin isFin_float64One (isFin_abs_iff.2 fx)).1 c
      rwa [val_abs, val_float64One] at this
  simp only [if_neg c1]
  obtain ⟨fx, hx⟩ := fin_of (fun h => c1 (Or.inl h)) (fun h => c1 (Or.inr h))
  by_cases c2 : ¬ y.IsFin
  · simp only [if_pos c2]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c2]
  have fy : y.IsFin := not_not.1 c2
  by_cases c3 : feq x float64Zero ∨ feq y float64Zero
  · simp only [if_pos c3]
    refine ⟨fun h => ?_, fun h => absurd h exactly_not_nf⟩
    obtain ⟨⟨a1, a2⟩, b⟩ := exactly_pass h
    refine ⟨fx, hx, fy, ?_⟩
    rw [b]
    exact claim_zero hl
      (by rw [(feq_zero_iff.1 a1).2, (feq_zero_iff.1 a2).2, Real.arcsin_zero, sub_self, abs_zero]) (abs_nonneg _)
  simp only [if_neg c3]
  by_cases c4 : y.abs.lt (fc_pow2 M (-900))
  · simp only [if_pos c4]
    exact ⟨fun h => (by cases h), fun h => by cases h⟩
  simp only [if_neg c4]
  refine ⟨fun h => ⟨fx, hx, fy, ?_⟩, fun h => absurd h judge_not_nf⟩
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨cok, cerr⟩ := cofactor_spec (M := M) fx hx
  have t0 := Real.neg_pi_div_two_le_arcsin x.val
  have t1 := Real.arcsin_le_pi_div_two x.val
  have pi1 := Real.pi_lt_d2
  have cs := Real.cos_arcsin x.val
  have sn := Real.sin_arcsin x1 x2
  have r1 : Real.sqrt (1 - x.val ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.2 ⟨zero_le_one, by have := sq_nonneg x.val; linarith⟩
  exact angle_spec hS (ρ := 1) (θ := Real.arcsin x.val) hl cok (Pr.ok_of fx) le_rfl (by norm_num)
    (by rw [abs_le]; constructor <;> linarith) fy (not_small fy c4)
    (fun yb => by
      obtain ⟨y1, y2⟩ := abs_le.1 yb
      rw [abs_le]; constructor <;> linarith)
    (by rw [cs, one_mul]; linarith)
    (by
      rw [Pr.val_of, sn, one_mul, sub_self, abs_zero]
      have := abs_nonneg y.val
      have := abs_nonneg (Real.arcsin x.val)
      linarith)
    isFin_float64One one_size h

end Common.FunctionCheck

#print axioms Common.FunctionCheck.row_angle
#print axioms Common.FunctionCheck.row_acos
#print axioms Common.FunctionCheck.row_asin
