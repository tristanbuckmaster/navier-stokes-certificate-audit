import Audit.Common.Lengths.BallSizesSums
import Audit.Common.BallExpr

/-!
# Sizes: `ball_widen` and a whole formula

`ball_widen` is not in the list of `Common/Lengths.md`, section 3. `ball_product` and the interpolated weights use it,
so the rows need it: the radius grows by `row1 col1 + row2 col2`.

`SizeRule` follows the tree `BallExpr` of `Audit/Common/BallExpr.lean` with the rule of each operation, so that the
bound of a formula is a chain of inequalities between real numbers. Nothing is assumed of a node that is not a leaf,
except for `1/x`, where the size comes from the exact number in the operand.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b arith.kernels.balls

namespace Common.Lengths

/-! ### `ball_widen` -/

private lemma widen_rad (M : ArithModel) {m r r1 c1 r2 c2 : Float64Val} {A R R1 C1 R2 C2 : ℝ} (hm : Up m A)
    (hr : Up r R) (h1 : Up r1 R1) (h2 : Up c1 C1) (h3 : Up r2 R2) (h4 : Up c2 C2) (hA : A ≤ 4 * P400)
    (hR : R ≤ P400) (hE : R1 * C1 + R2 * C2 ≤ P900) :
    Up (M.fma_ru r1 c1 (M.fma_ru r2 c2 (M.fma_ru m float64Pow2Neg105 r)))
      ((1 + 8 * u) * (R1 * C1 + R2 * C2 + 2 ^ (-105 : ℤ) * A + R) + 8 * etaMin) := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have p400 := P400_pos
  have A0 := hm.nonneg
  have R0 := hr.nonneg
  have X0 : 0 ≤ R1 * C1 := mul_nonneg h1.nonneg h2.nonneg
  have Y0 : 0 ≤ R2 * C2 := mul_nonneg h3.nonneg h4.nonneg
  have q : Up float64Pow2Neg105 (2 ^ (-105 : ℤ)) := up_finite (by positivity)
  have q1 : (2 : ℝ) ^ (-105 : ℤ) ≤ 1 := by norm_num
  have q0 : (0 : ℝ) ≤ 2 ^ (-105 : ℤ) := by positivity
  have p9 : 100 * P400 ≤ P900 := zpow_mul_le 7 400 900 (by norm_num) (by norm_num)
  have big9 : 100 * P900 ≤ big := zpow_mul_le 7 900 1000 (by norm_num) (by norm_num)
  have e9 := mul_eta_le_P900
  have Aq : A * 2 ^ (-105 : ℤ) ≤ 4 * P400 := (mul_le_of_le_one_right A0 q1).trans hA
  have Aq0 : 0 ≤ A * 2 ^ (-105 : ℤ) := mul_nonneg A0 q0
  have i := (fma_ru_up M hm q hr (by linarith only [Aq, hR, p9, big9, p400, P900_pos])).1
  set I := (1 + 2 * u) * (A * 2 ^ (-105 : ℤ) + R) + etaMin with hI
  have I0 : 0 ≤ I := i.nonneg
  have two : 1 + 2 * u ≤ 2 := by linarith only [u1]
  have I1 : I ≤ 11 * P400 := by
    have a := mul_le_mul two (show A * 2 ^ (-105 : ℤ) + R ≤ 5 * P400 by linarith only [Aq, hR])
      (add_nonneg Aq0 R0) (by norm_num)
    have e : etaMin ≤ P400 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [a, e, hI]
  have j := (fma_ru_up M h3 h4 i (by linarith only [I1, hE, X0, p9, big9, P900_pos])).1
  set J := (1 + 2 * u) * (R2 * C2 + I) + etaMin with hJ
  have J0 : 0 ≤ J := j.nonneg
  have J1 : J ≤ 4 * P900 := by
    have a := mul_le_mul two (show R2 * C2 + I ≤ R2 * C2 + 11 * P400 by linarith only [I1])
      (add_nonneg Y0 I0) (by norm_num)
    linarith only [a, hE, X0, p9, e9, hJ, P900_pos, η0]
  have k := (fma_ru_up M h1 h2 j (by linarith only [J1, hE, Y0, big9, P900_pos])).1
  refine k.mono ?_
  have c : (1 + 2 * u) ^ 3 ≤ 1 + 8 * u := by
    have s : u ^ 2 ≤ u * (1 / 100) := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith only [u1]) u0
    have t : u ^ 3 ≤ u * (1 / 100) := by
      rw [show u ^ 3 = u ^ 2 * u by ring]
      have := mul_le_mul s (show u ≤ 1 by linarith only [u1]) u0 (by positivity)
      linarith only [this, u0]
    linarith only [s, t, u0, show (1 + 2 * u) ^ 3 = 1 + 6 * u + 12 * u ^ 2 + 8 * u ^ 3 by ring]
  set S := R1 * C1 + R2 * C2 + 2 ^ (-105 : ℤ) * A + R with hS
  have S0 : 0 ≤ S := by
    have : 0 ≤ 2 ^ (-105 : ℤ) * A := mul_nonneg q0 A0
    linarith only [X0, Y0, R0, this, hS]
  have v1 : (1 : ℝ) ≤ 1 + 2 * u := by linarith only [u0]
  have v0 : (0 : ℝ) ≤ 1 + 2 * u := by linarith only [u0]
  have main : (1 + 2 * u) * (R1 * C1 + J) + etaMin ≤
      (1 + 2 * u) ^ 3 * S + ((1 + 2 * u) ^ 2 + (1 + 2 * u) + 1) * etaMin := by
    have g : (1 + 2 * u) * (R1 * C1 + J) + etaMin
        = (1 + 2 * u) ^ 3 * (A * 2 ^ (-105 : ℤ) + R) + (1 + 2 * u) ^ 2 * (R2 * C2) + (1 + 2 * u) * (R1 * C1)
          + ((1 + 2 * u) ^ 2 + (1 + 2 * u) + 1) * etaMin := by rw [hJ, hI]; ring
    have a : (1 + 2 * u) ^ 2 * (R2 * C2) ≤ (1 + 2 * u) ^ 3 * (R2 * C2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ v1 (by norm_num)) Y0
    have b : (1 + 2 * u) * (R1 * C1) ≤ (1 + 2 * u) ^ 3 * (R1 * C1) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ v1 (by norm_num)) X0
    have h : (1 + 2 * u) ^ 3 * S = (1 + 2 * u) ^ 3 * (A * 2 ^ (-105 : ℤ) + R) + (1 + 2 * u) ^ 3 * (R2 * C2)
        + (1 + 2 * u) ^ 3 * (R1 * C1) := by rw [hS]; ring
    linarith only [g, a, b, h]
  refine main.trans (add_le_add (mul_le_mul_of_nonneg_right c S0) (mul_le_mul_of_nonneg_right ?_ η0.le))
  have w : (1 + 2 * u) ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ v0 (show 1 + 2 * u ≤ 7 / 5 by linarith only [u1]) 2
    exact this.trans (by norm_num)
  linarith only [w, two]

private lemma widen_total {P r S A E : ℝ} (hP : 0 ≤ P) (r0 : 0 ≤ r) (hs : P + r ≤ A) (E0 : 0 ≤ E)
    (hS : S ≤ (1 + 8 * u) * (E + 2 ^ (-105 : ℤ) * A + r) + 8 * etaMin) : P + S ≤ grow * (A + E) + tiny := by
  have u0 := u_pos'
  have u1 := u_tiny
  have η0 := eta_pos'
  have A0 : 0 ≤ A := by linarith only [hP, r0, hs]
  have q : (2 : ℝ) ^ (-105 : ℤ) ≤ u := by unfold u; norm_num
  have qa := mul_le_mul_of_nonneg_right q A0
  have v0 : (0 : ℝ) ≤ 1 + 8 * u := by linarith only [u0]
  have c : (1 + 8 * u) * (1 + u) ≤ grow := by
    have g := u_grow (k := 10) (by norm_num)
    have s : u ^ 2 ≤ u * (1 / 100) := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith only [u1]) u0
    linarith only [g, s, u0, show (1 + 8 * u) * (1 + u) = 1 + 9 * u + 8 * u ^ 2 by ring]
  have c8 : 1 + 8 * u ≤ grow := u_grow (by norm_num)
  have m : (1 + 8 * u) * (E + 2 ^ (-105 : ℤ) * A + r) ≤ (1 + 8 * u) * (E + u * A + r) :=
    mul_le_mul_of_nonneg_left (by linarith only [qa]) v0
  have a : (1 + 8 * u) * (u * A + A) ≤ grow * A := by
    have := mul_le_mul_of_nonneg_right c A0
    linarith only [this, show (1 + 8 * u) * (1 + u) * A = (1 + 8 * u) * (u * A + A) by ring]
  have b : (1 + 8 * u) * E ≤ grow * E := mul_le_mul_of_nonneg_right c8 E0
  have d : P + r ≤ (1 + 8 * u) * (P + r) := le_mul_of_one_le_left (add_nonneg hP r0) (by linarith only [u0])
  have d2 : (1 + 8 * u) * (P + r) ≤ (1 + 8 * u) * A := mul_le_mul_of_nonneg_left hs v0
  have t : 8 * etaMin ≤ tiny := by
    have := eta_tiny
    have h : (8 : ℝ) * etaMin ≤ 2 ^ (20 : ℕ) * etaMin := mul_le_mul_of_nonneg_right (by norm_num) η0.le
    linarith only [this, h]
  have up : (1 + 8 * u) * r ≥ r := le_mul_of_one_le_left r0 (by linarith only [u0])
  have s : P + S ≤ (1 + 8 * u) * (E + u * A + (P + r)) + 8 * etaMin := by
    have p : P ≤ (1 + 8 * u) * P := le_mul_of_one_le_left hP (by linarith only [u0])
    linarith only [hS, m, p]
  have s2 : (1 + 8 * u) * (E + u * A + (P + r)) ≤ (1 + 8 * u) * (E + u * A + A) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) v0
  linarith only [s, s2, a, b, t]

/-- **`ball_widen` of a real ball**: the radius grows by `row1 col1 + row2 col2`. -/
lemma widen_R_size (M : ArithModel) {a row1 col1 row2 col2 : RealBall} {A R1 C1 R2 C2 : ℝ} (ha : BoundR a A)
    (h1 : Up row1.hi R1) (h2 : Up col1.hi C1) (h3 : Up row2.hi R2) (h4 : Up col2.hi C2) (hA : A ≤ P400)
    (hE : R1 * C1 + R2 * C2 ≤ P900) :
    BoundR (ball_widen M a row1 col1 row2 col2) (grow * (A + (R1 * C1 + R2 * C2)) + tiny) := by
  obtain ⟨fhi, flo, frad, r0, hs⟩ := ha
  unfold sizeR at hs
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have p400 := P400_pos
  have e : ball_widen M a row1 col1 row2 col2 = ⟨a.hi, a.lo, M.fma_ru row1.hi col1.hi (M.fma_ru row2.hi col2.hi
      (M.fma_ru (mag_R a) float64Pow2Neg105 a.rad))⟩ := by rw [ball_widen_def]; rfl
  have hm : Up (mag_R a) A := by
    rw [mag_R_def]; exact up_abs ⟨fhi, by linarith only [hs, n2, r0]⟩
  have hr : Up a.rad a.rad.val := up_self frad r0
  have w := widen_rad M hm hr h1 h2 h3 h4 (by linarith only [hA, p400]) (by linarith only [hs, n1, n2, hA]) hE
  rw [e]
  refine ⟨fhi, flo, w.1, w.2.1, ?_⟩
  unfold sizeR
  exact widen_total (add_nonneg n1 n2) r0 hs
    (add_nonneg (mul_nonneg h1.nonneg h2.nonneg) (mul_nonneg h3.nonneg h4.nonneg)) w.2.2

/-- **`ball_widen` of a complex ball.** -/
lemma widen_C_size (M : ArithModel) {a : ComplexBall} {row1 col1 row2 col2 : RealBall} {A R1 C1 R2 C2 : ℝ}
    (ha : BoundC a A) (h1 : Up row1.hi R1) (h2 : Up col1.hi C1) (h3 : Up row2.hi R2) (h4 : Up col2.hi C2)
    (hA : A ≤ P400) (hE : R1 * C1 + R2 * C2 ≤ P900) :
    BoundC (ball_widen M a row1 col1 row2 col2) (grow * (A + (R1 * C1 + R2 * C2)) + tiny) := by
  obtain ⟨fhi, flo, fih, fil, frad, r0, hs⟩ := ha
  unfold sizeC at hs
  have n1 := abs_nonneg a.hi.val
  have n2 := abs_nonneg a.lo.val
  have n3 := abs_nonneg a.ihi.val
  have n4 := abs_nonneg a.ilo.val
  have p400 := P400_pos
  have u0 := u_pos'
  have u1 := u_tiny
  have e : ball_widen M a row1 col1 row2 col2 = ⟨a.hi, a.lo, a.ihi, a.ilo, M.fma_ru row1.hi col1.hi
      (M.fma_ru row2.hi col2.hi (M.fma_ru (mag_C M a) float64Pow2Neg105 a.rad))⟩ := by rw [ball_widen_def]; rfl
  have Ab : A ≤ big := hA.trans (P400_le_P990.trans P990_le_big)
  have hm : Up (mag_C M a) ((1 + 2 * u) * A + etaMin) := by
    rw [mag_C_def]
    have := (add_ru_up M (up_abs (le_self fhi)) (up_abs (le_self fih))
      (show |a.hi.val| + |a.ihi.val| ≤ big by linarith only [hs, n2, n4, r0, Ab])).1
    refine this.mono (add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith only [u0])) le_rfl)
    linarith only [hs, n2, n4, r0]
  have hr : Up a.rad a.rad.val := up_self frad r0
  have A0 : 0 ≤ A := by linarith only [hs, n1, n2, n3, n4, r0]
  have m4 : (1 + 2 * u) * A + etaMin ≤ 4 * P400 := by
    have a := mul_le_mul (show 1 + 2 * u ≤ 2 by linarith only [u1]) hA A0 (by norm_num)
    have b : etaMin ≤ P400 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [a, b, p400]
  have w := widen_rad M hm hr h1 h2 h3 h4 m4 (by linarith only [hs, n1, n2, n3, n4, hA]) hE
  rw [e]
  refine ⟨fhi, flo, fih, fil, w.1, w.2.1, ?_⟩
  have E0 : 0 ≤ R1 * C1 + R2 * C2 :=
    add_nonneg (mul_nonneg h1.nonneg h2.nonneg) (mul_nonneg h3.nonneg h4.nonneg)
  unfold sizeC
  dsimp only
  set E := R1 * C1 + R2 * C2 with hEdef
  -- `mag` of a complex ball is rounded upwards once more; `2^-105` of it is far below `u A`
  have q : (2 : ℝ) ^ (-105 : ℤ) * ((1 + 2 * u) * A + etaMin) ≤ 2 ^ (-104 : ℤ) * A + etaMin := by
    have q105 : (0 : ℝ) ≤ 2 ^ (-105 : ℤ) := by positivity
    have q1 : (2 : ℝ) ^ (-105 : ℤ) ≤ 1 := by norm_num
    have h2 : (2 : ℝ) ^ (-104 : ℤ) = 2 * 2 ^ (-105 : ℤ) := by
      rw [show (-104 : ℤ) = 1 + -105 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have a := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show 1 + 2 * u ≤ 2 by linarith only [u1]) A0) q105
    have b := mul_le_mul_of_nonneg_right q1 eta_pos'.le
    rw [h2]
    linarith only [a, b]
  have v0 : (0 : ℝ) ≤ 1 + 8 * u := by linarith only [u0]
  have q104 : (2 : ℝ) ^ (-104 : ℤ) ≤ u := by unfold u; norm_num
  have qa := mul_le_mul_of_nonneg_right q104 A0
  have η0 := eta_pos'
  set r := a.rad.val with hrdef
  set P := |a.hi.val| + |a.ihi.val| + |a.lo.val| + |a.ilo.val| with hPdef
  have P0 : 0 ≤ P := by positivity
  have hP : P + r ≤ A := by linarith only [hs, hPdef, hrdef]
  have q' : (2 : ℝ) ^ (-105 : ℤ) * ((1 + 2 * u) * A + etaMin) ≤ u * A + etaMin := q.trans (add_le_add qa le_rfl)
  have inner : E + 2 ^ (-105 : ℤ) * ((1 + 2 * u) * A + etaMin) + r ≤ E + (u * A + etaMin) + r :=
    add_le_add (add_le_add le_rfl q') le_rfl
  have S := w.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left inner v0) (le_refl (8 * etaMin)))
  have c : (1 + 8 * u) * (1 + u) ≤ grow := by
    have g := u_grow (k := 10) (by norm_num)
    have s2 : u ^ 2 ≤ u * (1 / 100) := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (by linarith only [u1]) u0
    linarith only [g, s2, u0, show (1 + 8 * u) * (1 + u) = 1 + 9 * u + 8 * u ^ 2 by ring]
  have c8 : 1 + 8 * u ≤ grow := u_grow (by norm_num)
  have a1 : (1 + 8 * u) * (u * A + A) ≤ grow * A := by
    have := mul_le_mul_of_nonneg_right c A0
    linarith only [this, show (1 + 8 * u) * (1 + u) * A = (1 + 8 * u) * (u * A + A) by ring]
  have b1 : (1 + 8 * u) * E ≤ grow * E := mul_le_mul_of_nonneg_right c8 E0
  have p : P ≤ (1 + 8 * u) * P := le_mul_of_one_le_left P0 (by linarith only [u0])
  have s3 : (1 + 8 * u) * (E + u * A + (P + r)) ≤ (1 + 8 * u) * (E + u * A + A) :=
    mul_le_mul_of_nonneg_left (by linarith only [hP]) v0
  have t : (1 + 8 * u) * etaMin + 8 * etaMin ≤ tiny := by
    have := eta_tiny
    have h1 : (1 + 8 * u) * etaMin ≤ 2 * etaMin :=
      mul_le_mul_of_nonneg_right (by linarith only [u1]) η0.le
    have h2 : (10 : ℝ) * etaMin ≤ 2 ^ (20 : ℕ) * etaMin := mul_le_mul_of_nonneg_right (by norm_num) η0.le
    linarith only [this, h1, h2]
  linarith only [S, p, s3, a1, b1, t,
    show (1 + 8 * u) * (E + (u * A + etaMin) + r) = (1 + 8 * u) * (E + u * A + r) + (1 + 8 * u) * etaMin by ring,
    show (1 + 8 * u) * (E + u * A + (P + r)) = (1 + 8 * u) * (E + u * A + r) + (1 + 8 * u) * P by ring]

/-! ### A whole formula -/

/-- `BoundR` or `BoundC`, by the kind of the ball. -/
def Bnd : {k : Kind} → BallOf k → ℝ → Prop
  | .real, a, B => BoundR a B
  | .complex, a, B => BoundC a B

lemma Bnd.mono : {k : Kind} → {a : BallOf k} → {A B : ℝ} → Bnd a A → A ≤ B → Bnd a B
  | .real, _, _, _, h, le => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans le⟩
  | .complex, _, _, _, h, le =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans le⟩

lemma bnd_add (M : ArithModel) : {k₁ k₂ : Kind} → {a : BallOf k₁} → {b : BallOf k₂} → {A B : ℝ} → Bnd a A →
    Bnd b B → A + B ≤ P900 → Bnd (BallOf.add M a b) (grow * (A + B) + tiny)
  | .real, .real, _, _, _, _, ha, hb, h => add_RR_size M ha hb h
  | .real, .complex, _, _, _, _, ha, hb, h => add_RC_size M ha hb h
  | .complex, .real, _, _, _, _, ha, hb, h => add_CR_size M ha hb h
  | .complex, .complex, _, _, _, _, ha, hb, h => add_CC_size M ha hb h

lemma bnd_mul (M : ArithModel) : {k₁ k₂ : Kind} → {a : BallOf k₁} → {b : BallOf k₂} → {A B : ℝ} → Bnd a A →
    Bnd b B → A ≤ P400 → B ≤ P400 → Bnd (BallOf.mul M a b) (grow * (A * B) + tiny * (1 + A + B))
  | .real, .real, _, _, _, _, ha, hb, h, h' => mul_RR_size M ha hb h h'
  | .real, .complex, _, _, _, _, ha, hb, h, h' => mul_RC_size M ha hb h h'
  | .complex, .real, _, _, _, _, ha, hb, h, h' => mul_CR_size M ha hb h h'
  | .complex, .complex, _, _, _, _, ha, hb, h, h' => mul_CC_size M ha hb h h'

lemma bnd_neg : {k : Kind} → {a : BallOf k} → {A : ℝ} → Bnd a A → Bnd (BallOf.neg a) A
  | .real, _, _, h => neg_R_size h
  | .complex, _, _, h => neg_C_size h

lemma bnd_conj : {k : Kind} → {a : BallOf k} → {A : ℝ} → Bnd a A → Bnd a.conj A
  | .real, _, _, h => h
  | .complex, a, A, h => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    refine ⟨h1, h2, isFin_neg_iff.2 h3, isFin_neg_iff.2 h4, h5, h6, le_of_eq_of_le ?_ h7⟩
    change |ComplexBall.hi a |>.val| + |(ComplexBall.ihi a).neg.val| + |(ComplexBall.lo a).val|
      + |(ComplexBall.ilo a).neg.val| + (ComplexBall.rad a).val = sizeC a
    rw [val_neg, val_neg, abs_neg, abs_neg]
    rfl

lemma bnd_re : {k : Kind} → {a : BallOf k} → {A : ℝ} → Bnd a A → Bnd (k := .real) (BallOf.re a) A
  | .real, _, _, h => re_R_size h
  | .complex, _, _, h => re_C_size h

lemma bnd_timesI : {k : Kind} → {a : BallOf k} → {A : ℝ} → Bnd a A → Bnd (k := .complex) (BallOf.timesI a) A
  | .real, _, _, h => times_i_R_size h
  | .complex, _, _, h => times_i_C_size h

lemma bnd_toComplex : {k : Kind} → {a : BallOf k} → {A : ℝ} → Bnd a A → Bnd (k := .complex) (BallOf.toComplex a) A
  | .real, _, _, h => to_complex_R_size h
  | .complex, _, _, h => to_complex_C_size h

lemma bnd_scale2 (M : ArithModel) (keepLow : Bool) {f : Float64Val} (hf : f.IsFin) (hF : |f.val| ≤ P400) :
    {k : Kind} → {a : BallOf k} → {B : ℝ} → Bnd a B → B ≤ P400 →
      Bnd (BallOf.scale2 M keepLow f a) (grow * (|f.val| * B) + tiny)
  | .real, _, _, h, hB => scale2_R_size M keepLow h hf hF hB
  | .complex, _, _, h, hB => scale2_C_size M keepLow h hf hF hB

/-- `C` is a bound of the size of the formula at the index `i`, by the rules of the operations. A leaf: its ball has
this bound. `1/x`: the operand encloses `x`, the radius of the result is finite, and `3.1/|x| ≤ C`. -/
def SizeRule (M : ArithModel) (keepLow : Bool) {ι : Type} (i : ι) : {k : Kind} → BallExpr ι k → ℝ → Prop
  | _, .leaf a, C => Bnd (a i) C
  | _, .add a b, C => ∃ A B, SizeRule M keepLow i a A ∧ SizeRule M keepLow i b B ∧ A + B ≤ P900 ∧
      grow * (A + B) + tiny ≤ C
  | _, .mul a b, C => ∃ A B, SizeRule M keepLow i a A ∧ SizeRule M keepLow i b B ∧ A ≤ P400 ∧ B ≤ P400 ∧
      grow * (A * B) + tiny * (1 + A + B) ≤ C
  | _, .neg a, C => SizeRule M keepLow i a C
  | _, .conj a, C => SizeRule M keepLow i a C
  | _, .re a, C => SizeRule M keepLow i a C
  | _, .im a, C => SizeRule M keepLow i a C
  | _, .inv a, C => ∃ x : ℝ, Encloses (a.eval M keepLow i) x ∧ (ball_inv M (a.eval M keepLow i)).rad.IsFin ∧
      31 / 10 / |x| ≤ C
  | _, .timesI a, C => SizeRule M keepLow i a C
  | _, .toComplex a, C => SizeRule M keepLow i a C
  | _, .scale2 f a, C => ∃ B, SizeRule M keepLow i a B ∧ f.IsFin ∧ |f.val| ≤ P400 ∧ B ≤ P400 ∧
      grow * (|f.val| * B) + tiny ≤ C

/-- **The size of a whole formula.** -/
theorem tree_size (M : ArithModel) (keepLow : Bool) {ι : Type} (i : ι) : {k : Kind} → (e : BallExpr ι k) → (C : ℝ) →
    SizeRule M keepLow i e C → Bnd (e.eval M keepLow i) C
  | _, .leaf _, _, h => h
  | _, .add a b, _, h => by
    simp only [SizeRule] at h
    obtain ⟨_, _, ha, hb, s, le⟩ := h
    exact (bnd_add M (tree_size M keepLow i a _ ha) (tree_size M keepLow i b _ hb) s).mono le
  | _, .mul a b, _, h => by
    simp only [SizeRule] at h
    obtain ⟨_, _, ha, hb, s, t, le⟩ := h
    exact (bnd_mul M (tree_size M keepLow i a _ ha) (tree_size M keepLow i b _ hb) s t).mono le
  | _, .neg a, C, h => bnd_neg (tree_size M keepLow i a C h)
  | _, .conj a, C, h => bnd_conj (tree_size M keepLow i a C h)
  | _, .re a, C, h => bnd_re (tree_size M keepLow i a C h)
  | _, .im a, C, h => im_size (tree_size M keepLow i a C h)
  | _, .inv a, _, h => by
    simp only [SizeRule] at h
    obtain ⟨_, enc, fin, le⟩ := h
    exact Bnd.mono (k := .real) (inv_size M enc fin).2 le
  | _, .timesI a, C, h => bnd_timesI (tree_size M keepLow i a C h)
  | _, .toComplex a, C, h => bnd_toComplex (tree_size M keepLow i a C h)
  | _, .scale2 _ a, _, h => by
    simp only [SizeRule] at h
    obtain ⟨_, ha, hf, hF, hB, le⟩ := h
    exact (bnd_scale2 M keepLow hf hF (tree_size M keepLow i a _ ha) hB).mono le

end Common.Lengths
