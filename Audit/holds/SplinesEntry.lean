import Audit.holds.SplinesLevels

/-!
# Helpers of `splines.lean`: the middle matrices and the bound of one entry
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (leafPairs)
open NSOrbit.OutsideFactsV3 (IsMatmulRealResult)

namespace holds.splines

/-! ### The middle matrices -/

/-- A part of the middle matrix: finite, one rounding away from the exact one, and not larger than `2^138`. -/
def Near (x : Float64Val) (y : ℝ) : Prop := x.IsFin ∧ |x.val - y| ≤ u * |y| ∧ |y| ≤ (2 : ℝ) ^ (138 : ℤ)

lemma near_exact {x : Float64Val} {y : ℝ} (f : x.IsFin) (e : x.val = y) (h : |y| ≤ (2 : ℝ) ^ (138 : ℤ)) : Near x y :=
  ⟨f, by rw [e, sub_self, abs_zero]; exact mul_nonneg u_nonneg (abs_nonneg _), h⟩

lemma near_add (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin)
    (h : |a.val + b.val| ≤ (2 : ℝ) ^ (138 : ℤ)) : Near (M.add_rn a b) (a.val + b.val) := by
  have big : |a.val + b.val| ≤ omegaMax :=
    le_omegaMax_of_le_two_zpow (h.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have f : (M.add_rn a b).IsFin := by
    rw [add_rn_finite M af bf, roundRNVal_isFin_iff]; exact abs_rn_le_omegaMax M big
  refine ⟨f, ?_, h⟩
  rw [add_rn_val M f]
  exact rn_add_err M (isFloat64Unbounded_val af) (isFloat64Unbounded_val bf)

lemma near_sub (M : ArithModel) {a b : Float64Val} (af : a.IsFin) (bf : b.IsFin)
    (h : |a.val - b.val| ≤ (2 : ℝ) ^ (138 : ℤ)) : Near (M.sub_rn a b) (a.val - b.val) := by
  have h' := near_add M af (isFin_neg_iff.2 bf) (by rwa [val_neg, ← sub_eq_add_neg])
  rwa [val_neg, ← sub_eq_add_neg, ← sub_rn_eq_add_rn_neg] at h'

/-- `n` times a 32-bit number is exact in 64 bits. -/
lemma int_mul (M : ArithModel) (n : ℤ) (hn : n.natAbs ≤ 1023) {x : Float64Val} (xf : x.IsFin)
    (x32 : IsFloat32Unbounded x.val) (xb : |x.val| ≤ (2 : ℝ) ^ (128 : ℤ)) :
    (M.mul_rn (lit M n) x).IsFin ∧ (M.mul_rn (lit M n) x).val = n * x.val ∧
      |(n : ℝ) * x.val| ≤ 1023 * (2 : ℝ) ^ (128 : ℤ) := by
  have n1 : |n| ≤ 1023 := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn
  have nf : IsFloat64 (n : ℝ) := isFloat64_int (n1.trans (by norm_num))
  obtain ⟨lf, lv⟩ := lit_val M nf.2
  rw [rn_of_isFloat64 M nf] at lv
  have nR : |(n : ℝ)| ≤ 1023 := by
    rw [← Int.cast_abs]; exact_mod_cast n1
  have bound : |(n : ℝ) * x.val| ≤ 1023 * (2 : ℝ) ^ (128 : ℤ) := by
    rw [abs_mul]; exact mul_le_mul nR xb (abs_nonneg _) (by norm_num)
  have prod : IsFloat64 ((n : ℝ) * x.val) := by
    refine ⟨?_, bound.trans (le_omegaMax_of_le_two_zpow ?_)⟩
    · obtain ⟨M0, e, hM, he, hx⟩ := x32
      refine ⟨n * M0, e, ?_, le_trans (by norm_num) he, by rw [hx]; push_cast; ring⟩
      rw [abs_mul]
      exact (mul_le_mul n1 hM (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · refine le_trans (mul_le_mul_of_nonneg_right (show (1023 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num)
        (zpow_pos two_pos _).le) ?_
      rw [← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have eq : M.mul_rn (lit M n) x = .finite ((n : ℝ) * x.val) prod := by
    rw [mul_rn_finite M lf xf, lv]; exact roundRNVal_eq_self M prod
  rw [eq]
  exact ⟨trivial, rfl, bound⟩

lemma mid_err (M : ArithModel) {nm : ℤ} (hnm : nm.natAbs ≤ 1023) {c : Fin 3 → ComplexF}
    (hc : ∀ i, ((c i).1.IsFin ∧ IsFloat32Unbounded (c i).1.val ∧ |(c i).1.val| ≤ 2 ^ (128 : ℤ)) ∧
      ((c i).2.IsFin ∧ IsFloat32Unbounded (c i).2.val ∧ |(c i).2.val| ≤ 2 ^ (128 : ℤ))) (md : Mid) :
    Near (md.of M nm c).1 (md.exact nm fun i => (c i).val).re ∧
    Near (md.of M nm c).2 (md.exact nm fun i => (c i).val).im := by
  have two128 : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (138 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have sum138 : 1023 * (2 : ℝ) ^ (128 : ℤ) + 2 ^ (128 : ℤ) ≤ 2 ^ (138 : ℤ) := by norm_num
  have one138 : 1023 * (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ (138 : ℤ) := by norm_num
  have P : ∀ j, (M.mul_rn (lit M (-nm)) (c j).2).IsFin ∧
      (M.mul_rn (lit M (-nm)) (c j).2).val = -(nm : ℝ) * (c j).2.val ∧
      |-(nm : ℝ) * (c j).2.val| ≤ 1023 * (2 : ℝ) ^ (128 : ℤ) := by
    intro j
    have h := int_mul M (-nm) (by rw [Int.natAbs_neg]; exact hnm) (hc j).2.1 (hc j).2.2.1 (hc j).2.2.2
    rwa [Int.cast_neg] at h
  have R : ∀ j, (M.mul_rn (lit M nm) (c j).1).IsFin ∧
      (M.mul_rn (lit M nm) (c j).1).val = (nm : ℝ) * (c j).1.val ∧
      |(nm : ℝ) * (c j).1.val| ≤ 1023 * (2 : ℝ) ^ (128 : ℤ) :=
    fun j => int_mul M nm hnm (hc j).1.1 (hc j).1.2.1 (hc j).1.2.2
  cases md with
  | plain i =>
    exact ⟨near_exact (hc i).1.1 rfl ((hc i).1.2.2.trans two128),
      near_exact (hc i).2.1 rfl ((hc i).2.2.2.trans two128)⟩
  | turn i =>
    fin_cases i
    · have er : (Complex.I * (nm : ℂ) * (c 0).val - (c 1).val).re = -(nm : ℝ) * (c 0).2.val - (c 1).1.val := by
        simp [ComplexF.val, Complex.mul_re, Complex.mul_im]
      have ei : (Complex.I * (nm : ℂ) * (c 0).val - (c 1).val).im = (nm : ℝ) * (c 0).1.val - (c 1).2.val := by
        simp [ComplexF.val, Complex.mul_re, Complex.mul_im]
      obtain ⟨pf, pv, pb⟩ := P 0
      obtain ⟨qf, qv, qb⟩ := R 0
      have b1 : |(M.mul_rn (lit M (-nm)) (c 0).2).val - (c 1).1.val| ≤ 2 ^ (138 : ℤ) := by
        rw [pv]; exact (abs_sub _ _).trans ((add_le_add pb (hc 1).1.2.2).trans sum138)
      have b2 : |(M.mul_rn (lit M nm) (c 0).1).val - (c 1).2.val| ≤ 2 ^ (138 : ℤ) := by
        rw [qv]; exact (abs_sub _ _).trans ((add_le_add qb (hc 1).2.2.2).trans sum138)
      have n1 := near_sub M pf (hc 1).1.1 b1
      have n2 := near_sub M qf (hc 1).2.1 b2
      rw [pv, ← er] at n1
      rw [qv, ← ei] at n2
      exact ⟨n1, n2⟩
    · have er : (Complex.I * (nm : ℂ) * (c 1).val + (c 0).val).re = -(nm : ℝ) * (c 1).2.val + (c 0).1.val := by
        simp [ComplexF.val, Complex.mul_re, Complex.mul_im]
      have ei : (Complex.I * (nm : ℂ) * (c 1).val + (c 0).val).im = (nm : ℝ) * (c 1).1.val + (c 0).2.val := by
        simp [ComplexF.val, Complex.mul_re, Complex.mul_im]
      obtain ⟨pf, pv, pb⟩ := P 1
      obtain ⟨qf, qv, qb⟩ := R 1
      have b1 : |(M.mul_rn (lit M (-nm)) (c 1).2).val + (c 0).1.val| ≤ 2 ^ (138 : ℤ) := by
        rw [pv]; exact (abs_add_le _ _).trans ((add_le_add pb (hc 0).1.2.2).trans sum138)
      have b2 : |(M.mul_rn (lit M nm) (c 1).1).val + (c 0).2.val| ≤ 2 ^ (138 : ℤ) := by
        rw [qv]; exact (abs_add_le _ _).trans ((add_le_add qb (hc 0).2.2.2).trans sum138)
      have n1 := near_add M pf (hc 0).1.1 b1
      have n2 := near_add M qf (hc 0).2.1 b2
      rw [pv, ← er] at n1
      rw [qv, ← ei] at n2
      exact ⟨n1, n2⟩
    · have er : (Complex.I * (nm : ℂ) * (c 2).val).re = -(nm : ℝ) * (c 2).2.val := by
        simp [ComplexF.val, Complex.mul_re, Complex.mul_im]
      have ei : (Complex.I * (nm : ℂ) * (c 2).val).im = (nm : ℝ) * (c 2).1.val := by
        simp [ComplexF.val, Complex.mul_re, Complex.mul_im]
      obtain ⟨pf, pv, pb⟩ := P 2
      obtain ⟨qf, qv, qb⟩ := R 2
      have n1 := near_exact pf pv (pb.trans one138)
      have n2 := near_exact qf qv (qb.trans one138)
      rw [← er] at n1
      rw [← ei] at n2
      exact ⟨n1, n2⟩

/-! ### One entry -/

lemma mod_sum (M : ArithModel) {a b : Float64Val} {x y : ℝ} (na : Near a x) (nb : Near b y) :
    (1 - u) ^ 2 * (|x| + |y|) ≤ (M.add_rn a.abs b.abs).val ∧ 0 ≤ (M.add_rn a.abs b.abs).val := by
  have u0 := u_nonneg
  have um := one_sub_u_nonneg
  have size : ∀ {a : Float64Val} {x : ℝ}, Near a x → |a.val| ≤ 2 * (2 : ℝ) ^ (138 : ℤ) ∧ (1 - u) * |x| ≤ |a.val| := by
    intro a x na
    have h1 := abs_sub_abs_le_abs_sub a.val x
    have h2 := abs_sub_abs_le_abs_sub x a.val
    rw [abs_sub_comm x a.val] at h2
    have h3 : u * |x| ≤ |x| := mul_le_of_le_one_left (abs_nonneg _) u_lt_one.le
    exact ⟨by linarith only [h1, h3, na.2.1, na.2.2], by linarith only [h2, na.2.1]⟩
  have af : a.abs.IsFin := isFin_abs_iff.2 na.1
  have bf : b.abs.IsFin := isFin_abs_iff.2 nb.1
  have big : |a.abs.val + b.abs.val| ≤ omegaMax := by
    rw [val_abs, val_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    refine le_omegaMax_of_le_two_zpow ((add_le_add (size na).1 (size nb).1).trans ?_)
    have e : 2 * (2 : ℝ) ^ (138 : ℤ) + 2 * 2 ^ (138 : ℤ) = 2 ^ (140 : ℤ) := by norm_num
    rw [e]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have f : (M.add_rn a.abs b.abs).IsFin := by
    rw [add_rn_finite M af bf, roundRNVal_isFin_iff]; exact abs_rn_le_omegaMax M big
  have s0 : 0 ≤ a.abs.val + b.abs.val := by
    rw [val_abs, val_abs]; exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  have low := Common.one_sub_mul_le_add_rn M f s0
  refine ⟨le_trans ?_ low, le_trans (mul_nonneg um s0) low⟩
  rw [val_abs, val_abs, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ um
  rw [mul_add]
  exact add_le_add (size na).2 (size nb).2

/-- One term of the majorant is not much smaller than the exact one. -/
lemma low3 {a c v s t y Λ : ℝ} (Λ1 : 1 ≤ Λ) (ha : (1 - u) * |s| ≤ |a| + etaMin / 2)
    (hc : (1 - u) * |t| ≤ |c| + etaMin / 2) (aΛ : |a| ≤ 2 * Λ) (cΛ : |c| ≤ 2 * Λ) (y0 : 0 ≤ y)
    (yβ : y ≤ 2 * (2 : ℝ) ^ (138 : ℤ)) (hv : (1 - u) ^ 2 * y ≤ v) :
    (1 - u) ^ 4 * (|s| * y * |t|) ≤ 1 * (|a| * v * |c|) + 6 * ((2 : ℝ) ^ (138 : ℤ) * etaMin * Λ) := by
  have um := one_sub_u_nonneg
  have eta0 := etaMin_nonneg
  have eta1 : etaMin ≤ 1 := by
    rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have β0 : 0 ≤ (2 : ℝ) ^ (138 : ℤ) := (zpow_pos two_pos _).le
  generalize (2 : ℝ) ^ (138 : ℤ) = β at yβ β0 ⊢
  have Λ0 : 0 ≤ Λ := zero_le_one.trans Λ1
  have h0 : 0 ≤ etaMin / 2 := div_nonneg eta0 zero_le_two
  have P1 : (1 - u) * |s| * ((1 - u) * |t|) ≤ (|a| + etaMin / 2) * (|c| + etaMin / 2) :=
    mul_le_mul ha hc (mul_nonneg um (abs_nonneg _)) (add_nonneg (abs_nonneg _) h0)
  have P2 : (|a| + etaMin / 2) * (|c| + etaMin / 2) ≤ |a| * |c| + etaMin / 2 * (5 * Λ) := by
    have id : (|a| + etaMin / 2) * (|c| + etaMin / 2) = |a| * |c| + etaMin / 2 * (|a| + |c| + etaMin / 2) := by ring
    rw [id]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h0)
    linarith only [aΛ, cΛ, eta1, Λ1]
  have w0 : 0 ≤ (1 - u) ^ 2 * y := mul_nonneg (sq_nonneg _) y0
  have P3 := mul_le_mul_of_nonneg_left (P1.trans P2) w0
  have q1 : (1 - u) ^ 2 * y * (|a| * |c|) ≤ v * (|a| * |c|) :=
    mul_le_mul_of_nonneg_right hv (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have q2 : (1 - u) ^ 2 * y ≤ 2 * β :=
    (mul_le_of_le_one_left y0 (pow_le_one₀ um one_sub_u_le_one)).trans yβ
  have q3 := mul_le_mul_of_nonneg_right q2 (show 0 ≤ etaMin / 2 * (5 * Λ) from
    mul_nonneg h0 (mul_nonneg (by norm_num) Λ0))
  have id1 : (1 - u) ^ 4 * (|s| * y * |t|) = (1 - u) ^ 2 * y * ((1 - u) * |s| * ((1 - u) * |t|)) := by ring
  have id2 : (1 - u) ^ 2 * y * (|a| * |c| + etaMin / 2 * (5 * Λ))
      = (1 - u) ^ 2 * y * (|a| * |c|) + (1 - u) ^ 2 * y * (etaMin / 2 * (5 * Λ)) := by ring
  have id3 : 2 * β * (etaMin / 2 * (5 * Λ)) = 5 * (β * etaMin * Λ) := by ring
  have id4 : |a| * v * |c| = v * (|a| * |c|) := by ring
  have pos : 0 ≤ β * etaMin * Λ := mul_nonneg (mul_nonneg β0 eta0) Λ0
  linarith only [P3, q1, q3, id1, id2, id3, id4, pos]

/-- One part of an output entry. -/
lemma out_part (M : ArithModel) {V w : Float64Val} (f : (M.mul_rn V w).IsFin) {S B W T : ℝ} {k : ℕ}
    (B0 : 0 ≤ B) (SB : |S| ≤ B) (T0 : 0 ≤ T) (ηT : etaMin ≤ T)
    (Ve : |V.val - S| ≤ ((1 + u) ^ k - 1) * B + 3500 * T) (we : |w.val - W| ≤ (2 * u + 3 * u ^ 2) * W)
    (W0 : 0 ≤ W) (W2000 : W ≤ 2000) :
    |(M.mul_rn V w).val - S * W|
      ≤ ((1 + u) ^ (k + 1) * (1 + (2 * u + 3 * u ^ 2)) - 1) * (B * W) + 7100000 * T := by
  have u0 := u_nonneg
  have eta0 := etaMin_nonneg
  have d0 : 0 ≤ 2 * u + 3 * u ^ 2 := add_nonneg (mul_nonneg zero_le_two u0) (mul_nonneg (by norm_num) (sq_nonneg _))
  have dt : (1 + (2 * u + 3 * u ^ 2)) * (1 + u) ≤ 1001 / 1000 := by rw [u_eq]; norm_num
  generalize 2 * u + 3 * u ^ 2 = d at we d0 dt ⊢
  have r := abs_rn_sub_le M (V.val * w.val)
  rw [← mul_rn_val M f, abs_mul] at r
  have a1 : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith only [u0])
  rw [pow_succ]
  generalize (1 + u) ^ k = a at Ve a1 ⊢
  have Vb : |V.val| ≤ a * B + 3500 * T := by
    have h := abs_sub_abs_le_abs_sub V.val S
    linarith only [h, Ve, SB]
  have wb : |w.val| ≤ (1 + d) * W := by
    have h := abs_sub_abs_le_abs_sub w.val W
    rw [abs_of_nonneg W0] at h
    linarith only [h, we]
  have split : |(M.mul_rn V w).val - S * W|
      ≤ |(M.mul_rn V w).val - V.val * w.val| + |V.val - S| * |w.val| + |S| * |w.val - W| := by
    have e : (M.mul_rn V w).val - S * W
        = ((M.mul_rn V w).val - V.val * w.val) + (V.val - S) * w.val + S * (w.val - W) := by ring
    rw [e, ← abs_mul, ← abs_mul]
    exact abs_add_three _ _ _
  have wW : 0 ≤ (1 + d) * W := mul_nonneg (by linarith only [d0]) W0
  have aB : 0 ≤ a * B + 3500 * T :=
    add_nonneg (mul_nonneg (zero_le_one.trans a1) B0) (mul_nonneg (by norm_num) T0)
  have b1 : |V.val| * |w.val| ≤ (a * B + 3500 * T) * ((1 + d) * W) := mul_le_mul Vb wb (abs_nonneg _) aB
  have b2 : |V.val - S| * |w.val| ≤ ((a - 1) * B + 3500 * T) * ((1 + d) * W) :=
    mul_le_mul Ve wb (abs_nonneg _) (add_nonneg (mul_nonneg (by linarith only [a1]) B0) (mul_nonneg (by norm_num) T0))
  have b3 : |S| * |w.val - W| ≤ B * (d * W) := mul_le_mul SB we (abs_nonneg _) B0
  have b4 := mul_le_mul_of_nonneg_left b1 u0
  have id : u * ((a * B + 3500 * T) * ((1 + d) * W)) + ((a - 1) * B + 3500 * T) * ((1 + d) * W) + B * (d * W)
      = (a * (1 + u) * (1 + d) - 1) * (B * W) + 3500 * T * W * ((1 + d) * (1 + u)) := by ring
  have tail : 3500 * T * W * ((1 + d) * (1 + u)) ≤ 3500 * T * 2000 * (1001 / 1000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left W2000 (mul_nonneg (by norm_num) T0)) dt
      (mul_nonneg (by linarith only [d0]) (by linarith only [u0]))
      (mul_nonneg (mul_nonneg (by norm_num) T0) (by norm_num))
  linarith only [split, r, b2, b3, b4, id, tail, ηT, eta0, T0]

/-- The lower bound of the bound word `g`. -/
lemma g_lower (M : ArithModel) {γ V w : Float64Val} (f : (M.mul_rn (M.mul_rn γ V) w).IsFin) {m : ℕ}
    (γv : γ.val = (2 * (m : ℝ) + 28) * u) (g0 : 0 ≤ (M.mul_rn (M.mul_rn γ V) w).val) {Mx W τ : ℝ} (Mx0 : 0 ≤ Mx)
    (W0 : 0 ≤ W) (τ0 : 0 ≤ τ) (Vge : (1 - 50 * u) * Mx - τ ≤ V.val) (we : |w.val - W| ≤ (2 * u + 3 * u ^ 2) * W)
    (W2000 : W ≤ 2000) (w0 : 0 ≤ w.val) :
    (1 - 60 * u) * γ.val * (Mx * W) ≤ (M.mul_rn (M.mul_rn γ V) w).val + γ.val * 2001 * τ + 1002 * etaMin := by
  have u0 := u_nonneg
  have us := u_le
  have um := one_sub_u_nonneg
  have eta0 := etaMin_nonneg
  have F := mul_rn_isFin_args M f
  have γ0 : 0 ≤ γ.val := by
    rw [γv]; exact mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) (by norm_num)) u0
  have low : ∀ x : ℝ, (1 - u) * |x| - etaMin / 2 ≤ |M.rn x| := by
    intro x
    have r := abs_rn_sub_le M x
    have h := abs_sub_abs_le_abs_sub x (M.rn x)
    rw [abs_sub_comm x (M.rn x)] at h
    linarith only [r, h]
  have g1 : (1 - u) * (γ.val * ((1 - 50 * u) * Mx - τ)) - etaMin / 2 ≤ |(M.mul_rn γ V).val| := by
    rw [mul_rn_val M F.1]
    refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ um) _) (low _)
    exact le_trans (mul_le_mul_of_nonneg_left Vge γ0) (le_abs_self _)
  have g2 : (1 - u) * (((1 - u) * (γ.val * ((1 - 50 * u) * Mx - τ)) - etaMin / 2) * w.val) - etaMin / 2
      ≤ (M.mul_rn (M.mul_rn γ V) w).val := by
    have h := low ((M.mul_rn γ V).val * w.val)
    rw [← mul_rn_val M f, abs_of_nonneg g0, abs_mul, abs_of_nonneg w0] at h
    refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ um) _) h
    exact mul_le_mul_of_nonneg_right g1 w0
  have d1 : 0 ≤ 1 - 2 * u - 3 * u ^ 2 := by rw [u_eq]; norm_num
  have wlow : (1 - 2 * u - 3 * u ^ 2) * W ≤ w.val := by
    have h := (abs_le.1 we).1
    linarith only [h]
  have dW : (2 * u + 3 * u ^ 2) * W ≤ W / 2000 := by
    have k : 2 * u + 3 * u ^ 2 ≤ 1 / 2000 := by rw [u_eq]; norm_num
    exact (mul_le_mul_of_nonneg_right k W0).trans (le_of_eq (by ring))
  have whigh : w.val ≤ 2001 := by
    have h := (abs_le.1 we).2
    linarith only [h, dW, W2000]
  have K : 1 - 60 * u ≤ (1 - u) ^ 2 * (1 - 50 * u) * (1 - 2 * u - 3 * u ^ 2) := by rw [u_eq]; norm_num
  have c50 : 0 ≤ 1 - 50 * u := by linarith only [us]
  have k0 : 0 ≤ (1 - u) ^ 2 * (1 - 50 * u) := mul_nonneg (sq_nonneg _) c50
  have t1 : (1 - 60 * u) * W ≤ (1 - u) ^ 2 * (1 - 50 * u) * w.val := by
    exact (mul_le_mul_of_nonneg_right K W0).trans
      ((le_of_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left wlow k0))
  have t1' := mul_le_mul_of_nonneg_right t1 (mul_nonneg γ0 Mx0)
  have sq1 : (1 - u) ^ 2 * w.val ≤ 2001 :=
    (mul_le_of_le_one_left w0 (pow_le_one₀ um one_sub_u_le_one)).trans whigh
  have t2 := mul_le_mul_of_nonneg_right sq1 (mul_nonneg γ0 τ0)
  have t3 : (1 - u) * (etaMin / 2 * w.val) ≤ etaMin / 2 * 2001 :=
    (mul_le_of_le_one_left (mul_nonneg (div_nonneg eta0 zero_le_two) w0) one_sub_u_le_one).trans
      (mul_le_mul_of_nonneg_left whigh (div_nonneg eta0 zero_le_two))
  have id : (1 - u) * (((1 - u) * (γ.val * ((1 - 50 * u) * Mx - τ)) - etaMin / 2) * w.val) - etaMin / 2
      = (1 - u) ^ 2 * (1 - 50 * u) * w.val * (γ.val * Mx) - (1 - u) ^ 2 * w.val * (γ.val * τ)
        - (1 - u) * (etaMin / 2 * w.val) - etaMin / 2 := by ring
  have id2 : (1 - 60 * u) * γ.val * (Mx * W) = (1 - 60 * u) * W * (γ.val * Mx) := by ring
  have id3 : γ.val * 2001 * τ = 2001 * (γ.val * τ) := by ring
  linarith only [g2, t1', t2, t3, id, id2, id3, eta0]

/-- The margin `(2p+28)/(2p+30)`. -/
lemma margin {m : ℕ} (hm : m ≤ 12) :
    (1 + u) ^ (2 * m + 24) * (1 + (2 * u + 3 * u ^ 2)) - 1 ≤ 962 / 1000 * ((1 - 60 * u) * ((2 * (m : ℝ) + 28) * u)) := by
  interval_cases m <;> rw [u_eq] <;> norm_num

/-- The last line of the bound of one entry: the error of the two parts against the computed bound word `g`. -/
lemma last_step {X Y1 Y2 Br Bi W φ γ g T η : ℝ} (n : X ≤ Y1 + Y2) (o1 : Y1 ≤ φ * (Br * W) + 7100000 * T)
    (o2 : Y2 ≤ φ * (Bi * W) + 7100000 * T) (mg : φ ≤ 962 / 1000 * ((1 - 60 * u) * γ)) (BW : 0 ≤ (Br + Bi) * W)
    (gl : (1 - 60 * u) * γ * ((Br + Bi) * W) ≤ g + γ * 2001 * (20000 * T) + 1002 * η)
    (γsmall : γ * 2001 * 20000 ≤ 1) (T0 : 0 ≤ T) (ηT : η ≤ T) : X ≤ 962 / 1000 * g + 16000000 * T := by
  have φW := mul_le_mul_of_nonneg_right mg BW
  have gT : γ * 2001 * (20000 * T) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right γsmall T0
    rw [one_mul] at h1
    exact le_trans (le_of_eq (by ring)) h1
  linarith only [n, o1, o2, φW, gl, gT, ηT, T0]

/-- The share `e2` of the error, from below: two rounded products. -/
lemma e2_low {g f g2 z η : ℝ} (f0 : 0 ≤ f) (η0 : 0 ≤ η) (e1 : (1 - u) * (g * g) - η / 2 ≤ g2)
    (e2 : (1 - u) * (g2 * f) - η / 2 ≤ z) : (1 - u) ^ 2 * g ^ 2 * f - η * (f + 1) ≤ z := by
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e1 f0) one_sub_u_nonneg
  have h2 : (1 - u) * (η / 2 * f) ≤ η / 2 * f :=
    mul_le_of_le_one_left (mul_nonneg (div_nonneg η0 zero_le_two) f0) one_sub_u_le_one
  have h3 : 0 ≤ η * f := mul_nonneg η0 f0
  have id : (1 - u) * (((1 - u) * (g * g) - η / 2) * f)
      = (1 - u) ^ 2 * g ^ 2 * f - (1 - u) * (η / 2 * f) := by ring
  linarith only [h1, e2, h2, h3, id, η0]

lemma entry_bound (M : ArithModel) {m P : ℕ} (hm : m ≤ 12) (hP : P ≤ 21) {nm : ℤ} (hnm : nm.natAbs ≤ 1023)
    {h γ f : Float64Val} (hf : h.IsFin) (h0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ h.val) (h2000 : h.val ≤ 2000)
    (γf : γ.IsFin) (γv : γ.val = (2 * (m : ℝ) + 28) * u) (fnn : NonNegOrInf f)
    (E : Entry m P) (Ls Rs : Fin P → Fin m → ℝ) {Λ : ℝ} (Λ1 : 1 ≤ Λ) (ha : E.a ≤ m) (hb : E.b ≤ m)
    (tables : ∀ l i,
      ((E.L l i).IsFin ∧ |(E.L l i).val - Ls l i| ≤ u * |Ls l i| + (2 : ℝ) ^ (-1075 : ℤ) ∧ |Ls l i| ≤ Λ) ∧
      ((E.R l i).IsFin ∧ |(E.R l i).val - Rs l i| ≤ u * |Rs l i| + (2 : ℝ) ^ (-1075 : ℤ) ∧ |Rs l i| ≤ Λ))
    (coefs : ∀ l i j c,
      ((E.coef l i j c).1.IsFin ∧ IsFloat32Unbounded (E.coef l i j c).1.val ∧
        |(E.coef l i j c).1.val| ≤ 2 ^ (128 : ℤ)) ∧
      ((E.coef l i j c).2.IsFin ∧ IsFloat32Unbounded (E.coef l i j c).2.val ∧
        |(E.coef l i j c).2.val| ≤ 2 ^ (128 : ℤ)))
    {res : ComplexF × Float64Val} (hres : res ∈ entry M nm h γ f E) :
    NonNegOrInf res.2 ∧ (res.1.IsFin → res.2.IsFin → ∃ g : ℝ,
      ‖res.1.val - exact_entry nm h.val Ls Rs E‖ ≤ 962 / 1000 * g + 16000000 * ((2 : ℝ) ^ (138 : ℤ) * etaMin * Λ)
      ∧ (1 - u) ^ 2 * g ^ 2 * f.val - etaMin * (f.val + 1) ≤ res.2.val) := by
  unfold entry at hres
  dsimp only at hres
  obtain ⟨re, hre, hres⟩ := Prog.mem_bind.1 hres
  obtain ⟨im, him, hres⟩ := Prog.mem_bind.1 hres
  obtain ⟨maj, hmaj, hres⟩ := Prog.mem_bind.1 hres
  rw [Prog.mem_pure] at hres
  subst hres
  dsimp only
  have u0 := u_nonneg
  have eta0 := etaMin_nonneg
  have Λ0 : 0 ≤ Λ := zero_le_one.trans Λ1
  obtain ⟨wf, w0, werr, W0, W2000⟩ := weight_err M hf h0 h2000 (ha.trans hm) (hb.trans hm)
  have wnn := nonNegOrInf_of_fin wf w0
  have mnn : ∀ l, NonNegOrInf (maj l) := by
    intro l
    have h1 := Prog.mem_each.1 hmaj l
    unfold sandwich at h1
    obtain ⟨A, hA, h1⟩ := Prog.mem_bind.1 h1
    exact dot_nonneg M (Prog.mem_any.1 h1)
      (fun j => dot_nonneg M (Prog.mem_any.1 (Prog.mem_each.1 hA j)) (fun i => nonNegOrInf_abs _)
        (fun i => nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _)))
      (fun j => nonNegOrInf_abs _)
  have γ0 : 0 ≤ γ.val := by
    rw [γv]; exact mul_nonneg (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg m)) (by norm_num)) u0
  have gnn := nonNegOrInf_mul_rn M
    (nonNegOrInf_mul_rn M (nonNegOrInf_of_fin γf γ0) (add_up_nonneg M maj mnn)) wnn
  refine ⟨nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M gnn gnn) fnn, fun ofin efin => ?_⟩
  have F1 := mul_rn_isFin_args M ofin.1
  have F2 := mul_rn_isFin_args M ofin.2
  have F3 := mul_rn_isFin_args M efin
  have F4 := mul_rn_isFin_args M F3.1
  have F5 := mul_rn_isFin_args M F4.1
  have F6 := mul_rn_isFin_args M F5.1
  have majfin := (add_up_err M maj F6.2).1
  -- the exact middle matrices
  obtain ⟨xr, hxr⟩ : ∃ x : Fin P → Fin m → Fin m → ℝ, ∀ l i j,
      x l i j = (E.mid.exact nm fun c => (E.coef l i j c).val).re := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ x : Fin P → Fin m → Fin m → ℝ, ∀ l i j,
      x l i j = (E.mid.exact nm fun c => (E.coef l i j c).val).im := ⟨_, fun _ _ _ => rfl⟩
  have nr : ∀ l i j, Near (E.mid.of M nm (E.coef l i j)).1 (xr l i j) := fun l i j => by
    rw [hxr]; exact (mid_err M hnm (coefs l i j) E.mid).1
  have ni : ∀ l i j, Near (E.mid.of M nm (E.coef l i j)).2 (xi l i j) := fun l i j => by
    rw [hxi]; exact (mid_err M hnm (coefs l i j) E.mid).2
  have Lt := fun l i => table_size Λ1 (tables l i).1.2.1 (tables l i).1.2.2
  have Rt := fun l i => table_size Λ1 (tables l i).2.2.1 (tables l i).2.2.2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2 : ℝ) ^ (138 : ℤ) * etaMin * Λ := ⟨_, rfl⟩
  rw [← hT]
  have T0 : 0 ≤ T := by rw [hT]; exact mul_nonneg (mul_nonneg (zpow_pos two_pos _).le eta0) Λ0
  have ηT : etaMin ≤ T := by
    rw [hT]
    have h1 : 1 * etaMin ≤ (2 : ℝ) ^ (138 : ℤ) * etaMin :=
      mul_le_mul_of_nonneg_right (one_le_zpow₀ one_le_two (by norm_num)) eta0
    rw [one_mul] at h1
    exact h1.trans (le_mul_of_one_le_right (mul_nonneg (zpow_pos two_pos _).le eta0) Λ1)
  have e11 : (2 : ℝ) ^ 11 * etaMin * Λ * 1000000 ≤ T := by
    rw [hT]
    have c : (2 : ℝ) ^ 11 * 1000000 ≤ (2 : ℝ) ^ (138 : ℤ) := by norm_num
    have h1 := mul_le_mul_of_nonneg_right c (mul_nonneg eta0 Λ0)
    refine le_trans (le_of_eq (by ring)) (h1.trans (le_of_eq (by ring)))
  have e00 : 0 ≤ (2 : ℝ) ^ 11 * etaMin * Λ := mul_nonneg (mul_nonneg (by norm_num) eta0) Λ0
  have close3 : ∀ (X : Fin P → Fin m → Fin m → Float64Val) (x : Fin P → Fin m → Fin m → ℝ),
      (∀ l i j, Near (X l i j) (x l i j)) → ∀ l i j,
      |(E.L l i).val * (X l i j).val * (E.R l j).val - Ls l i * x l i j * Rs l j|
        ≤ ((1 + u) ^ 3 - 1) * |Ls l i * x l i j * Rs l j| + 9 / 8 * T := by
    intro X x hX l i j
    rw [hT]
    exact prod3 Λ1 (Lt l i).1 (hX l i j).2.1 (Rt l j).1 (tables l i).1.2.2 (hX l i j).2.2 (tables l j).2.2.2
  have part : ∀ (r : Fin P → Float64Val) (X : Fin P → Fin m → Fin m → Float64Val) (x : Fin P → Fin m → Fin m → ℝ),
      (∀ l, r l ∈ sandwich M (E.L l) (fun i j => X l i j) (E.R l)) → (add_up M r).IsFin →
      (∀ l i j, Near (X l i j) (x l i j)) →
      |(add_up M r).val - ∑ l, ∑ i, ∑ j, Ls l i * x l i j * Rs l j|
        ≤ ((1 + u) ^ (2 * m + 23) - 1) * (∑ l, ∑ i, ∑ j, |Ls l i * x l i j * Rs l j|) + 3500 * T := by
    intro r X x hr rf hX
    have rfin := (add_up_err M r rf).1
    have lv := fun l => sandwich_err M hm (hr l) (rfin l) Λ1 (fun j => (Rt l j).2.1)
    have δ0 : 0 ≤ 3024 * (9 / 8 * T) := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) T0)
    have up : ∑ l, ∑ i, ∑ j, |(E.L l i).val * (X l i j).val * (E.R l j).val|
        ≤ (1 + u) ^ 3 * (∑ l, ∑ i, ∑ j, |Ls l i * x l i j * Rs l j|) + 3024 * (9 / 8 * T) := by
      refine sum3_le hP hm (mul_nonneg (by norm_num) T0) fun l i j => ?_
      have h1 := close3 X x hX l i j
      have h2 := abs_sub_abs_le_abs_sub ((E.L l i).val * (X l i j).val * (E.R l j).val) (Ls l i * x l i j * Rs l j)
      linarith only [h1, h2]
    have close : |(∑ l, ∑ i, ∑ j, (E.L l i).val * (X l i j).val * (E.R l j).val)
          - ∑ l, ∑ i, ∑ j, Ls l i * x l i j * Rs l j|
        ≤ ((1 + u) ^ 3 - 1) * (∑ l, ∑ i, ∑ j, |Ls l i * x l i j * Rs l j|) + 3024 * (9 / 8 * T) := by
      have each : ∀ l, |(∑ i, ∑ j, (E.L l i).val * (X l i j).val * (E.R l j).val)
            - ∑ i, ∑ j, Ls l i * x l i j * Rs l j|
          ≤ ∑ i, ∑ j, |(E.L l i).val * (X l i j).val * (E.R l j).val - Ls l i * x l i j * Rs l j| := by
        intro l
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => each l).trans ?_)
      exact sum3_le hP hm (mul_nonneg (by norm_num) T0) fun l i j => close3 X x hX l i j
    have v := value_err M hP hm r (fun l => ∑ i, ∑ j, (E.L l i).val * (X l i j).val * (E.R l j).val)
      (fun l => ∑ i, ∑ j, |(E.L l i).val * (X l i j).val * (E.R l j).val|)
      (∑ l, ∑ i, ∑ j, Ls l i * x l i j * Rs l j) (∑ l, ∑ i, ∑ j, |Ls l i * x l i j * Rs l j|)
      (2 ^ 11 * etaMin * Λ) (3024 * (9 / 8 * T)) e00 δ0 lv
      (fun l => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _))
      up close rf
    refine v.trans (add_le_add le_rfl ?_)
    generalize (2 : ℝ) ^ 11 * etaMin * Λ = e at e11 e00 ⊢
    linarith only [e11, e00, T0]
  have Vre := part re (fun l i j => (E.mid.of M nm (E.coef l i j)).1) xr (fun l => Prog.mem_each.1 hre l) F1.1 nr
  have Vim := part im (fun l i j => (E.mid.of M nm (E.coef l i j)).2) xi (fun l => Prog.mem_each.1 him l) F2.1 ni
  have B0 : ∀ x : Fin P → Fin m → Fin m → ℝ, 0 ≤ ∑ l, ∑ i, ∑ j, |Ls l i * x l i j * Rs l j| := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have SB : ∀ x : Fin P → Fin m → Fin m → ℝ,
      |∑ l, ∑ i, ∑ j, Ls l i * x l i j * Rs l j| ≤ ∑ l, ∑ i, ∑ j, |Ls l i * x l i j * Rs l j| := fun x =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
  have o1 := out_part M ofin.1 (B0 xr) (SB xr) T0 ηT Vre werr W0 W2000
  have o2 := out_part M ofin.2 (B0 xi) (SB xi) T0 ηT Vim werr W0 W2000
  rw [show 2 * m + 23 + 1 = 2 * m + 24 by omega] at o1 o2
  have Cre : (exact_entry nm h.val Ls Rs E).re = (∑ l, ∑ i, ∑ j, Ls l i * xr l i j * Rs l j)
      * (h.val / Real.sqrt ((2 * E.a + 1) * (2 * E.b + 1))) := by
    simp only [exact_entry, Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, hxr]
  have Cim : (exact_entry nm h.val Ls Rs E).im = (∑ l, ∑ i, ∑ j, Ls l i * xi l i j * Rs l j)
      * (h.val / Real.sqrt ((2 * E.a + 1) * (2 * E.b + 1))) := by
    simp only [exact_entry, Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, hxi]
  have n := Complex.norm_le_abs_re_add_abs_im
    (ComplexF.val (M.mul_rn (add_up M re) (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1))))),
        M.mul_rn (add_up M im) (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1))))))
      - exact_entry nm h.val Ls Rs E)
  rw [Complex.sub_re, Complex.sub_im, Cre, Cim] at n
  change _ ≤ |(M.mul_rn (add_up M re) (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1)))))).val - _|
      + |(M.mul_rn (add_up M im) (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1)))))).val - _| at n
  -- the majorant
  have X' := fun l i j => mod_sum M (nr l i j) (ni l i j)
  have mv := fun l => sandwich_nonneg M hm (Prog.mem_each.1 hmaj l) (majfin l) Λ1
    (fun j => by rw [val_abs, abs_abs]; exact (Rt l j).2.1) (fun i => by rw [val_abs]; exact abs_nonneg _)
    (fun i j => (X' l i j).2) (fun j => by rw [val_abs]; exact abs_nonneg _)
  have B'0 : ∀ l, 0 ≤ ∑ i, ∑ j, (E.L l i).abs.val
      * (M.add_rn (E.mid.of M nm (E.coef l i j)).1.abs (E.mid.of M nm (E.coef l i j)).2.abs).val * (E.R l j).abs.val := by
    intro l
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg ?_ (X' l i j).2) ?_
    · rw [val_abs]; exact abs_nonneg _
    · rw [val_abs]; exact abs_nonneg _
  have low : (1 - u) ^ 4 * ((∑ l, ∑ i, ∑ j, |Ls l i * xr l i j * Rs l j|)
        + ∑ l, ∑ i, ∑ j, |Ls l i * xi l i j * Rs l j|) - 18144 * T
      ≤ ∑ l, ∑ i, ∑ j, (E.L l i).abs.val
        * (M.add_rn (E.mid.of M nm (E.coef l i j)).1.abs (E.mid.of M nm (E.coef l i j)).2.abs).val * (E.R l j).abs.val := by
    have h1 : ∑ l, ∑ i, ∑ j, (1 - u) ^ 4 * (|Ls l i| * (|xr l i j| + |xi l i j|) * |Rs l j|)
        ≤ 1 * (∑ l, ∑ i, ∑ j, (E.L l i).abs.val
          * (M.add_rn (E.mid.of M nm (E.coef l i j)).1.abs (E.mid.of M nm (E.coef l i j)).2.abs).val
          * (E.R l j).abs.val) + 3024 * (6 * T) := by
      refine sum3_le hP hm (mul_nonneg (by norm_num) T0) fun l i j => ?_
      simp only [val_abs (E.L l i), val_abs (E.R l j), hT]
      refine low3 Λ1 (Lt l i).2.2 (Rt l j).2.2 (Lt l i).2.1 (Rt l j).2.1 (add_nonneg (abs_nonneg _) (abs_nonneg _))
        ?_ (X' l i j).1
      rw [two_mul]
      exact add_le_add (nr l i j).2.2 (ni l i j).2.2
    have e : ∑ l, ∑ i, ∑ j, (1 - u) ^ 4 * (|Ls l i| * (|xr l i j| + |xi l i j|) * |Rs l j|)
        = (1 - u) ^ 4 * ((∑ l, ∑ i, ∑ j, |Ls l i * xr l i j * Rs l j|)
          + ∑ l, ∑ i, ∑ j, |Ls l i * xi l i j * Rs l j|) := by
      simp only [abs_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, one_mul] at h1
    linarith only [h1]
  have Mge := major_ge M hP hm maj _ _ (2 ^ 11 * etaMin * Λ) (18144 * T) e00 (mul_nonneg (by norm_num) T0) B'0
    (add_nonneg (B0 xr) (B0 xi)) mv low F6.2
  have Mge' : (1 - 50 * u) * ((∑ l, ∑ i, ∑ j, |Ls l i * xr l i j * Rs l j|)
        + ∑ l, ∑ i, ∑ j, |Ls l i * xi l i j * Rs l j|) - 20000 * T ≤ (add_up M maj).val := by
    refine le_trans (sub_le_sub_left ?_ _) Mge
    generalize (2 : ℝ) ^ 11 * etaMin * Λ = e at e11 e00 ⊢
    linarith only [e11, e00, T0]
  have g0 := gnn.2 F4.1
  have gl := g_lower M F4.1 γv g0 (add_nonneg (B0 xr) (B0 xi)) W0 (mul_nonneg (by norm_num) T0) Mge' werr W2000 w0
  have mg := margin hm
  rw [← γv] at mg
  have γsmall : γ.val * 2001 * 20000 ≤ 1 := by
    have mR : (m : ℝ) ≤ 12 := by exact_mod_cast hm
    have h1 : γ.val ≤ 52 * u := by
      rw [γv]; exact mul_le_mul_of_nonneg_right (by linarith only [mR]) u0
    have h2 : (52 : ℝ) * u * 2001 * 20000 ≤ 1 := by rw [u_eq]; norm_num
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) (by norm_num)) h2
  refine ⟨(M.mul_rn (M.mul_rn γ (add_up M maj)) (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1)))))).val,
    ?_, ?_⟩
  · exact last_step n o1 o2 mg (mul_nonneg (add_nonneg (B0 xr) (B0 xi)) W0) gl γsmall T0 ηT
  · have f0 : 0 ≤ f.val := fnn.2 F3.2
    have gg := mul_rn_val M F3.1
    have e1 := rn_low M (mul_self_nonneg (M.mul_rn (M.mul_rn γ (add_up M maj))
      (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1)))))).val)
    rw [← gg] at e1
    have g20 : 0 ≤ (M.mul_rn (M.mul_rn (M.mul_rn γ (add_up M maj))
        (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1))))))
        (M.mul_rn (M.mul_rn γ (add_up M maj))
        (M.div_rn h (M.sqrt_rn (lit M ((2 * E.a + 1) * (2 * E.b + 1))))))).val := by
      rw [gg]; exact rn_nonneg M (mul_self_nonneg _)
    have e2 := rn_low M (mul_nonneg g20 f0)
    rw [← mul_rn_val M efin] at e2
    exact e2_low f0 eta0 e1 e2

end holds.splines
