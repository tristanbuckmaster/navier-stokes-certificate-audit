import Audit.Common.Ball

/-!
# The size of a ball, and upper bounds for one rounded operation

For `Common/Lengths.md`, section 3. The size of a real ball is `|h| + |l| + r`, of a complex ball
`|h₁| + |h₂| + |l₁| + |l₂| + r`. Here: upper bounds for each rounded operation, as long as the exact value is at most
`2^1000`. They also derive that the result is finite.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b

namespace Common.Lengths

/-- The largest exact value for which the lemmas below derive a finite result. -/
noncomputable def big : ℝ := 2 ^ (1000 : ℤ)

lemma big_pos : 0 < big := by unfold big; positivity

lemma u_pos' : 0 ≤ u := u_nonneg

lemma eta_pos' : 0 < etaMin := etaMin_pos

lemma u_tiny : u ≤ 1 / 10 ^ 15 := u_le

lemma eta_le_big : etaMin ≤ big := by
  unfold etaMin big
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `a` is finite and at most `A` in size. -/
def Le (a : Float64Val) (A : ℝ) : Prop := a.IsFin ∧ |a.val| ≤ A

/-- `a` is finite, not negative and at most `A`. -/
def Up (a : Float64Val) (A : ℝ) : Prop := a.IsFin ∧ 0 ≤ a.val ∧ a.val ≤ A

lemma Le.nonneg {a : Float64Val} {A : ℝ} (h : Le a A) : 0 ≤ A := le_trans (abs_nonneg _) h.2

lemma Up.nonneg {a : Float64Val} {A : ℝ} (h : Up a A) : 0 ≤ A := le_trans h.2.1 h.2.2

lemma Le.mono {a : Float64Val} {A B : ℝ} (h : Le a A) (hb : A ≤ B) : Le a B := ⟨h.1, h.2.trans hb⟩

lemma Up.mono {a : Float64Val} {A B : ℝ} (h : Up a A) (hb : A ≤ B) : Up a B := ⟨h.1, h.2.1, h.2.2.trans hb⟩

lemma Up.le {a : Float64Val} {A : ℝ} (h : Up a A) : Le a A := ⟨h.1, by rw [abs_of_nonneg h.2.1]; exact h.2.2⟩

lemma le_self {a : Float64Val} (h : a.IsFin) : Le a |a.val| := ⟨h, le_rfl⟩

lemma up_self {a : Float64Val} (h : a.IsFin) (h0 : 0 ≤ a.val) : Up a a.val := ⟨h, h0, le_rfl⟩

lemma up_abs {a : Float64Val} {A : ℝ} (h : Le a A) : Up a.abs A :=
  ⟨isFin_abs_iff.2 h.1, by rw [val_abs]; exact abs_nonneg _, by rw [val_abs]; exact h.2⟩

lemma le_neg {a : Float64Val} {A : ℝ} (h : Le a A) : Le a.neg A :=
  ⟨isFin_neg_iff.2 h.1, by rw [val_neg, abs_neg]; exact h.2⟩

lemma le_zero : Le float64Zero 0 := ⟨trivial, by change |(0 : ℝ)| ≤ 0; simp⟩

lemma up_zero : Up float64Zero 0 := ⟨trivial, le_rfl, le_rfl⟩

lemma le_finite {x : ℝ} {hx : IsFloat64 x} {A : ℝ} (h : |x| ≤ A) : Le (.finite x hx) A := ⟨trivial, h⟩

lemma up_finite {x : ℝ} {hx : IsFloat64 x} (h : 0 ≤ x) : Up (.finite x hx) x := ⟨trivial, h, le_rfl⟩

/-! ### Large and small powers of two

They have names so that `linarith` takes them as letters. -/

noncomputable def P400 : ℝ := 2 ^ (400 : ℤ)
noncomputable def P500 : ℝ := 2 ^ (500 : ℤ)
noncomputable def P800 : ℝ := 2 ^ (800 : ℤ)
noncomputable def P900 : ℝ := 2 ^ (900 : ℤ)
noncomputable def P990 : ℝ := 2 ^ (990 : ℤ)
noncomputable def Q998 : ℝ := 2 ^ (-998 : ℤ)
noncomputable def Q999 : ℝ := 2 ^ (-999 : ℤ)
noncomputable def Q1000 : ℝ := 2 ^ (-1000 : ℤ)

lemma zpow_mul_le {c : ℝ} (k m n : ℤ) (hc : c ≤ 2 ^ k) (h : k + m ≤ n) : c * 2 ^ m ≤ (2 : ℝ) ^ n := by
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← zpow_add₀ two_ne_zero]
  exact zpow_le_zpow_right₀ (by norm_num) h

lemma P400_pos : 0 < P400 := by unfold P400; positivity
lemma P500_pos : 0 < P500 := by unfold P500; positivity
lemma P800_pos : 0 < P800 := by unfold P800; positivity
lemma P900_pos : 0 < P900 := by unfold P900; positivity
lemma P990_pos : 0 < P990 := by unfold P990; positivity
lemma Q998_pos : 0 < Q998 := by unfold Q998; positivity
lemma Q999_pos : 0 < Q999 := by unfold Q999; positivity
lemma Q1000_pos : 0 < Q1000 := by unfold Q1000; positivity

lemma one_le_P400 : 1 ≤ P400 := one_le_zpow₀ (by norm_num) (by norm_num)
lemma P400_le_P800 : P400 ≤ P800 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
lemma P400_le_P990 : P400 ≤ P990 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
lemma P900_le_big : P900 ≤ big := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
lemma P990_le_big : P990 ≤ big := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
lemma P400_sq : P400 * P400 = P800 := by
  unfold P400 P800; rw [← zpow_add₀ two_ne_zero]; norm_num
lemma four_P400_le_P500 : 4 * P400 ≤ P500 := zpow_mul_le 2 400 500 (by norm_num) (by norm_num)
lemma four_P500_le_big : 4 * P500 ≤ big := zpow_mul_le 2 500 1000 (by norm_num) (by norm_num)
lemma mul_P800_le_big : 1000 * P800 ≤ big := zpow_mul_le 10 800 1000 (by norm_num) (by norm_num)
lemma mul_P900_le_P990 : 1000 * P900 ≤ P990 := zpow_mul_le 10 900 990 (by norm_num) (by norm_num)
lemma mul_P990_le_big : 10 * P990 ≤ big := zpow_mul_le 4 990 1000 (by norm_num) (by norm_num)
lemma mul_eta_le_P900 : 100 * etaMin ≤ P900 := zpow_mul_le 7 (-1074) 900 (by norm_num) (by norm_num)
lemma mul_eta_le_Q1000 : 4 * etaMin ≤ Q1000 := zpow_mul_le 2 (-1074) (-1000) (by norm_num) (by norm_num)
lemma mul_eta_le_Q998 : 54 * etaMin ≤ Q998 := zpow_mul_le 6 (-1074) (-998) (by norm_num) (by norm_num)
lemma eta_le_one : etaMin ≤ 1 := by
  unfold etaMin; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
lemma Q1000_le_one : Q1000 ≤ 1 := by
  unfold Q1000; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
lemma Q999_eq : Q999 = 2 * Q1000 := by
  unfold Q999 Q1000; rw [show (-999 : ℤ) = 1 + -1000 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
lemma Q998_eq : Q998 = 2 * Q999 := by
  unfold Q998 Q999; rw [show (-998 : ℤ) = 1 + -999 by norm_num, zpow_add₀ two_ne_zero, zpow_one]

/-! ### Rounding to nearest -/

lemma rn_abs_le (M : ArithModel) (x : ℝ) : |M.rn x| ≤ (1 + u) * |x| + etaMin := by
  have h := abs_rn_sub_le M x
  have := abs_sub_abs_le_abs_sub (M.rn x) x
  have := eta_pos'
  linarith

lemma rn_fin (M : ArithModel) {x : ℝ} (h : |x| ≤ big) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x := by
  have fin : (roundRNVal M.rn M.rn_mem x).IsFin := by
    refine (roundRNVal_isFin_iff M).2 ((rn_abs_le M x).trans ?_)
    refine le_trans ?_ (two_zpow_le_omegaMax (e := 1002) (by norm_num))
    have e : (2 : ℝ) ^ (1002 : ℤ) = 4 * big := by
      unfold big
      rw [show (1002 : ℤ) = 2 + 1000 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h1 : (1 + u) * |x| ≤ 2 * big :=
      mul_le_mul (by have := u_tiny; linarith) h (abs_nonneg _) (by norm_num)
    rw [e]
    exact (add_le_add h1 eta_le_big).trans (by have := big_pos.le; linarith only [this])
  exact ⟨fin, roundRNVal_val M fin⟩

lemma add_rn_le (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Le a A) (hb : Le b B) (h : A + B ≤ big) :
    Le (M.add_rn a b) ((1 + u) * (A + B)) ∧ |(M.add_rn a b).val| ≤ (1 + u) * |a.val + b.val| := by
  have hx : |a.val + b.val| ≤ A + B := (abs_add_le _ _).trans (add_le_add ha.2 hb.2)
  obtain ⟨fin, v⟩ := rn_fin M (hx.trans h)
  rw [← add_rn_finite M ha.1 hb.1] at fin v
  have err := rn_add_err M (isFloat64Unbounded_val ha.1) (isFloat64Unbounded_val hb.1)
  have key : |(M.add_rn a b).val| ≤ (1 + u) * |a.val + b.val| := by
    rw [v]
    have := abs_sub_abs_le_abs_sub (M.rn (a.val + b.val)) (a.val + b.val)
    linarith
  exact ⟨⟨fin, key.trans (mul_le_mul_of_nonneg_left hx (by have := u_pos'; linarith))⟩, key⟩

lemma sub_rn_le (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Le a A) (hb : Le b B) (h : A + B ≤ big) :
    Le (M.sub_rn a b) ((1 + u) * (A + B)) ∧ |(M.sub_rn a b).val| ≤ (1 + u) * |a.val - b.val| := by
  have e : M.sub_rn a b = M.add_rn a b.neg := by rw [M.sub_rn_eq, M.add_rn_eq]
  have := add_rn_le M ha (le_neg hb) h
  rw [e]; rwa [val_neg, ← sub_eq_add_neg] at this

private lemma rn_le_prod (M : ArithModel) {x X : ℝ} (hx : |x| ≤ X) (h : X ≤ big) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ |(roundRNVal M.rn M.rn_mem x).val| ≤ (1 + u) * X + etaMin := by
  obtain ⟨fin, v⟩ := rn_fin M (hx.trans h)
  refine ⟨fin, ?_⟩
  rw [v]
  exact (rn_abs_le M x).trans (add_le_add (mul_le_mul_of_nonneg_left hx (by have := u_pos'; linarith)) le_rfl)

lemma mul_rn_le (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Le a A) (hb : Le b B) (h : A * B ≤ big) :
    Le (M.mul_rn a b) ((1 + u) * (A * B) + etaMin) := by
  have hx : |a.val * b.val| ≤ A * B := by rw [abs_mul]; exact mul_le_mul ha.2 hb.2 (abs_nonneg _) ha.nonneg
  have := rn_le_prod M hx h
  rwa [← mul_rn_finite M ha.1 hb.1] at this

lemma fma_rn_le (M : ArithModel) {a b c : Float64Val} {A B C : ℝ} (ha : Le a A) (hb : Le b B) (hc : Le c C)
    (h : A * B + C ≤ big) : Le (M.fma_rn a b c) ((1 + u) * (A * B + C) + etaMin) := by
  have hx : |a.val * b.val + c.val| ≤ A * B + C := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hc.2)
    rw [abs_mul]; exact mul_le_mul ha.2 hb.2 (abs_nonneg _) ha.nonneg
  have := rn_le_prod M hx h
  rwa [← fma_rn_finite M ha.1 hb.1 hc.1] at this

/-! ### Rounding upwards -/

/-- Rounding upwards costs at most `2 u x + η`. -/
lemma ru_le' (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : M.ru x ≤ (1 + 2 * u) * x + etaMin := by
  have := eta_pos'
  have := u_pos'
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) x with large | small
  · have := ru_le_of_ge M large
    linarith
  · set n : ℤ := ⌈x / etaMin⌉ with hn
    have n0 : 0 ≤ n := Int.ceil_nonneg (by positivity)
    have nle : n ≤ 2 ^ 52 := by
      refine Int.ceil_le.2 ?_
      rw [div_le_iff₀ eta_pos']
      refine le_trans small.le (le_of_eq ?_)
      unfold etaMin
      rw [show (((2 : ℤ) ^ 52 : ℤ) : ℝ) = (2 : ℝ) ^ (52 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]; norm_num
    have fl : IsFloat64Unbounded ((n : ℝ) * (2 : ℝ) ^ (-1074 : ℤ)) := by
      refine isFloat64Unbounded_dyadic ?_ le_rfl
      rw [abs_of_nonneg n0]
      exact le_trans nle (by norm_num)
    have up : x ≤ (n : ℝ) * etaMin := by
      rw [← div_le_iff₀ eta_pos']; exact Int.le_ceil _
    have lt : (n : ℝ) * etaMin ≤ x + etaMin := by
      have := (Int.ceil_lt_add_one (x / etaMin)).le
      have := mul_le_mul_of_nonneg_right this eta_pos'.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ eta_pos'.ne'] at this
    have := ru_le_of_le M fl up
    change M.ru x ≤ (n : ℝ) * etaMin at this
    have : 0 ≤ 2 * u * x := by positivity
    linarith

lemma ru_fin (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ big) :
    Up (roundRUVal M.ru M.ru_mem x) ((1 + 2 * u) * x + etaMin) ∧ x ≤ (roundRUVal M.ru M.ru_mem x).val := by
  have le := ru_le' M hx
  have ge := le_ru M x
  have small : |M.ru x| ≤ omegaMax := by
    rw [abs_of_nonneg (hx.trans ge)]
    refine le.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 1002) (by norm_num)))
    have e : (2 : ℝ) ^ (1002 : ℤ) = 4 * big := by
      unfold big
      rw [show (1002 : ℤ) = 2 + 1000 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    have h1 : (1 + 2 * u) * x ≤ 2 * big := mul_le_mul (by have := u_tiny; linarith) h hx (by norm_num)
    rw [e]
    exact (add_le_add h1 eta_le_big).trans (by have := big_pos.le; linarith only [this])
  have eq : roundRUVal M.ru M.ru_mem x = .finite (M.ru x) ⟨M.ru_mem x, small⟩ := by
    unfold roundRUVal; rw [dif_pos small]
  rw [eq]
  exact ⟨⟨trivial, hx.trans ge, le⟩, ge⟩

private lemma ru_up (M : ArithModel) {x X : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) (h : X ≤ big) :
    Up (roundRUVal M.ru M.ru_mem x) ((1 + 2 * u) * X + etaMin) ∧ x ≤ (roundRUVal M.ru M.ru_mem x).val := by
  obtain ⟨a, b⟩ := ru_fin M h0 (hx.trans h)
  exact ⟨a.mono (add_le_add (mul_le_mul_of_nonneg_left hx (by have := u_pos'; linarith)) le_rfl), b⟩

lemma add_ru_up (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Up a A) (hb : Up b B) (h : A + B ≤ big) :
    Up (M.add_ru a b) ((1 + 2 * u) * (A + B) + etaMin) ∧ a.val + b.val ≤ (M.add_ru a b).val := by
  have := ru_up M (add_nonneg ha.2.1 hb.2.1) (add_le_add ha.2.2 hb.2.2) h
  rwa [← add_ru_finite M ha.1 hb.1] at this

lemma mul_ru_up (M : ArithModel) {a b : Float64Val} {A B : ℝ} (ha : Up a A) (hb : Up b B) (h : A * B ≤ big) :
    Up (M.mul_ru a b) ((1 + 2 * u) * (A * B) + etaMin) ∧ a.val * b.val ≤ (M.mul_ru a b).val := by
  have := ru_up M (mul_nonneg ha.2.1 hb.2.1) (mul_le_mul ha.2.2 hb.2.2 hb.2.1 ha.nonneg) h
  rwa [← mul_ru_finite M ha.1 hb.1] at this

lemma fma_ru_up (M : ArithModel) {a b c : Float64Val} {A B C : ℝ} (ha : Up a A) (hb : Up b B) (hc : Up c C)
    (h : A * B + C ≤ big) :
    Up (M.fma_ru a b c) ((1 + 2 * u) * (A * B + C) + etaMin) ∧ a.val * b.val + c.val ≤ (M.fma_ru a b c).val := by
  have := ru_up M (add_nonneg (mul_nonneg ha.2.1 hb.2.1) hc.2.1)
    (add_le_add (mul_le_mul ha.2.2 hb.2.2 hb.2.1 ha.nonneg) hc.2.2) h
  rwa [← fma_ru_finite M ha.1 hb.1 hc.1] at this

/-! ### The size of a ball -/

/-- The size `|h| + |l| + r` of a real ball (page, section 3). -/
noncomputable def sizeR (a : RealBall) : ℝ := |a.hi.val| + |a.lo.val| + a.rad.val

/-- The size `|h₁| + |h₂| + |l₁| + |l₂| + r` of a complex ball. -/
noncomputable def sizeC (a : ComplexBall) : ℝ := |a.hi.val| + |a.ihi.val| + |a.lo.val| + |a.ilo.val| + a.rad.val

/-- All numbers of the ball are finite, the radius is not negative and the size is at most `B`. -/
def BoundR (a : RealBall) (B : ℝ) : Prop :=
  a.hi.IsFin ∧ a.lo.IsFin ∧ a.rad.IsFin ∧ 0 ≤ a.rad.val ∧ sizeR a ≤ B

/-- As `BoundR`, for a complex ball. -/
def BoundC (a : ComplexBall) (B : ℝ) : Prop :=
  a.hi.IsFin ∧ a.lo.IsFin ∧ a.ihi.IsFin ∧ a.ilo.IsFin ∧ a.rad.IsFin ∧ 0 ≤ a.rad.val ∧ sizeC a ≤ B

lemma sizeR_nonneg {a : RealBall} (h : 0 ≤ a.rad.val) : 0 ≤ sizeR a := by
  unfold sizeR; positivity

lemma BoundR.nonneg {a : RealBall} {B : ℝ} (h : BoundR a B) : 0 ≤ B :=
  (sizeR_nonneg h.2.2.2.1).trans h.2.2.2.2

lemma sizeC_nonneg {a : ComplexBall} (h : 0 ≤ a.rad.val) : 0 ≤ sizeC a := by
  unfold sizeC; positivity

lemma BoundC.nonneg {a : ComplexBall} {B : ℝ} (h : BoundC a B) : 0 ≤ B :=
  (sizeC_nonneg h.2.2.2.2.2.1).trans h.2.2.2.2.2.2

/-- A ball with finite numbers and a radius that is not negative has its size as bound. -/
lemma boundR_self {a : RealBall} (h : a.hi.IsFin) (l : a.lo.IsFin) (r : a.rad.IsFin) (r0 : 0 ≤ a.rad.val) :
    BoundR a (sizeR a) := ⟨h, l, r, r0, le_rfl⟩

lemma boundC_self {a : ComplexBall} (h : a.hi.IsFin) (l : a.lo.IsFin) (ih : a.ihi.IsFin) (il : a.ilo.IsFin)
    (r : a.rad.IsFin) (r0 : 0 ≤ a.rad.val) : BoundC a (sizeC a) := ⟨h, l, ih, il, r, r0, le_rfl⟩

end Common.Lengths
