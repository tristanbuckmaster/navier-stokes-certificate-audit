import Audit.Common.Library

/-!
# Helpers for `defect/projected.py` and `defect/projected_stage.py`

Relative factors of rounded numbers, floats as multiples of a power of two, and exact halving.
Nothing here is about one function of the program.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected.Rel

/-! ### Floats lie on a grid -/

lemma mant_lt {m : ℤ} (hm : |m| ≤ 2 ^ 53 - 1) : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
  have h1 : |m| < 2 ^ 53 := by omega
  rw [← Int.cast_abs, show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, zpow_natCast]
  exact_mod_cast h1

/-- A float of size at least `2^k` is a whole multiple of `2^(k-52)`. -/
lemma grid {x : ℝ} (hx : IsFloat64Unbounded x) {k : ℤ} (h : (2 : ℝ) ^ k ≤ |x|) :
    ∃ n : ℤ, x = (n : ℝ) * (2 : ℝ) ^ (k - 52) := by
  obtain ⟨m, e, hm, -, rfl⟩ := hx
  have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := mant_lt hm
  have e0 : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
  have lt : (2 : ℝ) ^ k < 2 ^ (53 + e) := by
    refine h.trans_lt ?_
    rw [abs_mul, abs_of_pos e0, zpow_add₀ two_ne_zero]
    exact mul_lt_mul_of_pos_right hm' e0
  have hk : k < 53 + e := (zpow_lt_zpow_iff_right₀ one_lt_two).1 lt
  refine ⟨m * 2 ^ (e - (k - 52)).toNat, ?_⟩
  have en : (((e - (k - 52)).toNat : ℕ) : ℤ) = e - (k - 52) := Int.toNat_of_nonneg (by omega)
  have ee : (2 : ℝ) ^ e = (2 : ℝ) ^ (e - (k - 52)).toNat * (2 : ℝ) ^ (k - 52) := by
    rw [← zpow_natCast, en, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  rw [ee]
  push_cast
  ring

/-- A multiple of `2^g` that is not 0 has size at least `2^g`. -/
lemma grid_size {n : ℤ} {g : ℤ} (h : (n : ℝ) * (2 : ℝ) ^ g ≠ 0) : (2 : ℝ) ^ g ≤ |(n : ℝ) * (2 : ℝ) ^ g| := by
  have g0 : (0 : ℝ) < 2 ^ g := zpow_pos two_pos _
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  rw [abs_mul, abs_of_pos g0]
  exact le_mul_of_one_le_left g0.le h1

/-- Half of a float is a float, if it is not very small. -/
lemma half_float {s : ℝ} (hs : IsFloat64Unbounded s) (h : s = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ |s|) :
    IsFloat64Unbounded (s / 2) := by
  rcases h with h | h
  · rw [h, zero_div]
    exact isFloat64Unbounded_zero
  · obtain ⟨n, hn⟩ := grid hs h
    obtain ⟨m, e, hm, he, rfl⟩ := hs
    by_cases hm0 : m = 0
    · subst hm0
      simpa using isFloat64Unbounded_zero
    refine ⟨m, e - 1, hm, ?_, ?_⟩
    · have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := mant_lt hm
      have e0 : (0 : ℝ) < 2 ^ e := zpow_pos two_pos _
      have lt : (2 : ℝ) ^ (-1000 : ℤ) < 2 ^ (53 + e) := by
        refine h.trans_lt ?_
        rw [abs_mul, abs_of_pos e0, zpow_add₀ two_ne_zero]
        exact mul_lt_mul_of_pos_right hm' e0
      have := (zpow_lt_zpow_iff_right₀ one_lt_two).1 lt
      omega
    · rw [zpow_sub_one₀ two_ne_zero]
      ring

/-! ### Rounded numbers within a factor -/

/-- `1 + 2u`: the factor that pays one rounding on both sides. -/
noncomputable def cu : ℝ := 1 + 2 * u

lemma one_le_cu : 1 ≤ cu := by unfold cu; linarith [u_nonneg]

lemma cu_pos : 0 < cu := lt_of_lt_of_le one_pos one_le_cu

/-- `x` is finite, and `x.val` and the positive number `y` differ at most by the factor `f`. -/
def Within (x : Float64Val) (y f : ℝ) : Prop := x.IsFin ∧ 0 < y ∧ y ≤ x.val * f ∧ x.val ≤ y * f

lemma Within.val_pos {x y f} (h : Within x y f) (hf : 0 ≤ f) : 0 < x.val := by
  by_contra hc
  exact absurd (h.2.1.trans_le h.2.2.1) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hf))

lemma Within.mono {x y f g} (h : Within x y f) (hf : 0 ≤ f) (hfg : f ≤ g) : Within x y g :=
  ⟨h.1, h.2.1, h.2.2.1.trans (mul_le_mul_of_nonneg_left hfg (h.val_pos hf).le),
    h.2.2.2.trans (mul_le_mul_of_nonneg_left hfg h.2.1.le)⟩

lemma Within.exact {x : Float64Val} (hx : x.IsFin) (h : 0 < x.val) : Within x x.val 1 :=
  ⟨hx, h, by rw [mul_one], by rw [mul_one]⟩

/-- The range in which the rules below work. -/
def Mid (y : ℝ) : Prop := 1 / 10 ^ 200 ≤ y ∧ y ≤ 10 ^ 200

lemma Mid.pos {y} (h : Mid y) : 0 < y := lt_of_lt_of_le (by positivity) h.1

lemma four_big : (4 : ℝ) * 10 ^ 200 ≤ 2 ^ 999 := by
  have h : ((10 : ℝ) ^ 3) ^ 67 ≤ (2 ^ 10) ^ 67 := pow_le_pow_left₀ (by positivity) (by norm_num) 67
  rw [← pow_mul, ← pow_mul] at h
  have h1 : (4 : ℝ) * 10 ^ 200 ≤ 4 * 10 ^ (3 * 67) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by norm_num)
  have h2 : (4 : ℝ) * 2 ^ (10 * 67) = 2 ^ (10 * 67 + 2) := by
    rw [pow_add, mul_comm]
    norm_num
  refine h1.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_)
  rw [h2]
  exact pow_le_pow_right₀ one_le_two (by norm_num)

lemma mid_low : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 10 ^ 200 / 2 := by
  rw [zpow_neg, ← one_div, show (1000 : ℤ) = ((1000 : ℕ) : ℤ) from rfl, zpow_natCast, div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h := four_big.trans (pow_le_pow_right₀ one_le_two (by norm_num : 999 ≤ 1000))
  have e : (10 : ℝ) ^ 200 * 2 ≤ 4 * 10 ^ 200 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact e.trans h

lemma mid_high : (2 : ℝ) * 10 ^ 200 ≤ omegaMax / 2 := by
  have h := two_zpow_le_omegaMax (e := 999) (by norm_num)
  rw [show (999 : ℤ) = ((999 : ℕ) : ℤ) from rfl, zpow_natCast] at h
  have h4 := four_big
  have B : (0 : ℝ) ≤ 10 ^ 200 := by positivity
  generalize (10 : ℝ) ^ 200 = y at h4 B ⊢
  generalize (2 : ℝ) ^ 999 = z at h h4
  linarith

/-- A number within a factor of `y ∈ Mid` is normal and far below the largest number. -/
lemma range_of {t y f : ℝ} (hy : Mid y) (h1 : y ≤ t * f) (h2 : t ≤ y * f) (hf : f ≤ 2) (hf0 : 0 < f) :
    (2 : ℝ) ^ (-1000 : ℤ) ≤ t ∧ t ≤ omegaMax / 2 := by
  have y0 := hy.pos
  have t0 : 0 ≤ t := by
    by_contra hc
    exact absurd (y0.trans_le h1) (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 hc)) hf0.le))
  have a : y ≤ t * 2 := h1.trans (mul_le_mul_of_nonneg_left hf t0)
  have b : t ≤ y * 2 := h2.trans (mul_le_mul_of_nonneg_left hf y0.le)
  have l := hy.1
  have h := hy.2
  exact ⟨mid_low.trans (by linarith), le_trans (by linarith) mid_high⟩

/-- One rounding of an exact number within `f` of `y`. -/
lemma lit_within (M : ArithModel) {t y f : ℝ} (hy : Mid y) (h1 : y ≤ t * f) (h2 : t ≤ y * f) (hf1 : 1 ≤ f)
    (hf : f ≤ 2) : Within (lit M t) y (f * cu) := by
  obtain ⟨lo0, hi⟩ := range_of hy h1 h2 hf (by linarith)
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ t := (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans lo0
  have t0 : 0 ≤ t := le_trans (zpow_nonneg zero_le_two _) lo
  have om : |t| ≤ omegaMax := by
    rw [abs_of_nonneg t0]
    linarith [omegaMax_nonneg]
  obtain ⟨fin, v⟩ := lit_val M om
  have r1 := rn_ge_of_normal M lo
  have r2 := rn_le_of_normal M lo
  have hu := u_nonneg
  have hu1 := u_le
  have one : (1 : ℝ) ≤ (1 - u) * cu := by
    have h : u * u ≤ u * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hu
    unfold cu
    linear_combination 2 * h + (1 / 2 : ℝ) * hu
  refine ⟨fin, hy.pos, ?_, ?_⟩
  · rw [v]
    have a : t ≤ M.rn t * cu := by
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * ((1 - u) * cu) := mul_le_mul_of_nonneg_left one t0
        _ = ((1 - u) * t) * cu := by ring
        _ ≤ M.rn t * cu := mul_le_mul_of_nonneg_right r1 cu_pos.le
    calc y ≤ t * f := h1
      _ ≤ (M.rn t * cu) * f := mul_le_mul_of_nonneg_right a (by linarith)
      _ = M.rn t * (f * cu) := by ring
  · rw [v]
    have c : 1 + u ≤ cu := by unfold cu; linarith
    calc M.rn t ≤ (1 + u) * t := r2
      _ ≤ cu * (y * f) := mul_le_mul c h2 t0 cu_pos.le
      _ = y * (f * cu) := by ring

lemma add_within (M : ArithModel) {a b : Float64Val} {y z f : ℝ} (ha : Within a y f) (hb : Within b z f)
    (hm : Mid (y + z)) (hf1 : 1 ≤ f) (hf : f ≤ 2) : Within (M.add_rn a b) (y + z) (f * cu) := by
  rw [show M.add_rn a b = lit M (a.val + b.val) from add_rn_finite M ha.1 hb.1]
  refine lit_within M hm ?_ ?_ hf1 hf
  · rw [add_mul]
    exact add_le_add ha.2.2.1 hb.2.2.1
  · rw [add_mul]
    exact add_le_add ha.2.2.2 hb.2.2.2

lemma mul_within (M : ArithModel) {a b : Float64Val} {y z f g : ℝ} (ha : Within a y f) (hb : Within b z g)
    (hm : Mid (y * z)) (hf1 : 1 ≤ f) (hg1 : 1 ≤ g) (hfg : f * g ≤ 2) :
    Within (M.mul_rn a b) (y * z) (f * g * cu) := by
  rw [show M.mul_rn a b = lit M (a.val * b.val) from mul_rn_finite M ha.1 hb.1]
  have a0 := (ha.val_pos (by linarith)).le
  have b0 := (hb.val_pos (by linarith)).le
  refine lit_within M hm ?_ ?_ (one_le_mul_of_one_le_of_one_le hf1 hg1) hfg
  · calc y * z ≤ (a.val * f) * (b.val * g) :=
          mul_le_mul ha.2.2.1 hb.2.2.1 hb.2.1.le (mul_nonneg a0 (by linarith))
      _ = a.val * b.val * (f * g) := by ring
  · calc a.val * b.val ≤ (y * f) * (z * g) :=
          mul_le_mul ha.2.2.2 hb.2.2.2 b0 (mul_nonneg ha.2.1.le (by linarith))
      _ = y * z * (f * g) := by ring

lemma div_within (M : ArithModel) {a b : Float64Val} {y z f g : ℝ} (ha : Within a y f) (hb : Within b z g)
    (hm : Mid (y / z)) (hf1 : 1 ≤ f) (hg1 : 1 ≤ g) (hfg : f * g ≤ 2) :
    Within (M.div_rn a b) (y / z) (f * g * cu) := by
  have a0 := ha.val_pos (by linarith)
  have b0 := hb.val_pos (by linarith)
  have z0 := hb.2.1
  have y0 := ha.2.1
  rw [show M.div_rn a b = lit M (a.val / b.val) from div_rn_finite M ha.1 hb.1 b0.ne']
  refine lit_within M hm ?_ ?_ (one_le_mul_of_one_le_of_one_le hf1 hg1) hfg
  · rw [show a.val / b.val * (f * g) = (a.val * f) / (b.val / g) by
      field_simp]
    have : b.val / g ≤ z := by
      rw [div_le_iff₀ (by linarith)]
      exact hb.2.2.2
    exact div_le_div₀ (mul_nonneg a0.le (by linarith)) ha.2.2.1 (div_pos b0 (by linarith)) this
  · rw [show y / z * (f * g) = (y * f) / (z / g) by field_simp]
    have : z / g ≤ b.val := by
      rw [div_le_iff₀ (by linarith)]
      exact hb.2.2.1
    exact div_le_div₀ (mul_nonneg y0.le (by linarith)) ha.2.2.2 (div_pos z0 (by linarith)) this

lemma cu_five : 1 + 10 * u ≤ cu ^ 5 := by
  have h := one_add_mul_le_pow (a := 2 * u) (by linarith [u_nonneg]) 5
  unfold cu
  push_cast at h
  linarith

/-- A function of the card with relative error `8u`, and `2η` near 0, at an argument within `f`. -/
lemma lib_within {ok : Prop} (hok : ok) {r : Float64Val} {t y f : ℝ}
    (hr : r ∈ Lib.approx ok (8 * u) (2 * etaMin) t) (hy : Mid y) (h1 : y ≤ t * f) (h2 : t ≤ y * f)
    (hf1 : 1 ≤ f) (hf : f ≤ 2) : Within r y (f * cu ^ 5) := by
  obtain ⟨lo, hi⟩ := range_of hy h1 h2 hf (by linarith)
  have t0 : 0 ≤ t := le_trans (zpow_nonneg zero_le_two _) lo
  have hta : |t| = t := abs_of_nonneg t0
  obtain ⟨fin, er⟩ := hr hok (by rw [hta]; exact hi)
  rw [hta] at er
  have hu := u_nonneg
  have hu1 := u_le
  have eta : 2 * etaMin ≤ u * t := by
    have e : 2 * etaMin = (2 : ℝ) ^ (-1073 : ℤ) := by
      rw [etaMin_eq, show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ two_ne_zero]
      norm_num
    have h : (2 : ℝ) ^ (-1073 : ℤ) ≤ u * (2 : ℝ) ^ (-1000 : ℤ) := by
      rw [u_eq, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    rw [e]
    exact h.trans (mul_le_mul_of_nonneg_left lo hu)
  have c := cu_five
  have c0 : (0 : ℝ) ≤ cu ^ 5 := pow_nonneg cu_pos.le _
  have e1 := (abs_le.1 er).1
  have e2 := (abs_le.1 er).2
  have low : (1 - 9 * u) * t ≤ r.val := by linarith
  have high : r.val ≤ (1 + 9 * u) * t := by linarith
  have one : (1 : ℝ) ≤ (1 - 9 * u) * cu ^ 5 := by
    have h9 : (0 : ℝ) ≤ 1 - 9 * u := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c h9)
    have h : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    linear_combination 90 * h + (91 / 100 : ℝ) * hu
  refine ⟨fin, hy.pos, ?_, ?_⟩
  · have a : t ≤ r.val * cu ^ 5 := by
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * ((1 - 9 * u) * cu ^ 5) := mul_le_mul_of_nonneg_left one t0
        _ = ((1 - 9 * u) * t) * cu ^ 5 := by ring
        _ ≤ r.val * cu ^ 5 := mul_le_mul_of_nonneg_right low c0
    calc y ≤ t * f := h1
      _ ≤ (r.val * cu ^ 5) * f := mul_le_mul_of_nonneg_right a (by linarith)
      _ = r.val * (f * cu ^ 5) := by ring
  · have d : 1 + 9 * u ≤ cu ^ 5 := le_trans (by linarith) c
    calc r.val ≤ (1 + 9 * u) * t := high
      _ ≤ cu ^ 5 * (y * f) := mul_le_mul d h2 t0 c0
      _ = y * (f * cu ^ 5) := by ring

/-- Two sides within `f` give the length within `f`. -/
lemma hyp_le {a b p q f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (h1 : a ≤ p * f) (h2 : b ≤ q * f) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (p ^ 2 + q ^ 2) * f := by
  have e : Real.sqrt (p ^ 2 + q ^ 2) * f = Real.sqrt ((p * f) ^ 2 + (q * f) ^ 2) := by
    rw [mul_pow, mul_pow, ← add_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq hf]
  rw [e]
  exact Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ ha h1 2) (pow_le_pow_left₀ hb h2 2))

/-- `log (1 + x)` keeps a factor. -/
lemma log_le {a p f : ℝ} (hp : 0 ≤ p) (hf : 1 ≤ f) (ha : 0 ≤ a) (h : a ≤ p * f) :
    Real.log (1 + a) ≤ Real.log (1 + p) * f := by
  have h1 : 1 + p * f ≤ (1 + p) ^ f := one_add_mul_self_le_rpow_one_add (by linarith) hf |>.trans_eq' (by ring)
  have h2 := Real.log_le_log (by linarith) (le_trans (by linarith : 1 + a ≤ 1 + p * f) h1)
  rw [Real.log_rpow (by linarith)] at h2
  linarith

end defect.projected.Rel
