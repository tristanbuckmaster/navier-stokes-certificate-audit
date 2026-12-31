import Audit.defect.ProjectedFloat

/-!
# Helpers for `rounding_per_bound` of `defect/projected.py`

Factors of the form `cu^k * phi^j`, sizes as powers of ten, huge numbers (finite or `+inf`), and the steps of the
formula one by one.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected.Rel

/-! ### Exact choices: `maximum`, `minimum`, `clamp` on numbers that are not NaN -/

noncomputable def fmax (a b : Float64Val) : Float64Val := if a.val ≤ b.val then b else a

noncomputable def fmin (a b : Float64Val) : Float64Val := if a.val ≤ b.val then a else b

lemma fmax_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : (fmax a b).IsFin ∧ (fmax a b).val = max a.val b.val := by
  unfold fmax
  split_ifs with h
  · exact ⟨hb, (max_eq_right h).symm⟩
  · exact ⟨ha, (max_eq_left (le_of_lt (not_le.1 h))).symm⟩

lemma fmin_fin {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) : (fmin a b).IsFin ∧ (fmin a b).val = min a.val b.val := by
  unfold fmin
  split_ifs with h
  · exact ⟨ha, (min_eq_left h).symm⟩
  · exact ⟨hb, (min_eq_right (le_of_lt (not_le.1 h))).symm⟩

/-! ### Sizes -/

/-- `10^-k ≤ y ≤ 10^k`. -/
def Sz (y : ℝ) (k : ℕ) : Prop := 0 < y ∧ 1 ≤ y * 10 ^ k ∧ y ≤ 10 ^ k

lemma Sz.pos {y k} (h : Sz y k) : 0 < y := h.1

lemma Sz.mono {y k l} (h : Sz y k) (hkl : k ≤ l) : Sz y l := by
  have p : (10 : ℝ) ^ k ≤ 10 ^ l := pow_le_pow_right₀ (by norm_num) hkl
  exact ⟨h.1, h.2.1.trans (mul_le_mul_of_nonneg_left p h.1.le), h.2.2.trans p⟩

lemma Sz.mul {y z k l} (a : Sz y k) (b : Sz z l) : Sz (y * z) (k + l) := by
  refine ⟨mul_pos a.1 b.1, ?_, ?_⟩
  · rw [pow_add, mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le a.2.1 b.2.1
  · rw [pow_add]
    exact mul_le_mul a.2.2 b.2.2 b.1.le (by positivity)

lemma Sz.inv {y k} (a : Sz y k) : Sz y⁻¹ k := by
  refine ⟨inv_pos.2 a.1, ?_, ?_⟩
  · rw [inv_mul_eq_div, le_div_iff₀ a.1, one_mul]
    exact a.2.2
  · rw [inv_le_iff_one_le_mul₀ a.1, mul_comm]
    exact a.2.1

lemma Sz.div {y z k l} (a : Sz y k) (b : Sz z l) : Sz (y / z) (k + l) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

lemma Sz.add {y z k} (a : Sz y k) (b : Sz z k) : Sz (y + z) (k + 1) := by
  refine ⟨add_pos a.1 b.1, ?_, ?_⟩
  · have h := (a.mono (Nat.le_succ k)).2.1
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right b.1.le) (by positivity))
  · have h1 := a.2.2
    have h2 := b.2.2
    have p : (0 : ℝ) ≤ 10 ^ k := by positivity
    rw [pow_succ]
    linarith

lemma Sz.mid {y k} (a : Sz y k) (hk : k ≤ 200) : Mid y := by
  have h := a.mono hk
  refine ⟨?_, h.2.2⟩
  rw [div_le_iff₀ (by positivity)]
  exact h.2.1

lemma Sz.of_bounds {y : ℝ} {k : ℕ} (lo : 1 / 10 ^ k ≤ y) (hi : y ≤ 10 ^ k) : Sz y k := by
  have p : (0 : ℝ) < 10 ^ k := by positivity
  refine ⟨lt_of_lt_of_le (by positivity) lo, ?_, hi⟩
  rwa [div_le_iff₀ p] at lo

lemma Sz.one_le {y : ℝ} {k : ℕ} (lo : 1 ≤ y) (hi : y ≤ 10 ^ k) : Sz y k :=
  ⟨lt_of_lt_of_le one_pos lo, one_le_mul_of_one_le_of_one_le lo (one_le_pow₀ (by norm_num)), hi⟩

/-! ### Factors -/

/-- The factor that pays for `R_n + L0`, where `R_n` carries the absolute error of `rho_mid - rho_half`. -/
noncomputable def phi : ℝ := 1 + 4 / 10 ^ 12

lemma one_le_phi : 1 ≤ phi := by unfold phi; norm_num

lemma phi_pos : 0 < phi := lt_of_lt_of_le one_pos one_le_phi

noncomputable def Fac (k j : ℕ) : ℝ := cu ^ k * phi ^ j

lemma Fac_one (k j : ℕ) : 1 ≤ Fac k j :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_cu) (one_le_pow₀ one_le_phi)

lemma Fac_pos (k j : ℕ) : 0 < Fac k j := lt_of_lt_of_le one_pos (Fac_one k j)

lemma Fac_mono {k l i j : ℕ} (h : k ≤ l) (h' : i ≤ j) : Fac k i ≤ Fac l j :=
  mul_le_mul (pow_le_pow_right₀ one_le_cu h) (pow_le_pow_right₀ one_le_phi h') (pow_nonneg phi_pos.le _)
    (pow_nonneg cu_pos.le _)

lemma Fac_two {k j : ℕ} (h : k ≤ 100) (h' : j ≤ 4) : Fac k j ≤ 2 := by
  refine (Fac_mono h h').trans ?_
  unfold Fac cu phi u
  norm_num

lemma Fac_mul (k l i j : ℕ) : Fac k i * Fac l j = Fac (k + l) (i + j) := by
  unfold Fac
  rw [pow_add, pow_add]
  ring

/-- `x` is finite and `y > 0` and `x.val` differ at most by `cu^k * phi^j`. -/
def Wi (x : Float64Val) (y : ℝ) (k j : ℕ) : Prop := Within x y (Fac k j)

lemma Wi.mono {x y k l i j} (h : Wi x y k i) (hk : k ≤ l) (hi : i ≤ j) : Wi x y l j :=
  Within.mono h (Fac_pos _ _).le (Fac_mono hk hi)

lemma Wi.fin {x y k j} (h : Wi x y k j) : x.IsFin := h.1

lemma Wi.val_pos {x y k j} (h : Wi x y k j) : 0 < x.val := Within.val_pos h (Fac_pos _ _).le

lemma Wi.exact {x : Float64Val} {y : ℝ} (hx : x.IsFin) (e : x.val = y) (h : 0 < y) : Wi x y 0 0 := by
  subst e
  unfold Wi Fac
  simpa using Within.exact hx h

lemma Wi.mul (M : ArithModel) {a b : Float64Val} {y z : ℝ} {k l i j n : ℕ} (ha : Wi a y k i) (hb : Wi b z l j)
    (s : Sz (y * z) n) (hn : n ≤ 200) (hk : k + l ≤ 100) (hi : i + j ≤ 4) :
    Wi (M.mul_rn a b) (y * z) (k + l + 1) (i + j) := by
  have h := mul_within M ha hb (s.mid hn) (Fac_one _ _) (Fac_one _ _) (by rw [Fac_mul]; exact Fac_two hk hi)
  rw [Fac_mul] at h
  unfold Wi Fac at *
  rw [pow_succ]
  rwa [mul_right_comm] at h

lemma Wi.div (M : ArithModel) {a b : Float64Val} {y z : ℝ} {k l i j n : ℕ} (ha : Wi a y k i) (hb : Wi b z l j)
    (s : Sz (y / z) n) (hn : n ≤ 200) (hk : k + l ≤ 100) (hi : i + j ≤ 4) :
    Wi (M.div_rn a b) (y / z) (k + l + 1) (i + j) := by
  have h := div_within M ha hb (s.mid hn) (Fac_one _ _) (Fac_one _ _) (by rw [Fac_mul]; exact Fac_two hk hi)
  rw [Fac_mul] at h
  unfold Wi Fac at *
  rw [pow_succ]
  rwa [mul_right_comm] at h

lemma Wi.add (M : ArithModel) {a b : Float64Val} {y z : ℝ} {k j n : ℕ} (ha : Wi a y k j) (hb : Wi b z k j)
    (s : Sz (y + z) n) (hn : n ≤ 200) (hk : k ≤ 100) (hj : j ≤ 4) : Wi (M.add_rn a b) (y + z) (k + 1) j := by
  have h := add_within M ha hb (s.mid hn) (Fac_one _ _) (Fac_two hk hj)
  unfold Wi Fac at *
  rw [pow_succ]
  rwa [mul_right_comm] at h

lemma Wi.lit (M : ArithModel) {t y : ℝ} {k j n : ℕ} (h1 : y ≤ t * Fac k j) (h2 : t ≤ y * Fac k j)
    (s : Sz y n) (hn : n ≤ 200) (hk : k ≤ 100) (hj : j ≤ 4) : Wi (_root_.lit M t) y (k + 1) j := by
  have h := lit_within M (s.mid hn) h1 h2 (Fac_one _ _) (Fac_two hk hj)
  unfold Wi Fac at *
  rw [pow_succ]
  rwa [mul_right_comm] at h

lemma Wi.lib {ok : Prop} (hok : ok) {r : Float64Val} {t y : ℝ} {k j n : ℕ}
    (hr : r ∈ Lib.approx ok (8 * u) (2 * etaMin) t) (h1 : y ≤ t * Fac k j) (h2 : t ≤ y * Fac k j)
    (s : Sz y n) (hn : n ≤ 200) (hk : k ≤ 100) (hj : j ≤ 4) : Wi r y (k + 5) j := by
  have h := lib_within hok hr (s.mid hn) h1 h2 (Fac_one _ _) (Fac_two hk hj)
  unfold Wi Fac at *
  rw [pow_add]
  rwa [mul_right_comm] at h

/-- An exact number, rounded once. -/
lemma Wi.lit_self (M : ArithModel) {y : ℝ} {n : ℕ} (s : Sz y n) (hn : n ≤ 200) : Wi (_root_.lit M y) y 1 0 := by
  have e : y = y * Fac 0 0 := by unfold Fac; simp
  exact Wi.lit M (k := 0) (j := 0) e.le e.le s hn (by norm_num) (by norm_num)

lemma Wi.of_err {x : Float64Val} {y : ℝ} (hx : x.IsFin) (h : |x.val - y| ≤ u * y) (hy : 0 < y) : Wi x y 1 0 := by
  have hu := u_nonneg
  have hu1 := u_le
  have e1 := (abs_le.1 h).1
  have e2 := (abs_le.1 h).2
  have c : Fac 1 0 = cu := by unfold Fac; simp
  have x0 : 0 ≤ x.val := by
    have h1 : u * y ≤ y := by
      refine mul_le_of_le_one_left hy.le (le_trans hu1 (by norm_num))
    linarith
  unfold Wi
  rw [c]
  refine ⟨hx, hy, ?_, ?_⟩
  · have a : y ≤ x.val + u * y := by linarith
    have b : y ≤ x.val * cu := by
      have h2 : u * x.val ≤ u * (2 * y) := by
        refine mul_le_mul_of_nonneg_left ?_ hu
        have : u * y ≤ y := mul_le_of_le_one_left hy.le (le_trans hu1 (by norm_num))
        linarith
      have h3 : u * u * y ≤ u * y * (1 / 4) := by
        have : u * u ≤ u * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hu
        calc u * u * y ≤ (u * (1 / 4)) * y := mul_le_mul_of_nonneg_right this hy.le
          _ = u * y * (1 / 4) := by ring
      have low : (1 - u) * y ≤ x.val := by linarith
      have one : (1 : ℝ) ≤ (1 - u) * cu := by
        have h : u * u ≤ u * (1 / 4) := mul_le_mul_of_nonneg_left (by linarith) hu
        unfold cu
        linear_combination 2 * h + (1 / 2 : ℝ) * hu
      calc y = y * 1 := (mul_one y).symm
        _ ≤ y * ((1 - u) * cu) := mul_le_mul_of_nonneg_left one hy.le
        _ = ((1 - u) * y) * cu := by ring
        _ ≤ x.val * cu := mul_le_mul_of_nonneg_right low cu_pos.le
    exact b
  · have : y * cu = y + 2 * (u * y) := by unfold cu; ring
    have : 0 ≤ u * y := mul_nonneg hu hy.le
    linarith

lemma Wi.close {x : Float64Val} {y : ℝ} {k j : ℕ} (h : Wi x y k j) (hk : k ≤ 40) (hj : j ≤ 2) :
    |x.val - y| ≤ 1 / 10 ^ 11 * y := by
  have f : Fac k j ≤ 1 + 1 / 10 ^ 11 := by
    refine (Fac_mono hk hj).trans ?_
    unfold Fac cu phi u
    norm_num
  have y0 := h.2.1
  have x0 := h.val_pos
  have a : y ≤ x.val * (1 + 1 / 10 ^ 11) := h.2.2.1.trans (mul_le_mul_of_nonneg_left f x0.le)
  have b : x.val ≤ y * (1 + 1 / 10 ^ 11) := h.2.2.2.trans (mul_le_mul_of_nonneg_left f y0.le)
  rw [abs_le]
  constructor
  · nlinarith
  · linarith

/-! ### Numbers that are 0, whole numbers -/

lemma lit_zero (M : ArithModel) : (lit M 0).IsFin ∧ (lit M 0).val = 0 := by
  have h := lit_val M (x := 0) (by rw [abs_zero]; exact omegaMax_nonneg)
  rwa [rn_zero] at h

lemma natLit (M : ArithModel) {n : ℕ} (h : n ≤ 10 ^ 15) : (lit M (n : ℝ)).IsFin ∧ (lit M (n : ℝ)).val = (n : ℝ) := by
  have hf : IsFloat64 (n : ℝ) := isFloat64_natCast (le_trans h (by norm_num))
  have om : |(n : ℝ)| ≤ omegaMax := hf.2
  obtain ⟨a, b⟩ := lit_val M om
  exact ⟨a, by rw [b, rn_of_isFloat64 M hf]⟩

lemma add_nat (M : ArithModel) {a b : Float64Val} {m n : ℕ} (ha : a.IsFin ∧ a.val = (m : ℝ))
    (hb : b.IsFin ∧ b.val = (n : ℝ)) (h : m + n ≤ 10 ^ 15) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = ((m + n : ℕ) : ℝ) := by
  have e : M.add_rn a b = lit M ((m + n : ℕ) : ℝ) := by
    rw [add_rn_finite M ha.1 hb.1, ha.2, hb.2, Nat.cast_add]
    rfl
  rw [e]
  exact natLit M h

lemma mul_nat (M : ArithModel) {a b : Float64Val} {m n : ℕ} (ha : a.IsFin ∧ a.val = (m : ℝ))
    (hb : b.IsFin ∧ b.val = (n : ℝ)) (h : m * n ≤ 10 ^ 15) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = ((m * n : ℕ) : ℝ) := by
  have e : M.mul_rn a b = lit M ((m * n : ℕ) : ℝ) := by
    rw [mul_rn_finite M ha.1 hb.1, ha.2, hb.2, Nat.cast_mul]
    rfl
  rw [e]
  exact natLit M h

/-- A zero times or divided by a number gives 0: the two forms of a division by a number. -/
lemma tdiv_zero (M : ArithModel) {r c : Float64Val} (hc : c.IsFin) (hc0 : c.val ≠ 0)
    (hi : (M.div_rn float64One c).IsFin)
    (h : r = M.mul_rn float64Zero (M.div_rn float64One c) ∨ r = M.div_rn float64Zero c) : r.IsFin ∧ r.val = 0 := by
  rcases h with rfl | rfl
  · rw [mul_rn_finite M isFin_float64Zero hi, val_float64Zero, zero_mul]
    exact lit_zero M
  · rw [div_rn_finite M isFin_float64Zero hc hc0, val_float64Zero, zero_div]
    exact lit_zero M

/-- The two forms of a division by a number. -/
lemma Wi.tdiv (M : ArithModel) {r a c : Float64Val} {y z : ℝ} {k i n m : ℕ} (ha : Wi a y k i) (hc : Wi c z 0 0)
    (s : Sz (y / z) n) (hn : n ≤ 200) (sz : Sz z m) (hm : m ≤ 100) (hk : k ≤ 90) (hi : i ≤ 4)
    (h : r = M.mul_rn a (M.div_rn float64One c) ∨ r = M.div_rn a c) : Wi r (y / z) (k + 2) i := by
  rcases h with rfl | rfl
  · have one : Wi float64One 1 0 0 := Wi.exact isFin_float64One val_float64One one_pos
    have s1 : Sz (1 / z) m := by rw [one_div]; exact sz.inv
    have inv1 := Wi.div M one hc s1 (le_trans hm (by norm_num)) (by norm_num) (by norm_num)
    have e : y / z = y * (1 / z) := by ring
    rw [e] at s ⊢
    have h := Wi.mul M ha inv1 s hn (by omega) (by omega)
    exact h.mono (by omega) (by omega)
  · have h := Wi.div M ha hc s hn (by omega) (by omega)
    exact h.mono (by omega) (by omega)

/-- `x + 0`. -/
lemma Wi.add_zero (M : ArithModel) {a b : Float64Val} {y : ℝ} {k j n : ℕ} (ha : Wi a y k j)
    (hb : b.IsFin ∧ b.val = 0) (s : Sz y n) (hn : n ≤ 200) (hk : k ≤ 100) (hj : j ≤ 4) :
    Wi (M.add_rn a b) y (k + 1) j := by
  have e : M.add_rn a b = _root_.lit M a.val := by
    rw [add_rn_finite M ha.fin hb.1, hb.2, _root_.add_zero]
    rfl
  rw [e]
  exact Wi.lit M ha.2.2.1 ha.2.2.2 s hn hk hj

/-- The minimum, where the other side is only bounded from below. -/
lemma Wi.fmin_right {a b : Float64Val} {y : ℝ} {k j : ℕ} (ha : a.IsFin) (low : y ≤ a.val * Fac k j)
    (hb : Wi b y k j) : Wi (fmin a b) y k j := by
  obtain ⟨f, v⟩ := fmin_fin ha hb.fin
  refine ⟨f, hb.2.1, ?_, ?_⟩
  · rw [v, min_mul_of_nonneg _ _ (Fac_pos _ _).le]
    exact le_min low hb.2.2.1
  · rw [v]
    exact (min_le_right _ _).trans hb.2.2.2

lemma Wi.fmin {a b : Float64Val} {y z : ℝ} {k j : ℕ} (ha : Wi a y k j) (hb : Wi b z k j) :
    Wi (Rel.fmin a b) (min y z) k j := by
  obtain ⟨f, v⟩ := fmin_fin ha.fin hb.fin
  have c := (Fac_pos k j).le
  refine ⟨f, lt_min ha.2.1 hb.2.1, ?_, ?_⟩
  · rw [v, min_mul_of_nonneg _ _ c]
    exact min_le_min ha.2.2.1 hb.2.2.1
  · rw [v, min_mul_of_nonneg _ _ c]
    exact min_le_min ha.2.2.2 hb.2.2.2

/-! ### Huge numbers: finite and at least `a`, or `+inf` -/

def Huge (a : ℝ) (x : Float64Val) : Prop := x ≠ .nan ∧ x ≠ .negInf ∧ (x.IsFin → a ≤ x.val)

lemma Huge.of_fin {a : ℝ} {x : Float64Val} (hx : x.IsFin) (h : a ≤ x.val) : Huge a x :=
  ⟨by rintro rfl; exact hx, by rintro rfl; exact hx, fun _ => h⟩

lemma Huge.mono {a b : ℝ} {x : Float64Val} (h : Huge a x) (hab : b ≤ a) : Huge b x :=
  ⟨h.1, h.2.1, fun f => hab.trans (h.2.2 f)⟩

lemma Huge.posInf (a : ℝ) : Huge a .posInf := ⟨by simp, by simp, fun h => h.elim⟩

lemma Huge.cases {a : ℝ} {x : Float64Val} (h : Huge a x) : x = .posInf ∨ (x.IsFin ∧ a ≤ x.val) := by
  cases x with
  | finite v hv => exact Or.inr ⟨trivial, h.2.2 trivial⟩
  | posInf => exact Or.inl rfl
  | negInf => exact (h.2.1 rfl).elim
  | nan => exact (h.1 rfl).elim

lemma Huge.lit (M : ArithModel) {a t : ℝ} (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ a) (h : a ≤ t) :
    Huge ((1 - u) * a) (_root_.lit M t) := by
  have t0 : 0 < t := lt_of_lt_of_le (zpow_pos two_pos _) (ha.trans h)
  unfold _root_.lit roundRNVal
  split_ifs with h1
  · refine Huge.of_fin trivial ?_
    change (1 - u) * a ≤ M.rn t
    refine le_trans ?_ (rn_ge_of_normal M (ha.trans h))
    exact mul_le_mul_of_nonneg_left h (by linarith [u_lt_one])
  · exact Huge.posInf _

lemma Huge.mul (M : ArithModel) {a b : ℝ} {x y : Float64Val} (hx : Huge a x) (hy : y.IsFin) (hb : 0 < b)
    (hby : b ≤ y.val) (ha : 0 ≤ a) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ a * b) :
    Huge ((1 - u) * (a * b)) (M.mul_rn x y) := by
  rcases hx.cases with rfl | ⟨fx, vx⟩
  · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hy
    have v0 : 0 < v := lt_of_lt_of_le hb hby
    have e : M.mul_rn .posInf (.finite v hv) = .posInf := by
      rw [M.mul_rn_eq]
      simp [ieeeMul, v0.ne', v0]
    rw [e]
    exact Huge.posInf _
  · rw [mul_rn_finite M fx hy]
    exact Huge.lit M h (mul_le_mul vx hby hb.le (le_trans ha vx))

lemma Huge.div (M : ArithModel) {a c : ℝ} {x y : Float64Val} (hx : Huge a x) (hy : y.IsFin) (y0 : 0 < y.val)
    (hyc : y.val ≤ c) (ha : 0 ≤ a) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ a / c) :
    Huge ((1 - u) * (a / c)) (M.div_rn x y) := by
  rcases hx.cases with rfl | ⟨fx, vx⟩
  · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hy
    have v0 : 0 < v := y0
    have e : M.div_rn .posInf (.finite v hv) = .posInf := by
      rw [M.div_rn_posInf_fin_ne v hv v0.ne', if_pos v0]
    rw [e]
    exact Huge.posInf _
  · rw [div_rn_finite M fx hy y0.ne']
    exact Huge.lit M h (div_le_div₀ (le_trans ha vx) vx y0 hyc)

lemma Huge.add_left (M : ArithModel) {a : ℝ} {x y : Float64Val} (hx : Huge a x) (hy : Huge 0 y)
    (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ a) : Huge ((1 - u) * a) (M.add_rn x y) := by
  rcases hx.cases with rfl | ⟨fx, vx⟩
  · rcases hy.cases with rfl | ⟨fy, -⟩
    · rw [M.add_rn_eq]
      exact Huge.posInf _
    · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fy
      rw [M.add_rn_eq]
      exact Huge.posInf _
  · rcases hy.cases with rfl | ⟨fy, vy⟩
    · obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fx
      rw [M.add_rn_eq]
      exact Huge.posInf _
    · rw [add_rn_finite M fx fy]
      exact Huge.lit M ha (le_trans vx (le_add_of_nonneg_right vy))

/-! ### `tan` on the angles of the pieces -/

lemma tan_bounds {t : ℝ} (h0 : 0 < t) (h : t ≤ 884279719003555 / 2 ^ 49) :
    t ≤ Real.tan t ∧ Real.tan t ≤ 10 ^ 17 := by
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have gap : (6 : ℝ) / 10 ^ 17 ≤ Real.pi / 2 - t := by
    have : (6 : ℝ) / 10 ^ 17 ≤ 3.14159265358979323846 / 2 - 884279719003555 / 2 ^ 49 := by norm_num
    linarith
  have lt : t < Real.pi / 2 := by
    have : (0 : ℝ) < 6 / 10 ^ 17 := by positivity
    linarith
  refine ⟨Real.le_tan h0.le lt, ?_⟩
  have c : 2 / Real.pi * (Real.pi / 2 - t) ≤ Real.cos t := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.mul_le_sin (by linarith) (by linarith)
  have c1 : (3 : ℝ) / 10 ^ 17 ≤ Real.cos t := by
    refine le_trans ?_ c
    have pi4 : Real.pi ≤ 4 := Real.pi_le_four
    have h2 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ two_pos Real.pi_pos]
      linarith
    have := mul_le_mul h2 gap (by positivity) (le_trans (by norm_num) h2)
    linarith
  have c0 : 0 < Real.cos t := lt_of_lt_of_le (by positivity) c1
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ c0]
  refine (Real.sin_le_one t).trans ?_
  have := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ 10 ^ 17 by positivity)
  refine le_trans ?_ this
  norm_num

end defect.projected.Rel
