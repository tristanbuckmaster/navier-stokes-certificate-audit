import Audit.defect.projected
import Audit.defect.ProjectedBoundRun
import Audit.Common.OmittedSets
import Audit.orbit.SupremaL3Help

/-!
# `defect/projected.py`, `projected_defect`: the error number of a piece and the number for the omitted sets

Page: `projected.md`, `projected_defect`, *Computes* 4, 5 and 8, *Why* (i) and (iii). Lines 517, 554-570, 655-659 in rounded
arithmetic: `number_over` (a number of Python over an array), `factor` (line 517), `density` (line 656),
`radial_length` (lines 565-566), `strip` (line 569), `error_number` (line 570), `sliver` (line 657).

`error_number_low`, `sliver_low`: the stored numbers are at least the exact ones; one factor `UP` pays the roundings and
the relative `1e-11` by which `rounding_per_bound` holds `kappa`, `tilt` and `r_far`.
-/

open NSOrbit NSOrbit.KitFloat Common Real
open defect.projected.Rel

namespace defect.projected.projected_defect

/-! ### The lines of the program -/

/-- A number of Python over an array: one rounding, or the product with the rounded reciprocal. -/
def number_over (M : ArithModel) (c d : Float64Val) : Prog Float64Val :=
  Prog.any fun r => r = M.div_rn c d ∨ r = M.mul_rn c (M.div_rn float64One d)

theorem exists_number_over (M : ArithModel) (c d : Float64Val) : ∃ r, r ∈ number_over M c d := ⟨_, Or.inl rfl⟩

/-- `L0 * L0 * (2 * q + 1)`. -/
noncomputable def square_factor (M : ArithModel) (L0 : Float64Val) (q : ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn L0 L0) (lit M ((2 * q + 1 : ℕ) : ℝ))

/-- Line 517, `cf`, from the held half sides of the cell. -/
noncomputable def factor (M : ArithModel) (L0 : Float64Val) (q : ℕ) (rho_half z_half : Float64Val) : Prog Float64Val :=
  number_over M (M.div_rn (square_factor M L0 q) float64Two) (M.sqrt_rn (M.mul_rn rho_half z_half))

/-- Line 656. -/
noncomputable def density (M : ArithModel) (L0 : Float64Val) (q : ℕ) (rho_0 rho_1 z_0 z_1 : Float64Val) : Prog Float64Val :=
  number_over M (square_factor M L0 q) (M.sqrt_rn (M.mul_rn (M.sub_rn rho_1 rho_0) (M.sub_rn z_1 z_0)))

/-- Lines 562, 566: the width of the ring (its outer radius may be `+inf`) against the diagonal of the cell. -/
noncomputable def radial_length (M : ArithModel) (inner outer diagonal : Float64Val) : Float64Val :=
  M.mul_rn (open Classical in if (M.sub_rn outer inner).le diagonal then M.sub_rn outer inner else diagonal)
    (lit M (1 + 1 / 10 ^ 9))

/-- Line 569. -/
noncomputable def strip (M : ArithModel) (length kappa tilt r_far : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn length kappa)
    (M.mul_rn (M.add_rn (M.mul_rn (lit M 4) (lit M (1 / 10 ^ 12))) (M.mul_rn (M.mul_rn (lit M 64) (lit M u)) tilt)) r_far)

/-- Line 570. -/
noncomputable def error_number (M : ArithModel) (cf E t_mid t_half theta_0 theta_1 s : Float64Val) : Float64Val :=
  M.mul_rn (M.mul_rn cf (M.add_rn E (M.mul_rn (M.mul_rn (M.mul_rn float64Two (M.add_rn t_mid t_half))
    (M.sub_rn theta_1 theta_0)) s))) (lit M (1 + 1 / 10 ^ 9))

/-- Line 657. -/
noncomputable def sliver (M : ArithModel) (dens length drop : Float64Val) (splits : ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn dens length) (M.add_rn (lit M (5 / 10 ^ 13)) (M.mul_rn (lit M 17) drop)))
    (lit M (splits : ℝ))

/-! ### Lower bounds that go through sums and products -/

noncomputable def fl (i k : ℕ) : ℝ := (1 - 1 / 10 ^ 11) ^ i * (1 - u) ^ k

/-- `x` is at least `y ≥ 0`, up to `i` relative errors `1e-11` and `k` roundings. -/
def Lo (x : Float64Val) (y : ℝ) (i k : ℕ) : Prop := 0 ≤ y ∧ fl i k * y ≤ x.val

lemma fl_pos (i k : ℕ) : 0 < fl i k :=
  mul_pos (pow_pos (by norm_num) _) (pow_pos (by unfold u; norm_num) _)

lemma fl_mono {i j k l : ℕ} (h : i ≤ j) (h' : k ≤ l) : fl j l ≤ fl i k :=
  mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (one_sub_u_pow_anti h') (pow_nonneg one_sub_u_nonneg _)
    (pow_nonneg (by norm_num) _)

lemma fl_mul (i j k l : ℕ) : fl i k * fl j l = fl (i + j) (k + l) := by unfold fl; rw [pow_add, pow_add]; ring

lemma fl_succ (i k : ℕ) : fl i (k + 1) = (1 - u) * fl i k := by unfold fl; rw [pow_succ]; ring

lemma fl_half {i k : ℕ} (hi : i ≤ 4) (hk : k ≤ 100) : 1 / 2 ≤ fl i k := by
  refine le_trans ?_ (fl_mono hi hk)
  have h := one_add_mul_le_pow (a := -u) (by have := u_lt_one; linarith) 100
  rw [← sub_eq_add_neg] at h
  have v : (9 / 10 : ℝ) ≤ 1 + ((100 : ℕ) : ℝ) * -u := by push_cast; unfold u; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (v.trans h) (by norm_num))
  norm_num

lemma Lo.mono {x y i j k l} (h : Lo x y i k) (hi : i ≤ j) (hk : k ≤ l) : Lo x y j l :=
  ⟨h.1, (mul_le_mul_of_nonneg_right (fl_mono hi hk) h.1).trans h.2⟩

lemma Lo.le {x y z i k} (h : Lo x y i k) (hz : 0 ≤ z) (hy : z ≤ y) : Lo x z i k :=
  ⟨hz, (mul_le_mul_of_nonneg_left hy (fl_pos _ _).le).trans h.2⟩

lemma Lo.val_nonneg {x y i k} (h : Lo x y i k) : 0 ≤ x.val := (mul_nonneg (fl_pos _ _).le h.1).trans h.2

lemma normal_low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 200 / 2 :=
  (zpow_le_zpow_right₀ one_le_two (by norm_num)).trans mid_low

lemma Lo.mul (M : ArithModel) {a b : Float64Val} {y z : ℝ} {i j k l : ℕ} (f : (M.mul_rn a b).IsFin) (ha : Lo a y i k)
    (hb : Lo b z j l) (big : 1 / 10 ^ 200 ≤ y * z) (hi : i + j ≤ 4) (hk : k + l ≤ 100) :
    Lo (M.mul_rn a b) (y * z) (i + j) (k + l + 1) := by
  have p : fl (i + j) (k + l) * (y * z) ≤ a.val * b.val := by
    rw [← fl_mul, mul_mul_mul_comm]
    exact mul_le_mul ha.2 hb.2 (mul_nonneg (fl_pos _ _).le hb.1) ha.val_nonneg
  have yz := mul_nonneg ha.1 hb.1
  have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * b.val := by
    refine normal_low.trans (le_trans ?_ p)
    have := mul_le_mul_of_nonneg_right (fl_half hi hk) yz
    linarith
  refine ⟨yz, ?_⟩
  rw [mul_rn_val M f, fl_succ, mul_assoc]
  exact (mul_le_mul_of_nonneg_left p one_sub_u_nonneg).trans (rn_ge_of_normal M n)

lemma Lo.add (M : ArithModel) {a b : Float64Val} {y z : ℝ} {i k : ℕ} (f : (M.add_rn a b).IsFin) (ha : Lo a y i k)
    (hb : Lo b z i k) : Lo (M.add_rn a b) (y + z) i (k + 1) := by
  refine ⟨add_nonneg ha.1 hb.1, ?_⟩
  rw [fl_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ one_sub_u_nonneg)
    (one_sub_mul_le_add_rn M f (add_nonneg ha.val_nonneg hb.val_nonneg))
  rw [mul_add]
  exact add_le_add ha.2 hb.2

lemma Lo.exact {x : Float64Val} (h : 0 ≤ x.val) : Lo x x.val 0 0 := ⟨h, by unfold fl; simp⟩

lemma Lo.lit (M : ArithModel) {x : ℝ} (h : 1 / 10 ^ 200 ≤ x) (h' : x ≤ 10 ^ 200) : Lo (lit M x) x 0 1 := by
  have p : (0 : ℝ) < 1 / 10 ^ 200 := by positivity
  have x0 : 0 ≤ x := p.le.trans h
  have v := (lit_val M (x := x) (by
    rw [abs_of_nonneg x0]
    have := mid_high
    have := omegaMax_nonneg
    have q : (0 : ℝ) ≤ 10 ^ 200 := by positivity
    linarith)).2
  refine ⟨x0, ?_⟩
  have e : fl 0 1 = 1 - u := by unfold fl; simp
  rw [e, v]
  exact rn_ge_of_normal M (normal_low.trans (by linarith))

/-- A held number within a relative `1e-11`. -/
lemma Lo.held {x : Float64Val} {y : ℝ} (y0 : 0 ≤ y) (h : |x.val - y| ≤ 1 / 10 ^ 11 * y) : Lo x y 1 0 := by
  refine ⟨y0, ?_⟩
  have := (abs_le.1 h).1
  unfold fl
  rw [pow_one, pow_zero, mul_one]
  linarith

/-- From a two-sided bound with `k` factors `1 + 2 u`. -/
lemma Lo.of_wi {x : Float64Val} {y : ℝ} {k : ℕ} (h : Wi x y k 0) : Lo x y 0 (3 * k) := by
  refine ⟨h.2.1.le, ?_⟩
  have e : Fac k 0 = cu ^ k := by unfold Fac; simp
  have l := h.2.2.1
  rw [e] at l
  have one : (1 - u) ^ 3 * cu ≤ 1 := by unfold cu u; norm_num
  have p : fl 0 (3 * k) * cu ^ k ≤ 1 := by
    unfold fl
    rw [pow_zero, one_mul, pow_mul, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg one_sub_u_nonneg _) cu_pos.le) one
  have x0 := h.val_pos.le
  calc fl 0 (3 * k) * y ≤ fl 0 (3 * k) * (x.val * cu ^ k) := mul_le_mul_of_nonneg_left l (fl_pos _ _).le
    _ = x.val * (fl 0 (3 * k) * cu ^ k) := by ring
    _ ≤ x.val := mul_le_of_le_one_right x0 p

/-- One factor `UP` pays two relative errors `1e-11` and 65 roundings. -/
lemma up_pays : 1 + 95 / 10 ^ 11 ≤ fl 2 65 * (1 + 1 / 10 ^ 9) := by
  have h := one_add_mul_le_pow (a := -u) (by have := u_lt_one; linarith) 65
  rw [← sub_eq_add_neg] at h
  have v : (1 - 1 / 10 ^ 14 : ℝ) ≤ 1 + ((65 : ℕ) : ℝ) * -u := by push_cast; unfold u; norm_num
  unfold fl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (v.trans h) (by norm_num)) (by norm_num))
  norm_num

/-! ### The factor `cf` and the density -/

/-- The exact factor: `w`, `v` are the sides of the cell. -/
noncomputable def cfx (L0 : ℝ) (q : ℕ) (w v : ℝ) : ℝ := L0 * L0 * ((2 * q + 1 : ℕ) : ℝ) / √(w * v)

lemma wi_sqrt (M : ArithModel) {a : Float64Val} {y : ℝ} {k n : ℕ} (h : Wi a y k 0) (s : Sz y n) (hn : n ≤ 200)
    (hk : k ≤ 100) : Wi (M.sqrt_rn a) (√y) (k + 1) 0 ∧ Sz (√y) n := by
  have a0 := h.val_pos
  have F1 := Fac_one k 0
  have F2 := Fac_two hk (by norm_num : 0 ≤ 4)
  have F0 : 0 ≤ Fac k 0 := by linarith
  have sq : √(Fac k 0) ≤ Fac k 0 := by
    rw [sqrt_le_left F0]
    nlinarith
  have size : Sz (√y) n := by
    refine ⟨sqrt_pos.2 h.2.1, ?_, ?_⟩
    · have t : (1 : ℝ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
      have a1 := sqrt_le_sqrt s.2.1
      rw [sqrt_one, sqrt_mul h.2.1.le] at a1
      refine a1.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
      rw [sqrt_le_left (by positivity)]
      nlinarith
    · have t : (1 : ℝ) ≤ 10 ^ n := one_le_pow₀ (by norm_num)
      rw [sqrt_le_left (by positivity)]
      nlinarith [s.2.2]
  refine ⟨?_, size⟩
  have w := lit_within M (t := √a.val) (size.mid hn) (f := Fac k 0) ?_ ?_ F1 F2
  · unfold Wi
    rw [show Fac (k + 1) 0 = Fac k 0 * cu by unfold Fac; rw [pow_succ]; ring]
    rw [sqrt_rn_finite M h.fin a0.le]
    exact w
  · refine (sqrt_le_sqrt h.2.2.1).trans ?_
    rw [sqrt_mul a0.le]
    exact mul_le_mul_of_nonneg_left sq (sqrt_nonneg _)
  · refine (sqrt_le_sqrt h.2.2.2).trans ?_
    rw [sqrt_mul h.2.1.le]
    exact mul_le_mul_of_nonneg_left sq (sqrt_nonneg _)

lemma one_wi : Wi float64One 1 0 0 := Wi.exact isFin_float64One val_float64One one_pos

lemma number_over_wi (M : ArithModel) {c d r : Float64Val} {y z : ℝ} {k l n m : ℕ} (hr : r ∈ number_over M c d)
    (hc : Wi c y k 0) (hd : Wi d z l 0) (sy : Sz y n) (sz : Sz z m) (hn : n + m ≤ 199) (hk : k + l ≤ 98) :
    Wi r (y / z) (k + l + 2) 0 := by
  rcases hr with rfl | rfl
  · exact (Wi.div M hc hd (sy.div sz) (by omega) (by omega) (by norm_num)).mono (by omega) le_rfl
  · have i := Wi.div M one_wi hd ((Sz.one_le le_rfl (by norm_num : (1 : ℝ) ≤ 10 ^ 0)).div sz) (by omega) (by omega)
      (by norm_num)
    have e : y / z = y * (1 / z) := by ring
    rw [e]
    exact (Wi.mul M hc i (by rw [← e]; exact sy.div sz) (by omega) (by omega) (by norm_num)).mono (by omega) le_rfl

/-- What the cell and the two parameters must satisfy; `w`, `v` are the exact sides. -/
structure CellOk (L0 : Float64Val) (q : ℕ) (rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val) : Prop where
  L0_fin : L0.IsFin
  L0_low : 10 ≤ L0.val
  L0_high : L0.val ≤ 100
  q_low : 2 ≤ q
  q_high : q ≤ 10
  fins : (rho_0.IsFin ∧ rho_1.IsFin) ∧ z_0.IsFin ∧ z_1.IsFin
  corner : 0 ≤ rho_0.val ∧ 0 ≤ z_0.val
  rho_side : 1 ≤ rho_1.val - rho_0.val
  z_side : 1 ≤ z_1.val - z_0.val
  rho_1_le : rho_1.val ≤ 60000
  z_1_le : z_1.val ≤ 60000
  rho_held : rho_half.IsFin ∧ |rho_half.val - (rho_1.val - rho_0.val) / 2| ≤ u * ((rho_1.val - rho_0.val) / 2)
  z_held : z_half.IsFin ∧ |z_half.val - (z_1.val - z_0.val) / 2| ≤ u * ((z_1.val - z_0.val) / 2)

lemma wi_near {x : Float64Val} {y : ℝ} (f : x.IsFin) (y0 : 0 < y) (h : |x.val - y| ≤ u * y) : Wi x y 1 0 := by
  have a := abs_le.1 h
  have u0 := u_nonneg
  have us := u_le
  have e : Fac 1 0 = 1 + 2 * u := by unfold Fac cu; simp
  refine ⟨f, y0, ?_, ?_⟩
  · rw [e]
    have b : (1 - u) * y ≤ x.val := by linarith [a.1]
    have c := mul_le_mul_of_nonneg_right b (show 0 ≤ 1 + 2 * u by linarith)
    have d : 0 ≤ u * (1 - 2 * u) * y := mul_nonneg (mul_nonneg u0 (by linarith)) y0.le
    nlinarith
  · rw [e]
    have : 0 ≤ u * y := mul_nonneg u0 y0.le
    linarith [a.2]

section
variable {L0 : Float64Val} {q : ℕ} {rho_0 rho_1 z_0 z_1 rho_half z_half : Float64Val}

lemma square_factor_wi (M : ArithModel) (h : CellOk L0 q rho_0 rho_1 z_0 z_1 rho_half z_half) :
    Wi (square_factor M L0 q) (L0.val * L0.val * ((2 * q + 1 : ℕ) : ℝ)) 2 0 ∧
      Sz (L0.val * L0.val * ((2 * q + 1 : ℕ) : ℝ)) 6 := by
  have l0 : Wi L0 L0.val 0 0 := Wi.exact h.L0_fin rfl (by linarith [h.L0_low])
  have sl : Sz L0.val 2 := Sz.one_le (by linarith [h.L0_low]) (by have := h.L0_high; norm_num; linarith)
  have q10 := h.q_high
  have n : Wi (_root_.lit M ((2 * q + 1 : ℕ) : ℝ)) ((2 * q + 1 : ℕ) : ℝ) 0 0 := nat_exact M (by omega) (by omega)
  have sn : Sz ((2 * q + 1 : ℕ) : ℝ) 2 := nat_size (by omega) (by omega)
  have a := Wi.mul M l0 l0 (sl.mul sl) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Wi.mul M a n ((sl.mul sl).mul sn) (by norm_num) (by norm_num) (by norm_num), (sl.mul sl).mul sn⟩

lemma side_facts {a b : ℝ} (h0 : 0 ≤ a) (h1 : 1 ≤ b - a) (h2 : b ≤ 60000) : Sz (b - a) 5 :=
  Sz.one_le h1 (by norm_num; linarith)

/-- Line 517: `cf` is the exact factor. -/
lemma factor_low (M : ArithModel) (h : CellOk L0 q rho_0 rho_1 z_0 z_1 rho_half z_half) {cf : Float64Val}
    (hr : cf ∈ factor M L0 q rho_half z_half) :
    cf.IsFin ∧ Lo cf (cfx L0.val q (rho_1.val - rho_0.val) (z_1.val - z_0.val)) 0 30 := by
  obtain ⟨sq, ssq⟩ := square_factor_wi M h
  have sw := side_facts h.corner.1 h.rho_side h.rho_1_le
  have sv := side_facts h.corner.2 h.z_side h.z_1_le
  have two : Wi float64Two 2 0 0 := Wi.exact isFin_float64Two val_float64Two two_pos
  have s2 : Sz (2 : ℝ) 1 := Sz.one_le (by norm_num) (by norm_num)
  have r := wi_near h.rho_held.1 (by linarith [h.rho_side]) h.rho_held.2
  have z := wi_near h.z_held.1 (by linarith [h.z_side]) h.z_held.2
  have p := Wi.mul M r z ((sw.div s2).mul (sv.div s2)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨rt, srt⟩ := wi_sqrt M p ((sw.div s2).mul (sv.div s2)) (by norm_num) (by norm_num)
  have c := Wi.div M sq two (ssq.div s2) (by norm_num) (by norm_num) (by norm_num)
  have f := number_over_wi M hr c rt (ssq.div s2) srt (by norm_num) (by norm_num)
  have e : L0.val * L0.val * ((2 * q + 1 : ℕ) : ℝ) / 2 /
      √((rho_1.val - rho_0.val) / 2 * ((z_1.val - z_0.val) / 2)) =
      cfx L0.val q (rho_1.val - rho_0.val) (z_1.val - z_0.val) := by
    unfold cfx
    rw [show (rho_1.val - rho_0.val) / 2 * ((z_1.val - z_0.val) / 2) =
      ((rho_1.val - rho_0.val) * (z_1.val - z_0.val)) / 2 ^ 2 by ring, sqrt_div' _ (by norm_num),
      sqrt_sq (by norm_num)]
    have : √((rho_1.val - rho_0.val) * (z_1.val - z_0.val)) ≠ 0 :=
      (sqrt_pos.2 (mul_pos sw.pos sv.pos)).ne'
    field_simp
  rw [e] at f
  exact ⟨f.fin, (Lo.of_wi f).mono le_rfl (by norm_num)⟩

/-- Line 656: the density is the same exact factor. -/
lemma density_low (M : ArithModel) (h : CellOk L0 q rho_0 rho_1 z_0 z_1 rho_half z_half) {d : Float64Val}
    (hr : d ∈ density M L0 q rho_0 rho_1 z_0 z_1) :
    d.IsFin ∧ Lo d (cfx L0.val q (rho_1.val - rho_0.val) (z_1.val - z_0.val)) 0 30 := by
  obtain ⟨sq, ssq⟩ := square_factor_wi M h
  have sw := side_facts h.corner.1 h.rho_side h.rho_1_le
  have sv := side_facts h.corner.2 h.z_side h.z_1_le
  have diff : ∀ {a b : Float64Val}, a.IsFin → b.IsFin → Sz (b.val - a.val) 5 → Wi (M.sub_rn b a) (b.val - a.val) 1 0 := by
    intro a b ha hb s
    have m := s.mid (by norm_num)
    have w := lit_within M m (f := 1) (by rw [mul_one]) (by rw [mul_one]) le_rfl (by norm_num)
    rw [sub_rn_finite M hb ha]
    unfold Wi
    rw [show Fac 1 0 = 1 * cu by unfold Fac; simp]
    exact w
  have p := Wi.mul M (diff h.fins.1.1 h.fins.1.2 sw) (diff h.fins.2.1 h.fins.2.2 sv) (sw.mul sv) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨rt, srt⟩ := wi_sqrt M p (sw.mul sv) (by norm_num) (by norm_num)
  have f := number_over_wi M hr sq rt ssq srt (by norm_num) (by norm_num)
  exact ⟨f.fin, (Lo.of_wi f).mono le_rfl (by norm_num)⟩

lemma cfx_size (h : CellOk L0 q rho_0 rho_1 z_0 z_1 rho_half z_half) :
    1 / 10 ^ 3 ≤ cfx L0.val q (rho_1.val - rho_0.val) (z_1.val - z_0.val) := by
  have w1 := h.rho_side
  have v1 := h.z_side
  have wv : 0 < (rho_1.val - rho_0.val) * (z_1.val - z_0.val) := mul_pos (by linarith) (by linarith)
  have s : √((rho_1.val - rho_0.val) * (z_1.val - z_0.val)) ≤ 60000 := by
    rw [sqrt_le_left (by norm_num)]
    have := mul_le_mul (show rho_1.val - rho_0.val ≤ 60000 by linarith [h.corner.1, h.rho_1_le])
      (show z_1.val - z_0.val ≤ 60000 by linarith [h.corner.2, h.z_1_le]) (by linarith) (by norm_num)
    linarith
  have q2 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
  have l : (100 : ℝ) ≤ L0.val * L0.val := by nlinarith [h.L0_low]
  unfold cfx
  rw [div_le_div_iff₀ (by positivity) (sqrt_pos.2 wv)]
  nlinarith

end

/-! ### Lengths, strips, error numbers -/

lemma prod_size {y z : ℝ} (a b : ℕ) (hy : 1 / 10 ^ a ≤ y) (hz : 1 / 10 ^ b ≤ z) : 1 / 10 ^ (a + b) ≤ y * z := by
  have := mul_le_mul hy hz (by positivity) (le_trans (by positivity) hy)
  refine le_trans (le_of_eq ?_) this
  rw [pow_add]; field_simp

lemma big_of {y : ℝ} {a : ℕ} (h : 1 / 10 ^ a ≤ y) (ha : a ≤ 200) : 1 / 10 ^ 200 ≤ y := by
  refine le_trans ?_ h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)

lemma up_lit (M : ArithModel) : Lo (lit M (1 + 1 / 10 ^ 9)) (1 + 1 / 10 ^ 9) 0 1 :=
  Lo.lit M (by
    refine le_trans ?_ (show (1 : ℝ) ≤ 1 + 1 / 10 ^ 9 by norm_num)
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) (by norm_num)

/-- `radial_length` is at least `len (1 + 1e-9)`, for every `len` below the width of the ring and below the diagonal. -/
lemma radial_length_low (M : ArithModel) {inner outer diagonal : Float64Val} {len D : ℝ}
    (l0 : 1 / 10 ^ 30 ≤ len) (ring : outer.IsFin → len ≤ outer.val - inner.val) (lD : len ≤ D)
    (diag : diagonal.IsFin → (1 - 12 * u) * D ≤ diagonal.val) (f : (radial_length M inner outer diagonal).IsFin) :
    Lo (radial_length M inner outer diagonal) (len * (1 + 1 / 10 ^ 9)) 0 20 := by
  have len0 : 0 ≤ len := le_trans (by positivity) l0
  have low : ∀ x : Float64Val, (1 - 12 * u) * len ≤ x.val → Lo x len 0 14 := by
    intro x hx
    refine ⟨len0, le_trans (mul_le_mul_of_nonneg_right ?_ len0) hx⟩
    unfold fl u; norm_num
  unfold radial_length at f ⊢
  have fa := (mul_rn_isFin_args M f).1
  refine (Lo.mul M f ?_ (up_lit M) ?_ (by norm_num) (by norm_num) (k := 14)).mono le_rfl (by norm_num)
  · split_ifs at fa ⊢ with c
    · refine low _ ?_
      have g := sub_rn_isFin_args M fa
      have r := (abs_le.1 (sub_rn_rel_err M fa)).1
      have l := ring g.1
      rw [abs_of_nonneg (len0.trans l)] at r
      have u0 := u_nonneg
      have s := mul_le_mul_of_nonneg_left l one_sub_u_nonneg
      have : 0 ≤ u * len := mul_nonneg u0 len0
      linarith
    · refine low _ (le_trans (mul_le_mul_of_nonneg_left lD ?_) (diag fa))
      unfold u; norm_num
  · refine big_of (a := 30) (l0.trans ?_) (by norm_num)
    linarith

/-- Line 569. -/
lemma strip_low (M : ArithModel) {length kappa tilt r_far : Float64Val} {len κ T1 far : ℝ} (l0 : 1 / 10 ^ 30 ≤ len)
    (κ0 : 1 / 10 ^ 20 ≤ κ) (T0 : 1 ≤ T1) (far0 : 1 ≤ far) (hl : Lo length len 0 20) (hκ : Lo kappa κ 1 0)
    (hT : Lo tilt T1 1 0) (hf : Lo r_far far 1 0) (f : (strip M length kappa tilt r_far).IsFin) :
    Lo (strip M length kappa tilt r_far) (len * κ + (4 / 10 ^ 12 + 64 * u * T1) * far) 2 22 := by
  unfold strip at f ⊢
  obtain ⟨f1, f2⟩ := add_rn_isFin_args M f
  obtain ⟨f3, -⟩ := mul_rn_isFin_args M f2
  obtain ⟨f4, f5⟩ := add_rn_isFin_args M f3
  obtain ⟨f6, -⟩ := mul_rn_isFin_args M f5
  have a := Lo.mul M f1 hl hκ (big_of (prod_size 30 20 l0 κ0) (by norm_num)) (by norm_num) (by norm_num)
  have num : ∀ {x : ℝ}, 1 / 10 ^ 20 ≤ x → x ≤ 100 → Lo (lit M x) x 0 1 := fun h h' =>
    Lo.lit M (big_of h (by norm_num)) (h'.trans (by norm_num))
  have b := Lo.mul M f4 (num (x := 4) (by norm_num) (by norm_num)) (num (x := 1 / 10 ^ 12) (by norm_num) (by norm_num))
    (big_of (a := 12) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have c := Lo.mul M f6 (num (x := 64) (by norm_num) (by norm_num))
    (num (x := u) (by unfold u; norm_num) (by unfold u; norm_num))
    (big_of (a := 16) (by unfold u; norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have c1 : (1 : ℝ) / 10 ^ 16 ≤ 64 * u := by unfold u; norm_num
  have d := Lo.mul M f5 c hT (big_of (a := 16) (c1.trans (le_mul_of_one_le_right (by unfold u; norm_num) T0)) (by norm_num))
    (by norm_num) (by norm_num)
  have e := Lo.add M f3 (b.mono (j := 1) (l := 4) (by norm_num) (by norm_num)) (d.mono (by norm_num) (by norm_num))
  have e1 : (1 : ℝ) / 10 ^ 12 ≤ 4 * (1 / 10 ^ 12) + 64 * u * T1 := by
    have : 0 ≤ 64 * u * T1 := mul_nonneg (by unfold u; norm_num) (by linarith)
    linarith
  have g := Lo.mul M f2 e hf (big_of (a := 12) (e1.trans (le_mul_of_one_le_right (le_trans (by norm_num) e1) far0))
    (by norm_num)) (by norm_num) (by norm_num)
  have h := Lo.add M f (a.mono (j := 2) (l := 21) (by norm_num) (by norm_num)) (g.mono (by norm_num) (by norm_num))
  rwa [show (4 : ℝ) * (1 / 10 ^ 12) = 4 / 10 ^ 12 by norm_num] at h

/-- Line 570: the stored error number is at least the exact one times `1 + 1e-9`, up to two relative errors `1e-11`
and 64 roundings. -/
lemma error_number_low (M : ArithModel) {cf E t_mid t_half theta_0 theta_1 s : Float64Val} {c T st : ℝ}
    (c0 : 1 / 10 ^ 3 ≤ c) (hc : Lo cf c 0 30) (E0 : NonNegOrInf E) (T0 : 1 / 10 ^ 12 ≤ T)
    (hT : (1 - u) * T ≤ t_mid.val + t_half.val) (Δ0 : 3 / 10 ^ 13 ≤ theta_1.val - theta_0.val)
    (st0 : 1 / 10 ^ 12 ≤ st) (hs : Lo s st 2 22) (f : (error_number M cf E t_mid t_half theta_0 theta_1 s).IsFin) :
    Lo (error_number M cf E t_mid t_half theta_0 theta_1 s)
      (c * (E.val + 2 * T * (theta_1.val - theta_0.val) * st) * (1 + 1 / 10 ^ 9)) 2 64 := by
  unfold error_number at f ⊢
  obtain ⟨f1, -⟩ := mul_rn_isFin_args M f
  obtain ⟨-, f2⟩ := mul_rn_isFin_args M f1
  obtain ⟨fE, f3⟩ := add_rn_isFin_args M f2
  obtain ⟨f4, -⟩ := mul_rn_isFin_args M f3
  obtain ⟨f5, f6⟩ := mul_rn_isFin_args M f4
  obtain ⟨-, f7⟩ := mul_rn_isFin_args M f5
  have Tp : 0 ≤ T := le_trans (by positivity) T0
  have a : Lo (M.add_rn t_mid t_half) T 0 2 := by
    refine ⟨Tp, ?_⟩
    have h := one_sub_mul_le_add_rn M f7 (le_trans (mul_nonneg one_sub_u_nonneg Tp) hT)
    refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hT one_sub_u_nonneg)) h
    unfold fl; ring
  have b := Lo.mul M f5 (Lo.exact (x := float64Two) (by rw [val_float64Two]; norm_num)) a (by
    rw [val_float64Two]; exact big_of (a := 12) (by linarith) (by norm_num)) (by norm_num) (by norm_num)
  rw [val_float64Two] at b
  have d : Lo (M.sub_rn theta_1 theta_0) (theta_1.val - theta_0.val) 0 1 := by
    have p : 0 ≤ theta_1.val - theta_0.val := le_trans (by norm_num) Δ0
    refine ⟨p, ?_⟩
    have r := (abs_le.1 (sub_rn_rel_err M f6)).1
    rw [abs_of_nonneg p] at r
    unfold fl
    rw [pow_zero, pow_one, one_mul]
    linarith
  have e0 := prod_size 12 13 (show 1 / 10 ^ 12 ≤ 2 * T by linarith) (le_trans (by norm_num) Δ0)
  have e := Lo.mul M f4 b d (big_of e0 (by norm_num)) (by norm_num) (by norm_num)
  have g0 := prod_size 25 12 e0 st0
  have g := Lo.mul M f3 e hs (big_of g0 (by norm_num)) (by norm_num) (by norm_num)
  have E1 := E0.2 fE
  have k := Lo.add M f2 ((Lo.exact E1).mono (j := 2) (l := 28) (by norm_num) (by norm_num)) (g.mono (by norm_num) (by norm_num))
  have k0 : 1 / 10 ^ 37 ≤ E.val + 2 * T * (theta_1.val - theta_0.val) * st := g0.trans (by linarith)
  have m0 := prod_size 3 37 c0 k0
  have m := Lo.mul M f1 hc k (big_of m0 (by norm_num)) (by norm_num) (by norm_num)
  have n := Lo.mul M f m (up_lit M) (big_of (a := 40) (m0.trans (le_mul_of_one_le_right
    (le_trans (by positivity) m0) (by norm_num))) (by norm_num)) (by norm_num) (by norm_num)
  exact n.mono (by norm_num) (by norm_num)

/-- Line 657. -/
lemma sliver_low (M : ArithModel) {dens length drop : Float64Val} {n : ℕ} {c len : ℝ} (c0 : 1 / 10 ^ 3 ≤ c)
    (hc : Lo dens c 0 30) (l0 : 1 / 10 ^ 30 ≤ len) (hl : Lo length (len * (1 + 1 / 10 ^ 9)) 0 20) (d0 : NonNegOrInf drop)
    (n1 : 1 ≤ n) (n2 : n ≤ 16) (f : (sliver M dens length drop n).IsFin) :
    drop.IsFin ∧ Lo (sliver M dens length drop n) (c * (len * (1 + 1 / 10 ^ 9)) * (5 / 10 ^ 13 + 17 * drop.val) * n) 0 64 := by
  unfold sliver at f ⊢
  obtain ⟨f1, -⟩ := mul_rn_isFin_args M f
  obtain ⟨f2, f3⟩ := mul_rn_isFin_args M f1
  obtain ⟨-, f4⟩ := add_rn_isFin_args M f3
  obtain ⟨-, f5⟩ := mul_rn_isFin_args M f4
  have D := d0.2 f5
  have l1 : 1 / 10 ^ 30 ≤ len * (1 + 1 / 10 ^ 9) := by
    have : (0 : ℝ) < 1 / 10 ^ 30 := by positivity
    linarith
  have a0 := prod_size 3 30 c0 l1
  have a := Lo.mul M f2 hc hl (big_of a0 (by norm_num)) (by norm_num) (by norm_num)
  have b : Lo (M.add_rn (lit M (5 / 10 ^ 13)) (M.mul_rn (lit M 17) drop)) (5 / 10 ^ 13 + 17 * drop.val) 0 5 := by
    have p : 0 ≤ 5 / 10 ^ 13 + 17 * drop.val := by positivity
    refine ⟨p, ?_⟩
    have x := Lo.lit M (x := 5 / 10 ^ 13) (big_of (a := 20) (by norm_num) (by norm_num)) (by norm_num)
    have y := Lo.lit M (x := 17) (big_of (a := 20) (by norm_num) (by norm_num)) (by norm_num)
    have e1 : fl 0 1 = 1 - u := by unfold fl; simp
    have x2 := x.2
    have y2 := y.2
    rw [e1] at x2 y2
    have z : (1 - u) * ((1 - u) * 17 * drop.val) - etaMin / 2 ≤ (M.mul_rn (lit M 17) drop).val := by
      rw [mul_rn_val M f4]
      refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right y2 D) one_sub_u_nonneg) _)
        (rn_ge M (mul_nonneg y.val_nonneg D))
    have w0 : 0 ≤ (M.mul_rn (lit M 17) drop).val := by
      rw [mul_rn_val M f4]; exact rn_nonneg M (mul_nonneg y.val_nonneg D)
    have s := one_sub_mul_le_add_rn M f3 (add_nonneg x.val_nonneg w0)
    have η : etaMin / 2 ≤ 1 / 10 ^ 30 := by have := two_eta; have := etaMin_nonneg; linarith
    have low : (1 - u) ^ 4 * (5 / 10 ^ 13 + 17 * drop.val) ≤ (lit M (5 / 10 ^ 13)).val + (M.mul_rn (lit M 17) drop).val := by
      have h1 : (1 - u) ^ 4 * (5 / 10 ^ 13) ≤ (1 - u) * (5 / 10 ^ 13) - 1 / 10 ^ 30 := by unfold u; norm_num
      have h2 : (1 - u) ^ 4 * (17 * drop.val) ≤ (1 - u) * ((1 - u) * 17 * drop.val) := by
        have := mul_le_mul_of_nonneg_right (one_sub_u_pow_anti (show 2 ≤ 4 by norm_num)) (show 0 ≤ 17 * drop.val by positivity)
        refine this.trans (le_of_eq (by ring))
      rw [mul_add]
      linarith
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left low one_sub_u_nonneg).trans s)
    unfold fl; ring
  have b0 : 1 / 10 ^ 13 ≤ 5 / 10 ^ 13 + 17 * drop.val := by linarith
  have g0 := prod_size 33 13 a0 b0
  have g := Lo.mul M f1 a b (big_of g0 (by norm_num)) (by norm_num) (by norm_num)
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have n2' : (n : ℝ) ≤ 16 := by exact_mod_cast n2
  have h := Lo.mul M f g (Lo.lit M (big_of (a := 0) (by simpa using n1') (by norm_num)) (n2'.trans (by norm_num)))
    (big_of (a := 46) (g0.trans (le_mul_of_one_le_right (le_trans (by positivity) g0) n1')) (by norm_num)) (by norm_num) (by norm_num)
  exact ⟨f5, h.mono (by norm_num) (by norm_num)⟩

end defect.projected.projected_defect
