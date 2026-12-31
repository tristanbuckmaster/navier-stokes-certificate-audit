import Audit.defect.ProjectedKappa

/-!
# `rounding_per_bound` of `defect/projected.py`: the exact numbers of the page, the sizes, and the steps

The theorem of the function is in `projected.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected

open defect.projected.Rel

/-! ### The exact numbers of the page -/

/-- `far`: the distance of the far corner of the cell. -/
noncomputable def rpbFar (ρ1 z1 : ℝ) : ℝ := Real.sqrt (ρ1 ^ 2 + z1 ^ 2)

/-- `R_n`: the inner radius of the ring `Ri`, or of the near corner, a little smaller. -/
noncomputable def rpbRn (Ri ρ0 z0 : ℝ) : ℝ := (1 - 1 / 10 ^ 9) * max Ri (Real.sqrt (ρ0 ^ 2 + z0 ^ 2))

/-- `T1`: the factor of a side which is a line of constant `z` (kind 2) or constant `rho` (kind 1). -/
noncomputable def rpbTilt (kl kh : ℕ) (θ0 θ1 : ℝ) : ℝ :=
  1 + (if kl = 2 ∨ kh = 2 then |Real.tan θ1| / 4 else 0)
    + (if kl = 1 ∨ kh = 1 then (1 / |Real.tan θ0|) / 4 else 0)

/-- `κ`: the sum of the five numbers in the table of the page. `T` is `T1`. -/
noncomputable def rpbKappa (T ρ0 ρ1 z0 z1 Th Xh Ri L0 rc β : ℝ) (D_t D_x q W Nu Nv : ℕ) : ℝ :=
  T * D_t * (D_t + 1) * 64 * u *
      (rpbFar ρ1 z1 * L0 / (rpbRn Ri ρ0 z0 + L0) ^ 2 + 1 / 10) / Th
    + (D_x : ℝ) * D_x * 16 * u / Xh
    + T * q * (q + 1) * 66 * u * rpbFar ρ1 z1 / min ((ρ1 - ρ0) / 2) ((z1 - z0) / 2)
    + T * W * β * 64 * u *
      (rpbFar ρ1 z1 / max (rpbRn Ri ρ0 z0) (2 * rc) + 1 + Real.log (1 + rpbFar ρ1 z1 / rc))
    + ((Nu * Nv + 4 * (D_t * D_t + D_x * D_x) + 400) * 4 : ℕ) * u

/-! ### The sizes -/

/-- What `rounding_per_bound` is given, without `beta`: the box `[ρ0, ρ1] × [z0, z1]` with the held centres and half
sides of `centre_half`, the exact half widths `Th`, `Xh` of the piece, the angles, the inner radius and the
constants. -/
structure RpbBase (θ0 θ1 th xh ρm ρh zm zh Rb L0 rc : Float64Val) (D_t D_x q W Nu Nv : ℕ)
    (ρ0 ρ1 z0 z1 Th Xh : ℝ) : Prop where
  ρ0_nonneg : 0 ≤ ρ0
  ρ_half : 1 / 10 ^ 12 ≤ (ρ1 - ρ0) / 2
  ρ1_le : ρ1 ≤ 60000
  z0_nonneg : 0 ≤ z0
  z_half : 1 / 10 ^ 12 ≤ (z1 - z0) / 2
  z1_le : z1 ≤ 60000
  ρm_held : ρm.IsFin ∧ |ρm.val - (ρ0 + ρ1) / 2| ≤ u * ((ρ0 + ρ1) / 2)
  ρh_held : ρh.IsFin ∧ |ρh.val - (ρ1 - ρ0) / 2| ≤ u * ((ρ1 - ρ0) / 2)
  zm_held : zm.IsFin ∧ |zm.val - (z0 + z1) / 2| ≤ u * ((z0 + z1) / 2)
  zh_held : zh.IsFin ∧ |zh.val - (z1 - z0) / 2| ≤ u * ((z1 - z0) / 2)
  th_held : th.IsFin ∧ |th.val - Th| ≤ u * Th
  Th_size : 1 / 10 ^ 30 ≤ Th ∧ Th ≤ 10
  xh_held : xh.IsFin ∧ |xh.val - Xh| ≤ u * Xh
  Xh_size : 1 / 10 ^ 30 ≤ Xh ∧ Xh ≤ 10
  θ0_fin : θ0.IsFin
  θ1_fin : θ1.IsFin
  θ0_size : θ0.val = 0 ∨ 1 / 10 ^ 50 ≤ θ0.val
  θ_order : θ0.val + 1 / 10 ^ 13 ≤ θ1.val
  θ1_le : θ1.val ≤ 884279719003555 / 2 ^ 49
  Rb_fin : Rb.IsFin
  Rb_size : 0 ≤ Rb.val ∧ Rb.val ≤ 10 ^ 30
  L0_fin : L0.IsFin
  L0_size : 10 ≤ L0.val ∧ L0.val ≤ 10 ^ 10
  rc_fin : rc.IsFin
  rc_size : 10 ≤ rc.val ∧ rc.val ≤ 10 ^ 10
  D_t_size : 1 ≤ D_t ∧ D_t ≤ 1000
  D_x_size : 1 ≤ D_x ∧ D_x ≤ 1000
  q_pos : 1 ≤ q
  W_le : W ≤ 10 ^ 12
  Nu_le : Nu ≤ 10 ^ 6
  Nv_le : Nv ≤ 10 ^ 6

/-- `RpbBase` with a `beta` that is not small, so that the phase term has a relative error bound. The theorem of the
function asks less of `beta`: it compares with a second `beta`, which is in this range. -/
structure RpbData (θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val) (D_t D_x q W Nu Nv : ℕ)
    (ρ0 ρ1 z0 z1 Th Xh : ℝ) : Prop
    extends RpbBase θ0 θ1 th xh ρm ρh zm zh Rb L0 rc D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh where
  β_fin : β.IsFin
  β_size : 1 / 10 ^ 50 ≤ β.val ∧ β.val ≤ 10 ^ 10

/-! ### Small facts -/

namespace Rel

lemma u_sharp : u ≤ 1111 / 10 ^ 19 := by
  rw [u_eq]
  norm_num

lemma two_eta : 2 * etaMin ≤ 1 / 10 ^ 30 := by
  have e : 2 * etaMin = (2 : ℝ) ^ (-1073 : ℤ) := by
    rw [etaMin_eq, show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
  rw [e]
  refine (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1073 : ℤ) ≤ -100)).trans ?_
  norm_num

lemma small_one : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := by
  rw [show (1 : ℝ) = 2 ^ (0 : ℤ) from (zpow_zero 2).symm]
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

lemma big_le : (10 : ℝ) ^ 306 ≤ omegaMax / 2 := by
  have h : ((10 : ℝ) ^ 3) ^ 102 ≤ (2 ^ 10) ^ 102 := pow_le_pow_left₀ (by positivity) (by norm_num) 102
  rw [← pow_mul, ← pow_mul] at h
  have o := two_zpow_le_omegaMax (e := 1021) (by norm_num)
  rw [show (1021 : ℤ) = ((1020 + 1 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ] at o
  have e : (10 : ℝ) ^ (3 * 102) = 10 ^ 306 := rfl
  have e' : (2 : ℝ) ^ (10 * 102) = 2 ^ 1020 := rfl
  rw [e, e'] at h
  have := h
  generalize (10 : ℝ) ^ 306 = y at this ⊢
  generalize (2 : ℝ) ^ 1020 = z at this o
  linarith

/-- One rounding of a normal number between `a` and `b`. -/
lemma lit_range (M : ArithModel) {t a b : ℝ} (ha : 1 / 10 ^ 305 ≤ a) (h1 : a ≤ t) (h2 : t ≤ b)
    (hb : b ≤ 10 ^ 305) : (_root_.lit M t).IsFin ∧ (1 - u) * a ≤ (_root_.lit M t).val ∧
      (_root_.lit M t).val ≤ (1 + u) * b := by
  have small : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 305 := by
    rw [zpow_neg, ← one_div, show (1022 : ℤ) = ((1022 : ℕ) : ℤ) from rfl, zpow_natCast]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h : ((10 : ℝ) ^ 3) ^ 102 ≤ (2 ^ 10) ^ 102 := pow_le_pow_left₀ (by positivity) (by norm_num) 102
    rw [← pow_mul, ← pow_mul] at h
    refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 305 ≤ 3 * 102)).trans
      (h.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
  have nl : (2 : ℝ) ^ (-1022 : ℤ) ≤ t := small.trans (ha.trans h1)
  have t0 : 0 ≤ t := le_trans (zpow_nonneg zero_le_two _) nl
  have om : |t| ≤ omegaMax := by
    rw [abs_of_nonneg t0]
    have big : (10 : ℝ) ^ 305 ≤ 10 ^ 306 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact ((h2.trans hb).trans (big.trans big_le)).trans (half_le_self omegaMax_nonneg)
  obtain ⟨f, v⟩ := lit_val M om
  rw [v]
  refine ⟨f, ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left h1 (by linarith [u_lt_one])) (rn_ge_of_normal M nl)
  · exact le_trans (rn_le_of_normal M nl) (mul_le_mul_of_nonneg_left h2 (by linarith [u_nonneg]))

lemma U_exact (M : ArithModel) : Wi (_root_.lit M u) u 0 0 := by
  have h : IsFloat64Unbounded u := by
    refine ⟨1, -53, by norm_num, by norm_num, ?_⟩
    rw [u_eq]
    simp
  have om : |u| ≤ omegaMax := by
    rw [abs_of_nonneg u_nonneg]
    linarith [u_lt_one, two_le_omegaMax]
  obtain ⟨f, v⟩ := lit_val M om
  exact Wi.exact f (by rw [v, rn_of_unbounded M h]) u_pos

lemma double_float {x : ℝ} (hx : IsFloat64Unbounded x) : IsFloat64Unbounded (2 * x) := by
  obtain ⟨m, e, hm, he, rfl⟩ := hx
  refine ⟨m, e + 1, hm, by omega, ?_⟩
  rw [zpow_add_one₀ two_ne_zero]
  ring

lemma U_size : Sz u 16 := by
  refine Sz.of_bounds ?_ ?_
  · rw [u_eq]
    norm_num
  · rw [u_eq]
    norm_num

lemma nat_size {n k : ℕ} (h1 : 1 ≤ n) (h : n ≤ 10 ^ k) : Sz (n : ℝ) k :=
  Sz.one_le (by exact_mod_cast h1) (by exact_mod_cast h)

lemma nat_exact (M : ArithModel) {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ 10 ^ 15) : Wi (_root_.lit M (n : ℝ)) (n : ℝ) 0 0 := by
  obtain ⟨f, v⟩ := natLit M h
  exact Wi.exact f v (by exact_mod_cast h1)

/-- `n + 1` for a small whole number. -/
lemma succ_exact (M : ArithModel) {n : ℕ} (h : n + 1 ≤ 10 ^ 15) :
    Wi (M.add_rn (_root_.lit M (n : ℝ)) float64One) ((n : ℝ) + 1) 0 0 := by
  have a := natLit M (n := n) (by omega)
  have b : float64One.IsFin ∧ float64One.val = ((1 : ℕ) : ℝ) := ⟨isFin_float64One, by rw [val_float64One, Nat.cast_one]⟩
  obtain ⟨f, v⟩ := add_nat M a b h
  exact Wi.exact f (by rw [v]; push_cast; ring) (by positivity)

lemma Wi.abs {x : Float64Val} {y : ℝ} {k j : ℕ} (h : Wi x y k j) : Wi x.abs y k j := by
  have p := h.val_pos
  have v : x.abs.val = x.val := by rw [val_abs, abs_of_pos p]
  have f : x.abs.IsFin := by
    obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin h.fin
    trivial
  refine ⟨f, h.2.1, ?_, ?_⟩
  · rw [v]; exact h.2.2.1
  · rw [v]; exact h.2.2.2

lemma Wi.fmin_left {a b : Float64Val} {y : ℝ} {k j : ℕ} (ha : Wi a y k j) (hb : b.IsFin)
    (low : y ≤ b.val * Fac k j) : Wi (Rel.fmin a b) y k j := by
  obtain ⟨f, v⟩ := fmin_fin ha.fin hb
  refine ⟨f, ha.2.1, ?_, ?_⟩
  · rw [v, min_mul_of_nonneg _ _ (Fac_pos _ _).le]
    exact le_min ha.2.2.1 low
  · rw [v]
    exact (min_le_left _ _).trans ha.2.2.2

lemma Huge.mul' (M : ArithModel) {a b c : ℝ} {x y : Float64Val} (hx : Huge a x) (hy : y.IsFin) (hby : b ≤ y.val)
    (hb : 0 < b) (ha : 0 ≤ a) (h : 1 ≤ a * b) (hc : c ≤ (1 - u) * (a * b)) : Huge c (M.mul_rn x y) :=
  (Huge.mul M hx hy hb hby ha (small_one.trans h)).mono hc

/-! ### The far corner -/

lemma ρ1_facts {ρ0 ρ1 : ℝ} (h0 : 0 ≤ ρ0) (hh : 1 / 10 ^ 12 ≤ (ρ1 - ρ0) / 2) (h1 : ρ1 ≤ 60000) :
    Sz ρ1 12 ∧ Sz ((ρ0 + ρ1) / 2) 13 ∧ Sz ((ρ1 - ρ0) / 2) 12 := by
  have e : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
  have big : (60000 : ℝ) ≤ 10 ^ 12 := by norm_num
  have h13 : (1 : ℝ) / 10 ^ 13 ≤ 1 / 10 ^ 12 := by norm_num
  have h13' : (60000 : ℝ) ≤ 10 ^ 13 := by norm_num
  refine ⟨Sz.of_bounds (by linarith) (by linarith), Sz.of_bounds (by linarith) (by linarith),
    Sz.of_bounds hh (by linarith)⟩

lemma far_size {ρ0 ρ1 z0 z1 : ℝ} (h0 : 0 ≤ ρ0) (hh : 1 / 10 ^ 12 ≤ (ρ1 - ρ0) / 2) (h1 : ρ1 ≤ 60000)
    (g0 : 0 ≤ z0) (gh : 1 / 10 ^ 12 ≤ (z1 - z0) / 2) (g1 : z1 ≤ 60000) : Sz (rpbFar ρ1 z1) 12 := by
  have e : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
  have r : 0 ≤ ρ1 := by linarith
  have z : 0 ≤ z1 := by linarith
  have low : ρ1 ≤ rpbFar ρ1 z1 := by
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_nonneg z1
    linarith
  have high : rpbFar ρ1 z1 ≤ 100000 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    have a := pow_le_pow_left₀ r h1 2
    have b := pow_le_pow_left₀ z g1 2
    nlinarith
  have big : (100000 : ℝ) ≤ 10 ^ 12 := by norm_num
  exact Sz.of_bounds (by linarith) (high.trans big)

lemma far_within (M : ArithModel) {ρ0 ρ1 z0 z1 : ℝ} {ρm ρh zm zh r : Float64Val}
    (h0 : 0 ≤ ρ0) (hh : 1 / 10 ^ 12 ≤ (ρ1 - ρ0) / 2) (h1 : ρ1 ≤ 60000)
    (g0 : 0 ≤ z0) (gh : 1 / 10 ^ 12 ≤ (z1 - z0) / 2) (g1 : z1 ≤ 60000)
    (a : ρm.IsFin ∧ |ρm.val - (ρ0 + ρ1) / 2| ≤ u * ((ρ0 + ρ1) / 2))
    (b : ρh.IsFin ∧ |ρh.val - (ρ1 - ρ0) / 2| ≤ u * ((ρ1 - ρ0) / 2))
    (c : zm.IsFin ∧ |zm.val - (z0 + z1) / 2| ≤ u * ((z0 + z1) / 2))
    (d : zh.IsFin ∧ |zh.val - (z1 - z0) / 2| ≤ u * ((z1 - z0) / 2))
    (hr : r ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2))) :
    Wi r (rpbFar ρ1 z1) 7 0 := by
  obtain ⟨s1, sm, sh⟩ := ρ1_facts h0 hh h1
  obtain ⟨t1, tm, th⟩ := ρ1_facts g0 gh g1
  have sum : ∀ {x y : Float64Val} {p q : ℝ}, x.IsFin ∧ |x.val - p| ≤ u * p → y.IsFin ∧ |y.val - q| ≤ u * q →
      Sz p 13 → Sz q 12 → Sz (p + q) 12 → Wi (M.add_rn x y) (p + q) 2 0 := by
    intro x y p q hx hy sp sq sz
    exact Wi.add M (Wi.of_err hx.1 hx.2 sp.pos) (Wi.of_err hy.1 hy.2 sq.pos) sz (by norm_num)
      (by norm_num) (by norm_num)
  have eρ : (ρ0 + ρ1) / 2 + (ρ1 - ρ0) / 2 = ρ1 := by ring
  have ez : (z0 + z1) / 2 + (z1 - z0) / 2 = z1 := by ring
  have A := sum a b sm sh (by rw [eρ]; exact s1)
  have B := sum c d tm th (by rw [ez]; exact t1)
  rw [eρ] at A
  rw [ez] at B
  have F := (Fac_pos 2 0).le
  have low := hyp_le s1.pos.le t1.pos.le F A.2.2.1 B.2.2.1
  have high := hyp_le A.val_pos.le B.val_pos.le F A.2.2.2 B.2.2.2
  exact Wi.lib trivial (k := 2) (j := 0) hr low high (far_size h0 hh h1 g0 gh g1) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### The inner radius -/

lemma sqrt_shift (a b e f : ℝ) :
    Real.sqrt ((a + e) ^ 2 + (b + f) ^ 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) + (|e| + |f|) := by
  have r0 := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have s := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
  have ha : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    refine Real.abs_le_sqrt ?_
    linarith [sq_nonneg b]
  have hb : |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    refine Real.abs_le_sqrt ?_
    linarith [sq_nonneg a]
  have pa : a * e ≤ Real.sqrt (a ^ 2 + b ^ 2) * |e| :=
    (le_abs_self _).trans ((abs_mul a e).trans_le (mul_le_mul_of_nonneg_right ha (abs_nonneg _)))
  have pb : b * f ≤ Real.sqrt (a ^ 2 + b ^ 2) * |f| :=
    (le_abs_self _).trans ((abs_mul b f).trans_le (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  have ee := sq_abs e
  have ff := sq_abs f
  have ef : 0 ≤ |e| * |f| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith [s, pa, pb, ee, ff, ef]

lemma corner_diff (M : ArithModel) {ρ0 ρ1 : ℝ} {m h : Float64Val}
    (h0 : 0 ≤ ρ0) (hh : 1 / 10 ^ 12 ≤ (ρ1 - ρ0) / 2) (h1 : ρ1 ≤ 60000)
    (a : m.IsFin ∧ |m.val - (ρ0 + ρ1) / 2| ≤ u * ((ρ0 + ρ1) / 2))
    (b : h.IsFin ∧ |h.val - (ρ1 - ρ0) / 2| ≤ u * ((ρ1 - ρ0) / 2)) :
    (M.sub_rn m h).IsFin ∧ |(M.sub_rn m h).val - ρ0| ≤ 14 / 10 ^ 12 := by
  have hu := u_nonneg
  have hu1 := u_le
  have r : 0 ≤ ρ1 := by
    have : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith
  have ur : u * ρ1 ≤ 67 / 10 ^ 13 := by
    refine (mul_le_mul u_sharp h1 r (by positivity)).trans ?_
    norm_num
  have ab : |m.val - h.val - ρ0| ≤ u * ρ1 := by
    have e : m.val - h.val - ρ0 = (m.val - (ρ0 + ρ1) / 2) - (h.val - (ρ1 - ρ0) / 2) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add a.2 b.2).trans_eq (by ring))
  have small : (67 : ℝ) / 10 ^ 13 ≤ 1 := by norm_num
  have ρ0le : ρ0 ≤ 60000 := by
    have : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith
  have d : |m.val - h.val| ≤ 60001 := by
    have a1 := (abs_le.1 ab).1
    have a2 := (abs_le.1 ab).2
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have fm : IsFloat64Unbounded m.val := by
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin a.1
    exact hx.1
  have fh : IsFloat64Unbounded (-h.val) := by
    obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin b.1
    obtain ⟨n, e, hn, he, rfl⟩ := hx.1
    refine ⟨-n, e, by rwa [abs_neg], he, ?_⟩
    change -((n : ℝ) * 2 ^ e) = ((-n : ℤ) : ℝ) * 2 ^ e
    push_cast
    ring
  have err := rn_add_err M fm fh
  rw [← sub_eq_add_neg] at err
  have om : |m.val - h.val| ≤ omegaMax := by
    have big := ten_pow_100_le_omegaMax
    have : (60001 : ℝ) ≤ 10 ^ 100 := by norm_num
    linarith
  obtain ⟨f, v⟩ := lit_val M om
  have e : M.sub_rn m h = _root_.lit M (m.val - h.val) := sub_rn_finite M a.1 b.1
  rw [e, v]
  refine ⟨f, ?_⟩
  have err' : |M.rn (m.val - h.val) - (m.val - h.val)| ≤ 67 / 10 ^ 13 := by
    refine err.trans ((mul_le_mul u_sharp d (abs_nonneg _) (by positivity)).trans ?_)
    norm_num
  refine (abs_sub_le _ (m.val - h.val) _).trans ?_
  have := add_le_add err' (ab.trans ur)
  refine this.trans ?_
  norm_num

/-- The held inner radius: at least 0, and near `R_n`. -/
lemma rnear_close (M : ArithModel) {ρ0 ρ1 z0 z1 : ℝ} {ρm ρh zm zh Rb ri : Float64Val}
    (h0 : 0 ≤ ρ0) (hh : 1 / 10 ^ 12 ≤ (ρ1 - ρ0) / 2) (h1 : ρ1 ≤ 60000)
    (g0 : 0 ≤ z0) (gh : 1 / 10 ^ 12 ≤ (z1 - z0) / 2) (g1 : z1 ≤ 60000)
    (a : ρm.IsFin ∧ |ρm.val - (ρ0 + ρ1) / 2| ≤ u * ((ρ0 + ρ1) / 2))
    (b : ρh.IsFin ∧ |ρh.val - (ρ1 - ρ0) / 2| ≤ u * ((ρ1 - ρ0) / 2))
    (c : zm.IsFin ∧ |zm.val - (z0 + z1) / 2| ≤ u * ((z0 + z1) / 2))
    (d : zh.IsFin ∧ |zh.val - (z1 - z0) / 2| ≤ u * ((z1 - z0) / 2))
    (Rb_fin : Rb.IsFin) (Rb_size : 0 ≤ Rb.val ∧ Rb.val ≤ 10 ^ 30)
    (hri : ri ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.sub_rn ρm ρh).val ^ 2 + (M.sub_rn zm zh).val ^ 2))) :
    let r := M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))
    r.IsFin ∧ 0 ≤ r.val ∧ |r.val - rpbRn Rb.val ρ0 z0| ≤ 35 / 10 ^ 12 + 20 * u * rpbRn Rb.val ρ0 z0 := by
  intro r
  have hu := u_nonneg
  have hu1 := u_le
  have hu2 : u ≤ 1 / 1000 := hu1.trans (by norm_num)
  obtain ⟨f1, e1⟩ := corner_diff M h0 hh h1 a b
  obtain ⟨f2, e2⟩ := corner_diff M g0 gh g1 c d
  set d1 := (M.sub_rn ρm ρh).val
  set d2 := (M.sub_rn zm zh).val
  set r0 := Real.sqrt (ρ0 ^ 2 + z0 ^ 2) with hr0
  have r00 : 0 ≤ r0 := Real.sqrt_nonneg _
  have ρ0le : ρ0 ≤ 60000 := by
    have : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith
  have z0le : z0 ≤ 60000 := by
    have : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith
  have r0le : r0 ≤ 100000 := by
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    have a := pow_le_pow_left₀ h0 ρ0le 2
    have b := pow_le_pow_left₀ g0 z0le 2
    nlinarith
  set t := Real.sqrt (d1 ^ 2 + d2 ^ 2)
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have tr : |t - r0| ≤ 28 / 10 ^ 12 := by
    have sum : |d1 - ρ0| + |d2 - z0| ≤ 28 / 10 ^ 12 := (add_le_add e1 e2).trans (by norm_num)
    have up := sqrt_shift ρ0 z0 (d1 - ρ0) (d2 - z0)
    have down := sqrt_shift d1 d2 (ρ0 - d1) (z0 - d2)
    rw [add_sub_cancel, add_sub_cancel] at up down
    rw [abs_sub_comm ρ0, abs_sub_comm z0] at down
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have tle : t ≤ 100001 := by
    have := (abs_le.1 tr).2
    have small : (28 : ℝ) / 10 ^ 12 ≤ 1 := by norm_num
    linarith
  have hta : |t| = t := abs_of_nonneg t0
  obtain ⟨fri, eri⟩ := hri trivial (by
    rw [hta]
    have big := ten_pow_100_le_omegaMax
    have : (2 : ℝ) * 100001 ≤ 10 ^ 100 := by norm_num
    linarith)
  rw [hta] at eri
  have eta : 2 * etaMin ≤ 1 / 10 ^ 30 := two_eta
  have rir : |ri.val - r0| ≤ 8 * u * r0 + 3 / 10 ^ 11 := by
    have h1 : 8 * u * t ≤ 8 * u * r0 + 1 / 10 ^ 20 := by
      have h2 : t ≤ r0 + 28 / 10 ^ 12 := by
        have := (abs_le.1 tr).2
        linarith
      refine (mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 8 * u)).trans ?_
      rw [mul_add]
      refine add_le_add le_rfl ((mul_le_mul (mul_le_mul_of_nonneg_left u_sharp (by norm_num : (0 : ℝ) ≤ 8)) le_rfl
        (by positivity) (by positivity)).trans (by norm_num))
    refine (abs_sub_le _ t _).trans ?_
    have := add_le_add (eri.trans (add_le_add h1 eta)) tr
    refine this.trans ?_
    have n : (1 : ℝ) / 10 ^ 20 + 1 / 10 ^ 30 + 28 / 10 ^ 12 ≤ 3 / 10 ^ 11 := by norm_num
    linarith
  obtain ⟨fm, vm⟩ := fmax_fin Rb_fin fri
  set P := max Rb.val r0 with hP
  set P' := max Rb.val ri.val with hP'
  have P0 : 0 ≤ P := le_trans Rb_size.1 (le_max_left _ _)
  have P'0 : 0 ≤ P' := le_trans Rb_size.1 (le_max_left _ _)
  have r0P : r0 ≤ P := le_max_right _ _
  have PP : |P' - P| ≤ 8 * u * P + 3 / 10 ^ 11 := by
    have h := abs_max_sub_max_le_abs ri.val r0 Rb.val
    rw [max_comm ri.val, max_comm r0] at h
    refine h.trans (rir.trans (add_le_add ?_ le_rfl))
    exact mul_le_mul_of_nonneg_left r0P (by linarith)
  -- the factor `1 - 1e-9`
  have n9 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 9 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -30)) ?_
    norm_num
  have om9 : |(1 : ℝ) / 10 ^ 9| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    norm_num
  obtain ⟨fe, ve⟩ := lit_val M om9
  set e := M.rn (1 / 10 ^ 9) with he
  have ee : |e - 1 / 10 ^ 9| ≤ u * (1 / 10 ^ 9) := rn_rel_err_pos M n9
  have e0 : 0 ≤ e := rn_nonneg M (by positivity)
  have ele : e ≤ 1 / 10 ^ 8 := by
    have := (abs_le.1 ee).2
    have h : u * (1 / 10 ^ 9) ≤ 1 / 10 ^ 9 := mul_le_of_le_one_left (by positivity) u_lt_one.le
    have n : (2 : ℝ) / 10 ^ 9 ≤ 1 / 10 ^ 8 := by norm_num
    linarith
  have sm : (1 : ℝ) / 10 ^ 8 ≤ 1 / 100 := by norm_num
  have f1' : IsFloat64Unbounded (1 : ℝ) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    simp
  have fneg : IsFloat64Unbounded (-e) := by
    obtain ⟨n, k, hn, hk, h⟩ := M.rn_mem (1 / 10 ^ 9)
    refine ⟨-n, k, by rwa [abs_neg], hk, ?_⟩
    rw [he, h]
    push_cast
    ring
  have err := rn_add_err M f1' fneg
  rw [← sub_eq_add_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e)] at err
  have om1 : |1 - e| ≤ omegaMax := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e)]
    linarith [two_le_omegaMax]
  have subm : M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)) = _root_.lit M (1 - e) := by
    rw [sub_rn_finite M isFin_float64One fe, val_float64One, ve]
    rfl
  obtain ⟨fs, vs⟩ := lit_val M om1
  set m := M.rn (1 - e) with hm
  set cc : ℝ := 1 - 1 / 10 ^ 9 with hcc
  have cc1 : cc ≤ 1 := by
    rw [hcc]
    exact sub_le_self _ (by positivity)
  have cc9 : (99 : ℝ) / 100 ≤ cc := by
    rw [hcc]
    norm_num
  have mc : |m - cc| ≤ 2 * u := by
    have h1 : |(1 - e) - cc| ≤ u * (1 / 10 ^ 9) := by
      have : (1 - e) - cc = -(e - 1 / 10 ^ 9) := by rw [hcc]; ring
      rw [this, abs_neg]
      exact ee
    have h2 : u * (1 - e) ≤ u := mul_le_of_le_one_right hu (by linarith)
    have h3 : u * (1 / 10 ^ 9) ≤ u := mul_le_of_le_one_right hu (by norm_num)
    refine (abs_sub_le _ (1 - e) _).trans ((add_le_add (err.trans h2) (h1.trans h3)).trans_eq (by ring))
  have m0 : 0 ≤ m := by
    have h1 : cc - 2 * u ≤ m := sub_le_iff_le_add.2 (neg_le_sub_iff_le_add.1 (abs_le.1 mc).1)
    have h2 : 2 * u ≤ cc :=
      ((mul_le_mul_of_nonneg_left hu2 (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)).trans cc9
    exact (sub_nonneg.2 h2).trans h1
  have m1 : m ≤ 1 := by
    have h := rn_le_of_le M (f := 1) f1' (show 1 - e ≤ 1 by linarith)
    exact h
  -- the product
  have T0 : 0 ≤ P' * m := mul_nonneg P'0 m0
  have T : |P' * m - cc * P| ≤ 10 * u * P + 3 / 10 ^ 11 := by
    have eq : P' * m - cc * P = (P' - P) * m + P * (m - cc) := by ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg m0, abs_of_nonneg P0]
    have h1 : |P' - P| * m ≤ 8 * u * P + 3 / 10 ^ 11 := (mul_le_of_le_one_right (abs_nonneg _) m1).trans PP
    have h2 : P * |m - cc| ≤ P * (2 * u) := mul_le_mul_of_nonneg_left mc P0
    exact (add_le_add h1 h2).trans_eq (by ring)
  have Ple : P ≤ 10 ^ 30 := by
    refine max_le Rb_size.2 (r0le.trans (by norm_num))
  have omT : |P' * m| ≤ omegaMax := by
    rw [abs_of_nonneg T0]
    have h1 := (abs_le.1 T).2
    have h2 : cc * P ≤ P := mul_le_of_le_one_left P0 cc1
    have h3 : 10 * u * P ≤ P := by
      refine mul_le_of_le_one_left P0 ?_
      linarith only [hu2]
    have big := ten_pow_100_le_omegaMax
    have n : (3 : ℝ) * 10 ^ 30 ≤ 10 ^ 100 := by norm_num
    have s : (3 : ℝ) / 10 ^ 11 ≤ 10 ^ 30 := by norm_num
    linarith only [h1, h2, h3, Ple, big, n, s]
  have mulm : r = _root_.lit M (P' * m) := by
    change M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9))) = _
    rw [subm, mul_rn_finite M fm fs, vm, vs]
    rfl
  obtain ⟨fr, vr⟩ := lit_val M omT
  rw [mulm, vr]
  refine ⟨fr, rn_nonneg M T0, ?_⟩
  have err2 := abs_rn_sub_le M (P' * m)
  rw [abs_of_nonneg T0] at err2
  have Rn : rpbRn Rb.val ρ0 z0 = cc * P := rfl
  rw [Rn]
  have Tle : P' * m ≤ 2 * P + 1 := by
    have h1 := (abs_le.1 T).2
    have h2 : cc * P ≤ P := mul_le_of_le_one_left P0 cc1
    have h3 : 10 * u * P ≤ P := by
      refine mul_le_of_le_one_left P0 ?_
      linarith only [hu2]
    have s : (3 : ℝ) / 10 ^ 11 ≤ 1 := by norm_num
    exact (sub_le_iff_le_add.1 h1).trans ((add_le_add (add_le_add h3 s) h2).trans_eq (by ring))
  have eta2 : etaMin / 2 ≤ 1 / 10 ^ 30 := by
    have h : 0 ≤ etaMin := etaMin_nonneg
    have h' := two_eta
    linarith only [h, h']
  have uT : u * (P' * m) ≤ 2 * u * P + 1 / 10 ^ 15 := by
    refine (mul_le_mul_of_nonneg_left Tle hu).trans ?_
    rw [mul_add, mul_one]
    exact add_le_add (le_of_eq (by ring)) hu1
  have all : |M.rn (P' * m) - cc * P| ≤ 12 * u * P + 31 / 10 ^ 12 := by
    refine (abs_sub_le _ (P' * m) _).trans ?_
    have := add_le_add (err2.trans (add_le_add uT eta2)) T
    refine this.trans ?_
    have n : (1 : ℝ) / 10 ^ 15 + 1 / 10 ^ 30 + 3 / 10 ^ 11 ≤ 31 / 10 ^ 12 := by norm_num
    linarith only [this, n]
  refine all.trans ?_
  have h1 : 12 * u * P ≤ 20 * u * (cc * P) := by
    have h2 : 12 * P ≤ 20 * (cc * P) := by
      have h := mul_le_mul_of_nonneg_right cc9 P0
      refine (mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ 20 * (99 / 100) by norm_num) P0).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    have h := mul_le_mul_of_nonneg_left h2 hu
    linear_combination h
  have n : (31 : ℝ) / 10 ^ 12 ≤ 35 / 10 ^ 12 := by norm_num
  exact (add_le_add h1 n).trans_eq (add_comm _ _)

end Rel
end defect.projected
