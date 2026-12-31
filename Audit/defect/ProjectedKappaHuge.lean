import Audit.defect.ProjectedKappaSteps

/-!
# `rounding_per_bound`: the angle `0` beside a side of constant `rho`

There `cot` is about `10^300`, and `tilt` and `kappa` are at least `10^280` or `+inf`. Here: `tilt` and the sum; the three terms are in `ProjectedKappaRadial.lean`, `ProjectedKappaBox.lean`, `ProjectedKappaPhases.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected

open defect.projected.Rel

/-- Name the powers of ten above `10^256`, which `linarith` does not compute. -/
macro "gbig" : tactic => `(tactic| (
  try generalize (10 : ℝ) ^ 233 = q233 at *
  try generalize (10 : ℝ) ^ 249 = q249 at *
  try generalize (10 : ℝ) ^ 264 = q264 at *
  try generalize (10 : ℝ) ^ 270 = q270 at *
  try generalize (10 : ℝ) ^ 280 = q280 at *
  try generalize (10 : ℝ) ^ 281 = q281 at *
  try generalize (10 : ℝ) ^ 282 = q282 at *
  try generalize (10 : ℝ) ^ 283 = q283 at *
  try generalize (10 : ℝ) ^ 299 = q299 at *
  try generalize (10 : ℝ) ^ 300 = q300 at *
  skip))

/-- One product: the factor `1 - u` of the rounding costs at most one half. -/
lemma huge_step (M : ArithModel) {x y : Float64Val} {a b c : ℝ} (hx : Huge a x) (hy : y.IsFin)
    (hby : b ≤ y.val) (hb : 0 < b) (ha : 0 ≤ a) (h2 : 2 ≤ a * b) (hc : c ≤ a * b / 2) : Huge c (M.mul_rn x y) := by
  have half : (1 : ℝ) / 2 ≤ 1 - u := by linarith only [le_trans u_le (show (1 : ℝ) / 10 ^ 15 ≤ 1 / 100 by norm_num)]
  refine Huge.mul' M hx hy hby hb ha (le_trans (by norm_num) h2) (hc.trans ?_)
  have h := mul_le_mul_of_nonneg_right half (mul_nonneg ha hb.le)
  exact le_trans (le_of_eq (by ring)) h

lemma tilt_huge (M : ArithModel) (kl kh : ℕ) {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar : Float64Val} (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    {tn0 : Float64Val} (htn0 : tn0 ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.tan θ0.val))
    {b : Float64Val} (hb : b = M.mul_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero)
          (M.div_rn float64One (_root_.lit M 4)) ∨
        b = M.div_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero) (_root_.lit M 4))
    (θz : θ0.val = 0) (side : kl = 1 ∨ kh = 1) {a : Float64Val} {ax : ℝ}
    (tilt1 : Wi (M.add_rn float64One a) (1 + ax) 8 0) (S1 : Sz (1 + ax) 18) :
    let tilt := M.add_rn (M.add_rn float64One a) b
    tilt.IsFin ∧ Huge (10 ^ 299) tilt := by
  intro tilt
  have hu := u_nonneg
  have hu1 := u_le
  -- the far corner
  have F : Wi rfar (rpbFar ρ1 z1) 7 0 :=
    far_within M d.ρ0_nonneg d.ρ_half d.ρ1_le d.z0_nonneg d.z_half d.z1_le d.ρm_held d.ρh_held d.zm_held
      d.zh_held hfar
  have Fs : Sz (rpbFar ρ1 z1) 12 := far_size d.ρ0_nonneg d.ρ_half d.ρ1_le d.z0_nonneg d.z_half d.z1_le
  have F5 : rpbFar ρ1 z1 ≤ 10 ^ 12 := Fs.2.2
  -- constants
  have one0 : Wi float64One (1 : ℝ) 0 0 := Wi.exact isFin_float64One val_float64One one_pos
  have c4 : Wi (_root_.lit M 4) (4 : ℝ) 0 0 := by
    simpa using nat_exact M (n := 4) (by norm_num) (by norm_num)
  have c16 : Wi (_root_.lit M 16) (16 : ℝ) 0 0 := by
    simpa using nat_exact M (n := 16) (by norm_num) (by norm_num)
  have c64 : Wi (_root_.lit M 64) (64 : ℝ) 0 0 := by
    simpa using nat_exact M (n := 64) (by norm_num) (by norm_num)
  have c66 : Wi (_root_.lit M 66) (66 : ℝ) 0 0 := by
    simpa using nat_exact M (n := 66) (by norm_num) (by norm_num)
  have s2 : Sz (2 : ℝ) 1 := Sz.one_le (by norm_num) (by norm_num)
  have s4 : Sz (4 : ℝ) 1 := Sz.one_le (by norm_num) (by norm_num)
  have s16 : Sz (16 : ℝ) 2 := Sz.one_le (by norm_num) (by norm_num)
  have s64 : Sz (64 : ℝ) 2 := Sz.one_le (by norm_num) (by norm_num)
  have s66 : Sz (66 : ℝ) 2 := Sz.one_le (by norm_num) (by norm_num)
  have UW : Wi (_root_.lit M u) u 0 0 := U_exact M
  have Us : Sz u 16 := U_size
  -- sizes of the data
  obtain ⟨Dt1, Dt2⟩ := d.D_t_size
  obtain ⟨Dx1, Dx2⟩ := d.D_x_size
  have DtW : Wi (_root_.lit M (D_t : ℝ)) (D_t : ℝ) 0 0 := nat_exact M Dt1 (le_trans Dt2 (by norm_num))
  have Dts : Sz (D_t : ℝ) 3 := nat_size Dt1 (le_trans Dt2 (by norm_num))
  have DtW1 : Wi (M.add_rn (_root_.lit M (D_t : ℝ)) float64One) ((D_t : ℝ) + 1) 0 0 :=
    succ_exact M (le_trans (Nat.add_le_add_right Dt2 1) (by norm_num))
  have Dts1 : Sz ((D_t : ℝ) + 1) 4 := by
    have h : (D_t : ℝ) ≤ 1000 := by exact_mod_cast Dt2
    have h0 : (0 : ℝ) ≤ D_t := Nat.cast_nonneg _
    have n : (1000 : ℝ) + 1 ≤ 10 ^ 4 := by norm_num
    exact Sz.one_le (by gbig; linarith only [h0]) (le_trans (by gbig; linarith only [h]) n)
  have DxW : Wi (_root_.lit M (D_x : ℝ)) (D_x : ℝ) 0 0 := nat_exact M Dx1 (le_trans Dx2 (by norm_num))
  have Dxs : Sz (D_x : ℝ) 3 := nat_size Dx1 (le_trans Dx2 (by norm_num))
  have q1 : 1 ≤ q := d.q_pos
  have qW : Wi (_root_.lit M (q : ℝ)) (q : ℝ) 0 0 := nat_exact M q1 (le_trans q_le (by norm_num))
  have qs : Sz (q : ℝ) 2 := nat_size q1 (le_trans q_le (by norm_num))
  have qW1 : Wi (M.add_rn (_root_.lit M (q : ℝ)) float64One) ((q : ℝ) + 1) 0 0 :=
    succ_exact M (le_trans (Nat.add_le_add_right q_le 1) (by norm_num))
  have qs1 : Sz ((q : ℝ) + 1) 2 := by
    have h : (q : ℝ) ≤ 10 := by exact_mod_cast q_le
    have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have n : (10 : ℝ) + 1 ≤ 10 ^ 2 := by norm_num
    exact Sz.one_le (by gbig; linarith only [h0]) (le_trans (by gbig; linarith only [h]) n)
  have thW : Wi th Th 1 0 :=
    Wi.of_err d.th_held.1 d.th_held.2 (lt_of_lt_of_le (by positivity) d.Th_size.1)
  have xhW : Wi xh Xh 1 0 :=
    Wi.of_err d.xh_held.1 d.xh_held.2 (lt_of_lt_of_le (by positivity) d.Xh_size.1)
  have ten30 : (10 : ℝ) ≤ 10 ^ 30 := by norm_num
  have Ths : Sz Th 30 := Sz.of_bounds d.Th_size.1 (d.Th_size.2.trans ten30)
  have Xhs : Sz Xh 30 := Sz.of_bounds d.Xh_size.1 (d.Xh_size.2.trans ten30)
  obtain ⟨L1, L2⟩ := d.L0_size
  obtain ⟨r1, r2⟩ := d.rc_size
  obtain ⟨β1, β2⟩ := d.β_size
  have Ls : Sz L0.val 10 := Sz.one_le (le_trans (by norm_num) L1) L2
  have rcs : Sz rc.val 10 := Sz.one_le (le_trans (by norm_num) r1) r2
  have βs : Sz β.val 50 := Sz.of_bounds β1 (β2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have LW : Wi L0 L0.val 0 0 := Wi.exact d.L0_fin rfl (lt_of_lt_of_le (by norm_num) L1)
  have rcW : Wi rc rc.val 0 0 := Wi.exact d.rc_fin rfl (lt_of_lt_of_le (by norm_num) r1)
  have βW : Wi β β.val 0 0 := Wi.exact d.β_fin rfl (lt_of_lt_of_le (by positivity) β1)
  have zero4 : (_root_.lit M 4).val ≠ 0 := c4.val_pos.ne'
  have tanz : Real.tan θ0.val = 0 := by rw [θz, Real.tan_zero]
  obtain ⟨f0, e0⟩ := htn0 trivial (by
    rw [tanz, abs_zero]
    exact div_nonneg omegaMax_nonneg (by norm_num))
  rw [tanz, abs_zero, mul_zero, zero_add, sub_zero] at e0
  have n300 : (1 : ℝ) / 10 ^ 305 ≤ 1 / 10 ^ 300 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h300 : (1 : ℝ) / 10 ^ 300 ≤ 10 ^ 305 := by
    refine le_trans ?_ (one_le_pow₀ (by norm_num))
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨f3, l3, h3⟩ := lit_range M (t := 1 / 10 ^ 300) n300 le_rfl le_rfl h300
  set m3 := (_root_.lit M (1 / 10 ^ 300)).val with hm3
  have um : u ≤ 1 / 100 := le_trans hu1 (by norm_num)
  have m3l : (99 : ℝ) / 100 * (1 / 10 ^ 300) ≤ m3 :=
    le_trans (mul_le_mul_of_nonneg_right (by gbig; linarith only [um]) (by positivity)) l3
  have m3u : m3 ≤ 101 / 100 * (1 / 10 ^ 300) :=
    le_trans h3 (mul_le_mul_of_nonneg_right (by gbig; linarith only [um]) (by positivity))
  have absf : tn0.abs.IsFin := by
    obtain ⟨x, hx, e⟩ := exists_finite_of_isFin f0
    rw [e]
    trivial
  have etas : 2 * etaMin ≤ 99 / 100 * (1 / 10 ^ 300) := by
    have e : 2 * etaMin = (2 : ℝ) ^ (-1073 : ℤ) := by
      rw [etaMin_eq, show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
    have h : (2 : ℝ) ^ (-1073 : ℤ) ≤ 1 / 10 ^ 305 := by
      rw [zpow_neg, ← one_div, show (1073 : ℤ) = ((1073 : ℕ) : ℤ) from rfl, zpow_natCast]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h : ((10 : ℝ) ^ 3) ^ 102 ≤ (2 ^ 10) ^ 102 := pow_le_pow_left₀ (by positivity) (by norm_num) 102
      rw [← pow_mul, ← pow_mul] at h
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 305 ≤ 3 * 102)).trans
        (h.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
    rw [e]
    refine h.trans ?_
    rw [show (10 : ℝ) ^ 305 = 10 ^ 300 * 10 ^ 5 from pow_add 10 300 5, ← div_div]
    rw [mul_comm (99 / 100 : ℝ), div_le_iff₀ (by positivity), mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    norm_num
  have maxv : (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))).IsFin ∧
      (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))).val = m3 := by
    obtain ⟨f, v⟩ := fmax_fin absf f3
    refine ⟨f, ?_⟩
    rw [v, val_abs, max_eq_right]
    exact e0.trans (etas.trans m3l)
  have m30 : 0 < m3 := lt_of_lt_of_le (by positivity) m3l
  have inv_lo : (99 : ℝ) / 100 * 10 ^ 300 ≤ 1 / m3 := by
    rw [le_div_iff₀ m30]
    have h := mul_le_mul_of_nonneg_left m3u (show (0 : ℝ) ≤ 99 / 100 * 10 ^ 300 by positivity)
    refine h.trans ?_
    rw [show (99 : ℝ) / 100 * 10 ^ 300 * (101 / 100 * (1 / 10 ^ 300)) = 99 / 100 * (101 / 100) by
      field_simp]
    norm_num
  have inv_hi : 1 / m3 ≤ 102 / 100 * 10 ^ 300 := by
    rw [div_le_iff₀ m30]
    have h := mul_le_mul_of_nonneg_left m3l (show (0 : ℝ) ≤ 102 / 100 * 10 ^ 300 by positivity)
    refine le_trans ?_ h
    rw [show (102 : ℝ) / 100 * 10 ^ 300 * (99 / 100 * (1 / 10 ^ 300)) = 102 / 100 * (99 / 100) by
      field_simp]
    norm_num
  have t300 : (10 : ℝ) ^ 300 ≤ 10 ^ 303 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t303 : (102 : ℝ) / 100 * 10 ^ 303 ≤ 10 ^ 305 := by
    rw [show (10 : ℝ) ^ 305 = 10 ^ 303 * 10 ^ 2 from pow_add 10 303 2, mul_comm (102 / 100 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have l305 : (1 : ℝ) / 10 ^ 305 ≤ 99 / 100 * 10 ^ 300 := by
    refine le_trans (b := 1) ?_ ?_
    · rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · have h : (10 : ℝ) ^ 2 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
      norm_num
  have h102 : (102 : ℝ) / 100 * 10 ^ 300 ≤ 10 ^ 305 :=
    (mul_le_mul_of_nonneg_left t300 (by norm_num)).trans t303
  obtain ⟨cf, cl, ch⟩ := lit_range M (t := 1 / m3) l305 inv_lo inv_hi h102
  have cot_e : M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) = _root_.lit M (1 / m3) := by
    rw [div_rn_finite M isFin_float64One maxv.1 (by rw [maxv.2]; exact m30.ne'), val_float64One, maxv.2]
    rfl
  set cot := M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) with hcot
  rw [← cot_e] at cf cl ch
  have c0 : (98 : ℝ) / 100 * 10 ^ 300 ≤ cot.val := by
    refine le_trans ?_ cl
    have h : (98 : ℝ) / 100 ≤ (1 - u) * (99 / 100) := by gbig; linarith only [um, hu]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have c1 : cot.val ≤ 104 / 100 * 10 ^ 300 := by
    refine ch.trans ?_
    have h : (1 + u) * (102 / 100) ≤ (104 : ℝ) / 100 := by gbig; linarith only [um, hu]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  -- `b = cot / 4`
  rw [if_pos side] at hb
  have quarter : (M.div_rn float64One (_root_.lit M 4)).IsFin ∧
      (M.div_rn float64One (_root_.lit M 4)).val = 1 / 4 := by
    have v4 : (_root_.lit M 4).val = 4 := by
      simpa using (natLit M (n := 4) (by norm_num)).2
    have qf : IsFloat64Unbounded (1 / 4 : ℝ) := by
      refine ⟨1, -2, by norm_num, by norm_num, ?_⟩
      norm_num
    have om : |(1 : ℝ) / 4| ≤ omegaMax := by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) two_le_omegaMax
    obtain ⟨f, v⟩ := lit_val M om
    have e : M.div_rn float64One (_root_.lit M 4) = _root_.lit M (1 / 4) := by
      rw [div_rn_finite M isFin_float64One c4.fin zero4, val_float64One, v4]
      rfl
    rw [e]
    exact ⟨f, by rw [v, rn_of_unbounded M qf]⟩
  have v4 : (_root_.lit M 4).val = 4 := by
    have := natLit M (n := 4) (by norm_num)
    simpa using this.2
  have be : b = _root_.lit M (cot.val / 4) := by
    rcases hb with hb | hb
    · rw [hb, mul_rn_finite M cf quarter.1, quarter.2, mul_one_div]
      rfl
    · rw [hb, div_rn_finite M cf c4.fin zero4, v4]
      rfl
  have blo : (24 : ℝ) / 100 * 10 ^ 300 ≤ cot.val / 4 := by
    have n : (0 : ℝ) ≤ 10 ^ 300 := by positivity
    gbig; linarith only [c0, n]
  have bhi : cot.val / 4 ≤ 27 / 100 * 10 ^ 300 := by
    have n : (0 : ℝ) ≤ 10 ^ 300 := by positivity
    gbig; linarith only [c1, n]
  have bl305 : (1 : ℝ) / 10 ^ 305 ≤ 24 / 100 * 10 ^ 300 := by
    refine le_trans (b := 1) ?_ ?_
    · rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · have h : (10 : ℝ) ^ 2 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
      norm_num
  have b27 : (27 : ℝ) / 100 * 10 ^ 300 ≤ 10 ^ 305 := by
    refine le_trans (mul_le_of_le_one_left (by positivity) (by norm_num)) ?_
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨bf, bl, bh⟩ := lit_range M (t := cot.val / 4) bl305 blo bhi b27
  rw [← be] at bf bl bh
  have b0 : (23 : ℝ) / 100 * 10 ^ 300 ≤ b.val := by
    refine le_trans ?_ bl
    have h : (23 : ℝ) / 100 ≤ (1 - u) * (24 / 100) := by gbig; linarith only [um, hu]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have b1 : b.val ≤ 28 / 100 * 10 ^ 300 := by
    refine bh.trans ?_
    have h : (1 + u) * (27 / 100) ≤ (28 : ℝ) / 100 := by gbig; linarith only [um, hu]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have t1v : 0 ≤ (M.add_rn float64One a).val ∧ (M.add_rn float64One a).val ≤ 2 * 10 ^ 18 := by
    have v := tilt1.val_pos.le
    have h := tilt1.2.2.2.trans (mul_le_mul_of_nonneg_left (Fac_two (by norm_num) (by norm_num)) S1.pos.le)
    have h' := S1.2.2
    exact ⟨v, h.trans (by gbig; linarith only [h'])⟩
  have n18 : (2 : ℝ) * 10 ^ 18 ≤ 1 / 100 * 10 ^ 300 := by
    have h : (10 : ℝ) ^ 21 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
    norm_num
  have T3 : (23 : ℝ) / 100 * 10 ^ 300 ≤ (M.add_rn float64One a).val + b.val := by
    gbig; linarith only [b0, t1v.1]
  have T4 : (M.add_rn float64One a).val + b.val ≤ 29 / 100 * 10 ^ 300 := by
    gbig; linarith only [b1, t1v.2, n18]
  have tl305 : (1 : ℝ) / 10 ^ 305 ≤ 23 / 100 * 10 ^ 300 := by
    refine le_trans (b := 1) ?_ ?_
    · rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · have h : (10 : ℝ) ^ 2 ≤ 10 ^ 300 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
      norm_num
  have t29 : (29 : ℝ) / 100 * 10 ^ 300 ≤ 10 ^ 305 := by
    refine le_trans (mul_le_of_le_one_left (by positivity) (by norm_num)) ?_
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨tf, tl, th'⟩ := lit_range M (t := (M.add_rn float64One a).val + b.val) tl305 T3 T4 t29
  have te : tilt = _root_.lit M ((M.add_rn float64One a).val + b.val) := add_rn_finite M tilt1.fin bf
  rw [← te] at tf tl th'
  have big : (10 : ℝ) ^ 299 ≤ tilt.val := by
    refine le_trans ?_ tl
    have h : (10 : ℝ)⁻¹ ≤ (1 - u) * (23 / 100) := by gbig; linarith only [um, hu]
    rw [show (10 : ℝ) ^ 299 = 10⁻¹ * 10 ^ 300 by
      rw [show (10 : ℝ) ^ 300 = 10 ^ 299 * 10 from pow_succ 10 299]
      ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have H0 : Huge (10 ^ 299) tilt := Huge.of_fin tf big
  exact ⟨tf, H0⟩

lemma sum_huge (M : ArithModel) {radial angular box phases sums : Float64Val}
    (radH : Huge (10 ^ 281 / 4) radial) (angH : Huge 0 angular) (boxH : Huge 1 box) (phasesH : Huge 0 phases)
    (sumH : Huge 0 sums) :
    Huge (10 ^ 280) (M.add_rn (M.add_rn (M.add_rn (M.add_rn radial angular) box) phases) sums) := by
  have um : u ≤ 1 / 100 := le_trans u_le (by norm_num)
  have addH : ∀ {x y : Float64Val} {a c : ℝ}, Huge a x → Huge 0 y → 1 ≤ a → c ≤ 99 / 100 * a →
      Huge c (M.add_rn x y) := by
    intro x y a c hx hy ha hc
    refine (Huge.add_left M hx hy (small_one.trans ha)).mono (hc.trans ?_)
    have h : (99 : ℝ) / 100 ≤ 1 - u := by gbig; linarith only [um]
    exact mul_le_mul_of_nonneg_right h (le_trans zero_le_one ha)
  have one280 : (1 : ℝ) ≤ 10 ^ 280 := one_le_pow₀ (by norm_num)
  have e281 : (10 : ℝ) ^ 281 / 4 = 10 ^ 280 * (10 / 4) := by
    rw [show (10 : ℝ) ^ 281 = 10 ^ 280 * 10 from pow_succ 10 280]
    ring
  have k1 : Huge (10 ^ 280 * (24 / 10)) (M.add_rn radial angular) := by
    refine addH radH angH ?_ ?_
    · rw [e281]
      gbig; linarith only [one280]
    · rw [e281]
      gbig; linarith only [one280]
  have k2 : Huge (10 ^ 280 * (23 / 10)) (M.add_rn (M.add_rn radial angular) box) :=
    addH k1 (boxH.mono zero_le_one) (by gbig; linarith only [one280]) (by gbig; linarith only [one280])
  have k3 : Huge (10 ^ 280 * (22 / 10)) (M.add_rn (M.add_rn (M.add_rn radial angular) box) phases) :=
    addH k2 phasesH (by gbig; linarith only [one280]) (by gbig; linarith only [one280])
  exact addH k3 sumH (by gbig; linarith only [one280]) (by gbig; linarith only [one280])

end defect.projected
