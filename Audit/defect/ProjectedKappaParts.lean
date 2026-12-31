import Audit.defect.ProjectedKappaSteps

/-!
# `rounding_per_bound`: the parts of the formula

`mu`, `nu`, the logarithm, `tilt` and the sum of the five terms, each within its factor. Used by `ProjectedKappaMain.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected

open defect.projected.Rel

/-! ### The parts of the formula -/

/-- `mu`. -/
lemma kappa_mu (M : ArithModel) {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar : Float64Val} (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    {ri : Float64Val} (hri : ri ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.sub_rn ρm ρh).val ^ 2 + (M.sub_rn zm zh).val ^ 2)))
    {sq : Float64Val} (hsq : sq ∈ Lib.approx True (8 * u) (2 * etaMin)
      ((M.add_rn (M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))) L0).val ^ 2)) :
    let mu := M.div_rn (M.mul_rn rfar L0) sq
    let mux := rpbFar ρ1 z1 * L0.val / (rpbRn Rb.val ρ0 z0 + L0.val) ^ 2
    Wi mu mux 16 2 ∧ Sz mux 84 := by
  intro mu mux0
  let rnear := M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
  -- the inner radius, `mu`, `nu`
  obtain ⟨rnf, rn0, rnc⟩ : rnear.IsFin ∧ 0 ≤ rnear.val ∧
      |rnear.val - rpbRn Rb.val ρ0 z0| ≤ 35 / 10 ^ 12 + 20 * u * rpbRn Rb.val ρ0 z0 :=
    rnear_close M d.ρ0_nonneg d.ρ_half d.ρ1_le d.z0_nonneg d.z_half d.z1_le d.ρm_held d.ρh_held d.zm_held
      d.zh_held d.Rb_fin d.Rb_size hri
  set Rn := rpbRn Rb.val ρ0 z0 with hRn
  have Rn0 : 0 ≤ Rn := by
    rw [hRn]
    unfold rpbRn
    refine mul_nonneg ?_ (le_trans d.Rb_size.1 (le_max_left _ _))
    norm_num
  have ρ0le : ρ0 ≤ 60000 := by
    have h := d.ρ_half
    have h' := d.ρ1_le
    have e : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith only [h, h', e]
  have z0le : z0 ≤ 60000 := by
    have h := d.z_half
    have h' := d.z1_le
    have e : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith only [h, h', e]
  have Rnle : Rn ≤ 10 ^ 30 := by
    rw [hRn]
    unfold rpbRn
    have r0le : Real.sqrt (ρ0 ^ 2 + z0 ^ 2) ≤ 100000 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      have a := pow_le_pow_left₀ d.ρ0_nonneg ρ0le 2
      have b := pow_le_pow_left₀ d.z0_nonneg z0le 2
      nlinarith
    have m : max Rb.val (Real.sqrt (ρ0 ^ 2 + z0 ^ 2)) ≤ 10 ^ 30 :=
      max_le d.Rb_size.2 (r0le.trans (by norm_num))
    have m0 : 0 ≤ max Rb.val (Real.sqrt (ρ0 ^ 2 + z0 ^ 2)) := le_trans d.Rb_size.1 (le_max_left _ _)
    refine le_trans (mul_le_of_le_one_left m0 ?_) m
    exact sub_le_self _ (by positivity)
  set X := Rn + L0.val with hX
  have X10 : 10 ≤ X := by rw [hX]; linarith only [L1, Rn0]
  have X31 : X ≤ 10 ^ 31 := by
    have n : (10 : ℝ) ^ 30 + 10 ^ 10 ≤ 10 ^ 31 := by norm_num
    rw [hX]
    exact (add_le_add Rnle L2).trans n
  have Xs : Sz X 31 := Sz.one_le (le_trans (by norm_num) X10) X31
  have usharp := u_sharp
  have close : |rnear.val - Rn| ≤ (351 / 10 ^ 14) * X := by
    refine rnc.trans ?_
    have h1 : 20 * u * Rn ≤ 1 / 10 ^ 14 * X := by
      have h2 : 20 * u ≤ 1 / 10 ^ 14 := by
        refine (mul_le_mul_of_nonneg_left usharp (by norm_num : (0 : ℝ) ≤ 20)).trans ?_
        norm_num
      exact mul_le_mul h2 (by rw [hX]; linarith only [L1]) Rn0 (by positivity)
    have h3 : (35 : ℝ) / 10 ^ 12 ≤ 350 / 10 ^ 14 * X := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left X10 (by positivity))
      norm_num
    have e : (351 : ℝ) / 10 ^ 14 * X = 350 / 10 ^ 14 * X + 1 / 10 ^ 14 * X := by ring
    rw [e]
    exact add_le_add h3 h1
  have cl1 := (abs_le.1 close).1
  have cl2 := (abs_le.1 close).2
  have X0 : 0 ≤ X := le_trans (by norm_num) X10
  have sW : Wi (M.add_rn rnear L0) X 1 1 := by
    have e : M.add_rn rnear L0 = _root_.lit M (rnear.val + L0.val) := add_rn_finite M rnf d.L0_fin
    rw [e]
    have f : Fac 0 1 = phi := by unfold Fac; simp
    have ph : phi = 1 + 4 / 10 ^ 12 := rfl
    have y0 : 0 ≤ rnear.val + L0.val := add_nonneg rn0 (le_trans (by norm_num) L1)
    refine Wi.lit M (k := 0) (j := 1) ?_ ?_ Xs (by norm_num) (by norm_num) (by norm_num)
    · rw [f, ph]
      have low : (1 - 351 / 10 ^ 14) * X ≤ rnear.val + L0.val := by
        have : rnear.val + L0.val = X + (rnear.val - Rn) := by rw [hX]; ring
        rw [this, sub_mul, one_mul]
        linarith only [cl1]
      have one : (1 : ℝ) ≤ (1 - 351 / 10 ^ 14) * (1 + 4 / 10 ^ 12) := by norm_num
      calc X = X * 1 := (mul_one X).symm
        _ ≤ X * ((1 - 351 / 10 ^ 14) * (1 + 4 / 10 ^ 12)) := mul_le_mul_of_nonneg_left one X0
        _ = ((1 - 351 / 10 ^ 14) * X) * (1 + 4 / 10 ^ 12) := by ring
        _ ≤ (rnear.val + L0.val) * (1 + 4 / 10 ^ 12) := mul_le_mul_of_nonneg_right low (by positivity)
    · rw [f, ph]
      have high : rnear.val + L0.val ≤ (1 + 351 / 10 ^ 14) * X := by
        have : rnear.val + L0.val = X + (rnear.val - Rn) := by rw [hX]; ring
        rw [this, add_mul, one_mul]
        linarith only [cl2]
      refine high.trans ?_
      rw [mul_comm X]
      refine mul_le_mul_of_nonneg_right ?_ X0
      norm_num
  have sqW : Wi sq (X ^ 2) 7 2 := by
    have X2s : Sz (X ^ 2) 62 := by
      rw [pow_two]
      exact Sz.mul Xs Xs
    have e : Fac 2 2 = Fac 1 1 ^ 2 := by
      unfold Fac
      ring
    have h1 : X ^ 2 ≤ (M.add_rn rnear L0).val ^ 2 * Fac 2 2 := by
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ X0 sW.2.2.1 2
    have h2 : (M.add_rn rnear L0).val ^ 2 ≤ X ^ 2 * Fac 2 2 := by
      rw [e, ← mul_pow]
      exact pow_le_pow_left₀ sW.val_pos.le sW.2.2.2 2
    exact Wi.lib trivial (k := 2) (j := 2) hsq h1 h2 X2s (by norm_num) (by norm_num) (by norm_num)
  set mux : ℝ := rpbFar ρ1 z1 * L0.val / X ^ 2 with hmux
  have muW : Wi mu mux 16 2 := by
    have num : Wi (M.mul_rn rfar L0) (rpbFar ρ1 z1 * L0.val) 8 0 :=
      Wi.mul M F LW (Sz.mul Fs Ls) (by norm_num) (by norm_num) (by norm_num)
    have X2s : Sz (X ^ 2) 62 := by
      rw [pow_two]
      exact Sz.mul Xs Xs
    exact Wi.div M num sqW (Sz.div (Sz.mul Fs Ls) X2s) (by norm_num) (by norm_num) (by norm_num)
  have muxs : Sz mux 84 := by
    have X2s : Sz (X ^ 2) 62 := by
      rw [pow_two]
      exact Sz.mul Xs Xs
    exact Sz.div (Sz.mul Fs Ls) X2s
  exact ⟨muW, muxs⟩

/-- `nu`. -/
lemma kappa_nu (M : ArithModel) {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar : Float64Val} (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    {ri : Float64Val} (hri : ri ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.sub_rn ρm ρh).val ^ 2 + (M.sub_rn zm zh).val ^ 2)))
    {v2 : Float64Val} (hv2 : v2 = M.mul_rn rfar (M.div_rn float64One (M.mul_rn float64Two rc)) ∨
        v2 = M.div_rn rfar (M.mul_rn float64Two rc)) :
    let rnear := M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))
    let nu := Rel.fmin (M.div_rn rfar (fmax rnear (_root_.lit M (1 / 10 ^ 30)))) v2
    let nux := rpbFar ρ1 z1 / max (rpbRn Rb.val ρ0 z0) (2 * rc.val)
    Wi nu nux 10 1 ∧ Sz nux 43 := by
  intro rnear nu nux0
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
  -- the inner radius, `mu`, `nu`
  obtain ⟨rnf, rn0, rnc⟩ : rnear.IsFin ∧ 0 ≤ rnear.val ∧
      |rnear.val - rpbRn Rb.val ρ0 z0| ≤ 35 / 10 ^ 12 + 20 * u * rpbRn Rb.val ρ0 z0 :=
    rnear_close M d.ρ0_nonneg d.ρ_half d.ρ1_le d.z0_nonneg d.z_half d.z1_le d.ρm_held d.ρh_held d.zm_held
      d.zh_held d.Rb_fin d.Rb_size hri
  set Rn := rpbRn Rb.val ρ0 z0 with hRn
  have Rn0 : 0 ≤ Rn := by
    rw [hRn]
    unfold rpbRn
    refine mul_nonneg ?_ (le_trans d.Rb_size.1 (le_max_left _ _))
    norm_num
  have ρ0le : ρ0 ≤ 60000 := by
    have h := d.ρ_half
    have h' := d.ρ1_le
    have e : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith only [h, h', e]
  have z0le : z0 ≤ 60000 := by
    have h := d.z_half
    have h' := d.z1_le
    have e : (0 : ℝ) < 1 / 10 ^ 12 := by positivity
    linarith only [h, h', e]
  have Rnle : Rn ≤ 10 ^ 30 := by
    rw [hRn]
    unfold rpbRn
    have r0le : Real.sqrt (ρ0 ^ 2 + z0 ^ 2) ≤ 100000 := by
      refine (Real.sqrt_le_left (by norm_num)).2 ?_
      have a := pow_le_pow_left₀ d.ρ0_nonneg ρ0le 2
      have b := pow_le_pow_left₀ d.z0_nonneg z0le 2
      nlinarith
    have m : max Rb.val (Real.sqrt (ρ0 ^ 2 + z0 ^ 2)) ≤ 10 ^ 30 :=
      max_le d.Rb_size.2 (r0le.trans (by norm_num))
    have m0 : 0 ≤ max Rb.val (Real.sqrt (ρ0 ^ 2 + z0 ^ 2)) := le_trans d.Rb_size.1 (le_max_left _ _)
    refine le_trans (mul_le_of_le_one_left m0 ?_) m
    exact sub_le_self _ (by positivity)
  set X := Rn + L0.val with hX
  have X10 : 10 ≤ X := by rw [hX]; linarith only [L1, Rn0]
  have X31 : X ≤ 10 ^ 31 := by
    have n : (10 : ℝ) ^ 30 + 10 ^ 10 ≤ 10 ^ 31 := by norm_num
    rw [hX]
    exact (add_le_add Rnle L2).trans n
  have Xs : Sz X 31 := Sz.one_le (le_trans (by norm_num) X10) X31
  have usharp := u_sharp
  have close : |rnear.val - Rn| ≤ (351 / 10 ^ 14) * X := by
    refine rnc.trans ?_
    have h1 : 20 * u * Rn ≤ 1 / 10 ^ 14 * X := by
      have h2 : 20 * u ≤ 1 / 10 ^ 14 := by
        refine (mul_le_mul_of_nonneg_left usharp (by norm_num : (0 : ℝ) ≤ 20)).trans ?_
        norm_num
      exact mul_le_mul h2 (by rw [hX]; linarith only [L1]) Rn0 (by positivity)
    have h3 : (35 : ℝ) / 10 ^ 12 ≤ 350 / 10 ^ 14 * X := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left X10 (by positivity))
      norm_num
    have e : (351 : ℝ) / 10 ^ 14 * X = 350 / 10 ^ 14 * X + 1 / 10 ^ 14 * X := by ring
    rw [e]
    exact add_le_add h3 h1
  have cl1 := (abs_le.1 close).1
  have cl2 := (abs_le.1 close).2
  have X0 : 0 ≤ X := le_trans (by norm_num) X10
  have two_rc : Wi (M.mul_rn float64Two rc) (2 * rc.val) 0 0 := by
    have fr : IsFloat64Unbounded (2 * rc.val) := by
      obtain ⟨x, hx, e⟩ := exists_finite_of_isFin d.rc_fin
      rw [e]
      exact double_float hx.1
    have om : |2 * rc.val| ≤ omegaMax := by
      rw [abs_of_nonneg (by linarith only [r1])]
      have n : (2 : ℝ) * 10 ^ 10 ≤ 10 ^ 100 := by norm_num
      exact le_trans (le_trans (by linarith only [r2]) n) ten_pow_100_le_omegaMax
    obtain ⟨f, v⟩ := lit_val M om
    have e : M.mul_rn float64Two rc = _root_.lit M (2 * rc.val) := by
      rw [mul_rn_finite M isFin_float64Two d.rc_fin, val_float64Two]
      rfl
    rw [e]
    exact Wi.exact f (by rw [v, rn_of_unbounded M fr]) (by linarith only [r1])
  have rc2s : Sz (2 * rc.val) 11 := Sz.mul s2 rcs
  have v2W : Wi v2 (rpbFar ρ1 z1 / (2 * rc.val)) 9 0 :=
    Wi.tdiv M F two_rc (Sz.div Fs rc2s) (by norm_num) rc2s (by norm_num) (by norm_num) (by norm_num) hv2
  set nux : ℝ := rpbFar ρ1 z1 / max Rn (2 * rc.val) with hnux
  have max20 : 20 ≤ max Rn (2 * rc.val) := le_trans (by linarith only [r1]) (le_max_right _ _)
  have maxs : Sz (max Rn (2 * rc.val)) 31 := by
    refine Sz.one_le (le_trans (by norm_num) max20) (max_le (Rnle.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) ?_)
    have n : (2 : ℝ) * 10 ^ 10 ≤ 10 ^ 31 := by norm_num
    exact le_trans (by linarith only [r2]) n
  have nuxs : Sz nux 43 := Sz.div Fs maxs
  have n30 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 30 := by
    refine le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ -100)) ?_
    norm_num
  have om30 : |(1 : ℝ) / 10 ^ 30| ≤ omegaMax := by
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    norm_num
  obtain ⟨f30, v30⟩ := lit_val M om30
  have e30 := rn_rel_err_pos M n30
  have e30l := (abs_le.1 e30).1
  have e30u := (abs_le.1 e30).2
  have u30 : u * (1 / 10 ^ 30) ≤ 1 / 10 ^ 40 := by
    refine (mul_le_mul_of_nonneg_right hu1 (by positivity)).trans ?_
    norm_num
  have l30 : (9 : ℝ) / 10 ^ 31 ≤ M.rn (1 / 10 ^ 30) := by
    have n : (9 : ℝ) / 10 ^ 31 ≤ 1 / 10 ^ 30 - 1 / 10 ^ 40 := by norm_num
    linarith only [e30l, u30, n]
  have h30 : M.rn (1 / 10 ^ 30) ≤ 1 := by
    have n : (1 : ℝ) / 10 ^ 30 + 1 / 10 ^ 40 ≤ 1 := by norm_num
    linarith only [e30u, u30, n]
  obtain ⟨denf, denv⟩ := fmax_fin rnf f30
  rw [v30] at denv
  set den := fmax rnear (_root_.lit M (1 / 10 ^ 30)) with hden
  have den0 : 0 < den.val := by
    rw [denv]
    exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) l30) (le_max_right _ _)
  have nuW : Wi nu nux 10 1 := by
    by_cases cas : 2 * rc.val ≤ Rn
    · have nueq : nux = rpbFar ρ1 z1 / Rn := by rw [hnux, max_eq_left cas]
      have Rn20 : 20 ≤ Rn := le_trans (by linarith only [r1]) cas
      have rW : Wi rnear Rn 0 1 := by
        have f : Fac 0 1 = phi := by unfold Fac; simp
        have ph : phi = 1 + 4 / 10 ^ 12 := rfl
        have XR : X ≤ 10 ^ 9 * Rn := by
          rw [hX]
          have : L0.val ≤ 10 ^ 10 := L2
          have n : Rn + 10 ^ 10 ≤ 10 ^ 9 * Rn := by
            have h : (10 : ℝ) ^ 10 ≤ (10 ^ 9 - 1) * Rn := by
              refine le_trans ?_ (mul_le_mul_of_nonneg_left Rn20 (by norm_num))
              norm_num
            have e : ((10 : ℝ) ^ 9 - 1) * Rn = 10 ^ 9 * Rn - Rn := by ring
            linarith only [h, e]
          linarith only [this, n]
        have close' : |rnear.val - Rn| ≤ (36 / 10 ^ 13) * Rn := by
          refine rnc.trans ?_
          have h1 : 20 * u * Rn ≤ 1 / 10 ^ 14 * Rn := by
            refine mul_le_mul_of_nonneg_right ?_ Rn0
            refine (mul_le_mul_of_nonneg_left usharp (by norm_num : (0 : ℝ) ≤ 20)).trans ?_
            norm_num
          have h3 : (35 : ℝ) / 10 ^ 12 ≤ 350 / 10 ^ 14 * Rn * 1 := by
            refine le_trans ?_ (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left Rn20 (by positivity)) zero_le_one)
            norm_num
          have e : (36 : ℝ) / 10 ^ 13 * Rn = 350 / 10 ^ 14 * Rn * 1 + 1 / 10 ^ 14 * Rn + 9 / 10 ^ 14 * Rn := by
            ring
          have p : (0 : ℝ) ≤ 9 / 10 ^ 14 * Rn := mul_nonneg (by positivity) Rn0
          linarith only [h1, h3, e, p]
        have c1 := (abs_le.1 close').1
        have c2 := (abs_le.1 close').2
        have Rp : 0 < Rn := lt_of_lt_of_le (by norm_num) Rn20
        refine ⟨rnf, Rp, ?_, ?_⟩
        · rw [f, ph]
          have low : (1 - 36 / 10 ^ 13) * Rn ≤ rnear.val := by
            rw [sub_mul, one_mul]
            linarith only [c1]
          have one : (1 : ℝ) ≤ (1 - 36 / 10 ^ 13) * (1 + 4 / 10 ^ 12) := by norm_num
          calc Rn = Rn * 1 := (mul_one _).symm
            _ ≤ Rn * ((1 - 36 / 10 ^ 13) * (1 + 4 / 10 ^ 12)) := mul_le_mul_of_nonneg_left one Rn0
            _ = ((1 - 36 / 10 ^ 13) * Rn) * (1 + 4 / 10 ^ 12) := by ring
            _ ≤ rnear.val * (1 + 4 / 10 ^ 12) := mul_le_mul_of_nonneg_right low (by positivity)
        · rw [f, ph]
          have high : rnear.val ≤ (1 + 36 / 10 ^ 13) * Rn := by
            rw [add_mul, one_mul]
            linarith only [c2]
          refine high.trans ?_
          rw [mul_comm Rn]
          refine mul_le_mul_of_nonneg_right ?_ Rn0
          norm_num
      have denr : den.val = rnear.val := by
        rw [denv]
        refine max_eq_left (h30.trans ?_)
        have h := rW.2.2.1
        have f : Fac 0 1 ≤ 2 := Fac_two (by norm_num) (by norm_num)
        have h' := h.trans (mul_le_mul_of_nonneg_left f rn0)
        linarith only [h', Rn20]
      have denW : Wi den Rn 0 1 := ⟨denf, rW.2.1, by rw [denr]; exact rW.2.2.1, by rw [denr]; exact rW.2.2.2⟩
      have Rns : Sz Rn 31 :=
        Sz.one_le (le_trans (by norm_num) Rn20) (Rnle.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      have v1W : Wi (M.div_rn rfar den) (rpbFar ρ1 z1 / Rn) 8 1 :=
        Wi.div M F denW (Sz.div Fs Rns) (by norm_num) (by norm_num) (by norm_num)
      rw [nueq]
      refine Wi.fmin_left (v1W.mono (by norm_num) le_rfl) v2W.fin ?_
      have le : rpbFar ρ1 z1 / Rn ≤ rpbFar ρ1 z1 / (2 * rc.val) :=
        div_le_div_of_nonneg_left Fs.pos.le (by linarith only [r1]) cas
      exact le.trans (v2W.2.2.1.trans (mul_le_mul_of_nonneg_left (Fac_mono (by norm_num) (by norm_num))
        v2W.val_pos.le))
    · have cas' : Rn ≤ 2 * rc.val := le_of_lt (not_le.1 cas)
      have nueq : nux = rpbFar ρ1 z1 / (2 * rc.val) := by rw [hnux, max_eq_right cas']
      rw [nueq]
      have rc0 : 0 < 2 * rc.val := by linarith only [r1]
      have denhi : den.val ≤ 2 * rc.val * phi := by
        have ph : phi = 1 + 4 / 10 ^ 12 := rfl
        rw [denv, ph]
        refine max_le ?_ (h30.trans ?_)
        · have h1 : rnear.val ≤ Rn + 35 / 10 ^ 12 + 20 * u * Rn := by
            have := (abs_le.1 rnc).2
            linarith only [this]
          have h2 : 20 * u * Rn ≤ 1 / 10 ^ 14 * (2 * rc.val) := by
            refine mul_le_mul ?_ cas' Rn0 (by positivity)
            refine (mul_le_mul_of_nonneg_left usharp (by norm_num : (0 : ℝ) ≤ 20)).trans ?_
            norm_num
          have h3 : (35 : ℝ) / 10 ^ 12 ≤ 2 / 10 ^ 12 * (2 * rc.val) := by
            have h : (20 : ℝ) ≤ 2 * rc.val := by linarith only [r1]
            refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
            norm_num
          have e : 2 * rc.val * (1 + 4 / 10 ^ 12)
              = 2 * rc.val + 1 / 10 ^ 14 * (2 * rc.val) + 2 / 10 ^ 12 * (2 * rc.val)
                + 199 / 10 ^ 14 * (2 * rc.val) := by ring
          have p : (0 : ℝ) ≤ 199 / 10 ^ 14 * (2 * rc.val) := mul_nonneg (by positivity) rc0.le
          linarith only [h1, h2, h3, e, p, cas']
        · have h : (1 : ℝ) ≤ 2 * rc.val := by linarith only [r1]
          exact one_le_mul_of_one_le_of_one_le h (by norm_num)
      -- the first candidate from below
      have rfar0 := F.val_pos
      have rflow : rpbFar ρ1 z1 ≤ rfar.val * 2 :=
        F.2.2.1.trans (mul_le_mul_of_nonneg_left (Fac_two (by norm_num) (by norm_num)) rfar0.le)
      have rfhigh : rfar.val ≤ rpbFar ρ1 z1 * 2 :=
        F.2.2.2.trans (mul_le_mul_of_nonneg_left (Fac_two (by norm_num) (by norm_num)) Fs.pos.le)
      have flow : (1 : ℝ) / 10 ^ 12 ≤ rpbFar ρ1 z1 := by
        have h := Fs.2.1
        rw [div_le_iff₀ (by positivity)]
        exact h
      set tq := rfar.val / den.val with htq
      have tqlow : rfar.val / (2 * rc.val * phi) ≤ tq :=
        div_le_div_of_nonneg_left rfar0.le den0 denhi
      have den_hi : den.val ≤ 10 ^ 11 := by
        refine denhi.trans ?_
        have ph : phi ≤ 2 := by
          have h : phi = 1 + 4 / 10 ^ 12 := rfl
          rw [h]
          norm_num
        have h := mul_le_mul (show 2 * rc.val ≤ 2 * 10 ^ 10 by linarith only [r2]) ph phi_pos.le (by positivity)
        refine h.trans ?_
        norm_num
      have tqn : (2 : ℝ) ^ (-1022 : ℤ) ≤ tq := by
        have h1 : (1 : ℝ) / 10 ^ 30 ≤ tq := by
          rw [htq, le_div_iff₀ den0]
          have h2 : 1 / 10 ^ 30 * den.val ≤ 1 / 10 ^ 30 * 10 ^ 11 :=
            mul_le_mul_of_nonneg_left den_hi (by positivity)
          have n : (1 : ℝ) / 10 ^ 30 * 10 ^ 11 ≤ 1 / 10 ^ 12 / 2 := by norm_num
          linarith only [h2, n, flow, rflow]
        exact n30.trans h1
      have tq0 : 0 ≤ tq := le_trans (zpow_nonneg zero_le_two _) tqn
      have tqom : |tq| ≤ omegaMax := by
        rw [abs_of_nonneg tq0]
        have h1 : tq ≤ 10 ^ 50 := by
          rw [htq, div_le_iff₀ den0]
          have low : (9 : ℝ) / 10 ^ 31 ≤ den.val := by
            rw [denv]
            exact l30.trans (le_max_right _ _)
          have h2 := mul_le_mul_of_nonneg_left low (show (0 : ℝ) ≤ 10 ^ 50 by positivity)
          have n : (10 : ℝ) ^ 12 * 2 ≤ 10 ^ 50 * (9 / 10 ^ 31) := by norm_num
          linarith only [h2, n, rfhigh, F5]
        exact h1.trans ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans ten_pow_100_le_omegaMax)
      obtain ⟨v1f, v1v⟩ := lit_val M tqom
      have v1e : M.div_rn rfar den = _root_.lit M tq := div_rn_finite M F.fin denf den0.ne'
      refine Wi.fmin_right (a := M.div_rn rfar den) (by rw [v1e]; exact v1f) ?_
        (v2W.mono (by norm_num) (by norm_num))
      rw [v1e, v1v]
      have low := rn_ge_of_normal M tqn
      have inv : tq ≤ M.rn tq * cu := by
        have one : (1 : ℝ) ≤ (1 - u) * cu := by
          have h : u * u ≤ u * (1 / 4) := mul_le_mul_of_nonneg_left (le_trans hu1 (by norm_num)) hu
          unfold cu
          linear_combination 2 * h + (1 / 2 : ℝ) * hu
        calc tq = tq * 1 := (mul_one _).symm
          _ ≤ tq * ((1 - u) * cu) := mul_le_mul_of_nonneg_left one tq0
          _ = ((1 - u) * tq) * cu := by ring
          _ ≤ M.rn tq * cu := mul_le_mul_of_nonneg_right low cu_pos.le
      have e1 : Fac 10 1 = cu * Fac 7 0 * phi * cu ^ 2 := by
        unfold Fac
        ring
      have c2 : (1 : ℝ) ≤ cu ^ 2 := one_le_pow₀ one_le_cu
      have h1 : rpbFar ρ1 z1 / (2 * rc.val) ≤ tq * Fac 7 0 * phi := by
        have h2 : rpbFar ρ1 z1 / (2 * rc.val) ≤ rfar.val * Fac 7 0 / (2 * rc.val) :=
          (div_le_div_iff_of_pos_right rc0).2 F.2.2.1
        refine h2.trans ?_
        have e : rfar.val * Fac 7 0 / (2 * rc.val) = (rfar.val / (2 * rc.val * phi)) * Fac 7 0 * phi := by
          have := phi_pos.ne'
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tqlow (Fac_pos _ _).le) phi_pos.le
      have v0 : 0 ≤ M.rn tq := rn_nonneg M tq0
      rw [e1]
      refine h1.trans ?_
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right inv (Fac_pos 7 0).le) phi_pos.le
      refine h3.trans ?_
      have e : M.rn tq * cu * Fac 7 0 * phi = M.rn tq * (cu * Fac 7 0 * phi) * 1 := by ring
      rw [e, show M.rn tq * (cu * Fac 7 0 * phi * cu ^ 2) = M.rn tq * (cu * Fac 7 0 * phi) * cu ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left c2 (mul_nonneg v0 (mul_nonneg (mul_nonneg cu_pos.le (Fac_pos _ _).le)
        phi_pos.le))
  exact ⟨nuW, nuxs⟩

/-- The logarithm. -/
lemma kappa_lg (M : ArithModel) {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar : Float64Val} (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    {t : Float64Val} (ht : t = M.mul_rn rfar (M.div_rn float64One rc) ∨ t = M.div_rn rfar rc)
    {lg : Float64Val} (hlg : lg ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.log (1 + t.val))) :
    let lgx := Real.log (1 + rpbFar ρ1 z1 / rc.val)
    Wi lg lgx 14 0 ∧ Sz lgx 40 := by
  intro lgx0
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
  -- the logarithm
  have tW : Wi t (rpbFar ρ1 z1 / rc.val) 9 0 :=
    Wi.tdiv M F rcW (Sz.div Fs rcs) (by norm_num) rcs (by norm_num) (by norm_num) (by norm_num) ht
  set lgx : ℝ := Real.log (1 + rpbFar ρ1 z1 / rc.val) with hlgx
  have y0 : 0 < rpbFar ρ1 z1 / rc.val := (Sz.div Fs rcs).pos
  have lgs : Sz lgx 40 := by
    have low : rpbFar ρ1 z1 / rc.val / (1 + rpbFar ρ1 z1 / rc.val) ≤ lgx := by
      have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + rpbFar ρ1 z1 / rc.val by linarith only [y0])
      have e : 1 - (1 + rpbFar ρ1 z1 / rc.val)⁻¹ = rpbFar ρ1 z1 / rc.val / (1 + rpbFar ρ1 z1 / rc.val) := by
        have : (1 : ℝ) + rpbFar ρ1 z1 / rc.val ≠ 0 := by positivity
        rw [eq_div_iff this, sub_mul, inv_mul_cancel₀ this]
        ring
      rwa [e] at h
    have high : lgx ≤ rpbFar ρ1 z1 / rc.val := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + rpbFar ρ1 z1 / rc.val by linarith only [y0])
      rwa [add_sub_cancel_left] at h
    have flow : (1 : ℝ) / 10 ^ 12 ≤ rpbFar ρ1 z1 := by
      have h := Fs.2.1
      rw [div_le_iff₀ (by positivity)]
      exact h
    have ylow : (1 : ℝ) / 10 ^ 22 ≤ rpbFar ρ1 z1 / rc.val := by
      rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) r1)]
      have h := mul_le_mul_of_nonneg_left r2 (show (0 : ℝ) ≤ 1 / 10 ^ 22 by positivity)
      have n : (1 : ℝ) / 10 ^ 22 * 10 ^ 10 = 1 / 10 ^ 12 := by norm_num
      linarith only [h, n, flow]
    have yhigh : rpbFar ρ1 z1 / rc.val ≤ 10 ^ 12 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) r1)]
      have h := mul_le_mul_of_nonneg_left r1 (show (0 : ℝ) ≤ 10 ^ 12 by positivity)
      have p : (0 : ℝ) ≤ 10 ^ 12 := by positivity
      linarith only [h, F5, p]
    have big : (10 : ℝ) ^ 12 ≤ 10 ^ 40 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    refine Sz.of_bounds (le_trans ?_ low) (high.trans (yhigh.trans big))
    rw [le_div_iff₀ (by linarith only [y0])]
    have h1 : 1 / 10 ^ 40 * (1 + rpbFar ρ1 z1 / rc.val) ≤ 1 / 10 ^ 40 * (1 + 10 ^ 12) :=
      mul_le_mul_of_nonneg_left (by linarith only [yhigh]) (by positivity)
    have n : (1 : ℝ) / 10 ^ 40 * (1 + 10 ^ 12) ≤ 1 / 10 ^ 22 := by norm_num
    exact h1.trans (n.trans ylow)
  have lgW : Wi lg lgx 14 0 := by
    have h1 := log_le tW.val_pos.le (Fac_one 9 0) y0.le tW.2.2.1
    have h2 := log_le y0.le (Fac_one 9 0) tW.val_pos.le tW.2.2.2
    exact Wi.lib trivial (k := 9) (j := 0) hlg h1 h2 lgs (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lgW, lgs⟩

/-- `tilt`, when no angle `0` stands beside a side of constant `rho`. -/
lemma tilt_ordinary (M : ArithModel) (kl kh : ℕ) {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar : Float64Val} (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    {tn1 : Float64Val} (htn1 : tn1 ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.tan θ1.val))
    {tn0 : Float64Val} (htn0 : tn0 ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.tan θ0.val))
    {a : Float64Val} (ha : a = M.mul_rn (if kl = 2 ∨ kh = 2 then tn1.abs else float64Zero)
          (M.div_rn float64One (_root_.lit M 4)) ∨
        a = M.div_rn (if kl = 2 ∨ kh = 2 then tn1.abs else float64Zero) (_root_.lit M 4))
    {b : Float64Val} (hb : b = M.mul_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero)
          (M.div_rn float64One (_root_.lit M 4)) ∨
        b = M.div_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero) (_root_.lit M 4))
    (ord : θ0.val ≠ 0 ∨ ¬(kl = 1 ∨ kh = 1)) :
    let tilt := M.add_rn (M.add_rn float64One a) b
    let T1 := rpbTilt kl kh θ0.val θ1.val
    Wi tilt T1 10 0 ∧ Sz T1 52 := by
  intro tilt T1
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
  -- the angles
  have θ00 : 0 ≤ θ0.val := by
    rcases d.θ0_size with h | h
    · exact h.ge
    · exact le_trans (by positivity) h
  have θ1low : (1 : ℝ) / 10 ^ 13 ≤ θ1.val := by
    have := d.θ_order
    linarith only [this, θ00]
  have θ1pos : 0 < θ1.val := lt_of_lt_of_le (by positivity) θ1low
  obtain ⟨tl1, tu1⟩ := tan_bounds θ1pos d.θ1_le
  have tan1s : Sz (Real.tan θ1.val) 17 := by
    refine Sz.of_bounds (le_trans ?_ (θ1low.trans tl1)) tu1
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have tan1p : 0 < Real.tan θ1.val := tan1s.pos
  -- the first side term
  set ax : ℝ := if kl = 2 ∨ kh = 2 then |Real.tan θ1.val| / 4 else 0 with hax
  set bx : ℝ := if kl = 1 ∨ kh = 1 then (1 / |Real.tan θ0.val|) / 4 else 0 with hbx
  have T1eq : T1 = 1 + ax + bx := rfl
  have zero4 : (_root_.lit M 4).val ≠ 0 := c4.val_pos.ne'
  have inv4 : (M.div_rn float64One (_root_.lit M 4)).IsFin :=
    (Wi.div M one0 c4 (n := 2) (by
      have h := Sz.div (Sz.one_le (y := 1) (k := 1) le_rfl (by norm_num)) s4
      exact h) (by norm_num) (by norm_num) (by norm_num)).fin
  have Aside : (kl = 2 ∨ kh = 2) → Wi a (Real.tan θ1.val / 4) 7 0 := by
    intro side
    rw [if_pos side] at ha
    have t1 : Wi tn1 (Real.tan θ1.val) 5 0 := by
      have e : Real.tan θ1.val = Real.tan θ1.val * Fac 0 0 := by unfold Fac; simp
      exact Wi.lib trivial (k := 0) (j := 0) htn1 e.le e.le tan1s (by norm_num) (by norm_num) (by norm_num)
    exact Wi.tdiv M t1.abs c4 (Sz.div tan1s s4) (by norm_num) s4 (by norm_num) (by norm_num) (by norm_num) ha
  have Aoff : ¬(kl = 2 ∨ kh = 2) → a.IsFin ∧ a.val = 0 := by
    intro side
    rw [if_neg side] at ha
    exact tdiv_zero M c4.fin zero4 inv4 ha
  have ax0 : 0 ≤ ax := by
    rw [hax]
    split_ifs
    · exact div_nonneg (abs_nonneg _) (by norm_num)
    · exact le_rfl
  have axle : ax ≤ 10 ^ 17 := by
    rw [hax]
    split_ifs
    · rw [abs_of_pos tan1p]
      linarith only [tu1, tan1p]
    · positivity
  have axs : (kl = 2 ∨ kh = 2) → ax = Real.tan θ1.val / 4 := by
    intro side
    rw [hax, if_pos side, abs_of_pos tan1p]
  have ax_off : ¬(kl = 2 ∨ kh = 2) → ax = 0 := by
    intro side
    rw [hax, if_neg side]
  have one18 : (1 : ℝ) + 10 ^ 17 ≤ 10 ^ 18 := by norm_num
  have S1 : Sz (1 + ax) 18 := Sz.one_le (by linarith only [ax0]) (le_trans (by linarith only [axle]) one18)
  have tilt1 : Wi (M.add_rn float64One a) (1 + ax) 8 0 := by
    by_cases side : kl = 2 ∨ kh = 2
    · have A := Aside side
      rw [← axs side] at A
      exact Wi.add M (one0.mono (by norm_num) le_rfl) A S1 (by norm_num) (by norm_num) (by norm_num)
    · have A := Aoff side
      have e : 1 + ax = 1 := by rw [ax_off side, _root_.add_zero]
      rw [e]
      have s1 : Sz (1 : ℝ) 1 := Sz.one_le le_rfl (by norm_num)
      exact (Wi.add_zero M one0 A s1 (by norm_num) (by norm_num) (by norm_num)).mono (by norm_num) le_rfl
  have bx0 : 0 ≤ bx := by
    rw [hbx]
    split_ifs
    · exact div_nonneg (div_nonneg zero_le_one (abs_nonneg _)) (by norm_num)
    · exact le_rfl
  have bW : (kl = 1 ∨ kh = 1) → Wi b bx 8 0 ∧ Sz bx 51 := by
    intro side
    have θpos : 1 / 10 ^ 50 ≤ θ0.val := by
      rcases d.θ0_size with h | h
      · rcases ord with o | o
        · exact (o h).elim
        · exact (o side).elim
      · exact h
    have θ0pos : 0 < θ0.val := lt_of_lt_of_le (by positivity) θpos
    have θ0le : θ0.val ≤ 884279719003555 / 2 ^ 49 := by
      have h := d.θ_order
      have h' := d.θ1_le
      have e : (0 : ℝ) ≤ 1 / 10 ^ 13 := by positivity
      linarith only [h, h', e]
    obtain ⟨tl0, tu0⟩ := tan_bounds θ0pos θ0le
    have tan0s : Sz (Real.tan θ0.val) 50 :=
      Sz.of_bounds (θpos.trans tl0) (tu0.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have t0 : Wi tn0 (Real.tan θ0.val) 5 0 := by
      have e : Real.tan θ0.val = Real.tan θ0.val * Fac 0 0 := by unfold Fac; simp
      exact Wi.lib trivial (k := 0) (j := 0) htn0 e.le e.le tan0s (by norm_num) (by norm_num) (by norm_num)
    have t0a := t0.abs
    have n300 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 300 := by
      rw [zpow_neg, ← one_div, show (1022 : ℤ) = ((1022 : ℕ) : ℤ) from rfl, zpow_natCast]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h : ((10 : ℝ) ^ 3) ^ 100 ≤ (2 ^ 10) ^ 100 :=
        pow_le_pow_left₀ (by positivity) (by norm_num) 100
      rw [← pow_mul, ← pow_mul] at h
      exact (show (10 : ℝ) ^ 300 = 10 ^ (3 * 100) from rfl).le.trans
        (h.trans (pow_le_pow_right₀ one_le_two (by norm_num)))
    have om300 : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    obtain ⟨f3, v3⟩ := lit_val M om300
    have small : (_root_.lit M (1 / 10 ^ 300)).val ≤ tn0.abs.val := by
      rw [v3]
      have h1 := rn_le_of_normal M n300
      have h2 : (1 + u) * (1 / 10 ^ 300) ≤ 1 / 10 ^ 299 := by
        have h : 1 + u ≤ 10 := by
          have : u ≤ 1 := le_trans hu1 (by norm_num)
          linarith only [this]
        refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
        rw [show (10 : ℝ) ^ 300 = 10 ^ 299 * 10 from pow_succ 10 299]
        exact le_of_eq (by field_simp)
      have h3 : (1 : ℝ) / 10 ^ 60 ≤ tn0.abs.val := by
        have h4 := t0a.2.2.1.trans (mul_le_mul_of_nonneg_left (Fac_two (by norm_num) (by norm_num))
          t0a.val_pos.le)
        have h5 : (1 : ℝ) / 10 ^ 50 ≤ Real.tan θ0.val := θpos.trans tl0
        have n : (1 : ℝ) / 10 ^ 60 * 2 ≤ 1 / 10 ^ 50 := by norm_num
        linarith only [h4, h5, n]
      have h6 : (1 : ℝ) / 10 ^ 299 ≤ 1 / 10 ^ 60 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact h1.trans (h2.trans (h6.trans h3))
    have maxv : fmax tn0.abs (_root_.lit M (1 / 10 ^ 300)) = tn0.abs ∨
        (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))).val = tn0.abs.val ∧
        (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))).IsFin := by
      obtain ⟨f, v⟩ := fmax_fin t0a.fin f3
      exact Or.inr ⟨by rw [v, max_eq_left small], f⟩
    have mW : Wi (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) (Real.tan θ0.val) 5 0 := by
      rcases maxv with h | ⟨h, f⟩
      · rw [h]
        exact t0a
      · exact ⟨f, t0a.2.1, by rw [h]; exact t0a.2.2.1, by rw [h]; exact t0a.2.2.2⟩
    have s1' : Sz (1 : ℝ) 1 := Sz.one_le le_rfl (by norm_num)
    have cot : Wi (M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300)))) (1 / Real.tan θ0.val) 6 0 :=
      Wi.div M one0 mW (Sz.div s1' tan0s) (by norm_num) (by norm_num) (by norm_num)
    rw [if_pos side] at hb
    have bW' : Wi b (1 / Real.tan θ0.val / 4) 8 0 :=
      Wi.tdiv M cot c4 (Sz.div (Sz.div s1' tan0s) s4) (by norm_num) s4 (by norm_num) (by norm_num)
        (by norm_num) hb
    have e : bx = 1 / Real.tan θ0.val / 4 := by
      rw [hbx, if_pos side, abs_of_pos tan0s.pos]
    rw [e]
    refine ⟨bW', Sz.of_bounds ?_ ?_⟩
    · rw [div_div]
      refine one_div_le_one_div_of_le (mul_pos tan0s.pos (by norm_num)) ?_
      exact (mul_le_mul_of_nonneg_right tu0 (by norm_num)).trans (by norm_num)
    · rw [div_div, div_le_iff₀ (mul_pos tan0s.pos (by norm_num))]
      have num : (1 : ℝ) ≤ 10 ^ 51 * (1 / 10 ^ 50 * 4) := by norm_num
      exact num.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (θpos.trans tl0) (by norm_num)) (by positivity))
  have T1pos : 1 ≤ T1 := by
    rw [T1eq]
    linarith only [ax0, bx0]
  have T1le : T1 ≤ 10 ^ 52 := by
    have bxle : bx ≤ 10 ^ 51 := by
      by_cases side : kl = 1 ∨ kh = 1
      · exact (bW side).2.2.2
      · rw [hbx, if_neg side]
        positivity
    have n : (1 : ℝ) + 10 ^ 17 + 10 ^ 51 ≤ 10 ^ 52 := by norm_num
    rw [T1eq]
    linarith only [axle, bxle, n]
  have T1s : Sz T1 52 := Sz.one_le T1pos T1le
  have tiltW : Wi tilt T1 10 0 := by
    by_cases side : kl = 1 ∨ kh = 1
    · have B := (bW side).1
      have h : Wi tilt ((1 + ax) + bx) 9 0 :=
        Wi.add M (tilt1.mono (by norm_num : 8 ≤ 8) le_rfl) B (by rw [← T1eq]; exact T1s) (by norm_num)
          (by norm_num) (by norm_num)
      rw [T1eq]
      exact h.mono (by norm_num) le_rfl
    · have B : b.IsFin ∧ b.val = 0 := by
        rw [if_neg side] at hb
        exact tdiv_zero M c4.fin zero4 inv4 hb
      have e : T1 = 1 + ax := by
        rw [T1eq, hbx, if_neg side, _root_.add_zero]
      have h : Wi tilt (1 + ax) 9 0 :=
        Wi.add_zero M tilt1 B (by rw [← e]; exact T1s) (by norm_num) (by norm_num) (by norm_num)
      rw [e]
      exact h.mono (by norm_num) le_rfl
  exact ⟨tiltW, T1s⟩

/-- The five terms added, when `tilt` is finite. `br` is `nu + 1 + log(1 + t)`, `hm` the smaller half side. -/
lemma kappa_terms (M : ArithModel) {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar : Float64Val} (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    {tilt mu br hm angular sums : Float64Val} {T1 mux y hx S : ℝ} (tiltW : Wi tilt T1 10 0) (T1s : Sz T1 52)
    (muW : Wi mu mux 16 2) (muxs : Sz mux 84) (brW : Wi br y 15 1) (brs : Sz y 45) (hmin : Wi hm hx 1 0)
    (hxs : Sz hx 12) (angW : Wi angular ((D_x : ℝ) * D_x * 16 * u / Xh) 5 0)
    (angs : Sz ((D_x : ℝ) * D_x * 16 * u / Xh) 54) (sumW : Wi sums (S * u) 1 0) (sums_s : Sz (S * u) 30) :
    let radial := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M D_t))
      (M.add_rn (_root_.lit M D_t) float64One)) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn mu (_root_.lit M (1 / 10)))) th
    let box := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M q))
      (M.add_rn (_root_.lit M q) float64One)) (_root_.lit M 66)) (_root_.lit M u)) rfar) hm
    let phases := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M W)) β.abs)
      (_root_.lit M 64)) (_root_.lit M u)) br
    let kappa := M.add_rn (M.add_rn (M.add_rn (M.add_rn radial angular) box) phases) sums
    let K := T1 * D_t * (D_t + 1) * 64 * u * (mux + 1 / 10) / Th + (D_x : ℝ) * D_x * 16 * u / Xh
        + T1 * q * (q + 1) * 66 * u * rpbFar ρ1 z1 / hx + T1 * W * β.val * 64 * u * y + S * u
    Wi kappa K 38 2 := by
  intro radial box phases kappa K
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
    exact Sz.one_le (by linarith only [h0]) (le_trans (by linarith only [h]) n)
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
  -- radial
  have Y : Sz (mux + 1 / 10) 85 := by
    have s10 : Sz (1 / 10 : ℝ) 84 := by
      refine Sz.of_bounds ?_ (le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
      exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
    exact Sz.add muxs s10
  have YW : Wi (M.add_rn mu (_root_.lit M (1 / 10))) (mux + 1 / 10) 17 2 := by
    have s10 : Sz (1 / 10 : ℝ) 1 := Sz.of_bounds (by norm_num) (by norm_num)
    have l := Wi.lit_self M s10 (by norm_num)
    exact Wi.add M muW (l.mono (by norm_num) (by norm_num)) Y (by norm_num) (by norm_num) (by norm_num)
  have r1s := Sz.mul T1s Dts
  have r2s := Sz.mul r1s Dts1
  have r3s := Sz.mul r2s s64
  have r4s := Sz.mul r3s Us
  have r5s := Sz.mul r4s Y
  have r6s := Sz.div r5s Ths
  have p1 := Wi.mul M tiltW DtW r1s (by norm_num) (by norm_num) (by norm_num)
  have p2 := Wi.mul M p1 DtW1 r2s (by norm_num) (by norm_num) (by norm_num)
  have p3 := Wi.mul M p2 c64 r3s (by norm_num) (by norm_num) (by norm_num)
  have p4 := Wi.mul M p3 UW r4s (by norm_num) (by norm_num) (by norm_num)
  have p5 := Wi.mul M p4 YW r5s (by norm_num) (by norm_num) (by norm_num)
  have radW : Wi radial (T1 * D_t * (D_t + 1) * 64 * u * (mux + 1 / 10) / Th) 34 2 :=
    Wi.div M p5 thW r6s (by norm_num) (by norm_num) (by norm_num)
  -- box
  have b1s := Sz.mul T1s qs
  have b2s := Sz.mul b1s qs1
  have b3s := Sz.mul b2s s66
  have b4s := Sz.mul b3s Us
  have b5s := Sz.mul b4s Fs
  have b6s := Sz.div b5s hxs
  have g1 := Wi.mul M tiltW qW b1s (by norm_num) (by norm_num) (by norm_num)
  have g2 := Wi.mul M g1 qW1 b2s (by norm_num) (by norm_num) (by norm_num)
  have g3 := Wi.mul M g2 c66 b3s (by norm_num) (by norm_num) (by norm_num)
  have g4 := Wi.mul M g3 UW b4s (by norm_num) (by norm_num) (by norm_num)
  have g5 := Wi.mul M g4 F b5s (by norm_num) (by norm_num) (by norm_num)
  have boxW : Wi box (T1 * q * (q + 1) * 66 * u * rpbFar ρ1 z1 / hx) 24 0 :=
    Wi.div M g5 hmin b6s (by norm_num) (by norm_num) (by norm_num)
  have radang := Sz.add (r6s.mono (by norm_num : _ ≤ 192)) (angs.mono (by norm_num : 54 ≤ 192))
  have raW : Wi (M.add_rn radial angular)
      (T1 * D_t * (D_t + 1) * 64 * u * (mux + 1 / 10) / Th + (D_x : ℝ) * D_x * 16 * u / Xh) 35 2 :=
    Wi.add M radW (angW.mono (by norm_num) (by norm_num)) radang (by norm_num) (by norm_num) (by norm_num)
  have rab := Sz.add radang (b6s.mono (by norm_num : _ ≤ 193))
  have rabW := Wi.add M raW (boxW.mono (by norm_num : 24 ≤ 35) (by norm_num : 0 ≤ 2)) rab (by norm_num)
    (by norm_num) (by norm_num)
  have kW : Wi kappa K 38 2 := by
    change Wi kappa (T1 * D_t * (D_t + 1) * 64 * u * (mux + 1 / 10) / Th + (D_x : ℝ) * D_x * 16 * u / Xh
      + T1 * q * (q + 1) * 66 * u * rpbFar ρ1 z1 / hx + T1 * W * β.val * 64 * u * y + S * u) 38 2
    rcases Nat.eq_zero_or_pos W with W0 | W1
    · have ph : phases.IsFin ∧ phases.val = 0 := by
        have z : ∀ {x y : Float64Val}, x.IsFin ∧ x.val = 0 → y.IsFin → (M.mul_rn x y).IsFin ∧
            (M.mul_rn x y).val = 0 := by
          intro x y hx hy
          rw [mul_rn_finite M hx.1 hy, hx.2, zero_mul]
          exact lit_zero M
        have w : (_root_.lit M (W : ℝ)).IsFin ∧ (_root_.lit M (W : ℝ)).val = 0 := by
          rw [W0, Nat.cast_zero]
          exact lit_zero M
        have m1 : (M.mul_rn tilt (_root_.lit M (W : ℝ))).IsFin ∧
            (M.mul_rn tilt (_root_.lit M (W : ℝ))).val = 0 := by
          rw [mul_rn_finite M tiltW.fin w.1, w.2, mul_zero]
          exact lit_zero M
        have βf : β.abs.IsFin := (Wi.abs βW).fin
        exact z (z (z (z m1 βf) c64.fin) UW.fin) brW.fin
      have e : T1 * W * β.val * 64 * u * y = 0 := by
        rw [W0, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [e, _root_.add_zero]
      have rabs : Sz (T1 * D_t * (D_t + 1) * 64 * u * (mux + 1 / 10) / Th + (D_x : ℝ) * D_x * 16 * u / Xh
          + T1 * q * (q + 1) * 66 * u * rpbFar ρ1 z1 / hx) 194 := rab.mono (by norm_num)
      have s4' := Wi.add_zero M rabW ph rabs (by norm_num) (by norm_num) (by norm_num)
      have all := Sz.add rabs (sums_s.mono (by norm_num : 30 ≤ 194))
      have h := Wi.add M s4' (sumW.mono (by norm_num : 1 ≤ 37) (by norm_num : 0 ≤ 2)) all (by norm_num)
        (by norm_num) (by norm_num)
      exact h
    · have Ws : Sz (W : ℝ) 12 := nat_size W1 d.W_le
      have WW : Wi (_root_.lit M (W : ℝ)) (W : ℝ) 0 0 := nat_exact M W1 (le_trans d.W_le (by norm_num))
      have h1s := Sz.mul T1s Ws
      have h2s := Sz.mul h1s βs
      have h3s := Sz.mul h2s s64
      have h4s := Sz.mul h3s Us
      have h5s := Sz.mul h4s brs
      have q1' := Wi.mul M tiltW WW h1s (by norm_num) (by norm_num) (by norm_num)
      have q2 := Wi.mul M q1' βW.abs h2s (by norm_num) (by norm_num) (by norm_num)
      have q3 := Wi.mul M q2 c64 h3s (by norm_num) (by norm_num) (by norm_num)
      have q4 := Wi.mul M q3 UW h4s (by norm_num) (by norm_num) (by norm_num)
      have phW : Wi phases (T1 * W * β.val * 64 * u * y) 30 1 :=
        Wi.mul M q4 brW h5s (by norm_num) (by norm_num) (by norm_num)
      have four := Sz.add (rab.mono (by norm_num : _ ≤ 194)) (h5s.mono (by norm_num : _ ≤ 194))
      have s4' := Wi.add M rabW (phW.mono (by norm_num : 30 ≤ 36) (by norm_num : 1 ≤ 2)) four (by norm_num)
        (by norm_num) (by norm_num)
      have all := Sz.add (four.mono (by norm_num : _ ≤ 195)) (sums_s.mono (by norm_num : 30 ≤ 195))
      exact Wi.add M s4' (sumW.mono (by norm_num : 1 ≤ 37) (by norm_num : 0 ≤ 2)) all (by norm_num)
        (by norm_num) (by norm_num)
  exact kW

end defect.projected
