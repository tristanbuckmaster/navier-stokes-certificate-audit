import Audit.defect.ProjectedKappaHuge

/-!
# `rounding_per_bound`, angle `0`: the radial term is huge

See `ProjectedKappaHuge.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected

open defect.projected.Rel

lemma radial_huge (M : ArithModel) {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar : Float64Val} (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    {tilt mu : Float64Val} {mux : ℝ} (H0 : Huge (10 ^ 299) tilt) (muW : Wi mu mux 16 2) (muxs : Sz mux 84) :
    let radial := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M D_t))
      (M.add_rn (_root_.lit M D_t) float64One)) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn mu (_root_.lit M (1 / 10)))) th
    Huge (10 ^ 281 / 4) radial := by
  intro radial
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
  have um : u ≤ 1 / 100 := le_trans hu1 (by norm_num)
  have half : (1 : ℝ) / 2 ≤ 1 - u := by gbig; linarith only [um]
  have step : ∀ {x y : Float64Val} {a b c : ℝ}, Huge a x → y.IsFin → b ≤ y.val → 0 < b → 0 ≤ a → 2 ≤ a * b →
      c ≤ a * b / 2 → Huge c (M.mul_rn x y) := fun hx hy hby hb ha h2 hc => huge_step M hx hy hby hb ha h2 hc
  have DtV : (1 : ℝ) ≤ (_root_.lit M (D_t : ℝ)).val := by
    rw [(natLit M (n := D_t) (le_trans Dt2 (by norm_num))).2]
    exact_mod_cast Dt1
  have DtV1 : (2 : ℝ) ≤ (M.add_rn (_root_.lit M (D_t : ℝ)) float64One).val := by
    have h : (M.add_rn (_root_.lit M (D_t : ℝ)) float64One).val = (D_t : ℝ) + 1 := by
      have a := natLit M (n := D_t) (le_trans Dt2 (by norm_num))
      have b : float64One.IsFin ∧ float64One.val = ((1 : ℕ) : ℝ) :=
        ⟨isFin_float64One, by rw [val_float64One, Nat.cast_one]⟩
      have c := add_nat M a b (le_trans (Nat.add_le_add_right Dt2 1) (by norm_num))
      rw [c.2]
      push_cast
      ring
    rw [h]
    have : (1 : ℝ) ≤ D_t := by exact_mod_cast Dt1
    gbig; linarith only [this]
  have v64 : (_root_.lit M 64).val = 64 := by
    have := natLit M (n := 64) (by norm_num)
    simpa using this.2
  have v66 : (_root_.lit M 66).val = 66 := by
    have := natLit M (n := 66) (by norm_num)
    simpa using this.2
  have vU : (_root_.lit M u).val = u := by
    have h1 := UW.2.2.1
    have h2 := UW.2.2.2
    have e : Fac 0 0 = 1 := by unfold Fac; simp
    rw [e, mul_one] at h1 h2
    exact le_antisymm h2 h1
  have u16 : (1 : ℝ) / 10 ^ 16 ≤ u := by
    rw [u_eq]
    norm_num
  have mu0 : 0 ≤ mu.val := muW.val_pos.le
  have Yv : (M.add_rn mu (_root_.lit M (1 / 10))).IsFin ∧
      (1 : ℝ) / 20 ≤ (M.add_rn mu (_root_.lit M (1 / 10))).val := by
    have s10 : Sz (1 / 10 : ℝ) 1 := Sz.of_bounds (by norm_num) (by norm_num)
    have l := Wi.lit_self M s10 (by norm_num)
    have Y' : Wi (M.add_rn mu (_root_.lit M (1 / 10))) (mux + 1 / 10) 17 2 := by
      have s84 : Sz (1 / 10 : ℝ) 84 := by
        refine Sz.of_bounds ?_ (le_trans (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)))
        exact one_div_le_one_div_of_le (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
      exact Wi.add M muW (l.mono (by norm_num) (by norm_num)) (Sz.add muxs s84) (by norm_num) (by norm_num)
        (by norm_num)
    refine ⟨Y'.fin, ?_⟩
    have h := Y'.2.2.1.trans (mul_le_mul_of_nonneg_left (Fac_two (by norm_num) (by norm_num)) Y'.val_pos.le)
    have m := muxs.pos.le
    gbig; linarith only [h, m]
  have radH : Huge (10 ^ 281 / 4) radial := by
    have p1 : Huge (10 ^ 299 / 2) (M.mul_rn tilt (_root_.lit M (D_t : ℝ))) := by
      refine step H0 DtW.fin DtV one_pos (by positivity) ?_ (by rw [mul_one])
      rw [mul_one]
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 299))
      norm_num
    have big2 : (10 : ℝ) ≤ 10 ^ 299 := by
      refine le_trans (by rw [pow_one]) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 299))
    have p2 : Huge (10 ^ 299 / 2) (M.mul_rn (M.mul_rn tilt (_root_.lit M (D_t : ℝ)))
        (M.add_rn (_root_.lit M (D_t : ℝ)) float64One)) :=
      step p1 DtW1.fin DtV1 two_pos (by positivity) (by gbig; linarith only [big2]) (by gbig; linarith only [big2])
    have p3 : Huge (10 ^ 299 * 16) (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M (D_t : ℝ)))
        (M.add_rn (_root_.lit M (D_t : ℝ)) float64One)) (_root_.lit M 64)) :=
      step p2 c64.fin v64.ge (by norm_num) (by positivity) (by gbig; linarith only [big2]) (by gbig; linarith only [big2])
    have big3 : (10 : ℝ) ^ 20 ≤ 10 ^ 299 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have e16 : (10 : ℝ) ^ 299 * 16 * (1 / 10 ^ 16) = 16 * 10 ^ 283 := by
      rw [show (10 : ℝ) ^ 299 = 10 ^ 283 * 10 ^ 16 from pow_add 10 283 16]
      field_simp
    have p4 : Huge (8 * 10 ^ 283) (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M (D_t : ℝ)))
        (M.add_rn (_root_.lit M (D_t : ℝ)) float64One)) (_root_.lit M 64)) (_root_.lit M u)) := by
      refine step p3 UW.fin (b := 1 / 10 ^ 16) (by rw [vU]; exact u16) (by positivity) (by positivity) ?_ ?_
      · rw [e16]
        have : (1 : ℝ) ≤ 10 ^ 283 := one_le_pow₀ (by norm_num)
        gbig; linarith only [this]
      · rw [e16]
        gbig; linarith only []
    have p5 : Huge (10 ^ 282) (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M (D_t : ℝ)))
        (M.add_rn (_root_.lit M (D_t : ℝ)) float64One)) (_root_.lit M 64)) (_root_.lit M u))
        (M.add_rn mu (_root_.lit M (1 / 10)))) := by
      have e : (8 : ℝ) * 10 ^ 283 * (1 / 20) = 4 * 10 ^ 282 := by
        rw [show (10 : ℝ) ^ 283 = 10 ^ 282 * 10 from pow_succ 10 282]
        ring
      have one : (1 : ℝ) ≤ 10 ^ 282 := one_le_pow₀ (by norm_num)
      have p0 : (0 : ℝ) ≤ 10 ^ 282 := by positivity
      refine step p4 Yv.1 Yv.2 (by norm_num) (by positivity) ?_ ?_
      · rw [e]
        gbig; linarith only [one]
      · rw [e]
        gbig; linarith only [p0]
    have thv : 0 < th.val ∧ th.val ≤ 20 := by
      refine ⟨thW.val_pos, ?_⟩
      have h := thW.2.2.2.trans (mul_le_mul_of_nonneg_left (Fac_two (by norm_num) (by norm_num)) Ths.pos.le)
      have h' := d.Th_size.2
      gbig; linarith only [h, h']
    have e282 : (10 : ℝ) ^ 282 / 20 = 10 ^ 281 / 2 := by
      rw [show (10 : ℝ) ^ 282 = 10 ^ 281 * 10 from pow_succ 10 281]
      ring
    have p0 : (0 : ℝ) ≤ 10 ^ 281 := by positivity
    have h := Huge.div M p5 thW.fin thv.1 thv.2 (by positivity)
      (le_trans small_one (by
        rw [e282]
        have : (10 : ℝ) ≤ 10 ^ 281 :=
          le_trans (by rw [pow_one]) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 281))
        gbig; linarith only [this]))
    refine h.mono ?_
    rw [e282]
    have := mul_le_mul_of_nonneg_right half (show (0 : ℝ) ≤ 10 ^ 281 / 2 by positivity)
    gbig; linarith only [this]
  exact radH

end defect.projected
