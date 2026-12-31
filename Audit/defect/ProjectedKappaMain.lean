import Audit.defect.ProjectedKappaParts
import Audit.defect.ProjectedKappaRadial
import Audit.defect.ProjectedKappaBox
import Audit.defect.ProjectedKappaPhases

/-!
# `rounding_per_bound` of `defect/projected.py`: the formula put together

The values that come from the card (`hypot`, `tan`, `**2`, a division by a number, `log1p`) are given here by what is
known of them; the rest is written out as the program computes it. The theorem of the function is in `projected.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace defect.projected

open defect.projected.Rel

theorem kappa_core (M : ArithModel) (kl kh : ℕ)
    {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh) (q_le : q ≤ 10)
    {rfar tn1 tn0 a b ri sq v2 t lg : Float64Val}
    (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    (htn1 : tn1 ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.tan θ1.val))
    (htn0 : tn0 ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.tan θ0.val))
    (ha : a = M.mul_rn (if kl = 2 ∨ kh = 2 then tn1.abs else float64Zero)
          (M.div_rn float64One (_root_.lit M 4)) ∨
        a = M.div_rn (if kl = 2 ∨ kh = 2 then tn1.abs else float64Zero) (_root_.lit M 4))
    (hb : b = M.mul_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero)
          (M.div_rn float64One (_root_.lit M 4)) ∨
        b = M.div_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero) (_root_.lit M 4))
    (hri : ri ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.sub_rn ρm ρh).val ^ 2 + (M.sub_rn zm zh).val ^ 2)))
    (hsq : sq ∈ Lib.approx True (8 * u) (2 * etaMin)
      ((M.add_rn (M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))) L0).val ^ 2))
    (hv2 : v2 = M.mul_rn rfar (M.div_rn float64One (M.mul_rn float64Two rc)) ∨
        v2 = M.div_rn rfar (M.mul_rn float64Two rc))
    (ht : t = M.mul_rn rfar (M.div_rn float64One rc) ∨ t = M.div_rn rfar rc)
    (hlg : lg ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.log (1 + t.val))) :
    let tilt := M.add_rn (M.add_rn float64One a) b
    let rnear := M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))
    let mu := M.div_rn (M.mul_rn rfar L0) sq
    let nu := Rel.fmin (M.div_rn rfar (fmax rnear (_root_.lit M (1 / 10 ^ 30)))) v2
    let radial := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M D_t))
      (M.add_rn (_root_.lit M D_t) float64One)) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn mu (_root_.lit M (1 / 10)))) th
    let angular := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (_root_.lit M D_x) (_root_.lit M D_x))
      (_root_.lit M 16)) (_root_.lit M u)) xh
    let box := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M q))
      (M.add_rn (_root_.lit M q) float64One)) (_root_.lit M 66)) (_root_.lit M u)) rfar) (Rel.fmin ρh zh)
    let phases := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M W)) β.abs)
      (_root_.lit M 64)) (_root_.lit M u)) (M.add_rn (M.add_rn nu float64One) lg)
    let sums := M.mul_rn (M.mul_rn (M.add_rn (M.add_rn (M.mul_rn (_root_.lit M Nu) (_root_.lit M Nv))
      (M.mul_rn (_root_.lit M 4) (M.add_rn (M.mul_rn (_root_.lit M D_t) (_root_.lit M D_t))
        (M.mul_rn (_root_.lit M D_x) (_root_.lit M D_x))))) (_root_.lit M 400)) (_root_.lit M 4)) (_root_.lit M u)
    let kappa := M.add_rn (M.add_rn (M.add_rn (M.add_rn radial angular) box) phases) sums
    let T1 := rpbTilt kl kh θ0.val θ1.val
    let K := rpbKappa T1 ρ0 ρ1 z0 z1 Th Xh Rb.val L0.val rc.val β.val D_t D_x q W Nu Nv
    (rfar.IsFin ∧ |rfar.val - rpbFar ρ1 z1| ≤ 1 / 10 ^ 11 * rpbFar ρ1 z1) ∧
    (θ0.val ≠ 0 ∨ ¬(kl = 1 ∨ kh = 1) →
      (tilt.IsFin ∧ |tilt.val - T1| ≤ 1 / 10 ^ 11 * T1) ∧ Wi kappa K 38 2) ∧
    (θ0.val = 0 → (kl = 1 ∨ kh = 1) → Huge (10 ^ 280) tilt ∧ ∀ b' : Float64Val, b'.IsFin → 0 < b'.val →
      Huge (10 ^ 280) (M.add_rn (M.add_rn (M.add_rn (M.add_rn radial angular) box)
        (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M W)) b') (_root_.lit M 64))
          (_root_.lit M u)) (M.add_rn (M.add_rn nu float64One) lg))) sums)) := by
  intro tilt rnear mu nu radial angular box phases sums kappa T1 K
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
  obtain ⟨muW, muxs⟩ := kappa_mu M d q_le hfar hri hsq
  obtain ⟨nuW, nuxs⟩ := kappa_nu M d q_le hfar hri hv2
  obtain ⟨lgW, lgs⟩ := kappa_lg M d q_le hfar ht hlg
  obtain ⟨mux, hmux⟩ : ∃ x : ℝ, x = rpbFar ρ1 z1 * L0.val / (rpbRn Rb.val ρ0 z0 + L0.val) ^ 2 := ⟨_, rfl⟩
  obtain ⟨nux, hnux⟩ : ∃ x : ℝ, x = rpbFar ρ1 z1 / max (rpbRn Rb.val ρ0 z0) (2 * rc.val) := ⟨_, rfl⟩
  obtain ⟨lgx, hlgx⟩ : ∃ x : ℝ, x = Real.log (1 + rpbFar ρ1 z1 / rc.val) := ⟨_, rfl⟩
  rw [← hmux] at muW muxs
  rw [← hnux] at nuW nuxs
  rw [← hlgx] at lgW lgs
  have s1 : Sz (1 : ℝ) 43 := Sz.one_le le_rfl (one_le_pow₀ (by norm_num))
  have nu1s : Sz (nux + 1) 44 := Sz.add nuxs s1
  have nu1W : Wi (M.add_rn nu float64One) (nux + 1) 11 1 :=
    Wi.add M nuW (one0.mono (by norm_num) (by norm_num)) nu1s (by norm_num) (by norm_num) (by norm_num)
  have brs : Sz (nux + 1 + lgx) 45 := Sz.add nu1s (lgs.mono (by norm_num))
  have brW : Wi (M.add_rn (M.add_rn nu float64One) lg) (nux + 1 + lgx) 15 1 :=
    Wi.add M (nu1W.mono (by norm_num : 11 ≤ 14) le_rfl) (lgW.mono le_rfl (by norm_num)) brs (by norm_num)
      (by norm_num) (by norm_num)
  -- the parts which do not contain `T1`
  have angW : Wi angular ((D_x : ℝ) * D_x * 16 * u / Xh) 5 0 := by
    have p1 := Wi.mul M DxW DxW (Sz.mul Dxs Dxs) (by norm_num) (by norm_num) (by norm_num)
    have p2 := Wi.mul M p1 c16 (Sz.mul (Sz.mul Dxs Dxs) s16) (by norm_num) (by norm_num) (by norm_num)
    have p3 := Wi.mul M p2 UW (Sz.mul (Sz.mul (Sz.mul Dxs Dxs) s16) Us) (by norm_num) (by norm_num)
      (by norm_num)
    exact Wi.div M p3 xhW (Sz.div (Sz.mul (Sz.mul (Sz.mul Dxs Dxs) s16) Us) Xhs) (by norm_num) (by norm_num)
      (by norm_num)
  have angs : Sz ((D_x : ℝ) * D_x * 16 * u / Xh) 54 :=
    Sz.div (Sz.mul (Sz.mul (Sz.mul Dxs Dxs) s16) Us) Xhs
  set Sn : ℕ := (Nu * Nv + 4 * (D_t * D_t + D_x * D_x) + 400) * 4 with hSn
  have SnUp : Sn ≤ 10 ^ 14 := by
    have a1 : Nu * Nv ≤ 10 ^ 6 * 10 ^ 6 := Nat.mul_le_mul d.Nu_le d.Nv_le
    have a2 : D_t * D_t ≤ 1000 * 1000 := Nat.mul_le_mul Dt2 Dt2
    have a3 : D_x * D_x ≤ 1000 * 1000 := Nat.mul_le_mul Dx2 Dx2
    rw [hSn]
    omega
  have Sn1 : 1 ≤ Sn := by
    rw [hSn]
    omega
  have SnS : Sz (Sn : ℝ) 14 := nat_size Sn1 SnUp
  have sumW : Wi sums ((Sn : ℝ) * u) 1 0 := by
    have nu' := natLit M (n := Nu) (le_trans d.Nu_le (by norm_num))
    have nv' := natLit M (n := Nv) (le_trans d.Nv_le (by norm_num))
    have dt := natLit M (n := D_t) (le_trans Dt2 (by norm_num))
    have dx := natLit M (n := D_x) (le_trans Dx2 (by norm_num))
    have four : (_root_.lit M 4).IsFin ∧ (_root_.lit M 4).val = ((4 : ℕ) : ℝ) := by
      simpa using natLit M (n := 4) (by norm_num)
    have h400 : (_root_.lit M 400).IsFin ∧ (_root_.lit M 400).val = ((400 : ℕ) : ℝ) := by
      simpa using natLit M (n := 400) (by norm_num)
    have a1 : Nu * Nv ≤ 10 ^ 6 * 10 ^ 6 := Nat.mul_le_mul d.Nu_le d.Nv_le
    have a2 : D_t * D_t ≤ 1000 * 1000 := Nat.mul_le_mul Dt2 Dt2
    have a3 : D_x * D_x ≤ 1000 * 1000 := Nat.mul_le_mul Dx2 Dx2
    have b1 : Nu * Nv + 4 * (D_t * D_t + D_x * D_x) ≤ 10 ^ 6 * 10 ^ 6 + 4 * (1000 * 1000 + 1000 * 1000) :=
      Nat.add_le_add a1 (Nat.mul_le_mul_left 4 (Nat.add_le_add a2 a3))
    have b2 := Nat.add_le_add_right b1 400
    have p1 := mul_nat M nu' nv' (a1.trans (by norm_num))
    have p2 := mul_nat M dt dt (a2.trans (by norm_num))
    have p3 := mul_nat M dx dx (a3.trans (by norm_num))
    have p4 := add_nat M p2 p3 ((Nat.add_le_add a2 a3).trans (by norm_num))
    have p5 := mul_nat M (m := 4) four p4 ((Nat.mul_le_mul_left 4 (Nat.add_le_add a2 a3)).trans (by norm_num))
    have p6 := add_nat M p1 p5 (b1.trans (by norm_num))
    have p7 := add_nat M (n := 400) p6 h400 (b2.trans (by norm_num))
    have p8 := mul_nat M (n := 4) p7 four ((Nat.mul_le_mul_right 4 b2).trans (by norm_num))
    have pW : Wi (M.mul_rn (M.add_rn (M.add_rn (M.mul_rn (_root_.lit M Nu) (_root_.lit M Nv))
        (M.mul_rn (_root_.lit M 4) (M.add_rn (M.mul_rn (_root_.lit M D_t) (_root_.lit M D_t))
          (M.mul_rn (_root_.lit M D_x) (_root_.lit M D_x))))) (_root_.lit M 400)) (_root_.lit M 4)) (Sn : ℝ) 0 0 :=
      Wi.exact p8.1 p8.2 SnS.pos
    exact Wi.mul M pW UW (Sz.mul SnS Us) (by norm_num) (by norm_num) (by norm_num)
  have sums_s : Sz ((Sn : ℝ) * u) 30 := Sz.mul SnS Us
  -- the box
  have hmin : Wi (Rel.fmin ρh zh) (min ((ρ1 - ρ0) / 2) ((z1 - z0) / 2)) 1 0 := by
    have a : Wi ρh ((ρ1 - ρ0) / 2) 1 0 :=
      Wi.of_err d.ρh_held.1 d.ρh_held.2 (lt_of_lt_of_le (by positivity) d.ρ_half)
    have b : Wi zh ((z1 - z0) / 2) 1 0 :=
      Wi.of_err d.zh_held.1 d.zh_held.2 (lt_of_lt_of_le (by positivity) d.z_half)
    exact Wi.fmin a b
  set hx := min ((ρ1 - ρ0) / 2) ((z1 - z0) / 2) with hhx
  have hxs : Sz hx 12 := by
    have big : (60000 : ℝ) ≤ 10 ^ 12 := by norm_num
    refine Sz.of_bounds (le_min d.ρ_half d.z_half) ((min_le_left _ _).trans (le_trans ?_ big))
    have h1 := d.ρ1_le
    have h2 := d.ρ0_nonneg
    linarith only [h1, h2]
  have hx_le : hx ≤ 60000 := by
    rw [hhx]
    refine (min_le_left _ _).trans ?_
    have a := d.ρ1_le
    have b := d.ρ0_nonneg
    linarith only [a, b]
  refine ⟨⟨F.fin, F.close (by norm_num) (by norm_num)⟩, ?_, ?_⟩
  · intro ord
    obtain ⟨tiltW, T1s⟩ := tilt_ordinary M kl kh d q_le hfar htn1 htn0 ha hb ord
    have kW : Wi kappa K 38 2 := by
      have h := kappa_terms M d q_le hfar tiltW T1s muW muxs brW brs hmin hxs angW angs sumW sums_s
      have e : K = T1 * D_t * (D_t + 1) * 64 * u * (mux + 1 / 10) / Th + (D_x : ℝ) * D_x * 16 * u / Xh
          + T1 * q * (q + 1) * 66 * u * rpbFar ρ1 z1 / hx + T1 * W * β.val * 64 * u * (nux + 1 + lgx)
          + (Sn : ℝ) * u := by
        rw [hmux, hnux, hlgx, hhx, hSn]
        rfl
      rw [e]
      exact h
    exact ⟨⟨tiltW.fin, tiltW.close (by norm_num) (by norm_num)⟩, kW⟩
  · intro θz side
    obtain ⟨tf, H0⟩ := tilt_huge M kl kh d q_le hfar htn0 hb θz side tilt1 S1
    have h280 : (10 : ℝ) ^ 280 ≤ 10 ^ 299 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    refine ⟨H0.mono h280, ?_⟩
    have radH := radial_huge M d q_le hfar H0 muW muxs
    have boxH := box_huge M d q_le hfar H0 hmin hxs hx_le
    intro b' bf b0
    have nat0 : ∀ n : ℕ, n ≤ 10 ^ 15 → (_root_.lit M (n : ℝ)).IsFin ∧ 0 ≤ (_root_.lit M (n : ℝ)).val := by
      intro n hn
      obtain ⟨f, v⟩ := natLit M hn
      exact ⟨f, by rw [v]; exact Nat.cast_nonneg _⟩
    have wL := nat0 W (le_trans d.W_le (by norm_num))
    have phasesH := phases_nonneg M tf (le_trans (by positivity) (H0.2.2 tf)) wL.1 wL.2 bf b0 c64.fin c64.val_pos
      UW.fin UW.val_pos brW.fin brW.val_pos
    have angH : Huge 0 angular := Huge.of_fin angW.fin angW.val_pos.le
    have sumH : Huge 0 sums := Huge.of_fin sumW.fin sumW.val_pos.le
    exact sum_huge M radH angH boxH phasesH sumH

/-- `kappa_core` for every `beta > 0`. For `beta < 10^-50` the phase term has no relative bound. It lies between `0`
and its value at `beta = 10^-45`, where it is below `10^-20` of the box term; so `kappa` lies between the two sums
with these values. -/
theorem kappa_pos (M : ArithModel) (kl kh : ℕ)
    {θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β : Float64Val} {D_t D_x q W Nu Nv : ℕ} {ρ0 ρ1 z0 z1 Th Xh : ℝ}
    (d : RpbBase θ0 θ1 th xh ρm ρh zm zh Rb L0 rc D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh)
    (β_fin : β.IsFin) (β_pos : 0 < β.val) (β_le : β.val ≤ 10 ^ 10) (q_le : q ≤ 10)
    {rfar tn1 tn0 a b ri sq v2 t lg : Float64Val}
    (hfar : rfar ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.add_rn ρm ρh).val ^ 2 + (M.add_rn zm zh).val ^ 2)))
    (htn1 : tn1 ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.tan θ1.val))
    (htn0 : tn0 ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.tan θ0.val))
    (ha : a = M.mul_rn (if kl = 2 ∨ kh = 2 then tn1.abs else float64Zero)
          (M.div_rn float64One (_root_.lit M 4)) ∨
        a = M.div_rn (if kl = 2 ∨ kh = 2 then tn1.abs else float64Zero) (_root_.lit M 4))
    (hb : b = M.mul_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero)
          (M.div_rn float64One (_root_.lit M 4)) ∨
        b = M.div_rn (if kl = 1 ∨ kh = 1 then
            M.div_rn float64One (fmax tn0.abs (_root_.lit M (1 / 10 ^ 300))) else float64Zero) (_root_.lit M 4))
    (hri : ri ∈ Lib.approx True (8 * u) (2 * etaMin)
      (Real.sqrt ((M.sub_rn ρm ρh).val ^ 2 + (M.sub_rn zm zh).val ^ 2)))
    (hsq : sq ∈ Lib.approx True (8 * u) (2 * etaMin)
      ((M.add_rn (M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))) L0).val ^ 2))
    (hv2 : v2 = M.mul_rn rfar (M.div_rn float64One (M.mul_rn float64Two rc)) ∨
        v2 = M.div_rn rfar (M.mul_rn float64Two rc))
    (ht : t = M.mul_rn rfar (M.div_rn float64One rc) ∨ t = M.div_rn rfar rc)
    (hlg : lg ∈ Lib.approx True (8 * u) (2 * etaMin) (Real.log (1 + t.val))) :
    let tilt := M.add_rn (M.add_rn float64One a) b
    let rnear := M.mul_rn (fmax Rb ri) (M.sub_rn float64One (_root_.lit M (1 / 10 ^ 9)))
    let mu := M.div_rn (M.mul_rn rfar L0) sq
    let nu := Rel.fmin (M.div_rn rfar (fmax rnear (_root_.lit M (1 / 10 ^ 30)))) v2
    let radial := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M D_t))
      (M.add_rn (_root_.lit M D_t) float64One)) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn mu (_root_.lit M (1 / 10)))) th
    let angular := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (_root_.lit M D_x) (_root_.lit M D_x))
      (_root_.lit M 16)) (_root_.lit M u)) xh
    let box := M.div_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M q))
      (M.add_rn (_root_.lit M q) float64One)) (_root_.lit M 66)) (_root_.lit M u)) rfar) (Rel.fmin ρh zh)
    let phases := M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M W)) β.abs)
      (_root_.lit M 64)) (_root_.lit M u)) (M.add_rn (M.add_rn nu float64One) lg)
    let sums := M.mul_rn (M.mul_rn (M.add_rn (M.add_rn (M.mul_rn (_root_.lit M Nu) (_root_.lit M Nv))
      (M.mul_rn (_root_.lit M 4) (M.add_rn (M.mul_rn (_root_.lit M D_t) (_root_.lit M D_t))
        (M.mul_rn (_root_.lit M D_x) (_root_.lit M D_x))))) (_root_.lit M 400)) (_root_.lit M 4)) (_root_.lit M u)
    let kappa := M.add_rn (M.add_rn (M.add_rn (M.add_rn radial angular) box) phases) sums
    let T1 := rpbTilt kl kh θ0.val θ1.val
    let K := rpbKappa T1 ρ0 ρ1 z0 z1 Th Xh Rb.val L0.val rc.val β.val D_t D_x q W Nu Nv
    (rfar.IsFin ∧ |rfar.val - rpbFar ρ1 z1| ≤ 1 / 10 ^ 11 * rpbFar ρ1 z1) ∧
    (θ0.val ≠ 0 ∨ ¬(kl = 1 ∨ kh = 1) →
      (tilt.IsFin ∧ |tilt.val - T1| ≤ 1 / 10 ^ 11 * T1) ∧ (kappa.IsFin ∧ |kappa.val - K| ≤ 1 / 10 ^ 11 * K)) ∧
    (θ0.val = 0 → (kl = 1 ∨ kh = 1) → Huge (10 ^ 280) tilt ∧ Huge (10 ^ 280) kappa) := by
  intro tilt rnear mu nu radial angular box phases sums kappa T1 K
  have hu := u_nonneg
  obtain ⟨β0, hβ0⟩ : ∃ β0, β0 = _root_.lit M (1 / 10 ^ 45) := ⟨_, rfl⟩
  have B0 : β0.IsFin ∧ 1 / 10 ^ 46 ≤ β0.val ∧ β0.val ≤ 2 / 10 ^ 45 := by
    obtain ⟨f, lo, hi⟩ := lit_range M (t := 1 / 10 ^ 45) (a := 1 / 10 ^ 45) (b := 1 / 10 ^ 45)
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) le_rfl le_rfl
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)) |>.trans (one_le_pow₀ (by norm_num)))
    have um : u ≤ 1 / 2 := le_trans u_le (by norm_num)
    rw [← hβ0] at f lo hi
    refine ⟨f, le_trans ?_ lo, hi.trans ?_⟩
    · have h : (1 : ℝ) / 2 * (1 / 10 ^ 45) ≤ (1 - u) * (1 / 10 ^ 45) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact le_trans (by norm_num) h
    · have h : (1 + u) * (1 / 10 ^ 45) ≤ 2 * (1 / 10 ^ 45 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact h.trans (le_of_eq (by ring))
  have β0s : 1 / 10 ^ 50 ≤ β0.val ∧ β0.val ≤ 10 ^ 10 :=
    ⟨le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) B0.2.1,
      B0.2.2.trans (le_trans (by norm_num : (2 : ℝ) / 10 ^ 45 ≤ 1) (one_le_pow₀ (by norm_num)))⟩
  have d1 : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β0 D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh := ⟨d, B0.1, β0s⟩
  have h1 := kappa_core M kl kh d1 q_le hfar htn1 htn0 ha hb hri hsq hv2 ht hlg
  have babs : β.abs.IsFin ∧ β.abs.val = β.val := by
    refine ⟨(Wi.abs (Wi.exact β_fin rfl β_pos)).fin, ?_⟩
    rw [val_abs, abs_of_pos β_pos]
  refine ⟨h1.1, ?_, ?_⟩
  swap
  · intro θz side
    obtain ⟨Ht, Hk⟩ := h1.2.2 θz side
    exact ⟨Ht, Hk β.abs babs.1 (babs.2 ▸ β_pos)⟩
  intro ord
  by_cases big : 1 / 10 ^ 50 ≤ β.val
  · have d2 : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β D_t D_x q W Nu Nv ρ0 ρ1 z0 z1 Th Xh :=
      ⟨d, β_fin, big, β_le⟩
    have h2 := (kappa_core M kl kh d2 q_le hfar htn1 htn0 ha hb hri hsq hv2 ht hlg).2.1 ord
    exact ⟨h2.1, h2.2.fin, h2.2.close (by norm_num) (by norm_num)⟩
  have small : β.val ≤ β0.val :=
    ((not_le.1 big).le.trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))).trans B0.2.1
  have d0 : RpbData θ0 θ1 th xh ρm ρh zm zh Rb L0 rc β0 D_t D_x q 0 Nu Nv ρ0 ρ1 z0 z1 Th Xh :=
    ⟨{ d with W_le := Nat.zero_le _ }, B0.1, β0s⟩
  have h0 := kappa_core M kl kh d0 q_le hfar htn1 htn0 ha hb hri hsq hv2 ht hlg
  obtain ⟨t1, k1⟩ := h1.2.1 ord
  obtain ⟨_, k0⟩ := h0.2.1 ord
  refine ⟨t1, ?_⟩
  -- the computed phase term lies between `0` and the one with `β0`
  have b0abs : β0.abs.val = β0.val := by
    rw [val_abs, abs_of_nonneg (le_trans (by positivity) B0.2.1)]
  have T1a : 1 ≤ T1 := by
    have x : (0 : ℝ) ≤ if kl = 2 ∨ kh = 2 then |Real.tan θ1.val| / 4 else 0 := by
      split_ifs
      · positivity
      · exact le_rfl
    have y : (0 : ℝ) ≤ if kl = 1 ∨ kh = 1 then (1 / |Real.tan θ0.val|) / 4 else 0 := by
      split_ifs
      · positivity
      · exact le_rfl
    change 1 ≤ 1 + _ + _
    linarith only [x, y]
  have tilt0 : 0 ≤ tilt.val := by
    have h := (abs_le.1 t1.2).1
    have m : 1 / 10 ^ 11 * T1 ≤ 1 * T1 := mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [T1a])
    linarith only [h, m]
  have w0 := natLit M (n := W) (le_trans d.W_le (by norm_num))
  have z0' : (_root_.lit M ((0 : ℕ) : ℝ)).val = 0 := by
    rw [Nat.cast_zero]
    exact (lit_zero M).2
  have c64 := natLit M (n := 64) (by norm_num)
  have c64' : 0 ≤ (_root_.lit M 64).val := by
    have e : (_root_.lit M 64).val = 64 := by simpa using c64.2
    rw [e]
    norm_num
  have c64f : (_root_.lit M 64).IsFin := by simpa using c64.1
  have UW := U_exact M
  obtain ⟨lgW, _⟩ := kappa_lg M d1 q_le hfar ht hlg
  obtain ⟨nuW, _⟩ := kappa_nu M d1 q_le hfar hri hv2
  have br0 : (M.add_rn (M.add_rn nu float64One) lg).IsFin ∧ 0 ≤ (M.add_rn (M.add_rn nu float64One) lg).val := by
    have bf := (mul_rn_isFin_args M (add_rn_isFin_args M (add_rn_isFin_args M k1.fin).1).2).2
    have nf := (add_rn_isFin_args M bf).1
    refine ⟨bf, ?_⟩
    rw [add_rn_val M bf, add_rn_val M nf]
    refine rn_nonneg M (add_nonneg (rn_nonneg M (add_nonneg nuW.val_pos.le ?_)) lgW.val_pos.le)
    rw [val_float64One]
    exact zero_le_one
  obtain ⟨A, hA⟩ : ∃ A, A = M.add_rn (M.add_rn radial angular) box := ⟨_, rfl⟩
  have k1f : (M.add_rn (M.add_rn A (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M W))
      β0.abs) (_root_.lit M 64)) (_root_.lit M u)) (M.add_rn (M.add_rn nu float64One) lg))) sums).IsFin := by
    rw [hA]; exact k1.fin
  have k0f : (M.add_rn (M.add_rn A (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt
      (_root_.lit M ((0 : ℕ) : ℝ))) β0.abs) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn (M.add_rn nu float64One) lg))) sums).IsFin := by
    rw [hA]; exact k0.fin
  have i1 := (add_rn_isFin_args M k1f).1
  have i0 := (add_rn_isFin_args M k0f).1
  have P1 := (add_rn_isFin_args M i1).2
  have P0 := (add_rn_isFin_args M i0).2
  have s4 := (mul_rn_isFin_args M P1).1
  have s3 := (mul_rn_isFin_args M s4).1
  have s2 := (mul_rn_isFin_args M s3).1
  have y1f := (mul_rn_isFin_args M s2).1
  have y10 : 0 ≤ (M.mul_rn tilt (_root_.lit M W)).val := by
    rw [mul_rn_val M y1f]
    exact rn_nonneg M (mul_nonneg tilt0 (by rw [w0.2]; exact Nat.cast_nonneg _))
  have m2 := mul_le_mul_rn M (a := M.mul_rn tilt (_root_.lit M W)) (c := β.abs) s2 y1f babs.1 y10 le_rfl
    (babs.2 ▸ β_pos.le) (by rw [babs.2, b0abs]; exact small)
  have m3 := mul_le_mul_rn M s3 m2.1 c64f m2.2.1 m2.2.2 c64' le_rfl
  have m4 := mul_le_mul_rn M s4 m3.1 UW.fin m3.2.1 m3.2.2 UW.val_pos.le le_rfl
  have m5 := mul_le_mul_rn M P1 m4.1 br0.1 m4.2.1 m4.2.2 br0.2 le_rfl
  have zero : ∀ {x y : Float64Val}, (M.mul_rn x y).IsFin → x.val = 0 → (M.mul_rn x y).val = 0 := by
    intro x y f hx
    rw [mul_rn_val M f, hx, zero_mul, rn_zero]
  have q4 := (mul_rn_isFin_args M P0).1
  have q3 := (mul_rn_isFin_args M q4).1
  have q2 := (mul_rn_isFin_args M q3).1
  have q1f := (mul_rn_isFin_args M q2).1
  have P00 : (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M ((0 : ℕ) : ℝ))) β0.abs)
      (_root_.lit M 64)) (_root_.lit M u)) (M.add_rn (M.add_rn nu float64One) lg)).val = 0 := by
    refine zero P0 (zero q4 (zero q3 (zero q2 ?_)))
    rw [mul_rn_val M q1f, z0', mul_zero, rn_zero]
  have in2 := add_rn_between_right M (y := phases) i0 i1 m5.1 (P00.le.trans m5.2.1) m5.2.2
  have out2 := add_rn_between_left M (y := M.add_rn A phases) k0f k1f in2.1 in2.2.1 in2.2.2
  have ek : kappa = M.add_rn (M.add_rn A phases) sums := by rw [hA]
  rw [← ek] at out2
  obtain ⟨kf, lo, hi⟩ := out2
  have lo0 : (M.add_rn (M.add_rn A (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt
      (_root_.lit M ((0 : ℕ) : ℝ))) β0.abs) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn (M.add_rn nu float64One) lg))) sums).val ≤ kappa.val := lo
  refine ⟨kf, ?_⟩
  -- the exact numbers
  have k0w : Wi (M.add_rn (M.add_rn A (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt
      (_root_.lit M ((0 : ℕ) : ℝ))) β0.abs) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn (M.add_rn nu float64One) lg))) sums)
      (rpbKappa T1 ρ0 ρ1 z0 z1 Th Xh Rb.val L0.val rc.val β0.val D_t D_x q 0 Nu Nv) 38 2 := by
    rw [hA]; exact k0
  have k1w : Wi (M.add_rn (M.add_rn A (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn tilt (_root_.lit M W))
      β0.abs) (_root_.lit M 64)) (_root_.lit M u)) (M.add_rn (M.add_rn nu float64One) lg))) sums)
      (rpbKappa T1 ρ0 ρ1 z0 z1 Th Xh Rb.val L0.val rc.val β0.val D_t D_x q W Nu Nv) 38 2 := by
    rw [hA]; exact k1
  replace hi : kappa.val ≤ (M.add_rn (M.add_rn A (M.mul_rn (M.mul_rn (M.mul_rn (M.mul_rn
      (M.mul_rn tilt (_root_.lit M W)) β0.abs) (_root_.lit M 64)) (_root_.lit M u))
      (M.add_rn (M.add_rn nu float64One) lg))) sums).val := hi
  obtain ⟨y, hy⟩ : ∃ y, y = rpbFar ρ1 z1 / max (rpbRn Rb.val ρ0 z0) (2 * rc.val) + 1
      + Real.log (1 + rpbFar ρ1 z1 / rc.val) := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = rpbKappa T1 ρ0 ρ1 z0 z1 Th Xh Rb.val L0.val rc.val β0.val D_t D_x q 0 Nu Nv :=
    ⟨_, rfl⟩
  have split : ∀ c : ℝ, rpbKappa T1 ρ0 ρ1 z0 z1 Th Xh Rb.val L0.val rc.val c D_t D_x q W Nu Nv
      = rpbKappa T1 ρ0 ρ1 z0 z1 Th Xh Rb.val L0.val rc.val β0.val D_t D_x q 0 Nu Nv
        + T1 * W * c * 64 * u * y := by
    intro c
    rw [hy]
    unfold rpbKappa
    rw [Nat.cast_zero]
    ring
  rw [← hK0] at split k0w
  have eK : K = K0 + T1 * W * β.val * 64 * u * y := split _
  rw [split] at k1w
  -- sizes
  have Fs : Sz (rpbFar ρ1 z1) 12 := far_size d.ρ0_nonneg d.ρ_half d.ρ1_le d.z0_nonneg d.z_half d.z1_le
  have far0 := Fs.pos
  have far1 : rpbFar ρ1 z1 ≤ 10 ^ 12 := Fs.2.2
  have rc10 := d.rc_size.1
  have den : 1 ≤ max (rpbRn Rb.val ρ0 z0) (2 * rc.val) :=
    le_trans (by linarith only [rc10]) (le_max_right _ _)
  have ratio0 : 0 ≤ rpbFar ρ1 z1 / rc.val := div_nonneg far0.le (by linarith only [rc10])
  have lg0 : 0 ≤ Real.log (1 + rpbFar ρ1 z1 / rc.val) := Real.log_nonneg (by linarith only [ratio0])
  have lg1 : Real.log (1 + rpbFar ρ1 z1 / rc.val) ≤ 10 ^ 12 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + rpbFar ρ1 z1 / rc.val by linarith only [ratio0])
    have h2 : rpbFar ρ1 z1 / rc.val ≤ rpbFar ρ1 z1 := div_le_self far0.le (by linarith only [rc10])
    linarith only [h, h2, far1]
  have nu0 : 0 ≤ rpbFar ρ1 z1 / max (rpbRn Rb.val ρ0 z0) (2 * rc.val) :=
    div_nonneg far0.le (le_trans zero_le_one den)
  have nu1 : rpbFar ρ1 z1 / max (rpbRn Rb.val ρ0 z0) (2 * rc.val) ≤ 10 ^ 12 :=
    (div_le_self far0.le den).trans far1
  have y0 : 0 ≤ y := by rw [hy]; linarith only [nu0, lg0]
  have y1 : y ≤ 3 * 10 ^ 12 := by
    have h : (1 : ℝ) ≤ 10 ^ 12 := one_le_pow₀ (by norm_num)
    rw [hy]
    linarith only [nu1, lg1, h]
  have T10 : 0 ≤ T1 := le_trans zero_le_one T1a
  have W1 : (W : ℝ) ≤ 10 ^ 12 := by exact_mod_cast d.W_le
  have PB : ∀ c : ℝ, 0 ≤ c → c ≤ 2 / 10 ^ 45 →
      0 ≤ T1 * W * c * 64 * u * y ∧ T1 * W * c * 64 * u * y ≤ T1 * u * (4 / 10 ^ 19) := by
    intro c c0 c1
    refine ⟨by positivity, ?_⟩
    have h : (W : ℝ) * c * 64 * y ≤ 10 ^ 12 * (2 / 10 ^ 45) * 64 * (3 * 10 ^ 12) := by
      gcongr
    have h2 : (10 : ℝ) ^ 12 * (2 / 10 ^ 45) * 64 * (3 * 10 ^ 12) ≤ 4 / 10 ^ 19 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left (h.trans h2) (mul_nonneg T10 hu)
    refine le_trans (le_of_eq ?_) h3
    ring
  -- the box term alone is large enough
  have box0 : T1 * u * 264 ≤ K0 := by
    set hx := min ((ρ1 - ρ0) / 2) ((z1 - z0) / 2) with hhx
    have hx0 : 0 < hx := lt_of_lt_of_le (by positivity) (le_min d.ρ_half d.z_half)
    have far2 : 2 * hx ≤ rpbFar ρ1 z1 := by
      have a : hx ≤ (ρ1 - ρ0) / 2 := min_le_left _ _
      have b := d.ρ0_nonneg
      have c : ρ1 ≤ rpbFar ρ1 z1 := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      linarith only [a, b, c]
    have q1 : (1 : ℝ) ≤ q := by exact_mod_cast d.q_pos
    have Th0 : 0 < Th := lt_of_lt_of_le (by positivity) d.Th_size.1
    have Xh0 : 0 < Xh := lt_of_lt_of_le (by positivity) d.Xh_size.1
    have L00 : 0 ≤ L0.val := le_trans (by norm_num) d.L0_size.1
    have boxle : T1 * u * 264 ≤ T1 * q * (q + 1) * 66 * u * rpbFar ρ1 z1 / hx := by
      rw [le_div_iff₀ hx0]
      have qq : (2 : ℝ) ≤ q * (q + 1) := by
        have := mul_le_mul q1 (show (2 : ℝ) ≤ q + 1 by linarith only [q1]) (by norm_num) (by linarith only [q1])
        linarith only [this]
      have h : 2 * (2 * hx) ≤ q * (q + 1) * rpbFar ρ1 z1 :=
        mul_le_mul qq far2 (by positivity) (le_trans (by norm_num) qq)
      have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ T1 * u * 66 by positivity)
      calc T1 * u * 264 * hx = T1 * u * 66 * (2 * (2 * hx)) := by ring
        _ ≤ T1 * u * 66 * (q * (q + 1) * rpbFar ρ1 z1) := h2
        _ = T1 * q * (q + 1) * 66 * u * rpbFar ρ1 z1 := by ring
    rw [hK0]
    unfold rpbKappa
    rw [← hhx, Nat.cast_zero, mul_zero, zero_mul, zero_mul, zero_mul, zero_mul, _root_.add_zero]
    have r1 : 0 ≤ T1 * D_t * (D_t + 1) * 64 * u *
        (rpbFar ρ1 z1 * L0.val / (rpbRn Rb.val ρ0 z0 + L0.val) ^ 2 + 1 / 10) / Th := by
      have h : 0 ≤ rpbFar ρ1 z1 * L0.val / (rpbRn Rb.val ρ0 z0 + L0.val) ^ 2 :=
        div_nonneg (mul_nonneg far0.le L00) (sq_nonneg _)
      positivity
    have r2 : 0 ≤ (D_x : ℝ) * D_x * 16 * u / Xh := by positivity
    have r3 : 0 ≤ (((Nu * Nv + 4 * (D_t * D_t + D_x * D_x) + 400) * 4 : ℕ) : ℝ) * u :=
      mul_nonneg (Nat.cast_nonneg _) hu
    linarith only [boxle, r1, r2, r3]
  have K00 : 0 ≤ K0 := le_trans (by positivity) box0
  have tiny : ∀ c : ℝ, 0 ≤ c → c ≤ 2 / 10 ^ 45 →
      0 ≤ T1 * W * c * 64 * u * y ∧ T1 * W * c * 64 * u * y ≤ 1 / 10 ^ 20 * K0 := by
    intro c c0 c1
    obtain ⟨a, b⟩ := PB c c0 c1
    refine ⟨a, b.trans ?_⟩
    have h := mul_le_mul_of_nonneg_left box0 (show (0 : ℝ) ≤ 1 / 10 ^ 20 by positivity)
    refine le_trans ?_ h
    have h2 : (4 : ℝ) / 10 ^ 19 ≤ 1 / 10 ^ 20 * 264 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg T10 hu)
    refine h3.trans (le_of_eq ?_)
    ring
  have Pb := tiny β.val β_pos.le (small.trans B0.2.2)
  have P0' := tiny β0.val (le_trans (by positivity) B0.2.1) B0.2.2
  have f : Fac 38 2 ≤ 1 + 9 / 10 ^ 12 := by
    unfold Fac cu phi u
    norm_num
  have F0 := (Fac_pos 38 2).le
  have low : K0 ≤ kappa.val * Fac 38 2 := k0w.2.2.1.trans (mul_le_mul_of_nonneg_right lo0 F0)
  have high : kappa.val ≤ (K0 + T1 * W * β0.val * 64 * u * y) * Fac 38 2 := hi.trans k1w.2.2.2
  have k00 : 0 ≤ kappa.val := le_trans k0w.val_pos.le lo0
  have KK : K0 ≤ K := by rw [eK]; linarith only [Pb.1]
  have K10 : 0 ≤ K := K00.trans KK
  have up : kappa.val ≤ K * ((1 + 1 / 10 ^ 20) * (1 + 9 / 10 ^ 12)) := by
    have a : K0 + T1 * W * β0.val * 64 * u * y ≤ K * (1 + 1 / 10 ^ 20) := by
      linarith only [P0'.2, KK]
    rw [← mul_assoc]
    exact high.trans (mul_le_mul a f F0 (mul_nonneg K10 (by positivity)))
  have dn : K ≤ kappa.val * ((1 + 1 / 10 ^ 20) * (1 + 9 / 10 ^ 12)) := by
    have a : K ≤ K0 * (1 + 1 / 10 ^ 20) := by rw [eK]; linarith only [Pb.2]
    refine a.trans ?_
    have b : K0 ≤ kappa.val * (1 + 9 / 10 ^ 12) := low.trans (mul_le_mul_of_nonneg_left f k00)
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans (le_of_eq ?_)
    ring
  have c : ((1 : ℝ) + 1 / 10 ^ 20) * (1 + 9 / 10 ^ 12) ≤ 1 + 1 / 10 ^ 11 := by norm_num
  have up' := up.trans (mul_le_mul_of_nonneg_left c K10)
  have dn' := dn.trans (mul_le_mul_of_nonneg_left c k00)
  rw [abs_le]
  constructor
  · have h : kappa.val * (1 / 10 ^ 11) ≤ (K * (1 + 1 / 10 ^ 11)) * (1 / 10 ^ 11) :=
      mul_le_mul_of_nonneg_right up' (by positivity)
    have h2 : K * ((1 + 1 / 10 ^ 11) * (1 - 1 / 10 ^ 11)) ≤ K * 1 := mul_le_mul_of_nonneg_left (by norm_num) K10
    have h3 : K * (1 - 1 / 10 ^ 11) ≤ kappa.val := by
      have p := mul_le_mul_of_nonneg_right dn' (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 11 by norm_num)
      have p2 : kappa.val * ((1 + 1 / 10 ^ 11) * (1 - 1 / 10 ^ 11)) ≤ kappa.val * 1 :=
        mul_le_mul_of_nonneg_left (by norm_num) k00
      rw [mul_assoc] at p
      linarith only [p, p2]
    linarith only [h3]
  · linarith only [up']

end defect.projected
