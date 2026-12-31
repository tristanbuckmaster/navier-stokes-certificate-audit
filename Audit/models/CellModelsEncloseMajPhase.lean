import Audit.models.CellModelsEncloseMajModel

/-!
# `models/cell_models.py`, `majorants` (lines 498-516): the phase factor, and the rounded entry as a whole
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

lemma one_plus_fourteen (M : ArithModel) : (one_plus M (1 / 10 ^ 14)).IsFin ∧
    1 + 88 * u ≤ (one_plus M (1 / 10 ^ 14)).val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have c := lit_dec M (x := 1 / 10 ^ 14) (ten_pow_ge (by norm_num)) (by norm_num)
  set w := (lit M (1 / 10 ^ 14)).val with hw
  have w0 : 0 ≤ w := le_trans (mul_nonneg one_sub_u_pos.le (by norm_num)) c.2.1
  have w1 : 90 * u ≤ w := by
    refine le_trans ?_ c.2.1
    unfold u; norm_num
  have w2 : w ≤ 1 / 1000 := by
    refine c.2.2.trans ?_
    unfold u; norm_num
  have sum : |float64One.val + (lit M (1 / 10 ^ 14)).val| ≤ 2 ^ (1000 : ℤ) := by
    rw [val_float64One, ← hw, abs_of_nonneg (by linarith)]
    refine le_trans (show 1 + w ≤ 2 ^ (1 : ℤ) by rw [zpow_one]; linarith) ?_
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have a := holds.fields.add_ok M isFin_float64One c.1 sum
  rw [val_float64One, ← hw, abs_of_nonneg (show (0 : ℝ) ≤ 1 + w by linarith)] at a
  have b := (abs_le.1 a.2).1
  have uw : u * (1 + w) ≤ u * (1001 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
  refine ⟨a.1, ?_⟩
  unfold one_plus
  linarith

/-- The roots of `2 a + 1`. -/
lemma sq_spec (M : ArithModel) {d : ℕ} (d100 : d ≤ 100) (a : Fin (d + 1)) :
    AtLeast (M.sqrt_rn (lit M ((2 * a.val + 1 : ℕ) : ℝ))) ((1 - u) * Real.sqrt (2 * a.val + 1)) := by
  have al : a.val ≤ 100 := by have := a.isLt; omega
  set k := 2 * a.val + 1 with hk
  have k201 : k ≤ 201 := by omega
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have kR : (k : ℝ) = 2 * a.val + 1 := by rw [hk]; push_cast; ring
  have big : (201 : ℝ) ≤ omegaMax :=
    le_trans (show (201 : ℝ) ≤ 2 ^ (8 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num))
  have l := lit_val M (x := (k : ℝ)) (by
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by exact_mod_cast k201) big)
  have ex : M.rn (k : ℝ) = k := by
    have h : IsFloat64Unbounded ((k : ℤ) : ℝ) := isFloat64Unbounded_int (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast k201) (show (201 : ℤ) ≤ 2 ^ 53 - 1 by norm_num))
    rw [Int.cast_natCast] at h
    exact rn_of_unbounded M h
  refine ⟨sqrt_nni M (lit_nni M (by linarith)), fun f => ?_⟩
  rw [sqrt_rn_val M f, l.2, ex, kR]
  refine rn_ge_of_normal M (normal_of_ge (le_trans (show (1 : ℝ) / 10 ^ 300 ≤ 1 from
    (ten_inv (Nat.zero_le 300)).trans (by norm_num)) ?_))
  rw [← kR, Real.le_sqrt (by norm_num) (by linarith)]
  simpa using k1

/-- The factor `exp(growth) (1 + 10^-14)` of line 505 is at least `exp` of the exact growth, with room. -/
lemma phase_factor (M : ArithModel) {g1 n10 F g : Float64Val} {W : ℝ} (g1nn : NonNegOrInf g1)
    (n10nn : NonNegOrInf n10) (n10f : n10.IsFin) (Fnn : NonNegOrInf F) (Fs2 : 1 + 88 * u ≤ F.val) (W0 : 0 ≤ W)
    (g1low : (1 - u) * W - eta ≤ g1.val) (g3f : (M.mul_rn (M.mul_rn g1 n10) F).IsFin) (gnn : NonNegOrInf g)
    (gb : |g.val - Real.exp (M.mul_rn (M.mul_rn g1 n10) F).val|
      ≤ 4 * u * Real.exp (M.mul_rn (M.mul_rn g1 n10) F).val + 2 ^ (-1000 : ℤ))
    (ff : (M.mul_rn g F).IsFin) : (1 + 65 * u) * Real.exp (W * n10.val) ≤ (M.mul_rn g F).val := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  set g2 := M.mul_rn g1 n10 with hg2
  set g3 := M.mul_rn g2 F with hg3
  have g2nn : NonNegOrInf g2 := nonNegOrInf_mul_rn M g1nn n10nn
  have g3nn : NonNegOrInf g3 := nonNegOrInf_mul_rn M g2nn Fnn
  have m3 := mul_low M g2nn Fnn g3f
  have m2 := mul_low M g1nn n10nn m3.1
  have n100 : 0 ≤ n10.val := m2.2.2.2.1
  set X := W * n10.val with hX
  have X0 : 0 ≤ X := mul_nonneg W0 n100
  -- the growth is not too small
  have eta0 := eta_nonneg
  have n10om : n10.val ≤ omegaMax :=
    le_trans (le_abs_self _) (abs_val_le_omegaMax n10f)
  have eom : eta * omegaMax ≤ 4 * u := by
    have h1 : omegaMax ≤ 2 ^ (1024 : ℤ) := by
      unfold omegaMax
      exact sub_le_self _ (zpow_nonneg zero_le_two _)
    have h3 : eta * 2 ^ (1024 : ℤ) = 2 ^ (-51 : ℤ) := by
      unfold eta etaMin
      rw [div_mul_eq_mul_div, ← zpow_add₀ (two_ne_zero)]
      norm_num
    have h4 : (2 : ℝ) ^ (-51 : ℤ) = 4 * u := by unfold u; norm_num
    have h5 := mul_le_mul_of_nonneg_left h1 eta0
    linarith
  have en : eta * n10.val ≤ 4 * u := (mul_le_mul_of_nonneg_left n10om eta0).trans eom
  have l2' : (1 - 2 * u) * X - eta * n10.val - eta ≤ g2.val := by
    have h1 := m2.2.2.2.2
    have h2 : ((1 - u) * W - eta) * n10.val ≤ g1.val * n10.val := mul_le_mul_of_nonneg_right g1low n100
    have h3 := mul_le_mul_of_nonneg_left h2 q0
    have h4 : (1 - u) * (eta * n10.val) ≤ 1 * (eta * n10.val) := mul_le_mul_of_nonneg_right q1 (mul_nonneg eta0 n100)
    have h5 : (1 - 2 * u) * X ≤ (1 - u) * (1 - u) * X := by
      refine mul_le_mul_of_nonneg_right ?_ X0
      rw [show (1 - u) * (1 - u) = 1 - 2 * u + u * u by ring]
      linarith [mul_nonneg hu hu]
    have e : (1 - u) * (((1 - u) * W - eta) * n10.val) = (1 - u) * (1 - u) * X - (1 - u) * (eta * n10.val) := by
      rw [hX]; ring
    linarith
  have g20 : 0 ≤ g2.val := m3.2.2.1
  have l3 : (1 + 83 * u) * X - 6 * u ≤ g3.val := by
    have h1 : (1 + 86 * u) * g2.val - eta ≤ g3.val := by
      refine le_trans ?_ m3.2.2.2.2
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Fs2 g20) q0
      have h3 : 1 + 86 * u ≤ (1 - u) * (1 + 88 * u) := by
        have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
        rw [show (1 - u) * (1 + 88 * u) = 1 + 87 * u - 88 * (u * u) by ring]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 g20
      have e : (1 - u) * (g2.val * (1 + 88 * u)) = (1 - u) * (1 + 88 * u) * g2.val := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left l2' (show (0 : ℝ) ≤ 1 + 86 * u by linarith)
    have h3 : 1 + 83 * u ≤ (1 + 86 * u) * (1 - 2 * u) := by
      have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + 86 * u) * (1 - 2 * u) = 1 + 84 * u - 172 * (u * u) by ring]; linarith
    have h4 := mul_le_mul_of_nonneg_right h3 X0
    have h5 : (1 + 86 * u) * (eta * n10.val + eta) + eta ≤ 6 * u := by
      have h6 : (1 + 86 * u) * (eta * n10.val + eta) ≤ (101 / 100) * (4 * u + eta) :=
        mul_le_mul (by unfold u; norm_num) (by linarith) (add_nonneg (mul_nonneg eta0 n100) eta0) (by norm_num)
      have h7 : 3 * eta ≤ u := by
        have : (3 : ℝ) * (1 / 10 ^ 320) ≤ u := by
          have k1 := ten_inv (show 100 ≤ 320 by norm_num)
          have k : (3 : ℝ) * (1 / 10 ^ 100) ≤ u := by unfold u; norm_num
          linarith
        linarith [eta_small]
      linarith
    have e : (1 + 86 * u) * ((1 - 2 * u) * X - eta * n10.val - eta)
        = (1 + 86 * u) * (1 - 2 * u) * X - (1 + 86 * u) * (eta * n10.val + eta) := by ring
    linarith
  have eX : Real.exp X ≤ (1 + 13 * u) * Real.exp g3.val := by
    have h1 : X ≤ g3.val + 6 * u := by
      have := mul_nonneg (show (0 : ℝ) ≤ 83 * u by linarith) X0
      have e : (1 + 83 * u) * X = X + 83 * u * X := by ring
      linarith
    have h2 : Real.exp (6 * u) ≤ 1 + 13 * u := by
      have h3 := Real.abs_exp_sub_one_le (x := 6 * u) (by
        rw [abs_of_nonneg (by linarith)]; linarith)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 6 * u by linarith)] at h3
      have := (abs_le.1 h3).2
      linarith
    refine (Real.exp_le_exp.2 h1).trans ?_
    rw [Real.exp_add, mul_comm (1 + 13 * u)]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have g30 : 0 ≤ g3.val := g3nn.2 g3f
  have eg1 : 1 ≤ Real.exp g3.val := Real.one_le_exp g30
  have gv : (1 - 5 * u) * Real.exp g3.val ≤ g.val := by
    have h1 := (abs_le.1 gb).1
    have h2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ u * 1 := by
      rw [mul_one]; unfold u
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left eg1 hu
    rw [show (1 - 5 * u) * Real.exp g3.val
      = Real.exp g3.val - 4 * u * Real.exp g3.val - u * Real.exp g3.val by ring]
    linarith
  have m4 := (mul_low M gnn Fnn ff).2.2.2.2
  refine le_trans ?_ m4
  set Eg := Real.exp g3.val with hEg
  have Eg0 : 0 ≤ Eg := (Real.exp_pos _).le
  have g0 : 0 ≤ g.val := le_trans (mul_nonneg (by linarith) Eg0) gv
  have h1 : (1 - 5 * u) * Eg * (1 + 88 * u) ≤ g.val * F.val := mul_le_mul gv Fs2 (by linarith) g0
  have h2 := mul_le_mul_of_nonneg_left h1 q0
  have h3 : 1 + 81 * u ≤ (1 - u) * ((1 - 5 * u) * (1 + 88 * u)) := by unfold u; norm_num
  have h4 := mul_le_mul_of_nonneg_right h3 Eg0
  have h5 : eta ≤ u * Eg := by
    have h6 : eta ≤ u * 1 := by
      rw [mul_one]
      have : (1 : ℝ) / 10 ^ 320 ≤ u :=
        (ten_inv (show 100 ≤ 320 by norm_num)).trans (by unfold u; norm_num)
      exact eta_small.trans this
    exact h6.trans (mul_le_mul_of_nonneg_left eg1 hu)
  have h7 : (1 + 65 * u) * (1 + 13 * u) ≤ 1 + 80 * u := by
    have : u * u ≤ u * (1 / 10000) := mul_le_mul_of_nonneg_left (by unfold u; norm_num) hu
    rw [show (1 + 65 * u) * (1 + 13 * u) = 1 + 78 * u + 845 * (u * u) by ring]; linarith
  have h8 := mul_le_mul_of_nonneg_left eX (show (0 : ℝ) ≤ 1 + 65 * u by linarith)
  have h9 := mul_le_mul_of_nonneg_right h7 Eg0
  rw [← mul_assoc] at h8
  have e1 : (1 - u) * ((1 - 5 * u) * (1 + 88 * u)) * Eg = (1 - u) * ((1 - 5 * u) * Eg * (1 + 88 * u)) := by ring
  have e2 : (1 + 81 * u) * Eg = (1 + 80 * u) * Eg + u * Eg := by ring
  linarith

lemma maj_phase_spec (M : ArithModel) {H d : ℕ} {flat : Fin 11 → Float64Val} {K : MajKept H d} {box : Cells.Box}
    {j : Fin K.m} {q : Fin 4} {M0 : Float64Val} {n : Fin 11 → ℝ} (nv : ∀ i, n i = (flat i).val)
    (f2 : (flat 2).IsFin) (f3 : (flat 3).IsFin) (f10 : (flat 10).IsFin)
    (h2 : 1 ≤ (flat 2).val) (h3 : 1 ≤ (flat 3).val) (h10 : 0 ≤ (flat 10).val)
    (wf : (K.wt (K.lab j)).IsFin) (bf : K.beta.IsFin) (sr : Side box.r1 box.r2) (sz : Side box.z1 box.z2)
    (d100 : d ≤ 100) (M0nn : NonNegOrInf M0) (M0v : M0.IsFin → M0.val = 0 ∨ 1 / 10 ^ 151 ≤ M0.val)
    {out : Float64Val} (hm : out ∈ maj_phase M flat K box j q M0) :
    NonNegOrInf out ∧ (out.IsFin → M0.IsFin ∧
      M0.val * Real.exp (|(K.wt (K.lab j)).val| * |K.beta.val| * n 10)
        + (1 - 10302 * u) * maj_model_exact n (box_area box) (fun c a b => kept (K.models q j c a b)) ≤ out.val ∧
      (maj_model_exact n (box_area box) (fun c a b => kept (K.models q j c a b)) = 0 ∨
        1 / 10 ^ 290 ≤ maj_model_exact n (box_area box) (fun c a b => kept (K.models q j c a b)))) := by
  simp only [maj_phase, Prog.mem_bind, Prog.mem_pure] at hm
  obtain ⟨g, hg, root, hroot, md, hmd, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  have q1 : 1 - u ≤ 1 := by linarith
  set F := one_plus M (1 / 10 ^ 14) with hF
  have Fs := one_plus_fourteen M
  rw [← hF] at Fs
  have Fnn : NonNegOrInf F := one_plus_nni M (by norm_num)
  set g1 := M.mul_rn (K.wt (K.lab j)).abs K.beta.abs with hg1
  set g2 := M.mul_rn g1 (flat 10) with hg2
  set g3 := M.mul_rn g2 F with hg3
  have n10nn : NonNegOrInf (flat 10) := nonNegOrInf_of_fin f10 h10
  have g1nn : NonNegOrInf g1 := nonNegOrInf_mul_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _)
  have g2nn : NonNegOrInf g2 := nonNegOrInf_mul_rn M g1nn n10nn
  have g3nn : NonNegOrInf g3 := nonNegOrInf_mul_rn M g2nn Fnn
  have six := lit_val M (x := 600) (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 600)]
    exact le_trans (show (600 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num)))
  -- the factor
  have le_fin : Float64Val.le g3 (lit M 600) → g3.IsFin ∧ clampHigh (lit M 600) g3 = g3 := by
    intro h
    obtain ⟨s, hs, es⟩ := exists_finite_of_isFin six.1
    have gf : g3.IsFin := by
      rw [es] at h
      cases e : g3 with
      | finite v hv => trivial
      | posInf => rw [e] at h; exact False.elim h
      | negInf => exact absurd e g3nn.1
      | nan => rw [e] at h; exact False.elim h
    refine ⟨gf, ?_⟩
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin gf
    unfold clampHigh
    rw [ev, es] at h ⊢
    exact if_neg (show ¬ (s < v) from not_lt.2 (show v ≤ s from h))
  set factor := (open Classical in
    if Float64Val.le g3 (lit M 600) then M.mul_rn g F else Float64Val.posInf) with hfac
  have factor_nn : NonNegOrInf factor := by
    rw [hfac]
    split_ifs with h
    · obtain ⟨gf, ea⟩ := le_fin h
      have gx := hg.1 (by rw [ea]; exact gf)
      exact nonNegOrInf_mul_rn M gx.1 Fnn
    · exact ⟨by simp, fun h => h.elim⟩
  set Mn := (open Classical in
    if M0.IsFin ∧ M0.val = 0 then float64Zero else M.mul_rn M0 factor) with hMn
  have Mn_nn : NonNegOrInf Mn := by
    rw [hMn]
    split_ifs
    · exact nonNegOrInf_zero
    · exact nonNegOrInf_mul_rn M M0nn factor_nn
  -- the model part
  have sq := fun a => sq_spec M d100 a
  have A := maj_area_spec M sr sz hroot
  have md_spec := maj_model_spec M (n := n) f2 f3 (nv 2) (nv 3) h2 h3 d100 (qsize_le q) A.1 A.2.1 A.2.2.1
    A.2.2.2.1 A.2.2.2.2 sq hmd
  refine ⟨nonNegOrInf_add_rn M Mn_nn md_spec.1, fun hf => ?_⟩
  have a := add_low M Mn_nn md_spec.1 hf
  obtain ⟨mlow, mnorm⟩ := md_spec.2 a.2.1
  set model := maj_model_exact n (box_area box) (fun c a b => kept (K.models q j c a b)) with hmodel
  have model0 : 0 ≤ model := by
    rcases mnorm with h | h
    · rw [h]
    · exact le_trans (by positivity) h
  set W := |(K.wt (K.lab j)).val| * |K.beta.val| with hW
  have W0 : 0 ≤ W := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  set X := W * n 10 with hX
  have n100 : 0 ≤ n 10 := by rw [nv]; exact h10
  have X0 : 0 ≤ X := mul_nonneg W0 n100
  -- the amplitude part
  have key : M0.IsFin ∧ (1 + 58 * u) * (M0.val * Real.exp X) ≤ Mn.val := by
    by_cases z : M0.IsFin ∧ M0.val = 0
    · have : Mn = float64Zero := by rw [hMn, if_pos z]
      refine ⟨z.1, ?_⟩
      rw [this, z.2, val_float64Zero]
      simp
    have em : Mn = M.mul_rn M0 factor := by rw [hMn, if_neg z]
    have mf : (M.mul_rn M0 factor).IsFin := by rw [← em]; exact a.1
    have args := mul_rn_isFin_args M mf
    have M151 : 1 / 10 ^ 151 ≤ M0.val := (M0v args.1).resolve_left fun h => z ⟨args.1, h⟩
    have M00 : 0 ≤ M0.val := le_trans (by positivity) M151
    refine ⟨args.1, ?_⟩
    have hle : Float64Val.le g3 (lit M 600) := by
      by_contra h
      have : factor = .posInf := by rw [hfac, if_neg h]
      rw [this] at args
      exact args.2
    have fe : factor = M.mul_rn g F := by rw [hfac, if_pos hle]
    have ff : (M.mul_rn g F).IsFin := by rw [← fe]; exact args.2
    have fargs := mul_rn_isFin_args M ff
    obtain ⟨g3f, ea⟩ := le_fin hle
    have gx := hg.1 (by rw [ea]; exact g3f)
    rw [ea] at gx
    have m3 := mul_low M g2nn Fnn g3f
    have m2 := mul_low M g1nn n10nn m3.1
    have m1 := mul_low M (nonNegOrInf_abs _) (nonNegOrInf_abs _) m2.1
    rw [val_abs, val_abs, ← hW] at m1
    have facv : (1 + 65 * u) * Real.exp X ≤ factor.val := by
      rw [fe, hX, nv]
      exact phase_factor M g1nn n10nn f10 Fnn Fs.2 W0 m1.2.2.2.2 g3f gx.1 (gx.2 fargs.1) ff
    have m5 := (mul_low M M0nn factor_nn mf).2.2.2.2
    rw [em]
    refine le_trans ?_ m5
    set eX' := Real.exp X with heX
    have ex1 : 1 ≤ eX' := Real.one_le_exp X0
    have f1' : 1 ≤ factor.val := by
      refine le_trans ?_ facv
      have := mul_le_mul (show (1 : ℝ) ≤ 1 + 65 * u by linarith) ex1 zero_le_one (by linarith)
      simpa using this
    have Mf : 1 / 10 ^ 151 ≤ M0.val * factor.val := by
      have := mul_le_mul M151 f1' zero_le_one M00
      simpa using this
    have h1 : eta ≤ u * (M0.val * factor.val) := by
      have h2 : eta ≤ u * (1 / 10 ^ 151) := by
        have : (1 : ℝ) / 10 ^ 320 ≤ u * (1 / 10 ^ 151) :=
          (ten_inv (show 200 ≤ 320 by norm_num)).trans (by unfold u; norm_num)
        exact eta_small.trans this
      exact h2.trans (mul_le_mul_of_nonneg_left Mf hu)
    have h3 := mul_le_mul_of_nonneg_left facv M00
    have h4 : 1 + 58 * u ≤ (1 - 2 * u) * (1 + 65 * u) := by
      have : u * u ≤ u * (1 / 10000) := mul_le_mul_of_nonneg_left (by unfold u; norm_num) hu
      rw [show (1 - 2 * u) * (1 + 65 * u) = 1 + 63 * u - 130 * (u * u) by ring]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg M00 (le_trans zero_le_one ex1))
    have h6 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 - 2 * u by linarith)
    have e1 : (1 - u) * (M0.val * factor.val) - eta
        = (1 - 2 * u) * (M0.val * factor.val) + (u * (M0.val * factor.val) - eta) := by ring
    have e2 : (1 - 2 * u) * (1 + 65 * u) * (M0.val * eX') = (1 - 2 * u) * (M0.val * ((1 + 65 * u) * eX')) := by ring
    linarith
  refine ⟨key.1, ?_, mnorm⟩
  have M00 : 0 ≤ M0.val := M0nn.2 key.1
  have h1 := mul_le_mul_of_nonneg_left (add_le_add key.2 mlow) q0
  refine le_trans ?_ (h1.trans a.2.2.2.2)
  have A0 : 0 ≤ M0.val * Real.exp X := mul_nonneg M00 (Real.exp_pos _).le
  have c1 : 1 ≤ (1 - u) * (1 + 58 * u) := by
    have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
    rw [show (1 - u) * (1 + 58 * u) = 1 + 57 * u - 58 * (u * u) by ring]; linarith
  have k1 := le_mul_of_one_le_left A0 c1
  have c2 : 1 - 10302 * u ≤ (1 - u) * (1 - 10300 * u) := by
    rw [show (1 - u) * (1 - 10300 * u) = 1 - 10301 * u + 10300 * (u * u) by ring]
    linarith [mul_nonneg hu hu]
  have k2 := mul_le_mul_of_nonneg_right c2 model0
  have e : (1 - u) * ((1 + 58 * u) * (M0.val * Real.exp X) + (1 - 10300 * u) * model)
      = (1 - u) * (1 + 58 * u) * (M0.val * Real.exp X) + (1 - u) * (1 - 10300 * u) * model := by ring
  linarith

/-! ### The whole entry -/

theorem majorants.rounding_proof : majorants.rounding := by
  intro M H d starts N cell K box h q hN hcell d100 inj sr sz wf bf pt ps pd nq hex out hm
  simp only [majorants_entry, Prog.mem_bind, Prog.mem_pure] at hm
  obtain ⟨lt, hlt, ls, hls, lq, hlq, lsi, hlsi, ldi, hldi, lti, hlti, M0, hM0, M1, hM1, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have q0 : 0 ≤ 1 - u := one_sub_u_pos.le
  by_cases af : all_fin N
  swap
  · rw [if_neg af]
    exact ⟨Or.inr ⟨by simp, fun h => h.elim⟩, fun _ => rfl, fun h => h.elim⟩
  rw [if_pos af]
  set f10 := one_plus M (1 / 10 ^ 10) with hf10
  have F := one_plus_ten M
  rw [← hf10] at F
  have f10nn : NonNegOrInf f10 := one_plus_nni M (by norm_num)
  -- the numbers
  have flat_eq : (fun i => open Classical in if all_fin N then N i else float64One) = N := by
    funext i; exact if_pos af
  simp only [flat_eq] at hlt hls hlq hlsi hldi hlti hM0 hM1
  simp only [if_pos af] at hlt hls hlq hlsi hldi hlti
  set n : Fin 11 → ℝ := fun i => (N i).val with hn
  have nn : ∀ i, 0 ≤ n i := fun i => (hN.1 i).2 (af i)
  obtain ⟨big1, big2, n100⟩ := hN.2 af
  have one1 : ∀ i : Fin 11, i.val < 4 → 1 ≤ (N i).val := big1
  have om : ∀ i, (N i).val ≤ omegaMax := fun i => le_trans (le_abs_self _) (abs_val_le_omegaMax (af i))
  have tiny : ∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → i ≠ 7 → 1 / 10 ^ 300 ≤ (N i).val :=
    fun i a b c => big2 i a b fun h => c h.2
  have logv : ∀ (x r : Float64Val), x.IsFin → 1 / 10 ^ 301 ≤ x.val → x.val ≤ omegaMax → r ∈ torch_log x →
      r.IsFin ∧ |r.val - Real.log x.val| ≤ 4 * u * |Real.log x.val| ∧ 1 / 10 ^ 301 ≤ x.val ∧ x.val ≤ omegaMax := by
    intro x r xf lo hi hr
    have k := hr.1 xf (lt_of_lt_of_le (by positivity) lo)
    exact ⟨k.1, k.2, lo, hi⟩
  have base : ∀ i : Fin 11, 4 ≤ i.val → i.val < 10 → i ≠ 7 → ∀ r, r ∈ torch_log (N i) →
      r.IsFin ∧ |r.val - Real.log (N i).val| ≤ 4 * u * |Real.log (N i).val| ∧ 1 / 10 ^ 301 ≤ (N i).val ∧
        (N i).val ≤ omegaMax := by
    intro i a b c r hr
    exact logv _ _ (af i) (le_trans (ten_inv (show 300 ≤ 301 by norm_num)) (tiny i a b c)) (om i) hr
  -- the clamp of line 467
  have c300 : (lit M (1 / 10 ^ 300)).IsFin ∧ (1 - u) * (1 / 10 ^ 300) ≤ (lit M (1 / 10 ^ 300)).val := by
    have le1 : (1 : ℝ) / 10 ^ 300 ≤ 1 := (ten_inv (Nat.zero_le 300)).trans (by norm_num)
    have ax : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      exact le1.trans (le_trans (show (1 : ℝ) ≤ 2 ^ (1 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num)))
    have l := lit_val M ax
    refine ⟨l.1, ?_⟩
    rw [l.2]
    exact rn_ge_of_normal M (normal_of_ge le_rfl)
  set L300 := lit M (1 / 10 ^ 300) with hL300
  have L0 : 0 ≤ L300.val := le_trans (mul_nonneg q0 (by positivity)) c300.2
  have L301 : 1 / 10 ^ 301 ≤ L300.val := by
    refine le_trans ?_ c300.2
    have h1 : (1 : ℝ) / 10 ^ 301 ≤ (1 - 1 / 10 ^ 15) * (1 / 10 ^ 300) := by
      have e : (1 : ℝ) / 10 ^ 301 = (1 / 10) * (1 / 10 ^ 300) := by
        show (1 : ℝ) / 10 ^ (300 + 1) = (1 / 10) * (1 / 10 ^ 300)
        rw [pow_succ', one_div_mul_one_div]
        try rfl
      rw [e]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have v7 : (clampLow L300 (N 7)).IsFin ∧ 1 / 10 ^ 301 ≤ (clampLow L300 (N 7)).val ∧
      (N 7).val ≤ (clampLow L300 (N 7)).val ∧ (clampLow L300 (N 7)).val ≤ omegaMax := by
    have cl := clampLow_spec c300.1 L0 (hN.1 7)
    have f : (clampLow L300 (N 7)).IsFin := by
      unfold clampLow; split_ifs
      · exact c300.1
      · exact af 7
    obtain ⟨-, k1, k2⟩ := cl.2 f
    exact ⟨f, L301.trans k2, k1, le_trans (le_abs_self _) (abs_val_le_omegaMax f)⟩
  set v := clampLow L300 (N 7) with hv
  set b : Fin 6 → ℝ := ![(N 4).val, (N 5).val, (N 6).val, (N 8).val, (N 9).val, v.val] with hb
  set L : Fin 6 → Float64Val := ![lt, ls, lq, lsi, ldi, lti] with hL
  have logs : LogsOk L b := by
    intro j
    fin_cases j
    · exact base 4 (by decide) (by decide) (by decide) lt hlt
    · exact base 5 (by decide) (by decide) (by decide) ls hls
    · exact base 6 (by decide) (by decide) (by decide) lq hlq
    · exact base 8 (by decide) (by decide) (by decide) lsi hlsi
    · exact base 9 (by decide) (by decide) (by decide) ldi hldi
    · exact logv v lti v7.1 v7.2.1 v7.2.2.2 hlti
  -- the amplitude
  have amp := maj_amp_spec M (flat := N) (L := L) (b := b) (cell := cell) (h := h) (q := q) (pt := pt) (ps := ps)
    (pd := pd) (nq := nq) (n := n) (fun _ => rfl) (fun i _ => nn i) (af 0) (af 1) (one1 0 (by decide))
    (one1 1 (by decide)) hcell hex logs (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_refl _) v7.2.2.1 hM0
  have M0v : M0.IsFin → M0.val = 0 ∨ 1 / 10 ^ 151 ≤ M0.val := by
    intro f
    by_cases st : ∃ c k, cell = some c ∧ c.idx k = h
    · obtain ⟨c, k, e1, e2⟩ := st
      exact Or.inr ((amp.2 f).2.1 c k e1 e2).1
    · exact Or.inl ((amp.2 f).2.2 fun c e ⟨k, ek⟩ => st ⟨c, k, e, ek⟩)
  -- the kept part
  have M1nn : NonNegOrInf M1 := by
    by_cases kp : ∃ j, K.lab j = h
    · rw [dif_pos kp] at hM1
      exact (maj_phase_spec M (n := n) (flat := N) (fun _ => rfl) (af 2) (af 3) (af 10) (one1 2 (by decide))
        (one1 3 (by decide)) n100 (wf _) bf sr sz d100 amp.1 M0v hM1).1
    · rw [dif_neg kp, Prog.mem_pure] at hM1
      rw [hM1]; exact amp.1
  have onn : NonNegOrInf (M.mul_rn M1 f10) := nonNegOrInf_mul_rn M M1nn f10nn
  refine ⟨Or.inr onn, fun h => (h af).elim, fun hf => ?_⟩
  have m := mul_low M M1nn f10nn hf
  have M1f := m.1
  have M10 := m.2.2.1
  have f1' : 1 ≤ f10.val := by
    have : 3 * u ≤ 1 / 10 ^ 10 := by unfold u; norm_num
    linarith [F.2.1]
  have out0 : 0 ≤ (M.mul_rn M1 f10).val := onn.2 hf
  -- the last raise keeps `M1`, and more if `M1` is a normal number
  have raise : 1 / 10 ^ 292 ≤ M1.val → (1 + 1 / 10 ^ 10 - 5 * u) * M1.val ≤ (M.mul_rn M1 f10).val := by
    intro big
    have h1 : M1.val ≤ M1.val * f10.val := le_mul_of_one_le_right M10 f1'
    have h2 : (1 - u) * (M1.val * f10.val) ≤ (M.mul_rn M1 f10).val := by
      rw [mul_rn_val M hf]
      exact rn_ge_of_normal M (normal_of_ge (le_trans (le_trans (ten_inv (show 292 ≤ 300 by norm_num)) big) h1))
    refine le_trans ?_ h2
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left F.2.1 M10) q0
    refine le_trans ?_ h3
    have h4 : 1 + 1 / 10 ^ 10 - 5 * u ≤ (1 - u) * (1 + 1 / 10 ^ 10 - 3 * u) := by unfold u; norm_num
    have h5 := mul_le_mul_of_nonneg_right h4 M10
    have e : (1 - u) * (1 + 1 / 10 ^ 10 - 3 * u) * M1.val = (1 - u) * (M1.val * (1 + 1 / 10 ^ 10 - 3 * u)) := by
      ring
    linarith
  have big_c : 1 ≤ (1 + 1 / 10 ^ 10 - 5 * u) * (1 - 10302 * u) := by unfold u; norm_num
  have k10302 : (0 : ℝ) ≤ 1 - 10302 * u := by
    have : (10302 : ℝ) * u ≤ 1 := by unfold u; norm_num
    linarith
  have c0 : (0 : ℝ) ≤ 1 + 1 / 10 ^ 10 - 5 * u := by
    have : 5 * u ≤ 1 := by linarith
    have : (0 : ℝ) ≤ 1 / 10 ^ 10 := by norm_num
    linarith
  have c8 : 1 ≤ (1 + 1 / 10 ^ 10 - 5 * u) * (1 - 8 * u) := by unfold u; norm_num
  -- `M1 >= T` with `T >= 0` gives `out >= T` when `M1` is normal
  have finish : ∀ T : ℝ, 0 ≤ T → (1 - 10302 * u) * T ≤ M1.val → 1 / 10 ^ 292 ≤ M1.val →
      T ≤ (M.mul_rn M1 f10).val := by
    intro T T0 le big
    refine le_trans ?_ (raise big)
    have h1 := mul_le_mul_of_nonneg_left le c0
    refine le_trans ?_ h1
    rw [← mul_assoc]
    exact le_mul_of_one_le_left T0 big_c
  have M1le : M1.val ≤ (M.mul_rn M1 f10).val := by
    rw [mul_rn_val M hf]
    exact le_rn_of_le M (isFloat64Unbounded_val M1f) (le_mul_of_one_le_right M10 f1')
  refine ⟨af, out0, fun c k e1 e2 => ?_, fun ns => ?_⟩
  · -- a stored label
    change (∀ j, K.lab j = h → maj_amp_exact n c k q pt ps pd nq * Real.exp (|(K.wt h).val| * |K.beta.val| * n 10)
        + maj_model_exact n (box_area box) (fun m a b => kept (K.models q j m a b)) ≤ (M.mul_rn M1 f10).val) ∧
      ((¬∃ j, K.lab j = h) → maj_amp_exact n c k q pt ps pd nq ≤ (M.mul_rn M1 f10).val)
    set A := maj_amp_exact n c k q pt ps pd nq with hA
    have A0 : 0 ≤ A := Real.sqrt_nonneg _
    constructor
    · intro j ej
      have kp : ∃ j, K.lab j = h := ⟨j, ej⟩
      rw [dif_pos kp] at hM1
      have cj : kp.choose = j := inj (kp.choose_spec.trans ej.symm)
      rw [cj] at hM1
      have P := maj_phase_spec M (n := n) (flat := N) (fun _ => rfl) (af 2) (af 3) (af 10) (one1 2 (by decide))
        (one1 3 (by decide)) n100 (wf _) bf sr sz d100 amp.1 M0v hM1
      obtain ⟨M0f, low, norm⟩ := P.2 M1f
      rw [ej] at low
      obtain ⟨M151, ampb⟩ := (amp.2 M0f).2.1 c k e1 e2
      rw [← hA] at ampb
      set E := Real.exp (|(K.wt h).val| * |K.beta.val| * n 10) with hE
      set model := maj_model_exact n (box_area box) (fun m a b => kept (K.models q j m a b)) with hmodel
      have E1 : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) n100)
      have model0 : 0 ≤ model := by
        rcases norm with h | h
        · rw [h]
        · exact le_trans (by positivity) h
      have M00 : 0 ≤ M0.val := le_trans (by positivity) M151
      have M1big : 1 / 10 ^ 292 ≤ M1.val := by
        refine le_trans ?_ low
        have h1 := le_mul_of_one_le_right M00 E1
        have h2 := mul_nonneg k10302 model0
        have h3 : (1 : ℝ) / 10 ^ 292 ≤ 1 / 10 ^ 151 := ten_inv (by norm_num)
        linarith
      refine finish _ (add_nonneg (mul_nonneg A0 (le_trans zero_le_one E1)) model0) ?_ M1big
      refine le_trans ?_ low
      have h1 : (1 - 10302 * u) * A ≤ M0.val := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ A0) ampb
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_trans zero_le_one E1)
      have e : (1 - 10302 * u) * (A * E + model) = (1 - 10302 * u) * A * E + (1 - 10302 * u) * model := by ring
      linarith
    · intro nk
      rw [dif_neg nk, Prog.mem_pure] at hM1
      have M0f : M0.IsFin := by rw [← hM1]; exact M1f
      obtain ⟨M151, ampb⟩ := (amp.2 M0f).2.1 c k e1 e2
      rw [← hA] at ampb
      have M1big : 1 / 10 ^ 292 ≤ M1.val := by
        rw [hM1]; exact le_trans (ten_inv (show 151 ≤ 292 by norm_num)) M151
      refine le_trans ?_ (raise M1big)
      rw [hM1]
      have h1 := mul_le_mul_of_nonneg_left ampb c0
      refine le_trans ?_ h1
      rw [← mul_assoc]
      exact le_mul_of_one_le_left A0 c8
  · -- a label that is not stored
    constructor
    · intro j ej
      have kp : ∃ j, K.lab j = h := ⟨j, ej⟩
      rw [dif_pos kp] at hM1
      have cj : kp.choose = j := inj (kp.choose_spec.trans ej.symm)
      rw [cj] at hM1
      have P := maj_phase_spec M (n := n) (flat := N) (fun _ => rfl) (af 2) (af 3) (af 10) (one1 2 (by decide))
        (one1 3 (by decide)) n100 (wf _) bf sr sz d100 amp.1 M0v hM1
      obtain ⟨M0f, low, norm⟩ := P.2 M1f
      have z : M0.val = 0 := (amp.2 M0f).2.2 ns
      rw [z, zero_mul, zero_add] at low
      change maj_model_exact n (box_area box) (fun m a b => kept (K.models q j m a b)) ≤ _
      set model := maj_model_exact n (box_area box) (fun m a b => kept (K.models q j m a b)) with hmodel
      rcases norm with h0 | hbig
      · rw [h0]; exact out0
      have model0 : 0 ≤ model := le_trans (by positivity) hbig
      refine finish _ model0 low ?_
      refine le_trans ?_ low
      have h1 := mul_le_mul (show (1 : ℝ) / 10 ^ 2 ≤ 1 - 10302 * u by unfold u; norm_num) hbig (by positivity) k10302
      refine le_trans (le_of_eq ?_) h1
      rw [one_div_mul_one_div, ← pow_add]
      try rfl
    · intro nk
      rw [dif_neg nk, Prog.mem_pure] at hM1
      have M0f : M0.IsFin := by rw [← hM1]; exact M1f
      have z : M1.val = 0 := by rw [hM1]; exact (amp.2 M0f).2.2 ns
      rw [mul_rn_val M hf, z, zero_mul, rn_zero]

end models.cell_models
