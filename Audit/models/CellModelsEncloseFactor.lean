import Audit.models.CellModelsEncloseRound

/-!
# `enclose`, lines 618-619 and 664
-/

open NSOrbit NSOrbit.KitFloat Common

namespace models.cell_models

/-- The smallest normal number is below every number from `1/10^300` on. -/
lemma low_normal {x : ℝ} (h : 1 / 10 ^ 200 ≤ x) : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
  refine le_trans ?_ h
  refine (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -((999 : ℕ) : ℤ) by norm_num)).trans ?_
  refine le_trans ?_ (ten_inv (show 200 ≤ 300 by norm_num))
  exact (show -((999 : ℕ) : ℤ) = (-999 : ℤ) by norm_num) ▸ two_pow_999

lemma tiny_small : etaMin ≤ 1 / 10 ^ 100 := etaMin_small.trans (ten_inv (by norm_num))

/-! ### Lines 618-619 -/

/-- The factor `4 + 4 / pi^2 log (n1 + 1)` as it is held. -/
lemma tail_lam (M : ArithModel) {n1 : ℕ} (hn : n1 ≤ 48) {pi2 lg : Float64Val}
    (hpi : pi2 ∈ Lib.rel True (2 * u) ((lit M Real.pi).val ^ 2))
    (hlg : lg ∈ Lib.rel True (2 * u) (Real.log ((n1 : ℝ) + 1))) :
    NonNegOrInf (M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) pi2) lg)) ∧
      ((M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) pi2) lg)).IsFin →
        (1 - 12 * u) * (4 + 4 / Real.pi ^ 2 * Real.log ((n1 : ℝ) + 1)) - 40 * eta
          ≤ (M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) pi2) lg)).val) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta0 := eta_nonneg
  have π3 := Real.pi_gt_three
  have π4 := Real.pi_le_four
  have π0 := Real.pi_pos
  -- `pi ** 2`
  have pabs : |Real.pi| ≤ omegaMax := by
    rw [abs_of_pos π0]
    exact π4.trans (le_trans (show (4 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num)))
  have hP := lit_val M pabs
  have perr := rn_rel_err_pos M (x := Real.pi)
    (low_normal (le_trans (by norm_num) π3.le))
  set p := (lit M Real.pi).val with hp
  rw [← hP.2] at perr
  have pb := abs_le.1 perr
  have uπ : u * Real.pi ≤ 1 / 10 ^ 15 * 4 := mul_le_mul hu1 π4 π0.le (by norm_num)
  have p29 : 29 / 10 ≤ p := by linarith [pb.1]
  have p41 : p ≤ 41 / 10 := by linarith [pb.2]
  have y8 : 8 ≤ p ^ 2 := by nlinarith
  have y17 : p ^ 2 ≤ 17 := by nlinarith
  have big : (17 : ℝ) ≤ omegaMax / 2 := by
    have h1 : (2 : ℝ) ^ (6 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
    have h2 : (2 : ℝ) ^ (6 : ℤ) = 64 := by norm_num
    linarith
  have y0 : 0 ≤ p ^ 2 := sq_nonneg _
  have hpi2 := hpi trivial
    (Or.inr (by rw [abs_of_nonneg y0]; exact low_normal (le_trans (by norm_num) y8)))
    (by rw [abs_of_nonneg y0]; linarith)
  rw [abs_of_nonneg y0] at hpi2
  -- the logarithm
  set L := Real.log ((n1 : ℝ) + 1) with hL
  have n48 : (n1 : ℝ) ≤ 48 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have L0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have L5 : L ≤ 5 := by
    have h1 : L ≤ Real.log (2 ^ 6) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    push_cast at h1
    linarith
  have Ln : L = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |L| := by
    rcases Nat.eq_zero_or_pos n1 with h | h
    · left; rw [hL, h]; simp
    · right
      have h2 : (2 : ℝ) ≤ (n1 : ℝ) + 1 := by
        have : (1 : ℝ) ≤ n1 := by exact_mod_cast h
        linarith
      have h3 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2
      have h4 := Real.log_two_gt_d9
      rw [abs_of_nonneg L0]
      exact low_normal (le_trans (show (1 : ℝ) / 10 ^ 200 ≤ 0.6 by norm_num) (by linarith))
  have hlg' := hlg trivial Ln (by rw [abs_of_nonneg L0]; linarith)
  rw [abs_of_nonneg L0] at hlg'
  set q := M.div_rn (lit M 4) pi2 with hq
  set lam := M.add_rn (lit M 4) (M.mul_rn q lg) with hlam
  have four := lit_val M (x := 4) (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact le_trans (show (4 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num) (two_zpow_le_omegaMax (by norm_num)))
  have four_nn : NonNegOrInf (lit M 4) := lit_nni M (by norm_num)
  have pi2_f := hpi2.1
  have pi2b := abs_le.1 hpi2.2
  have upi : u * p ^ 2 ≤ 1 / 10 ^ 15 * 17 := mul_le_mul hu1 y17 y0 (by norm_num)
  have pi2pos : 7 ≤ pi2.val := by linarith [pi2b.1]
  have pi2nn : NonNegOrInf pi2 := nonNegOrInf_of_fin pi2_f (by linarith)
  have lg_f := hlg'.1
  have lgb := abs_le.1 hlg'.2
  have uL : u * L ≤ 1 / 10 ^ 15 * 5 := mul_le_mul hu1 L5 L0 (by norm_num)
  have lg0 : 0 ≤ lg.val := by
    have h1 : (0 : ℝ) ≤ (1 - 2 * u) * L := mul_nonneg (by linarith) L0
    have e : (1 - 2 * u) * L = L - 2 * u * L := by ring
    linarith [lgb.1]
  have lg_nn : NonNegOrInf lg := nonNegOrInf_of_fin lg_f lg0
  have q_nn : NonNegOrInf q := by
    have e : q = roundRNVal M.rn M.rn_mem ((lit M 4).val / pi2.val) := by
      rw [hq]
      exact div_rn_finite M four.1 pi2_f (by intro h; rw [h] at pi2pos; norm_num at pi2pos)
    rw [e]
    refine nonNegOrInf_round M (div_nonneg ?_ (by linarith))
    rw [four.2]; exact rn_nonneg M (by norm_num)
  have lam_nn : NonNegOrInf lam := nonNegOrInf_add_rn M four_nn (nonNegOrInf_mul_rn M q_nn lg_nn)
  refine ⟨lam_nn, fun lamf => ?_⟩
  set lamX := 4 + 4 / Real.pi ^ 2 * L with hlamX
  have π2 : 9 ≤ Real.pi ^ 2 := by nlinarith
  have qx0 : 0 ≤ 4 / Real.pi ^ 2 := by positivity
  have lamX4 : 4 ≤ lamX := by
    have := mul_nonneg qx0 L0
    linarith
  have lamargs := add_rn_isFin_args M lamf
  have qlg := mul_rn_isFin_args M lamargs.2
  have qf : q.IsFin := qlg.1
  -- the factor `4 / pi**2`
  have qv : q.val = M.rn ((lit M 4).val / pi2.val) := div_rn_val M four.1 pi2_f qf
  have four_v : (1 - u) * 4 ≤ (lit M 4).val := by
    rw [four.2]
    exact rn_ge_of_normal M (low_normal (by norm_num))
  have pi2_up : pi2.val ≤ (1 + 5 * u) * Real.pi ^ 2 := by
    have h1 : p ≤ (1 + u) * Real.pi := by
      rw [show (1 + u) * Real.pi = Real.pi + u * Real.pi by ring]; linarith [pb.2]
    have h2 : p ^ 2 ≤ ((1 + u) * Real.pi) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : pi2.val ≤ (1 + 2 * u) * p ^ 2 := by
      rw [show (1 + 2 * u) * p ^ 2 = p ^ 2 + 2 * u * p ^ 2 by ring]; linarith [pi2b.2]
    have h4 : (1 + 2 * u) * p ^ 2 ≤ (1 + 2 * u) * ((1 + u) * Real.pi) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : (1 + 2 * u) * (1 + u) ^ 2 ≤ 1 + 5 * u := by
      have e : (1 + 2 * u) * (1 + u) ^ 2 = 1 + 4 * u + u * (5 * u + 2 * u ^ 2) := by ring
      have : u * (5 * u + 2 * u ^ 2) ≤ u * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hu
        have : u ^ 2 ≤ u := by
          rw [sq]; exact mul_le_of_le_one_left hu (by linarith)
        linarith
      linarith
    have h6 : (1 + 2 * u) * ((1 + u) * Real.pi) ^ 2 ≤ (1 + 5 * u) * Real.pi ^ 2 := by
      rw [show (1 + 2 * u) * ((1 + u) * Real.pi) ^ 2 = (1 + 2 * u) * (1 + u) ^ 2 * Real.pi ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    exact h3.trans (h4.trans h6)
  have quot : (1 - 7 * u) * (4 / Real.pi ^ 2) ≤ (lit M 4).val / pi2.val := by
    rw [le_div_iff₀ (by linarith)]
    have h1 : (1 - 7 * u) * (4 / Real.pi ^ 2) * pi2.val
        ≤ (1 - 7 * u) * (4 / Real.pi ^ 2) * ((1 + 5 * u) * Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_left pi2_up (mul_nonneg (by linarith) qx0)
    have e : (1 - 7 * u) * (4 / Real.pi ^ 2) * ((1 + 5 * u) * Real.pi ^ 2)
        = (1 - 7 * u) * (1 + 5 * u) * 4 := by
      field_simp
    have h2 : (1 - 7 * u) * (1 + 5 * u) ≤ 1 - u := by
      have e2 : (1 - 7 * u) * (1 + 5 * u) = 1 - 2 * u - 35 * u ^ 2 := by ring
      linarith [sq_nonneg u]
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 4 by norm_num)
    linarith
  have qlow : (1 - 8 * u) * (4 / Real.pi ^ 2) - eta ≤ q.val := by
    rw [qv]
    have h0' : 0 ≤ (lit M 4).val / pi2.val := le_trans (mul_nonneg (by linarith) qx0) quot
    refine le_trans ?_ (rn_low M h0')
    have h1 := mul_le_mul_of_nonneg_left quot one_sub_u_pos.le
    have h2 : (1 - 8 * u) ≤ (1 - u) * (1 - 7 * u) := by
      have e2 : (1 - u) * (1 - 7 * u) = 1 - 8 * u + 7 * u ^ 2 := by ring
      linarith [sq_nonneg u]
    have h3 := mul_le_mul_of_nonneg_right h2 qx0
    rw [mul_assoc] at h3
    linarith
  -- `q * lg`
  have prod := mul_low M q_nn lg_nn lamargs.2
  have qx1 : 4 / Real.pi ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have lamlow : (1 - 12 * u) * lamX - 40 * eta ≤ lam.val := by
    have a := add_low M four_nn (nonNegOrInf_mul_rn M q_nn lg_nn) lamf
    have l1 : (1 - 3 * u) * L ≤ lg.val := by
      rw [show (1 - 3 * u) * L = L - 3 * u * L by ring]
      have := mul_nonneg hu L0
      linarith [lgb.1]
    have l2' : (1 - 8 * u) * (4 / Real.pi ^ 2) * ((1 - 3 * u) * L) - 5 * eta ≤ q.val * lg.val := by
      have h1 : ((1 - 8 * u) * (4 / Real.pi ^ 2) - eta) * lg.val ≤ q.val * lg.val :=
        mul_le_mul_of_nonneg_right qlow lg0
      have h2 : (1 - 8 * u) * (4 / Real.pi ^ 2) * ((1 - 3 * u) * L)
          ≤ (1 - 8 * u) * (4 / Real.pi ^ 2) * lg.val :=
        mul_le_mul_of_nonneg_left l1 (mul_nonneg (by linarith) qx0)
      have h3 : eta * lg.val ≤ eta * 5 := by
        refine mul_le_mul_of_nonneg_left ?_ eta0
        have h4 : lg.val ≤ L + 2 * u * L := by linarith [lgb.2]
        have h5 : L ≤ 4 := by
          have h6 : L ≤ Real.log (7 ^ 2) :=
            Real.log_le_log (by linarith) (le_trans (show (n1 : ℝ) + 1 ≤ 49 by linarith) (by norm_num))
          rw [Real.log_pow] at h6
          have h7 : Real.log 7 ≤ 2 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have e1 := Real.exp_one_gt_d9
            have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            have e3 := mul_le_mul e1.le e1.le (by norm_num) (Real.exp_pos 1).le
            rw [e2]
            exact le_trans (by norm_num) e3
          push_cast at h6
          linarith
        linarith
      have e2 : ((1 - 8 * u) * (4 / Real.pi ^ 2) - eta) * lg.val
          = (1 - 8 * u) * (4 / Real.pi ^ 2) * lg.val - eta * lg.val := by ring
      linarith
    have pl : (1 - 12 * u) * (4 / Real.pi ^ 2 * L) - 7 * eta ≤ (M.mul_rn q lg).val := by
      refine le_trans ?_ prod.2.2.2.2
      have h1 := mul_le_mul_of_nonneg_left l2' one_sub_u_pos.le
      have X0 : 0 ≤ 4 / Real.pi ^ 2 * L := mul_nonneg qx0 L0
      have h2 : (1 - 12 * u) ≤ (1 - u) * ((1 - 8 * u) * (1 - 3 * u)) := by
        have e2 : (1 - u) * ((1 - 8 * u) * (1 - 3 * u)) = 1 - 12 * u + u ^ 2 * (35 - 24 * u) := by ring
        have := mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ 35 - 24 * u by linarith)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 X0
      have e3 : (1 - u) * ((1 - 8 * u) * (1 - 3 * u)) * (4 / Real.pi ^ 2 * L)
          = (1 - u) * ((1 - 8 * u) * (4 / Real.pi ^ 2) * ((1 - 3 * u) * L)) := by ring
      have h4 : (1 - u) * (5 * eta) ≤ 1 * (5 * eta) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have e4 : (1 - u) * ((1 - 8 * u) * (4 / Real.pi ^ 2) * ((1 - 3 * u) * L) - 5 * eta)
          = (1 - u) * ((1 - 8 * u) * (4 / Real.pi ^ 2) * ((1 - 3 * u) * L)) - (1 - u) * (5 * eta) := by ring
      linarith
    refine le_trans ?_ a.2.2.2.2
    have h1 := mul_le_mul_of_nonneg_left (add_le_add four_v pl) one_sub_u_pos.le
    refine le_trans ?_ h1
    have X0 : 0 ≤ 4 / Real.pi ^ 2 * L := mul_nonneg qx0 L0
    have h2 : (1 - 12 * u) * (4 + 4 / Real.pi ^ 2 * L) ≤
        (1 - u) * ((1 - u) * 4 + (1 - 12 * u) * (4 / Real.pi ^ 2 * L)) := by
      have e2 : (1 - u) * ((1 - u) * 4 + (1 - 12 * u) * (4 / Real.pi ^ 2 * L))
          - (1 - 12 * u) * (4 + 4 / Real.pi ^ 2 * L)
          = 4 * (10 * u + u ^ 2) + u * ((12 * u - 1) * (4 / Real.pi ^ 2 * L)) := by ring
      have X5 : 4 / Real.pi ^ 2 * L ≤ 5 / 2 := by
        have := mul_le_mul qx1 L5 L0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have h3 : (12 * u - 1) * (4 / Real.pi ^ 2 * L) ≥ -(5 / 2) := by
        have : 0 ≤ 12 * u * (4 / Real.pi ^ 2 * L) := mul_nonneg (by linarith) X0
        have e3 : (12 * u - 1) * (4 / Real.pi ^ 2 * L)
            = 12 * u * (4 / Real.pi ^ 2 * L) - (4 / Real.pi ^ 2 * L) := by ring
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hu
      linarith [sq_nonneg u]
    have h5 : (1 - u) * (7 * eta) ≤ 1 * (7 * eta) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e5 : (1 - u) * ((1 - u) * 4 + ((1 - 12 * u) * (4 / Real.pi ^ 2 * L) - 7 * eta))
        = (1 - u) * ((1 - u) * 4 + (1 - 12 * u) * (4 / Real.pi ^ 2 * L)) - (1 - u) * (7 * eta) := by ring
    rw [hlamX]
    linarith
  exact lamlow

theorem enclose.tail_proof : enclose.tail := by
  intro M n1 e0 e1 hn h0 h1 out hm
  simp only [enclose_tail, Prog.mem_bind, Prog.mem_pure] at hm
  obtain ⟨pi2, hpi, lg, hlg, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have eta0 := eta_nonneg
  have tl := tail_lam M hn hpi hlg
  set lam := M.add_rn (lit M 4) (M.mul_rn (M.div_rn (lit M 4) pi2) lg) with hlam
  set pr := M.mul_rn lam e1 with hpr
  set s := M.add_rn e0 pr with hs
  have lam_nn : NonNegOrInf lam := tl.1
  have pr_nn : NonNegOrInf pr := nonNegOrInf_mul_rn M lam_nn h1
  have s_nn : NonNegOrInf s := nonNegOrInf_add_rn M h0 pr_nn
  refine ⟨nonNegOrInf_mul_rn M s_nn (one_plus_nni M (by norm_num)), fun hf => ?_⟩
  set L := Real.log ((n1 : ℝ) + 1) with hL
  have L0 : 0 ≤ L := Real.log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) n1
    linarith)
  set lamX := 4 + 4 / Real.pi ^ 2 * L with hlamX
  have lamX4 : 4 ≤ lamX := by
    have := mul_nonneg (show 0 ≤ 4 / Real.pi ^ 2 by positivity) L0
    linarith
  have sargs := mul_rn_isFin_args M hf
  have aargs := add_rn_isFin_args M sargs.1
  have pargs := mul_rn_isFin_args M aargs.2
  have lamlow : (1 - 12 * u) * lamX - 40 * eta ≤ lam.val := tl.2 pargs.1
  -- `lam * e1`, the sum, the raise
  have prm := mul_low M lam_nn h1 aargs.2
  have e1f := prm.2.1
  have e10 := prm.2.2.2.1
  have plow : (1 - 13 * u) * (lamX * e1.val) - (50 * eta * e1.val + eta) ≤ pr.val := by
    refine le_trans ?_ prm.2.2.2.2
    have h1' : ((1 - 12 * u) * lamX - 40 * eta) * e1.val ≤ lam.val * e1.val :=
      mul_le_mul_of_nonneg_right lamlow e10
    have h2 := mul_le_mul_of_nonneg_left h1' one_sub_u_pos.le
    have T0 : 0 ≤ lamX * e1.val := mul_nonneg (by linarith) e10
    have h3 : (1 - 13 * u) ≤ (1 - u) * (1 - 12 * u) := by
      have e2 : (1 - u) * (1 - 12 * u) = 1 - 13 * u + 12 * u ^ 2 := by ring
      linarith [sq_nonneg u]
    have h4 := mul_le_mul_of_nonneg_right h3 T0
    have h5 : (1 - u) * (40 * eta * e1.val) ≤ 1 * (40 * eta * e1.val) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) e10)
    have h6 : 0 ≤ eta * e1.val := mul_nonneg eta0 e10
    have e6 : (1 - u) * (((1 - 12 * u) * lamX - 40 * eta) * e1.val)
        = (1 - u) * (1 - 12 * u) * (lamX * e1.val) - (1 - u) * (40 * eta * e1.val) := by ring
    linarith
  have sm := add_low M h0 pr_nn sargs.1
  have e0f := sm.1
  have e00 := sm.2.2.1
  refine ⟨e0f, e1f, ?_⟩
  set T := e0.val + lamX * e1.val with hT
  have T1 : 0 ≤ lamX * e1.val := mul_nonneg (by linarith) e10
  have T0 : 0 ≤ T := by linarith
  -- the losses that do not scale with `u`
  have e1big : e1.val ≤ omegaMax := le_trans (le_abs_self _) (abs_val_le_omegaMax e1f)
  have slack : 50 * eta * e1.val ≤ u * (lamX * e1.val) := by
    have h1' : 50 * eta ≤ u * 4 := by
      have h2 : eta ≤ 1 / 10 ^ 100 := eta_small.trans (ten_inv (by norm_num))
      have k : (50 : ℝ) * (1 / 10 ^ 100) ≤ u * 4 := by unfold u; norm_num
      exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans k
    have h3 : 50 * eta * e1.val ≤ u * 4 * e1.val := mul_le_mul_of_nonneg_right h1' e10
    have h4 : u * 4 * e1.val ≤ u * lamX * e1.val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lamX4 hu) e10
    rw [← mul_assoc]; linarith
  have slow : (1 - 5000 * u) * T - 2 * eta ≤ s.val := by
    refine le_trans ?_ sm.2.2.2.2
    have h1' := mul_le_mul_of_nonneg_left (add_le_add_right plow e0.val) one_sub_u_pos.le
    have h2 : e0.val + ((1 - 14 * u) * (lamX * e1.val) - eta) ≤ e0.val + pr.val := by
      have e2 : (1 - 14 * u) * (lamX * e1.val) = (1 - 13 * u) * (lamX * e1.val) - u * (lamX * e1.val) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 one_sub_u_pos.le
    refine le_trans ?_ h3
    have h4 : (1 - 5000 * u) * (lamX * e1.val) ≤ (1 - u) * (1 - 14 * u) * (lamX * e1.val) := by
      refine mul_le_mul_of_nonneg_right ?_ T1
      have e3 : (1 - u) * (1 - 14 * u) = 1 - 15 * u + 14 * u ^ 2 := by ring
      linarith [sq_nonneg u]
    have h5 : (1 - 5000 * u) * e0.val ≤ (1 - u) * e0.val := mul_le_mul_of_nonneg_right (by linarith) e00
    have h6 : (1 - u) * eta ≤ 1 * eta := mul_le_mul_of_nonneg_right (by linarith) eta0
    have e4 : (1 - u) * (e0.val + ((1 - 14 * u) * (lamX * e1.val) - eta))
        = (1 - u) * e0.val + (1 - u) * (1 - 14 * u) * (lamX * e1.val) - (1 - u) * eta := by ring
    have e5 : (1 - 5000 * u) * T = (1 - 5000 * u) * e0.val + (1 - 5000 * u) * (lamX * e1.val) := by
      rw [hT]; ring
    linarith
  have r := raise12 M s_nn hf T0 (show 0 ≤ 2 * eta by linarith) (fun _ => slow)
  have small : 2 * (2 * eta) + eta ≤ 2 ^ (-1000 : ℤ) := by
    have h1 : 2 * (2 * eta) + eta = 5 * eta := by ring
    have h2 : (5 : ℝ) * (1 / 10 ^ 320) ≤ 1 / 10 ^ 302 := ten_mul (d := 18) rfl (by norm_num)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left eta_small (by norm_num)).trans (h2.trans two_pow_1000)
  show T ≤ _ + 2 ^ (-1000 : ℤ)
  linarith [r.2]

/-! ### Line 664 -/

lemma cos_half_step {x a : ℝ} (ha : 0 ≤ a) (h : a ≤ Real.cos (x / 2)) : 2 * a ^ 2 - 1 ≤ Real.cos x := by
  have e := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at e
  have := pow_le_pow_left₀ ha h 2
  linarith

/-- A lower bound of the cosine from three halvings. -/
lemma cos_three {x X a b c d : ℝ} (x0 : 0 ≤ x) (hx : x ≤ X) (Xπ : X ≤ Real.pi)
    (ha : a ≤ 1 - (X / 2 / 2 / 2) ^ 2 / 2) (a0 : 0 ≤ a) (hb : b ≤ 2 * a ^ 2 - 1) (b0 : 0 ≤ b)
    (hc : c ≤ 2 * b ^ 2 - 1) (c0 : 0 ≤ c) (hd : d ≤ 2 * c ^ 2 - 1) : d ≤ Real.cos x := by
  have h1 : a ≤ Real.cos (X / 2 / 2 / 2) := ha.trans (Real.one_sub_sq_div_two_le_cos)
  have h2 : b ≤ Real.cos (X / 2 / 2) := hb.trans (cos_half_step a0 h1)
  have h3 : c ≤ Real.cos (X / 2) := hc.trans (cos_half_step b0 h2)
  have h4 : d ≤ Real.cos X := hd.trans (cos_half_step c0 h3)
  exact h4.trans (Real.cos_le_cos_of_nonneg_of_le_pi x0 Xπ hx)

/-- The held `cos(pi n / (2 m))`. -/
lemma half_cos (M : ArithModel) {n m : ℕ} (hn : n ≤ 48) (hm : m ≤ 300) (m0 : 0 < m) {c : Float64Val}
    (h : c ∈ _half_angle_cos M n m)
    (lowx : 85 / 100 ≤ Real.cos (Real.pi * n / (2 * (m : ℝ))))
    (x1 : Real.pi * n / (2 * (m : ℝ)) ≤ 6 / 10) :
    c.IsFin ∧ (1 - 14 * u) * Real.cos (Real.pi * n / (2 * (m : ℝ))) ≤ c.val ∧
      c.val ≤ (1 + 14 * u) * Real.cos (Real.pi * n / (2 * (m : ℝ))) := by
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have π3 := Real.pi_gt_three
  have π4 := Real.pi_le_four
  have π0 := Real.pi_pos
  have big2 : (1024 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    le_trans (show (1024 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have big3 : (1024 : ℝ) ≤ omegaMax := le_trans (show (1024 : ℝ) ≤ 2 ^ (10 : ℤ) by norm_num)
    (two_zpow_le_omegaMax (by norm_num))
  have n48 : (n : ℝ) ≤ 48 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have mR : (1 : ℝ) ≤ m := by exact_mod_cast m0
  have m300 : (m : ℝ) ≤ 300 := by exact_mod_cast hm
  -- a constant: finite, relative error `u`
  have const : ∀ v : ℝ, v = 0 ∨ 1 ≤ v → v ≤ 1000 →
      (lit M v).IsFin ∧ (1 - u) * v ≤ (lit M v).val ∧ (lit M v).val ≤ (1 + u) * v := by
    intro v hv v1
    have v0 : 0 ≤ v := by rcases hv with h | h <;> linarith
    have l := lit_val M (x := v) (by rw [abs_of_nonneg v0]; linarith)
    have e : |M.rn v - v| ≤ u * v := by
      rcases hv with h | h
      · rw [h, rn_zero]; simp
      · exact rn_rel_err_pos M (low_normal (le_trans (by norm_num) h))
    have b := abs_le.1 e
    refine ⟨l.1, ?_, ?_⟩
    · rw [l.2, show (1 - u) * v = v - u * v by ring]; linarith [b.1]
    · rw [l.2, show (1 + u) * v = v + u * v by ring]; linarith [b.2]
  have P := const Real.pi (Or.inr (by linarith)) (by linarith)
  have N := const (n : ℝ) (by
    rcases Nat.eq_zero_or_pos n with h | h
    · left; simp [h]
    · right; exact_mod_cast h) (by linarith)
  have D := const ((2 * m : ℕ) : ℝ) (Or.inr (by exact_mod_cast (show 1 ≤ 2 * m by omega))) (by
    have : ((2 * m : ℕ) : ℝ) = 2 * m := by push_cast; ring
    linarith)
  have De : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  set p := (lit M Real.pi).val with hp
  set q := (lit M (n : ℝ)).val with hq
  set r := (lit M ((2 * m : ℕ) : ℝ)).val with hr
  have D2 : (1 - u) * (2 * (m : ℝ)) ≤ r ∧ r ≤ (1 + u) * (2 * (m : ℝ)) := by
    rw [← De]; exact D.2
  have p0 : 0 ≤ p := le_trans (mul_nonneg one_sub_u_pos.le π0.le) P.2.1
  have q0 : 0 ≤ q := le_trans (mul_nonneg one_sub_u_pos.le n0) N.2.1
  have p5 : p ≤ 5 := by
    have h1 := mul_le_mul (show 1 + u ≤ 101 / 100 by linarith) π4 π0.le (by norm_num : (0 : ℝ) ≤ 101 / 100)
    linarith [P.2.2]
  have q50 : q ≤ 50 := by
    have h1 := mul_le_mul (show 1 + u ≤ 101 / 100 by linarith) n48 n0 (by norm_num : (0 : ℝ) ≤ 101 / 100)
    linarith [N.2.2]
  have r1 : (m : ℝ) ≤ r := by
    refine le_trans ?_ D2.1
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - u by linarith)
      (show (0 : ℝ) ≤ 2 * m by linarith)
    linarith
  have r0 : (0 : ℝ) < r := by linarith
  have pq : |p * q| ≤ 250 := by
    rw [abs_of_nonneg (mul_nonneg p0 q0)]
    have := mul_le_mul p5 q50 q0 (by norm_num : (0 : ℝ) ≤ 5)
    linarith
  have Q := holds.fields.mul_ok M P.1 N.1 (pq.trans (le_trans (show (250 : ℝ) ≤ 1024 by norm_num) big2))
  rw [← hp, ← hq] at Q
  set w := (M.mul_rn (lit M Real.pi) (lit M (n : ℝ))).val with hw
  have Qb := abs_le.1 Q.2
  rw [abs_of_nonneg (mul_nonneg p0 q0)] at Qb
  have pq250 : p * q ≤ 250 := (le_abs_self _).trans pq
  have pq0 := mul_nonneg p0 q0
  have upq : u * (p * q) ≤ 1 / 10 ^ 15 * 250 := mul_le_mul hu1 pq250 pq0 (by norm_num)
  have em := tiny_small
  have em0 := etaMin_pos
  have w300 : |w| ≤ 300 := by
    rw [abs_le]
    constructor <;> linarith [Qb.1, Qb.2]
  have wr : |w / r| ≤ 2 ^ (1000 : ℤ) := by
    rw [abs_div, abs_of_pos r0, div_le_iff₀ r0]
    have h1 : (1 : ℝ) ≤ r := le_trans mR r1
    have h3 : (300 : ℝ) ≤ 2 ^ (1000 : ℤ) := le_trans (show (300 : ℝ) ≤ 1024 by norm_num) big2
    have h2 : (300 : ℝ) * 1 ≤ 2 ^ (1000 : ℤ) * r := mul_le_mul h3 h1 zero_le_one (by positivity)
    rw [mul_one] at h2
    exact w300.trans h2
  have X := holds.fields.div_ok M Q.1 D.1 (by rw [← hr]; exact r0.ne') (by rw [← hw, ← hr]; exact wr)
  set x := (M.div_rn (M.mul_rn (lit M Real.pi) (lit M (n : ℝ))) (lit M ((2 * m : ℕ) : ℝ))).val with hx
  have Xb := X.2
  rw [← hw, ← hr] at Xb
  -- how far the held angle is from the exact one
  set xs := Real.pi * n / (2 * (m : ℝ)) with hxs
  have xs0 : 0 ≤ xs := by rw [hxs]; positivity
  have m2 : (0 : ℝ) < 2 * m := by linarith
  have pq_up : p * q ≤ (1 + 3 * u) * (Real.pi * n) := by
    have h1 := mul_le_mul P.2.2 N.2.2 q0 (mul_nonneg (by linarith) π0.le)
    have h2 : (1 + u) * (1 + u) ≤ 1 + 3 * u := by
      have : u * u ≤ u * 1 := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + u) * (1 + u) = 1 + 2 * u + u * u by ring]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg π0.le n0)
    have e : (1 + u) * Real.pi * ((1 + u) * n) = (1 + u) * (1 + u) * (Real.pi * n) := by ring
    linarith
  have pq_lo : (1 - 3 * u) * (Real.pi * n) ≤ p * q := by
    have h1 := mul_le_mul P.2.1 N.2.1 (mul_nonneg one_sub_u_pos.le n0) p0
    have h2 : 1 - 3 * u ≤ (1 - u) * (1 - u) := by
      rw [show (1 - u) * (1 - u) = 1 - 2 * u + u * u by ring]
      linarith [mul_nonneg hu hu]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg π0.le n0)
    have e : (1 - u) * Real.pi * ((1 - u) * n) = (1 - u) * (1 - u) * (Real.pi * n) := by ring
    linarith
  have r_up : r ≤ (1 + u) * (2 * m) := D2.2
  have r_lo : (1 - u) * (2 * m) ≤ r := D2.1
  have rat_up : p * q / r ≤ (1 + 5 * u) * xs := by
    rw [div_le_iff₀ r0]
    have h1 : (1 + 5 * u) * xs * ((1 - u) * (2 * m)) ≤ (1 + 5 * u) * xs * r :=
      mul_le_mul_of_nonneg_left r_lo (mul_nonneg (by linarith) xs0)
    have e : (1 + 5 * u) * xs * ((1 - u) * (2 * m)) = (1 + 5 * u) * (1 - u) * (Real.pi * n) := by
      rw [hxs]; field_simp
    have h2 : 1 + 3 * u ≤ (1 + 5 * u) * (1 - u) := by
      have : u * u ≤ u * (1 / 10) := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + 5 * u) * (1 - u) = 1 + 4 * u - 5 * (u * u) by ring]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg π0.le n0)
    linarith
  have rat_lo : (1 - 5 * u) * xs ≤ p * q / r := by
    rw [le_div_iff₀ r0]
    have h1 : (1 - 5 * u) * xs * r ≤ (1 - 5 * u) * xs * ((1 + u) * (2 * m)) :=
      mul_le_mul_of_nonneg_left r_up (mul_nonneg (by linarith) xs0)
    have e : (1 - 5 * u) * xs * ((1 + u) * (2 * m)) = (1 - 5 * u) * (1 + u) * (Real.pi * n) := by
      rw [hxs]; field_simp
    have h2 : (1 - 5 * u) * (1 + u) ≤ 1 - 3 * u := by
      rw [show (1 - 5 * u) * (1 + u) = 1 - 4 * u - 5 * (u * u) by ring]
      linarith [mul_nonneg hu hu]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg π0.le n0)
    linarith
  have w_q : |w / r - p * q / r| ≤ u * (p * q / r) + etaMin := by
    have h1 : |w - p * q| / r ≤ (u * (p * q) + etaMin) / r := by
      refine div_le_div_of_nonneg_right ?_ r0.le
      have := Q.2
      rwa [abs_of_nonneg pq0] at this
    have e : w / r - p * q / r = (w - p * q) / r := by ring
    rw [e, abs_div, abs_of_pos r0]
    refine h1.trans ?_
    have e2 : (u * (p * q) + etaMin) / r = u * (p * q / r) + etaMin / r := by ring
    have : etaMin / r ≤ etaMin := div_le_self em0.le (le_trans mR r1)
    linarith
  have xs06 : xs ≤ 6 / 10 := x1
  have rat1 : p * q / r ≤ 7 / 10 := by
    refine rat_up.trans ?_
    have := mul_le_mul (show 1 + 5 * u ≤ 11 / 10 by linarith) xs06 xs0 (by norm_num : (0 : ℝ) ≤ 11 / 10)
    linarith
  have rat0 : 0 ≤ p * q / r := div_nonneg pq0 r0.le
  have wr1 : |w / r| ≤ 8 / 10 := by
    have h1 := abs_le.1 w_q
    have h2 : u * (p * q / r) ≤ 1 / 10 ^ 15 * (7 / 10) := mul_le_mul hu1 rat1 rat0 (by norm_num)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have xq : |x - w / r| ≤ u * (8 / 10) + etaMin := by
    refine Xb.trans ?_
    have := mul_le_mul_of_nonneg_left wr1 hu
    linarith
  have dx : |x - xs| ≤ 5 * u := by
    have a := abs_le.1 xq
    have b := abs_le.1 w_q
    have c1 := rat_up
    have c2 := rat_lo
    have h1 : u * (p * q / r) ≤ u * (7 / 10) := mul_le_mul_of_nonneg_left rat1 hu
    have h2 : 5 * u * xs ≤ 5 * u * (6 / 10) := mul_le_mul_of_nonneg_left xs06 (by linarith)
    have em2 : 4 * etaMin ≤ u := by
      have k : (4 : ℝ) * (1 / 10 ^ 100) ≤ u := by unfold u; norm_num
      exact (mul_le_mul_of_nonneg_left tiny_small (by norm_num)).trans k
    have e1 : (1 + 5 * u) * xs = xs + 5 * u * xs := by ring
    have e2 : (1 - 5 * u) * xs = xs - 5 * u * xs := by ring
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have dc : |Real.cos x - Real.cos xs| ≤ 5 * u := (Real.abs_cos_sub_cos_le _ _).trans dx
  have dcb := abs_le.1 dc
  have c1 := Real.cos_le_one xs
  have c85 : 85 / 100 ≤ Real.cos xs := lowx
  have cx0 : 8 / 10 ≤ Real.cos x := by linarith [dcb.1]
  have cx1 := Real.cos_le_one x
  have h' : c ∈ Lib.rel True (6 * u) (Real.cos x) := h
  have held := h' trivial
    (Or.inr (by
      rw [abs_of_nonneg (by linarith)]
      exact low_normal (le_trans (by norm_num) cx0)))
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [abs_of_nonneg (show 0 ≤ Real.cos x by linarith)] at held
  refine ⟨held.1, ?_, ?_⟩
  · have b := abs_le.1 held.2
    have h1 : 6 * u * Real.cos x ≤ 6 * u * 1 := mul_le_mul_of_nonneg_left cx1 (by linarith)
    have h2 : 14 * u * (85 / 100) ≤ 14 * u * Real.cos xs := mul_le_mul_of_nonneg_left c85 (by linarith)
    have h3 : (1 - 14 * u) * Real.cos xs = Real.cos xs - 14 * u * Real.cos xs := by ring
    linarith [b.1, dcb.1]
  · have b := abs_le.1 held.2
    have h1 : 6 * u * Real.cos x ≤ 6 * u * 1 := mul_le_mul_of_nonneg_left cx1 (by linarith)
    have h2 : 14 * u * (85 / 100) ≤ 14 * u * Real.cos xs := mul_le_mul_of_nonneg_left c85 (by linarith)
    have h3 : (1 + 14 * u) * Real.cos xs = Real.cos xs + 14 * u * Real.cos xs := by ring
    linarith [b.2, dcb.2]

theorem enclose.factor_proof : enclose.factor := by
  intro M n1 n2 n12 n148 n22 n248 out hm
  simp only [enclose_factor, Prog.mem_bind, Prog.mem_pure] at hm
  obtain ⟨c1, h1, c2, h2, rfl⟩ := hm
  have hu := u_nonneg
  have hu1 : u ≤ 1 / 10 ^ 15 := u_le
  have π0 := Real.pi_pos
  have π6 := Real.pi_lt_d6
  have π3 := Real.pi_gt_three
  have a48 : (n1 : ℝ) ≤ 48 := by exact_mod_cast n148
  have b48 : (n2 : ℝ) ≤ 48 := by exact_mod_cast n248
  have a0 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have m1e : ((3 * n1 + 2 : ℕ) : ℝ) = 3 * (n1 : ℝ) + 2 := by push_cast; ring
  have m2e : ((3 * n2 + 3 : ℕ) : ℝ) = 3 * (n2 : ℝ) + 3 := by push_cast; ring
  set x1 := Real.pi * n1 / (2 * ((3 * n1 + 2 : ℕ) : ℝ)) with hx1
  set x2 := Real.pi * n2 / (2 * ((3 * n2 + 3 : ℕ) : ℝ)) with hx2
  have x10 : 0 ≤ x1 := by rw [hx1]; positivity
  have x20 : 0 ≤ x2 := by rw [hx2]; positivity
  have x1u : x1 ≤ 51643 / 100000 := by
    rw [hx1, div_le_iff₀ (by rw [m1e]; linarith), m1e]
    have h3 := mul_le_mul_of_nonneg_right π6.le a0
    linarith
  have x2u : x2 ≤ 51292 / 100000 := by
    rw [hx2, div_le_iff₀ (by rw [m2e]; linarith), m2e]
    have h3 := mul_le_mul_of_nonneg_right π6.le b0
    linarith
  have C1 : 86954 / 100000 ≤ Real.cos x1 :=
    cos_three (X := 51643 / 100000) (a := 99791640 / 100000000) (b := 99167428 / 100000000)
      (c := 96683575 / 100000000) x10 x1u (le_trans (by norm_num) π3.le) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C2 : 87127 / 100000 ≤ Real.cos x2 :=
    cos_three (X := 51292 / 100000) (a := 99794463 / 100000000) (b := 99178696 / 100000000)
      (c := 96728274 / 100000000) x20 x2u (le_trans (by norm_num) π3.le) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k1 := half_cos M n148 (show 3 * n1 + 2 ≤ 300 by omega) (by omega) h1
    (by rw [← hx1]; linarith) (by rw [← hx1]; linarith)
  have k2 := half_cos M n248 (show 3 * n2 + 3 ≤ 300 by omega) (by omega) h2
    (by rw [← hx2]; linarith) (by rw [← hx2]; linarith)
  rw [← hx1] at k1
  rw [← hx2] at k2
  have s1 := Real.cos_le_one x1
  have s2 := Real.cos_le_one x2
  set d1 := Real.cos x1 with hd1
  set d2 := Real.cos x2 with hd2
  set C := d1 * d2 with hC
  have Clo : 7576 / 10000 ≤ C := by
    have := mul_le_mul C1 C2 (by norm_num) (by linarith : (0 : ℝ) ≤ d1)
    refine le_trans (by norm_num) this
  have C1' : C ≤ 1 := by
    have := mul_le_mul s1 s2 (by linarith : (0 : ℝ) ≤ d2) zero_le_one
    rw [one_mul] at this
    exact this
  have C0 : 0 < C := by linarith
  -- the product of the two cosines
  have c10 : 0 ≤ c1.val := le_trans (mul_nonneg (by linarith) (by linarith)) k1.2.1
  have c20 : 0 ≤ c2.val := le_trans (mul_nonneg (by linarith) (by linarith)) k2.2.1
  have c12 : c1.val ≤ 2 := by
    have := mul_le_mul (show 1 + 14 * u ≤ 2 by linarith) s1 (by linarith : (0 : ℝ) ≤ d1) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [k1.2.2]
  have c22 : c2.val ≤ 2 := by
    have := mul_le_mul (show 1 + 14 * u ≤ 2 by linarith) s2 (by linarith : (0 : ℝ) ≤ d2) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [k2.2.2]
  have cc0 := mul_nonneg c10 c20
  have cc4 : c1.val * c2.val ≤ 4 := by
    have := mul_le_mul c12 c22 c20 (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have big : (4 : ℝ) ≤ 2 ^ (1000 : ℤ) :=
    le_trans (show (4 : ℝ) ≤ 2 ^ (2 : ℤ) by norm_num) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have B := holds.fields.mul_ok M k1.1 k2.1 (show |c1.val * c2.val| ≤ 2 ^ (1000 : ℤ) by
    rw [abs_of_nonneg cc0]; exact cc4.trans big)
  set b := (M.mul_rn c1 c2).val with hb
  have Bb := abs_le.1 B.2
  rw [abs_of_nonneg cc0] at Bb
  have em := tiny_small
  have em0 := etaMin_pos
  have emu : 4 * etaMin ≤ u := by
    have k : (4 : ℝ) * (1 / 10 ^ 100) ≤ u := by unfold u; norm_num
    exact (mul_le_mul_of_nonneg_left tiny_small (by norm_num)).trans k
  have cc_up : c1.val * c2.val ≤ (1 + 29 * u) * C := by
    have h3 := mul_le_mul k1.2.2 k2.2.2 c20 (mul_nonneg (by linarith) (by linarith : (0 : ℝ) ≤ d1))
    have h4 : (1 + 14 * u) * (1 + 14 * u) ≤ 1 + 29 * u := by
      have : u * u ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (by linarith) hu
      rw [show (1 + 14 * u) * (1 + 14 * u) = 1 + 28 * u + 196 * (u * u) by ring]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 C0.le
    have e : (1 + 14 * u) * d1 * ((1 + 14 * u) * d2) = (1 + 14 * u) * (1 + 14 * u) * C := by rw [hC]; ring
    linarith
  have cc_lo : (1 - 28 * u) * C ≤ c1.val * c2.val := by
    have h3 := mul_le_mul k1.2.1 k2.2.1 (mul_nonneg (by linarith) (by linarith : (0 : ℝ) ≤ d2)) c10
    have h4 : 1 - 28 * u ≤ (1 - 14 * u) * (1 - 14 * u) := by
      rw [show (1 - 14 * u) * (1 - 14 * u) = 1 - 28 * u + 196 * (u * u) by ring]
      linarith [mul_nonneg hu hu]
    have h5 := mul_le_mul_of_nonneg_right h4 C0.le
    have e : (1 - 14 * u) * d1 * ((1 - 14 * u) * d2) = (1 - 14 * u) * (1 - 14 * u) * C := by rw [hC]; ring
    linarith
  have b_up : b ≤ (1 + 33 * u) * C := by
    have h3 : u * (c1.val * c2.val) ≤ u * ((1 + 29 * u) * C) := mul_le_mul_of_nonneg_left cc_up hu
    have h4 : u * ((1 + 29 * u) * C) ≤ u * (2 * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) C0.le) hu
    have h5 : u * (7 / 10) ≤ u * C := mul_le_mul_of_nonneg_left (by linarith) hu
    have e1 : (1 + 29 * u) * C = C + 29 * (u * C) := by ring
    have e2 : (1 + 33 * u) * C = C + 33 * (u * C) := by ring
    have e3 : u * (2 * C) = 2 * (u * C) := by ring
    linarith [Bb.2]
  have b_lo : (1 - 32 * u) * C ≤ b := by
    have h3 : u * (c1.val * c2.val) ≤ u * ((1 + 29 * u) * C) := mul_le_mul_of_nonneg_left cc_up hu
    have h4 : u * ((1 + 29 * u) * C) ≤ u * (2 * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) C0.le) hu
    have h5 : u * (7 / 10) ≤ u * C := mul_le_mul_of_nonneg_left (by linarith) hu
    have e1 : (1 - 28 * u) * C = C - 28 * (u * C) := by ring
    have e2 : (1 - 32 * u) * C = C - 32 * (u * C) := by ring
    have e3 : u * (2 * C) = 2 * (u * C) := by ring
    linarith [Bb.1]
  have b7 : 7 / 10 ≤ b := by
    refine le_trans ?_ b_lo
    have := mul_le_mul (show 99 / 100 ≤ 1 - 32 * u by linarith) Clo (by norm_num : (0 : ℝ) ≤ 7576 / 10000)
      (show (0 : ℝ) ≤ 1 - 32 * u by linarith)
    linarith
  have b0' : 0 < b := by linarith
  have E := one_plus_ten M
  set e := (one_plus M (1 / 10 ^ 10)).val with he
  have e1 : 1 ≤ e := by
    have : 3 * u ≤ 1 / 10 ^ 10 := by unfold u; norm_num
    linarith [E.2.1]
  have e2 : e ≤ 11 / 10 := by
    have h3 : (1 : ℝ) + 1 / 10 ^ 10 + 3 * (1 / 10 ^ 15) ≤ 11 / 10 := by norm_num
    linarith [E.2.2]
  have e0 : 0 ≤ e := by linarith
  have eb : |e / b| ≤ 2 := by
    rw [abs_of_nonneg (div_nonneg e0 b0'.le), div_le_iff₀ b0']
    linarith
  have F := holds.fields.div_ok M E.1 B.1 (by rw [← hb]; exact b0'.ne') (by
    rw [← he, ← hb]
    exact eb.trans (le_trans (show (2 : ℝ) ≤ 4 by norm_num) big))
  have Fb := abs_le.1 F.2
  rw [← he, ← hb, abs_of_nonneg (div_nonneg e0 b0'.le)] at Fb
  have eb0 : 0 ≤ e / b := div_nonneg e0 b0'.le
  have eb2 : e / b ≤ 2 := (le_abs_self _).trans eb
  have ueb : u * (e / b) ≤ u * 2 := mul_le_mul_of_nonneg_left eb2 hu
  refine ⟨F.1, ?_, ?_⟩
  · -- from below
    have h3 : (1 + 995 / 10 ^ 13) / C ≤ e / b := by
      rw [div_le_div_iff₀ C0 b0']
      have h4 : (1 + 995 / 10 ^ 13) * b ≤ (1 + 995 / 10 ^ 13) * ((1 + 33 * u) * C) :=
        mul_le_mul_of_nonneg_left b_up (by norm_num)
      have h5 : (1 + 995 / 10 ^ 13) * (1 + 33 * u) ≤ e := by
        refine le_trans ?_ E.2.1
        unfold u; norm_num
      have h6 := mul_le_mul_of_nonneg_right h5 C0.le
      have e3 : (1 + 995 / 10 ^ 13) * ((1 + 33 * u) * C) = (1 + 995 / 10 ^ 13) * (1 + 33 * u) * C := by ring
      linarith
    have h7 : (1 + 99 / 10 ^ 12) / C + 3 * u ≤ (1 + 995 / 10 ^ 13) / C := by
      rw [div_add' _ _ _ C0.ne', div_le_div_iff_of_pos_right C0]
      have h8 : 3 * u * C ≤ 3 * u * 1 := mul_le_mul_of_nonneg_left C1' (by linarith)
      have h9 : (1 + 99 / 10 ^ 12) + 3 * u * 1 ≤ 1 + 995 / 10 ^ 13 := by unfold u; norm_num
      linarith
    linarith [Fb.1]
  · have h3 : e / b ≤ 1319999 / 1000000 := by
      rw [div_le_iff₀ b0']
      have h4 : (1 - 32 * u) * (7576 / 10000) ≤ b :=
        le_trans (mul_le_mul_of_nonneg_left Clo (by linarith)) b_lo
      have h5 : e ≤ 1319999 / 1000000 * ((1 - 32 * u) * (7576 / 10000)) := by
        refine E.2.2.trans ?_
        unfold u; norm_num
      exact h5.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
    have h6 : u * 2 + etaMin ≤ 1 / 10 ^ 7 := by
      have k : u * 2 + 1 / 10 ^ 100 ≤ 1 / 10 ^ 7 := by unfold u; norm_num
      exact (add_le_add (le_refl (u * 2)) tiny_small).trans k
    linarith [Fb.2]

end models.cell_models
