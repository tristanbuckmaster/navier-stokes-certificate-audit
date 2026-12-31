import Audit.Common.Lengths.PartCRho
import Audit.Common.Lengths.PartCTorus

/-!
# Part C: the middles from above, and `TorusStatement`

`MiddlesAbove` of `torus_size` from `MiddlesRun` (`above_of_run`): the norms and rests that `ball_product` uses are not
much larger than the exact norms, in a run of the norm kernels **without a report**. With `PartCTorus.lean` this proves
`TorusStatement` (`torusStatement`). `above` is asked only for amplitudes whose radii are finite and at most `2^400`:
`torus_size` needs no more, and with a radius `+∞` the norm of the radii is not finite.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common arith.kernels.balls orbit.tables
open arith.kernels.exact_arith arith.kernels.residue_product

namespace Common.Lengths.PartC

variable (M : ArithModel)

/-! ### One row of `NormRun` -/

/-- The exponent of `store_row_norm` is never far above what the norm allows: `2^-s ≤ 2^-20 norm + 2^-24`. -/
private lemma exp_small (nrm : Float64Val) (fin : nrm.IsFin) (v0 : 0 ≤ nrm.val) (top : nrm.val ≤ 2 ^ (400 : ℤ))
    (floor : nrm.val ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ nrm.val) (sq : Float64Val) (bits : ℤ) (bits_lo : 24 ≤ bits)
    (same : (store_row_norm M sq bits).norm = nrm) :
    (2 : ℝ) ^ (-(store_row_norm M sq bits).row_exp) ≤ 2 ^ (-20 : ℤ) * nrm.val + 2 ^ (-24 : ℤ) := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have nrm_eq : dsqrt_ru M sq = nrm := by rw [store_row_norm_def] at same; exact same
  have base : (2 : ℝ) ^ (-bits) ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have nn : 0 ≤ (2 : ℝ) ^ (-20 : ℤ) * nrm.val := mul_nonneg (by positivity) v0
  rw [store_row_norm_def]
  dsimp only
  rw [nrm_eq]
  split
  case isFalse => linarith
  case isTrue h =>
    obtain ⟨pos, -⟩ := h
    have c : IsFloat64 (1 + (2 : ℝ) ^ (-10 : ℤ)) := by
      have e : (1 : ℝ) + 2 ^ (-10 : ℤ) = ((1025 : ℤ) : ℝ) * 2 ^ (-10 : ℤ) := by norm_num
      refine ⟨by rw [e]; exact isFloat64Unbounded_dyadic (by norm_num) (by norm_num), ?_⟩
      rw [abs_of_pos (by positivity)]
      exact le_trans (by norm_num) two_le_omegaMax
    have ex : exactly (1 + (2 : ℝ) ^ (-10 : ℤ)) = .finite _ c := dif_pos c
    have vpos : 0 < nrm.val := by
      obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fin
      rw [ea] at pos ⊢
      exact pos
    have large := floor vpos.ne'
    have cv : Up (exactly (1 + (2 : ℝ) ^ (-10 : ℤ))) (1 + 2 ^ (-10 : ℤ)) := by
      rw [ex]; exact up_finite (by positivity)
    have prod : nrm.val * (1 + 2 ^ (-10 : ℤ)) ≤ big := by
      refine big_of ((mul_le_mul top (show (1 : ℝ) + 2 ^ (-10 : ℤ) ≤ 2 by norm_num) (by positivity)
        (by positivity)).trans ?_)
      rw [mul_comm]
      exact two_mul_le (k := 1) (by norm_num) (by positivity) le_rfl (by norm_num)
    have w := (mul_ru_up M (up_self fin v0) cv prod).1
    obtain ⟨wv, wh, hw⟩ := exists_finite_of_isFin w.1
    have wb : wv ≤ (1 + 2 * u) * (nrm.val * (1 + 2 ^ (-10 : ℤ))) + etaMin := by
      have := w.2.2; rwa [hw] at this
    have w0 : 0 ≤ wv := by
      have := w.2.1; rwa [hw] at this
    have w2 : wv ≤ 2 * nrm.val := by
      have a : (1 + 2 * u) * (1 + 2 ^ (-10 : ℤ)) ≤ (3 : ℝ) / 2 := by
        have := mul_le_mul (show 1 + 2 * u ≤ 11 / 10 by linarith) (show (1 : ℝ) + 2 ^ (-10 : ℤ) ≤ 11 / 10 by norm_num)
          (by positivity) (by norm_num)
        exact this.trans (by norm_num)
      have b := mul_le_mul_of_nonneg_right a v0
      have e : etaMin ≤ nrm.val / 2 := by
        have h1 : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
        have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-537 : ℤ) / 2 := by
          have : (2 : ℝ) ^ (-537 : ℤ) / 2 = 2 ^ (-538 : ℤ) := by
            rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        linarith
      calc wv ≤ (1 + 2 * u) * (nrm.val * (1 + 2 ^ (-10 : ℤ))) + etaMin := wb
        _ = (1 + 2 * u) * (1 + 2 ^ (-10 : ℤ)) * nrm.val + etaMin := by ring
        _ ≤ 3 / 2 * nrm.val + nrm.val / 2 := add_le_add b e
        _ = 2 * nrm.val := by ring
    rw [hw]
    set E := exp_field (.finite wv wh) with hE
    have key : (2 : ℝ) ^ (max (-340) (E - 1022)) ≤ 2 ^ (-340 : ℤ) + 2 * wv := by
      have p : (0 : ℝ) < 2 ^ (-340 : ℤ) := by positivity
      have field : E - 1022 ≤ -340 ∨ (2 : ℝ) ^ (E - 1022) ≤ 2 * wv := by
        rw [hE]
        simp only [exp_field, abs_of_nonneg w0]
        split
        · exact Or.inl (by norm_num)
        · rename_i h
          have wpos : 0 < wv := lt_of_lt_of_le (by positivity) (not_lt.1 h)
          right
          have l := Int.zpow_log_le_self (b := 2) (R := ℝ) (by norm_num) wpos
          have e : Int.log 2 wv + 1023 - 1022 = 1 + Int.log 2 wv := by ring
          rw [e, zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by norm_num)
      rcases le_total (E - 1022) (-340) with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]
        rcases field with f | f
        · have : E - 1022 = -340 := le_antisymm f h
          rw [this]; linarith
        · linarith
    have split : (2 : ℝ) ^ (-(bits - max (-340) (E - 1022))) = 2 ^ (max (-340) (E - 1022)) * 2 ^ (-bits) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
    rw [split]
    refine (mul_le_mul key base (by positivity) (add_nonneg (by positivity) (by linarith))).trans ?_
    have a : (2 : ℝ) ^ (-340 : ℤ) * 2 ^ (-24 : ℤ) ≤ 2 ^ (-24 : ℤ) :=
      mul_le_of_le_one_left (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    have b : 2 * wv * (2 : ℝ) ^ (-24 : ℤ) ≤ 2 ^ (-20 : ℤ) * nrm.val := by
      have h := mul_le_mul_of_nonneg_right (show 2 * wv ≤ 4 * nrm.val by linarith)
        (show (0 : ℝ) ≤ 2 ^ (-24 : ℤ) by positivity)
      have e : 4 * nrm.val * (2 : ℝ) ^ (-24 : ℤ) = 2 ^ (-22 : ℤ) * nrm.val := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num,
          show (2 : ℝ) ^ (-22 : ℤ) = 2 ^ (2 : ℤ) * 2 ^ (-24 : ℤ) by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num]
        ring
      have f := mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ (-22 : ℤ) ≤ 2 ^ (-20 : ℤ) from
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)) v0
      linarith
    rw [add_mul]; linarith

/-- `row_rho` and the last division, from above. -/
private lemma rest_up (partial_ : ℤ → Float64Val) (n_part : ℕ) (nrm : Float64Val) (i : ℕ) (_nfin : nrm.IsFin)
    {s : ℤ} {N rho : ℝ} (N0 : 0 ≤ N)
    (up : Up ((List.range n_part).foldl (fun rho k => M.add_ru rho (partial_ (i * n_part + k))) float64Zero) rho)
    (small : rho ≤ (1 + 1 / 10 ^ 8) * ((2 : ℝ) ^ s) ^ 2 * N ^ 2 + 2 ^ (-720 : ℤ))
    (normb : nrm.val ≤ 1000001 / 1000000 * N + 2 ^ (-300 : ℤ)) (s_lo : -480 ≤ s) (s_hi : s ≤ 480)
    (inv : (2 : ℝ) ^ (-s) ≤ 2 ^ (-20 : ℤ) * nrm.val + 2 ^ (-24 : ℤ))
    (top : N ≤ 2 ^ (410 : ℤ)) :
    Up (M.mul_ru (row_rho M partial_ n_part nrm i) (pow2i (-s))) (21 / 10 * N + 2 ^ (-300 : ℤ)) := by
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  set r := (List.range n_part).foldl (fun rho k => M.add_ru rho (partial_ (i * n_part + k))) float64Zero with hr
  have two_s : (0 : ℝ) < 2 ^ s := by positivity
  have two_ms : (0 : ℝ) < 2 ^ (-s) := by positivity
  have inv1 : (2 : ℝ) ^ s * 2 ^ (-s) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have e500 : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have e360 : (0 : ℝ) < 2 ^ (-360 : ℤ) := by positivity
  have eta500 : etaMin ≤ (2 : ℝ) ^ (-500 : ℤ) := by
    have : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
    rw [this]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have r0 := up.nonneg
  have sN : (2 : ℝ) ^ s * N ≤ 2 ^ (890 : ℤ) := by
    refine (mul_le_mul (zpow_le_zpow_right₀ (by norm_num) s_hi) top N0 (by positivity)).trans_eq ?_
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have sN0 : 0 ≤ (2 : ℝ) ^ s * N := mul_nonneg two_s.le N0
  -- the root
  have root : Real.sqrt r.val ≤ (1 + 1 / 10 ^ 8) * (2 ^ s * N) + 2 ^ (-360 : ℤ) := by
    have y0 : 0 ≤ (1 + 1 / 10 ^ 8) * (2 ^ s * N) + 2 ^ (-360 : ℤ) := by positivity
    rw [Real.sqrt_le_left y0]
    refine (up.2.2.trans small).trans ?_
    have a : (1 + 1 / 10 ^ 8) * ((2 : ℝ) ^ s) ^ 2 * N ^ 2 ≤ ((1 + 1 / 10 ^ 8) * (2 ^ s * N)) ^ 2 := by
      have e : ((1 + 1 / 10 ^ 8) * ((2 : ℝ) ^ s * N)) ^ 2 =
          (1 + 1 / 10 ^ 8) ^ 2 * (((2 : ℝ) ^ s) ^ 2 * N ^ 2) := by ring
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have b : (2 : ℝ) ^ (-720 : ℤ) = ((2 : ℝ) ^ (-360 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have c : 0 ≤ 2 * ((1 + 1 / 10 ^ 8) * (2 ^ s * N)) * 2 ^ (-360 : ℤ) := by positivity
    rw [add_sq, b]; linarith
  have big880 : (2 : ℝ) ^ (890 : ℤ) * 4 + 4 ≤ big := by
    refine big_of (two_add (a := 892) ?_ (le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℤ)) (two_le (by norm_num)))
      (by norm_num))
    rw [mul_comm]
    exact two_mul_le (k := 2) (by norm_num) (by positivity) le_rfl (by norm_num)
  have e360_1 : (2 : ℝ) ^ (-360 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have e500_1 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  set Y := (1 + 1 / 10 ^ 7) * (2 ^ s * N) + 2 * 2 ^ (-360 : ℤ) with hY
  have rho_up' : Up (row_rho M partial_ n_part nrm i) Y := by
    classical
    have Y0 : 0 ≤ Y := by rw [hY]; positivity
    unfold row_rho
    rw [← hr]
    dsimp only
    split
    · obtain ⟨v, hv, e⟩ := exists_finite_of_isFin up.1
      have v0 : 0 ≤ v := by have := up.2.1; rwa [e] at this
      have d : dsqrt_ru M r = roundRUVal M.ru M.ru_mem (Real.sqrt v) := by rw [e]; exact if_pos v0
      have rv : r.val = v := by rw [e]; rfl
      rw [rv] at root
      have rootbig : Real.sqrt v ≤ big := by
        refine root.trans ?_
        have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) + 1 / 10 ^ 8 ≤ 2 by norm_num) sN0
        have h3 : 2 * (2 : ℝ) ^ (890 : ℤ) + 1 ≤ big :=
          big_of (two_add (a := 891) (two_mul_le (k := 1) (by norm_num) (by positivity) le_rfl (by norm_num))
            (one_le_zpow₀ (by norm_num) (by norm_num)) (by norm_num))
        generalize (2 : ℝ) ^ (-360 : ℤ) = q at *
        generalize (2 : ℝ) ^ (890 : ℤ) = P at *
        generalize (2 : ℝ) ^ s * N = X at *
        linarith only [h2, h3, sN, e360_1]
      have q := (ru_fin M (Real.sqrt_nonneg v) rootbig).1
      rw [← d] at q
      have tail : Up (if Float64Val.lt float64Zero r then pow2i (-500) else float64Zero) (2 ^ (-500 : ℤ)) := by
        split
        · obtain ⟨pf, pv⟩ := pow2i_val (e := -500) (by norm_num) (by norm_num)
          exact ⟨pf, by rw [pv]; exact e500.le, pv.le⟩
        · exact up_zero.mono e500.le
      have qb : (1 + 2 * u) * Real.sqrt v + etaMin ≤
          (1 + 2 * u) * ((1 + 1 / 10 ^ 8) * (2 ^ s * N) + 2 ^ (-360 : ℤ)) + etaMin :=
        add_le_add (mul_le_mul_of_nonneg_left root (by linarith)) le_rfl
      have q' := q.mono qb
      have sumbig : (1 + 2 * u) * ((1 + 1 / 10 ^ 8) * (2 ^ s * N) + 2 ^ (-360 : ℤ)) + etaMin + 2 ^ (-500 : ℤ) ≤
          big := by
        have a : (1 + 2 * u) * ((1 + 1 / 10 ^ 8) * (2 ^ s * N) + 2 ^ (-360 : ℤ)) ≤
            2 * (2 * (2 ^ s * N) + 1) :=
          mul_le_mul (by linarith) (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) sN0) e360_1)
            (by positivity) (by norm_num)
        linarith [eta_le_one]
      refine (add_ru_up M q' tail sumbig).1.mono ?_
      have k1 : (1 + 2 * u) * (1 + 2 * u) * (1 + 1 / 10 ^ 8) ≤ 1 + 1 / 10 ^ 7 := by
        have : (1 + 2 * u) * (1 + 2 * u) ≤ (1 + 2 * (1 / 10 ^ 15)) * (1 + 2 * (1 / 10 ^ 15)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
      have m1 := mul_le_mul_of_nonneg_right k1 sN0
      have k2 : (1 + 2 * u) * (1 + 2 * u) ≤ 11 / 10 := by
        have : (1 + 2 * u) * (1 + 2 * u) ≤ (1 + 2 * (1 / 10 ^ 15)) * (1 + 2 * (1 / 10 ^ 15)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        exact this.trans (by norm_num)
      have m2 := mul_le_mul_of_nonneg_right k2 e360.le
      have t : (1 + 2 * u) * (etaMin + 2 ^ (-500 : ℤ)) + etaMin ≤ 4 * 2 ^ (-500 : ℤ) := by
        have := mul_le_mul (show 1 + 2 * u ≤ 11 / 10 by linarith) (add_le_add eta500 le_rfl)
          (add_nonneg η0.le e500.le) (by norm_num)
        linarith
      have t2 : 4 * (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / 2 * 2 ^ (-360 : ℤ) := by
        have : (2 : ℝ) ^ (-360 : ℤ) = 2 ^ (140 : ℤ) * 2 ^ (-500 : ℤ) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        rw [this]
        have c : (4 : ℝ) ≤ 1 / 2 * 2 ^ (140 : ℤ) := by norm_num
        have := mul_le_mul_of_nonneg_right c e500.le
        linarith
      have x : (1 + 2 * u) * ((1 + 2 * u) * ((1 + 1 / 10 ^ 8) * (2 ^ s * N) + 2 ^ (-360 : ℤ)) + etaMin +
            2 ^ (-500 : ℤ)) + etaMin =
          (1 + 2 * u) * (1 + 2 * u) * (1 + 1 / 10 ^ 8) * (2 ^ s * N) +
            (1 + 2 * u) * (1 + 2 * u) * 2 ^ (-360 : ℤ) +
            ((1 + 2 * u) * (etaMin + 2 ^ (-500 : ℤ)) + etaMin) := by ring
      rw [x, hY]
      linarith
    · rename_i h
      have rz : r.val = 0 := by
        have h' : ¬Float64Val.lt float64Zero r := fun c => h (Or.inl c)
        obtain ⟨v, hv, e⟩ := exists_finite_of_isFin up.1
        have v0 : 0 ≤ v := by have := up.2.1; rwa [e] at this
        rw [e] at h' ⊢
        change ¬(0 : ℝ) < v at h'
        exact le_antisymm (not_lt.1 h') v0
      exact ⟨up.1, up.2.1, rz ▸ Y0⟩
  obtain ⟨pf, pv⟩ := pow2i_val (e := -s) (by omega) (by omega)
  have P : Up (pow2i (-s)) (2 ^ (-s)) := ⟨pf, by rw [pv]; exact two_ms.le, pv.le⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  -- the product with the inverse scale
  have key : Y * 2 ^ (-s) ≤ (1 + 1 / 10 ^ 7) * N + 2 * 2 ^ (-360 : ℤ) * (2 ^ (-20 : ℤ) * nrm.val + 2 ^ (-24 : ℤ)) := by
    have e : Y * 2 ^ (-s) = (1 + 1 / 10 ^ 7) * N * (2 ^ s * 2 ^ (-s)) + 2 * 2 ^ (-360 : ℤ) * 2 ^ (-s) := by
      rw [hY]; ring
    rw [e, inv1, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left inv (by positivity))
  have e300 : (0 : ℝ) < 2 ^ (-300 : ℤ) := by positivity
  have small2 : 2 * (2 : ℝ) ^ (-360 : ℤ) * (2 ^ (-20 : ℤ) * nrm.val + 2 ^ (-24 : ℤ)) ≤
      1 / 10 ^ 7 * N + 1 / 4 * 2 ^ (-300 : ℤ) := by
    have c : 2 * (2 : ℝ) ^ (-360 : ℤ) * 2 ^ (-20 : ℤ) ≤ 1 / 10 ^ 8 := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      refine (two_mul_le (k := 1) (b := -30) (by norm_num) (by positivity) le_rfl (by norm_num)).trans ?_
      norm_num
    have c0 : (0 : ℝ) ≤ 2 * 2 ^ (-360 : ℤ) * 2 ^ (-20 : ℤ) := by positivity
    have d : 2 * (2 : ℝ) ^ (-360 : ℤ) * 2 ^ (-24 : ℤ) ≤ 1 / 8 * 2 ^ (-300 : ℤ) := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (1 / 8 : ℝ) = 2 ^ (-3 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact two_mul_le (k := 1) (by norm_num) (by positivity) le_rfl (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left normb c0
    have h2 := mul_le_mul_of_nonneg_right c (show 0 ≤ 1000001 / 1000000 * N + 2 ^ (-300 : ℤ) by positivity)
    have e : 2 * (2 : ℝ) ^ (-360 : ℤ) * (2 ^ (-20 : ℤ) * nrm.val + 2 ^ (-24 : ℤ)) =
        2 * 2 ^ (-360 : ℤ) * 2 ^ (-20 : ℤ) * nrm.val + 2 * 2 ^ (-360 : ℤ) * 2 ^ (-24 : ℤ) := by ring
    rw [e]; linarith
  have total : Y * 2 ^ (-s) ≤ (1 + 2 / 10 ^ 7) * N + 1 / 4 * 2 ^ (-300 : ℤ) := by linarith
  have e300_1 : (2 : ℝ) ^ (-300 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have yp : Y * 2 ^ (-s) ≤ big := by
    refine total.trans ?_
    have a : (1 + 2 / 10 ^ 7) * N ≤ 2 * 2 ^ (410 : ℤ) := mul_le_mul (by norm_num) top N0 (by norm_num)
    have b : 2 * (2 : ℝ) ^ (410 : ℤ) + 1 ≤ big :=
      big_of (two_add (a := 411) (two_mul_le (k := 1) (by norm_num) (by positivity) le_rfl (by norm_num))
        (one_le_zpow₀ (by norm_num) (by norm_num)) (by norm_num))
    have c : (0 : ℝ) ≤ 2 ^ (-300 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-300 : ℤ) = q at *
    generalize (2 : ℝ) ^ (410 : ℤ) = P at *
    linarith only [a, b, c, e300_1]
  refine (mul_ru_up M rho_up' P yp).1.mono ?_
  have h := mul_le_mul (show 1 + 2 * u ≤ 1 + 2 * (1 / 10 ^ 15) by linarith) total
    (mul_nonneg Y0 two_ms.le) (by positivity)
  have eta300 : etaMin ≤ 1 / 4 * (2 : ℝ) ^ (-300 : ℤ) := by
    have : etaMin = (2 : ℝ) ^ (-1074 : ℤ) := by unfold etaMin; norm_num
    rw [this, show (1 / 4 : ℝ) = 2 ^ (-2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have x : (1 + 2 * (1 / 10 ^ 15)) * ((1 + 2 / 10 ^ 7) * N + 1 / 4 * 2 ^ (-300 : ℤ)) =
      (1 + 2 * (1 / 10 ^ 15)) * (1 + 2 / 10 ^ 7) * N +
        (1 + 2 * (1 / 10 ^ 15)) * (1 / 4 * 2 ^ (-300 : ℤ)) := by ring
  have y : (1 + 2 * (1 / 10 ^ 15)) * (1 + 2 / 10 ^ 7) * N ≤ 21 / 10 * N :=
    mul_le_mul_of_nonneg_right (by norm_num) N0
  linarith

/-- What `NormRun` gives for a complex matrix, from above. -/
lemma normAbove_of_run {n K : ℕ} {a : Fin n → Fin K → ComplexBall} {D : Rows} (W : WordRows a D)
    (hK : K ≤ 40401) {norm rest : Fin n → Float64Val} (run : NormRun M D norm rest) (i : Fin n) :
    NormAbove (norm i) (rest i) (wordNorm (a i)) := by
  obtain ⟨g, bits, basis, root, beforeR, beforeN, beforeQ, aN, aR, aQ, rows, -, hD, ⟨bits_lo, bits_hi⟩, -, padded,
    inner, -, -, -, -, -, kernel, ints, rests, isSome, sameExp, ⟨noN, -⟩, out⟩ := run
  have u0 := u_nonneg
  have u1 := u_tiny
  have η0 := eta_pos'
  have hi : (i : ℕ) < g.n_rows := rows.symm ▸ i.isLt
  have W' := W
  obtain ⟨nv, noexp, -, l, low, -⟩ := W
  have len : D.n_vals ≤ 2 ^ 17 := by
    rw [nv]
    have h : K * 2 ≤ 80802 := by omega
    exact h.trans (by norm_num)
  have g_noexp : g.inner_exp = none := by rw [← hD] at noexp; exact noexp
  have g_lo : g.has_lo = true := by
    rw [← hD] at low
    change (if g.has_lo then some beforeR.lo else none) = some l at low
    cases h : g.has_lo with
    | true => rfl
    | false => simp [h] at low
  have g_len : g.n_inner = D.n_vals := by
    rw [← hD]
    change g.n_inner = g.n_inner * parts false
    simp [parts]
  rw [hD] at kernel
  obtain ⟨nfin, n0, words, floor, ntop, wnorm, s, st, sexp, moderate⟩ := words_of_kernel M D noexp (bits : ℤ)
    (by omega) (by omega) beforeN aN kernel noN hi
  have up := row_norms_up M D noexp (bits : ℤ) beforeN aN kernel len hi _ words
  unfold NormUp at up
  rw [norm_of_words W' i] at up
  set N := wordNorm (a i) with hN
  have N0 : 0 ≤ N := Real.sqrt_nonneg _
  have normb : (aN.norm i).val ≤ 1000001 / 1000000 * N + 2 ^ (-300 : ℤ) := up.2.2
  obtain ⟨o1, o2⟩ := out i
  refine ⟨?_, ?_⟩
  · rw [o1]
    refine up.mono (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) N0) le_rfl)
  -- the exponent of the row
  obtain ⟨moder, -⟩ := st
  obtain ⟨-, below, -, -, sabs⟩ := moder moderate
  obtain ⟨e, he⟩ : ∃ e, aN.row_exp = some e := Option.isSome_iff_exists.1 isSome
  have row : g.row_exp i = s := (sameExp e he i hi).trans (sexp e he)
  have s_lo : -480 ≤ s := (abs_le.1 sabs).1
  have s_hi : s ≤ 480 := (abs_le.1 sabs).2
  have two_s : (0 : ℝ) < 2 ^ s := by positivity
  set x : ℕ → ℝ := fun a => |D.h i a| + |D.l i a| with hx
  have scaled : (aN.norm i).val * 2 ^ s ≤ 2 ^ (124 : ℤ) := by
    refine le_of_lt (lt_of_lt_of_le below ?_)
    refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
    exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast bits_hi)
  have entries : ∀ a < g.n_inner, (beforeR.hi (i * g.ld + a)).IsFin ∧ (beforeR.lo (i * g.ld + a)).IsFin ∧
      |(beforeR.hi (i * g.ld + a)).val| + |(beforeR.lo (i * g.ld + a)).val| = x a ∧ x a ≤ 2 ^ (400 : ℤ) ∧
      (2 : ℝ) ^ s * x a ≤ 2 ^ (124 : ℤ) := by
    intro a ha
    rw [g_len] at ha
    obtain ⟨⟨fh, fl⟩, -, xb⟩ := words a ha
    have eh : D.high i a = beforeR.hi (i * g.ld + a) := by rw [← hD]; rfl
    have el : D.low i = some fun a : ℕ => beforeR.lo (i * g.ld + a) := by
      rw [← hD]
      unfold Rows.low RowIntegerArgs.rows
      simp only [g_lo, if_true]
      rfl
    refine ⟨eh ▸ fh, fl _ el, ?_, xb, ?_⟩
    · simp only [hx, Rows.h, Rows.l, eh, el, low_val]
    · rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (wnorm a ha) two_s.le).trans scaled
  have glen80 : g.n_inner ≤ 80802 := by rw [g_len, nv]; omega
  have cover : g.n_inner ≤ (g.inner_padded + 511) / 512 * 512 := by omega
  have written : ∀ k < (g.inner_padded + 511) / 512, aR.partial_ (i * ((g.inner_padded + 511) / 512 : ℕ) + k) =
      warp_sum_ru M (fun lane => thread_rest_sq M false g beforeR i k lane.val) 0 := by
    intro k hk
    rw [row_integers_def] at ints
    obtain ⟨-, -, -, wp⟩ := ints
    exact written_partial M wp (by omega) hi hk
  obtain ⟨rho, rhoUp, rhoLe⟩ := rho_up M g beforeR g_noexp g_lo i row s_lo s_hi x entries glen80 aR.partial_
    ((g.inner_padded + 511) / 512) cover written
  have N2 : ∑ a ∈ Finset.range g.n_inner, x a ^ 2 = N ^ 2 := by
    have h := norm_of_words W' i
    rw [← g_len] at h
    rw [hN, ← h, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [N2] at rhoLe
  have rest_eq : aQ.rest i = M.mul_ru (row_rho M aR.partial_ ((g.inner_padded + 511) / 512) (aN.norm i) i)
      (pow2i (-s)) := by
    rw [← rests, row_rests_def]
    have c : ((i : ℕ) < g.n_rows ∧ (i : ℕ) < (g.n_rows + 127) / 128 * 128) ∧
        ¬(480 < g.row_exp i ∨ g.row_exp i < -480) := by
      refine ⟨⟨hi, by omega⟩, ?_⟩
      rw [row]; omega
    dsimp only
    rw [if_pos c, row]
  rw [o2, rest_eq]
  have small := exp_small M (aN.norm i) nfin n0 ntop floor
  -- the store: the exponent that `rest` is divided by
  have store_s : (2 : ℝ) ^ (-s) ≤ 2 ^ (-20 : ℤ) * (aN.norm i).val + 2 ^ (-24 : ℤ) := by
    have all : ∃ sq : Float64Val, (store_row_norm M sq bits).norm = aN.norm i ∧
        (store_row_norm M sq bits).row_exp = s := by
      rcases kernel with ⟨blocks, enough, run⟩ | run
      · rw [row_norms_by_warp_def] at run
        have w : (i : ℕ) < g.n_rows ∧ (i : ℕ) < blocks * 4 := ⟨hi, by omega⟩
        refine ⟨warp_sum_ru M (fun lane => D.square_sum M i lane.val 32) 0, ?_, ?_⟩
        · rw [← run]
          exact (if_pos w).symm
        · have h : e i = (store_row_norm M (warp_sum_ru M (fun lane => D.square_sum M i lane.val 32) 0) bits).row_exp := by
            rw [← run] at he
            dsimp only at he
            obtain ⟨e0, -, he⟩ := Option.map_eq_some_iff.1 he
            rw [← he]
            exact if_pos w
          rw [← h]; exact sexp e he
      · rw [row_norms_by_block_def] at run
        obtain ⟨sq, -, run⟩ := Prog.mem_bind.1 run
        rw [Prog.mem_pure] at run
        refine ⟨sq ⟨i, hi⟩, ?_, ?_⟩
        · rw [run]
          dsimp only
          rw [dif_pos hi]
        · have h : e i = (store_row_norm M (sq ⟨i, hi⟩) bits).row_exp := by
            rw [run] at he
            dsimp only at he
            obtain ⟨e0, -, he⟩ := Option.map_eq_some_iff.1 he
            rw [← he]
            exact dif_pos hi
          rw [← h]; exact sexp e he
    obtain ⟨sq, hn, hs⟩ := all
    have h := small sq bits (by omega) hn
    rwa [hs] at h
  have Ntop : N ≤ 2 ^ (410 : ℤ) := by
    have h : N ^ 2 ≤ (2 ^ (410 : ℤ)) ^ 2 := by
      rw [← N2]
      refine (Finset.sum_le_card_nsmul _ _ ((2 ^ (400 : ℤ)) ^ 2) fun a ha => ?_).trans ?_
      · obtain ⟨-, -, -, xb, -⟩ := entries a (Finset.mem_range.1 ha)
        exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) xb 2
      · rw [Finset.card_range, nsmul_eq_mul]
        have : (g.n_inner : ℝ) ≤ 2 ^ (17 : ℤ) := by
          have : (g.n_inner : ℝ) ≤ 80802 := by exact_mod_cast glen80
          exact this.trans (by norm_num)
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact two_le (by norm_num)
    exact (pow_le_pow_iff_left₀ N0 (by positivity) two_ne_zero).1 h
  exact rest_up M aR.partial_ ((g.inner_padded + 511) / 512) (aN.norm i) i nfin N0 rhoUp rhoLe normb s_lo s_hi store_s
    Ntop

/-- `row_norms` of a real matrix of finite radii, from above. -/
lemma radUp_of_run {n K : ℕ} {a : Fin n → Fin K → ComplexBall} (hK : K ≤ 40401)
    (finite : ∀ i t, (a i t).rad.IsFin ∧ |(a i t).rad.val| ≤ 2 ^ (400 : ℤ)) {norm : Fin n → Float64Val}
    (run : RadRun M (fun i t => (a i t).rad) norm) (i : Fin n) :
    Up (norm i) (1001 / 1000 * radNorm (a i) + 2 ^ (-300 : ℤ)) := by
  obtain ⟨D, bits, beforeN, aN, nv, lo, noexp, high, kernel, out⟩ := run
  have len : D.n_vals ≤ 2 ^ 17 := by
    rw [nv]
    have h : K ≤ 40401 := hK
    exact h.trans (by norm_num)
  set size : ℕ → ℝ := fun b => if h : b < K then |(a i ⟨b, h⟩).rad.val| else 0 with hsize
  have words : Words D i size := by
    intro b hb
    have bK : b < K := nv ▸ hb
    have eh : D.high i b = (a i ⟨b, bK⟩).rad := high i ⟨b, bK⟩
    have el : D.low i = none := by unfold Rows.low; rw [lo]; rfl
    have es : size b = |(a i ⟨b, bK⟩).rad.val| := dif_pos bK
    refine ⟨⟨eh ▸ (finite i ⟨b, bK⟩).1, fun l hl => ?_⟩, le_of_eq ?_, es ▸ (finite i ⟨b, bK⟩).2⟩
    · rw [el] at hl; cases hl
    · rw [es]
      unfold Rows.h Rows.l
      rw [eh, el]
      simp [low_val]
  have up := row_norms_up M D noexp bits beforeN aN kernel len i.isLt size words
  unfold NormUp at up
  have e : Real.sqrt (∑ b ∈ Finset.range D.n_vals, size b ^ 2) = radNorm (a i) := by
    unfold radNorm
    rw [nv, ← Fin.sum_univ_eq_sum_range (fun b => size b ^ 2)]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have es : size t = |(a i t).rad.val| := dif_pos t.isLt
    rw [es, sq_abs]
  rw [e] at up
  rw [out i]
  exact up.mono (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) le_rfl)

/-! ### `above`, and the statement -/

/-- **`above` of `TorusOk`** for amplitudes with finite radii of at most `2^400`. -/
theorem above_of_run {n S K : ℕ} (hK : K ≤ 40401) {a : Fin n → Fin K → ComplexBall} {b : Fin S → Fin K → ComplexBall}
    {o : orbit.torus.Middles n S} (run : MiddlesRun M a b o)
    (finite_a : ∀ i t, (a i t).rad.IsFin ∧ |(a i t).rad.val| ≤ 2 ^ (400 : ℤ))
    (finite_b : ∀ i t, (b i t).rad.IsFin ∧ |(b i t).rad.val| ≤ 2 ^ (400 : ℤ)) : MiddlesAbove M a b o := by
  obtain ⟨finite, ⟨Da, Db, na, ra, nb, rb, Wa, Wb, Na, Nb, r1, c1, r2, c2⟩, radA, radB⟩ := run
  exact ⟨finite, ⟨na, ra, nb, rb, fun i => normAbove_of_run M Wa hK Na i, fun j => normAbove_of_run M Wb hK Nb j,
    r1, c1, r2, c2⟩, fun i => radUp_of_run M hK finite_a radA i, fun j => radUp_of_run M hK finite_b radB j⟩

/-- **Part C, first statement: proved.** -/
theorem torusStatement : TorusStatement := by
  intro M T data
  have radE := rad_roots_of_tight M data
  have h1 := fun a => (tight_roots M data.roots1 a).1
  have h2 := fun a => (tight_roots M data.roots2 a).1
  have small1 := fun a => And.intro (tight_roots M data.roots1 a).2.1 (tight_roots M data.roots1 a).2.2.1
  have small2 := fun a => And.intro (tight_roots M data.roots2 a).2.1 (tight_roots M data.roots2 a).2.2.1
  refine ⟨h1, h2, small1, small2, fun E hE r k => ⟨(radE E hE r k).1, (radE E hE r k).2.1⟩,
    fun n amps E o finite mem hE => ?_⟩
  refine above_of_run M data.keys (data.run n amps E o mem) finite fun r k => ?_
  obtain ⟨fin, le, nonneg⟩ := radE E hE r k
  refine ⟨fin, ?_⟩
  rw [abs_of_nonneg nonneg]
  exact le.trans ((show (1 : ℝ) / 100 ≤ 1 by norm_num).trans (one_le_zpow₀ (by norm_num) (by norm_num)))

end Common.Lengths.PartC
