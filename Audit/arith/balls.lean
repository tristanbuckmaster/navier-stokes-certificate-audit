import Audit.Common.Tensor
import Audit.Common.Prog
import Audit.arith.kernels.balls
import NSOrbit.Proofs.Rnd18Main
import NSOrbit.Proofs.Rnd19Main
import NSOrbit.Proofs.Rnd21Main
import NSOrbit.Proofs.LapRnd32Main
import NSOrbit.Statements.RoundingProducts
import Batteries.Tactic.OpenPrivate

/-!
# `arith/balls.py`: the parts that calculate on the host and build the radii

Page: `balls.md`. In the order of the source: `rational_to_ball`, the tests of `Ball.from_data`, the radius of a complex
constant in `FusedKernel.__init__`, the constants of `band_apply`, `ball_product`, `ball_product_sharp`,
`_short_constant`, the factor of `accumulate`, `ball_of_pair`.

For each function: a definition that follows its rounded steps, and a theorem `name.contract`. For `Ball.from_data`,
`FusedKernel.__init__`, `band_apply` and `accumulate` only the one step that calculates is written.
`M` is the rounded arithmetic of IEEE 754. `float` of a fraction is taken as rounding to nearest (page,
`rational_to_ball`, Open; `Assumptions.md`, L10).

What a called function of another file gives is a named hypothesis of the contract. The structures `RowsFit`,
`MiddleFits` and `SecondFits` below collect these hypotheses and say which page concludes them.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd1b Common
open arith.kernels.balls
open private exists_nextAfterUp_nonneg from NSOrbit.Proofs.Rnd19Main

namespace arith.balls

/-! ### The next double above, and the constants of the text -/

/-- There is at most one next double above a finite double. -/
private lemma isNextAfterUp_unique {v : ℝ} {hv : IsFloat64 v} {y z : Float64Val}
    (h1 : IsNextAfterUp (.finite v hv) y) (h2 : IsNextAfterUp (.finite v hv) z) : y = z := by
  by_cases h : ∃ w, IsFloat64 w ∧ v < w
  · obtain ⟨w, hw, vw⟩ := h
    have a := h1.1 w hw vw
    have b := h2.1 w hw vw
    cases y with
    | finite ny hy =>
      cases z with
      | finite nz hz =>
        have c := h1.1 nz hz b.1
        have d := h2.1 ny hy a.1
        have e : ny = nz := le_antisymm c.2 d.2
        subst e; rfl
      | posInf => exact b.elim
      | negInf => exact b.elim
      | nan => exact b.elim
    | posInf => exact a.elim
    | negInf => exact a.elim
    | nan => exact a.elim
  · have all : ∀ w, IsFloat64 w → w ≤ v := fun w hw => le_of_not_gt fun c => h ⟨w, hw, c⟩
    rw [h1.2 all, h2.2 all]

private lemma nextAfterUp_eq {v : ℝ} {hv : IsFloat64 v} {y : Float64Val} (h : IsNextAfterUp (.finite v hv) y) :
    nextAfterUp (.finite v hv) = y := by
  have ex : ∃ y, IsNextAfterUp (.finite v hv) y := ⟨y, h⟩
  unfold nextAfterUp
  rw [dif_pos ex]
  exact isNextAfterUp_unique ex.choose_spec h

/-- `SQRT2_UP`, line 820: the double after the rounded square root of 2. -/
noncomputable def SQRT2_UP (M : ArithModel) : Float64Val := nextAfterUp (lit M (Real.sqrt 2))

theorem SQRT2_UP.bound (M : ArithModel) : IsNextAfterUp (lit M (Real.sqrt 2)) (SQRT2_UP M) ∧
    (SQRT2_UP M).IsFin ∧ Real.sqrt 2 ≤ (SQRT2_UP M).val := by
  have s0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have s2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have two : IsFloat64Unbounded (2 : ℝ) := isFloat64_two.1
  have r0 : 0 ≤ M.rn (Real.sqrt 2) := rn_nonneg M s0
  have r2 : M.rn (Real.sqrt 2) ≤ 2 := rn_le_of_le M two s2
  have big : (2 : ℝ) < omegaMax :=
    lt_of_lt_of_le (by norm_num) (two_zpow_le_omegaMax (e := 2) (by norm_num))
  have rf : IsFloat64 (M.rn (Real.sqrt 2)) := ⟨M.rn_mem _, by rw [abs_of_nonneg r0]; linarith⟩
  have e : lit M (Real.sqrt 2) = .finite (M.rn (Real.sqrt 2)) rf :=
    roundRNVal_eq_finite_of_le M rf.2
  obtain ⟨nv, hnv, lt, nxt⟩ := exists_nextAfterUp_nonneg rf r0 (lt_of_le_of_lt r2 big)
  have val : SQRT2_UP M = .finite nv hnv := by
    unfold SQRT2_UP; rw [e]; exact nextAfterUp_eq nxt
  refine ⟨by rw [val, e]; exact nxt, by rw [val]; trivial, ?_⟩
  rw [val]
  change Real.sqrt 2 ≤ nv
  by_contra c
  have c' := not_le.1 c
  have near := M.rn_nearest (Real.sqrt 2) nv hnv.1
  rw [abs_of_nonpos (show nv - Real.sqrt 2 ≤ 0 by linarith)] at near
  have := neg_le_abs (M.rn (Real.sqrt 2) - Real.sqrt 2)
  linarith

/-! ### Small facts on rounding -/

private lemma val_up : float64OneAddPow2Neg50.val = 1 + (2 : ℝ) ^ (-50 : ℤ) := rfl

private lemma up_ge : 1 + 4 * u ≤ float64OneAddPow2Neg50.val := by
  rw [val_up, u_eq]; norm_num

/-- `x + y ≤ RN(RN(x + y) f)` for `x, y ≥ 0` and `f ≥ 1 + 4 u` (supporting theorem RND-18, part 1). -/
private lemma add_mul_ge (M : ArithModel) {a b f : Float64Val} (a0 : NonNegOrInf a) (b0 : NonNegOrInf b)
    (f1 : f.IsFin → 1 + 4 * u ≤ f.val) (h : (M.mul_rn (M.add_rn a b) f).IsFin) :
    a.IsFin ∧ b.IsFin ∧ a.val + b.val ≤ (M.mul_rn (M.add_rn a b) f).val := by
  obtain ⟨hs, hf⟩ := mul_rn_isFin_args M h
  obtain ⟨ha, hb⟩ := add_rn_isFin_args M hs
  refine ⟨ha, hb, ?_⟩
  have f2 := f1 hf
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  obtain ⟨g, hg, rfl⟩ := exists_finite_of_isFin hf
  obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin h
  rw [ez]
  exact (rnd_18 M).1 x y g z hx hy hg hz (a0.2 trivial) (b0.2 trivial) f2 ez

/-- `x ≤ RN(x f)` for `x ≥ 0` and `f ≥ 1` (supporting theorem RND-18, part 2). -/
private lemma mul_ge (M : ArithModel) {r f : Float64Val} (r0 : NonNegOrInf r) (f1 : f.IsFin → 1 ≤ f.val)
    (h : (M.mul_rn r f).IsFin) : r.IsFin ∧ r.val ≤ (M.mul_rn r f).val := by
  obtain ⟨hr, hf⟩ := mul_rn_isFin_args M h
  refine ⟨hr, ?_⟩
  have f2 := f1 hf
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨g, hg, rfl⟩ := exists_finite_of_isFin hf
  obtain ⟨z, hz, ez⟩ := exists_finite_of_isFin h
  rw [ez]
  exact (rnd_18 M).2 x g z hx hg hz (r0.2 trivial) f2 ez

/-! ### The constant of one pass -/

/-- `(9 + 4 n + n (n + 1) // 2) * 2^-106`, lines 781 and 897. -/
noncomputable def cterm (M : ArithModel) (n : ℕ) : Float64Val :=
  lit M ((onePassXnNat n : ℝ) * (2 : ℝ) ^ (-106 : ℤ))

private lemma xn_le {n : ℕ} (hn : n ≤ 4095) : onePassXnNat n ≤ 2 ^ 53 - 1 := by
  have h : n * (n + 1) / 2 ≤ 4095 * 4096 / 2 := Nat.div_le_div_right (Nat.mul_le_mul hn (by omega))
  unfold onePassXnNat
  omega

private lemma cterm_float {n : ℕ} (hn : n ≤ 4095) : IsFloat64 ((onePassXnNat n : ℝ) * (2 : ℝ) ^ (-106 : ℤ)) := by
  have h : |((onePassXnNat n : ℕ) : ℤ)| ≤ 2 ^ 53 - 1 := by
    rw [Nat.abs_cast]; have := xn_le hn; omega
  simpa using isFloat64_dyadic (e := -106) h (by norm_num) (by norm_num)

/-- The product of the whole number with `2^-106` is exact. -/
theorem cterm_exact (M : ArithModel) {n : ℕ} (hn : n ≤ 4095) :
    cterm M n = .finite ((onePassXnNat n : ℝ) * (2 : ℝ) ^ (-106 : ℤ)) (cterm_float hn) :=
  roundRNVal_eq_self M (cterm_float hn)

private lemma xn_real (n : ℕ) : (onePassXnNat n : ℝ) = loopFactor n := by
  have : ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd two_ne_zero]; push_cast; ring
  simp only [onePassXnNat, loopFactor]
  push_cast [this]
  ring

/-- `RN(RN(X_n 2^-106 + kappa) (1 + 2^-39))` is large enough. For `n ≥ 1` this is the supporting theorem RND-21; `n = 0` is
added here. -/
private lemma const_bound (M : ArithModel) {n : ℕ} (hn : n ≤ 4095) {κ : Float64Val} (κf : κ.IsFin)
    (κ0 : 0 ≤ κ.val) (κ1 : κ.val < 2 ^ (-60 : ℤ)) :
    let c := M.mul_rn (M.add_rn (cterm M n) κ) float64OneAddPow2Neg39
    c.IsFin ∧ (1 + (2 : ℝ) ^ (-40 : ℤ)) *
      ((1 + u) ^ (n + 2) * loopFactor n * u ^ 2 + (1 + 2 * u) * κ.val) ≤ c.val := by
  intro c
  obtain ⟨k, hk, rfl⟩ := exists_finite_of_isFin κf
  change 0 ≤ k at κ0
  change k < _ at κ1
  change _ ∧ (1 + (2 : ℝ) ^ (-40 : ℤ)) * (_ + (1 + 2 * u) * k) ≤ _
  rcases Nat.eq_zero_or_pos n with rfl | n1
  swap
  · obtain ⟨cmv, hc, e, le⟩ := rnd_21 M n n1 hn k hk κ0 κ1
    have ec : c = .finite cmv hc := by
      unfold onePassConst at e
      dsimp only at e
      rw [mul_rn_finite M (b := float64Pow2Neg106) (by trivial) (by trivial)] at e
      exact e
    rw [ec]
    exact ⟨trivial, by rw [xn_real] at le; exact le⟩
  · have X0 : (onePassXnNat 0 : ℝ) = 9 := by norm_num [onePassXnNat]
    have L0 : loopFactor 0 = 9 := by rw [← xn_real, X0]
    rw [L0, Nat.zero_add]
    set x : ℝ := 9 * (2 : ℝ) ^ (-106 : ℤ) + k with hx
    have x_lo : 9 * (2 : ℝ) ^ (-106 : ℤ) ≤ x := by rw [hx]; linarith
    have x_hi : x ≤ (2 : ℝ) ^ (-59 : ℤ) := by
      have : (9 : ℝ) * 2 ^ (-106 : ℤ) + 2 ^ (-60 : ℤ) ≤ 2 ^ (-59 : ℤ) := by norm_num
      rw [hx]; linarith
    have x_pos : 0 ≤ x := le_trans (by positivity) x_lo
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ x :=
      le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -106 by norm_num))
        (le_mul_of_one_le_left (by positivity) (by norm_num))) x_lo
    have s_err := abs_le.1 (rn_rel_err_pos M normal)
    set s := M.rn x with hs
    have s_lo : (1 - u) * x ≤ s := by linarith [s_err.1]
    have s_hi : s ≤ (1 + u) * x := by linarith [s_err.2]
    have u0 := u_nonneg
    have u1 : u ≤ 1 / 2 := by rw [u_eq]; norm_num
    have s0 : 0 ≤ s := rn_nonneg M x_pos
    set g : ℝ := 1 + (2 : ℝ) ^ (-39 : ℤ) with hg
    have g1 : 1 ≤ g := by rw [hg]; have := zpow_pos (two_pos : (0 : ℝ) < 2) (-39); linarith
    have g2 : g ≤ 2 := by rw [hg]; norm_num
    have normal2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ s * g := by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * x := by
        have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * (9 * 2 ^ (-106 : ℤ)) := by
          refine le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -106 by norm_num)) ?_
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (zpow_pos two_pos _).le (by norm_num)
        exact le_trans h1 (mul_le_mul (by linarith) x_lo (by positivity) (by linarith))
      exact le_trans this (le_trans s_lo (le_mul_of_one_le_right s0 g1))
    have c_err := abs_le.1 (rn_rel_err_pos M normal2)
    have one : (1 : ℝ) ≤ omegaMax := one_le_omegaMax
    have small : (2 : ℝ) ^ (-59 : ℤ) ≤ 1 / 8 := by norm_num
    have s_le : s ≤ 1 / 4 := by
      have : (1 + u) * x ≤ 2 * (1 / 8) := mul_le_mul (by linarith) (x_hi.trans small) x_pos (by norm_num)
      linarith
    have e1 : M.add_rn (cterm M 0) (.finite k hk) = roundRNVal M.rn M.rn_mem x := by
      rw [cterm_exact M (by norm_num), add_rn_finite M (by trivial) (by trivial)]
      congr 1
    have sfin : (roundRNVal M.rn M.rn_mem x).IsFin :=
      (roundRNVal_isFin_iff M).2 (by rw [← hs, abs_of_nonneg s0]; linarith)
    have sval : (roundRNVal M.rn M.rn_mem x).val = s := roundRNVal_val M sfin
    have e2 : c = roundRNVal M.rn M.rn_mem (s * g) := by
      show M.mul_rn (M.add_rn (cterm M 0) (.finite k hk)) float64OneAddPow2Neg39 = _
      rw [e1, mul_rn_finite M sfin (by trivial), sval]; rfl
    have sg0 : 0 ≤ s * g := mul_nonneg s0 (by linarith)
    have sg1 : s * g ≤ 1 / 2 := by
      have := mul_le_mul s_le g2 (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    have cfin : c.IsFin := by
      rw [e2]
      refine (roundRNVal_isFin_iff M).2 ?_
      rw [abs_of_nonneg (rn_nonneg M sg0)]
      have h4 : (1 + u) * (s * g) ≤ 2 * (1 / 2) := mul_le_mul (by linarith) sg1 sg0 (by norm_num)
      have h5 : M.rn (s * g) ≤ (1 + u) * (s * g) := by linarith [c_err.2]
      exact le_trans h5 (le_trans h4 (le_trans (by norm_num) one))
    have cval : c.val = M.rn (s * g) := by
      rw [e2] at cfin ⊢; exact roundRNVal_val M cfin
    refine ⟨cfin, ?_⟩
    rw [cval]
    have chain : (1 - u) * ((1 - u) * x * g) ≤ M.rn (s * g) := by
      have h1 : (1 - u) * x * g ≤ s * g := mul_le_mul_of_nonneg_right s_lo (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - u by linarith)
      linarith [c_err.1]
    refine le_trans ?_ chain
    have num : (1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + u) ^ 2 ≤ (1 - u) ^ 2 * g := by
      rw [hg, u_eq]; norm_num
    have top : (1 + u) ^ 2 * 9 * u ^ 2 + (1 + 2 * u) * k ≤ (1 + u) ^ 2 * x := by
      have e : (9 : ℝ) * 2 ^ (-106 : ℤ) = 9 * u ^ 2 := by rw [u_eq]; norm_num
      rw [hx, e]
      have : (1 + 2 * u) * k ≤ (1 + u) ^ 2 * k :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg u]) κ0
      linarith
    have p40 : (0 : ℝ) ≤ 1 + 2 ^ (-40 : ℤ) := by positivity
    calc (1 + (2 : ℝ) ^ (-40 : ℤ)) * ((1 + u) ^ 2 * 9 * u ^ 2 + (1 + 2 * u) * k)
        ≤ (1 + (2 : ℝ) ^ (-40 : ℤ)) * ((1 + u) ^ 2 * x) := mul_le_mul_of_nonneg_left top p40
      _ = ((1 + (2 : ℝ) ^ (-40 : ℤ)) * (1 + u) ^ 2) * x := by ring
      _ ≤ ((1 - u) ^ 2 * g) * x := mul_le_mul_of_nonneg_right num x_pos
      _ = (1 - u) * ((1 - u) * x * g) := by ring

/-! ### `rational_to_ball`, lines 203-220 -/

/-- `rational_to_ball`. The call ends without a result if a conversion overflows or if the test of line 215 fails. -/
noncomputable def rational_to_ball (M : ArithModel) (x : ℚ) : Prog RealBall := do
  Prog.require (lit M (x : ℝ)).IsFin
  let h := lit M (x : ℝ)
  Prog.require (lit M ((x : ℝ) - h.val)).IsFin
  let l := lit M ((x : ℝ) - h.val)
  let err : ℝ := |(x : ℝ) - h.val - l.val|
  Prog.require (lit M err).IsFin
  let r := lit M err
  let r := if r.val < err then nextAfterUp r else r
  Prog.require (NormalisedTest M h l)
  pure ⟨h, l, r⟩

/-- On finite words the test of the program compares with the rounded product. -/
private lemma test_iff (M : ArithModel) {h l : Float64Val} (hh : h.IsFin) (hl : l.IsFin) :
    NormalisedTest M h l ↔ |l.val| ≤ M.rn (u * |h.val|) := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
  obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hl
  have e : M.mul_rn float64Pow2Neg53 (Float64Val.finite v hv).abs = roundRNVal M.rn M.rn_mem (u * |v|) := by
    rw [mul_rn_finite M (by trivial) (by trivial), u_eq]; rfl
  have u1 : u ≤ 1 := u_lt_one.le
  have le : u * |v| ≤ |v| := mul_le_of_le_one_left (abs_nonneg _) u1
  have r0 : 0 ≤ M.rn (u * |v|) := rn_nonneg M (mul_nonneg u_nonneg (abs_nonneg _))
  have fin : |M.rn (u * |v|)| ≤ omegaMax := by
    rw [abs_of_nonneg r0]
    refine le_trans (rn_le_of_le M (isFloat64_abs hv).1 le) ?_
    exact le_trans (le_of_eq (abs_abs v).symm) (isFloat64_abs hv).2
  unfold NormalisedTest
  rw [e, roundRNVal_eq_finite_of_le M fin]
  rfl

private lemma rational_spec (M : ArithModel) (x : ℚ) (fin : (lit M (x : ℝ)).IsFin) :
    ∃ hi lo rad : ℝ, ∃ (hhi : IsFloat64 hi) (hlo : IsFloat64 lo) (hrad : IsFloat64 rad),
      lit M (x : ℝ) = .finite hi hhi ∧ lit M ((x : ℝ) - hi) = .finite lo hlo ∧
      (lit M |(x : ℝ) - hi - lo|).IsFin ∧
      (if (lit M |(x : ℝ) - hi - lo|).val < |(x : ℝ) - hi - lo| then nextAfterUp (lit M |(x : ℝ) - hi - lo|)
        else lit M |(x : ℝ) - hi - lo|) = .finite rad hrad ∧
      M.rn (x : ℝ) = hi ∧ M.rn ((x : ℝ) - hi) = lo ∧
      (∃ v h, roundRNVal M.rn M.rn_mem |(x : ℝ) - hi - lo| = .finite v h ∧
        ((v < |(x : ℝ) - hi - lo| ∧
            IsNextAfterUp (roundRNVal M.rn M.rn_mem |(x : ℝ) - hi - lo|) (.finite rad hrad)) ∨
          (|(x : ℝ) - hi - lo| ≤ v ∧ rad = v))) ∧
      ValidRealBall ⟨.finite hi hhi, .finite lo hlo, .finite rad hrad⟩ (x : ℝ) ∧ |lo| ≤ u * |hi| := by
  have h0 : |M.rn (x : ℝ)| ≤ omegaMax := (roundRNVal_isFin_iff M).1 fin
  have hhi : IsFloat64 (M.rn (x : ℝ)) := ⟨M.rn_mem _, h0⟩
  obtain ⟨lo, hlo, rad, hrad, elo, cond, valid, small⟩ := (rnd_19 M).1 x (M.rn (x : ℝ)) hhi rfl
  have e1 : lit M (x : ℝ) = .finite (M.rn (x : ℝ)) hhi := roundRNVal_eq_finite_of_le M hhi.2
  have e2 : lit M ((x : ℝ) - M.rn (x : ℝ)) = .finite lo hlo := roundRNVal_eq_finite_of_rn_eq M hlo elo
  have cond' := cond
  obtain ⟨v, hv, er, alt⟩ := cond'
  change lit M _ = _ at er
  refine ⟨M.rn (x : ℝ), lo, rad, hhi, hlo, hrad, e1, e2, by rw [er]; trivial, ?_, rfl, elo, cond, valid, small⟩
  rcases alt with ⟨lt, nxt⟩ | ⟨le, eq⟩
  · rw [if_pos (by rw [er]; exact lt)]
    change IsNextAfterUp (lit M _) _ at nxt
    rw [er] at nxt ⊢
    exact nextAfterUp_eq nxt
  · rw [if_neg (by rw [er]; exact not_lt.2 le), er]
    subst eq; rfl

private lemma mem_rational_to_ball (M : ArithModel) (x : ℚ) (out : RealBall) :
    out ∈ rational_to_ball M x ↔
      (lit M (x : ℝ)).IsFin ∧ (lit M ((x : ℝ) - (lit M (x : ℝ)).val)).IsFin ∧
      (lit M |(x : ℝ) - (lit M (x : ℝ)).val - (lit M ((x : ℝ) - (lit M (x : ℝ)).val)).val|).IsFin ∧
      NormalisedTest M (lit M (x : ℝ)) (lit M ((x : ℝ) - (lit M (x : ℝ)).val)) ∧
      out = ⟨lit M (x : ℝ), lit M ((x : ℝ) - (lit M (x : ℝ)).val),
        if (lit M |(x : ℝ) - (lit M (x : ℝ)).val - (lit M ((x : ℝ) - (lit M (x : ℝ)).val)).val|).val <
            |(x : ℝ) - (lit M (x : ℝ)).val - (lit M ((x : ℝ) - (lit M (x : ℝ)).val)).val|
          then nextAfterUp (lit M |(x : ℝ) - (lit M (x : ℝ)).val - (lit M ((x : ℝ) - (lit M (x : ℝ)).val)).val|)
          else lit M |(x : ℝ) - (lit M (x : ℝ)).val - (lit M ((x : ℝ) - (lit M (x : ℝ)).val)).val|⟩ := by
  unfold rational_to_ball
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure, exists_and_left, exists_const]

/-- A result of the call, written as the supporting theorem RND-19 writes it. -/
private lemma rational_result (M : ArithModel) (x : ℚ) {out : RealBall} (h : out ∈ rational_to_ball M x) :
    ∃ hi lo rad : ℝ, ∃ (hhi : IsFloat64 hi) (hlo : IsFloat64 lo) (hrad : IsFloat64 rad),
      out = ⟨.finite hi hhi, .finite lo hlo, .finite rad hrad⟩ ∧ lit M (x : ℝ) = .finite hi hhi ∧
      NormalisedTest M (.finite hi hhi) (.finite lo hlo) ∧
      M.rn (x : ℝ) = hi ∧ M.rn ((x : ℝ) - hi) = lo ∧
      (∃ v h, roundRNVal M.rn M.rn_mem |(x : ℝ) - hi - lo| = .finite v h ∧
        ((v < |(x : ℝ) - hi - lo| ∧
            IsNextAfterUp (roundRNVal M.rn M.rn_mem |(x : ℝ) - hi - lo|) (.finite rad hrad)) ∨
          (|(x : ℝ) - hi - lo| ≤ v ∧ rad = v))) ∧
      ValidRealBall ⟨.finite hi hhi, .finite lo hlo, .finite rad hrad⟩ (x : ℝ) ∧ |lo| ≤ u * |hi| := by
  obtain ⟨fin, -, -, test, e⟩ := (mem_rational_to_ball M x out).1 h
  obtain ⟨hi, lo, rad, hhi, hlo, hrad, e1, e2, -, e4, r1, r2, cond, valid, small⟩ := rational_spec M x fin
  have v1 : (lit M (x : ℝ)).val = hi := by rw [e1]; rfl
  have v2 : (lit M ((x : ℝ) - hi)).val = lo := by rw [e2]; rfl
  rw [v1] at test e
  rw [v2] at e
  rw [e4, e1, e2] at e
  rw [e1, e2] at test
  exact ⟨hi, lo, rad, hhi, hlo, hrad, e, e1, test, r1, r2, cond, valid, small⟩

/-- A call for a number that does not overflow has a result: the test of line 215 passes. -/
theorem exists_rational_to_ball (M : ArithModel) (x : ℚ) (fin : (lit M (x : ℝ)).IsFin) :
    ∃ out, out ∈ rational_to_ball M x := by
  obtain ⟨hi, lo, rad, hhi, hlo, hrad, e1, e2, e3, e4, -, -, -, -, small⟩ := rational_spec M x fin
  have v1 : (lit M (x : ℝ)).val = hi := by rw [e1]; rfl
  have v2 : (lit M ((x : ℝ) - hi)).val = lo := by rw [e2]; rfl
  refine ⟨_, (mem_rational_to_ball M x _).2 ⟨fin, ?_, ?_, ?_, rfl⟩⟩
  · rw [v1, e2]; trivial
  · rw [v1, v2]; exact e3
  · rw [v1, e1, e2]
    refine (test_iff M (by trivial) (by trivial)).2 ?_
    change |lo| ≤ M.rn (u * |hi|)
    exact le_rn_of_le M (isFloat64_abs hlo).1 small

/-- The page, `rational_to_ball`, Concludes. The radius bounds the error, the low word is small, the triple encloses
`x`, and it passes the later tests with the rounded product. -/
theorem rational_to_ball.contract (M : ArithModel) (x : ℚ) {out : RealBall} (h : out ∈ rational_to_ball M x) :
    (out.hi = lit M (x : ℝ) ∧ out.lo = lit M ((x : ℝ) - out.hi.val)) ∧
    (out.hi.IsFin ∧ out.lo.IsFin ∧ out.rad.IsFin) ∧ 0 ≤ out.rad.val ∧
    |(x : ℝ) - (out.hi.val + out.lo.val)| ≤ out.rad.val ∧
    |out.lo.val| ≤ u * |out.hi.val| ∧ |out.lo.val| ≤ M.rn (u * |out.hi.val|) ∧
    Encloses out x ∧
    (out.rad.val = 0 → (x : ℝ) = out.hi.val + out.lo.val) ∧
    (out.rad.val = 0 → out.lo.val = 0 → (x : ℝ) = out.hi.val) ∧
    (x = 0 → out = ⟨float64Zero, float64Zero, float64Zero⟩) := by
  have words : out.hi = lit M (x : ℝ) ∧ out.lo = lit M ((x : ℝ) - out.hi.val) := by
    obtain ⟨-, -, -, -, e⟩ := (mem_rational_to_ball M x out).1 h
    subst e; exact ⟨rfl, rfl⟩
  obtain ⟨hi, lo, rad, hhi, hlo, hrad, e, -, test, r1, r2, cond, valid, small⟩ := rational_result M x h
  have v2 := valid.2
  have r0 : 0 ≤ rad := valid.1
  have err : |(x : ℝ) - (hi + lo)| ≤ rad := v2.2
  have eq0 : rad = 0 → (x : ℝ) = hi + lo := fun z => by
    rw [z] at err
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm err (abs_nonneg _)))
  have test' := (test_iff M (by trivial) (by trivial)).1 test
  subst e
  refine ⟨words, ⟨trivial, trivial, trivial⟩, r0, err, small, test', ?_, eq0, ?_, ?_⟩
  · exact Encloses.of_finite trivial trivial trivial small err
  · intro z zl
    change lo = 0 at zl
    have := eq0 z
    rw [zl, add_zero] at this
    exact this
  · intro x0
    have hi0 : hi = 0 := by rw [← r1, x0]; simp [rn_zero]
    have lo0 : lo = 0 := by rw [← r2, x0, hi0]; simp [rn_zero]
    have rad0 : rad = 0 := by
      obtain ⟨v, hv, er, alt⟩ := cond
      have z : |(x : ℝ) - hi - lo| = 0 := by rw [x0, hi0, lo0]; simp
      rw [z] at er alt
      have v0 : v = 0 := by
        have := er.symm.trans (roundRNVal_eq_self M isFloat64_zero)
        injection this
      rcases alt with ⟨lt, -⟩ | ⟨-, eq⟩
      · exact absurd lt (by rw [v0]; exact lt_irrefl 0)
      · rw [eq, v0]
    subst hi0 lo0 rad0
    rfl

/-! ### `Ball.from_data`, lines 269-284: the test of line 280 -/

/-- The tests on one part of an entry: `h` finite (line 279) and `|l| ≤ RN(2^-53 |h|)` (line 280). For a complex entry
they are asked of each part. -/
noncomputable def Ball.from_data (M : ArithModel) (h l : Float64Val) : Prog (Float64Val × Float64Val) := do
  Prog.require h.IsFin
  Prog.require (NormalisedTest M h l)
  pure (h, l)

private lemma mem_from_data (M : ArithModel) (h l : Float64Val) (out : Float64Val × Float64Val) :
    out ∈ Ball.from_data M h l ↔ h.IsFin ∧ NormalisedTest M h l ∧ out = (h, l) := by
  unfold Ball.from_data
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure, exists_and_left, exists_const]

theorem exists_from_data (M : ArithModel) {h l : Float64Val} (hh : h.IsFin) (hl : l.IsFin)
    (small : |l.val| ≤ u * |h.val|) : ∃ out, out ∈ Ball.from_data M h l :=
  ⟨(h, l), (mem_from_data M h l _).2 ⟨hh, (test_iff M hh hl).2 (le_rn_of_le M
    (isFloat64_abs (isFloat64_val hl)).1 small), rfl⟩⟩

/-- A low word below the spacing of the small numbers is 0. -/
private lemma low_zero {h l : Float64Val} (hl : l.IsFin) (low : |l.val| ≤ 2 * u * |h.val|)
    (small : |h.val| < 2 ^ (-1022 : ℤ)) : l.val = 0 := by
  obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val hl)
  have lt : |l.val| < etaMin := by
    refine lt_of_le_of_lt low ?_
    calc 2 * u * |h.val| < 2 * u * 2 ^ (-1022 : ℤ) := mul_lt_mul_of_pos_left small (by linarith [u_pos])
      _ = etaMin := by linarith [etaMin_half_eq_u_mul]
  rw [hn, abs_mul, abs_of_pos etaMin_pos] at lt
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hge
    exact absurd lt (not_lt.2 (le_mul_of_one_le_left etaMin_nonneg (not_lt.1 hge)))
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn, h2]; simp

/-- The page, `Ball.from_data`: what a passed test gives for the low word, also near 0 (supporting theorem RND-32 (a)). -/
theorem Ball.from_data.contract (M : ArithModel) {h l : Float64Val} {out : Float64Val × Float64Val}
    (res : out ∈ Ball.from_data M h l) :
    out = (h, l) ∧ h.IsFin ∧ l.IsFin ∧ |l.val| ≤ M.rn (u * |h.val|) ∧
    ((2 : ℝ) ^ (-969 : ℤ) ≤ |h.val| ∨ h.val = 0 → |l.val| ≤ u * |h.val|) ∧
    |l.val| ≤ 2 * u * |h.val| ∧ |l.val| ≤ u * |h.val| + etaMin / 2 := by
  obtain ⟨hh, test, e⟩ := (mem_from_data M h l out).1 res
  obtain ⟨hl, alt⟩ := rnd_32.1 M h l hh test
  have u0 := u_nonneg
  have a0 := abs_nonneg h.val
  have p0 : 0 ≤ u * |h.val| := mul_nonneg u0 a0
  have eta0 := etaMin_nonneg
  have weak : |l.val| ≤ u * |h.val| + etaMin / 2 := by
    rcases alt with h1 | ⟨-, h2⟩
    · linarith
    · exact h2
  have big : (2 : ℝ) ^ (-969 : ℤ) ≤ |h.val| ∨ h.val = 0 → |l.val| ≤ u * |h.val| := by
    rintro (b | z)
    · rcases alt with h1 | ⟨lt, -⟩
      · exact h1
      · exact absurd lt (not_lt.2 b)
    · rcases alt with h1 | ⟨-, h2⟩
      · exact h1
      · rw [z, abs_zero, mul_zero] at h2 ⊢
        rw [zero_add] at h2
        obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val hl)
        rw [hn, abs_mul, abs_of_pos etaMin_pos] at h2 ⊢
        have h1 : |(n : ℝ)| < 1 := by
          by_contra hge
          have := le_mul_of_one_le_left etaMin_nonneg (not_lt.1 hge)
          linarith [etaMin_pos]
        have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        rw [h3]; simp
  refine ⟨e, hh, hl, (test_iff M hh hl).1 test, big, ?_, weak⟩
  rcases alt with h1 | ⟨-, h2⟩
  · linarith
  rcases lt_or_ge |h.val| ((2 : ℝ) ^ (-1022 : ℤ)) with small | normal
  · have lt : |l.val| < etaMin := by
      refine lt_of_le_of_lt h2 ?_
      have h1 : u * |h.val| < etaMin / 2 := by
        rw [etaMin_half_eq_u_mul]; exact mul_lt_mul_of_pos_left small u_pos
      linarith
    have z : l.val = 0 := by
      obtain ⟨n, hn⟩ := exists_int_mul_etaMin (isFloat64Unbounded_val hl)
      rw [hn, abs_mul, abs_of_pos etaMin_pos] at lt
      have h1 : |(n : ℝ)| < 1 := by
        by_contra hge
        exact absurd lt (not_lt.2 (le_mul_of_one_le_left etaMin_nonneg (not_lt.1 hge)))
      have h3 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [hn, h3]; simp
    rw [z, abs_zero]; linarith
  · have : etaMin / 2 ≤ u * |h.val| := by
      rw [etaMin_half_eq_u_mul]; exact mul_le_mul_of_nonneg_left normal u0
    linarith

/-! ### `FusedKernel.__init__`, lines 553-556: the radius of a complex constant -/

/-- The five numbers of a complex constant from the triples of its parts, lines 555-556. -/
noncomputable def constantBall (M : ArithModel) (a b : RealBall) : ComplexBall :=
  ⟨a.hi, a.lo, b.hi, b.lo, nextAfterUp (M.add_rn a.rad b.rad)⟩

/-- `FusedKernel.__init__`, the branch for a complex constant with the parts `re` and `im`. -/
noncomputable def FusedKernel.__init__ (M : ArithModel) (re im : ℚ) : Prog ComplexBall := do
  let a ← rational_to_ball M re
  let b ← rational_to_ball M im
  pure (constantBall M a b)

theorem exists_init (M : ArithModel) (re im : ℚ) (f1 : (lit M (re : ℝ)).IsFin) (f2 : (lit M (im : ℝ)).IsFin) :
    ∃ out, out ∈ FusedKernel.__init__ M re im :=
  Prog.exists_bind (exists_rational_to_ball M re f1) fun _ _ =>
    Prog.exists_bind (exists_rational_to_ball M im f2) fun _ _ => Prog.exists_pure _

/-- The one lemma on complex constants, for `FusedKernel.__init__` and `accumulate` (supporting theorem RND-19, part 2). -/
private lemma constant_spec (M : ArithModel) (re im : ℚ) {a b : RealBall} (ha : a ∈ rational_to_ball M re)
    (hb : b ∈ rational_to_ball M im) :
    (M.add_rn a.rad b.rad).IsFin ∧ IsNextAfterUp (M.add_rn a.rad b.rad) (constantBall M a b).rad ∧
    (constantBall M a b).rad.IsFin ∧
    EnclosesC (constantBall M a b) ⟨(re : ℝ), (im : ℝ)⟩ ∧
    (M.add_rn a.rad b.rad = float64Zero →
      EnclosesC ⟨a.hi, a.lo, b.hi, b.lo, float64Zero⟩ ⟨(re : ℝ), (im : ℝ)⟩) := by
  obtain ⟨h1, l1, r1, p1, q1, s1, rfl, -, -, x1, y1, c1, -, -⟩ := rational_result M re ha
  obtain ⟨h2, l2, r2, p2, q2, s2, rfl, -, -, x2, y2, c2, -, -⟩ := rational_result M im hb
  obtain ⟨s, hs, R, hR, es, nxt, valid, -, -, zero⟩ :=
    (rnd_19 M).2 re im h1 p1 l1 q1 r1 s1 h2 p2 l2 q2 r2 s2 x1 y1 c1 x2 y2 c2
  have erad : (constantBall M ⟨.finite h1 p1, .finite l1 q1, .finite r1 s1⟩
      ⟨.finite h2 p2, .finite l2 q2, .finite r2 s2⟩).rad = .finite R hR := by
    change nextAfterUp (M.add_rn (.finite r1 s1) (.finite r2 s2)) = _
    rw [es]; exact nextAfterUp_eq nxt
  have eball : constantBall M ⟨.finite h1 p1, .finite l1 q1, .finite r1 s1⟩
      ⟨.finite h2 p2, .finite l2 q2, .finite r2 s2⟩ =
      ⟨.finite h1 p1, .finite l1 q1, .finite h2 p2, .finite l2 q2, .finite R hR⟩ := by
    rw [← erad]; rfl
  have R0 : 0 ≤ R := valid.1
  refine ⟨by rw [es]; trivial, ?_, by rw [erad]; trivial, ?_, ?_⟩
  · rw [erad]; change IsNextAfterUp (M.add_rn (.finite r1 s1) (.finite r2 s2)) _; rw [es]; exact nxt
  · rw [eball]
    exact ⟨nonNegOrInf_of_fin trivial R0, wideValidComplex_of_valid valid⟩
  · intro z
    change M.add_rn (.finite r1 s1) (.finite r2 s2) = float64Zero at z
    have z' : s = 0 := by
      rw [es] at z
      injection z
    exact ⟨nonNegOrInf_zero, wideValidComplex_of_valid (zero z')⟩

/-- The page, `FusedKernel.__init__`, conclusion 3: the constant of a complex number encloses it, its radius bounds
the error of both parts together, and the low words are small. -/
theorem FusedKernel.__init__.contract (M : ArithModel) (re im : ℚ) {out : ComplexBall}
    (h : out ∈ FusedKernel.__init__ M re im) :
    EnclosesC out ⟨(re : ℝ), (im : ℝ)⟩ ∧ (out.rad.IsFin ∧ out.hi.IsFin ∧ out.ihi.IsFin) ∧
    |out.lo.val| ≤ u * |out.hi.val| ∧ |out.ilo.val| ≤ u * |out.ihi.val| ∧
    ∃ a b, a ∈ rational_to_ball M re ∧ b ∈ rational_to_ball M im ∧ out = constantBall M a b ∧
      IsNextAfterUp (M.add_rn a.rad b.rad) out.rad := by
  unfold FusedKernel.__init__ at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  obtain ⟨-, nxt, fin, enc, -⟩ := constant_spec M re im ha hb
  have c1 := rational_to_ball.contract M re ha
  have c2 := rational_to_ball.contract M im hb
  exact ⟨enc, ⟨fin, c1.2.1.1, c2.2.1.1⟩, c1.2.2.2.2.1, c2.2.2.2.2.1, a, b, ha, hb, rfl, nxt⟩

/-! ### `band_apply`, lines 767-790: the three constants -/

/-- The constants `c_rel`, `c_rad` and `eta` that `band_apply` hands to `band_kernel`, lines 781 and 786-787. -/
noncomputable def band_apply (M : ArithModel) (d : ℕ) (kappa eta : Float64Val) :
    Float64Val × Float64Val × Float64Val :=
  (M.mul_rn (M.add_rn (cterm M d) kappa) float64OneAddPow2Neg39, float64OneAddPow2Neg51,
    M.mul_rn eta float64OneAddPow2Neg50)

/-- The three constants are what `band_kernel.contract` asks for, with `klen = d`. The hypotheses: the tests of lines
772-773 and of `BandTable.__init__` (`d`, `kappa`), and the accuracy of the table (page, `BandTable.__init__`,
Assumes, concluded by the makers of the tables): `e` is `2^-1075` if some `|lo| > u |hi|`, and 0 otherwise. `eta` is
only asked not to be below 0: the constructor tests `eta < 10^100`, but the tables of `orbit/cell_grid.py:186-193` are
made without it and their `eta` may be `+∞` (page, `BandTable.__init__`, Concludes). Then `eta` of the kernel is not
finite and claims nothing. Under the test of the constructor it is finite. -/
theorem band_apply.contract (M : ArithModel) {d : ℕ} (d_le : d ≤ 4095) {kappa eta : Float64Val}
    (kappa_fin : kappa.IsFin) (kappa0 : 0 ≤ kappa.val) (kappa1 : kappa.val < 2 ^ (-60 : ℤ))
    (eta0 : NonNegOrInf eta) {η₀ e : ℝ}
    (accuracy : eta.IsFin → (1 + 2 * u) * η₀ + e ≤ M.rn (eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)))) :
    let c := band_apply M d kappa eta
    (NonNegOrInf c.1 ∧ c.1.IsFin ∧ (1 + u) ^ (d + 2) * loopFactor d * u ^ 2 + (1 + 2 * u) * kappa.val ≤ c.1.val) ∧
    (NonNegOrInf c.2.1 ∧ c.2.1.IsFin ∧ 1 + 4 * u ≤ c.2.1.val) ∧
    (NonNegOrInf c.2.2 ∧ (c.2.2.IsFin → eta.IsFin ∧ (1 + 2 * u) * η₀ + e ≤ c.2.2.val) ∧
      (eta.IsFin → eta.val < 10 ^ 100 → c.2.2.IsFin)) := by
  intro c
  have L0 : 0 ≤ loopFactor d := by rw [← xn_real]; positivity
  have u0 := u_nonneg
  have A0 : 0 ≤ (1 + u) ^ (d + 2) * loopFactor d * u ^ 2 + (1 + 2 * u) * kappa.val :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) L0) (sq_nonneg _)) (mul_nonneg (by positivity) kappa0)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨fin, le⟩ := const_bound M d_le kappa_fin kappa0 kappa1
    have le' : (1 + u) ^ (d + 2) * loopFactor d * u ^ 2 + (1 + 2 * u) * kappa.val ≤ c.1.val :=
      le_trans (le_mul_of_one_le_left A0 (by
        have := zpow_pos (two_pos : (0 : ℝ) < 2) (-40); linarith)) le
    exact ⟨nonNegOrInf_of_fin fin (le_trans A0 le'), fin, le'⟩
  · have val : c.2.1.val = 1 + (2 : ℝ) ^ (-51 : ℤ) := rfl
    have p := zpow_pos (two_pos : (0 : ℝ) < 2) (-51)
    refine ⟨nonNegOrInf_of_fin trivial (by rw [val]; linarith), trivial, ?_⟩
    rw [val, u_eq]; norm_num
  · have up0 : NonNegOrInf float64OneAddPow2Neg50 := nonNegOrInf_of_fin trivial (by rw [val_up]; positivity)
    refine ⟨nonNegOrInf_mul_rn M eta0 up0, fun fin => ?_, fun eta_fin eta1 => ?_⟩
    · have eta_fin : eta.IsFin := (mul_rn_isFin_args M fin).1
      refine ⟨eta_fin, (accuracy eta_fin).trans (le_of_eq ?_)⟩
      change _ = (M.mul_rn eta float64OneAddPow2Neg50).val
      rw [mul_rn_val M fin, val_up]
    · have p0 : 0 ≤ eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)) := mul_nonneg (eta0.2 eta_fin) (by positivity)
      have p1 : eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
        have h1 : (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ 2 := by norm_num
        have h2 : eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)) ≤ 10 ^ 100 * 2 :=
          mul_le_mul eta1.le h1 (by positivity) (by positivity)
        refine h2.trans ?_
        rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by rfl, zpow_natCast]
        calc (10 : ℝ) ^ 100 * 2 ≤ (2 ^ 4) ^ 100 * 2 := by gcongr; norm_num
          _ = 2 ^ 401 := by rw [← pow_mul, ← pow_succ]
          _ ≤ 2 ^ 1023 := pow_le_pow_right₀ one_le_two (by norm_num)
      have bounded : |M.rn (eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)))| ≤ omegaMax :=
        abs_rn_le_omegaMax M (by
          rw [abs_of_nonneg p0]; exact le_omegaMax_of_le_two_zpow p1)
      have ec : c.2.2 = roundRNVal M.rn M.rn_mem (eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
        show M.mul_rn eta float64OneAddPow2Neg50 = _
        rw [mul_rn_finite M eta_fin (by trivial), val_up]
      rw [ec]; exact (roundRNVal_isFin_iff M).2 bounded

/-- The hypotheses of `band_apply.contract` can be met. -/
example (M : ArithModel) : ∃ (d : ℕ) (kappa eta : Float64Val) (η₀ e : ℝ), d ≤ 4095 ∧ kappa.IsFin ∧ 0 ≤ kappa.val ∧
    kappa.val < 2 ^ (-60 : ℤ) ∧ NonNegOrInf eta ∧
    (eta.IsFin → (1 + 2 * u) * η₀ + e ≤ M.rn (eta.val * (1 + (2 : ℝ) ^ (-50 : ℤ)))) := by
  refine ⟨1, float64Zero, float64Zero, 0, 0, by norm_num, trivial, le_rfl, ?_, nonNegOrInf_zero, fun _ => ?_⟩
  · change (0 : ℝ) < _; positivity
  · change (1 + 2 * u) * 0 + 0 ≤ M.rn (0 * _)
    simp [rn_zero]

/-! ### Balls of both kinds, for the two products and `ball_of_pair` -/

/-- A ball from a high word, a low word and a radius: `Ball.leaf`, and `_wrap` in the kernels. -/
def leafOf : {k : Kind} → NumOf k → NumOf k → Float64Val → BallOf k
  | .real, h, l, r => (⟨(h : Float64Val), (l : Float64Val), r⟩ : RealBall)
  | .complex, h, l, r => (⟨(h : ComplexF).1, (l : ComplexF).1, (h : ComplexF).2, (l : ComplexF).2, r⟩ : ComplexBall)

@[simp] private lemma hi_leafOf : {k : Kind} → (h l : NumOf k) → (r : Float64Val) → (leafOf h l r).hi = h
  | .real, _, _, _ => rfl
  | .complex, _, _, _ => rfl

@[simp] private lemma lo_leafOf : {k : Kind} → (h l : NumOf k) → (r : Float64Val) → (leafOf h l r).lo = l
  | .real, _, _, _ => rfl
  | .complex, _, _, _ => rfl

@[simp] private lemma rad_leafOf : {k : Kind} → (h l : NumOf k) → (r : Float64Val) → (leafOf h l r).rad = r
  | .real, _, _, _ => rfl
  | .complex, _, _, _ => rfl

/-- The node `widen` of a formula: `ball_widen` with the two rows and the two columns. -/
noncomputable def widenOf (M : ArithModel) : {k : Kind} → BallOf k → Float64Val → Float64Val → Float64Val →
    Float64Val → BallOf k
  | .real, a, r1, c1, r2, c2 => ball_widen (B := RealBall) M a ⟨r1, float64Zero, float64Zero⟩
      ⟨c1, float64Zero, float64Zero⟩ ⟨r2, float64Zero, float64Zero⟩ ⟨c2, float64Zero, float64Zero⟩
  | .complex, a, r1, c1, r2, c2 => ball_widen (B := ComplexBall) M a ⟨r1, float64Zero, float64Zero⟩
      ⟨c1, float64Zero, float64Zero⟩ ⟨r2, float64Zero, float64Zero⟩ ⟨c2, float64Zero, float64Zero⟩

/-- `ball_widen.contract` in the words of both kinds. -/
private lemma widenOf_contract (M : ArithModel) {k : Kind} (a : BallOf k) {r1 c1 r2 c2 : Float64Val}
    (h1 : NonNegOrInf r1) (h2 : NonNegOrInf c1) (h3 : NonNegOrInf r2) (h4 : NonNegOrInf c2)
    (a0 : NonNegOrInf a.rad) :
    let s := widenOf M a r1 c1 r2 c2
    (s.hi = a.hi ∧ s.lo = a.lo) ∧ NonNegOrInf s.rad ∧
    (s.rad.IsFin → (r1.IsFin ∧ c1.IsFin ∧ r2.IsFin ∧ c2.IsFin ∧ a.hi.IsFin ∧ a.rad.IsFin) ∧
      r1.val * c1.val + r2.val * c2.val + 2 ^ (-105 : ℤ) * a.hi.size + a.rad.val ≤ s.rad.val) ∧
    ∀ X : ℂ, (k = .real → X.im = 0) → (PairOf.mk a.hi a.lo).Low u →
      (s.rad.IsFin → ‖X - (a.hi.val + a.lo.val)‖ ≤
        r1.val * c1.val + r2.val * c2.val + 2 ^ (-105 : ℤ) * a.hi.size + a.rad.val) →
      s.Encloses X := by
  cases k with
  | real =>
    have c := (ball_widen.contract M (row1 := ⟨r1, float64Zero, float64Zero⟩) (col1 := ⟨c1, float64Zero, float64Zero⟩)
      (row2 := ⟨r2, float64Zero, float64Zero⟩) (col2 := ⟨c2, float64Zero, float64Zero⟩) h1 h2 h3 h4).1
      (a : RealBall) a0
    obtain ⟨⟨words, n, fin⟩, enc⟩ := c
    refine ⟨words, n, fin, fun X im low err => ⟨enc X.re low fun f => ?_, im rfl⟩⟩
    have e := err f
    have eX : X - (NumOf.val (BallOf.hi a) + NumOf.val (BallOf.lo a)) =
        ((X.re - (RealBall.hi a).val - (RealBall.lo a).val : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [BallOf.hi, BallOf.lo, NumOf.val, sub_sub]
      · simp [BallOf.hi, BallOf.lo, NumOf.val, im rfl]
    rw [eX, Complex.norm_real, Real.norm_eq_abs, sub_sub] at e
    exact e
  | complex =>
    have c := (ball_widen.contract M (row1 := ⟨r1, float64Zero, float64Zero⟩) (col1 := ⟨c1, float64Zero, float64Zero⟩)
      (row2 := ⟨r2, float64Zero, float64Zero⟩) (col2 := ⟨c2, float64Zero, float64Zero⟩) h1 h2 h3 h4).2
      (a : ComplexBall) a0
    obtain ⟨⟨⟨w1, w2, w3, w4⟩, n, fin⟩, enc⟩ := c
    refine ⟨⟨Prod.ext w1 w3, Prod.ext w2 w4⟩, n, fun f => ?_, fun X _ low err => ?_⟩
    · obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, le⟩ := fin f
      exact ⟨⟨f1, f2, f3, f4, ⟨f5, f6⟩, f7⟩, le⟩
    · refine enc X low.1 low.2 fun f => ?_
      have e := err f
      have em : NumOf.val (BallOf.hi a) + NumOf.val (BallOf.lo a) =
          (⟨(ComplexBall.hi a).val + (ComplexBall.lo a).val, (ComplexBall.ihi a).val + (ComplexBall.ilo a).val⟩ : ℂ) := by
        refine Complex.ext ?_ ?_ <;> simp [BallOf.hi, BallOf.lo, NumOf.val, ComplexF.val]
      rw [em] at e
      exact e

/-! ### What the products assume about their operands and about the called functions -/

/-- The stored middle `h + l` of a ball. -/
noncomputable def midpoint {k : Kind} (x : BallOf k) : ℂ := x.hi.val + x.lo.val

/-- One operand of a product: rows of balls `a`, the exact rows `A`, and the bounds `rad_norms` of the norms of the
radii of the rows. -/
structure RowsFit {k : Kind} {m : ℕ} {ι : Type} [Fintype ι] (a : Fin m → ι → BallOf k) (A : Fin m → ι → ℂ)
    (radNorms : Fin m → Float64Val) : Prop where
  /-- The ball matrix encloses the exact matrix (page, `ball_product`, Assumes). -/
  encloses : ∀ i t, (a i t).Encloses (A i t)
  /-- The high words are finite: `to_integers` reports a row with an entry that is not finite (page of
  `arith/residue_product.py`, `to_integers`), and no report was made. -/
  finite : ∀ i t, (a i t).hi.IsFin
  /-- `row_norms` (same page): never below 0. -/
  norms_nonneg : ∀ i, NonNegOrInf (radNorms i)
  /-- `row_norms` (same page): if the norm is finite, so are the radii, and their squares sum to at most its square. -/
  norms : ∀ i, (radNorms i).IsFin → (∀ t, (a i t).rad.IsFin) ∧ ∑ t, (a i t).rad.val ^ 2 ≤ (radNorms i).val ^ 2

/-- `product_of_integers` and `error_bound` (page of `arith/residue_product.py`), when no bit is reported: the pair
`(h, l)` is the product `S` of the stored middles up to `row1 col1 + row2 col2 + 2^-105 |h|`. -/
structure MiddleFits {k : Kind} {m n : ℕ} (h l : Arr k m n) (row1 row2 : Fin m → Float64Val)
    (col1 col2 : Fin n → Float64Val) (S : Fin m → Fin n → ℂ) : Prop where
  rows : ∀ i, ((row1 i).IsFin ∧ 0 ≤ (row1 i).val) ∧ ((row2 i).IsFin ∧ 0 ≤ (row2 i).val)
  cols : ∀ j, ((col1 j).IsFin ∧ 0 ≤ (col1 j).val) ∧ ((col2 j).IsFin ∧ 0 ≤ (col2 j).val)
  low : ∀ i j, (PairOf.mk (h i j) (l i j)).Low u
  error : ∀ i j, (h i j).IsFin → ‖(h i j).val + (l i j).val - S i j‖ ≤
    (row1 i).val * (col1 j).val + (row2 i).val * (col2 j).val + 2 ^ (-105 : ℤ) * (h i j).size

/-! ### `ball_product`, lines 831-842 -/

/-- The factor `f`: `_UP`, or `SQRT2_UP * _UP` for a complex product, lines 819-820. -/
noncomputable def factorUp (M : ArithModel) : Kind → Float64Val
  | .real => float64OneAddPow2Neg50
  | .complex => M.mul_rn (SQRT2_UP M) float64OneAddPow2Neg50

private lemma factorUp_spec (M : ArithModel) (k : Kind) :
    NonNegOrInf (factorUp M k) ∧ ((factorUp M k).IsFin → 1 + 4 * u ≤ (factorUp M k).val) := by
  have up0 : NonNegOrInf float64OneAddPow2Neg50 :=
    nonNegOrInf_of_fin trivial (by rw [val_up]; positivity)
  cases k with
  | real => exact ⟨up0, fun _ => up_ge⟩
  | complex =>
    obtain ⟨-, sf, sv⟩ := SQRT2_UP.bound M
    have s1 : 1 ≤ (SQRT2_UP M).val := le_trans (by rw [Real.le_sqrt] <;> norm_num) sv
    have s0 : NonNegOrInf (SQRT2_UP M) := nonNegOrInf_of_fin sf (le_trans zero_le_one s1)
    refine ⟨nonNegOrInf_mul_rn M s0 up0, fun fin => ?_⟩
    change 1 + 4 * u ≤ (M.mul_rn (SQRT2_UP M) float64OneAddPow2Neg50).val
    rw [mul_rn_val M fin, val_up]
    refine le_rn_of_le M ?_ ?_
    · have e : 1 + 4 * u = 1 + (2 : ℝ) ^ (-51 : ℤ) := by rw [u_eq]; norm_num
      rw [e]; exact isFloat64Unbounded_val (x := float64OneAddPow2Neg51) (by trivial)
    · have p := zpow_pos (two_pos : (0 : ℝ) < 2) (-50)
      have h1 : 1 + (2 : ℝ) ^ (-50 : ℤ) ≤ (SQRT2_UP M).val * (1 + (2 : ℝ) ^ (-50 : ℤ)) :=
        le_mul_of_one_le_left (by linarith) s1
      refine le_trans ?_ h1
      rw [u_eq]; norm_num

/-- `ball_product`, lines 837-842: the radius from the four error numbers of the product of the middles and from the
norms of the radii. `h`, `l` come from `product_of_integers`, `row1 ... col2` from `error_bound`, `radA`, `radB` are
the `rad_norms` of the two operands. -/
noncomputable def ball_product (M : ArithModel) {k : Kind} {m n : ℕ} (h l : Arr k m n)
    (row1 row2 radA : Fin m → Float64Val) (col1 col2 radB : Fin n → Float64Val) : BallMat k m n := fun i j =>
  let f := factorUp M k
  let r1 := M.mul_rn (M.add_rn (row1 i) (radA i)) f
  let r2 := M.mul_rn (M.add_rn (row2 i) (radA i)) f
  let c2 := M.mul_rn (M.add_rn (col2 j) (radB j)) float64OneAddPow2Neg50
  widenOf M (leafOf (h i j) (l i j) float64Zero) r1 (col1 j) r2 c2

private lemma sum_mul_le_of_sq {ι : Type} [Fintype ι] (f g : ι → ℝ) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (hf : ∑ t, f t ^ 2 ≤ x ^ 2) (hg : ∑ t, g t ^ 2 ≤ y ^ 2) : ∑ t, f t * g t ≤ x * y := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have le : (∑ t, f t * g t) ^ 2 ≤ (x * y) ^ 2 := by
    rw [mul_pow]
    exact cs.trans (mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  exact (abs_le_of_sq_le_sq' le (mul_nonneg x0 y0)).2

/-- How far the exact product is from the product of the middles. -/
private lemma product_gap {ι : Type} [Fintype ι] {A B a b : ι → ℂ} {α β : ι → ℝ} (ha : ∀ t, ‖A t - a t‖ ≤ α t)
    (hb : ∀ t, ‖B t - b t‖ ≤ β t) :
    ‖∑ t, A t * B t - ∑ t, a t * b t‖ ≤ ∑ t, (‖a t‖ * β t + α t * (‖b t‖ + β t)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  have e : A t * B t - a t * b t = (A t - a t) * B t + a t * (B t - b t) := by ring
  have bB : ‖B t‖ ≤ ‖b t‖ + β t := by
    have := norm_add_le (b t) (B t - b t)
    rw [add_sub_cancel] at this
    linarith [hb t]
  have α0 : 0 ≤ α t := le_trans (norm_nonneg _) (ha t)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul (ha t) bB (norm_nonneg _) α0
  have h2 := mul_le_mul_of_nonneg_left (hb t) (norm_nonneg (a t))
  linarith

/-- The middle of an enclosing ball with finite high words and radius. -/
private lemma mid_close : {k : Kind} → {x : BallOf k} → {X : ℂ} → x.Encloses X → x.hi.IsFin → x.rad.IsFin →
    ‖X - midpoint x‖ ≤ x.rad.val ∧ (PairOf.mk x.hi x.lo).Low (2 * u)
  | .real, x, X, h, hf, rf => by
    obtain ⟨fl, low, err⟩ := h.1.finite rf hf
    refine ⟨?_, fun _ => ⟨fl, low⟩⟩
    have e : X - midpoint (k := .real) x = ((X.re - ((RealBall.hi x).val + (RealBall.lo x).val) : ℝ) : ℂ) := by
      refine Complex.ext ?_ ?_
      · simp [midpoint, BallOf.hi, BallOf.lo, NumOf.val]
      · simp [midpoint, BallOf.hi, BallOf.lo, NumOf.val, h.2]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact err
  | .complex, x, X, h, hf, rf => by
    obtain ⟨f1, f2, l1, l2, err⟩ := h.finite rf hf.1 hf.2
    refine ⟨?_, fun _ => ⟨f1, l1⟩, fun _ => ⟨f2, l2⟩⟩
    have e : midpoint (k := .complex) x =
        (⟨(ComplexBall.hi x).val + (ComplexBall.lo x).val, (ComplexBall.ihi x).val + (ComplexBall.ilo x).val⟩ : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp [midpoint, BallOf.hi, BallOf.lo, NumOf.val, ComplexF.val]
    rw [e]; exact err

private lemma product_im {ka kb : Kind} {ι : Type} [Fintype ι] {x : ι → BallOf ka} {y : ι → BallOf kb}
    {A B : ι → ℂ} (ha : ∀ t, (x t).Encloses (A t)) (hb : ∀ t, (y t).Encloses (B t))
    (k : Kind.join ka kb = .real) : (∑ t, A t * B t).im = 0 := by
  obtain ⟨k1, k2⟩ := Kind.join_eq_real.1 k
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Complex.mul_im, (ha t).im_eq_zero k1, (hb t).im_eq_zero k2]
  ring

/-- The radii and the norms: by the inequality of Cauchy and Schwarz (page, `ball_product`, Why). -/
private lemma gap_bound {ι : Type} [Fintype ι] {A B a b : ι → ℂ} {α β : ι → ℝ} (ha : ∀ t, ‖A t - a t‖ ≤ α t)
    (hb : ∀ t, ‖B t - b t‖ ≤ β t) {ρ σ r c : ℝ} (ρ0 : 0 ≤ ρ) (σ0 : 0 ≤ σ) (r0 : 0 ≤ r) (c0 : 0 ≤ c)
    (sqA : ∑ t, α t ^ 2 ≤ ρ ^ 2) (sqB : ∑ t, β t ^ 2 ≤ σ ^ 2) (norm_a : ∑ t, ‖a t‖ ^ 2 ≤ r ^ 2)
    (norm_b : ∑ t, ‖b t‖ ^ 2 ≤ c ^ 2) : ‖∑ t, A t * B t - ∑ t, a t * b t‖ ≤ ρ * c + (r + ρ) * σ := by
  have gap := product_gap ha hb
  have s1 := sum_mul_le_of_sq α (fun t => ‖b t‖) ρ0 c0 sqA norm_b
  have s2 := sum_mul_le_of_sq (fun t => ‖a t‖) β r0 σ0 norm_a sqB
  have s3 := sum_mul_le_of_sq α β ρ0 σ0 sqA sqB
  have split : ∑ t, (‖a t‖ * β t + α t * (‖b t‖ + β t)) =
      ∑ t, ‖a t‖ * β t + (∑ t, α t * ‖b t‖ + ∑ t, α t * β t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [split] at gap
  linarith

/-- The part of `ball_product` that does not depend on how the operands were read. -/
private lemma product_core (M : ArithModel) {k : Kind} {m n : ℕ} {h l : Arr k m n}
    {row1 row2 radA : Fin m → Float64Val} {col1 col2 radB : Fin n → Float64Val} {S : Fin m → Fin n → ℂ}
    (product : MiddleFits h l row1 row2 col1 col2 S) (i : Fin m) (j : Fin n) (ra0 : NonNegOrInf (radA i))
    (rb0 : NonNegOrInf (radB j)) {Z : ℂ} (Zreal : k = .real → Z.im = 0)
    (gap : (radA i).IsFin → (radB j).IsFin →
      ‖Z - S i j‖ ≤ (radA i).val * (col1 j).val + ((row2 i).val + (radA i).val) * (radB j).val) :
    let s := ball_product M h l row1 row2 radA col1 col2 radB i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (s.rad.IsFin → (radA i).IsFin ∧ (radB j).IsFin) ∧ s.Encloses Z := by
  intro s
  obtain ⟨f0, f1⟩ := factorUp_spec M k
  have nn : ∀ {x : Float64Val}, x.IsFin ∧ 0 ≤ x.val → NonNegOrInf x := fun h => nonNegOrInf_of_fin h.1 h.2
  have row1_0 := nn (product.rows i).1
  have row2_0 := nn (product.rows i).2
  have col1_0 := nn (product.cols j).1
  have col2_0 := nn (product.cols j).2
  have up0 : NonNegOrInf float64OneAddPow2Neg50 :=
    nonNegOrInf_of_fin trivial (by rw [val_up]; positivity)
  have r1_0 := nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M row1_0 ra0) f0
  have r2_0 := nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M row2_0 ra0) f0
  have c2_0 := nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M col2_0 rb0) up0
  have zero0 : NonNegOrInf (leafOf (h i j) (l i j) float64Zero).rad := by
    rw [rad_leafOf]; exact nonNegOrInf_zero
  obtain ⟨words, n0, fin, enc⟩ := widenOf_contract M (leafOf (h i j) (l i j) float64Zero) r1_0 col1_0 r2_0 c2_0 zero0
  simp only [hi_leafOf, lo_leafOf, rad_leafOf] at words fin enc
  have hs : s.hi = h i j := words.1
  have ls : s.lo = l i j := words.2
  -- what a finite radius gives
  have facts : s.rad.IsFin → (h i j).IsFin ∧ (radA i).IsFin ∧ (radB j).IsFin ∧
      (row1 i).val * (col1 j).val + (row2 i).val * (col2 j).val + 2 ^ (-105 : ℤ) * (h i j).size +
        ((radA i).val * (col1 j).val + ((row2 i).val + (radA i).val) * (radB j).val) ≤
      (M.mul_rn (M.add_rn (row1 i) (radA i)) (factorUp M k)).val * (col1 j).val +
        (M.mul_rn (M.add_rn (row2 i) (radA i)) (factorUp M k)).val *
          (M.mul_rn (M.add_rn (col2 j) (radB j)) float64OneAddPow2Neg50).val +
        2 ^ (-105 : ℤ) * (h i j).size + float64Zero.val := by
    intro f
    obtain ⟨⟨fr1, -, fr2, fc2, fh, -⟩, -⟩ := fin f
    obtain ⟨-, fra, le1⟩ := add_mul_ge M row1_0 ra0 f1 fr1
    obtain ⟨-, -, le2⟩ := add_mul_ge M row2_0 ra0 f1 fr2
    obtain ⟨-, frb, le3⟩ := add_mul_ge M col2_0 rb0 (fun _ => up_ge) fc2
    refine ⟨fh, fra, frb, ?_⟩
    have c10 := (product.cols j).1.2
    have c20 := (product.cols j).2.2
    have r20 := (product.rows i).2.2
    have a0 : 0 ≤ (radA i).val := ra0.2 fra
    have b0 : 0 ≤ (radB j).val := rb0.2 frb
    have h1 := mul_le_mul_of_nonneg_right le1 c10
    have h2 := mul_le_mul le2 le3 (add_nonneg c20 b0) (le_trans (add_nonneg r20 a0) le2)
    have h3 := mul_nonneg a0 c20
    have z : float64Zero.val = 0 := rfl
    rw [z]
    nlinarith
  refine ⟨⟨hs, ls, by rw [hs, ls]; exact product.low i j⟩, n0, fun f => ?_, ?_⟩
  · obtain ⟨-, fra, frb, -⟩ := facts f
    exact ⟨fra, frb⟩
  refine enc _ Zreal (product.low i j) fun f => ?_
  obtain ⟨fh, fra, frb, le⟩ := facts f
  refine le_trans ?_ le
  have g := gap fra frb
  have err := product.error i j fh
  have tri := norm_sub_le_norm_sub_add_norm_sub Z (S i j) ((h i j).val + (l i j).val)
  rw [norm_sub_rev (S i j)] at tri
  linarith

/-- The page, `ball_product`, Concludes: for real and for complex operands the ball encloses
`Z_ij = Σ_t A_it B_jt`; the words are those of the product of the middles; a finite radius forces finite radii in the
two rows. There is no conjugation. `norm_a`, `norm_b` are `row2 ≥ ‖a‖` and `col1 ≥ ‖b‖` (`error_bound`, "one by
one"). The rows of `a` and of `b` have one index type `ι`: this is the assumption of equal true length, which no line
tests and which the callers supply (page, `ball_product`, Assumes). -/
theorem ball_product.contract (M : ArithModel) {ka kb : Kind} {m n : ℕ} {ι : Type} [Fintype ι]
    {a : Fin m → ι → BallOf ka} {b : Fin n → ι → BallOf kb} {A : Fin m → ι → ℂ} {B : Fin n → ι → ℂ}
    {h l : Arr (Kind.join ka kb) m n} {row1 row2 radA : Fin m → Float64Val} {col1 col2 radB : Fin n → Float64Val}
    (left : RowsFit a A radA) (right : RowsFit b B radB)
    (product : MiddleFits h l row1 row2 col1 col2 fun i j => ∑ t, midpoint (a i t) * midpoint (b j t))
    (norm_a : ∀ i, ∑ t, ‖midpoint (a i t)‖ ^ 2 ≤ (row2 i).val ^ 2)
    (norm_b : ∀ j, ∑ t, ‖midpoint (b j t)‖ ^ 2 ≤ (col1 j).val ^ 2) (i : Fin m) (j : Fin n) :
    let s := ball_product M h l row1 row2 radA col1 col2 radB i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (s.rad.IsFin → ∀ t, (a i t).rad.IsFin ∧ (b j t).rad.IsFin) ∧
    s.Encloses (∑ t, A i t * B j t) := by
  intro s
  have ra0 := left.norms_nonneg i
  have rb0 := right.norms_nonneg j
  have gap : (radA i).IsFin → (radB j).IsFin →
      ‖∑ t, A i t * B j t - ∑ t, midpoint (a i t) * midpoint (b j t)‖ ≤
        (radA i).val * (col1 j).val + ((row2 i).val + (radA i).val) * (radB j).val := by
    intro fra frb
    obtain ⟨(finA : ∀ t, (a i t).rad.IsFin), sqA⟩ := left.norms i fra
    obtain ⟨(finB : ∀ t, (b j t).rad.IsFin), sqB⟩ := right.norms j frb
    exact gap_bound (fun t => (mid_close (left.encloses i t) (left.finite i t) (finA t)).1)
      (fun t => (mid_close (right.encloses j t) (right.finite j t) (finB t)).1) (ra0.2 fra) (rb0.2 frb)
      (product.rows i).2.2 (product.cols j).1.2 sqA sqB (norm_a i) (norm_b j)
  obtain ⟨words, n0, fin, enc⟩ := product_core M product i j ra0 rb0
    (product_im (left.encloses i) (right.encloses j)) gap
  refine ⟨words, n0, fun f t => ?_, enc⟩
  obtain ⟨fra, frb⟩ := fin f
  exact ⟨(left.norms i fra).1 t, (right.norms j frb).1 t⟩

/-- The real reading of complex rows (`real`): rows of length `2 K` with the real and the imaginary parts. Their
product is the real part of `Σ A conj B`. -/
theorem sum_real_reading {ι : Type} [Fintype ι] (A B : ι → ℂ) :
    ∑ t : ι ⊕ ι, ((Sum.elim (fun k => (A k).re) (fun k => (A k).im) t : ℝ) : ℂ) *
        ((Sum.elim (fun k => (B k).re) (fun k => (B k).im) t : ℝ) : ℂ) =
      (((∑ k, A k * starRingEnd ℂ (B k)).re : ℝ) : ℂ) := by
  rw [Fintype.sum_sum_type, Complex.re_sum]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  push_cast
  ring

/-- The same when both complex operands are read as real rows (`IntegerOperand` with `real`, lines 803-806). The
words are split into `2 K` real numbers; the radii are not, and their norms are over the `K` complex entries. The ball
encloses the real part of `Σ_t A_it conj(B_jt)`. -/
theorem ball_product.contract_real (M : ArithModel) {m n : ℕ} {ι : Type} [Fintype ι]
    {a : Fin m → ι → BallOf .complex} {b : Fin n → ι → BallOf .complex} {A : Fin m → ι → ℂ} {B : Fin n → ι → ℂ}
    {h l : Arr .real m n} {row1 row2 radA : Fin m → Float64Val} {col1 col2 radB : Fin n → Float64Val}
    (left : RowsFit a A radA) (right : RowsFit b B radB)
    (product : MiddleFits h l row1 row2 col1 col2 fun i j =>
      ∑ t : ι ⊕ ι,
        ((Sum.elim (fun k => (midpoint (a i k)).re) (fun k => (midpoint (a i k)).im) t : ℝ) : ℂ) *
        ((Sum.elim (fun k => (midpoint (b j k)).re) (fun k => (midpoint (b j k)).im) t : ℝ) : ℂ))
    (norm_a : ∀ i, ∑ t, ‖midpoint (a i t)‖ ^ 2 ≤ (row2 i).val ^ 2)
    (norm_b : ∀ j, ∑ t, ‖midpoint (b j t)‖ ^ 2 ≤ (col1 j).val ^ 2) (i : Fin m) (j : Fin n) :
    let s := ball_product M h l row1 row2 radA col1 col2 radB i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (s.rad.IsFin → ∀ t, (a i t).rad.IsFin ∧ (b j t).rad.IsFin) ∧
    s.Encloses (((∑ t, A i t * starRingEnd ℂ (B j t)).re : ℝ) : ℂ) := by
  intro s
  have ra0 := left.norms_nonneg i
  have rb0 := right.norms_nonneg j
  have gap : (radA i).IsFin → (radB j).IsFin →
      ‖(((∑ t, A i t * starRingEnd ℂ (B j t)).re : ℝ) : ℂ) - ∑ t : ι ⊕ ι,
          ((Sum.elim (fun k => (midpoint (a i k)).re) (fun k => (midpoint (a i k)).im) t : ℝ) : ℂ) *
          ((Sum.elim (fun k => (midpoint (b j k)).re) (fun k => (midpoint (b j k)).im) t : ℝ) : ℂ)‖ ≤
        (radA i).val * (col1 j).val + ((row2 i).val + (radA i).val) * (radB j).val := by
    intro fra frb
    obtain ⟨(finA : ∀ t, (a i t).rad.IsFin), sqA⟩ := left.norms i fra
    obtain ⟨(finB : ∀ t, (b j t).rad.IsFin), sqB⟩ := right.norms j frb
    have conjB : ∀ t, ‖starRingEnd ℂ (B j t) - starRingEnd ℂ (midpoint (b j t))‖ ≤ (b j t).rad.val := fun t => by
      rw [← map_sub, Complex.norm_conj]
      exact (mid_close (right.encloses j t) (right.finite j t) (finB t)).1
    have g := gap_bound (fun t => (mid_close (left.encloses i t) (left.finite i t) (finA t)).1) conjB
      (ra0.2 fra) (rb0.2 frb) (product.rows i).2.2 (product.cols j).1.2 sqA sqB (norm_a i)
      (by simpa only [Complex.norm_conj] using norm_b j)
    rw [sum_real_reading, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans g
  obtain ⟨words, n0, fin, enc⟩ := product_core M product i j ra0 rb0 (fun _ => Complex.ofReal_im _) gap
  refine ⟨words, n0, fun f t => ?_, enc⟩
  obtain ⟨fra, frb⟩ := fin f
  exact ⟨(left.norms i fra).1 t, (right.norms j frb).1 t⟩

/-! ### `ball_product_sharp`, lines 863-888 -/

/-- `_modulus`, lines 844-848: an upper bound of the modulus of the high words, rounded to nearest and enlarged. -/
noncomputable def modOf (M : ArithModel) : {k : Kind} → NumOf k → Float64Val
  | .real, h => M.mul_rn (h : Float64Val).abs float64OneAddPow2Neg50
  | .complex, h => M.mul_rn (M.add_rn (h : ComplexF).1.abs (h : ComplexF).2.abs) float64OneAddPow2Neg50

/-- A row of the left matrix of the second product, line 873: `[mod(a), 2^100 rad]`, small entries raised. -/
noncomputable def sharpLeft (M : ArithModel) {k : Kind} {ι : Type} (a : ι → BallOf k) : ι ⊕ ι → Float64Val :=
  Sum.elim (fun t => floorPositive (modOf M (a t).hi))
    (fun t => floorPositive (M.mul_rn (a t).rad float64Pow2Pos100))

/-- A row of the right matrix, line 876: `[2^100 rad, (mod(b) + rad) _UP]`. -/
noncomputable def sharpRight (M : ArithModel) {k : Kind} {ι : Type} (b : ι → BallOf k) : ι ⊕ ι → Float64Val :=
  Sum.elim (fun t => floorPositive (M.mul_rn (b t).rad float64Pow2Pos100))
    (fun t => floorPositive (M.mul_rn (M.add_rn (modOf M (b t).hi) (b t).rad) float64OneAddPow2Neg50))

/-- `ball_product_sharp`, lines 880-888. `h`, `l`, `row1 ... col2` come from the product of the middles; `r0` is the
high word of the second product (of the matrices `sharpLeft`, `sharpRight`), `fRow1 ... fCol2` are its four error
numbers. -/
noncomputable def ball_product_sharp (M : ArithModel) {k : Kind} {m n : ℕ} (h l : Arr k m n)
    (row1 row2 : Fin m → Float64Val) (col1 col2 : Fin n → Float64Val) (r0 : Fin m → Fin n → Float64Val)
    (fRow1 fRow2 : Fin m → Float64Val) (fCol1 fCol2 : Fin n → Float64Val) : BallMat k m n := fun i j =>
  let f := factorUp M k
  let inner := widenOf M (leafOf (h i j) (l i j) (M.mul_rn (r0 i j).abs float64Pow2Neg100MulUp))
    (M.mul_rn (fRow1 i) float64Pow2Neg100) (fCol1 j) (M.mul_rn (fRow2 i) float64Pow2Neg100) (fCol2 j)
  widenOf M inner (M.mul_rn (row1 i) f) (col1 j) (M.mul_rn (row2 i) f) (col2 j)

/-- What the second call of `to_integers`, `product_of_integers` and `error_bound` gives when no bit is reported
(page of `arith/residue_product.py`). `r0lo` is the low word of the result, which the program drops. The three lower
bounds say that `fRow1`, `fRow2`, `r0` are 0 or not tiny; they hold for all inputs (see the fields). -/
structure SecondFits {m n : ℕ} {ι : Type} [Fintype ι] (X : Fin m → ι → Float64Val) (Y : Fin n → ι → Float64Val)
    (r0 : Fin m → Fin n → Float64Val) (r0lo : Fin m → Fin n → ℝ) (fRow1 fRow2 : Fin m → Float64Val)
    (fCol1 fCol2 : Fin n → Float64Val) : Prop where
  /-- `to_integers` reports an entry that is not finite. -/
  inputs : (∀ i t, (X i t).IsFin) ∧ ∀ j t, (Y j t).IsFin
  /-- `error_bound` (`arith/residue_product.md`): finite; 0 if norm and rest of the row are 0 (the bound from above);
  otherwise at least about `2^-682`, as the norm is at least `2^-537` ("No product here is below `2^-704` unless it is
  0"). -/
  rows : ∀ i, ((fRow1 i).IsFin ∧ ((fRow1 i).val = 0 ∨ (2 : ℝ) ^ (-704 : ℤ) ≤ (fRow1 i).val)) ∧
    ((fRow2 i).IsFin ∧ ((fRow2 i).val = 0 ∨ (2 : ℝ) ^ (-704 : ℤ) ≤ (fRow2 i).val))
  cols : ∀ j, ((fCol1 j).IsFin ∧ 0 ≤ (fCol1 j).val) ∧ ((fCol2 j).IsFin ∧ 0 ≤ (fCol2 j).val)
  /-- Finite: `crt_entries` (`arith/kernels/residue_product.md`). Zero or not tiny: `crt_tile`, conclusions 1 and 3
  (`arith/residue_product.md`): the word is 0 or about the integer times `2^-(s+t)` at least, and `to_integers`,
  conclusion 4, gives `s, t ≤ 40 + 340`. -/
  high : ∀ i j, (r0 i j).IsFin ∧ ((r0 i j).val = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ |(r0 i j).val|)
  low : ∀ i j, |r0lo i j| ≤ u * |(r0 i j).val|
  error : ∀ i j, |(r0 i j).val + r0lo i j - ∑ t, (X i t).val * (Y j t).val| ≤
    (fRow1 i).val * (fCol1 j).val + (fRow2 i).val * (fCol2 j).val + 2 ^ (-105 : ℤ) * |(r0 i j).val|

private lemma floorPositive_spec {x : Float64Val} (h : (floorPositive x).IsFin) :
    x.IsFin ∧ x.val ≤ (floorPositive x).val := by
  cases x with
  | finite v hv =>
    refine ⟨trivial, ?_⟩
    unfold floorPositive
    dsimp only
    split_ifs with c
    · exact c.2.le
    · exact le_rfl
  | posInf => exact h.elim
  | negInf => exact h.elim
  | nan => exact h.elim

/-- A double times a power of two with exponent `≥ 0` is a double of the unbounded format. -/
private lemma unbounded_scale {x : ℝ} (hx : IsFloat64Unbounded x) {j : ℤ} (hj : 0 ≤ j) :
    IsFloat64Unbounded (x * 2 ^ j) := by
  obtain ⟨n, e, hn, he, rfl⟩ := hx
  exact ⟨n, e + j, hn, by omega, by rw [zpow_add₀ two_ne_zero]; ring⟩

private lemma times_pow100 (M : ArithModel) {r : Float64Val} (h : (M.mul_rn r float64Pow2Pos100).IsFin) :
    r.IsFin ∧ r.val * 2 ^ (100 : ℤ) = (M.mul_rn r float64Pow2Pos100).val := by
  have hr := (mul_rn_isFin_args M h).1
  refine ⟨hr, ?_⟩
  rw [mul_rn_val M h]
  exact (rn_of_unbounded M (unbounded_scale (isFloat64Unbounded_val hr) (by norm_num))).symm

/-- `RN(f 2^-100)` is exact for `f = 0` and for `f ≥ 2^-704`. -/
private lemma times_pow_neg100 (M : ArithModel) {f : Float64Val} (hf : f.IsFin)
    (h : f.val = 0 ∨ (2 : ℝ) ^ (-704 : ℤ) ≤ f.val) :
    (M.mul_rn f float64Pow2Neg100).IsFin ∧ (M.mul_rn f float64Pow2Neg100).val = f.val * 2 ^ (-100 : ℤ) := by
  have fl : IsFloat64 (f.val * 2 ^ (-100 : ℤ)) := by
    rcases h with z | big
    · rw [z, zero_mul]; exact isFloat64_zero
    have f0 : 0 ≤ f.val := le_trans (by positivity) big
    have le1 : (2 : ℝ) ^ (-100 : ℤ) ≤ 1 := by norm_num
    refine ⟨?_, le_trans ?_ (abs_val_le_omegaMax hf)⟩
    · obtain ⟨n, e, hn, he, hx⟩ := isFloat64Unbounded_val hf
      have e_big : -757 ≤ e := by
        by_contra c
        have h1 : f.val < (2 : ℝ) ^ (53 : ℤ) * 2 ^ e := by
          rw [hx]
          refine mul_lt_mul_of_pos_right ?_ (zpow_pos two_pos _)
          have : n < 2 ^ 53 := by have := (le_abs_self n).trans hn; omega
          exact_mod_cast this
        have h2 : (2 : ℝ) ^ (53 : ℤ) * 2 ^ e ≤ 2 ^ (-704 : ℤ) := by
          rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by omega)
        linarith
      exact ⟨n, e - 100, hn, by omega, by
        rw [hx, mul_assoc, ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), sub_eq_add_neg]⟩
    · rw [abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) _)]
      exact mul_le_of_le_one_right (abs_nonneg _) le1
  have e : M.mul_rn f float64Pow2Neg100 = .finite (f.val * 2 ^ (-100 : ℤ)) fl :=
    mul_rn_of_exact M (a := f) (b := float64Pow2Neg100) hf (by trivial) fl
  rw [e]; exact ⟨trivial, rfl⟩

/-- The radius of the inner ball of line 884. -/
private lemma inner_radius (M : ArithModel) {r : Float64Val} (hr : r.IsFin)
    (h : r.val = 0 ∨ (2 : ℝ) ^ (-900 : ℤ) ≤ |r.val|) :
    let s := M.mul_rn r.abs float64Pow2Neg100MulUp
    s.IsFin ∧ 0 ≤ s.val ∧ 2 ^ (-100 : ℤ) * (|r.val| * (1 + u + 2 ^ (-105 : ℤ))) ≤ s.val := by
  intro s
  set c : ℝ := (2 : ℝ) ^ (-100 : ℤ) * (1 + (2 : ℝ) ^ (-50 : ℤ)) with hc
  have c0 : 0 ≤ c := by positivity
  have c1 : c ≤ 1 := by rw [hc]; norm_num
  have a0 := abs_nonneg r.val
  have t0 : 0 ≤ |r.val| * c := mul_nonneg a0 c0
  have t1 : |r.val| * c ≤ |r.val| := mul_le_of_le_one_right a0 c1
  have rf := isFloat64_abs (isFloat64_val hr)
  have bounded : |M.rn (|r.val| * c)| ≤ omegaMax := by
    rw [abs_of_nonneg (rn_nonneg M t0)]
    exact le_trans (rn_le_of_le M rf.1 t1) (le_trans (le_of_eq (abs_abs _).symm) rf.2)
  have ab : r.abs.IsFin ∧ r.abs.val = |r.val| := ⟨isFin_abs_iff.2 hr, val_abs r⟩
  have es : s = roundRNVal M.rn M.rn_mem (|r.val| * c) := by
    show M.mul_rn r.abs float64Pow2Neg100MulUp = _
    rw [mul_rn_finite M ab.1 (by trivial), ab.2]; rfl
  have sf : s.IsFin := by rw [es]; exact (roundRNVal_isFin_iff M).2 bounded
  have sv : s.val = M.rn (|r.val| * c) := by rw [es] at sf ⊢; exact roundRNVal_val M sf
  refine ⟨sf, by rw [sv]; exact rn_nonneg M t0, ?_⟩
  rw [sv]
  rcases h with z | big
  · rw [z, abs_zero, zero_mul, zero_mul, mul_zero, rn_zero]
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ |r.val| * c := by
    have h1 : (2 : ℝ) ^ (-900 : ℤ) * 2 ^ (-100 : ℤ) ≤ |r.val| * c := by
      refine mul_le_mul big ?_ (by positivity) a0
      rw [hc]; exact le_mul_of_one_le_right (by positivity) (by
        have := zpow_pos (two_pos : (0 : ℝ) < 2) (-50); linarith)
    refine le_trans ?_ h1
    rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have err := abs_le.1 (rn_rel_err_pos M normal)
  have low : (1 - u) * (|r.val| * c) ≤ M.rn (|r.val| * c) := by linarith [err.1]
  refine le_trans ?_ low
  have num : 1 + u + (2 : ℝ) ^ (-105 : ℤ) ≤ (1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
    rw [u_eq]; norm_num
  calc (2 : ℝ) ^ (-100 : ℤ) * (|r.val| * (1 + u + 2 ^ (-105 : ℤ)))
      ≤ 2 ^ (-100 : ℤ) * (|r.val| * ((1 - u) * (1 + 2 ^ (-50 : ℤ)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left num a0) (by positivity)
    _ = (1 - u) * (|r.val| * c) := by rw [hc]; ring

/-- `mod(h)` is at least the modulus of the middle, although the low words are only at most `2 u |h|`. -/
private lemma mod_bound (M : ArithModel) {h l : Float64Val} (hh : h.IsFin) (hl : l.IsFin)
    (low : |l.val| ≤ 2 * u * |h.val|) (mf : (M.mul_rn h.abs float64OneAddPow2Neg50).IsFin) :
    |h.val + l.val| ≤ (M.mul_rn h.abs float64OneAddPow2Neg50).val := by
  have ab : h.abs.val = |h.val| := val_abs h
  rw [mul_rn_val M mf, ab, val_up]
  have a0 := abs_nonneg h.val
  have up1 : (1 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ) := by
    have := zpow_pos (two_pos : (0 : ℝ) < 2) (-50); linarith
  have le_up : |h.val| ≤ |h.val| * (1 + 2 ^ (-50 : ℤ)) := le_mul_of_one_le_right a0 up1
  have tri := abs_add_le h.val l.val
  rcases lt_or_ge |h.val| ((2 : ℝ) ^ (-1022 : ℤ)) with small | normal
  · rw [low_zero hl low small, add_zero]
    exact le_rn_of_le M (isFloat64_abs (isFloat64_val hh)).1 le_up
  have err := abs_le.1 (rn_rel_err_pos M (le_trans normal le_up))
  have num : 1 + 2 * u ≤ (1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by rw [u_eq]; norm_num
  have h1 := mul_le_mul_of_nonneg_left num a0
  linarith [err.1]

private lemma mod_bound2 (M : ArithModel) {h1 h2 l1 l2 : Float64Val} (f1 : h1.IsFin) (f2 : h2.IsFin) (g1 : l1.IsFin)
    (g2 : l2.IsFin) (low1 : |l1.val| ≤ 2 * u * |h1.val|) (low2 : |l2.val| ≤ 2 * u * |h2.val|)
    (mf : (M.mul_rn (M.add_rn h1.abs h2.abs) float64OneAddPow2Neg50).IsFin) :
    |h1.val + l1.val| + |h2.val + l2.val| ≤ (M.mul_rn (M.add_rn h1.abs h2.abs) float64OneAddPow2Neg50).val := by
  have sf := (mul_rn_isFin_args M mf).1
  have sv : (M.add_rn h1.abs h2.abs).val = M.rn (|h1.val| + |h2.val|) := by
    rw [add_rn_val M sf, val_abs, val_abs]
  rw [mul_rn_val M mf, sv, val_up]
  have a0 := abs_nonneg h1.val
  have b0 := abs_nonneg h2.val
  have F1 := (isFloat64_abs (isFloat64_val f1)).1
  have F2 := (isFloat64_abs (isFloat64_val f2)).1
  have s0 : 0 ≤ M.rn (|h1.val| + |h2.val|) := rn_nonneg M (add_nonneg a0 b0)
  have up1 : (1 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ) := by
    have := zpow_pos (two_pos : (0 : ℝ) < 2) (-50); linarith
  have le_up := le_mul_of_one_le_right s0 up1
  have t1 := abs_add_le h1.val l1.val
  have t2 := abs_add_le h2.val l2.val
  rcases lt_or_ge (|h1.val| + |h2.val|) ((2 : ℝ) ^ (-1022 : ℤ)) with small | normal
  · have sum : IsFloat64Unbounded (|h1.val| + |h2.val|) :=
      isFloat64Unbounded_add_of_small F1 F2 (by rwa [abs_of_nonneg (add_nonneg a0 b0)])
    have z1 := low_zero g1 low1 (lt_of_le_of_lt (le_add_of_nonneg_right b0) small)
    have z2 := low_zero g2 low2 (lt_of_le_of_lt (le_add_of_nonneg_left a0) small)
    rw [z1, z2, add_zero, add_zero]
    refine le_rn_of_le M sum ?_
    rwa [rn_of_unbounded M sum] at le_up ⊢
  have low : (1 - u) * (|h1.val| + |h2.val|) ≤ M.rn (|h1.val| + |h2.val|) :=
    rn_add_ge M F1 F2 (add_nonneg a0 b0)
  have sbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (|h1.val| + |h2.val|) :=
    le_rn_of_le M (isFloat64_zpow (by norm_num) (by norm_num)).1 normal
  have err := abs_le.1 (rn_rel_err_pos M (le_trans sbig le_up))
  have num : 1 + 2 * u ≤ (1 - u) * ((1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by rw [u_eq]; norm_num
  have h3 := mul_le_mul_of_nonneg_left num (add_nonneg a0 b0)
  have u1 : 0 ≤ (1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ)) :=
    mul_nonneg (by have := u_lt_one; linarith) (by linarith)
  have h4 := mul_le_mul_of_nonneg_right low u1
  linarith [err.1]

private lemma mod_ge : {k : Kind} → (M : ArithModel) → {h l : NumOf k} → h.IsFin → (PairOf.mk h l).Low (2 * u) →
    (modOf M h).IsFin → ‖h.val + l.val‖ ≤ (modOf M h).val
  | .real, M, h, l, hf, low, mf => by
    obtain ⟨g, le⟩ := low hf
    have e : NumOf.val (k := .real) h + NumOf.val (k := .real) l =
        ((Float64Val.val h + Float64Val.val l : ℝ) : ℂ) := by simp [NumOf.val]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact mod_bound M hf g le mf
  | .complex, M, h, l, hf, low, mf => by
    obtain ⟨g1, le1⟩ := low.1 hf.1
    obtain ⟨g2, le2⟩ := low.2 hf.2
    have e : NumOf.val (k := .complex) h + NumOf.val (k := .complex) l =
        (⟨(h : ComplexF).1.val + (l : ComplexF).1.val, (h : ComplexF).2.val + (l : ComplexF).2.val⟩ : ℂ) := by
      refine Complex.ext ?_ ?_ <;> simp [NumOf.val, ComplexF.val]
    rw [e]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (mod_bound2 M hf.1 hf.2 g1 g2 le1 le2 mf)

private lemma modOf_nonneg : {k : Kind} → (M : ArithModel) → (h : NumOf k) → NonNegOrInf (modOf M h)
  | .real, M, _ => nonNegOrInf_mul_rn M (nonNegOrInf_abs _)
      (nonNegOrInf_of_fin trivial (by rw [val_up]; positivity))
  | .complex, M, _ => nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _))
      (nonNegOrInf_of_fin trivial (by rw [val_up]; positivity))

/-- The page, `ball_product_sharp`, Concludes: the ball encloses `Z_ij = Σ_t A_it B_jt`, the words are those of the
product of the middles, and all radii of the two rows are finite. The low words of the operands are only asked to be
at most `2 u |h|`, which is part of "encloses". The supporting theorem RND-30 asks `|l| ≤ u |h|` and is not used. As in
`ball_product` the one index type `ι` is the equal true length (page, Assumes; supplied by the callers). The same `a`,
`b` stand in the product of the middles and in the moduli: the arrays were not changed since the operands were made
(page, Assumes; `arith/backends.py:261, 269, 280`). -/
theorem ball_product_sharp.contract (M : ArithModel) {ka kb : Kind} {m n : ℕ} {ι : Type} [Fintype ι]
    {a : Fin m → ι → BallOf ka} {b : Fin n → ι → BallOf kb} {A : Fin m → ι → ℂ} {B : Fin n → ι → ℂ}
    {h l : Arr (Kind.join ka kb) m n} {row1 row2 : Fin m → Float64Val} {col1 col2 : Fin n → Float64Val}
    {r0 : Fin m → Fin n → Float64Val} {r0lo : Fin m → Fin n → ℝ} {fRow1 fRow2 : Fin m → Float64Val}
    {fCol1 fCol2 : Fin n → Float64Val}
    (encA : ∀ i t, (a i t).Encloses (A i t)) (finA : ∀ i t, (a i t).hi.IsFin)
    (encB : ∀ j t, (b j t).Encloses (B j t)) (finB : ∀ j t, (b j t).hi.IsFin)
    (product : MiddleFits h l row1 row2 col1 col2 fun i j => ∑ t, midpoint (a i t) * midpoint (b j t))
    (second : SecondFits (fun i => sharpLeft M (a i)) (fun j => sharpRight M (b j)) r0 r0lo fRow1 fRow2 fCol1 fCol2)
    (i : Fin m) (j : Fin n) :
    let s := ball_product_sharp M h l row1 row2 col1 col2 r0 fRow1 fRow2 fCol1 fCol2 i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (∀ t, (a i t).rad.IsFin ∧ (b j t).rad.IsFin) ∧
    s.Encloses (∑ t, A i t * B j t) := by
  intro s
  -- the entries of the second product
  have XL : ∀ t, (floorPositive (modOf M (a i t).hi)).IsFin := fun t => second.inputs.1 i (.inl t)
  have XR : ∀ t, (floorPositive (M.mul_rn (a i t).rad float64Pow2Pos100)).IsFin := fun t => second.inputs.1 i (.inr t)
  have YL : ∀ t, (floorPositive (M.mul_rn (b j t).rad float64Pow2Pos100)).IsFin := fun t => second.inputs.2 j (.inl t)
  have YR : ∀ t, (floorPositive (M.mul_rn (M.add_rn (modOf M (b j t).hi) (b j t).rad)
      float64OneAddPow2Neg50)).IsFin := fun t => second.inputs.2 j (.inr t)
  have ra : ∀ t, (a i t).rad.IsFin := fun t => (times_pow100 M (floorPositive_spec (XR t)).1).1
  have rb : ∀ t, (b j t).rad.IsFin := fun t => (times_pow100 M (floorPositive_spec (YL t)).1).1
  have ra0 : ∀ t, 0 ≤ (a i t).rad.val := fun t => (encA i t).rad_nonneg.2 (ra t)
  have rb0 : ∀ t, 0 ≤ (b j t).rad.val := fun t => (encB j t).rad_nonneg.2 (rb t)
  have mA := fun t => mid_close (encA i t) (finA i t) (ra t)
  have mB := fun t => mid_close (encB j t) (finB j t) (rb t)
  have p100 : (0 : ℝ) < 2 ^ (100 : ℤ) := zpow_pos two_pos _
  -- the four entries of the second product bound the four factors
  have b1 : ∀ t, ‖midpoint (a i t)‖ ≤ (floorPositive (modOf M (a i t).hi)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (XL t)
    exact (mod_ge M (finA i t) (mA t).2 mf).trans le
  have b2 : ∀ t, (a i t).rad.val * 2 ^ (100 : ℤ) ≤
      (floorPositive (M.mul_rn (a i t).rad float64Pow2Pos100)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (XR t)
    exact (times_pow100 M mf).2.le.trans le
  have b3 : ∀ t, (b j t).rad.val * 2 ^ (100 : ℤ) ≤
      (floorPositive (M.mul_rn (b j t).rad float64Pow2Pos100)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (YL t)
    exact (times_pow100 M mf).2.le.trans le
  have b4 : ∀ t, ‖midpoint (b j t)‖ + (b j t).rad.val ≤ (floorPositive (M.mul_rn
      (M.add_rn (modOf M (b j t).hi) (b j t).rad) float64OneAddPow2Neg50)).val := fun t => by
    obtain ⟨mf, le⟩ := floorPositive_spec (YR t)
    obtain ⟨fm, -, sum⟩ := add_mul_ge M (modOf_nonneg M (b j t).hi) (encB j t).rad_nonneg (fun _ => up_ge) mf
    have := mod_ge M (finB j t) (mB t).2 fm
    change ‖midpoint (b j t)‖ ≤ _ at this
    linarith
  set Y : ℝ := ∑ t, (sharpLeft M (a i) t).val * (sharpRight M (b j) t).val with hY
  set G : ℝ := ∑ t, (‖midpoint (a i t)‖ * (b j t).rad.val +
    (a i t).rad.val * (‖midpoint (b j t)‖ + (b j t).rad.val)) with hG
  have GY : 2 ^ (100 : ℤ) * G ≤ Y := by
    rw [hY, hG, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := mul_le_mul (b1 t) (b3 t) (mul_nonneg (rb0 t) p100.le) (le_trans (norm_nonneg _) (b1 t))
    have h2 := mul_le_mul (b2 t) (b4 t) (add_nonneg (norm_nonneg _) (rb0 t))
      (le_trans (mul_nonneg (ra0 t) p100.le) (b2 t))
    have e : 2 ^ (100 : ℤ) * (‖midpoint (a i t)‖ * (b j t).rad.val +
          (a i t).rad.val * (‖midpoint (b j t)‖ + (b j t).rad.val)) =
        ‖midpoint (a i t)‖ * ((b j t).rad.val * 2 ^ (100 : ℤ)) +
          ((a i t).rad.val * 2 ^ (100 : ℤ)) * (‖midpoint (b j t)‖ + (b j t).rad.val) := by ring
    rw [e]
    exact add_le_add h1 h2
  -- the radii of the two nodes
  obtain ⟨⟨f1f, f1b⟩, ⟨f2f, f2b⟩⟩ := second.rows i
  obtain ⟨⟨g1f, g10⟩, ⟨g2f, g20⟩⟩ := second.cols j
  obtain ⟨s1f, s1v⟩ := times_pow_neg100 M f1f f1b
  obtain ⟨s2f, s2v⟩ := times_pow_neg100 M f2f f2b
  have f10 : 0 ≤ (fRow1 i).val := by
    rcases f1b with z | b
    · exact z.ge
    · exact le_trans (by positivity) b
  have f20 : 0 ≤ (fRow2 i).val := by
    rcases f2b with z | b
    · exact z.ge
    · exact le_trans (by positivity) b
  have pn : (0 : ℝ) < 2 ^ (-100 : ℤ) := zpow_pos two_pos _
  have nn1 : NonNegOrInf (M.mul_rn (fRow1 i) float64Pow2Neg100) :=
    nonNegOrInf_of_fin s1f (by rw [s1v]; exact mul_nonneg f10 pn.le)
  have nn2 : NonNegOrInf (M.mul_rn (fRow2 i) float64Pow2Neg100) :=
    nonNegOrInf_of_fin s2f (by rw [s2v]; exact mul_nonneg f20 pn.le)
  have gn1 := nonNegOrInf_of_fin g1f g10
  have gn2 := nonNegOrInf_of_fin g2f g20
  obtain ⟨hf0, low0⟩ := second.high i j
  obtain ⟨iF, i0, iR⟩ := inner_radius M hf0 low0
  have zero0 : NonNegOrInf (leafOf (h i j) (l i j) (M.mul_rn (r0 i j).abs float64Pow2Neg100MulUp)).rad := by
    rw [rad_leafOf]; exact nonNegOrInf_of_fin iF i0
  obtain ⟨words1, n1, fin1, -⟩ := widenOf_contract M
    (leafOf (h i j) (l i j) (M.mul_rn (r0 i j).abs float64Pow2Neg100MulUp)) nn1 gn1 nn2 gn2 zero0
  simp only [hi_leafOf, lo_leafOf, rad_leafOf] at words1 fin1
  set inner := widenOf M (leafOf (h i j) (l i j) (M.mul_rn (r0 i j).abs float64Pow2Neg100MulUp))
    (M.mul_rn (fRow1 i) float64Pow2Neg100) (fCol1 j) (M.mul_rn (fRow2 i) float64Pow2Neg100) (fCol2 j) with hinner
  -- the outer node
  obtain ⟨f0, f1⟩ := factorUp_spec M (Kind.join ka kb)
  have nn : ∀ {x : Float64Val}, x.IsFin ∧ 0 ≤ x.val → NonNegOrInf x := fun h => nonNegOrInf_of_fin h.1 h.2
  have row1_0 := nn (product.rows i).1
  have row2_0 := nn (product.rows i).2
  have col1_0 := nn (product.cols j).1
  have col2_0 := nn (product.cols j).2
  have e1_0 := nonNegOrInf_mul_rn M row1_0 f0
  have e2_0 := nonNegOrInf_mul_rn M row2_0 f0
  obtain ⟨words2, n2, fin2, enc⟩ := widenOf_contract M inner e1_0 col1_0 e2_0 col2_0 n1
  have hs : s.hi = h i j := words2.1.trans words1.1
  have ls : s.lo = l i j := words2.2.trans words1.2
  refine ⟨⟨hs, ls, by rw [hs, ls]; exact product.low i j⟩, n2, fun t => ⟨ra t, rb t⟩, ?_⟩
  rw [words1.1, words1.2] at enc
  rw [words1.1] at fin2
  refine enc _ (product_im (encA i) (encB j)) (product.low i j) fun f => ?_
  obtain ⟨⟨er1, -, er2, -, fh, fi⟩, -⟩ := fin2 f
  obtain ⟨-, le_in⟩ := fin1 fi
  have one : ∀ (x : Float64Val), x = factorUp M (Kind.join ka kb) → x.IsFin → 1 ≤ x.val := fun x e hx => by
    subst e; exact le_trans (by have := u_nonneg; linarith) (f1 hx)
  have le1 := (mul_ge M row1_0 (one _ rfl) er1).2
  have le2 := (mul_ge M row2_0 (one _ rfl) er2).2
  have mAB := product_gap (fun t => (mA t).1) (fun t => (mB t).1)
  have err := product.error i j fh
  have err2 := second.error i j
  have low := second.low i j
  have c10 := (product.cols j).1.2
  have c20 := (product.cols j).2.2
  have h1 := mul_le_mul_of_nonneg_right le1 c10
  have h2 := mul_le_mul_of_nonneg_right le2 c20
  -- `2^-100 Y` is paid by the inner node
  have Yle : Y ≤ |(r0 i j).val| * (1 + u + 2 ^ (-105 : ℤ)) +
      ((fRow1 i).val * (fCol1 j).val + (fRow2 i).val * (fCol2 j).val) := by
    have a1 := (abs_le.1 err2).1
    have a2 := le_abs_self (r0 i j).val
    have a3 := le_abs_self (r0lo i j)
    rw [← hY] at a1
    have e : |(r0 i j).val| * (1 + u + 2 ^ (-105 : ℤ)) =
        |(r0 i j).val| + u * |(r0 i j).val| + 2 ^ (-105 : ℤ) * |(r0 i j).val| := by ring
    rw [e]
    linarith
  have Ginner : G ≤ 2 ^ (-100 : ℤ) * Y := by
    have e : (2 : ℝ) ^ (-100 : ℤ) * 2 ^ (100 : ℤ) = 1 := by rw [← zpow_add₀ two_ne_zero]; norm_num
    have := mul_le_mul_of_nonneg_left GY pn.le
    rwa [← mul_assoc, e, one_mul] at this
  have h3 := mul_le_mul_of_nonneg_left Yle pn.le
  rw [mul_add] at h3
  rw [s1v, s2v] at le_in
  have e3 : 2 ^ (-100 : ℤ) * ((fRow1 i).val * (fCol1 j).val + (fRow2 i).val * (fCol2 j).val) =
      (fRow1 i).val * 2 ^ (-100 : ℤ) * (fCol1 j).val + (fRow2 i).val * 2 ^ (-100 : ℤ) * (fCol2 j).val := by ring
  rw [e3] at h3
  have m0 : 0 ≤ (2 : ℝ) ^ (-105 : ℤ) * (h i j).size :=
    mul_nonneg (by positivity) (NumOf.size_nonneg _)
  rw [← hG] at mAB
  have tri := norm_sub_le_norm_sub_add_norm_sub (∑ t, A i t * B j t)
    (∑ t, midpoint (a i t) * midpoint (b j t)) ((h i j).val + (l i j).val)
  rw [norm_sub_rev (∑ t, midpoint (a i t) * midpoint (b j t))] at tri
  linarith

/-! ### `_short_constant`, lines 895-897 -/

/-- `_short_constant(n)`. -/
noncomputable def _short_constant (M : ArithModel) (n : ℕ) : Float64Val :=
  M.mul_rn (cterm M n) float64OneAddPow2Neg39

/-- The page, `_short_constant`: `c ≥ (1 + 2^-40) (1 + u)^(n+2) X_n u^2`. The last form is what the short products of
the kernels ask of `c_rel` (`ShortCall.ConstantFits`). Supporting theorem RND-21 for `n ≥ 1`. -/
theorem _short_constant.contract (M : ArithModel) {n : ℕ} (hn : n ≤ 4095) :
    (_short_constant M n).IsFin ∧
    (1 + (2 : ℝ) ^ (-40 : ℤ)) * ((1 + u) ^ (n + 2) * loopFactor n * u ^ 2) ≤ (_short_constant M n).val ∧
    NonNegOrInf (_short_constant M n) ∧
    (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 ≤ (_short_constant M n).val := by
  have z : M.add_rn (cterm M n) float64Zero = cterm M n := by
    have cf : (cterm M n).IsFin := by rw [cterm_exact M hn]; trivial
    have v : (cterm M n).val + float64Zero.val = (cterm M n).val := by
      change _ + (0 : ℝ) = _; rw [add_zero]
    rw [add_rn_of_exact M cf (by trivial) (by rw [v]; exact isFloat64_val cf)]
    exact eq_of_isFin_val (by trivial) cf v
  have c := const_bound M hn (κ := float64Zero) trivial le_rfl (by change (0 : ℝ) < _; positivity)
  simp only [z] at c
  obtain ⟨fin, le⟩ := c
  change (1 + (2 : ℝ) ^ (-40 : ℤ)) * (_ + (1 + 2 * u) * 0) ≤ (_short_constant M n).val at le
  rw [mul_zero, add_zero] at le
  have L0 : 0 ≤ loopFactor n := by rw [← xn_real]; positivity
  have u0 := u_nonneg
  have A0 : 0 ≤ (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) L0) (sq_nonneg _)
  have le' : (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 ≤ (_short_constant M n).val :=
    le_trans (le_mul_of_one_le_left A0 (by have := zpow_pos (two_pos : (0 : ℝ) < 2) (-40); linarith)) le
  exact ⟨fin, le, nonNegOrInf_of_fin fin (le_trans A0 le'), le'⟩

/-! ### `accumulate`, lines 1170-1176: the factor as a ball -/

open Classical in
/-- The five numbers of the factor, lines 1174-1176. -/
noncomputable def factorBall (M : ArithModel) (a b : RealBall) : ComplexBall :=
  ⟨a.hi, a.lo, b.hi, b.lo,
    if M.add_rn a.rad b.rad = float64Zero then float64Zero else nextAfterUp (M.add_rn a.rad b.rad)⟩

open Classical in
/-- `f_kind`, lines 1172-1173: 0 complex, 2 one, 3 a power of two that is held exactly, 1 another real number. The
mantissa of `frexp` is `± 1/2` exactly for `± 2^j`. -/
noncomputable def factorKind (re im : ℚ) (a : RealBall) : ℤ :=
  if im ≠ 0 then 0
  else if re = 1 then 2
  else if a.lo.val = 0 ∧ a.rad.val = 0 ∧ (∃ j : ℤ, |a.hi.val| = 2 ^ j) then 3
  else 1

/-- `accumulate`, the factor `re + i im` as a ball and its kind. -/
noncomputable def accumulate (M : ArithModel) (re im : ℚ) : Prog (ComplexBall × ℤ) := do
  let a ← rational_to_ball M re
  let b ← rational_to_ball M im
  pure (factorBall M a b, factorKind re im a)

theorem exists_accumulate (M : ArithModel) (re im : ℚ) (f1 : (lit M (re : ℝ)).IsFin) (f2 : (lit M (im : ℝ)).IsFin) :
    ∃ out, out ∈ accumulate M re im :=
  Prog.exists_bind (exists_rational_to_ball M re f1) fun _ _ =>
    Prog.exists_bind (exists_rational_to_ball M im f2) fun _ _ => Prog.exists_pure _

/-- What `accumulate_kernel.contract` asks of the factor: the ball encloses `f`, and the kind fits it
(`AccumulateCall.KindFits`). Supporting theorem RND-19, through the lemma on complex constants. -/
theorem accumulate.contract (M : ArithModel) (re im : ℚ) {out : ComplexBall × ℤ} (h : out ∈ accumulate M re im) :
    let φ : ℂ := ⟨(re : ℝ), (im : ℝ)⟩
    EnclosesC out.1 φ ∧ (|out.1.lo.val| ≤ u * |out.1.hi.val| ∧ |out.1.ilo.val| ≤ u * |out.1.ihi.val|) ∧
    ∀ A : arith.kernels.balls.AccumulateCall, A.f = out.1 → A.f_kind = out.2 → A.KindFits φ := by
  intro φ
  unfold accumulate at h
  simp only [Prog.mem_bind, Prog.mem_pure] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  obtain ⟨sfin, -, -, enc, zero⟩ := constant_spec M re im ha hb
  have c1 := rational_to_ball.contract M re ha
  have c2 := rational_to_ball.contract M im hb
  have E : EnclosesC (factorBall M a b) φ := by
    unfold factorBall
    split_ifs with z
    · exact zero z
    · exact enc
  refine ⟨E, ⟨c1.2.2.2.2.1, c2.2.2.2.2.1⟩, fun A eA eK => ?_⟩
  have im0 : ∀ q : ℚ, q = 0 → (q : ℝ) = 0 := fun q e => by rw [e, Rat.cast_zero]
  unfold arith.kernels.balls.AccumulateCall.KindFits
  rw [eK, eA]
  change (factorKind re im a = 1 → φ.im = 0) ∧
    (factorKind re im a = 3 → IsPow2Float64 (factorBall M a b).hi ∧ φ = (factorBall M a b).hi.val) ∧
    (factorKind re im a ≠ 0 → factorKind re im a ≠ 1 → factorKind re im a ≠ 3 → φ = 1)
  unfold factorKind
  by_cases i : im ≠ 0
  · simp [i]
  have i0 : im = 0 := not_not.1 i
  have φim : φ.im = 0 := im0 im i0
  rw [if_neg i]
  by_cases one : re = 1
  · rw [if_pos one]
    refine ⟨fun _ => φim, fun c => absurd c (by decide), fun _ _ _ => ?_⟩
    refine Complex.ext ?_ (by simpa using φim)
    change (re : ℝ) = 1
    rw [one, Rat.cast_one]
  rw [if_neg one]
  split_ifs with p
  · obtain ⟨lz, rz, j, hj⟩ := p
    refine ⟨fun _ => φim, fun _ => ?_, fun _ _ c => absurd rfl c⟩
    have exact_re : (re : ℝ) = a.hi.val := c1.2.2.2.2.2.2.2.2.1 rz lz
    have fin := c1.2.1.1
    change IsPow2Float64 a.hi ∧ φ = (a.hi.val : ℂ)
    refine ⟨?_, Complex.ext (by simpa using exact_re) (by simpa using φim)⟩
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin fin
    rw [e] at hj ⊢
    change |v| = 2 ^ j at hj
    rcases le_or_gt 0 v with s | s
    · rw [abs_of_nonneg s] at hj
      have ev : v = 1 * 2 ^ j := by rw [one_mul, hj]
      exact ⟨1, j, ev ▸ hv, Or.inl rfl, by subst ev; rfl⟩
    · rw [abs_of_neg s] at hj
      have ev : v = -1 * 2 ^ j := by rw [neg_one_mul, ← hj, neg_neg]
      exact ⟨-1, j, ev ▸ hv, Or.inr rfl, by subst ev; rfl⟩
  · exact ⟨fun _ => φim, fun c => absurd c (by decide), fun _ c _ => absurd rfl c⟩

/-! ### `ball_of_pair`, lines 1184-1194 -/

open Classical in
/-- One part of the low word after line 1188: 0 where `|h| < 2^-969`. -/
noncomputable def cleaned (h l : Float64Val) : Float64Val :=
  if h.abs.ltReal ((2 : ℝ) ^ (-969 : ℤ)) then float64Zero else l

/-- The low word after line 1188, for both kinds. -/
noncomputable def cleanedNum : {k : Kind} → NumOf k → NumOf k → NumOf k
  | .real, h, l => cleaned h l
  | .complex, h, l => (cleaned (h : ComplexF).1 (l : ComplexF).1, cleaned (h : ComplexF).2 (l : ComplexF).2)

/-- `ball_of_pair`: the ball of each entry. -/
noncomputable def ball_of_pair {k : Kind} {ι : Type} (h l : NumArr k ι) : BallArr k ι := fun i =>
  leafOf (h i) (cleanedNum (h i) (l i)) float64Pow2Neg1000

/-- The low word is at most `u |h|` wherever `|h| ≥ 2^-969`. -/
def LowWhereBig : {k : Kind} → PairOf k → Prop
  | .real, ⟨h, l⟩ => (2 : ℝ) ^ (-969 : ℤ) ≤ |Float64Val.val h| → |Float64Val.val l| ≤ u * |Float64Val.val h|
  | .complex, ⟨h, l⟩ =>
      ((2 : ℝ) ^ (-969 : ℤ) ≤ |(h : ComplexF).1.val| → |(l : ComplexF).1.val| ≤ u * |(h : ComplexF).1.val|) ∧
      ((2 : ℝ) ^ (-969 : ℤ) ≤ |(h : ComplexF).2.val| → |(l : ComplexF).2.val| ≤ u * |(h : ComplexF).2.val|)

/-- Every part of the low word is 0 or belongs to a part with `|h| ≥ 2^-969`. -/
def ZeroOrBig : {k : Kind} → PairOf k → Prop
  | .real, ⟨h, l⟩ => Float64Val.val l = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |Float64Val.val h|
  | .complex, ⟨h, l⟩ => ((l : ComplexF).1.val = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |(h : ComplexF).1.val|) ∧
      ((l : ComplexF).2.val = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |(h : ComplexF).2.val|)

private lemma cleaned_spec {h l : Float64Val} (hh : h.IsFin) (hl : l.IsFin) (low : |l.val| ≤ 2 * u * |h.val|) :
    (cleaned h l).IsFin ∧ |(cleaned h l).val| ≤ 2 * u * |h.val| ∧
    ((cleaned h l).val = 0 ∨ (2 : ℝ) ^ (-969 : ℤ) ≤ |h.val|) ∧
    |l.val - (cleaned h l).val| ≤ 2 ^ (-1021 : ℤ) ∧
    (((2 : ℝ) ^ (-969 : ℤ) ≤ |h.val| → |l.val| ≤ u * |h.val|) → |(cleaned h l).val| ≤ u * |h.val|) := by
  have u0 := u_nonneg
  have a0 := abs_nonneg h.val
  have test : h.abs.ltReal ((2 : ℝ) ^ (-969 : ℤ)) ↔ |h.val| < 2 ^ (-969 : ℤ) := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
    exact Iff.rfl
  unfold cleaned
  split_ifs with c
  · have small := test.1 c
    have z : float64Zero.val = 0 := rfl
    have drop : |l.val| ≤ 2 ^ (-1021 : ℤ) := by
      refine low.trans ?_
      have h1 : 2 * u * |h.val| ≤ 2 * u * 2 ^ (-969 : ℤ) := mul_le_mul_of_nonneg_left small.le (by linarith)
      refine h1.trans (le_of_eq ?_)
      rw [u_eq, show (2 : ℝ) * 2 ^ (-53 : ℤ) = 2 ^ (-52 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      norm_num
    refine ⟨trivial, ?_, Or.inl z, ?_, fun _ => ?_⟩
    · rw [z, abs_zero]; exact mul_nonneg (by linarith) a0
    · rw [z, sub_zero]; exact drop
    · rw [z, abs_zero]; exact mul_nonneg u0 a0
  · have big : (2 : ℝ) ^ (-969 : ℤ) ≤ |h.val| := not_lt.1 (mt test.2 c)
    refine ⟨hl, low, Or.inr big, ?_, fun w => w big⟩
    rw [sub_self, abs_zero]; positivity

/-- The page, `ball_of_pair`. Under `|l| ≤ 2 u |h|` the words are as said and the middle is within `2^-1000` of the
exact number `h + l`. "Encloses", with small low words, holds if moreover `|l| ≤ u |h|` wherever `|h| ≥ 2^-969`:
`eliminate_front` concludes this for the one caller (page, `ball_of_pair`). Without it the ball does not enclose in
the sense of `Common`. Supporting theorem RND-33 asks `|l| ≤ u |h|` everywhere and is not used. -/
theorem ball_of_pair.contract {k : Kind} {ι : Type} {h l : NumArr k ι} (hf : ∀ i, (h i).IsFin)
    (lf : ∀ i, (l i).IsFin) (low : ∀ i, (PairOf.mk (h i) (l i)).Low (2 * u)) (i : ι) :
    let s := ball_of_pair h l i
    (s.hi = h i ∧ s.lo = cleanedNum (h i) (l i) ∧ s.rad = float64Pow2Neg1000) ∧ s.lo.IsFin ∧
    (PairOf.mk (h i) s.lo).Low (2 * u) ∧ ZeroOrBig (PairOf.mk (h i) s.lo) ∧
    ‖((h i).val + (l i).val) - ((h i).val + s.lo.val)‖ ≤ 2 ^ (-1000 : ℤ) ∧
    (LowWhereBig (PairOf.mk (h i) (l i)) →
      (PairOf.mk (h i) s.lo).Low u ∧ s.Encloses ((h i).val + (l i).val)) := by
  intro s
  have words : s.hi = h i ∧ s.lo = cleanedNum (h i) (l i) ∧ s.rad = float64Pow2Neg1000 :=
    ⟨hi_leafOf _ _ _, lo_leafOf _ _ _, rad_leafOf _ _ _⟩
  refine ⟨words, ?_⟩
  have es : s = leafOf (h i) (cleanedNum (h i) (l i)) float64Pow2Neg1000 := rfl
  rw [words.2.1, es]
  have H := hf i
  have L := lf i
  have W := low i
  revert H L W
  generalize h i = x
  generalize l i = y
  intro H L W
  have p : (2 : ℝ) ^ (-1021 : ℤ) + 2 ^ (-1021 : ℤ) ≤ 2 ^ (-1000 : ℤ) := by
    rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have rv : float64Pow2Neg1000.val = 2 ^ (-1000 : ℤ) := rfl
  have q : (0 : ℝ) < 2 ^ (-1021 : ℤ) := zpow_pos two_pos _
  cases k with
  | real =>
    change Float64Val.IsFin x at H
    change Float64Val.IsFin y at L
    obtain ⟨c1, c2, c3, c4, c5⟩ := cleaned_spec (h := x) (l := y) H L (W H).2
    have dist : ‖(NumOf.val (k := .real) x + NumOf.val (k := .real) y) -
        (NumOf.val (k := .real) x + NumOf.val (k := .real) (cleanedNum (k := .real) x y))‖ ≤ 2 ^ (-1000 : ℤ) := by
      rw [add_sub_add_left_eq_sub]
      change ‖((Float64Val.val y : ℝ) : ℂ) - ((Float64Val.val (cleaned x y) : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    refine ⟨c1, fun _ => ⟨c1, c2⟩, c3, dist, fun big => ?_⟩
    have lowu := c5 big
    refine ⟨fun _ => ⟨c1, lowu⟩, ?_, by simp [NumOf.val]⟩
    refine encloses_of_part (a := ⟨x, cleaned x y, float64Pow2Neg1000⟩)
      (d := Float64Val.val y - (cleaned x y).val) (e := 0)
      trivial ⟨fun _ => ⟨c1, lowu⟩, fun _ => H⟩ (fun _ => le_of_eq ?_) le_rfl ?_
    · have e : ((NumOf.val (k := .real) x + NumOf.val (k := .real) y)).re =
          Float64Val.val x + Float64Val.val y := by simp [NumOf.val]
      rw [e]
      change |Float64Val.val x + Float64Val.val y - (Float64Val.val x + (cleaned x y).val) -
        (Float64Val.val y - (cleaned x y).val)| = 0
      rw [abs_eq_zero]; ring
    · change |Float64Val.val y - (cleaned x y).val| + 0 ≤ float64Pow2Neg1000.val
      rw [rv]; linarith
  | complex =>
    change ComplexF.IsFin x at H
    change ComplexF.IsFin y at L
    obtain ⟨c1, c2, c3, c4, c5⟩ := cleaned_spec H.1 L.1 (W.1 H.1).2
    obtain ⟨d1, d2, d3, d4, d5⟩ := cleaned_spec H.2 L.2 (W.2 H.2).2
    set δ : ℂ := ⟨(y : ComplexF).1.val - (cleaned (x : ComplexF).1 (y : ComplexF).1).val,
      (y : ComplexF).2.val - (cleaned (x : ComplexF).2 (y : ComplexF).2).val⟩ with hδ
    have dn : ‖δ‖ ≤ 2 ^ (-1000 : ℤ) := by
      refine (Complex.norm_le_abs_re_add_abs_im δ).trans ?_
      change |(y : ComplexF).1.val - _| + |(y : ComplexF).2.val - _| ≤ _
      linarith
    have diff : (NumOf.val (k := .complex) x + NumOf.val (k := .complex) y) -
        (NumOf.val (k := .complex) x + NumOf.val (k := .complex) (cleanedNum (k := .complex) x y)) = δ := by
      rw [add_sub_add_left_eq_sub]
      refine Complex.ext ?_ ?_ <;> simp [NumOf.val, ComplexF.val, cleanedNum, hδ]
    refine ⟨⟨c1, d1⟩, ⟨fun _ => ⟨c1, c2⟩, fun _ => ⟨d1, d2⟩⟩, ⟨c3, d3⟩, by rw [diff]; exact dn, fun big => ?_⟩
    have low1 := c5 big.1
    have low2 := d5 big.2
    refine ⟨⟨fun _ => ⟨c1, low1⟩, fun _ => ⟨d1, low2⟩⟩, ?_⟩
    refine enclosesC_of_parts (a := ⟨(x : ComplexF).1, cleaned (x : ComplexF).1 (y : ComplexF).1, (x : ComplexF).2,
      cleaned (x : ComplexF).2 (y : ComplexF).2, float64Pow2Neg1000⟩) (δ := δ) (e₁ := 0) (e₂ := 0) trivial
      ⟨fun _ => ⟨c1, low1⟩, fun _ => H.1⟩ ⟨fun _ => ⟨d1, low2⟩, fun _ => H.2⟩
      (fun _ => le_of_eq ?_) (fun _ => le_of_eq ?_) le_rfl le_rfl ?_
    · change |((x : ComplexF).1.val + (y : ComplexF).1.val) - ((x : ComplexF).1.val + _) - (_ - _)| = 0
      rw [abs_eq_zero]; ring
    · change |((x : ComplexF).2.val + (y : ComplexF).2.val) - ((x : ComplexF).2.val + _) - (_ - _)| = 0
      rw [abs_eq_zero]; ring
    · change ‖δ‖ + 0 + 0 ≤ float64Pow2Neg1000.val
      rw [rv, add_zero, add_zero]; exact dn

/-! ### The hypotheses can be met -/

/-- `ball_of_pair`: zeros. -/
example : ∃ h l : NumArr .real (Fin 1), (∀ i, (h i).IsFin) ∧ (∀ i, (l i).IsFin) ∧
    ∀ i, (PairOf.mk (h i) (l i)).Low (2 * u) :=
  ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => trivial, fun _ => trivial,
    fun _ _ => ⟨trivial, by change |(0 : ℝ)| ≤ 2 * u * |(0 : ℝ)|; simp⟩⟩

private lemma zero_fits : (BallOf.point (k := .real) float64Zero).Encloses 0 ∧
    midpoint (BallOf.point (k := .real) float64Zero) = 0 := by
  have v : NumOf.val (k := .real) float64Zero = 0 := by
    change (((0 : ℝ)) : ℂ) = 0; simp
  refine ⟨v ▸ BallOf.point_encloses (k := .real) float64Zero, ?_⟩
  change NumOf.val (k := .real) float64Zero + NumOf.val (k := .real) float64Zero = 0
  rw [v, add_zero]

private lemma zero_middle : MiddleFits (k := .real) (m := 1) (n := 1) (fun _ _ => float64Zero)
    (fun _ _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero) (fun _ => float64Zero)
    (fun _ => float64Zero) (fun _ _ => 0) := by
  have z : (float64Zero).IsFin ∧ 0 ≤ (float64Zero).val := ⟨trivial, le_rfl⟩
  have v : NumOf.val (k := .real) float64Zero = 0 := by
    change (((0 : ℝ)) : ℂ) = 0; simp
  refine ⟨fun _ => ⟨z, z⟩, fun _ => ⟨z, z⟩, fun _ _ _ => ⟨trivial, ?_⟩, fun _ _ _ => ?_⟩
  · change |(0 : ℝ)| ≤ u * |(0 : ℝ)|; simp
  · rw [v]
    change ‖(0 : ℂ) + 0 - 0‖ ≤ (0 : ℝ) * 0 + 0 * 0 + 2 ^ (-105 : ℤ) * |(0 : ℝ)|
    simp

/-- `ball_product.contract`: all numbers zero. -/
example : ∃ (a b : Fin 1 → Fin 1 → BallOf .real) (A B : Fin 1 → Fin 1 → ℂ) (h l : Arr .real 1 1)
    (row1 row2 radA col1 col2 radB : Fin 1 → Float64Val), RowsFit a A radA ∧ RowsFit b B radB ∧
    MiddleFits h l row1 row2 col1 col2 (fun i j => ∑ t, midpoint (a i t) * midpoint (b j t)) ∧
    (∀ i, ∑ t, ‖midpoint (a i t)‖ ^ 2 ≤ (row2 i).val ^ 2) ∧
    (∀ j, ∑ t, ‖midpoint (b j t)‖ ^ 2 ≤ (col1 j).val ^ 2) := by
  have rows : RowsFit (k := .real) (m := 1) (ι := Fin 1) (fun _ _ => BallOf.point float64Zero) (fun _ _ => 0)
      (fun _ => float64Zero) := by
    refine ⟨fun _ _ => zero_fits.1, fun _ _ => trivial, fun _ => nonNegOrInf_zero, fun _ _ => ⟨fun _ => trivial, ?_⟩⟩
    change ∑ _t : Fin 1, (0 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2
    simp
  refine ⟨_, _, _, _, fun _ _ => float64Zero, fun _ _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, _,
    fun _ => float64Zero, fun _ => float64Zero, _, rows, rows, ?_, fun _ => ?_, fun _ => ?_⟩
  · simpa [zero_fits.2] using zero_middle
  all_goals
    simp only [zero_fits.2]
    change ∑ _t : Fin 1, ‖(0 : ℂ)‖ ^ 2 ≤ (0 : ℝ) ^ 2
    simp

/-- `ball_product.contract_real`: all numbers zero. -/
example : ∃ (a b : Fin 1 → Fin 1 → BallOf .complex) (A B : Fin 1 → Fin 1 → ℂ) (h l : Arr .real 1 1)
    (row1 row2 radA col1 col2 radB : Fin 1 → Float64Val), RowsFit a A radA ∧ RowsFit b B radB ∧
    MiddleFits h l row1 row2 col1 col2 (fun i j => ∑ t : Fin 1 ⊕ Fin 1,
      ((Sum.elim (fun k => (midpoint (a i k)).re) (fun k => (midpoint (a i k)).im) t : ℝ) : ℂ) *
      ((Sum.elim (fun k => (midpoint (b j k)).re) (fun k => (midpoint (b j k)).im) t : ℝ) : ℂ)) ∧
    (∀ i, ∑ t, ‖midpoint (a i t)‖ ^ 2 ≤ (row2 i).val ^ 2) ∧
    (∀ j, ∑ t, ‖midpoint (b j t)‖ ^ 2 ≤ (col1 j).val ^ 2) := by
  set p : BallOf .complex := BallOf.point (k := .complex) (float64Zero, float64Zero) with hp
  have v : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
    change (⟨0, 0⟩ : ℂ) = 0
    rfl
  have enc : p.Encloses 0 := v ▸ BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
  have mid0 : midpoint p = 0 := by
    change NumOf.val (k := .complex) (float64Zero, float64Zero) +
      NumOf.val (k := .complex) (float64Zero, float64Zero) = 0
    rw [v, add_zero]
  have rows : RowsFit (k := .complex) (m := 1) (ι := Fin 1) (fun _ _ => p) (fun _ _ => 0) (fun _ => float64Zero) := by
    refine ⟨fun _ _ => enc, fun _ _ => ⟨trivial, trivial⟩, fun _ => nonNegOrInf_zero, fun _ _ => ⟨fun _ => trivial, ?_⟩⟩
    change ∑ _t : Fin 1, (0 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2
    simp
  have mid_sum : (fun (_ _ : Fin 1) => ∑ t : Fin 1 ⊕ Fin 1,
      ((Sum.elim (fun _ : Fin 1 => (midpoint p).re) (fun _ => (midpoint p).im) t : ℝ) : ℂ) *
      ((Sum.elim (fun _ : Fin 1 => (midpoint p).re) (fun _ => (midpoint p).im) t : ℝ) : ℂ)) = fun _ _ => 0 := by
    funext _ _
    simp [mid0]
  refine ⟨_, _, _, _, fun _ _ => float64Zero, fun _ _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, _,
    fun _ => float64Zero, fun _ => float64Zero, _, rows, rows, ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [mid_sum]; exact zero_middle
  all_goals
    simp only [mid0]
    change ∑ _t : Fin 1, ‖(0 : ℂ)‖ ^ 2 ≤ (0 : ℝ) ^ 2
    simp

/-- `ball_product_sharp.contract`: all numbers zero. -/
example (M : ArithModel) : ∃ (a b : Fin 1 → Fin 1 → BallOf .real) (A B : Fin 1 → Fin 1 → ℂ) (h l : Arr .real 1 1)
    (row1 row2 col1 col2 : Fin 1 → Float64Val) (r0 : Fin 1 → Fin 1 → Float64Val) (r0lo : Fin 1 → Fin 1 → ℝ)
    (fRow1 fRow2 fCol1 fCol2 : Fin 1 → Float64Val),
    (∀ i t, (a i t).Encloses (A i t)) ∧ (∀ i t, (a i t).hi.IsFin) ∧ (∀ j t, (b j t).Encloses (B j t)) ∧
    (∀ j t, (b j t).hi.IsFin) ∧
    MiddleFits h l row1 row2 col1 col2 (fun i j => ∑ t, midpoint (a i t) * midpoint (b j t)) ∧
    SecondFits (fun i => sharpLeft M (a i)) (fun j => sharpRight M (b j)) r0 r0lo fRow1 fRow2 fCol1 fCol2 := by
  refine ⟨fun _ _ => BallOf.point float64Zero, fun _ _ => BallOf.point float64Zero, fun _ _ => 0, fun _ _ => 0,
    fun _ _ => float64Zero, fun _ _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero,
    fun _ => float64Zero, fun _ => float64Zero, fun _ _ => float64Zero, fun _ _ => 0, fun _ => float64Zero,
    fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, fun _ _ => zero_fits.1, fun _ _ => trivial,
    fun _ _ => zero_fits.1, fun _ _ => trivial, by simpa [zero_fits.2] using zero_middle, ?_⟩
  have zz : ∀ x : Float64Val, x.IsFin → x.val = 0 → x = float64Zero := fun x hx e =>
    eq_of_isFin_val hx (by trivial) e
  have zm : ∀ f : Float64Val, f.IsFin → M.mul_rn float64Zero f = float64Zero := fun f hf => by
    have v : float64Zero.val * f.val = 0 := by change (0 : ℝ) * _ = 0; rw [zero_mul]
    rw [mul_rn_of_exact M (by trivial) hf (by rw [v]; exact isFloat64_zero)]
    exact zz _ (by trivial) v
  have za : M.add_rn float64Zero float64Zero = float64Zero := add_rn_zero_zero M
  have fz : floorPositive float64Zero = float64Zero := by
    unfold floorPositive float64Zero
    dsimp only
    rw [if_neg (by simp)]
  have mz : modOf M (k := .real) (BallOf.point (k := .real) float64Zero).hi = float64Zero := by
    change M.mul_rn float64Zero.abs float64OneAddPow2Neg50 = _
    have e : float64Zero.abs = float64Zero := zz _ (isFin_abs_iff.2 (by trivial))
      (by rw [val_abs]; change |(0 : ℝ)| = 0; exact abs_zero)
    rw [e]; exact zm _ (by trivial)
  have left : ∀ t, sharpLeft M (fun _ : Fin 1 => BallOf.point (k := .real) float64Zero) t = float64Zero := by
    rintro (t | t)
    · change floorPositive (modOf M (k := .real) _) = _; rw [mz, fz]
    · change floorPositive (M.mul_rn float64Zero float64Pow2Pos100) = _; rw [zm _ (by trivial), fz]
  have right : ∀ t, sharpRight M (fun _ : Fin 1 => BallOf.point (k := .real) float64Zero) t = float64Zero := by
    rintro (t | t)
    · change floorPositive (M.mul_rn float64Zero float64Pow2Pos100) = _; rw [zm _ (by trivial), fz]
    · change floorPositive (M.mul_rn (M.add_rn (modOf M (k := .real) _) float64Zero) float64OneAddPow2Neg50) = _
      rw [mz, za, zm _ (by trivial), fz]
  have z0 : float64Zero.val = 0 := rfl
  refine ⟨⟨fun _ t => by rw [left]; trivial, fun _ t => by rw [right]; trivial⟩,
    fun _ => ⟨⟨trivial, Or.inl z0⟩, ⟨trivial, Or.inl z0⟩⟩, fun _ => ⟨⟨trivial, z0.ge⟩, ⟨trivial, z0.ge⟩⟩,
    fun _ _ => ⟨trivial, Or.inl z0⟩, fun _ _ => by simp [z0], fun _ _ => ?_⟩
  simp only [left, right, z0]
  simp

end arith.balls

#print axioms arith.balls.SQRT2_UP.bound
#print axioms arith.balls.rational_to_ball.contract
#print axioms arith.balls.Ball.from_data.contract
#print axioms arith.balls.FusedKernel.__init__.contract
#print axioms arith.balls.band_apply.contract
#print axioms arith.balls.ball_product.contract
#print axioms arith.balls.ball_product.contract_real
#print axioms arith.balls.ball_product_sharp.contract
#print axioms arith.balls._short_constant.contract
#print axioms arith.balls.accumulate.contract
#print axioms arith.balls.ball_of_pair.contract
