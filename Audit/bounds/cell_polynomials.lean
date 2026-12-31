import Audit.Common.CheckedProduct
import Audit.Common.Fields
import Audit.Common.Library
import Audit.Common.Sum
import NSOrbit.Proofs.LapRnd510Main

/-!
# `bounds/cell_polynomials.py`: stored polynomials of the amplitudes

Page: `cell_polynomials.md`. Here: `ChebyshevGrid.prefactor` (one step), `node_amplitudes` (one step),
`chebyshev_transform`, `mode_on_box` (one step: one cell, one amplitude), `cell_entry` (one step), `range_summary`
(one step: the two logarithm bounds).

`M` is the rounded arithmetic.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd6a Common

namespace bounds.cell_polynomials

/-! ### `ChebyshevGrid.prefactor`, lines 117-120 -/

/-- `ChebyshevGrid.prefactor`, the step of lines 117-120, for one axis. `G i` is the exact value at node `i`; Arb, with
300 bits, gives a ball around it. Then the radius test of line 117, over all nodes, and `float` of each middle
(lines 119-120; the copy to the card is exact). `conv` is the relative error of this conversion: `2 u` is what
`Assumptions.md`, section 8, L3 asks, `u` is the nearest double. A finite result is within this error. -/
noncomputable irreducible_def ChebyshevGrid.prefactor {ι : Type} (conv : ℝ) (G : ι → ℝ) : Prog (ι → Float64Val) := do
  let v ← Prog.each fun i => Arb.of (G i)
  Prog.require (∀ i, (v i).rad ≤ |(v i).mid| * 2 ^ (-53 : ℤ))
  Prog.each fun i => Prog.any fun f => f.IsFin → |f.val - (v i).mid| ≤ max (conv * |(v i).mid|) etaMin

/-- **Contract of the step.** The exact value `G` is a product of powers of positive numbers (page, `prefactor`), so
`0 ≤ G` (`pos`). Each returned number whose size lies in `[2^-500, 2^500]` (line 327 tests `|g|`, not `g`) is then
positive, as is `G`, and within `3.01 u` of `G`, and within `2.01 u` if the conversion is to nearest. Outside the
range nothing is claimed. That the balls contain `G` is Arb (standing assumption). -/
theorem ChebyshevGrid.prefactor.contract {ι : Type} {conv : ℝ} (conv_lo : u ≤ conv) (conv_hi : conv ≤ 2 * u)
    {G : ι → ℝ} {g : ι → Float64Val} (returned : g ∈ ChebyshevGrid.prefactor conv G) (i : ι)
    (pos : 0 ≤ G i)
    (low : (2 : ℝ) ^ (-500 : ℤ) ≤ |(g i).val|) (_high : |(g i).val| ≤ (2 : ℝ) ^ (500 : ℤ)) :
    0 < G i ∧ 0 < (g i).val ∧ |(g i).val - G i| ≤ 301 / 100 * u * G i ∧
      (conv = u → |(g i).val - G i| ≤ 201 / 100 * u * G i) := by
  rw [ChebyshevGrid.prefactor_def] at returned
  obtain ⟨v, hv, _u, test, hg⟩ := returned
  have contains : |G i - (v i).mid| ≤ (v i).rad := hv i
  have fin : (g i).IsFin := by
    have p : (0 : ℝ) < |(g i).val| := lt_of_lt_of_le (zpow_pos two_pos _) low
    revert p
    rcases g i with _ | _ | _ | _
    · exact fun _ => trivial
    all_goals exact fun p => absurd p (by simp [Float64Val.val])
  have near := hg i fin
  set m := (v i).mid
  set f := (g i).val
  have u0 : (0 : ℝ) < u := u_pos
  have u1 : u ≤ 1 / 10000 := by rw [u_eq]; norm_num
  have radius : |G i - m| ≤ u * |m| := by
    refine contains.trans (le_trans (test i) ?_)
    rw [u_eq, mul_comm]
  have tiny : etaMin < u * (2 : ℝ) ^ (-501 : ℤ) := by
    rw [u_eq, etaMin, ← zpow_add₀ two_ne_zero]
    exact zpow_lt_zpow_right₀ one_lt_two (by norm_num)
  have half : (2 : ℝ) ^ (-501 : ℤ) + 2 ^ (-501 : ℤ) = 2 ^ (-500 : ℤ) := by
    rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; norm_num
  have p501 : (0 : ℝ) < 2 ^ (-501 : ℤ) := zpow_pos two_pos _
  have conv0 : 0 ≤ conv := u0.le.trans conv_lo
  have m0 : 0 ≤ m := by
    by_contra hm
    have hm' := not_le.1 hm
    rw [abs_of_neg hm'] at radius
    have h1 := (abs_le.1 radius).2
    have h2 := mul_le_mul_of_nonneg_right (show u ≤ 1 / 2 by linarith) (neg_nonneg.2 hm'.le)
    linarith
  have mpos : 0 < m := by
    refine lt_of_le_of_ne m0 fun e => ?_
    rw [← e, abs_zero, mul_zero, max_eq_right etaMin_pos.le, sub_zero] at near
    have h2 : u * (2 : ℝ) ^ (-501 : ℤ) ≤ 1 * 2 ^ (-501 : ℤ) := mul_le_mul_of_nonneg_right (by linarith) p501.le
    linarith
  have fpos : 0 < f := by
    have h1 : |f - m| ≤ max (conv * m) etaMin := by rwa [abs_of_pos mpos] at near
    by_contra h
    have h' := not_lt.1 h
    rw [abs_of_nonpos h'] at low
    have h2 := (abs_le.1 h1).1
    have h3 : max (conv * m) etaMin ≤ conv * m + etaMin :=
      max_le (by linarith [etaMin_pos]) (by linarith [mul_nonneg conv0 mpos.le])
    have h4 := mul_le_mul_of_nonneg_right (show conv ≤ 1 / 2 by linarith) mpos.le
    have h5 : etaMin < (2 : ℝ) ^ (-501 : ℤ) :=
      lt_of_lt_of_le tiny (mul_le_of_le_one_left p501.le (by linarith))
    linarith
  rw [abs_of_pos fpos] at low
  rw [abs_of_pos mpos] at near radius
  have convm : |f - m| ≤ conv * m := by
    rcases le_total etaMin (conv * m) with h | h
    · rwa [max_eq_left h] at near
    · rw [max_eq_right h] at near
      -- then `m` would be too small for `f`
      exfalso
      have h1 := (abs_le.1 near).2
      have h2 : u * m ≤ etaMin := le_trans (mul_le_mul_of_nonneg_right conv_lo mpos.le) h
      have h3 : u * m < u * (2 : ℝ) ^ (-501 : ℤ) := lt_of_le_of_lt h2 tiny
      have h4 : m < 2 ^ (-501 : ℤ) := lt_of_mul_lt_mul_left h3 u0.le
      have h5 : etaMin < 2 ^ (-501 : ℤ) :=
        lt_of_lt_of_le tiny (mul_le_of_le_one_left p501.le (by linarith))
      linarith
  have Gm : (1 - u) * m ≤ G i := by have := (abs_le.1 radius).1; linarith
  have Gpos : 0 < G i := lt_of_lt_of_le (mul_pos (by linarith) mpos) Gm
  have total : |f - G i| ≤ (conv + u) * m := by
    have h := abs_sub_le f m (G i)
    rw [abs_sub_comm m] at h
    linarith
  have finish : ∀ c : ℝ, 0 ≤ c → (conv + u) ≤ c * (1 - u) → |f - G i| ≤ c * G i := by
    intro c c0 h
    refine total.trans ?_
    calc (conv + u) * m ≤ c * (1 - u) * m := mul_le_mul_of_nonneg_right h mpos.le
      _ = c * ((1 - u) * m) := by ring
      _ ≤ c * G i := mul_le_mul_of_nonneg_left Gm c0
  refine ⟨Gpos, fpos, ?_, fun e => ?_⟩
  · have h := finish (301 / 100 * u) (by positivity) (by nlinarith [mul_nonneg u0.le (sub_nonneg.2 u1)])
    linarith
  · have h := finish (201 / 100 * u) (by positivity) (by rw [e]; nlinarith [mul_nonneg u0.le (sub_nonneg.2 u1)])
    linarith

/-- There is a result for all exact values. -/
theorem ChebyshevGrid.prefactor.exists_result (M : ArithModel) {ι : Type} {conv : ℝ} (conv_lo : u ≤ conv)
    (G : ι → ℝ) : ∃ g, g ∈ ChebyshevGrid.prefactor conv G := by
  rw [ChebyshevGrid.prefactor_def]
  refine ⟨fun i => lit M (G i), fun i => ⟨G i, 0, le_rfl⟩, fun i => ?_, (), fun i => ?_, fun i hf => ?_⟩
  · show |G i - G i| ≤ 0
    rw [sub_self, abs_zero]
  · show (0 : ℝ) ≤ |G i| * 2 ^ (-53 : ℤ)
    exact mul_nonneg (abs_nonneg _) (zpow_nonneg zero_le_two _)
  · have h : |M.rn (G i)| ≤ omegaMax := (roundRNVal_isFin_iff M).1 hf
    have hv : (lit M (G i)).val = M.rn (G i) := roundRNVal_val M hf
    show |(lit M (G i)).val - G i| ≤ max (conv * |G i|) etaMin
    rw [hv]
    refine le_trans ((NSOrbit.KitFloat.Facts.facts M).2.2.2.1 (G i)).2 (max_le_max ?_ ?_)
    · exact mul_le_mul_of_nonneg_right conv_lo (abs_nonneg _)
    · linarith [etaMin_pos]

/-- The assumptions of `prefactor.contract` can be met: the exact value 1 and the double 1. -/
example : ∃ g ∈ ChebyshevGrid.prefactor u (fun _ : Unit => (1 : ℝ)),
    (2 : ℝ) ^ (-500 : ℤ) ≤ |(g ()).val| ∧ |(g ()).val| ≤ (2 : ℝ) ^ (500 : ℤ) := by
  refine ⟨fun _ => float64One, ?_, ?_, ?_⟩
  · rw [ChebyshevGrid.prefactor_def]
    refine ⟨fun _ => ⟨1, 0, le_rfl⟩, fun _ => ?_, (), fun _ => ?_, fun _ _ => ?_⟩
    · show |(1 : ℝ) - 1| ≤ 0
      rw [sub_self, abs_zero]
    · show (0 : ℝ) ≤ |(1 : ℝ)| * 2 ^ (-53 : ℤ)
      exact mul_nonneg (abs_nonneg _) (zpow_nonneg zero_le_two _)
    · show |float64One.val - 1| ≤ max (u * |(1 : ℝ)|) etaMin
      rw [val_float64One, sub_self, abs_zero]
      exact le_max_of_le_right etaMin_pos.le
  · rw [val_float64One, abs_one]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  · rw [val_float64One, abs_one]; exact one_le_zpow₀ one_le_two (by norm_num)

/-! ### `node_amplitudes`, the step of line 192 -/

/-- `node_amplitudes`, the step of line 192, one node and one amplitude. `x` is the ball `(h, l, r)` that the kernel
gives; `hasLow` says whether the kernel gave a low word. Then `R = (r + |l|)(1 + 1e-14)`, two rounded
operations. `|l|` is PyTorch's modulus of a complex number on the card (`Assumptions.md`, section 8, L1, **open**:
relative error at most `80 u` up to an absolute error `2^-1070`; a modulus is never negative). -/
noncomputable irreducible_def node_amplitudes (M : ArithModel) (hasLow : Bool) (x : ComplexBall) : Prog Float64Val := do
  let low : Prog Float64Val := bif hasLow then
      Prog.any fun m => NonNegOrInf m ∧
        m ∈ Lib.approx (x.lo.IsFin ∧ x.ilo.IsFin) (80 * u) (2 ^ (-1070 : ℤ)) ‖(⟨x.lo.val, x.ilo.val⟩ : ℂ)‖
    else pure float64Zero
  let m ← low
  pure (M.mul_rn (M.add_rn x.rad m) (M.add_rn float64One (lit M (1 / 10 ^ 14))))

/-- The factor `1 + t` as the program makes it: two rounded operations on the literal `t`. -/
private lemma one_plus (M : ArithModel) {t : ℝ} (t0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ t) (t1 : t ≤ 1 / 1000) :
    (M.add_rn float64One (lit M t)).IsFin ∧
    (M.add_rn float64One (lit M t)).val = M.rn (1 + (lit M t).val) ∧
    0 ≤ (lit M t).val ∧ |(lit M t).val - t| ≤ u * t := by
  have t00 : 0 ≤ t := le_trans (zpow_nonneg zero_le_two _) t0
  have om : (8 : ℝ) ≤ omegaMax := by
    have h := (NSOrbit.RoundingBallsAux.isFloat64_zpow 12 (by norm_num) (by norm_num)).2
    rw [abs_of_nonneg (zpow_nonneg zero_le_two _)] at h
    exact le_trans (by norm_num) h
  obtain ⟨a, b⟩ := lit_val M (x := t) (by rw [abs_of_nonneg t00]; linarith)
  have v0 : 0 ≤ (lit M t).val := b ▸ rn_nonneg M t00
  have near : |(lit M t).val - t| ≤ u * t := by
    rw [b]
    have h := rn_rel_err_pos M t0
    exact h
  have v1 : (lit M t).val ≤ 1 := by
    have h := (abs_le.1 near).2
    have u1 : u ≤ 1 := by rw [u_eq]; norm_num
    have := mul_le_mul_of_nonneg_right u1 t00
    linarith
  have two : IsFloat64Unbounded (2 : ℝ) := by
    have h := isFloat64Unbounded_zpow (e := 1) (by norm_num)
    rwa [zpow_one] at h
  have r : M.rn (1 + (lit M t).val) ≤ 2 := rn_le_of_le M two (by linarith)
  have r0 : 0 ≤ M.rn (1 + (lit M t).val) := rn_nonneg M (by linarith)
  have f : (M.add_rn float64One (lit M t)).IsFin := by
    rw [add_rn_finite M isFin_float64One a, val_float64One, roundRNVal_isFin_iff, abs_of_nonneg r0]
    linarith
  exact ⟨f, by rw [add_rn_val M f, val_float64One], v0, near⟩

private lemma up14 (M : ArithModel) :
    (M.add_rn float64One (lit M (1 / 10 ^ 14))).IsFin ∧
      1 + 89 * u ≤ (M.add_rn float64One (lit M (1 / 10 ^ 14))).val := by
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 14 := by
    have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h.trans (by norm_num)
  obtain ⟨f, v, -, near⟩ := one_plus M low (by norm_num)
  refine ⟨f, ?_⟩
  rw [v]
  set w := (lit M (1 / 10 ^ 14)).val
  have d : IsFloat64Unbounded (1 + 90 * u) := by
    refine ⟨4503599627370541, -52, by norm_num, by norm_num, ?_⟩
    rw [u_eq]; norm_num
  have h := M.rn_nearest (1 + w) _ d
  have n1 := (abs_le.1 near).1
  have n2 := (abs_le.1 near).2
  have k1 : 90 * u ≤ 1 / 10 ^ 14 - u * (1 / 10 ^ 14) := by rw [u_eq]; norm_num
  have k2 : 1 / 10 ^ 14 + u * (1 / 10 ^ 14) - 90 * u ≤ u := by rw [u_eq]; norm_num
  have close : |1 + 90 * u - (1 + w)| ≤ u := by
    rw [abs_le]
    constructor <;> linarith [u_nonneg]
  have h1 := (abs_le.1 (h.trans close)).1
  linarith

/-- **Contract of the step.** The ball of the kernel encloses the exact amplitude `A` at the exact node, and a finite
radius of it is at least `2^-1000` (supplied by the contracts of `FusedKernel.run` and `band_apply`,
`arith/balls.py:634-674, 767-790`). Without a low word the two low words are 0. Then `R` is at least `2^-1000`, `+∞`
or not a number; and if `H = h` and `R` are finite, `|A - H| ≤ R`. -/
theorem node_amplitudes.contract (M : ArithModel) {hasLow : Bool} {x : ComplexBall} {A : ℂ}
    (encloses : EnclosesC x A) (floor : x.rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ x.rad.val)
    (noLow : hasLow = false → x.lo = float64Zero ∧ x.ilo = float64Zero)
    {R : Float64Val} (returned : R ∈ node_amplitudes M hasLow x) :
    NonNegOrInf R ∧ (R.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ R.val) ∧
    (x.hi.IsFin → x.ihi.IsFin → R.IsFin → ‖A - ⟨x.hi.val, x.ihi.val⟩‖ ≤ R.val) := by
  rw [node_amplitudes_def] at returned
  obtain ⟨m, hm, e⟩ := returned
  have eR : R = M.mul_rn (M.add_rn x.rad m) (M.add_rn float64One (lit M (1 / 10 ^ 14))) := e
  subst eR
  set c := M.add_rn float64One (lit M (1 / 10 ^ 14)) with hc
  obtain ⟨cf, c89⟩ := up14 M
  rw [← hc] at cf c89
  have u0 : (0 : ℝ) < u := u_pos
  have u1 : u ≤ 1 / 10000 := by rw [u_eq]; norm_num
  have mnn : NonNegOrInf m := by
    cases hasLow with
    | false =>
      have e : m = float64Zero := hm
      rw [e]
      exact nonNegOrInf_of_fin (x := float64Zero) trivial le_rfl
    | true => exact hm.1
  have snn : NonNegOrInf (M.add_rn x.rad m) := nonNegOrInf_add_rn M encloses.1 mnn
  have nn : NonNegOrInf (M.mul_rn (M.add_rn x.rad m) c) :=
    nonNegOrInf_mul_rn M snn (nonNegOrInf_of_fin cf (by linarith))
  -- the bounds in exact numbers
  have key : (M.mul_rn (M.add_rn x.rad m) c).IsFin → x.rad.IsFin ∧ m.IsFin ∧
      (1 + 86 * u) * (x.rad.val + m.val) ≤ (M.mul_rn (M.add_rn x.rad m) c).val := by
    intro hf
    have hs := (mul_rn_isFin_args M hf).1
    obtain ⟨fr, fm⟩ := add_rn_isFin_args M hs
    refine ⟨fr, fm, ?_⟩
    have r0 := floor fr
    have m0 : 0 ≤ m.val := mnn.2 fm
    have p1000 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have sum0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ x.rad.val + m.val := by linarith
    have s : (1 - u) * (x.rad.val + m.val) ≤ (M.add_rn x.rad m).val :=
      one_sub_mul_le_add_rn M hs (le_trans (zpow_nonneg zero_le_two _) sum0)
    have sbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn x.rad m).val := by
      rw [add_rn_val M hs]
      exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (p1000.trans sum0)
    have s0 : 0 ≤ (M.add_rn x.rad m).val := le_trans (zpow_nonneg zero_le_two _) sbig
    have pbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn x.rad m).val * c.val :=
      sbig.trans (le_mul_of_one_le_right s0 (by linarith))
    have p := rn_rel_err_pos M pbig
    rw [mul_rn_val M hf]
    have p1 := (abs_le.1 p).1
    have k : 1 + 86 * u ≤ (1 - u) * (1 - u) * (1 + 89 * u) := by
      nlinarith [mul_nonneg u0.le (sub_nonneg.2 u1), pow_nonneg u0.le 3]
    have sum00 : 0 ≤ x.rad.val + m.val := le_trans (zpow_nonneg zero_le_two _) sum0
    calc (1 + 86 * u) * (x.rad.val + m.val)
        ≤ (1 - u) * (1 - u) * (1 + 89 * u) * (x.rad.val + m.val) := mul_le_mul_of_nonneg_right k sum00
      _ = (1 - u) * (((1 - u) * (x.rad.val + m.val)) * (1 + 89 * u)) := by ring
      _ ≤ (1 - u) * ((M.add_rn x.rad m).val * c.val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul s c89 (by linarith) s0) (by linarith)
      _ ≤ M.rn ((M.add_rn x.rad m).val * c.val) := by linarith
  refine ⟨nn, fun hf => ?_, fun hh hi hf => ?_⟩
  · obtain ⟨fr, fm, b⟩ := key hf
    have m0 : 0 ≤ m.val := mnn.2 fm
    have r0 := floor fr
    have rr : 0 ≤ x.rad.val := le_trans (zpow_nonneg zero_le_two _) r0
    have : x.rad.val + m.val ≤ (1 + 86 * u) * (x.rad.val + m.val) :=
      le_mul_of_one_le_left (add_nonneg rr m0) (by linarith)
    linarith
  · obtain ⟨fr, fm, b⟩ := key hf
    obtain ⟨-, -, l1, l2, dist⟩ := encloses.finite fr hh hi
    set l : ℂ := ⟨x.lo.val, x.ilo.val⟩ with hl
    have split : (⟨x.hi.val + x.lo.val, x.ihi.val + x.ilo.val⟩ : ℂ) = ⟨x.hi.val, x.ihi.val⟩ + l := by
      apply Complex.ext <;> simp [hl]
    rw [split] at dist
    have tri : ‖A - ⟨x.hi.val, x.ihi.val⟩‖ ≤ x.rad.val + ‖l‖ := by
      have e : A - ⟨x.hi.val, x.ihi.val⟩ = (A - (⟨x.hi.val, x.ihi.val⟩ + l)) + l := by ring
      rw [e]
      exact (norm_add_le _ _).trans (by linarith)
    have r0 := floor fr
    have rr : 0 ≤ x.rad.val := le_trans (zpow_nonneg zero_le_two _) r0
    have m0 : 0 ≤ m.val := mnn.2 fm
    have l0 : 0 ≤ ‖l‖ := norm_nonneg l
    have small : (2 : ℝ) ^ (-1070 : ℤ) * (1 + 86 * u) ≤ 86 * u * x.rad.val := by
      have e1 : (2 : ℝ) ^ (-1070 : ℤ) * (1 + 86 * u) ≤ 86 * u * 2 ^ (-1000 : ℤ) := by
        have e2 : (2 : ℝ) ^ (-1070 : ℤ) = 2 ^ (-1000 : ℤ) * 2 ^ (-70 : ℤ) := by
          rw [← zpow_add₀ two_ne_zero]; norm_num
        have e3 : (2 : ℝ) ^ (-70 : ℤ) * (1 + 86 * u) ≤ 86 * u := by rw [u_eq]; norm_num
        rw [e2, mul_assoc, mul_comm (86 * u)]
        exact mul_le_mul_of_nonneg_left e3 (zpow_nonneg zero_le_two _)
      exact e1.trans (mul_le_mul_of_nonneg_left r0 (by positivity))
    have main : x.rad.val + ‖l‖ ≤ (1 + 86 * u) * (x.rad.val + m.val) := by
      cases hasLow with
      | false =>
        obtain ⟨z1, z2⟩ := noLow rfl
        have lz : l = 0 := by
          rw [hl, z1, z2]; rfl
        rw [lz, norm_zero, add_zero]
        exact le_trans (le_add_of_nonneg_right m0) (le_mul_of_one_le_left (add_nonneg rr m0) (by linarith))
      | true =>
        have lf1 := (encloses.finite fr hh hi).1
        have lf2 := (encloses.finite fr hh hi).2.1
        have lsmall : ‖l‖ ≤ omegaMax / 2 := by
          have n := Complex.norm_le_abs_re_add_abs_im l
          have h1 : |x.hi.val| ≤ omegaMax := by
            obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin hh
            rw [ev]; exact hv.2
          have h2 : |x.ihi.val| ≤ omegaMax := by
            obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin hi
            rw [ev]; exact hv.2
          have om : (0 : ℝ) ≤ omegaMax := le_trans zero_le_two two_le_omegaMax
          have u8 : 2 * u * omegaMax ≤ omegaMax / 4 := by
            have : 2 * u ≤ 1 / 4 := by linarith
            have := mul_le_mul_of_nonneg_right this om
            linarith
          have a1 : |x.lo.val| ≤ omegaMax / 4 := l1.trans (le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) u8)
          have a2 : |x.ilo.val| ≤ omegaMax / 4 := l2.trans (le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) u8)
          change ‖l‖ ≤ |x.lo.val| + |x.ilo.val| at n
          linarith
        have lib := hm.2 ⟨lf1, lf2⟩ (by rw [abs_of_nonneg l0]; exact lsmall)
        have low := (abs_le.1 lib.2).1
        rw [abs_of_nonneg l0] at low
        change -(80 * u * ‖l‖ + 2 ^ (-1070 : ℤ)) ≤ m.val - ‖l‖ at low
        have k : (0 : ℝ) ≤ (1 + 86 * u) * (1 - 80 * u) - 1 := by nlinarith [mul_nonneg u0.le (sub_nonneg.2 u1)]
        have h1 : (1 + 86 * u) * ((1 - 80 * u) * ‖l‖ - 2 ^ (-1070 : ℤ)) ≤ (1 + 86 * u) * m.val :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 := mul_nonneg k l0
        nlinarith
    exact tri.trans (main.trans b)

/-- There is a result for every ball of the kernel. -/
theorem node_amplitudes.exists_result (M : ArithModel) (hasLow : Bool) (x : ComplexBall) :
    ∃ R, R ∈ node_amplitudes M hasLow x := by
  rw [node_amplitudes_def]
  refine Prog.exists_bind ?_ (fun _ _ => Prog.exists_pure _)
  cases hasLow with
  | false => exact Prog.exists_pure float64Zero
  | true =>
    have l0 : (0 : ℝ) ≤ ‖(⟨x.lo.val, x.ilo.val⟩ : ℂ)‖ := norm_nonneg _
    have om : (0 : ℝ) ≤ omegaMax := le_trans zero_le_two two_le_omegaMax
    by_cases hy : ‖(⟨x.lo.val, x.ilo.val⟩ : ℂ)‖ ≤ omegaMax / 2
    swap
    · exact ⟨.posInf, ⟨by simp, fun h => h.elim⟩, fun _ h => absurd (by rwa [abs_of_nonneg l0] at h) hy⟩
    obtain ⟨a, b⟩ := lit_val M (x := ‖(⟨x.lo.val, x.ilo.val⟩ : ℂ)‖) (by
      rw [abs_of_nonneg l0]; exact hy.trans (by linarith))
    refine ⟨lit M ‖(⟨x.lo.val, x.ilo.val⟩ : ℂ)‖, nonNegOrInf_of_fin a (b ▸ rn_nonneg M l0), fun _ _ => ?_⟩
    refine ⟨a, ?_⟩
    rw [b]
    refine le_trans (abs_rn_sub_le M _) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (abs_nonneg _)
    · have e : etaMin / 2 ≤ etaMin := by linarith [etaMin_pos]
      refine e.trans ?_
      unfold etaMin
      exact zpow_le_zpow_right₀ one_le_two (by norm_num)

/-- The assumptions of `node_amplitudes.contract` can be met with a finite radius. -/
example (M : ArithModel) : ∃ x : ComplexBall, x.rad.IsFin ∧ EnclosesC x 0 ∧
    (x.rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ x.rad.val) ∧ (x.lo = float64Zero ∧ x.ilo = float64Zero) ∧
    ∃ R, R ∈ node_amplitudes M false x := by
  set x : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Pow2Neg1000⟩ with hx
  have r0 : (0 : ℝ) ≤ 2 ^ (-1000 : ℤ) := zpow_nonneg zero_le_two _
  have z : IsFloat64 (0 : ℝ) := ⟨⟨0, 0, by norm_num, by norm_num, by simp⟩, by
    rw [abs_zero]; exact le_trans zero_le_two two_le_omegaMax⟩
  have r : IsFloat64 ((2 : ℝ) ^ (-1000 : ℤ)) :=
    NSOrbit.RoundingBallsAux.isFloat64_zpow (-1000) (by norm_num) (by norm_num)
  have size : ∀ dl : ℝ, NSOrbit.Rnd1b.WideSizeCond 0 0 (2 ^ (-1000 : ℤ)) dl := fun _ =>
    ⟨z, z, r, r0, Or.inl (by simp)⟩
  have dist : Real.sqrt (partErrSq float64Zero float64Zero (0 : ℂ).re +
      partErrSq float64Zero float64Zero (0 : ℂ).im) = 0 := by
    simp [partErrSq, float64Zero]
  refine ⟨x, trivial, ⟨nonNegOrInf_of_fin trivial r0, ?_⟩, fun _ => le_rfl, ⟨rfl, rfl⟩,
    node_amplitudes.exists_result M false x⟩
  exact ⟨r0, dist ▸ r0, size _, size _⟩

/-! ### `chebyshev_transform`, lines 196-206 -/

private lemma sum_cos_grid (n : ℕ) (hn : 0 < n) (j : ℤ) (j0 : 0 ≤ j) (j2 : j < 2 * n) :
    ∑ i : Fin n, Real.cos ((j : ℝ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n))) = if j = 0 then (n : ℝ) else 0 := by
  split_ifs with h
  · simp [h]
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℝ := j * Real.pi / n with ha
  set b : ℝ := j * Real.pi / (2 * n) with hb
  have e : ∀ i : ℕ, (j : ℝ) * (Real.pi * (2 * (i : ℝ) + 1) / (2 * n)) = a * i + b := by
    intro i; rw [ha, hb]; field_simp
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.cos (a * i + b))]
  have jr : (0 : ℝ) < j := by exact_mod_cast lt_of_le_of_ne j0 (Ne.symm h)
  have j2r : (j : ℝ) < 2 * n := by exact_mod_cast j2
  have pi0 := Real.pi_pos
  have apos : 0 < a := by positivity
  have alt : a < 2 * Real.pi := by
    rw [ha, div_lt_iff₀ nr]
    nlinarith
  have nm : ∀ k : ℤ, a ≠ k * (2 * Real.pi) := by
    intro k hk
    have k0 : (0 : ℝ) < k := by
      by_contra hc
      have : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)
      linarith
    have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast k0)
    have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := le_mul_of_one_le_left (by positivity) k1
    linarith
  rw [Real.sum_cos n nm b]
  have h1 : (n : ℝ) * a / 2 = j * Real.pi / 2 := by rw [ha]; field_simp
  have h2 : ((n : ℝ) - 1) * a / 2 + b = j * Real.pi / 2 := by rw [ha, hb]; field_simp; ring
  rw [h1, h2]
  have h3 : Real.sin (j * Real.pi / 2) * Real.cos (j * Real.pi / 2) = 0 := by
    have s := Real.sin_two_mul (j * Real.pi / 2)
    have z : Real.sin (2 * (j * Real.pi / 2)) = 0 := by
      rw [show 2 * ((j : ℝ) * Real.pi / 2) = j * Real.pi by ring]
      exact Real.sin_int_mul_pi j
    rw [z] at s
    linarith
  rw [h3, zero_div]

/-- Discrete orthogonality of the cosines at the angles `(2i+1)π/(2n)`. -/
private lemma cos_orth (n : ℕ) (hn : 0 < n) (k m : Fin n) :
    ∑ i : Fin n, Real.cos ((k : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n))) *
        Real.cos ((m : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n))) =
      if k = m then (if (k : ℕ) = 0 then (n : ℝ) else n / 2) else 0 := by
  set θ : Fin n → ℝ := fun i => Real.pi * (2 * (i : ℕ) + 1) / (2 * n) with hθ
  have prod : ∀ i, Real.cos ((k : ℕ) * θ i) * Real.cos ((m : ℕ) * θ i) =
      (Real.cos ((|((k : ℕ) : ℤ) - (m : ℕ)| : ℤ) * θ i) + Real.cos (((k : ℕ) + (m : ℕ) : ℤ) * θ i)) / 2 := by
    intro i
    have e1 : Real.cos ((|((k : ℕ) : ℤ) - (m : ℕ)| : ℤ) * θ i) =
        Real.cos ((k : ℕ) * θ i - (m : ℕ) * θ i) := by
      rcases abs_choice (((k : ℕ) : ℤ) - (m : ℕ)) with h | h <;> rw [h]
      · congr 1; push_cast; ring
      · rw [← Real.cos_neg]; congr 1; push_cast; ring
    have e2 : Real.cos ((((k : ℕ) + (m : ℕ) : ℤ) : ℝ) * θ i) = Real.cos ((k : ℕ) * θ i + (m : ℕ) * θ i) := by
      congr 1; push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  change ∑ i, Real.cos ((k : ℕ) * θ i) * Real.cos ((m : ℕ) * θ i) = _
  simp_rw [prod]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have hk := k.isLt
  have hm := m.isLt
  have b1 : |((k : ℕ) : ℤ) - (m : ℕ)| < 2 * n := by rw [abs_lt]; omega
  rw [hθ, sum_cos_grid n hn _ (abs_nonneg _) b1,
    sum_cos_grid n hn (((k : ℕ) + (m : ℕ) : ℤ)) (by omega) (by omega)]
  have d : |((k : ℕ) : ℤ) - (m : ℕ)| = 0 ↔ k = m := by
    rw [abs_eq_zero, sub_eq_zero, Fin.ext_iff]
    exact Nat.cast_inj
  have s : (((k : ℕ) + (m : ℕ) : ℤ)) = 0 ↔ (k : ℕ) = 0 ∧ (m : ℕ) = 0 := by omega
  simp only [d, s]
  by_cases h : k = m
  · subst h
    simp only [and_self, ↓reduceIte]
    split_ifs <;> ring
  · have : ¬ ((k : ℕ) = 0 ∧ (m : ℕ) = 0) := fun ⟨a, b⟩ => h (Fin.ext (a.trans b.symm))
    simp [h, this]

/-- The exact nodes `u_i = -cos((2i+1)π/(2n))` of `chebyshev_zeros` (lines 63-65). -/
noncomputable def node (n : ℕ) (i : Fin n) : ℝ := -Real.cos (Real.pi * (2 * (i : ℕ) + 1) / (2 * n))

private lemma cosExact_eq (n : ℕ) (k i : Fin n) :
    cosMatrixExact n k i = (if (k : ℕ) = 0 then (1 : ℝ) / n else 2 / n) *
      Real.cos ((k : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n))) * (-1) ^ (k : ℕ) := by
  unfold cosMatrixExact
  congr 3
  ring

private lemma cheb_node (n : ℕ) (m : ℕ) (i : Fin n) :
    (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (node n i) =
      (-1) ^ m * Real.cos ((m : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n))) := by
  set θ := Real.pi * (2 * (i : ℕ) + 1) / (2 * n) with hθ
  have e : node n i = Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]; rfl
  rw [e, Polynomial.Chebyshev.T_real_cos]
  push_cast
  rw [mul_sub]
  exact Real.cos_nat_mul_pi_sub ((m : ℝ) * θ) m

/-- The exact matrix takes the values of a polynomial of degree `< n` at the nodes to its coefficients. -/
theorem cosMatrix_interpolates (n : ℕ) (c : Fin n → ℂ) (k : Fin n) :
    ∑ i : Fin n, (cosMatrixExact n k i : ℂ) *
      ∑ m : Fin n, c m * (((Polynomial.Chebyshev.T ℝ ((m : ℕ) : ℤ)).eval (node n i) : ℝ) : ℂ) = c k := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have delta : ∀ m : Fin n, ∑ i : Fin n, cosMatrixExact n k i * (Polynomial.Chebyshev.T ℝ ((m : ℕ) : ℤ)).eval (node n i) =
      if k = m then 1 else 0 := by
    intro m
    have e : ∀ i : Fin n, cosMatrixExact n k i * (Polynomial.Chebyshev.T ℝ ((m : ℕ) : ℤ)).eval (node n i) =
        ((if (k : ℕ) = 0 then (1 : ℝ) / n else 2 / n) * (-1) ^ (k : ℕ) * (-1) ^ (m : ℕ)) *
          (Real.cos ((k : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n))) *
            Real.cos ((m : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n)))) := by
      intro i; rw [cosExact_eq, cheb_node]; ring
    simp_rw [e]
    rw [← Finset.mul_sum, cos_orth n hn]
    by_cases h : k = m
    · subst h
      have sq : ((-1 : ℝ)) ^ (k : ℕ) * (-1) ^ (k : ℕ) = 1 := by
        rw [← mul_pow]; simp
      simp only [↓reduceIte]
      rw [mul_assoc (ite _ _ _), sq, mul_one]
      split_ifs <;> field_simp
    · simp [h]
  have swap : ∑ i : Fin n, (cosMatrixExact n k i : ℂ) *
      ∑ m : Fin n, c m * (((Polynomial.Chebyshev.T ℝ ((m : ℕ) : ℤ)).eval (node n i) : ℝ) : ℂ) =
      ∑ m : Fin n, c m * ((∑ i : Fin n, cosMatrixExact n k i *
        (Polynomial.Chebyshev.T ℝ ((m : ℕ) : ℤ)).eval (node n i) : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [swap, Finset.sum_congr rfl (fun m _ => show c m * ((∑ i : Fin n, cosMatrixExact n k i *
      (Polynomial.Chebyshev.T ℝ ((m : ℕ) : ℤ)).eval (node n i) : ℝ) : ℂ) = if k = m then c m else 0 by
    rw [delta m]; split_ifs <;> simp)]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ k)]

/-- Each line of the exact matrix has sum of sizes at most `√2`. -/
theorem cosMatrix_line_sum (n : ℕ) (k : Fin n) : ∑ i : Fin n, |cosMatrixExact n k i| ≤ Real.sqrt 2 := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  have e : ∀ i : Fin n, |cosMatrixExact n k i| = (if (k : ℕ) = 0 then (1 : ℝ) / n else 2 / n) *
      |Real.cos ((k : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n)))| := by
    intro i
    rw [cosExact_eq, abs_mul, abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg]
    split_ifs <;> positivity
  simp_rw [e]
  rw [← Finset.mul_sum]
  split_ifs with h
  · simp only [h, Nat.cast_zero, zero_mul, Real.cos_zero, abs_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [one_div_mul_cancel nr.ne']
    exact sq2
  · have o := cos_orth n hn k k
    simp only [↓reduceIte, h] at o
    set S := ∑ i : Fin n, |Real.cos ((k : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n)))| with hS
    have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => |Real.cos ((k : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n)))|)
    rw [← hS, Finset.card_univ, Fintype.card_fin] at cs
    have e2 : ∑ i : Fin n, |Real.cos ((k : ℕ) * (Real.pi * (2 * (i : ℕ) + 1) / (2 * n)))| ^ 2 = n / 2 := by
      rw [← o]
      exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]
    rw [e2] at cs
    have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine (Real.le_sqrt (mul_nonneg (by positivity) S0) zero_le_two).2 ?_
    rw [mul_pow, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- `chebyshev_transform`, lines 196-206: entry `(k, i)` is the number `a_ki = cosMatrixExact n k i`, computed in Arb
with 300 bits as a ball of radius at most `ρ`, its middle converted to a double. The copy to the card is exact. -/
noncomputable irreducible_def chebyshev_transform (ρ : ℝ) (n : ℕ) : Prog (Fin n → Fin n → Float64Val) :=
  Prog.each fun k => Prog.each fun i => do
    let v ← Prog.any fun v : Arb => v.Contains (cosMatrixExact n k i) ∧ v.rad ≤ ρ
    Arb.float v

/-- **Contract of `chebyshev_transform`.** `n ≤ 100` (test at line 268); the balls have radius at most `2^-288`
(Arb at 300 bits). All entries are finite; where `a_ki ≠ 0` the relative error is at most `2.1 u`, and where
`a_ki = 0` the entry is at most `2^-280`. The exact matrix takes the values of a polynomial of degree `< n` at the
nodes to its coefficients, and each of its lines has sum of sizes at most `√2`. -/
theorem chebyshev_transform.contract {ρ : ℝ} (narrow : ρ ≤ (2 : ℝ) ^ (-288 : ℤ)) {n : ℕ} (small : n ≤ 100)
    {A : Fin n → Fin n → Float64Val} (returned : A ∈ chebyshev_transform ρ n) :
    (∀ k i, (A k i).IsFin ∧
      (cosMatrixExact n k i = 0 → |(A k i).val| ≤ (2 : ℝ) ^ (-280 : ℤ)) ∧
      (cosMatrixExact n k i ≠ 0 →
        |(A k i).val - cosMatrixExact n k i| ≤ 21 / 10 * u * |cosMatrixExact n k i|)) ∧
    (∀ (c : Fin n → ℂ) (k : Fin n), ∑ i : Fin n, (cosMatrixExact n k i : ℂ) *
      ∑ m : Fin n, c m * (((Polynomial.Chebyshev.T ℝ ((m : ℕ) : ℤ)).eval (node n i) : ℝ) : ℂ) = c k) ∧
    (∀ k : Fin n, ∑ i : Fin n, |cosMatrixExact n k i| ≤ Real.sqrt 2) := by
  refine ⟨fun k i => ?_, cosMatrix_interpolates n, cosMatrix_line_sum n⟩
  rw [chebyshev_transform_def] at returned
  obtain ⟨v, ⟨contains, rad⟩, hf⟩ := returned k i
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  set a := cosMatrixExact n k i with ha
  set m := v.mid with hm
  have close : |a - m| ≤ (2 : ℝ) ^ (-288 : ℤ) := (show |a - m| ≤ v.rad from contains).trans (rad.trans narrow)
  have p200 : (2 : ℝ) ^ (-288 : ℤ) ≤ 2 ^ (-200 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have p1 : (2 : ℝ) ^ (-288 : ℤ) ≤ 1 / 10 ^ 40 := p200.trans (by norm_num)
  have abound : |a| ≤ 2 := by
    have nr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [ha, cosExact_eq, abs_mul, abs_mul, abs_neg_one_pow, mul_one]
    have w : |(if (k : ℕ) = 0 then (1 : ℝ) / n else 2 / n)| ≤ 2 := by
      have n0 : (0 : ℝ) < n := by linarith
      split_ifs
      · rw [abs_of_nonneg (by positivity), div_le_iff₀ n0]; linarith
      · rw [abs_of_nonneg (by positivity), div_le_iff₀ n0]; linarith
    calc _ ≤ (2 : ℝ) * 1 := mul_le_mul w (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_two
      _ = 2 := mul_one 2
  have mbound : |m| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub m a
    rw [abs_sub_comm] at this
    linarith [show (1 : ℝ) / 10 ^ 40 ≤ 1 by norm_num]
  have om : |m| ≤ omegaMax / 2 := by
    refine mbound.trans ?_
    have h := (NSOrbit.RoundingBallsAux.isFloat64_zpow 12 (by norm_num) (by norm_num)).2
    rw [abs_of_nonneg (zpow_nonneg zero_le_two _)] at h
    have : (6 : ℝ) ≤ omegaMax := le_trans (by norm_num) h
    linarith
  obtain ⟨fin, err, -⟩ := hf om
  have u53 : u = 1 / 2 ^ 53 := by rw [u_eq]; norm_num
  refine ⟨fin, fun z => ?_, fun nz => ?_⟩
  · have mz : |m| ≤ (2 : ℝ) ^ (-288 : ℤ) := by
      rw [z, zero_sub, abs_neg] at close; exact close
    have h1 : |(A k i).val| ≤ |m| + |(A k i).val - m| := by
      have := abs_sub_abs_le_abs_sub (A k i).val m
      linarith
    have h2 : max (2 * u * |m|) etaMin ≤ (2 : ℝ) ^ (-288 : ℤ) := by
      refine max_le ?_ ?_
      · have : 2 * u ≤ 1 := by rw [u53]; norm_num
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) this) mz
      · unfold etaMin
        exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h3 : (2 : ℝ) ^ (-288 : ℤ) + 2 ^ (-288 : ℤ) ≤ 2 ^ (-280 : ℤ) := by
      have e : (2 : ℝ) ^ (-280 : ℤ) = 2 ^ (-288 : ℤ) * 256 := by
        rw [show (-280 : ℤ) = -288 + 8 by norm_num, zpow_add₀ two_ne_zero]; norm_num
      rw [e]; linarith [zpow_pos (two_pos (α := ℝ)) (-288 : ℤ)]
    linarith
  · have low : (1 : ℝ) / 10000 ≤ |a| := NSOrbit.LapRnd510Main.entry_low n k i hn small nz
    have mlow : (1 : ℝ) / 20000 ≤ |m| := by
      have := abs_sub_abs_le_abs_sub a m
      linarith [show (1 : ℝ) / 10 ^ 40 ≤ 1 / 20000 by norm_num]
    have mup : |m| ≤ |a| + (2 : ℝ) ^ (-288 : ℤ) := by
      have := abs_sub_abs_le_abs_sub m a
      rw [abs_sub_comm] at this
      linarith
    have mx : max (2 * u * |m|) etaMin = 2 * u * |m| := by
      refine max_eq_left ?_
      have e1 : etaMin ≤ 2 * u * (1 / 20000) := by
        have : etaMin ≤ (2 : ℝ) ^ (-100 : ℤ) := by
          unfold etaMin
          exact zpow_le_zpow_right₀ one_le_two (by norm_num)
        refine this.trans ?_
        rw [u53]; norm_num
      exact e1.trans (mul_le_mul_of_nonneg_left mlow (mul_nonneg zero_le_two u_nonneg))
    rw [mx] at err
    have tri : |(A k i).val - a| ≤ 2 * u * |m| + (2 : ℝ) ^ (-288 : ℤ) := by
      have h := abs_sub_le (A k i).val m a
      rw [abs_sub_comm m a] at h
      linarith
    have tiny : (2 : ℝ) ^ (-288 : ℤ) * (1 + 2 * u) ≤ 1 / 10 * u * (1 / 10000) := by
      refine (mul_le_mul_of_nonneg_right p200 (add_nonneg zero_le_one (mul_nonneg zero_le_two u_nonneg))).trans ?_
      rw [u53]; norm_num
    have h1 : 2 * u * |m| ≤ 2 * u * (|a| + (2 : ℝ) ^ (-288 : ℤ)) :=
      mul_le_mul_of_nonneg_left mup (mul_nonneg zero_le_two u_nonneg)
    have h2 : 1 / 10 * u * (1 / 10000) ≤ 1 / 10 * u * |a| :=
      mul_le_mul_of_nonneg_left low (mul_nonneg (by norm_num) u_nonneg)
    linarith

/-- With radius `ρ ≥ 0` there is a result. -/
theorem chebyshev_transform.exists_result {ρ : ℝ} (ρ0 : 0 ≤ ρ) (n : ℕ) : ∃ A, A ∈ chebyshev_transform ρ n := by
  rw [chebyshev_transform_def]
  refine Prog.exists_each fun k => Prog.exists_each fun i => ?_
  refine Prog.exists_bind ⟨⟨cosMatrixExact n k i, 0, le_rfl⟩, ?_, ρ0⟩ (fun v _ => Arb.exists_toDouble _)
  show |cosMatrixExact n k i - cosMatrixExact n k i| ≤ 0
  rw [sub_self, abs_zero]

/-- The assumptions of `chebyshev_transform.contract` can be met. -/
example : ∃ ρ : ℝ, ρ ≤ (2 : ℝ) ^ (-288 : ℤ) ∧ (2 : ℕ) ≤ 100 ∧ ∃ A, A ∈ chebyshev_transform ρ 2 :=
  ⟨0, zpow_nonneg zero_le_two _, by norm_num, chebyshev_transform.exists_result le_rfl 2⟩

/-! ### `cell_entry`, the step of line 373 -/

/-- `cell_entry`, the step of line 373, one amplitude: `err_sum = δ (n_t + 1)(n_x + 1)(1 + 1e-12)`, three rounded
products. `de` is `δ` (`err_coef`); `nt`, `nx` are the degrees, small integers, exact as doubles. -/
noncomputable def cell_entry (M : ArithModel) (de : Float64Val) (nt nx : ℤ) : Float64Val :=
  M.mul_rn (M.mul_rn (M.mul_rn de (lit M (nt + 1 : ℤ))) (lit M (nx + 1 : ℤ)))
    (M.add_rn float64One (lit M (1 / 10 ^ 12)))

private lemma lit_int (M : ArithModel) (z : ℤ) (h : |z| ≤ 1000) : (lit M z).IsFin ∧ (lit M z).val = z := by
  have f : IsFloat64 (z : ℝ) := by
    refine ⟨⟨z, 0, le_trans h (by norm_num), by norm_num, by simp⟩, ?_⟩
    have h1 : |(z : ℝ)| ≤ 1000 := by exact_mod_cast h
    refine h1.trans ?_
    have h2 := (NSOrbit.RoundingBallsAux.isFloat64_zpow 12 (by norm_num) (by norm_num)).2
    rw [abs_of_nonneg (zpow_nonneg zero_le_two _)] at h2
    exact le_trans (by norm_num) h2
  have e := rn_of_isFloat64 M f
  obtain ⟨a, b⟩ := lit_val M (x := (z : ℝ)) f.2
  exact ⟨a, b.trans e⟩

private lemma neg_isFloat64 {d : Float64Val} (fd : d.IsFin) : IsFloat64 (-d.val) := by
  obtain ⟨v, ⟨⟨n, e, hn, he, h⟩, hle⟩, ev⟩ := exists_finite_of_isFin fd
  have ev' : d.val = v := by rw [ev]; rfl
  rw [ev']
  refine ⟨⟨-n, e, by rwa [abs_neg], he, by rw [h]; push_cast; ring⟩, by rwa [abs_neg]⟩

private lemma up12 (M : ArithModel) : (M.add_rn float64One (lit M (1 / 10 ^ 12))).IsFin ∧
    1 ≤ (M.add_rn float64One (lit M (1 / 10 ^ 12))).val := by
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 12 := by
    have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h.trans (by norm_num)
  obtain ⟨f, v, v0, -⟩ := one_plus M low (by norm_num)
  exact ⟨f, v ▸ le_rn_of_le M isFloat64Unbounded_one (le_add_of_nonneg_right v0)⟩

/-- A rounded product of a number `y ≥ 2^-1035` with a factor `p ≥ 1`: not below `y`, and it loses at most the
relative part `2^-40 + u`. -/
private lemma grow (M : ArithModel) {y p : Float64Val} (big : (2 : ℝ) ^ (-1035 : ℤ) ≤ y.val) (one : 1 ≤ p.val)
    (hf : (M.mul_rn y p).IsFin) :
    y.val ≤ (M.mul_rn y p).val ∧ (1 - (2 ^ (-40 : ℤ) + u)) * (y.val * p.val) ≤ (M.mul_rn y p).val := by
  have fy := (mul_rn_isFin_args M hf).1
  have y0 : 0 ≤ y.val := le_trans (zpow_nonneg zero_le_two _) big
  have le : y.val ≤ y.val * p.val := le_mul_of_one_le_right y0 one
  have v := mul_rn_val M hf
  refine ⟨v ▸ le_rn_of_le M (isFloat64Unbounded_val fy) le, ?_⟩
  have h := abs_rn_sub_le M (y.val * p.val)
  rw [abs_of_nonneg (y0.trans le)] at h
  have eta : etaMin / 2 ≤ 2 ^ (-40 : ℤ) * (y.val * p.val) := by
    have e : etaMin / 2 = 2 ^ (-40 : ℤ) * 2 ^ (-1035 : ℤ) := by
      rw [etaMin, ← zpow_add₀ two_ne_zero, div_eq_iff two_ne_zero, ← zpow_add_one₀ two_ne_zero]
      norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left (big.trans le) (zpow_nonneg zero_le_two _)
  rw [v]
  have := (abs_le.1 h).1
  have e : (1 - (2 ^ (-40 : ℤ) + u)) * (y.val * p.val) =
      y.val * p.val - 2 ^ (-40 : ℤ) * (y.val * p.val) - u * (y.val * p.val) := by ring
  rw [e]
  have key : ∀ r z t w q : ℝ, -(w * z + q) ≤ r - z → q ≤ t * z → z - t * z - w * z ≤ r := by
    intros; linarith
  exact key _ _ _ _ _ this eta

private lemma card_le (N : ℕ) (n : ℤ) (hn : -1 ≤ n) :
    ((Finset.univ.filter fun a : Fin N => (a : ℤ) ≤ n).card : ℝ) ≤ (n : ℝ) + 1 := by
  have h : (Finset.univ.filter fun a : Fin N => (a : ℤ) ≤ n).card ≤ (n + 1).toNat := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun a : Fin N => (a : ℤ) ≤ n)
      (t := Finset.range (n + 1).toNat) (fun a => (a : ℕ)) (fun a ha => by
        have h := (Finset.mem_filter.1 ha).2
        exact Finset.mem_range.2 (by show (a : ℕ) < (n + 1).toNat; omega)) (fun a _ b _ e => Fin.ext e)
    simpa using this
  have e : (((n + 1).toNat : ℤ) : ℝ) = (n : ℝ) + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [← e]
  exact_mod_cast h

/-- **Contract of the step.** The degrees are those of one amplitude of a part: `n_t ≥ -2`, `n_x ≥ 0`, both below 100
(tests at lines 325 and 351). `δ` is finite and at least `2^-1035` for an amplitude that is present, and 0 with degrees
0 for one that is not (supplied by `mode_on_box.contract` below, conclusion 3; the amplitudes that are not present are not in that step). If `ε` is
finite:
1. `ε ≥ (n_t+1)(n_x+1) δ (1 - 2^-38)` if `n_t ≥ -1`; `ε = 0` if `δ = 0`; `ε ≥ 0` if `n_t ≥ -1`;
2. for `n_t = -2` (the open exception of the page) `ε < 0`;
3. an entry with this `ε` holds in the stronger form (factor 0.9) if `n_t ≥ -1` and its coefficients are within
   `0.9 δ` of the exact ones and vanish beyond the degrees. -/
theorem cell_entry.contract (M : ArithModel) {de : Float64Val} {nt nx : ℤ} (nt_lo : -2 ≤ nt) (nt_hi : nt < 100)
    (nx_lo : 0 ≤ nx) (nx_hi : nx < 100) (fin : (cell_entry M de nt nx).IsFin) :
    de.IsFin ∧
    (-1 ≤ nt → (2 : ℝ) ^ (-1035 : ℤ) ≤ de.val →
      ((nt : ℝ) + 1) * ((nx : ℝ) + 1) * de.val * (1 - 2 ^ (-38 : ℤ)) ≤ (cell_entry M de nt nx).val) ∧
    (de.val = 0 → (cell_entry M de nt nx).val = 0) ∧
    (-1 ≤ nt → 0 ≤ de.val → 0 ≤ (cell_entry M de nt nx).val) ∧
    (nt = -2 → (2 : ℝ) ^ (-1035 : ℤ) ≤ de.val → (cell_entry M de nt nx).val < 0) ∧
    (-1 ≤ nt → (de.val = 0 ∨ (2 : ℝ) ^ (-1035 : ℤ) ≤ de.val) →
      ∀ {Nt Nx : ℕ} (E : CellEntry Nt Nx) (L0 rc t0 t1 x0 x1 : ℝ) (A : ℝ → ℝ → ℂ) (c : Fin Nt → Fin Nx → ℂ),
        E.errCoef = de → E.nt = nt → E.nx = nx → E.errSum = cell_entry M de nt nx →
        E.pt.IsFin → E.ps.IsFin → E.pd.IsFin → E.pq.IsFin → (∀ a b, (E.coef a b).IsFin) →
        (∀ t ∈ Set.Ioo t0 t1, ∀ x ∈ Set.Ioo x0 x1,
          A t x = ((t ^ E.pt.val * (1 - t) ^ E.ps.val * (L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2) ^ (-E.pd.val) *
            (1 - x ^ 2) ^ E.pq.val : ℝ) : ℂ) * ∑ a, ∑ b, c a b * ((chebOn a t0 t1 t * chebOn b x0 x1 x : ℝ) : ℂ)) →
        (∀ a b, ‖(E.coef a b).val - c a b‖ ≤ 9 / 10 * de.val) →
        (∀ (a : Fin Nt) (b : Fin Nx), nt < (a : ℤ) ∨ nx < (b : ℤ) → (E.coef a b).val = 0 ∧ c a b = 0) →
        E.Holds L0 rc t0 t1 x0 x1 (9 / 10) A) := by
  set p := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hp
  obtain ⟨pf, p1⟩ := up12 M
  rw [← hp] at pf p1
  set qt := lit M (nt + 1 : ℤ) with hqt
  set qx := lit M (nx + 1 : ℤ) with hqx
  obtain ⟨qtf, qtv⟩ := lit_int M (nt + 1) (by rw [abs_le]; omega)
  obtain ⟨qxf, qxv⟩ := lit_int M (nx + 1) (by rw [abs_le]; omega)
  rw [← hqt] at qtf qtv
  rw [← hqx] at qxf qxv
  have eq : cell_entry M de nt nx = M.mul_rn (M.mul_rn (M.mul_rn de qt) qx) p := rfl
  rw [eq] at fin ⊢
  set y1 := M.mul_rn de qt with hy1
  set y2 := M.mul_rn y1 qx with hy2
  have f2 : y2.IsFin := (mul_rn_isFin_args M fin).1
  have f1 : y1.IsFin := (mul_rn_isFin_args M f2).1
  have fd : de.IsFin := (mul_rn_isFin_args M f1).1
  have v1 : y1.val = M.rn (de.val * qt.val) := mul_rn_val M f1
  have v2 : y2.val = M.rn (y1.val * qx.val) := mul_rn_val M f2
  have v3 : (M.mul_rn y2 p).val = M.rn (y2.val * p.val) := mul_rn_val M fin
  have qx1 : (1 : ℝ) ≤ qx.val := by rw [qxv]; exact_mod_cast (show (1 : ℤ) ≤ nx + 1 by omega)
  have nx0 : (0 : ℝ) ≤ (nx : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast nx_lo
    linarith
  have zero : de.val = 0 → (M.mul_rn y2 p).val = 0 := by
    intro h
    rw [v3, v2, v1, h, zero_mul, rn_zero, zero_mul, rn_zero, zero_mul, rn_zero]
  have nonneg : -1 ≤ nt → 0 ≤ de.val → 0 ≤ (M.mul_rn y2 p).val := by
    intro h d0
    have qt0 : (0 : ℝ) ≤ qt.val := by rw [qtv]; exact_mod_cast (show (0 : ℤ) ≤ nt + 1 by omega)
    have a1 : 0 ≤ y1.val := v1 ▸ rn_nonneg M (mul_nonneg d0 qt0)
    have a2 : 0 ≤ y2.val := v2 ▸ rn_nonneg M (mul_nonneg a1 (zero_le_one.trans qx1))
    exact v3 ▸ rn_nonneg M (mul_nonneg a2 (zero_le_one.trans p1))
  have lower : -1 ≤ nt → (2 : ℝ) ^ (-1035 : ℤ) ≤ de.val →
      ((nt : ℝ) + 1) * ((nx : ℝ) + 1) * de.val * (1 - 2 ^ (-38 : ℤ)) ≤ (M.mul_rn y2 p).val := by
    intro h big
    have d0 : 0 ≤ de.val := le_trans (zpow_nonneg zero_le_two _) big
    rcases eq_or_lt_of_le h with h1 | h1
    · have e : (nt : ℝ) + 1 = 0 := by
        rw [← h1]; norm_num
      rw [e, zero_mul, zero_mul, zero_mul]
      exact nonneg h d0
    have qt1 : (1 : ℝ) ≤ qt.val := by rw [qtv]; exact_mod_cast (show (1 : ℤ) ≤ nt + 1 by omega)
    obtain ⟨m1, r1⟩ := grow M big qt1 f1
    rw [← hy1] at m1 r1
    obtain ⟨m2, r2⟩ := grow M (big.trans m1) qx1 f2
    rw [← hy2] at m2 r2
    obtain ⟨-, r3⟩ := grow M (big.trans (m1.trans m2)) p1 fin
    set k : ℝ := 2 ^ (-40 : ℤ) + u with hk
    have k0 : 0 ≤ k := add_nonneg (zpow_nonneg zero_le_two _) u_nonneg
    have k1 : k ≤ 1 / 1000 := by rw [hk, u_eq]; norm_num
    have k3 : 1 - (2 : ℝ) ^ (-38 : ℤ) ≤ (1 - k) * (1 - k) * (1 - k) := by
      have e : 3 * k ≤ (2 : ℝ) ^ (-38 : ℤ) := by rw [hk, u_eq]; norm_num
      have h2 : 0 ≤ k * k * (3 - k) := mul_nonneg (mul_nonneg k0 k0) (by linarith)
      nlinarith
    have c0 : (0 : ℝ) ≤ 1 - k := by linarith
    have y10 : 0 ≤ y1.val := d0.trans m1
    have y20 : 0 ≤ y2.val := y10.trans m2
    have prod0 : 0 ≤ de.val * qt.val * qx.val :=
      mul_nonneg (mul_nonneg d0 (zero_le_one.trans qt1)) (zero_le_one.trans qx1)
    have s1 : (1 - k) * (de.val * qt.val * qx.val) ≤ y1.val * qx.val := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right r1 (zero_le_one.trans qx1)
    have s2 : (1 - k) * ((1 - k) * (de.val * qt.val * qx.val)) ≤ y2.val :=
      (mul_le_mul_of_nonneg_left s1 c0).trans r2
    have s3 : (1 - k) * ((1 - k) * ((1 - k) * (de.val * qt.val * qx.val))) ≤ (M.mul_rn y2 p).val :=
      (mul_le_mul_of_nonneg_left (s2.trans (le_mul_of_one_le_right y20 p1)) c0).trans r3
    have e : de.val * qt.val * qx.val = ((nt : ℝ) + 1) * ((nx : ℝ) + 1) * de.val := by
      rw [qtv, qxv]; push_cast; ring
    rw [e] at s3 prod0
    calc ((nt : ℝ) + 1) * ((nx : ℝ) + 1) * de.val * (1 - 2 ^ (-38 : ℤ))
        ≤ ((nt : ℝ) + 1) * ((nx : ℝ) + 1) * de.val * ((1 - k) * (1 - k) * (1 - k)) :=
          mul_le_mul_of_nonneg_left k3 prod0
      _ = (1 - k) * ((1 - k) * ((1 - k) * (((nt : ℝ) + 1) * ((nx : ℝ) + 1) * de.val))) := by ring
      _ ≤ _ := s3
  refine ⟨fd, lower, zero, nonneg, fun h big => ?_, ?_⟩
  · have d0 : 0 < de.val := lt_of_lt_of_le (zpow_pos two_pos _) big
    have qtm : qt.val = -1 := by rw [qtv, h]; norm_num
    have nf : IsFloat64 (-de.val) := neg_isFloat64 fd
    have a1 : y1.val = -de.val := by
      rw [v1, qtm, mul_neg_one]
      exact rn_of_isFloat64 M nf
    have nd : IsFloat64Unbounded (-de.val) := a1 ▸ isFloat64Unbounded_val f1
    have a2 : y2.val ≤ -de.val := by
      rw [v2, a1]
      refine rn_le_of_le M nd ?_
      have := mul_le_mul_of_nonneg_left qx1 d0.le
      linarith
    have y2neg : y2.val < 0 := lt_of_le_of_lt a2 (neg_neg_of_pos d0)
    have a3 : (M.mul_rn y2 p).val ≤ y2.val := by
      rw [v3]
      refine rn_le_of_le M (isFloat64Unbounded_val f2) ?_
      have := mul_le_mul_of_nonpos_left p1 y2neg.le
      linarith
    exact lt_of_le_of_lt a3 y2neg
  · intro h cases_ Nt Nx E L0 rc t0 t1 x0 x1 A c eC ent enx eS pt ps pd pq coef repr near out
    have d0 : 0 ≤ de.val := by
      rcases cases_ with e | e
      · exact e.ge
      · exact le_trans (zpow_nonneg zero_le_two _) e
    refine ⟨⟨pt, ps, pd, pq, eC ▸ fd, eS ▸ eq ▸ fin, coef⟩, c, repr, fun a b => eC ▸ near a b,
      fun a b hab => out a b (ent ▸ enx ▸ hab), ?_⟩
    rw [eS]
    -- the sum of the errors
    have term : ∀ (a : Fin Nt) (b : Fin Nx), ‖(E.coef a b).val - c a b‖ ≤
        (if (a : ℤ) ≤ nt then (1 : ℝ) else 0) * (if (b : ℤ) ≤ nx then 1 else 0) * (9 / 10 * de.val) := by
      intro a b
      by_cases ha : (a : ℤ) ≤ nt
      · by_cases hb : (b : ℤ) ≤ nx
        · rw [if_pos ha, if_pos hb, one_mul, one_mul]; exact near a b
        · obtain ⟨z1, z2⟩ := out a b (Or.inr (not_le.1 hb))
          rw [z1, z2, sub_zero, norm_zero, if_neg hb, mul_zero, zero_mul]
      · obtain ⟨z1, z2⟩ := out a b (Or.inl (not_le.1 ha))
        rw [z1, z2, sub_zero, norm_zero, if_neg ha, zero_mul, zero_mul]
    have total : ∑ a, ∑ b, ‖(E.coef a b).val - c a b‖ ≤
        ((nt : ℝ) + 1) * ((nx : ℝ) + 1) * (9 / 10 * de.val) := by
      refine le_trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => term a b) ?_
      have e : ∑ a : Fin Nt, ∑ b : Fin Nx,
          (if (a : ℤ) ≤ nt then (1 : ℝ) else 0) * (if (b : ℤ) ≤ nx then 1 else 0) * (9 / 10 * de.val) =
          ((Finset.univ.filter fun a : Fin Nt => (a : ℤ) ≤ nt).card : ℝ) *
            ((Finset.univ.filter fun b : Fin Nx => (b : ℤ) ≤ nx).card : ℝ) * (9 / 10 * de.val) := by
        rw [← Finset.sum_boole, ← Finset.sum_boole, Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
      rw [e]
      have c1 := card_le Nt nt h
      have c2 := card_le Nx nx (by omega)
      have n1 : (0 : ℝ) ≤ (nt : ℝ) + 1 := by
        have : (-1 : ℝ) ≤ (nt : ℝ) := by exact_mod_cast h
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul c1 c2 (Nat.cast_nonneg _) n1) (by positivity)
    refine total.trans ?_
    rcases cases_ with e | big
    · rw [zero e, e, mul_zero, mul_zero]
    · refine le_trans ?_ (lower h big)
      have n1 : (0 : ℝ) ≤ (nt : ℝ) + 1 := by
        have : (-1 : ℝ) ≤ (nt : ℝ) := by exact_mod_cast h
        linarith
      have w : (9 : ℝ) / 10 ≤ 1 - 2 ^ (-38 : ℤ) := by norm_num
      have := mul_le_mul_of_nonneg_left w (mul_nonneg (mul_nonneg n1 nx0) d0)
      linarith

/-- The assumptions of `cell_entry.contract` can be met with a finite result: a present amplitude of degree 0 in `t`
and in `x`, with `δ = 1`. -/
example (M : ArithModel) : (cell_entry M float64One 0 0).IsFin ∧ (2 : ℝ) ^ (-1035 : ℤ) ≤ float64One.val := by
  refine ⟨?_, by rw [val_float64One]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)⟩
  have step : ∀ y z : Float64Val, y.IsFin → y.val = 1 → z.IsFin →
      (M.mul_rn y z).IsFin ∧ (M.mul_rn y z).val = z.val := by
    intro y z hy yv hz
    have e : M.rn (y.val * z.val) = z.val := by
      rw [yv, one_mul]; exact rn_of_unbounded M (isFloat64Unbounded_val hz)
    have f : (M.mul_rn y z).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨hy, hz, ?_⟩
      obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hz
      rw [e]; exact hv.2
    exact ⟨f, (mul_rn_val M f).trans e⟩
  have a := lit_int M (0 + 1) (by norm_num)
  have av : (lit M ((0 + 1 : ℤ) : ℝ)).val = 1 := a.2.trans (by norm_num)
  have s1 := step float64One _ trivial val_float64One a.1
  have s2 := step _ _ s1.1 (s1.2.trans av) a.1
  exact (step _ _ s2.1 (s2.2.trans av) (up12 M).1).1

/-! ### `mode_on_box`, the step of lines 330-341 and 349-363 -/

open Assume

/-! #### Library functions, to be replaced by `Audit/Common`

What `mode_on_box` takes from PyTorch and NumPy and `Audit/Common` does not have: the modulus, the quotient
complex/real, one entry of a matrix product of the card, and `amax` over the two node axes. Each is the set of all
results that `Assumptions.md` allows (matrix entry: section 5, row "Matrix products"), with a lemma that one exists. -/

/-- PyTorch's (lines 332, 338; `e = 5.1 u`, `Assumptions.md`, section 8, L1: `5u + 4u^2`) or NumPy's (line 358;
`e = 8 u`, L7) modulus of a complex number, with absolute error `2^-1070` near 0. A part that is not finite gives a
modulus that is not finite. -/
def mode_on_box.modulus (e : ℝ) (z : ComplexF) : Prog Float64Val := Prog.any fun m => NonNegOrInf m ∧
  (m.IsFin → z.IsFin ∧ |m.val - ‖z.val‖| ≤ e * ‖z.val‖ + 2 ^ (-1070 : ℤ))

/-- PyTorch's quotient of a complex array by a real one, line 331 (`Assumptions.md`, section 8, L1: source of PyTorch, no document): for a divisor in `[2^-1000, 2^1000]` a
finite quotient comes from a finite numerator and has a relative error `16 u`, up to `2^-1070`; and `0 / g = 0`. -/
def mode_on_box.quotient (z : ComplexF) (g : Float64Val) : Prog ComplexF := Prog.any fun v =>
  g.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ g.val → g.val ≤ (2 : ℝ) ^ (1000 : ℤ) →
    (v.IsFin → z.IsFin ∧ ‖v.val - z.val / (g.val : ℂ)‖ ≤ 16 * u * ‖z.val / (g.val : ℂ)‖ + 2 ^ (-1070 : ℤ)) ∧
    (z.IsFin → z.val = 0 → v.IsFin ∧ v.val = 0)

/-- One entry of a matrix product of the card (cuBLAS), with the factors `x i`, `y i`: any number with `Checked true`
(`Audit/Common/CheckedProduct.lean`). This is assumed (`Assumptions.md`, section 5, row "Matrix products"); the check of
for the certified run this is tested number by number (`CUDA.md`, section (d)). Nothing is assumed about how the number is formed. -/
def mode_on_box.sum_of_products (_ : ArithModel) {n : ℕ} (x y : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => Checked true x y r

/-- `amax` over one block of nodes (L6: "not a number" is handed on). -/
def mode_on_box.amax {N K : ℕ} (x : Fin N → Fin K → Float64Val) : Prog Float64Val :=
  torch.max fun k : Fin (N * K) => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem mode_on_box.exists_sum_of_products (M : ArithModel) {n : ℕ} (x y : Fin n → Float64Val) :
    ∃ r, r ∈ mode_on_box.sum_of_products M x y := by
  obtain ⟨r, h⟩ := exists_checked M x y
  exact ⟨r, Prog.mem_any.2 h⟩

theorem mode_on_box.exists_modulus (e : ℝ) (z : ComplexF) : ∃ m, m ∈ mode_on_box.modulus e z :=
  ⟨.posInf, ⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩

theorem mode_on_box.exists_quotient (z : ComplexF) (g : Float64Val) : ∃ v, v ∈ mode_on_box.quotient z g := by
  by_cases h : z.IsFin ∧ z.val = 0
  · refine ⟨(float64Zero, float64Zero), fun _ _ _ => ⟨fun _ => ⟨h.1, ?_⟩, fun _ _ => ⟨⟨trivial, trivial⟩, Complex.ext rfl rfl⟩⟩⟩
    have e : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl
    rw [e, h.2, zero_div, sub_zero, norm_zero, mul_zero, zero_add]
    exact zpow_nonneg zero_le_two _
  · exact ⟨(.nan, .nan), fun _ _ _ => ⟨fun f => f.1.elim, fun a b => absurd ⟨a, b⟩ h⟩⟩

theorem mode_on_box.exists_amax {N K : ℕ} (hN : 0 < N) (hK : 0 < K) (x : Fin N → Fin K → Float64Val) :
    ∃ a, a ∈ mode_on_box.amax x :=
  torch.exists_max (Nat.mul_pos hN hK) _

/-! #### The function -/

/-- One entry of line 337 for one part: the values are multiplied with the matrix `A` first, then with `B`. -/
noncomputable def mode_on_box.two_products (M : ArithModel) {N K : ℕ} (A : Fin N → Float64Val) (B : Fin K → Float64Val)
    (V : Fin N → Fin K → Float64Val) : Prog Float64Val := do
  let Y ← Prog.each fun s => mode_on_box.sum_of_products M A (fun r => V r s)
  mode_on_box.sum_of_products M Y B

/-- The same with either matrix first. That `einsum` does not multiply the two matrices with each other first is
`Assumptions.md`, section 8, L2 (source of PyTorch and of `opt_einsum`, no document). -/
noncomputable def mode_on_box.einsum (M : ArithModel) {N K : ℕ} (A : Fin N → Float64Val) (B : Fin K → Float64Val)
    (V : Fin N → Fin K → Float64Val) : Prog Float64Val := Prog.any fun c =>
  c ∈ mode_on_box.two_products M A B V ∨ c ∈ mode_on_box.two_products M B A (fun s r => V r s)

/-- The test of lines 327-329 for one prefactor: a comparison with "not a number" fails. -/
def mode_on_box.InRange (g : Float64Val) : Prop :=
  g.IsFin ∧ (2 : ℝ) ^ (-500 : ℤ) ≤ |g.val| ∧ |g.val| ≤ (2 : ℝ) ^ (500 : ℤ)

/-- Python's slice `:e` of an axis of length `N` holds the place `m < N`: a negative end is counted from the back. -/
def mode_on_box.Sliced (N : ℕ) (e : ℤ) (m : ℕ) : Prop := (0 ≤ e ∧ (m : ℤ) < e) ∨ (e < 0 ∧ (m : ℤ) < N + e)

/-- The places that line 356 marks as inside the degrees: the slices `:n_t+1` and `:n_x+1`. For `n_t = -2` the first
one is `:-1`, all rows but the last (page, `mode_on_box`, *n_t = −2*). -/
def mode_on_box.Inside (N K : ℕ) (dt dx : ℤ) (m n : ℕ) : Prop :=
  mode_on_box.Sliced N (dt + 1) m ∧ mode_on_box.Sliced K (dx + 1) n

open Classical in
/-- `mode_on_box`, the step of lines 330-341 and 349-363, for one cell and one amplitude. `N`, `K` are the numbers of
nodes of the cell in `t` and `x`; `H`, `R` come from `node_amplitudes`; `gt`, `gx` are the prefactors; `At`, `Ax` the
matrices of `chebyshev_transform`; `dt`, `dx` the degrees `n_t`, `n_x` of the cell (line 350). The returned numbers are
the coefficients `C`, `δ = err_coef` and `largest`. -/
noncomputable irreducible_def mode_on_box (M : ArithModel) {N K : ℕ} (H : Fin N → Fin K → ComplexF)
    (R : Fin N → Fin K → Float64Val) (gt : Fin N → Float64Val) (gx : Fin K → Float64Val)
    (At : Fin N → Fin N → Float64Val) (Ax : Fin K → Fin K → Float64Val) (dt dx : ℤ) :
    Prog ((Fin N → Fin K → ComplexF) × Float64Val × Float64Val) := do
  -- lines 327-329
  Prog.require (∀ r, mode_on_box.InRange (gt r))
  Prog.require (∀ s, mode_on_box.InRange (gx s))
  -- lines 330-332
  let V ← Prog.each fun r => Prog.each fun s => mode_on_box.quotient (H r s) (M.mul_rn (gt r) (gx s))
  let m1 ← Prog.each fun r => Prog.each fun s => mode_on_box.modulus (51 / 10 * u) (V r s)
  let E := fun r s => M.add_rn
    (M.mul_rn (M.div_rn (R r s) (M.mul_rn (gt r) (gx s))) (M.add_rn float64One (lit M (1 / 10 ^ 15))))
    (M.mul_rn (m1 r s) (lit M (1 / 10 ^ 15)))
  -- lines 336-337
  let re ← Prog.each fun m => Prog.each fun n => mode_on_box.einsum M (At m) (Ax n) (fun r s => (V r s).1)
  let im ← Prog.each fun m => Prog.each fun n => mode_on_box.einsum M (At m) (Ax n) (fun r s => (V r s).2)
  -- lines 338-341
  let m2 ← Prog.each fun r => Prog.each fun s => mode_on_box.modulus (51 / 10 * u) (V r s)
  let largest ← mode_on_box.amax m2
  let emax ← mode_on_box.amax E
  let de := M.mul_rn (M.add_rn (M.mul_rn (lit M 4) emax) (M.mul_rn (lit M (1 / 10 ^ 13)) largest))
    (M.add_rn float64One (lit M (1 / 10 ^ 12)))
  -- lines 356-362
  let beyond ← Prog.each fun (m : Fin N) => Prog.each fun (n : Fin K) => mode_on_box.modulus (8 * u)
    (if mode_on_box.Inside N K dt dx m n then (float64Zero, float64Zero) else (re m n, im m n))
  let b ← mode_on_box.amax beyond
  Prog.require (Float64Val.le b (M.mul_rn de (M.add_rn float64One (lit M (1 / 10 ^ 9)))))
  -- line 363
  pure (fun (m : Fin N) (n : Fin K) => if mode_on_box.Inside N K dt dx m n then (re m n, im m n)
    else (float64Zero, float64Zero), de, largest)

/-- What `chebyshev_transform.contract` gives for the entry `(k, i)` of one matrix. -/
def mode_on_box.CosEntry (n k i : ℕ) (A : Float64Val) : Prop :=
  A.IsFin ∧ (cosMatrixExact n k i = 0 → |A.val| ≤ (2 : ℝ) ^ (-280 : ℤ)) ∧
    (cosMatrixExact n k i ≠ 0 → |A.val - cosMatrixExact n k i| ≤ 21 / 10 * u * |cosMatrixExact n k i|)

/-! #### One matrix product -/

private lemma prod_sum_err (M : ArithModel) {n : ℕ} {x y : Fin n → Float64Val} {r : Float64Val}
    (h : r ∈ mode_on_box.sum_of_products M x y) (fin : r.IsFin) :
    (∀ i, (x i).IsFin ∧ (y i).IsFin) ∧ |r.val - ∑ i, (x i).val * (y i).val| ≤
      ((1 + u) ^ (n + 1) - 1) * ∑ i, |(x i).val * (y i).val| + (1 + u) ^ n * n * (etaMin / 2) :=
  (Prog.mem_any.1 h).err_succ fin

private lemma sum_zero_of (M : ArithModel) {n : ℕ} {x y : Fin n → Float64Val} {r : Float64Val}
    (hr : r ∈ mode_on_box.sum_of_products M x y)
    (h : ∀ i, (x i).IsFin ∧ (y i).IsFin ∧ (x i).val * (y i).val = 0) : r.IsFin ∧ r.val = 0 := by
  have e := (Prog.mem_any.1 hr).zero_of h
  subst e
  exact ⟨isFin_float64Zero, val_float64Zero⟩

/-! #### The two matrix products -/

private lemma two_err (M : ArithModel) {N K : ℕ} (sizes : N + K ≤ 100) {a : Fin N → ℝ} {b : Fin K → ℝ}
    {A : Fin N → Float64Val} {B : Fin K → Float64Val}
    (hA : ∀ r, (A r).IsFin ∧ |(A r).val - a r| ≤ 21 / 10 * u * |a r| + 2 ^ (-280 : ℤ))
    (hB : ∀ s, (B s).IsFin ∧ |(B s).val - b s| ≤ 21 / 10 * u * |b s| + 2 ^ (-280 : ℤ))
    (sa : ∑ r, |a r| ≤ Real.sqrt 2) (sb : ∑ s, |b s| ≤ Real.sqrt 2)
    {V : Fin N → Fin K → Float64Val} {W : ℝ} (W0 : 0 ≤ W) (hW : ∀ r s, |(V r s).val| ≤ W)
    {c : Float64Val} (hc : c ∈ mode_on_box.two_products M A B V) (fin : c.IsFin) :
    |c.val - ∑ r, ∑ s, a r * (V r s).val * b s| ≤ 216 * u * W + 71 * etaMin := by
  have u0 := u_nonneg
  have eta0 : 0 ≤ etaMin := etaMin_nonneg
  obtain ⟨Y, hY, hc⟩ := hc
  obtain ⟨cargs, ce⟩ := prod_sum_err M hc fin
  have Ye := fun s => prod_sum_err M (hY s) (cargs s).1
  have r2 : Real.sqrt 2 ≤ 141422 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have p280 : (100 : ℝ) * 2 ^ (-280 : ℤ) ≤ 1 / 100 * u := by
    have h : (2 : ℝ) ^ (-280 : ℤ) ≤ 2 ^ (-70 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    rw [u_eq]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)
  have p0 : (0 : ℝ) ≤ 2 ^ (-280 : ℤ) := zpow_nonneg zero_le_two _
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  -- the line sums of the stored matrices and of their errors
  have lines : ∀ (n : ℕ), n ≤ 100 → ∀ (x : Fin n → ℝ) (X : Fin n → Float64Val),
      (∀ r, |(X r).val - x r| ≤ 21 / 10 * u * |x r| + 2 ^ (-280 : ℤ)) → ∑ r, |x r| ≤ Real.sqrt 2 →
      ∑ r, |(X r).val - x r| ≤ 3 * u ∧ ∑ r, |(X r).val| ≤ 14143 / 10000 := by
    intro n hn x X near sx
    have nr : (n : ℝ) ≤ 100 := by exact_mod_cast hn
    have s2 := sx.trans r2
    have d : ∑ r, |(X r).val - x r| ≤ 3 * u := by
      have h : ∑ r, |(X r).val - x r| ≤ 21 / 10 * u * ∑ r, |x r| + n * 2 ^ (-280 : ℤ) := by
        refine (Finset.sum_le_sum fun r _ => near r).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left s2 (show (0 : ℝ) ≤ 21 / 10 * u by positivity)
      have h2 := (mul_le_mul_of_nonneg_right nr p0).trans p280
      linarith
    refine ⟨d, ?_⟩
    have h : ∑ r, |(X r).val| ≤ ∑ r, |x r| + ∑ r, |(X r).val - x r| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => by
        have := abs_sub_abs_le_abs_sub (X r).val (x r)
        linarith
    linarith
  obtain ⟨dA, lA⟩ := lines N (by omega) a A (fun r => (hA r).2) sa
  obtain ⟨dB, lB⟩ := lines K (by omega) b B (fun s => (hB s).2) sb
  set α : ℝ := 14143 / 10000 with hα
  have α0 : 0 ≤ α := by rw [hα]; norm_num
  set K1 : ℝ := (1 + u) ^ (N + 1) - 1 with hK1
  set K2 : ℝ := (1 + u) ^ (K + 1) - 1 with hK2
  set T1 : ℝ := (1 + u) ^ N * N * (etaMin / 2) with hT1
  set T2 : ℝ := (1 + u) ^ K * K * (etaMin / 2) with hT2
  have K10 : 0 ≤ K1 := by
    have : (1 : ℝ) ≤ (1 + u) ^ (N + 1) := one_le_pow₀ (by linarith)
    linarith
  have K20 : 0 ≤ K2 := by
    have : (1 : ℝ) ≤ (1 + u) ^ (K + 1) := one_le_pow₀ (by linarith)
    linarith
  have half0 : 0 ≤ etaMin / 2 := div_nonneg eta0 zero_le_two
  have T10 : 0 ≤ T1 := by
    rw [hT1]; exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) half0
  set S := fun s => ∑ r, |(A r).val * (V r s).val| with hS
  have S0 : ∀ s, 0 ≤ S s := fun s => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have SW : ∀ s, S s ≤ α * W := by
    intro s
    have h : S s ≤ ∑ r, |(A r).val| * W := Finset.sum_le_sum fun r _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hW r s) (abs_nonneg _)
    rw [← Finset.sum_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right lA W0)
  set Z := fun s => ∑ r, (A r).val * (V r s).val with hZ
  have YZ : ∀ s, |(Y s).val - Z s| ≤ K1 * (α * W) + T1 := by
    intro s
    refine (Ye s).2.trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (SW s) K10) le_rfl
  have Ysize : ∀ s, |(Y s).val| ≤ (1 + K1) * (α * W) + T1 := by
    intro s
    have h1 : |Z s| ≤ α * W := (Finset.abs_sum_le_sum_abs _ _).trans (SW s)
    have := abs_sub_abs_le_abs_sub (Y s).val (Z s)
    linarith [YZ s]
  have size0 : 0 ≤ (1 + K1) * (α * W) + T1 :=
    add_nonneg (mul_nonneg (by linarith) (mul_nonneg α0 W0)) T10
  have err0 : 0 ≤ K1 * (α * W) + T1 := add_nonneg (mul_nonneg K10 (mul_nonneg α0 W0)) T10
  -- the second product
  have first : |c.val - ∑ s, (Y s).val * (B s).val| ≤ K2 * (((1 + K1) * (α * W) + T1) * α) + T2 := by
    refine ce.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ K20) le_rfl)
    have h : ∑ s, |(Y s).val * (B s).val| ≤ ∑ s, ((1 + K1) * (α * W) + T1) * |(B s).val| :=
      Finset.sum_le_sum fun s _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (Ysize s) (abs_nonneg _)
    rw [← Finset.mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left lB size0)
  have second : |∑ s, (Y s).val * (B s).val - ∑ s, Z s * (B s).val| ≤ (K1 * (α * W) + T1) * α := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h : ∑ s, |(Y s).val * (B s).val - Z s * (B s).val| ≤ ∑ s, (K1 * (α * W) + T1) * |(B s).val| :=
      Finset.sum_le_sum fun s _ => by
        rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (YZ s) (abs_nonneg _)
    rw [← Finset.mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left lB err0)
  -- the errors of the matrices
  have third : |∑ s, Z s * (B s).val - ∑ r, ∑ s, a r * (V r s).val * b s| ≤ 9 * u * W := by
    have e : ∑ s, Z s * (B s).val = ∑ r, ∑ s, (A r).val * (V r s).val * (B s).val := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by rw [hZ, Finset.sum_mul]
    rw [e, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have term : ∀ r s, |(A r).val * (V r s).val * (B s).val - a r * (V r s).val * b s| ≤
        W * (|(A r).val - a r| * |(B s).val| + |a r| * |(B s).val - b s|) := by
      intro r s
      have e : (A r).val * (V r s).val * (B s).val - a r * (V r s).val * b s =
          (V r s).val * (((A r).val - a r) * (B s).val + a r * ((B s).val - b s)) := by ring
      rw [e, abs_mul]
      refine mul_le_mul (hW r s) ?_ (abs_nonneg _) W0
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
    have h : ∑ r, |∑ s, (A r).val * (V r s).val * (B s).val - ∑ s, a r * (V r s).val * b s| ≤
        ∑ r, ∑ s, W * (|(A r).val - a r| * |(B s).val| + |a r| * |(B s).val - b s|) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => term r s)
    have eq : ∑ r, ∑ s, W * (|(A r).val - a r| * |(B s).val| + |a r| * |(B s).val - b s|) =
        W * ((∑ r, |(A r).val - a r|) * (∑ s, |(B s).val|) + (∑ r, |a r|) * ∑ s, |(B s).val - b s|) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine h.trans (eq ▸ ?_)
    have p1 : (∑ r, |(A r).val - a r|) * (∑ s, |(B s).val|) ≤ 3 * u * α :=
      mul_le_mul dA lB (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have p2 : (∑ r, |a r|) * (∑ s, |(B s).val - b s|) ≤ 141422 / 100000 * (3 * u) :=
      mul_le_mul (sa.trans r2) dB (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    have : 3 * u * α + 141422 / 100000 * (3 * u) ≤ 9 * u := by rw [hα]; linarith
    calc _ ≤ W * (9 * u) := mul_le_mul_of_nonneg_left ((add_le_add p1 p2).trans this) W0
      _ = 9 * u * W := by ring
  have total : |c.val - ∑ r, ∑ s, a r * (V r s).val * b s| ≤
      K2 * (((1 + K1) * (α * W) + T1) * α) + T2 + (K1 * (α * W) + T1) * α + 9 * u * W := by
    have t1 := abs_sub_le c.val (∑ s, (Y s).val * (B s).val) (∑ r, ∑ s, a r * (V r s).val * b s)
    have t2 := abs_sub_le (∑ s, (Y s).val * (B s).val) (∑ s, Z s * (B s).val) (∑ r, ∑ s, a r * (V r s).val * b s)
    linarith
  -- the constants
  have big : (1 + u) ^ 102 ≤ 1 + 103 * u := by rw [u_eq]; norm_num
  have k3 : K2 * (1 + K1) + K1 ≤ 103 * u := by
    have e : K2 * (1 + K1) + K1 = (1 + u) ^ (N + 1 + (K + 1)) - 1 := by
      rw [hK1, hK2, pow_add]; ring
    have h : (1 + u) ^ (N + 1 + (K + 1)) ≤ (1 + u) ^ 102 := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have t3 : T1 * (1 + K2) ≤ (10001 / 10000) * N * (etaMin / 2) := by
    have e : T1 * (1 + K2) = (1 + u) ^ (N + (K + 1)) * N * (etaMin / 2) := by
      rw [hT1, hK2, pow_add]; ring
    have h : (1 + u) ^ (N + (K + 1)) ≤ 10001 / 10000 := by
      refine (pow_le_pow_right₀ (by linarith) (show N + (K + 1) ≤ 102 by omega)).trans (big.trans ?_)
      linarith
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) half0
  have t4 : T2 ≤ (10001 / 10000) * K * (etaMin / 2) := by
    have h : (1 + u) ^ K ≤ 10001 / 10000 := by
      refine (pow_le_pow_right₀ (by linarith) (show K ≤ 102 by omega)).trans (big.trans ?_)
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) half0
  have NK : (N : ℝ) + K ≤ 100 := by exact_mod_cast sizes
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  refine total.trans ?_
  have e : K2 * (((1 + K1) * (α * W) + T1) * α) + T2 + (K1 * (α * W) + T1) * α + 9 * u * W =
      α * α * W * (K2 * (1 + K1) + K1) + α * (T1 * (1 + K2)) + T2 + 9 * u * W := by ring
  rw [e]
  have m1 : α * α * W * (K2 * (1 + K1) + K1) ≤ α * α * W * (103 * u) :=
    mul_le_mul_of_nonneg_left k3 (mul_nonneg (mul_nonneg α0 α0) W0)
  have m2 : α * α * W * (103 * u) ≤ 207 * u * W := by
    have h : α * α * 103 ≤ 207 := by rw [hα]; norm_num
    have := mul_le_mul_of_nonneg_right h (mul_nonneg u0 W0)
    linarith
  have m3 := mul_le_mul_of_nonneg_left t3 α0
  have m4 : α * (10001 / 10000 * N * (etaMin / 2)) + 10001 / 10000 * K * (etaMin / 2) ≤ 71 * etaMin := by
    have h : α * (10001 / 10000) * N + 10001 / 10000 * K ≤ 142 := by rw [hα]; linarith
    have := mul_le_mul_of_nonneg_right h half0
    linarith
  have s1 := m1.trans m2
  have s2 := (add_le_add m3 t4).trans m4
  calc α * α * W * (K2 * (1 + K1) + K1) + α * (T1 * (1 + K2)) + T2 + 9 * u * W
      = α * α * W * (K2 * (1 + K1) + K1) + (α * (T1 * (1 + K2)) + T2) + 9 * u * W := by ring
    _ ≤ 207 * u * W + 71 * etaMin + 9 * u * W := add_le_add (add_le_add s1 s2) le_rfl
    _ = 216 * u * W + 71 * etaMin := by ring

private lemma einsum_err (M : ArithModel) {N K : ℕ} (sizes : N + K ≤ 100) {a : Fin N → ℝ} {b : Fin K → ℝ}
    {A : Fin N → Float64Val} {B : Fin K → Float64Val}
    (hA : ∀ r, (A r).IsFin ∧ |(A r).val - a r| ≤ 21 / 10 * u * |a r| + 2 ^ (-280 : ℤ))
    (hB : ∀ s, (B s).IsFin ∧ |(B s).val - b s| ≤ 21 / 10 * u * |b s| + 2 ^ (-280 : ℤ))
    (sa : ∑ r, |a r| ≤ Real.sqrt 2) (sb : ∑ s, |b s| ≤ Real.sqrt 2)
    {V : Fin N → Fin K → Float64Val} {W : ℝ} (W0 : 0 ≤ W) (hW : ∀ r s, |(V r s).val| ≤ W)
    {c : Float64Val} (hc : c ∈ mode_on_box.einsum M A B V) (fin : c.IsFin) :
    |c.val - ∑ r, ∑ s, a r * (V r s).val * b s| ≤ 216 * u * W + 71 * etaMin := by
  rcases hc with hc | hc
  · exact two_err M sizes hA hB sa sb W0 hW hc fin
  · have h := two_err M (N := K) (K := N) (by omega) hB hA sb sa (V := fun s r => V r s) W0 (fun s r => hW r s) hc fin
    have e : ∑ s, ∑ r, b s * (V r s).val * a r = ∑ r, ∑ s, a r * (V r s).val * b s := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    rwa [e] at h

private lemma einsum_zero (M : ArithModel) {N K : ℕ} {A : Fin N → Float64Val} {B : Fin K → Float64Val}
    (hA : ∀ r, (A r).IsFin) (hB : ∀ s, (B s).IsFin) {V : Fin N → Fin K → Float64Val}
    (hV : ∀ r s, (V r s).IsFin ∧ (V r s).val = 0) {c : Float64Val} (hc : c ∈ mode_on_box.einsum M A B V) :
    c.IsFin ∧ c.val = 0 := by
  rcases hc with ⟨Y, hY, hc⟩ | ⟨Y, hY, hc⟩
  · have y := fun s => sum_zero_of M (hY s) fun r =>
      ⟨hA r, (hV r s).1, by rw [(hV r s).2, mul_zero]⟩
    exact sum_zero_of M hc fun s => ⟨(y s).1, hB s, by rw [(y s).2, zero_mul]⟩
  · have y := fun r => sum_zero_of M (hY r) fun s =>
      ⟨hB s, (hV r s).1, by rw [(hV r s).2, mul_zero]⟩
    exact sum_zero_of M hc fun r => ⟨(y r).1, hA r, by rw [(y r).2, zero_mul]⟩

/-! #### The other rounded steps -/

private lemma amax_spec {N K : ℕ} {x : Fin N → Fin K → Float64Val} {a : Float64Val} (h : a ∈ mode_on_box.amax x)
    (fin : a.IsFin) (nn : ∀ r s, NonNegOrInf (x r s)) : (∀ r s, (x r s).IsFin ∧ (x r s).val ≤ a.val) ∧ 0 ≤ a.val := by
  obtain ⟨⟨k, hk⟩, h2⟩ := h
  have le : ∀ i, (x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).le a := by
    rcases h2 with h2 | h2
    · rw [h2] at fin; exact fin.elim
    · exact h2
  have all : ∀ r s, (x r s).IsFin ∧ (x r s).val ≤ a.val := by
    intro r s
    have h := le (finProdFinEquiv (r, s))
    rw [Equiv.symm_apply_apply] at h
    have n := (nn r s).1
    obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin fin
    revert h n
    rcases x r s with ⟨v, hv⟩ | _ | _ | _
    · exact fun _ h => ⟨trivial, h⟩
    · exact fun _ h => h.elim
    · exact fun n _ => absurd rfl n
    · exact fun _ h => h.elim
  refine ⟨all, ?_⟩
  have h := (nn (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).2 (all _ _).1
  rw [hk]
  exact h

/-- `1 + t` for a decimal `t` of the program: two rounded operations. -/
private lemma one_plus_dec (M : ArithModel) {t : ℝ} (t0 : 1 / 10 ^ 15 ≤ t) (t1 : t ≤ 1 / 1000) :
    (M.add_rn float64One (lit M t)).IsFin ∧ 1 + 8 * u ≤ (M.add_rn float64One (lit M t)).val ∧
      (M.add_rn float64One (lit M t)).val ≤ 2 := by
  have t00 : (0 : ℝ) ≤ t := le_trans (by positivity) t0
  have om : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
  obtain ⟨a, b⟩ := lit_val M (x := t) (by rw [abs_of_nonneg t00]; linarith)
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ t := by
    have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h.trans (le_trans (by norm_num) t0)
  have near := rn_rel_err_pos M normal
  rw [← b] at near
  have v0 : 0 ≤ (lit M t).val := b ▸ rn_nonneg M t00
  have u1 : u ≤ 1 / 10000 := by rw [u_eq]; norm_num
  have low : 8 * u ≤ (lit M t).val := by
    have h1 := (abs_le.1 near).1
    have h2 : 8 * u ≤ (1 - u) * (1 / 10 ^ 15) := by rw [u_eq]; norm_num
    have h3 := mul_le_mul_of_nonneg_left t0 (show (0 : ℝ) ≤ 1 - u by linarith)
    linarith
  have up : (lit M t).val ≤ 1 := by
    have h := (abs_le.1 near).2
    have := mul_le_mul_of_nonneg_right u1 t00
    linarith
  have two : IsFloat64Unbounded (2 : ℝ) := by
    have h := isFloat64Unbounded_zpow (e := 1) (by norm_num)
    rwa [zpow_one] at h
  have d : IsFloat64Unbounded (1 + 8 * u) := by
    refine ⟨1125899906842625, -50, by norm_num, by norm_num, ?_⟩
    rw [u_eq]; norm_num
  have r2 : M.rn (1 + (lit M t).val) ≤ 2 := rn_le_of_le M two (by linarith)
  have r1 : 1 + 8 * u ≤ M.rn (1 + (lit M t).val) := le_rn_of_le M d (by linarith)
  have r0 : 0 ≤ M.rn (1 + (lit M t).val) := rn_nonneg M (by linarith)
  have f : (M.add_rn float64One (lit M t)).IsFin := by
    refine (add_rn_isFin_iff M).2 ⟨trivial, a, ?_⟩
    rw [val_float64One, abs_of_nonneg r0]
    linarith
  rw [add_rn_val M f, val_float64One]
  exact ⟨f, r1, r2⟩

private lemma div_nn (M : ArithModel) {R g : Float64Val} (hR : NonNegOrInf R) (gf : g.IsFin) (gp : 0 < g.val) :
    NonNegOrInf (M.div_rn R g) ∧ ((M.div_rn R g).IsFin → R.IsFin ∧ (M.div_rn R g).val = M.rn (R.val / g.val)) := by
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin gf
  change 0 < b at gp
  have b0 : b ≠ 0 := gp.ne'
  rcases R with ⟨a, ha⟩ | _ | _ | _
  · rw [M.div_rn_fin a ha b hb b0]
    have a0 : 0 ≤ a := hR.2 trivial
    have q0 : 0 ≤ a / b := div_nonneg a0 gp.le
    refine ⟨?_, fun f => ⟨trivial, roundRNVal_val M f⟩⟩
    unfold roundRNVal
    split_ifs with h1 h2
    · exact ⟨by simp, fun _ => rn_nonneg M q0⟩
    · exact ⟨by simp, fun h => h.elim⟩
    · have z : a / b = 0 := le_antisymm (le_of_not_gt h2) q0
      rw [z, rn_zero, abs_zero] at h1
      exact absurd omegaMax_nonneg h1
  · rw [M.div_rn_posInf_fin_ne b hb b0, if_pos gp]
    exact ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
  · exact absurd rfl hR.1
  · rw [M.div_rn_nan_left]
    exact ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩

/-! #### The parts of the proof -/

/-- The product of two prefactors, line 330: finite, in `[2^-1000, 2^1000]`, and within `7.1 u` of the exact product. -/
private lemma prefactor_product (M : ArithModel) {g1 g2 : Float64Val} {G1 G2 : ℝ} (r1 : mode_on_box.InRange g1)
    (r2 : mode_on_box.InRange g2) (p1' : 0 < G1 ∧ 0 < g1.val ∧ |g1.val - G1| ≤ 301 / 100 * u * G1)
    (p2' : 0 < G2 ∧ 0 < g2.val ∧ |g2.val - G2| ≤ 301 / 100 * u * G2) :
    (M.mul_rn g1 g2).IsFin ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ (M.mul_rn g1 g2).val ∧
      (M.mul_rn g1 g2).val ≤ (2 : ℝ) ^ (1000 : ℤ) ∧ 0 < G1 * G2 ∧
      |(M.mul_rn g1 g2).val - G1 * G2| ≤ 71 / 10 * u * (G1 * G2) := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  obtain ⟨Gtp, gtp, et⟩ := p1'
  obtain ⟨Gxp, gxp, ex⟩ := p2'
  obtain ⟨tfin, tlo, thi⟩ := r1
  obtain ⟨xfin, xlo, xhi⟩ := r2
  rw [abs_of_pos gtp] at tlo thi
  rw [abs_of_pos gxp] at xlo xhi
  set p1 := g1.val with hp1
  set p2 := g2.val with hp2
  have lo : (2 : ℝ) ^ (-1000 : ℤ) ≤ p1 * p2 := by
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-500 : ℤ) * 2 ^ (-500 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; norm_num
    rw [e]; exact mul_le_mul tlo xlo (zpow_nonneg zero_le_two _) gtp.le
  have hi : p1 * p2 ≤ (2 : ℝ) ^ (1000 : ℤ) := by
    have e : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ (500 : ℤ) * 2 ^ (500 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; norm_num
    rw [e]; exact mul_le_mul thi xhi gxp.le (zpow_nonneg zero_le_two _)
  have rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ M.rn (p1 * p2) :=
    le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) lo
  have rhi : M.rn (p1 * p2) ≤ (2 : ℝ) ^ (1000 : ℤ) :=
    rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) hi
  have rpos : 0 ≤ M.rn (p1 * p2) := le_trans (zpow_nonneg zero_le_two _) rlo
  have gfin : (M.mul_rn g1 g2).IsFin := by
    refine (mul_rn_isFin_iff M).2 ⟨tfin, xfin, ?_⟩
    rw [← hp1, ← hp2, abs_of_nonneg rpos]
    exact le_omegaMax_of_le_two_zpow (rhi.trans (zpow_le_zpow_right₀ one_le_two (by norm_num)))
  have gv : (M.mul_rn g1 g2).val = M.rn (p1 * p2) := mul_rn_val M gfin
  refine ⟨gfin, by rw [gv]; exact rlo, by rw [gv]; exact rhi, mul_pos Gtp Gxp, ?_⟩
  rw [gv]
  have near := rn_rel_err_pos M (le_trans (zpow_le_zpow_right₀ one_le_two
    (show (-1022 : ℤ) ≤ -1000 by norm_num)) lo)
  have prod : |p1 * p2 - G1 * G2| ≤ (602 / 100 * u + 10 * (u * u)) * (G1 * G2) := by
    have e : p1 * p2 - G1 * G2 = (p1 - G1) * G2 + G1 * (p2 - G2) + (p1 - G1) * (p2 - G2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos Gtp, abs_of_pos Gxp]
    have a1 := mul_le_mul_of_nonneg_right et Gxp.le
    have a2 := mul_le_mul_of_nonneg_left ex Gtp.le
    have a3 := mul_le_mul et ex (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) u0) Gtp.le)
    have a4 : 0 ≤ u * u * (G1 * G2) := mul_nonneg (mul_nonneg u0 u0) (mul_pos Gtp Gxp).le
    linarith
  have G0 : 0 ≤ G1 * G2 := (mul_pos Gtp Gxp).le
  have pp : p1 * p2 ≤ (1 + 603 / 100 * u) * (G1 * G2) := by
    have h := (abs_le.1 prod).2
    have k : 10 * (u * u) ≤ 1 / 100 * u := by
      have := mul_le_mul_of_nonneg_left u1 u0
      linarith
    have := mul_le_mul_of_nonneg_right k G0
    linarith
  have t := abs_sub_le (M.rn (p1 * p2)) (p1 * p2) (G1 * G2)
  have h1 := near.trans (mul_le_mul_of_nonneg_left pp u0)
  have k : u * (1 + 603 / 100 * u) + (602 / 100 * u + 10 * (u * u)) ≤ 71 / 10 * u := by
    have := mul_le_mul_of_nonneg_left u1 u0
    linarith
  have := mul_le_mul_of_nonneg_right k G0
  linarith

/-- `E` of line 332 at one node: if it is finite, so is `R`, and `R/g` is not much above `E`; and if `R/g ≥ 2^-1036`,
then `E ≥ 2^-1036`. -/
private lemma E_spec (M : ArithModel) {R g m1 : Float64Val} (hR : NonNegOrInf R) (gf : g.IsFin) (gp : 0 < g.val)
    (hm1 : NonNegOrInf m1) :
    NonNegOrInf (M.add_rn (M.mul_rn (M.div_rn R g) (M.add_rn float64One (lit M (1 / 10 ^ 15))))
      (M.mul_rn m1 (lit M (1 / 10 ^ 15)))) ∧
    ((M.add_rn (M.mul_rn (M.div_rn R g) (M.add_rn float64One (lit M (1 / 10 ^ 15))))
        (M.mul_rn m1 (lit M (1 / 10 ^ 15)))).IsFin →
      R.IsFin ∧
      R.val / g.val ≤ (M.add_rn (M.mul_rn (M.div_rn R g) (M.add_rn float64One (lit M (1 / 10 ^ 15))))
        (M.mul_rn m1 (lit M (1 / 10 ^ 15)))).val + 2 * etaMin ∧
      ((2 : ℝ) ^ (-1036 : ℤ) ≤ R.val / g.val → (2 : ℝ) ^ (-1036 : ℤ) ≤
        (M.add_rn (M.mul_rn (M.div_rn R g) (M.add_rn float64One (lit M (1 / 10 ^ 15))))
          (M.mul_rn m1 (lit M (1 / 10 ^ 15)))).val)) := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  obtain ⟨c1f, c1lo, c1hi⟩ := one_plus_dec M (t := 1 / 10 ^ 15) le_rfl (by norm_num)
  have c2 : (lit M (1 / 10 ^ 15)).IsFin ∧ 0 ≤ (lit M (1 / 10 ^ 15)).val := by
    obtain ⟨a, b⟩ := lit_val M (x := 1 / 10 ^ 15) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
    exact ⟨a, b ▸ rn_nonneg M (by positivity)⟩
  obtain ⟨c2f, c20⟩ := c2
  set c1 := M.add_rn float64One (lit M (1 / 10 ^ 15)) with hc1
  set c2 := lit M (1 / 10 ^ 15) with hc2
  have qn := div_nn M hR gf gp
  have zn := nonNegOrInf_mul_rn M qn.1 (nonNegOrInf_of_fin c1f (by linarith))
  have wn := nonNegOrInf_mul_rn M hm1 (nonNegOrInf_of_fin c2f c20)
  refine ⟨nonNegOrInf_add_rn M zn wn, fun Ef => ?_⟩
  obtain ⟨zf, wf⟩ := add_rn_isFin_args M Ef
  have qf := (mul_rn_isFin_args M zf).1
  obtain ⟨Rf, qv⟩ := qn.2 qf
  have R0 : 0 ≤ R.val := hR.2 Rf
  set q := R.val / g.val with hq
  have q0 : 0 ≤ q := div_nonneg R0 gp.le
  set y := (M.div_rn R g).val with hy
  set z := (M.mul_rn (M.div_rn R g) c1).val with hz
  set w := (M.mul_rn m1 c2).val with hw
  have y0 : 0 ≤ y := by rw [qv]; exact rn_nonneg M q0
  have zv : z = M.rn (y * c1.val) := mul_rn_val M zf
  have yc : y ≤ y * c1.val := le_mul_of_one_le_right y0 (by linarith)
  have z0 : 0 ≤ z := by rw [zv]; exact rn_nonneg M (y0.trans yc)
  have w0 : 0 ≤ w := wn.2 wf
  have zE : z ≤ (M.add_rn (M.mul_rn (M.div_rn R g) c1) (M.mul_rn m1 c2)).val := by
    rw [add_rn_val M Ef]
    exact le_rn_of_le M (isFloat64Unbounded_val zf) (le_add_of_nonneg_right w0)
  refine ⟨Rf, ?_, fun big => ?_⟩
  · have h1 : (1 - u) * q - etaMin / 2 ≤ y := by rw [qv]; exact rn_ge M q0
    have h2 : (1 - u) * (y * c1.val) - etaMin / 2 ≤ z := by rw [zv]; exact rn_ge M (y0.trans yc)
    set k := (1 - u) * c1.val with hk
    have k0 : 0 ≤ k := mul_nonneg (by linarith) (by linarith)
    have k2 : k ≤ 2 := by
      have := mul_le_mul_of_nonneg_left c1hi (show (0 : ℝ) ≤ 1 - u by linarith)
      linarith
    have k1 : 1 ≤ k * (1 - u) := by
      have h : (1 - u) * (1 + 8 * u) * (1 - u) ≤ k * (1 - u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c1lo (by linarith)) (by linarith)
      have i : 1 ≤ (1 - u) * (1 + 8 * u) * (1 - u) := by
        have a := mul_le_mul_of_nonneg_left u1 u0
        have b := mul_nonneg u0 (mul_nonneg u0 u0)
        linarith
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 k0
    have h4 : q ≤ k * (1 - u) * q := le_mul_of_one_le_left q0 k1
    have h5 : k * (etaMin / 2) ≤ 2 * (etaMin / 2) :=
      mul_le_mul_of_nonneg_right k2 (div_nonneg etaMin_nonneg zero_le_two)
    have e1 : (1 - u) * (y * c1.val) = k * y := by rw [hk]; ring
    have e2 : k * ((1 - u) * q - etaMin / 2) = k * (1 - u) * q - k * (etaMin / 2) := by ring
    have := etaMin_nonneg
    linarith
  · have yb : (2 : ℝ) ^ (-1036 : ℤ) ≤ y := by
      rw [qv]; exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) big
    have yz : y ≤ z := by
      rw [zv]
      exact le_rn_of_le M (isFloat64Unbounded_val qf) yc
    exact yb.trans (yz.trans zE)

/-- `δ` of line 341: if it is finite, `emax` and `largest` are, and `δ ≥ 4 emax + 900 u · largest - η/2`. -/
private lemma delta_spec (M : ArithModel) {emax largest : Float64Val} (e0 : emax.IsFin → 0 ≤ emax.val)
    (l0 : largest.IsFin → 0 ≤ largest.val)
    (fin : (M.mul_rn (M.add_rn (M.mul_rn (lit M 4) emax) (M.mul_rn (lit M (1 / 10 ^ 13)) largest))
      (M.add_rn float64One (lit M (1 / 10 ^ 12)))).IsFin) :
    emax.IsFin ∧ largest.IsFin ∧
    4 * emax.val ≤ (M.mul_rn (M.add_rn (M.mul_rn (lit M 4) emax) (M.mul_rn (lit M (1 / 10 ^ 13)) largest))
      (M.add_rn float64One (lit M (1 / 10 ^ 12)))).val ∧
    4 * emax.val + 900 * u * largest.val - etaMin / 2 ≤
      (M.mul_rn (M.add_rn (M.mul_rn (lit M 4) emax) (M.mul_rn (lit M (1 / 10 ^ 13)) largest))
        (M.add_rn float64One (lit M (1 / 10 ^ 12)))).val := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  obtain ⟨c3f, c3lo, c3hi⟩ := one_plus_dec M (t := 1 / 10 ^ 12) (by norm_num) (by norm_num)
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have h4 : IsFloat64 (4 : ℝ) := by
      have h := isFloat64_zpow (e := 2) (by norm_num) (by norm_num)
      norm_num at h
      exact h
    obtain ⟨a, b⟩ := lit_val M (x := 4) h4.2
    exact ⟨a, b.trans (rn_of_isFloat64 M h4)⟩
  have c4 : (lit M (1 / 10 ^ 13)).IsFin ∧ (lit M (1 / 10 ^ 13)).val = M.rn (1 / 10 ^ 13) := by
    exact lit_val M (x := 1 / 10 ^ 13) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  obtain ⟨c4f, c4v⟩ := c4
  set c3 := M.add_rn float64One (lit M (1 / 10 ^ 12)) with hc3
  set c4 := lit M (1 / 10 ^ 13) with hc4
  set f := M.mul_rn (lit M 4) emax with hf
  set p := M.mul_rn c4 largest with hp
  set s := M.add_rn f p with hs
  have sfin : s.IsFin := (mul_rn_isFin_args M fin).1
  have ffin : f.IsFin := (add_rn_isFin_args M sfin).1
  have pfin : p.IsFin := (add_rn_isFin_args M sfin).2
  have efin : emax.IsFin := (mul_rn_isFin_args M ffin).2
  have Lfin : largest.IsFin := (mul_rn_isFin_args M pfin).2
  have en0 := e0 efin
  have L0 := l0 Lfin
  set en := emax.val with hen
  set L := largest.val with hL
  have fv : f.val = 4 * en := by
    rw [hf, mul_rn_val M ffin, four.2, ← hen]
    refine rn_of_unbounded M ?_
    obtain ⟨n, k, hn, hk, hx⟩ := isFloat64Unbounded_val efin
    refine ⟨n, k + 2, hn, by omega, ?_⟩
    rw [hen, hx, zpow_add₀ two_ne_zero]; norm_num; ring
  have c40 : 0 ≤ c4.val := by rw [c4v]; exact rn_nonneg M (by positivity)
  have pv : p.val = M.rn (c4.val * L) := mul_rn_val M pfin
  have p0 : 0 ≤ p.val := by rw [pv]; exact rn_nonneg M (mul_nonneg c40 L0)
  have plo : 900 * u * L - etaMin / 2 ≤ p.val := by
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 10 ^ 13 := by
      have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
      exact h.trans (by norm_num)
    have c4lo : (1 - u) * (1 / 10 ^ 13) ≤ c4.val := by rw [c4v]; exact rn_ge_of_normal M normal
    have h := rn_ge M (mul_nonneg c40 L0)
    rw [← pv] at h
    have k : 900 * u ≤ (1 - u) * ((1 - u) * (1 / 10 ^ 13)) := by rw [u_eq]; norm_num
    have h1 : 900 * u * L ≤ (1 - u) * (c4.val * L) := by
      have a := mul_le_mul_of_nonneg_left c4lo (show (0 : ℝ) ≤ 1 - u by linarith)
      have b := mul_le_mul_of_nonneg_right (k.trans a) L0
      linarith
    linarith
  have f0 : 0 ≤ f.val := by rw [fv]; linarith
  have dv : (M.mul_rn s c3).val = M.rn (s.val * c3.val) := mul_rn_val M fin
  have dsum : f.val + p.val ≤ (M.mul_rn s c3).val := by
    have s0 : 0 ≤ s.val := by
      rw [hs, add_rn_val M sfin]; exact rn_nonneg M (add_nonneg f0 p0)
    have sc : s.val ≤ s.val * c3.val := le_mul_of_one_le_right s0 (by linarith)
    rw [dv]
    by_cases sm : s.val < 2 ^ (-1022 : ℤ)
    · have h := add_rn_small M sfin f0 p0 sm
      rw [← hs] at h
      rw [← h]
      exact le_rn_of_le M (isFloat64Unbounded_val sfin) sc
    · have big := not_lt.1 sm
      have h1 : (1 - u) * (f.val + p.val) ≤ s.val := one_sub_mul_le_add_rn M sfin (add_nonneg f0 p0)
      have h2 := rn_ge_of_normal M (big.trans sc)
      have k : 1 ≤ (1 - u) * (1 - u) * c3.val := by
        have i : 1 ≤ (1 - u) * (1 - u) * (1 + 8 * u) := by
          have a := mul_le_mul_of_nonneg_left u1 u0
          have b := mul_nonneg u0 (mul_nonneg u0 u0)
          linarith
        exact i.trans (mul_le_mul_of_nonneg_left c3lo (mul_nonneg (by linarith) (by linarith)))
      have fp : 0 ≤ f.val + p.val := add_nonneg f0 p0
      calc f.val + p.val ≤ (1 - u) * (1 - u) * c3.val * (f.val + p.val) := le_mul_of_one_le_left fp k
        _ = (1 - u) * (((1 - u) * (f.val + p.val)) * c3.val) := by ring
        _ ≤ (1 - u) * (s.val * c3.val) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by linarith)) (by linarith)
        _ ≤ _ := h2
  have uL : 0 ≤ 900 * u * L := mul_nonneg (mul_nonneg (by norm_num) u0) L0
  have eta := etaMin_nonneg
  refine ⟨efin, Lfin, by linarith, by linarith⟩

/-- One node: the computed quotient `v` against `X = A/G` at the node. -/
private lemma node_error {v h A : ℂ} {g G Rv en Mb α : ℝ} (gp : 0 < g) (Gp : 0 < G) (gn : |g - G| ≤ 71 / 10 * u * G)
    (qe : ‖v - h / (g : ℂ)‖ ≤ 16 * u * ‖h / (g : ℂ)‖ + α) (AH : ‖A - h‖ ≤ Rv) (qE : Rv / g ≤ en + α)
    (vM : ‖v‖ ≤ Mb) (R0 : 0 ≤ Rv) (en0 : 0 ≤ en) (α0 : 0 ≤ α) :
    ‖v - A / (G : ℂ)‖ ≤ (1 + 8 * u) * en + 24 * u * Mb + 3 * α := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  have gc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 gp.ne'
  have Gc : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Gp.ne'
  have ng : ‖(g : ℂ)‖ = g := by rw [Complex.norm_real, Real.norm_of_nonneg gp.le]
  set q := Rv / g with hq
  have q0 : 0 ≤ q := div_nonneg R0 gp.le
  have h2 : ‖h / (g : ℂ) - A / (g : ℂ)‖ ≤ q := by
    rw [← sub_div, norm_div, ng, norm_sub_rev]
    exact div_le_div_of_nonneg_right AH gp.le
  have h3 : ‖A / (g : ℂ) - A / (G : ℂ)‖ ≤ 71 / 10 * u * ‖A / (g : ℂ)‖ := by
    have e : A / (g : ℂ) - A / (G : ℂ) = (A / (g : ℂ)) * (((G - g) / G : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [e, norm_mul, Complex.norm_real, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos Gp, abs_sub_comm, div_le_iff₀ Gp]
    exact gn
  have h4 : ‖A / (g : ℂ)‖ ≤ ‖h / (g : ℂ)‖ + q := by
    have := norm_sub_norm_le (A / (g : ℂ)) (h / (g : ℂ))
    rw [norm_sub_rev] at this
    linarith
  set k := ‖h / (g : ℂ)‖ with hk
  have k0 : 0 ≤ k := norm_nonneg _
  have h5 : k ≤ Mb + 16 * u * k + α := by
    have := norm_sub_norm_le (h / (g : ℂ)) v
    rw [norm_sub_rev] at this
    linarith
  have Mb0 : 0 ≤ Mb := (norm_nonneg _).trans vM
  have h6 : k ≤ (1 + 17 * u) * (Mb + α) := by
    have s0 : 0 ≤ Mb + α := by linarith
    have a : (1 - 16 * u) * k ≤ Mb + α := by linarith
    have b : 1 ≤ (1 + 17 * u) * (1 - 16 * u) := by
      have := mul_le_mul_of_nonneg_left u1 u0
      linarith
    calc k ≤ (1 + 17 * u) * (1 - 16 * u) * k := le_mul_of_one_le_left k0 b
      _ = (1 + 17 * u) * ((1 - 16 * u) * k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by linarith)
  have t1 := norm_sub_le_norm_sub_add_norm_sub v (h / (g : ℂ)) (A / (G : ℂ))
  have t2 := norm_sub_le_norm_sub_add_norm_sub (h / (g : ℂ)) (A / (g : ℂ)) (A / (G : ℂ))
  have h3' := h3.trans (mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 71 / 10 * u from mul_nonneg (by norm_num) u0))
  have total : ‖v - A / (G : ℂ)‖ ≤ (1 + 71 / 10 * u) * q + 231 / 10 * u * k + α := by linarith
  refine total.trans ?_
  have a1 : (1 + 71 / 10 * u) * q ≤ (1 + 71 / 10 * u) * (en + α) := mul_le_mul_of_nonneg_left qE (by linarith)
  have a2 : 231 / 10 * u * k ≤ 231 / 10 * u * ((1 + 17 * u) * (Mb + α)) :=
    mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num) u0)
  have a3 : 231 / 10 * u * (1 + 17 * u) ≤ 24 * u := by
    have := mul_le_mul_of_nonneg_left u1 u0
    linarith
  have a4 := mul_le_mul_of_nonneg_right a3 (show 0 ≤ Mb + α by linarith)
  have a5 : (1 + 71 / 10 * u) * en ≤ (1 + 8 * u) * en := mul_le_mul_of_nonneg_right (by linarith) en0
  have a6 : 24 * u * α + (71 / 10 * u) * α ≤ α := by
    have := mul_le_mul_of_nonneg_right (show 24 * u + 71 / 10 * u ≤ 1 by linarith) α0
    linarith
  linarith

/-- The exact transform of the values of the polynomial at the nodes gives its coefficients. -/
private lemma transform_exact {N K : ℕ} (c : Fin N → Fin K → ℂ) (m : Fin N) (n : Fin K) :
    ∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) *
      (∑ a : Fin N, ∑ b : Fin K, c a b *
        (((Polynomial.Chebyshev.T ℝ ((a : ℕ) : ℤ)).eval (node N r) *
          (Polynomial.Chebyshev.T ℝ ((b : ℕ) : ℤ)).eval (node K s) : ℝ) : ℂ)) *
      (cosMatrixExact K n s : ℂ) = c m n := by
  have inner : ∀ r : Fin N, ∑ s : Fin K, (∑ a : Fin N, ∑ b : Fin K, c a b *
        (((Polynomial.Chebyshev.T ℝ ((a : ℕ) : ℤ)).eval (node N r) *
          (Polynomial.Chebyshev.T ℝ ((b : ℕ) : ℤ)).eval (node K s) : ℝ) : ℂ)) * (cosMatrixExact K n s : ℂ) =
      ∑ a : Fin N, c a n * (((Polynomial.Chebyshev.T ℝ ((a : ℕ) : ℤ)).eval (node N r) : ℝ) : ℂ) := by
    intro r
    have h := cosMatrix_interpolates K (fun b => ∑ a : Fin N, c a b *
      (((Polynomial.Chebyshev.T ℝ ((a : ℕ) : ℤ)).eval (node N r) : ℝ) : ℂ)) n
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by push_cast; ring
  have h := cosMatrix_interpolates N (fun a => c a n) m
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← inner r, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The exact transform does not more than double the largest entry. -/
private lemma transform_bound {N K : ℕ} (m : Fin N) (n : Fin K) (Z : Fin N → Fin K → ℂ) (B : ℝ) (B0 : 0 ≤ B)
    (hZ : ∀ r s, ‖Z r s‖ ≤ B) :
    ‖∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) * Z r s * (cosMatrixExact K n s : ℂ)‖ ≤ 2 * B := by
  have line : (∑ r : Fin N, |cosMatrixExact N m r|) * (∑ s : Fin K, |cosMatrixExact K n s|) ≤ 2 := by
    have h := mul_le_mul (cosMatrix_line_sum N m) (cosMatrix_line_sum K n)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt zero_le_two] at h
  have h : ‖∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) * Z r s * (cosMatrixExact K n s : ℂ)‖ ≤
      ∑ r : Fin N, ∑ s : Fin K, |cosMatrixExact N m r| * |cosMatrixExact K n s| * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun s _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left (hZ r s)
      (mul_nonneg (abs_nonneg (cosMatrixExact N m r)) (abs_nonneg (cosMatrixExact K n s)))
    linarith
  have e : ∑ r : Fin N, ∑ s : Fin K, |cosMatrixExact N m r| * |cosMatrixExact K n s| * B =
      ((∑ r : Fin N, |cosMatrixExact N m r|) * (∑ s : Fin K, |cosMatrixExact K n s|)) * B := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right line B0)

private lemma entry_near {k i j : ℕ} {Z : Float64Val} (h : mode_on_box.CosEntry k i j Z) :
    Z.IsFin ∧ |Z.val - cosMatrixExact k i j| ≤ 21 / 10 * u * |cosMatrixExact k i j| + 2 ^ (-280 : ℤ) := by
  refine ⟨h.1, ?_⟩
  have p : (0 : ℝ) ≤ 2 ^ (-280 : ℤ) := zpow_nonneg zero_le_two _
  by_cases z : cosMatrixExact k i j = 0
  · rw [z, sub_zero, abs_zero, mul_zero, zero_add]; exact h.2.1 z
  · exact (h.2.2 z).trans (le_add_of_nonneg_right p)

private lemma re_transform {N K : ℕ} (m : Fin N) (n : Fin K) (V : Fin N → Fin K → ℂ) :
    (∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) * V r s * (cosMatrixExact K n s : ℂ)).re =
      ∑ r : Fin N, ∑ s : Fin K, cosMatrixExact N m r * (V r s).re * cosMatrixExact K n s := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul]

private lemma im_transform {N K : ℕ} (m : Fin N) (n : Fin K) (V : Fin N → Fin K → ℂ) :
    (∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) * V r s * (cosMatrixExact K n s : ℂ)).im =
      ∑ r : Fin N, ∑ s : Fin K, cosMatrixExact N m r * (V r s).im * cosMatrixExact K n s := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.im_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [Complex.im_mul_ofReal, Complex.im_ofReal_mul]

/-- One computed coefficient, before the mask. -/
private lemma coefficient_spec (M : ArithModel) {N K : ℕ} (sizes : N + K ≤ 100)
    {At : Fin N → Fin N → Float64Val} {Ax : Fin K → Fin K → Float64Val}
    (matrix_t : ∀ (m r : Fin N), mode_on_box.CosEntry N m r (At m r))
    (matrix_x : ∀ (n s : Fin K), mode_on_box.CosEntry K n s (Ax n s))
    (m : Fin N) (n : Fin K) {V : Fin N → Fin K → ComplexF} {X : Fin N → Fin K → ℂ} {cmn : ℂ}
    (inter : ∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) * X r s * (cosMatrixExact K n s : ℂ) = cmn)
    {Mb D : ℝ} (Mb0 : 0 ≤ Mb) (D0 : 0 ≤ D) (Vb : ∀ r s, ‖(V r s).val‖ ≤ Mb) (VX : ∀ r s, ‖(V r s).val - X r s‖ ≤ D)
    {re im : Float64Val} (hre : re ∈ mode_on_box.einsum M (At m) (Ax n) fun r s => (V r s).1)
    (him : im ∈ mode_on_box.einsum M (At m) (Ax n) fun r s => (V r s).2) (rf : re.IsFin) (imf : im.IsFin) :
    ‖ComplexF.val (re, im) - cmn‖ ≤ 2 * D + 432 * u * Mb + 142 * etaMin ∧
    ‖ComplexF.val (re, im)‖ ≤ 2 * Mb + 432 * u * Mb + 142 * etaMin := by
  have part : ∀ (W' : Fin N → Fin K → Float64Val), (∀ r s, |(W' r s).val| ≤ Mb) →
      ∀ z ∈ mode_on_box.einsum M (At m) (Ax n) W', z.IsFin →
      |z.val - ∑ r : Fin N, ∑ s : Fin K, cosMatrixExact N m r * (W' r s).val * cosMatrixExact K n s| ≤
        216 * u * Mb + 71 * etaMin := fun W' hW z hz zf =>
    einsum_err M sizes (a := fun r : Fin N => cosMatrixExact N m r) (b := fun s : Fin K => cosMatrixExact K n s)
      (fun r => entry_near (matrix_t m r)) (fun s => entry_near (matrix_x n s)) (cosMatrix_line_sum N m)
      (cosMatrix_line_sum K n) Mb0 hW hz zf
  set P := ∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) * (V r s).val * (cosMatrixExact K n s : ℂ) with hP
  have h1 := part (fun r s => (V r s).1)
    (fun r s => (Complex.abs_re_le_norm (V r s).val).trans (Vb r s)) _ hre rf
  have h2 := part (fun r s => (V r s).2)
    (fun r s => (Complex.abs_im_le_norm (V r s).val).trans (Vb r s)) _ him imf
  have Pre : P.re = ∑ r : Fin N, ∑ s : Fin K, cosMatrixExact N m r * ((V r s).1).val * cosMatrixExact K n s :=
    re_transform m n fun r s => (V r s).val
  have Pim : P.im = ∑ r : Fin N, ∑ s : Fin K, cosMatrixExact N m r * ((V r s).2).val * cosMatrixExact K n s :=
    im_transform m n fun r s => (V r s).val
  rw [← Pre] at h1
  rw [← Pim] at h2
  have CP : ‖ComplexF.val (re, im) - P‖ ≤ 432 * u * Mb + 142 * etaMin := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    change |re.val - P.re| + |im.val - P.im| ≤ _
    linarith
  have Pc : ‖P - cmn‖ ≤ 2 * D := by
    have e : P - cmn = ∑ r : Fin N, ∑ s : Fin K, (cosMatrixExact N m r : ℂ) * ((V r s).val - X r s) *
        (cosMatrixExact K n s : ℂ) := by
      rw [← inter, hP, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    exact transform_bound m n _ D D0 VX
  have Pn : ‖P‖ ≤ 2 * Mb := transform_bound m n _ Mb Mb0 Vb
  constructor
  · have := norm_sub_le_norm_sub_add_norm_sub (ComplexF.val (re, im)) P cmn
    linarith
  · have := norm_sub_norm_le (ComplexF.val (re, im)) P
    linarith

/-- The numbers at the end: page, *The bound δ*, *Conclusion 1*, *Conclusion 3*. -/
private lemma final_bounds {en L de α : ℝ} (α0 : 0 < α) (en34 : (2 : ℝ) ^ (34 : ℕ) * α ≤ en) (L0 : 0 ≤ L)
    (d4 : 4 * en ≤ de) (d900 : 4 * en + 900 * u * L - α / 32 ≤ de) :
    (2 : ℝ) ^ (35 : ℕ) * α ≤ de ∧ 99 / 100 * (1 / 10 ^ 13) * L ≤ de ∧
    2 * ((1 + 8 * u) * en + 24 * u * ((1 + 6 * u) * (L + α)) + 3 * α) + 432 * u * ((1 + 6 * u) * (L + α)) +
      142 * (α / 16) ≤ 9 / 10 * de ∧
    2 * ((1 + 6 * u) * (L + α)) + 432 * u * ((1 + 6 * u) * (L + α)) + 142 * (α / 16) ≤
      201 / 100 * L + 64 * α ∧
    1 / 10 ^ 14 * (201 / 100 * L + 64 * α) ≤ de := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  have en0 : 0 ≤ en := le_trans (mul_nonneg (by positivity) α0.le) en34
  set Mb := (1 + 6 * u) * (L + α) with hMb
  have uL : 0 ≤ u * L := mul_nonneg u0 L0
  have uα : u * α ≤ 1 / 10 ^ 10 * α := mul_le_mul_of_nonneg_right u1 α0.le
  have uα0 : 0 ≤ u * α := mul_nonneg u0 α0.le
  have uen : u * en ≤ 1 / 10 ^ 10 * en := mul_le_mul_of_nonneg_right u1 en0
  have uMb' : 480 * (u * Mb) ≤ 481 * (u * L) + 481 * (u * α) := by
    have k : 480 * (1 + 6 * u) ≤ 481 := by linarith
    have h := mul_le_mul_of_nonneg_right k (add_nonneg uL uα0)
    have e : 480 * (u * Mb) = 480 * (1 + 6 * u) * (u * L + u * α) := by rw [hMb]; ring
    linarith
  have den : (2 : ℝ) ^ (35 : ℕ) * α ≤ de := by linarith
  have k9 : (99 : ℝ) / 100 * (1 / 10 ^ 13) ≤ 900 * u := by rw [u_eq]; norm_num
  have h9 := mul_le_mul_of_nonneg_right k9 L0
  have dL : 99 / 100 * (1 / 10 ^ 13) * L ≤ de := by linarith
  refine ⟨den, dL, ?_, ?_, ?_⟩
  · have e : 2 * ((1 + 8 * u) * en + 24 * u * Mb + 3 * α) + 432 * u * Mb + 142 * (α / 16) =
        2 * en + 16 * (u * en) + 480 * (u * Mb) + 6 * α + 142 * (α / 16) := by ring
    have k : 810 * u * L = 9 / 10 * (900 * u * L) := by ring
    rw [e]
    linarith
  · have k : (2 + 432 * u) * (1 + 6 * u) ≤ 201 / 100 := by
      have := mul_le_mul_of_nonneg_left u1 u0
      linarith
    have h := mul_le_mul_of_nonneg_right k (show 0 ≤ L + α by linarith)
    have e : 2 * Mb + 432 * u * Mb = (2 + 432 * u) * (1 + 6 * u) * (L + α) := by rw [hMb]; ring
    linarith
  · have k : (1 : ℝ) / 10 ^ 14 * (201 / 100) ≤ 900 * u := by rw [u_eq]; norm_num
    have h := mul_le_mul_of_nonneg_right k L0
    linarith

/-- `0 ≤ V`-bound from the computed modulus: page, *Transform*. -/
private lemma modulus_bound {v : ComplexF} {m : Float64Val} {L : ℝ} (hm : m ∈ mode_on_box.modulus (51 / 10 * u) v)
    (mf : m.IsFin) (le : m.val ≤ L) :
    v.IsFin ∧ ‖v.val‖ ≤ (1 + 6 * u) * (L + 2 ^ (-1070 : ℤ)) := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  obtain ⟨vf, ve⟩ := hm.2 mf
  refine ⟨vf, ?_⟩
  have h := (abs_le.1 ve).1
  have v0 := norm_nonneg v.val
  have α0 : (0 : ℝ) ≤ 2 ^ (-1070 : ℤ) := zpow_nonneg zero_le_two _
  set α := (2 : ℝ) ^ (-1070 : ℤ)
  have h1 : (1 - 51 / 10 * u) * ‖v.val‖ ≤ L + α := by linarith
  have k : 1 ≤ (1 + 6 * u) * (1 - 51 / 10 * u) := by
    have := mul_le_mul_of_nonneg_left u1 u0
    linarith
  calc ‖v.val‖ ≤ (1 + 6 * u) * (1 - 51 / 10 * u) * ‖v.val‖ := le_mul_of_one_le_left v0 k
    _ = (1 + 6 * u) * ((1 - 51 / 10 * u) * ‖v.val‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

/-- Page, *e is not too small*, the last two sentences: a node with `G ≤ 2^33` has `R/g ≥ 2^-1036`. -/
private lemma small_node {Rv g G : ℝ} (gp : 0 < g) (Gp : 0 < G) (gn : |g - G| ≤ 71 / 10 * u * G)
    (hG : G ≤ (2 : ℝ) ^ (33 : ℤ)) (Rlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ Rv) : (2 : ℝ) ^ (-1036 : ℤ) ≤ Rv / g := by
  have u1 : u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
  have gup : g ≤ (2 : ℝ) ^ (36 : ℤ) := by
    have h := (abs_le.1 gn).2
    have k : 71 / 10 * u * G ≤ 1 * G := mul_le_mul_of_nonneg_right (by linarith) Gp.le
    have e : (2 : ℝ) ^ (36 : ℤ) = 8 * 2 ^ (33 : ℤ) := by norm_num
    have p : (0 : ℝ) ≤ 2 ^ (33 : ℤ) := zpow_nonneg zero_le_two _
    linarith
  rw [le_div_iff₀ gp]
  have e : (2 : ℝ) ^ (-1036 : ℤ) * 2 ^ (36 : ℤ) = 2 ^ (-1000 : ℤ) := by
    rw [← zpow_add₀ two_ne_zero]; norm_num
  refine (mul_le_mul_of_nonneg_left gup (zpow_nonneg zero_le_two _)).trans ?_
  rw [e]
  exact Rlo

/-! #### The contract -/

/-- **Contract of the step** (page, `mode_on_box`, conclusions 1-4), one cell and one amplitude of `index`.

Hypotheses and who supplies them:
* `sizes`: test at line 268;
* `ball`, `floor`: `node_amplitudes.contract`, at the nodes of the cell; `A` is the exact amplitude there;
* `pre_t`, `pre_x`: `ChebyshevGrid.prefactor.contract`; `Gt r * Gx s` is the exact product of powers at the node;
* `matrix_t`, `matrix_x`: `chebyshev_transform.contract`;
* `poly`, `degrees`: `counted_degrees` (not in Lean): `A / G` is a polynomial with the coefficients `c`, of degrees at
  most `dt`, `dx`, here at the exact nodes. The degrees are below `N`, `K` by the test at line 325;
* `dx_lo`: `counted_degrees` (not in Lean): `n_x ≥ 0`;
* `zero`: page, *Conclusion 2*: `n_t < -1` is `n_t = -2` (`counted_degrees`), and then all coefficients of the scalars
  are 0 on the cell, so `H = 0` without error (kernel and `band_apply`, not in Lean);
* `small`: page, "*e is not too small*"; `mode_on_box.prefactor_small` below proves it at the first node from the data
  checks and `counted_degrees`.

If `δ` is finite: `largest` is finite; `δ ≥ 2^-1035` and `δ ≥ 0.99e-13 largest`; each finite `C` is within `0.9 δ` of
`c`, with `|C| ≤ 2.01 largest + 2^-1064` and `1e-14 |C| ≤ δ`; and `C = c = 0` beyond the degrees. -/
theorem mode_on_box.contract (M : ArithModel) {N K : ℕ} (sizes : N + K ≤ 100)
    {H : Fin N → Fin K → ComplexF} {R : Fin N → Fin K → Float64Val} {gt : Fin N → Float64Val}
    {gx : Fin K → Float64Val} {At : Fin N → Fin N → Float64Val} {Ax : Fin K → Fin K → Float64Val} {dt dx : ℤ}
    {A : Fin N → Fin K → ℂ} {Gt : Fin N → ℝ} {Gx : Fin K → ℝ} {c : Fin N → Fin K → ℂ}
    (ball : ∀ r s, (H r s).IsFin → (R r s).IsFin → ‖A r s - (H r s).val‖ ≤ (R r s).val)
    (floor : ∀ r s, NonNegOrInf (R r s) ∧ ((R r s).IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (R r s).val))
    (pre_t : ∀ r, mode_on_box.InRange (gt r) → 0 < Gt r ∧ 0 < (gt r).val ∧ |(gt r).val - Gt r| ≤ 301 / 100 * u * Gt r)
    (pre_x : ∀ s, mode_on_box.InRange (gx s) → 0 < Gx s ∧ 0 < (gx s).val ∧ |(gx s).val - Gx s| ≤ 301 / 100 * u * Gx s)
    (matrix_t : ∀ m r : Fin N, mode_on_box.CosEntry N m r (At m r))
    (matrix_x : ∀ n s : Fin K, mode_on_box.CosEntry K n s (Ax n s))
    (poly : ∀ r s, A r s = ((Gt r * Gx s : ℝ) : ℂ) * ∑ a : Fin N, ∑ b : Fin K, c a b *
      (((Polynomial.Chebyshev.T ℝ ((a : ℕ) : ℤ)).eval (node N r) *
        (Polynomial.Chebyshev.T ℝ ((b : ℕ) : ℤ)).eval (node K s) : ℝ) : ℂ))
    (degrees : ∀ (a : Fin N) (b : Fin K), c a b ≠ 0 → ((a : ℕ) : ℤ) ≤ dt ∧ ((b : ℕ) : ℤ) ≤ dx)
    (dx_lo : 0 ≤ dx)
    (zero : dt ≤ -2 → ∀ r s, (H r s).IsFin ∧ (H r s).val = 0)
    (small : ∃ r s, Gt r * Gx s ≤ (2 : ℝ) ^ (33 : ℤ))
    {out : (Fin N → Fin K → ComplexF) × Float64Val × Float64Val}
    (returned : out ∈ mode_on_box M H R gt gx At Ax dt dx) (fin : out.2.1.IsFin) :
    out.2.2.IsFin ∧ 0 ≤ out.2.2.val ∧ (2 : ℝ) ^ (-1035 : ℤ) ≤ out.2.1.val ∧
    99 / 100 * (1 / 10 ^ 13) * out.2.2.val ≤ out.2.1.val ∧
    (∀ m n, (out.1 m n).IsFin →
      ‖(out.1 m n).val - c m n‖ ≤ 9 / 10 * out.2.1.val ∧
      ‖(out.1 m n).val‖ ≤ 201 / 100 * out.2.2.val + 2 ^ (-1064 : ℤ) ∧
      1 / 10 ^ 14 * ‖(out.1 m n).val‖ ≤ out.2.1.val) ∧
    (∀ (m : Fin N) (n : Fin K), dt < ((m : ℕ) : ℤ) ∨ dx < ((n : ℕ) : ℤ) →
      (out.1 m n).IsFin ∧ (out.1 m n).val = 0 ∧ c m n = 0) := by
  classical
  rw [mode_on_box_def] at returned
  obtain ⟨_, tg, _, tx, V, hV, m1, hm1, re, hre, im, him, m2, hm2, largest, hl, emax, he, beyond, _, b, _, _, _,
    e⟩ := returned
  have eo := Prog.mem_pure.1 e
  subst eo
  dsimp only at fin ⊢
  have gf := fun r s => prefactor_product M (tg r) (tx s) (pre_t r (tg r)) (pre_x s (tx s))
  have gp : ∀ r s, 0 < (M.mul_rn (gt r) (gx s)).val := fun r s => lt_of_lt_of_le (zpow_pos two_pos _) (gf r s).2.1
  have Es := fun r s => E_spec M (floor r s).1 (gf r s).1 (gp r s) (hm1 r s).1
  have Enn := fun r s => (Es r s).1
  obtain ⟨efin, Lfin, d4, d900⟩ := delta_spec M (emax := emax) (largest := largest)
    (fun f => (amax_spec he f Enn).2) (fun f => (amax_spec hl f fun r s => (hm2 r s).1).2) fin
  have mm := amax_spec hl Lfin fun r s => (hm2 r s).1
  have em := amax_spec he efin Enn
  set de := M.mul_rn (M.add_rn (M.mul_rn (lit M 4) emax) (M.mul_rn (lit M (1 / 10 ^ 13)) largest))
    (M.add_rn float64One (lit M (1 / 10 ^ 12))) with hde
  set L := largest.val with hLdef
  have L0 : 0 ≤ L := mm.2
  set en := emax.val with hen
  have en0 : 0 ≤ en := em.2
  set α : ℝ := (2 : ℝ) ^ (-1070 : ℤ) with hα
  have α0 : 0 < α := zpow_pos two_pos _
  have etaα : etaMin = α / 16 := by
    have h : α = 16 * etaMin := by
      rw [hα, etaMin, show (-1070 : ℤ) = 4 + -1074 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    linarith
  set Mb : ℝ := (1 + 6 * u) * (L + α) with hMb
  have Mb0 : 0 ≤ Mb := mul_nonneg (by linarith [u_nonneg]) (by linarith)
  have Vb : ∀ r s, (V r s).IsFin ∧ ‖(V r s).val‖ ≤ Mb := fun r s =>
    modulus_bound (hm2 r s) (mm.1 r s).1 (mm.1 r s).2
  have quot := fun r s => hV r s (gf r s).1 (gf r s).2.1 (gf r s).2.2.1
  have node_E : ∀ r s, (R r s).IsFin ∧
      (R r s).val / (M.mul_rn (gt r) (gx s)).val ≤ en + 2 * etaMin ∧
      ((2 : ℝ) ^ (-1036 : ℤ) ≤ (R r s).val / (M.mul_rn (gt r) (gx s)).val → (2 : ℝ) ^ (-1036 : ℤ) ≤ en) := by
    intro r s
    obtain ⟨Ef, Ele⟩ := em.1 r s
    obtain ⟨Rf, a, big⟩ := (Es r s).2 Ef
    exact ⟨Rf, a.trans (add_le_add Ele le_rfl), fun h => (big h).trans Ele⟩
  have en34 : (2 : ℝ) ^ (34 : ℕ) * α ≤ en := by
    have e36 : (2 : ℝ) ^ (-1036 : ℤ) = 2 ^ (34 : ℕ) * α := by
      rw [hα, show (-1036 : ℤ) = 34 + -1070 by norm_num, zpow_add₀ two_ne_zero]; norm_num
    obtain ⟨r, s, hG⟩ := small
    rw [← e36]
    refine (node_E r s).2.2 ?_
    obtain ⟨-, -, -, Gp, gn⟩ := gf r s
    exact small_node (gp r s) Gp gn hG ((floor r s).2 (node_E r s).1)
  have d900' : 4 * en + 900 * u * L - α / 32 ≤ de.val := by
    have e : α / 32 = etaMin / 2 := by rw [etaα]; ring
    rw [e]; exact d900
  obtain ⟨den, dL, err1, size1, size2⟩ := final_bounds α0 en34 L0 d4 d900'
  rw [← hMb] at err1 size1
  rw [← etaα] at err1 size1
  have e35 : (2 : ℝ) ^ (-1035 : ℤ) = 2 ^ (35 : ℕ) * α := by
    rw [hα, show (-1035 : ℤ) = 35 + -1070 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have e64 : (2 : ℝ) ^ (-1064 : ℤ) = 64 * α := by
    rw [hα, show (-1064 : ℤ) = 6 + -1070 by norm_num, zpow_add₀ two_ne_zero]; norm_num
  have den' : (2 : ℝ) ^ (-1035 : ℤ) ≤ de.val := by rw [e35]; exact den
  have de0 : 0 ≤ de.val := le_trans (zpow_nonneg zero_le_two _) den'
  set D : ℝ := (1 + 8 * u) * en + 24 * u * Mb + 3 * α with hD
  have D0 : 0 ≤ D :=
    add_nonneg (add_nonneg (mul_nonneg (by linarith [u_nonneg]) en0)
      (mul_nonneg (mul_nonneg (by norm_num) u_nonneg) Mb0)) (by linarith)
  set X := fun (r : Fin N) (s : Fin K) => ∑ a : Fin N, ∑ b : Fin K, c a b *
      (((Polynomial.Chebyshev.T ℝ ((a : ℕ) : ℤ)).eval (node N r) *
        (Polynomial.Chebyshev.T ℝ ((b : ℕ) : ℤ)).eval (node K s) : ℝ) : ℂ) with hX
  have VX : ∀ r s, ‖(V r s).val - X r s‖ ≤ D := by
    intro r s
    obtain ⟨vf, vM⟩ := Vb r s
    obtain ⟨Hf, qe⟩ := (quot r s).1 vf
    obtain ⟨Rf, qE, -⟩ := node_E r s
    obtain ⟨-, -, -, Gp, gn⟩ := gf r s
    have XA : X r s = A r s / ((Gt r * Gx s : ℝ) : ℂ) := by
      rw [poly r s, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 Gp.ne')]
    rw [XA]
    refine node_error (gp r s) Gp gn qe (ball r s Hf Rf) (qE.trans ?_) vM ((floor r s).1.2 Rf) en0 α0.le
    rw [etaα]; linarith
  have coef : ∀ (m : Fin N) (n : Fin K), (re m n).IsFin → (im m n).IsFin →
      ‖ComplexF.val (re m n, im m n) - c m n‖ ≤ 9 / 10 * de.val ∧
      ‖ComplexF.val (re m n, im m n)‖ ≤ 201 / 100 * L + 64 * α := by
    intro m n rf imf
    obtain ⟨a, b⟩ := coefficient_spec M sizes matrix_t matrix_x m n (X := X) (transform_exact c m n) Mb0 D0
      (fun r s => (Vb r s).2) VX (hre m n) (him m n) rf imf
    exact ⟨a.trans err1, b.trans size1⟩
  have c_out : ∀ (m : Fin N) (n : Fin K), ¬ (((m : ℕ) : ℤ) ≤ dt ∧ ((n : ℕ) : ℤ) ≤ dx) → c m n = 0 :=
    fun m n h => not_not.1 fun hc => h (degrees m n hc)
  have zc : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl
  refine ⟨Lfin, L0, den', dL, fun m n cf => ?_, fun m n out => ?_⟩
  · have key : ‖ComplexF.val (if mode_on_box.Inside N K dt dx m n then (re m n, im m n)
          else (float64Zero, float64Zero)) - c m n‖ ≤ 9 / 10 * de.val ∧
        ‖ComplexF.val (if mode_on_box.Inside N K dt dx m n then (re m n, im m n)
          else (float64Zero, float64Zero))‖ ≤ 201 / 100 * L + 64 * α := by
      split_ifs at cf ⊢ with inside
      · exact coef m n cf.1 cf.2
      · have c0 : c m n = 0 := c_out m n fun h => by
          have hm : (0 : ℤ) ≤ ((m : ℕ) : ℤ) := Int.natCast_nonneg _
          have hn : (0 : ℤ) ≤ ((n : ℕ) : ℤ) := Int.natCast_nonneg _
          have h1 := h.1
          have h2 := h.2
          exact inside ⟨Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
        rw [zc, c0, sub_zero, norm_zero]
        exact ⟨by linarith, by linarith⟩
    refine ⟨key.1, by rw [e64]; exact key.2, ?_⟩
    exact (mul_le_mul_of_nonneg_left key.2 (by positivity)).trans size2
  · have c0 : c m n = 0 := c_out m n fun h => by omega
    split_ifs with inside
    · have h2 : dt ≤ -2 := by
        obtain ⟨h1, h2⟩ := inside
        unfold mode_on_box.Sliced at h1 h2
        omega
      have Vz : ∀ r s, ((V r s).1.IsFin ∧ (V r s).1.val = 0) ∧ ((V r s).2.IsFin ∧ (V r s).2.val = 0) := by
        intro r s
        obtain ⟨Hf, Hz⟩ := zero h2 r s
        obtain ⟨vf, vz⟩ := (quot r s).2 Hf Hz
        exact ⟨⟨vf.1, congrArg Complex.re vz⟩, ⟨vf.2, congrArg Complex.im vz⟩⟩
      have r0 := einsum_zero M (fun r => (matrix_t m r).1) (fun s => (matrix_x n s).1) (fun r s => (Vz r s).1) (hre m n)
      have i0 := einsum_zero M (fun r => (matrix_t m r).1) (fun s => (matrix_x n s).1) (fun r s => (Vz r s).2) (him m n)
      exact ⟨⟨r0.1, i0.1⟩, Complex.ext r0.2 i0.2, c0⟩
    · exact ⟨⟨trivial, trivial⟩, zc, c0⟩

/-! #### *e is not too small*, and the assumptions can be met -/

/-- Page, *e is not too small*: at the first node of the cell in `t` and in `x` the product of powers is at most `2^33`.
This supplies `small` of `mode_on_box.contract` with `Gt r = t^p_t (1−t)^p_s d^(−p_d)` and `Gx s = q^p_q`, the factors of
`prefactor` at the nodes of the cell `[t0,t1] × [x0,x1]`.

Hypotheses and who supplies them: `breaks`, `t0hi`, `xw`, `scales`: the data checks `defect/ranges.py:57, 60, 75`
(lines 298-303 for this field); `t01`, `t1hi`, `x00`, `x1hi`: the mesh lies in `[0,1]` in both variables; the bounds of
the exponents, and `origin`: `counted_degrees`; `nN`, `nK`: at least 11 nodes (test at line 268 and its callers). -/
theorem mode_on_box.prefactor_small {N K : ℕ} (nN : 11 ≤ N) (nK : 11 ≤ K) {t0 t1 x0 x1 L0 rc pt ps pd pq : ℝ}
    (breaks : t0 = 0 ∨ 1 / 1000 ≤ t0) (t01 : t0 < t1) (t0hi : t0 ≤ 1 - 1 / 10 ^ 5) (t1hi : t1 ≤ 1)
    (x00 : 0 ≤ x0) (xw : 4 / 10 ^ 4 ≤ x1 - x0) (x1hi : x1 ≤ 1) (scales : 10 ≤ L0 ∧ 10 ≤ rc)
    (hpt : -2 ≤ pt) (origin : t0 = 0 → 0 ≤ pt) (hps : -1 ≤ ps) (hpd : 0 ≤ pd) (hpq : -1 ≤ pq) :
    let t := (t0 + t1) / 2 + (t1 - t0) / 2 * node N ⟨0, by omega⟩
    let x := (x0 + x1) / 2 + (x1 - x0) / 2 * node K ⟨0, by omega⟩
    (t ^ pt * (1 - t) ^ ps * (L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2) ^ (-pd)) * (1 - x ^ 2) ^ pq ≤
      (2 : ℝ) ^ (33 : ℤ) := by
  intro t x
  have first : ∀ n : ℕ, 11 ≤ n → ∀ h : 0 < n, ∀ a b : ℝ, ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 51 / 10000 ∧
      (a + b) / 2 + (b - a) / 2 * node n ⟨0, h⟩ = a + τ * (b - a) := by
    intro n hn h a b
    have nr : (11 : ℝ) ≤ n := by exact_mod_cast hn
    set y := Real.pi / (2 * n) with hy
    have y0 : 0 ≤ y := by rw [hy]; positivity
    have y1 : y ≤ 3.1416 / 22 := by
      rw [hy]; exact div_le_div₀ (by norm_num) Real.pi_lt_d4.le (by norm_num) (by linarith)
    have e : node n ⟨0, h⟩ = -Real.cos y := by
      unfold node
      rw [hy]; simp
    refine ⟨(1 - Real.cos y) / 2, ?_, ?_, ?_⟩
    · linarith [Real.cos_le_one y]
    · have c := Real.one_sub_sq_div_two_le_cos (x := y)
      have sq : y ^ 2 ≤ (3.1416 / 22) ^ 2 := pow_le_pow_left₀ y0 y1 2
      norm_num at sq
      linarith
    · rw [e]; ring
  obtain ⟨σ, σ0, σ1, te⟩ := first N nN (by omega) t0 t1
  obtain ⟨τ, τ0, τ1, xe⟩ := first K nK (by omega) x0 x1
  have tv : t = t0 + σ * (t1 - t0) := te
  have xv : x = x0 + τ * (x1 - x0) := xe
  have w0 : 0 < t1 - t0 := by linarith
  have tlo : t0 ≤ t := by rw [tv]; linarith [mul_nonneg σ0 w0.le]
  have t00 : 0 ≤ t0 := by rcases breaks with h | h <;> linarith
  have ct : 99 / 10 ^ 7 ≤ 1 - t := by
    have h1 := mul_le_mul_of_nonneg_left (show t1 - t0 ≤ 1 - t0 by linarith) σ0
    have h2 := mul_le_mul_of_nonneg_right σ1 (show 0 ≤ 1 - t0 by linarith)
    rw [tv]; norm_num at t0hi ⊢; linarith
  have c0 : 0 < 1 - t := lt_of_lt_of_le (by norm_num) ct
  have t1' : t ≤ 1 := by linarith
  have ti : (1 - t) ^ ps ≤ (1 - t)⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_ge c0 (by linarith : 1 - t ≤ 1) hps
    rwa [Real.rpow_neg_one] at h
  have ci : (1 - t)⁻¹ ≤ 102000 := by
    have h := inv_anti₀ (by norm_num) ct
    exact h.trans (by norm_num)
  have ps0 : 0 ≤ (1 - t) ^ ps := Real.rpow_nonneg c0.le _
  have pt0 : 0 ≤ t ^ pt := Real.rpow_nonneg (t00.trans tlo) _
  have tpart : t ^ pt * (1 - t) ^ ps ≤ 2000000 := by
    rcases breaks with h | h
    · have a : t ^ pt ≤ 1 := Real.rpow_le_one (t00.trans tlo) t1' (origin h)
      have := mul_le_mul a (ti.trans ci) ps0 zero_le_one
      linarith
    · have tp : 0 < t := lt_of_lt_of_le (by norm_num) (h.trans tlo)
      have a : t ^ pt ≤ (t ^ 2)⁻¹ := by
        have k := Real.rpow_le_rpow_of_exponent_ge tp t1' hpt
        rwa [Real.rpow_neg tp.le, Real.rpow_two] at k
      have b := mul_le_mul a ti ps0 (by positivity)
      refine b.trans ?_
      rcases le_total t (1 / 2) with half | half
      · have i1 : (t ^ 2)⁻¹ ≤ 1000000 := by
          have k := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) (h.trans tlo) 2)
          exact k.trans (by norm_num)
        have i2 : (1 - t)⁻¹ ≤ 2 := by
          have k := inv_anti₀ (by norm_num) (show (1 : ℝ) / 2 ≤ 1 - t by linarith)
          exact k.trans (by norm_num)
        have := mul_le_mul i1 i2 (inv_nonneg.2 c0.le) (by norm_num)
        linarith
      · have i1 : (t ^ 2)⁻¹ ≤ 4 := by
          have k := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) half 2)
          exact k.trans (by norm_num)
        have := mul_le_mul i1 ci (inv_nonneg.2 c0.le) (by norm_num)
        linarith
  have dpart : (L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2) ^ (-pd) ≤ 1 := by
    have d : (1 : ℝ) ≤ L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2 := by
      have a : 100 ≤ L0 ^ 2 := by nlinarith only [scales.1]
      have b : 100 ≤ rc ^ 2 := by nlinarith only [scales.2]
      have h1 := mul_le_mul_of_nonneg_right a (sq_nonneg t)
      have h2 := mul_le_mul_of_nonneg_right b (sq_nonneg (1 - t))
      nlinarith only [h1, h2, sq_nonneg (2 * t - 1)]
    exact Real.rpow_le_one_of_one_le_of_nonpos d (neg_nonpos.2 hpd)
  have d0 : 0 ≤ (L0 ^ 2 * t ^ 2 + rc ^ 2 * (1 - t) ^ 2) ^ (-pd) := Real.rpow_nonneg (by positivity) _
  -- `x`
  have w1 : x1 - x0 ≤ 1 := by linarith
  have w2 : 0 ≤ x1 - x0 := le_trans (by norm_num) xw
  have xlo : 0 ≤ x := by rw [xv]; linarith [mul_nonneg τ0 w2]
  have cx : 39 / 10 ^ 5 ≤ 1 - x := by
    have h := mul_le_mul_of_nonneg_right τ1 w2
    rw [xv]; norm_num at xw ⊢; linarith
  have x1' : x ≤ 1 := by linarith [show (0 : ℝ) < 39 / 10 ^ 5 by norm_num]
  have qlo : 39 / 10 ^ 5 ≤ 1 - x ^ 2 := by
    have h := mul_nonneg xlo (sub_nonneg.2 x1')
    have e : 1 - x ^ 2 = (1 - x) + x * (1 - x) := by ring
    rw [e]
    exact le_add_of_le_of_nonneg cx h
  have q0 : 0 < 1 - x ^ 2 := lt_of_lt_of_le (by norm_num) qlo
  have qpart : (1 - x ^ 2) ^ pq ≤ 2600 := by
    have h := Real.rpow_le_rpow_of_exponent_ge q0 (by linarith [sq_nonneg x] : 1 - x ^ 2 ≤ 1) hpq
    rw [Real.rpow_neg_one] at h
    exact h.trans ((inv_anti₀ (by norm_num) qlo).trans (by norm_num))
  have all := mul_le_mul (mul_le_mul tpart dpart d0 (by norm_num)) qpart (Real.rpow_nonneg q0.le _) (by norm_num)
  exact all.trans (by norm_num)

/-- The assumptions of `prefactor_small` can be met: the first cell. -/
example : ∃ t0 t1 x0 x1 : ℝ, t0 = 0 ∧ t0 < t1 ∧ t1 ≤ 1 ∧ 0 ≤ x0 ∧ 4 / 10 ^ 4 ≤ x1 - x0 ∧ x1 ≤ 1 :=
  ⟨0, 1 / 2, 0, 1 / 2, rfl, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num⟩

/-- `mode_on_box.contract` applies to a case: there is a result whose `δ` is finite, and all assumptions hold: one node
in each variable, `H = 0`, `R = 2^-1000`, the prefactors 1 and the matrices `(1)`. -/
example (M : ArithModel) : ∃ out, out ∈ mode_on_box M (N := 1) (K := 1) (fun _ _ => (float64Zero, float64Zero))
    (fun _ _ => .finite ((2 : ℝ) ^ (-1000 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))) (fun _ => float64One) (fun _ => float64One)
    (fun _ _ => float64One) (fun _ _ => float64One) 0 0 ∧ out.2.1.IsFin ∧ (2 : ℝ) ^ (-1035 : ℤ) ≤ out.2.1.val ∧
    out.2.2.IsFin := by
  have small : ∀ x : ℝ, |x| ≤ 64 → |M.rn x| ≤ 64 ∧ |M.rn x| ≤ omegaMax := by
    intro x hx
    have f : IsFloat64Unbounded (64 : ℝ) := by
      have h := isFloat64Unbounded_zpow (e := 6) (by norm_num)
      norm_num at h
      exact h
    have a := abs_rn_le_of_abs_le M f hx
    refine ⟨a, a.trans (le_trans ?_ (le_omegaMax_of_le_two_zpow (x := (2 : ℝ) ^ (6 : ℤ))
      (zpow_le_zpow_right₀ one_le_two (by norm_num))))⟩
    norm_num
  have mulf : ∀ a b : Float64Val, a.IsFin → b.IsFin → |a.val| ≤ 8 → |b.val| ≤ 8 →
      (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) ∧ |(M.mul_rn a b).val| ≤ 64 := by
    intro a b ha hb a8 b8
    have p : |a.val * b.val| ≤ 64 := by
      rw [abs_mul]; exact (mul_le_mul a8 b8 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have f : (M.mul_rn a b).IsFin := (mul_rn_isFin_iff M).2 ⟨ha, hb, (small _ p).2⟩
    exact ⟨f, mul_rn_val M f, mul_rn_val M f ▸ (small _ p).1⟩
  have o1 : |float64One.val| ≤ 8 := by rw [val_float64One]; norm_num
  have z1 : |float64Zero.val| ≤ 8 := by rw [val_float64Zero]; norm_num
  have g1 : M.mul_rn float64One float64One = float64One := by
    obtain ⟨f, v, -⟩ := mulf float64One float64One trivial trivial o1 o1
    refine eq_of_isFin_val f trivial ?_
    rw [v, val_float64One, mul_one, rn_one]
  set R : Float64Val := .finite ((2 : ℝ) ^ (-1000 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num)) with hR
  have Rv : R.val = (2 : ℝ) ^ (-1000 : ℤ) := rfl
  have Rf : R.IsFin := trivial
  have R1 : R.val ≤ 1 := by rw [Rv]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  have R0 : 0 ≤ R.val := by rw [Rv]; exact zpow_nonneg zero_le_two _
  have dR : M.div_rn R float64One = R := by
    have one0 : float64One.val ≠ 0 := by rw [val_float64One]; exact one_ne_zero
    rw [div_rn_finite M Rf isFin_float64One one0, val_float64One, div_one]
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin Rf
    have ev : R.val = v := by rw [e]; rfl
    rw [ev, e]
    exact roundRNVal_eq_self M hv
  obtain ⟨c1f, c1lo, c1hi⟩ := one_plus_dec M (t := 1 / 10 ^ 15) le_rfl (by norm_num)
  obtain ⟨c3f, c3lo, c3hi⟩ := one_plus_dec M (t := 1 / 10 ^ 12) (by norm_num) (by norm_num)
  obtain ⟨c5f, c5lo, c5hi⟩ := one_plus_dec M (t := 1 / 10 ^ 9) (by norm_num) (by norm_num)
  have nn : ∀ x : ℝ, 0 ≤ x → 1 + 8 * u ≤ x → x ≤ 2 → |x| ≤ 8 := fun x a _ b => by rw [abs_of_nonneg a]; linarith
  have u0 := u_nonneg
  have c1a := nn _ (by linarith) c1lo c1hi
  have c3a := nn _ (by linarith) c3lo c3hi
  have c5a := nn _ (by linarith) c5lo c5hi
  have tiny : ∀ t : ℝ, 0 ≤ t → t ≤ 4 → (lit M t).IsFin ∧ |(lit M t).val| ≤ 8 ∧ 0 ≤ (lit M t).val := by
    intro t t0 t4
    have om : t ≤ omegaMax := by
      refine t4.trans (le_trans ?_ (le_omegaMax_of_le_two_zpow (x := (2 : ℝ) ^ (2 : ℤ))
        (zpow_le_zpow_right₀ one_le_two (by norm_num))))
      norm_num
    obtain ⟨a, b⟩ := lit_val M (x := t) (by rwa [abs_of_nonneg t0])
    have v0 : 0 ≤ (lit M t).val := b ▸ rn_nonneg M t0
    have f : IsFloat64Unbounded (8 : ℝ) := by
      have h := isFloat64Unbounded_zpow (e := 3) (by norm_num)
      norm_num at h
      exact h
    refine ⟨a, ?_, v0⟩
    rw [abs_of_nonneg v0, b]
    exact rn_le_of_le M f (by linarith)
  obtain ⟨c2f, c2a, c20⟩ := tiny (1 / 10 ^ 15) (by positivity) (by norm_num)
  obtain ⟨c4f, c4a, c40⟩ := tiny (1 / 10 ^ 13) (by positivity) (by norm_num)
  obtain ⟨l4f, l4a, l40⟩ := tiny 4 (by norm_num) le_rfl
  have Ra : |R.val| ≤ 8 := by rw [abs_of_nonneg R0]; linarith
  obtain ⟨zf, zv, za⟩ := mulf R _ Rf c1f Ra c1a
  set z := M.mul_rn R (M.add_rn float64One (lit M (1 / 10 ^ 15))) with hz
  have w0 : M.mul_rn float64Zero (lit M (1 / 10 ^ 15)) = float64Zero := mul_rn_zero_left M c2f
  have z0 : 0 ≤ z.val := zv ▸ rn_nonneg M (mul_nonneg R0 (by linarith))
  have R2 : z.val ≤ 2 := by
    have two : IsFloat64Unbounded (2 : ℝ) := by
      have h := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at h
    rw [zv]
    exact rn_le_of_le M two ((mul_le_mul R1 c1hi (by linarith) zero_le_one).trans (by norm_num))
  have Ev : M.add_rn z float64Zero = z := by
    have f : (M.add_rn z float64Zero).IsFin := by
      refine (add_rn_isFin_iff M).2 ⟨zf, trivial, (small _ ?_).2⟩
      rw [val_float64Zero, add_zero, abs_of_nonneg z0]; linarith
    refine eq_of_isFin_val f zf ?_
    rw [add_rn_val M f, val_float64Zero, add_zero, rn_of_unbounded M (isFloat64Unbounded_val zf)]
  have za8 : |z.val| ≤ 8 := by rw [abs_of_nonneg z0]; linarith
  obtain ⟨ff, fv, -⟩ := mulf _ z l4f zf l4a za8
  set f := M.mul_rn (lit M 4) z with hf
  have f0 : 0 ≤ f.val := fv ▸ rn_nonneg M (mul_nonneg l40 z0)
  have f8 : f.val ≤ 8 := by
    have e : IsFloat64Unbounded (8 : ℝ) := by
      have h := isFloat64Unbounded_zpow (e := 3) (by norm_num)
      norm_num at h
      exact h
    have four : (lit M 4).val = 4 := by
      have h4 : IsFloat64 (4 : ℝ) := by
        have h := isFloat64_zpow (e := 2) (by norm_num) (by norm_num)
        norm_num at h
        exact h
      exact (lit_val M (x := 4) h4.2).2.trans (rn_of_isFloat64 M h4)
    rw [fv, four]
    exact rn_le_of_le M e (by linarith)
  have p0 : M.mul_rn (lit M (1 / 10 ^ 13)) float64Zero = float64Zero := mul_rn_zero_right M c4f
  have se : M.add_rn f float64Zero = f := by
    have g : (M.add_rn f float64Zero).IsFin := by
      refine (add_rn_isFin_iff M).2 ⟨ff, trivial, (small _ ?_).2⟩
      rw [val_float64Zero, add_zero, abs_of_nonneg f0]; linarith
    refine eq_of_isFin_val g ff ?_
    rw [add_rn_val M g, val_float64Zero, add_zero, rn_of_unbounded M (isFloat64Unbounded_val ff)]
  have fa : |f.val| ≤ 8 := by rw [abs_of_nonneg f0]; exact f8
  obtain ⟨df, dv, -⟩ := mulf f _ ff c3f fa c3a
  set de := M.mul_rn f (M.add_rn float64One (lit M (1 / 10 ^ 12))) with hde
  have de0 : 0 ≤ de.val := dv ▸ rn_nonneg M (mul_nonneg f0 (by linarith))
  have de64 : de.val ≤ 64 := by
    have e : |f.val * (M.add_rn float64One (lit M (1 / 10 ^ 12))).val| ≤ 64 := by
      rw [abs_mul]; exact (mul_le_mul fa c3a (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [dv]
    exact (le_abs_self _).trans (small _ e).1
  have thr : (M.mul_rn de (M.add_rn float64One (lit M (1 / 10 ^ 9)))).IsFin ∧
      0 ≤ (M.mul_rn de (M.add_rn float64One (lit M (1 / 10 ^ 9)))).val := by
    have p : |de.val * (M.add_rn float64One (lit M (1 / 10 ^ 9))).val| ≤ 64 * 2 := by
      rw [abs_mul, abs_of_nonneg de0, abs_of_nonneg (show (0 : ℝ) ≤ _ by linarith [c5lo])]
      exact mul_le_mul de64 c5hi (by linarith) (by norm_num)
    have g : (M.mul_rn de (M.add_rn float64One (lit M (1 / 10 ^ 9)))).IsFin := by
      refine (mul_rn_isFin_iff M).2 ⟨df, c5f, abs_rn_le_omegaMax M (p.trans ?_)⟩
      refine le_trans ?_ (le_omegaMax_of_le_two_zpow (x := (2 : ℝ) ^ (7 : ℤ))
        (zpow_le_zpow_right₀ one_le_two (by norm_num)))
      norm_num
    exact ⟨g, mul_rn_val M g ▸ rn_nonneg M (mul_nonneg de0 (by linarith))⟩
  -- the result
  have zmod : ∀ e : ℝ, 0 ≤ e → float64Zero ∈ mode_on_box.modulus e (float64Zero, float64Zero) := by
    intro e e0
    refine ⟨nonNegOrInf_zero, fun _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩
    have z : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl
    rw [z, norm_zero, val_float64Zero, mul_zero, zero_add, sub_zero, abs_zero]
    exact zpow_nonneg zero_le_two _
  have one_sum : ∀ x y : Float64Val, x.IsFin → y.IsFin → x.val * y.val = 0 →
      float64Zero ∈ mode_on_box.sum_of_products M (fun _ : Fin 1 => x) (fun _ => y) := by
    intro x y hx hy h
    exact Prog.mem_any.2 (CheckedSigned.of_zero fun _ => ⟨hx, hy, h⟩).checked
  have max1 : ∀ x : Float64Val, x.IsFin → x ∈ mode_on_box.amax (N := 1) (K := 1) (fun _ _ => x) := by
    intro x hx
    refine ⟨⟨⟨0, by norm_num⟩, rfl⟩, Or.inr fun _ => ?_⟩
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hx
    exact le_refl v
  have range : mode_on_box.InRange float64One := by
    refine ⟨trivial, ?_, ?_⟩
    · rw [val_float64One, abs_one]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    · rw [val_float64One, abs_one]; exact one_le_zpow₀ one_le_two (by norm_num)
  have zein : float64Zero ∈ mode_on_box.einsum M (fun _ : Fin 1 => float64One) (fun _ : Fin 1 => float64One)
      (fun _ _ => float64Zero) := by
    refine Or.inl ⟨fun _ => float64Zero, fun _ => ?_, ?_⟩
    · exact one_sum _ _ trivial trivial (by rw [val_float64Zero, mul_zero])
    · exact one_sum _ _ trivial trivial (by rw [val_float64Zero, zero_mul])
  have E1 : M.add_rn (M.mul_rn (M.div_rn R (M.mul_rn float64One float64One))
      (M.add_rn float64One (lit M (1 / 10 ^ 15)))) (M.mul_rn float64Zero (lit M (1 / 10 ^ 15))) = z := by
    rw [g1, dR, w0, ← hz, Ev]
  have D1 : M.mul_rn (M.add_rn (M.mul_rn (lit M 4) z) (M.mul_rn (lit M (1 / 10 ^ 13)) float64Zero))
      (M.add_rn float64One (lit M (1 / 10 ^ 12))) = de := by
    rw [p0, ← hf, se]
  have low : (2 : ℝ) ^ (-1035 : ℤ) ≤ de.val := by
    have zR : R.val ≤ z.val := by
      rw [zv]
      exact le_rn_of_le M (isFloat64Unbounded_val Rf) (le_mul_of_one_le_right R0 (by linarith))
    have Rz : (2 : ℝ) ^ (-1000 : ℤ) ≤ z.val := Rv ▸ zR
    have zf4 : z.val ≤ f.val := by
      have four : (1 : ℝ) ≤ (lit M 4).val := by
        have h4 : IsFloat64 (4 : ℝ) := by
          have h := isFloat64_zpow (e := 2) (by norm_num) (by norm_num)
          norm_num at h
          exact h
        rw [(lit_val M (x := 4) h4.2).2, rn_of_isFloat64 M h4]; norm_num
      rw [fv]
      exact le_rn_of_le M (isFloat64Unbounded_val zf) (le_mul_of_one_le_left z0 four)
    have fd : f.val ≤ de.val := by
      rw [dv]
      exact le_rn_of_le M (isFloat64Unbounded_val ff) (le_mul_of_one_le_right f0 (by linarith))
    exact (zpow_le_zpow_right₀ one_le_two (show (-1035 : ℤ) ≤ -1000 by norm_num)).trans (Rz.trans (zf4.trans fd))
  have ret : ((fun (_ _ : Fin 1) => (float64Zero, float64Zero)), de, float64Zero) ∈ mode_on_box M (N := 1) (K := 1)
      (fun _ _ => (float64Zero, float64Zero))
      (fun _ _ => .finite ((2 : ℝ) ^ (-1000 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num)))
      (fun _ => float64One) (fun _ => float64One) (fun _ _ => float64One) (fun _ _ => float64One) 0 0 := by
    rw [mode_on_box_def]
    refine ⟨(), fun _ => range, (), fun _ => range, fun _ _ => (float64Zero, float64Zero), fun _ _ => ?_,
      fun _ _ => float64Zero, fun _ _ => zmod _ (by positivity), fun _ _ => float64Zero, fun _ _ => zein,
      fun _ _ => float64Zero, fun _ _ => zein, fun _ _ => float64Zero, fun _ _ => zmod _ (by positivity),
      float64Zero, max1 _ trivial, z, ?_, fun _ _ => float64Zero, fun _ _ => ?_, float64Zero, max1 _ trivial, (), ?_, ?_⟩
    · intro _ _ _
      refine ⟨fun _ => ⟨⟨trivial, trivial⟩, ?_⟩, fun _ _ => ⟨⟨trivial, trivial⟩, Complex.ext rfl rfl⟩⟩
      have z : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl
      rw [z, zero_div, sub_zero, norm_zero, mul_zero, zero_add]
      exact zpow_nonneg zero_le_two _
    · show z ∈ mode_on_box.amax fun (_ _ : Fin 1) => M.add_rn (M.mul_rn (M.div_rn R (M.mul_rn float64One float64One))
        (M.add_rn float64One (lit M (1 / 10 ^ 15)))) (M.mul_rn float64Zero (lit M (1 / 10 ^ 15)))
      simp only [E1]
      exact max1 z zf
    · simp only [ite_self]
      exact zmod _ (by positivity)
    · obtain ⟨g, gp⟩ := thr
      simp only [D1]
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin g
      rw [e] at gp ⊢
      exact gp
    · refine Prog.mem_pure.2 ?_
      simp only [D1, ite_self]
  have one : mode_on_box.CosEntry 1 0 0 float64One := by
    have e : cosMatrixExact 1 0 0 = 1 := by simp [cosMatrixExact]
    refine ⟨trivial, fun h => absurd (e.symm.trans h) one_ne_zero, fun _ => ?_⟩
    rw [e, val_float64One, sub_self, abs_zero, abs_one, mul_one]
    exact mul_nonneg (by norm_num) u0
  have pre : ∀ g : Float64Val, g = float64One → mode_on_box.InRange g →
      (0 : ℝ) < 1 ∧ 0 < g.val ∧ |g.val - 1| ≤ 301 / 100 * u * 1 := by
    rintro g rfl -
    rw [val_float64One, sub_self, abs_zero, mul_one]
    exact ⟨one_pos, one_pos, mul_nonneg (by norm_num) u0⟩
  have zc : ComplexF.val (float64Zero, float64Zero) = 0 := Complex.ext rfl rfl
  have all := mode_on_box.contract M (N := 1) (K := 1) (by norm_num) (A := fun _ _ => 0) (Gt := fun _ => 1)
    (Gx := fun _ => 1) (c := fun _ _ => 0)
    (fun _ _ _ _ => by rw [zc, sub_zero, norm_zero]; exact zpow_nonneg zero_le_two _)
    (fun _ _ => ⟨⟨by simp, fun _ => zpow_nonneg zero_le_two _⟩, fun _ => le_rfl⟩)
    (fun _ => pre _ rfl) (fun _ => pre _ rfl)
    (fun m r => by rw [Subsingleton.elim m 0, Subsingleton.elim r 0]; exact one)
    (fun n s => by rw [Subsingleton.elim n 0, Subsingleton.elim s 0]; exact one)
    (fun _ _ => by simp) (fun _ _ h => absurd rfl h) le_rfl (fun h => absurd h (by norm_num))
    ⟨0, 0, by rw [mul_one]; exact one_le_zpow₀ one_le_two (by norm_num)⟩ ret df
  exact ⟨_, ret, df, low, all.1⟩

/-! ### `range_summary`, the step of lines 431-433 and 458-474 -/

/-- The smaller of two finite numbers (the minima of NumPy and Python). -/
noncomputable def range_summary.fmin (a b : Float64Val) : Float64Val := if a.val ≤ b.val then a else b

/-- The larger of two finite numbers (the maxima of NumPy and Python). -/
noncomputable def range_summary.fmax (a b : Float64Val) : Float64Val := if a.val ≤ b.val then b else a

/-- The node `(a + b)/2 + (b - a)/2 * e` of lines 458-459. -/
noncomputable def range_summary.node (M : ArithModel) (a b e : Float64Val) : Float64Val :=
  M.add_rn (M.div_rn (M.add_rn a b) (lit M 2)) (M.mul_rn (M.div_rn (M.sub_rn b a) (lit M 2)) e)

/-- A binary logarithm of NumPy or Python (L7, L10). -/
noncomputable def range_summary.log2 (x : Float64Val) : Prog Float64Val :=
  Lib.approx (x.IsFin ∧ 0 < x.val) (1 / 2 ^ 40) (1 / 2 ^ 40) (Real.logb 2 x.val)

/-- One of the two outer nodes' cosine, lines 431-432. -/
noncomputable def range_summary.end_cos (M : ArithModel) (N : ℕ) : Prog Float64Val :=
  let arg := M.div_rn (lit M Real.pi) (lit M ((2 * N : ℕ) : ℝ))
  Lib.approx arg.IsFin (5 * u) u (Real.cos arg.val)

/-- The value of `d` of line 462 at one node. -/
noncomputable def range_summary.d_node (M : ArithModel) (L0 rc t : Float64Val) : Float64Val :=
  M.add_rn (M.mul_rn (M.mul_rn L0 L0) (M.mul_rn t t))
    (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t)))

/-- Line 433. -/
noncomputable def range_summary.t_mind (M : ArithModel) (L0 rc : Float64Val) : Float64Val :=
  M.div_rn (M.mul_rn rc rc) (M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc))

/-- The argument of the logarithm in line 465; the square of one minus `t_mind` is the given number `sq`. -/
noncomputable def range_summary.d_mind (M : ArithModel) (L0 rc sq : Float64Val) : Float64Val :=
  let m := range_summary.t_mind M L0 rc
  M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) m) m) (M.mul_rn (M.mul_rn rc rc) sq)

/-- What the program has computed for one cell before it looks at the labels, lines 458-465: `lt`, `ls`, `lq` at the two
outer nodes, and the least and greatest entry of `ld`. -/
structure range_summary.CellLogs where
  lt0 : Float64Val
  lt1 : Float64Val
  ls0 : Float64Val
  ls1 : Float64Val
  lq0 : Float64Val
  lq1 : Float64Val
  ldmin : Float64Val
  ldmax : Float64Val

open Classical in
noncomputable def range_summary.cell_logs (M : ArithModel) (L0 rc a b c d ct cx : Float64Val) :
    Prog range_summary.CellLogs := do
  let t0 := range_summary.node M a b (M.sub_rn float64Zero ct)
  let t1 := range_summary.node M a b ct
  let x0 := range_summary.node M c d (M.sub_rn float64Zero cx)
  let x1 := range_summary.node M c d cx
  let lt0 ← range_summary.log2 t0
  let lt1 ← range_summary.log2 t1
  let ls0 ← range_summary.log2 (M.sub_rn float64One t0)
  let ls1 ← range_summary.log2 (M.sub_rn float64One t1)
  let lq0 ← range_summary.log2 (M.sub_rn float64One (M.mul_rn x0 x0))
  let lq1 ← range_summary.log2 (M.sub_rn float64One (M.mul_rn x1 x1))
  let ld0 ← range_summary.log2 (range_summary.d_node M L0 rc t0)
  let ld1 ← range_summary.log2 (range_summary.d_node M L0 rc t1)
  let m := range_summary.t_mind M L0 rc
  let s := M.sub_rn float64One m
  let sq ← Lib.approx s.IsFin (5 * u) u (s.val ^ 2)
  let lm ← range_summary.log2 (range_summary.d_mind M L0 rc sq)
  let inside : Prop := t0.val < m.val ∧ m.val < t1.val
  pure ⟨lt0, lt1, ls0, ls1, lq0, lq1,
    if inside then range_summary.fmin (range_summary.fmin ld0 ld1) lm else range_summary.fmin ld0 ld1,
    if inside then range_summary.fmax (range_summary.fmax ld0 ld1) lm else range_summary.fmax ld0 ld1⟩

/-- `F(f)` of line 471, for one label with exponents `p`. -/
noncomputable def range_summary.F (M : ArithModel) (f : Float64Val → Float64Val → Float64Val)
    (p : Fin 4 → Float64Val) (l : range_summary.CellLogs) : Float64Val :=
  let q := M.sub_rn float64Zero (p 2)
  M.add_rn (M.add_rn (M.add_rn (f (M.mul_rn (p 0) l.lt0) (M.mul_rn (p 0) l.lt1))
    (f (M.mul_rn (p 1) l.ls0) (M.mul_rn (p 1) l.ls1))) (f (M.mul_rn q l.ldmin) (M.mul_rn q l.ldmax)))
    (f (M.mul_rn (p 3) l.lq0) (M.mul_rn (p 3) l.lq1))

/-- `range_summary`, the values `prefactor_log2_min` and `prefactor_log2_max`: the cells `k` with their intervals
`[a, b]` in `t` and `[c, d]` in `x`, their labels `h` with exponents `ex k h`; `pos k h` says that the pair is present.
The minimum and the maximum are taken over all present pairs of all cells (lines 473-474). -/
noncomputable irreducible_def range_summary (M : ArithModel) {K H : Type} (L0 rc : Float64Val) (Nt Nx : ℕ)
    (a b c d : K → Float64Val) (ex : K → H → Fin 4 → Float64Val) (pos : K → H → Prop) :
    Prog (Float64Val × Float64Val) := do
  let ct ← range_summary.end_cos M Nt
  let cx ← range_summary.end_cos M Nx
  let logs ← Prog.each fun k => range_summary.cell_logs M L0 rc (a k) (b k) (c k) (d k) ct cx
  Prog.any fun out =>
    (∀ k h, pos k h → out.1.le (range_summary.F M range_summary.fmin (ex k h) (logs k)) ∧
      (range_summary.F M range_summary.fmax (ex k h) (logs k)).le out.2) ∧
    ((∃ k h, pos k h) → (∃ k h, pos k h ∧ out.1 = range_summary.F M range_summary.fmin (ex k h) (logs k)) ∧
      ∃ k h, pos k h ∧ out.2 = range_summary.F M range_summary.fmax (ex k h) (logs k))

private lemma rs_u : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num

private lemma rs_eta : etaMin ≤ u / 2 ^ 100 := by
  unfold etaMin
  rw [u_eq, show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_cast, div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ two_ne_zero]
  exact zpow_le_zpow_right₀ one_le_two (by norm_num)

private lemma rs_big : (2 : ℝ) ^ 100 ≤ omegaMax := by
  have h := (isFloat64_zpow (e := 100) (by norm_num) (by norm_num)).2
  rw [abs_of_nonneg (zpow_nonneg zero_le_two _)] at h
  exact le_trans (le_of_eq (by norm_cast)) h

private lemma rs_fin (M : ArithModel) {x : ℝ} (h : |x| ≤ 2 ^ 90) : |M.rn x| ≤ omegaMax :=
  abs_rn_le_omegaMax M (h.trans (le_trans (by norm_num) rs_big))

private lemma rs_mul (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ 2 ^ 90) : (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = M.rn (a.val * b.val) := by
  have f := (mul_rn_isFin_iff M).2 ⟨ha, hb, rs_fin M h⟩
  exact ⟨f, mul_rn_val M f⟩

private lemma rs_add (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val + b.val| ≤ 2 ^ 90) : (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  have f := (add_rn_isFin_iff M).2 ⟨ha, hb, rs_fin M h⟩
  exact ⟨f, add_rn_val M f⟩

private lemma rs_sub (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val - b.val| ≤ 2 ^ 90) : (M.sub_rn a b).IsFin ∧ (M.sub_rn a b).val = M.rn (a.val - b.val) := by
  have f := (sub_rn_isFin_iff M).2 ⟨ha, hb, rs_fin M h⟩
  exact ⟨f, sub_rn_val M f⟩

private lemma rs_div (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (b0 : b.val ≠ 0)
    (h : |a.val / b.val| ≤ 2 ^ 90) : (M.div_rn a b).IsFin ∧ (M.div_rn a b).val = M.rn (a.val / b.val) := by
  have e := div_rn_finite M ha hb b0
  have f : (M.div_rn a b).IsFin := by
    rw [e]; exact (roundRNVal_isFin_iff M).2 (rs_fin M h)
  exact ⟨f, div_rn_val M ha hb f⟩

/-- A rounding of a number that is not too small has relative error `u`. -/
private lemma rs_rel (M : ArithModel) {x : ℝ} (hx : 1 / 2 ^ 200 ≤ x) : |M.rn x - x| ≤ u * x := by
  have h : (2 : ℝ) ^ (-1022 : ℤ) ≤ x := by
    refine le_trans ?_ hx
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  exact rn_rel_err_pos M h

/-- A rounding of a number of moderate size. -/
private lemma rs_abs (M : ArithModel) {x m : ℝ} (hx : |x| ≤ m) : |M.rn x - x| ≤ u * m + u / 2 ^ 100 := by
  refine (abs_rn_sub_le M x).trans (add_le_add (mul_le_mul_of_nonneg_left hx u_nonneg) ?_)
  have := rs_eta
  linarith [etaMin_nonneg]

/-- A relative error `ε` of a positive number moves its binary logarithm by at most `1.5 ε`. -/
private lemma rs_logb {v w ε : ℝ} (v0 : 0 < v) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 1000) (h : |w - v| ≤ ε * v) :
    0 < w ∧ |Real.logb 2 w - Real.logb 2 v| ≤ 3 / 2 * ε := by
  have h' := abs_le.1 h
  have εv : ε * v ≤ 1 / 1000 * v := mul_le_mul_of_nonneg_right ε1 v0.le
  have w0 : 0 < w := by linarith [h'.1]
  refine ⟨w0, ?_⟩
  have l2 : (0.6931 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have up : Real.log w - Real.log v ≤ ε := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos w0 v0)
    rw [Real.log_div w0.ne' v0.ne'] at h1
    have h2 : w / v ≤ 1 + ε := by
      rw [div_le_iff₀ v0]; linarith [h'.2]
    linarith
  have lo : -(1002 / 1000 * ε) ≤ Real.log w - Real.log v := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos v0 w0)
    rw [Real.log_div v0.ne' w0.ne'] at h1
    have h2 : v / w ≤ 1 + 1002 / 1000 * ε := by
      rw [div_le_iff₀ w0]
      have h3 : (1 + 1002 / 1000 * ε) * ((1 - ε) * v) ≤ (1 + 1002 / 1000 * ε) * w :=
        mul_le_mul_of_nonneg_left (by linarith [h'.1]) (by linarith)
      have h4 : v ≤ (1 + 1002 / 1000 * ε) * ((1 - ε) * v) := by
        have k : 1 ≤ (1 + 1002 / 1000 * ε) * (1 - ε) := by
          have q : ε * ε ≤ ε * (1 / 1000) := mul_le_mul_of_nonneg_left ε1 ε0
          have e : (1 + 1002 / 1000 * ε) * (1 - ε) = 1 + 2 / 1000 * ε - 1002 / 1000 * (ε * ε) := by ring
          rw [e]; linarith
        have := mul_le_mul_of_nonneg_right k v0.le
        linarith
      linarith
    linarith
  unfold Real.logb
  have L0 : 0 < Real.log 2 := lt_trans (by norm_num) l2
  rw [← sub_div, abs_div, abs_of_pos L0, div_le_iff₀ L0, abs_le]
  have k : 1002 / 1000 * ε ≤ 3 / 2 * ε * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left l2.le (show 0 ≤ 3 / 2 * ε by linarith)
    linarith
  have k2 : ε ≤ 3 / 2 * ε * Real.log 2 := le_trans (by linarith) k
  constructor <;> linarith

/-- The computed logarithm of a computed number `w` near `v`. -/
private lemma rs_log {w l : Float64Val} {v ε : ℝ} (hl : l ∈ range_summary.log2 w) (wf : w.IsFin) (v0 : 0 < v)
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 1000) (h : |w.val - v| ≤ ε * v) (lo : 1 / 2 ^ 100 ≤ w.val) (hi : w.val ≤ 2 ^ 100) :
    l.IsFin ∧ |l.val - Real.logb 2 v| ≤ 3 / 2 * ε + 2 / 10 ^ 10 ∧ |l.val| ≤ 201 := by
  obtain ⟨w0, hw⟩ := rs_logb v0 ε0 ε1 h
  have l2 : (1 : ℝ) < 2 := one_lt_two
  have b1 : -100 ≤ Real.logb 2 w.val := by
    rw [Real.le_logb_iff_rpow_le l2 w0, Real.rpow_neg zero_le_two,
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
    exact lo
  have b2 : Real.logb 2 w.val ≤ 100 := by
    rw [Real.logb_le_iff_le_rpow l2 w0, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hi
  have b : |Real.logb 2 w.val| ≤ 100 := abs_le.2 ⟨b1, b2⟩
  obtain ⟨lf, le⟩ := hl ⟨wf, w0⟩ (b.trans (by
    have : (200 : ℝ) ≤ omegaMax := le_trans (by norm_num) rs_big
    linarith))
  have lib : |l.val - Real.logb 2 w.val| ≤ 1 / 10 ^ 10 := by
    refine le.trans ?_
    have := mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 1 / 2 ^ 40 by positivity)
    refine (add_le_add this le_rfl).trans (by norm_num)
  refine ⟨lf, ?_, ?_⟩
  · have := abs_sub_le l.val (Real.logb 2 w.val) (Real.logb 2 v)
    have c : (1 : ℝ) / 10 ^ 10 ≤ 2 / 10 ^ 10 := by norm_num
    linarith
  · have h1 := abs_sub_abs_le_abs_sub l.val (Real.logb 2 w.val)
    have c : (1 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
    linarith

/-- `cos(π/(2N))` as computed. -/
private lemma rs_cos (M : ArithModel) {N : ℕ} (N1 : 1 ≤ N) (N9 : N ≤ 89) {ct : Float64Val}
    (h : ct ∈ range_summary.end_cos M N) :
    ct.IsFin ∧ |ct.val - Real.cos (Real.pi / (2 * N))| ≤ 11 * u := by
  have u0 := u_pos
  have pi0 := Real.pi_pos
  have pi4 : Real.pi ≤ 4 := Real.pi_le_four
  have Nr : (1 : ℝ) ≤ N := by exact_mod_cast N1
  have N8 : (N : ℝ) ≤ 89 := by exact_mod_cast N9
  have rnN : M.rn ((2 * N : ℕ) : ℝ) = ((2 * N : ℕ) : ℝ) := by
    refine rn_of_isFloat64 M ?_
    have h := isFloat64_natCast (n := 2 * N) (le_trans (Nat.mul_le_mul_left 2 N9) (by norm_num))
    exact h
  have nv : ((2 * N : ℕ) : ℝ) = 2 * N := by push_cast; ring
  have df : (lit M ((2 * N : ℕ) : ℝ)).IsFin :=
    (roundRNVal_isFin_iff M).2 (rs_fin M (by
      rw [nv, abs_of_nonneg (by linarith)]; exact le_trans (by linarith : 2 * (N : ℝ) ≤ 200) (by norm_num)))
  have dv : (lit M ((2 * N : ℕ) : ℝ)).val = 2 * N := by
    rw [show (lit M ((2 * N : ℕ) : ℝ)).val = M.rn ((2 * N : ℕ) : ℝ) from roundRNVal_val M df, rnN, nv]
  have pf : (lit M Real.pi).IsFin :=
    (roundRNVal_isFin_iff M).2 (rs_fin M (by rw [abs_of_pos pi0]; exact pi4.trans (by norm_num)))
  have pv : (lit M Real.pi).val = M.rn Real.pi := roundRNVal_val M pf
  have pe : |M.rn Real.pi - Real.pi| ≤ u * 4 := by
    have h := rs_rel M (x := Real.pi) (le_trans (by norm_num) Real.pi_gt_three.le)
    exact h.trans (mul_le_mul_of_nonneg_left pi4 u0.le)
  have u4 : u * 4 ≤ 1 / 2 := by rw [rs_u]; norm_num
  have p5 : |M.rn Real.pi| ≤ 9 / 2 := by
    have := abs_le.1 pe
    rw [abs_le]; constructor <;> linarith
  have N0 : (0 : ℝ) < 2 * N := by linarith
  have qb : |M.rn Real.pi / (2 * N)| ≤ 9 / 4 := by
    rw [abs_div, abs_of_pos N0, div_le_iff₀ N0]; linarith
  obtain ⟨af, av⟩ := rs_div M pf df (by rw [dv]; exact N0.ne') (by
    rw [pv, dv]; exact qb.trans (by norm_num))
  rw [pv, dv] at av
  set arg := M.div_rn (lit M Real.pi) (lit M ((2 * N : ℕ) : ℝ)) with harg
  have are : |arg.val - Real.pi / (2 * N)| ≤ 5 * u := by
    have h1 := rs_abs M (x := M.rn Real.pi / (2 * N)) qb
    rw [← av] at h1
    have h2 : |M.rn Real.pi / (2 * N) - Real.pi / (2 * N)| ≤ u * 2 := by
      rw [← sub_div, abs_div, abs_of_pos N0, div_le_iff₀ N0]
      refine pe.trans ?_
      have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ 2 * (2 * N) by linarith) u0.le
      linarith
    have h3 := abs_sub_le arg.val (M.rn Real.pi / (2 * N)) (Real.pi / (2 * N))
    have h4 : u / 2 ^ 100 ≤ u / 4 := div_le_div_of_nonneg_left u0.le (by norm_num) (by norm_num)
    linarith
  have cb : |Real.cos arg.val| ≤ 1 := Real.abs_cos_le_one _
  obtain ⟨cf, ce⟩ := h af (cb.trans (by
    have : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
    linarith))
  refine ⟨cf, ?_⟩
  have h1 : |ct.val - Real.cos arg.val| ≤ 6 * u := by
    refine ce.trans ?_
    have := mul_le_mul_of_nonneg_left cb (show 0 ≤ 5 * u by linarith)
    linarith
  have h2 : |Real.cos arg.val - Real.cos (Real.pi / (2 * N))| ≤ 5 * u := by
    refine le_trans ?_ are
    have := Real.abs_cos_sub_cos_le arg.val (Real.pi / (2 * N))
    exact this
  have := abs_sub_le ct.val (Real.cos arg.val) (Real.cos (Real.pi / (2 * N)))
  linarith

/-- A computed node is within `12 u` of the exact one. -/
private lemma rs_node (M : ArithModel) {a b e : Float64Val} (af : a.IsFin) (bf : b.IsFin) (ef : e.IsFin)
    (a0 : 0 ≤ a.val) (ab : a.val ≤ b.val) (b1 : b.val ≤ 1) {c : ℝ} (c1 : |c| ≤ 1) (he : |e.val - c| ≤ 11 * u) :
    (range_summary.node M a b e).IsFin ∧
      |(range_summary.node M a b e).val - ((a.val + b.val) / 2 + (b.val - a.val) / 2 * c)| ≤ 12 * u := by
  have u0 := u_pos
  have us : u ≤ 1 / 1000000 := by rw [rs_u]; norm_num
  have tiny : u / 2 ^ 100 ≤ u / 1000 := div_le_div_of_nonneg_left u0.le (by norm_num) (by norm_num)
  obtain ⟨tf, tv⟩ : (lit M 2).IsFin ∧ (lit M 2).val = 2 := by
    have rn2 : M.rn 2 = 2 := by
      have h := rn_of_isFloat64 M (isFloat64_zpow (e := 1) (by norm_num) (by norm_num))
      simpa using h
    have f : (lit M 2).IsFin := (roundRNVal_isFin_iff M).2 (rs_fin M (by norm_num))
    exact ⟨f, by rw [show (lit M 2).val = M.rn 2 from roundRNVal_val M f, rn2]⟩
  set x := a.val with hx
  set y := b.val with hy
  have s2 : |x + y| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have d1 : |y - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨Sf, Sv⟩ := rs_add M af bf (s2.trans (by norm_num))
  have Se := rs_abs M s2
  rw [← Sv] at Se
  obtain ⟨Df, Dv⟩ := rs_sub M bf af (d1.trans (by norm_num))
  have De := rs_abs M d1
  rw [← Dv] at De
  set S := (M.add_rn a b).val with hS
  set D := (M.sub_rn b a).val with hD
  have Se' := abs_le.1 Se
  have De' := abs_le.1 De
  have u1 : u * 2 ≤ 1 / 10 := by linarith
  have Sb : |S / 2| ≤ 3 / 2 := by
    have := abs_le.1 s2
    rw [abs_le]; constructor <;> linarith
  have Db : |D / 2| ≤ 3 / 4 := by
    have := abs_le.1 d1
    rw [abs_le]; constructor <;> linarith
  obtain ⟨mf, mv⟩ := rs_div M Sf tf (by rw [tv]; norm_num) (by rw [tv]; exact Sb.trans (by norm_num))
  rw [tv, ← hS] at mv
  obtain ⟨hf, hv⟩ := rs_div M Df tf (by rw [tv]; norm_num) (by rw [tv]; exact Db.trans (by norm_num))
  rw [tv, ← hD] at hv
  have S101 : |S / 2| ≤ 101 / 100 := by
    have := abs_le.1 s2
    rw [abs_le]; constructor <;> linarith
  have D51 : |D / 2| ≤ 51 / 100 := by
    have := abs_le.1 d1
    rw [abs_le]; constructor <;> linarith
  have me := rs_abs M S101
  rw [← mv] at me
  have he2 := rs_abs M D51
  rw [← hv] at he2
  set m := (M.div_rn (M.add_rn a b) (lit M 2)).val with hm
  set h := (M.div_rn (M.sub_rn b a) (lit M 2)).val with hh
  have me' := abs_le.1 me
  have he' := abs_le.1 he2
  have merr : |m - (x + y) / 2| ≤ 21 / 10 * u := by
    rw [abs_le]; constructor <;> linarith
  have herr : |h - (y - x) / 2| ≤ 11 / 10 * u := by
    rw [abs_le]; constructor <;> linarith
  have h0 : 0 ≤ (y - x) / 2 := by linarith
  have h5 : (y - x) / 2 ≤ 1 / 2 := by linarith
  have eb : |e.val| ≤ 101 / 100 := by
    have := abs_le.1 he
    have := abs_le.1 c1
    rw [abs_le]; constructor <;> linarith
  have prod : |h * e.val - (y - x) / 2 * c| ≤ 67 / 10 * u := by
    have e1 : h * e.val - (y - x) / 2 * c = (h - (y - x) / 2) * e.val + (y - x) / 2 * (e.val - c) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0]
    have t1 := mul_le_mul herr eb (abs_nonneg _) (by linarith)
    have t2 := mul_le_mul h5 he (abs_nonneg _) (by norm_num)
    linarith
  have c5 : |(y - x) / 2 * c| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_mul h5 c1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have pb : |h * e.val| ≤ 51 / 100 := by
    have t1 := abs_sub_abs_le_abs_sub (h * e.val) ((y - x) / 2 * c)
    linarith
  obtain ⟨Pf, Pv⟩ := rs_mul M hf ef (by rw [← hh]; exact pb.trans (by norm_num))
  rw [← hh] at Pv
  have Pe := rs_abs M pb
  rw [← Pv] at Pe
  set P := (M.mul_rn (M.div_rn (M.sub_rn b a) (lit M 2)) e).val with hP
  have Perr : |P - (y - x) / 2 * c| ≤ 73 / 10 * u := by
    have := abs_sub_le P (h * e.val) ((y - x) / 2 * c)
    linarith
  have mP : |m + P| ≤ 101 / 100 := by
    have m' := abs_le.1 merr
    have P' := abs_le.1 Perr
    have c' := abs_le.1 c5
    have l1 : (y - x) / 2 * c ≤ (y - x) / 2 := mul_le_of_le_one_right h0 (abs_le.1 c1).2
    have l2 : -((y - x) / 2) ≤ (y - x) / 2 * c := by
      have := mul_le_mul_of_nonneg_left (abs_le.1 c1).1 h0
      linarith
    rw [abs_le]; constructor <;> linarith
  obtain ⟨Tf, Tv⟩ := rs_add M mf Pf (by rw [← hm, ← hP]; exact mP.trans (by norm_num))
  rw [← hm, ← hP] at Tv
  have Te := rs_abs M mP
  rw [← Tv] at Te
  refine ⟨Tf, ?_⟩
  change |(M.add_rn (M.div_rn (M.add_rn a b) (lit M 2)) (M.mul_rn (M.div_rn (M.sub_rn b a) (lit M 2)) e)).val
    - ((x + y) / 2 + (y - x) / 2 * c)| ≤ 12 * u
  set T := (M.add_rn (M.div_rn (M.add_rn a b) (lit M 2)) (M.mul_rn (M.div_rn (M.sub_rn b a) (lit M 2)) e)).val
  have t1 := abs_le.1 Te
  have m' := abs_le.1 merr
  have P' := abs_le.1 Perr
  rw [abs_le]; constructor <;> linarith

/-- One factor of `F`: two products and the smaller (greater) of them. -/
private lemma rs_term (M : ArithModel) {p l0 l1 : Float64Val} {v E : ℝ} (pf : p.IsFin) (pb : |p.val| ≤ 147)
    (f0 : l0.IsFin) (f1 : l1.IsFin) (b0 : |l0.val| ≤ 201) (b1 : |l1.val| ≤ 201)
    (low : l0.val ≤ v + E ∨ l1.val ≤ v + E) (high : v - E ≤ l0.val ∨ v - E ≤ l1.val) :
    let m := range_summary.fmin (M.mul_rn p l0) (M.mul_rn p l1)
    let n := range_summary.fmax (M.mul_rn p l0) (M.mul_rn p l1)
    m.IsFin ∧ n.IsFin ∧ |m.val| ≤ 30000 ∧ |n.val| ≤ 30000 ∧
      (0 ≤ p.val → (l0.val ≤ l1.val → True)) ∧
      m.val ≤ p.val * v + |p.val| * E + 1 / 10 ^ 10 ∧ p.val * v - |p.val| * E - 1 / 10 ^ 10 ≤ n.val := by
  intro m n
  have u0 := u_pos
  have one : ∀ l : Float64Val, l.IsFin → |l.val| ≤ 201 → (M.mul_rn p l).IsFin ∧ |(M.mul_rn p l).val| ≤ 30000 ∧
      |(M.mul_rn p l).val - p.val * l.val| ≤ 1 / 10 ^ 10 := by
    intro l lf lb
    have pl : |p.val * l.val| ≤ 29547 := by
      rw [abs_mul]; exact (mul_le_mul pb lb (abs_nonneg _) (by norm_num)).trans (by norm_num)
    obtain ⟨f, v'⟩ := rs_mul M pf lf (pl.trans (by norm_num))
    have e := rs_abs M pl
    rw [← v'] at e
    have small : u * 29547 + u / 2 ^ 100 ≤ 1 / 10 ^ 10 := by
      have h4 : u / 2 ^ 100 ≤ u := div_le_self u0.le (by norm_num)
      have h5 : u * 29548 ≤ 1 / 10 ^ 10 := by rw [rs_u]; norm_num
      linarith
    have e' := e.trans small
    refine ⟨f, ?_, e'⟩
    have h1 := abs_sub_abs_le_abs_sub (M.mul_rn p l).val (p.val * l.val)
    have c : (1 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
    linarith
  obtain ⟨g0, c0, e0⟩ := one l0 f0 b0
  obtain ⟨g1, c1, e1⟩ := one l1 f1 b1
  have mle : m.val ≤ (M.mul_rn p l0).val ∧ m.val ≤ (M.mul_rn p l1).val := by
    simp only [m, range_summary.fmin]
    split_ifs with h
    · exact ⟨le_rfl, h⟩
    · exact ⟨(le_of_not_ge h), le_rfl⟩
  have nge : (M.mul_rn p l0).val ≤ n.val ∧ (M.mul_rn p l1).val ≤ n.val := by
    simp only [n, range_summary.fmax]
    split_ifs with h
    · exact ⟨h, le_rfl⟩
    · exact ⟨le_rfl, (le_of_not_ge h)⟩
  have mc : m = M.mul_rn p l0 ∨ m = M.mul_rn p l1 := by
    simp only [m, range_summary.fmin]; split_ifs; exacts [Or.inl rfl, Or.inr rfl]
  have nc : n = M.mul_rn p l0 ∨ n = M.mul_rn p l1 := by
    simp only [n, range_summary.fmax]; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  have e0' := abs_le.1 e0
  have e1' := abs_le.1 e1
  refine ⟨by rcases mc with h | h <;> rw [h] <;> assumption, by rcases nc with h | h <;> rw [h] <;> assumption,
    by rcases mc with h | h <;> rw [h] <;> assumption, by rcases nc with h | h <;> rw [h] <;> assumption,
    fun _ _ => trivial, ?_, ?_⟩
  · rcases le_total 0 p.val with s | s
    · rw [abs_of_nonneg s]
      rcases low with h | h
      · have := mul_le_mul_of_nonneg_left h s
        linarith [mle.1, e0'.2]
      · have := mul_le_mul_of_nonneg_left h s
        linarith [mle.2, e1'.2]
    · rw [abs_of_nonpos s]
      rcases high with h | h
      · have := mul_le_mul_of_nonpos_left h s
        linarith [mle.1, e0'.2]
      · have := mul_le_mul_of_nonpos_left h s
        linarith [mle.2, e1'.2]
  · rcases le_total 0 p.val with s | s
    · rw [abs_of_nonneg s]
      rcases high with h | h
      · have := mul_le_mul_of_nonneg_left h s
        linarith [nge.1, e0'.1]
      · have := mul_le_mul_of_nonneg_left h s
        linarith [nge.2, e1'.1]
    · rw [abs_of_nonpos s]
      rcases low with h | h
      · have := mul_le_mul_of_nonpos_left h s
        linarith [nge.1, e0'.1]
      · have := mul_le_mul_of_nonpos_left h s
        linarith [nge.2, e1'.1]

/-- The logarithms of one cell hold those of all points of the cell, up to `6·10⁻⁶`. -/
private structure rs_good (l : range_summary.CellLogs) (τ ξ D : ℝ) : Prop where
  fin : l.lt0.IsFin ∧ l.lt1.IsFin ∧ l.ls0.IsFin ∧ l.ls1.IsFin ∧ l.lq0.IsFin ∧ l.lq1.IsFin ∧ l.ldmin.IsFin ∧
    l.ldmax.IsFin
  bt : |l.lt0.val| ≤ 201 ∧ |l.lt1.val| ≤ 201
  bs : |l.ls0.val| ≤ 201 ∧ |l.ls1.val| ≤ 201
  bq : |l.lq0.val| ≤ 201 ∧ |l.lq1.val| ≤ 201
  bd : |l.ldmin.val| ≤ 201 ∧ |l.ldmax.val| ≤ 201
  t : (l.lt0.val ≤ Real.logb 2 τ + 6 / 10 ^ 6 ∨ l.lt1.val ≤ Real.logb 2 τ + 6 / 10 ^ 6) ∧
    (Real.logb 2 τ - 6 / 10 ^ 6 ≤ l.lt0.val ∨ Real.logb 2 τ - 6 / 10 ^ 6 ≤ l.lt1.val)
  s : (l.ls0.val ≤ Real.logb 2 (1 - τ) + 6 / 10 ^ 6 ∨ l.ls1.val ≤ Real.logb 2 (1 - τ) + 6 / 10 ^ 6) ∧
    (Real.logb 2 (1 - τ) - 6 / 10 ^ 6 ≤ l.ls0.val ∨ Real.logb 2 (1 - τ) - 6 / 10 ^ 6 ≤ l.ls1.val)
  q : (l.lq0.val ≤ Real.logb 2 (1 - ξ ^ 2) + 6 / 10 ^ 6 ∨ l.lq1.val ≤ Real.logb 2 (1 - ξ ^ 2) + 6 / 10 ^ 6) ∧
    (Real.logb 2 (1 - ξ ^ 2) - 6 / 10 ^ 6 ≤ l.lq0.val ∨ Real.logb 2 (1 - ξ ^ 2) - 6 / 10 ^ 6 ≤ l.lq1.val)
  d : (l.ldmin.val ≤ Real.logb 2 D + 6 / 10 ^ 6 ∨ l.ldmax.val ≤ Real.logb 2 D + 6 / 10 ^ 6) ∧
    (Real.logb 2 D - 6 / 10 ^ 6 ≤ l.ldmin.val ∨ Real.logb 2 D - 6 / 10 ^ 6 ≤ l.ldmax.val)

/-- A monotone factor: the value lies between those at the two ends. -/
private lemma rs_between {l0 l1 : ℝ} {v0 v1 v : ℝ} (e0 : |l0 - Real.logb 2 v0| ≤ 6 / 10 ^ 6)
    (e1 : |l1 - Real.logb 2 v1| ≤ 6 / 10 ^ 6) (p0 : 0 < v0) (p : 0 < v) (le : v0 ≤ v) (ge : v ≤ v1) :
    (l0 ≤ Real.logb 2 v + 6 / 10 ^ 6 ∨ l1 ≤ Real.logb 2 v + 6 / 10 ^ 6) ∧
    (Real.logb 2 v - 6 / 10 ^ 6 ≤ l0 ∨ Real.logb 2 v - 6 / 10 ^ 6 ≤ l1) := by
  have a : Real.logb 2 v0 ≤ Real.logb 2 v := Real.logb_le_logb_of_le one_lt_two p0 le
  have b : Real.logb 2 v ≤ Real.logb 2 v1 := Real.logb_le_logb_of_le one_lt_two p ge
  have e0' := abs_le.1 e0
  have e1' := abs_le.1 e1
  exact ⟨Or.inl (by linarith [e0'.2]), Or.inr (by linarith [e1'.1])⟩

/-- The same for a factor that decreases. -/
private lemma rs_between' {l0 l1 : ℝ} {v0 v1 v : ℝ} (e0 : |l0 - Real.logb 2 v0| ≤ 6 / 10 ^ 6)
    (e1 : |l1 - Real.logb 2 v1| ≤ 6 / 10 ^ 6) (p1 : 0 < v1) (p : 0 < v) (le : v1 ≤ v) (ge : v ≤ v0) :
    (l0 ≤ Real.logb 2 v + 6 / 10 ^ 6 ∨ l1 ≤ Real.logb 2 v + 6 / 10 ^ 6) ∧
    (Real.logb 2 v - 6 / 10 ^ 6 ≤ l0 ∨ Real.logb 2 v - 6 / 10 ^ 6 ≤ l1) := by
  have h := rs_between e1 e0 p1 p le ge
  exact ⟨h.1.symm, h.2.symm⟩

/-- `z` is between `lo · x` and `hi · x`. -/
private def rs_in (lo hi z x : ℝ) : Prop := lo * x ≤ z ∧ z ≤ hi * x

private lemma rs_in_mul {l1 h1 l2 h2 z1 z2 x1 x2 : ℝ} (a : rs_in l1 h1 z1 x1) (b : rs_in l2 h2 z2 x2) (x10 : 0 ≤ x1)
    (x20 : 0 ≤ x2) (c1 : 0 ≤ l1) (c2 : 0 ≤ l2) : rs_in (l1 * l2) (h1 * h2) (z1 * z2) (x1 * x2) := by
  have p1 : 0 ≤ l1 * x1 := mul_nonneg c1 x10
  have p2 : 0 ≤ l2 * x2 := mul_nonneg c2 x20
  constructor
  · have := mul_le_mul a.1 b.1 p2 (p1.trans a.1)
    exact le_trans (le_of_eq (by ring)) this
  · have := mul_le_mul a.2 b.2 (p2.trans b.1) ((p1.trans a.1).trans a.2)
    exact this.trans (le_of_eq (by ring))

private lemma rs_in_trans {l1 h1 l2 h2 z y x : ℝ} (a : rs_in l1 h1 z y) (b : rs_in l2 h2 y x) (c1 : 0 ≤ l1)
    (c2 : 0 ≤ h1) : rs_in (l1 * l2) (h1 * h2) z x := by
  constructor
  · exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left b.1 c1).trans a.1)
  · exact a.2.trans ((mul_le_mul_of_nonneg_left b.2 c2).trans (le_of_eq (by ring)))

private lemma rs_in_add {l h z1 z2 x1 x2 : ℝ} (a : rs_in l h z1 x1) (b : rs_in l h z2 x2) :
    rs_in l h (z1 + z2) (x1 + x2) := by
  constructor
  · rw [mul_add]; exact add_le_add a.1 b.1
  · rw [mul_add]; exact add_le_add a.2 b.2

private lemma rs_in_mono {l h l' h' z x : ℝ} (a : rs_in l h z x) (x0 : 0 ≤ x) (c1 : l' ≤ l) (c2 : h ≤ h') :
    rs_in l' h' z x :=
  ⟨(mul_le_mul_of_nonneg_right c1 x0).trans a.1, a.2.trans (mul_le_mul_of_nonneg_right c2 x0)⟩

private lemma rs_in_self (x : ℝ) : rs_in 1 1 x x := ⟨by rw [one_mul], by rw [one_mul]⟩

private lemma rs_in_rn (M : ArithModel) {x : ℝ} (hx : 1 / 2 ^ 200 ≤ x) : rs_in (1 - u) (1 + u) (M.rn x) x := by
  have h := abs_le.1 (rs_rel M hx)
  constructor <;> linarith [h.1, h.2]

/-- A rounded product of positive numbers of moderate size. -/
private lemma rs_prod (M : ArithModel) {x y : Float64Val} (xf : x.IsFin) (yf : y.IsFin)
    (lo : 1 / 2 ^ 200 ≤ x.val * y.val) (hi : x.val * y.val ≤ 2 ^ 80) :
    (M.mul_rn x y).IsFin ∧ rs_in (1 - u) (1 + u) (M.mul_rn x y).val (x.val * y.val) := by
  have p0 : 0 ≤ x.val * y.val := le_trans (by positivity) lo
  obtain ⟨f, v⟩ := rs_mul M xf yf (by rw [abs_of_nonneg p0]; exact hi.trans (by norm_num))
  exact ⟨f, v ▸ rs_in_rn M lo⟩

private lemma rs_plus (M : ArithModel) {x y : Float64Val} (xf : x.IsFin) (yf : y.IsFin)
    (lo : 1 / 2 ^ 200 ≤ x.val + y.val) (hi : x.val + y.val ≤ 2 ^ 80) :
    (M.add_rn x y).IsFin ∧ rs_in (1 - u) (1 + u) (M.add_rn x y).val (x.val + y.val) := by
  have p0 : 0 ≤ x.val + y.val := le_trans (by positivity) lo
  obtain ⟨f, v⟩ := rs_add M xf yf (by rw [abs_of_nonneg p0]; exact hi.trans (by norm_num))
  exact ⟨f, v ▸ rs_in_rn M lo⟩

/-- `L²` and `rc²` as computed. -/
private lemma rs_squares (M : ArithModel) {L0 rc : Float64Val} (Lf : L0.IsFin) (rf : rc.IsFin) (L1 : 10 ≤ L0.val)
    (L2 : L0.val ≤ 100) (r1 : 1 / 1000 ≤ rc.val) (r2 : rc.val ≤ 1000) :
    (M.mul_rn L0 L0).IsFin ∧ rs_in (1 - u) (1 + u) (M.mul_rn L0 L0).val (L0.val ^ 2) ∧
    (M.mul_rn rc rc).IsFin ∧ rs_in (1 - u) (1 + u) (M.mul_rn rc rc).val (rc.val ^ 2) ∧
    (100 ≤ L0.val ^ 2 ∧ L0.val ^ 2 ≤ 10 ^ 4) ∧ 1 / 10 ^ 6 ≤ rc.val ^ 2 ∧ rc.val ^ 2 ≤ 10 ^ 6 := by
  have Lb : 100 ≤ L0.val ^ 2 ∧ L0.val ^ 2 ≤ 10 ^ 4 := by
    constructor
    · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) L1 2)
    · exact (pow_le_pow_left₀ (le_trans (by norm_num) L1) L2 2).trans (by norm_num)
  have rb : 1 / 10 ^ 6 ≤ rc.val ^ 2 ∧ rc.val ^ 2 ≤ 10 ^ 6 := by
    constructor
    · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) r1 2)
    · exact (pow_le_pow_left₀ (le_trans (by norm_num) r1) r2 2).trans (by norm_num)
  have L2' : L0.val * L0.val = L0.val ^ 2 := (pow_two _).symm
  have r2' : rc.val * rc.val = rc.val ^ 2 := (pow_two _).symm
  obtain ⟨Af, A⟩ := rs_prod M Lf Lf (by rw [L2']; exact le_trans (by norm_num) Lb.1)
    (by rw [L2']; exact Lb.2.trans (by norm_num))
  obtain ⟨Bf, B⟩ := rs_prod M rf rf (by rw [r2']; exact le_trans (by norm_num) rb.1)
    (by rw [r2']; exact rb.2.trans (by norm_num))
  rw [L2'] at A
  rw [r2'] at B
  exact ⟨Af, A, Bf, B, Lb, rb.1, rb.2⟩

/-- The exact sum with the computed `t` and `1 - t` is close to `D(τ)`. -/
private lemma rs_dhat {L r τ t s : ℝ} (L1 : 10 ≤ L) (L2 : L ≤ 100) (r0 : 0 ≤ r) (r2 : r ≤ 1000)
    (τ0 : 7 / 10 ^ 8 ≤ τ) (τ1 : τ ≤ 1 - 7 / 10 ^ 10) (et : |t - τ| ≤ 14 / 10 ^ 16)
    (es : |s - (1 - τ)| ≤ 17 / 10 ^ 16) :
    rs_in (1 - 1 / 10 ^ 7) (1 + 1 / 10 ^ 7) (L ^ 2 * t ^ 2 + r ^ 2 * s ^ 2) (L ^ 2 * τ ^ 2 + r ^ 2 * (1 - τ) ^ 2) := by
  have τp : 0 < τ := lt_of_lt_of_le (by norm_num) τ0
  set σ := 1 - τ with hσ
  have σ0 : 7 / 10 ^ 10 ≤ σ := by linarith
  have σp : 0 < σ := lt_of_lt_of_le (by norm_num) σ0
  have L0' : 0 < L := by linarith
  set D := L ^ 2 * τ ^ 2 + r ^ 2 * σ ^ 2 with hD
  have P : L ^ 2 * τ ^ 2 ≤ D := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have Q : r ^ 2 * σ ^ 2 ≤ D := le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have D0 : 0 ≤ D := le_trans (mul_nonneg (sq_nonneg _) (sq_nonneg _)) P
  have sqd : ∀ z a δ : ℝ, 0 ≤ a → δ ≤ a → |z - a| ≤ δ → |z ^ 2 - a ^ 2| ≤ 3 * δ * a := by
    intro z a δ a0 da h
    have δ0 : 0 ≤ δ := le_trans (abs_nonneg _) h
    have h' := abs_le.1 h
    rw [show z ^ 2 - a ^ 2 = (z - a) * (z + a) by ring, abs_mul]
    have h2 : |z + a| ≤ 3 * a := by
      rw [abs_le]; constructor <;> linarith [h'.1, h'.2]
    exact (mul_le_mul h h2 (abs_nonneg _) δ0).trans (le_of_eq (by ring))
  have Et := sqd t τ _ τp.le (le_trans (by norm_num) τ0) et
  have Es := sqd s σ _ σp.le (le_trans (by norm_num) σ0) es
  have T : L ^ 2 * |t ^ 2 - τ ^ 2| ≤ 7 / 10 ^ 8 * D := by
    have h1 : 3 * (14 / 10 ^ 16) * τ ≤ 7 / 10 ^ 8 * τ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right
        (show (3 * (14 / 10 ^ 16) : ℝ) ≤ 7 / 10 ^ 8 * τ by
          exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left τ0 (by positivity))) τp.le
      exact h.trans (le_of_eq (by ring))
    have h2 := mul_le_mul_of_nonneg_left (Et.trans h1) (sq_nonneg L)
    have h3 := mul_le_mul_of_nonneg_left P (show (0 : ℝ) ≤ 7 / 10 ^ 8 by positivity)
    linarith
  have S : r ^ 2 * |s ^ 2 - σ ^ 2| ≤ 1 / 10 ^ 10 * D := by
    have h1 := mul_le_mul_of_nonneg_left Es (sq_nonneg r)
    refine h1.trans ?_
    rcases le_total τ (1 / 2) with h | h
    · have σh : 1 / 2 ≤ σ := by linarith
      have h2 : σ ≤ 2 * σ ^ 2 := by
        have := mul_le_mul_of_nonneg_right σh σp.le
        rw [pow_two]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
      have k : r ^ 2 * σ ≤ 2 * D := by linarith
      have h4 := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 3 * (17 / 10 ^ 16) by positivity)
      have c := mul_le_mul_of_nonneg_right (show (3 * (17 / 10 ^ 16) * 2 : ℝ) ≤ 1 / 10 ^ 10 by norm_num) D0
      linarith
    · have am : 2 * (L * τ) * (r * σ) ≤ D := by
        have := two_mul_le_add_sq (L * τ) (r * σ)
        rw [mul_pow, mul_pow] at this
        exact this
      have k : r ^ 2 * σ ≤ 100 * D := by
        have Lτ : r ≤ 100 * (2 * (L * τ)) := by
          have := mul_le_mul L1 h (by norm_num) L0'.le
          linarith
        have h2 := mul_le_mul_of_nonneg_right Lτ (mul_nonneg r0 σp.le)
        have h3 := mul_le_mul_of_nonneg_left am (show (0 : ℝ) ≤ 100 by norm_num)
        have e : r * (r * σ) = r ^ 2 * σ := by ring
        linarith
      have h4 := mul_le_mul_of_nonneg_left k (show (0 : ℝ) ≤ 3 * (17 / 10 ^ 16) by positivity)
      have c := mul_le_mul_of_nonneg_right (show (3 * (17 / 10 ^ 16) * 100 : ℝ) ≤ 1 / 10 ^ 10 by norm_num) D0
      linarith
  have T' := abs_le.1 (show |L ^ 2 * (t ^ 2 - τ ^ 2)| ≤ 7 / 10 ^ 8 * D by
    rw [abs_mul, abs_of_nonneg (sq_nonneg L)]; exact T)
  have S' := abs_le.1 (show |r ^ 2 * (s ^ 2 - σ ^ 2)| ≤ 1 / 10 ^ 10 * D by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]; exact S)
  have c : (7 / 10 ^ 8 + 1 / 10 ^ 10 : ℝ) * D ≤ 1 / 10 ^ 7 * D := mul_le_mul_of_nonneg_right (by norm_num) D0
  constructor <;> linarith [T'.1, T'.2, S'.1, S'.2]

/-- `d(t)` as computed at a node near `τ`. -/
private lemma rs_d (M : ArithModel) {L0 rc t : Float64Val} (Lf : L0.IsFin) (rf : rc.IsFin) (tf : t.IsFin)
    (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100) (r1 : 1 / 1000 ≤ rc.val) (r2 : rc.val ≤ 1000) {τ : ℝ}
    (τ0 : 7 / 10 ^ 8 ≤ τ) (τ1 : τ ≤ 1 - 7 / 10 ^ 10) (h : |t.val - τ| ≤ 12 * u) :
    let D := L0.val ^ 2 * τ ^ 2 + rc.val ^ 2 * (1 - τ) ^ 2
    let w := range_summary.d_node M L0 rc t
    w.IsFin ∧ |w.val - D| ≤ 1 / 10 ^ 6 * D ∧ 1 / 2 ^ 100 ≤ w.val ∧ w.val ≤ 2 ^ 100 ∧ 0 < D := by
  intro D w
  have u0 := u_pos
  have u8 : u ≤ 1 / 10 ^ 15 := by rw [rs_u]; norm_num
  have h12 : 12 * u ≤ 14 / 10 ^ 16 := by rw [rs_u]; norm_num
  have h' := abs_le.1 (h.trans h12)
  obtain ⟨Af, A, Bf, B, Lb, rlo, rhi⟩ := rs_squares M Lf rf L1 L2 r1 r2
  have tb : 6 / 10 ^ 8 ≤ t.val ∧ t.val ≤ 1 := by
    norm_num at h' τ0 τ1 ⊢; constructor <;> linarith [h'.1, h'.2]
  have s01 : |1 - t.val| ≤ 1 := by
    rw [abs_le]; norm_num at tb ⊢; constructor <;> linarith [tb.1, tb.2]
  obtain ⟨sf, sv⟩ := rs_sub M (a := float64One) (b := t) trivial tf (by
    change |1 - t.val| ≤ 2 ^ 90
    exact s01.trans (by norm_num))
  have sv' : (M.sub_rn float64One t).val = M.rn (1 - t.val) := sv
  have se := rs_abs M s01
  rw [← sv'] at se
  have es : |(M.sub_rn float64One t).val - (1 - τ)| ≤ 17 / 10 ^ 16 := by
    have h1 := abs_sub_le (M.sub_rn float64One t).val (1 - t.val) (1 - τ)
    have h2 : |1 - t.val - (1 - τ)| ≤ 12 * u := by
      rw [show 1 - t.val - (1 - τ) = -(t.val - τ) by ring, abs_neg]; exact h
    have h3 : u / 2 ^ 100 ≤ u := div_le_self u0.le (by norm_num)
    have h4 : 14 * u ≤ 17 / 10 ^ 16 := by rw [rs_u]; norm_num
    linarith
  set s := (M.sub_rn float64One t).val with hs
  have es' := abs_le.1 es
  have slo : 6 / 10 ^ 10 ≤ s := by
    norm_num at es' τ1 ⊢; linarith [es'.1]
  have shi : s ≤ 2 := by
    have : (0 : ℝ) ≤ τ := le_trans (by positivity) τ0
    norm_num at es' ⊢; linarith [es'.2]
  have sp : 0 ≤ s := le_trans (by positivity) slo
  have tp : 0 ≤ t.val := le_trans (by positivity) tb.1
  have tt : 36 / 10 ^ 16 ≤ t.val * t.val ∧ t.val * t.val ≤ 1 :=
    ⟨le_trans (by norm_num) (mul_le_mul tb.1 tb.1 (by positivity) tp),
      (mul_le_mul tb.2 tb.2 tp zero_le_one).trans (by norm_num)⟩
  have ss : 36 / 10 ^ 20 ≤ s * s ∧ s * s ≤ 4 :=
    ⟨le_trans (by norm_num) (mul_le_mul slo slo (by positivity) sp),
      (mul_le_mul shi shi sp zero_le_two).trans (by norm_num)⟩
  obtain ⟨Tf, T⟩ := rs_prod M tf tf (le_trans (by norm_num) tt.1) (tt.2.trans (by norm_num))
  obtain ⟨Sf, S⟩ := rs_prod M sf sf (by rw [← hs]; exact le_trans (by norm_num) ss.1)
    (by rw [← hs]; exact ss.2.trans (by norm_num))
  rw [← hs] at S
  rw [← pow_two] at S T
  have w0 : 0 ≤ 1 - u := by linarith
  have k9 : 9 / 10 ≤ 1 - u := by linarith
  have k11 : 1 + u ≤ 11 / 10 := by linarith
  have AT := rs_in_mul A T (sq_nonneg _) (sq_nonneg _) w0 w0
  have BS := rs_in_mul B S (sq_nonneg _) (sq_nonneg _) w0 w0
  -- sizes
  have Av : 90 ≤ (M.mul_rn L0 L0).val ∧ (M.mul_rn L0 L0).val ≤ 11000 := by
    constructor
    · have := mul_le_mul k9 Lb.1 (by norm_num) w0
      exact le_trans (by norm_num) (this.trans A.1)
    · have := mul_le_mul k11 Lb.2 (sq_nonneg _) (by norm_num)
      exact A.2.trans (this.trans (by norm_num))
  have Bv : 9 / 10 ^ 7 ≤ (M.mul_rn rc rc).val ∧ (M.mul_rn rc rc).val ≤ 2 * 10 ^ 6 := by
    constructor
    · have := mul_le_mul k9 rlo (by positivity) w0
      exact le_trans (by norm_num) (this.trans B.1)
    · have := mul_le_mul k11 rhi (sq_nonneg _) (by norm_num)
      exact B.2.trans (this.trans (by norm_num))
  have Tv : 3 / 10 ^ 15 ≤ (M.mul_rn t t).val ∧ (M.mul_rn t t).val ≤ 2 := by
    rw [pow_two] at T
    constructor
    · have := mul_le_mul k9 tt.1 (by positivity) w0
      exact le_trans (by norm_num) (this.trans T.1)
    · have := mul_le_mul k11 tt.2 (le_trans (by positivity) tt.1) (by norm_num)
      exact T.2.trans (this.trans (by norm_num))
  have Sv : 3 / 10 ^ 19 ≤ (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t)).val ∧
      (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t)).val ≤ 5 := by
    rw [pow_two] at S
    constructor
    · have := mul_le_mul k9 ss.1 (by positivity) w0
      exact le_trans (by norm_num) (this.trans S.1)
    · have := mul_le_mul k11 ss.2 (le_trans (by positivity) ss.1) (by norm_num)
      exact S.2.trans (this.trans (by norm_num))
  have ATv : 1 / 10 ^ 14 ≤ (M.mul_rn L0 L0).val * (M.mul_rn t t).val ∧
      (M.mul_rn L0 L0).val * (M.mul_rn t t).val ≤ 22000 :=
    ⟨le_trans (by norm_num) (mul_le_mul Av.1 Tv.1 (by positivity) (le_trans (by norm_num) Av.1)),
      (mul_le_mul Av.2 Tv.2 (le_trans (by positivity) Tv.1) (by norm_num)).trans (by norm_num)⟩
  have BSv : 1 / 10 ^ 26 ≤ (M.mul_rn rc rc).val * (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t)).val ∧
      (M.mul_rn rc rc).val * (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t)).val ≤ 10 ^ 7 :=
    ⟨le_trans (by norm_num) (mul_le_mul Bv.1 Sv.1 (by positivity) (le_trans (by positivity) Bv.1)),
      (mul_le_mul Bv.2 Sv.2 (le_trans (by positivity) Sv.1) (by positivity)).trans (by norm_num)⟩
  obtain ⟨Xf, X⟩ := rs_prod M Af Tf (le_trans (by norm_num) ATv.1) (ATv.2.trans (by norm_num))
  obtain ⟨Yf, Y⟩ := rs_prod M Bf Sf (le_trans (by norm_num) BSv.1) (BSv.2.trans (by norm_num))
  have Xr := rs_in_trans X AT w0 (by linarith)
  have Yr := rs_in_trans Y BS w0 (by linarith)
  have Xv : 1 / 10 ^ 15 ≤ (M.mul_rn (M.mul_rn L0 L0) (M.mul_rn t t)).val ∧
      (M.mul_rn (M.mul_rn L0 L0) (M.mul_rn t t)).val ≤ 30000 := by
    constructor
    · have := mul_le_mul k9 ATv.1 (by positivity) w0
      exact le_trans (by norm_num) (this.trans X.1)
    · have := mul_le_mul k11 ATv.2 (le_trans (by positivity) ATv.1) (by norm_num)
      exact X.2.trans (this.trans (by norm_num))
  have Yv : 0 ≤ (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t))).val ∧
      (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t))).val ≤ 2 * 10 ^ 7 := by
    constructor
    · exact le_trans (mul_nonneg w0 (le_trans (by positivity) BSv.1)) Y.1
    · have := mul_le_mul k11 BSv.2 (le_trans (by positivity) BSv.1) (by norm_num)
      exact Y.2.trans (this.trans (by norm_num))
  set x := (M.mul_rn (M.mul_rn L0 L0) (M.mul_rn t t)).val with hx
  set y := (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t))).val with hy
  have xylo : 1 / 10 ^ 15 ≤ x + y := le_trans Xv.1 (le_add_of_nonneg_right Yv.1)
  have xyhi : x + y ≤ 3 * 10 ^ 7 := by norm_num at Xv Yv ⊢; linarith [Xv.2, Yv.2]
  obtain ⟨Wf, W⟩ := rs_plus M Xf Yf (by rw [← hx, ← hy]; exact le_trans (by norm_num) xylo)
    (by rw [← hx, ← hy]; exact xyhi.trans (by norm_num))
  rw [← hx, ← hy] at W
  have wv : w.val = (M.add_rn (M.mul_rn (M.mul_rn L0 L0) (M.mul_rn t t))
    (M.mul_rn (M.mul_rn rc rc) (M.mul_rn (M.sub_rn float64One t) (M.sub_rn float64One t)))).val := rfl
  rw [← wv] at W
  -- together
  have sum := rs_in_add Xr Yr
  have all := rs_in_trans W sum w0 (by linarith)
  have dhat := rs_dhat L1 L2 (le_trans (by norm_num) r1) r2 τ0 τ1 (h.trans h12) es
  have c0 : 0 ≤ (1 - u) * ((1 - u) * ((1 - u) * (1 - u))) := mul_nonneg w0 (mul_nonneg w0 (mul_nonneg w0 w0))
  have c1 : 0 ≤ (1 + u) * ((1 + u) * ((1 + u) * (1 + u))) := by positivity
  have all2 := rs_in_trans all dhat c0 c1
  have D0 : 0 < D := by
    have τp : 0 < τ := lt_of_lt_of_le (by norm_num) τ0
    have a : 0 < L0.val := lt_of_lt_of_le (by norm_num) L1
    have : 0 < L0.val ^ 2 * τ ^ 2 := mul_pos (pow_pos a 2) (pow_pos τp 2)
    exact add_pos_of_pos_of_nonneg this (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have pw : ∀ k : ℝ, 0 ≤ k → k ≤ 1 / 10 ^ 14 → 1 - 4 * k ≤ (1 - k) * ((1 - k) * ((1 - k) * (1 - k))) ∧
      (1 + k) * ((1 + k) * ((1 + k) * (1 + k))) ≤ 1 + 5 * k := by
    intro k k0 k1
    constructor
    · have h := one_add_mul_le_pow (a := -k) (by linarith [show (1 : ℝ) / 10 ^ 14 ≤ 2 by norm_num]) 4
      rw [← sub_eq_add_neg] at h
      refine le_trans (le_of_eq (by push_cast; ring)) (h.trans (le_of_eq (by ring)))
    · have k2 : k * k ≤ k * (1 / 100) := mul_le_mul_of_nonneg_left (k1.trans (by norm_num)) k0
      have k3 : k * k * k ≤ k * (1 / 100) := by
        have := mul_le_mul_of_nonneg_left (show k ≤ 1 from k1.trans (by norm_num)) (mul_nonneg k0 k0)
        linarith
      have k4 : k * k * k * k ≤ k * (1 / 100) := by
        have := mul_le_mul_of_nonneg_left (show k ≤ 1 from k1.trans (by norm_num)) (mul_nonneg (mul_nonneg k0 k0) k0)
        linarith
      have e : (1 + k) * ((1 + k) * ((1 + k) * (1 + k)))
          = 1 + 4 * k + 6 * (k * k) + 4 * (k * k * k) + k * k * k * k := by ring
      rw [e]; linarith
  have p := pw u u0.le (u8.trans (by norm_num))
  have fin : rs_in (1 - 1 / 10 ^ 6) (1 + 1 / 10 ^ 6) w.val D := by
    refine rs_in_mono all2 D0.le ?_ ?_
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right p.1 (by norm_num))
      have : u * 4 ≤ 4 / 10 ^ 15 := by linarith
      norm_num at this ⊢; linarith
    · refine le_trans (mul_le_mul_of_nonneg_right p.2 (by positivity)) ?_
      have : 5 * u ≤ 5 / 10 ^ 15 := by linarith
      have h2 := mul_le_mul_of_nonneg_right (show 1 + 5 * u ≤ 1 + 5 / 10 ^ 15 by linarith)
        (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 7 by positivity)
      exact h2.trans (by norm_num)
  have wlo : 1 / 10 ^ 16 ≤ w.val := by
    have := mul_le_mul k9 xylo (by positivity) w0
    exact le_trans (by norm_num) (this.trans W.1)
  have whi : w.val ≤ 10 ^ 8 := by
    have := mul_le_mul k11 xyhi (le_trans (by positivity) xylo) (by norm_num)
    exact W.2.trans (this.trans (by norm_num))
  refine ⟨Wf, abs_le.2 ?_, le_trans (by norm_num) wlo, whi.trans (by norm_num), D0⟩
  have f1 := fin.1
  have f2 := fin.2
  constructor <;> linarith

/-- `-x`, formed as `0 - x`, is exact. -/
private lemma rs_neg (M : ArithModel) {x : Float64Val} (xf : x.IsFin) (h : |x.val| ≤ 2 ^ 80) :
    (M.sub_rn float64Zero x).IsFin ∧ (M.sub_rn float64Zero x).val = -x.val := by
  have z : float64Zero.val = 0 := rfl
  obtain ⟨f, v⟩ := rs_sub M (a := float64Zero) (b := x) trivial xf (by
    rw [z, zero_sub, abs_neg]; exact h.trans (by norm_num))
  refine ⟨f, ?_⟩
  have d : IsFloat64Unbounded (-x.val) := by
    obtain ⟨n, e, hn, he, hx⟩ := isFloat64Unbounded_val xf
    exact ⟨-n, e, by rwa [abs_neg], he, by rw [hx]; push_cast; ring⟩
  rw [v, z, zero_sub, rn_of_unbounded M d]

private lemma rs_min (a b : Float64Val) (af : a.IsFin) (bf : b.IsFin) :
    (range_summary.fmin a b).IsFin ∧ (range_summary.fmin a b).val ≤ a.val ∧ (range_summary.fmin a b).val ≤ b.val ∧
    (range_summary.fmax a b).IsFin ∧ a.val ≤ (range_summary.fmax a b).val ∧ b.val ≤ (range_summary.fmax a b).val ∧
    (∀ c, |a.val| ≤ c → |b.val| ≤ c → |(range_summary.fmin a b).val| ≤ c ∧ |(range_summary.fmax a b).val| ≤ c) := by
  unfold range_summary.fmin range_summary.fmax
  split_ifs with h
  · exact ⟨af, le_rfl, h, bf, h, le_rfl, fun c x y => ⟨x, y⟩⟩
  · exact ⟨bf, le_of_not_ge h, le_rfl, af, le_rfl, le_of_not_ge h, fun c x y => ⟨y, x⟩⟩

/-- The least value of `L² t² + r² (1-t)²`. -/
private lemma rs_quad {L r : ℝ} (h : 0 < L ^ 2 + r ^ 2) (t : ℝ) :
    L ^ 2 * t ^ 2 + r ^ 2 * (1 - t) ^ 2
      = L ^ 2 * r ^ 2 / (L ^ 2 + r ^ 2) + (L ^ 2 + r ^ 2) * (t - r ^ 2 / (L ^ 2 + r ^ 2)) ^ 2 := by
  field_simp
  ring

/-- Line 433: `t_mind` as computed. -/
private lemma rs_tmind (M : ArithModel) {L0 rc : Float64Val} (Lf : L0.IsFin) (rf : rc.IsFin) (L1 : 10 ≤ L0.val)
    (L2 : L0.val ≤ 100) (r1 : 1 / 1000 ≤ rc.val) (r2 : rc.val ≤ 1000) :
    let m := range_summary.t_mind M L0 rc
    let ts := rc.val ^ 2 / (L0.val ^ 2 + rc.val ^ 2)
    m.IsFin ∧ |m.val - ts| ≤ 6 * u * ts ∧ 9 / 10 ^ 12 ≤ m.val ∧ m.val ≤ 1 - 8 / 10 ^ 5 := by
  intro m ts
  have u0 := u_pos
  have u8 : u ≤ 1 / 10 ^ 15 := by rw [rs_u]; norm_num
  obtain ⟨Af, A, Bf, B, Lb, rlo, rhi⟩ := rs_squares M Lf rf L1 L2 r1 r2
  set L := L0.val with hL
  set r := rc.val with hr
  have w0 : 0 ≤ 1 - u := by linarith
  have k9 : 9 / 10 ≤ 1 - u := by linarith
  have k11 : 1 + u ≤ 11 / 10 := by linarith
  set a := (M.mul_rn L0 L0).val with ha
  set b := (M.mul_rn rc rc).val with hb
  have E0 : 0 < L ^ 2 + r ^ 2 := by linarith [Lb.1, sq_nonneg r]
  have av : 90 ≤ a ∧ a ≤ 11000 := by
    constructor
    · have := mul_le_mul k9 Lb.1 (by norm_num) w0
      exact le_trans (by norm_num) (this.trans A.1)
    · have := mul_le_mul k11 Lb.2 (sq_nonneg _) (by norm_num)
      exact A.2.trans (this.trans (by norm_num))
  have bv : 9 / 10 ^ 7 ≤ b ∧ b ≤ 2 * 10 ^ 6 := by
    constructor
    · have := mul_le_mul k9 rlo (by positivity) w0
      exact le_trans (by norm_num) (this.trans B.1)
    · have := mul_le_mul k11 rhi (sq_nonneg _) (by norm_num)
      exact B.2.trans (this.trans (by norm_num))
  have abv : 90 ≤ a + b ∧ a + b ≤ 3 * 10 ^ 6 := by
    have h0 : (0 : ℝ) ≤ b := le_trans (by positivity) bv.1
    refine ⟨le_trans av.1 (le_add_of_nonneg_right h0), ?_⟩
    norm_num at av bv ⊢; linarith [av.2, bv.2]
  obtain ⟨Sf, S⟩ := rs_plus M Af Bf (by rw [← ha, ← hb]; exact le_trans (by norm_num) abv.1)
    (by rw [← ha, ← hb]; exact abv.2.trans (by norm_num))
  rw [← ha, ← hb] at S
  set c := (M.add_rn (M.mul_rn L0 L0) (M.mul_rn rc rc)).val with hc
  have cr := rs_in_trans S (rs_in_add A B) w0 (by linarith)
  have cv : 80 ≤ c ∧ c ≤ 4 * 10 ^ 6 := by
    constructor
    · have := mul_le_mul k9 abv.1 (by norm_num) w0
      exact le_trans (by norm_num) (this.trans S.1)
    · have := mul_le_mul k11 abv.2 (le_trans (by norm_num) abv.1) (by norm_num)
      exact S.2.trans (this.trans (by norm_num))
  have cp : 0 < c := lt_of_lt_of_le (by norm_num) cv.1
  set q := b / c with hq
  have qc : q * c = b := div_mul_cancel₀ _ cp.ne'
  have q0 : 1 / 10 ^ 14 ≤ q := by
    rw [hq, le_div_iff₀ cp]
    have := mul_le_mul_of_nonneg_left cv.2 (show (0 : ℝ) ≤ 1 / 10 ^ 14 by positivity)
    exact this.trans (le_trans (by norm_num) bv.1)
  have q2 : q ≤ 30000 := by
    rw [hq, div_le_iff₀ cp]
    have h1 := mul_le_mul_of_nonneg_left cv.1 (show (0 : ℝ) ≤ 30000 by norm_num)
    exact bv.2.trans (le_trans (by norm_num) h1)
  have qp : 0 < q := lt_of_lt_of_le (by norm_num) q0
  obtain ⟨mf, mv⟩ := rs_div M Bf Sf (by rw [← hc]; exact cp.ne') (by
    rw [← hb, ← hc, ← hq, abs_of_nonneg qp.le]; exact q2.trans (by norm_num))
  rw [← hb, ← hc, ← hq] at mv
  have mv' : m.val = M.rn q := mv
  have me := rs_in_rn M (x := q) (le_trans (by norm_num) q0)
  rw [← mv'] at me
  have T0 : 0 < ts := div_pos (lt_of_lt_of_le (by norm_num) rlo) E0
  have tsE : ts * (L ^ 2 + r ^ 2) = r ^ 2 := div_mul_cancel₀ _ E0.ne'
  have qlo : (1 - 4 * u) * ts ≤ q := by
    rw [hq, le_div_iff₀ cp]
    have h1 := mul_le_mul_of_nonneg_left cr.2 (mul_nonneg (show 0 ≤ 1 - 4 * u by linarith) T0.le)
    refine h1.trans (le_trans ?_ B.1)
    have k : (1 - 4 * u) * ((1 + u) * (1 + u)) ≤ 1 - u := by
      have e : (1 - 4 * u) * ((1 + u) * (1 + u)) = 1 - 2 * u - 7 * (u * u) - 4 * (u * u * u) := by ring
      have h2 := mul_nonneg u0.le u0.le
      rw [e]; linarith [mul_nonneg h2 u0.le]
    have := mul_le_mul_of_nonneg_right k (sq_nonneg r)
    have e : (1 - 4 * u) * ts * ((1 + u) * (1 + u) * (L ^ 2 + r ^ 2))
        = (1 - 4 * u) * ((1 + u) * (1 + u)) * (ts * (L ^ 2 + r ^ 2)) := by ring
    rw [e, tsE]; exact this
  have qhi : q ≤ (1 + 4 * u) * ts := by
    rw [hq, div_le_iff₀ cp]
    have h1 := mul_le_mul_of_nonneg_left cr.1 (mul_nonneg (show 0 ≤ 1 + 4 * u by linarith) T0.le)
    refine B.2.trans (le_trans ?_ h1)
    have k : 1 + u ≤ (1 + 4 * u) * ((1 - u) * (1 - u)) := by
      have e : (1 + 4 * u) * ((1 - u) * (1 - u)) = 1 + 2 * u - 7 * (u * u) + 4 * (u * u * u) := by ring
      have h2 := mul_nonneg u0.le u0.le
      have h3 : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (u8.trans (by norm_num)) u0.le
      rw [e]; linarith [mul_nonneg h2 u0.le]
    have := mul_le_mul_of_nonneg_right k (sq_nonneg r)
    have e : (1 + 4 * u) * ts * ((1 - u) * (1 - u) * (L ^ 2 + r ^ 2))
        = (1 + 4 * u) * ((1 - u) * (1 - u)) * (ts * (L ^ 2 + r ^ 2)) := by ring
    rw [e, tsE]; exact this
  have mts : |m.val - ts| ≤ 6 * u * ts := by
    have lo : (1 - 6 * u) * ts ≤ m.val := by
      refine le_trans ?_ me.1
      have h1 := mul_le_mul_of_nonneg_left qlo w0
      refine le_trans ?_ h1
      have k : 1 - 6 * u ≤ (1 - u) * (1 - 4 * u) := by
        have e : (1 - u) * (1 - 4 * u) = 1 - 5 * u + 4 * (u * u) := by ring
        rw [e]; linarith [mul_nonneg u0.le u0.le]
      have := mul_le_mul_of_nonneg_right k T0.le
      linarith
    have hi : m.val ≤ (1 + 6 * u) * ts := by
      refine me.2.trans ?_
      have h1 := mul_le_mul_of_nonneg_left qhi (show 0 ≤ 1 + u by linarith)
      refine h1.trans ?_
      have k : (1 + u) * (1 + 4 * u) ≤ 1 + 6 * u := by
        have e : (1 + u) * (1 + 4 * u) = 1 + 5 * u + 4 * (u * u) := by ring
        have h3 : u * u ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (u8.trans (by norm_num)) u0.le
        rw [e]; linarith
      have := mul_le_mul_of_nonneg_right k T0.le
      linarith
    rw [abs_le]; constructor <;> linarith
  have tslo : 1 / 10 ^ 11 ≤ ts := by
    rw [show ts = r ^ 2 / (L ^ 2 + r ^ 2) from rfl, le_div_iff₀ E0]
    have h1 := mul_le_mul_of_nonneg_left Lb.2 (show (0 : ℝ) ≤ 1 / 10 ^ 11 by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 10 ^ 11 ≤ 1 / 2 by norm_num) (sq_nonneg r)
    have h3 : (1 : ℝ) / 10 ^ 11 * 10 ^ 4 ≤ 1 / 2 * (1 / 10 ^ 6) := by norm_num
    linarith
  have tshi : ts ≤ 1 - 9 / 10 ^ 5 := by
    rw [show ts = r ^ 2 / (L ^ 2 + r ^ 2) from rfl, div_le_iff₀ E0]
    have h1 := mul_le_mul_of_nonneg_left Lb.1 (show (0 : ℝ) ≤ 1 - 9 / 10 ^ 5 by norm_num)
    have h2 := mul_le_mul_of_nonneg_left rhi (show (0 : ℝ) ≤ 9 / 10 ^ 5 by positivity)
    have h3 : (9 : ℝ) / 10 ^ 5 * 10 ^ 6 ≤ (1 - 9 / 10 ^ 5) * 100 := by norm_num
    linarith
  have m' := abs_le.1 mts
  have u6 : 6 * u * ts ≤ 1 / 10 ^ 14 := by
    have h1 : ts ≤ 1 := by
      have : (0 : ℝ) ≤ 9 / 10 ^ 5 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * u by linarith)
    linarith [show 6 * u ≤ 1 / 10 ^ 14 by rw [rs_u]; norm_num]
  refine ⟨mf, mts, ?_, ?_⟩
  · have : 9 / 10 ^ 12 + 1 / 10 ^ 14 ≤ (1 : ℝ) / 10 ^ 11 := by norm_num
    linarith [m'.1]
  · have : (1 : ℝ) - 9 / 10 ^ 5 + 1 / 10 ^ 14 ≤ 1 - 8 / 10 ^ 5 := by norm_num
    linarith [m'.2]

/-- Lines 433 and 465: the value of `d` at `t_mind`, as computed. -/
private lemma rs_mind (M : ArithModel) {L0 rc sq : Float64Val} (Lf : L0.IsFin) (rf : rc.IsFin) (L1 : 10 ≤ L0.val)
    (L2 : L0.val ≤ 100) (r1 : 1 / 1000 ≤ rc.val) (r2 : rc.val ≤ 1000) :
    let m := range_summary.t_mind M L0 rc
    let s := M.sub_rn float64One m
    s.IsFin ∧ |s.val| ≤ 1 ∧
      (sq ∈ Lib.approx s.IsFin (5 * u) u (s.val ^ 2) →
        let w := range_summary.d_mind M L0 rc sq
        let D := L0.val ^ 2 * m.val ^ 2 + rc.val ^ 2 * (1 - m.val) ^ 2
        w.IsFin ∧ |w.val - D| ≤ 1 / 10 ^ 6 * D ∧ 1 / 2 ^ 100 ≤ w.val ∧ w.val ≤ 2 ^ 100 ∧ 0 < D) := by
  intro m s
  have u0 := u_pos
  have u8 : u ≤ 1 / 10 ^ 15 := by rw [rs_u]; norm_num
  obtain ⟨mf, _, mlo, mhi⟩ := rs_tmind M Lf rf L1 L2 r1 r2
  obtain ⟨Af, A, Bf, B, Lb, rlo, rhi⟩ := rs_squares M Lf rf L1 L2 r1 r2
  change m.IsFin at mf
  change 9 / 10 ^ 12 ≤ m.val at mlo
  change m.val ≤ 1 - 8 / 10 ^ 5 at mhi
  have w0 : 0 ≤ 1 - u := by linarith
  have k9 : 9 / 10 ≤ 1 - u := by linarith
  have k11 : 1 + u ≤ 11 / 10 := by linarith
  have mp : 0 < m.val := lt_of_lt_of_le (by positivity) mlo
  have e8 : (0 : ℝ) ≤ 8 / 10 ^ 5 := by positivity
  have m1 : m.val ≤ 1 := by linarith
  have σ0 : 8 / 10 ^ 5 ≤ 1 - m.val := by linarith
  have s1 : |1 - m.val| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨sf, sv⟩ := rs_sub M (a := float64One) (b := m) trivial mf (by
    change |1 - m.val| ≤ 2 ^ 90
    exact s1.trans (by norm_num))
  have sv' : s.val = M.rn (1 - m.val) := sv
  have se := rs_in_rn M (x := 1 - m.val) (le_trans (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 8 / 10 ^ 5) σ0)
  rw [← sv'] at se
  have slo : 7 / 10 ^ 5 ≤ s.val := by
    have := mul_le_mul k9 σ0 e8 w0
    exact le_trans (by norm_num) (this.trans se.1)
  have sp : 0 < s.val := lt_of_lt_of_le (by positivity) slo
  have shi : s.val ≤ 1 := by
    have h1 := rn_mono M (show 1 - m.val ≤ 1 by linarith)
    rw [rn_one] at h1
    rw [sv']; exact h1
  refine ⟨sf, abs_le.2 ⟨by linarith, shi⟩, fun hsq => ?_⟩
  intro w D
  have s2lo : 49 / 10 ^ 10 ≤ s.val ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) slo 2
    exact le_trans (by norm_num) this
  have s2hi : s.val ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ sp.le shi 2
    rwa [one_pow] at this
  obtain ⟨qf, qe⟩ := hsq sf (by
    rw [abs_of_nonneg (sq_nonneg _)]
    have : (2 : ℝ) ≤ omegaMax := two_le_omegaMax
    linarith)
  rw [abs_of_nonneg (sq_nonneg s.val)] at qe
  have sqc : rs_in (1 - 1 / 10 ^ 7) (1 + 1 / 10 ^ 7) sq.val (s.val ^ 2) := by
    have h1 : 5 * u + u / (49 / 10 ^ 10) ≤ 1 / 10 ^ 7 := by rw [rs_u]; norm_num
    have h2 : u ≤ u / (49 / 10 ^ 10) * s.val ^ 2 := by
      have := mul_le_mul_of_nonneg_left s2lo (show 0 ≤ u / (49 / 10 ^ 10) by positivity)
      rwa [div_mul_cancel₀ _ (by positivity : (49 : ℝ) / 10 ^ 10 ≠ 0)] at this
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s.val)
    have h4 := abs_le.1 (show |sq.val - s.val ^ 2| ≤ 1 / 10 ^ 7 * s.val ^ 2 by linarith)
    constructor <;> linarith [h4.1, h4.2]
  have sqv : 4 / 10 ^ 9 ≤ sq.val ∧ sq.val ≤ 2 := by
    constructor
    · refine le_trans ?_ sqc.1
      have := mul_le_mul_of_nonneg_left s2lo (show (0 : ℝ) ≤ 1 - 1 / 10 ^ 7 by norm_num)
      exact le_trans (by norm_num) this
    · refine sqc.2.trans ?_
      have := mul_le_mul_of_nonneg_left s2hi (show (0 : ℝ) ≤ 1 + 1 / 10 ^ 7 by positivity)
      exact this.trans (by norm_num)
  set a := (M.mul_rn L0 L0).val with ha
  set b := (M.mul_rn rc rc).val with hb
  have av : 90 ≤ a ∧ a ≤ 11000 := by
    constructor
    · have := mul_le_mul k9 Lb.1 (by norm_num) w0
      exact le_trans (by norm_num) (this.trans A.1)
    · have := mul_le_mul k11 Lb.2 (sq_nonneg _) (by norm_num)
      exact A.2.trans (this.trans (by norm_num))
  have bv : 9 / 10 ^ 7 ≤ b ∧ b ≤ 2 * 10 ^ 6 := by
    constructor
    · have := mul_le_mul k9 rlo (by positivity) w0
      exact le_trans (by norm_num) (this.trans B.1)
    · have := mul_le_mul k11 rhi (sq_nonneg _) (by norm_num)
      exact B.2.trans (this.trans (by norm_num))
  have a0 : (0 : ℝ) ≤ a := le_trans (by norm_num) av.1
  have b0 : (0 : ℝ) ≤ b := le_trans (by positivity) bv.1
  -- the four products and the sum
  have am : 1 / 10 ^ 10 ≤ a * m.val ∧ a * m.val ≤ 11000 :=
    ⟨le_trans (by norm_num) (mul_le_mul av.1 mlo (by positivity) a0),
      (mul_le_mul av.2 m1 mp.le (by norm_num)).trans (by norm_num)⟩
  obtain ⟨p1f, p1⟩ := rs_prod M Af mf (by rw [← ha]; exact le_trans (by norm_num) am.1)
    (by rw [← ha]; exact am.2.trans (by norm_num))
  rw [← ha] at p1
  set c := (M.mul_rn (M.mul_rn L0 L0) m).val with hc
  have cv : 9 / 10 ^ 11 ≤ c ∧ c ≤ 13000 := by
    constructor
    · have := mul_le_mul k9 am.1 (by positivity) w0
      exact le_trans (by norm_num) (this.trans p1.1)
    · have := mul_le_mul k11 am.2 (le_trans (by positivity) am.1) (by norm_num)
      exact p1.2.trans (this.trans (by norm_num))
  have c0 : (0 : ℝ) ≤ c := le_trans (by positivity) cv.1
  have cm : 1 / 10 ^ 22 ≤ c * m.val ∧ c * m.val ≤ 13000 :=
    ⟨le_trans (by norm_num) (mul_le_mul cv.1 mlo (by positivity) c0),
      (mul_le_mul cv.2 m1 mp.le (by norm_num)).trans (by norm_num)⟩
  obtain ⟨p2f, p2⟩ := rs_prod M p1f mf (by rw [← hc]; exact le_trans (by norm_num) cm.1)
    (by rw [← hc]; exact cm.2.trans (by norm_num))
  rw [← hc] at p2
  have bs : 1 / 10 ^ 17 ≤ b * sq.val ∧ b * sq.val ≤ 4 * 10 ^ 6 :=
    ⟨le_trans (by norm_num) (mul_le_mul bv.1 sqv.1 (by positivity) b0),
      (mul_le_mul bv.2 sqv.2 (le_trans (by positivity) sqv.1) (by positivity)).trans (by norm_num)⟩
  obtain ⟨p3f, p3⟩ := rs_prod M Bf qf (by rw [← hb]; exact le_trans (by norm_num) bs.1)
    (by rw [← hb]; exact bs.2.trans (by norm_num))
  rw [← hb] at p3
  set x := (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) m) m).val with hx
  set y := (M.mul_rn (M.mul_rn rc rc) sq).val with hy
  have xv : 9 / 10 ^ 23 ≤ x ∧ x ≤ 15000 := by
    constructor
    · have := mul_le_mul k9 cm.1 (by positivity) w0
      exact le_trans (by norm_num) (this.trans p2.1)
    · have := mul_le_mul k11 cm.2 (le_trans (by positivity) cm.1) (by norm_num)
      exact p2.2.trans (this.trans (by norm_num))
  have yv : 0 ≤ y ∧ y ≤ 5 * 10 ^ 6 := by
    constructor
    · exact le_trans (mul_nonneg w0 (le_trans (by positivity) bs.1)) p3.1
    · have := mul_le_mul k11 bs.2 (le_trans (by positivity) bs.1) (by norm_num)
      exact p3.2.trans (this.trans (by norm_num))
  have xylo : 9 / 10 ^ 23 ≤ x + y := le_trans xv.1 (le_add_of_nonneg_right yv.1)
  have xyhi : x + y ≤ 6 * 10 ^ 6 := by norm_num at xv yv ⊢; linarith [xv.2, yv.2]
  obtain ⟨wf, W⟩ := rs_plus M p2f p3f (by rw [← hx, ← hy]; exact le_trans (by norm_num) xylo)
    (by rw [← hx, ← hy]; exact xyhi.trans (by norm_num))
  rw [← hx, ← hy] at W
  have wv : w.val = (M.add_rn (M.mul_rn (M.mul_rn (M.mul_rn L0 L0) m) m) (M.mul_rn (M.mul_rn rc rc) sq)).val := rfl
  rw [← wv] at W
  -- against the exact value
  have c1 : 0 ≤ (1 - u) * (1 - u) := mul_nonneg w0 w0
  have d1 : 0 ≤ (1 + u) * (1 + u) := by positivity
  have r1' : rs_in ((1 - u) * (1 - u)) ((1 + u) * (1 + u)) c (L0.val ^ 2 * m.val) := by
    have h := rs_in_mul A (rs_in_self m.val) (sq_nonneg _) mp.le w0 zero_le_one
    rw [mul_one, mul_one] at h
    exact rs_in_trans p1 h w0 (by linarith)
  have r2' : rs_in ((1 - u) * ((1 - u) * (1 - u))) ((1 + u) * ((1 + u) * (1 + u))) x
      (L0.val ^ 2 * m.val ^ 2) := by
    have h := rs_in_mul r1' (rs_in_self m.val) (mul_nonneg (sq_nonneg _) mp.le) mp.le c1 zero_le_one
    rw [mul_one, mul_one] at h
    have h' := rs_in_trans p2 h w0 (by linarith)
    rw [show L0.val ^ 2 * m.val * m.val = L0.val ^ 2 * m.val ^ 2 by ring] at h'
    exact h'
  have s2 : rs_in ((1 - u) * (1 - u)) ((1 + u) * (1 + u)) (s.val ^ 2) ((1 - m.val) ^ 2) := by
    have z : (0 : ℝ) ≤ 1 - m.val := le_trans e8 σ0
    have h := rs_in_mul se se z z w0 w0
    rw [pow_two s.val, pow_two (1 - m.val)]
    exact h
  have r3 : rs_in ((1 - u) * ((1 - u) * ((1 - 1 / 10 ^ 7) * ((1 - u) * (1 - u)))))
      ((1 + u) * ((1 + u) * ((1 + 1 / 10 ^ 7) * ((1 + u) * (1 + u))))) y (rc.val ^ 2 * (1 - m.val) ^ 2) := by
    have c7 : (0 : ℝ) ≤ 1 - 1 / 10 ^ 7 := by norm_num
    have h := rs_in_trans sqc s2 c7 (by positivity)
    have h2 := rs_in_mul B h (sq_nonneg _) (sq_nonneg _) w0 (mul_nonneg c7 c1)
    have h3 := rs_in_trans p3 h2 w0 (by linarith)
    exact h3
  have D0 : 0 < D := by
    have a : 0 < L0.val := lt_of_lt_of_le (by norm_num) L1
    have : 0 < L0.val ^ 2 * m.val ^ 2 := mul_pos (pow_pos a 2) (pow_pos mp 2)
    exact add_pos_of_pos_of_nonneg this (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have num : ∀ k : ℝ, 0 ≤ k → k ≤ 1 / 10 ^ 15 →
      1 - 3 / 10 ^ 7 ≤ (1 - k) * ((1 - k) * ((1 - k) * (1 - k))) ∧
      (1 + k) * ((1 + k) * ((1 + k) * (1 + k))) ≤ 1 + 3 / 10 ^ 7 ∧
      1 - 3 / 10 ^ 7 ≤ (1 - k) * ((1 - k) * ((1 - k) * ((1 - 1 / 10 ^ 7) * ((1 - k) * (1 - k))))) ∧
      (1 + k) * ((1 + k) * ((1 + k) * ((1 + 1 / 10 ^ 7) * ((1 + k) * (1 + k))))) ≤ 1 + 3 / 10 ^ 7 := by
    intro k k0 k1
    have lo : 1 - 1 / 10 ^ 15 ≤ 1 - k := by linarith
    have hi : 1 + k ≤ 1 + 1 / 10 ^ 15 := by linarith
    have z : (0 : ℝ) ≤ 1 - 1 / 10 ^ 15 := by norm_num
    have z' : 0 ≤ 1 - k := z.trans lo
    have k' : 0 ≤ 1 + k := by linarith
    have c7 : (0 : ℝ) ≤ 1 - 1 / 10 ^ 7 := by norm_num
    have c7' : (0 : ℝ) ≤ 1 + 1 / 10 ^ 7 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine le_trans (show _ ≤ (1 - 1 / 10 ^ 15) * ((1 - 1 / 10 ^ 15) * ((1 - 1 / 10 ^ 15) * (1 - 1 / 10 ^ 15)))
        by norm_num) ?_
      gcongr
    · refine le_trans ?_ (show (1 + 1 / 10 ^ 15) * ((1 + 1 / 10 ^ 15) * ((1 + 1 / 10 ^ 15) * (1 + 1 / 10 ^ 15)))
        ≤ (1 + 3 / 10 ^ 7 : ℝ) by norm_num)
      gcongr
    · refine le_trans (show _ ≤ (1 - 1 / 10 ^ 15) * ((1 - 1 / 10 ^ 15) * ((1 - 1 / 10 ^ 15) * ((1 - 1 / 10 ^ 7)
        * ((1 - 1 / 10 ^ 15) * (1 - 1 / 10 ^ 15))))) by norm_num) ?_
      gcongr
    · refine le_trans ?_ (show (1 + 1 / 10 ^ 15) * ((1 + 1 / 10 ^ 15) * ((1 + 1 / 10 ^ 15) * ((1 + 1 / 10 ^ 7)
        * ((1 + 1 / 10 ^ 15) * (1 + 1 / 10 ^ 15))))) ≤ (1 + 3 / 10 ^ 7 : ℝ) by norm_num)
      gcongr
  obtain ⟨n1, n2, n3, n4⟩ := num u u0.le u8
  have r2'' : rs_in (1 - 3 / 10 ^ 7) (1 + 3 / 10 ^ 7) x (L0.val ^ 2 * m.val ^ 2) := by
    refine rs_in_mono r2' (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (n1.trans ?_) (le_trans ?_ n2)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right w0 (by linarith)) w0) w0
    · have h1 : (1 : ℝ) ≤ 1 + u := by linarith
      have z : 0 ≤ 1 + u := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right z h1) z) z
  have r3' : rs_in (1 - 3 / 10 ^ 7) (1 + 3 / 10 ^ 7) y (rc.val ^ 2 * (1 - m.val) ^ 2) := by
    have c7 : (0 : ℝ) ≤ 1 - 1 / 10 ^ 7 := by norm_num
    have z : 0 ≤ 1 + u := by linarith
    refine rs_in_mono r3 (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (n3.trans ?_) (le_trans ?_ n4)
    · exact mul_le_of_le_one_left (mul_nonneg w0 (mul_nonneg w0 (mul_nonneg c7 c1))) (by linarith)
    · exact le_mul_of_one_le_left (mul_nonneg z (mul_nonneg z (mul_nonneg (by positivity) d1))) (by linarith)
  have sum := rs_in_add r2'' r3'
  have all := rs_in_trans W sum w0 (by linarith)
  have fin : rs_in (1 - 1 / 10 ^ 6) (1 + 1 / 10 ^ 6) w.val D := by
    refine rs_in_mono all D0.le ?_ ?_
    · have h := mul_le_mul_of_nonneg_right (show 1 - 1 / 10 ^ 15 ≤ 1 - u by linarith)
        (show (0 : ℝ) ≤ 1 - 3 / 10 ^ 7 by norm_num)
      exact le_trans (by norm_num) h
    · have h := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1 + 1 / 10 ^ 15 by linarith)
        (show (0 : ℝ) ≤ 1 + 3 / 10 ^ 7 by positivity)
      exact h.trans (by norm_num)
  have wlo : 1 / 10 ^ 23 ≤ w.val := by
    have := mul_le_mul k9 xylo (by positivity) w0
    exact le_trans (by norm_num) (this.trans W.1)
  have whi : w.val ≤ 10 ^ 7 := by
    have := mul_le_mul k11 xyhi (le_trans (by positivity) xylo) (by norm_num)
    exact W.2.trans (this.trans (by norm_num))
  refine ⟨wf, abs_le.2 ?_, le_trans (by norm_num) wlo, whi.trans (by norm_num), D0⟩
  have f1 := fin.1
  have f2 := fin.2
  constructor <;> linarith

/-- The logarithm of a computed node. -/
private lemma rs_logt (M : ArithModel) {w l : Float64Val} {v : ℝ} :
      l ∈ range_summary.log2 w → w.IsFin → |w.val - v| ≤ 12 * u →
      7 / 10 ^ 8 ≤ v → v ≤ 1 → l.IsFin ∧ |l.val - Real.logb 2 v| ≤ 6 / 10 ^ 6 ∧ |l.val| ≤ 201 := by
  intro hl wf e v7 v1
  have u0 := u_pos
  have us : u ≤ 1 / 9000000000000000 := by rw [rs_u]; norm_num
  have h12 : 12 * u ≤ 14 / 10 ^ 16 := by rw [rs_u]; norm_num
  have v0 : 0 < v := lt_of_lt_of_le (by norm_num) v7
  have e' := abs_le.1 (e.trans h12)
  have e2 : |w.val - v| ≤ 3 / 10 ^ 8 * v := by
    refine (e.trans h12).trans ?_
    have := mul_le_mul_of_nonneg_left v7 (show (0 : ℝ) ≤ 3 / 10 ^ 8 by positivity)
    exact le_trans (by norm_num) this
  have lo : 1 / 2 ^ 100 ≤ w.val := by
    refine le_trans (show (1 : ℝ) / 2 ^ 100 ≤ 6 / 10 ^ 8 by norm_num) ?_
    norm_num at e' v7 ⊢; linarith [e'.1]
  have hi : w.val ≤ 2 ^ 100 := by
    refine le_trans ?_ (show (2 : ℝ) ≤ 2 ^ 100 by norm_num)
    norm_num at e' ⊢; linarith [e'.2]
  obtain ⟨f, g, k⟩ := rs_log hl wf v0 (by positivity) (by norm_num) e2 lo hi
  exact ⟨f, g.trans (by norm_num), k⟩

/-- The logarithm of `1 - t` at a computed node. -/
private lemma rs_logs (M : ArithModel) {w l : Float64Val} {v : ℝ} :
      l ∈ range_summary.log2 (M.sub_rn float64One w) → w.IsFin →
      |w.val - v| ≤ 12 * u → 7 / 10 ^ 8 ≤ v → v ≤ 1 - 7 / 10 ^ 10 →
      l.IsFin ∧ |l.val - Real.logb 2 (1 - v)| ≤ 6 / 10 ^ 6 ∧ |l.val| ≤ 201 := by
  intro hl wf e v7 v1
  have u0 := u_pos
  have us : u ≤ 1 / 9000000000000000 := by rw [rs_u]; norm_num
  have h12 : 12 * u ≤ 14 / 10 ^ 16 := by rw [rs_u]; norm_num
  have e' := abs_le.1 (e.trans h12)
  have w01 : |1 - w.val| ≤ 1 := by
    rw [abs_le]; norm_num at e' v7 v1 ⊢; constructor <;> linarith [e'.1, e'.2]
  obtain ⟨sf, sv⟩ := rs_sub M (a := float64One) (b := w) trivial wf (by
    change |1 - w.val| ≤ 2 ^ 90
    exact w01.trans (by norm_num))
  have sv' : (M.sub_rn float64One w).val = M.rn (1 - w.val) := sv
  have se := rs_abs M w01
  rw [← sv'] at se
  have sv7 : 7 / 10 ^ 10 ≤ 1 - v := by linarith
  have vp : 0 < 1 - v := lt_of_lt_of_le (by norm_num) sv7
  have d13 : |(M.sub_rn float64One w).val - (1 - v)| ≤ 13 * u := by
    have h1 := abs_sub_le (M.sub_rn float64One w).val (1 - w.val) (1 - v)
    have h2 : |1 - w.val - (1 - v)| ≤ 12 * u := by
      rw [show 1 - w.val - (1 - v) = -(w.val - v) by ring, abs_neg]; exact e
    have h4 : u / 2 ^ 100 ≤ 0 * u + u / 2 ^ 100 := by simp
    have h5 : u / 2 ^ 100 ≤ u / 2 ^ 100 := le_rfl
    have h6 : u * 1 + u / 2 ^ 100 + 12 * u ≤ 13 * u + u / 2 ^ 100 := by linarith
    have h7 : |(M.sub_rn float64One w).val - (1 - v)| ≤ 13 * u + u / 2 ^ 100 := by linarith
    have r := rs_rel M (x := 1 - w.val) (le_trans (show (1 : ℝ) / 2 ^ 200 ≤ 6 / 10 ^ 10 by norm_num) (by
      norm_num at e' sv7 ⊢; linarith [e'.2]))
    rw [← sv'] at r
    have w1 : u * (1 - w.val) ≤ u * (1 - v + 12 * u) := by
      refine mul_le_mul_of_nonneg_left ?_ u0.le
      linarith [(abs_le.1 h2).2]
    have w2 : 1 - v + 12 * u ≤ 1 := by
      have : 12 * u ≤ v := (h12.trans (le_trans (by norm_num) v7))
      linarith
    have w3 := mul_le_mul_of_nonneg_left w2 u0.le
    have := abs_sub_le (M.sub_rn float64One w).val (1 - w.val) (1 - v)
    linarith
  have e2 : |(M.sub_rn float64One w).val - (1 - v)| ≤ 22 / 10 ^ 7 * (1 - v) := by
    refine d13.trans ?_
    have h1 : 13 * u ≤ 22 / 10 ^ 7 * (7 / 10 ^ 10) := by rw [rs_u]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left sv7 (by positivity))
  have s' := abs_le.1 e2
  have lo : 1 / 2 ^ 100 ≤ (M.sub_rn float64One w).val := by
    refine le_trans (show (1 : ℝ) / 2 ^ 100 ≤ 6 / 10 ^ 10 by norm_num) ?_
    have h1 := mul_le_mul_of_nonneg_left sv7 (show (0 : ℝ) ≤ 1 - 22 / 10 ^ 7 by norm_num)
    refine le_trans (le_trans (by norm_num) h1) ?_
    linarith [s'.1]
  have hi : (M.sub_rn float64One w).val ≤ 2 ^ 100 := by
    refine le_trans ?_ (show (2 : ℝ) ≤ 2 ^ 100 by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (show 1 - v ≤ 1 by
      have : (0 : ℝ) ≤ 7 / 10 ^ 8 := by positivity
      linarith) (show (0 : ℝ) ≤ 22 / 10 ^ 7 by positivity)
    have : (22 : ℝ) / 10 ^ 7 ≤ 1 / 2 := by norm_num
    have : (0 : ℝ) ≤ 7 / 10 ^ 8 := by positivity
    linarith [s'.2]
  obtain ⟨f, g, k⟩ := rs_log hl sf vp (by positivity) (by norm_num) e2 lo hi
  exact ⟨f, g.trans (by norm_num), k⟩

/-- The logarithm of `1 - x²` at a computed node. -/
private lemma rs_logq (M : ArithModel) {w l : Float64Val} {v : ℝ} :
      l ∈ range_summary.log2 (M.sub_rn float64One (M.mul_rn w w)) → w.IsFin →
      |w.val - v| ≤ 12 * u → 0 ≤ v → v ≤ 1 → 3 / 10 ^ 8 ≤ 1 - v ^ 2 →
      l.IsFin ∧ |l.val - Real.logb 2 (1 - v ^ 2)| ≤ 6 / 10 ^ 6 ∧ |l.val| ≤ 201 := by
  intro hl wf e v0 v1 q8
  have u0 := u_pos
  have us : u ≤ 1 / 9000000000000000 := by rw [rs_u]; norm_num
  have h12 : 12 * u ≤ 14 / 10 ^ 16 := by rw [rs_u]; norm_num
  have e' := abs_le.1 (e.trans h12)
  have wb : |w.val| ≤ 1001 / 1000 := by
    rw [abs_le]; norm_num at e' ⊢; constructor <;> linarith [e'.1, e'.2]
  have sqe : |w.val * w.val - v ^ 2| ≤ 25 * u := by
    rw [show w.val * w.val - v ^ 2 = (w.val - v) * (w.val + v) by ring, abs_mul]
    have h2 : |w.val + v| ≤ 2 + 1 / 1000 := by
      have := abs_add_le w.val v
      rw [abs_of_nonneg v0] at this
      linarith
    have := mul_le_mul e h2 (abs_nonneg _) (by linarith)
    linarith
  have ww : |w.val * w.val| ≤ 1003 / 1000 := by
    rw [abs_mul]
    exact (mul_le_mul wb wb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨pf, pv⟩ := rs_mul M wf wf (ww.trans (by norm_num))
  have pe := rs_abs M ww
  rw [← pv] at pe
  have tiny : u / 2 ^ 100 ≤ u / 1000 := div_le_div_of_nonneg_left u0.le (by norm_num) (by norm_num)
  have pe2 : |(M.mul_rn w w).val - v ^ 2| ≤ 261 / 10 * u := by
    have := abs_sub_le (M.mul_rn w w).val (w.val * w.val) (v ^ 2)
    linarith
  have v2 : v ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ v0 v1 2; rwa [one_pow] at this
  have p01 : |1 - (M.mul_rn w w).val| ≤ 101 / 100 := by
    have h1 := abs_le.1 pe2
    have h2 : 261 / 10 * u ≤ 1 / 1000 := by linarith
    have h3 := sq_nonneg v
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  obtain ⟨sf, sv⟩ := rs_sub M (a := float64One) (b := M.mul_rn w w) trivial pf (by
    change |1 - (M.mul_rn w w).val| ≤ 2 ^ 90
    exact p01.trans (by norm_num))
  have sv' : (M.sub_rn float64One (M.mul_rn w w)).val = M.rn (1 - (M.mul_rn w w).val) := sv
  have se := rs_abs M p01
  rw [← sv'] at se
  have vp : 0 < 1 - v ^ 2 := lt_of_lt_of_le (by norm_num) q8
  have d28 : |(M.sub_rn float64One (M.mul_rn w w)).val - (1 - v ^ 2)| ≤ 28 * u := by
    have h1 := abs_sub_le (M.sub_rn float64One (M.mul_rn w w)).val (1 - (M.mul_rn w w).val) (1 - v ^ 2)
    have h2 : |1 - (M.mul_rn w w).val - (1 - v ^ 2)| ≤ 261 / 10 * u := by
      rw [show 1 - (M.mul_rn w w).val - (1 - v ^ 2) = -((M.mul_rn w w).val - v ^ 2) by ring, abs_neg]; exact pe2
    linarith
  have e2 : |(M.sub_rn float64One (M.mul_rn w w)).val - (1 - v ^ 2)| ≤ 2 / 10 ^ 7 * (1 - v ^ 2) := by
    refine d28.trans ?_
    have h1 : 28 * u ≤ 2 / 10 ^ 7 * (3 / 10 ^ 8) := by rw [rs_u]; norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left q8 (by positivity))
  have s' := abs_le.1 e2
  have lo : 1 / 2 ^ 100 ≤ (M.sub_rn float64One (M.mul_rn w w)).val := by
    refine le_trans (show (1 : ℝ) / 2 ^ 100 ≤ 2 / 10 ^ 8 by norm_num) ?_
    have h1 := mul_le_mul_of_nonneg_left q8 (show (0 : ℝ) ≤ 1 - 2 / 10 ^ 7 by norm_num)
    refine le_trans (le_trans (by norm_num) h1) ?_
    linarith [s'.1]
  have hi : (M.sub_rn float64One (M.mul_rn w w)).val ≤ 2 ^ 100 := by
    refine le_trans ?_ (show (2 : ℝ) ≤ 2 ^ 100 by norm_num)
    have h1 := mul_le_mul_of_nonneg_left (show 1 - v ^ 2 ≤ 1 by linarith [sq_nonneg v])
      (show (0 : ℝ) ≤ 2 / 10 ^ 7 by positivity)
    have : (2 : ℝ) / 10 ^ 7 ≤ 1 / 2 := by norm_num
    linarith [s'.2, sq_nonneg v]
  obtain ⟨f, g, k⟩ := rs_log hl sf vp (by positivity) (by norm_num) e2 lo hi
  exact ⟨f, g.trans (by norm_num), k⟩

/-- Some computed entry of `ld` is not above the value of `log₂ d` at a point of the cell. -/
private lemma rs_low {L r τ τ0 τ1 n0 n1 m : ℝ} {ld0 ld1 lm : Float64Val} (L1 : 10 ≤ L) (L2 : L ≤ 100)
    (r1 : 1 / 1000 ≤ r) (r2 : r ≤ 1000) (τ00 : 0 < τ0) (τ11 : τ1 < 1) (hτ : τ ∈ Set.Icc τ0 τ1)
    (t0e : |n0 - τ0| ≤ 12 * u) (t1e : |n1 - τ1| ≤ 12 * u)
    (mts : |m - r ^ 2 / (L ^ 2 + r ^ 2)| ≤ 6 * u * (r ^ 2 / (L ^ 2 + r ^ 2)))
    (e_d0 : |ld0.val - Real.logb 2 (L ^ 2 * τ0 ^ 2 + r ^ 2 * (1 - τ0) ^ 2)| ≤ 595 / 10 ^ 8)
    (e_d1 : |ld1.val - Real.logb 2 (L ^ 2 * τ1 ^ 2 + r ^ 2 * (1 - τ1) ^ 2)| ≤ 595 / 10 ^ 8)
    (e_m : |lm.val - Real.logb 2 (L ^ 2 * m ^ 2 + r ^ 2 * (1 - m) ^ 2)| ≤ 3 / 2 * (1 / 10 ^ 6) + 2 / 10 ^ 10) :
    let X := Real.logb 2 (L ^ 2 * τ ^ 2 + r ^ 2 * (1 - τ) ^ 2) + 6 / 10 ^ 6
    (ld0.val ≤ X ∨ ld1.val ≤ X) ∨ ((n0 < m ∧ m < n1) ∧ lm.val ≤ X) := by
  intro X
  have u0 := u_pos
  have h12 : 12 * u ≤ 14 / 10 ^ 16 := by rw [rs_u]; norm_num
  have L0' : 0 < L := by linarith
  have r0 : 0 < r := lt_of_lt_of_le (by norm_num) r1
  set ts := r ^ 2 / (L ^ 2 + r ^ 2) with hts
  set D : ℝ → ℝ := fun t => L ^ 2 * t ^ 2 + r ^ 2 * (1 - t) ^ 2 with hD
  have S0 : 0 < L ^ 2 + r ^ 2 := by positivity
  set Ds := L ^ 2 * r ^ 2 / (L ^ 2 + r ^ 2) with hDs
  have quad : ∀ t, D t = Ds + (L ^ 2 + r ^ 2) * (t - ts) ^ 2 := fun t => rs_quad S0 t
  have Ds0 : 0 < Ds := by rw [hDs]; positivity
  have Dpos : ∀ t, 0 < D t := by
    intro t
    have := mul_nonneg S0.le (sq_nonneg (t - ts))
    rw [quad t]; linarith
  have Dmin : ∀ t, Ds ≤ D t := by
    intro t
    have := mul_nonneg S0.le (sq_nonneg (t - ts))
    rw [quad t]; linarith
  have mono : ∀ v w : ℝ, 0 < v → v ≤ w → Real.logb 2 v ≤ Real.logb 2 w :=
    fun v w h1 h2 => Real.logb_le_logb_of_le one_lt_two h1 h2
  change (ld0.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6 ∨ ld1.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6) ∨
    ((n0 < m ∧ m < n1) ∧ lm.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6)
  change |ld0.val - Real.logb 2 (D τ0)| ≤ 595 / 10 ^ 8 at e_d0
  change |ld1.val - Real.logb 2 (D τ1)| ≤ 595 / 10 ^ 8 at e_d1
  change |lm.val - Real.logb 2 (D m)| ≤ 3 / 2 * (1 / 10 ^ 6) + 2 / 10 ^ 10 at e_m
  have Dof : ∀ t v : ℝ, |t - ts| ≤ |v - ts| → D t ≤ D v := by
    intro t v h
    rw [quad t, quad v]
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at this
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this S0.le)
  -- the end points are above the values of all points
  have up : D τ ≤ D τ0 ∨ D τ ≤ D τ1 := by
    rcases le_total τ ts with h | h
    · left
      refine Dof _ _ ?_
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hτ.1])]
      linarith [hτ.1]
    · right
      refine Dof _ _ ?_
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hτ.2])]
      linarith [hτ.2]
  have high : Real.logb 2 (D τ) - 6 / 10 ^ 6 ≤ ld0.val ∨ Real.logb 2 (D τ) - 6 / 10 ^ 6 ≤ ld1.val := by
    have c : (595 : ℝ) / 10 ^ 8 ≤ 6 / 10 ^ 6 := by norm_num
    rcases up with h | h
    · left
      linarith [mono _ _ (Dpos τ) h, (abs_le.1 e_d0).1]
    · right
      linarith [mono _ _ (Dpos τ) h, (abs_le.1 e_d1).1]
  -- some computed entry is not above the value at the point
  have viaEnd : ∀ (l : Float64Val) (v : ℝ), |l.val - Real.logb 2 (D v)| ≤ 595 / 10 ^ 8 → D v ≤ D τ →
      l.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6 := by
    intro l v e h
    have c : (595 : ℝ) / 10 ^ 8 ≤ 6 / 10 ^ 6 := by norm_num
    linarith [mono _ _ (Dpos v) h, (abs_le.1 e).2]
  have nearly : ∀ (l : Float64Val) (v : ℝ), |l.val - Real.logb 2 (D v)| ≤ 595 / 10 ^ 8 → |v - ts| ≤ 20 * u →
      l.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6 := by
    intro l v e h
    have h1 : (v - ts) ^ 2 ≤ (20 * u) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs] at this
    have small : (L ^ 2 + r ^ 2) * (20 * u) ^ 2 ≤ 1 / 10 ^ 10 * Ds := by
      rw [hDs, show 1 / 10 ^ 10 * (L ^ 2 * r ^ 2 / (L ^ 2 + r ^ 2))
          = (1 / 10 ^ 10 * (L ^ 2 * r ^ 2)) / (L ^ 2 + r ^ 2) by ring, le_div_iff₀ S0]
      have Lb : 100 ≤ L ^ 2 ∧ L ^ 2 ≤ 10 ^ 4 := by
        constructor
        · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) L1 2)
        · exact (pow_le_pow_left₀ L0'.le L2 2).trans (by norm_num)
      have rb : 1 / 10 ^ 6 ≤ r ^ 2 ∧ r ^ 2 ≤ 10 ^ 6 := by
        constructor
        · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) r1 2)
        · exact (pow_le_pow_left₀ r0.le r2 2).trans (by norm_num)
      have A : (L ^ 2 + r ^ 2) * (L ^ 2 + r ^ 2) ≤ 10 ^ 13 := by
        have h2 : L ^ 2 + r ^ 2 ≤ 1010000 := by norm_num at Lb rb ⊢; linarith [Lb.2, rb.2]
        exact (mul_le_mul h2 h2 S0.le (by norm_num)).trans (by norm_num)
      have B : 1 / 10 ^ 4 ≤ L ^ 2 * r ^ 2 := le_trans (by norm_num) (mul_le_mul Lb.1 rb.1 (by norm_num) (sq_nonneg L))
      have k : 10 ^ 13 * (20 * u) ^ 2 ≤ 1 / 10 ^ 10 * (1 / 10 ^ 4) := by rw [rs_u]; norm_num
      have h3 := mul_le_mul_of_nonneg_right A (sq_nonneg (20 * u))
      have h4 := mul_le_mul_of_nonneg_left B (show (0 : ℝ) ≤ 1 / 10 ^ 10 by positivity)
      have e' : (L ^ 2 + r ^ 2) * (20 * u) ^ 2 * (L ^ 2 + r ^ 2)
          = (L ^ 2 + r ^ 2) * (L ^ 2 + r ^ 2) * (20 * u) ^ 2 := by ring
      linarith
    have Dv : D v ≤ (1 + 1 / 10 ^ 10) * Ds := by
      rw [quad v]
      have := mul_le_mul_of_nonneg_left h1 S0.le
      linarith
    have r1' : |D v - Ds| ≤ 1 / 10 ^ 10 * Ds := by
      rw [abs_of_nonneg (by linarith [Dmin v])]; linarith
    obtain ⟨_, lg⟩ := rs_logb Ds0 (ε := 1 / 10 ^ 10) (by positivity) (by norm_num) r1'
    have c : (595 : ℝ) / 10 ^ 8 + 3 / 2 * (1 / 10 ^ 10) ≤ 6 / 10 ^ 6 := by norm_num
    linarith [mono _ _ Ds0 (Dmin τ), (abs_le.1 lg).2, (abs_le.1 e).2]
  have low : (ld0.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6 ∨ ld1.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6) ∨
      ((n0 < m ∧ m < n1) ∧ lm.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6) := by
    rcases lt_or_ge ts τ0 with h | h
    · left; left
      refine viaEnd ld0 τ0 e_d0 (Dof _ _ ?_)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hτ.1])]
      linarith [hτ.1]
    rcases lt_or_ge τ1 ts with h' | h'
    · left; right
      refine viaEnd ld1 τ1 e_d1 (Dof _ _ ?_)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hτ.2])]
      linarith [hτ.2]
    have ts1 : ts ≤ 1 := h'.trans (le_of_lt τ11)
    have ts0 : 0 ≤ ts := le_trans τ00.le h
    have m6 : |m - ts| ≤ 6 * u := mts.trans (mul_le_of_le_one_right (by linarith) ts1)
    have m6' := abs_le.1 m6
    have t0' := abs_le.1 t0e
    have t1' := abs_le.1 t1e
    by_cases inside : n0 < m ∧ m < n1
    · right
      refine ⟨inside, ?_⟩
      have dm : |(L ^ 2 * m ^ 2 + r ^ 2 * (1 - m) ^ 2) - Ds| ≤ 1 / 10 ^ 15 * Ds := by
        change |D m - Ds| ≤ 1 / 10 ^ 15 * Ds
        rw [abs_of_nonneg (by linarith [Dmin m]), quad m, add_sub_cancel_left]
        have h1 : (m - ts) ^ 2 ≤ (6 * u * ts) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) mts 2
          rwa [sq_abs] at this
        refine (mul_le_mul_of_nonneg_left h1 S0.le).trans ?_
        have e1 : (L ^ 2 + r ^ 2) * (6 * u * ts) ^ 2 = 36 * u ^ 2 * (r ^ 2 / L ^ 2) * Ds := by
          rw [hts, hDs]; field_simp; ring
        rw [e1]
        refine mul_le_mul_of_nonneg_right ?_ Ds0.le
        have rr : r ^ 2 / L ^ 2 ≤ 10 ^ 4 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 := pow_le_pow_left₀ r0.le r2 2
          have h2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 10 by norm_num) L1 2
          have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 10 ^ 4 by positivity)
          exact h1.trans (le_trans (by norm_num) this)
        have k : 36 * u ^ 2 * 10 ^ 4 ≤ 1 / 10 ^ 15 := by rw [rs_u]; norm_num
        exact (mul_le_mul_of_nonneg_left rr (by positivity)).trans k
      obtain ⟨_, lg⟩ := rs_logb Ds0 (ε := 1 / 10 ^ 15) (by positivity) (by norm_num) dm
      have c : 3 / 2 * (1 / 10 ^ 6) + 2 / 10 ^ 10 + 3 / 2 * (1 / 10 ^ 15) ≤ (6 : ℝ) / 10 ^ 6 := by norm_num
      linarith [mono _ _ Ds0 (Dmin τ), (abs_le.1 lg).2, (abs_le.1 e_m).2]
    · left
      rcases not_and_or.1 inside with g | g
      · left
        refine nearly ld0 τ0 e_d0 ?_
        have : m ≤ n0 := le_of_not_gt g
        rw [abs_of_nonpos (by linarith)]
        linarith [m6'.1, t0'.2]
      · right
        refine nearly ld1 τ1 e_d1 ?_
        have : n1 ≤ m := le_of_not_gt g
        rw [abs_of_nonneg (by linarith)]
        linarith [m6'.2, t1'.1]
  exact low

/-- The logarithms of one cell. -/
private lemma rs_cell (M : ArithModel) {L0 rc a b c d ct cx : Float64Val} {Nt Nx : ℕ} {l : range_summary.CellLogs}
    (Lf : L0.IsFin) (rf : rc.IsFin) (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100) (r1 : 1 / 1000 ≤ rc.val)
    (r2 : rc.val ≤ 1000) (af : a.IsFin) (bf : b.IsFin) (cf : c.IsFin) (df : d.IsFin) (a0 : 0 ≤ a.val)
    (ab : a.val ≤ b.val) (b1 : b.val ≤ 1) (c0 : 0 ≤ c.val) (cd : c.val ≤ d.val) (d1 : d.val ≤ 1)
    (ctf : ct.IsFin) (cte : |ct.val - Real.cos (Real.pi / (2 * Nt))| ≤ 11 * u)
    (cxf : cx.IsFin) (cxe : |cx.val - Real.cos (Real.pi / (2 * Nx))| ≤ 11 * u)
    (c01 : 0 ≤ Real.cos (Real.pi / (2 * Nx))) (ct0 : 0 ≤ Real.cos (Real.pi / (2 * Nt)))
    {τ0 τ1 ξ0 ξ1 : ℝ} (hτ0 : τ0 = (a.val + b.val) / 2 - (b.val - a.val) / 2 * Real.cos (Real.pi / (2 * Nt)))
    (hτ1 : τ1 = (a.val + b.val) / 2 + (b.val - a.val) / 2 * Real.cos (Real.pi / (2 * Nt)))
    (hξ0 : ξ0 = (c.val + d.val) / 2 - (d.val - c.val) / 2 * Real.cos (Real.pi / (2 * Nx)))
    (hξ1 : ξ1 = (c.val + d.val) / 2 + (d.val - c.val) / 2 * Real.cos (Real.pi / (2 * Nx)))
    (t7 : 7 / 10 ^ 8 ≤ τ0) (s7 : τ1 ≤ 1 - 7 / 10 ^ 10) (q3 : 3 / 10 ^ 8 ≤ 1 - ξ1 ^ 2)
    (mem : l ∈ range_summary.cell_logs M L0 rc a b c d ct cx) {τ ξ : ℝ} (hτ : τ ∈ Set.Icc τ0 τ1)
    (hξ : ξ ∈ Set.Icc ξ0 ξ1) :
    rs_good l τ ξ (L0.val ^ 2 * τ ^ 2 + rc.val ^ 2 * (1 - τ) ^ 2) ∧ 0 < τ ∧ τ < 1 ∧ 0 < 1 - ξ ^ 2 ∧
      0 < L0.val ^ 2 * τ ^ 2 + rc.val ^ 2 * (1 - τ) ^ 2 := by
  have u0 := u_pos
  have us : u ≤ 1 / 9000000000000000 := by rw [rs_u]; norm_num
  have h12 : 12 * u ≤ 14 / 10 ^ 16 := by rw [rs_u]; norm_num
  unfold range_summary.cell_logs at mem
  obtain ⟨lt0, h_t0, lt1, h_t1, ls0, h_s0, ls1, h_s1, lq0, h_q0, lq1, h_q1, ld0, h_d0, ld1, h_d1, sq, h_sq, lm, h_lm,
    eo⟩ := mem
  have eo' := eo
  simp only [Prog.mem_pure] at eo'
  have cta : |Real.cos (Real.pi / (2 * Nt))| ≤ 1 := Real.abs_cos_le_one _
  have cxa : |Real.cos (Real.pi / (2 * Nx))| ≤ 1 := Real.abs_cos_le_one _
  have ct2 : |ct.val| ≤ 2 ^ 80 := by
    have h := abs_sub_abs_le_abs_sub ct.val (Real.cos (Real.pi / (2 * Nt)))
    have h2 : (2 : ℝ) ≤ 2 ^ 80 := by norm_num
    have : 11 * u ≤ 1 := by linarith
    linarith
  have cx2 : |cx.val| ≤ 2 ^ 80 := by
    have h := abs_sub_abs_le_abs_sub cx.val (Real.cos (Real.pi / (2 * Nx)))
    have h2 : (2 : ℝ) ≤ 2 ^ 80 := by norm_num
    have : 11 * u ≤ 1 := by linarith
    linarith
  obtain ⟨ntf, ntv⟩ := rs_neg M ctf ct2
  obtain ⟨nxf, nxv⟩ := rs_neg M cxf cx2
  have nte : |(M.sub_rn float64Zero ct).val - -Real.cos (Real.pi / (2 * Nt))| ≤ 11 * u := by
    rw [ntv, show -ct.val - -Real.cos (Real.pi / (2 * Nt)) = -(ct.val - Real.cos (Real.pi / (2 * Nt))) by ring, abs_neg]
    exact cte
  have nxe : |(M.sub_rn float64Zero cx).val - -Real.cos (Real.pi / (2 * Nx))| ≤ 11 * u := by
    rw [nxv, show -cx.val - -Real.cos (Real.pi / (2 * Nx)) = -(cx.val - Real.cos (Real.pi / (2 * Nx))) by ring, abs_neg]
    exact cxe
  obtain ⟨t0f, t0e⟩ := rs_node M af bf ntf a0 ab b1 (c := -Real.cos (Real.pi / (2 * Nt))) (by rwa [abs_neg]) nte
  obtain ⟨t1f, t1e⟩ := rs_node M af bf ctf a0 ab b1 cta cte
  obtain ⟨x0f, x0e⟩ := rs_node M cf df nxf c0 cd d1 (c := -Real.cos (Real.pi / (2 * Nx))) (by rwa [abs_neg]) nxe
  obtain ⟨x1f, x1e⟩ := rs_node M cf df cxf c0 cd d1 cxa cxe
  rw [show (a.val + b.val) / 2 + (b.val - a.val) / 2 * -Real.cos (Real.pi / (2 * Nt)) = τ0 by rw [hτ0]; ring] at t0e
  rw [← hτ1] at t1e
  rw [show (c.val + d.val) / 2 + (d.val - c.val) / 2 * -Real.cos (Real.pi / (2 * Nx)) = ξ0 by rw [hξ0]; ring] at x0e
  rw [← hξ1] at x1e
  set t0 := range_summary.node M a b (M.sub_rn float64Zero ct) with ht0
  set t1 := range_summary.node M a b ct with ht1
  set x0 := range_summary.node M c d (M.sub_rn float64Zero cx) with hx0
  set x1 := range_summary.node M c d cx with hx1
  -- the exact nodes
  have h01 : τ0 ≤ τ1 := by
    rw [hτ0, hτ1]
    have := mul_nonneg (show 0 ≤ (b.val - a.val) / 2 by linarith) ct0
    linarith
  have τ00 : 0 < τ0 := lt_of_lt_of_le (by norm_num) t7
  have ξ00 : 0 ≤ ξ0 := by
    rw [hξ0]
    have := mul_le_of_le_one_right (show 0 ≤ (d.val - c.val) / 2 by linarith) (abs_le.1 cxa).2
    linarith
  have ξ01 : ξ0 ≤ ξ1 := by
    rw [hξ0, hξ1]
    have := mul_nonneg (show 0 ≤ (d.val - c.val) / 2 by linarith) c01
    linarith
  have ξ11 : ξ1 ≤ 1 := by
    rw [hξ1]
    have := mul_le_of_le_one_right (show 0 ≤ (d.val - c.val) / 2 by linarith) (abs_le.1 cxa).2
    linarith
  have ξ10 : 0 ≤ ξ1 := ξ00.trans ξ01
  have τp : 0 < τ := lt_of_lt_of_le τ00 hτ.1
  have τ11 : τ1 < 1 := lt_of_le_of_lt s7 (by norm_num)
  have τl : τ < 1 := lt_of_le_of_lt hτ.2 τ11
  have ξ0' : 0 ≤ ξ := ξ00.trans hξ.1
  have qξ : 3 / 10 ^ 8 ≤ 1 - ξ ^ 2 := by
    have := pow_le_pow_left₀ ξ0' hξ.2 2
    linarith
  have qξ0 : 3 / 10 ^ 8 ≤ 1 - ξ0 ^ 2 := by
    have := pow_le_pow_left₀ ξ00 ξ01 2
    linarith
  obtain ⟨f_t0, e_t0, b_t0⟩ := rs_logt M (w := t0) (l := lt0) (v := τ0) h_t0 t0f t0e t7 (le_of_lt (lt_of_le_of_lt h01 τ11))
  obtain ⟨f_t1, e_t1, b_t1⟩ := rs_logt M (w := t1) (l := lt1) (v := τ1) h_t1 t1f t1e (t7.trans h01) τ11.le
  obtain ⟨f_s0, e_s0, b_s0⟩ := rs_logs M (w := t0) (l := ls0) (v := τ0) h_s0 t0f t0e t7 (h01.trans s7)
  obtain ⟨f_s1, e_s1, b_s1⟩ := rs_logs M (w := t1) (l := ls1) (v := τ1) h_s1 t1f t1e (t7.trans h01) s7
  obtain ⟨f_q0, e_q0, b_q0⟩ := rs_logq M (w := x0) (l := lq0) (v := ξ0) h_q0 x0f x0e ξ00 (ξ01.trans ξ11) qξ0
  obtain ⟨f_q1, e_q1, b_q1⟩ := rs_logq M (w := x1) (l := lq1) (v := ξ1) h_q1 x1f x1e ξ10 ξ11 q3
  -- d
  set L := L0.val with hL
  set r := rc.val with hr
  have L0' : 0 < L := by linarith
  have r0 : 0 < r := lt_of_lt_of_le (by norm_num) r1
  set D : ℝ → ℝ := fun t => L ^ 2 * t ^ 2 + r ^ 2 * (1 - t) ^ 2 with hD
  have logd : ∀ (w l : Float64Val) (v : ℝ), l ∈ range_summary.log2 (range_summary.d_node M L0 rc w) → w.IsFin →
      |w.val - v| ≤ 12 * u → 7 / 10 ^ 8 ≤ v → v ≤ 1 - 7 / 10 ^ 10 →
      l.IsFin ∧ |l.val - Real.logb 2 (D v)| ≤ 595 / 10 ^ 8 ∧ |l.val| ≤ 201 ∧ 0 < D v := by
    intro w l v hl wf e v7 v1
    obtain ⟨df', de, lo, hi, D0⟩ := rs_d M Lf rf wf L1 L2 r1 r2 v7 v1 e
    obtain ⟨f, g, k⟩ := rs_log hl df' D0 (by positivity) (by norm_num) de lo hi
    exact ⟨f, g.trans (by norm_num), k, D0⟩
  obtain ⟨f_d0, e_d0, b_d0, D00⟩ := logd t0 ld0 τ0 h_d0 t0f t0e t7 (h01.trans s7)
  obtain ⟨f_d1, e_d1, b_d1, D10⟩ := logd t1 ld1 τ1 h_d1 t1f t1e (t7.trans h01) s7
  obtain ⟨_, mts, _, _⟩ := rs_tmind M Lf rf L1 L2 r1 r2
  obtain ⟨sf, sabs, mind⟩ := rs_mind M (sq := sq) Lf rf L1 L2 r1 r2
  obtain ⟨wf, we, wlo, whi, Dm0⟩ := mind h_sq
  rw [← hL, ← hr] at we Dm0
  rw [← hL, ← hr] at mts
  set m := range_summary.t_mind M L0 rc with hm
  set ts := r ^ 2 / (L ^ 2 + r ^ 2) with hts
  obtain ⟨f_m, e_m, b_m⟩ := rs_log h_lm wf Dm0 (by positivity) (by norm_num) we wlo whi
  have S0 : 0 < L ^ 2 + r ^ 2 := by positivity
  set Ds := L ^ 2 * r ^ 2 / (L ^ 2 + r ^ 2) with hDs
  have quad : ∀ t, D t = Ds + (L ^ 2 + r ^ 2) * (t - ts) ^ 2 := fun t => rs_quad S0 t
  have Ds0 : 0 < Ds := by rw [hDs]; positivity
  have Dpos : ∀ t, 0 < D t := by
    intro t
    have := mul_nonneg S0.le (sq_nonneg (t - ts))
    rw [quad t]; linarith
  have Dmin : ∀ t, Ds ≤ D t := by
    intro t
    have := mul_nonneg S0.le (sq_nonneg (t - ts))
    rw [quad t]; linarith
  have mono : ∀ v w : ℝ, 0 < v → v ≤ w → Real.logb 2 v ≤ Real.logb 2 w :=
    fun v w h1 h2 => Real.logb_le_logb_of_le one_lt_two h1 h2
  have Dof : ∀ t v : ℝ, |t - ts| ≤ |v - ts| → D t ≤ D v := by
    intro t v h
    rw [quad t, quad v]
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at this
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this S0.le)
  -- the end points are above the values of all points
  have up : D τ ≤ D τ0 ∨ D τ ≤ D τ1 := by
    rcases le_total τ ts with h | h
    · left
      refine Dof _ _ ?_
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hτ.1])]
      linarith [hτ.1]
    · right
      refine Dof _ _ ?_
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hτ.2])]
      linarith [hτ.2]
  have high : Real.logb 2 (D τ) - 6 / 10 ^ 6 ≤ ld0.val ∨ Real.logb 2 (D τ) - 6 / 10 ^ 6 ≤ ld1.val := by
    have c : (595 : ℝ) / 10 ^ 8 ≤ 6 / 10 ^ 6 := by norm_num
    rcases up with h | h
    · left
      linarith [mono _ _ (Dpos τ) h, (abs_le.1 e_d0).1]
    · right
      linarith [mono _ _ (Dpos τ) h, (abs_le.1 e_d1).1]
  have low := rs_low (lm := lm) L1 L2 r1 r2 τ00 τ11 hτ t0e t1e mts e_d0 e_d1 e_m
  change (ld0.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6 ∨ ld1.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6) ∨
    ((t0.val < m.val ∧ m.val < t1.val) ∧ lm.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6) at low
  -- collect
  have T := rs_between e_t0 e_t1 τ00 τp hτ.1 hτ.2
  have S := rs_between' e_s0 e_s1 (show 0 < 1 - τ1 by linarith) (show 0 < 1 - τ by linarith)
    (show 1 - τ1 ≤ 1 - τ by linarith [hτ.2]) (show 1 - τ ≤ 1 - τ0 by linarith [hτ.1])
  have Q := rs_between' e_q0 e_q1 (lt_of_lt_of_le (by norm_num) q3) (lt_of_lt_of_le (by norm_num) qξ)
    (show 1 - ξ1 ^ 2 ≤ 1 - ξ ^ 2 by linarith [pow_le_pow_left₀ ξ0' hξ.2 2])
    (show 1 - ξ ^ 2 ≤ 1 - ξ0 ^ 2 by linarith [pow_le_pow_left₀ ξ00 hξ.1 2])
  obtain ⟨m01f, m01a, m01b, x01f, x01a, x01b, x01c⟩ := rs_min ld0 ld1 f_d0 f_d1
  obtain ⟨c01b, c01c⟩ := x01c 201 b_d0 b_d1
  obtain ⟨n2f, n2a, n2b, y2f, y2a, y2b, y2c⟩ := rs_min (range_summary.fmin ld0 ld1) lm m01f f_m
  obtain ⟨y3f, y3a, y3b, z3f, z3a, z3b, z3c⟩ := rs_min (range_summary.fmax ld0 ld1) lm x01f f_m
  have c2 := (y2c 201 c01b b_m).1
  have c3 := (z3c 201 c01c b_m).2
  have good : ∀ (mn mx : Float64Val), mn.IsFin → mx.IsFin → |mn.val| ≤ 201 → |mx.val| ≤ 201 →
      mn.val ≤ Real.logb 2 (D τ) + 6 / 10 ^ 6 → ld0.val ≤ mx.val → ld1.val ≤ mx.val →
      l = ⟨lt0, lt1, ls0, ls1, lq0, lq1, mn, mx⟩ → rs_good l τ ξ (D τ) := by
    intro mn mx f1 f2 c1 c2' lo h0 h1 e
    subst e
    exact ⟨⟨f_t0, f_t1, f_s0, f_s1, f_q0, f_q1, f1, f2⟩, ⟨b_t0, b_t1⟩, ⟨b_s0, b_s1⟩, ⟨b_q0, b_q1⟩, ⟨c1, c2'⟩, T, S, Q,
      Or.inl lo, Or.inr (by rcases high with h | h <;> linarith)⟩
  refine ⟨?_, τp, τl, lt_of_lt_of_le (by norm_num) qξ, Dpos τ⟩
  change rs_good l τ ξ (D τ)
  by_cases inside : t0.val < m.val ∧ m.val < t1.val
  · rw [if_pos inside, if_pos inside] at eo'
    refine good _ _ n2f z3f c2 c3 ?_ (x01a.trans z3a) (x01b.trans z3a) eo'
    rcases low with (h | h) | ⟨_, h⟩
    · exact n2a.trans (m01a.trans h)
    · exact n2a.trans (m01b.trans h)
    · exact n2b.trans h
  · rw [if_neg inside, if_neg inside] at eo'
    refine good _ _ m01f x01f c01b c01c ?_ x01a x01b eo'
    rcases low with (h | h) | ⟨g, _⟩
    · exact m01a.trans h
    · exact m01b.trans h
    · exact absurd g inside

/-- `F` of one label, against the exact logarithm of the product of powers. -/
private lemma rs_F (M : ArithModel) {l : range_summary.CellLogs} {τ ξ D : ℝ} (g : rs_good l τ ξ D)
    {p : Fin 4 → Float64Val} (pf : ∀ n, (p n).IsFin)
    (ps : |(p 0).val| + |(p 1).val| + |(p 2).val| + |(p 3).val| ≤ 147) :
    let v := (p 0).val * Real.logb 2 τ + (p 1).val * Real.logb 2 (1 - τ) - (p 2).val * Real.logb 2 D
      + (p 3).val * Real.logb 2 (1 - ξ ^ 2)
    let m := range_summary.F M range_summary.fmin p l
    let n := range_summary.F M range_summary.fmax p l
    m.IsFin ∧ n.IsFin ∧ m.val ≤ v + 1 / 1000 ∧ v - 1 / 1000 ≤ n.val := by
  intro v m n
  have u0 := u_pos
  have a0 := abs_nonneg (p 0).val
  have a1 := abs_nonneg (p 1).val
  have a2 := abs_nonneg (p 2).val
  have a3 := abs_nonneg (p 3).val
  have b0 : |(p 0).val| ≤ 147 := by linarith
  have b1 : |(p 1).val| ≤ 147 := by linarith
  have b2 : |(p 2).val| ≤ 147 := by linarith
  have b3 : |(p 3).val| ≤ 147 := by linarith
  obtain ⟨f_t0, f_t1, f_s0, f_s1, f_q0, f_q1, f_d0, f_d1⟩ := g.fin
  obtain ⟨nf, nv⟩ := rs_neg M (pf 2) (b2.trans (by norm_num))
  set q := M.sub_rn float64Zero (p 2) with hq
  have qb : |q.val| ≤ 147 := by rw [nv, abs_neg]; exact b2
  have dlow : l.ldmin.val ≤ Real.logb 2 D + 6 / 10 ^ 6 ∨ l.ldmax.val ≤ Real.logb 2 D + 6 / 10 ^ 6 := g.d.1
  obtain ⟨A1, A2, A3, A4, _, A5, A6⟩ := rs_term M (pf 0) b0 f_t0 f_t1 g.bt.1 g.bt.2 g.t.1 g.t.2
  obtain ⟨B1, B2, B3, B4, _, B5, B6⟩ := rs_term M (pf 1) b1 f_s0 f_s1 g.bs.1 g.bs.2 g.s.1 g.s.2
  obtain ⟨C1, C2, C3, C4, _, C5, C6⟩ := rs_term M nf qb f_d0 f_d1 g.bd.1 g.bd.2 dlow g.d.2
  obtain ⟨E1, E2, E3, E4, _, E5, E6⟩ := rs_term M (pf 3) b3 f_q0 f_q1 g.bq.1 g.bq.2 g.q.1 g.q.2
  have qa : |q.val| = |(p 2).val| := by rw [nv, abs_neg]
  rw [qa, nv] at C5 C6
  have add3 : ∀ (w x y z : Float64Val), w.IsFin → x.IsFin → y.IsFin → z.IsFin → |w.val| ≤ 30000 → |x.val| ≤ 30000 →
      |y.val| ≤ 30000 → |z.val| ≤ 30000 →
      (M.add_rn (M.add_rn (M.add_rn w x) y) z).IsFin ∧
      |(M.add_rn (M.add_rn (M.add_rn w x) y) z).val - (w.val + x.val + y.val + z.val)| ≤ 1 / 10 ^ 9 := by
    intro w x y z wf xf yf zf wb xb yb zb
    have small : ∀ s : ℝ, |s| ≤ 130000 → |M.rn s - s| ≤ 1 / 10 ^ 10 := by
      intro s hs
      refine (rs_abs M hs).trans ?_
      have h4 : u / 2 ^ 100 ≤ u := div_le_self u0.le (by norm_num)
      have h5 : u * 130001 ≤ 1 / 10 ^ 10 := by rw [rs_u]; norm_num
      linarith
    have c : (1 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
    have s1 : |w.val + x.val| ≤ 60000 := (abs_add_le _ _).trans (by linarith)
    obtain ⟨f1, v1⟩ := rs_add M wf xf (s1.trans (by norm_num))
    have e1 := small _ (s1.trans (by norm_num))
    rw [← v1] at e1
    set S1 := (M.add_rn w x).val with hS1
    have S1b : |S1| ≤ 60001 := by
      have := abs_sub_abs_le_abs_sub S1 (w.val + x.val); linarith
    have s2 : |S1 + y.val| ≤ 90001 := (abs_add_le _ _).trans (by linarith)
    obtain ⟨f2, v2⟩ := rs_add M f1 yf (by rw [← hS1]; exact s2.trans (by norm_num))
    rw [← hS1] at v2
    have e2 := small _ (s2.trans (by norm_num))
    rw [← v2] at e2
    set S2 := (M.add_rn (M.add_rn w x) y).val with hS2
    have S2b : |S2| ≤ 90002 := by
      have := abs_sub_abs_le_abs_sub S2 (S1 + y.val); linarith
    have s3 : |S2 + z.val| ≤ 120002 := (abs_add_le _ _).trans (by linarith)
    obtain ⟨f3, v3⟩ := rs_add M f2 zf (by rw [← hS2]; exact s3.trans (by norm_num))
    rw [← hS2] at v3
    have e3 := small _ (s3.trans (by norm_num))
    rw [← v3] at e3
    refine ⟨f3, ?_⟩
    have e1' := abs_le.1 e1
    have e2' := abs_le.1 e2
    have e3' := abs_le.1 e3
    have c3 : (3 : ℝ) / 10 ^ 10 ≤ 1 / 10 ^ 9 := by norm_num
    rw [abs_le]; constructor <;> linarith [e1'.1, e1'.2, e2'.1, e2'.2, e3'.1, e3'.2]
  obtain ⟨mf, me⟩ := add3 _ _ _ _ A1 B1 C1 E1 A3 B3 C3 E3
  obtain ⟨xf, xe⟩ := add3 _ _ _ _ A2 B2 C2 E2 A4 B4 C4 E4
  have me' := abs_le.1 me
  have xe' := abs_le.1 xe
  have tot : (|(p 0).val| + |(p 1).val| + |(p 2).val| + |(p 3).val|) * (6 / 10 ^ 6) + 4 / 10 ^ 10 + 1 / 10 ^ 9
      ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_right ps (show (0 : ℝ) ≤ 6 / 10 ^ 6 by positivity)
    have c : (147 : ℝ) * (6 / 10 ^ 6) + 4 / 10 ^ 10 + 1 / 10 ^ 9 ≤ 1 / 1000 := by norm_num
    linarith
  refine ⟨mf, xf, ?_, ?_⟩
  · have h1 := me'.2
    change m.val - _ ≤ _ at h1
    simp only [v]
    linarith
  · have h1 := xe'.1
    change _ ≤ n.val - _ at h1
    simp only [v]
    linarith

/-- **Contract of `range_summary`** for `prefactor_log2_min`, `prefactor_log2_max`. -/
theorem range_summary.contract (M : ArithModel) {K H : Type} {L0 rc : Float64Val} {Nt Nx : ℕ}
    {a b c d : K → Float64Val} {ex : K → H → Fin 4 → Float64Val} {pos : K → H → Prop} {out : Float64Val × Float64Val}
    (Lf : L0.IsFin) (rf : rc.IsFin) (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100) (r1 : 1 / 1000 ≤ rc.val)
    (r2 : rc.val ≤ 1000) (N1 : 1 ≤ Nt) (N2 : Nt ≤ 89) (N3 : 1 ≤ Nx) (N4 : Nx ≤ 83)
    (cells : ∀ k, (a k).IsFin ∧ (b k).IsFin ∧ (c k).IsFin ∧ (d k).IsFin ∧ 0 ≤ (a k).val ∧ (a k).val ≤ (b k).val ∧
      (b k).val ≤ 1 ∧ 0 ≤ (c k).val ∧ (c k).val ≤ (d k).val ∧ (d k).val ≤ 1)
    (outer : ∀ k,
      7 / 10 ^ 8 ≤ ((a k).val + (b k).val) / 2 - ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt)) ∧
      ((a k).val + (b k).val) / 2 + ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt)) ≤ 1 - 7 / 10 ^ 10 ∧
      3 / 10 ^ 8 ≤ 1 - (((c k).val + (d k).val) / 2 + ((d k).val - (c k).val) / 2 * Real.cos (Real.pi / (2 * Nx))) ^ 2)
    (exps : ∀ k h, pos k h → (∀ n, (ex k h n).IsFin) ∧
      |(ex k h 0).val| + |(ex k h 1).val| + |(ex k h 2).val| + |(ex k h 3).val| ≤ 147)
    (returned : out ∈ range_summary M L0 rc Nt Nx a b c d ex pos) :
    ∀ k h, pos k h → out.1.IsFin ∧ out.2.IsFin ∧
      ∀ τ ∈ Set.Icc
          (((a k).val + (b k).val) / 2 - ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt)))
          (((a k).val + (b k).val) / 2 + ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt))),
      ∀ ξ ∈ Set.Icc
          (((c k).val + (d k).val) / 2 - ((d k).val - (c k).val) / 2 * Real.cos (Real.pi / (2 * Nx)))
          (((c k).val + (d k).val) / 2 + ((d k).val - (c k).val) / 2 * Real.cos (Real.pi / (2 * Nx))),
      let v := Real.logb 2 (τ ^ (ex k h 0).val * (1 - τ) ^ (ex k h 1).val
        * (L0.val ^ 2 * τ ^ 2 + rc.val ^ 2 * (1 - τ) ^ 2) ^ (-(ex k h 2).val) * (1 - ξ ^ 2) ^ (ex k h 3).val)
      out.1.val - 1 / 1000 ≤ v ∧ v ≤ out.2.val + 1 / 1000 := by
  intro k h hp
  rw [range_summary_def] at returned
  obtain ⟨ct, hct, cx, hcx, logs, hlogs, hout⟩ := returned
  have hout' := Prog.mem_any.1 hout
  have hlogs' := Prog.mem_each.1 hlogs
  obtain ⟨ctf, cte⟩ := rs_cos M N1 N2 hct
  obtain ⟨cxf, cxe⟩ := rs_cos M N3 (le_trans N4 (by norm_num)) hcx
  have cos0 : ∀ N : ℕ, 1 ≤ N → 0 ≤ Real.cos (Real.pi / (2 * N)) := by
    intro N hN
    have Nr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have pi0 := Real.pi_pos
    have h1 : Real.pi / (2 * N) ≤ Real.pi / 2 := div_le_div_of_nonneg_left pi0.le two_pos (by linarith)
    have h0 : 0 ≤ Real.pi / (2 * N) := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  obtain ⟨mins, ex_⟩ := hout'
  obtain ⟨⟨k1, h1, p1, e1⟩, ⟨k2, h2, p2, e2⟩⟩ := ex_ ⟨k, h, hp⟩
  -- the facts of one cell
  have cell : ∀ k, ∀ τ ∈ Set.Icc
          (((a k).val + (b k).val) / 2 - ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt)))
          (((a k).val + (b k).val) / 2 + ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt))),
      ∀ ξ ∈ Set.Icc
          (((c k).val + (d k).val) / 2 - ((d k).val - (c k).val) / 2 * Real.cos (Real.pi / (2 * Nx)))
          (((c k).val + (d k).val) / 2 + ((d k).val - (c k).val) / 2 * Real.cos (Real.pi / (2 * Nx))),
      rs_good (logs k) τ ξ (L0.val ^ 2 * τ ^ 2 + rc.val ^ 2 * (1 - τ) ^ 2) ∧ 0 < τ ∧ τ < 1 ∧ 0 < 1 - ξ ^ 2 ∧
        0 < L0.val ^ 2 * τ ^ 2 + rc.val ^ 2 * (1 - τ) ^ 2 := by
    intro k τ hτ ξ hξ
    obtain ⟨af, bf, cf, df, a0, ab, b1, c0, cd, d1⟩ := cells k
    obtain ⟨t7, s7, q3⟩ := outer k
    exact rs_cell M Lf rf L1 L2 r1 r2 af bf cf df a0 ab b1 c0 cd d1 ctf cte cxf cxe (cos0 Nx N3) (cos0 Nt N1)
      rfl rfl rfl rfl t7 s7 q3 (hlogs' k) hτ hξ
  -- every value of `F` is finite
  have finF : ∀ k h, pos k h → (range_summary.F M range_summary.fmin (ex k h) (logs k)).IsFin ∧
      (range_summary.F M range_summary.fmax (ex k h) (logs k)).IsFin := by
    intro k h hp
    have ct01 := cos0 Nt N1
    have cx01 := cos0 Nx N3
    obtain ⟨_, _, _, _, _, ab, _, _, cd, _⟩ := cells k
    have m1 := mul_nonneg (show 0 ≤ ((b k).val - (a k).val) / 2 by linarith) ct01
    have m2 := mul_nonneg (show 0 ≤ ((d k).val - (c k).val) / 2 by linarith) cx01
    obtain ⟨g, _⟩ := cell k _ ⟨le_rfl, by linarith⟩ _ ⟨le_rfl, by linarith⟩
    obtain ⟨f1, f2, _, _⟩ := rs_F M g (exps k h hp).1 (exps k h hp).2
    exact ⟨f1, f2⟩
  have o1 : out.1.IsFin := by rw [e1]; exact (finF k1 h1 p1).1
  have o2 : out.2.IsFin := by rw [e2]; exact (finF k2 h2 p2).2
  refine ⟨o1, o2, fun τ hτ ξ hξ => ?_⟩
  intro v
  obtain ⟨g, τp, τl, q0, D0⟩ := cell k τ hτ ξ hξ
  obtain ⟨f1, f2, lo, hi⟩ := rs_F M g (exps k h hp).1 (exps k h hp).2
  have s0 : 0 < 1 - τ := by linarith
  have lp : ∀ x y : ℝ, 0 < x → Real.logb 2 (x ^ y) = y * Real.logb 2 x := fun x y hx =>
    Real.logb_rpow_eq_mul_logb_of_pos hx
  have ve : v = (ex k h 0).val * Real.logb 2 τ + (ex k h 1).val * Real.logb 2 (1 - τ)
      - (ex k h 2).val * Real.logb 2 (L0.val ^ 2 * τ ^ 2 + rc.val ^ 2 * (1 - τ) ^ 2)
      + (ex k h 3).val * Real.logb 2 (1 - ξ ^ 2) := by
    simp only [v]
    have p1' := Real.rpow_pos_of_pos τp (ex k h 0).val
    have p2' := Real.rpow_pos_of_pos s0 (ex k h 1).val
    have p3' := Real.rpow_pos_of_pos D0 (-(ex k h 2).val)
    have p4' := Real.rpow_pos_of_pos q0 (ex k h 3).val
    rw [Real.logb_mul (mul_pos (mul_pos p1' p2') p3').ne' p4'.ne', Real.logb_mul (mul_pos p1' p2').ne' p3'.ne',
      Real.logb_mul p1'.ne' p2'.ne', lp _ _ τp, lp _ _ s0, lp _ _ D0, lp _ _ q0]
    ring
  have val_le : ∀ x y : Float64Val, x.IsFin → y.IsFin → x.le y → x.val ≤ y.val := by
    intro x y xf yf h
    obtain ⟨s, hs, es⟩ := exists_finite_of_isFin xf
    obtain ⟨t, ht, et⟩ := exists_finite_of_isFin yf
    rw [es, et] at h ⊢
    exact h
  obtain ⟨le1, le2⟩ := mins k h hp
  have c1 := val_le _ _ o1 f1 le1
  have c2 := val_le _ _ f2 o2 le2
  rw [ve]
  constructor <;> linarith

/-- There is a result for every finite set of cells and labels that satisfies the assumptions of the contract. -/
theorem range_summary.exists_result (M : ArithModel) {K H : Type} [Finite K] [Finite H] {L0 rc : Float64Val}
    {Nt Nx : ℕ} {a b c d : K → Float64Val} {ex : K → H → Fin 4 → Float64Val} {pos : K → H → Prop}
    (Lf : L0.IsFin) (rf : rc.IsFin) (L1 : 10 ≤ L0.val) (L2 : L0.val ≤ 100) (r1 : 1 / 1000 ≤ rc.val)
    (r2 : rc.val ≤ 1000) (N1 : 1 ≤ Nt) (N2 : Nt ≤ 89) (N3 : 1 ≤ Nx) (N4 : Nx ≤ 83)
    (cells : ∀ k, (a k).IsFin ∧ (b k).IsFin ∧ (c k).IsFin ∧ (d k).IsFin ∧ 0 ≤ (a k).val ∧ (a k).val ≤ (b k).val ∧
      (b k).val ≤ 1 ∧ 0 ≤ (c k).val ∧ (c k).val ≤ (d k).val ∧ (d k).val ≤ 1)
    (outer : ∀ k,
      7 / 10 ^ 8 ≤ ((a k).val + (b k).val) / 2 - ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt)) ∧
      ((a k).val + (b k).val) / 2 + ((b k).val - (a k).val) / 2 * Real.cos (Real.pi / (2 * Nt)) ≤ 1 - 7 / 10 ^ 10 ∧
      3 / 10 ^ 8 ≤ 1 - (((c k).val + (d k).val) / 2 + ((d k).val - (c k).val) / 2 * Real.cos (Real.pi / (2 * Nx))) ^ 2)
    (exps : ∀ k h, pos k h → (∀ n, (ex k h n).IsFin) ∧
      |(ex k h 0).val| + |(ex k h 1).val| + |(ex k h 2).val| + |(ex k h 3).val| ≤ 147) :
    ∃ out, out ∈ range_summary M L0 rc Nt Nx a b c d ex pos := by
  classical
  have ec : ∀ N, ∃ x, x ∈ range_summary.end_cos M N := by
    intro N
    have h : u ≤ 5 * u := by linarith [u_nonneg]
    have e : etaMin ≤ u := by
      unfold etaMin; rw [u_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact Lib.exists_approx h e
  have elog : ∀ w, ∃ l, l ∈ range_summary.log2 w := by
    intro w
    have h : u ≤ 1 / 2 ^ 40 := by rw [rs_u]; norm_num
    have e : etaMin ≤ 1 / 2 ^ 40 := by
      refine rs_eta.trans ?_
      rw [rs_u]; norm_num
    exact Lib.exists_approx h e
  obtain ⟨ct, hct⟩ := ec Nt
  obtain ⟨cx, hcx⟩ := ec Nx
  have ecell : ∀ k, ∃ l, l ∈ range_summary.cell_logs M L0 rc (a k) (b k) (c k) (d k) ct cx := by
    intro k
    have h : u ≤ 5 * u := by linarith [u_nonneg]
    have e : etaMin ≤ u := by
      unfold etaMin; rw [u_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    unfold range_summary.cell_logs
    exact Prog.exists_bind (elog _) fun _ _ => Prog.exists_bind (elog _) fun _ _ =>
      Prog.exists_bind (elog _) fun _ _ => Prog.exists_bind (elog _) fun _ _ =>
      Prog.exists_bind (elog _) fun _ _ => Prog.exists_bind (elog _) fun _ _ =>
      Prog.exists_bind (elog _) fun _ _ => Prog.exists_bind (elog _) fun _ _ =>
      Prog.exists_bind (Lib.exists_approx h e) fun _ _ => Prog.exists_bind (elog _) fun _ _ => Prog.exists_pure _
  obtain ⟨logs, hlogs⟩ := Prog.exists_each ecell
  have hlogs' := Prog.mem_each.1 hlogs
  obtain ⟨ctf, cte⟩ := rs_cos M N1 N2 hct
  obtain ⟨cxf, cxe⟩ := rs_cos M N3 (le_trans N4 (by norm_num)) hcx
  have cos0 : ∀ N : ℕ, 1 ≤ N → 0 ≤ Real.cos (Real.pi / (2 * N)) := by
    intro N hN
    have Nr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have pi0 := Real.pi_pos
    have h1 : Real.pi / (2 * N) ≤ Real.pi / 2 := div_le_div_of_nonneg_left pi0.le two_pos (by linarith)
    have h0 : 0 ≤ Real.pi / (2 * N) := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have finF : ∀ p : {p : K × H // pos p.1 p.2},
      (range_summary.F M range_summary.fmin (ex p.1.1 p.1.2) (logs p.1.1)).IsFin ∧
      (range_summary.F M range_summary.fmax (ex p.1.1 p.1.2) (logs p.1.1)).IsFin := by
    rintro ⟨⟨k, h⟩, hp⟩
    have ct01 := cos0 Nt N1
    have cx01 := cos0 Nx N3
    obtain ⟨af, bf, cf, df, a0, ab, b1, c0, cd, d1⟩ := cells k
    obtain ⟨t7, s7, q3⟩ := outer k
    have m1 := mul_nonneg (show 0 ≤ ((b k).val - (a k).val) / 2 by linarith) ct01
    have m2 := mul_nonneg (show 0 ≤ ((d k).val - (c k).val) / 2 by linarith) cx01
    have g := (rs_cell M Lf rf L1 L2 r1 r2 af bf cf df a0 ab b1 c0 cd d1 ctf cte cxf cxe cx01 ct01
      rfl rfl rfl rfl t7 s7 q3 (hlogs' k) (τ := _) ⟨le_rfl, by linarith⟩ (ξ := _) ⟨le_rfl, by linarith⟩).1
    obtain ⟨f1, f2, _, _⟩ := rs_F M g (exps k h hp).1 (exps k h hp).2
    exact ⟨f1, f2⟩
  have le_of : ∀ x y : Float64Val, x.IsFin → y.IsFin → x.val ≤ y.val → x.le y := by
    intro x y xf yf h
    obtain ⟨s, hs, es⟩ := exists_finite_of_isFin xf
    obtain ⟨t, ht, et⟩ := exists_finite_of_isFin yf
    rw [es, et] at h ⊢
    exact h
  have eout : ∃ out : Float64Val × Float64Val,
      (∀ k h, pos k h → out.1.le (range_summary.F M range_summary.fmin (ex k h) (logs k)) ∧
        (range_summary.F M range_summary.fmax (ex k h) (logs k)).le out.2) ∧
      ((∃ k h, pos k h) → (∃ k h, pos k h ∧ out.1 = range_summary.F M range_summary.fmin (ex k h) (logs k)) ∧
        ∃ k h, pos k h ∧ out.2 = range_summary.F M range_summary.fmax (ex k h) (logs k)) := by
    by_cases ne : ∃ k h, pos k h
    swap
    · exact ⟨(float64Zero, float64Zero), fun k h hp => absurd ⟨k, h, hp⟩ ne, fun c => absurd c ne⟩
    obtain ⟨k0, h0, p0⟩ := ne
    haveI : Nonempty {p : K × H // pos p.1 p.2} := ⟨⟨(k0, h0), p0⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_min fun p : {p : K × H // pos p.1 p.2} =>
      (range_summary.F M range_summary.fmin (ex p.1.1 p.1.2) (logs p.1.1)).val
    obtain ⟨j, hj⟩ := Finite.exists_max fun p : {p : K × H // pos p.1 p.2} =>
      (range_summary.F M range_summary.fmax (ex p.1.1 p.1.2) (logs p.1.1)).val
    refine ⟨(range_summary.F M range_summary.fmin (ex i.1.1 i.1.2) (logs i.1.1),
      range_summary.F M range_summary.fmax (ex j.1.1 j.1.2) (logs j.1.1)), fun k h hp => ?_,
      fun _ => ⟨⟨_, _, i.2, rfl⟩, ⟨_, _, j.2, rfl⟩⟩⟩
    exact ⟨le_of _ _ (finF i).1 (finF ⟨(k, h), hp⟩).1 (hi ⟨(k, h), hp⟩),
      le_of _ _ (finF ⟨(k, h), hp⟩).2 (finF j).2 (hj ⟨(k, h), hp⟩)⟩
  obtain ⟨out, ho⟩ := eout
  rw [range_summary_def]
  exact ⟨out, ct, hct, cx, hcx, logs, hlogs, Prog.mem_any.2 ho⟩

/-- The assumptions can hold together: one present pair on the cell `[0,1] × [0,1]`, `L₀ = r_c = 10`, `N_t = 17`,
`N_x = 11`, all exponents 0. -/
example (M : ArithModel) : ∃ out, out ∈ range_summary M (lit M 10) (lit M 10) 17 11 (K := Unit) (H := Unit)
    (fun _ => float64Zero) (fun _ => float64One) (fun _ => float64Zero) (fun _ => float64One)
    (fun _ _ _ => float64Zero) (fun _ _ => True) := by
  have h10 : (lit M 10).IsFin :=
    (roundRNVal_isFin_iff M).2 (rs_fin M (by rw [abs_of_nonneg (by norm_num)]; norm_num))
  have rn10 : M.rn 10 = 10 := by
    have h := isFloat64_natCast (n := 10) (by norm_num)
    exact_mod_cast rn_of_isFloat64 M h
  have v10 : (lit M 10).val = 10 := by
    rw [show (lit M 10).val = M.rn 10 from roundRNVal_val M h10, rn10]
  have z : float64Zero.val = 0 := rfl
  have o : float64One.val = 1 := rfl
  have c17 : Real.cos (Real.pi / (2 * ((17 : ℕ) : ℝ))) ≤ 1 - 2 / 1156 := by
    have pi0 := Real.pi_pos
    have h := Real.cos_le_one_sub_mul_cos_sq (x := Real.pi / 34) (by
      rw [abs_of_pos (by positivity)]; linarith)
    rw [show Real.pi / (2 * ((17 : ℕ) : ℝ)) = Real.pi / 34 by norm_num]
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have c11 : Real.cos (Real.pi / (2 * ((11 : ℕ) : ℝ))) ≤ 1 - 2 / 484 := by
    have pi0 := Real.pi_pos
    have h := Real.cos_le_one_sub_mul_cos_sq (x := Real.pi / 22) (by
      rw [abs_of_pos (by positivity)]; linarith)
    rw [show Real.pi / (2 * ((11 : ℕ) : ℝ)) = Real.pi / 22 by norm_num]
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have d17 : 0 ≤ Real.cos (Real.pi / (2 * ((17 : ℕ) : ℝ))) := by
    have pi0 := Real.pi_pos
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> norm_num <;> linarith
  have d11 : 0 ≤ Real.cos (Real.pi / (2 * ((11 : ℕ) : ℝ))) := by
    have pi0 := Real.pi_pos
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> norm_num <;> linarith
  refine range_summary.exists_result M h10 h10 (by rw [v10]) (by rw [v10]; norm_num) (by rw [v10]; norm_num)
    (by rw [v10]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => ⟨trivial, trivial, trivial, trivial, by rw [z], by rw [z, o]; norm_num, by rw [o], by rw [z],
      by rw [z, o]; norm_num, by rw [o]⟩)
    (fun _ => ?_) (fun _ _ _ => ⟨fun _ => trivial, by simp only [z, abs_zero]; norm_num⟩)
  simp only [z, o]
  refine ⟨by linarith, by linarith, ?_⟩
  set c := Real.cos (Real.pi / (2 * ((11 : ℕ) : ℝ))) with hc
  have e : (0 + 1 : ℝ) / 2 + (1 - 0) / 2 * c = (1 + c) / 2 := by ring
  rw [e]
  have q : ((1 + c) / 2) ^ 2 ≤ (1 + c) / 2 := by
    have h0 : 0 ≤ (1 + c) / 2 := by linarith
    have h1 : (1 + c) / 2 ≤ 1 := by linarith
    rw [pow_two]; exact mul_le_of_le_one_right h0 h1
  linarith

end bounds.cell_polynomials

#print axioms bounds.cell_polynomials.ChebyshevGrid.prefactor.contract
#print axioms bounds.cell_polynomials.node_amplitudes.contract
#print axioms bounds.cell_polynomials.chebyshev_transform.contract
#print axioms bounds.cell_polynomials.cell_entry.contract
#print axioms bounds.cell_polynomials.mode_on_box.contract
#print axioms bounds.cell_polynomials.mode_on_box.prefactor_small
#print axioms bounds.cell_polynomials.range_summary.contract
