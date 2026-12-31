import Audit.Common.Ball
import Audit.Common.Prog
import Audit.arith.kernels.exact_arith
import NSOrbit.Proofs.Rnd09Main
import NSOrbit.Proofs.Rnd10Main
import NSOrbit.Proofs.Rnd20Main
import NSOrbit.Proofs.Rnd39Aux3

/-!
# `arith/kernels/balls.cuh`: numbers with an error radius on the card

Page: `balls.md`. All functions of the file that are called, except `ball_shuffle`, in the order of the source.

For each function: a definition that follows its rounded steps, and one theorem `name.contract`. `M` is the rounded
arithmetic of the card. The definitions are sealed: they do not unfold by accident. What is proved about a caller uses
only the contracts of the functions that it calls, never their steps.

Some proofs still use a supporting theorem, which speaks of the same steps written out: `pair_sum`, `pair_prod`, the loop of
`pair_fma_unnormalised`, the maps without rounding (`ball_neg` to `ball_to_complex`), and "encloses" for `ball_scale2`.
The lemmas `..._eq_old` say that the steps are the same. All other proofs are new and use only the contracts of the
called functions: sums, products and inverse of balls, `ball_widen`, and the kernels.

The kernels work on a memory: a number at every address. A kernel is a set of possible results (`Prog`), because the
order of its threads is not fixed; that there is a result is the lemma `exists_...` beside each kernel. Whole numbers
(sizes, places, lists of indices) are exact here. That they fit into 32 or 64 bits is not part of these theorems.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.exact_arith
open NSOrbit.Rnd39Aux1 (wide_rnd_14)

namespace arith.kernels.balls

/-! ### Pairs: high word and low word -/

lemma excess_nonneg (h l : ℝ) : 0 ≤ excess h l := le_max_right _ _

lemma excess_le {h l : ℝ} (low : |l| ≤ 2 * u * |h|) : excess h l ≤ u * |h| :=
  max_le (by linarith) (mul_nonneg u_nonneg (abs_nonneg h))

/-- `pair_sum`, lines 14-20. -/
noncomputable irreducible_def pair_sum (M : ArithModel) (ah al bh bl : Float64Val) : Float64Val × Float64Val :=
  let (s, e) := sum_exact M ah bh
  let e := M.add_rn e (M.add_rn al bl)
  sum_exact M s e

theorem pair_sum_eq_old (M : ArithModel) (ah al bh bl : Float64Val) :
    pair_sum M ah al bh bl = pairSum M ah al bh bl := by
  simp only [pair_sum_def, sum_exact_eq_old]; rfl

/-- 1. If `l` is finite, so is `h`. 2. If `h` is finite, so are all inputs. 3. If `h` is finite and the low words are at
most `2^1000`, then `l` is finite and at most `u |h|`, and the error of `h + l` is bounded, in two ways: in general, and
by `4 u²` for low words that are small against their high words. -/
theorem pair_sum.contract (M : ArithModel) {ah al bh bl h l : Float64Val} (out : pair_sum M ah al bh bl = (h, l)) :
    (l.IsFin → h.IsFin) ∧
    (h.IsFin → ah.IsFin ∧ al.IsFin ∧ bh.IsFin ∧ bl.IsFin) ∧
    (h.IsFin → |al.val| ≤ 2 ^ (1000 : ℤ) → |bl.val| ≤ 2 ^ (1000 : ℤ) →
      l.IsFin ∧ |l.val| ≤ u * |h.val| ∧
      |h.val + l.val - (ah.val + al.val + bh.val + bl.val)| ≤
        (2 + u) * u * |al.val + bl.val| + u ^ 2 * |ah.val + bh.val| ∧
      (|al.val| ≤ 2 * u * |ah.val| → |bl.val| ≤ 2 * u * |bh.val| →
        |h.val + l.val - (ah.val + al.val + bh.val + bl.val)| ≤ 4 * u ^ 2 * (|ah.val| + |bh.val|))) := by
  have steps := out
  rw [pair_sum_def] at steps
  rcases h1 : sum_exact M ah bh with ⟨s, e⟩
  rw [h1] at steps
  have inputs : h.IsFin → ah.IsFin ∧ al.IsFin ∧ bh.IsFin ∧ bl.IsFin := by
    intro h_fin
    obtain ⟨fs, fe, -⟩ := (sum_exact.contract M steps).2.1 h_fin
    have f1 := (sum_exact.contract M h1).2.1 fs
    have f2 := add_rn_isFin_args M (add_rn_isFin_args M fe).2
    exact ⟨f1.1, f2.1, f1.2.1, f2.2⟩
  refine ⟨fun h_l => ((sum_exact.contract M steps).2.2.1 h_l).1, inputs, fun h_fin hal hbl => ?_⟩
  rw [pair_sum_eq_old] at out
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h_fin
  obtain ⟨ahv, hah, alv, hal', bhv, hbh, blv, hbl', sv, _, tv, _, wv, _, vv, _, lv, _, rfl, rfl, rfl, rfl, -, -, -, e4,
      r1, r2, r3⟩ :=
    rnd_09 M ah al bh bl v hv (by rw [out]) (by rintro _ _ rfl; exact hal) (by rintro _ _ rfl; exact hbl)
  rw [out] at e4
  change l = _ at e4
  subst e4
  refine ⟨trivial, r1, le_trans r2 ?_, fun h1 h2 => r3 ⟨h1, h2⟩⟩
  have t1 : |ahv + bhv - M.rn (ahv + bhv)| ≤ u * |ahv + bhv| := by
    rw [abs_sub_comm]; exact rn_add_err M hah.1 hbh.1
  have t2 : |M.rn (alv + blv)| ≤ (1 + u) * |alv + blv| := by
    have := rn_add_err M hal'.1 hbl'.1
    have := abs_add_le (M.rn (alv + blv) - (alv + blv)) (alv + blv)
    rw [sub_add_cancel] at this
    linarith
  have t3 := mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add t1 t2)) u_nonneg
  simp only [Float64Val.val]
  linarith

/-- `pair_prod`, lines 23-30. -/
noncomputable irreducible_def pair_prod (M : ArithModel) (ah al bh bl : Float64Val) : Float64Val × Float64Val :=
  let top := M.mul_rn ah bh
  let err := M.fma_rn ah bh top.neg
  let cross := M.fma_rn al bh err
  let e := M.fma_rn ah bl cross
  (top, e)

theorem pair_prod_eq_old (M : ArithModel) (ah al bh bl : Float64Val) :
    pair_prod M ah al bh bl = pairProd M ah al bh bl := by
  rw [pair_prod_def]; rfl

/-- A product with exact value 0 is formed without error. -/
private lemma fma_rn_eq_zero (M : ArithModel) {a b c : Float64Val} (fa : a.IsFin) (fb : b.IsFin) (fc : c.IsFin)
    (h : a.val * b.val + c.val = 0) : M.fma_rn a b c = float64Zero := by
  rw [fma_rn_finite M fa fb fc, h, roundRNVal_eq_self M isFloat64_zero]; rfl

private lemma pair_prod_eq_zero (M : ArithModel) {ah al bh bl : Float64Val} (f1 : ah.IsFin) (f2 : al.IsFin) (f3 : bh.IsFin)
    (f4 : bl.IsFin) (al_small : |al.val| ≤ 2 * u * |ah.val|) (bl_small : |bl.val| ≤ 2 * u * |bh.val|)
    (h : ah.val * bh.val = 0) : pair_prod M ah al bh bl = (float64Zero, float64Zero) := by
  have top : M.mul_rn ah bh = float64Zero := by
    rw [mul_rn_finite M f1 f3, h, roundRNVal_eq_self M isFloat64_zero]; rfl
  have low : ∀ {h l : Float64Val}, |l.val| ≤ 2 * u * |h.val| → h.val = 0 → l.val = 0 := fun hl h0 => by
    rw [h0, abs_zero, mul_zero] at hl; exact abs_nonpos_iff.1 hl
  have h1 : al.val * bh.val = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · rw [low al_small h, zero_mul]
    · rw [h, mul_zero]
  have h2 : ah.val * bl.val = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · rw [h, zero_mul]
    · rw [low bl_small h, mul_zero]
  rw [pair_prod_def]
  simp only [top]
  rw [fma_rn_eq_zero M f1 f3 (c := float64Zero.neg) trivial (by rw [h, val_neg, val_float64Zero]; simp),
    fma_rn_eq_zero M f2 f3 isFin_float64Zero (by rw [h1, val_float64Zero, add_zero]),
    fma_rn_eq_zero M f1 f4 isFin_float64Zero (by rw [h2, val_float64Zero, add_zero])]

/-- The bounds for general `α` and `β`. -/
private lemma pair_prod_bounds (M : ArithModel) {ah al bh bl p e : Float64Val} {α β : ℝ}
    (out : pair_prod M ah al bh bl = (p, e)) (α_range : α ∈ Set.Icc (0 : ℝ) 2) (β_range : β ∈ Set.Icc (0 : ℝ) 2)
    (al_small : ah.IsFin → al.IsFin → |al.val| ≤ α * u * |ah.val|)
    (bl_small : bh.IsFin → bl.IsFin → |bl.val| ≤ β * u * |bh.val|) (e_fin : e.IsFin) :
    p.IsFin ∧ (ah.IsFin ∧ al.IsFin ∧ bh.IsFin ∧ bl.IsFin) ∧
    |p.val + e.val - (ah.val + al.val) * (bh.val + bl.val)| ≤
      (2 + 2 * α + β + α * β + u * (1 + α)) * u ^ 2 * |ah.val * bh.val| + 2 * etaMin ∧
    |e.val| ≤ (1 + u) ^ 2 * u * (1 + α + β) * |ah.val * bh.val| + 3 * etaMin ∧
    (|e.val| ≤ |p.val| ∨ (p.val = 0 ∧ e.val = 0)) := by
  have p_fin : p.IsFin := by
    rw [pair_prod_def] at out
    simp only [Prod.mk.injEq] at out
    obtain ⟨rfl, rfl⟩ := out
    exact isFin_neg_iff.1 (fma_rn_isFin_args M (fma_rn_isFin_args M (fma_rn_isFin_args M e_fin).2.2).2.2).2.2
  rw [pair_prod_eq_old] at out
  obtain ⟨pv, hp, rfl⟩ := exists_finite_of_isFin p_fin
  obtain ⟨ev, he, rfl⟩ := exists_finite_of_isFin e_fin
  obtain ⟨ahv, _, alv, _, bhv, _, blv, _, rfl, rfl, rfl, rfl, r1, r2, r3, -⟩ :=
    rnd_10 M ah al bh bl α β pv hp ev he out α_range β_range
      (by rintro _ _ _ _ rfl rfl; exact al_small trivial trivial)
      (by rintro _ _ _ _ rfl rfl; exact bl_small trivial trivial)
  exact ⟨trivial, ⟨trivial, trivial, trivial, trivial⟩, r1, r2, r3⟩

/-- The excess of a low word as a factor. -/
private lemma exists_excess_factor {h l : ℝ} (low : |l| ≤ 2 * u * |h|) :
    ∃ α' ∈ Set.Icc (0 : ℝ) 1, |l| ≤ (1 + α') * u * |h| ∧ α' * (u * |h|) = excess h l := by
  rcases eq_or_ne h 0 with rfl | h0
  · have l0 : |l| = 0 := le_antisymm (by simpa using low) (abs_nonneg l)
    exact ⟨0, by norm_num, by simp [l0], by simp [excess, l0]⟩
  · have pos : 0 < u * |h| := mul_pos u_pos (abs_pos.2 h0)
    have e : excess h l / (u * |h|) * (u * |h|) = excess h l := div_mul_cancel₀ _ pos.ne'
    refine ⟨excess h l / (u * |h|), ⟨div_nonneg (excess_nonneg h l) pos.le, (div_le_one pos).2 (excess_le low)⟩, ?_, e⟩
    have := le_max_left (|l| - u * |h|) 0
    change _ ≤ excess h l at this
    linarith

/-- Low words at most `α u |ah|` and `β u |bh|`, with `α` and `β` between 0 and 2.
1. If `e` is finite, then so are `p` and all inputs, 2. `p + e` is the product of the pairs up to the stated error,
3. `e` is not larger than `p`, and at most `2^1000`.
4. Bounds for the error and for `e` in terms of the excess of the low words above `u |ah|` and `u |bh|`.
5. If the inputs are finite and `ah bh = 0`, then `p` and `e` are 0. -/
theorem pair_prod.contract (M : ArithModel) {ah al bh bl p e : Float64Val} {α β : ℝ}
    (out : pair_prod M ah al bh bl = (p, e)) (α_range : α ∈ Set.Icc (0 : ℝ) 2) (β_range : β ∈ Set.Icc (0 : ℝ) 2)
    (al_small : ah.IsFin → al.IsFin → |al.val| ≤ α * u * |ah.val|)
    (bl_small : bh.IsFin → bl.IsFin → |bl.val| ≤ β * u * |bh.val|) :
    (e.IsFin → p.IsFin ∧ (ah.IsFin ∧ al.IsFin ∧ bh.IsFin ∧ bl.IsFin) ∧
      |p.val + e.val - (ah.val + al.val) * (bh.val + bl.val)| ≤
        (2 + 2 * α + β + α * β + u * (1 + α)) * u ^ 2 * |ah.val * bh.val| + 2 * etaMin ∧
      |e.val| ≤ (1 + u) ^ 2 * u * (1 + α + β) * |ah.val * bh.val| + 3 * etaMin ∧
      (|e.val| ≤ |p.val| ∨ (p.val = 0 ∧ e.val = 0)) ∧ |e.val| ≤ 2 ^ (1000 : ℤ) ∧
      |p.val + e.val - (ah.val + al.val) * (bh.val + bl.val)| ≤
        (6 + 3 * u) * u ^ 2 * |ah.val * bh.val| + 4 * u * (excess ah.val al.val * |bh.val|) +
          2 * u * (excess bh.val bl.val * |ah.val|) + 2 * etaMin ∧
      |e.val| ≤ (1 + u) ^ 2 * (3 * u * |ah.val * bh.val| + excess ah.val al.val * |bh.val| +
        excess bh.val bl.val * |ah.val|) + 3 * etaMin) ∧
    (ah.IsFin → al.IsFin → bh.IsFin → bl.IsFin → ah.val * bh.val = 0 → p = float64Zero ∧ e = float64Zero) := by
  have hu := u_nonneg
  have wide : ∀ {γ : ℝ} {x : Float64Val}, γ ∈ Set.Icc (0 : ℝ) 2 → γ * u * |x.val| ≤ 2 * u * |x.val| := fun hγ =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ.2 hu) (abs_nonneg _)
  refine ⟨fun e_fin => ?_, fun f1 f2 f3 f4 h => ?_⟩
  swap
  · have := pair_prod_eq_zero M f1 f2 f3 f4 ((al_small f1 f2).trans (wide α_range)) ((bl_small f3 f4).trans (wide β_range)) h
    rw [out] at this
    exact Prod.mk.injEq .. ▸ this
  obtain ⟨p_fin, ⟨f1, f2, f3, f4⟩, r1, r2, r3⟩ := pair_prod_bounds M out α_range β_range al_small bl_small e_fin
  obtain ⟨α', hα, a1, a2⟩ := exists_excess_factor ((al_small f1 f2).trans (wide α_range))
  obtain ⟨β', hβ, b1, b2⟩ := exists_excess_factor ((bl_small f3 f4).trans (wide β_range))
  obtain ⟨-, -, s1, s2, -⟩ := pair_prod_bounds M (α := 1 + α') (β := 1 + β') out
    ⟨by linarith [hα.1], by linarith [hα.2]⟩ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩ (fun _ _ => a1) (fun _ _ => b1) e_fin
  have Q0 : 0 ≤ |ah.val * bh.val| := abs_nonneg _
  have ea : excess ah.val al.val * |bh.val| = α' * (u * |ah.val * bh.val|) := by rw [← a2, abs_mul]; ring
  have eb : excess bh.val bl.val * |ah.val| = β' * (u * |ah.val * bh.val|) := by rw [← b2, abs_mul]; ring
  refine ⟨p_fin, ⟨f1, f2, f3, f4⟩, r1, r2, r3, ?_, ?_, ?_⟩
  · have hp : p.val = M.rn (ah.val * bh.val) := by
      have hp : p = M.mul_rn ah bh := by rw [pair_prod_def] at out; exact (congrArg Prod.fst out).symm
      rw [hp] at p_fin ⊢; exact mul_rn_val M p_fin
    have h1 := abs_rn_sub_le M (ah.val * bh.val)
    rw [← hp] at h1
    have h2 := abs_val_le_omegaMax p_fin
    have h3 := omegaMax_lt_two_zpow
    have h4 : |ah.val * bh.val| ≤ 2 ^ (1025 : ℤ) := by
      have t1 := abs_sub_abs_le_abs_sub (ah.val * bh.val) p.val
      rw [abs_sub_comm] at t1
      have t2 : etaMin ≤ 1 := by rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
      have t3 : (2 : ℝ) ^ (1025 : ℤ) = 2 * 2 ^ (1024 : ℤ) := zpow_one_add₀ two_ne_zero 1024
      have t4 : (4 : ℝ) ≤ 2 ^ (1024 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
      have t5 := mul_le_mul_of_nonneg_right (u_le.trans (by norm_num : (1 : ℝ) / 10 ^ 15 ≤ 1 / 4)) Q0
      rw [t3]
      clear t3
      generalize (2 : ℝ) ^ (1024 : ℤ) = P at *
      linarith
    refine le_trans s2 ?_
    have h5 : (1 + u) ^ 2 * u * (1 + (1 + α') + (1 + β')) ≤ 2 ^ (-49 : ℤ) := by
      have t1 : (1 + u) ^ 2 ≤ 2 := by nlinarith [u_le]
      calc (1 + u) ^ 2 * u * (1 + (1 + α') + (1 + β')) ≤ 2 * u * 5 := by
            have := hα.2; have := hβ.2; have := hα.1; have := hβ.1
            gcongr
            linarith
        _ ≤ _ := by rw [u_eq]; norm_num
    have h6 := mul_le_mul h5 h4 Q0 (by positivity)
    rw [← zpow_add₀ two_ne_zero] at h6
    have h7 : 3 * etaMin ≤ 2 ^ (976 : ℤ) := by
      rw [etaMin_eq]
      calc 3 * (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (2 : ℤ) * 2 ^ (-1074 : ℤ) := by gcongr; norm_num
        _ = 2 ^ (-1072 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num
        _ ≤ _ := zpow_le_zpow_right₀ one_le_two (by norm_num)
    have h8 : (2 : ℝ) ^ (976 : ℤ) + 2 ^ (976 : ℤ) ≤ 2 ^ (1000 : ℤ) := by
      rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact le_trans (add_le_add h6 h7) h8
  · refine le_trans s1 ?_
    rw [ea, eb]
    have t0 : 0 ≤ u ^ 2 * |ah.val * bh.val| := by positivity
    have t1 : 2 + 2 * (1 + α') + (1 + β') + (1 + α') * (1 + β') + u * (1 + (1 + α')) ≤ 6 + 3 * u + 4 * α' + 2 * β' := by
      nlinarith [mul_nonneg hα.1 (sub_nonneg.2 hβ.2), mul_nonneg hu (sub_nonneg.2 hα.2)]
    have := mul_le_mul_of_nonneg_right t1 t0
    linarith
  · refine le_trans s2 (le_of_eq ?_)
    rw [ea, eb]; ring

/-- The assumptions of `pair_prod.contract` can hold together, with finite `e`: `1 * 1`. -/
example (M : ArithModel) : ∃ p e, pair_prod M float64One float64Zero float64One float64Zero = (p, e) ∧ e.IsFin ∧
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 2 ∧ |float64Zero.val| ≤ 1 * u * |float64One.val| := by
  have h1 : M.mul_rn float64One float64One = float64One := by
    have := mul_rn_of_exact M (a := float64One) (b := float64One) trivial trivial
      (by simpa [float64One, Float64Val.val] using isFloat64_one)
    exact eq_of_isFin_val (by rw [this]; trivial) trivial (by rw [this]; simp [float64One, Float64Val.val])
  have h0 : ∀ a b c : Float64Val, a.IsFin → b.IsFin → c.IsFin → a.val * b.val + c.val = 0 →
      (M.fma_rn a b c).IsFin ∧ (M.fma_rn a b c).val = 0 := by
    intro a b c ha hb hc h
    have hf : (M.fma_rn a b c).IsFin := by
      rw [fma_rn_finite M ha hb hc, h, roundRNVal_isFin_iff, rn_zero, abs_zero]; exact omegaMax_nonneg
    exact ⟨hf, by rw [fma_rn_val M hf, h, rn_zero]⟩
  obtain ⟨f1, v1⟩ := h0 float64One float64One float64One.neg trivial trivial trivial
    (by simp [float64One, Float64Val.val, Float64Val.neg])
  obtain ⟨f2, v2⟩ := h0 float64Zero float64One _ trivial trivial f1 (by rw [v1]; simp [float64Zero, Float64Val.val])
  obtain ⟨f3, -⟩ := h0 float64One float64Zero _ trivial trivial f2 (by rw [v2]; simp [float64Zero, Float64Val.val])
  refine ⟨_, _, rfl, ?_, by norm_num, by simpa [float64Zero, float64One, Float64Val.val] using u_nonneg⟩
  rw [pair_prod_def]; simp only [h1]; exact f3

/-- One term `(ah + al) (bh + bl)` of a long sum. -/
structure Term where
  ah : Float64Val
  al : Float64Val
  bh : Float64Val
  bl : Float64Val

namespace Term

/-- The exact value of the term. -/
def value (t : Term) : ℝ := (t.ah.val + t.al.val) * (t.bh.val + t.bl.val)
/-- The size `|ah bh|`. -/
def size (t : Term) : ℝ := |t.ah.val * t.bh.val|
/-- The excess of each low word times the high word of the other factor. -/
noncomputable def spill (t : Term) : ℝ :=
  excess t.ah.val t.al.val * |t.bh.val| + excess t.bh.val t.bl.val * |t.ah.val|
/-- All four words are finite. -/
def Fin (t : Term) : Prop := t.ah.IsFin ∧ t.al.IsFin ∧ t.bh.IsFin ∧ t.bl.IsFin
/-- Finite low words are at most `2 u` times finite high words. -/
def Low (t : Term) : Prop := (t.ah.IsFin → t.al.IsFin → |t.al.val| ≤ 2 * u * |t.ah.val|) ∧
  (t.bh.IsFin → t.bl.IsFin → |t.bl.val| ≤ 2 * u * |t.bh.val|)

lemma size_nonneg (t : Term) : 0 ≤ t.size := abs_nonneg _
lemma spill_nonneg (t : Term) : 0 ≤ t.spill :=
  add_nonneg (mul_nonneg (excess_nonneg _ _) (abs_nonneg _)) (mul_nonneg (excess_nonneg _ _) (abs_nonneg _))

end Term

/-- `pair_fma_unnormalised`, lines 33-39: the new running pair. -/
noncomputable irreducible_def pair_fma_unnormalised (M : ArithModel) (gh gl ah al bh bl : Float64Val) :
    Float64Val × Float64Val :=
  let (p, e) := pair_prod M ah al bh bl
  let (gh, t) := sum_exact M gh p
  let gl := M.add_rn gl (M.add_rn t e)
  (gh, gl)

theorem pair_fma_unnormalised_eq_old (M : ArithModel) (gh gl ah al bh bl : Float64Val) :
    pair_fma_unnormalised M gh gl ah al bh bl = pairFmaUnnorm M gh gl ah al bh bl := by
  simp only [pair_fma_unnormalised_def, pair_prod_eq_old, sum_exact_eq_old]; rfl

/-- The loop that every caller of `pair_fma_unnormalised` runs: one step for each term, starting from two zeros. -/
noncomputable def pair_fma_loop (M : ArithModel) (terms : List Term) : Float64Val × Float64Val :=
  terms.foldl (fun g t => pair_fma_unnormalised M g.1 g.2 t.ah t.al t.bh t.bl) (float64Zero, float64Zero)

/-- The factor `9 + 4 n + n (n + 1) / 2` in the error of `n` steps. -/
noncomputable def loopFactor (n : ℕ) : ℝ := 9 + 4 * n + n * (n + 1) / 2

private lemma loopFactor_eq_old (n : ℕ) : (onePassXnNat n : ℝ) = loopFactor n := by
  have : ((n * (n + 1) / 2 : ℕ) : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd two_ne_zero]; push_cast; ring
  simp only [onePassXnNat, loopFactor]
  push_cast [this]
  ring

lemma loopFactor_nonneg (n : ℕ) : 0 ≤ loopFactor n := by unfold loopFactor; positivity

lemma loopFactor_mono {m n : ℕ} (h : m ≤ n) : loopFactor m ≤ loopFactor n := by
  have : (m : ℝ) ≤ n := Nat.cast_le.2 h
  unfold loopFactor; gcongr

private lemma onePassLoop_eq (M : ArithModel) : ∀ (n : ℕ) (f : Fin n → Term),
    onePassLoop M n (fun k => (f k).ah) (fun k => (f k).al) (fun k => (f k).bh) (fun k => (f k).bl) =
      pair_fma_loop M (List.ofFn f)
  | 0, _ => rfl
  | n + 1, f => by
    have ih := onePassLoop_eq M n (f ∘ Fin.castSucc)
    rw [List.ofFn_succ', List.concat_eq_append]
    simp only [pair_fma_loop, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change _ = pair_fma_unnormalised M (pair_fma_loop M _).1 (pair_fma_loop M _).2 _ _ _ _
    rw [show (fun i : Fin n => f i.castSucc) = f ∘ Fin.castSucc from rfl, ← ih, pair_fma_unnormalised_eq_old]
    rfl

private lemma onePassAllFin_term (M : ArithModel) : ∀ (n : ℕ) (f : Fin n → Term),
    onePassAllFin M n (fun k => (f k).ah) (fun k => (f k).al) (fun k => (f k).bh) (fun k => (f k).bl) →
      ∀ i, (f i).Fin
  | 0, _, _, i => i.elim0
  | n + 1, f, h, i => by
    refine Fin.lastCases ?_ (fun i' => onePassAllFin_term M n (f ∘ Fin.castSucc) h.1 i') i
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private lemma sizeExcess_eq {h l : ℝ} (low : |l| ≤ 2 * u * |h|) :
    u * |h| * sizeExcess h l = excess h l ∧ sizeExcess h l ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sizeExcess sizeAlpha
  split_ifs with h0
  · subst h0
    have l0 : |l| = 0 := le_antisymm (by simpa using low) (abs_nonneg l)
    simp [excess, l0]
  · have pos : 0 < u * |h| := mul_pos u_pos (abs_pos.2 h0)
    refine ⟨?_, le_max_right _ _, max_le ?_ zero_le_one⟩
    · rw [mul_max_of_nonneg _ _ pos.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ pos.ne']; rfl
    · rw [sub_le_iff_le_add, div_le_iff₀ pos]; linarith

/-- The extra terms of the old error bound are below `2^-1060`. -/
private lemma loop_extra {n : ℕ} (hn : n ≤ 4095) {s : ℝ} (hs : s ≤ 2 * n) :
    u ^ 2 * (1 + u) ^ (n + 2) * (loopFactor n * (n * 2 ^ (-1015 : ℤ)) + (n + 5) * (2 ^ (-1015 : ℤ) * s)) +
      2 * n * etaMin ≤ 2 ^ (-1060 : ℤ) := by
  have n1 : (n : ℝ) ≤ 4095 := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp : (1 + u) ^ (n + 2) ≤ 2 := KitFloat.one_add_u_pow_le_two (by omega)
  have hx : loopFactor n ≤ 2 ^ 24 := by unfold loopFactor; nlinarith
  have h1 : loopFactor n * (n * 2 ^ (-1015 : ℤ)) + (n + 5) * (2 ^ (-1015 : ℤ) * s) ≤ 2 ^ (-1015 : ℤ) * 2 ^ 37 := by
    have t : loopFactor n * n + (n + 5) * s ≤ 2 ^ 37 := by nlinarith [loopFactor_nonneg n]
    have := mul_le_mul_of_nonneg_left t (show (0 : ℝ) ≤ 2 ^ (-1015 : ℤ) by positivity)
    linarith
  have h2 : u ^ 2 * (1 + u) ^ (n + 2) * (loopFactor n * (n * 2 ^ (-1015 : ℤ)) + (n + 5) * (2 ^ (-1015 : ℤ) * s)) ≤
      u ^ 2 * 2 * (2 ^ (-1015 : ℤ) * 2 ^ 37) :=
    (mul_le_mul_of_nonneg_left h1 (by have := one_add_u_pos; positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg u)) (by positivity))
  have h3 : u ^ 2 * 2 * (2 ^ (-1015 : ℤ) * 2 ^ 37) = (2 : ℝ) ^ (-1083 : ℤ) := by
    rw [u_eq, ← zpow_natCast, ← zpow_mul, ← zpow_natCast]
    calc _ = (2 : ℝ) ^ (-53 * ((2 : ℕ) : ℤ)) * 2 ^ (1 : ℤ) * (2 ^ (-1015 : ℤ) * 2 ^ (((37 : ℕ) : ℤ))) := by rw [zpow_one]
      _ = _ := by simp only [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
  have h4 : 2 * n * etaMin ≤ 2 ^ (-1061 : ℤ) := by
    calc 2 * n * etaMin ≤ 2 ^ (13 : ℤ) * etaMin := mul_le_mul_of_nonneg_right (by norm_num; linarith) etaMin_nonneg
      _ = _ := by rw [etaMin_eq, ← zpow_add₀ two_ne_zero]; norm_num
  have h5 : (2 : ℝ) ^ (-1083 : ℤ) ≤ 2 ^ (-1061 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have h6 : (2 : ℝ) ^ (-1060 : ℤ) = 2 * 2 ^ (-1061 : ℤ) := by rw [← zpow_one_add₀ two_ne_zero]; norm_num
  rw [h3] at h2
  linarith

/-- `0 + 0` has the sum 0 and the error 0. -/
private lemma sum_exact_zero (M : ArithModel) : sum_exact M float64Zero float64Zero = (float64Zero, float64Zero) := by
  obtain ⟨s, e, h⟩ : ∃ s e, sum_exact M float64Zero float64Zero = (s, e) := ⟨_, _, rfl⟩
  obtain rfl : s = float64Zero := by rw [(sum_exact.contract M h).1, add_rn_zero_zero]
  obtain ⟨-, -, c2, -, c3⟩ := sum_exact.contract M h
  have fe : e.IsFin := c3 trivial (by rw [val_float64Zero, abs_zero]; exact omegaMax_pos)
  have e0 := (c2 fe).2.1
  rw [val_float64Zero, zero_add, zero_add] at e0
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fe
  obtain rfl : v = 0 := e0
  rw [h]; rfl

/-- If all products of high words are 0, the loop ends with two zeros. -/
lemma pair_fma_loop_zero (M : ArithModel) {terms : List Term} (fin : ∀ t ∈ terms, t.Fin) (low : ∀ t ∈ terms, t.Low)
    (zero : ∀ t ∈ terms, t.ah.val * t.bh.val = 0) : pair_fma_loop M terms = (float64Zero, float64Zero) := by
  have step : ∀ t ∈ terms, pair_fma_unnormalised M float64Zero float64Zero t.ah t.al t.bh t.bl =
      (float64Zero, float64Zero) := by
    intro t ht
    obtain ⟨f1, f2, f3, f4⟩ := fin t ht
    rw [pair_fma_unnormalised_def, pair_prod_eq_zero M f1 f2 f3 f4 ((low t ht).1 f1 f2) ((low t ht).2 f3 f4) (zero t ht)]
    simp only [sum_exact_zero, add_rn_zero_zero]
  clear fin low zero
  unfold pair_fma_loop
  induction terms with
  | nil => rfl
  | cons t l ih =>
    rw [List.foldl_cons, step t List.mem_cons_self]
    exact ih fun t ht => step t (List.mem_cons_of_mem _ ht)

/-- All numbers of one step of the loop are finite: the pair `g` before the step, the four words of the term, the
product `(p, e)`, the sum `(g, t)`, the number `z = t + e`, and the new low word. -/
def PairStepFinite (M : ArithModel) (g : Float64Val × Float64Val) (t : Term) : Prop :=
  let p := pair_prod M t.ah t.al t.bh t.bl
  let s := sum_exact M g.1 p.1
  let z := M.add_rn s.2 p.2
  g.1.IsFin ∧ g.2.IsFin ∧ t.Fin ∧ p.1.IsFin ∧ p.2.IsFin ∧ s.1.IsFin ∧ s.2.IsFin ∧ z.IsFin ∧ (M.add_rn g.2 z).IsFin

/-- If the two words at the end of the loop are finite, so is every number of every step. -/
private lemma pair_fma_loop_steps_finite (M : ArithModel) (terms : List Term) :
    (pair_fma_loop M terms).1.IsFin → (pair_fma_loop M terms).2.IsFin →
      ∀ pre t post, terms = pre ++ t :: post → PairStepFinite M (pair_fma_loop M pre) t := by
  induction terms using List.reverseRecOn with
  | nil => intro _ _ pre t post h; simp at h
  | append_singleton l x ih =>
    intro f1 f2 pre t post split
    have e : pair_fma_loop M (l ++ [x]) =
        pairFmaUnnorm M (pair_fma_loop M l).1 (pair_fma_loop M l).2 x.ah x.al x.bh x.bl := by
      rw [← pair_fma_unnormalised_eq_old]; simp [pair_fma_loop]
    rw [e] at f1 f2
    have step := NSOrbit.Rnd20Main.pairFmaStepFin_of_out_fin M _ _ _ _ _ _ ⟨f1, f2⟩
    unfold pairFmaStepFin at step
    rw [← pair_prod_eq_old] at step
    simp only [← sum_exact_eq_old] at step
    obtain ⟨g1, g2, t1, t2, t3, t4, p1, p2, s1, s2, z, n⟩ := step
    rcases List.eq_nil_or_concat post with rfl | ⟨post', y, rfl⟩
    · have h := List.append_inj' split rfl
      obtain ⟨rfl, h⟩ := h
      obtain rfl := List.cons.inj h |>.1
      exact ⟨g1, g2, ⟨t1, t2, t3, t4⟩, p1, p2, s1, s2, z, n⟩
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
      obtain ⟨h, -⟩ := List.append_inj' split rfl
      exact ih g1 g2 pre t post' h

/-- The whole loop with at most 4095 terms, whose finite low words are at most `2 u` times the high words, followed by
one `sum_exact` with result `(h, l)`. 1. If `h` is finite, so are all words of all terms and `l`; `l` is at most
`u |h|`; and `h + l` is the exact sum of the terms up to the stated error. 2. If `h` is not finite, neither is `l`.
3. If all words are finite and all products `ah bh` are 0, the loop ends with two zeros. 4. If `h` is finite, so are all
numbers of every step of the loop (`PairStepFinite`). -/
theorem pair_fma_unnormalised.contract (M : ArithModel) {terms : List Term} {h l : Float64Val}
    (steps : terms.length ≤ 4095) (low : ∀ t ∈ terms, t.Low)
    (out : sum_exact M (pair_fma_loop M terms).1 (pair_fma_loop M terms).2 = (h, l)) :
    (h.IsFin → (∀ t ∈ terms, t.Fin) ∧ l.IsFin ∧ |l.val| ≤ u * |h.val| ∧
      |h.val + l.val - (terms.map Term.value).sum| ≤
        (1 + u) ^ (terms.length + 2) * (loopFactor terms.length * u ^ 2 * (terms.map Term.size).sum +
          (terms.length + 5) * u * (terms.map Term.spill).sum) + 2 ^ (-1060 : ℤ)) ∧
    (l.IsFin → h.IsFin) ∧
    ((∀ t ∈ terms, t.Fin) → (∀ t ∈ terms, t.ah.val * t.bh.val = 0) →
      pair_fma_loop M terms = (float64Zero, float64Zero)) ∧
    (h.IsFin → ∀ pre t post, terms = pre ++ t :: post → PairStepFinite M (pair_fma_loop M pre) t) := by
  refine ⟨fun h_fin => ?_, fun hl => ((sum_exact.contract M out).2.2.1 hl).1, fun f z => pair_fma_loop_zero M f low z,
    fun h_fin => pair_fma_loop_steps_finite M terms ((sum_exact.contract M out).2.1 h_fin).1
      ((sum_exact.contract M out).2.1 h_fin).2.1⟩
  obtain ⟨n, f, rfl⟩ : ∃ (n : ℕ) (f : Fin n → Term), terms = List.ofFn f := ⟨_, terms.get, (List.ofFn_get terms).symm⟩
  rw [List.length_ofFn] at steps
  have low' : ∀ i, (f i).Low := fun i => low _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  simp only [List.forall_mem_ofFn_iff, List.map_ofFn, List.sum_ofFn, List.length_ofFn, Function.comp_apply]
  rcases Nat.eq_zero_or_pos n with rfl | n_pos
  · have z : pair_fma_loop M (List.ofFn f) = (float64Zero, float64Zero) := by simp [pair_fma_loop]
    rw [z] at out
    obtain ⟨-, -, c2, -, c3⟩ := sum_exact.contract M out
    obtain ⟨-, c4, c5⟩ := c2 (c3 h_fin (by rw [val_float64Zero, abs_zero]; exact omegaMax_pos))
    refine ⟨fun i => i.elim0, c3 h_fin (by rw [val_float64Zero, abs_zero]; exact omegaMax_pos), c5, ?_⟩
    rw [c4]; simp [val_float64Zero]
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin h_fin
  rw [← onePassLoop_eq, sum_exact_eq_old] at out
  obtain ⟨all, lv, hlv, e1, r1, r2⟩ := rnd_20 M n (fun k => (f k).ah) (fun k => (f k).al) (fun k => (f k).bh)
    (fun k => (f k).bl) v hv n_pos steps
    (fun k _ _ _ _ h1 h2 => by have := (low' k).1; rw [h1, h2] at this; exact this trivial trivial)
    (fun k _ _ _ _ h1 h2 => by have := (low' k).2; rw [h1, h2] at this; exact this trivial trivial) (by rw [out])
  have fin := onePassAllFin_term M n f all
  rw [out] at e1
  change l = _ at e1
  subst e1
  refine ⟨fin, trivial, r1, ?_⟩
  refine le_trans r2 ?_
  have ex := fun k => sizeExcess_eq ((low' k).1 (fin k).1 (fin k).2.1)
  have ey := fun k => sizeExcess_eq ((low' k).2 (fin k).2.2.1 (fin k).2.2.2)
  set s : Fin n → ℝ := fun k =>
    sizeExcess (f k).ah.val (f k).al.val + sizeExcess (f k).bh.val (f k).bl.val with hs
  have s2 : ∑ k, s k ≤ 2 * n := by
    have : ∑ k, s k ≤ ∑ _k : Fin n, (2 : ℝ) := Finset.sum_le_sum fun k _ => by
      have := (ex k).2.2; have := (ey k).2.2; simp only [hs]; linarith
    simpa [mul_comm] using this
  have e2 : ∑ k, (|(f k).ah.val * (f k).bh.val| + (2 : ℝ) ^ (-1015 : ℤ)) =
      ∑ k, (f k).size + n * 2 ^ (-1015 : ℤ) := by
    rw [Finset.sum_add_distrib]; simp [Term.size]
  have e3 : ∑ k, s k * (|(f k).ah.val * (f k).bh.val| + (2 : ℝ) ^ (-1015 : ℤ)) =
      (∑ k, s k * |(f k).ah.val * (f k).bh.val|) + 2 ^ (-1015 : ℤ) * ∑ k, s k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  have e4 : u * ∑ k, s k * |(f k).ah.val * (f k).bh.val| = ∑ k, (f k).spill := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Term.spill, ← (ex k).1, ← (ey k).1, hs, abs_mul]; ring
  have extra := loop_extra steps s2
  rw [loopFactor_eq_old]
  dsimp only
  rw [e2, e3]
  have e5 : u ^ 2 * (1 + u) ^ (n + 2) * (loopFactor n * (∑ k, (f k).size + n * 2 ^ (-1015 : ℤ)) +
      (n + 5) * ((∑ k, s k * |(f k).ah.val * (f k).bh.val|) + 2 ^ (-1015 : ℤ) * ∑ k, s k)) + 2 * n * etaMin =
      (1 + u) ^ (n + 2) * (loopFactor n * u ^ 2 * ∑ k, (f k).size + (n + 5) * u * ∑ k, (f k).spill) +
      (u ^ 2 * (1 + u) ^ (n + 2) * (loopFactor n * (n * 2 ^ (-1015 : ℤ)) + (n + 5) * (2 ^ (-1015 : ℤ) * ∑ k, s k)) +
      2 * n * etaMin) := by rw [← e4]; ring
  rw [e5]
  linarith

/-- The assumptions of `pair_fma_unnormalised.contract` can hold together: one term `1 * 1`. -/
example (M : ArithModel) := pair_fma_unnormalised.contract M (terms := [⟨float64One, float64Zero, float64One, float64Zero⟩])
  (by simp) (by simp [Term.Low, val_float64Zero, val_float64One, u_nonneg]) rfl

/-! ### Bounds of a ball -/

/-- `mag` of a real ball, line 44: the size of the high word. Exact. -/
noncomputable irreducible_def mag_R (a : RealBall) : Float64Val := a.hi.abs

theorem mag_R.contract (a : RealBall) :
    NonNegOrInf (mag_R a) ∧ ((mag_R a).IsFin ↔ a.hi.IsFin) ∧ (mag_R a).val = |a.hi.val| := by
  rw [mag_R_def]; exact ⟨nonNegOrInf_abs _, isFin_abs_iff, val_abs _⟩

/-- `mag` of a complex ball, line 45: a bound of the sum of the sizes of the high words. -/
noncomputable irreducible_def mag_C (M : ArithModel) (a : ComplexBall) : Float64Val := M.add_ru a.hi.abs a.ihi.abs

/-- The result is never below 0. If it is finite, both high words are finite, and it is at least the sum of their
sizes. So if it is 0, both are 0. If both high words are 0, it is 0. -/
theorem mag_C.contract (M : ArithModel) (a : ComplexBall) :
    NonNegOrInf (mag_C M a) ∧
    ((mag_C M a).IsFin → a.hi.IsFin ∧ a.ihi.IsFin ∧ |a.hi.val| + |a.ihi.val| ≤ (mag_C M a).val ∧
      ((mag_C M a).val = 0 → a.hi.val = 0 ∧ a.ihi.val = 0)) ∧
    (a.hi.IsFin → a.ihi.IsFin → a.hi.val = 0 → a.ihi.val = 0 → mag_C M a = float64Zero) := by
  rw [mag_C_def]
  refine ⟨nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _), fun h => ?_, fun f1 f2 h1 h2 => ?_⟩
  · obtain ⟨f1, f2⟩ := add_ru_isFin_args M h
    have le := le_add_ru_val M h
    rw [val_abs, val_abs] at le
    refine ⟨isFin_abs_iff.1 f1, isFin_abs_iff.1 f2, le, fun h0 => ?_⟩
    rw [h0] at le
    exact ⟨abs_nonpos_iff.1 (by linarith [abs_nonneg a.ihi.val]), abs_nonpos_iff.1 (by linarith [abs_nonneg a.hi.val])⟩
  · rw [add_ru_finite M (isFin_abs_iff.2 f1) (isFin_abs_iff.2 f2), val_abs, val_abs, h1, h2, abs_zero, add_zero,
      roundRUVal_eq_self M isFloat64_zero]; rfl

/-- `mid_bound`, line 48. -/
noncomputable irreducible_def mid_bound (M : ArithModel) (m : Float64Val) : Float64Val :=
  M.fma_ru m float64Pow2Neg52 m

/-- For `m ≥ 0`: 1. The result is never below 0. 2. If it is finite, so is `m`, and it is at least `(1 + 2 u) m`
(`2 u = 2^-52`). 3. If moreover `m` is at least the sum of the high words of one or two pairs with small low words, the
result is at least the size of the pairs (for one pair take 0 as the second). 4. If `m` is 0, so is the result. -/
theorem mid_bound.contract (M : ArithModel) {m : Float64Val} (m_nonneg : NonNegOrInf m) :
    NonNegOrInf (mid_bound M m) ∧ ((mid_bound M m).IsFin → m.IsFin ∧ (1 + 2 * u) * m.val ≤ (mid_bound M m).val) ∧
    ((mid_bound M m).IsFin → ∀ h l h₂ l₂ : Float64Val, h.IsFin → h₂.IsFin → SmallLow h l → SmallLow h₂ l₂ →
      |h.val| + |h₂.val| ≤ m.val → |h.val + l.val| + |h₂.val + l₂.val| ≤ (mid_bound M m).val) ∧
    (m.IsFin → m.val = 0 → mid_bound M m = float64Zero) := by
  have main : NonNegOrInf (mid_bound M m) ∧
      ((mid_bound M m).IsFin → m.IsFin ∧ (1 + 2 * u) * m.val ≤ (mid_bound M m).val) := by
    rw [mid_bound_def]
    refine ⟨nonNegOrInf_fma_ru M m_nonneg (nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)) m_nonneg, fun h => ?_⟩
    refine ⟨(fma_ru_isFin_args M h).1, le_trans (le_of_eq ?_) (le_fma_ru_val M h)⟩
    have : float64Pow2Neg52.val = 2 * u := by rw [u_eq]; simp only [float64Pow2Neg52, Float64Val.val]; norm_num
    rw [this]; ring
  refine ⟨main.1, main.2, fun f h l h₂ l₂ fh fh₂ s s₂ hm => ?_, fun f h0 => ?_⟩
  · have h1 := (main.2 f).2
    have := abs_add_le h.val l.val
    have := abs_add_le h₂.val l₂.val
    have := (s fh).2
    have := (s₂ fh₂).2
    have := mul_le_mul_of_nonneg_left hm u_nonneg
    linarith
  · rw [mid_bound_def, fma_ru_finite M f (b := float64Pow2Neg52) trivial f, h0, zero_mul, add_zero,
      roundRUVal_eq_self M isFloat64_zero]; rfl

/-- `ball_bound` of a real ball, line 51. -/
noncomputable irreducible_def ball_bound_R (M : ArithModel) (a : RealBall) : Float64Val :=
  M.add_ru (mid_bound M (mag_R a)) a.rad

/-- The result is never below 0 if the radius is not. If it is finite, then so are high word and radius; and if the
ball encloses `x`, the result is an upper bound of `|x|`. -/
theorem ball_bound_R.contract (M : ArithModel) (a : RealBall) :
    (NonNegOrInf a.rad → NonNegOrInf (ball_bound_R M a)) ∧
    ((ball_bound_R M a).IsFin → a.hi.IsFin ∧ a.rad.IsFin) ∧
    (∀ x : ℝ, Encloses a x → (ball_bound_R M a).IsFin → |x| ≤ (ball_bound_R M a).val) := by
  obtain ⟨m1, m2, m3⟩ := mag_R.contract a
  obtain ⟨b1, b2, -⟩ := mid_bound.contract M m1
  rw [ball_bound_R_def]
  have fin : (M.add_ru (mid_bound M (mag_R a)) a.rad).IsFin → a.hi.IsFin ∧ a.rad.IsFin := fun h =>
    ⟨m2.1 (b2 (add_ru_isFin_args M h).1).1, (add_ru_isFin_args M h).2⟩
  refine ⟨nonNegOrInf_add_ru M b1, fin, fun x a_encloses h => ?_⟩
  obtain ⟨fh, fr⟩ := fin h
  have b3 := (b2 (add_ru_isFin_args M h).1).2
  obtain ⟨-, low, err⟩ := a_encloses.finite fr fh
  refine le_trans ?_ (le_add_ru_val M h)
  rw [m3] at b3
  have t1 := abs_add_le (x - (a.hi.val + a.lo.val)) (a.hi.val + a.lo.val)
  have t2 := abs_add_le a.hi.val a.lo.val
  rw [sub_add_cancel] at t1
  linarith

/-- `ball_neg` of a real ball, line 56. Exact. -/
noncomputable irreducible_def ball_neg_R (a : RealBall) : RealBall := ⟨a.hi.neg, a.lo.neg, a.rad⟩

/-- Both words change their sign, the radius stays; the result encloses `-x`. -/
theorem ball_neg_R.contract (a : RealBall) :
    ((ball_neg_R a).hi = a.hi.neg ∧ (ball_neg_R a).lo = a.lo.neg ∧ (ball_neg_R a).rad = a.rad) ∧
    ∀ x : ℝ, Encloses a x → Encloses (ball_neg_R a) (-x) := by
  rw [ball_neg_R_def]
  refine ⟨⟨rfl, rfl, rfl⟩, fun x h => ⟨h.1, ?_⟩⟩
  exact (wide_rnd_14.1 a x h.2).1

/-- `ball_neg` of a complex ball, line 57. Exact. -/
noncomputable irreducible_def ball_neg_C (a : ComplexBall) : ComplexBall :=
  ⟨a.hi.neg, a.lo.neg, a.ihi.neg, a.ilo.neg, a.rad⟩

/-- All four words change their sign, the radius stays; the result encloses `-x`. -/
theorem ball_neg_C.contract (a : ComplexBall) :
    ball_neg_C a = ⟨a.hi.neg, a.lo.neg, a.ihi.neg, a.ilo.neg, a.rad⟩ ∧
    ∀ x : ℂ, EnclosesC a x → EnclosesC (ball_neg_C a) (-x) := by
  rw [ball_neg_C_def]; exact ⟨rfl, fun x h => ⟨h.1, (wide_rnd_14.2 a x h.2).1⟩⟩

/-- `ball_conj` of a complex ball, line 60. Exact. -/
noncomputable irreducible_def ball_conj_C (a : ComplexBall) : ComplexBall :=
  ⟨a.hi, a.lo, a.ihi.neg, a.ilo.neg, a.rad⟩

/-- The words of the imaginary part change their sign; the result encloses the conjugate of `x`. -/
theorem ball_conj_C.contract (a : ComplexBall) :
    ball_conj_C a = ⟨a.hi, a.lo, a.ihi.neg, a.ilo.neg, a.rad⟩ ∧
    ∀ x : ℂ, EnclosesC a x → EnclosesC (ball_conj_C a) (starRingEnd ℂ x) := by
  rw [ball_conj_C_def]; exact ⟨rfl, fun x h => ⟨h.1, (wide_rnd_14.2 a x h.2).2.1⟩⟩

/-- `ball_times_i` of a real ball, line 63. Exact. -/
noncomputable irreducible_def ball_times_i_R (a : RealBall) : ComplexBall :=
  ⟨float64Zero, float64Zero, a.hi, a.lo, a.rad⟩

/-- The words move to the imaginary part; the result encloses `i x`. -/
theorem ball_times_i_R.contract (a : RealBall) :
    ball_times_i_R a = ⟨float64Zero, float64Zero, a.hi, a.lo, a.rad⟩ ∧
    ∀ x : ℝ, Encloses a x → EnclosesC (ball_times_i_R a) (Complex.I * x) := by
  rw [ball_times_i_R_def]; exact ⟨rfl, fun x h => ⟨h.1, (wide_rnd_14.1 a x h.2).2.2.1⟩⟩

/-- `ball_times_i` of a complex ball, line 64. Exact. -/
noncomputable irreducible_def ball_times_i_C (a : ComplexBall) : ComplexBall :=
  ⟨a.ihi.neg, a.ilo.neg, a.hi, a.lo, a.rad⟩

/-- The parts change places and the new real part its sign; the result encloses `i x`. -/
theorem ball_times_i_C.contract (a : ComplexBall) :
    ball_times_i_C a = ⟨a.ihi.neg, a.ilo.neg, a.hi, a.lo, a.rad⟩ ∧
    ∀ x : ℂ, EnclosesC a x → EnclosesC (ball_times_i_C a) (Complex.I * x) := by
  rw [ball_times_i_C_def]; exact ⟨rfl, fun x h => ⟨h.1, (wide_rnd_14.2 a x h.2).2.2.1⟩⟩

/-- `ball_re` of a real ball, line 66: the ball itself. -/
noncomputable irreducible_def ball_re_R (a : RealBall) : RealBall := a

theorem ball_re_R.contract (a : RealBall) : ball_re_R a = a := ball_re_R_def a

/-- `ball_re` of a complex ball, line 67. Exact. -/
noncomputable irreducible_def ball_re_C (a : ComplexBall) : RealBall := ⟨a.hi, a.lo, a.rad⟩

/-- The real part with the same radius; it encloses `Re x`. -/
theorem ball_re_C.contract (a : ComplexBall) :
    ball_re_C a = ⟨a.hi, a.lo, a.rad⟩ ∧ ∀ x : ℂ, EnclosesC a x → Encloses (ball_re_C a) x.re := by
  rw [ball_re_C_def]; exact ⟨rfl, fun x h => ⟨h.1, (wide_rnd_14.2 a x h.2).2.2.2.1⟩⟩

/-- `ball_im`, line 68. Exact. -/
noncomputable irreducible_def ball_im (a : ComplexBall) : RealBall := ⟨a.ihi, a.ilo, a.rad⟩

/-- The imaginary part with the same radius; it encloses `Im x`. -/
theorem ball_im.contract (a : ComplexBall) :
    ball_im a = ⟨a.ihi, a.ilo, a.rad⟩ ∧ ∀ x : ℂ, EnclosesC a x → Encloses (ball_im a) x.im := by
  rw [ball_im_def]; exact ⟨rfl, fun x h => ⟨h.1, (wide_rnd_14.2 a x h.2).2.2.2.2.1⟩⟩

/-- `ball_to_complex` of a complex ball, line 70: the ball itself. -/
noncomputable irreducible_def ball_to_complex_C (a : ComplexBall) : ComplexBall := a

theorem ball_to_complex_C.contract (a : ComplexBall) : ball_to_complex_C a = a := ball_to_complex_C_def a

/-- `ball_to_complex` of a real ball, line 71. Exact. -/
noncomputable irreducible_def ball_to_complex_R (a : RealBall) : ComplexBall :=
  ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩

/-- The imaginary part is exactly 0; the result encloses `x` as a complex number. -/
theorem ball_to_complex_R.contract (a : RealBall) :
    ball_to_complex_R a = ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩ ∧
    ∀ x : ℝ, Encloses a x → EnclosesC (ball_to_complex_R a) x := by
  rw [ball_to_complex_R_def]; exact ⟨rfl, fun x h => ⟨h.1, (wide_rnd_14.1 a x h.2).2.2.2.2⟩⟩

/-! ### How a ball is shown to enclose a number -/

/-- Words with the relation that `sum_exact` gives: a finite high word has a finite low word of size at most `u`
times it; if the high word is not finite, neither is the low word. -/
def Normal (h l : Float64Val) : Prop := (h.IsFin → l.IsFin ∧ |l.val| ≤ u * |h.val|) ∧ (l.IsFin → h.IsFin)

lemma normal_zero : Normal float64Zero float64Zero := ⟨fun _ => ⟨trivial, by simp [val_float64Zero]⟩, fun _ => trivial⟩

/-- How a complex ball with finite radius is shown to enclose `z`: both pairs are normal, and the distance to `z` is
`δ` up to `e₁` in the real and `e₂` in the imaginary part, as far as the words are finite. -/
lemma enclosesC_of_parts {a : ComplexBall} {z δ : ℂ} {e₁ e₂ : ℝ} (fr : a.rad.IsFin) (n₁ : Normal a.hi a.lo)
    (n₂ : Normal a.ihi a.ilo) (h₁ : a.hi.IsFin → |z.re - (a.hi.val + a.lo.val) - δ.re| ≤ e₁)
    (h₂ : a.ihi.IsFin → |z.im - (a.ihi.val + a.ilo.val) - δ.im| ≤ e₂) (e₁0 : 0 ≤ e₁) (e₂0 : 0 ≤ e₂)
    (le : ‖δ‖ + e₁ + e₂ ≤ a.rad.val) : EnclosesC a z := by
  obtain ⟨h1, l1, h2, l2, rad⟩ := a
  obtain ⟨r, hr, rfl⟩ := exists_finite_of_isFin fr
  dsimp only [Float64Val.val] at le
  have r0 : 0 ≤ r := le_trans (by positivity) le
  have part : ∀ {h l : Float64Val} {x : ℝ}, Normal h l → ValidPart h l r x := by
    intro h l x n
    rcases h with ⟨v, hv⟩ | _ | _ | _
    · obtain ⟨fl, hl⟩ := n.1 trivial
      obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin fl
      exact ⟨hv, hw, hr, r0, Or.inl hl⟩
    all_goals
      rcases l with ⟨w, hw⟩ | _ | _ | _
      · exact (n.2 trivial).elim
      all_goals trivial
  have err : ∀ {h l : Float64Val} {x d e : ℝ}, Normal h l → 0 ≤ e → (h.IsFin → |x - (h.val + l.val) - d| ≤ e) →
      partErrSq h l x ≤ (|d| + e) ^ 2 := by
    intro h l x d e n e0 hh
    rcases h with ⟨v, hv⟩ | _ | _ | _
    · obtain ⟨fl, -⟩ := n.1 trivial
      obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin fl
      have h1 := hh trivial
      simp only [Float64Val.val] at h1
      simp only [partErrSq]
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := abs_add_le (x - (v + w) - d) d
      rw [sub_add_cancel] at this
      rw [sub_sub]
      linarith
    all_goals simp only [partErrSq]; positivity
  refine ⟨nonNegOrInf_of_fin trivial r0, NSOrbit.Rnd1b.wideValidComplex_of_valid ⟨r0, part n₁, part n₂, ?_⟩⟩
  refine le_trans (add_le_add (err n₁ e₁0 h₁) (err n₂ e₂0 h₂)) (le_trans ?_ (pow_le_pow_left₀ (by positivity) le 2))
  have h3 : ‖δ‖ ^ 2 = |δ.re| ^ 2 + |δ.im| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq_abs, sq_abs]; ring
  have h4 := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm δ) e₁0
  have h5 := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm δ) e₂0
  nlinarith [mul_nonneg e₁0 e₂0, mul_nonneg (norm_nonneg δ) e₁0, mul_nonneg (norm_nonneg δ) e₂0]

/-- The same for a real ball: the real part alone. -/
lemma encloses_of_part {a : RealBall} {x d e : ℝ} (fr : a.rad.IsFin) (n : Normal a.hi a.lo)
    (h : a.hi.IsFin → |x - (a.hi.val + a.lo.val) - d| ≤ e) (e0 : 0 ≤ e) (le : |d| + e ≤ a.rad.val) : Encloses a x := by
  have := enclosesC_of_parts (a := ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩) (z := (x : ℂ)) (δ := (d : ℂ)) (e₂ := 0)
    fr n normal_zero h (fun _ => by simp [val_float64Zero]) e0 le_rfl (by simpa using le)
  have := (ball_re_C.contract _).2 _ this
  rwa [(ball_re_C.contract _).1] at this

/-- The midpoint of a complex ball with finite words. -/
noncomputable def mid (a : ComplexBall) : ℂ := ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩

/-- The ball `a` encloses `z` *in the weaker sense*: the radius is never `-∞`; if the radius and both high words are
finite, then so are the low words, `z` lies within the radius of the midpoint, and the low words are at most `2 u` times
the high words. Unlike `EnclosesC`, a radius 0 does not make them smaller. This is enough for sums. -/
def EnclosesLow (a : ComplexBall) (z : ℂ) : Prop :=
  NonNegOrInf a.rad ∧ (a.rad.IsFin → a.hi.IsFin → a.ihi.IsFin → a.lo.IsFin ∧ a.ilo.IsFin ∧
    |a.lo.val| ≤ 2 * u * |a.hi.val| ∧ |a.ilo.val| ≤ 2 * u * |a.ihi.val| ∧ ‖z - mid a‖ ≤ a.rad.val)

/-- A ball that encloses `z` also does so in the weaker sense. -/
lemma enclosesLow_of_encloses {a : ComplexBall} {z : ℂ} (h : EnclosesC a z) : EnclosesLow a z :=
  ⟨h.1, fun hr h1 h2 => h.finite hr h1 h2⟩

/-- What a complex ball with finite radius and finite high words says, with a bound `m` of the high words. -/
lemma ball_facts {a : ComplexBall} {x : ℂ} (h : EnclosesC a x) (fr : a.rad.IsFin) (f1 : a.hi.IsFin)
    (f2 : a.ihi.IsFin) {m : ℝ} (hm : |a.hi.val| + |a.ihi.val| ≤ m) :
    a.lo.IsFin ∧ a.ilo.IsFin ∧ 0 ≤ a.rad.val ∧ ‖x - mid a‖ ≤ a.rad.val ∧ ‖mid a‖ ≤ (1 + 2 * u - u ^ 2) * m ∧
      |a.lo.val| ≤ 2 * u * |a.hi.val| ∧ |a.ilo.val| ≤ 2 * u * |a.ihi.val| ∧
      |a.hi.val| + |a.ihi.val| ≤ 2 * ‖mid a‖ ∧
      excess a.hi.val a.lo.val + excess a.ihi.val a.ilo.val ≤
        2 ^ (-73 : ℤ) * a.rad.val + (a.rad.val - ‖x - mid a‖) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.finite fr f1 f2
  obtain ⟨n1, n2⟩ := h.norm_mid fr f1 f2
  have u1 : 0 ≤ 1 + 2 * u - u ^ 2 := by nlinarith [u_nonneg, u_le]
  exact ⟨g1, g2, h.1.2 fr, g5, n1.trans (mul_le_mul_of_nonneg_left hm u1), g3, g4, n2, h.excess_le fr f1 f2⟩

/-- The same for a real ball; its midpoint is written as a complex number. -/
lemma ball_facts_R {a : RealBall} {x : ℝ} (h : Encloses a x) (fr : a.rad.IsFin) (f1 : a.hi.IsFin) :
    a.lo.IsFin ∧ 0 ≤ a.rad.val ∧ |a.lo.val| ≤ 2 * u * |a.hi.val| ∧
      ‖(x : ℂ) - ((a.hi.val + a.lo.val : ℝ) : ℂ)‖ ≤ a.rad.val ∧
      ‖((a.hi.val + a.lo.val : ℝ) : ℂ)‖ ≤ (1 + 2 * u - u ^ 2) * |a.hi.val| ∧
      |a.hi.val| ≤ 2 * ‖((a.hi.val + a.lo.val : ℝ) : ℂ)‖ ∧
      excess a.hi.val a.lo.val ≤
        2 ^ (-73 : ℤ) * a.rad.val + (a.rad.val - ‖(x : ℂ) - ((a.hi.val + a.lo.val : ℝ) : ℂ)‖) := by
  have c := (ball_to_complex_R.contract a).2 x h
  rw [(ball_to_complex_R.contract a).1] at c
  obtain ⟨g1, -, g2, g3, g4, g5, -, g6, g7⟩ := ball_facts c fr f1 trivial le_rfl
  have e : mid ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩ = ((a.hi.val + a.lo.val : ℝ) : ℂ) :=
    Complex.ext (by simp [mid]) (by simp [mid, val_float64Zero])
  have z : excess 0 0 = 0 := by simp [excess]
  rw [e] at g3 g4 g6 g7
  simp only [val_float64Zero, abs_zero, add_zero, z] at g4 g6 g7
  exact ⟨g1, g2, g5, g3, g4, g6, g7⟩

private lemma abs_add₃ (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

/-- One half of `product_distance`: `A` the size of a midpoint, `D` a distance, `r` its radius, `E` an excess. -/
private lemma product_half {A D r p m E : ℝ} (D0 : 0 ≤ D) (Dr : D ≤ r) (Am : A ≤ (1 + 2 * u - u ^ 2) * m)
    (pA : p ≤ 2 * A) (p0 : 0 ≤ p) (pm : p ≤ m) (hE : E ≤ 2 ^ (-73 : ℤ) * r + (r - D)) :
    A * D + 8200 * u * (E * p) ≤ (1 + 2 * u) * m * r := by
  have u0 := u_nonneg
  have u1 := u_le
  have k2 : 8200 * u * 2 ^ (-73 : ℤ) ≤ u ^ 2 := by
    have : 8200 * (2 : ℝ) ^ (-73 : ℤ) ≤ u := by rw [u_eq]; norm_num
    nlinarith
  have r0 := D0.trans Dr
  generalize (2 : ℝ) ^ (-73 : ℤ) = t at *
  have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE p0) (show 0 ≤ 8200 * u by positivity)
  have a2 : 8200 * u * p ≤ A := by nlinarith
  have a3 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 Dr)
  have a4 := mul_le_mul_of_nonneg_right k2 (mul_nonneg r0 p0)
  have a5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pm r0) (sq_nonneg u)
  have a6 := mul_le_mul_of_nonneg_right Am r0
  linarith

/-- The product of two balls: `P`, `Q` the midpoints, `ra`, `rc` the radii, `p`, `q` the sums of the sizes of the high
words with bounds `m`, `m'`, and `Ea`, `Ec` the excess of the low words. The radii pay for the distance of the products
and for `8200 u` times the excess. -/
lemma product_distance {X Y P Q : ℂ} {ra rc m m' p q Ea Ec : ℝ} (dx : ‖X - P‖ ≤ ra) (dy : ‖Y - Q‖ ≤ rc)
    (Pm : ‖P‖ ≤ (1 + 2 * u - u ^ 2) * m) (Qm : ‖Q‖ ≤ (1 + 2 * u - u ^ 2) * m') (pP : p ≤ 2 * ‖P‖) (qQ : q ≤ 2 * ‖Q‖)
    (p0 : 0 ≤ p) (q0 : 0 ≤ q) (pm : p ≤ m) (qm : q ≤ m') (hEa : Ea ≤ 2 ^ (-73 : ℤ) * ra + (ra - ‖X - P‖))
    (hEc : Ec ≤ 2 ^ (-73 : ℤ) * rc + (rc - ‖Y - Q‖)) :
    ‖X * Y - P * Q‖ + 8200 * u * (Ea * q + Ec * p) ≤ (1 + 2 * u) * m * rc + ra * ((1 + 2 * u) * m' + rc) := by
  have h1 := product_half (norm_nonneg _) dy Pm pP p0 pm hEc
  have h2 := product_half (norm_nonneg _) dx Qm qQ q0 qm hEa
  have h3 := mul_le_mul dx dy (norm_nonneg _) ((norm_nonneg _).trans dx)
  have h4 : ‖X * Y - P * Q‖ ≤ ‖P‖ * ‖Y - Q‖ + ‖Q‖ * ‖X - P‖ + ‖X - P‖ * ‖Y - Q‖ := by
    rw [show X * Y - P * Q = P * (Y - Q) + Q * (X - P) + (X - P) * (Y - Q) by ring, ← norm_mul, ← norm_mul, ← norm_mul]
    exact norm_add₃_le
  linarith

/-- The end of the proofs for products: `δ` the distance of the products, `err` the rounding error, `R` the radius. -/
private lemma product_close {δ err Z Q m m' ra rc c K R : ℝ} (m0 : 0 ≤ m) (m0' : 0 ≤ m') (Z0 : 0 ≤ Z) (K0 : 0 ≤ K)
    (hQ : Q ≤ m * m') (hc : c = K * u ^ 2)
    (dist : δ + 8200 * u * Z ≤ (1 + 2 * u) * m * rc + ra * ((1 + 2 * u) * m' + rc))
    (herr : err ≤ K * u ^ 2 * Q + 8 * u * Z + 10 * etaMin)
    (radius : (1 + 2 * u) * m * ((1 + 2 * u) * m' * c + rc) + (((1 + 2 * u) * m' + rc) * ra + 2 ^ (-1000 : ℤ)) ≤ R) :
    δ + err ≤ R := by
  have u0 := u_nonneg
  have t : 10 * etaMin ≤ 2 ^ (-1000 : ℤ) := by
    rw [etaMin_eq]
    calc 10 * (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (4 : ℤ) * 2 ^ (-1074 : ℤ) := by gcongr; norm_num
      _ ≤ _ := by rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  subst hc
  have a1 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ K * u ^ 2 by positivity)
  have a2 : 0 ≤ K * u ^ 2 * (m * m') * (4 * u + 4 * u ^ 2) := by positivity
  have a3 := mul_nonneg u0 Z0
  generalize (2 : ℝ) ^ (-1000 : ℤ) = T at *
  nlinarith

/-- A part of the result with rounding error at most `e` in the real part, and the imaginary part of `a` copied with its
low word. The new radius exceeds that of `a` by at least the increase of the distance. -/
private lemma enclosesC_copied_im {a : ComplexBall} {x : ℂ} (ha : EnclosesC a x) {h l R : Float64Val} {x' E : ℝ}
    (fa : a.rad.IsFin) (fh : a.hi.IsFin) (fR : R.IsFin) (n : Normal h l) (E0 : 0 ≤ E)
    (err : h.IsFin → |x' - (h.val + l.val)| ≤ |x.re - (a.hi.val + a.lo.val)| + E) (le : a.rad.val + E ≤ R.val) :
    EnclosesC ⟨h, l, a.ihi, a.ilo, R⟩ ⟨x', x.im⟩ := by
  have fl := ((ha.smallLow fa).1 fh).1
  obtain ⟨h1, l1, h2, l2, rad⟩ := a
  obtain ⟨r, hr, rfl⟩ := exists_finite_of_isFin fa
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fh
  obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin fl
  obtain ⟨R, hR, rfl⟩ := exists_finite_of_isFin fR
  obtain ⟨-, r0, dist, -, p2⟩ := ha
  dsimp only [Float64Val.val] at *
  have R0 : 0 ≤ R := by linarith
  have q0 : 0 ≤ partErrSq h2 l2 x.im := by
    rcases h2 with _ | _ | _ | _ <;> rcases l2 with _ | _ | _ | _ <;> simp only [partErrSq, le_refl]; positivity
  have new : partErrSq h l x' ≤ (|x.re - (v + w)| + E) ^ 2 := by
    rcases h with ⟨v', hv'⟩ | _ | _ | _
    · obtain ⟨f, -⟩ := n.1 trivial
      obtain ⟨w', hw', rfl⟩ := exists_finite_of_isFin f
      have := err trivial
      simp only [partErrSq]
      rw [sub_sub, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    all_goals simp only [partErrSq]; positivity
  have old : partErrSq (.finite v hv) (.finite w hw) x.re = |x.re - (v + w)| ^ 2 := by
    simp only [partErrSq]; rw [sq_abs, sub_sub]
  rw [old] at dist p2
  generalize hq : partErrSq h2 l2 x.im = q at *
  generalize |x.re - (v + w)| = s at *
  have s0 : 0 ≤ s ^ 2 := sq_nonneg s
  -- the distance grows by at most `E`
  have grow : √(partErrSq h l x' + q) ≤ √(s ^ 2 + q) + E := by
    have g0 := Real.sqrt_nonneg (s ^ 2 + q)
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have g1 := Real.sq_sqrt (show 0 ≤ s ^ 2 + q by linarith)
    have g2 : s ≤ √(s ^ 2 + q) := Real.le_sqrt_of_sq_le (by linarith)
    have g3 := mul_le_mul_of_nonneg_right g2 E0
    nlinarith
  rw [← hq] at grow dist p2
  refine ⟨nonNegOrInf_of_fin trivial R0, R0, by dsimp only; linarith, ?_, ?_⟩
  · rcases h with ⟨v', hv'⟩ | _ | _ | _
    · obtain ⟨f, low⟩ := n.1 trivial
      obtain ⟨w', hw', rfl⟩ := exists_finite_of_isFin f
      exact ⟨hv', hw', hR, R0, Or.inl low⟩
    all_goals
      rcases l with _ | _ | _ | _
      · exact (n.2 trivial).elim
      all_goals trivial
  · exact NSOrbit.Rnd39Aux1.widePart_mono hR (by linarith) (by dsimp only; linarith) p2

/-! ### Sum and product -/

/-- The sum of two pairs with small low words, when the high word of the result is finite. -/
lemma pair_sum_small (M : ArithModel) {ah al bh bl h l : Float64Val} (out : pair_sum M ah al bh bl = (h, l))
    (sa : SmallLow ah al) (sb : SmallLow bh bl) (fh : h.IsFin) :
    ah.IsFin ∧ bh.IsFin ∧ l.IsFin ∧ |l.val| ≤ u * |h.val| ∧
      |h.val + l.val - (ah.val + al.val + bh.val + bl.val)| ≤ 4 * u ^ 2 * (|ah.val| + |bh.val|) := by
  obtain ⟨-, p2, p3⟩ := pair_sum.contract M out
  obtain ⟨f1, f2, f3, f4⟩ := p2 fh
  have low : ∀ {h l : Float64Val}, h.IsFin → SmallLow h l → |l.val| ≤ 2 ^ (1000 : ℤ) := by
    intro h l fh s
    refine le_trans (s fh).2 (le_trans (mul_le_mul_of_nonneg_left (abs_val_le_omegaMax fh) (by linarith [u_nonneg])) ?_)
    refine le_trans (mul_le_mul_of_nonneg_left omegaMax_lt_two_zpow.le (by linarith [u_nonneg])) ?_
    rw [u_eq, show (2 : ℝ) * 2 ^ (-53 : ℤ) = 2 ^ (-52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, -, g3⟩ := p3 fh (low f1 sa) (low f3 sb)
  exact ⟨f1, f3, g1, g2, g3 (sa f1).2 (sb f3).2⟩

/-- The radius of a sum: sizes `ma`, `mb` and radii `ra`, `rb`. -/
private lemma sum_radius (M : ArithModel) {ma ra mb rb : Float64Val} (ma_nonneg : NonNegOrInf ma)
    (mb_nonneg : NonNegOrInf mb) :
    (NonNegOrInf ra → NonNegOrInf rb →
      NonNegOrInf (M.fma_ru (M.add_ru ma mb) float64Pow2Neg104 (M.add_ru ra rb))) ∧
    ((M.fma_ru (M.add_ru ma mb) float64Pow2Neg104 (M.add_ru ra rb)).IsFin →
      (ma.IsFin ∧ mb.IsFin ∧ ra.IsFin ∧ rb.IsFin) ∧ 4 * u ^ 2 * (ma.val + mb.val) + (ra.val + rb.val) ≤
        (M.fma_ru (M.add_ru ma mb) float64Pow2Neg104 (M.add_ru ra rb)).val) := by
  refine ⟨fun ha hb => nonNegOrInf_fma_ru M (nonNegOrInf_add_ru M ma_nonneg mb_nonneg)
    (nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)) (nonNegOrInf_add_ru M ha hb), fun h => ?_⟩
  obtain ⟨h1, -, h2⟩ := fma_ru_isFin_args M h
  refine ⟨⟨(add_ru_isFin_args M h1).1, (add_ru_isFin_args M h1).2, add_ru_isFin_args M h2⟩, ?_⟩
  have c : float64Pow2Neg104.val = 4 * u ^ 2 := by
    rw [u_eq]; simp only [float64Pow2Neg104, Float64Val.val]; norm_num
  have l1 := mul_le_mul_of_nonneg_left (le_add_ru_val M h1) (show 0 ≤ 4 * u ^ 2 by positivity)
  have l2 := le_add_ru_val M h2
  have l3 := le_fma_ru_val M h
  rw [c] at l3
  linarith

/-- `ball_add` of two real balls, lines 86-92. -/
noncomputable irreducible_def ball_add_RR (M : ArithModel) (a b : RealBall) : RealBall :=
  let (hi, lo) := pair_sum M a.hi a.lo b.hi b.lo
  let rad := M.fma_ru (M.add_ru (mag_R a) (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)
  ⟨hi, lo, rad⟩

/-- 1. The result encloses `x + y`. 2. Its radius is never below 0. 3. A finite radius implies finite radii and high
words of `a` and `b`. 4. On the midpoint alone, whatever the radii are: if the low words are small and the high word of
the result is finite, then the midpoint is the sum of the midpoints up to `4 u²` times the sizes. 5. If the high word of
the result is not finite, neither is the low word. -/
theorem ball_add_RR.contract (M : ArithModel) (a b : RealBall) :
    (∀ x y : ℝ, Encloses a x → Encloses b y → Encloses (ball_add_RR M a b) (x + y)) ∧
    (NonNegOrInf a.rad → NonNegOrInf b.rad → NonNegOrInf (ball_add_RR M a b).rad) ∧
    ((ball_add_RR M a b).rad.IsFin → a.rad.IsFin ∧ b.rad.IsFin ∧ a.hi.IsFin ∧ b.hi.IsFin) ∧
    (SmallLow a.hi a.lo → SmallLow b.hi b.lo → (ball_add_RR M a b).hi.IsFin →
      a.hi.IsFin ∧ b.hi.IsFin ∧ (ball_add_RR M a b).lo.IsFin ∧
      |(ball_add_RR M a b).lo.val| ≤ u * |(ball_add_RR M a b).hi.val| ∧
      |(ball_add_RR M a b).hi.val + (ball_add_RR M a b).lo.val - (a.hi.val + a.lo.val + b.hi.val + b.lo.val)| ≤
        4 * u ^ 2 * (|a.hi.val| + |b.hi.val|)) ∧
    ((ball_add_RR M a b).lo.IsFin → (ball_add_RR M a b).hi.IsFin) := by
  obtain ⟨ma1, ma2, ma3⟩ := mag_R.contract a
  obtain ⟨mb1, mb2, mb3⟩ := mag_R.contract b
  have hrad : (ball_add_RR M a b).rad =
      M.fma_ru (M.add_ru (mag_R a) (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) := by rw [ball_add_RR_def]
  obtain ⟨r1, r2⟩ := sum_radius M (ra := a.rad) (rb := b.rad) ma1 mb1
  rw [← hrad] at r1 r2
  have out : pair_sum M a.hi a.lo b.hi b.lo = ((ball_add_RR M a b).hi, (ball_add_RR M a b).lo) := by
    rw [ball_add_RR_def]
  refine ⟨fun x y ha hb => ?_, r1, fun h => ?_, fun sa sb h => pair_sum_small M out sa sb h,
    (pair_sum.contract M out).1⟩
  · by_cases fr : (ball_add_RR M a b).rad.IsFin
    swap
    · exact .of_not_isFin _ (r1 ha.1 hb.1) fr
    obtain ⟨⟨h1, h2, h3, h4⟩, le⟩ := r2 fr
    rw [ma3, mb3] at le
    have s := fun h => pair_sum_small M out (ha.smallLow h3) (hb.smallLow h4) h
    refine encloses_of_part (d := x - (a.hi.val + a.lo.val) + (y - (b.hi.val + b.lo.val)))
      (e := 4 * u ^ 2 * (|a.hi.val| + |b.hi.val|)) fr
      ⟨fun h => ⟨(s h).2.2.1, (s h).2.2.2.1⟩, (pair_sum.contract M out).1⟩ (fun h => ?_) (by positivity) ?_
    · refine le_trans (le_of_eq ?_) (s h).2.2.2.2
      rw [abs_sub_comm]; congr 1; ring
    · have t := abs_add_le (x - (a.hi.val + a.lo.val)) (y - (b.hi.val + b.lo.val))
      have := (ha.finite h3 (ma2.1 h1)).2.2
      have := (hb.finite h4 (mb2.1 h2)).2.2
      linarith
  · obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := r2 h
    exact ⟨h3, h4, ma2.1 h1, mb2.1 h2⟩

/-- `ball_add` of two complex balls, lines 94-101. -/
noncomputable irreducible_def ball_add_CC (M : ArithModel) (a b : ComplexBall) : ComplexBall :=
  let (hi, lo) := pair_sum M a.hi a.lo b.hi b.lo
  let (ihi, ilo) := pair_sum M a.ihi a.ilo b.ihi b.ilo
  let rad := M.fma_ru (M.add_ru (mag_C M a) (mag_C M b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)
  ⟨hi, lo, ihi, ilo, rad⟩

/-- As for real balls, with conclusion 4 and 5 for each part: 1. The result encloses `x + y`, also if `a` and `b` enclose
`x` and `y` only in the weaker sense. 2. Its radius is never below 0. 3. A finite radius implies finite radii and high
words of `a` and `b`. 4. The midpoint, whatever the radii are. 5. A finite low word implies a finite high word. -/
theorem ball_add_CC.contract (M : ArithModel) (a b : ComplexBall) :
    (∀ x y : ℂ, EnclosesLow a x → EnclosesLow b y → EnclosesC (ball_add_CC M a b) (x + y)) ∧
    (NonNegOrInf a.rad → NonNegOrInf b.rad → NonNegOrInf (ball_add_CC M a b).rad) ∧
    ((ball_add_CC M a b).rad.IsFin →
      a.rad.IsFin ∧ b.rad.IsFin ∧ a.hi.IsFin ∧ a.ihi.IsFin ∧ b.hi.IsFin ∧ b.ihi.IsFin) ∧
    (SmallLow a.hi a.lo → SmallLow b.hi b.lo → (ball_add_CC M a b).hi.IsFin →
      a.hi.IsFin ∧ b.hi.IsFin ∧ (ball_add_CC M a b).lo.IsFin ∧
      |(ball_add_CC M a b).lo.val| ≤ u * |(ball_add_CC M a b).hi.val| ∧
      |(ball_add_CC M a b).hi.val + (ball_add_CC M a b).lo.val - (a.hi.val + a.lo.val + b.hi.val + b.lo.val)| ≤
        4 * u ^ 2 * (|a.hi.val| + |b.hi.val|)) ∧
    (SmallLow a.ihi a.ilo → SmallLow b.ihi b.ilo → (ball_add_CC M a b).ihi.IsFin →
      a.ihi.IsFin ∧ b.ihi.IsFin ∧ (ball_add_CC M a b).ilo.IsFin ∧
      |(ball_add_CC M a b).ilo.val| ≤ u * |(ball_add_CC M a b).ihi.val| ∧
      |(ball_add_CC M a b).ihi.val + (ball_add_CC M a b).ilo.val - (a.ihi.val + a.ilo.val + b.ihi.val + b.ilo.val)| ≤
        4 * u ^ 2 * (|a.ihi.val| + |b.ihi.val|)) ∧
    ((ball_add_CC M a b).lo.IsFin → (ball_add_CC M a b).hi.IsFin) ∧
    ((ball_add_CC M a b).ilo.IsFin → (ball_add_CC M a b).ihi.IsFin) := by
  obtain ⟨ma1, ma2, -⟩ := mag_C.contract M a
  obtain ⟨mb1, mb2, -⟩ := mag_C.contract M b
  have hrad : (ball_add_CC M a b).rad =
      M.fma_ru (M.add_ru (mag_C M a) (mag_C M b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) := by rw [ball_add_CC_def]
  obtain ⟨r1, r2⟩ := sum_radius M (ra := a.rad) (rb := b.rad) ma1 mb1
  rw [← hrad] at r1 r2
  have out : pair_sum M a.hi a.lo b.hi b.lo = ((ball_add_CC M a b).hi, (ball_add_CC M a b).lo) := by
    rw [ball_add_CC_def]
  have out' : pair_sum M a.ihi a.ilo b.ihi b.ilo = ((ball_add_CC M a b).ihi, (ball_add_CC M a b).ilo) := by
    rw [ball_add_CC_def]
  refine ⟨fun x y ha hb => ?_, r1, fun h => ?_, fun sa sb h => pair_sum_small M out sa sb h,
    fun sa sb h => pair_sum_small M out' sa sb h, (pair_sum.contract M out).1, (pair_sum.contract M out').1⟩
  · by_cases fr : (ball_add_CC M a b).rad.IsFin
    swap
    · exact .of_not_isFin _ (r1 ha.1 hb.1) fr
    obtain ⟨⟨h1, h2, h3, h4⟩, le⟩ := r2 fr
    obtain ⟨a1, a2, a3, -⟩ := ma2 h1
    obtain ⟨b1, b2, b3, -⟩ := mb2 h2
    obtain ⟨p1, p2, p3, p4, d1⟩ := ha.2 h3 a1 a2
    obtain ⟨q1, q2, q3, q4, d2⟩ := hb.2 h4 b1 b2
    have s := fun h => pair_sum_small M out (fun _ => ⟨p1, p3⟩) (fun _ => ⟨q1, q3⟩) h
    have s' := fun h => pair_sum_small M out' (fun _ => ⟨p2, p4⟩) (fun _ => ⟨q2, q4⟩) h
    refine enclosesC_of_parts (δ := x - mid a + (y - mid b)) (e₁ := 4 * u ^ 2 * (|a.hi.val| + |b.hi.val|))
      (e₂ := 4 * u ^ 2 * (|a.ihi.val| + |b.ihi.val|)) fr
      ⟨fun h => ⟨(s h).2.2.1, (s h).2.2.2.1⟩, (pair_sum.contract M out).1⟩
      ⟨fun h => ⟨(s' h).2.2.1, (s' h).2.2.2.1⟩, (pair_sum.contract M out').1⟩ (fun h => ?_) (fun h => ?_)
      (by positivity) (by positivity) ?_
    · refine le_trans (le_of_eq ?_) (s h).2.2.2.2
      rw [abs_sub_comm]; congr 1; simp only [mid, Complex.add_re, Complex.sub_re]; ring
    · refine le_trans (le_of_eq ?_) (s' h).2.2.2.2
      rw [abs_sub_comm]; congr 1; simp only [mid, Complex.add_im, Complex.sub_im]; ring
    · have t := norm_add_le (x - mid a) (y - mid b)
      have e1 := mul_le_mul_of_nonneg_left (add_le_add a3 b3) (show 0 ≤ 4 * u ^ 2 by positivity)
      linarith
  · obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := r2 h
    exact ⟨h3, h4, (ma2 h1).1, (ma2 h1).2.1, (mb2 h2).1, (mb2 h2).2.1⟩

/-- `ball_add` of a complex and a real ball, lines 104-110. Only the real high words enter the radius. -/
noncomputable irreducible_def ball_add_CR (M : ArithModel) (a : ComplexBall) (b : RealBall) : ComplexBall :=
  let (hi, lo) := pair_sum M a.hi a.lo b.hi b.lo
  let rad := M.fma_ru (M.add_ru a.hi.abs (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad)
  ⟨hi, lo, a.ihi, a.ilo, rad⟩

/-- 1. The result encloses `x + y`. 2. Its radius is never below 0. 3. A finite radius implies finite radii and *real*
high words; it says nothing about the imaginary high word of `a`. 4. The midpoint of the real part, whatever the radii
are. 5. A finite low word of the real part implies a finite high word. 6. The imaginary words are those of `a`. -/
theorem ball_add_CR.contract (M : ArithModel) (a : ComplexBall) (b : RealBall) :
    (∀ (x : ℂ) (y : ℝ), EnclosesC a x → Encloses b y → EnclosesC (ball_add_CR M a b) (x + y)) ∧
    (NonNegOrInf a.rad → NonNegOrInf b.rad → NonNegOrInf (ball_add_CR M a b).rad) ∧
    ((ball_add_CR M a b).rad.IsFin → a.rad.IsFin ∧ b.rad.IsFin ∧ a.hi.IsFin ∧ b.hi.IsFin) ∧
    (SmallLow a.hi a.lo → SmallLow b.hi b.lo → (ball_add_CR M a b).hi.IsFin →
      a.hi.IsFin ∧ b.hi.IsFin ∧ (ball_add_CR M a b).lo.IsFin ∧
      |(ball_add_CR M a b).lo.val| ≤ u * |(ball_add_CR M a b).hi.val| ∧
      |(ball_add_CR M a b).hi.val + (ball_add_CR M a b).lo.val - (a.hi.val + a.lo.val + b.hi.val + b.lo.val)| ≤
        4 * u ^ 2 * (|a.hi.val| + |b.hi.val|)) ∧
    ((ball_add_CR M a b).lo.IsFin → (ball_add_CR M a b).hi.IsFin) ∧
    (ball_add_CR M a b).ihi = a.ihi ∧ (ball_add_CR M a b).ilo = a.ilo := by
  obtain ⟨mb1, mb2, mb3⟩ := mag_R.contract b
  have hrad : (ball_add_CR M a b).rad =
      M.fma_ru (M.add_ru a.hi.abs (mag_R b)) float64Pow2Neg104 (M.add_ru a.rad b.rad) := by rw [ball_add_CR_def]
  obtain ⟨r1, r2⟩ := sum_radius M (ra := a.rad) (rb := b.rad) (nonNegOrInf_abs a.hi) mb1
  rw [← hrad] at r1 r2
  have out : pair_sum M a.hi a.lo b.hi b.lo = ((ball_add_CR M a b).hi, (ball_add_CR M a b).lo) := by
    rw [ball_add_CR_def]
  have i1 : (ball_add_CR M a b).ihi = a.ihi := by rw [ball_add_CR_def]
  have i2 : (ball_add_CR M a b).ilo = a.ilo := by rw [ball_add_CR_def]
  refine ⟨fun x y ha hb => ?_, r1, fun h => ?_, fun sa sb h => pair_sum_small M out sa sb h,
    (pair_sum.contract M out).1, i1, i2⟩
  · by_cases fr : (ball_add_CR M a b).rad.IsFin
    swap
    · exact .of_not_isFin _ (r1 ha.1 hb.1) fr
    obtain ⟨⟨h1, h2, h3, h4⟩, le⟩ := r2 fr
    rw [val_abs, mb3] at le
    have s := fun h => pair_sum_small M out (ha.smallLow h3).1 (hb.smallLow h4) h
    have d2 := (hb.finite h4 (mb2.1 h2)).2.2
    have main := enclosesC_copied_im ha (h := (ball_add_CR M a b).hi) (l := (ball_add_CR M a b).lo)
      (x' := x.re + y) (E := b.rad.val + 4 * u ^ 2 * (|a.hi.val| + |b.hi.val|)) h3 (isFin_abs_iff.1 h1) fr
      ⟨fun h => ⟨(s h).2.2.1, (s h).2.2.2.1⟩, (pair_sum.contract M out).1⟩
      (by have := hb.1.2 h4; positivity) (fun h => ?_) (by linarith)
    · have e1 : (⟨x.re + y, x.im⟩ : ℂ) = x + y := Complex.ext (by simp) (by simp)
      rw [e1, ← i1, ← i2] at main
      exact main
    · have t1 := (s h).2.2.2.2
      rw [abs_sub_comm] at t1
      have t2 := abs_add₃ (x.re - (a.hi.val + a.lo.val)) (y - (b.hi.val + b.lo.val))
        (a.hi.val + a.lo.val + b.hi.val + b.lo.val - ((ball_add_CR M a b).hi.val + (ball_add_CR M a b).lo.val))
      rw [show x.re + y - ((ball_add_CR M a b).hi.val + (ball_add_CR M a b).lo.val) =
        x.re - (a.hi.val + a.lo.val) + (y - (b.hi.val + b.lo.val)) +
        (a.hi.val + a.lo.val + b.hi.val + b.lo.val - ((ball_add_CR M a b).hi.val + (ball_add_CR M a b).lo.val)) by ring]
      linarith
  · obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := r2 h
    exact ⟨h3, h4, isFin_abs_iff.1 h1, mb2.1 h2⟩

/-- `ball_add` of a real and a complex ball, line 112: the arguments exchanged. -/
noncomputable irreducible_def ball_add_RC (M : ArithModel) (a : RealBall) (b : ComplexBall) : ComplexBall :=
  ball_add_CR M b a

/-- The result is that of `ball_add_CR` with exchanged arguments, so all its conclusions hold; it encloses `x + y`. -/
theorem ball_add_RC.contract (M : ArithModel) (a : RealBall) (b : ComplexBall) :
    ball_add_RC M a b = ball_add_CR M b a ∧
    ∀ (x : ℝ) (y : ℂ), Encloses a x → EnclosesC b y → EnclosesC (ball_add_RC M a b) (x + y) := by
  rw [ball_add_RC_def]
  exact ⟨rfl, fun x y ha hb => add_comm y (x : ℂ) ▸ (ball_add_CR.contract M b a).1 y x hb ha⟩

/-- `product_radius`, lines 118-123. -/
noncomputable irreducible_def product_radius (M : ArithModel) (ma ra mb rb c : Float64Val) : Float64Val :=
  let A := mid_bound M ma
  let B := mid_bound M mb
  M.fma_ru A (M.fma_ru B c rb) (M.fma_ru (M.add_ru B rb) ra float64Pow2Neg1000)

/-- `ma`, `mb`, `c` are never below 0. 1. If the radii `ra`, `rb` are not below 0, neither is the result. 2. If the result is
finite, so are all inputs. 3. Then it is at least `A (B c + rb) + (B + rb) ra + 2^-1000` with `A = (1 + 2 u) ma` and
`B = (1 + 2 u) mb`, without rounding. -/
theorem product_radius.contract (M : ArithModel) {ma ra mb rb c : Float64Val} (ma_nonneg : NonNegOrInf ma)
    (mb_nonneg : NonNegOrInf mb) (c_nonneg : NonNegOrInf c) :
    (NonNegOrInf ra → NonNegOrInf rb → NonNegOrInf (product_radius M ma ra mb rb c)) ∧
    ((product_radius M ma ra mb rb c).IsFin → ma.IsFin ∧ ra.IsFin ∧ mb.IsFin ∧ rb.IsFin ∧ c.IsFin) ∧
    (NonNegOrInf ra → NonNegOrInf rb → (product_radius M ma ra mb rb c).IsFin →
      (1 + 2 * u) * ma.val * ((1 + 2 * u) * mb.val * c.val + rb.val) +
        (((1 + 2 * u) * mb.val + rb.val) * ra.val + 2 ^ (-1000 : ℤ)) ≤ (product_radius M ma ra mb rb c).val) := by
  obtain ⟨A0, A1, -⟩ := mid_bound.contract M ma_nonneg
  obtain ⟨B0, B1, -⟩ := mid_bound.contract M mb_nonneg
  have t0 : NonNegOrInf float64Pow2Neg1000 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  rw [product_radius_def]
  dsimp only
  refine ⟨fun hra hrb => nonNegOrInf_fma_ru M A0 (nonNegOrInf_fma_ru M B0 c_nonneg hrb)
    (nonNegOrInf_fma_ru M (nonNegOrInf_add_ru M B0 hrb) hra t0), fun h => ?_, fun hra hrb h => ?_⟩
  all_goals
    obtain ⟨fA, f1, f2⟩ := fma_ru_isFin_args M h
    obtain ⟨fB, fc, frb⟩ := fma_ru_isFin_args M f1
    obtain ⟨f3, fra, -⟩ := fma_ru_isFin_args M f2
    obtain ⟨fma, hA⟩ := A1 fA
    obtain ⟨fmb, hB⟩ := B1 fB
  · exact ⟨fma, fra, fmb, frb, fc⟩
  have e0 := le_fma_ru_val M h
  have e1 := le_fma_ru_val M f1
  have e2 := le_fma_ru_val M f2
  have e3 := le_add_ru_val M f3
  have hmb := mb_nonneg.2 fmb
  have hu := u_nonneg
  refine le_trans (add_le_add ?_ ?_) e0
  · refine mul_le_mul hA (le_trans ?_ e1) ?_ (A0.2 fA)
    · exact add_le_add (mul_le_mul_of_nonneg_right hB (c_nonneg.2 fc)) le_rfl
    · have := c_nonneg.2 fc; have := hrb.2 frb; positivity
  · refine le_trans ?_ e2
    exact add_le_add (mul_le_mul_of_nonneg_right (le_trans (add_le_add hB le_rfl) e3) (hra.2 fra)) le_rfl

/-- The assumptions of `product_radius.contract` can hold together: all three numbers 1. -/
example (M : ArithModel) (ra rb : Float64Val) :=
  product_radius.contract M (ra := ra) (rb := rb) nonNegOrInf_one nonNegOrInf_one nonNegOrInf_one

/-- One part of a product with one `pair_prod`, when the high word of the result is finite. -/
private lemma product_part (M : ArithModel) {ah al bh bl p e h l : Float64Val} (hp : pair_prod M ah al bh bl = (p, e))
    (out : sum_exact_ordered M p e = (h, l)) (sa : SmallLow ah al) (sb : SmallLow bh bl) (fh : h.IsFin) :
    l.IsFin ∧ |l.val| ≤ u * |h.val| ∧ |h.val + l.val - (ah.val + al.val) * (bh.val + bl.val)| ≤
      8 * u ^ 2 * |ah.val * bh.val| + 8 * u * (excess ah.val al.val * |bh.val| + excess bh.val bl.val * |ah.val|) +
        2 * etaMin := by
  have prod := (pair_prod.contract M (α := 2) (β := 2) hp (by norm_num) (by norm_num)
    (fun h _ => (sa h).2) (fun h _ => (sb h).2)).1
  obtain ⟨-, fe, g1, -, g2, g3⟩ :=
    (sum_exact_ordered.contract M out).2.2 (fun _ fe => (prod fe).2.2.2.2.1.imp_right fun h => h.1) fh
  obtain ⟨-, -, -, -, -, -, err, -⟩ := prod fe
  refine ⟨g1, g3, ?_⟩
  rw [g2]
  refine err.trans ?_
  have u0 := u_nonneg
  have q0 := mul_nonneg (mul_nonneg (show 0 ≤ 2 - 3 * u by linarith [u_le]) (sq_nonneg u)) (abs_nonneg (ah.val * bh.val))
  have q1 := mul_nonneg u0 (mul_nonneg (excess_nonneg ah.val al.val) (abs_nonneg bh.val))
  have q2 := mul_nonneg u0 (mul_nonneg (excess_nonneg bh.val bl.val) (abs_nonneg ah.val))
  linarith

/-- What `pair_prod` gives for low words up to `2 u` times the high words, with the excess written out. -/
private lemma pair_prod_small (M : ArithModel) {ah al bh bl p e : Float64Val} (hp : pair_prod M ah al bh bl = (p, e))
    (sa : SmallLow ah al) (sb : SmallLow bh bl) (fe : e.IsFin) :
    |e.val| ≤ 2 ^ (1000 : ℤ) ∧ |p.val + e.val - (ah.val + al.val) * (bh.val + bl.val)| ≤
      (6 + 3 * u) * u ^ 2 * |ah.val * bh.val| + 4 * u * (excess ah.val al.val * |bh.val| +
        excess bh.val bl.val * |ah.val|) + 2 * etaMin ∧
    |e.val| ≤ (1 + u) ^ 2 * (3 * (u * |ah.val * bh.val|) + (excess ah.val al.val * |bh.val| +
      excess bh.val bl.val * |ah.val|)) + 3 * etaMin ∧ |p.val| ≤ 2 * |ah.val * bh.val| + 5 * etaMin := by
  obtain ⟨-, ⟨f1, -, f3, -⟩, r1, r2, -, r3, r4, r5⟩ := (pair_prod.contract M (α := 2) (β := 2) hp (by norm_num)
    (by norm_num) (fun h _ => (sa h).2) (fun h _ => (sb h).2)).1 fe
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have q2 := mul_nonneg u0 (mul_nonneg (excess_nonneg bh.val bl.val) (abs_nonneg ah.val))
  refine ⟨r3, by linarith, r5.trans (le_of_eq (by ring)), ?_⟩
  -- the size of `p`
  have Q0 := abs_nonneg (ah.val * bh.val)
  have mid_le : ∀ {h l : Float64Val}, h.IsFin → SmallLow h l → |h.val + l.val| ≤ (1 + 2 * u) * |h.val| :=
    fun {h l} f s => (abs_add_le _ _).trans (by linarith [(s f).2])
  have t1 := mul_le_mul (mid_le f1 sa) (mid_le f3 sb) (abs_nonneg _) (by positivity)
  rw [← abs_mul, show (1 + 2 * u) * |ah.val| * ((1 + 2 * u) * |bh.val|) = (1 + 2 * u) ^ 2 * |ah.val * bh.val| by
    rw [abs_mul]; ring] at t1
  have t2 : |p.val| ≤ |p.val + e.val - (ah.val + al.val) * (bh.val + bl.val)| +
      |(ah.val + al.val) * (bh.val + bl.val)| + |e.val| := by
    have := abs_add_le (p.val + e.val - (ah.val + al.val) * (bh.val + bl.val)) ((ah.val + al.val) * (bh.val + bl.val))
    have := abs_sub (p.val + e.val) e.val
    simp only [sub_add_cancel, add_sub_cancel_right] at *
    linarith
  have c1 : (2 + 2 * 2 + 2 + 2 * 2 + u * (1 + 2)) * u ^ 2 ≤ 1 / 100 := by nlinarith
  have c2 : (1 + 2 * u) ^ 2 ≤ 11 / 10 := by nlinarith
  have c3 : (1 + u) ^ 2 * u * (1 + 2 + 2) ≤ 1 / 10 := by nlinarith
  have d1 := mul_le_mul_of_nonneg_right c1 Q0
  have d2 := mul_le_mul_of_nonneg_right c2 Q0
  have d3 := mul_le_mul_of_nonneg_right c3 Q0
  linarith

/-- The rounding errors of `product_part₂`, in real numbers: `X`, `Y` the products of the high words, `V`, `W` the
excess terms, `E`, `F`, `P`, `Q` the words of the two results of `pair_prod`. -/
private lemma product_errors {X Y V W E F P Q r₀ r₁ r₂ η : ℝ} (e0 : 0 ≤ η) (Q1 : 0 ≤ X) (Q2 : 0 ≤ Y) (Z1 : 0 ≤ V)
    (Z2 : 0 ≤ W) (a3 : E ≤ (1 + u) ^ 2 * (3 * (u * X) + V) + 3 * η) (b3 : F ≤ (1 + u) ^ 2 * (3 * (u * Y) + W) + 3 * η)
    (a4 : P ≤ 2 * X + 5 * η) (b4 : Q ≤ 2 * Y + 5 * η) (h₀ : r₀ ≤ (2 + u) * u * (E + F) + u ^ 2 * (P + Q))
    (h₁ : r₁ ≤ (6 + 3 * u) * u ^ 2 * X + 4 * u * V + 2 * η) (h₂ : r₂ ≤ (6 + 3 * u) * u ^ 2 * Y + 4 * u * W + 2 * η) :
    r₀ + r₁ + r₂ ≤ 16 * u ^ 2 * (X + Y) + 8 * u * (V + W) + 5 * η := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 100 := u_le.trans (by norm_num)
  have uX := mul_nonneg u0 Q1
  have uY := mul_nonneg u0 Q2
  have c1 : (1 + u) ^ 2 ≤ 11 / 10 := by nlinarith
  have a3' : E ≤ 11 / 10 * (3 * (u * X) + V) + 3 * η :=
    a3.trans (add_le_add (mul_le_mul_of_nonneg_right c1 (by linarith)) le_rfl)
  have b3' : F ≤ 11 / 10 * (3 * (u * Y) + W) + 3 * η :=
    b3.trans (add_le_add (mul_le_mul_of_nonneg_right c1 (by linarith)) le_rfl)
  clear a3 b3
  set K := 11 / 10 * (3 * (u * X) + V) + 3 * η + (11 / 10 * (3 * (u * Y) + W) + 3 * η) with hK
  have K0 : 0 ≤ K := by positivity
  have m1 : (2 + u) * u * (E + F) ≤ 21 / 10 * u * K :=
    (mul_le_mul_of_nonneg_left (add_le_add a3' b3') (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) u0) K0)
  have m2 : u ^ 2 * (P + Q) ≤ u ^ 2 * (2 * X + 5 * η + (2 * Y + 5 * η)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg u)
  have n1 : u * η ≤ 1 / 100 * η := mul_le_mul_of_nonneg_right u1 e0
  have n2 : u ^ 2 * η ≤ 1 / 100 * η := mul_le_mul_of_nonneg_right (by nlinarith) e0
  have n5 : 0 ≤ u ^ 2 * X := by positivity
  have n6 : 0 ≤ u ^ 2 * Y := by positivity
  have n3 := mul_le_mul_of_nonneg_left u1 n5
  have n4 := mul_le_mul_of_nonneg_left u1 n6
  have n7 := mul_nonneg u0 Z1
  have n8 := mul_nonneg u0 Z2
  rw [hK] at m1
  linarith

/-- One part of a product with two `pair_prod`, joined by `pair_sum`. The second product is added (`s = 1`) or subtracted
(`s = -1`). -/
private lemma product_part₂ (M : ArithModel) {ah al bh bl p e ch cl dh dl q f q' f' h l : Float64Val} {s : ℝ}
    (hp : pair_prod M ah al bh bl = (p, e)) (hq : pair_prod M ch cl dh dl = (q, f))
    (sign : (q' = q ∧ f' = f ∧ s = 1) ∨ (q' = q.neg ∧ f' = f.neg ∧ s = -1)) (out : pair_sum M p e q' f' = (h, l))
    (sa : SmallLow ah al) (sb : SmallLow bh bl) (sc : SmallLow ch cl) (sd : SmallLow dh dl) (fh : h.IsFin) :
    l.IsFin ∧ |l.val| ≤ u * |h.val| ∧
      |h.val + l.val - ((ah.val + al.val) * (bh.val + bl.val) + s * ((ch.val + cl.val) * (dh.val + dl.val)))| ≤
      16 * u ^ 2 * (|ah.val * bh.val| + |ch.val * dh.val|) +
        8 * u * ((excess ah.val al.val * |bh.val| + excess bh.val bl.val * |ah.val|) +
          (excess ch.val cl.val * |dh.val| + excess dh.val dl.val * |ch.val|)) + 5 * etaMin := by
  obtain ⟨-, s2, s3⟩ := pair_sum.contract M out
  obtain ⟨-, fe, -, ff⟩ := s2 fh
  have signs : f.IsFin ∧ |f'.val| = |f.val| ∧ |q'.val| = |q.val| ∧ q'.val + f'.val = s * (q.val + f.val) ∧ |s| = 1 := by
    rcases sign with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨ff, rfl, rfl, by ring, abs_one⟩
    · exact ⟨isFin_neg_iff.1 ff, by rw [val_neg, abs_neg], by rw [val_neg, abs_neg], by rw [val_neg, val_neg]; ring,
        by simp⟩
  obtain ⟨ff', g1, g2, g3, g4⟩ := signs
  obtain ⟨a1, a2, a3, a4⟩ := pair_prod_small M hp sa sb fe
  obtain ⟨b1, b2, b3, b4⟩ := pair_prod_small M hq sc sd ff'
  obtain ⟨l1, l2, l3, -⟩ := s3 fh a1 (g1 ▸ b1)
  refine ⟨l1, l2, ?_⟩
  have Z1 : 0 ≤ excess ah.val al.val * |bh.val| + excess bh.val bl.val * |ah.val| := by
    have := excess_nonneg ah.val al.val; have := excess_nonneg bh.val bl.val; positivity
  have Z2 : 0 ≤ excess ch.val cl.val * |dh.val| + excess dh.val dl.val * |ch.val| := by
    have := excess_nonneg ch.val cl.val; have := excess_nonneg dh.val dl.val; positivity
  have b2' : |s * (q.val + f.val) - s * ((ch.val + cl.val) * (dh.val + dl.val))| ≤
      (6 + 3 * u) * u ^ 2 * |ch.val * dh.val| + 4 * u * (excess ch.val cl.val * |dh.val| +
        excess dh.val dl.val * |ch.val|) + 2 * etaMin := by
    rw [← mul_sub, abs_mul, g4, one_mul]; exact b2
  have t1 := abs_add_le e.val f'.val
  have t2 := abs_add_le p.val q'.val
  rw [g1] at t1
  rw [g2] at t2
  have split : h.val + l.val - ((ah.val + al.val) * (bh.val + bl.val) + s * ((ch.val + cl.val) * (dh.val + dl.val))) =
      (h.val + l.val - (p.val + e.val + q'.val + f'.val)) + (p.val + e.val - (ah.val + al.val) * (bh.val + bl.val)) +
        (s * (q.val + f.val) - s * ((ch.val + cl.val) * (dh.val + dl.val))) := by linear_combination g3
  rw [split]
  refine (abs_add₃ _ _ _).trans ?_
  refine product_errors etaMin_nonneg (abs_nonneg _) (abs_nonneg _) Z1 Z2 a3 b3 a4 b4 (l3.trans ?_) a2 b2'
  have u0 := u_nonneg
  exact add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity)) (mul_le_mul_of_nonneg_left t2 (by positivity))

private lemma val_float64Pow2Neg103 : float64Pow2Neg103.val = 8 * u ^ 2 := by
  rw [u_eq]; simp only [float64Pow2Neg103, Float64Val.val]; norm_num

private lemma val_float64Pow2Neg102 : float64Pow2Neg102.val = 16 * u ^ 2 := by
  rw [u_eq]; simp only [float64Pow2Neg102, Float64Val.val]; norm_num

/-- `ball_mul` of two real balls, lines 125-133. -/
noncomputable irreducible_def ball_mul_RR (M : ArithModel) (a b : RealBall) : RealBall :=
  let (p, e) := pair_prod M a.hi a.lo b.hi b.lo
  let (hi, lo) := sum_exact_ordered M p e
  let rad := product_radius M (mag_R a) a.rad (mag_R b) b.rad float64Pow2Neg103
  ⟨hi, lo, rad⟩

/-- 1. The result encloses `x y`. 2. Its radius is never below 0. 3. A finite radius implies finite radii and high
words of `a` and `b`. 4. On the midpoint alone, whatever the radii are: if the low words are small and the high word of
the result is finite, then the midpoint is the product of the midpoints up to `13 u²` times their size and `2^-1073`.
5. If the high word of the result is not finite, neither is the low word. -/
theorem ball_mul_RR.contract (M : ArithModel) (a b : RealBall) :
    (∀ x y : ℝ, Encloses a x → Encloses b y → Encloses (ball_mul_RR M a b) (x * y)) ∧
    (NonNegOrInf a.rad → NonNegOrInf b.rad → NonNegOrInf (ball_mul_RR M a b).rad) ∧
    ((ball_mul_RR M a b).rad.IsFin → a.rad.IsFin ∧ b.rad.IsFin ∧ a.hi.IsFin ∧ b.hi.IsFin) ∧
    (SmallLow a.hi a.lo → SmallLow b.hi b.lo → (ball_mul_RR M a b).hi.IsFin →
      a.hi.IsFin ∧ b.hi.IsFin ∧ (ball_mul_RR M a b).lo.IsFin ∧
      |(ball_mul_RR M a b).lo.val| ≤ u * |(ball_mul_RR M a b).hi.val| ∧
      |(ball_mul_RR M a b).hi.val + (ball_mul_RR M a b).lo.val - (a.hi.val + a.lo.val) * (b.hi.val + b.lo.val)| ≤
        13 * u ^ 2 * |a.hi.val * b.hi.val| + 2 * etaMin) ∧
    ((ball_mul_RR M a b).lo.IsFin → (ball_mul_RR M a b).hi.IsFin) := by
  obtain ⟨ma1, ma2, ma3⟩ := mag_R.contract a
  obtain ⟨mb1, mb2, mb3⟩ := mag_R.contract b
  have hrad : (ball_mul_RR M a b).rad =
      product_radius M (mag_R a) a.rad (mag_R b) b.rad float64Pow2Neg103 := by rw [ball_mul_RR_def]
  have c0 : NonNegOrInf float64Pow2Neg103 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  have nonneg : NonNegOrInf a.rad → NonNegOrInf b.rad → NonNegOrInf (ball_mul_RR M a b).rad := fun ha hb =>
    hrad ▸ (product_radius.contract M ma1 mb1 c0).1 ha hb
  rcases hp : pair_prod M a.hi a.lo b.hi b.lo with ⟨p, e⟩
  have out : sum_exact_ordered M p e = ((ball_mul_RR M a b).hi, (ball_mul_RR M a b).lo) := by
    rw [ball_mul_RR_def, hp]
  obtain ⟨-, s0, s2⟩ := sum_exact_ordered.contract M out
  have s1 := fun h => (s0 h).2.2
  refine ⟨fun x y ha hb => ?_, nonneg, fun h => ?_, fun sa sb h => ?_, s1⟩
  · by_cases fr : (ball_mul_RR M a b).rad.IsFin
    swap
    · exact .of_not_isFin _ (nonneg ha.1 hb.1) fr
    obtain ⟨-, r2, r3⟩ := product_radius.contract M (ra := a.rad) (rb := b.rad) ma1 mb1 c0
    rw [← hrad] at r2 r3
    obtain ⟨f1, f2, f3, f4, -⟩ := r2 fr
    have R := r3 ha.1 hb.1 fr
    rw [ma3, mb3] at R
    obtain ⟨-, -, -, x1, x2, x3, x4⟩ := ball_facts_R ha f2 (ma2.1 f1)
    obtain ⟨-, -, -, y1, y2, y3, y4⟩ := ball_facts_R hb f4 (mb2.1 f3)
    have dist := product_distance x1 y1 x2 y2 x3 y3 (abs_nonneg _) (abs_nonneg _) le_rfl le_rfl x4 y4
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at dist
    have s := fun h => product_part M hp out (ha.smallLow f2) (hb.smallLow f4) h
    have ea := excess_nonneg a.hi.val a.lo.val
    have eb := excess_nonneg b.hi.val b.lo.val
    have u0 := u_nonneg
    have η0 := etaMin_nonneg
    refine encloses_of_part (d := x * y - (a.hi.val + a.lo.val) * (b.hi.val + b.lo.val)) fr
      ⟨fun h => ⟨(s h).1, (s h).2.1⟩, s1⟩ (fun h => ?_) (by positivity)
      (product_close (abs_nonneg _) (abs_nonneg _) (by positivity) (by norm_num) (abs_mul _ _).le val_float64Pow2Neg103
        dist (by linarith : 8 * u ^ 2 * |a.hi.val * b.hi.val| + 8 * u * (excess a.hi.val a.lo.val * |b.hi.val| +
          excess b.hi.val b.lo.val * |a.hi.val|) + 2 * etaMin ≤ _) R)
    refine le_trans (le_of_eq ?_) (s h).2.2
    rw [abs_sub_comm]; congr 1; ring
  · obtain ⟨f1, f2, f3, f4, -⟩ := (product_radius.contract M ma1 mb1 c0).2.1 (hrad ▸ h)
    exact ⟨f2, f4, ma2.1 f1, mb2.1 f3⟩
  · have prod := (pair_prod.contract M (α := 2) (β := 2) hp (by norm_num) (by norm_num)
      (fun h _ => (sa h).2) (fun h _ => (sb h).2)).1
    obtain ⟨-, fe, g1, -, g2, g3⟩ := s2 (fun _ fe => (prod fe).2.2.2.2.1.imp_right fun h => h.1) h
    obtain ⟨-, ⟨f1, -, f3, -⟩, err, -⟩ := prod fe
    refine ⟨f1, f3, g1, g3, ?_⟩
    rw [g2]
    refine le_trans err ?_
    have hu : u ≤ 1 / 3 := le_trans u_le (by norm_num)
    have := mul_nonneg (sq_nonneg u) (abs_nonneg (a.hi.val * b.hi.val))
    nlinarith

/-- `ball_mul` of a complex and a real ball, lines 135-145. -/
noncomputable irreducible_def ball_mul_CR (M : ArithModel) (a : ComplexBall) (b : RealBall) : ComplexBall :=
  let (p, e) := pair_prod M a.hi a.lo b.hi b.lo
  let (hi, lo) := sum_exact_ordered M p e
  let (p, e) := pair_prod M a.ihi a.ilo b.hi b.lo
  let (ihi, ilo) := sum_exact_ordered M p e
  let rad := product_radius M (mag_C M a) a.rad (mag_R b) b.rad float64Pow2Neg103
  ⟨hi, lo, ihi, ilo, rad⟩

/-- 1. The result encloses `x y`. 2. Its radius is never below 0. 3. A finite radius implies finite radii and high
words of `a` and `b`. 4. In each part a finite low word implies a finite high word. -/
theorem ball_mul_CR.contract (M : ArithModel) (a : ComplexBall) (b : RealBall) :
    (∀ (x : ℂ) (y : ℝ), EnclosesC a x → Encloses b y → EnclosesC (ball_mul_CR M a b) (x * y)) ∧
    (NonNegOrInf a.rad → NonNegOrInf b.rad → NonNegOrInf (ball_mul_CR M a b).rad) ∧
    ((ball_mul_CR M a b).rad.IsFin → a.rad.IsFin ∧ b.rad.IsFin ∧ a.hi.IsFin ∧ a.ihi.IsFin ∧ b.hi.IsFin) ∧
    ((ball_mul_CR M a b).lo.IsFin → (ball_mul_CR M a b).hi.IsFin) ∧
    ((ball_mul_CR M a b).ilo.IsFin → (ball_mul_CR M a b).ihi.IsFin) := by
  obtain ⟨ma1, ma2, -⟩ := mag_C.contract M a
  obtain ⟨mb1, mb2, mb3⟩ := mag_R.contract b
  have hrad : (ball_mul_CR M a b).rad =
      product_radius M (mag_C M a) a.rad (mag_R b) b.rad float64Pow2Neg103 := by rw [ball_mul_CR_def]
  have c0 : NonNegOrInf float64Pow2Neg103 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  obtain ⟨r1, r2, r3⟩ := product_radius.contract M (ra := a.rad) (rb := b.rad) ma1 mb1 c0
  rw [← hrad] at r1 r2 r3
  rcases hp : pair_prod M a.hi a.lo b.hi b.lo with ⟨p, e⟩
  rcases hq : pair_prod M a.ihi a.ilo b.hi b.lo with ⟨q, f⟩
  have out : sum_exact_ordered M p e = ((ball_mul_CR M a b).hi, (ball_mul_CR M a b).lo) := by
    rw [ball_mul_CR_def, hp, hq]
  have out' : sum_exact_ordered M q f = ((ball_mul_CR M a b).ihi, (ball_mul_CR M a b).ilo) := by
    rw [ball_mul_CR_def, hp, hq]
  have s1 := fun h => ((sum_exact_ordered.contract M out).2.1 h).2.2
  have s1' := fun h => ((sum_exact_ordered.contract M out').2.1 h).2.2
  refine ⟨fun x y ha hb => ?_, r1, fun h => ?_, s1, s1'⟩
  · by_cases fr : (ball_mul_CR M a b).rad.IsFin
    swap
    · exact .of_not_isFin _ (r1 ha.1 hb.1) fr
    obtain ⟨f1, f2, f3, f4, -⟩ := r2 fr
    have R := r3 ha.1 hb.1 fr
    rw [mb3] at R
    obtain ⟨g1, g2, g3, -⟩ := ma2 f1
    obtain ⟨-, -, -, x1, x2, -, -, x3, x4⟩ := ball_facts ha f2 g1 g2 g3
    obtain ⟨-, -, -, y1, y2, y3, y4⟩ := ball_facts_R hb f4 (mb2.1 f3)
    have dist := product_distance x1 y1 x2 y2 x3 y3 (by positivity) (abs_nonneg _) g3 le_rfl x4 y4
    have s := fun h => product_part M hp out (ha.smallLow f2).1 (hb.smallLow f4) h
    have s' := fun h => product_part M hq out' (ha.smallLow f2).2 (hb.smallLow f4) h
    have ea := excess_nonneg a.hi.val a.lo.val
    have ea' := excess_nonneg a.ihi.val a.ilo.val
    have eb := excess_nonneg b.hi.val b.lo.val
    have u0 := u_nonneg
    have η0 := etaMin_nonneg
    refine enclosesC_of_parts (δ := x * y - mid a * ((b.hi.val + b.lo.val : ℝ) : ℂ))
      (e₁ := 8 * u ^ 2 * |a.hi.val * b.hi.val| + 8 * u * (excess a.hi.val a.lo.val * |b.hi.val| +
        excess b.hi.val b.lo.val * |a.hi.val|) + 2 * etaMin)
      (e₂ := 8 * u ^ 2 * |a.ihi.val * b.hi.val| + 8 * u * (excess a.ihi.val a.ilo.val * |b.hi.val| +
        excess b.hi.val b.lo.val * |a.ihi.val|) + 2 * etaMin) fr
      ⟨fun h => ⟨(s h).1, (s h).2.1⟩, s1⟩ ⟨fun h => ⟨(s' h).1, (s' h).2.1⟩, s1'⟩ (fun h => ?_) (fun h => ?_)
      (by positivity) (by positivity) ?_
    · refine le_trans (le_of_eq ?_) (s h).2.2
      rw [abs_sub_comm, Complex.sub_re, Complex.re_mul_ofReal (mid a)]; congr 1; simp only [mid]; ring
    · refine le_trans (le_of_eq ?_) (s' h).2.2
      rw [abs_sub_comm, Complex.sub_im, Complex.im_mul_ofReal (mid a)]; congr 1; simp only [mid]; ring
    · refine (add_assoc _ _ _).trans_le (product_close (ma1.2 f1) (abs_nonneg _) (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_right g3 (abs_nonneg _)) val_float64Pow2Neg103 dist ?_ R)
      simp only [abs_mul]; linarith
  · obtain ⟨f1, f2, f3, f4, -⟩ := r2 h
    exact ⟨f2, f4, (ma2 f1).1, (ma2 f1).2.1, mb2.1 f3⟩

/-- `ball_mul` of a real and a complex ball, line 147: the arguments exchanged. -/
noncomputable irreducible_def ball_mul_RC (M : ArithModel) (a : RealBall) (b : ComplexBall) : ComplexBall :=
  ball_mul_CR M b a

/-- The result is that of `ball_mul_CR` with exchanged arguments, so all its conclusions hold; it encloses `x y`. -/
theorem ball_mul_RC.contract (M : ArithModel) (a : RealBall) (b : ComplexBall) :
    ball_mul_RC M a b = ball_mul_CR M b a ∧
    ∀ (x : ℝ) (y : ℂ), Encloses a x → EnclosesC b y → EnclosesC (ball_mul_RC M a b) (x * y) := by
  rw [ball_mul_RC_def]
  exact ⟨rfl, fun x y ha hb => mul_comm y (x : ℂ) ▸ (ball_mul_CR.contract M b a).1 y x hb ha⟩

/-- `ball_mul` of two complex balls, lines 150-162. -/
noncomputable irreducible_def ball_mul_CC (M : ArithModel) (a b : ComplexBall) : ComplexBall :=
  let (p, e) := pair_prod M a.hi a.lo b.hi b.lo
  let (q, f) := pair_prod M a.ihi a.ilo b.ihi b.ilo
  let (hi, lo) := pair_sum M p e q.neg f.neg
  let (p, e) := pair_prod M a.hi a.lo b.ihi b.ilo
  let (q, f) := pair_prod M a.ihi a.ilo b.hi b.lo
  let (ihi, ilo) := pair_sum M p e q f
  let rad := product_radius M (mag_C M a) a.rad (mag_C M b) b.rad float64Pow2Neg102
  ⟨hi, lo, ihi, ilo, rad⟩

/-- 1. The result encloses `x y`. 2. Its radius is never below 0. 3. A finite radius implies finite radii and high
words of `a` and `b`. 4. In each part a finite low word implies a finite high word. -/
theorem ball_mul_CC.contract (M : ArithModel) (a b : ComplexBall) :
    (∀ x y : ℂ, EnclosesC a x → EnclosesC b y → EnclosesC (ball_mul_CC M a b) (x * y)) ∧
    (NonNegOrInf a.rad → NonNegOrInf b.rad → NonNegOrInf (ball_mul_CC M a b).rad) ∧
    ((ball_mul_CC M a b).rad.IsFin →
      a.rad.IsFin ∧ b.rad.IsFin ∧ a.hi.IsFin ∧ a.ihi.IsFin ∧ b.hi.IsFin ∧ b.ihi.IsFin) ∧
    ((ball_mul_CC M a b).lo.IsFin → (ball_mul_CC M a b).hi.IsFin) ∧
    ((ball_mul_CC M a b).ilo.IsFin → (ball_mul_CC M a b).ihi.IsFin) := by
  obtain ⟨ma1, ma2, -⟩ := mag_C.contract M a
  obtain ⟨mb1, mb2, -⟩ := mag_C.contract M b
  have hrad : (ball_mul_CC M a b).rad =
      product_radius M (mag_C M a) a.rad (mag_C M b) b.rad float64Pow2Neg102 := by rw [ball_mul_CC_def]
  have c0 : NonNegOrInf float64Pow2Neg102 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  obtain ⟨r1, r2, r3⟩ := product_radius.contract M (ra := a.rad) (rb := b.rad) ma1 mb1 c0
  rw [← hrad] at r1 r2 r3
  rcases h1 : pair_prod M a.hi a.lo b.hi b.lo with ⟨p₁, e₁⟩
  rcases h2 : pair_prod M a.ihi a.ilo b.ihi b.ilo with ⟨q₁, f₁⟩
  rcases h3 : pair_prod M a.hi a.lo b.ihi b.ilo with ⟨p₂, e₂⟩
  rcases h4 : pair_prod M a.ihi a.ilo b.hi b.lo with ⟨q₂, f₂⟩
  have out : pair_sum M p₁ e₁ q₁.neg f₁.neg = ((ball_mul_CC M a b).hi, (ball_mul_CC M a b).lo) := by
    rw [ball_mul_CC_def, h1, h2, h3, h4]
  have out' : pair_sum M p₂ e₂ q₂ f₂ = ((ball_mul_CC M a b).ihi, (ball_mul_CC M a b).ilo) := by
    rw [ball_mul_CC_def, h1, h2, h3, h4]
  have n1 := (pair_sum.contract M out).1
  have n2 := (pair_sum.contract M out').1
  refine ⟨fun x y ha hb => ?_, r1, fun h => ?_, n1, n2⟩
  · by_cases fr : (ball_mul_CC M a b).rad.IsFin
    swap
    · exact .of_not_isFin _ (r1 ha.1 hb.1) fr
    obtain ⟨f1, f2, f3, f4, -⟩ := r2 fr
    have R := r3 ha.1 hb.1 fr
    obtain ⟨g1, g2, g3, -⟩ := ma2 f1
    obtain ⟨k1, k2, k3, -⟩ := mb2 f3
    obtain ⟨-, -, -, x1, x2, -, -, x3, x4⟩ := ball_facts ha f2 g1 g2 g3
    obtain ⟨-, -, -, y1, y2, -, -, y3, y4⟩ := ball_facts hb f4 k1 k2 k3
    have dist := product_distance x1 y1 x2 y2 x3 y3 (by positivity) (by positivity) g3 k3 x4 y4
    obtain ⟨sa, sa'⟩ := ha.smallLow f2
    obtain ⟨sb, sb'⟩ := hb.smallLow f4
    have s := fun h => product_part₂ M h1 h2 (Or.inr ⟨rfl, rfl, rfl⟩) out sa sb sa' sb' h
    have s' := fun h => product_part₂ M h3 h4 (Or.inl ⟨rfl, rfl, rfl⟩) out' sa sb' sa' sb h
    have ea := excess_nonneg a.hi.val a.lo.val
    have ea' := excess_nonneg a.ihi.val a.ilo.val
    have eb := excess_nonneg b.hi.val b.lo.val
    have eb' := excess_nonneg b.ihi.val b.ilo.val
    have u0 := u_nonneg
    have η0 := etaMin_nonneg
    refine enclosesC_of_parts (δ := x * y - mid a * mid b)
      (e₁ := 16 * u ^ 2 * (|a.hi.val * b.hi.val| + |a.ihi.val * b.ihi.val|) +
        8 * u * ((excess a.hi.val a.lo.val * |b.hi.val| + excess b.hi.val b.lo.val * |a.hi.val|) +
          (excess a.ihi.val a.ilo.val * |b.ihi.val| + excess b.ihi.val b.ilo.val * |a.ihi.val|)) + 5 * etaMin)
      (e₂ := 16 * u ^ 2 * (|a.hi.val * b.ihi.val| + |a.ihi.val * b.hi.val|) +
        8 * u * ((excess a.hi.val a.lo.val * |b.ihi.val| + excess b.ihi.val b.ilo.val * |a.hi.val|) +
          (excess a.ihi.val a.ilo.val * |b.hi.val| + excess b.hi.val b.lo.val * |a.ihi.val|)) + 5 * etaMin) fr
      ⟨fun h => ⟨(s h).1, (s h).2.1⟩, n1⟩ ⟨fun h => ⟨(s' h).1, (s' h).2.1⟩, n2⟩ (fun h => ?_) (fun h => ?_)
      (by positivity) (by positivity) ?_
    · refine le_trans (le_of_eq ?_) (s h).2.2
      rw [abs_sub_comm, Complex.sub_re, Complex.mul_re (mid a)]; congr 1; simp only [mid]; ring
    · refine le_trans (le_of_eq ?_) (s' h).2.2
      rw [abs_sub_comm, Complex.sub_im, Complex.mul_im (mid a)]; congr 1; simp only [mid]; ring
    · refine (add_assoc _ _ _).trans_le (product_close (ma1.2 f1) (mb1.2 f3) (by positivity) (by norm_num)
        (mul_le_mul g3 k3 (by positivity) (ma1.2 f1)) val_float64Pow2Neg102 dist ?_ R)
      simp only [abs_mul]; linarith
  · obtain ⟨f1, f2, f3, f4, -⟩ := r2 h
    exact ⟨f2, f4, (ma2 f1).1, (ma2 f1).2.1, (mb2 f3).1, (mb2 f3).2.1⟩

/-! ### Product with a power of two -/

/-- `scaled_low_part`, lines 168-175. `keepLow` is the switch `KEEP_LOW_PARTS`, fixed when the kernel is compiled. -/
noncomputable irreducible_def scaled_low_part (M : ArithModel) (keepLow : Bool) (h lo f : Float64Val) : Float64Val :=
  open Classical in
  if keepLow then M.mul_rn lo f else if h.abs.ltReal (2 ^ (-969 : ℤ)) then float64Zero else M.mul_rn lo f

/-- A product with a power of two loses at most `2^-1075`. -/
private lemma rn_pow2_error (M : ArithModel) {h f : Float64Val} (fh : h.IsFin) (hf : IsPow2Float64 f) :
    |M.rn (h.val * f.val) - h.val * f.val| ≤ etaMin / 2 := by
  obtain ⟨s, j, hsj, hs, rfl⟩ := hf
  obtain ⟨m, e, hm, he, hx⟩ := isFloat64Unbounded_val fh
  change h.val = _ at hx
  change |M.rn (h.val * (s * 2 ^ j)) - h.val * (s * 2 ^ j)| ≤ _
  rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) |h.val * (s * 2 ^ j)| with big | small
  · -- a normal number: no error
    have repr : ∃ m' : ℤ, |m'| ≤ 2 ^ 53 - 1 ∧ h.val * (s * 2 ^ j) = m' * 2 ^ (e + j) := by
      rcases hs with rfl | rfl
      · exact ⟨m, hm, by rw [hx, zpow_add₀ two_ne_zero]; ring⟩
      · exact ⟨-m, by rwa [abs_neg], by rw [hx, zpow_add₀ two_ne_zero]; push_cast; ring⟩
    obtain ⟨m', hm', e'⟩ := repr
    have hej : -1074 ≤ e + j := by
      by_contra hlt
      have h1 : |(m' : ℝ)| < 2 ^ (53 : ℤ) := by
        have : (|m'| : ℤ) < 2 ^ 53 := by omega
        exact_mod_cast this
      have h2 : (2 : ℝ) ^ (e + j) ≤ 2 ^ (-1075 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      rw [e', abs_mul, abs_of_pos (zpow_pos (two_pos : (0 : ℝ) < 2) (e + j))] at big
      have h3 : |(m' : ℝ)| * 2 ^ (e + j) < 2 ^ (53 : ℤ) * 2 ^ (-1075 : ℤ) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 h2 (abs_nonneg _) (zpow_pos two_pos _)
      rw [← zpow_add₀ two_ne_zero] at h3
      exact absurd (lt_of_le_of_lt big h3) (by norm_num)
    rw [e', rn_of_unbounded M (isFloat64Unbounded_dyadic hm' hej), sub_self, abs_zero]
    linarith [etaMin_nonneg]
  · refine le_trans ((NSOrbit.KitFloat.Facts.facts M).2.2.2.1 _).2 (max_le ?_ le_rfl)
    rw [etaMin_half_eq_u_mul]
    exact mul_le_mul_of_nonneg_left small.le u_nonneg

/-- `f = ±2^j`, and `h`, `l` are the words before the scaling, `l` small; `h'` is the new high word, finite. Then the
result is finite, and it is either `l f` up to `2^-1075`, or 0 where `|h'| < 2^-969` and `|l f| < 2^-1020`. If `h'` is
not finite, the result is the rounded product `l f` in both versions. -/
theorem scaled_low_part.contract (M : ArithModel) (keepLow : Bool) {h l f h' : Float64Val} (f_pow : IsPow2Float64 f)
    (new_high : h' = M.mul_rn h f) (low : SmallLow h l) :
    (h'.IsFin → (scaled_low_part M keepLow h' l f).IsFin ∧
      ((scaled_low_part M keepLow h' l f = M.mul_rn l f ∧
        |(scaled_low_part M keepLow h' l f).val - l.val * f.val| ≤ etaMin / 2) ∨
      (scaled_low_part M keepLow h' l f = float64Zero ∧ keepLow = false ∧ |h'.val| < 2 ^ (-969 : ℤ) ∧
        |l.val * f.val| < 2 ^ (-1020 : ℤ)))) ∧
    (¬ h'.IsFin → scaled_low_part M keepLow h' l f = M.mul_rn l f) := by
  classical
  rw [scaled_low_part_def]
  refine ⟨fun fh' => ?_, fun nf => ?_⟩
  swap
  · have : ¬ h'.abs.ltReal (2 ^ (-969 : ℤ)) := by
      rcases h' with _ | _ | _ | _
      · exact absurd trivial nf
      all_goals simp [Float64Val.abs, Float64Val.ltReal]
    rw [if_neg this, ite_self]
  subst new_high
  obtain ⟨fh, ff⟩ := mul_rn_isFin_args M fh'
  obtain ⟨fl, hl⟩ := low fh
  have eh := rn_pow2_error M fh f_pow
  have el := rn_pow2_error M fl f_pow
  rw [← mul_rn_val M fh'] at eh
  have hη : etaMin ≤ 2 ^ (-1000 : ℤ) := by rw [etaMin_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have size : |l.val * f.val| ≤ 2 * u * (|(M.mul_rn h f).val| + etaMin / 2) := by
    have h1 : |h.val * f.val| ≤ |(M.mul_rn h f).val| + etaMin / 2 := by
      have := abs_sub_abs_le_abs_sub (h.val * f.val) (M.mul_rn h f).val
      rw [abs_sub_comm] at this; linarith
    calc |l.val * f.val| ≤ 2 * u * |h.val| * |f.val| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
      _ = 2 * u * |h.val * f.val| := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith [u_nonneg])
  have fp : (M.mul_rn l f).IsFin := by
    rw [mul_rn_finite M fl ff, roundRNVal_isFin_iff]
    refine abs_rn_le_omegaMax M (size.trans ?_)
    have h1 := abs_val_le_omegaMax fh'
    have h2 : etaMin / 2 ≤ omegaMax := by
      have : etaMin ≤ 1 := by rw [etaMin_eq]; exact zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
      linarith [one_le_omegaMax, etaMin_nonneg]
    have h3 : 2 * u ≤ 1 / 2 := by linarith [u_le]
    have h4 : 0 ≤ |(M.mul_rn h f).val| + etaMin / 2 := by linarith [abs_nonneg (M.mul_rn h f).val, etaMin_nonneg]
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    clear hη size
    generalize omegaMax = Ω at *
    linarith
  have keep : (M.mul_rn l f).IsFin ∧ |(M.mul_rn l f).val - l.val * f.val| ≤ etaMin / 2 :=
    ⟨fp, by rw [mul_rn_val M fp]; exact el⟩
  cases keepLow with
  | true => rw [if_pos rfl]; exact ⟨fp, Or.inl ⟨rfl, keep.2⟩⟩
  | false =>
    rw [if_neg Bool.false_ne_true]
    split_ifs with hlt
    · refine ⟨trivial, Or.inr ⟨rfl, ?_⟩⟩
      have hsmall : |(M.mul_rn h f).val| < 2 ^ (-969 : ℤ) := by
        obtain ⟨v, hv, e⟩ := exists_finite_of_isFin fh'
        rw [e] at hlt ⊢; exact hlt
      refine ⟨rfl, hsmall, lt_of_le_of_lt size ?_⟩
      have h1 : etaMin / 2 ≤ 2 ^ (-969 : ℤ) := by
        have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-969 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        linarith [etaMin_nonneg]
      calc 2 * u * (|(M.mul_rn h f).val| + etaMin / 2) < 2 * u * (2 ^ (-969 : ℤ) + 2 ^ (-969 : ℤ)) :=
            mul_lt_mul_of_pos_left (by linarith) (by linarith [u_pos])
        _ = 2 ^ (1 : ℤ) * 2 ^ (-53 : ℤ) * (2 ^ (1 : ℤ) * 2 ^ (-969 : ℤ)) := by rw [u_eq, zpow_one]; ring
        _ = _ := by simp only [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
    · exact ⟨fp, Or.inl ⟨rfl, keep.2⟩⟩

/-- The assumptions of `scaled_low_part.contract` can hold together: the ball 1 and the factor 1. -/
example (M : ArithModel) := scaled_low_part.contract M false (h := float64One) (l := float64Zero) (f := float64One)
  ⟨1, 0, by simpa using isFloat64_one, Or.inl rfl, by simp [float64One]⟩ rfl
  (fun _ => ⟨trivial, by simpa [val_float64Zero, val_float64One] using u_nonneg⟩)

/-- `ball_scale2` of a real ball, lines 177-184. -/
noncomputable irreducible_def ball_scale2_R (M : ArithModel) (keepLow : Bool) (a : RealBall) (f : Float64Val) :
    RealBall :=
  let hi := M.mul_rn a.hi f
  let lo := scaled_low_part M keepLow hi a.lo f
  let rad := M.fma_ru a.rad f.abs float64Pow2Neg1000
  ⟨hi, lo, rad⟩

theorem ball_scale2_R_eq_old (M : ArithModel) (keepLow : Bool) (a : RealBall) (f : Float64Val) :
    ball_scale2_R M keepLow a f = ballScale2Real M keepLow a f := by
  simp only [ball_scale2_R_def, scaled_low_part_def, ballScale2Real, scaledLowPart]

/-- The radius of a scaled ball. -/
private lemma scale_radius (M : ArithModel) (r f : Float64Val) :
    (NonNegOrInf r → NonNegOrInf (M.fma_ru r f.abs float64Pow2Neg1000)) ∧
    ((M.fma_ru r f.abs float64Pow2Neg1000).IsFin → r.IsFin) :=
  ⟨fun h => nonNegOrInf_fma_ru M h (nonNegOrInf_abs f) (nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)),
    fun h => (fma_ru_isFin_args M h).1⟩

/-- `f = ±2^j`; the result does not depend on `j` being small. In both versions of `KEEP_LOW_PARTS`: 1. The result
encloses `f x`. 2. Its radius is never below 0. 3. A finite radius implies a finite radius of `a`. 4. A finite high word
implies a finite high word of `a`; if the radius is finite too, the low word of `a` is finite. But the new high word can
be infinite although the old one was finite. -/
theorem ball_scale2_R.contract (M : ArithModel) (keepLow : Bool) (a : RealBall) {f : Float64Val}
    (f_pow : IsPow2Float64 f) :
    (∀ x : ℝ, Encloses a x → Encloses (ball_scale2_R M keepLow a f) (f.val * x)) ∧
    (NonNegOrInf a.rad → NonNegOrInf (ball_scale2_R M keepLow a f).rad) ∧
    ((ball_scale2_R M keepLow a f).rad.IsFin → a.rad.IsFin) ∧
    ((ball_scale2_R M keepLow a f).hi.IsFin → a.hi.IsFin ∧
      ∀ x : ℝ, Encloses a x → (ball_scale2_R M keepLow a f).rad.IsFin → a.lo.IsFin) := by
  obtain ⟨r1, r2⟩ := scale_radius M a.rad f
  have hr : (ball_scale2_R M keepLow a f).rad = M.fma_ru a.rad f.abs float64Pow2Neg1000 := by rw [ball_scale2_R_def]
  rw [← hr] at r1 r2
  have hh : (ball_scale2_R M keepLow a f).hi.IsFin → a.hi.IsFin := by
    rw [ball_scale2_R_def]; exact fun h => (mul_rn_isFin_args M h).1
  refine ⟨fun x h => ⟨r1 h.1, ?_⟩, r1, r2, fun h => ⟨hh h, fun x e fr => (e.finite (r2 fr) (hh h)).1⟩⟩
  rw [ball_scale2_R_eq_old]; exact (NSOrbit.Rnd39Aux3.wide_rnd_15 M keepLow f f_pow).1 a x h.2

/-- `ball_scale2` of a complex ball, lines 186-195. -/
noncomputable irreducible_def ball_scale2_C (M : ArithModel) (keepLow : Bool) (a : ComplexBall) (f : Float64Val) :
    ComplexBall :=
  let hi := M.mul_rn a.hi f
  let lo := scaled_low_part M keepLow hi a.lo f
  let ihi := M.mul_rn a.ihi f
  let ilo := scaled_low_part M keepLow ihi a.ilo f
  let rad := M.fma_ru a.rad f.abs float64Pow2Neg1000
  ⟨hi, lo, ihi, ilo, rad⟩

theorem ball_scale2_C_eq_old (M : ArithModel) (keepLow : Bool) (a : ComplexBall) (f : Float64Val) :
    ball_scale2_C M keepLow a f = ballScale2Complex M keepLow a f := by
  simp only [ball_scale2_C_def, scaled_low_part_def, ballScale2Complex, scaledLowPart]

/-- As `ball_scale2_R.contract`, for complex `a` and `x` and a real factor `f = ±2^j`. -/
theorem ball_scale2_C.contract (M : ArithModel) (keepLow : Bool) (a : ComplexBall) {f : Float64Val}
    (f_pow : IsPow2Float64 f) :
    (∀ x : ℂ, EnclosesC a x → EnclosesC (ball_scale2_C M keepLow a f) (f.val * x)) ∧
    (NonNegOrInf a.rad → NonNegOrInf (ball_scale2_C M keepLow a f).rad) ∧
    ((ball_scale2_C M keepLow a f).rad.IsFin → a.rad.IsFin) ∧
    ((ball_scale2_C M keepLow a f).hi.IsFin → a.hi.IsFin ∧
      ∀ x : ℂ, EnclosesC a x → (ball_scale2_C M keepLow a f).rad.IsFin → a.lo.IsFin) ∧
    ((ball_scale2_C M keepLow a f).ihi.IsFin → a.ihi.IsFin ∧
      ∀ x : ℂ, EnclosesC a x → (ball_scale2_C M keepLow a f).rad.IsFin → a.ilo.IsFin) := by
  obtain ⟨r1, r2⟩ := scale_radius M a.rad f
  have hr : (ball_scale2_C M keepLow a f).rad = M.fma_ru a.rad f.abs float64Pow2Neg1000 := by rw [ball_scale2_C_def]
  rw [← hr] at r1 r2
  have h1 : (ball_scale2_C M keepLow a f).hi.IsFin → a.hi.IsFin := by
    rw [ball_scale2_C_def]; exact fun h => (mul_rn_isFin_args M h).1
  have h2 : (ball_scale2_C M keepLow a f).ihi.IsFin → a.ihi.IsFin := by
    rw [ball_scale2_C_def]; exact fun h => (mul_rn_isFin_args M h).1
  refine ⟨fun x h => ⟨r1 h.1, ?_⟩, r1, r2, fun h => ⟨h1 h, fun x e fr => ?_⟩, fun h => ⟨h2 h, fun x e fr => ?_⟩⟩
  · rw [ball_scale2_C_eq_old]; exact (NSOrbit.Rnd39Aux3.wide_rnd_15 M keepLow f f_pow).2 a x h.2
  · have := (ball_re_C.contract a).2 x e
    rw [(ball_re_C.contract a).1] at this
    exact (this.finite (r2 fr) (h1 h)).1
  · have := (ball_im.contract a).2 x e
    rw [(ball_im.contract a).1] at this
    exact (this.finite (r2 fr) (h2 h)).1

/-! ### Inverse -/

/-- `ball_inv`, lines 201-212. -/
noncomputable irreducible_def ball_inv (M : ArithModel) (a : RealBall) : RealBall :=
  open Classical in
  let q0 := M.div_rn float64One a.hi
  let one : RealBall := ⟨float64One, float64Zero, float64Zero⟩
  let centre : RealBall := ⟨a.hi, a.lo, float64Zero⟩
  let defect := ball_add_RR M one (ball_neg_R (ball_mul_RR M centre ⟨q0, float64Zero, float64Zero⟩))
  let (hi, lo) := sum_exact_ordered M q0 (M.mul_rn q0 defect.hi)
  let E := ball_bound_R M (ball_add_RR M one (ball_neg_R (ball_mul_RR M a ⟨hi, lo, float64Zero⟩)))
  let rad := if E.ltReal (1 / 2) then M.mul_ru (M.mul_ru float64Two (mid_bound M hi.abs)) E else .posInf
  ⟨hi, lo, rad⟩

/-- A single word is a pair with low word 0. -/
private lemma smallLow_zero (h : Float64Val) : SmallLow h float64Zero := fun _ =>
  ⟨trivial, by simpa [float64Zero, Float64Val.val] using mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg h.val)⟩

/-- The arithmetic behind `correction_small`, in real numbers: `H + L` the midpoint, `Q` the rounded `1/H`,
`p + q` the product, `d + d'` the difference from 1. -/
private lemma correction_small_real {H L Q p q d d' : ℝ} (hH : H ≠ 0) (hHΩ : |H| ≤ omegaMax) (hL : |L| ≤ 2 * u * |H|)
    (hQ : |Q - 1 / H| ≤ u * |1 / H| + etaMin / 2) (hp : |p + q - (H + L) * Q| ≤ 13 * u ^ 2 * |H * Q| + 2 * etaMin)
    (hq : |q| ≤ u * |p|) (hd : |d + d' - (1 - p - q)| ≤ 4 * u ^ 2 * (1 + |p|)) (hd' : |d'| ≤ u * |d|) : |d| ≤ 1 := by
  have hu0 := u_nonneg
  have hu := u_le
  have hu2 : u ^ 2 ≤ 1 / 10 ^ 30 := by
    calc u ^ 2 ≤ (1 / 10 ^ 15) ^ 2 := pow_le_pow_left₀ hu0 hu 2
      _ = _ := by norm_num
  have heta : etaMin ≤ 1 / 10 ^ 15 := by
    rw [etaMin_eq]; exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1074 : ℤ) ≤ -53 by norm_num)) hu
  have hHpos : 0 < |H| := abs_pos.2 hH
  have t1 : |H * Q - 1| ≤ 2 / 10 ^ 15 := by
    have e : H * Q - 1 = H * (Q - 1 / H) := by field_simp
    have hsmall : |H| * (etaMin / 2) ≤ 1 / 10 ^ 15 := by
      calc |H| * (etaMin / 2) ≤ 2 ^ (1024 : ℤ) * (etaMin / 2) :=
            mul_le_mul_of_nonneg_right (hHΩ.trans omegaMax_lt_two_zpow.le) (by linarith [etaMin_nonneg])
        _ = 2 ^ (-51 : ℤ) := by rw [etaMin_half_eq, ← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := by norm_num
    rw [e, abs_mul]
    calc |H| * |Q - 1 / H| ≤ |H| * (u * |1 / H| + etaMin / 2) := mul_le_mul_of_nonneg_left hQ hHpos.le
      _ = u + |H| * (etaMin / 2) := by rw [abs_div, abs_one]; field_simp
      _ ≤ _ := by linarith
  have t2 : |H * Q| ≤ 2 := by
    have := abs_add_le (H * Q - 1) 1
    rw [sub_add_cancel, abs_one] at this; linarith
  have t3 : |L * Q| ≤ 4 / 10 ^ 15 := by
    rw [abs_mul]
    calc |L| * |Q| ≤ 2 * u * |H| * |Q| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
      _ = 2 * u * |H * Q| := by rw [abs_mul]; ring
      _ ≤ 2 * (1 / 10 ^ 15) * 2 := by gcongr
      _ = _ := by norm_num
  have t4 : 13 * u ^ 2 * |H * Q| ≤ 13 * (1 / 10 ^ 30) * 2 := by gcongr
  have t5 : |p + q - 1| ≤ 1 / 10 ^ 13 := by
    have e : p + q - 1 = (p + q - (H + L) * Q) + (H * Q - 1) + L * Q := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
    linarith
  have t6 : |p| ≤ 2 := by
    have h1 := abs_le.1 t5
    have h2 := abs_le.1 hq
    have h3 : u * |p| ≤ 1 / 10 ^ 15 * |p| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    rcases abs_cases p with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h2 h3 ⊢ <;> linarith
  have t7 : 4 * u ^ 2 * (1 + |p|) ≤ 4 * (1 / 10 ^ 30) * (1 + 2) := by gcongr
  have h1 := abs_le.1 t5
  have h2 := abs_le.1 (hd.trans t7)
  have h3 := abs_le.1 hd'
  have h4 : u * |d| ≤ 1 / 10 ^ 15 * |d| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h3 h4 ⊢ <;> linarith

/-- The correction `d` of the first guess `q = RN(1/h)` is at most 1 in size. So the sum `q + RN(q d)` is
formed without error. Uses only the contracts of `ball_mul_RR`, `ball_neg_R`, `ball_add_RR`. -/
private lemma correction_small (M : ArithModel) {h l : Float64Val} (fh : h.IsFin) (low : SmallLow h l)
    (fq : (M.div_rn float64One h).IsFin)
    (fd : (ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩ (ball_neg_R (ball_mul_RR M ⟨h, l, float64Zero⟩
      ⟨M.div_rn float64One h, float64Zero, float64Zero⟩))).hi.IsFin) :
    |(ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩ (ball_neg_R (ball_mul_RR M ⟨h, l, float64Zero⟩
      ⟨M.div_rn float64One h, float64Zero, float64Zero⟩))).hi.val| ≤ 1 := by
  have h0 : h.val ≠ 0 := div_rn_ne_zero M isFin_float64One fh fq
  have hq := div_rn_val M isFin_float64One fh fq
  set q := M.div_rn float64One h
  have mulc := (ball_mul_RR.contract M ⟨h, l, float64Zero⟩ ⟨q, float64Zero, float64Zero⟩).2.2.2.1 low (smallLow_zero q)
  set m := ball_mul_RR M ⟨h, l, float64Zero⟩ ⟨q, float64Zero, float64Zero⟩
  obtain ⟨n1, n2, -⟩ := (ball_neg_R.contract m).1
  have sn : SmallLow (ball_neg_R m).hi (ball_neg_R m).lo := by
    rw [n1, n2]
    intro f
    obtain ⟨-, -, g1, g2, -⟩ := mulc (isFin_neg_iff.1 f)
    refine ⟨isFin_neg_iff.2 g1, ?_⟩
    rw [val_neg, val_neg, abs_neg, abs_neg]
    nlinarith [mul_nonneg u_nonneg (abs_nonneg m.hi.val)]
  obtain ⟨-, fn, -, a1, a2⟩ := (ball_add_RR.contract M ⟨float64One, float64Zero, float64Zero⟩ (ball_neg_R m)).2.2.2.1
    (smallLow_zero _) sn fd
  rw [n1] at fn
  obtain ⟨-, -, -, m1, m2⟩ := mulc (isFin_neg_iff.1 fn)
  rw [n1, n2, val_neg, val_neg, abs_neg] at a2
  simp only [val_float64One, val_float64Zero, abs_one, add_zero] at a2 m2 hq
  refine correction_small_real h0 (abs_val_le_omegaMax fh) (low fh).2 (hq ▸ abs_rn_sub_le M _) m2 m1 ?_ a1
  convert a2 using 2
  ring

/-- A ball with finite radius `r ≥ (1/2 + 2^-50) |h + l|` that encloses some number also encloses the two numbers at
the distance `|h + l| / 2` from its midpoint `h + l`. -/
private lemma encloses_half_shift {a : RealBall} {x x' : ℝ} (enc : Encloses a x) (fr : a.rad.IsFin) (fh : a.hi.IsFin)
    (near : |x' - (a.hi.val + a.lo.val)| = |a.hi.val + a.lo.val| / 2)
    (large : (1 / 2 + 2 ^ (-50 : ℤ)) * |a.hi.val + a.lo.val| ≤ a.rad.val) : Encloses a x' := by
  obtain ⟨fl, two, -⟩ := enc.finite fr fh
  obtain ⟨hi, lo, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin fr
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fh
  obtain ⟨l, hl, rfl⟩ := exists_finite_of_isFin fl
  have h2 := enc.2
  simp only [NSOrbit.Rnd1b.WideValidReal] at h2
  obtain ⟨r0, ⟨s1, s2, s3, s4, size⟩, -⟩ := h2
  dsimp only [Float64Val.val] at near large two
  have m0 := abs_nonneg (v + l)
  have h50 : (0 : ℝ) ≤ 2 ^ (-50 : ℤ) := by positivity
  have room : 2 ^ (-50 : ℤ) * |v + l| ≤ r - |x' - (v + l)| := by rw [near]; linarith
  have inside : |x' - (v + l)| ≤ r := by linarith [mul_nonneg h50 m0]
  refine ⟨enc.1, ?_⟩
  simp only [NSOrbit.Rnd1b.WideValidReal]
  refine ⟨r0, ⟨s1, s2, s3, s4, ?_⟩, inside⟩
  rcases size with small | ⟨g, m, N, hg, hm, hh, hll, hN, rest⟩
  · exact Or.inl small
  refine Or.inr ⟨g, m, N, hg, hm, hh, hll, hN, rest.imp id fun _ => le_trans ?_ room⟩
  have w0 : 0 ≤ (2 : ℝ) ^ g * etaMin := mul_nonneg (by positivity) etaMin_nonneg
  have w1 : (2 : ℝ) ^ g * etaMin ≤ |l| := by
    rw [hll, mul_assoc]
    exact le_mul_of_one_le_left w0 (by exact_mod_cast hm)
  have v2 : |v| ≤ 2 * |v + l| := by
    have h3 := abs_sub_abs_le_abs_sub v (-l)
    rw [abs_neg, sub_neg_eq_add] at h3
    have h4 : 2 * u * |v| ≤ 1 / 2 * |v| :=
      mul_le_mul_of_nonneg_right (by have := u_le; norm_num at this ⊢; linarith) (abs_nonneg v)
    linarith
  have e : (2 : ℝ) ^ (g + 1) * etaMin = 2 * (2 ^ g * etaMin) := by rw [zpow_add_one₀ two_ne_zero]; ring
  have e8 : (2 : ℝ) ^ (-50 : ℤ) = 8 * u := by rw [u_eq]; norm_num
  rw [e, e8]
  have h5 : 2 * u * |v| ≤ 2 * u * (2 * |v + l|) := mul_le_mul_of_nonneg_left v2 (mul_nonneg zero_le_two u_nonneg)
  linarith

/-- If the ball `a` encloses `x`, then `ball_inv a` encloses `1 / x`. If the returned radius is finite, then `x ≠ 0`, and
both returned words are finite, the low word at most `u` times the high word. The returned radius is `+∞` if `x = 0`,
and also if `h`, `l`, `r` are finite and `r ≥ (1/2 + 2^-50) |h + l|` (relative error of `a` about 1/2 or more).
The proof uses only the contracts of the called functions. -/
theorem ball_inv.contract (M : ArithModel) {a : RealBall} {x : ℝ} (a_encloses : Encloses a x) :
    Encloses (ball_inv M a) (1 / x) ∧
    ((ball_inv M a).rad.IsFin → x ≠ 0 ∧ (ball_inv M a).hi.IsFin ∧ (ball_inv M a).lo.IsFin ∧
      |(ball_inv M a).lo.val| ≤ u * |(ball_inv M a).hi.val|) ∧
    (x = 0 → (ball_inv M a).rad = .posInf) ∧
    (a.hi.IsFin → a.lo.IsFin → a.rad.IsFin →
      (1 / 2 + 2 ^ (-50 : ℤ)) * |a.hi.val + a.lo.val| ≤ a.rad.val → (ball_inv M a).rad = .posInf) := by
  classical
  -- the words of the result
  obtain ⟨hi, lo, E, hs, hE, hr⟩ : ∃ hi lo E,
      sum_exact_ordered M (M.div_rn float64One a.hi) (M.mul_rn (M.div_rn float64One a.hi)
        (ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩ (ball_neg_R (ball_mul_RR M ⟨a.hi, a.lo, float64Zero⟩
          ⟨M.div_rn float64One a.hi, float64Zero, float64Zero⟩))).hi) = (hi, lo) ∧
      E = ball_bound_R M (ball_add_RR M ⟨float64One, float64Zero, float64Zero⟩
        (ball_neg_R (ball_mul_RR M a ⟨hi, lo, float64Zero⟩))) ∧
      ball_inv M a = ⟨hi, lo, if E.ltReal (1 / 2) then M.mul_ru (M.mul_ru float64Two (mid_bound M hi.abs)) E
        else .posInf⟩ := ⟨_, _, _, rfl, rfl, by rw [ball_inv_def]⟩
  rw [hr]
  set one : RealBall := ⟨float64One, float64Zero, float64Zero⟩ with hone
  set p := ball_mul_RR M a ⟨hi, lo, float64Zero⟩ with hp
  obtain ⟨p1, p2, p3, -⟩ := ball_mul_RR.contract M a ⟨hi, lo, float64Zero⟩
  obtain ⟨⟨n1, -, n3⟩, n4⟩ := ball_neg_R.contract p
  obtain ⟨s1, s2, s3, -⟩ := ball_add_RR.contract M one (ball_neg_R p)
  obtain ⟨b1, b2, b3⟩ := ball_bound_R.contract M (ball_add_RR M one (ball_neg_R p))
  obtain ⟨c1, c2, -⟩ := mid_bound.contract M (nonNegOrInf_abs hi)
  rw [← hE] at b1 b2 b3
  have E0 : NonNegOrInf E := b1 (s2 nonNegOrInf_zero (n3 ▸ p2 a_encloses.1 nonNegOrInf_zero))
  have two0 : NonNegOrInf float64Two := nonNegOrInf_of_fin trivial (by rw [val_float64Two]; norm_num)
  by_cases hlt : E.ltReal (1 / 2)
  swap
  · rw [if_neg hlt]
    exact ⟨.of_not_isFin _ ⟨by simp, fun h => h.elim⟩ id, fun h => h.elim, fun _ => rfl, fun _ _ _ _ => rfl⟩
  rw [if_pos hlt]
  -- the test `E < 1/2` passes only if everything that enters `E` is finite
  have fE : E.IsFin := by
    cases E with
    | finite v hv => trivial
    | posInf => exact hlt.elim
    | negInf => exact (E0.1 rfl).elim
    | nan => exact hlt.elim
  obtain ⟨-, f4, -, -⟩ := s3 (b2 fE).2
  obtain ⟨fr, -, fh, fhi⟩ := p3 (n3 ▸ f4)
  dsimp only at fhi
  -- the sum of guess and correction is without error
  obtain ⟨-, -, flo, -, -, hlow⟩ := (sum_exact_ordered.contract M hs).2.2 (fun fq fm => Or.inl (by
    rw [mul_rn_val M fm]
    refine abs_rn_le_of_abs_le M (isFloat64Unbounded_abs (isFloat64Unbounded_val fq)) ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (correction_small M fh (a_encloses.smallLow fr) fq (mul_rn_isFin_args M fm).2))) fhi
  -- `E` bounds the distance of `z y` from 1 for every `z` that `a` encloses, with `y` the returned midpoint
  set y := hi.val + lo.val with hy
  have q_encloses : Encloses ⟨hi, lo, float64Zero⟩ y :=
    .of_finite fhi flo trivial hlow (by simp [hy, val_float64Zero])
  have err : ∀ z : ℝ, Encloses a z → |1 + -(z * y)| ≤ E.val := fun z hz =>
    b3 _ (s1 1 _ (encloses_point isFin_float64One) (n4 _ (p1 _ _ hz q_encloses))) fE
  have half : E.val < 1 / 2 := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fE
    exact hlt
  have hx : x ≠ 0 := by
    intro h0
    have := err x a_encloses
    rw [h0, zero_mul, neg_zero, add_zero, abs_one] at this; linarith
  have large : a.hi.IsFin → a.lo.IsFin → a.rad.IsFin →
      (1 / 2 + 2 ^ (-50 : ℤ)) * |a.hi.val + a.lo.val| ≤ a.rad.val → False := by
    intro _ _ _ big
    set m := a.hi.val + a.lo.val with hm
    have near : ∀ c : ℝ, |c| = |m| / 2 → Encloses a (m + c) := fun c hc =>
      encloses_half_shift a_encloses fr fh (by rw [← hm, add_sub_cancel_left, hc]) (hm ▸ big)
    have half_m : |(|m| / 2)| = |m| / 2 := abs_of_nonneg (by positivity)
    have e1 := err _ (near (|m| / 2) half_m)
    have e2 := err _ (near (-(|m| / 2)) (by rw [abs_neg, half_m]))
    have both : |1 - m * y| + |m * y| / 2 ≤ E.val := by
      have h1 := abs_le.1 e1
      have h2 := abs_le.1 e2
      have h3 : |m * y| = |(|m| * y)| := by rw [abs_mul, abs_mul, abs_abs]
      rw [h3]
      have h4 : |1 - m * y| ≤ E.val - |(|m| * y)| / 2 := by
        rw [abs_le]
        rcases abs_cases (|m| * y) with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
      linarith
    have h5 := abs_sub_abs_le_abs_sub 1 (m * y)
    rw [abs_one] at h5
    linarith [abs_nonneg (1 - m * y)]
  refine ⟨?_, fun _ => ⟨hx, fhi, flo, hlow⟩, fun h => absurd h hx, fun g1 g2 g3 big => (large g1 g2 g3 big).elim⟩
  have R0 := nonNegOrInf_mul_ru M (nonNegOrInf_mul_ru M two0 c1) E0
  by_cases hR : (M.mul_ru (M.mul_ru float64Two (mid_bound M hi.abs)) E).IsFin
  swap
  · exact .of_not_isFin _ R0 hR
  obtain ⟨f1, -⟩ := mul_ru_isFin_args M hR
  obtain ⟨-, f2⟩ := mul_ru_isFin_args M f1
  obtain ⟨-, c3⟩ := c2 f2
  have err := err x a_encloses
  refine .of_finite fhi flo hR hlow ?_
  have hylt : |y| ≤ (mid_bound M hi.abs).val := by
    rw [val_abs] at c3
    have := abs_add_le hi.val lo.val
    have := mul_nonneg u_nonneg (abs_nonneg hi.val)
    linarith
  have r1 := le_mul_ru_val M f1
  have r2 := le_mul_ru_val M hR
  rw [val_float64Two] at r1
  have hxpos : 0 < |x| := abs_pos.2 hx
  have key : 1 ≤ 2 * |y| * |x| := by
    have h1 := abs_le.1 (err.trans half.le)
    have h2 := le_abs_self (x * y)
    rw [abs_mul] at h2
    nlinarith
  have hEv := E0.2 fE
  change |1 / x - y| ≤ _
  have e : 1 / x - y = (1 + -(x * y)) / x := by field_simp; ring
  rw [e, abs_div, div_le_iff₀ hxpos]
  calc |1 + -(x * y)| ≤ E.val * 1 := by rw [mul_one]; exact err
    _ ≤ E.val * (2 * |y| * |x|) := mul_le_mul_of_nonneg_left key hEv
    _ = 2 * |y| * E.val * |x| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (by linarith) hEv) r2) hxpos.le

/-! ### A larger radius -/

/-- What `ball_widen` needs of its first argument, a real or a complex ball. -/
class BallType (B : Type) where
  /-- `mag` for this type of ball. -/
  mag : ArithModel → B → Float64Val
  rad : B → Float64Val
  /-- The ball with another radius. -/
  withRad : B → Float64Val → B

noncomputable instance : BallType RealBall := ⟨fun _ a => mag_R a, RealBall.rad, fun a r => { a with rad := r }⟩
noncomputable instance : BallType ComplexBall := ⟨mag_C, ComplexBall.rad, fun a r => { a with rad := r }⟩

/-- `ball_widen`, lines 217-222, for real and for complex balls `a`. -/
noncomputable irreducible_def ball_widen {B : Type} [BallType B] (M : ArithModel) (a : B)
    (row1 col1 row2 col2 : RealBall) : B :=
  BallType.withRad a (M.fma_ru row1.hi col1.hi (M.fma_ru row2.hi col2.hi
    (M.fma_ru (BallType.mag M a) float64Pow2Neg105 (BallType.rad a))))

/-- The new radius, for a size `m` and an old radius `r`. -/
private lemma widen_radius (M : ArithModel) {r₁ c₁ r₂ c₂ m r : Float64Val} (r₁0 : NonNegOrInf r₁) (c₁0 : NonNegOrInf c₁)
    (r₂0 : NonNegOrInf r₂) (c₂0 : NonNegOrInf c₂) (m0 : NonNegOrInf m) (r0 : NonNegOrInf r) :
    NonNegOrInf (M.fma_ru r₁ c₁ (M.fma_ru r₂ c₂ (M.fma_ru m float64Pow2Neg105 r))) ∧
    ((M.fma_ru r₁ c₁ (M.fma_ru r₂ c₂ (M.fma_ru m float64Pow2Neg105 r))).IsFin →
      (r₁.IsFin ∧ c₁.IsFin ∧ r₂.IsFin ∧ c₂.IsFin ∧ m.IsFin ∧ r.IsFin) ∧
      r₁.val * c₁.val + r₂.val * c₂.val + 2 ^ (-105 : ℤ) * m.val + r.val ≤
        (M.fma_ru r₁ c₁ (M.fma_ru r₂ c₂ (M.fma_ru m float64Pow2Neg105 r))).val) := by
  have t0 : NonNegOrInf float64Pow2Neg105 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  refine ⟨nonNegOrInf_fma_ru M r₁0 c₁0 (nonNegOrInf_fma_ru M r₂0 c₂0 (nonNegOrInf_fma_ru M m0 t0 r0)), fun h => ?_⟩
  obtain ⟨f1, f2, f3⟩ := fma_ru_isFin_args M h
  obtain ⟨f4, f5, f6⟩ := fma_ru_isFin_args M f3
  obtain ⟨f7, -, f8⟩ := fma_ru_isFin_args M f6
  have h1 := le_fma_ru_val M h
  have h2 := le_fma_ru_val M f3
  have h3 := le_fma_ru_val M f6
  rw [show float64Pow2Neg105.val = 2 ^ (-105 : ℤ) from rfl] at h3
  exact ⟨⟨f1, f2, f4, f5, f7, f8⟩, by linarith⟩

/-- The high words of `row1`, `col1`, `row2`, `col2` and the radius of `a` are never below 0. For real and for complex
`a`: 1. The words stay; the new radius is never below 0; if it is finite, so is everything that enters it, and it is at
least the stated bound. 2. If moreover the pairs of `a` are normal, and `X` lies within this bound of the midpoint when
all numbers are finite, then the result encloses `X`. -/
theorem ball_widen.contract (M : ArithModel) {row1 col1 row2 col2 : RealBall} (r₁0 : NonNegOrInf row1.hi)
    (c₁0 : NonNegOrInf col1.hi) (r₂0 : NonNegOrInf row2.hi) (c₂0 : NonNegOrInf col2.hi) :
    (∀ a : RealBall, NonNegOrInf a.rad → let s := ball_widen M a row1 col1 row2 col2
      ((s.hi = a.hi ∧ s.lo = a.lo) ∧ NonNegOrInf s.rad ∧ (s.rad.IsFin →
        (row1.hi.IsFin ∧ col1.hi.IsFin ∧ row2.hi.IsFin ∧ col2.hi.IsFin ∧ a.hi.IsFin ∧ a.rad.IsFin) ∧
        row1.hi.val * col1.hi.val + row2.hi.val * col2.hi.val + 2 ^ (-105 : ℤ) * |a.hi.val| + a.rad.val ≤ s.rad.val)) ∧
      ∀ X : ℝ, (a.hi.IsFin → a.lo.IsFin ∧ |a.lo.val| ≤ u * |a.hi.val|) →
        (s.rad.IsFin → |X - (a.hi.val + a.lo.val)| ≤
          row1.hi.val * col1.hi.val + row2.hi.val * col2.hi.val + 2 ^ (-105 : ℤ) * |a.hi.val| + a.rad.val) →
        Encloses s X) ∧
    (∀ a : ComplexBall, NonNegOrInf a.rad → let s := ball_widen M a row1 col1 row2 col2
      ((s.hi = a.hi ∧ s.lo = a.lo ∧ s.ihi = a.ihi ∧ s.ilo = a.ilo) ∧ NonNegOrInf s.rad ∧ (s.rad.IsFin →
        (row1.hi.IsFin ∧ col1.hi.IsFin ∧ row2.hi.IsFin ∧ col2.hi.IsFin ∧ a.hi.IsFin ∧ a.ihi.IsFin ∧ a.rad.IsFin) ∧
        row1.hi.val * col1.hi.val + row2.hi.val * col2.hi.val + 2 ^ (-105 : ℤ) * (|a.hi.val| + |a.ihi.val|) +
          a.rad.val ≤ s.rad.val)) ∧
      ∀ X : ℂ, (a.hi.IsFin → a.lo.IsFin ∧ |a.lo.val| ≤ u * |a.hi.val|) →
        (a.ihi.IsFin → a.ilo.IsFin ∧ |a.ilo.val| ≤ u * |a.ihi.val|) →
        (s.rad.IsFin → ‖X - ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩‖ ≤
          row1.hi.val * col1.hi.val + row2.hi.val * col2.hi.val + 2 ^ (-105 : ℤ) * (|a.hi.val| + |a.ihi.val|) +
            a.rad.val) →
        EnclosesC s X) := by
  refine ⟨fun a r0 => ?_, fun a r0 => ?_⟩
  · obtain ⟨m1, m2, m3⟩ := mag_R.contract a
    obtain ⟨n1, n2⟩ := widen_radius M r₁0 c₁0 r₂0 c₂0 m1 r0
    have e : ball_widen M a row1 col1 row2 col2 = ⟨a.hi, a.lo, M.fma_ru row1.hi col1.hi (M.fma_ru row2.hi col2.hi
        (M.fma_ru (mag_R a) float64Pow2Neg105 a.rad))⟩ := by rw [ball_widen_def]; rfl
    rw [e]
    dsimp only
    have main : _ → _ := fun h => n2 h
    rw [m3] at main
    refine ⟨⟨⟨rfl, rfl⟩, n1, fun h => ?_⟩, fun X low err => ?_⟩
    · obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, le⟩ := main h
      exact ⟨⟨f1, f2, f3, f4, m2.1 f5, f6⟩, le⟩
    · by_cases h : (M.fma_ru row1.hi col1.hi (M.fma_ru row2.hi col2.hi
        (M.fma_ru (mag_R a) float64Pow2Neg105 a.rad))).IsFin
      · obtain ⟨⟨-, -, -, -, f5, -⟩, le⟩ := main h
        obtain ⟨l1, l2⟩ := low (m2.1 f5)
        exact .of_finite (m2.1 f5) l1 h l2 ((err h).trans le)
      · exact .of_not_isFin X n1 h
  · obtain ⟨m1, m2, -⟩ := mag_C.contract M a
    obtain ⟨n1, n2⟩ := widen_radius M r₁0 c₁0 r₂0 c₂0 m1 r0
    have e : ball_widen M a row1 col1 row2 col2 = ⟨a.hi, a.lo, a.ihi, a.ilo, M.fma_ru row1.hi col1.hi
        (M.fma_ru row2.hi col2.hi (M.fma_ru (mag_C M a) float64Pow2Neg105 a.rad))⟩ := by rw [ball_widen_def]; rfl
    rw [e]
    dsimp only
    have main : (M.fma_ru row1.hi col1.hi (M.fma_ru row2.hi col2.hi
        (M.fma_ru (mag_C M a) float64Pow2Neg105 a.rad))).IsFin →
        (row1.hi.IsFin ∧ col1.hi.IsFin ∧ row2.hi.IsFin ∧ col2.hi.IsFin ∧ a.hi.IsFin ∧ a.ihi.IsFin ∧ a.rad.IsFin) ∧
        row1.hi.val * col1.hi.val + row2.hi.val * col2.hi.val + 2 ^ (-105 : ℤ) * (|a.hi.val| + |a.ihi.val|) +
          a.rad.val ≤ (M.fma_ru row1.hi col1.hi (M.fma_ru row2.hi col2.hi
            (M.fma_ru (mag_C M a) float64Pow2Neg105 a.rad))).val := fun h => by
      obtain ⟨⟨f1, f2, f3, f4, f5, f6⟩, le⟩ := n2 h
      obtain ⟨g1, g2, g3, -⟩ := m2 f5
      have := mul_le_mul_of_nonneg_left g3 (show (0 : ℝ) ≤ 2 ^ (-105 : ℤ) by positivity)
      exact ⟨⟨f1, f2, f3, f4, g1, g2, f6⟩, by linarith⟩
    refine ⟨⟨⟨rfl, rfl, rfl, rfl⟩, n1, main⟩, fun X low low' err => ?_⟩
    by_cases h : (M.fma_ru row1.hi col1.hi (M.fma_ru row2.hi col2.hi
        (M.fma_ru (mag_C M a) float64Pow2Neg105 a.rad))).IsFin
    · obtain ⟨⟨-, -, -, -, f5, f6, -⟩, le⟩ := main h
      exact enclosesC_of_parts (δ := X - ⟨a.hi.val + a.lo.val, a.ihi.val + a.ilo.val⟩) (e₁ := 0) (e₂ := 0) h
        ⟨low, fun _ => f5⟩ ⟨low', fun _ => f6⟩ (fun _ => by simp) (fun _ => by simp) le_rfl le_rfl
        (by simpa using (err h).trans le)
    · exact .of_not_isFin X n1 h

/-- The assumptions of `ball_widen.contract` can hold together: `a = (1, 0, 0)`, the four numbers 0, `X = 1`. -/
example (M : ArithModel) : Encloses (ball_widen M (⟨float64One, float64Zero, float64Zero⟩ : RealBall)
    ⟨float64Zero, float64Zero, float64Zero⟩ ⟨float64Zero, float64Zero, float64Zero⟩
    ⟨float64Zero, float64Zero, float64Zero⟩ ⟨float64Zero, float64Zero, float64Zero⟩) 1 :=
  ((ball_widen.contract M nonNegOrInf_zero nonNegOrInf_zero nonNegOrInf_zero nonNegOrInf_zero).1 _ nonNegOrInf_zero).2 1
    (fun _ => ⟨trivial, by simpa [val_float64Zero, val_float64One] using u_nonneg⟩)
    (fun _ => by simp only [val_float64Zero, val_float64One]; norm_num)

/-! ### Stored balls -/

/-- The memory of the card: a number at every address. Addresses count numbers, not bytes. -/
abbrev Memory := ℤ → Float64Val

/-- The addresses of the arrays of a stored matrix that a kernel reads. Low words and radii may be missing. -/
structure BallArray where
  hi : ℤ
  lo : Option ℤ
  rad : Option ℤ

/-- The addresses of the three arrays that a kernel writes. -/
structure OutArray where
  hi : ℤ
  lo : ℤ
  rad : ℤ

/-- The same arrays, to be read. -/
def OutArray.toRead (O : OutArray) : BallArray := ⟨O.hi, some O.lo, some O.rad⟩

/-- `p[i]`, or 0 if the array is missing. -/
def readOr0 (m : Memory) (p : Option ℤ) (i : ℤ) : Float64Val := p.elim float64Zero fun p => m (p + i)

/-- `load_rball`, lines 228-235. -/
noncomputable irreducible_def load_rball (m : Memory) (A : BallArray) (i : ℤ) : RealBall :=
  ⟨m (A.hi + i), readOr0 m A.lo i, readOr0 m A.rad i⟩

/-- `load_cball`, lines 237-251. -/
noncomputable irreducible_def load_cball (m : Memory) (A : BallArray) (i : ℤ) : ComplexBall :=
  { hi := m (A.hi + 2 * i)
    ihi := m (A.hi + (2 * i + 1))
    lo := readOr0 m A.lo (2 * i)
    ilo := readOr0 m A.lo (2 * i + 1)
    rad := readOr0 m A.rad i }

/-- `load_as_complex`, lines 253-256. -/
noncomputable irreducible_def load_as_complex (cplx : Bool) (m : Memory) (A : BallArray) (i : ℤ) : ComplexBall :=
  if cplx then load_cball m A i else ball_to_complex_R (load_rball m A i)

/-- Exact: the numbers at place `i` of the arrays; a missing low word or radius is 0. -/
theorem load_rball.contract (m : Memory) (A : BallArray) (i : ℤ) :
    (load_rball m A i).hi = m (A.hi + i) ∧
    (∀ p, A.lo = some p → (load_rball m A i).lo = m (p + i)) ∧ (A.lo = none → (load_rball m A i).lo = float64Zero) ∧
    (∀ p, A.rad = some p → (load_rball m A i).rad = m (p + i)) ∧
    (A.rad = none → (load_rball m A i).rad = float64Zero) := by
  rw [load_rball_def]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [readOr0]

/-- Exact: the words at places `2 i` and `2 i + 1`, the radius at place `i`; missing low words and radii are 0. -/
theorem load_cball.contract (m : Memory) (A : BallArray) (i : ℤ) :
    ((load_cball m A i).hi = m (A.hi + 2 * i) ∧ (load_cball m A i).ihi = m (A.hi + (2 * i + 1))) ∧
    (∀ p, A.lo = some p → (load_cball m A i).lo = m (p + 2 * i) ∧ (load_cball m A i).ilo = m (p + (2 * i + 1))) ∧
    (A.lo = none → (load_cball m A i).lo = float64Zero ∧ (load_cball m A i).ilo = float64Zero) ∧
    (∀ p, A.rad = some p → (load_cball m A i).rad = m (p + i)) ∧
    (A.rad = none → (load_cball m A i).rad = float64Zero) := by
  rw [load_cball_def]
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [readOr0]

/-- The stored matrix `A`, real or complex, holds at place `i` a ball that encloses `z` (a real `z` for a real matrix). -/
def Stored (cplx : Bool) (m : Memory) (A : BallArray) (i : ℤ) (z : ℂ) : Prop :=
  if cplx then EnclosesC (load_cball m A i) z else Encloses (load_rball m A i) z.re ∧ z.im = 0

/-- Exact: the complex ball at place `i`, or the real ball at place `i` as a complex ball; it encloses what the stored
ball encloses. -/
theorem load_as_complex.contract (cplx : Bool) (m : Memory) (A : BallArray) (i : ℤ) :
    load_as_complex cplx m A i = (if cplx then load_cball m A i else ball_to_complex_R (load_rball m A i)) ∧
    ∀ z, Stored cplx m A i z → EnclosesC (load_as_complex cplx m A i) z := by
  rw [load_as_complex_def]
  refine ⟨rfl, fun z h => ?_⟩
  cases cplx with
  | true => exact h
  | false =>
    have := (ball_to_complex_R.contract (load_rball m A i)).2 _ h.1
    rwa [show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp) (by simp [h.2])] at this

/-- The addresses of the numbers of the ball at place `i`. -/
def BallArray.addresses (cplx : Bool) (A : BallArray) (i : ℤ) : Set ℤ :=
  if cplx then {a | a = A.hi + 2 * i ∨ a = A.hi + (2 * i + 1) ∨
    (∃ p, A.lo = some p ∧ (a = p + 2 * i ∨ a = p + (2 * i + 1))) ∨ ∃ p, A.rad = some p ∧ a = p + i}
  else {a | a = A.hi + i ∨ (∃ p, A.lo = some p ∧ a = p + i) ∨ ∃ p, A.rad = some p ∧ a = p + i}

private lemma readOr0_congr {m m' : Memory} {p : Option ℤ} {i : ℤ} (h : ∀ q, p = some q → m (q + i) = m' (q + i)) :
    readOr0 m p i = readOr0 m' p i := by
  cases p with
  | none => rfl
  | some q => exact h q rfl

/-- A load depends only on the numbers at the addresses of the ball. -/
lemma load_congr {cplx : Bool} {m m' : Memory} {A : BallArray} {i : ℤ} (h : ∀ a ∈ A.addresses cplx i, m a = m' a) :
    load_as_complex cplx m A i = load_as_complex cplx m' A i := by
  rw [load_as_complex_def, load_as_complex_def]
  cases cplx with
  | true =>
    simp only [BallArray.addresses, if_true, Set.mem_ofPred_eq] at h ⊢
    rw [load_cball_def, load_cball_def, h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl)),
      readOr0_congr fun q hq => h _ (Or.inr (Or.inr (Or.inl ⟨q, hq, Or.inl rfl⟩))),
      readOr0_congr fun q hq => h _ (Or.inr (Or.inr (Or.inl ⟨q, hq, Or.inr rfl⟩))),
      readOr0_congr fun q hq => h _ (Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩)))]
  | false =>
    simp only [BallArray.addresses, Bool.false_eq_true, if_false, Set.mem_ofPred_eq] at h ⊢
    rw [load_rball_def, load_rball_def, h _ (Or.inl rfl), readOr0_congr fun q hq => h _ (Or.inr (Or.inl ⟨q, hq, rfl⟩)),
      readOr0_congr fun q hq => h _ (Or.inr (Or.inr ⟨q, hq, rfl⟩))]

/-- What a thread writes: a list of addresses with the new numbers. -/
abbrev Writes := List (ℤ × Float64Val)

/-- `store_ball` of a real ball, lines 258-263. -/
noncomputable irreducible_def store_ball_R (O : OutArray) (i : ℤ) (b : RealBall) : Writes :=
  [(O.hi + i, b.hi), (O.lo + i, b.lo), (O.rad + i, b.rad)]

/-- `store_ball` of a complex ball, lines 265-272. -/
noncomputable irreducible_def store_ball_C (O : OutArray) (i : ℤ) (b : ComplexBall) : Writes :=
  [(O.hi + 2 * i, b.hi), (O.hi + (2 * i + 1), b.ihi), (O.lo + 2 * i, b.lo), (O.lo + (2 * i + 1), b.ilo),
    (O.rad + i, b.rad)]

/-- Exact: three numbers are written, at place `i` of the three arrays, and nothing else. A memory that holds them holds
`b` at place `i`. -/
theorem store_ball_R.contract (O : OutArray) (i : ℤ) (b : RealBall) :
    store_ball_R O i b = [(O.hi + i, b.hi), (O.lo + i, b.lo), (O.rad + i, b.rad)] ∧
    ∀ m : Memory, (∀ w ∈ store_ball_R O i b, m w.1 = w.2) → load_rball m O.toRead i = b := by
  rw [store_ball_R_def]
  refine ⟨rfl, fun m h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rw [load_rball_def]
  simp only [OutArray.toRead, readOr0, Option.elim_some, h]

/-- Exact: five numbers are written, at places `2 i` and `2 i + 1` of two arrays and at place `i` of the third, and
nothing else. A memory that holds them holds `b` at place `i`. -/
theorem store_ball_C.contract (O : OutArray) (i : ℤ) (b : ComplexBall) :
    store_ball_C O i b = [(O.hi + 2 * i, b.hi), (O.hi + (2 * i + 1), b.ihi), (O.lo + 2 * i, b.lo),
      (O.lo + (2 * i + 1), b.ilo), (O.rad + i, b.rad)] ∧
    ∀ m : Memory, (∀ w ∈ store_ball_C O i b, m w.1 = w.2) → load_cball m O.toRead i = b := by
  rw [store_ball_C_def]
  refine ⟨rfl, fun m h => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rw [load_cball_def]
  simp only [OutArray.toRead, readOr0, Option.elim_some, h]

/-- The place `i` of an output holds a ball that encloses `z`, and if its radius is finite, its words are normal. -/
def StoredNormal (cplx : Bool) (m : Memory) (O : OutArray) (i : ℤ) (z : ℂ) : Prop :=
  Stored cplx m O.toRead i z ∧ let b := load_as_complex cplx m O.toRead i
    b.rad.IsFin → Normal b.hi b.lo ∧ Normal b.ihi b.ilo

/-- The store at the end of a kernel, for a real output (the real part of `b`) and for a complex one. -/
noncomputable def storeAs (cplx : Bool) (O : OutArray) (i : ℤ) (b : ComplexBall) : Writes :=
  if cplx then store_ball_C O i b else store_ball_R O i ⟨b.hi, b.lo, b.rad⟩

private lemma storeAs_addresses {cplx : Bool} {O : OutArray} {i : ℤ} {b : ComplexBall} {w : ℤ × Float64Val}
    (h : w ∈ storeAs cplx O i b) : w.1 ∈ O.toRead.addresses cplx i := by
  cases cplx with
  | true =>
    simp only [storeAs, if_true, (store_ball_C.contract O i b).1, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [BallArray.addresses, OutArray.toRead, if_true, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  | false =>
    simp only [storeAs, Bool.false_eq_true, if_false, (store_ball_R.contract O i _).1, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [BallArray.addresses, OutArray.toRead, Bool.false_eq_true, if_false, Set.mem_ofPred_eq, Option.some.injEq,
      exists_eq_left']
    rcases h with rfl | rfl | rfl <;> simp

lemma storedNormal_of_writes {cplx : Bool} {O : OutArray} {i : ℤ} {b : ComplexBall} {m : Memory} {z : ℂ}
    (h : ∀ w ∈ storeAs cplx O i b, m w.1 = w.2) (enc : EnclosesC b z) (im : cplx = false → z.im = 0)
    (n : b.rad.IsFin → Normal b.hi b.lo ∧ Normal b.ihi b.ilo) : StoredNormal cplx m O i z := by
  unfold StoredNormal Stored
  rw [load_as_complex_def]
  cases cplx with
  | true =>
    simp only [storeAs, if_true] at h ⊢
    rw [(store_ball_C.contract O i b).2 m h]
    exact ⟨enc, n⟩
  | false =>
    simp only [storeAs, Bool.false_eq_true, if_false] at h ⊢
    rw [(store_ball_R.contract O i _).2 m h]
    have e := (ball_re_C.contract b).2 z enc
    rw [(ball_re_C.contract b).1] at e
    refine ⟨⟨e, im rfl⟩, ?_⟩
    rw [(ball_to_complex_R.contract _).1]
    exact fun f => ⟨(n f).1, normal_zero⟩

/-- The radius that is read after the store is the stored one. -/
lemma rad_of_writes {cplx : Bool} {O : OutArray} {i : ℤ} {b : ComplexBall} {m : Memory}
    (h : ∀ w ∈ storeAs cplx O i b, m w.1 = w.2) : (load_as_complex cplx m O.toRead i).rad = b.rad := by
  rw [load_as_complex_def]
  cases cplx with
  | true =>
    simp only [storeAs, if_true] at h ⊢
    rw [(store_ball_C.contract O i b).2 m h]
  | false =>
    simp only [storeAs, Bool.false_eq_true, if_false] at h ⊢
    rw [(store_ball_R.contract O i _).2 m h, (ball_to_complex_R.contract _).1]

/-! ### Threads -/

/-- The start of a kernel with threads `ι`. A thread first reads numbers and then writes; `thread t m` are the writes of
thread `t` if it finds the numbers `m`. The order of the threads is not fixed: at each address a thread finds the old
number or one that another thread wrote. At the end an address holds one of the numbers written there, or the old number
if there is none. -/
def run {ι : Type} (thread : ι → Memory → Writes) (before : Memory) : Prog Memory := Prog.any fun after =>
  ∃ found : ι → Memory,
    (∀ t a, found t a = before a ∨ ∃ s, s ≠ t ∧ (a, found t a) ∈ thread s (found s)) ∧
    ∀ a, (∃ t, (a, after a) ∈ thread t (found t)) ∨ (after a = before a ∧ ∀ t v, (a, v) ∉ thread t (found t))

/-- There is always a result: all threads read before any thread writes. -/
theorem exists_run {ι : Type} (thread : ι → Memory → Writes) (before : Memory) : ∃ after, after ∈ run thread before := by
  classical
  refine ⟨fun a => if h : ∃ v, ∃ t, (a, v) ∈ thread t before then h.choose else before a, fun _ => before,
    fun _ _ => Or.inl rfl, fun a => ?_⟩
  dsimp only
  split_ifs with h
  · exact Or.inl h.choose_spec
  · exact Or.inr ⟨rfl, fun t v hv => h ⟨v, t, hv⟩⟩

/-- `n` numbers from `p` on and `k` numbers from `q` on do not overlap. -/
def ApartRange (p n q k : ℤ) : Prop := p + n ≤ q ∨ q + k ≤ p

/-- The three arrays of an output with `N` places do not overlap. -/
def OutArray.Apart (cplx : Bool) (O : OutArray) (N : ℤ) : Prop :=
  let words := if cplx then 2 * N else N
  ApartRange O.hi words O.lo words ∧ ApartRange O.hi words O.rad N ∧ ApartRange O.lo words O.rad N

/-- The address `a` belongs to no place of an output with `N` places. -/
def OutArray.Avoids (cplx : Bool) (O : OutArray) (N a : ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < N → a ∉ O.toRead.addresses cplx i

/-- Different places have no address in common. -/
lemma address_place {cplx : Bool} {O : OutArray} {N i j a : ℤ} (apart : O.Apart cplx N) (hi : 0 ≤ i) (hi' : i < N)
    (hj : 0 ≤ j) (hj' : j < N) (ai : a ∈ O.toRead.addresses cplx i) (aj : a ∈ O.toRead.addresses cplx j) : i = j := by
  cases cplx with
  | true =>
    simp only [OutArray.Apart, ApartRange, BallArray.addresses, OutArray.toRead, if_true, Set.mem_ofPred_eq,
      Option.some.injEq, exists_eq_left'] at *
    omega
  | false =>
    simp only [OutArray.Apart, ApartRange, BallArray.addresses, OutArray.toRead, Bool.false_eq_true, if_false,
      Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left'] at *
    omega

/-- One store writes one number at each address. -/
private lemma storeAs_once {cplx : Bool} {O : OutArray} {N i : ℤ} {b : ComplexBall} (apart : O.Apart cplx N) (hi : 0 ≤ i)
    (hi' : i < N) {a : ℤ} {v v' : Float64Val} (h : (a, v) ∈ storeAs cplx O i b) (h' : (a, v') ∈ storeAs cplx O i b) :
    v = v' := by
  cases cplx with
  | true =>
    simp only [OutArray.Apart, ApartRange, if_true] at apart
    simp only [storeAs, if_true, (store_ball_C.contract O i b).1, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h h'
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> first | rfl | (exfalso; omega)
  | false =>
    simp only [OutArray.Apart, ApartRange, Bool.false_eq_true, if_false] at apart
    simp only [storeAs, Bool.false_eq_true, if_false, (store_ball_R.contract O i _).1, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at h h'
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> first | rfl | (exfalso; omega)

/-- Threads that do not disturb each other. Each thread `t` stores balls at places that belong to it alone (`place t`),
at most one ball at each place, and its results do not depend on numbers at the places of other threads. Then at the end
all balls stand at their places, as if each thread had run alone, and every other address is unchanged. -/
theorem run_separate {ι : Type} {cplx : Bool} {O : OutArray} {N : ℤ} (apart : O.Apart cplx N)
    {thread : ι → Memory → Writes} {items : ι → Memory → List (ℤ × ComplexBall)} {before after : Memory}
    (writes : ∀ t m, thread t m = (items t m).flatMap fun x => storeAs cplx O x.1 x.2)
    {place : ι → Set ℤ} (own : ∀ t m, ∀ x ∈ items t m, x.1 ∈ place t ∧ 0 ≤ x.1 ∧ x.1 < N)
    (different : ∀ s t i, i ∈ place s → i ∈ place t → s = t)
    (once : ∀ t, ∀ x ∈ items t before, ∀ y ∈ items t before, x.1 = y.1 → x = y)
    (reads : ∀ t m, (∀ a, (∀ s, s ≠ t → ∀ i ∈ place s, 0 ≤ i → i < N → a ∉ O.toRead.addresses cplx i) →
      m a = before a) → items t m = items t before)
    (result : after ∈ run thread before) :
    (∀ t, ∀ x ∈ items t before, ∀ w ∈ storeAs cplx O x.1 x.2, after w.1 = w.2) ∧
    (∀ a, (∀ t, ∀ x ∈ items t before, a ∉ O.toRead.addresses cplx x.1) → after a = before a) := by
  obtain ⟨found, h1, h2⟩ := result
  have same : ∀ t, items t (found t) = items t before := fun t => reads t _ fun a ha => by
    rcases h1 t a with h | ⟨s, hs, h⟩
    · exact h
    · rw [writes, List.mem_flatMap] at h
      obtain ⟨x, hx, hw⟩ := h
      obtain ⟨o1, o2, o3⟩ := own s _ x hx
      exact absurd (storeAs_addresses hw) (ha s hs _ o1 o2 o3)
  have thr : ∀ t, thread t (found t) = (items t before).flatMap fun x => storeAs cplx O x.1 x.2 := fun t => by
    rw [writes, same]
  simp only [thr, List.mem_flatMap] at h2
  refine ⟨fun t x hx w hw => ?_, fun a ha => ?_⟩
  · rcases h2 w.1 with ⟨s, y, hy, hv⟩ | ⟨-, h⟩
    · obtain ⟨o1, o2, o3⟩ := own t _ x hx
      obtain ⟨q1, q2, q3⟩ := own s _ y hy
      have e := address_place apart o2 o3 q2 q3 (storeAs_addresses hw)
        (storeAs_addresses (w := (w.1, after w.1)) hv)
      obtain rfl := different t s x.1 o1 (e ▸ q1)
      obtain rfl := once t x hx y hy e
      exact storeAs_once apart o2 o3 hv hw
    · exact absurd ⟨x, hx, hw⟩ (h t w.2)
  · rcases h2 a with ⟨t, x, hx, hv⟩ | ⟨h, -⟩
    · exact absurd (storeAs_addresses hv) (ha t x hx)
    · exact h

/-! ### Long sums: the parts of the proof that all kernels share -/

/-- A loop that adds upwards: the result bounds the exact sum of what each step adds, and if it is finite, then so is
all that entered. -/
lemma fold_lower {α : Type} (f : Float64Val → α → Float64Val) (g : α → ℝ) (good : α → Prop) :
    ∀ (l : List α) (s : Float64Val), NonNegOrInf s →
      (∀ k ∈ l, ∀ s, NonNegOrInf s → NonNegOrInf (f s k) ∧ ((f s k).IsFin → s.IsFin ∧ good k ∧
        s.val + g k ≤ (f s k).val)) →
      NonNegOrInf (l.foldl f s) ∧ ((l.foldl f s).IsFin → s.IsFin ∧ (∀ k ∈ l, good k) ∧
        s.val + (l.map g).sum ≤ (l.foldl f s).val)
  | [], s, h0, _ => ⟨h0, fun h => ⟨h, by simp, by simp⟩⟩
  | k :: l, s, h0, hs => by
    obtain ⟨a1, a2⟩ := hs k List.mem_cons_self s h0
    obtain ⟨b1, b2⟩ := fold_lower f g good l (f s k) a1 fun j hj => hs j (List.mem_cons_of_mem _ hj)
    refine ⟨b1, fun h => ?_⟩
    obtain ⟨c1, c2, c3⟩ := b2 h
    obtain ⟨d1, d2, d3⟩ := a2 c1
    refine ⟨d1, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact d2
      · exact c2 j hj
    · rw [List.map_cons, List.sum_cons, List.foldl_cons]; linarith

lemma fold_lower_zero {α : Type} {f : Float64Val → α → Float64Val} {g : α → ℝ} {good : α → Prop} {l : List α}
    (step : ∀ k ∈ l, ∀ s, NonNegOrInf s → NonNegOrInf (f s k) ∧ ((f s k).IsFin → s.IsFin ∧ good k ∧
        s.val + g k ≤ (f s k).val)) :
    NonNegOrInf (l.foldl f float64Zero) ∧ ((l.foldl f float64Zero).IsFin → (∀ k ∈ l, good k) ∧
        (l.map g).sum ≤ (l.foldl f float64Zero).val) := by
  obtain ⟨h1, h2⟩ := fold_lower f g good l float64Zero nonNegOrInf_zero step
  refine ⟨h1, fun h => ⟨(h2 h).2.1, ?_⟩⟩
  have := (h2 h).2.2
  rwa [val_float64Zero, zero_add] at this

private lemma norm_sum_le {α : Type} (l : List α) (f : α → ℂ) (g : α → ℝ) (h : ∀ k ∈ l, ‖f k‖ ≤ g k) :
    ‖(l.map f).sum‖ ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h k List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj)))

private lemma sum_range_eq {β : Type} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma sum_flatMap_map {α β γ : Type} [AddCommMonoid γ] (l : List α) (f : α → List β) (g : β → γ) :
    ((l.flatMap f).map g).sum = (l.map fun k => ((f k).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons k l ih => simp [List.flatMap_cons, ih]

private lemma sum_filter_eq {α γ : Type} [AddCommMonoid γ] (l : List α) (p : α → Bool) (g : α → γ)
    (h : ∀ k ∈ l, p k = false → g k = 0) : ((l.filter p).map g).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have ih := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases hp : p k with
    | true => simp [hp, ih]
    | false => simp [hp, ih, h k List.mem_cons_self hp]

private lemma sum_re (l : List ℕ) (f : ℕ → ℂ) : (l.map f).sum.re = (l.map fun k => (f k).re).sum := by
  induction l with
  | nil => simp
  | cons k l ih => simp [ih]

private lemma sum_im (l : List ℕ) (f : ℕ → ℂ) : (l.map f).sum.im = (l.map fun k => (f k).im).sum := by
  induction l with
  | nil => simp
  | cons k l ih => simp [ih]

/-- The ball that a kernel forms at the end from two running pairs and a radius. -/
noncomputable def finish (M : ArithModel) (re im : Float64Val × Float64Val) (r : Float64Val) : ComplexBall :=
  ⟨(sum_exact M re.1 re.2).1, (sum_exact M re.1 re.2).2, (sum_exact M im.1 im.2).1, (sum_exact M im.1 im.2).2, r⟩

private lemma steps_le_two {n : ℕ} (hn : n ≤ 4095) : (1 + u) ^ (n + 2) ≤ 2 := KitFloat.one_add_u_pow_le_two (by omega)

/-- Two loops of `pair_fma_unnormalised`, for the real and the imaginary part, with at most `n` steps each, then one
`sum_exact` for each. `S` and `P` bound the sums of size and spill of all terms. If the exact number `z` is at most `d`
away from the exact value of the terms, and the radius is at least `d` and the rounding error, then the ball encloses
`z`, and its words are normal. -/
lemma finish_encloses (M : ArithModel) {re im : List Term} {n : ℕ} {r : Float64Val} {z : ℂ} {S P d : ℝ}
    (steps : n ≤ 4095) (re_steps : re.length ≤ n) (im_steps : im.length ≤ n) (re_low : ∀ t ∈ re, t.Low)
    (im_low : ∀ t ∈ im, t.Low) (size : (re.map Term.size).sum + (im.map Term.size).sum ≤ S)
    (spill : (re.map Term.spill).sum + (im.map Term.spill).sum ≤ P)
    (dist : ‖z - ⟨(re.map Term.value).sum, (im.map Term.value).sum⟩‖ ≤ d) (fr : r.IsFin)
    (radius : d + (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 * S + 8200 * u * P + 2 ^ (-1059 : ℤ) ≤ r.val) :
    let b := finish M (pair_fma_loop M re) (pair_fma_loop M im) r
    EnclosesC b z ∧ Normal b.hi b.lo ∧ Normal b.ihi b.ilo := by
  have u0 := u_nonneg
  have sum0 : ∀ (l : List Term), 0 ≤ (l.map Term.size).sum ∧ 0 ≤ (l.map Term.spill).sum := fun l =>
    ⟨List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨t, -, rfl⟩; exact t.size_nonneg),
      List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨t, -, rfl⟩; exact t.spill_nonneg)⟩
  set e : List Term → ℝ := fun l => (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 * (l.map Term.size).sum +
    8200 * u * (l.map Term.spill).sum + 2 ^ (-1060 : ℤ) with he
  have X0 := loopFactor_nonneg n
  have p0 : 0 ≤ (1 + u) ^ (n + 2) := by positivity
  have e0 : ∀ l, 0 ≤ e l := fun l => by have := sum0 l; have := this.1; have := (sum0 l).2; simp only [he]; positivity
  have part : ∀ l : List Term, l.length ≤ n → (∀ t ∈ l, t.Low) →
      let s := sum_exact M (pair_fma_loop M l).1 (pair_fma_loop M l).2
      Normal s.1 s.2 ∧ (s.1.IsFin → |s.1.val + s.2.val - (l.map Term.value).sum| ≤ e l) := by
    intro l hl low s
    obtain ⟨c1, c2, -⟩ := pair_fma_unnormalised.contract M (h := s.1) (l := s.2) (hl.trans steps) low rfl
    refine ⟨⟨fun h => ⟨(c1 h).2.1, (c1 h).2.2.1⟩, c2⟩, fun h => (c1 h).2.2.2.trans ?_⟩
    have a1 : (1 + u) ^ (l.length + 2) ≤ (1 + u) ^ (n + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    have a2 := loopFactor_mono hl
    have a3 := steps_le_two steps
    have a4 : ((l.length : ℝ) + 5) ≤ 4100 := by
      have : (l.length : ℝ) ≤ 4095 := by exact_mod_cast hl.trans steps
      linarith
    obtain ⟨s1, s2⟩ := sum0 l
    have b1 : (1 + u) ^ (l.length + 2) * (loopFactor l.length * u ^ 2 * (l.map Term.size).sum) ≤
        (1 + u) ^ (n + 2) * (loopFactor n * u ^ 2 * (l.map Term.size).sum) :=
      mul_le_mul a1 (by gcongr) (by have := loopFactor_nonneg l.length; positivity) p0
    have b2 : (1 + u) ^ (l.length + 2) * ((l.length + 5) * u * (l.map Term.spill).sum) ≤
        2 * (4100 * u * (l.map Term.spill).sum) :=
      mul_le_mul (a1.trans a3) (by gcongr) (by positivity) (by norm_num)
    simp only [he]
    linarith
  obtain ⟨n1, h1⟩ := part re re_steps re_low
  obtain ⟨n2, h2⟩ := part im im_steps im_low
  refine ⟨enclosesC_of_parts (δ := z - ⟨(re.map Term.value).sum, (im.map Term.value).sum⟩) (e₁ := e re) (e₂ := e im)
    fr n1 n2 (fun h => ?_) (fun h => ?_) (e0 _) (e0 _) ?_, n1, n2⟩
  · have := h1 h
    rw [abs_sub_comm] at this
    rw [Complex.sub_re]
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    simp only [finish]; ring
  · have := h2 h
    rw [abs_sub_comm] at this
    rw [Complex.sub_im]
    refine le_trans (le_of_eq (congrArg _ ?_)) this
    simp only [finish]; ring
  · refine le_trans ?_ radius
    have b1 := mul_le_mul_of_nonneg_left size (show 0 ≤ (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 by positivity)
    have b2 := mul_le_mul_of_nonneg_left spill (show 0 ≤ 8200 * u by positivity)
    have b3 : (2 : ℝ) ^ (-1059 : ℤ) = 2 ^ (-1060 : ℤ) + 2 ^ (-1060 : ℤ) := by
      rw [← two_mul, ← zpow_one_add₀ two_ne_zero]; norm_num
    simp only [he]
    rw [b3]
    linarith

/-- If all words are finite and all products of high words are 0, the kernel ends with zeros. -/
lemma finish_zero (M : ArithModel) {re im : List Term} (re_low : ∀ t ∈ re, t.Low) (im_low : ∀ t ∈ im, t.Low)
    (re_fin : ∀ t ∈ re, t.Fin) (im_fin : ∀ t ∈ im, t.Fin) (re_zero : ∀ t ∈ re, t.ah.val * t.bh.val = 0)
    (im_zero : ∀ t ∈ im, t.ah.val * t.bh.val = 0) :
    let b := finish M (pair_fma_loop M re) (pair_fma_loop M im) float64Zero
    EnclosesC b 0 ∧ Normal b.hi b.lo ∧ Normal b.ihi b.ilo := by
  rw [pair_fma_loop_zero M re_fin re_low re_zero, pair_fma_loop_zero M im_fin im_low im_zero]
  simp only [finish, sum_exact_zero]
  refine ⟨enclosesC_of_parts (δ := 0) (e₁ := 0) (e₂ := 0) isFin_float64Zero normal_zero normal_zero ?_ ?_ le_rfl le_rfl ?_,
    normal_zero, normal_zero⟩ <;> simp [val_float64Zero]

/-! ### Band matrix times coefficients -/

/-- The end of a sum, lines 318-333 and 374-388: one `sum_exact` for each part, then the store. -/
noncomputable def store_sums (M : ArithModel) (cplx : Bool) (O : OutArray) (at_ : ℤ) (re im : Float64Val × Float64Val)
    (r : Float64Val) : Writes :=
  if cplx then
    let (hi, lo) := sum_exact M re.1 re.2
    let (ihi, ilo) := sum_exact M im.1 im.2
    store_ball_C O at_ ⟨hi, lo, ihi, ilo, r⟩
  else
    let (hi, lo) := sum_exact M re.1 re.2
    store_ball_R O at_ ⟨hi, lo, r⟩

private lemma store_sums_eq (M : ArithModel) {cplx : Bool} (O : OutArray) (i : ℤ) (re : Float64Val × Float64Val)
    {im im' : Float64Val × Float64Val} (r : Float64Val) (h : cplx = true → im' = im) :
    store_sums M cplx O i re im r = storeAs cplx O i (finish M re im' r) := by
  cases cplx with
  | true => rw [h rfl]; rfl
  | false => rfl

/-- The arguments of `band_kernel`. The sizes `ntab`, `klen` and `cplx` are fixed when the kernel is compiled. `coeff` are
the arrays of the coefficients, `out` those of the result. The list `first` stands outside the memory of numbers. -/
structure BandCall where
  ntab : ℕ
  klen : ℕ
  cplx : Bool
  tab_h : ℤ
  tab_l : ℤ
  first : ℕ → ℤ
  ncol : ℕ
  n_cols : ℕ
  rows_fast : Bool
  coeff : BallArray
  sk : ℤ
  sj : ℤ
  c_rel : Float64Val
  c_rad : Float64Val
  eta : Float64Val
  out : OutArray

namespace BandCall
variable (B : BandCall)

/-- The place of the entry of table `t`, node `i`, column `k`, line 309. -/
def tablePlace (t i k : ℕ) : ℤ := (((t * B.klen + k) * B.ncol + i : ℕ) : ℤ)
/-- The place of the coefficient `k` of node `i` in column `j`, line 304. -/
def coeffPlace (i k j : ℕ) : ℤ := (B.first i + k) * B.sk + j * B.sj
/-- The number of places of the output. -/
def outSize : ℤ := ((B.ntab * (B.ncol * B.n_cols) : ℕ) : ℤ)
/-- The number of the thread that computes node `i` and column `j`. -/
def threadOf (i j : ℕ) : ℕ := if B.rows_fast then j * B.ncol + i else i * B.n_cols + j

end BandCall

/-- The running sums of one thread of `band_kernel`, for all tables. -/
structure BandSums (ntab : ℕ) where
  re : Fin ntab → Float64Val × Float64Val
  im : Fin ntab → Float64Val × Float64Val
  mags : Fin ntab → Float64Val
  rads : Fin ntab → Float64Val
  size : Float64Val

/-- The loop body for one `k`, lines 303-316. Step `t` of the inner loop changes only the sums of table `t`. -/
noncomputable def band_step (M : ArithModel) (B : BandCall) (i j : ℕ) (m : Memory) (s : BandSums B.ntab) (k : ℕ) :
    BandSums B.ntab :=
  let c := load_as_complex B.cplx m B.coeff (B.coeffPlace i k j)
  let mc := mag_C M c
  let size := M.add_ru s.size (M.add_ru mc c.rad)
  let th := fun t : Fin B.ntab => m (B.tab_h + B.tablePlace t i k)
  let tl := fun t : Fin B.ntab => m (B.tab_l + B.tablePlace t i k)
  { re := fun t => pair_fma_unnormalised M (s.re t).1 (s.re t).2 (th t) (tl t) c.hi c.lo
    im := fun t => if B.cplx then pair_fma_unnormalised M (s.im t).1 (s.im t).2 (th t) (tl t) c.ihi c.ilo else s.im t
    mags := fun t => M.fma_ru (th t).abs mc (s.mags t)
    rads := fun t => M.fma_ru (th t).abs c.rad (s.rads t)
    size := size }

/-- One thread of `band_kernel`, lines 285-333; `tq` is its number. -/
noncomputable def band_thread (M : ArithModel) (B : BandCall) (tq : ℕ) (m : Memory) : Writes :=
  if B.ncol * B.n_cols ≤ tq then [] else
  let (i, j) := if B.rows_fast then (tq % B.ncol, tq / B.ncol) else (tq / B.n_cols, tq % B.n_cols)
  let zero := (float64Zero, float64Zero)
  let s := (List.range B.klen).foldl (band_step M B i j m)
    ⟨fun _ => zero, fun _ => zero, fun _ => float64Zero, fun _ => float64Zero, float64Zero⟩
  (List.finRange B.ntab).flatMap fun t =>
    let r := M.fma_ru (s.mags t) B.c_rel (M.fma_ru (s.rads t) B.c_rad (M.fma_ru s.size B.eta float64Pow2Neg1000))
    store_sums M B.cplx B.out ((t * B.ncol * B.n_cols + tq : ℕ) : ℤ) (s.re t) (s.im t) r

/-- `band_kernel`, lines 281-334, started with `blocks` blocks of 128 threads. -/
noncomputable irreducible_def band_kernel (M : ArithModel) (B : BandCall) (blocks : ℕ) (before : Memory) : Prog Memory :=
  run (fun t : Fin blocks × Fin 128 => band_thread M B (t.1 * 128 + t.2)) before

theorem exists_band_kernel (M : ArithModel) (B : BandCall) (blocks : ℕ) (before : Memory) :
    ∃ after, after ∈ band_kernel M B blocks before := by rw [band_kernel_def]; exact exists_run _ _

/-- One ball of the output, from the numbers that enter it. -/
noncomputable def bandBall (M : ArithModel) (n : ℕ) (th tl : ℕ → Float64Val) (c : ℕ → ComplexBall)
    (c_rel c_rad eta : Float64Val) : ComplexBall :=
  finish M (pair_fma_loop M ((List.range n).map fun k => ⟨th k, tl k, (c k).hi, (c k).lo⟩))
    (pair_fma_loop M ((List.range n).map fun k => ⟨th k, tl k, (c k).ihi, (c k).ilo⟩))
    (M.fma_ru ((List.range n).foldl (fun s k => M.fma_ru (th k).abs (mag_C M (c k)) s) float64Zero) c_rel
      (M.fma_ru ((List.range n).foldl (fun s k => M.fma_ru (th k).abs (c k).rad s) float64Zero) c_rad
        (M.fma_ru ((List.range n).foldl (fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad)) float64Zero) eta
          float64Pow2Neg1000)))

private lemma bandBall_congr (M : ArithModel) {n : ℕ} {th tl th' tl' : ℕ → Float64Val} {c c' : ℕ → ComplexBall}
    {c_rel c_rad eta : Float64Val} (h : ∀ k < n, th k = th' k ∧ tl k = tl' k ∧ c k = c' k) :
    bandBall M n th tl c c_rel c_rad eta = bandBall M n th' tl' c' c_rel c_rad eta := by
  have g := fun k (hk : k ∈ List.range n) => h k (List.mem_range.1 hk)
  have e1 : (List.range n).foldl (fun s k => M.fma_ru (th k).abs (mag_C M (c k)) s) float64Zero =
      (List.range n).foldl (fun s k => M.fma_ru (th' k).abs (mag_C M (c' k)) s) float64Zero :=
    List.foldl_ext _ _ _ fun s k hk => by rw [(g k hk).1, (g k hk).2.2]
  have e2 : (List.range n).foldl (fun s k => M.fma_ru (th k).abs (c k).rad s) float64Zero =
      (List.range n).foldl (fun s k => M.fma_ru (th' k).abs (c' k).rad s) float64Zero :=
    List.foldl_ext _ _ _ fun s k hk => by rw [(g k hk).1, (g k hk).2.2]
  have e3 : (List.range n).foldl (fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad)) float64Zero =
      (List.range n).foldl (fun s k => M.add_ru s (M.add_ru (mag_C M (c' k)) (c' k).rad)) float64Zero :=
    List.foldl_ext _ _ _ fun s k hk => by rw [(g k hk).2.2]
  unfold bandBall
  rw [e1, e2, e3, List.map_congr_left fun k hk => by rw [(g k hk).1, (g k hk).2.1, (g k hk).2.2],
    List.map_congr_left (f := fun k => (⟨th k, tl k, (c k).ihi, (c k).ilo⟩ : Term)) fun k hk => by
      rw [(g k hk).1, (g k hk).2.1, (g k hk).2.2]]

/-- The ball of table `t`, node `i` and column `j`. -/
noncomputable def BandCall.ball (M : ArithModel) (B : BandCall) (m : Memory) (t i j : ℕ) : ComplexBall :=
  bandBall M B.klen (fun k => m (B.tab_h + B.tablePlace t i k)) (fun k => m (B.tab_l + B.tablePlace t i k))
    (fun k => load_as_complex B.cplx m B.coeff (B.coeffPlace i k j)) B.c_rel B.c_rad B.eta

private lemma band_loop (M : ArithModel) (B : BandCall) (i j : ℕ) (m : Memory) (t : Fin B.ntab) :
    ∀ (ks : List ℕ) (s : BandSums B.ntab), let f := ks.foldl (band_step M B i j m) s
      let c := fun k => load_as_complex B.cplx m B.coeff (B.coeffPlace i k j)
      let th := fun k => m (B.tab_h + B.tablePlace t i k)
      let tl := fun k => m (B.tab_l + B.tablePlace t i k)
      let step := fun (g : Float64Val × Float64Val) (t : Term) => pair_fma_unnormalised M g.1 g.2 t.ah t.al t.bh t.bl
      f.re t = (ks.map fun k => (⟨th k, tl k, (c k).hi, (c k).lo⟩ : Term)).foldl step (s.re t) ∧
      (B.cplx = true → f.im t = (ks.map fun k => (⟨th k, tl k, (c k).ihi, (c k).ilo⟩ : Term)).foldl step (s.im t)) ∧
      f.mags t = ks.foldl (fun s k => M.fma_ru (th k).abs (mag_C M (c k)) s) (s.mags t) ∧
      f.rads t = ks.foldl (fun s k => M.fma_ru (th k).abs (c k).rad s) (s.rads t) ∧
      f.size = ks.foldl (fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad)) s.size
  | [], s => by simp
  | k :: ks, s => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := band_loop M B i j m t ks (band_step M B i j m s k)
    simp only [List.foldl_cons, List.map_cons]
    refine ⟨h1, fun hc => (h2 hc).trans ?_, h3, h4, h5⟩
    simp only [band_step, hc, if_true]

/-- What a thread writes, as balls. -/
noncomputable def bandItems (M : ArithModel) (B : BandCall) (tq : ℕ) (m : Memory) : List (ℤ × ComplexBall) :=
  if B.ncol * B.n_cols ≤ tq then [] else
  (List.finRange B.ntab).map fun t : Fin B.ntab => (((t * B.ncol * B.n_cols + tq : ℕ) : ℤ),
    if B.rows_fast then B.ball M m t (tq % B.ncol) (tq / B.ncol) else B.ball M m t (tq / B.n_cols) (tq % B.n_cols))

private lemma band_thread_eq (M : ArithModel) (B : BandCall) (tq : ℕ) (m : Memory) :
    band_thread M B tq m = (bandItems M B tq m).flatMap fun x => storeAs B.cplx B.out x.1 x.2 := by
  unfold band_thread bandItems
  split_ifs with h h2
  · rfl
  all_goals
    simp only [List.flatMap_map]
    refine List.flatMap_congr fun t _ => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := band_loop M B _ _ m t (List.range B.klen)
      ⟨fun _ => (float64Zero, float64Zero), fun _ => (float64Zero, float64Zero), fun _ => float64Zero,
        fun _ => float64Zero, float64Zero⟩
    rw [h1, h3, h4, h5]
    exact store_sums_eq M _ _ _ _ fun hc => (h2 hc).symm

/-- The heart of `band_kernel`: one ball of the output. -/
theorem bandBall_encloses (M : ArithModel) {n : ℕ} {th tl : ℕ → Float64Val} {c : ℕ → ComplexBall}
    {c_rel c_rad eta : Float64Val} {x : ℕ → ℂ} {T : ℕ → ℝ} {κ η₀ e : ℝ} (steps : n ≤ 4095)
    (κ_range : 0 ≤ κ ∧ κ ≤ 2 ^ (-60 : ℤ)) (η₀_nonneg : 0 ≤ η₀) (e_nonneg : 0 ≤ e)
    (enc : ∀ k < n, EnclosesC (c k) (x k))
    (table : ∀ k < n, (th k).IsFin ∧ (tl k).IsFin ∧ |(tl k).val| ≤ 2 * u * |(th k).val| ∧
      |(tl k).val| ≤ u * |(th k).val| + e ∧ |T k - (th k).val - (tl k).val| ≤ κ * |(th k).val| + η₀)
    (rel : NonNegOrInf c_rel ∧ (c_rel.IsFin →
      (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 + (1 + 2 * u) * κ ≤ c_rel.val))
    (rad : NonNegOrInf c_rad ∧ (c_rad.IsFin → 1 + 4 * u ≤ c_rad.val))
    (abso : NonNegOrInf eta ∧ (eta.IsFin → (1 + 2 * u) * η₀ + e ≤ eta.val)) :
    let b := bandBall M n th tl c c_rel c_rad eta
    EnclosesC b (∑ k ∈ Finset.range n, (T k : ℂ) * x k) ∧ (b.rad.IsFin → Normal b.hi b.lo ∧ Normal b.ihi b.ilo) := by
  intro b
  have u0 := u_nonneg
  have u1 := u_le
  have u2 : u ≤ 1 / 10 ^ 15 := u_le
  have m0 := fun k => (mag_C.contract M (c k)).1
  have r0 : ∀ k ∈ List.range n, NonNegOrInf (c k).rad := fun k hk => (enc k (List.mem_range.1 hk)).1
  have tiny : NonNegOrInf float64Pow2Neg1000 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  obtain ⟨M0, M1⟩ := fold_lower_zero (l := List.range n) (f := fun s k => M.fma_ru (th k).abs (mag_C M (c k)) s)
    (g := fun k => |(th k).val| * (mag_C M (c k)).val) (good := fun k => (mag_C M (c k)).IsFin)
    fun k _ s hs => ⟨nonNegOrInf_fma_ru M (nonNegOrInf_abs _) (m0 k) hs, fun h => by
      obtain ⟨-, f2, f3⟩ := fma_ru_isFin_args M h
      have := le_fma_ru_val M h
      rw [val_abs] at this
      exact ⟨f3, f2, by linarith⟩⟩
  obtain ⟨R0, R1⟩ := fold_lower_zero (l := List.range n) (f := fun s k => M.fma_ru (th k).abs (c k).rad s)
    (g := fun k => |(th k).val| * (c k).rad.val) (good := fun k => (c k).rad.IsFin)
    fun k hk s hs => ⟨nonNegOrInf_fma_ru M (nonNegOrInf_abs _) (r0 k hk) hs, fun h => by
      obtain ⟨-, f2, f3⟩ := fma_ru_isFin_args M h
      have := le_fma_ru_val M h
      rw [val_abs] at this
      exact ⟨f3, f2, by linarith⟩⟩
  obtain ⟨N0, N1⟩ := fold_lower_zero (l := List.range n)
    (f := fun s k => M.add_ru s (M.add_ru (mag_C M (c k)) (c k).rad))
    (g := fun k => (mag_C M (c k)).val + (c k).rad.val) (good := fun _ => True)
    fun k hk s hs => ⟨nonNegOrInf_add_ru M hs (nonNegOrInf_add_ru M (m0 k) (r0 k hk)), fun h => by
      obtain ⟨f2, f3⟩ := add_ru_isFin_args M h
      have := le_add_ru_val M h
      have := le_add_ru_val M f3
      exact ⟨f2, trivial, by linarith⟩⟩
  have hb : NonNegOrInf b.rad :=
    nonNegOrInf_fma_ru M M0 rel.1 (nonNegOrInf_fma_ru M R0 rad.1 (nonNegOrInf_fma_ru M N0 abso.1 tiny))
  by_cases fr : b.rad.IsFin
  swap
  · exact ⟨.of_not_isFin _ hb fr, fun h => absurd h fr⟩
  obtain ⟨F1, F2, F3⟩ := fma_ru_isFin_args M fr
  have L1 := le_fma_ru_val M fr
  obtain ⟨F4, F5, F6⟩ := fma_ru_isFin_args M F3
  have L2 := le_fma_ru_val M F3
  obtain ⟨F7, F8, -⟩ := fma_ru_isFin_args M F6
  have L3 := le_fma_ru_val M F6
  obtain ⟨M2, M3⟩ := M1 F1
  obtain ⟨R2, R3⟩ := R1 F4
  obtain ⟨-, N3⟩ := N1 F7
  have C1 := rel.2 F2
  have C2 := rad.2 F5
  have C3 := abso.2 F8
  simp only [List.mem_range] at M2 R2
  rw [sum_range_eq] at M3 R3 N3
  rw [show float64Pow2Neg1000.val = 2 ^ (-1000 : ℤ) from rfl] at L3
  set mg : ℕ → ℝ := fun k => (mag_C M (c k)).val with hmg
  set rd : ℕ → ℝ := fun k => (c k).rad.val with hrd
  set a : ℕ → ℝ := fun k => |(th k).val| with ha
  set ds : ℕ → ℝ := fun k => ‖x k - mid (c k)‖ with hds
  have mag := fun k (hk : k < n) => (mag_C.contract M (c k)).2.1 (M2 k hk)
  have facts := fun k (hk : k < n) => ball_facts (enc k hk) (R2 k hk) (mag k hk).1 (mag k hk).2.1 (mag k hk).2.2.1
  have X0 := loopFactor_nonneg n
  set C := (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 with hC
  have C0 : 0 ≤ C := by positivity
  have low : ∀ k < n, |(tl k).val| ≤ 2 * u * |(th k).val| := fun k hk => (table k hk).2.2.1
  -- the exact value of the terms
  have value : (⟨(((List.range n).map fun k => (⟨th k, tl k, (c k).hi, (c k).lo⟩ : Term)).map Term.value).sum,
      (((List.range n).map fun k => (⟨th k, tl k, (c k).ihi, (c k).ilo⟩ : Term)).map Term.value).sum⟩ : ℂ) =
      ∑ k ∈ Finset.range n, (((th k).val + (tl k).val : ℝ) : ℂ) * mid (c k) := by
    rw [← sum_range_eq]
    apply Complex.ext
    · rw [sum_re, List.map_map]; simp [Function.comp_def, Term.value, mid]
    · rw [sum_im, List.map_map]; simp [Function.comp_def, Term.value, mid]
  have main := finish_encloses M (n := n) (r := b.rad) (z := ∑ k ∈ Finset.range n, (T k : ℂ) * x k)
    (re := (List.range n).map fun k => ⟨th k, tl k, (c k).hi, (c k).lo⟩)
    (im := (List.range n).map fun k => ⟨th k, tl k, (c k).ihi, (c k).ilo⟩)
    (S := ∑ k ∈ Finset.range n, a k * mg k)
    (P := ∑ k ∈ Finset.range n, (e * mg k + (2 ^ (-73 : ℤ) * rd k + (rd k - ds k)) * a k))
    (d := ∑ k ∈ Finset.range n, ((κ * a k + η₀) * ((1 + 2 * u) * mg k + rd k) + |(th k).val + (tl k).val| * ds k))
    steps (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ fr ?_
  · exact ⟨main.1, fun _ => main.2⟩
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨fun _ _ => low k hk, fun _ _ => (facts k hk).2.2.2.2.2.1⟩
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨fun _ _ => low k hk, fun _ _ => (facts k hk).2.2.2.2.2.2.1⟩
  · rw [List.map_map, List.map_map, sum_range_eq, sum_range_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have := mul_le_mul_of_nonneg_left (mag k (Finset.mem_range.1 hk)).2.2.1 (abs_nonneg (th k).val)
    simp only [Function.comp_apply, Term.size, abs_mul, ha, hmg]
    linarith
  · rw [List.map_map, List.map_map, sum_range_eq, sum_range_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    obtain ⟨-, -, -, -, -, -, -, -, x1⟩ := facts k hk
    have x3 : excess (th k).val (tl k).val ≤ e := max_le (by linarith [(table k hk).2.2.2.1]) e_nonneg
    have y1 := mul_le_mul_of_nonneg_right x3 (abs_nonneg (c k).hi.val)
    have y2 := mul_le_mul_of_nonneg_right x3 (abs_nonneg (c k).ihi.val)
    have y3 := mul_le_mul_of_nonneg_right x1 (abs_nonneg (th k).val)
    have y5 := mul_le_mul_of_nonneg_left (mag k hk).2.2.1 e_nonneg
    simp only [Function.comp_apply, Term.spill, ha, hmg, hrd, hds]
    linarith
  · rw [value, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    obtain ⟨-, -, z1, z2, z3, -⟩ := facts k hk
    obtain ⟨-, -, -, t2, t3⟩ := table k hk
    have mg0 : 0 ≤ mg k := le_trans (by positivity) (mag k hk).2.2.1
    have split : (T k : ℂ) * x k - (((th k).val + (tl k).val : ℝ) : ℂ) * mid (c k) =
        ((T k - (th k).val - (tl k).val : ℝ) : ℂ) * x k + (((th k).val + (tl k).val : ℝ) : ℂ) * (x k - mid (c k)) := by
      push_cast; ring
    have nx : ‖x k‖ ≤ (1 + 2 * u) * mg k + rd k := by
      have h1 := norm_add_le (x k - mid (c k)) (mid (c k))
      rw [sub_add_cancel] at h1
      have h2 : (1 + 2 * u - u ^ 2) * mg k ≤ (1 + 2 * u) * mg k :=
        mul_le_mul_of_nonneg_right (by linarith [sq_nonneg u]) mg0
      linarith
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul t3 nx (norm_nonneg _) ((abs_nonneg _).trans t3)) le_rfl
  · have term₀ : ∀ k ∈ Finset.range n,
        ((κ * a k + η₀) * ((1 + 2 * u) * mg k + rd k) + ((1 + u) * a k + e) * rd k) + C * (a k * mg k) +
          8200 * u * (e * mg k + 2 ^ (-73 : ℤ) * (a k * rd k)) ≤
        c_rel.val * (a k * mg k) + c_rad.val * (a k * rd k) + eta.val * (mg k + rd k) := fun k hk => by
      have hk := Finset.mem_range.1 hk
      have mg0 : 0 ≤ mg k := le_trans (by positivity) (mag k hk).2.2.1
      have rd0 : 0 ≤ rd k := (facts k hk).2.2.1
      have a0 : 0 ≤ a k := abs_nonneg _
      have k1 : κ ≤ u := κ_range.2.trans (by rw [u_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num))
      have k2 : 8200 * u * 2 ^ (-73 : ℤ) ≤ u := by
        have : 8200 * (2 : ℝ) ^ (-73 : ℤ) ≤ 1 := by norm_num
        nlinarith
      have k3 : 8200 * u ≤ 1 := by linarith
      have k4 := mul_nonneg u0 η₀_nonneg
      have v1 := mul_le_mul_of_nonneg_right C1 (mul_nonneg a0 mg0)
      have v2 := mul_le_mul_of_nonneg_right (show κ + 1 + u + 8200 * u * 2 ^ (-73 : ℤ) ≤ c_rad.val by linarith)
        (mul_nonneg a0 rd0)
      have k5 := mul_le_mul_of_nonneg_right k3 e_nonneg
      have v3 := mul_le_mul_of_nonneg_right (show (1 + 2 * u) * η₀ + 8200 * u * e ≤ eta.val by linarith) mg0
      have v4 := mul_le_mul_of_nonneg_right (show η₀ + e ≤ eta.val by linarith) rd0
      generalize (2 : ℝ) ^ (-73 : ℤ) = p at *
      linarith
    -- what a ball leaves of its radius beyond the distance pays for the excess of its low words
    have term : ∀ k ∈ Finset.range n,
        ((κ * a k + η₀) * ((1 + 2 * u) * mg k + rd k) + |(th k).val + (tl k).val| * ds k) + C * (a k * mg k) +
          8200 * u * (e * mg k + (2 ^ (-73 : ℤ) * rd k + (rd k - ds k)) * a k) ≤
        c_rel.val * (a k * mg k) + c_rad.val * (a k * rd k) + eta.val * (mg k + rd k) := fun k hk => by
      refine le_trans ?_ (term₀ k hk)
      have hk := Finset.mem_range.1 hk
      obtain ⟨-, -, r0, z2, -⟩ := facts k hk
      obtain ⟨-, -, t1, t2, -⟩ := table k hk
      have a0 : 0 ≤ a k := abs_nonneg _
      have b1 : |(th k).val + (tl k).val| ≤ (1 + u) * a k + e := by
        have := abs_add_le (th k).val (tl k).val
        simp only [ha]; linarith
      have b2 : 8200 * u * a k ≤ |(th k).val + (tl k).val| := by
        have c1 := abs_sub_abs_le_abs_sub (th k).val (-(tl k).val)
        rw [sub_neg_eq_add, abs_neg] at c1
        have c2 := mul_le_mul_of_nonneg_right (show 8202 * u ≤ 1 by linarith) a0
        simp only [ha] at c2 ⊢; linarith
      have b3 := mul_le_mul_of_nonneg_right b2 (sub_nonneg.2 z2)
      have b4 := mul_le_mul_of_nonneg_right b1 r0
      change _ * (rd k - ds k) ≤ _ * (rd k - ds k) at b3
      change _ * rd k ≤ _ * rd k at b4
      generalize (2 : ℝ) ^ (-73 : ℤ) = p at *
      linarith
    have total := Finset.sum_le_sum term
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total M3 R3 N3 ⊢
    have c1 : 0 ≤ c_rel.val := le_trans (by have := κ_range.1; positivity) C1
    have c2 : 0 ≤ c_rad.val := le_trans (by positivity) C2
    have c3 : 0 ≤ eta.val := le_trans (by positivity) C3
    have w1 := mul_le_mul_of_nonneg_left M3 c1
    have w2 := mul_le_mul_of_nonneg_left R3 c2
    have w3 := mul_le_mul_of_nonneg_left N3 c3
    have w4 : (2 : ℝ) ^ (-1059 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    change _ ≤ (M.fma_ru _ _ _).val at L1
    change _ ≤ b.rad.val at L1
    linarith

/-! From one ball to the whole kernel -/

lemma unique_div {n a a' b b' : ℕ} (hb : b < n) (hb' : b' < n) (h : a * n + b = a' * n + b') : a = a' ∧ b = b' := by
  have h1 := congrArg (· / n) h
  have h2 := congrArg (· % n) h
  have n0 : 0 < n := by omega
  simp only [Nat.add_comm _ b, Nat.add_comm _ b', Nat.add_mul_div_right _ _ n0, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hb', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at h1 h2
  omega

lemma place_lt {n a b k : ℕ} (hb : b < n) (ha : a < k) : a * n + b < k * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at this; omega

/-- The numbers of 128 threads in each of `blocks` blocks are different, and they are all numbers below
`128 blocks`. -/
lemma thread_number {blocks q : ℕ} (h : q < 128 * blocks) :
    ∃ t : Fin blocks × Fin 128, t.1.val * 128 + t.2.val = q :=
  ⟨(⟨q / 128, by omega⟩, ⟨q % 128, by omega⟩), by dsimp only; omega⟩

/-- A stored ball that encloses `z`, for a real matrix: `z` is real. -/
private lemma Stored.im_zero {cplx : Bool} {m : Memory} {A : BallArray} {i : ℤ} {z : ℂ} (h : Stored cplx m A i z)
    (r : cplx = false) : z.im = 0 := by subst r; exact h.2

/-- **`band_kernel`.** For each table `t` and node `i` the numbers `T t i k` are stored as pairs up to `κ |th| + η₀`; the
low words are small, up to `e`. The coefficient balls enclose numbers `x p j`. The constants `c_rel`, `c_rad`, `eta` are
never `-∞`, and large enough if they are finite. The arrays of the output overlap neither each other nor the input.
There are enough threads. Then, whatever the order of the threads:
1. for all `t`, `i`, `j` the place of `(t, i, j)` holds a ball that encloses `∑ k, T t i k * x (first i + k) j`; if its
radius is finite, then its words are normal; 2. no other address is changed. -/
theorem band_kernel.contract (M : ArithModel) (B : BandCall) {blocks : ℕ} {before after : Memory}
    (result : after ∈ band_kernel M B blocks before) (steps : B.klen ≤ 4095) (grid : B.ncol * B.n_cols ≤ 128 * blocks)
    {T : ℕ → ℕ → ℕ → ℝ} {κ η₀ e : ℝ} (κ_range : 0 ≤ κ ∧ κ ≤ 2 ^ (-60 : ℤ)) (η₀_nonneg : 0 ≤ η₀) (e_nonneg : 0 ≤ e)
    (table : ∀ t < B.ntab, ∀ i < B.ncol, ∀ k < B.klen, let th := before (B.tab_h + B.tablePlace t i k)
      let tl := before (B.tab_l + B.tablePlace t i k)
      th.IsFin ∧ tl.IsFin ∧ |tl.val| ≤ 2 * u * |th.val| ∧ |tl.val| ≤ u * |th.val| + e ∧
        |T t i k - th.val - tl.val| ≤ κ * |th.val| + η₀)
    {x : ℤ → ℕ → ℂ} (coeff : ∀ i < B.ncol, ∀ k < B.klen, ∀ j < B.n_cols,
      Stored B.cplx before B.coeff (B.coeffPlace i k j) (x (B.first i + k) j))
    (rel : NonNegOrInf B.c_rel ∧ (B.c_rel.IsFin →
      (1 + u) ^ (B.klen + 2) * loopFactor B.klen * u ^ 2 + (1 + 2 * u) * κ ≤ B.c_rel.val))
    (rad : NonNegOrInf B.c_rad ∧ (B.c_rad.IsFin → 1 + 4 * u ≤ B.c_rad.val))
    (abso : NonNegOrInf B.eta ∧ (B.eta.IsFin → (1 + 2 * u) * η₀ + e ≤ B.eta.val))
    (apart : B.out.Apart B.cplx B.outSize)
    (table_apart : ∀ t < B.ntab, ∀ i < B.ncol, ∀ k < B.klen,
      B.out.Avoids B.cplx B.outSize (B.tab_h + B.tablePlace t i k) ∧
      B.out.Avoids B.cplx B.outSize (B.tab_l + B.tablePlace t i k))
    (coeff_apart : ∀ i < B.ncol, ∀ k < B.klen, ∀ j < B.n_cols,
      ∀ a ∈ B.coeff.addresses B.cplx (B.coeffPlace i k j), B.out.Avoids B.cplx B.outSize a) :
    (∀ t < B.ntab, ∀ i < B.ncol, ∀ j < B.n_cols,
      StoredNormal B.cplx after B.out ((t * B.ncol * B.n_cols + B.threadOf i j : ℕ) : ℤ)
        (∑ k ∈ Finset.range B.klen, (T t i k : ℂ) * x (B.first i + k) j)) ∧
    ∀ a, B.out.Avoids B.cplx B.outSize a → after a = before a := by
  rw [band_kernel_def] at result
  -- node and column of a thread
  have node : ∀ {q : ℕ}, q < B.ncol * B.n_cols →
      (q % B.ncol < B.ncol ∧ q / B.ncol < B.n_cols) ∧ (q / B.n_cols < B.ncol ∧ q % B.n_cols < B.n_cols) := by
    intro q hq
    have h1 : 0 < B.ncol := Nat.pos_of_ne_zero fun h => by simp [h] at hq
    have h2 : 0 < B.n_cols := Nat.pos_of_ne_zero fun h => by simp [h] at hq
    exact ⟨⟨Nat.mod_lt _ h1, Nat.div_lt_of_lt_mul hq⟩, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ h2⟩
  have ball_same : ∀ (m : Memory), (∀ a, B.out.Avoids B.cplx B.outSize a → m a = before a) →
      ∀ t < B.ntab, ∀ i < B.ncol, ∀ j < B.n_cols, B.ball M m t i j = B.ball M before t i j := by
    intro m hm t ht i hi j hj
    exact bandBall_congr M fun k hk => ⟨hm _ (table_apart t ht i hi k hk).1, hm _ (table_apart t ht i hi k hk).2,
      load_congr fun a ha => hm a (coeff_apart i hi k hk j hj a ha)⟩
  let items := fun t : Fin blocks × Fin 128 => bandItems M B (t.1.val * 128 + t.2.val)
  let place : Fin blocks × Fin 128 → Set ℤ := fun t => {p | t.1.val * 128 + t.2.val < B.ncol * B.n_cols ∧
    ∃ τ < B.ntab, p = ((τ * (B.ncol * B.n_cols) + (t.1.val * 128 + t.2.val) : ℕ) : ℤ)}
  have own : ∀ t m, ∀ y ∈ items t m, y.1 ∈ place t ∧ 0 ≤ y.1 ∧ y.1 < B.outSize := by
    intro t m y hy
    change y ∈ bandItems _ _ _ _ at hy
    unfold bandItems at hy
    split_ifs at hy with hq
    · simp at hy
    all_goals
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hy
      dsimp only
      rw [Nat.mul_assoc]
      exact ⟨⟨not_le.1 hq, τ, τ.2, rfl⟩, by positivity, Int.ofNat_lt.2 (place_lt (not_le.1 hq) τ.2)⟩
  have different : ∀ s t i, i ∈ place s → i ∈ place t → s = t := by
    intro s t i hs ht
    obtain ⟨h1, τ, -, h2⟩ := hs
    obtain ⟨h3, σ, -, h4⟩ := ht
    have := (unique_div h1 h3 (Int.ofNat_inj.1 (h2.symm.trans h4))).2
    have := unique_div s.2.2 t.2.2 this
    exact Prod.ext (Fin.ext this.1) (Fin.ext this.2)
  have once : ∀ t, ∀ y ∈ items t before, ∀ z ∈ items t before, y.1 = z.1 → y = z := by
    intro t y hy z hz h
    change y ∈ bandItems _ _ _ _ at hy
    change z ∈ bandItems _ _ _ _ at hz
    unfold bandItems at hy hz
    split_ifs at hy hz with hq
    · simp at hy
    all_goals
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hy
      obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hz
      dsimp only at h
      rw [Nat.mul_assoc, Nat.mul_assoc] at h
      obtain rfl := Fin.ext (unique_div (not_le.1 hq) (not_le.1 hq) (Int.ofNat_inj.1 h)).1
      rfl
  have reads : ∀ t m, (∀ a, (∀ s, s ≠ t → ∀ i ∈ place s, 0 ≤ i → i < B.outSize →
      a ∉ B.out.toRead.addresses B.cplx i) → m a = before a) → items t m = items t before := by
    intro t m hm
    change bandItems _ _ _ _ = bandItems _ _ _ _
    have hm' : ∀ a, B.out.Avoids B.cplx B.outSize a → m a = before a :=
      fun a ha => hm a fun s _ i _ h0 h1 => ha i h0 h1
    unfold bandItems
    split_ifs with hq
    · rfl
    all_goals
      obtain ⟨⟨n1, n2⟩, n3, n4⟩ := node (not_le.1 hq)
      refine List.map_congr_left fun τ _ => ?_
      rw [ball_same m hm' τ τ.2 _ (by assumption) _ (by assumption)]
  obtain ⟨r1, r2⟩ := run_separate apart (items := items) (fun t m => band_thread_eq M B _ m) own different once reads
    result
  refine ⟨fun t ht i hi j hj => ?_, fun a ha => r2 a fun t y hy => ?_⟩
  · have q1 : B.threadOf i j < B.ncol * B.n_cols := by
      unfold BandCall.threadOf
      split_ifs
      · rw [Nat.mul_comm B.ncol]; exact place_lt hi hj
      · exact place_lt hj hi
    obtain ⟨s, hs⟩ := thread_number (lt_of_lt_of_le q1 grid)
    have q2 : (if B.rows_fast then B.ball M before t (B.threadOf i j % B.ncol) (B.threadOf i j / B.ncol)
        else B.ball M before t (B.threadOf i j / B.n_cols) (B.threadOf i j % B.n_cols)) = B.ball M before t i j := by
      unfold BandCall.threadOf
      split_ifs with hr
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hi, Nat.zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hj, Nat.zero_add]
    have mem : (((t * B.ncol * B.n_cols + B.threadOf i j : ℕ) : ℤ), B.ball M before t i j) ∈
        bandItems M B (s.1.val * 128 + s.2.val) before := by
      rw [hs, bandItems, if_neg (by omega), ← q2]
      exact List.mem_map.2 ⟨⟨t, ht⟩, List.mem_finRange _, rfl⟩
    obtain ⟨b1, b2⟩ := bandBall_encloses M (x := fun k => x (B.first i + k) j) (T := T t i) steps κ_range η₀_nonneg
      e_nonneg (fun k hk => (load_as_complex.contract _ _ _ _).2 _ (coeff i hi k hk j hj)) (table t ht i hi) rel rad abso
    refine storedNormal_of_writes (r1 s _ mem) b1 (fun hr => ?_) b2
    rw [← sum_range_eq, sum_im, sum_range_eq]
    exact Finset.sum_eq_zero fun k hk => by
      have := (coeff i hi k (Finset.mem_range.1 hk) j hj).im_zero hr
      rw [Complex.mul_im, this, Complex.ofReal_im]; ring
  · change y ∈ bandItems _ _ _ _ at hy
    unfold bandItems at hy
    split_ifs at hy with hq
    · simp at hy
    all_goals
      obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hy
      refine ha _ (by positivity) ?_
      rw [Nat.mul_assoc]
      exact Int.ofNat_lt.2 (place_lt (not_le.1 hq) τ.2)

/-- A memory with `n` numbers 1, at the addresses from 0 to `n - 1`, and 0 elsewhere. -/
noncomputable def onesBelow (n : ℤ) : Memory := fun a => if 0 ≤ a ∧ a < n then float64One else float64Zero

/-- One table with the entry 1 at address 0, one coefficient 1 at address 1, the output from address 10 on. -/
noncomputable def bandExample : BandCall where
  ntab := 1
  klen := 1
  cplx := false
  tab_h := 0
  tab_l := 2
  first := fun _ => 0
  ncol := 1
  n_cols := 1
  rows_fast := false
  coeff := ⟨1, none, none⟩
  sk := 1
  sj := 1
  c_rel := float64One
  c_rad := .finite 2 isFloat64_two
  eta := float64Zero
  out := ⟨10, 11, 12⟩

/-- The assumptions of `band_kernel.contract` can hold together: `1 * 1`, with all tolerances 0. -/
example (M : ArithModel) {after : Memory} (h : after ∈ band_kernel M bandExample 1 (onesBelow 2)) :
    StoredNormal false after ⟨10, 11, 12⟩ 0 1 := by
  have u1 := u_le
  have u0 := u_nonneg
  have := (band_kernel.contract M bandExample h (T := fun _ _ _ => 1) (κ := 0) (η₀ := 0) (e := 0) (x := fun _ _ => 1)
    (by simp [bandExample]) (by simp [bandExample]) (by norm_num) le_rfl le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 0
      (by simp [bandExample]) 0 (by simp [bandExample]) 0 (by simp [bandExample])
  · simpa [bandExample, BandCall.threadOf] using this
  · intro t ht i hi k hk
    simp only [bandExample, Nat.lt_one_iff] at ht hi hk
    subst ht hi hk
    simp [bandExample, BandCall.tablePlace, onesBelow, val_float64One, val_float64Zero]
    exact ⟨trivial, trivial, u0⟩
  · intro i hi k hk j hj
    simp only [bandExample, Nat.lt_one_iff] at hi hk hj
    subst hi hk hj
    refine ⟨?_, rfl⟩
    rw [load_rball_def]
    simp only [bandExample, BandCall.coeffPlace, onesBelow, readOr0, Option.elim]
    simpa [val_float64One] using encloses_point (h := float64One) trivial
  · refine ⟨nonNegOrInf_of_fin trivial (by simp [bandExample, val_float64One]), fun _ => ?_⟩
    simp only [bandExample, val_float64One, loopFactor]
    have : (1 + u) ^ (1 + 2) ≤ 2 := steps_le_two (by norm_num)
    have : u ^ 2 ≤ 1 / 100 := by nlinarith
    have : (1 + u) ^ (1 + 2) * u ^ 2 ≤ 2 * (1 / 100) := by gcongr
    push_cast
    linarith
  · refine ⟨nonNegOrInf_of_fin trivial ?_, fun _ => ?_⟩ <;> simp only [bandExample, Float64Val.val] <;> linarith
  · exact ⟨nonNegOrInf_zero, fun _ => by simp [bandExample, val_float64Zero]⟩
  · simp [bandExample, OutArray.Apart, ApartRange, BandCall.outSize]
  · intro t ht i hi k hk
    simp only [bandExample, Nat.lt_one_iff] at ht hi hk
    subst ht hi hk
    constructor <;> intro i h0 h1 <;>
      simp [bandExample, BandCall.outSize, BandCall.tablePlace, BallArray.addresses, OutArray.toRead] at h1 ⊢ <;> omega
  · intro i hi k hk j hj a ha i' h0 h1
    simp only [bandExample, Nat.lt_one_iff] at hi hk hj
    subst hi hk hj
    simp [bandExample, BandCall.outSize, BandCall.coeffPlace, BallArray.addresses, OutArray.toRead] at ha h1 ⊢
    omega

/-! ### Product of a few rows with a matrix -/

/-- The arguments of the kernels for short products `A * B` or `A^* * B`. `ca`, `cb` (fixed when the kernel is compiled)
say whether `A` and `B` are complex. The ball of entry `(i, k)` of the left factor stands at place `i a_rs + k a_ks` of
`a`, that of entry `(k, j)` of `B` at place `k b_ks + j b_cs` of `b`; `klen` is the number of terms. -/
structure ShortCall where
  ca : Bool
  cb : Bool
  a : BallArray
  a_rs : ℤ
  a_ks : ℤ
  conj_a : Bool
  b : BallArray
  b_ks : ℤ
  b_cs : ℤ
  nrow : ℕ
  ncol : ℕ
  klen : ℕ
  c_rel : Float64Val
  out : OutArray

/-- The running sums for one row: the pairs of the real and the imaginary part, `mags[u]` and `rads[u]`. -/
structure RowSums where
  re : Float64Val × Float64Val
  im : Float64Val × Float64Val
  mags : Float64Val
  rads : Float64Val

/-- The ball of entry `(i, k)` of the left factor, lines 350-351. -/
noncomputable def ShortCall.left (S : ShortCall) (m : Memory) (a_base : ℤ) (i k : ℕ) : ComplexBall :=
  let a := load_as_complex S.ca m S.a (a_base + i * S.a_rs + k * S.a_ks)
  if S.ca && S.conj_a then ball_conj_C a else a

/-- The ball of entry `(k, j)` of the right factor, line 407. -/
noncomputable def ShortCall.right (S : ShortCall) (m : Memory) (b_off : ℤ) (k j : ℕ) : ComplexBall :=
  load_as_complex S.cb m S.b (b_off + k * S.b_ks + j * S.b_cs)

open Classical in
/-- `short_product_step`, lines 343-364: the term `k` for four rows. A test `x == 0.0` is `x = 0` here. -/
noncomputable def short_product_step (M : ArithModel) (S : ShortCall) (sums : Fin 4 → RowSums) (row0 : ℕ) (m : Memory)
    (a_base : ℤ) (k : ℕ) (c : ComplexBall) : Fin 4 → RowSums :=
  let mc := mag_C M c
  let c_bound := M.add_ru (mid_bound M mc) c.rad
  fun v => if row0 + v < S.nrow then
    let s := sums v
    let a := S.left m a_base (row0 + v) k
    let mt := mag_C M a
    if mt = float64Zero ∧ a.rad = float64Zero then s else
    let re := pair_fma_unnormalised M s.re.1 s.re.2 a.hi a.lo c.hi c.lo
    let im := if S.cb then pair_fma_unnormalised M s.im.1 s.im.2 a.hi a.lo c.ihi c.ilo else s.im
    let im := if S.ca then pair_fma_unnormalised M im.1 im.2 a.ihi a.ilo c.hi c.lo else im
    let re := if S.ca && S.cb then pair_fma_unnormalised M re.1 re.2 a.ihi.neg a.ilo.neg c.ihi c.ilo else re
    { re, im
      mags := M.fma_ru mt mc s.mags
      rads := M.fma_ru (mid_bound M mt) c.rad (M.fma_ru a.rad c_bound s.rads) }
  else sums v

open Classical in
/-- `short_product_store`, lines 368-390: end of the sums, radius and store for four rows. -/
noncomputable def short_product_store (M : ArithModel) (S : ShortCall) (sums : Fin 4 → RowSums) (row0 out_row0 j : ℕ) :
    Writes :=
  (List.finRange 4).flatMap fun v : Fin 4 => if row0 + v < S.nrow then
    let s := sums v
    let r := if s.mags = float64Zero ∧ s.rads = float64Zero then float64Zero
      else M.fma_ru s.mags S.c_rel (M.add_ru s.rads float64Pow2Neg1000)
    store_sums M (S.ca || S.cb) S.out (((out_row0 + row0 + v) * S.ncol + j : ℕ) : ℤ) s.re s.im r
  else []

/-- `short_product_columns`, lines 394-411: the work of the thread `thread` in the block `(block_x, block_y)`. -/
noncomputable irreducible_def short_product_columns (M : ArithModel) (S : ShortCall) (b_off a_base : ℤ) (out_row0 : ℕ)
    (block_x block_y thread : ℕ) (m : Memory) : Writes :=
  let j := block_x * 128 + thread
  if S.ncol ≤ j then [] else
  let row0 := block_y * 4
  let zero := (float64Zero, float64Zero)
  let sums := (List.range S.klen).foldl
    (fun s k => short_product_step M S s row0 m a_base k (S.right m b_off k j))
    fun _ => ⟨zero, zero, float64Zero, float64Zero⟩
  short_product_store M S sums row0 out_row0 j

/-! The mathematics of one entry -/

/-- The products that enter the real part for one `k`. -/
def reTerms (ca cb : Bool) (a c : ComplexBall) : List Term :=
  ⟨a.hi, a.lo, c.hi, c.lo⟩ :: if ca && cb then [⟨a.ihi.neg, a.ilo.neg, c.ihi, c.ilo⟩] else []

/-- The products that enter the imaginary part for one `k`. -/
def imTerms (ca cb : Bool) (a c : ComplexBall) : List Term :=
  (if cb then [⟨a.hi, a.lo, c.ihi, c.ilo⟩] else []) ++ if ca then [⟨a.ihi, a.ilo, c.hi, c.lo⟩] else []

open Classical in
/-- The terms of a list that are not skipped: those with a left factor that is not stored as 0. -/
noncomputable def keptTerms (M : ArithModel) (ks : List ℕ) (a : ℕ → ComplexBall) : List ℕ :=
  ks.filter fun k => ¬(mag_C M (a k) = float64Zero ∧ (a k).rad = float64Zero)

private lemma keptTerms_cons_skip (M : ArithModel) {k : ℕ} {ks : List ℕ} {a : ℕ → ComplexBall}
    (h : mag_C M (a k) = float64Zero ∧ (a k).rad = float64Zero) : keptTerms M (k :: ks) a = keptTerms M ks a := by
  classical
  unfold keptTerms
  rw [List.filter_cons, if_neg]
  rw [decide_eq_true_eq]; exact not_not_intro h

private lemma keptTerms_cons_keep (M : ArithModel) {k : ℕ} {ks : List ℕ} {a : ℕ → ComplexBall}
    (h : ¬(mag_C M (a k) = float64Zero ∧ (a k).rad = float64Zero)) : keptTerms M (k :: ks) a = k :: keptTerms M ks a := by
  classical
  unfold keptTerms
  rw [List.filter_cons, if_pos (decide_eq_true h)]

/-- One step for the size and one for the radius. -/
noncomputable def magStep (M : ArithModel) (a c : ℕ → ComplexBall) (s : Float64Val) (k : ℕ) : Float64Val :=
  M.fma_ru (mag_C M (a k)) (mag_C M (c k)) s
@[inherit_doc magStep]
noncomputable def radStep (M : ArithModel) (a c : ℕ → ComplexBall) (s : Float64Val) (k : ℕ) : Float64Val :=
  M.fma_ru (mid_bound M (mag_C M (a k))) (c k).rad
    (M.fma_ru (a k).rad (M.add_ru (mid_bound M (mag_C M (c k))) (c k).rad) s)

open Classical in
/-- The radius of one entry from its two sums. -/
noncomputable def shortRadius (M : ArithModel) (mags rads c_rel : Float64Val) : Float64Val :=
  if mags = float64Zero ∧ rads = float64Zero then float64Zero
  else M.fma_ru mags c_rel (M.add_ru rads float64Pow2Neg1000)

/-- The ball of one entry of the product, from the balls `a k` and `c k` that enter it. -/
noncomputable def shortBall (M : ArithModel) (ca cb : Bool) (K : ℕ) (a c : ℕ → ComplexBall) (c_rel : Float64Val) :
    ComplexBall :=
  let ks := keptTerms M (List.range K) a
  finish M (pair_fma_loop M (ks.flatMap fun k => reTerms ca cb (a k) (c k)))
    (pair_fma_loop M (ks.flatMap fun k => imTerms ca cb (a k) (c k)))
    (shortRadius M (ks.foldl (magStep M a c) float64Zero) (ks.foldl (radStep M a c) float64Zero) c_rel)

private lemma shortBall_congr (M : ArithModel) {ca cb : Bool} {K : ℕ} {a c a' c' : ℕ → ComplexBall} {c_rel : Float64Val}
    (h : ∀ k < K, a k = a' k ∧ c k = c' k) : shortBall M ca cb K a c c_rel = shortBall M ca cb K a' c' c_rel := by
  classical
  have g := fun k (hk : k ∈ List.range K) => h k (List.mem_range.1 hk)
  have e : keptTerms M (List.range K) a = keptTerms M (List.range K) a' := List.filter_congr fun k hk => by rw [(g k hk).1]
  have g' : ∀ k ∈ keptTerms M (List.range K) a', a k = a' k ∧ c k = c' k := fun k hk => g k (List.mem_of_mem_filter hk)
  have e1 : (keptTerms M (List.range K) a').foldl (magStep M a c) float64Zero =
      (keptTerms M (List.range K) a').foldl (magStep M a' c') float64Zero :=
    List.foldl_ext _ _ _ fun s k hk => by unfold magStep; rw [(g' k hk).1, (g' k hk).2]
  have e2 : (keptTerms M (List.range K) a').foldl (radStep M a c) float64Zero =
      (keptTerms M (List.range K) a').foldl (radStep M a' c') float64Zero :=
    List.foldl_ext _ _ _ fun s k hk => by unfold radStep; rw [(g' k hk).1, (g' k hk).2]
  have e3 : ((keptTerms M (List.range K) a').flatMap fun k => reTerms ca cb (a k) (c k)) =
      (keptTerms M (List.range K) a').flatMap fun k => reTerms ca cb (a' k) (c' k) :=
    List.flatMap_congr fun k hk => by rw [(g' k hk).1, (g' k hk).2]
  have e4 : ((keptTerms M (List.range K) a').flatMap fun k => imTerms ca cb (a k) (c k)) =
      (keptTerms M (List.range K) a').flatMap fun k => imTerms ca cb (a' k) (c' k) :=
    List.flatMap_congr fun k hk => by rw [(g' k hk).1, (g' k hk).2]
  simp only [shortBall, e, e1, e2, e3, e4]

/-- The loop of a thread computes for each row what `shortBall` says. -/
private lemma short_loop (M : ArithModel) (S : ShortCall) (row0 : ℕ) (m : Memory) (a_base : ℤ) (c : ℕ → ComplexBall)
    (v : Fin 4) (hv : row0 + v < S.nrow) : ∀ (ks : List ℕ) (s : Fin 4 → RowSums),
      let a := S.left m a_base (row0 + v)
      let step := fun (g : Float64Val × Float64Val) (t : Term) => pair_fma_unnormalised M g.1 g.2 t.ah t.al t.bh t.bl
      let kept := keptTerms M ks a
      ks.foldl (fun s k => short_product_step M S s row0 m a_base k (c k)) s v =
        ⟨(kept.flatMap fun k => reTerms S.ca S.cb (a k) (c k)).foldl step (s v).re,
          (kept.flatMap fun k => imTerms S.ca S.cb (a k) (c k)).foldl step (s v).im,
          kept.foldl (magStep M a c) (s v).mags, kept.foldl (radStep M a c) (s v).rads⟩
  | [], s => rfl
  | k :: ks, s => by
    classical
    have ih := short_loop M S row0 m a_base c v hv ks (short_product_step M S s row0 m a_base k (c k))
    simp only [List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases h : mag_C M (S.left m a_base (row0 + v) k) = float64Zero ∧ (S.left m a_base (row0 + v) k).rad = float64Zero
    · rw [keptTerms_cons_skip M h]
      simp only [short_product_step, if_pos hv, if_pos h]
    · rw [keptTerms_cons_keep M h]
      simp only [short_product_step, if_pos hv, if_neg h, List.flatMap_cons, List.foldl_append, List.foldl_cons]
      have e1 : ∀ g : Float64Val × Float64Val, (reTerms S.ca S.cb (S.left m a_base (row0 + v) k) (c k)).foldl
          (fun g t => pair_fma_unnormalised M g.1 g.2 t.ah t.al t.bh t.bl) g =
          (if S.ca && S.cb then pair_fma_unnormalised M
            (pair_fma_unnormalised M g.1 g.2 (S.left m a_base (row0 + v) k).hi (S.left m a_base (row0 + v) k).lo
              (c k).hi (c k).lo).1
            (pair_fma_unnormalised M g.1 g.2 (S.left m a_base (row0 + v) k).hi (S.left m a_base (row0 + v) k).lo
              (c k).hi (c k).lo).2 (S.left m a_base (row0 + v) k).ihi.neg (S.left m a_base (row0 + v) k).ilo.neg
              (c k).ihi (c k).ilo
          else pair_fma_unnormalised M g.1 g.2 (S.left m a_base (row0 + v) k).hi (S.left m a_base (row0 + v) k).lo
              (c k).hi (c k).lo) := fun g => by
        unfold reTerms; split_ifs <;> rfl
      have e2 : ∀ g : Float64Val × Float64Val, (imTerms S.ca S.cb (S.left m a_base (row0 + v) k) (c k)).foldl
          (fun g t => pair_fma_unnormalised M g.1 g.2 t.ah t.al t.bh t.bl) g =
          (let g' := if S.cb then pair_fma_unnormalised M g.1 g.2 (S.left m a_base (row0 + v) k).hi
              (S.left m a_base (row0 + v) k).lo (c k).ihi (c k).ilo else g
            if S.ca then pair_fma_unnormalised M g'.1 g'.2 (S.left m a_base (row0 + v) k).ihi
              (S.left m a_base (row0 + v) k).ilo (c k).hi (c k).lo else g') := fun g => by
        unfold imTerms; cases S.ca <;> cases S.cb <;> rfl
      rw [e1, e2]
      rfl

/-- What a thread writes, as balls. -/
noncomputable def shortItems (M : ArithModel) (S : ShortCall) (b_off a_base : ℤ) (out_row0 block_x block_y thread : ℕ)
    (m : Memory) : List (ℤ × ComplexBall) :=
  if S.ncol ≤ block_x * 128 + thread then [] else
  (List.finRange 4).flatMap fun v : Fin 4 => if block_y * 4 + v < S.nrow then
    [((((out_row0 + block_y * 4 + v) * S.ncol + (block_x * 128 + thread) : ℕ) : ℤ),
      shortBall M S.ca S.cb S.klen (S.left m a_base (block_y * 4 + v))
        (fun k => S.right m b_off k (block_x * 128 + thread)) S.c_rel)]
  else []

private lemma short_columns_eq (M : ArithModel) (S : ShortCall) (b_off a_base : ℤ)
    (out_row0 block_x block_y thread : ℕ) (m : Memory) :
    short_product_columns M S b_off a_base out_row0 block_x block_y thread m =
      (shortItems M S b_off a_base out_row0 block_x block_y thread m).flatMap
        fun x => storeAs (S.ca || S.cb) S.out x.1 x.2 := by
  rw [short_product_columns_def]
  unfold shortItems short_product_store
  dsimp only
  split_ifs with h
  · rfl
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun v _ => ?_
  by_cases hv : block_y * 4 + v < S.nrow
  · rw [if_pos hv, if_pos hv, short_loop M S _ m a_base (fun k => S.right m b_off k (block_x * 128 + thread)) v hv]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact store_sums_eq M _ _ _ _ fun _ => rfl
  · rw [if_neg hv, if_neg hv]; rfl

/-- The facts about one product `x y` with balls `a` and `c`: `m`, `m'` bound the high words, `r`, `r'` are the radii. -/
private lemma product_terms {ca cb : Bool} {a c : ComplexBall} {x y : ℂ} (ha : EnclosesC a x) (hc : EnclosesC c y)
    (fa : a.rad.IsFin) (fc : c.rad.IsFin) (a1 : a.hi.IsFin) (a2 : a.ihi.IsFin) (c1 : c.hi.IsFin) (c2 : c.ihi.IsFin)
    (a_real : ca = false → a.ihi = float64Zero ∧ a.ilo = float64Zero)
    (c_real : cb = false → c.ihi = float64Zero ∧ c.ilo = float64Zero) {m m' : ℝ} (hm : |a.hi.val| + |a.ihi.val| ≤ m)
    (hm' : |c.hi.val| + |c.ihi.val| ≤ m') :
    (∀ t ∈ reTerms ca cb a c, t.Low ∧ t.Fin ∧ |t.ah.val * t.bh.val| ≤ m * m') ∧
    (∀ t ∈ imTerms ca cb a c, t.Low ∧ t.Fin ∧ |t.ah.val * t.bh.val| ≤ m * m') ∧
    ((reTerms ca cb a c).map Term.size).sum + ((imTerms ca cb a c).map Term.size).sum ≤ m * m' ∧
    (⟨((reTerms ca cb a c).map Term.value).sum, ((imTerms ca cb a c).map Term.value).sum⟩ : ℂ) = mid a * mid c ∧
    ‖x * y - mid a * mid c‖ + 8200 * u * (((reTerms ca cb a c).map Term.spill).sum +
      ((imTerms ca cb a c).map Term.spill).sum) ≤
        (1 + 2 * u) * m * c.rad.val + a.rad.val * ((1 + 2 * u) * m' + c.rad.val) ∧
    ‖mid a * mid c‖ ≤ 4 * (m * m') := by
  obtain ⟨a3, a4, r0, d1, n1, l1, l2, x1, x2⟩ := ball_facts ha fa a1 a2 hm
  obtain ⟨c3, c4, s0, d2, n2, k1, k2, y1, y2⟩ := ball_facts hc fc c1 c2 hm'
  have dist := product_distance d1 d2 n1 n2 x1 y1 (by positivity) (by positivity) hm hm' x2 y2
  have m0 : 0 ≤ m := le_trans (by positivity) hm
  have m0' : 0 ≤ m' := le_trans (by positivity) hm'
  have p1 := abs_nonneg a.hi.val
  have p2 := abs_nonneg a.ihi.val
  have q1 := abs_nonneg c.hi.val
  have q2 := abs_nonneg c.ihi.val
  have prod : (|a.hi.val| + |a.ihi.val|) * (|c.hi.val| + |c.ihi.val|) ≤ m * m' :=
    mul_le_mul hm hm' (by positivity) m0
  have one : ∀ {s t : ℝ}, (s = |a.hi.val| ∨ s = |a.ihi.val|) → (t = |c.hi.val| ∨ t = |c.ihi.val|) → s * t ≤ m * m' :=
    fun {s t} hs ht => mul_le_mul (by rcases hs with rfl | rfl <;> linarith) (by rcases ht with rfl | rfl <;> linarith)
      (by rcases ht with rfl | rfl <;> assumption) m0
  have ex_neg : ∀ h l : ℝ, excess (-h) (-l) = excess h l := fun h l => by simp [excess, abs_neg]
  have e0 : excess 0 0 = 0 := by simp [excess]
  have u0 := u_nonneg
  have u1 := u_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [reTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨⟨fun _ _ => l1, fun _ _ => k1⟩, ⟨a1, a3, c1, c3⟩, by rw [abs_mul]; exact one (Or.inl rfl) (Or.inl rfl)⟩
    · split_ifs at ht
      · rw [List.mem_singleton] at ht; subst ht
        exact ⟨⟨fun _ _ => by simpa [val_neg] using l2, fun _ _ => k2⟩,
          ⟨isFin_neg_iff.2 a2, isFin_neg_iff.2 a4, c2, c4⟩,
          by rw [abs_mul, val_neg, abs_neg]; exact one (Or.inr rfl) (Or.inr rfl)⟩
      · simp at ht
  · intro t ht
    simp only [imTerms, List.mem_append] at ht
    rcases ht with ht | ht <;> split_ifs at ht
    · rw [List.mem_singleton] at ht; subst ht
      exact ⟨⟨fun _ _ => l1, fun _ _ => k2⟩, ⟨a1, a3, c2, c4⟩, by rw [abs_mul]; exact one (Or.inl rfl) (Or.inr rfl)⟩
    · simp at ht
    · rw [List.mem_singleton] at ht; subst ht
      exact ⟨⟨fun _ _ => l2, fun _ _ => k1⟩, ⟨a2, a4, c1, c3⟩, by rw [abs_mul]; exact one (Or.inr rfl) (Or.inl rfl)⟩
    · simp at ht
  · refine le_trans (le_of_eq ?_) prod
    cases ca <;> cases cb
    · simp [reTerms, imTerms, Term.size, (a_real rfl).1, (c_real rfl).1, val_float64Zero, abs_mul]
    · simp [reTerms, imTerms, Term.size, (a_real rfl).1, val_float64Zero, abs_mul]; ring
    · simp [reTerms, imTerms, Term.size, (c_real rfl).1, val_float64Zero, abs_mul]; ring
    · simp [reTerms, imTerms, Term.size, val_neg, abs_mul]; ring
  · apply Complex.ext
    · cases ca <;> cases cb
      · simp [reTerms, Term.value, mid, a_real rfl, c_real rfl, val_float64Zero]
      · simp [reTerms, Term.value, mid, a_real rfl, val_float64Zero]
      · simp [reTerms, Term.value, mid, c_real rfl, val_float64Zero]
      · simp [reTerms, Term.value, mid, val_neg]; ring
    · cases ca <;> cases cb
      · simp [imTerms, mid, a_real rfl, c_real rfl, val_float64Zero]
      · simp [imTerms, Term.value, mid, a_real rfl, val_float64Zero]
      · simp [imTerms, Term.value, mid, c_real rfl, val_float64Zero]
      · simp [imTerms, Term.value, mid]
  · refine le_trans (le_of_eq (congrArg (fun s => ‖x * y - mid a * mid c‖ + 8200 * u * s) ?_)) dist
    cases ca <;> cases cb
    · simp [reTerms, imTerms, Term.spill, a_real rfl, c_real rfl, val_float64Zero, e0]
    · simp [reTerms, imTerms, Term.spill, a_real rfl, val_float64Zero, e0]; ring
    · simp [reTerms, imTerms, Term.spill, c_real rfl, val_float64Zero, e0]; ring
    · simp [reTerms, imTerms, Term.spill, val_neg, ex_neg]; ring
  · rw [norm_mul]
    have w : 1 + 2 * u - u ^ 2 ≤ 2 := by nlinarith
    have w1 := n1.trans (mul_le_mul_of_nonneg_right w m0)
    have w2 := n2.trans (mul_le_mul_of_nonneg_right w m0')
    have := mul_le_mul w1 w2 (norm_nonneg _) (by positivity)
    linarith

private lemma spill_sum_nonneg (l : List Term) : 0 ≤ (l.map Term.spill).sum :=
  List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨t, -, rfl⟩; exact t.spill_nonneg)

/-- The heart of the short products: one entry `∑ k, x k * y k`. -/
theorem shortBall_encloses (M : ArithModel) {ca cb : Bool} {K n : ℕ} {a c : ℕ → ComplexBall} {c_rel : Float64Val}
    {x y : ℕ → ℂ} (steps : K ≤ 2047) (hn : n = if ca && cb then 2 * K else K)
    (rel : NonNegOrInf c_rel ∧ (c_rel.IsFin → (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 ≤ c_rel.val))
    (ha : ∀ k < K, EnclosesC (a k) (x k)) (hc : ∀ k < K, EnclosesC (c k) (y k))
    (a_real : ∀ k < K, ca = false → (a k).ihi = float64Zero ∧ (a k).ilo = float64Zero)
    (c_real : ∀ k < K, cb = false → (c k).ihi = float64Zero ∧ (c k).ilo = float64Zero) :
    let b := shortBall M ca cb K a c c_rel
    EnclosesC b (∑ k ∈ Finset.range K, x k * y k) ∧ (b.rad.IsFin → Normal b.hi b.lo ∧ Normal b.ihi b.ilo) ∧
      (b.rad.IsFin → ∀ k < K, (a k).hi.IsFin ∧ (a k).ihi.IsFin ∧ (a k).rad.IsFin) := by
  classical
  intro b
  have u0 := u_nonneg
  have u1 := u_le
  set ks := keptTerms M (List.range K) a with hks
  have inK : ∀ k ∈ ks, k < K := fun k hk => List.mem_range.1 (List.mem_of_mem_filter hk)
  have tiny : NonNegOrInf float64Pow2Neg1000 := nonNegOrInf_of_fin trivial (zpow_nonneg (by norm_num) _)
  have ma0 := fun k => (mag_C.contract M (a k)).1
  have mc0 := fun k => (mag_C.contract M (c k)).1
  obtain ⟨M0, M1⟩ := fold_lower_zero (l := ks) (f := magStep M a c)
    (g := fun k => (mag_C M (a k)).val * (mag_C M (c k)).val)
    (good := fun k => (mag_C M (a k)).IsFin ∧ (mag_C M (c k)).IsFin)
    fun k _ s hs => ⟨nonNegOrInf_fma_ru M (ma0 k) (mc0 k) hs, fun h => by
      obtain ⟨f1, f2, f3⟩ := fma_ru_isFin_args M h
      have := le_fma_ru_val M h
      exact ⟨f3, ⟨f1, f2⟩, by simp only [magStep]; linarith⟩⟩
  obtain ⟨R0, R1⟩ := fold_lower_zero (l := ks) (f := radStep M a c)
    (g := fun k => (mid_bound M (mag_C M (a k))).val * (c k).rad.val +
      (a k).rad.val * ((mid_bound M (mag_C M (c k))).val + (c k).rad.val))
    (good := fun k => ((a k).rad.IsFin ∧ (c k).rad.IsFin) ∧ (mid_bound M (mag_C M (a k))).IsFin ∧
      (mid_bound M (mag_C M (c k))).IsFin)
    fun k hk s hs => by
      have ra := (ha k (inK k hk)).1
      have rc := (hc k (inK k hk)).1
      refine ⟨nonNegOrInf_fma_ru M (mid_bound.contract M (ma0 k)).1 rc (nonNegOrInf_fma_ru M ra
        (nonNegOrInf_add_ru M (mid_bound.contract M (mc0 k)).1 rc) hs), fun h => ?_⟩
      obtain ⟨f1, f2, f3⟩ := fma_ru_isFin_args M h
      obtain ⟨f4, f5, f6⟩ := fma_ru_isFin_args M f3
      obtain ⟨f7, -⟩ := add_ru_isFin_args M f5
      have h1 := le_fma_ru_val M h
      have h2 := le_fma_ru_val M f3
      have h3 := mul_le_mul_of_nonneg_left (le_add_ru_val M f5) (ra.2 f4)
      exact ⟨f6, ⟨⟨f4, f2⟩, f1, f7⟩, by simp only [radStep]; linarith⟩
  have hb : NonNegOrInf b.rad := by
    change NonNegOrInf (shortRadius _ _ _ _)
    unfold shortRadius
    split_ifs
    · exact nonNegOrInf_zero
    · exact nonNegOrInf_fma_ru M M0 rel.1 (nonNegOrInf_add_ru M R0 tiny)
  by_cases fr : b.rad.IsFin
  swap
  · exact ⟨.of_not_isFin _ hb fr, fun h => absurd h fr, fun h => absurd h fr⟩
  -- both sums are finite
  have F : (ks.foldl (magStep M a c) float64Zero).IsFin ∧ (ks.foldl (radStep M a c) float64Zero).IsFin := by
    have fr' := fr
    change (shortRadius _ _ _ _).IsFin at fr'
    unfold shortRadius at fr'
    split_ifs at fr' with h
    · rw [h.1, h.2]; exact ⟨trivial, trivial⟩
    · obtain ⟨f1, -, f2⟩ := fma_ru_isFin_args M fr'
      exact ⟨f1, (add_ru_isFin_args M f2).1⟩
  obtain ⟨M2, M3⟩ := M1 F.1
  obtain ⟨R2, R3⟩ := R1 F.2
  -- a finite radius: every stored ball of the left factor is finite, those of the skipped terms because they are 0
  have left_fin : ∀ k < K, (a k).hi.IsFin ∧ (a k).ihi.IsFin ∧ (a k).rad.IsFin := fun k hk => by
    have both : (mag_C M (a k)).IsFin ∧ (a k).rad.IsFin := by
      by_cases h : k ∈ ks
      · exact ⟨(M2 k h).1, (R2 k h).1.1⟩
      · have h : mag_C M (a k) = float64Zero ∧ (a k).rad = float64Zero := by
          simpa [hks, keptTerms, hk] using h
        rw [h.1, h.2]; exact ⟨trivial, trivial⟩
    have g := (mag_C.contract M (a k)).2.1 both.1
    exact ⟨g.1, g.2.1, both.2⟩
  set ma : ℕ → ℝ := fun k => (mag_C M (a k)).val with hma
  set mc : ℕ → ℝ := fun k => (mag_C M (c k)).val with hmc
  set ra : ℕ → ℝ := fun k => (a k).rad.val with hra
  set rc : ℕ → ℝ := fun k => (c k).rad.val with hrc
  set A : ℕ → ℝ := fun k => (mid_bound M (mag_C M (a k))).val with hA
  set B : ℕ → ℝ := fun k => (mid_bound M (mag_C M (c k))).val with hB
  have T := fun k (hk : k ∈ ks) => by
    have g1 := (mag_C.contract M (a k)).2.1 (M2 k hk).1
    have g2 := (mag_C.contract M (c k)).2.1 (M2 k hk).2
    exact product_terms (ca := ca) (cb := cb) (ha k (inK k hk)) (hc k (inK k hk)) (R2 k hk).1.1 (R2 k hk).1.2 g1.1 g1.2.1
      g2.1 g2.2.1 (a_real k (inK k hk)) (c_real k (inK k hk)) g1.2.2.1 g2.2.2.1
  have pos : ∀ k ∈ ks, 0 ≤ ma k ∧ 0 ≤ mc k ∧ 0 ≤ ra k ∧ 0 ≤ rc k ∧ (1 + 2 * u) * ma k ≤ A k ∧ (1 + 2 * u) * mc k ≤ B k :=
    fun k hk => ⟨(ma0 k).2 (M2 k hk).1, (mc0 k).2 (M2 k hk).2, (ha k (inK k hk)).1.2 (R2 k hk).1.1,
      (hc k (inK k hk)).1.2 (R2 k hk).1.2, ((mid_bound.contract M (ma0 k)).2.1 (R2 k hk).2.1).2,
      ((mid_bound.contract M (mc0 k)).2.1 (R2 k hk).2.2).2⟩
  -- the skipped terms are 0
  have total : ∑ k ∈ Finset.range K, x k * y k = (ks.map fun k => x k * y k).sum := by
    rw [← sum_range_eq, hks, keptTerms, sum_filter_eq]
    intro k hk h
    have h : mag_C M (a k) = float64Zero ∧ (a k).rad = float64Zero := by simpa using h
    have f : (mag_C M (a k)).IsFin := by rw [h.1]; trivial
    obtain ⟨g1, g2, g3, -⟩ := (mag_C.contract M (a k)).2.1 f
    rw [h.1, val_float64Zero] at g3
    obtain ⟨-, -, -, d1, d2, -⟩ := ball_facts (ha k (List.mem_range.1 hk)) (by rw [h.2]; trivial) g1 g2 g3
    rw [h.2, val_float64Zero] at d1
    rw [mul_zero] at d2
    have e1 := norm_le_zero_iff.1 d1
    rw [norm_le_zero_iff.1 d2, sub_zero] at e1
    rw [e1, zero_mul]
  have re_low : ∀ t ∈ ks.flatMap fun k => reTerms ca cb (a k) (c k), t.Low := fun t ht => by
    obtain ⟨k, hk, ht⟩ := List.mem_flatMap.1 ht; exact ((T k hk).1 t ht).1
  have im_low : ∀ t ∈ ks.flatMap fun k => imTerms ca cb (a k) (c k), t.Low := fun t ht => by
    obtain ⟨k, hk, ht⟩ := List.mem_flatMap.1 ht; exact ((T k hk).2.1 t ht).1
  by_cases hz : ks.foldl (magStep M a c) float64Zero = float64Zero ∧ ks.foldl (radStep M a c) float64Zero = float64Zero
  · -- all terms are 0
    have eb : b = finish M (pair_fma_loop M (ks.flatMap fun k => reTerms ca cb (a k) (c k)))
        (pair_fma_loop M (ks.flatMap fun k => imTerms ca cb (a k) (c k))) float64Zero := by
      change finish M _ _ (shortRadius _ _ _ _) = _
      rw [shortRadius, if_pos hz]
    rw [hz.1, val_float64Zero] at M3
    rw [hz.2, val_float64Zero] at R3
    have zero_of_sum : ∀ g : ℕ → ℝ, (∀ k ∈ ks, 0 ≤ g k) → (ks.map g).sum ≤ 0 → ∀ k ∈ ks, g k = 0 := by
      intro g h0 hs k hk
      have h1 := List.single_le_sum (l := ks.map g) (by
        simp only [List.mem_map]; rintro _ ⟨j, hj, rfl⟩; exact h0 j hj) (g k) (List.mem_map_of_mem hk)
      exact le_antisymm (h1.trans hs) (h0 k hk)
    have z1 := zero_of_sum _ (fun k hk => by obtain ⟨p1, p2, -⟩ := pos k hk; positivity) M3
    have z2 := zero_of_sum _ (fun k hk => by
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pos k hk
      have q1 : 0 ≤ A k := le_trans (by positivity) p5
      have q2 : 0 ≤ B k := le_trans (by positivity) p6
      positivity) R3
    have z3 : ∀ k ∈ ks, x k * y k = 0 := fun k hk => by
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pos k hk
      obtain ⟨-, -, -, -, t6, t7⟩ := T k hk
      have z1 := z1 k hk
      have z2 := z2 k hk
      have h1 : ‖x k * y k - mid (a k) * mid (c k)‖ ≤ 0 := by
        have w0 : 0 ≤ 8200 * u * (((reTerms ca cb (a k) (c k)).map Term.spill).sum +
            ((imTerms ca cb (a k) (c k)).map Term.spill).sum) := by
          have := spill_sum_nonneg (reTerms ca cb (a k) (c k))
          have := spill_sum_nonneg (imTerms ca cb (a k) (c k))
          positivity
        have w1 := mul_le_mul_of_nonneg_right p5 p4
        have w2 := mul_le_mul_of_nonneg_left (add_le_add p6 (le_refl (rc k))) p3
        linarith
      have h2 : ‖mid (a k) * mid (c k)‖ ≤ 0 := t7.trans (by rw [z1, mul_zero])
      have e1 := norm_le_zero_iff.1 h1
      rwa [norm_le_zero_iff.1 h2, sub_zero] at e1
    have sum0 : ∑ k ∈ Finset.range K, x k * y k = 0 := by
      rw [total]
      refine List.sum_eq_zero ?_
      simp only [List.mem_map]
      rintro _ ⟨k, hk, rfl⟩
      exact z3 k hk
    have main := finish_zero M re_low im_low
      (fun t ht => by obtain ⟨k, hk, ht⟩ := List.mem_flatMap.1 ht; exact ((T k hk).1 t ht).2.1)
      (fun t ht => by obtain ⟨k, hk, ht⟩ := List.mem_flatMap.1 ht; exact ((T k hk).2.1 t ht).2.1)
      (fun t ht => by
        obtain ⟨k, hk, ht⟩ := List.mem_flatMap.1 ht
        exact abs_nonpos_iff.1 (((T k hk).1 t ht).2.2.trans (z1 k hk).le))
      (fun t ht => by
        obtain ⟨k, hk, ht⟩ := List.mem_flatMap.1 ht
        exact abs_nonpos_iff.1 (((T k hk).2.1 t ht).2.2.trans (z1 k hk).le))
    rw [eb, sum0]
    exact ⟨main.1, fun _ => main.2, fun _ => left_fin⟩
  -- the general case
  have rb : b.rad = M.fma_ru (ks.foldl (magStep M a c) float64Zero) c_rel
      (M.add_ru (ks.foldl (radStep M a c) float64Zero) float64Pow2Neg1000) := by
    change shortRadius _ _ _ _ = _
    rw [shortRadius, if_neg hz]
  have fr' := fr
  rw [rb] at fr'
  obtain ⟨-, F2, F3⟩ := fma_ru_isFin_args M fr'
  have L1 := le_fma_ru_val M fr'
  have L2 := le_add_ru_val M F3
  rw [← rb] at L1
  rw [show float64Pow2Neg1000.val = 2 ^ (-1000 : ℤ) from rfl] at L2
  have C1 := rel.2 F2
  have X0 := loopFactor_nonneg n
  have hlen : ks.length ≤ K := (List.length_filter_le _ _).trans (by simp)
  have lens : ∀ (f : ℕ → List Term) (w : ℕ), (∀ k, (f k).length = w) → (ks.flatMap f).length ≤ w * K := by
    intro f w hw
    rw [List.length_flatMap, List.map_congr_left fun k _ => hw k, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.mul_comm]
    exact Nat.mul_le_mul_left w hlen
  have main := finish_encloses M (n := n) (r := b.rad) (z := ∑ k ∈ Finset.range K, x k * y k)
    (S := (ks.map fun k => ma k * mc k).sum)
    (P := (ks.map fun k => ((reTerms ca cb (a k) (c k)).map Term.spill).sum +
      ((imTerms ca cb (a k) (c k)).map Term.spill).sum).sum)
    (d := (ks.map fun k => ‖x k * y k - mid (a k) * mid (c k)‖).sum)
    (by rw [hn]; split_ifs <;> omega) ?_ ?_ re_low im_low ?_ ?_ ?_ fr ?_
  · exact ⟨main.1, fun _ => main.2, fun _ => left_fin⟩
  · rw [hn]
    cases ca <;> cases cb
    · exact (lens _ 1 fun k => rfl).trans (by simp)
    · exact (lens _ 1 fun k => rfl).trans (by simp)
    · exact (lens _ 1 fun k => rfl).trans (by simp)
    · exact (lens _ 2 fun k => rfl).trans (by simp)
  · rw [hn]
    cases ca <;> cases cb
    · exact (lens _ 0 fun k => rfl).trans (by simp)
    · exact (lens _ 1 fun k => rfl).trans (by simp)
    · exact (lens _ 1 fun k => rfl).trans (by simp)
    · exact (lens _ 2 fun k => rfl).trans (by simp)
  · rw [sum_flatMap_map, sum_flatMap_map, ← List.sum_map_add]
    exact List.sum_le_sum fun k hk => (T k hk).2.2.1
  · rw [sum_flatMap_map, sum_flatMap_map, ← List.sum_map_add]
  · have value : (⟨((ks.flatMap fun k => reTerms ca cb (a k) (c k)).map Term.value).sum,
        ((ks.flatMap fun k => imTerms ca cb (a k) (c k)).map Term.value).sum⟩ : ℂ) =
        (ks.map fun k => mid (a k) * mid (c k)).sum := by
      rw [sum_flatMap_map, sum_flatMap_map]
      apply Complex.ext
      · rw [sum_re]
        exact congrArg List.sum (List.map_congr_left fun k hk => congrArg Complex.re (T k hk).2.2.2.1)
      · rw [sum_im]
        exact congrArg List.sum (List.map_congr_left fun k hk => congrArg Complex.im (T k hk).2.2.2.1)
    have sub : ∀ (l : List ℕ) (f g : ℕ → ℂ), (l.map f).sum - (l.map g).sum = (l.map fun k => f k - g k).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons k l ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring
    rw [value, total, sub]
    exact norm_sum_le _ _ _ fun k _ => le_rfl
  · have term : ∀ k ∈ ks, ‖x k * y k - mid (a k) * mid (c k)‖ + 8200 * u *
        (((reTerms ca cb (a k) (c k)).map Term.spill).sum + ((imTerms ca cb (a k) (c k)).map Term.spill).sum) ≤
        A k * rc k + ra k * (B k + rc k) := fun k hk => by
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pos k hk
      exact (T k hk).2.2.2.2.1.trans (add_le_add (mul_le_mul_of_nonneg_right p5 p4)
        (mul_le_mul_of_nonneg_left (add_le_add p6 le_rfl) p3))
    have sums := List.sum_le_sum term
    rw [List.sum_map_add, List.sum_map_mul_left] at sums
    have w1 : (1 + u) ^ (n + 2) * loopFactor n * u ^ 2 * (ks.map fun k => ma k * mc k).sum ≤
        c_rel.val * (ks.foldl (magStep M a c) float64Zero).val := by
      refine mul_le_mul C1 M3 (List.sum_nonneg ?_) (le_trans (by positivity) C1)
      simp only [List.mem_map]
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨p1, p2, -⟩ := pos k hk
      positivity
    have w4 : (2 : ℝ) ^ (-1059 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    linarith

/-! From one entry to the threads and the kernels -/

namespace ShortCall
variable (S : ShortCall)

/-- The number of steps for one part of an entry. -/
def steps : ℕ := if S.ca && S.cb then 2 * S.klen else S.klen

/-- The exact entry `(i, j)` of `A B`, or of `A^* B`: then the left factor is the conjugate of the stored entry `X i k`. -/
noncomputable def entry (X Y : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range S.klen, (if S.ca && S.conj_a then starRingEnd ℂ (X i k) else X i k) * Y k j

/-- What the kernels assume about the constant `c_rel` and the number of terms. -/
def ConstantFits : Prop := S.klen ≤ 2047 ∧ NonNegOrInf S.c_rel ∧
  (S.c_rel.IsFin → (1 + u) ^ (S.steps + 2) * loopFactor S.steps * u ^ 2 ≤ S.c_rel.val)

/-- The stored balls enclose the entries `X i k` of the left factor (before the conjugation) and `Y k j` of the right one. -/
def Holds (m : Memory) (a_base b_off : ℤ) (X Y : ℕ → ℕ → ℂ) : Prop :=
  (∀ i < S.nrow, ∀ k < S.klen, Stored S.ca m S.a (a_base + i * S.a_rs + k * S.a_ks) (X i k)) ∧
  ∀ k < S.klen, ∀ j < S.ncol, Stored S.cb m S.b (b_off + k * S.b_ks + j * S.b_cs) (Y k j)

/-- No address that is read belongs to the output with `N` places. -/
def InputApart (N : ℤ) (a_base b_off : ℤ) : Prop :=
  (∀ i < S.nrow, ∀ k < S.klen, ∀ a ∈ S.a.addresses S.ca (a_base + i * S.a_rs + k * S.a_ks),
    S.out.Avoids (S.ca || S.cb) N a) ∧
  ∀ k < S.klen, ∀ j < S.ncol, ∀ a ∈ S.b.addresses S.cb (b_off + k * S.b_ks + j * S.b_cs),
    S.out.Avoids (S.ca || S.cb) N a

/-- All stored balls of row `i` of the left factor (before the conjugation) have finite high words and a finite radius. -/
def LeftFinite (m : Memory) (a_base : ℤ) (i : ℕ) : Prop := ∀ k < S.klen,
  let a := load_as_complex S.ca m S.a (a_base + i * S.a_rs + k * S.a_ks)
  a.hi.IsFin ∧ a.ihi.IsFin ∧ a.rad.IsFin

/-- The ball that the kernels store for entry `(i, j)`. -/
noncomputable def ball (M : ArithModel) (m : Memory) (a_base b_off : ℤ) (i j : ℕ) : ComplexBall :=
  shortBall M S.ca S.cb S.klen (S.left m a_base i) (fun k => S.right m b_off k j) S.c_rel

end ShortCall

private lemma load_real_words (m : Memory) (A : BallArray) (i : ℤ) :
    (load_as_complex false m A i).ihi = float64Zero ∧ (load_as_complex false m A i).ilo = float64Zero := by
  rw [(load_as_complex.contract false m A i).1, if_neg Bool.false_ne_true, (ball_to_complex_R.contract _).1]
  exact ⟨rfl, rfl⟩

private lemma short_entry (M : ArithModel) {S : ShortCall} {m : Memory} {a_base b_off : ℤ} {X Y : ℕ → ℕ → ℂ}
    (fits : S.ConstantFits) (holds : S.Holds m a_base b_off X Y) {i j : ℕ} (hi : i < S.nrow) (hj : j < S.ncol) :
    let b := S.ball M m a_base b_off i j
    EnclosesC b (S.entry X Y i j) ∧ ((S.ca || S.cb) = false → (S.entry X Y i j).im = 0) ∧
      (b.rad.IsFin → Normal b.hi b.lo ∧ Normal b.ihi b.ilo) ∧ (b.rad.IsFin → S.LeftFinite m a_base i) := by
  have left : ∀ k < S.klen, EnclosesC (S.left m a_base i k)
      (if S.ca && S.conj_a then starRingEnd ℂ (X i k) else X i k) := fun k hk => by
    have := (load_as_complex.contract _ _ _ _).2 _ (holds.1 i hi k hk)
    unfold ShortCall.left
    split_ifs
    · exact (ball_conj_C.contract _).2 _ this
    · exact this
  obtain ⟨h1, h2, h3⟩ := shortBall_encloses M (ca := S.ca) (cb := S.cb) (n := S.steps)
    (c := fun k => S.right m b_off k j) (y := fun k => Y k j) fits.1 rfl fits.2 left
    (fun k hk => (load_as_complex.contract _ _ _ _).2 _ (holds.2 k hk j hj))
    (fun k _ h => by
      simp only [ShortCall.left, h, Bool.false_and, if_neg Bool.false_ne_true]
      exact load_real_words _ _ _)
    (fun k _ h => by
      simp only [ShortCall.right, h]
      exact load_real_words _ _ _)
  refine ⟨h1, fun h => ?_, h2, fun fr k hk => ?_⟩
  swap
  · have g := h3 fr k hk
    unfold ShortCall.left at g
    dsimp only at g ⊢
    split_ifs at g
    · rw [(ball_conj_C.contract _).1] at g
      exact ⟨g.1, isFin_neg_iff.1 g.2.1, g.2.2⟩
    · exact g
  obtain ⟨c1, c2⟩ := Bool.or_eq_false_iff.1 h
  rw [ShortCall.entry, ← sum_range_eq, sum_im, sum_range_eq]
  refine Finset.sum_eq_zero fun k hk => ?_
  have e1 := (holds.1 i hi k (Finset.mem_range.1 hk)).im_zero c1
  have e2 := (holds.2 k (Finset.mem_range.1 hk) j hj).im_zero c2
  rw [c1, Bool.false_and, if_neg Bool.false_ne_true, Complex.mul_im, e1, e2]; ring

/-- **`short_product_columns`** (with `short_product_step` and `short_product_store`). At most 2047 terms, `c_rel` large
enough, and the stored balls enclose `X i k` and `Y k j`. Then the thread writes nothing if its column
`j = 128 block_x + thread` is not below `ncol`. Otherwise it stores exactly one ball for each of the at most four rows
`i = 4 block_y + v < nrow`, at place `(out_row0 + i) ncol + j`, and nothing else; this ball encloses entry `(i, j)` of
the product; and if its radius is finite, its words are normal, and all stored balls of row `i` of the left factor have
finite high words and radii. -/
theorem short_product_columns.contract (M : ArithModel) (S : ShortCall) {b_off a_base : ℤ}
    (out_row0 block_x block_y thread : ℕ) {m : Memory} {X Y : ℕ → ℕ → ℂ} (fits : S.ConstantFits)
    (holds : S.Holds m a_base b_off X Y) :
    let j := block_x * 128 + thread
    let writes := short_product_columns M S b_off a_base out_row0 block_x block_y thread m
    (S.ncol ≤ j → writes = []) ∧
    (j < S.ncol → ∃ b : ℕ → ComplexBall,
      writes = ((List.finRange 4).flatMap fun v : Fin 4 => if block_y * 4 + v < S.nrow then
        storeAs (S.ca || S.cb) S.out (((out_row0 + block_y * 4 + v) * S.ncol + j : ℕ) : ℤ) (b (block_y * 4 + v))
        else []) ∧
      ∀ i < S.nrow, EnclosesC (b i) (S.entry X Y i j) ∧ ((S.ca || S.cb) = false → (S.entry X Y i j).im = 0) ∧
        ((b i).rad.IsFin → Normal (b i).hi (b i).lo ∧ Normal (b i).ihi (b i).ilo) ∧
        ((b i).rad.IsFin → S.LeftFinite m a_base i)) := by
  intro j writes
  have e : writes = _ := short_columns_eq M S b_off a_base out_row0 block_x block_y thread m
  refine ⟨fun h => ?_, fun h => ⟨fun i => S.ball M m a_base b_off i j, ?_, fun i hi => short_entry M fits holds hi h⟩⟩
  · rw [e, shortItems, if_pos h]; rfl
  · rw [e, shortItems, if_neg (not_le.2 h), List.flatMap_assoc]
    refine List.flatMap_congr fun v _ => ?_
    by_cases hv : block_y * 4 + v < S.nrow
    · rw [if_pos hv, if_pos hv, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
    · rw [if_neg hv, if_neg hv]; rfl

/-- `short_product_direct`, lines 416-422, started with `blocks_x * blocks_y` blocks of 128 threads. -/
noncomputable irreducible_def short_product_direct (M : ArithModel) (S : ShortCall) (blocks_x blocks_y : ℕ)
    (before : Memory) : Prog Memory :=
  run (fun t : Fin blocks_y × Fin blocks_x × Fin 128 => short_product_columns M S 0 0 0 t.2.1 t.1 t.2.2) before

theorem exists_short_product_direct (M : ArithModel) (S : ShortCall) (blocks_x blocks_y : ℕ) (before : Memory) :
    ∃ after, after ∈ short_product_direct M S blocks_x blocks_y before := by
  rw [short_product_direct_def]; exact exists_run _ _

/-- `short_product_direct_batch`, lines 427-436, with `count` blocks in the third direction, one for each product. -/
noncomputable irreducible_def short_product_direct_batch (M : ArithModel) (S : ShortCall) (a_zs b_zs : ℤ)
    (blocks_x blocks_y count : ℕ) (before : Memory) : Prog Memory :=
  run (fun t : Fin count × Fin blocks_y × Fin blocks_x × Fin 128 => short_product_columns M S (t.1.val * b_zs)
    (t.1.val * a_zs) (t.1.val * S.nrow) t.2.2.1 t.2.1 t.2.2.2) before

theorem exists_short_product_direct_batch (M : ArithModel) (S : ShortCall) (a_zs b_zs : ℤ)
    (blocks_x blocks_y count : ℕ) (before : Memory) :
    ∃ after, after ∈ short_product_direct_batch M S a_zs b_zs blocks_x blocks_y count before := by
  rw [short_product_direct_batch_def]; exact exists_run _ _

/-- Both kernels at once: `count` products; thread `τ` works for product `z τ` in block `(x τ, y τ)`. -/
private lemma short_run (M : ArithModel) {S : ShortCall} {ι : Type} {thread : ι → Memory → Writes} {z y x t : ι → ℕ}
    {count : ℕ} {a_zs b_zs : ℤ} {before after : Memory} {X Y : ℕ → ℕ → ℕ → ℂ} (result : after ∈ run thread before)
    (hthread : ∀ τ m, thread τ m = short_product_columns M S (z τ * b_zs) (z τ * a_zs) (z τ * S.nrow) (x τ) (y τ) (t τ) m)
    (hz : ∀ τ, z τ < count) (ht : ∀ τ, t τ < 128)
    (inj : ∀ σ τ, z σ = z τ → y σ = y τ → x σ = x τ → t σ = t τ → σ = τ)
    (surj : ∀ w < count, ∀ i < S.nrow, ∀ j < S.ncol, ∃ τ, z τ = w ∧ y τ = i / 4 ∧ x τ * 128 + t τ = j)
    (fits : S.ConstantFits) (holds : ∀ w < count, S.Holds before (w * a_zs) (w * b_zs) (X w) (Y w))
    (apart : S.out.Apart (S.ca || S.cb) ((count * S.nrow * S.ncol : ℕ) : ℤ))
    (input : ∀ w < count, S.InputApart ((count * S.nrow * S.ncol : ℕ) : ℤ) (w * a_zs) (w * b_zs)) :
    (∀ w < count, ∀ i < S.nrow, ∀ j < S.ncol, StoredNormal (S.ca || S.cb) after S.out
      (((w * S.nrow + i) * S.ncol + j : ℕ) : ℤ) (S.entry (X w) (Y w) i j)) ∧
    (∀ a, S.out.Avoids (S.ca || S.cb) ((count * S.nrow * S.ncol : ℕ) : ℤ) a → after a = before a) ∧
    ∀ w < count, ∀ i < S.nrow, ∀ j < S.ncol, (load_as_complex (S.ca || S.cb) after S.out.toRead
      (((w * S.nrow + i) * S.ncol + j : ℕ) : ℤ)).rad.IsFin → S.LeftFinite before (w * a_zs) i := by
  set N : ℤ := ((count * S.nrow * S.ncol : ℕ) : ℤ) with hN
  let items := fun τ => shortItems M S (z τ * b_zs) (z τ * a_zs) (z τ * S.nrow) (x τ) (y τ) (t τ)
  let place : ι → Set ℤ := fun τ => {p | x τ * 128 + t τ < S.ncol ∧
    ∃ i < S.nrow, i / 4 = y τ ∧ p = (((z τ * S.nrow + i) * S.ncol + (x τ * 128 + t τ) : ℕ) : ℤ)}
  -- the elements of `items`
  have mem : ∀ τ m p, p ∈ items τ m ↔ x τ * 128 + t τ < S.ncol ∧ ∃ i < S.nrow, i / 4 = y τ ∧
      p = ((((z τ * S.nrow + i) * S.ncol + (x τ * 128 + t τ) : ℕ) : ℤ),
        S.ball M m (z τ * a_zs) (z τ * b_zs) i (x τ * 128 + t τ)) := by
    intro τ m p
    change p ∈ shortItems _ _ _ _ _ _ _ _ _ ↔ _
    unfold shortItems
    split_ifs with h
    · simp only [List.not_mem_nil, false_iff]; exact fun h' => absurd h'.1 (not_lt.2 h)
    · rw [List.mem_flatMap]
      constructor
      · rintro ⟨v, -, hv⟩
        split_ifs at hv with h1
        · rw [List.mem_singleton] at hv
          exact ⟨not_le.1 h, _, h1, by omega, by rw [hv, Nat.add_assoc]; rfl⟩
        · simp at hv
      · rintro ⟨-, i, hi, h1, rfl⟩
        have e : y τ * 4 + i % 4 = i := by omega
        refine ⟨⟨i % 4, by omega⟩, List.mem_finRange _, ?_⟩
        dsimp only
        rw [if_pos (by omega), List.mem_singleton, Nat.add_assoc, e]; rfl
  have own : ∀ τ m, ∀ p ∈ items τ m, p.1 ∈ place τ ∧ 0 ≤ p.1 ∧ p.1 < N := by
    intro τ m p hp
    obtain ⟨h1, i, hi, h2, rfl⟩ := (mem τ m p).1 hp
    exact ⟨⟨h1, i, hi, h2, rfl⟩, by positivity, Int.ofNat_lt.2 (place_lt h1 (place_lt hi (hz τ)))⟩
  have different : ∀ σ τ p, p ∈ place σ → p ∈ place τ → σ = τ := by
    rintro σ τ p ⟨h1, i, hi, h2, h3⟩ ⟨h4, j, hj, h5, h6⟩
    obtain ⟨e1, e2⟩ := unique_div h1 h4 (Int.ofNat_inj.1 (h3.symm.trans h6))
    obtain ⟨e3, e4⟩ := unique_div hi hj e1
    obtain ⟨e5, e6⟩ := unique_div (ht σ) (ht τ) e2
    exact inj σ τ e3 (by rw [← h2, ← h5, e4]) e5 e6
  have once : ∀ τ, ∀ p ∈ items τ before, ∀ q ∈ items τ before, p.1 = q.1 → p = q := by
    intro τ p hp q hq h
    obtain ⟨h1, i, hi, h2, rfl⟩ := (mem τ _ p).1 hp
    obtain ⟨h4, j, hj, h5, rfl⟩ := (mem τ _ q).1 hq
    obtain ⟨e1, -⟩ := unique_div h1 h4 (Int.ofNat_inj.1 h)
    obtain ⟨-, rfl⟩ := unique_div hi hj e1
    rfl
  have reads : ∀ τ m, (∀ a, (∀ σ, σ ≠ τ → ∀ i ∈ place σ, 0 ≤ i → i < N →
      a ∉ S.out.toRead.addresses (S.ca || S.cb) i) → m a = before a) → items τ m = items τ before := by
    intro τ m hm
    have hm' : ∀ a, S.out.Avoids (S.ca || S.cb) N a → m a = before a :=
      fun a ha => hm a fun s _ i _ h0 h1 => ha i h0 h1
    change shortItems _ _ _ _ _ _ _ _ _ = shortItems _ _ _ _ _ _ _ _ _
    unfold shortItems
    split_ifs with h
    · rfl
    refine List.flatMap_congr fun v _ => ?_
    split_ifs with hv
    · rw [shortBall_congr M fun k hk => ⟨?_, ?_⟩]
      · unfold ShortCall.left
        rw [load_congr fun a ha => hm' a ((input _ (hz τ)).1 _ hv k hk a ha)]
      · unfold ShortCall.right
        exact load_congr fun a ha => hm' a ((input _ (hz τ)).2 k hk _ (not_le.1 h) a ha)
    · rfl
  obtain ⟨r1, r2⟩ := run_separate apart (items := items)
    (fun τ m => (hthread τ m).trans (short_columns_eq M S _ _ _ _ _ _ m)) own different once reads result
  have written : ∀ w < count, ∀ i < S.nrow, ∀ j < S.ncol, ∀ v ∈ storeAs (S.ca || S.cb) S.out
      (((w * S.nrow + i) * S.ncol + j : ℕ) : ℤ) (S.ball M before (w * a_zs) (w * b_zs) i j), after v.1 = v.2 := by
    intro w hw i hi j hj
    obtain ⟨τ, h1, h2, h3⟩ := surj w hw i hi j hj
    refine r1 τ (_, S.ball M before (w * a_zs) (w * b_zs) i j) ((mem τ before _).2 ⟨by omega, i, hi, h2.symm, ?_⟩)
    rw [h1, h3]
  refine ⟨fun w hw i hi j hj => ?_, fun a ha => r2 a fun τ p hp => ?_, fun w hw i hi j hj fr => ?_⟩
  · obtain ⟨b1, b2, b3, -⟩ := short_entry M fits (holds w hw) hi hj
    exact storedNormal_of_writes (written w hw i hi j hj) b1 b2 b3
  · obtain ⟨-, h0, h1⟩ := own τ _ p hp
    exact ha _ h0 h1
  · rw [rad_of_writes (written w hw i hi j hj)] at fr
    exact (short_entry M fits (holds w hw) hi hj).2.2.2 fr

/-- **`short_product_direct`.** At most 2047 terms, `c_rel` large enough, stored balls that enclose the entries of both
factors, an output that overlaps neither itself nor the input, and enough blocks. Then, whatever the order of the
threads: 1. place `i ncol + j` of the output holds a ball that encloses entry `(i, j)` of `A B` or `A^* B`; if its radius
is finite, its words are normal. 2. No other address is changed. 3. If the radius of entry `(i, j)` is finite, then all
stored balls of row `i` of the left factor have finite high words and radii. Nothing of this kind holds for the right
factor, because terms with a zero ball on the left are skipped. -/
theorem short_product_direct.contract (M : ArithModel) (S : ShortCall) {blocks_x blocks_y : ℕ} {before after : Memory}
    {X Y : ℕ → ℕ → ℂ} (result : after ∈ short_product_direct M S blocks_x blocks_y before)
    (grid : S.ncol ≤ 128 * blocks_x ∧ S.nrow ≤ 4 * blocks_y) (fits : S.ConstantFits) (holds : S.Holds before 0 0 X Y)
    (apart : S.out.Apart (S.ca || S.cb) ((S.nrow * S.ncol : ℕ) : ℤ))
    (input : S.InputApart ((S.nrow * S.ncol : ℕ) : ℤ) 0 0) :
    (∀ i < S.nrow, ∀ j < S.ncol,
      StoredNormal (S.ca || S.cb) after S.out ((i * S.ncol + j : ℕ) : ℤ) (S.entry X Y i j)) ∧
    (∀ a, S.out.Avoids (S.ca || S.cb) ((S.nrow * S.ncol : ℕ) : ℤ) a → after a = before a) ∧
    ∀ i < S.nrow, ∀ j < S.ncol, (load_as_complex (S.ca || S.cb) after S.out.toRead
      ((i * S.ncol + j : ℕ) : ℤ)).rad.IsFin → S.LeftFinite before 0 i := by
  rw [short_product_direct_def] at result
  have main := short_run M (S := S) (count := 1) (a_zs := 0) (b_zs := 0) (z := fun _ => 0) (y := fun τ => τ.1)
    (x := fun τ => τ.2.1) (t := fun τ => τ.2.2) (X := fun _ => X) (Y := fun _ => Y) result
    (fun τ m => by simp) (fun _ => Nat.one_pos) (fun τ => τ.2.2.2)
    (fun σ τ _ h1 h2 h3 => Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
    (fun w hw i hi j hj => ⟨(⟨i / 4, by omega⟩, ⟨j / 128, by omega⟩, ⟨j % 128, by omega⟩), by omega, rfl, by
      dsimp only; omega⟩)
    fits (fun w _ => by simpa using holds) (by simpa using apart) (fun w _ => by simpa using input)
  obtain ⟨m1, m2, m3⟩ := main
  refine ⟨fun i hi j hj => ?_, fun a ha => m2 a (by simpa using ha), fun i hi j hj => ?_⟩
  · have := m1 0 Nat.one_pos i hi j hj
    rwa [Nat.zero_mul, Nat.zero_add] at this
  · have := m3 0 Nat.one_pos i hi j hj
    rwa [Nat.zero_mul, Nat.zero_add, mul_zero] at this

/-- **`short_product_direct_batch`.** As `short_product_direct`, for `count` products of matrices of the same shape. The
matrices of product `w` begin at the places `w a_zs` and `w b_zs`. Place `(w nrow + i) ncol + j` of the output then
holds a ball that encloses entry `(i, j)` of product `w`; if its radius is finite, all stored balls of row `i` of left
factor `w` have finite high words and radii. -/
theorem short_product_direct_batch.contract (M : ArithModel) (S : ShortCall) {a_zs b_zs : ℤ}
    {blocks_x blocks_y count : ℕ} {before after : Memory} {X Y : ℕ → ℕ → ℕ → ℂ}
    (result : after ∈ short_product_direct_batch M S a_zs b_zs blocks_x blocks_y count before)
    (grid : S.ncol ≤ 128 * blocks_x ∧ S.nrow ≤ 4 * blocks_y) (fits : S.ConstantFits)
    (holds : ∀ w < count, S.Holds before (w * a_zs) (w * b_zs) (X w) (Y w))
    (apart : S.out.Apart (S.ca || S.cb) ((count * S.nrow * S.ncol : ℕ) : ℤ))
    (input : ∀ w < count, S.InputApart ((count * S.nrow * S.ncol : ℕ) : ℤ) (w * a_zs) (w * b_zs)) :
    (∀ w < count, ∀ i < S.nrow, ∀ j < S.ncol, StoredNormal (S.ca || S.cb) after S.out
      (((w * S.nrow + i) * S.ncol + j : ℕ) : ℤ) (S.entry (X w) (Y w) i j)) ∧
    (∀ a, S.out.Avoids (S.ca || S.cb) ((count * S.nrow * S.ncol : ℕ) : ℤ) a → after a = before a) ∧
    ∀ w < count, ∀ i < S.nrow, ∀ j < S.ncol, (load_as_complex (S.ca || S.cb) after S.out.toRead
      (((w * S.nrow + i) * S.ncol + j : ℕ) : ℤ)).rad.IsFin → S.LeftFinite before (w * a_zs) i := by
  rw [short_product_direct_batch_def] at result
  exact short_run M (z := fun τ => τ.1) (y := fun τ => τ.2.1) (x := fun τ => τ.2.2.1) (t := fun τ => τ.2.2.2) result
    (fun _ _ => rfl) (fun τ => τ.1.2) (fun τ => τ.2.2.2.2)
    (fun σ τ h0 h1 h2 h3 => Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))))
    (fun w hw i hi j hj => ⟨(⟨w, hw⟩, ⟨i / 4, by omega⟩, ⟨j / 128, by omega⟩, ⟨j % 128, by omega⟩), rfl, rfl, by
      dsimp only; omega⟩)
    fits holds apart input

/-- One real product `1 * 1`: the factors at the addresses 0 and 1, the output from address 10 on. -/
noncomputable def shortExample : ShortCall where
  ca := false
  cb := false
  a := ⟨0, none, none⟩
  a_rs := 1
  a_ks := 1
  conj_a := false
  b := ⟨1, none, none⟩
  b_ks := 1
  b_cs := 1
  nrow := 1
  ncol := 1
  klen := 1
  c_rel := float64One
  out := ⟨10, 11, 12⟩

private lemma shortExample_fits : shortExample.ConstantFits := by
  have u1 := u_le
  have u0 := u_nonneg
  refine ⟨by simp [shortExample], nonNegOrInf_of_fin trivial (by simp [shortExample, val_float64One]), fun _ => ?_⟩
  simp only [shortExample, ShortCall.steps, Bool.false_and, if_neg Bool.false_ne_true, val_float64One, loopFactor]
  have : (1 + u) ^ (1 + 2) ≤ 2 := steps_le_two (by norm_num)
  have : u ^ 2 ≤ 1 / 100 := by nlinarith
  have : (1 + u) ^ (1 + 2) * u ^ 2 ≤ 2 * (1 / 100) := by gcongr
  push_cast
  linarith

private lemma shortExample_holds : shortExample.Holds (onesBelow 2) 0 0 (fun _ _ => 1) fun _ _ => 1 := by
  have one : ∀ p : ℤ, 0 ≤ p → p < 2 → Encloses (load_rball (onesBelow 2) ⟨p, none, none⟩ 0) 1 := fun p h0 h1 => by
    rw [load_rball_def]
    simp only [onesBelow, readOr0, Option.elim, add_zero, if_pos (And.intro h0 h1)]
    simpa [val_float64One] using encloses_point (h := float64One) trivial
  constructor <;> intro i hi k hk <;> simp only [shortExample, Nat.lt_one_iff] at hi hk <;> subst hi hk <;>
    refine ⟨?_, rfl⟩
  · simpa [shortExample] using one 0 le_rfl (by norm_num)
  · simpa [shortExample] using one 1 (by norm_num) (by norm_num)

private lemma shortExample_apart : shortExample.out.Apart (shortExample.ca || shortExample.cb) 1 ∧
    shortExample.InputApart 1 0 0 := by
  refine ⟨by simp [shortExample, OutArray.Apart, ApartRange], ?_⟩
  constructor <;> intro i hi k hk a ha i' h0 h1 <;> simp only [shortExample, Nat.lt_one_iff] at hi hk <;> subst hi hk <;>
    simp [shortExample, BallArray.addresses, OutArray.toRead] at ha ⊢ <;> omega

/-- The assumptions of the three contracts for short products can hold together. -/
example (M : ArithModel) {after : Memory} (h : after ∈ short_product_direct M shortExample 1 1 (onesBelow 2)) :
    StoredNormal false after ⟨10, 11, 12⟩ 0 1 := by
  have := (short_product_direct.contract M shortExample h (by simp [shortExample]) shortExample_fits shortExample_holds
    (by simpa [shortExample] using shortExample_apart.1) (by simpa [shortExample] using shortExample_apart.2)).1 0
      (by simp [shortExample]) 0 (by simp [shortExample])
  simpa [shortExample, ShortCall.entry] using this

example (M : ArithModel) := short_product_columns.contract M shortExample 0 0 0 0 shortExample_fits shortExample_holds

example (M : ArithModel) {after : Memory}
    (h : after ∈ short_product_direct_batch M shortExample 0 0 1 1 1 (onesBelow 2)) :
    StoredNormal false after ⟨10, 11, 12⟩ 0 1 := by
  have := (short_product_direct_batch.contract M shortExample h (by simp [shortExample]) shortExample_fits
    (fun w _ => by simpa using shortExample_holds) (by simpa [shortExample] using shortExample_apart.1)
    (fun w _ => by simpa [shortExample] using shortExample_apart.2)).1 0 Nat.one_pos 0 (by simp [shortExample]) 0
      (by simp [shortExample])
  simpa [shortExample, ShortCall.entry] using this

/-! ### Addition of a scaled matrix to a stored matrix -/

/-- The arguments of `accumulate_kernel`. `cb` (fixed when the kernel is compiled) says whether the matrix `b` is complex.
The lists `rows` and `cols` may be missing; they stand outside the memory of numbers. -/
structure AccumulateCall where
  cb : Bool
  target : OutArray
  ld : ℤ
  rows : Option (ℕ → ℤ)
  cols : Option (ℕ → ℤ)
  b : BallArray
  s0 : ℤ
  s1 : ℤ
  conj_b : Bool
  mq : ℕ
  nq : ℕ
  f : ComplexBall
  f_kind : ℤ

namespace AccumulateCall
variable (A : AccumulateCall)

/-- The row of the target for row `i` of `b`. -/
def row (i : ℕ) : ℤ := A.rows.elim (i : ℤ) fun l => l i
/-- The column of the target for column `j` of `b`. -/
def col (j : ℕ) : ℤ := A.cols.elim (j : ℤ) fun l => l j
/-- The place of the target that belongs to entry `(i, j)` of `b`, line 462. -/
def place (i j : ℕ) : ℤ := A.row i * A.ld + A.col j

/-- The ball of entry `(i, j)`, lines 453-454. -/
noncomputable def load (m : Memory) (i j : ℕ) : ComplexBall :=
  let x := load_as_complex A.cb m A.b (i * A.s0 + j * A.s1)
  if A.cb && A.conj_b then ball_conj_C x else x

/-- The ball times the factor, lines 456-461. -/
noncomputable def scale (M : ArithModel) (keepLow : Bool) (x : ComplexBall) : ComplexBall :=
  if A.f_kind = 0 then ball_mul_CC M x A.f
  else if A.f_kind = 1 then ball_mul_CR M x (ball_re_C A.f)
  else if A.f_kind = 3 then ball_scale2_C M keepLow x A.f.hi
  else x

end AccumulateCall

open Classical in
/-- One thread of `accumulate_kernel`, lines 449-463; `tq` is its number. -/
noncomputable def accumulate_thread (M : ArithModel) (keepLow : Bool) (A : AccumulateCall) (tq : ℕ) (m : Memory) :
    Writes :=
  if A.mq * A.nq ≤ tq then [] else
  let i := tq / A.nq
  let j := tq % A.nq
  let x := A.load m i j
  if mag_C M x = float64Zero ∧ x.rad = float64Zero then [] else
  let x := A.scale M keepLow x
  store_ball_C A.target (A.place i j) (ball_add_CC M (load_cball m A.target.toRead (A.place i j)) x)

/-- `accumulate_kernel`, lines 445-464, started with `blocks` blocks of 128 threads. `keepLow` is the switch of
`scaled_low_part`. -/
noncomputable irreducible_def accumulate_kernel (M : ArithModel) (keepLow : Bool) (A : AccumulateCall) (blocks : ℕ)
    (before : Memory) : Prog Memory :=
  run (fun t : Fin blocks × Fin 128 => accumulate_thread M keepLow A (t.1 * 128 + t.2)) before

theorem exists_accumulate_kernel (M : ArithModel) (keepLow : Bool) (A : AccumulateCall) (blocks : ℕ) (before : Memory) :
    ∃ after, after ∈ accumulate_kernel M keepLow A blocks before := by
  rw [accumulate_kernel_def]; exact exists_run _ _

/-- The kind of the factor fits the exact factor `φ`: real for kind 1, `±2^j` and equal to the first number for kind 3,
and 1 for every kind that is not 0, 1 or 3. -/
def AccumulateCall.KindFits (A : AccumulateCall) (φ : ℂ) : Prop :=
  (A.f_kind = 1 → φ.im = 0) ∧ (A.f_kind = 3 → IsPow2Float64 A.f.hi ∧ φ = A.f.hi.val) ∧
  (A.f_kind ≠ 0 → A.f_kind ≠ 1 → A.f_kind ≠ 3 → φ = 1)

/-- The exact number that entry `(i, j)` contributes: `X i j`, or its conjugate. -/
noncomputable def AccumulateCall.entry (A : AccumulateCall) (X : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  if A.cb && A.conj_b then starRingEnd ℂ (X i j) else X i j

private lemma scale_encloses (M : ArithModel) (keepLow : Bool) {A : AccumulateCall} {x : ComplexBall} {z φ : ℂ}
    (kind : A.KindFits φ) (factor : EnclosesC A.f φ) (h : EnclosesC x z) :
    EnclosesC (A.scale M keepLow x) (φ * z) := by
  unfold AccumulateCall.scale
  split_ifs with h0 h1 h3
  · rw [mul_comm]; exact (ball_mul_CC.contract M x A.f).1 z φ h factor
  · have e : ((φ.re : ℝ) : ℂ) = φ := Complex.ext (by simp) (by simp [kind.1 h1])
    have := (ball_mul_CR.contract M x (ball_re_C A.f)).1 z φ.re h ((ball_re_C.contract A.f).2 φ factor)
    rwa [e, mul_comm] at this
  · obtain ⟨p, e⟩ := kind.2.1 h3
    rw [e]; exact (ball_scale2_C.contract M keepLow x p).1 z h
  · rw [kind.2.2 h0 h1 h3, one_mul]; exact h

/-- A ball with high words 0 and radius 0 encloses only 0. -/
private lemma eq_zero_of_zero_ball (M : ArithModel) {a : ComplexBall} {x : ℂ} (h : EnclosesC a x)
    (h0 : mag_C M a = float64Zero ∧ a.rad = float64Zero) : x = 0 := by
  have f : (mag_C M a).IsFin := by rw [h0.1]; trivial
  obtain ⟨g1, g2, g3, -⟩ := (mag_C.contract M a).2.1 f
  rw [h0.1, val_float64Zero] at g3
  obtain ⟨-, -, -, d1, d2, -⟩ := ball_facts h (by rw [h0.2]; trivial) g1 g2 g3
  rw [h0.2, val_float64Zero] at d1
  rw [mul_zero] at d2
  have e1 := norm_le_zero_iff.1 d1
  rwa [norm_le_zero_iff.1 d2, sub_zero] at e1

/-- A real or complex ball that is loaded with high words 0 and radius 0. -/
def StoredZero (cplx : Bool) (m : Memory) (A : BallArray) (i : ℤ) : Prop :=
  let x := load_as_complex cplx m A i
  x.hi = float64Zero ∧ x.ihi = float64Zero ∧ x.rad = float64Zero

private lemma eq_zero_of_val {h : Float64Val} (f : h.IsFin) (v : h.val = 0) : h = float64Zero := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin f
  obtain rfl : x = 0 := v
  rfl

/-- If the test of line 455 skips an entry, this entry is stored as 0. -/
private lemma storedZero_of_skip (M : ArithModel) (A : AccumulateCall) {m : Memory} {i j : ℕ}
    (h : mag_C M (A.load m i j) = float64Zero ∧ (A.load m i j).rad = float64Zero) :
    StoredZero A.cb m A.b (i * A.s0 + j * A.s1) := by
  have key : ∀ y : ComplexBall, mag_C M y = float64Zero → y.hi = float64Zero ∧ y.ihi = float64Zero := by
    intro y hy
    obtain ⟨g1, g2, g3, -⟩ := (mag_C.contract M y).2.1 (by rw [hy]; trivial)
    rw [hy, val_float64Zero] at g3
    have a1 := abs_nonneg y.hi.val
    have a2 := abs_nonneg y.ihi.val
    exact ⟨eq_zero_of_val g1 (abs_eq_zero.1 (by linarith)), eq_zero_of_val g2 (abs_eq_zero.1 (by linarith))⟩
  unfold AccumulateCall.load at h
  dsimp only at h
  split_ifs at h with c
  · obtain ⟨k1, k2⟩ := key _ h.1
    have k3 := h.2
    rw [(ball_conj_C.contract _).1] at k1 k2 k3
    refine ⟨k1, ?_, k3⟩
    change (load_as_complex A.cb m A.b (i * A.s0 + j * A.s1)).ihi.neg = float64Zero at k2
    rcases e : (load_as_complex A.cb m A.b (i * A.s0 + j * A.s1)).ihi with ⟨v, hv⟩ | _ | _ | _ <;> rw [e] at k2
    · have : (Float64Val.finite v hv).neg.val = 0 := by rw [k2, val_float64Zero]
      exact eq_zero_of_val trivial (neg_eq_zero.1 this)
    all_goals simp [Float64Val.neg, float64Zero] at k2
  · obtain ⟨k1, k2⟩ := key _ h.1
    exact ⟨k1, k2, h.2⟩

/-- **`accumulate_kernel`.** The target has `nrows` rows of length `ld`. The balls of `b` enclose `X i j`, the ball `f`
encloses `φ`, and its kind fits. The rows of the lists are different and lie in the target, and so do the columns. The
target overlaps neither itself nor `b`. There are enough threads. Then, whatever the order of the threads: 1. if the place
of `(row i, col j)` enclosed `T` *at least in the weaker sense*, then afterwards it encloses `T + φ X'` in the weaker sense,
where `X'` is `X i j` or its conjugate; 2. it does so in the full sense if entry `(i, j)` of `b` is not stored as 0, or if
the old ball enclosed `T` in the full sense; 3. all addresses of other places are unchanged; 4. so are those of
`(row i, col j)` if entry `(i, j)` of `b` is stored with high words 0 and radius 0. Conclusions 1 and 2 hold for each place
by itself: nothing is assumed there about the balls at the other places of the target. -/
theorem accumulate_kernel.contract (M : ArithModel) (keepLow : Bool) (A : AccumulateCall) {blocks : ℕ}
    {before after : Memory} (result : after ∈ accumulate_kernel M keepLow A blocks before)
    (grid : A.mq * A.nq ≤ 128 * blocks) {nrows : ℤ} {T : ℤ → ℤ → ℂ} {X : ℕ → ℕ → ℂ} {φ : ℂ}
    (summand : ∀ i < A.mq, ∀ j < A.nq, Stored A.cb before A.b (i * A.s0 + j * A.s1) (X i j))
    (factor : EnclosesC A.f φ) (kind : A.KindFits φ)
    (rows_range : ∀ i < A.mq, 0 ≤ A.row i ∧ A.row i < nrows) (cols_range : ∀ j < A.nq, 0 ≤ A.col j ∧ A.col j < A.ld)
    (rows_different : ∀ i < A.mq, ∀ i' < A.mq, A.row i = A.row i' → i = i')
    (cols_different : ∀ j < A.nq, ∀ j' < A.nq, A.col j = A.col j' → j = j')
    (apart : A.target.Apart true (nrows * A.ld))
    (input : ∀ i < A.mq, ∀ j < A.nq, ∀ a ∈ A.b.addresses A.cb (i * A.s0 + j * A.s1),
      A.target.Avoids true (nrows * A.ld) a) :
    (∀ i < A.mq, ∀ j < A.nq, EnclosesLow (load_cball before A.target.toRead (A.place i j)) (T (A.row i) (A.col j)) →
      EnclosesLow (load_cball after A.target.toRead (A.place i j)) (T (A.row i) (A.col j) + φ * A.entry X i j)) ∧
    (∀ i < A.mq, ∀ j < A.nq, EnclosesLow (load_cball before A.target.toRead (A.place i j)) (T (A.row i) (A.col j)) →
        ¬ StoredZero A.cb before A.b (i * A.s0 + j * A.s1) ∨
          Stored true before A.target.toRead (A.place i j) (T (A.row i) (A.col j)) →
      Stored true after A.target.toRead (A.place i j) (T (A.row i) (A.col j) + φ * A.entry X i j)) ∧
    (∀ a, (∀ i < A.mq, ∀ j < A.nq, a ∉ A.target.toRead.addresses true (A.place i j)) → after a = before a) ∧
    (∀ i < A.mq, ∀ j < A.nq, StoredZero A.cb before A.b (i * A.s0 + j * A.s1) →
      ∀ a ∈ A.target.toRead.addresses true (A.place i j), after a = before a) := by
  classical
  rw [accumulate_kernel_def] at result
  have node : ∀ {q : ℕ}, q < A.mq * A.nq → q / A.nq < A.mq ∧ q % A.nq < A.nq := by
    intro q hq
    have h2 : 0 < A.nq := Nat.pos_of_ne_zero fun h => by simp [h] at hq
    exact ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ h2⟩
  have place_range : ∀ i < A.mq, ∀ j < A.nq, 0 ≤ A.place i j ∧ A.place i j < nrows * A.ld := by
    intro i hi j hj
    obtain ⟨r0, r1⟩ := rows_range i hi
    obtain ⟨c0, c1⟩ := cols_range j hj
    have h1 := mul_nonneg r0 (c0.trans c1.le)
    have h2 := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.2 r1) (c0.trans c1.le)
    unfold AccumulateCall.place
    constructor
    · linarith
    · linarith
  have place_inj : ∀ i < A.mq, ∀ j < A.nq, ∀ i' < A.mq, ∀ j' < A.nq, A.place i j = A.place i' j' → i = i' ∧ j = j' := by
    intro i hi j hj i' hi' j' hj' h
    obtain ⟨c0, c1⟩ := cols_range j hj
    obtain ⟨d0, d1⟩ := cols_range j' hj'
    have e1 := congrArg (· / A.ld) h
    have e2 := congrArg (· % A.ld) h
    have l0 : A.ld ≠ 0 := by omega
    simp only [AccumulateCall.place, add_comm _ (A.col _), Int.add_mul_ediv_right _ _ l0, Int.add_mul_emod_self_right,
      Int.ediv_eq_zero_of_lt c0 c1, Int.ediv_eq_zero_of_lt d0 d1, Int.emod_eq_of_lt c0 c1, Int.emod_eq_of_lt d0 d1,
      zero_add] at e1 e2
    exact ⟨rows_different i hi i' hi' e1, cols_different j hj j' hj' e2⟩
  -- the ball that is stored for entry `(i, j)`, and when it is stored
  let new := fun (m : Memory) (i j : ℕ) =>
    ball_add_CC M (load_cball m A.target.toRead (A.place i j)) (A.scale M keepLow (A.load m i j))
  let skip := fun (m : Memory) (i j : ℕ) => mag_C M (A.load m i j) = float64Zero ∧ (A.load m i j).rad = float64Zero
  let num := fun t : Fin blocks × Fin 128 => t.1.val * 128 + t.2.val
  let items : Fin blocks × Fin 128 → Memory → List (ℤ × ComplexBall) := fun t m =>
    if A.mq * A.nq ≤ num t then [] else if skip m (num t / A.nq) (num t % A.nq) then [] else
      [(A.place (num t / A.nq) (num t % A.nq), new m (num t / A.nq) (num t % A.nq))]
  let place : Fin blocks × Fin 128 → Set ℤ := fun t =>
    {p | num t < A.mq * A.nq ∧ p = A.place (num t / A.nq) (num t % A.nq)}
  have mem : ∀ t m p, p ∈ items t m → num t < A.mq * A.nq ∧ ¬ skip m (num t / A.nq) (num t % A.nq) ∧
      p = (A.place (num t / A.nq) (num t % A.nq), new m (num t / A.nq) (num t % A.nq)) := by
    intro t m p hp
    simp only [items] at hp
    split_ifs at hp with h1 h2
    · simp at hp
    · simp at hp
    · exact ⟨not_le.1 h1, h2, List.mem_singleton.1 hp⟩
  have writes : ∀ t m, accumulate_thread M keepLow A (t.1 * 128 + t.2) m =
      (items t m).flatMap fun x => storeAs true A.target x.1 x.2 := by
    intro t m
    simp only [accumulate_thread, items, num, skip, new]
    split_ifs <;> simp [storeAs]
  have own : ∀ t m, ∀ p ∈ items t m, p.1 ∈ place t ∧ 0 ≤ p.1 ∧ p.1 < nrows * A.ld := by
    intro t m p hp
    obtain ⟨h1, -, rfl⟩ := mem t m p hp
    exact ⟨⟨h1, rfl⟩, place_range _ (node h1).1 _ (node h1).2⟩
  have num_inj : ∀ s t, num s = num t → s = t := by
    intro s t h
    obtain ⟨e1, e2⟩ := unique_div s.2.2 t.2.2 h
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  have different : ∀ s t p, p ∈ place s → p ∈ place t → s = t := by
    rintro s t p ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨e1, e2⟩ := place_inj _ (node h1).1 _ (node h1).2 _ (node h3).1 _ (node h3).2 (h2.symm.trans h4)
    apply num_inj
    rw [← Nat.div_add_mod (num s) A.nq, ← Nat.div_add_mod (num t) A.nq, e1, e2]
  have once : ∀ t, ∀ p ∈ items t before, ∀ q ∈ items t before, p.1 = q.1 → p = q := by
    intro t p hp q hq _
    rw [(mem t _ p hp).2.2, (mem t _ q hq).2.2]
  have loadT : ∀ m i, load_as_complex true m A.target.toRead i = load_cball m A.target.toRead i := fun m i => by
    rw [(load_as_complex.contract _ _ _ _).1, if_pos rfl]
  have reads : ∀ t m, (∀ a, (∀ s, s ≠ t → ∀ i ∈ place s, 0 ≤ i → i < nrows * A.ld →
      a ∉ A.target.toRead.addresses true i) → m a = before a) → items t m = items t before := by
    intro t m hm
    by_cases h : A.mq * A.nq ≤ num t
    · simp only [items, if_pos h]
    obtain ⟨n1, n2⟩ := node (not_le.1 h)
    have e1 : A.load m (num t / A.nq) (num t % A.nq) = A.load before (num t / A.nq) (num t % A.nq) := by
      unfold AccumulateCall.load
      rw [load_congr fun a ha => hm a fun s _ i _ h0 h1 => input _ n1 _ n2 a ha i h0 h1]
    have e2 : load_cball m A.target.toRead (A.place (num t / A.nq) (num t % A.nq)) =
        load_cball before A.target.toRead (A.place (num t / A.nq) (num t % A.nq)) := by
      rw [← loadT, ← loadT]
      refine load_congr fun a ha => hm a fun s hs i hi h0 h1 hai => hs ?_
      obtain ⟨p0, p1⟩ := place_range _ n1 _ n2
      have := address_place apart h0 h1 p0 p1 hai ha
      exact different s t i hi ⟨not_le.1 h, this⟩
    simp only [items, skip, new, e1, e2]
  obtain ⟨r1, r2⟩ := run_separate apart writes own different once reads result
  -- the thread of an entry
  have thread : ∀ i < A.mq, ∀ j < A.nq, ∃ t, num t < A.mq * A.nq ∧ num t / A.nq = i ∧ num t % A.nq = j := by
    intro i hi j hj
    have h1 : i * A.nq + j < A.mq * A.nq := place_lt hj hi
    obtain ⟨t, ht⟩ := thread_number (lt_of_lt_of_le h1 grid)
    refine ⟨t, by simp only [num, ht]; exact h1, ?_, ?_⟩ <;> simp only [num, ht]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  -- a skipped entry
  have skipped : ∀ i < A.mq, ∀ j < A.nq, skip before i j →
      ∀ a ∈ A.target.toRead.addresses true (A.place i j), after a = before a := by
    intro i hi j hj h a ha
    refine r2 a fun t p hp hap => ?_
    obtain ⟨h1, h2, h3⟩ := mem t _ p hp
    rw [h3] at hap
    obtain ⟨n1, n2⟩ := node h1
    obtain ⟨p0, p1⟩ := place_range i hi j hj
    obtain ⟨q0, q1⟩ := place_range _ n1 _ n2
    obtain ⟨e1, e2⟩ := place_inj i hi j hj _ n1 _ n2 (address_place apart p0 p1 q0 q1 ha hap)
    exact h2 (e1 ▸ e2 ▸ h)
  have loaded : ∀ i < A.mq, ∀ j < A.nq, EnclosesC (A.load before i j) (A.entry X i j) := by
    intro i hi j hj
    have := (load_as_complex.contract _ _ _ _).2 _ (summand i hi j hj)
    unfold AccumulateCall.load AccumulateCall.entry
    split_ifs
    · exact (ball_conj_C.contract _).2 _ this
    · exact this
  -- the ball after the call: the old one for a skipped entry, otherwise a sum
  have kept : ∀ i < A.mq, ∀ j < A.nq, skip before i j →
      load_cball after A.target.toRead (A.place i j) = load_cball before A.target.toRead (A.place i j) ∧
      T (A.row i) (A.col j) + φ * A.entry X i j = T (A.row i) (A.col j) := by
    intro i hi j hj h
    refine ⟨?_, by rw [eq_zero_of_zero_ball M (loaded i hi j hj) h, mul_zero, add_zero]⟩
    rw [← loadT, ← loadT]; exact load_congr (skipped i hi j hj h)
  have changed : ∀ i < A.mq, ∀ j < A.nq,
      EnclosesLow (load_cball before A.target.toRead (A.place i j)) (T (A.row i) (A.col j)) → ¬ skip before i j →
      EnclosesC (load_cball after A.target.toRead (A.place i j)) (T (A.row i) (A.col j) + φ * A.entry X i j) := by
    intro i hi j hj target h
    obtain ⟨t, h1, h2, h3⟩ := thread i hi j hj
    have : (A.place i j, new before i j) ∈ items t before := by
      simp only [items, if_neg (not_le.2 h1), h2, h3, if_neg h, List.mem_singleton]
    have := r1 t _ this
    simp only [storeAs, if_true] at this
    have := (store_ball_C.contract _ _ _).2 after this
    rw [this]
    exact (ball_add_CC.contract M _ _).1 _ _ target
      (enclosesLow_of_encloses (scale_encloses M keepLow kind factor (loaded i hi j hj)))
  refine ⟨fun i hi j hj target => ?_, fun i hi j hj target full => ?_, fun a ha => r2 a fun t p hp => ?_,
    fun i hi j hj ⟨h1, h2, h3⟩ => skipped i hi j hj ?_⟩
  · by_cases h : skip before i j
    · obtain ⟨e1, e2⟩ := kept i hi j hj h
      rw [e1, e2]; exact target
    · exact enclosesLow_of_encloses (changed i hi j hj target h)
  · simp only [Stored, if_true] at full ⊢
    by_cases h : skip before i j
    · obtain ⟨e1, e2⟩ := kept i hi j hj h
      rw [e1, e2]
      exact full.resolve_left fun n => n (storedZero_of_skip M A h)
    · exact changed i hi j hj target h
  · obtain ⟨h1, -, h3⟩ := mem t _ p hp
    rw [h3]
    exact ha _ (node h1).1 _ (node h1).2
  · have z : ∀ y : ComplexBall, y.hi = float64Zero → y.ihi = float64Zero → mag_C M y = float64Zero := fun y a1 a2 =>
      (mag_C.contract M y).2.2 (by rw [a1]; trivial) (by rw [a2]; trivial) (by rw [a1, val_float64Zero])
        (by rw [a2, val_float64Zero])
    simp only [skip, AccumulateCall.load]
    split_ifs
    · rw [(ball_conj_C.contract _).1]
      refine ⟨z _ h1 ?_, h3⟩
      change (load_as_complex A.cb before A.b (i * A.s0 + j * A.s1)).ihi.neg = _
      rw [show (load_as_complex A.cb before A.b (i * A.s0 + j * A.s1)).ihi = float64Zero from h2]
      simp [Float64Val.neg, float64Zero]
    · exact ⟨z _ h1 h2, h3⟩

/-- A target with one place from address 10 on, `b` with the number 1 at address 0, and the factor 2 of kind 3. -/
noncomputable def accumulateExample : AccumulateCall where
  cb := false
  target := ⟨10, 12, 14⟩
  ld := 1
  rows := none
  cols := none
  b := ⟨0, none, none⟩
  s0 := 1
  s1 := 1
  conj_b := false
  mq := 1
  nq := 1
  f := ⟨.finite 2 isFloat64_two, float64Zero, float64Zero, float64Zero, float64Zero⟩
  f_kind := 3

/-- The assumptions of `accumulate_kernel.contract` can hold together: `0 + 2 * 1`. -/
example (M : ArithModel) {after : Memory} (h : after ∈ accumulate_kernel M false accumulateExample 1 (onesBelow 1)) :
    Stored true after ⟨10, some 12, some 14⟩ 0 2 := by
  have point : ∀ v : Float64Val, v.IsFin → EnclosesC ⟨v, float64Zero, float64Zero, float64Zero, float64Zero⟩ v.val :=
    fun v hv => by
      have := (ball_to_complex_R.contract _).2 _ (encloses_point hv)
      rwa [(ball_to_complex_R.contract _).1] at this
  have full : ∀ i < accumulateExample.mq, ∀ j < accumulateExample.nq, EnclosesC (load_cball (onesBelow 1)
      accumulateExample.target.toRead (accumulateExample.place i j)) 0 := by
    intro i hi j hj
    simp only [accumulateExample, Nat.lt_one_iff] at hi hj
    subst hi hj
    rw [load_cball_def]
    simpa [accumulateExample, AccumulateCall.place, AccumulateCall.row, AccumulateCall.col, OutArray.toRead, onesBelow,
      readOr0, val_float64Zero] using point float64Zero trivial
  have := (accumulate_kernel.contract M false accumulateExample h (nrows := 1) (T := fun _ _ => 0) (X := fun _ _ => 1)
    (φ := 2) (by simp [accumulateExample]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1 0 (by simp [accumulateExample]) 0
      (by simp [accumulateExample]) (enclosesLow_of_encloses (full 0 (by simp [accumulateExample]) 0
        (by simp [accumulateExample]))) (Or.inr (full 0 (by simp [accumulateExample]) 0 (by simp [accumulateExample])))
  · simpa [accumulateExample, AccumulateCall.entry, AccumulateCall.place, AccumulateCall.row, AccumulateCall.col,
      OutArray.toRead] using this
  · intro i hi j hj
    simp only [accumulateExample, Nat.lt_one_iff] at hi hj
    subst hi hj
    refine ⟨?_, rfl⟩
    rw [load_rball_def]
    simpa [accumulateExample, onesBelow, readOr0, val_float64One] using encloses_point (h := float64One) trivial
  · exact point (.finite 2 isFloat64_two) trivial
  · refine ⟨by simp [accumulateExample], fun _ => ⟨⟨1, 1, by simpa using isFloat64_two, Or.inl rfl, ?_⟩, rfl⟩,
      fun _ _ h => absurd rfl h⟩
    simp [accumulateExample]
  · simp [accumulateExample, AccumulateCall.row]
  · simp [accumulateExample, AccumulateCall.col]
  · simp [accumulateExample]
  · simp [accumulateExample]
  · simp [accumulateExample, OutArray.Apart, ApartRange]
  · intro i hi j hj a ha i' h0 h1
    simp only [accumulateExample, Nat.lt_one_iff] at hi hj
    subst hi hj
    simp [accumulateExample, BallArray.addresses, OutArray.toRead] at ha ⊢
    omega

end arith.kernels.balls

#print axioms arith.kernels.balls.pair_sum.contract
#print axioms arith.kernels.balls.pair_prod.contract
#print axioms arith.kernels.balls.pair_fma_unnormalised.contract
#print axioms arith.kernels.balls.mag_R.contract
#print axioms arith.kernels.balls.mag_C.contract
#print axioms arith.kernels.balls.mid_bound.contract
#print axioms arith.kernels.balls.ball_bound_R.contract
#print axioms arith.kernels.balls.ball_neg_R.contract
#print axioms arith.kernels.balls.ball_neg_C.contract
#print axioms arith.kernels.balls.ball_conj_C.contract
#print axioms arith.kernels.balls.ball_times_i_R.contract
#print axioms arith.kernels.balls.ball_times_i_C.contract
#print axioms arith.kernels.balls.ball_re_R.contract
#print axioms arith.kernels.balls.ball_re_C.contract
#print axioms arith.kernels.balls.ball_im.contract
#print axioms arith.kernels.balls.ball_to_complex_C.contract
#print axioms arith.kernels.balls.ball_to_complex_R.contract
#print axioms arith.kernels.balls.ball_add_RR.contract
#print axioms arith.kernels.balls.ball_add_CC.contract
#print axioms arith.kernels.balls.ball_add_CR.contract
#print axioms arith.kernels.balls.ball_add_RC.contract
#print axioms arith.kernels.balls.product_radius.contract
#print axioms arith.kernels.balls.ball_mul_RR.contract
#print axioms arith.kernels.balls.ball_mul_CR.contract
#print axioms arith.kernels.balls.ball_mul_RC.contract
#print axioms arith.kernels.balls.ball_mul_CC.contract
#print axioms arith.kernels.balls.scaled_low_part.contract
#print axioms arith.kernels.balls.ball_scale2_R.contract
#print axioms arith.kernels.balls.ball_scale2_C.contract
#print axioms arith.kernels.balls.ball_inv.contract
#print axioms arith.kernels.balls.ball_widen.contract
#print axioms arith.kernels.balls.load_rball.contract
#print axioms arith.kernels.balls.load_cball.contract
#print axioms arith.kernels.balls.load_as_complex.contract
#print axioms arith.kernels.balls.store_ball_R.contract
#print axioms arith.kernels.balls.store_ball_C.contract
#print axioms arith.kernels.balls.band_kernel.contract
#print axioms arith.kernels.balls.short_product_columns.contract
#print axioms arith.kernels.balls.short_product_direct.contract
#print axioms arith.kernels.balls.short_product_direct_batch.contract
#print axioms arith.kernels.balls.accumulate_kernel.contract
