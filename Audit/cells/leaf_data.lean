import Audit.Common.Prog
import Audit.cells.charges
import NSOrbit.Proofs.Rnd221Main

/-!
# `cells/leaf_data.py`: the numbers `y` of a leaf

Page: `leaf_data.md`. Here: `CellBlock.yg` and `CellBlock.yg_split`.

A `ShiftNumbers` holds, for one shift `d` with `|l + d| ≤ top`, the suprema `σ` (`sS`) and `γ` (`sG`) and the length
`η` of the pair (`eta`). Which shifts are in the list is glue. `cs` says whether Python's `sum` is compensated (both
cases are covered). `K9` and `UP` are the constants `kappa9` and `UP` of the supporting definitions.

`yg` rests on `RND-221` (a), `yg_split` on `RND-221` (b).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a Common cells.budgets cells.charges

namespace cells.leaf_data

/-! ### `CellBlock.yg` -/

/-- `CellBlock.yg`, lines 137-145: the three numbers for the shifts `on`. -/
noncomputable def CellBlock.yg (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (on : List ShiftNumbers) :
    Float64Val × Float64Val × Float64Val :=
  ((ygSums cs on).1.eval M L, (ygSums cs on).2.1.eval M L, (ygSums cs on).2.2.eval M L)

/-- Without shifts a number is 0. -/
private lemma empty_sum (M : ArithModel) (L : ArithLibsV5) (cs : Bool) :
    (pySum cs [] * NSOrbit.Rnd3a.UP).eval M L = float64Zero := by
  have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
  have s : (pySum cs []).eval M L = float64Zero := by
    cases cs
    · exact z
    · change (FloatExpr.ifNonzero 0 (0 + 0) 0).eval M L = _
      rw [FloatExpr.eval, z]
      exact if_neg (fun h => h rfl)
  change M.mul_rn ((pySum cs []).eval M L) (NSOrbit.Rnd3a.UP.eval M L) = _
  rw [s, old_UP]
  exact mul_rn_zero_left M (UP_val M).1

/-- `few`: at most 16 values of `|d|`, test at `cells/suprema.py:117`. `values`: `σ`, `γ` from `cell_suprema`, the
length positive (section `_lengths`). `in_range`: no product underflows or overflows and no sum overflows; supplier:
the rerun, `checks/underflow.py:137-140`, and the limits of `checks/side_conditions.py:616-622`. -/
theorem CellBlock.yg.contract (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) (cs : Bool)
    (on : List ShiftNumbers) (few : on.length ≤ 32)
    (values : ∀ d ∈ on, d.sS.IsFin ∧ 0 ≤ d.sS.val ∧ d.sG.IsFin ∧ 0 ≤ d.sG.val ∧ 0 < d.eta.val)
    (in_range : (ygSums cs on).1.InRange M L ∧ (ygSums cs on).2.1.InRange M L ∧ (ygSums cs on).2.2.InRange M L) :
    let y := CellBlock.yg M L cs on
    let k9 : ℝ := 3 / Real.sqrt 8
    (y.1.IsFin ∧ y.2.1.IsFin ∧ y.2.2.IsFin) ∧
    (on.map fun d => d.sS.val).sum ≤ y.1.val ∧
    k9 * (on.map fun d => d.sG.val * d.eta.val).sum ≤ y.2.1.val ∧
    k9 * (on.map fun d => d.sG.val / d.eta.val).sum ≤ y.2.2.val ∧
    (on = [] → y = (float64Zero, float64Zero, float64Zero)) := by
  intro y k9
  obtain ⟨r1, r2, r3⟩ := in_range
  have hon : ∀ d ∈ on, d.sS.IsFin ∧ 0 ≤ d.sS.val ∧ d.sG.IsFin ∧ 0 ≤ d.sG.val ∧ d.eta.IsFin ∧ 0 < d.eta.val := by
    intro d hd
    obtain ⟨a, b, c, e, f⟩ := values d hd
    have ef : d.eta.IsFin := by
      revert f
      cases d.eta <;> simp [Float64Val.val, Float64Val.IsFin]
    exact ⟨a, b, c, e, ef, f⟩
  obtain ⟨o1, o2, o3⟩ := NSOrbit.rnd_221.1 M L cs on hL few hon r1 r2 r3
  refine ⟨⟨NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r1, NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r2,
    NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r3⟩, o1, o2, o3, fun e => ?_⟩
  subst e
  exact Prod.ext (empty_sum M L cs) (Prod.ext (empty_sum M L cs) (empty_sum M L cs))

/-- The hypotheses of `yg.contract` hold for one shift with `σ = γ = 0` and length 1. -/
example : ∃ (M : ArithModel) (L : ArithLibsV5) (on : List ShiftNumbers), OutsideFactsV5 M L ∧ on ≠ [] ∧
    on.length ≤ 32 ∧ (∀ d ∈ on, d.sS.IsFin ∧ 0 ≤ d.sS.val ∧ d.sG.IsFin ∧ 0 ≤ d.sG.val ∧ 0 < d.eta.val) ∧
    ∀ cs, (ygSums cs on).1.InRange M L ∧ (ygSums cs on).2.1.InRange M L ∧ (ygSums cs on).2.2.InRange M L := by
  obtain ⟨M, L, hL⟩ := NSOrbit.outside_v5_witness
  have z0 := Z_zero M L
  have zh := Z_held M L float64Zero rfl
  have one : (FloatExpr.held float64One).InRange M L ∧ ((FloatExpr.held float64One).eval M L).IsFin ∧
      ((FloatExpr.held float64One).eval M L).val ≠ 0 :=
    ⟨isFin_float64One, isFin_float64One, show (1 : ℝ) ≠ 0 from one_ne_zero⟩
  have k := kappa9_inRange M L hL
  have kg : Z M L (kappa9 * FloatExpr.held float64Zero) := Z_mul_right zh k.1 k.2.1
  have U := UP_inRange M L
  have sum : ∀ (cs : Bool) (t : FloatExpr), Z M L t → (pySum cs [t] * NSOrbit.Rnd3a.UP).InRange M L := by
    intro cs t ht
    have s : Z M L (pySum cs [t]) := by
      cases cs
      · exact Z_add z0 ht
      · have a : Z M L (0 + t) := Z_add z0 ht
        have c : Z M L (.ifAbsGe 0 t (0 - (0 + t) + t) (t - (0 + t) + 0)) := by
          have p : Z M L (0 - (0 + t) + t) := Z_add (Z_sub z0 a) ht
          have q : Z M L (t - (0 + t) + 0) := Z_add (Z_sub ht a) z0
          refine ⟨⟨z0.1, ht.1, ?_⟩, ?_⟩
          · split_ifs
            exacts [p.1, q.1]
          · rw [FloatExpr.eval]
            split_ifs
            exacts [p.2, q.2]
        have e : Z M L (0 + .ifAbsGe 0 t (0 - (0 + t) + t) (t - (0 + t) + 0)) := Z_add z0 c
        exact Z_ifNonzero e a
    exact (Z_mul_left s U.1 U.2).1
  refine ⟨M, L, [⟨float64Zero, float64Zero, float64One⟩], hL, List.cons_ne_nil _ _, by simp, ?_, fun cs => ?_⟩
  · intro d hd
    rw [List.mem_singleton] at hd
    subst hd
    exact ⟨isFin_float64Zero, val_float64Zero.ge, isFin_float64Zero, val_float64Zero.ge,
      show (0 : ℝ) < 1 from one_pos⟩
  · exact ⟨sum cs _ zh, sum cs _ (Z_mul_left kg one.1 one.2.1), sum cs _ (Z_div kg one.1 one.2.1 one.2.2)⟩

/-! ### `CellBlock.yg_split` -/

/-- `total` of `yg_split`, line 152, one entry: the rounded sum of the two numbers, times the rounded `1 + 2^-50`. -/
noncomputable def total_entry (M : ArithModel) (a b : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn a b) (M.add_rn (lit M 1) (lit M (2 ^ (-50 : ℤ))))

/-- `CellBlock.yg_split`, lines 147-156: `(total, near)`. `near_on` and `far_on` are the near and the far shifts.
The test of line 155 is `split_bounds_sums`, exact arithmetic (the old proposition `SplitBoundsSums`); the program
keeps one verdict for each `l`, since the numbers depend only on the cell and on `l` (glue). -/
noncomputable def CellBlock.yg_split (M : ArithModel) (L : ArithLibsV5) (cs : Bool)
    (near_on far_on : List ShiftNumbers) :
    Prog ((Float64Val × Float64Val × Float64Val) × (Float64Val × Float64Val × Float64Val)) := do
  let near := CellBlock.yg M L cs near_on
  let far := CellBlock.yg M L cs far_on
  let total := (total_entry M near.1 far.1, total_entry M near.2.1 far.2.1, total_entry M near.2.2 far.2.2)
  Prog.require (SplitBoundsSums total near near_on far_on)
  pure (total, near)

theorem CellBlock.yg_split.exists_result (M : ArithModel) (L : ArithLibsV5) (cs : Bool) :
    ∃ r, r ∈ CellBlock.yg_split M L cs [] [] := by
  have y0 : CellBlock.yg M L cs [] = (float64Zero, float64Zero, float64Zero) :=
    Prod.ext (empty_sum M L cs) (Prod.ext (empty_sum M L cs) (empty_sum M L cs))
  have c : (M.add_rn (lit M 1) (lit M (2 ^ (-50 : ℤ)))).IsFin := by
    have a := lit_small M (x := 1) zero_le_one one_le_two
    have p : (0 : ℝ) < 2 ^ (-50 : ℤ) := zpow_pos two_pos _
    have q : (2 : ℝ) ^ (-50 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
    have b := lit_small M p.le (q.trans one_le_two)
    have r1 : M.rn 1 = 1 := rn_one M
    have r2 : M.rn (2 ^ (-50 : ℤ)) ≤ 1 := rn_le_of_le M isFloat64Unbounded_one q
    have r3 : 0 ≤ M.rn (2 ^ (-50 : ℤ)) := rn_nonneg M p.le
    rw [add_rn_finite M a.1 b.1, a.2, b.2, r1]
    refine (roundRNVal_isFin_iff M).2 (abs_rn_le_omegaMax M ?_)
    rw [abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) two_le_omegaMax
  have t0 : total_entry M float64Zero float64Zero = float64Zero := by
    unfold total_entry
    rw [add_rn_zero_zero]
    exact mul_rn_zero_left M c
  have test : SplitBoundsSums (float64Zero, float64Zero, float64Zero) (float64Zero, float64Zero, float64Zero) [] [] := by
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
      ⟨val_float64Zero.ge, val_float64Zero.ge, val_float64Zero.ge⟩, ?_, ?_⟩ <;>
    simp [BoundsSums, val_float64Zero]
  refine ⟨_, (), ?_, rfl⟩
  change SplitBoundsSums _ _ _ _
  simp only [y0, t0]
  exact test

theorem CellBlock.yg_split.contract (M : ArithModel) (L : ArithLibsV5) (cs : Bool)
    (near_on far_on : List ShiftNumbers)
    -- `γ` from `cell_suprema`, the length positive (section `_lengths`)
    (values : ∀ d ∈ near_on ++ far_on, 0 ≤ d.sG.val ∧ 0 ≤ d.eta.val)
    {r : (Float64Val × Float64Val × Float64Val) × (Float64Val × Float64Val × Float64Val)}
    (hr : r ∈ CellBlock.yg_split M L cs near_on far_on) :
    let total := r.1
    let near := r.2
    let k9 : ℝ := 3 / Real.sqrt 8
    (total.1.IsFin ∧ total.2.1.IsFin ∧ total.2.2.IsFin ∧ near.1.IsFin ∧ near.2.1.IsFin ∧ near.2.2.IsFin) ∧
    (0 ≤ near.1.val ∧ 0 ≤ near.2.1.val ∧ 0 ≤ near.2.2.val) ∧
    ((near_on.map fun d => d.sS.val).sum ≤ near.1.val ∧
      k9 * (near_on.map fun d => d.sG.val * d.eta.val).sum ≤ near.2.1.val ∧
      k9 * (near_on.map fun d => d.sG.val / d.eta.val).sum ≤ near.2.2.val) ∧
    ((far_on.map fun d => d.sS.val).sum ≤ total.1.val - near.1.val ∧
      k9 * (far_on.map fun d => d.sG.val * d.eta.val).sum ≤ total.2.1.val - near.2.1.val ∧
      k9 * (far_on.map fun d => d.sG.val / d.eta.val).sum ≤ total.2.2.val - near.2.2.val) ∧
    (((near_on ++ far_on).map fun d => d.sS.val).sum ≤ total.1.val ∧
      k9 * ((near_on ++ far_on).map fun d => d.sG.val * d.eta.val).sum ≤ total.2.1.val ∧
      k9 * ((near_on ++ far_on).map fun d => d.sG.val / d.eta.val).sum ≤ total.2.2.val) := by
  obtain ⟨_, test, rfl⟩ := hr
  intro total near k9
  have test' : SplitBoundsSums total near near_on far_on := test
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := NSOrbit.rnd_221.2 total near near_on far_on test' values
  refine ⟨test'.1, test'.2.1, ⟨o1, o2, o3⟩, ⟨o4, o5, o6⟩, ?_, ?_, ?_⟩
  all_goals rw [List.map_append, List.sum_append]
  · linarith
  · rw [mul_add]; linarith
  · rw [mul_add]; linarith

end cells.leaf_data
