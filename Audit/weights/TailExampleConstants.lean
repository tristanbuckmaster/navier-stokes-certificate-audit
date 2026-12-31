import Audit.weights.TailExamplesBase

/-!
# `weights/tail.py`: the assumptions of `constants.contract` hold together

One data set, and the run that the contract speaks of.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common
open scoped Classical

namespace weights.tail.tail_tests

open PW

namespace Ex

/-! ### `constants.contract` -/

/-- All assumptions of `constants.contract` hold for one cell with `t_lo = 0` and the three sums 0, the run has a
result, and the three numbers and the products with `MARGIN` are finite and watched. -/
theorem constants_example (M : ArithModel) : ∃ (C : CGlobal) (cell : CCell) (r : Float64Val × Float64Val × Float64Val),
    (∀ _ : Unit, CellOk M C cell) ∧ (C.L0.IsFin ∧ 0 < C.L0.val) ∧ (C.two.IsFin ∧ 0 < C.two.val) ∧
    (C.Omega1.IsFin ∧ 0 < C.Omega1.val) ∧ (M.mul_rn C.two C.Omega1).IsFin ∧
    r ∈ constants M C (fun _ : Unit => cell) ∧ r.1.IsFin ∧ r.2.1.IsFin ∧ r.2.2.IsFin ∧
    (∀ a, (r.1 = M.mul_rn a (NSOrbit.Rnd5a.margin M) ∧ a.IsFin ∧ a.val = 0) →
      (FE.mul (.f a) (.f (NSOrbit.Rnd5a.margin M))).Kept M) := by
  have z : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, val_float64Zero⟩
  have o : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, val_float64One⟩
  have g0 : In M (.f float64Zero) 0 0 := leaf z.1 z.2
  have g1 : In M (.f float64One) 1 1 := leaf o.1 o.2
  have mg := margin_facts M
  have mm : In M (.f (NSOrbit.Rnd5a.margin M)) (NSOrbit.Rnd5a.margin M).val (NSOrbit.Rnd5a.margin M).val :=
    leaf mg.1 rfl
  have mg0 : 0 ≤ (NSOrbit.Rnd5a.margin M).val :=
    le_trans (add_nonneg zero_le_one (mul_nonneg (by norm_num) u_nonneg)) mg.2.1
  let ball : _root_.MidRad .real := (float64Zero, float64Zero)
  let cell : CCell := ⟨float64Zero, float64Zero, fun _ => ball, fun _ => ball, fun _ => float64Zero,
    fun _ => float64Zero, fun _ => float64Zero⟩
  let C : CGlobal := ⟨float64One, float64One, float64One⟩
  have up : Good (weights.functions.real_upper M ball) := by
    have tiny : |(1 : ℝ) / 10 ^ 300| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ one_le_omegaMax
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have tv := lit_val M tiny
    have t0 : 0 ≤ (lit M (1 / 10 ^ 300)).val := by rw [tv.2]; exact rn_nonneg M (by positivity)
    have small : |(1 : ℝ) / 10 ^ 15| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ one_le_omegaMax
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have sv := lit_val M small
    have s1 : (lit M (1 / 10 ^ 15)).val ≤ 1 := by
      rw [sv.2]
      refine rn_le_of_le M isFloat64Unbounded_one ?_
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have s0 : 0 ≤ (lit M (1 / 10 ^ 15)).val := by rw [sv.2]; exact rn_nonneg M (by positivity)
    have zz : In M (.add (.f float64Zero) (.f float64Zero)) 0 0 := add g0 g0 0 0 f0 f0 (by norm_num) (by norm_num)
    have z3 : In M (.add (.add (.f float64Zero) (.f float64Zero)) (.f float64Zero)) 0 0 :=
      add zz g0 0 0 f0 f0 (by norm_num) (by norm_num)
    have fac : In M (.add (.f float64One) (.f (lit M (1 / 10 ^ 15)))) 1 2 :=
      add g1 (show In M (.f (lit M (1 / 10 ^ 15))) 0 1 from ⟨trivial, sv.1, s0, s1⟩) 1 2 f1 f2 (by norm_num)
        (by norm_num)
    have pr : In M (.mul (.add (.add (.f float64Zero) (.f float64Zero)) (.f float64Zero))
        (.add (.f float64One) (.f (lit M (1 / 10 ^ 15))))) 0 0 :=
      mul z3 fac 0 0 f0 f0 le_rfl zero_le_one (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
    have f : (M.add_rn ((FE.mul (.add (.add (.f float64Zero) (.f float64Zero)) (.f float64Zero))
        (.add (.f float64One) (.f (lit M (1 / 10 ^ 15))))).ev M) (lit M (1 / 10 ^ 300))).IsFin ∧
        0 ≤ (M.add_rn ((FE.mul (.add (.add (.f float64Zero) (.f float64Zero)) (.f float64Zero))
          (.add (.f float64One) (.f (lit M (1 / 10 ^ 15))))).ev M) (lit M (1 / 10 ^ 300))).val := by
      have e := add_rn_finite M pr.2.1 tv.1
      have v : ((FE.mul (.add (.add (.f float64Zero) (.f float64Zero)) (.f float64Zero))
          (.add (.f float64One) (.f (lit M (1 / 10 ^ 15))))).ev M).val = 0 := le_antisymm pr.2.2.2 pr.2.2.1
      rw [v, zero_add] at e
      have r := of_round M f0 (isFloat64_val tv.1) t0 le_rfl
      rw [e]; exact ⟨r.1, r.2.1⟩
    exact f
  have mz : ∀ (a b : FE), In M a 1 1 → In M b 0 0 → In M (.mul a b) 0 0 := fun a b ha hb =>
    mul ha hb 0 0 f0 f0 zero_le_one le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
  have zm : ∀ (a b : FE) (v : ℝ), 0 ≤ v → In M a v v → In M b 0 0 → In M (.mul a b) 0 0 := fun a b v v0 ha hb =>
    mul ha hb 0 0 f0 f0 v0 le_rfl (by rw [mul_zero]) (by rw [mul_zero]) (Or.inr rfl)
  have sOne : In M (.f (sOf M float64Zero)) 1 1 := by
    have h : In M (.sub (.f float64One) (.f float64Zero)) 1 1 := sub g1 g0 1 1 f1 f1 (by norm_num) (by norm_num)
    exact leaf h.2.1 (le_antisymm h.2.2.2 h.2.2.1)
  have upl : In M (.f (weights.functions.real_upper M ball)) (weights.functions.real_upper M ball).val
      (weights.functions.real_upper M ball).val := leaf up.1 rfl
  have zz : In M (.mul (.f float64Zero) (.f float64Zero)) 0 0 :=
    mul g0 g0 0 0 f0 f0 le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr rfl)
  have uz : In M (.mul (.f (weights.functions.real_upper M ball)) (.f float64Zero)) 0 0 := zm _ _ _ up.2 upl g0
  have ss := mul sOne sOne 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have e1 : In M (epsE M cell true) 0 0 := mz _ _ sOne uz
  have e2 : In M (epsE M cell false) 0 0 := mz _ _ sOne uz
  have g1' : ∀ j, In M (gradE M C cell j) 0 0 := fun _ =>
    div (mz _ _ ss zz) g1 0 0 f0 f0 le_rfl one_pos (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have one2 := mul g1 g1 1 1 f1 f1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
  have m' : ∀ j, In M (muE M C cell j) 0 0 := fun _ =>
    div (mz _ _ ss uz) one2 0 0 f0 f0 le_rfl one_pos (by rw [zero_div]) (by rw [zero_div]) (Or.inr rfl)
  have sides : ∀ f : Bool → FE, (∀ j, In M (f j) 0 0) → In M (sidesE f) 0 0 := fun f h =>
    add (add g0 (h true) 0 0 f0 f0 (by norm_num) (by norm_num)) (h false) 0 0 f0 f0 (by norm_num) (by norm_num)
  have S1 := sides (epsE M cell) (fun j => by cases j; exacts [e2, e1])
  have S2 := sides (gradE M C cell) g1'
  have S3 := sides (muE M C cell) m'
  have ok : CellOk M C cell :=
    { t := ⟨z.1, z.2.ge, by change float64Zero.val ≤ 1; rw [z.2]; norm_num⟩, eps := fun _ => up, mu := fun _ => up,
      G := fun _ => ⟨z.1, z.2.ge⟩, sup := fun _ => ⟨z.1, z.2.ge⟩, msup := fun _ => ⟨z.1, z.2.ge⟩,
      k1 := ⟨S1.1, S1.2.1⟩, k2 := ⟨S2.1, S2.2.1⟩, k3 := ⟨S3.1, S3.2.1⟩ }
  have mem : ∀ e : FE, e.ev M ∈ cellMax (fun _ : Unit => e.ev M) := fun e =>
    Prog.mem_any.2 fun _ _ _ => le_rfl
  have zero_mul_margin : ∀ a : Float64Val, a.IsFin → a.val = 0 →
      In M (.mul (.f a) (.f (NSOrbit.Rnd5a.margin M))) 0 0 := fun a af a0 =>
    mul (leaf af a0) mm 0 0 f0 f0 le_rfl mg0 (by rw [zero_mul]) (by rw [zero_mul]) (Or.inr rfl)
  have v0 : ∀ e : FE, In M e 0 0 → (e.ev M).val = 0 := fun e h => le_antisymm h.2.2.2 h.2.2.1
  refine ⟨C, cell, (M.mul_rn ((sidesE (epsE M cell)).ev M) (NSOrbit.Rnd5a.margin M),
      M.mul_rn ((sidesE (gradE M C cell)).ev M) (NSOrbit.Rnd5a.margin M),
      M.mul_rn ((sidesE (muE M C cell)).ev M) (NSOrbit.Rnd5a.margin M)), fun _ => ok, ⟨o.1, by change 0 < float64One.val; rw [o.2]; norm_num⟩,
    ⟨o.1, by change 0 < float64One.val; rw [o.2]; norm_num⟩,
    ⟨o.1, by change 0 < float64One.val; rw [o.2]; norm_num⟩, one2.2.1,
    Prog.mem_bind.2 ⟨_, mem (sidesE (epsE M cell)), Prog.mem_bind.2 ⟨_, mem (sidesE (gradE M C cell)),
      Prog.mem_bind.2 ⟨_, mem (sidesE (muE M C cell)), Prog.mem_pure.2 rfl⟩⟩⟩,
    (zero_mul_margin _ S1.2.1 (v0 _ S1)).2.1, (zero_mul_margin _ S2.2.1 (v0 _ S2)).2.1,
    (zero_mul_margin _ S3.2.1 (v0 _ S3)).2.1, fun a h => (zero_mul_margin a h.2.1 h.2.2).1⟩

end Ex

end weights.tail.tail_tests
