import Audit.cells.charges
import Audit.cells.SumUpper
import Batteries.Tactic.OpenPrivate

/-!
# The charges of `cells/charges.py` are at most `10^305`

Page: `charges.md`, "Computes" of `deactivated_charges`. `charges_table.contract` (`suprema_stage.lean`) asks
`d1`, `d2`, `d3 ≤ 10^305`, and `CellBlock._mode.contract` (`LeafMode.lean`) asks the four charges of the mode to be
at most `10^305`. The contracts of `deactivated_charges` and `mode_charges` conclude that these numbers are finite, not
how large they are. The two theorems here give the sizes, from hypotheses of those contracts.

`sums_small` is a private lemma of `charges.lean`.
-/

open private sums_small from Audit.cells.charges

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1 Common
open cells.budgets

namespace cells.charges

/-- The sum of `deactivated_charges` raised twice by `RAISE`, with 0 added in between. -/
private lemma raised_le (M : ArithModel) {v : Float64Val} (v1 : v.val ≤ 10 ^ 301)
    (fin : (M.mul_rn (M.add_rn float64Zero (M.mul_rn v (cells.budgets.UP M))) (cells.budgets.UP M)).IsFin) :
    (M.mul_rn (M.add_rn float64Zero (M.mul_rn v (cells.budgets.UP M))) (cells.budgets.UP M)).val ≤ 10 ^ 305 := by
  have f1 := (NSOrbit.LapRnd219Aux1.mul_rn_isFin_args M fin).1
  have f2 := (NSOrbit.LapRnd219Aux1.add_rn_isFin_args M f1).2
  rw [NSOrbit.LapRnd219Aux1.mul_rn_val M fin, NSOrbit.LapRnd219Aux1.add_rn_val M f1,
    NSOrbit.LapRnd219Aux1.mul_rn_val M f2]
  have Uv : (cells.budgets.UP M).val = 1 + 9008 * u := (UP_val M).2
  have U2 : (cells.budgets.UP M).val ≤ 2 := by rw [Uv, u_eq]; norm_num
  have U0 : 0 ≤ (cells.budgets.UP M).val := by
    rw [Uv]
    have := u_nonneg
    positivity
  have z : float64Zero.val = 0 := rfl
  have big : (10 : ℝ) ^ 301 * 2 ≤ 2 ^ (1001 : ℤ) := by
    rw [show (1001 : ℤ) = ((250 + 250 + 250 + 251 : ℕ) : ℤ) from rfl, zpow_natCast,
      show (301 : ℕ) = 150 + 151 from rfl, pow_add, pow_add, pow_add, pow_add]
    norm_num
  have h1 : M.rn (v.val * (cells.budgets.UP M).val) ≤ 2 ^ (1001 : ℤ) :=
    rn_le_of_le M (RoundingBallsAux.isFloat64_zpow 1001 (by norm_num) (by norm_num)).1
      (le_trans (mul_le_mul v1 U2 U0 (by positivity)) big)
  have h2 : M.rn (float64Zero.val + M.rn (v.val * (cells.budgets.UP M).val)) ≤ 2 ^ (1001 : ℤ) :=
    rn_le_of_le M (RoundingBallsAux.isFloat64_zpow 1001 (by norm_num) (by norm_num)).1 (by rw [z, zero_add]; exact h1)
  have h3 : M.rn (M.rn (float64Zero.val + M.rn (v.val * (cells.budgets.UP M).val)) * (cells.budgets.UP M).val) ≤
      2 ^ (1002 : ℤ) := by
    refine rn_le_of_le M (RoundingBallsAux.isFloat64_zpow 1002 (by norm_num) (by norm_num)).1 ?_
    refine le_trans (mul_le_mul h2 U2 U0 (by positivity)) (le_of_eq ?_)
    rw [show (1002 : ℤ) = 1001 + 1 from rfl, zpow_add_one₀ two_ne_zero]
  refine h3.trans ?_
  rw [show (1002 : ℤ) = ((250 + 250 + 250 + 252 : ℕ) : ℤ) from rfl, zpow_natCast,
    show (305 : ℕ) = 150 + 155 from rfl, pow_add, pow_add, pow_add, pow_add]
  norm_num

/-- The three charges of `deactivated_charges` are at most `10^305`. Hypotheses: those of its contract. -/
theorem RemainderCharges.deactivated_charges.le_1e305 (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L)
    (x : CellBounds) (f : FreeNumbers) (n : Option ℤ) (input : ChargeInput M x f)
    (long_in_range : Rnd3aB.longHInRange M L n x)
    (in_range : (sum1 x f n).InRange M L ∧ (sum2 x f n).InRange M L ∧ (sum3 x f n).InRange M L) :
    let d := (RemainderCharges.deactivated_charges M L x f n).1
    d.1.val ≤ 10 ^ 305 ∧ d.2.1.val ≤ 10 ^ 305 ∧ d.2.2.val ≤ 10 ^ 305 := by
  intro d
  have fin := (RemainderCharges.deactivated_charges.contract M L hL x f n input long_in_range in_range).1
  change d.1.IsFin ∧ d.2.1.IsFin ∧ d.2.2.IsFin at fin
  obtain ⟨sm1, sm2, sm3⟩ := sums_small M L hL x f n input long_in_range in_range.1 in_range.2.1 in_range.2.2
  have z : (0 : FloatExpr).eval M L = float64Zero := toFloat_zero M
  have value : ∀ s : FloatExpr, ((0 + s * NSOrbit.Rnd3a.UP) * NSOrbit.Rnd3a.UP).eval M L =
      M.mul_rn (M.add_rn float64Zero (M.mul_rn (s.eval M L) (cells.budgets.UP M))) (cells.budgets.UP M) := by
    intro s
    change M.mul_rn (M.add_rn ((0 : FloatExpr).eval M L) (M.mul_rn (s.eval M L) (NSOrbit.Rnd3a.UP.eval M L)))
      (NSOrbit.Rnd3a.UP.eval M L) = _
    rw [z, old_UP]
  have e1 : d.1 = M.mul_rn (M.add_rn float64Zero (M.mul_rn ((sum1 x f n).eval M L) (cells.budgets.UP M)))
      (cells.budgets.UP M) := value (sum1 x f n)
  have e2 : d.2.1 = M.mul_rn (M.add_rn float64Zero (M.mul_rn ((sum2 x f n).eval M L) (cells.budgets.UP M)))
      (cells.budgets.UP M) := value (sum2 x f n)
  have e3 : d.2.2 = M.mul_rn (M.add_rn float64Zero (M.mul_rn ((sum3 x f n).eval M L) (cells.budgets.UP M)))
      (cells.budgets.UP M) := value (sum3 x f n)
  obtain ⟨f1, f2, f3⟩ := fin
  rw [e1] at f1
  rw [e2] at f2
  rw [e3] at f3
  rw [e1, e2, e3]
  exact ⟨raised_le M sm1.2.2.2 f1, raised_le M sm2.2.2.2 f2, raised_le M sm3.2.2.2 f3⟩

/-! ### The charges of the coupling of `mode_charges` -/

/-- A result of `upward` that passed the rerun. -/
private lemma upward_le (M : ArithModel) (L : ArithLibsV5) (X : FloatExpr)
    (r : (NSOrbit.Rnd3a.upward X).InRange M L) : ((NSOrbit.Rnd3a.upward X).eval M L).val ≤ 10 ^ 305 := by
  have f : ((NSOrbit.Rnd3a.upward X).eval M L).IsFin := NSOrbit.LapRnd219Aux1.eval_isFin_of_inRange r
  have m1 : (X * NSOrbit.Rnd3a.UP).InRange M L := r.1
  have mb := cells.sum_upper.mul_le M L m1
  change (M.mul_rn (X.eval M L) (NSOrbit.Rnd3a.UP.eval M L)).val ≤ 2 * 10 ^ 300 at mb
  rw [old_UP] at mb
  rw [old_upward] at f ⊢
  unfold cells.charges.upward at f ⊢
  have fc := (NSOrbit.LapRnd219Aux1.add_rn_isFin_args M f).2
  rw [NSOrbit.LapRnd219Aux1.add_rn_val M f]
  have big : (2 : ℝ) * 10 ^ 300 + 1 ≤ 2 ^ (1001 : ℤ) := by
    rw [show (1001 : ℤ) = ((250 + 250 + 250 + 251 : ℕ) : ℤ) from rfl, zpow_natCast,
      show (300 : ℕ) = 150 + 150 from rfl, pow_add, pow_add, pow_add, pow_add]
    norm_num
  have top : (2 : ℝ) ^ (1001 : ℤ) ≤ 10 ^ 305 := by
    rw [show (1001 : ℤ) = ((250 + 250 + 250 + 251 : ℕ) : ℤ) from rfl, zpow_natCast,
      show (305 : ℕ) = 150 + 155 from rfl, pow_add, pow_add, pow_add, pow_add]
    norm_num
  have last : ∀ c : Float64Val, c.val ≤ 1 →
      M.rn ((M.mul_rn (X.eval M L) (cells.budgets.UP M)).val + c.val) ≤ 10 ^ 305 := fun c hc =>
    (rn_le_of_le M (RoundingBallsAux.isFloat64_zpow 1001 (by norm_num) (by norm_num)).1
      (le_trans (add_le_add mb hc) big)).trans top
  split_ifs at fc ⊢
  · refine last _ ?_
    refine le_trans (le_of_eq (roundRNVal_val M fc)) (rn_le_of_le M RoundingBallsAux.isFloat64_one.1 ?_)
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  · exact last _ zero_le_one

private lemma ifAny_le (M : ArithModel) (L : ArithLibsV5) {a b : FloatExpr} {B : ℝ}
    (ha : a.InRange M L → (a.eval M L).val ≤ B) (hb : b.InRange M L → (b.eval M L).val ≤ B) :
    ∀ l : List FloatExpr, (ifAny l a b).InRange M L → ((ifAny l a b).eval M L).val ≤ B
  | [], r => hb r
  | c :: l, r => by
    change (FloatExpr.ifNonzero c a (ifAny l a b)).InRange M L at r
    change ((FloatExpr.ifNonzero c a (ifAny l a b)).eval M L).val ≤ B
    simp only [FloatExpr.InRange] at r
    simp only [FloatExpr.eval]
    obtain ⟨-, r⟩ := r
    split_ifs at r ⊢
    · exact ha r
    · exact ifAny_le M L ha hb l r

private lemma charge_le (M : ArithModel) (L : ArithLibsV5) {X : FloatExpr}
    (form : ∃ l A B, X = ifAny l (NSOrbit.Rnd3a.upward A) (NSOrbit.Rnd3a.upward B)) (r : X.InRange M L) :
    (X.eval M L).val ≤ 10 ^ 305 := by
  obtain ⟨l, A, B, rfl⟩ := form
  exact ifAny_le M L (upward_le M L A) (upward_le M L B) l r

/-- The four charges `x_om`, `x_s`, `x_v`, `ups` of `mode_charges` are at most `10^305`. `in_range_x` is the hypothesis
of its contract with the same name (the rerun). -/
theorem RemainderCharges.mode_charges.le_1e305 (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (p : ModeInput)
    (in_range_x : (p.mc M L cs).xOm.InRange M L ∧ (p.mc M L cs).xS.InRange M L ∧ (p.mc M L cs).xV.InRange M L ∧
      (p.mc M L cs).ups.InRange M L)
    {b : TailTable} {q : ModeX} (h : some (b, q) ∈ RemainderCharges.mode_charges M L cs p) :
    q.x_om.val ≤ 10 ^ 305 ∧ q.x_s.val ≤ 10 ^ 305 ∧ q.x_v.val ≤ 10 ^ 305 ∧ q.ups.val ≤ 10 ^ 305 := by
  obtain ⟨_, -, b', -, h⟩ := h
  rcases b' with _ | b'
  · exact absurd (Prog.mem_pure.1 h) (by simp)
  have h' := Option.some.inj (Prog.mem_pure.1 h)
  have qe : q = p.out_x M L cs := (Prod.mk.inj h').2
  subst qe
  exact ⟨charge_le M L (X := (p.mc M L cs).xOm) ⟨_, _, _, rfl⟩ in_range_x.1,
    charge_le M L (X := (p.mc M L cs).xS) ⟨_, _, _, rfl⟩ in_range_x.2.1,
    charge_le M L (X := (p.mc M L cs).xV) ⟨_, _, _, rfl⟩ in_range_x.2.2.1,
    charge_le M L (X := (p.mc M L cs).ups) ⟨_, _, _, rfl⟩ in_range_x.2.2.2⟩

end cells.charges

#print axioms cells.charges.RemainderCharges.deactivated_charges.le_1e305
#print axioms cells.charges.RemainderCharges.mode_charges.le_1e305
