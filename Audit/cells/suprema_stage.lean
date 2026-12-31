import Audit.cells.budgets
import Audit.cells.SumUpper
import NSOrbit.Proofs.LapRnd219Aux2
import NSOrbit.Proofs.OutsideV5WitnessMain

/-!
# `cells/suprema_stage.py`: the charges of the deactivated modes

Page: `suprema_stage.md`, section `charges_table` (lines 59-90). Here: the rounded steps for one cell and the
conclusion 3 (the charges are finite, not negative, and large enough for every `n`).

A Python sum is `pySum cs` of the supporting files (`cs` says whether `sum` is compensated). `x ** 2` is the library's
power. `d1`, `d2`, `d3` are what `remainder.deactivated_charges` returns for the cell; `D1 n`, `D2 n`, `D3 n` are the
exact quantities that its contract (page of `cells/charges.py`) says they bound.

Outside Lean: the list of the cells is `sorted(constants)`, the field constants are handed through from
`field_constants`, and which numbers `constants` holds (`cell_suprema`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Aux2 Common
open cells.budgets (UP_val old_UP ten_pow_le_omegaMax)

namespace cells.suprema_stage

/-- What `constants` holds for one shift `d > 0`: the bounds of the four fields and `kappa`. -/
structure ShiftBounds where
  S : Float64Val
  G : Float64Val
  W : Float64Val
  O : Float64Val
  kappa : Float64Val

/-- Line 76: `x[0] / beta + 2 * ups * x[2] ** 2`. -/
noncomputable def term1 (beta ups : Float64Val) (x : ShiftBounds) : FloatExpr :=
  FloatExpr.held x.S / FloatExpr.held beta +
    FloatExpr.lit 2 * FloatExpr.held ups * FloatExpr.sq (FloatExpr.held x.W)

/-- Line 77: `.5 * x[4] * x[1] * half_width / beta`. -/
noncomputable def term2 (beta ell : Float64Val) (x : ShiftBounds) : FloatExpr :=
  FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G * FloatExpr.held ell / FloatExpr.held beta

/-- Lines 78-79: `.5 * x[4] * x[1] / half_width / beta + 2 * ups * x[3] ** 2`. -/
noncomputable def term3 (beta ups ell : Float64Val) (x : ShiftBounds) : FloatExpr :=
  FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G / FloatExpr.held ell / FloatExpr.held beta +
    FloatExpr.lit 2 * FloatExpr.held ups * FloatExpr.sq (FloatExpr.held x.O)

/-- One of the three sums over the shifts. -/
noncomputable def row (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (term : ShiftBounds → FloatExpr)
    (shifts : List ShiftBounds) : Float64Val :=
  (pySum cs (shifts.map term)).eval M L

/-- Line 81: `UP ** 2`. -/
noncomputable def up_squared (M : ArithModel) (L : ArithLibsV5) : Float64Val :=
  (FloatExpr.sq NSOrbit.Rnd3a.UP).eval M L

/-- Lines 82 and 89: `(row * up_squared + d) * UP`. -/
noncomputable def charge (M : ArithModel) (L : ArithLibsV5) (r d : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn (M.mul_rn r (up_squared M L)) d) (cells.budgets.UP M)

/-- Lines 68-72: the free length of a cell, `binary32((r2 - r1) / 2 / np.sqrt(Q * (Q + 1)))`. -/
noncomputable def free_length (M : ArithModel) (r1 r2 : Float64Val) (Q : ℕ) : Float64Val :=
  libValue M M.rn32 (M.div_rn (M.div_rn (M.sub_rn r2 r1) (lit M 2)) (M.sqrt_rn (lit M ((Q * (Q + 1) : ℕ) : ℝ))))

/-- Lines 74-90 for one cell: the three charges. -/
noncomputable def charges_table (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (beta ups ell : Float64Val)
    (shifts : List ShiftBounds) (d1 d2 d3 : Float64Val) : Float64Val × Float64Val × Float64Val :=
  (charge M L (row M L cs (term1 beta ups) shifts) d1, charge M L (row M L cs (term2 beta ell) shifts) d2,
    charge M L (row M L cs (term3 beta ups ell) shifts) d3)

/-- **Conclusion 3 of `charges_table`.** `few`: the list of shifts has at most 2000 entries. No line of this stage tests
this; the data checks bound `|l|` by 100, so there are at most 100 shifts `d > 0` (by reading, page). `length`: the readers
test `ell` (`weights/tail.py:268-269`). `rem`: `d1`, `d2`, `d3` are finite, `≥ 0` and large enough (contract of
`deactivated_charges`) and at most `10^305` (`ChargeSizes.lean`, from the hypotheses of that contract). `in_range`,
`squares`: no product or quotient of lines 76-79 underflows or overflows (`checks/underflow.py:141-146, 206-207`);
`InRange` also asks the additions of the sums to be finite, which no line tests (by hand: at most 100 terms, each
below `10^301`). That the three sums are far from
overflow follows from `in_range` and `few` (`SumUpper.lean`). -/
def charges_table.Contract (M : ArithModel) (L : ArithLibsV5) (cs : Bool) : Prop :=
  ∀ (beta ups ell : Float64Val) (shifts : List ShiftBounds) (d1 d2 d3 : Float64Val) (D1 D2 D3 : ℤ → ℝ),
    OutsideFactsV5 M L →
    (∀ x ∈ shifts, (x.S.IsFin ∧ 0 ≤ x.S.val) ∧ (x.G.IsFin ∧ 0 ≤ x.G.val) ∧ (x.W.IsFin ∧ 0 ≤ x.W.val) ∧
      (x.O.IsFin ∧ 0 ≤ x.O.val) ∧ (x.kappa.IsFin ∧ 0 ≤ x.kappa.val)) →
    shifts.length ≤ 2000 →
    (beta.IsFin ∧ 0 < beta.val) → (ups.IsFin ∧ 0 < ups.val) → (ell.IsFin ∧ 0 < ell.val) →
    (∀ d ∈ [d1, d2, d3], d.IsFin ∧ 0 ≤ d.val ∧ d.val ≤ 10 ^ 305) →
    (∀ n, D1 n ≤ d1.val ∧ D2 n ≤ d2.val ∧ D3 n ≤ d3.val) →
    ((pySum cs (shifts.map (term1 beta ups))).InRange M L ∧ (pySum cs (shifts.map (term2 beta ell))).InRange M L ∧
      (pySum cs (shifts.map (term3 beta ups ell))).InRange M L) →
    (∀ x ∈ shifts, NSOrbit.Rnd3aB.SqInDomain x.W.val ∧ NSOrbit.Rnd3aB.SqInDomain x.O.val) →
    let c := charges_table M L cs beta ups ell shifts d1 d2 d3
    (c.1.IsFin ∧ 0 ≤ c.1.val ∧ c.2.1.IsFin ∧ 0 ≤ c.2.1.val ∧ c.2.2.IsFin ∧ 0 ≤ c.2.2.val) ∧
    ∀ n,
      (shifts.map fun x => x.S.val / beta.val + 2 * ups.val * x.W.val ^ 2).sum + D1 n ≤ c.1.val ∧
      (shifts.map fun x => 1 / 2 * x.kappa.val * x.G.val * ell.val / beta.val).sum + D2 n ≤ c.2.1.val ∧
      (shifts.map fun x => 1 / 2 * x.kappa.val * x.G.val / ell.val / beta.val + 2 * ups.val * x.O.val ^ 2).sum
        + D3 n ≤ c.2.2.val

/-! ### The terms -/

/-- 0 or in the normal range. -/
private def N0 (x : ℝ) : Prop := x = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x

private lemma tiny_float : IsFloat64 ((2 : ℝ) ^ (-1022 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-1022) (by norm_num) (by norm_num)

private lemma N0.nonneg {x : ℝ} (h : N0 x) : 0 ≤ x := by
  rcases h with rfl | h
  · exact le_rfl
  · exact le_trans (by positivity) h

private lemma N0.add {x y : ℝ} (hx : N0 x) (hy : N0 y) : N0 (x + y) := by
  have x0 := hx.nonneg
  have y0 := hy.nonneg
  rcases hx with rfl | hx
  · rwa [zero_add]
  · exact Or.inr (by linarith)

private lemma N0_noted {M : ArithModel} {v : Float64Val} {P : Prop} (h : Noted M v P) (v0 : 0 ≤ v.val) :
    N0 v.val := by
  by_cases z : v.val = 0
  · exact Or.inl z
  · have := h.2.2.2 z
    rw [abs_of_nonneg v0] at this
    exact Or.inr this

private lemma N0_add_rn (M : ArithModel) {a b : Float64Val} (ha : N0 a.val) (hb : N0 b.val)
    (f : (M.add_rn a b).IsFin) : N0 (M.add_rn a b).val := by
  rw [NSOrbit.LapRnd219Aux1.add_rn_val M f]
  rcases ha.add hb with z | h
  · rw [z]; exact Or.inl (NSOrbit.LapRnd219Aux1.rn_zero M)
  · exact Or.inr (le_rn_of_le M tiny_float.1 h)

/-- `2 * ups * w ** 2`: twelve roundings. -/
private lemma square_part (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) {ups w : Float64Val}
    (ups0 : 0 ≤ ups.val) (wf : w.IsFin) (dom : NSOrbit.Rnd3aB.SqInDomain w.val)
    (inr : (FloatExpr.lit 2 * FloatExpr.held ups * FloatExpr.sq (FloatExpr.held w)).InRange M L) :
    let P := (FloatExpr.lit 2 * FloatExpr.held ups * FloatExpr.sq (FloatExpr.held w)).eval M L
    HasLower 12 (2 * ups.val * w.val ^ 2) P.val ∧ N0 P.val := by
  intro P
  obtain ⟨two, sqr, noted⟩ := inr
  have e2 : toFloat M (2 : ℝ) = .finite 2 NSOrbit.LapRnd219Aux1.isFloat64_two :=
    toFloat_exact M NSOrbit.LapRnd219Aux1.isFloat64_two
  set T := M.mul_rn (toFloat M (2 : ℝ)) ups with hT
  have tv : (toFloat M (2 : ℝ)).val = 2 := by rw [e2]; rfl
  have tn : Noted M T ((toFloat M (2 : ℝ)).val ≠ 0 ∧ ups.val ≠ 0) := two.2.2
  have h2 : HasLower 1 (2 * ups.val) T.val := by
    have h := hasLower_mul_rn_noted M (a := toFloat M (2 : ℝ)) (b := ups) (by rw [tv]; norm_num) ups0 tn
    rwa [tv] at h
  have hs := hasLower_sq_of_sqInDomain M L hL wf dom sqr
  set Q := (FloatExpr.sq (FloatExpr.held w)).eval M L with hQ
  change HasLower 10 (w.val ^ 2) Q.val at hs
  have T0 : 0 ≤ T.val := hasLower_nonneg (by positivity) h2
  have Q0 : 0 ≤ Q.val := hasLower_nonneg (sq_nonneg _) hs
  have pn : Noted M (M.mul_rn T Q) (T.val ≠ 0 ∧ Q.val ≠ 0) := noted
  have hm := hasLower_mul_rn_noted M T0 Q0 pn
  have c := hasLower_trans (hasLower_mul (by positivity) (sq_nonneg _) h2 hs) hm
  change HasLower (1 + 10 + 1) (2 * ups.val * w.val ^ 2) P.val at c
  refine ⟨c, N0_noted pn ?_⟩
  exact hasLower_nonneg (mul_nonneg (mul_nonneg (by norm_num) ups0) (sq_nonneg _)) c

/-- A quotient plus a square part: the form of `term1` and `term3`. -/
private lemma two_parts (M : ArithModel) {A P : Float64Val} {x y : ℝ} {k : ℕ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (ha : HasLower k x A.val) (an : N0 A.val) (hp : HasLower 12 y P.val) (pn : N0 P.val) (k4 : k ≤ 4)
    (f : (M.add_rn A P).IsFin) : HasLower 13 (x + y) (M.add_rn A P).val ∧ N0 (M.add_rn A P).val := by
  have s := hasLower_add x0 y0 ha hp
  have m : max k 12 = 12 := by omega
  rw [m] at s
  exact ⟨hasLower_trans s (hasLower_add_rn M an.nonneg pn.nonneg f), N0_add_rn M an pn f⟩

private lemma term1_spec (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) {beta ups : Float64Val}
    (bf : beta.IsFin) (b0 : 0 < beta.val) (ups0 : 0 ≤ ups.val) {x : ShiftBounds} (Sf : x.S.IsFin)
    (S0 : 0 ≤ x.S.val) (Wf : x.W.IsFin) (dom : NSOrbit.Rnd3aB.SqInDomain x.W.val)
    (inr : (term1 beta ups x).InRange M L) :
    HasLower 13 (x.S.val / beta.val + 2 * ups.val * x.W.val ^ 2) ((term1 beta ups x).eval M L).val ∧
      N0 ((term1 beta ups x).eval M L).val := by
  obtain ⟨qa, pa, fin⟩ := inr
  have qn : Noted M (M.div_rn x.S beta) (x.S.val ≠ 0) := qa.2.2
  have hq := hasLower_div_rn_noted M Sf bf S0 b0 qn
  have q0 : 0 ≤ (M.div_rn x.S beta).val := hasLower_nonneg (div_nonneg S0 b0.le) hq
  obtain ⟨hp, pn⟩ := square_part M L hL ups0 Wf dom pa
  exact two_parts M (div_nonneg S0 b0.le) (mul_nonneg (mul_nonneg (by norm_num) ups0) (sq_nonneg _))
    hq (N0_noted qn q0) hp pn (by norm_num) fin

/-- `.5 * kappa * G`: two roundings. -/
private lemma half_part (M : ArithModel) (L : ArithLibsV5) {k g : Float64Val} (k0 : 0 ≤ k.val) (g0 : 0 ≤ g.val)
    (inr : (FloatExpr.lit (1 / 2) * FloatExpr.held k * FloatExpr.held g).InRange M L) :
    let P := (FloatExpr.lit (1 / 2) * FloatExpr.held k * FloatExpr.held g).eval M L
    HasLower 2 (1 / 2 * k.val * g.val) P.val ∧ 0 ≤ P.val := by
  intro P
  obtain ⟨hk, -, noted⟩ := inr
  have eh : toFloat M (1 / 2 : ℝ) = .finite (1 / 2) NSOrbit.LapRnd219Aux1.isFloat64_half :=
    toFloat_exact M NSOrbit.LapRnd219Aux1.isFloat64_half
  have hv : (toFloat M (1 / 2 : ℝ)).val = 1 / 2 := by rw [eh]; rfl
  set T := M.mul_rn (toFloat M (1 / 2 : ℝ)) k with hT
  have tn : Noted M T ((toFloat M (1 / 2 : ℝ)).val ≠ 0 ∧ k.val ≠ 0) := hk.2.2
  have h1 : HasLower 1 (1 / 2 * k.val) T.val := by
    have h := hasLower_mul_rn_noted M (a := toFloat M (1 / 2 : ℝ)) (b := k) (by rw [hv]; norm_num) k0 tn
    rwa [hv] at h
  have T0 : 0 ≤ T.val := hasLower_nonneg (by positivity) h1
  have pn : Noted M (M.mul_rn T g) (T.val ≠ 0 ∧ g.val ≠ 0) := noted
  have hm := hasLower_mul_rn_noted M T0 g0 pn
  have c := hasLower_trans (hasLower_mul (by positivity) g0 h1 (hasLower_zero g.val)) hm
  change HasLower (1 + 0 + 1) (1 / 2 * k.val * g.val) P.val at c
  exact ⟨c, hasLower_nonneg (mul_nonneg (mul_nonneg (by norm_num) k0) g0) c⟩

/-- A further quotient adds one rounding. -/
private lemma quotient_part (M : ArithModel) {a b : Float64Val} {x : ℝ} {k : ℕ} (x0 : 0 ≤ x) (ha : HasLower k x a.val)
    (af : a.IsFin) (bf : b.IsFin) (b0 : 0 < b.val) (noted : Noted M (M.div_rn a b) (a.val ≠ 0)) :
    HasLower (k + 1) (x / b.val) (M.div_rn a b).val ∧ N0 (M.div_rn a b).val := by
  have a0 : 0 ≤ a.val := hasLower_nonneg x0 ha
  have c := hasLower_trans (hasLower_div_right_exact b0 ha) (hasLower_div_rn_noted M af bf a0 b0 noted)
  exact ⟨c, N0_noted noted (hasLower_nonneg (div_nonneg x0 b0.le) c)⟩

private lemma term2_spec (M : ArithModel) (L : ArithLibsV5) {beta ell : Float64Val} (bf : beta.IsFin)
    (b0 : 0 < beta.val) (ef : ell.IsFin) (e0 : 0 ≤ ell.val) {x : ShiftBounds} (G0 : 0 ≤ x.G.val)
    (k0 : 0 ≤ x.kappa.val) (inr : (term2 beta ell x).InRange M L) :
    HasLower 13 (1 / 2 * x.kappa.val * x.G.val * ell.val / beta.val) ((term2 beta ell x).eval M L).val ∧
      N0 ((term2 beta ell x).eval M L).val := by
  obtain ⟨pr, -, qn⟩ := inr
  obtain ⟨ha, -, pn⟩ := pr
  obtain ⟨hp, p0⟩ := half_part M L k0 G0 ha
  set A := (FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G).eval M L with hA
  change Noted M (M.mul_rn A ell) (A.val ≠ 0 ∧ ell.val ≠ 0) at pn
  have x0 : 0 ≤ 1 / 2 * x.kappa.val * x.G.val := mul_nonneg (mul_nonneg (by norm_num) k0) G0
  have hm := hasLower_trans (hasLower_mul x0 e0 hp (hasLower_zero ell.val)) (hasLower_mul_rn_noted M p0 e0 pn)
  change Noted M (M.div_rn (M.mul_rn A ell) beta) ((M.mul_rn A ell).val ≠ 0) at qn
  obtain ⟨hq, nq⟩ := quotient_part M (mul_nonneg x0 e0) hm pn.1 bf b0 qn
  exact ⟨hasLower_mono (div_nonneg (mul_nonneg x0 e0) b0.le) (by norm_num) hq, nq⟩

private lemma term3_spec (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) {beta ups ell : Float64Val}
    (bf : beta.IsFin) (b0 : 0 < beta.val) (ups0 : 0 ≤ ups.val) (ef : ell.IsFin) (e0 : 0 < ell.val)
    {x : ShiftBounds} (G0 : 0 ≤ x.G.val) (k0 : 0 ≤ x.kappa.val) (Of : x.O.IsFin)
    (dom : NSOrbit.Rnd3aB.SqInDomain x.O.val) (inr : (term3 beta ups ell x).InRange M L) :
    HasLower 13 (1 / 2 * x.kappa.val * x.G.val / ell.val / beta.val + 2 * ups.val * x.O.val ^ 2)
        ((term3 beta ups ell x).eval M L).val ∧ N0 ((term3 beta ups ell x).eval M L).val := by
  obtain ⟨qa, pa, fin⟩ := inr
  obtain ⟨qb, -, qn⟩ := qa
  obtain ⟨ha, -, qm⟩ := qb
  obtain ⟨hp, p0⟩ := half_part M L k0 G0 ha
  set A := (FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G).eval M L with hA
  change Noted M (M.div_rn A ell) (A.val ≠ 0) at qm
  have x0 : 0 ≤ 1 / 2 * x.kappa.val * x.G.val := mul_nonneg (mul_nonneg (by norm_num) k0) G0
  have Af : A.IsFin := by
    have := eval_isFin_of_inRange (M := M) (L := L) ha
    exact this
  obtain ⟨h1, -⟩ := quotient_part M x0 hp Af ef e0 qm
  change Noted M (M.div_rn (M.div_rn A ell) beta) ((M.div_rn A ell).val ≠ 0) at qn
  obtain ⟨h2, n2⟩ := quotient_part M (div_nonneg x0 e0.le) h1 qm.1 bf b0 qn
  obtain ⟨hs, sn⟩ := square_part M L hL ups0 Of dom pa
  exact two_parts M (div_nonneg (div_nonneg x0 e0.le) b0.le)
    (mul_nonneg (mul_nonneg (by norm_num) ups0) (sq_nonneg _)) h2 n2 hs sn (by norm_num) fin

/-! ### A sum over the shifts -/

private lemma N0_sum (l : List ℝ) (h : ∀ y ∈ l, N0 y) : N0 l.sum := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The computed sum is not much below the exact one. `S'` is the exact sum of the computed terms. -/
private lemma row_spec (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (term : ShiftBounds → FloatExpr)
    (exact_ : ShiftBounds → ℝ) (shifts : List ShiftBounds) (few : shifts.length ≤ 2000)
    (e0 : ∀ x ∈ shifts, 0 ≤ exact_ x)
    (spec : ∀ x ∈ shifts, (term x).InRange M L →
      HasLower 13 (exact_ x) ((term x).eval M L).val ∧ N0 ((term x).eval M L).val)
    (inr : (pySum cs (shifts.map term)).InRange M L) :
    ∃ S' : ℝ, (1 - u) ^ 13 * (shifts.map exact_).sum ≤ S' ∧ N0 S' ∧
      (1 - u) ^ 2000 * S' ≤ (row M L cs term shifts).val := by
  have each : ∀ x ∈ shifts,
      HasLower 13 (exact_ x) ((term x).eval M L).val ∧ N0 ((term x).eval M L).val := fun x hx =>
    spec x hx (pySum_inRange_elems inr (term x) (List.mem_map_of_mem hx))
  refine ⟨(shifts.map fun x => ((term x).eval M L).val).sum, ?_, ?_, ?_⟩
  · rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun x hx => (each x hx).1
  · refine N0_sum _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (each x hx).2
  · have nn : ∀ y ∈ shifts.map term, 0 ≤ y.num M L := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (each x hx).2.nonneg
    have h := pySum_hasLower M L cs (shifts.map term) (by rwa [List.length_map]) nn inr
    have e : ((shifts.map term).map fun x => x.num M L) = shifts.map fun x => ((term x).eval M L).val := by
      rw [List.map_map]; rfl
    rw [e] at h
    have s0 : 0 ≤ (shifts.map fun x => ((term x).eval M L).val).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (each x hx).2.nonneg
    exact hasLower_mono s0 (by rw [List.length_map]; omega) h

/-! ### The charge -/

private lemma round_fin (M : ArithModel) {x : ℝ} (h0 : 0 ≤ x) (k : ℤ) (k1 : -1074 ≤ k) (k2 : k ≤ 1023)
    (h : x ≤ 2 ^ k) :
    (roundRNVal M.rn M.rn_mem x).IsFin ∧ (roundRNVal M.rn M.rn_mem x).val = M.rn x ∧ M.rn x ≤ 2 ^ k := by
  have hf := RoundingBallsAux.isFloat64_zpow k k1 k2
  have le : M.rn x ≤ 2 ^ k := rn_le_of_le M hf.1 h
  have ab : |M.rn x| ≤ omegaMax := by
    rw [abs_of_nonneg (NSOrbit.LapRnd219Aux1.rn_nonneg M h0)]
    exact le.trans ((le_abs_self _).trans hf.2)
  have f := (roundRNVal_isFin_iff M).2 ab
  exact ⟨f, roundRNVal_val M f, le⟩

private lemma mul_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    M.mul_rn a b = roundRNVal M.rn M.rn_mem (a.val * b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [M.mul_rn_eq]; rfl

private lemma add_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) :
    M.add_rn a b = roundRNVal M.rn M.rn_mem (a.val + b.val) := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  rw [M.add_rn_eq]; rfl

private lemma big1 : (2 : ℝ) * 10 ^ 305 ≤ 2 ^ (1020 : ℤ) := by
  rw [show (1020 : ℤ) = ((1020 : ℕ) : ℤ) from rfl, zpow_natCast, show (1020 : ℕ) = 10 * 102 from rfl, pow_mul]
  have h : (10 : ℝ) ^ 306 ≤ (2 ^ 10) ^ 102 := by
    rw [show (306 : ℕ) = 3 * 102 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine le_trans ?_ h
  rw [pow_succ (10 : ℝ) 305, mul_comm (10 ^ 305 : ℝ)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma finish (M : ArithModel) (L : ArithLibsV5) {r d : Float64Val} {S S' D : ℝ} (rf : r.IsFin)
    (rB : r.val ≤ 10 ^ 305) (uf : (up_squared M L).IsFin) (u1 : 1 + 18000 * u ≤ (up_squared M L).val)
    (u2 : (up_squared M L).val ≤ 2) (df : d.IsFin) (d0 : 0 ≤ d.val) (dB : d.val ≤ 10 ^ 305) (Dd : D ≤ d.val)
    (S0 : 0 ≤ S) (SS : (1 - u) ^ 13 * S ≤ S') (n : N0 S') (Sr : (1 - u) ^ 2000 * S' ≤ r.val) :
    (charge M L r d).IsFin ∧ 0 ≤ (charge M L r d).val ∧ S + D ≤ (charge M L r d).val := by
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have U9 := UP_val M
  have w0 : 0 ≤ (up_squared M L).val := le_trans (by linarith only [u0]) u1
  have a18 : (0 : ℝ) ≤ 1 + 18000 * u := by linarith only [u0]
  have r0 : 0 ≤ r.val := le_trans (mul_nonneg (pow_nonneg v0 _) n.nonneg) Sr
  -- the first product
  have p0 : 0 ≤ r.val * (up_squared M L).val := mul_nonneg r0 w0
  have pB : r.val * (up_squared M L).val ≤ 2 ^ (1020 : ℤ) := by
    refine le_trans ?_ big1
    rw [mul_comm (2 : ℝ)]
    exact mul_le_mul rB u2 w0 (by positivity)
  have P := round_fin M p0 1020 (by norm_num) (by norm_num) pB
  rw [← mul_fin M rf uf] at P
  set m := M.mul_rn r (up_squared M L) with hm
  obtain ⟨mf, mv, mB⟩ := P
  rw [← mv] at mB
  have m0 : 0 ≤ m.val := by rw [mv]; exact NSOrbit.LapRnd219Aux1.rn_nonneg M p0
  -- the sum
  have two : (2 : ℝ) ^ (1020 : ℤ) + 2 ^ (1020 : ℤ) = 2 ^ (1021 : ℤ) := by
    rw [show (1021 : ℤ) = 1020 + 1 from rfl, zpow_add_one₀ two_ne_zero, mul_two]
  have dB' : d.val ≤ 2 ^ (1020 : ℤ) := dB.trans (le_trans (le_mul_of_one_le_left (by positivity) one_le_two) big1)
  have q0 : 0 ≤ m.val + d.val := add_nonneg m0 d0
  have A := round_fin M q0 1021 (by norm_num) (by norm_num) (by rw [← two]; exact add_le_add mB dB')
  rw [← add_fin M mf df] at A
  set y := M.add_rn m d with hy
  obtain ⟨yf, yv, yB⟩ := A
  rw [← yv] at yB
  have y0 : 0 ≤ y.val := by rw [yv]; exact NSOrbit.LapRnd219Aux1.rn_nonneg M q0
  have dy : d.val ≤ y.val := by
    rw [yv]; exact le_rn_of_le M (isFloat64Unbounded_val df) (le_add_of_nonneg_left m0)
  -- the last product
  have Uv : (cells.budgets.UP M).val = 1 + 9008 * u := U9.2
  have U1 : (1 : ℝ) ≤ (cells.budgets.UP M).val := by rw [Uv]; linarith only [u0]
  have U2 : (cells.budgets.UP M).val ≤ 2 := by rw [Uv, u_eq]; norm_num
  have z0 : 0 ≤ y.val * (cells.budgets.UP M).val := mul_nonneg y0 (le_trans zero_le_one U1)
  have zB : y.val * (cells.budgets.UP M).val ≤ 2 ^ (1022 : ℤ) := by
    rw [show (1022 : ℤ) = 1021 + 1 from rfl, zpow_add_one₀ two_ne_zero]
    exact mul_le_mul yB U2 (le_trans zero_le_one U1) (by positivity)
  have C := round_fin M z0 1022 (by norm_num) (by norm_num) zB
  rw [← mul_fin M yf U9.1] at C
  change (charge M L r d).IsFin ∧ (charge M L r d).val = M.rn (y.val * (cells.budgets.UP M).val) ∧ _ at C
  obtain ⟨cf, cv, -⟩ := C
  have yc : y.val ≤ (charge M L r d).val := by
    rw [cv]; exact le_rn_of_le M (isFloat64Unbounded_val yf) (le_mul_of_one_le_right y0 U1)
  refine ⟨cf, y0.trans yc, ?_⟩
  rcases n with z | big
  · have : S = 0 := by
      have h := SS
      rw [z] at h
      have pos : 0 < (1 - u) ^ 13 := pow_pos (by rw [u_eq]; norm_num) _
      exact le_antisymm (nonpos_of_mul_nonpos_right h pos) S0
    rw [this, zero_add]
    exact Dd.trans (dy.trans yc)
  · have k : 1 - 2000 * u ≤ (1 - u) ^ 2000 := by
      simpa using NSOrbit.KitFloat.bernoulli_one_sub_u 2000
    have k13 : 1 - 13 * u ≤ (1 - u) ^ 13 := by simpa using NSOrbit.KitFloat.bernoulli_one_sub_u 13
    have S'0 : 0 ≤ S' := le_trans (by positivity) big
    have rl : (1 - 2000 * u) * S' ≤ r.val := le_trans (mul_le_mul_of_nonneg_right k S'0) Sr
    have a0 : 0 ≤ 1 - 2000 * u := by rw [u_eq]; norm_num
    have c1 : (1 : ℝ) ≤ (1 - 2000 * u) * (1 + 18000 * u) := by rw [u_eq]; norm_num
    have pn : (2 : ℝ) ^ (-1022 : ℤ) ≤ r.val * (up_squared M L).val := by
      have h := mul_le_mul ((mul_le_mul_of_nonneg_left big a0).trans rl) u1 a18 r0
      refine le_trans ?_ h
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (by positivity) c1
    have mn : (2 : ℝ) ^ (-1022 : ℤ) ≤ m.val := by rw [mv]; exact le_rn_of_le M tiny_float.1 pn
    have ml : (1 - u) * (r.val * (up_squared M L).val) ≤ m.val := by rw [mv]; exact rn_ge_of_normal M pn
    have yl : (1 - u) * (m.val + d.val) ≤ y.val := by
      rw [yv]; exact rn_ge_of_normal M (le_trans mn (le_add_of_nonneg_right d0))
    have yn : (2 : ℝ) ^ (-1022 : ℤ) ≤ y.val := by
      rw [yv]; exact le_rn_of_le M tiny_float.1 (le_trans mn (le_add_of_nonneg_right d0))
    have cl : (1 - u) * (y.val * (cells.budgets.UP M).val) ≤ (charge M L r d).val := by
      rw [cv]; exact rn_ge_of_normal M (le_trans yn (le_mul_of_one_le_right y0 U1))
    -- `m` is at least `S`
    have Sm : S ≤ m.val := by
      have h1 : (1 - 13 * u) * S ≤ S' := le_trans (mul_le_mul_of_nonneg_right k13 S0) SS
      have a1 : 0 ≤ 1 - 13 * u := by rw [u_eq]; norm_num
      have h2 : (1 - 2000 * u) * ((1 - 13 * u) * S) ≤ r.val := (mul_le_mul_of_nonneg_left h1 a0).trans rl
      have h3 := mul_le_mul h2 u1 a18 r0
      have h4 := (mul_le_mul_of_nonneg_left h3 v0).trans ml
      have c2 : (1 : ℝ) ≤ (1 - u) * ((1 - 2000 * u) * (1 - 13 * u) * (1 + 18000 * u)) := by rw [u_eq]; norm_num
      refine le_trans (le_mul_of_one_le_left S0 c2) (le_trans (le_of_eq ?_) h4)
      ring
    have fin : m.val + d.val ≤ (charge M L r d).val := by
      have h1 := mul_le_mul_of_nonneg_right yl (show 0 ≤ (cells.budgets.UP M).val from le_trans zero_le_one U1)
      have h2 := (mul_le_mul_of_nonneg_left h1 v0).trans cl
      have c3 : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (cells.budgets.UP M).val) := by rw [Uv, u_eq]; norm_num
      refine le_trans (le_mul_of_one_le_left q0 c3) (le_trans (le_of_eq ?_) h2)
      ring
    linarith only [Sm, fin, Dd]

/-- `UP ** 2` is between `1 + 18000 u` and 2. -/
private lemma up_squared_spec (M : ArithModel) (L : ArithLibsV5) (hL : OutsideFactsV5 M L) :
    (up_squared M L).IsFin ∧ 1 + 18000 * u ≤ (up_squared M L).val ∧ (up_squared M L).val ≤ 2 := by
  have U := UP_val M
  set z := (cells.budgets.UP M).val with hz
  have zv : z = 1 + 9008 * u := U.2
  have z0 : 0 ≤ z := by rw [zv]; have := u_nonneg; linarith
  have e : up_squared M L = roundRNVal M.rn M.rn_mem (L.powIntHost pySite z 2) := by
    change libValue M (fun x => L.powIntHost pySite x 2) (NSOrbit.Rnd3a.UP.eval M L) = _
    rw [old_UP]
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin U.1
    rw [hz, ex]; rfl
  have hrel := hL.out10_lib_funcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pySite z 2 (Or.inr (by norm_num)) (by norm_num)
  have zz : z ^ (2 : ℤ) = z ^ (2 : ℕ) := zpow_natCast z 2
  rw [zz] at hrel
  have lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ z ^ 2 := by
    have h1 : (1 : ℝ) ≤ z := by rw [zv]; have := u_nonneg; linarith
    refine le_trans ?_ (one_le_pow₀ h1)
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have hi : z ^ 2 ≤ omegaMax := by
    have h1 : z ≤ 2 := by rw [zv, u_eq]; norm_num
    refine le_trans (pow_le_pow_left₀ z0 h1 2) (le_trans ?_ (ten_pow_le_omegaMax (n := 1) (by norm_num)))
    norm_num
  have err := hrel.2.1 (by rwa [abs_of_nonneg (sq_nonneg z)]) (by rwa [abs_of_nonneg (sq_nonneg z)])
  rw [abs_of_nonneg (sq_nonneg z)] at err
  set p := L.powIntHost pySite z 2 with hp
  have err' := abs_le.1 err
  have l : 1 + 18002 * u ≤ p := by
    have h : 1 + 18002 * u ≤ (1 - 8 * u) * (1 + 9008 * u) ^ 2 := by rw [u_eq]; norm_num
    rw [zv] at err'
    linarith [err'.1]
  have h : p ≤ 3 / 2 := by
    have h : (1 + 8 * u) * (1 + 9008 * u) ^ 2 ≤ 3 / 2 := by rw [u_eq]; norm_num
    rw [zv] at err'
    linarith [err'.2]
  have p0 : 0 ≤ p := le_trans (by have := u_nonneg; linarith) l
  have R := round_fin M p0 1 (by norm_num) (by norm_num) (by rw [zpow_one]; linarith)
  rw [← e, zpow_one] at R
  obtain ⟨f, v, b⟩ := R
  have pn : (2 : ℝ) ^ (-1022 : ℤ) ≤ p := by
    refine le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) (le_trans ?_ l)
    have := u_nonneg; linarith
  refine ⟨f, ?_, by rw [v]; exact b⟩
  rw [v]
  refine le_trans ?_ (rn_ge_of_normal M pn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l one_sub_u_nonneg)
  rw [u_eq]; norm_num

/-! ### The contract -/

theorem charges_table.contract (M : ArithModel) (L : ArithLibsV5) (cs : Bool) : charges_table.Contract M L cs := by
  intro beta ups ell shifts d1 d2 d3 D1 D2 D3 hL values few hb hu he rem hD inr squares c
  have small : (row M L cs (term1 beta ups) shifts).val ≤ 10 ^ 305 ∧
      (row M L cs (term2 beta ell) shifts).val ≤ 10 ^ 305 ∧
      (row M L cs (term3 beta ups ell) shifts).val ≤ 10 ^ 305 := by
    refine ⟨cells.sum_upper.pySum_le_1e305 M L cs (term1 beta ups) shifts few (fun x hx => ?_) inr.1,
      cells.sum_upper.pySum_le_1e305 M L cs (term2 beta ell) shifts few (fun x hx => ?_) inr.2.1,
      cells.sum_upper.pySum_le_1e305 M L cs (term3 beta ups ell) shifts few (fun x hx => ?_) inr.2.2⟩
    · have t : (term1 beta ups x).InRange M L := pySum_inRange_elems inr.1 _ (List.mem_map_of_mem hx)
      exact ⟨(term1_spec M L hL hb.1 hb.2 hu.2.le (values x hx).1.1 (values x hx).1.2 (values x hx).2.2.1.1
          (squares x hx).1 t).2.nonneg,
        cells.sum_upper.add_le M L t (cells.sum_upper.div_le M L t.1) (cells.sum_upper.mul_le M L t.2.1)⟩
    · have t : (term2 beta ell x).InRange M L := pySum_inRange_elems inr.2.1 _ (List.mem_map_of_mem hx)
      exact ⟨(term2_spec M L hb.1 hb.2 he.1 he.2.le (values x hx).2.1.2 (values x hx).2.2.2.2.2 t).2.nonneg,
        (cells.sum_upper.div_le M L t).trans cells.sum_upper.to_301⟩
    · have t : (term3 beta ups ell x).InRange M L := pySum_inRange_elems inr.2.2 _ (List.mem_map_of_mem hx)
      exact ⟨(term3_spec M L hL hb.1 hb.2 hu.2.le he.1 he.2 (values x hx).2.1.2 (values x hx).2.2.2.2.2
          (values x hx).2.2.2.1.1 (squares x hx).2 t).2.nonneg,
        cells.sum_upper.add_le M L t (cells.sum_upper.div_le M L t.1) (cells.sum_upper.mul_le M L t.2.1)⟩
  have U := up_squared_spec M L hL
  have r1 := row_spec M L cs (term1 beta ups) (fun x => x.S.val / beta.val + 2 * ups.val * x.W.val ^ 2) shifts few
    (fun x hx => add_nonneg (div_nonneg (values x hx).1.2 hb.2.le)
      (mul_nonneg (mul_nonneg (by norm_num) hu.2.le) (sq_nonneg _)))
    (fun x hx h => term1_spec M L hL hb.1 hb.2 hu.2.le (values x hx).1.1 (values x hx).1.2 (values x hx).2.2.1.1
      (squares x hx).1 h) inr.1
  have r2 := row_spec M L cs (term2 beta ell) (fun x => 1 / 2 * x.kappa.val * x.G.val * ell.val / beta.val) shifts few
    (fun x hx => div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (values x hx).2.2.2.2.2)
      (values x hx).2.1.2) he.2.le) hb.2.le)
    (fun x hx h => term2_spec M L hb.1 hb.2 he.1 he.2.le (values x hx).2.1.2 (values x hx).2.2.2.2.2 h) inr.2.1
  have r3 := row_spec M L cs (term3 beta ups ell)
    (fun x => 1 / 2 * x.kappa.val * x.G.val / ell.val / beta.val + 2 * ups.val * x.O.val ^ 2) shifts few
    (fun x hx => add_nonneg (div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (values x hx).2.2.2.2.2) (values x hx).2.1.2) he.2.le) hb.2.le)
      (mul_nonneg (mul_nonneg (by norm_num) hu.2.le) (sq_nonneg _)))
    (fun x hx h => term3_spec M L hL hb.1 hb.2 hu.2.le he.1 he.2 (values x hx).2.1.2 (values x hx).2.2.2.2.2
      (values x hx).2.2.2.1.1 (squares x hx).2 h) inr.2.2
  have e0 : ∀ (f : ShiftBounds → ℝ), (∀ x ∈ shifts, 0 ≤ f x) → 0 ≤ (shifts.map f).sum := by
    intro f h
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact h x hx
  have fr : ∀ term : ShiftBounds → FloatExpr, (pySum cs (shifts.map term)).InRange M L →
      (row M L cs term shifts).IsFin := fun term h => eval_isFin_of_inRange h
  have dd1 := rem d1 (by simp)
  have dd2 := rem d2 (by simp)
  have dd3 := rem d3 (by simp)
  have all : ∀ n,
      ((charge M L (row M L cs (term1 beta ups) shifts) d1).IsFin ∧
        0 ≤ (charge M L (row M L cs (term1 beta ups) shifts) d1).val ∧
        (shifts.map fun x => x.S.val / beta.val + 2 * ups.val * x.W.val ^ 2).sum + D1 n ≤
          (charge M L (row M L cs (term1 beta ups) shifts) d1).val) ∧
      ((charge M L (row M L cs (term2 beta ell) shifts) d2).IsFin ∧
        0 ≤ (charge M L (row M L cs (term2 beta ell) shifts) d2).val ∧
        (shifts.map fun x => 1 / 2 * x.kappa.val * x.G.val * ell.val / beta.val).sum + D2 n ≤
          (charge M L (row M L cs (term2 beta ell) shifts) d2).val) ∧
      ((charge M L (row M L cs (term3 beta ups ell) shifts) d3).IsFin ∧
        0 ≤ (charge M L (row M L cs (term3 beta ups ell) shifts) d3).val ∧
        (shifts.map fun x => 1 / 2 * x.kappa.val * x.G.val / ell.val / beta.val + 2 * ups.val * x.O.val ^ 2).sum
          + D3 n ≤ (charge M L (row M L cs (term3 beta ups ell) shifts) d3).val) := by
    intro n
    obtain ⟨S1, a1, n1, b1⟩ := r1
    obtain ⟨S2, a2, n2, b2⟩ := r2
    obtain ⟨S3, a3, n3, b3⟩ := r3
    refine ⟨?_, ?_, ?_⟩
    · exact finish M L (fr _ inr.1) small.1 U.1 U.2.1 U.2.2 dd1.1 dd1.2.1 dd1.2.2 (hD n).1
        (e0 _ fun x hx => add_nonneg (div_nonneg (values x hx).1.2 hb.2.le)
          (mul_nonneg (mul_nonneg (by norm_num) hu.2.le) (sq_nonneg _))) a1 n1 b1
    · exact finish M L (fr _ inr.2.1) small.2.1 U.1 U.2.1 U.2.2 dd2.1 dd2.2.1 dd2.2.2 (hD n).2.1
        (e0 _ fun x hx => div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (values x hx).2.2.2.2.2)
          (values x hx).2.1.2) he.2.le) hb.2.le) a2 n2 b2
    · exact finish M L (fr _ inr.2.2) small.2.2 U.1 U.2.1 U.2.2 dd3.1 dd3.2.1 dd3.2.2 (hD n).2.2
        (e0 _ fun x hx => add_nonneg (div_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (values x hx).2.2.2.2.2) (values x hx).2.1.2) he.2.le) hb.2.le)
          (mul_nonneg (mul_nonneg (by norm_num) hu.2.le) (sq_nonneg _))) a3 n3 b3
  obtain ⟨p, q, s⟩ := all 0
  exact ⟨⟨p.1, p.2.1, q.1, q.2.1, s.1, s.2.1⟩, fun n => ⟨(all n).1.2.2, (all n).2.1.2.2, (all n).2.2.2.2⟩⟩

/-- The hypotheses hold together: a cell without shifts, `beta = ups = ell = 1`, `d1 = d2 = d3 = 0`. -/
example : ∃ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L ∧ ∀ cs : Bool,
    (float64One.IsFin ∧ 0 < float64One.val) ∧
    (∀ d ∈ [float64Zero, float64Zero, float64Zero], d.IsFin ∧ 0 ≤ d.val ∧ d.val ≤ 10 ^ 305) ∧
    (pySum cs (([] : List ShiftBounds).map (term1 float64One float64One))).InRange M L ∧
    (row M L cs (term1 float64One float64One) []).val ≤ 10 ^ 305 := by
  obtain ⟨M, L, hL⟩ := NSOrbit.outside_v5_witness
  refine ⟨M, L, hL, fun cs => ?_⟩
  have z : (0 : FloatExpr).eval M L = float64Zero := by
    change toFloat M ((0 : ℕ) : ℝ) = float64Zero
    rw [Nat.cast_zero]; exact toFloat_exact M RoundingBallsAux.isFloat64_zero
  have i0 : (0 : FloatExpr).InRange M L := by
    change (toFloat M ((0 : ℕ) : ℝ)).IsFin
    rw [show toFloat M ((0 : ℕ) : ℝ) = float64Zero from z]
    trivial
  have s : (pySum cs ([] : List FloatExpr)).InRange M L ∧ (pySum cs ([] : List FloatExpr)).eval M L = float64Zero := by
    have nz : ¬ truthy float64Zero := fun c => c rfl
    cases cs
    · exact ⟨i0, z⟩
    · change (FloatExpr.ifNonzero 0 (0 + 0) 0).InRange M L ∧ (FloatExpr.ifNonzero 0 (0 + 0) 0).eval M L = float64Zero
      rw [FloatExpr.InRange, FloatExpr.eval, z, if_neg nz, if_neg nz]
      exact ⟨⟨i0, i0⟩, rfl⟩
  refine ⟨⟨trivial, show (0 : ℝ) < 1 from one_pos⟩, fun d hd => ?_, s.1, ?_⟩
  · have : d = float64Zero := by simpa using hd
    subst this
    refine ⟨trivial, le_rfl, ?_⟩
    change (0 : ℝ) ≤ 10 ^ 305
    positivity
  · change ((pySum cs ([] : List FloatExpr)).eval M L).val ≤ 10 ^ 305
    rw [s.2]
    change (0 : ℝ) ≤ 10 ^ 305
    positivity

end cells.suprema_stage

#print axioms cells.suprema_stage.charges_table.contract
