import Audit.cells.budgets
import Audit.cells.SumUpper
import NSOrbit.Proofs.LapRnd219Aux2
import NSOrbit.Proofs.OutsideV5WitnessMain

/-!
# `cells/leaf_data.py`: `CellBlock._mode`, lines 360-368

Page: `leaf_data.md`, section `CellBlock._mode`. The step: the charges of the shifts `d` whose block `|l| + d` lies
beyond the last block are summed, added to the charges of the mode and raised by `UP`.

A Python sum is `pySum cs` of the supporting files (`cs` says whether `sum` is compensated). Which shifts are in the list
(`abs(l) + d > top_block`) and the rest of the table that `_mode` returns are outside Lean.
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Aux2 Common
open cells.budgets (UP_val)

namespace cells.leaf_data

/-- `de[d][0]`, `de[d][1]`, `de[d][4]` for one shift: `S_d`, `G_d`, `kappa_d`. -/
structure BeyondShift where
  S : Float64Val
  G : Float64Val
  kappa : Float64Val

/-- The four charges `x_om`, `x_s`, `x_v`, `ups` of a mode. A charge that the table does not hold is 0. -/
structure ModeExtra where
  om : Float64Val
  s : Float64Val
  v : Float64Val
  ups : Float64Val

/-- Line 363: `beta * de[d][0]`. -/
noncomputable def beyond_om (beta : Float64Val) (x : BeyondShift) : FloatExpr :=
  FloatExpr.held beta * FloatExpr.held x.S

/-- Line 364: `beta * .5 * de[d][4] * de[d][1] * ell`. -/
noncomputable def beyond_s (beta ell : Float64Val) (x : BeyondShift) : FloatExpr :=
  FloatExpr.held beta * FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G * FloatExpr.held ell

/-- Line 365: `beta * .5 * de[d][4] * de[d][1] / ell`. -/
noncomputable def beyond_v (beta ell : Float64Val) (x : BeyondShift) : FloatExpr :=
  FloatExpr.held beta * FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G / FloatExpr.held ell

/-- Line 366: `len(off) / S.rule.upsilon`. -/
noncomputable def beyond_ups (M : ArithModel) (upsilon : Float64Val) (n : ℕ) : Float64Val :=
  M.div_rn (toFloat M (n : ℝ)) upsilon

/-- Line 368: `(extra.get(k, 0.) + v) * UP`. -/
noncomputable def beyond_add (M : ArithModel) (old v : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn old v) (cells.budgets.UP M)

/-- `CellBlock._mode`, lines 360-368. `off` is the list of the shifts beyond the last block. -/
noncomputable def CellBlock._mode (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (beta upsilon ell : Float64Val)
    (off : List BeyondShift) (extra : ModeExtra) : ModeExtra :=
  if off = [] then extra
  else
    ⟨beyond_add M extra.om ((pySum cs (off.map (beyond_om beta))).eval M L),
      beyond_add M extra.s ((pySum cs (off.map (beyond_s beta ell))).eval M L),
      beyond_add M extra.v ((pySum cs (off.map (beyond_v beta ell))).eval M L),
      beyond_add M extra.ups (beyond_ups M upsilon off.length)⟩

/-- **`_mode`, the step.** The new charges are finite, not negative, and at least the old ones plus
`sum beta S_d`, `sum beta kappa_d G_d ell / 2`, `sum beta kappa_d G_d / (2 ell)` and `|D| / upsilon`. Without a shift
in the list nothing changes. `in_range`: no underflow or overflow in the products and quotients of lines 363-365
(the rerun, `checks/underflow.py:141-146, 206`); it also asks the additions of the three sums to be finite, which no
line tests (by hand: at most 100 terms, each below `10^301`). `inverse`: the same for `1 / upsilon`, which is what the rerun forms (not `len(off) / upsilon`). `old`: the
old charges are finite, not negative (contract of `mode_charges`) and at most `10^305` (`ChargeSizes.lean`). The list
has at most 2000 entries; no line of this stage tests this, but the data checks bound `|l|` by 100, so it has at most
100 (by reading, page). That the added sums are far from overflow
follows from `in_range` and the length (`SumUpper.lean`). -/
def CellBlock._mode.Contract (M : ArithModel) (L : ArithLibsV5) (cs : Bool) : Prop :=
  ∀ (beta upsilon ell : Float64Val) (off : List BeyondShift) (extra : ModeExtra),
    OutsideFactsV5 M L →
    (∀ x ∈ off, (x.S.IsFin ∧ 0 ≤ x.S.val) ∧ (x.G.IsFin ∧ 0 ≤ x.G.val) ∧ (x.kappa.IsFin ∧ 0 ≤ x.kappa.val)) →
    off.length ≤ 2000 →
    (beta.IsFin ∧ 0 < beta.val) → (upsilon.IsFin ∧ 0 < upsilon.val) → (ell.IsFin ∧ 0 < ell.val) →
    (∀ c ∈ [extra.om, extra.s, extra.v, extra.ups], c.IsFin ∧ 0 ≤ c.val ∧ c.val ≤ 10 ^ 305) →
    ((pySum cs (off.map (beyond_om beta))).InRange M L ∧ (pySum cs (off.map (beyond_s beta ell))).InRange M L ∧
      (pySum cs (off.map (beyond_v beta ell))).InRange M L) →
    (off ≠ [] → Noted M (M.div_rn (toFloat M 1) upsilon) ((toFloat M (1 : ℝ)).val ≠ 0)) →
    let out := CellBlock._mode M L cs beta upsilon ell off extra
    (out.om.IsFin ∧ 0 ≤ out.om.val ∧ extra.om.val + (off.map fun x => beta.val * x.S.val).sum ≤ out.om.val) ∧
    (out.s.IsFin ∧ 0 ≤ out.s.val ∧
      extra.s.val + (off.map fun x => beta.val * (1 / 2) * x.kappa.val * x.G.val * ell.val).sum ≤ out.s.val) ∧
    (out.v.IsFin ∧ 0 ≤ out.v.val ∧
      extra.v.val + (off.map fun x => beta.val * (1 / 2) * x.kappa.val * x.G.val / ell.val).sum ≤ out.v.val) ∧
    (out.ups.IsFin ∧ 0 ≤ out.ups.val ∧ extra.ups.val + (off.length : ℝ) / upsilon.val ≤ out.ups.val) ∧
    (off = [] → out = extra)

/-! ### Terms -/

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
  · exact Or.inr (by linarith only [hx, y0])

private lemma N0_sum (l : List ℝ) (h : ∀ y ∈ l, N0 y) : N0 l.sum := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (List.mem_cons_self ..)).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma N0_noted {M : ArithModel} {v : Float64Val} {P : Prop} (h : Noted M v P) (v0 : 0 ≤ v.val) :
    N0 v.val := by
  by_cases z : v.val = 0
  · exact Or.inl z
  · have := h.2.2.2 z
    rw [abs_of_nonneg v0] at this
    exact Or.inr this

/-- One more factor. -/
private lemma times_part (M : ArithModel) {a g : Float64Val} {x : ℝ} {k : ℕ} (x0 : 0 ≤ x) (ha : HasLower k x a.val)
    (g0 : 0 ≤ g.val) (noted : Noted M (M.mul_rn a g) (a.val ≠ 0 ∧ g.val ≠ 0)) :
    HasLower (k + 1) (x * g.val) (M.mul_rn a g).val ∧ N0 (M.mul_rn a g).val := by
  have a0 : 0 ≤ a.val := hasLower_nonneg x0 ha
  have c := hasLower_trans (hasLower_mul x0 g0 ha (hasLower_zero g.val)) (hasLower_mul_rn_noted M a0 g0 noted)
  exact ⟨c, N0_noted noted (hasLower_nonneg (mul_nonneg x0 g0) c)⟩

private lemma om_spec (M : ArithModel) (L : ArithLibsV5) {beta : Float64Val} (b0 : 0 ≤ beta.val) {x : BeyondShift}
    (S0 : 0 ≤ x.S.val) (inr : (beyond_om beta x).InRange M L) :
    HasLower 13 (beta.val * x.S.val) ((beyond_om beta x).eval M L).val ∧
      N0 ((beyond_om beta x).eval M L).val := by
  obtain ⟨-, -, noted⟩ := inr
  change Noted M (M.mul_rn beta x.S) (beta.val ≠ 0 ∧ x.S.val ≠ 0) at noted
  obtain ⟨c, n⟩ := times_part M (k := 0) b0 (hasLower_zero beta.val) S0 noted
  exact ⟨hasLower_mono (mul_nonneg b0 S0) (by norm_num) c, n⟩

/-- `beta * .5 * kappa * G`: three roundings. -/
private lemma three_part (M : ArithModel) (L : ArithLibsV5) {beta k g : Float64Val} (b0 : 0 ≤ beta.val)
    (k0 : 0 ≤ k.val) (g0 : 0 ≤ g.val)
    (inr : (FloatExpr.held beta * FloatExpr.lit (1 / 2) * FloatExpr.held k * FloatExpr.held g).InRange M L) :
    let P := (FloatExpr.held beta * FloatExpr.lit (1 / 2) * FloatExpr.held k * FloatExpr.held g).eval M L
    HasLower 3 (beta.val * (1 / 2) * k.val * g.val) P.val ∧ P.IsFin := by
  intro P
  obtain ⟨h2, -, n3⟩ := inr
  obtain ⟨h1, -, n2⟩ := h2
  obtain ⟨-, -, n1⟩ := h1
  have eh : toFloat M (1 / 2 : ℝ) = .finite (1 / 2) NSOrbit.LapRnd219Aux1.isFloat64_half :=
    toFloat_exact M NSOrbit.LapRnd219Aux1.isFloat64_half
  have hv : (toFloat M (1 / 2 : ℝ)).val = 1 / 2 := by rw [eh]; rfl
  set h := toFloat M (1 / 2 : ℝ) with hh
  change Noted M (M.mul_rn beta h) (beta.val ≠ 0 ∧ h.val ≠ 0) at n1
  have s1 := (times_part M (k := 0) b0 (hasLower_zero beta.val) (by rw [hv]; norm_num) n1).1
  rw [hv] at s1
  change Noted M (M.mul_rn (M.mul_rn beta h) k) ((M.mul_rn beta h).val ≠ 0 ∧ k.val ≠ 0) at n2
  have s2 := (times_part M (mul_nonneg b0 (by norm_num)) s1 k0 n2).1
  change Noted M (M.mul_rn (M.mul_rn (M.mul_rn beta h) k) g)
    ((M.mul_rn (M.mul_rn beta h) k).val ≠ 0 ∧ g.val ≠ 0) at n3
  have s3 := (times_part M (mul_nonneg (mul_nonneg b0 (by norm_num)) k0) s2 g0 n3).1
  exact ⟨s3, n3.1⟩

private lemma s_spec (M : ArithModel) (L : ArithLibsV5) {beta ell : Float64Val} (b0 : 0 ≤ beta.val)
    (e0 : 0 ≤ ell.val) {x : BeyondShift} (G0 : 0 ≤ x.G.val) (k0 : 0 ≤ x.kappa.val)
    (inr : (beyond_s beta ell x).InRange M L) :
    HasLower 13 (beta.val * (1 / 2) * x.kappa.val * x.G.val * ell.val) ((beyond_s beta ell x).eval M L).val ∧
      N0 ((beyond_s beta ell x).eval M L).val := by
  obtain ⟨h3, -, n4⟩ := inr
  obtain ⟨s3, -⟩ := three_part M L b0 k0 G0 h3
  set A := (FloatExpr.held beta * FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G).eval M L
    with hA
  change Noted M (M.mul_rn A ell) (A.val ≠ 0 ∧ ell.val ≠ 0) at n4
  have x0 : 0 ≤ beta.val * (1 / 2) * x.kappa.val * x.G.val :=
    mul_nonneg (mul_nonneg (mul_nonneg b0 (by norm_num)) k0) G0
  obtain ⟨c, n⟩ := times_part M x0 s3 e0 n4
  exact ⟨hasLower_mono (mul_nonneg x0 e0) (by norm_num) c, n⟩

private lemma v_spec (M : ArithModel) (L : ArithLibsV5) {beta ell : Float64Val} (b0 : 0 ≤ beta.val)
    (ef : ell.IsFin) (e0 : 0 < ell.val) {x : BeyondShift} (G0 : 0 ≤ x.G.val) (k0 : 0 ≤ x.kappa.val)
    (inr : (beyond_v beta ell x).InRange M L) :
    HasLower 13 (beta.val * (1 / 2) * x.kappa.val * x.G.val / ell.val) ((beyond_v beta ell x).eval M L).val ∧
      N0 ((beyond_v beta ell x).eval M L).val := by
  obtain ⟨h3, -, n4⟩ := inr
  obtain ⟨s3, Af⟩ := three_part M L b0 k0 G0 h3
  set A := (FloatExpr.held beta * FloatExpr.lit (1 / 2) * FloatExpr.held x.kappa * FloatExpr.held x.G).eval M L
    with hA
  change Noted M (M.div_rn A ell) (A.val ≠ 0) at n4
  have x0 : 0 ≤ beta.val * (1 / 2) * x.kappa.val * x.G.val :=
    mul_nonneg (mul_nonneg (mul_nonneg b0 (by norm_num)) k0) G0
  have A0 : 0 ≤ A.val := hasLower_nonneg x0 s3
  have c := hasLower_trans (hasLower_div_right_exact e0 s3) (hasLower_div_rn_noted M Af ef A0 e0 n4)
  exact ⟨hasLower_mono (div_nonneg x0 e0.le) (by norm_num) c,
    N0_noted n4 (hasLower_nonneg (div_nonneg x0 e0.le) c)⟩

/-- The computed sum is not much below the exact one. -/
private lemma sum_spec (M : ArithModel) (L : ArithLibsV5) (cs : Bool) (term : BeyondShift → FloatExpr)
    (exact_ : BeyondShift → ℝ) (off : List BeyondShift) (few : off.length ≤ 2000) (e0 : ∀ x ∈ off, 0 ≤ exact_ x)
    (spec : ∀ x ∈ off, (term x).InRange M L →
      HasLower 13 (exact_ x) ((term x).eval M L).val ∧ N0 ((term x).eval M L).val)
    (inr : (pySum cs (off.map term)).InRange M L) :
    0 ≤ (off.map exact_).sum ∧ ∃ S' : ℝ, (1 - u) ^ 13 * (off.map exact_).sum ≤ S' ∧ N0 S' ∧
      (1 - u) ^ 2000 * S' ≤ ((pySum cs (off.map term)).eval M L).val := by
  have each : ∀ x ∈ off,
      HasLower 13 (exact_ x) ((term x).eval M L).val ∧ N0 ((term x).eval M L).val := fun x hx =>
    spec x hx (pySum_inRange_elems inr (term x) (List.mem_map_of_mem hx))
  refine ⟨List.sum_nonneg fun y hy => ?_, (off.map fun x => ((term x).eval M L).val).sum, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact e0 x hx
  · rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun x hx => (each x hx).1
  · refine N0_sum _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (each x hx).2
  · have nn : ∀ y ∈ off.map term, 0 ≤ y.num M L := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (each x hx).2.nonneg
    have h := pySum_hasLower M L cs (off.map term) (by rwa [List.length_map]) nn inr
    have e : ((off.map term).map fun x => x.num M L) = off.map fun x => ((term x).eval M L).val := by
      rw [List.map_map]; rfl
    rw [e] at h
    have s0 : 0 ≤ (off.map fun x => ((term x).eval M L).val).sum := by
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (each x hx).2.nonneg
    exact hasLower_mono s0 (by rw [List.length_map]; omega) h

/-! ### The addition and the factor `UP` -/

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

private lemma add_spec (M : ArithModel) {old v : Float64Val} {S S' : ℝ} (of_ : old.IsFin) (o0 : 0 ≤ old.val)
    (oB : old.val ≤ 10 ^ 305) (vf : v.IsFin) (vB : v.val ≤ 10 ^ 305) (S0 : 0 ≤ S) (SS : (1 - u) ^ 13 * S ≤ S')
    (n : N0 S') (Sv : (1 - u) ^ 2000 * S' ≤ v.val) :
    (beyond_add M old v).IsFin ∧ 0 ≤ (beyond_add M old v).val ∧ old.val + S ≤ (beyond_add M old v).val := by
  have u0 := u_nonneg
  have v0 : 0 ≤ 1 - u := one_sub_u_nonneg
  have U9 := UP_val M
  have vn : 0 ≤ v.val := le_trans (mul_nonneg (pow_nonneg v0 _) n.nonneg) Sv
  have h305 : (10 : ℝ) ^ 305 ≤ 2 ^ (1019 : ℤ) := by
    have h := big1
    rw [show (1020 : ℤ) = 1019 + 1 from rfl, zpow_add_one₀ two_ne_zero, mul_comm ((2 : ℝ) ^ (1019 : ℤ))] at h
    exact le_of_mul_le_mul_left h two_pos
  have q0 : 0 ≤ old.val + v.val := add_nonneg o0 vn
  have two : (2 : ℝ) ^ (1019 : ℤ) + 2 ^ (1019 : ℤ) = 2 ^ (1020 : ℤ) := by
    rw [show (1020 : ℤ) = 1019 + 1 from rfl, zpow_add_one₀ two_ne_zero, mul_two]
  have A := round_fin M q0 1020 (by norm_num) (by norm_num)
    (by rw [← two]; exact add_le_add (oB.trans h305) (vB.trans h305))
  rw [← add_fin M of_ vf] at A
  set y := M.add_rn old v with hy
  obtain ⟨yf, yv, yB⟩ := A
  rw [← yv] at yB
  have y0 : 0 ≤ y.val := by rw [yv]; exact NSOrbit.LapRnd219Aux1.rn_nonneg M q0
  have oy : old.val ≤ y.val := by
    rw [yv]; exact le_rn_of_le M (isFloat64Unbounded_val of_) (le_add_of_nonneg_right vn)
  have Uv : (cells.budgets.UP M).val = 1 + 9008 * u := U9.2
  have U1 : (1 : ℝ) ≤ (cells.budgets.UP M).val := by rw [Uv]; linarith only [u0]
  have U2 : (cells.budgets.UP M).val ≤ 2 := by rw [Uv, u_eq]; norm_num
  have z0 : 0 ≤ y.val * (cells.budgets.UP M).val := mul_nonneg y0 (le_trans zero_le_one U1)
  have zB : y.val * (cells.budgets.UP M).val ≤ 2 ^ (1021 : ℤ) := by
    rw [show (1021 : ℤ) = 1020 + 1 from rfl, zpow_add_one₀ two_ne_zero]
    exact mul_le_mul yB U2 (le_trans zero_le_one U1) (by positivity)
  have C := round_fin M z0 1021 (by norm_num) (by norm_num) zB
  rw [← mul_fin M yf U9.1] at C
  change (beyond_add M old v).IsFin ∧ (beyond_add M old v).val = M.rn (y.val * (cells.budgets.UP M).val) ∧ _ at C
  obtain ⟨cf, cv, -⟩ := C
  have yc : y.val ≤ (beyond_add M old v).val := by
    rw [cv]; exact le_rn_of_le M (isFloat64Unbounded_val yf) (le_mul_of_one_le_right y0 U1)
  refine ⟨cf, y0.trans yc, ?_⟩
  rcases n with z | big
  · have : S = 0 := by
      have h := SS
      rw [z] at h
      have pos : 0 < (1 - u) ^ 13 := pow_pos (by rw [u_eq]; norm_num) _
      exact le_antisymm (nonpos_of_mul_nonpos_right h pos) S0
    rw [this, add_zero]
    exact oy.trans yc
  · have k : 1 - 2000 * u ≤ (1 - u) ^ 2000 := by
      simpa using NSOrbit.KitFloat.bernoulli_one_sub_u 2000
    have k13 : 1 - 13 * u ≤ (1 - u) ^ 13 := by simpa using NSOrbit.KitFloat.bernoulli_one_sub_u 13
    have S'0 : 0 ≤ S' := le_trans (by positivity) big
    have a0 : 0 ≤ 1 - 2000 * u := by rw [u_eq]; norm_num
    have a1 : 0 ≤ 1 - 13 * u := by rw [u_eq]; norm_num
    have vl : (1 - 2000 * u) * S' ≤ v.val := le_trans (mul_le_mul_of_nonneg_right k S'0) Sv
    have yl : (1 - u) * (old.val + v.val) ≤ y.val := by
      rw [yv]
      exact rn_add_ge M (isFloat64Unbounded_val of_) (isFloat64Unbounded_val vf) q0
    have pn : (2 : ℝ) ^ (-1022 : ℤ) ≤ y.val * (cells.budgets.UP M).val := by
      have h1 : (1 - 2000 * u) * (2 : ℝ) ^ (-1022 : ℤ) ≤ old.val + v.val :=
        ((mul_le_mul_of_nonneg_left big a0).trans vl).trans (le_add_of_nonneg_left o0)
      have h2 := (mul_le_mul_of_nonneg_left h1 v0).trans yl
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (cells.budgets.UP M).val from le_trans zero_le_one U1)
      have c1 : (1 : ℝ) ≤ (1 - u) * (1 - 2000 * u) * (cells.budgets.UP M).val := by rw [Uv, u_eq]; norm_num
      refine le_trans (le_mul_of_one_le_left (by positivity) c1) (le_trans (le_of_eq ?_) h3)
      ring
    have cl : (1 - u) * (y.val * (cells.budgets.UP M).val) ≤ (beyond_add M old v).val := by
      rw [cv]; exact rn_ge_of_normal M pn
    have Sl : (1 - 2000 * u) * ((1 - 13 * u) * S) ≤ v.val :=
      (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right k13 S0) SS) a0).trans vl
    have h1 := (mul_le_mul_of_nonneg_left (add_le_add (le_refl old.val) Sl) v0).trans yl
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (cells.budgets.UP M).val from le_trans zero_le_one U1)
    have h3 := (mul_le_mul_of_nonneg_left h2 v0).trans cl
    have c2 : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (cells.budgets.UP M).val) := by rw [Uv, u_eq]; norm_num
    have c3 : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (cells.budgets.UP M).val) * ((1 - 2000 * u) * (1 - 13 * u)) := by
      rw [Uv, u_eq]; norm_num
    have e : (1 - u) * ((1 - u) * (old.val + (1 - 2000 * u) * ((1 - 13 * u) * S)) * (cells.budgets.UP M).val) =
        (1 - u) * ((1 - u) * (cells.budgets.UP M).val) * old.val +
          (1 - u) * ((1 - u) * (cells.budgets.UP M).val) * ((1 - 2000 * u) * (1 - 13 * u)) * S := by ring
    rw [e] at h3
    exact le_trans (add_le_add (le_mul_of_one_le_left o0 c2) (le_mul_of_one_le_left S0 c3)) h3

/-! ### Line 366: the number of shifts over `upsilon` -/

/-- The rerun forms `1 / upsilon`. From its test: `len(off) / upsilon` is finite, at most `10^305`, at most one rounding
below the exact quotient, and in the normal range. -/
private lemma ups_spec (M : ArithModel) {upsilon : Float64Val} (uf : upsilon.IsFin) (u0 : 0 < upsilon.val) {n : ℕ}
    (n1 : 1 ≤ n) (few : n ≤ 2000)
    (noted : Noted M (M.div_rn (toFloat M 1) upsilon) ((toFloat M (1 : ℝ)).val ≠ 0)) :
    (beyond_ups M upsilon n).IsFin ∧ (beyond_ups M upsilon n).val ≤ 10 ^ 305 ∧
      HasLower 1 ((n : ℝ) / upsilon.val) (beyond_ups M upsilon n).val ∧ N0 (beyond_ups M upsilon n).val := by
  have one : toFloat M (1 : ℝ) = .finite 1 RoundingBallsAux.isFloat64_one :=
    toFloat_exact M RoundingBallsAux.isFloat64_one
  have nat : IsFloat64 (n : ℝ) := by
    have h : (n : ℝ) ≤ 2 ^ (11 : ℤ) := by
      have : (n : ℝ) ≤ 2000 := by exact_mod_cast few
      exact this.trans (by norm_num)
    refine ⟨⟨(n : ℤ), 0, ?_, by norm_num, by simp⟩, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      have : (n : ℤ) ≤ 2000 := by exact_mod_cast few
      exact this.trans (by norm_num)
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have f := RoundingBallsAux.isFloat64_zpow 11 (by norm_num) (by norm_num)
      exact h.trans ((le_abs_self _).trans f.2)
  have lv : toFloat M (n : ℝ) = .finite _ nat := toFloat_exact M nat
  have top := cells.sum_upper.noted_le M noted
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin uf
  change 0 < y at u0
  have e1 : M.div_rn (toFloat M 1) (.finite y hy) = roundRNVal M.rn M.rn_mem (1 / y) := by
    rw [one, M.div_rn_fin _ _ _ _ u0.ne']
  have en : beyond_ups M (.finite y hy) n = roundRNVal M.rn M.rn_mem ((n : ℝ) / y) := by
    unfold beyond_ups
    rw [lv, M.div_rn_fin _ _ _ _ u0.ne']
  rw [e1] at noted top
  have q1v := roundRNVal_val M noted.1
  have y0 : (0 : ℝ) ≤ 1 / y := div_nonneg zero_le_one u0.le
  have q1n : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (1 / y) := by
    have nz : (roundRNVal M.rn M.rn_mem (1 / y)).val ≠ 0 := fun h => noted.2.2.1 h (by rw [one]; exact one_ne_zero)
    have h := noted.2.2.2 nz
    rwa [q1v, abs_of_nonneg (NSOrbit.LapRnd219Aux1.rn_nonneg M y0)] at h
  have inv : 1 / y ≤ 2 ^ (1000 : ℤ) := by
    by_contra h
    have h2 := le_rn_of_le M (RoundingBallsAux.isFloat64_zpow 1000 (by norm_num) (by norm_num)).1 (not_le.1 h).le
    rw [q1v] at top
    have big : (2 : ℝ) * 10 ^ 300 < 2 ^ (1000 : ℤ) := by
      rw [show (1000 : ℤ) = ((250 + 250 + 250 + 250 : ℕ) : ℤ) from rfl, zpow_natCast,
        show (300 : ℕ) = 150 + 150 from rfl, pow_add, pow_add, pow_add, pow_add]
      norm_num
    exact lt_irrefl _ (lt_of_le_of_lt (h2.trans top) big)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have bound : (n : ℝ) / y ≤ 2 ^ (1011 : ℤ) := by
    have nR : (n : ℝ) ≤ 2 ^ (11 : ℤ) := by
      have : (n : ℝ) ≤ 2000 := by exact_mod_cast few
      exact this.trans (by norm_num)
    rw [div_eq_mul_one_div]
    refine le_trans (mul_le_mul nR inv y0 (by positivity)) (le_of_eq ?_)
    rw [← zpow_add₀ (two_ne_zero' ℝ)]
    norm_num
  have mono : M.rn (1 / y) ≤ M.rn ((n : ℝ) / y) :=
    NSOrbit.LapRnd219Aux1.rn_mono M (div_le_div_of_nonneg_right (by exact_mod_cast n1) u0.le)
  obtain ⟨f, v, b⟩ := round_fin M (div_nonneg n0 u0.le) 1011 (by norm_num) (by norm_num) bound
  rw [en]
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ (roundRNVal M.rn M.rn_mem ((n : ℝ) / y)).val := by
    rw [v]
    exact q1n.trans mono
  refine ⟨f, ?_, ?_, Or.inr low⟩
  · rw [v]
    refine b.trans ?_
    rw [show (1011 : ℤ) = ((250 + 250 + 250 + 250 + 11 : ℕ) : ℤ) from rfl, zpow_natCast,
      show (305 : ℕ) = 150 + 155 from rfl, pow_add, pow_add, pow_add, pow_add, pow_add]
    norm_num
  · unfold HasLower
    rw [pow_one]
    change (1 - u) * ((n : ℝ) / y) ≤ (roundRNVal M.rn M.rn_mem ((n : ℝ) / y)).val
    by_cases h : (2 : ℝ) ^ (-1022 : ℤ) ≤ (n : ℝ) / y
    · rw [v]
      exact rn_ge_of_normal M h
    · refine le_trans (mul_le_of_le_one_left (div_nonneg n0 u0.le) ?_) (le_trans (not_le.1 h).le low)
      have := u_nonneg
      linarith only [this]

/-! ### The contract -/

theorem CellBlock._mode.contract (M : ArithModel) (L : ArithLibsV5) (cs : Bool) :
    CellBlock._mode.Contract M L cs := by
  intro beta upsilon ell off extra _ values few hb hu he old inr quot out
  have small : ((pySum cs (off.map (beyond_om beta))).eval M L).val ≤ 10 ^ 305 ∧
      ((pySum cs (off.map (beyond_s beta ell))).eval M L).val ≤ 10 ^ 305 ∧
      ((pySum cs (off.map (beyond_v beta ell))).eval M L).val ≤ 10 ^ 305 ∧
      (off ≠ [] → (beyond_ups M upsilon off.length).val ≤ 10 ^ 305) := by
    refine ⟨cells.sum_upper.pySum_le_1e305 M L cs (beyond_om beta) off few (fun x hx => ?_) inr.1,
      cells.sum_upper.pySum_le_1e305 M L cs (beyond_s beta ell) off few (fun x hx => ?_) inr.2.1,
      cells.sum_upper.pySum_le_1e305 M L cs (beyond_v beta ell) off few (fun x hx => ?_) inr.2.2,
      fun h => (ups_spec M hu.1 hu.2 (List.length_pos_of_ne_nil h) few (quot h)).2.1⟩
    · have t : (beyond_om beta x).InRange M L := pySum_inRange_elems inr.1 _ (List.mem_map_of_mem hx)
      exact ⟨(om_spec M L hb.2.le (values x hx).1.2 t).2.nonneg,
        (cells.sum_upper.mul_le M L t).trans cells.sum_upper.to_301⟩
    · have t : (beyond_s beta ell x).InRange M L := pySum_inRange_elems inr.2.1 _ (List.mem_map_of_mem hx)
      exact ⟨(s_spec M L hb.2.le he.2.le (values x hx).2.1.2 (values x hx).2.2.2 t).2.nonneg,
        (cells.sum_upper.mul_le M L t).trans cells.sum_upper.to_301⟩
    · have t : (beyond_v beta ell x).InRange M L := pySum_inRange_elems inr.2.2 _ (List.mem_map_of_mem hx)
      exact ⟨(v_spec M L hb.2.le he.1 he.2 (values x hx).2.1.2 (values x hx).2.2.2 t).2.nonneg,
        (cells.sum_upper.div_le M L t).trans cells.sum_upper.to_301⟩
  have o1 := old extra.om (by simp)
  have o2 := old extra.s (by simp)
  have o3 := old extra.v (by simp)
  have o4 := old extra.ups (by simp)
  by_cases empty : off = []
  · have e : out = extra := if_pos empty
    rw [e, empty]
    simp only [List.map_nil, List.sum_nil, add_zero, List.length_nil, Nat.cast_zero, zero_div]
    exact ⟨⟨o1.1, o1.2.1, le_rfl⟩, ⟨o2.1, o2.2.1, le_rfl⟩, ⟨o3.1, o3.2.1, le_rfl⟩, ⟨o4.1, o4.2.1, le_rfl⟩,
      fun _ => trivial⟩
  have e : out = ⟨beyond_add M extra.om ((pySum cs (off.map (beyond_om beta))).eval M L),
      beyond_add M extra.s ((pySum cs (off.map (beyond_s beta ell))).eval M L),
      beyond_add M extra.v ((pySum cs (off.map (beyond_v beta ell))).eval M L),
      beyond_add M extra.ups (beyond_ups M upsilon off.length)⟩ := if_neg empty
  rw [e]
  have r1 := sum_spec M L cs (beyond_om beta) (fun x => beta.val * x.S.val) off few
    (fun x hx => mul_nonneg hb.2.le (values x hx).1.2)
    (fun x hx h => om_spec M L hb.2.le (values x hx).1.2 h) inr.1
  have r2 := sum_spec M L cs (beyond_s beta ell) (fun x => beta.val * (1 / 2) * x.kappa.val * x.G.val * ell.val) off
    few (fun x hx => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb.2.le (by norm_num)) (values x hx).2.2.2)
      (values x hx).2.1.2) he.2.le)
    (fun x hx h => s_spec M L hb.2.le he.2.le (values x hx).2.1.2 (values x hx).2.2.2 h) inr.2.1
  have r3 := sum_spec M L cs (beyond_v beta ell) (fun x => beta.val * (1 / 2) * x.kappa.val * x.G.val / ell.val) off
    few (fun x hx => div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb.2.le (by norm_num)) (values x hx).2.2.2)
      (values x hx).2.1.2) he.2.le)
    (fun x hx h => v_spec M L hb.2.le he.1 he.2 (values x hx).2.1.2 (values x hx).2.2.2 h) inr.2.2
  obtain ⟨p1, S1, a1, n1, b1⟩ := r1
  obtain ⟨p2, S2, a2, n2, b2⟩ := r2
  obtain ⟨p3, S3, a3, n3, b3⟩ := r3
  have c1 := add_spec M o1.1 o1.2.1 o1.2.2 (eval_isFin_of_inRange inr.1) small.1 p1 a1 n1 b1
  have c2 := add_spec M o2.1 o2.2.1 o2.2.2 (eval_isFin_of_inRange inr.2.1) small.2.1 p2 a2 n2 b2
  have c3 := add_spec M o3.1 o3.2.1 o3.2.2 (eval_isFin_of_inRange inr.2.2) small.2.2.1 p3 a3 n3 b3
  -- the number of shifts over upsilon
  obtain ⟨qf, -, hq, nq⟩ := ups_spec M hu.1 hu.2 (List.length_pos_of_ne_nil empty) few (quot empty)
  have S0 : 0 ≤ (off.length : ℝ) / upsilon.val := div_nonneg (Nat.cast_nonneg _) hu.2.le
  have T0 : 0 ≤ (beyond_ups M upsilon off.length).val := hasLower_nonneg S0 hq
  have c4 := add_spec M (v := beyond_ups M upsilon off.length) o4.1 o4.2.1 o4.2.2 qf (small.2.2.2 empty) S0
    (hasLower_mono S0 (by norm_num : 1 ≤ 13) hq) nq
    (mul_le_of_le_one_left T0 (pow_le_one₀ one_sub_u_nonneg (by have := u_nonneg; linarith only [this])))
  exact ⟨c1, c2, c3, c4, fun h => absurd h empty⟩

/-- The hypotheses hold together: no shift beyond the last block, `beta = upsilon = ell = 1`, charges 0. -/
example : ∃ (M : ArithModel) (L : ArithLibsV5), OutsideFactsV5 M L ∧ ∀ cs : Bool,
    (float64One.IsFin ∧ 0 < float64One.val) ∧
    (∀ c ∈ [float64Zero, float64Zero, float64Zero, float64Zero], c.IsFin ∧ 0 ≤ c.val ∧ c.val ≤ 10 ^ 305) ∧
    (pySum cs (([] : List BeyondShift).map (beyond_om float64One))).InRange M L ∧
    ((pySum cs (([] : List BeyondShift).map (beyond_om float64One))).eval M L).val ≤ 10 ^ 305 := by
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
  refine ⟨⟨trivial, show (0 : ℝ) < 1 from one_pos⟩, fun c hc => ?_, s.1, ?_⟩
  · have : c = float64Zero := by simpa using hc
    subst this
    refine ⟨trivial, le_rfl, ?_⟩
    change (0 : ℝ) ≤ 10 ^ 305
    positivity
  · change ((pySum cs ([] : List FloatExpr)).eval M L).val ≤ 10 ^ 305
    rw [s.2]
    change (0 : ℝ) ≤ 10 ^ 305
    positivity

end cells.leaf_data

#print axioms cells.leaf_data.CellBlock._mode.contract
