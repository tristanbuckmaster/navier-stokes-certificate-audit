import Audit.weights.tail

/-!
# `weights/tail.py`: `tail_enclosures`, the outputs that `tail.lean` does not have

Page: `tail.md`. `tail.lean` has `tail_enclosures` for one mesh cell, one side and one class (conclusions 3, 6, 7)
and `contract_of_finite_doubles`. This file adds the other fields of the returned object (conclusions 1, 2, 4, 5)
and the test of the forces (conclusion 9).

`tail_enclosures.Contract` is the statement under the assumptions of the page. It does NOT assume that the six
doubles `2 t0 … 2 t4`, `2 η` are finite. It is proved in `TailStep1a.lean` (`tail_enclosures.contract`). Step 1a of
the page needs two things, and both stand in the statement: the arrays `X` are below `2^128` (stored with 32 binary digits), and the
entry of the class `L+1` of the same cell passes too (line 224 tests the whole table). Without either one the
statement is false (found by hand, not checked in Lean: `2 t3 = +∞` with a huge `X_omega`; `2 t2 = +∞` with a first
mesh point near 0).
`tail_enclosures.contract_of_finite_doubles_all` proves the same conclusions when the six doubles are finite.

Not in Lean: the fields `weights`, `potentials`, `BT`, `BX`, `grid`, `harmonics` are the given objects, passed on
(glue); `rounding_use` is information only (conclusion 8); `Q_up` is the number that `SplineCells.__init__` gives,
and `Q_up ≥ Q` is the conclusion of that function. One data set for which all the assumptions hold together and both
runs have a result is in `TailRunExample.lean` (`tail_enclosures.premises_hold`).
-/

open NSOrbit NSOrbit.KitFloat NSOrbit.Rnd3a NSOrbit.Rnd5a Common

namespace weights.tail

/-- What the added fields read besides the numbers of `Cell`: the last level `L`, the modes `(n, l)` of the forces,
`Q_up` of the cell, and the potentials `gradomega_nonmean_sup` and `g0` of the cell. -/
structure Extra where
  L : ℕ
  forcing : List (ℤ × ℤ)
  Q_up : Float64Val
  Pn : Float64Val
  P0 : Float64Val

/-- The other fields of the returned object, for one mesh cell and one side. -/
structure Fields where
  (L0 c_mu a_lo a_hi mF : Float64Val)
  (levels : List ℕ) (n_classes : ℕ)
  (gradomega_first s_up s_lo t_up inv_t Q_up : Float64Val)
  (first : Bool)
  (lam gp g0 : Float64Val)
  (eps mu : _root_.MidRad .real)
  (G G' eps_on mu_on : Float64Val)

/-- Lines 107-139 and 154-159 for one mesh cell. `L0sq` is the number of line 126. -/
noncomputable def tail_fields (M : ArithModel) {n : ℕ} (C : Cell n) (X : Extra) (L0sq : Float64Val) :
    Prog Fields := do
  -- lines 109-110
  Prog.require (∀ p ∈ X.forcing, |p.2| ≤ (X.L : ℤ) ∧ |p.2 - p.1| ≤ (X.L : ℤ))
  let s_up := sOf M C.t_lo
  let first : Bool := open Classical in decide (C.t_lo.val = 0)
  let inv_t : Float64Val := open Classical in if C.t_lo.val = 0 then float64Zero else invT M C.t_lo
  -- the range monitor on line 135
  Prog.require ((areaE s_up C.lam C.L0).Kept M)
  let gp ← TailEnclosures.gradient M first C.g s_up X.Pn (invT M C.t_lo) L0sq
  let g0 ← TailEnclosures.gradient M first C.g s_up X.P0 (invT M C.t_lo) L0sq
  pure { L0 := C.L0, c_mu := C.c_mu, a_lo := C.a_lo, a_hi := C.a_hi, mF := C.mF, levels := [X.L],
         n_classes := X.L + 2, gradomega_first := C.g, s_up := s_up, s_lo := sOf M C.t_up, t_up := C.t_up,
         inv_t := inv_t, Q_up := X.Q_up, first := first, lam := TailEnclosures.area M s_up C.lam C.L0,
         gp := gp, g0 := g0, eps := C.eps, mu := C.mu, G := C.G, G' := C.G', eps_on := C.eps_on, mu_on := C.mu_on }

/-- `tail_enclosures` with all modelled fields, for one mesh cell, one side and one class. -/
noncomputable def tail_enclosures_all (M : ArithModel) {n : ℕ} (C : Cell n) (X : Extra) : Prog (Out × Fields) := do
  let o ← tail_enclosures M C
  let f ← tail_fields M C X o.L0sq
  pure (o, f)

/-- What the added fields need: the mesh increases to 1 (`_check_potentials`, conclusion 2), and the two potentials
are finite and `≥ 0` (test, lines 92-94). -/
structure ExtraData {n : ℕ} (C : Cell n) (X : Extra) : Prop where
  t_lo : C.t_lo.val < 1
  Pn : X.Pn.IsFin ∧ 0 ≤ X.Pn.val
  P0 : X.P0.IsFin ∧ 0 ≤ X.P0.val

/-- What the page assumes: `Data` without the six doubles `2 t0 … 2 t4`, `2 η`, and with the size of the arrays `X`
(`suprema_of_rows`, conclusion 3; used in step 1a). -/
structure PageData (M : ArithModel) {n : ℕ} (C : Cell n) : Prop where
  t_lo : C.t_lo.IsFin ∧ 0 ≤ C.t_lo.val ∧ C.t_lo.val ≤ 1
  t_up : C.t_up.IsFin ∧ 0 ≤ C.t_up.val ∧ C.t_up.val ≤ 1
  L0 : C.L0.IsFin ∧ 10 ≤ C.L0.val ∧ C.L0.val ≤ 100
  c_mu : C.c_mu.IsFin ∧ 0 ≤ C.c_mu.val ∧ C.c_mu.val ≤ 1
  th2 : C.th2.IsFin ∧ 0 < C.th2.val
  t0 : C.t0.IsFin ∧ 0 < C.t0.val
  t1 : C.t1.IsFin ∧ 0 < C.t1.val
  t2 : C.t2.IsFin ∧ 0 < C.t2.val
  t3 : C.t3.IsFin ∧ 0 < C.t3.val
  t4 : C.t4.IsFin ∧ 0 < C.t4.val
  eta : C.eta.IsFin ∧ 0 < C.eta.val
  th1 : C.th1.IsFin ∧ 0 < C.th1.val
  rho : C.rho.IsFin ∧ 0 < C.rho.val
  ell : C.ell.IsFin ∧ 0 < C.ell.val
  DD : C.DD.IsFin ∧ 0 < C.DD.val
  dell : (M.mul_rn float64Two C.ell).IsFin
  dth1 : (M.mul_rn (lit M 4) C.th1).IsFin
  dth2 : (M.mul_rn (lit M 4) C.th2).IsFin
  drho : (M.mul_rn (lit M 4) C.rho).IsFin
  eps_rad : NonNegOrInf C.eps.2
  mu_rad : NonNegOrInf C.mu.2
  eps_on : C.eps_on.IsFin ∧ (C.eps_on.val = 0 ∨ C.eps_on.val = 1)
  mu_on : C.mu_on.IsFin ∧ (C.mu_on.val = 0 ∨ C.mu_on.val = 1)
  G : C.G.IsFin → 0 ≤ C.G.val
  G' : C.G'.IsFin → 0 ≤ C.G'.val
  lam : C.lam.IsFin ∧ 0 ≤ C.lam.val
  omega_sup : C.omega_sup.IsFin ∧ 0 ≤ C.omega_sup.val
  P : C.P.IsFin ∧ 0 ≤ C.P.val
  g : C.g.IsFin ∧ 0 ≤ C.g.val
  V : C.V.IsFin ∧ 0 ≤ C.V.val
  XW : ∀ i, (C.XW i).IsFin ∧ 0 ≤ (C.XW i).val
  Xg : ∀ i, (C.Xg i).IsFin ∧ 0 ≤ (C.Xg i).val
  Xo : ∀ i, (C.Xo i).IsFin ∧ 0 ≤ (C.Xo i).val
  XG : ∀ i, (C.XG i).IsFin ∧ 0 ≤ (C.XG i).val
  harmonics : n ≤ 1200
  conj : ∀ i, Factor (C.conj i)
  fwd : ∀ i, Factor (C.fwd i) ∧ (C.fwd i).val ≤ (C.conj i).val
  bwd : ∀ i, Factor (C.bwd i) ∧ (C.bwd i).val ≤ (C.conj i).val
  N : C.N.IsFin ∧ 0 ≤ C.N.val
  speeds : C.a_lo.IsFin ∧ C.a_hi.IsFin ∧ C.a_pot.IsFin ∧ 0 < C.a_lo.val ∧ C.a_lo.val ≤ C.a_pot.val ∧
    C.a_pot.val ≤ C.a_hi.val
  mF : C.mF.IsFin ∧ 1 ≤ C.mF.val
  cw : C.cw.IsFin ∧ 0 ≤ C.cw.val ∧ C.cw.val ≤ 1
  stored32 : ∀ i, (C.XW i).val ≤ 2 ^ 128 ∧ (C.Xg i).val ≤ 2 ^ 128 ∧ (C.Xo i).val ≤ 2 ^ 128 ∧
    (C.XG i).val ≤ 2 ^ 128

/-- `T` is the entry of the class `L+1` of the same mesh cell and side: only the factors, `member` and `N` differ, it
is a member, and `F(β) ≤ 2 G(β)` with the `G` of `T` (`class_certificates.md`, `tail_classes`, table). -/
structure TopClass {n : ℕ} (C T : Cell n) : Prop where
  same : T = { C with fwd := T.fwd, bwd := T.bwd, member := T.member, N := T.N }
  member : T.member = true
  factors : ∀ i, (C.fwd i).val ≤ 2 * (T.bwd i).val

/-- The conclusions of the page for one entry. `cform` is the constant `c_form` of the count. -/
structure Conclusions (M : ArithModel) {n : ℕ} (C : Cell n) (X : Extra) (cform : ℝ) (o : Out) (f : Fields) :
    Prop where
  -- 1: copies, `L0^2` within `8u`, `gradomega_first = g`
  copies : f.L0 = C.L0 ∧ f.c_mu = C.c_mu ∧ f.a_lo = C.a_lo ∧ f.a_hi = C.a_hi ∧ f.mF = C.mF ∧ f.levels = [X.L] ∧
    f.n_classes = X.L + 2 ∧ f.gradomega_first = C.g
  L0sq : o.L0sq.IsFin ∧ |o.L0sq.val - C.L0.val ^ 2| ≤ 8 * u * C.L0.val ^ 2
  -- 2: the mesh numbers, within one rounding
  s_up : f.s_up.IsFin ∧ Within 1 (1 - C.t_lo.val) f.s_up.val
  s_lo : f.s_lo.IsFin ∧ Within 1 (1 - C.t_up.val) f.s_lo.val
  t_up : f.t_up = C.t_up
  first : f.first = true ↔ C.t_lo.val = 0
  inv_first : C.t_lo.val = 0 → f.inv_t = float64Zero
  inv_t : C.t_lo.val ≠ 0 → f.inv_t.IsFin → Within 1 (1 / C.t_lo.val) f.inv_t.val
  Q_up : f.Q_up = X.Q_up
  -- 3
  c : o.c.IsFin ∧ (1 + 7 * u) * cform ≤ o.c.val
  a_up : o.a_up.IsFin → (1 + 90000 * u) * C.a_hi.val ≤ o.a_up.val
  Omega1 : o.Omega1.IsFin → o.Omega1.val ≤ (1 - 90000 * u) * (C.mF.val * C.a_lo.val)
  -- 4: `lam`, `gp`, `g0`, not raised. The exact numbers are those below the potentials of the cell
  lam : f.lam ≠ .nan ∧ (f.lam.IsFin → ∀ s w : ℝ, 0 ≤ s → s ≤ 1 - C.t_lo.val → w ≤ s ^ 2 * C.lam.val / C.L0.val →
    (1 - 12 * u) * w ≤ f.lam.val)
  gp_first : C.t_lo.val = 0 → f.gp = C.g
  gp : C.t_lo.val ≠ 0 → f.gp.IsFin → ∀ s t w : ℝ, 0 ≤ s → s ≤ 1 - C.t_lo.val → C.t_lo.val ≤ t →
    w ≤ s ^ 3 * X.Pn.val / (C.L0.val ^ 2 * t) → (1 - 23 * u) * w ≤ f.gp.val
  g0_first : C.t_lo.val = 0 → f.g0 = C.g
  g0 : C.t_lo.val ≠ 0 → f.g0.IsFin → ∀ s t w : ℝ, 0 ≤ s → s ≤ 1 - C.t_lo.val → C.t_lo.val ≤ t →
    w ≤ s ^ 3 * X.P0.val / (C.L0.val ^ 2 * t) → (1 - 23 * u) * w ≤ f.g0.val
  -- 5: the pairs and numbers of the spline functions and the supports, passed on
  splines : f.eps = C.eps ∧ f.mu = C.mu ∧ f.G = C.G ∧ f.G' = C.G' ∧ f.eps_on = C.eps_on ∧ f.mu_on = C.mu_on
  -- 6
  rows : ∀ p : Point n, AtPoint C p → ∀ a : ℝ, (1 - 4 * u) * C.a_lo.val ≤ a → a ≤ (1 + 4 * u) * C.a_hi.val →
    RowBounds M C o p a
  -- 7
  classes : ∀ q : Angle, AtAngle C q → ClassBounds C o q
  -- 9: no mode of a force lies in a piece
  forces : ∀ p ∈ X.forcing, |p.2| ≤ (X.L : ℤ) ∧ |p.2 - p.1| ≤ (X.L : ℤ)

/-- The contract of the page for the entry `C`, in a run in which the entry `T` of the class `L+1` passes too.
Proved in `TailStep1a.lean`. -/
def tail_enclosures.Contract : Prop :=
  ∀ (M : ArithModel) (n : ℕ) (C T : Cell n) (X : Extra), PageData M C → PageData M T → ExtraData C X → TopClass C T →
    (∃ oT, oT ∈ tail_enclosures M T) →
    ∀ cform : ℝ, 0 ≤ cform → (1 - u) * cform ≤ C.c0.val →
    ∀ (o : Out) (f : Fields), (o, f) ∈ tail_enclosures_all M C X → Conclusions M C X cform o f

/-! ### The proof when the six doubles are finite -/

/-- The fields of lines 107-139 and 154-159 added to the six conclusions on the rows. -/
lemma conclusions_of_core (M : ArithModel) {n : ℕ} (C : Cell n) (X : Extra)
    (t_lo : C.t_lo.IsFin ∧ 0 ≤ C.t_lo.val ∧ C.t_lo.val ≤ 1) (t_up : C.t_up.IsFin ∧ 0 ≤ C.t_up.val ∧ C.t_up.val ≤ 1)
    (lam : C.lam.IsFin ∧ 0 ≤ C.lam.val) (L0 : C.L0.IsFin ∧ 10 ≤ C.L0.val ∧ C.L0.val ≤ 100)
    (E : ExtraData C X) (cform : ℝ) (o : Out) (f : Fields)
    (core : (o.c.IsFin ∧ (1 + 7 * u) * cform ≤ o.c.val) ∧
      (o.a_up.IsFin → (1 + 90000 * u) * C.a_hi.val ≤ o.a_up.val) ∧
      (o.Omega1.IsFin → o.Omega1.val ≤ (1 - 90000 * u) * (C.mF.val * C.a_lo.val)) ∧
      (o.L0sq.IsFin ∧ |o.L0sq.val - C.L0.val ^ 2| ≤ 8 * u * C.L0.val ^ 2) ∧
      (∀ p : Point n, AtPoint C p → ∀ a : ℝ, (1 - 4 * u) * C.a_lo.val ≤ a → a ≤ (1 + 4 * u) * C.a_hi.val →
        RowBounds M C o p a) ∧
      (∀ q : Angle, AtAngle C q → ClassBounds C o q))
    (hf' : f ∈ tail_fields M C X o.L0sq) : Conclusions M C X cform o f := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := core
  unfold tail_fields at hf'
  obtain ⟨_, forces, hf'⟩ := Prog.mem_bind.1 hf'
  obtain ⟨_, quiet, hf'⟩ := Prog.mem_bind.1 hf'
  obtain ⟨gp, hgp, hf'⟩ := Prog.mem_bind.1 hf'
  obtain ⟨g0, hg0, hf'⟩ := Prog.mem_bind.1 hf'
  rw [Prog.mem_require] at forces quiet
  rw [Prog.mem_pure] at hf'
  subst hf'
  have hu : u ≤ 1 / 1000000 := le_trans u_le (by norm_num)
  have hu0 := u_nonneg
  have su := sOf_facts M t_lo.1 t_lo.2.1 t_lo.2.2
  have sl := sOf_facts M t_up.1 t_up.2.1 t_up.2.2
  have hL : 0 < C.L0.val := lt_of_lt_of_le (by norm_num) L0.2.1
  have area := TailEnclosures.area.contract M (t_lo := C.t_lo) (h := C.lam) (L0 := C.L0) t_lo lam
    ⟨L0.1, hL⟩ quiet
  have G1 := TailEnclosures.gradient.contract M (t_lo := C.t_lo) (h := X.Pn) (L0 := C.L0.val)
    ⟨t_lo.1, t_lo.2.1, E.t_lo⟩ E.Pn hL c4 hgp
  have G0 := TailEnclosures.gradient.contract M (t_lo := C.t_lo) (h := X.P0) (L0 := C.L0.val)
    ⟨t_lo.1, t_lo.2.1, E.t_lo⟩ E.P0 hL c4 hg0
  have pos : C.t_lo.val ≠ 0 → 0 < C.t_lo.val := fun h => lt_of_le_of_ne t_lo.2.1 (Ne.symm h)
  refine { copies := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, L0sq := c4, s_up := ⟨su.1, su.2.1⟩,
           s_lo := ⟨sl.1, sl.2.1⟩, t_up := rfl, first := ?_, inv_first := ?_, inv_t := ?_, Q_up := rfl, c := c1,
           a_up := c2, Omega1 := c3, lam := ?_, gp_first := ?_, gp := ?_, g0_first := ?_, g0 := ?_,
           splines := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rows := c5, classes := c6, forces := forces }
  · simp
  · intro h
    dsimp only
    exact if_pos h
  · intro h
    dsimp only
    rw [if_neg h]
    exact fun hf => invT_within M t_lo.1 (pos h) t_lo.2.2 hf
  · dsimp only
    refine ⟨area.1.1, fun hf s w h0 h1 hw => ?_⟩
    have k : (0 : ℝ) ≤ 1 - 12 * u := by linarith
    exact (mul_le_mul_of_nonneg_left hw k).trans ((area.1.2 hf).2 s h0 h1)
  · intro h
    exact G1.1.1 (decide_eq_true h)
  · intro h hf s t w h0 h1 h2 hw
    have k : (0 : ℝ) ≤ 1 - 23 * u := by linarith
    exact (mul_le_mul_of_nonneg_left hw k).trans ((G1.1.2 (decide_eq_false h) (pos h) hf).2 s t h0 h1 h2)
  · intro h
    exact G0.1.1 (decide_eq_true h)
  · intro h hf s t w h0 h1 h2 hw
    have k : (0 : ℝ) ≤ 1 - 23 * u := by linarith
    exact (mul_le_mul_of_nonneg_left hw k).trans ((G0.1.2 (decide_eq_false h) (pos h) hf).2 s t h0 h1 h2)

/-- The conclusions of the page, under `Data`: this assumes beyond the page that `2 t0 … 2 t4`, `2 η` are finite. -/
theorem tail_enclosures.contract_of_finite_doubles_all (M : ArithModel) {n : ℕ} (C : Cell n) (X : Extra)
    (D : Data M C) (E : ExtraData C X) (cform : ℝ) (cf : 0 ≤ cform) (c0lo : (1 - u) * cform ≤ C.c0.val)
    (o : Out) (f : Fields) (ho : (o, f) ∈ tail_enclosures_all M C X) : Conclusions M C X cform o f := by
  unfold tail_enclosures_all at ho
  obtain ⟨o', ho1, ho⟩ := Prog.mem_bind.1 ho
  obtain ⟨f', hf', ho⟩ := Prog.mem_bind.1 ho
  rw [Prog.mem_pure] at ho
  have eo : o = o' := congrArg Prod.fst ho
  have ef : f = f' := congrArg Prod.snd ho
  subst eo ef
  exact conclusions_of_core M C X D.t_lo D.t_up D.lam D.L0 E cform o f
    (tail_enclosures.contract_of_finite_doubles M C D cform cf c0lo o ho1) hf'

/-! ### The assumptions hold together -/

/-- A cell without harmonics: the mesh points 0, `L0 = 32`, all pairs zero. -/
noncomputable def exampleCell (M : ArithModel) (b : Bool) : Cell 0 where
  t_lo := float64Zero
  t_up := float64Zero
  L0 := lit M ((2 : ℝ) ^ (5 : ℤ))
  c_mu := float64One
  th2 := float64One
  t0 := float64One
  t1 := float64One
  t2 := float64One
  t3 := float64One
  t4 := float64One
  eta := float64One
  th1 := float64One
  rho := float64One
  ell := float64One
  DD := float64One
  eps := (float64Zero, float64Zero)
  mu := (float64Zero, float64Zero)
  G := float64Zero
  G' := float64Zero
  eps_on := float64Zero
  mu_on := float64Zero
  lam := float64Zero
  omega_sup := float64Zero
  P := float64Zero
  g := float64Zero
  V := float64Zero
  XW := fun i => i.elim0
  Xg := fun i => i.elim0
  Xo := fun i => i.elim0
  XG := fun i => i.elim0
  conj := fun i => i.elim0
  fwd := fun i => i.elim0
  bwd := fun i => i.elim0
  member := b
  N := float64Zero
  a_lo := float64One
  a_hi := float64One
  a_pot := float64One
  mF := float64One
  c0 := float64Zero
  cw := float64Zero
  thp := (float64Zero, float64Zero)
  vpp := (float64Zero, float64Zero)
  thN := float64Zero
  vpN := float64Zero

private lemma small_le {x : ℝ} (h : |x| ≤ 1000) : |x| ≤ omegaMax := by
  have a : (1000 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) :=
    le_trans (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℤ)) (zpow_le_zpow_right₀ one_le_two (by norm_num))
  have b : (2 : ℝ) ^ (971 : ℤ) * 2 ≤ (2 : ℝ) ^ (1024 : ℤ) := by
    rw [← zpow_add_one₀ (two_ne_zero' ℝ)]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have d : (2 : ℝ) ^ (971 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := by
    rw [le_sub_iff_add_le, ← mul_two]; exact b
  unfold omegaMax
  exact le_trans (le_trans h a) d

private lemma mul_fin (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h : |a.val * b.val| ≤ 1000) : (M.mul_rn a b).IsFin := by
  rw [mul_rn_finite M ha hb, roundRNVal_isFin_iff]
  exact abs_rn_le_omegaMax M (small_le h)

private lemma example_data (M : ArithModel) (b : Bool) : Data M (exampleCell M b) ∧
    ExtraData (exampleCell M b) ⟨0, [], float64One, float64Zero, float64Zero⟩ := by
  have z : (float64Zero : Float64Val).val = 0 := by simp [float64Zero, Float64Val.val]
  have o : (float64One : Float64Val).val = 1 := val_float64One
  have zf : (float64Zero : Float64Val).IsFin := trivial
  have of : (float64One : Float64Val).IsFin := trivial
  have l : (lit M ((2 : ℝ) ^ (5 : ℤ))).IsFin ∧ (lit M ((2 : ℝ) ^ (5 : ℤ))).val = 32 := by
    obtain ⟨f, v⟩ := lit_val M (small_le (x := (2 : ℝ) ^ (5 : ℤ)) (by norm_num))
    refine ⟨f, ?_⟩
    rw [v, rn_of_unbounded M (isFloat64Unbounded_zpow (by norm_num))]
    norm_num
  have four : (lit M 4).IsFin ∧ (lit M 4).val = 4 := by
    have e : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
    obtain ⟨f, v⟩ := lit_val M (small_le (x := (4 : ℝ)) (by norm_num))
    refine ⟨f, ?_⟩
    rw [v]
    refine rn_of_unbounded M ?_
    rw [e]; exact isFloat64Unbounded_zpow (by norm_num)
  have two : (float64Two : Float64Val).IsFin := trivial
  have d2 : (M.mul_rn float64Two float64One).IsFin :=
    mul_fin M two of (by rw [val_float64Two, o]; norm_num)
  have d4 : (M.mul_rn (lit M 4) float64One).IsFin :=
    mul_fin M four.1 of (by rw [four.2, o]; norm_num)
  have pos : float64One.IsFin ∧ 0 < float64One.val := ⟨of, by rw [o]; norm_num⟩
  have zz : float64Zero.IsFin ∧ 0 ≤ float64Zero.val := ⟨zf, z.ge⟩
  have D : Data M (exampleCell M b) := by
    refine { t_lo := ⟨zf, z.ge, by change float64Zero.val ≤ 1; rw [z]; norm_num⟩,
             t_up := ⟨zf, z.ge, by change float64Zero.val ≤ 1; rw [z]; norm_num⟩,
             L0 := ⟨l.1, ?_, ?_⟩, c_mu := ⟨of, ?_, ?_⟩, th2 := pos, t0 := pos, t1 := pos, t2 := pos, t3 := pos,
             t4 := pos, eta := pos, th1 := pos, rho := pos, ell := pos, DD := pos, d0 := d2, d1 := d2, d2 := d2,
             d3 := d2, d4 := d2, deta := d2, dell := d2, dth1 := d4, dth2 := d4, drho := d4,
             eps_rad := nonNegOrInf_zero, mu_rad := nonNegOrInf_zero, eps_on := ⟨zf, Or.inl z⟩,
             mu_on := ⟨zf, Or.inl z⟩, G := fun _ => z.ge, G' := fun _ => z.ge, lam := zz, omega_sup := zz,
             P := zz, g := zz, V := zz, XW := fun i => i.elim0, Xg := fun i => i.elim0, Xo := fun i => i.elim0,
             XG := fun i => i.elim0, harmonics := by norm_num, conj := fun i => i.elim0,
             fwd := fun i => i.elim0, bwd := fun i => i.elim0, N := zz, speeds := ?_, mF := ⟨of, o.ge⟩,
             cw := ⟨zf, z.ge, by change float64Zero.val ≤ 1; rw [z]; norm_num⟩ }
    · change 10 ≤ (lit M ((2 : ℝ) ^ (5 : ℤ))).val; rw [l.2]; norm_num
    · change (lit M ((2 : ℝ) ^ (5 : ℤ))).val ≤ 100; rw [l.2]; norm_num
    · change 0 ≤ float64One.val; rw [o]; norm_num
    · change float64One.val ≤ 1; rw [o]
    · exact ⟨of, of, of, pos.2, le_rfl, le_rfl⟩
  refine ⟨D, ⟨?_, zz, zz⟩⟩
  change float64Zero.val < 1
  rw [z]; norm_num

private lemma page_of_data (M : ArithModel) {C : Cell 0} (D : Data M C) : PageData M C :=
  { D with stored32 := fun i => i.elim0 }

/-- The assumptions of `tail_enclosures.Contract`, but for the passing run of `T`, hold together. -/
example (M : ArithModel) : PageData M (exampleCell M false) ∧ PageData M (exampleCell M true) ∧
    ExtraData (exampleCell M false) ⟨0, [], float64One, float64Zero, float64Zero⟩ ∧
    TopClass (exampleCell M false) (exampleCell M true) :=
  ⟨page_of_data M (example_data M false).1, page_of_data M (example_data M true).1, (example_data M false).2,
    ⟨rfl, rfl, fun i => i.elim0⟩⟩

end weights.tail
