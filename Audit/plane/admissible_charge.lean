import Audit.exterior.labels

/-!
# plane/admissible_charge.py

The page is `Audit/plane/admissible_charge.md`. Here: `admissible_charges` for one row `(n, l)` and one rectangle
(lines 66-73, 94-111, 120-160). The enumeration of the rows (lines 162-173) is not treated.
Arrays are treated entry by entry, one entry for each mesh cell. `M` is the rounded arithmetic.

Step 2 of the page (a passed test gives finite terms) is `finite_of_passed`. The monitor hypothesis `Kept` has no
finiteness of held numbers. It has two statements of no overflow: the product `tUp * Qup` and the product `4 A B'`.
`admissible_charges.hypotheses_hold`, at the end, gives numbers for which all hypotheses of the contract hold.
-/

open NSOrbit NSOrbit.KitFloat Common exterior.labels

namespace plane.admissible_charge

/-! ### The data -/

/-- What the function reads for one row: one number for each mesh cell (`enc`, `cc`, and the five arrays that
`coefficient_bounds(l_* + 1, v_q)` returns), and the scalars. -/
structure Data (ι : Type) where
  cells : Finset ι
  first : ι → Bool
  sLo : ι → Float64Val
  sUp : ι → Float64Val
  tUp : ι → Float64Val
  invT : ι → Float64Val
  Qup : ι → Float64Val
  rhoLow : ι → Float64Val
  rhoHigh : ι → Float64Val
  zLow : ι → Float64Val
  zHigh : ι → Float64Val
  lam : ι → Float64Val
  gradFirst : ι → Float64Val              -- the gradient number of the first ring
  gradSup : ι → Float64Val                -- the potential of the gradient of omega
  g0 : ι → Float64Val                     -- the potential `P0`
  sgb : ι → Float64Val                    -- the scaled gradient bound
  ellLo : ι → Float64Val
  ellHi : ι → Float64Val
  ch0 : ι → Float64Val
  ch1 : ι → Float64Val
  ch2 : ι → Float64Val
  eC : ι → Float64Val
  eOm : ι → Float64Val
  aOm : ι → Float64Val
  aS : ι → Float64Val
  B : ι → Float64Val
  L0 : Float64Val
  L0sq : Float64Val
  H : Float64Val
  omega1 : Float64Val
  m : ℕ
  lStar : ℕ

/-- A closed rectangle: distance to the axis in `[r1, r2]`, height in `[za, zb]`. -/
structure Rect where
  r1 : Float64Val
  r2 : Float64Val
  za : Float64Val
  zb : Float64Val

variable {ι : Type}

/-- Lines 71-72. -/
def meets (D : Data ι) (R : Rect) (i : ι) : Prop :=
  NSOrbit.Rnd5a.meshMeetsRect (D.rhoLow i) (D.rhoHigh i) (D.zLow i) (D.zHigh i) R.r1 R.r2 R.za R.zb = true

open Classical in
/-- The list of the mesh cells that the rectangle meets. -/
noncomputable def block (D : Data ι) (R : Rect) : Finset ι := D.cells.filter (meets D R)

/-! ### The numbers of one mesh cell -/

/-- The value of `s` at the radius one and a half times the side of the square (line 94). -/
noncomputable def farS (M : ArithModel) (D : Data ι) : Float64Val :=
  M.div_rn D.L0 (M.add_rn (M.mul_rn (lit M (3 / 2)) D.H) D.L0)

/-- Line 94: `s_floor`. -/
noncomputable def sf (M : ArithModel) (D : Data ι) (i : ι) : Float64Val := npMax (D.sLo i) (farS M D)

/-- Line 95: `velocity_scale`; `sf2` is the result of the square of `s_floor`. -/
noncomputable def V (M : ArithModel) (D : Data ι) (sf2 : ι → Float64Val) (i : ι) : Float64Val :=
  M.mul_rn (M.div_rn D.L0sq (sf2 i)) (UPWARD M)

/-- Line 96: `s_lo_or_one`. -/
def sOne (D : Data ι) (i : ι) : Float64Val := if D.first i then D.sLo i else float64One

/-- Lines 97-98: `gradient_bound`; `s2` is the result of the square of `s_up`. -/
noncomputable def gradBound (M : ArithModel) (D : Data ι) (s2 : ι → Float64Val) (i : ι) : Float64Val :=
  if D.first i then M.div_rn (D.gradFirst i) (sOne D i)
  else M.div_rn (M.mul_rn (M.mul_rn (s2 i) (D.gradSup i)) (D.invT i)) D.L0sq

/-- The number of line 101 that is then squared; `s2` is the result of the square of `s_up`. -/
noncomputable def crossBase (M : ArithModel) (D : Data ι) (s2 : ι → Float64Val) (i : ι) : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn (s2 i) (D.g0 i)) (D.invT i)) D.L0

/-- Lines 99-101: `cross_term_squared`. `c72`, `g2`, `slo2` are the results of the squares of the constant, of the
gradient number of the first ring and of `s_lo_or_one`; `inner` is the square of `crossBase`. -/
noncomputable def cross (M : ArithModel) (D : Data ι) (c72 : Float64Val) (g2 slo2 inner : ι → Float64Val) (i : ι) :
    Float64Val :=
  M.mul_rn (M.mul_rn c72
    (if D.first i then M.div_rn (M.mul_rn (g2 i) D.L0sq) (slo2 i) else inner i)) (UPWARD M)

open Classical in
/-- Line 103: `far_charge`; `sf2` is the result of the square of `s_floor`. -/
noncomputable def far (M : ArithModel) (D : Data ι) (sf2 : ι → Float64Val) (i : ι) : Float64Val :=
  if float64Zero.lt (D.ch2 i) then M.div_rn (M.mul_rn (D.ch2 i) D.L0sq) (sf2 i) else float64Zero

/-- One half of the constant `SQRT_7_2`, rounded. -/
noncomputable def hk (M : ArithModel) (sq : Float64Val) : Float64Val := M.mul_rn (half M) sq

/-- Line 109: `gradient_term_A`. -/
noncomputable def gA (M : ArithModel) (D : Data ι) (sq : Float64Val) (s2 : ι → Float64Val) (i : ι) : Float64Val :=
  M.mul_rn (M.mul_rn (hk M sq) (gradBound M D s2 i)) (D.ellHi i)

/-- Line 110: `gradient_term_B`. -/
noncomputable def gB (M : ArithModel) (D : Data ι) (sq : Float64Val) (i : ι) : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn (hk M sq) (D.sUp i)) (D.sgb i)) (D.ellLo i)

/-- The product of the upper bounds of `t` and `Q`. -/
noncomputable def tq (M : ArithModel) (D : Data ι) (i : ι) : Float64Val := M.mul_rn (D.tUp i) (D.Qup i)

/-- Lines 126-127: the square of `k - j` divided by the square of `tq`; `tq2` is the result of that power. The
numerator is an exact whole number. -/
noncomputable def kSq (M : ArithModel) (k j : ℕ) (tq2 : ι → Float64Val) (i : ι) : Float64Val :=
  M.div_rn (lit M (((k - j) ^ 2 : ℕ) : ℝ)) (tq2 i)

/-- Line 128: `omega_term`; `k1` is `k_minus_one_sq`, `slo` is the result of the square of `s_lo`. -/
noncomputable def omegaTerm (M : ArithModel) (D : Data ι) (k1 slo : ι → Float64Val) (i : ι) : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn (D.eOm i) (k1 i)) (slo i)) D.L0sq

/-- Line 129: `e_c_term`. -/
noncomputable def ecTerm (M : ArithModel) (D : Data ι) (k2 slo : ι → Float64Val) (i : ι) : Float64Val :=
  M.div_rn (M.mul_rn (M.mul_rn (npMax (D.eC i) float64Zero) (k2 i)) (slo i)) D.L0sq

/-- Line 130: `A_omega`; `o` is `omega_term`. -/
noncomputable def Aom (M : ArithModel) (D : Data ι) (o : ι → Float64Val) (i : ι) : Float64Val :=
  M.sub_rn (M.add_rn (M.sub_rn (D.aOm i) (D.lam i)) (o i)) (D.ch0 i)

/-- Line 131: `room_A`; `g` is `gradient_term_A`, `ec` is `e_c_term`. -/
noncomputable def roomA (M : ArithModel) (D : Data ι) (g o ec : ι → Float64Val) (i : ι) : Float64Val :=
  M.add_rn (M.add_rn (M.sub_rn (M.sub_rn (D.aS i) (g i)) (D.ch1 i))
    (M.mul_rn float64Two (npMin0 (Aom M D o i)))) (ec i)

/-- Line 132: `room_B`; `g` is `gradient_term_B`, `f` is `far_charge`. -/
noncomputable def roomB (M : ArithModel) (D : Data ι) (g f : ι → Float64Val) (i : ι) : Float64Val :=
  M.sub_rn (M.sub_rn (D.B i) (g i)) (f i)

/-- The double `1e-11`. -/
noncomputable def c11 (M : ArithModel) : Float64Val := lit M (1 / 10 ^ 11)

/-- The double `1e-13`. -/
noncomputable def c13 (M : ArithModel) : Float64Val := lit M (1 / 10 ^ 13)

/-- Line 136: `trial_charge`; `room` is `room_A`. -/
noncomputable def trial (M : ArithModel) (share : ℝ) (room : Float64Val) : Float64Val :=
  M.mul_rn (lit M share) (npMax room float64Zero)

/-- Lines 137-139: `magnitude_A`. -/
noncomputable def magA (M : ArithModel) (D : Data ι) (g o ec : ι → Float64Val) (σ : Float64Val) (i : ι) :
    Float64Val :=
  M.add_rn (M.add_rn (M.add_rn (M.add_rn (M.add_rn (D.aS i).abs (g i)) (D.ch1 i))
    (M.mul_rn float64Two (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) (o i)) (D.ch0 i)))) (ec i)) σ

/-- Line 140: `magnitude_B`. -/
noncomputable def magB (M : ArithModel) (D : Data ι) (g f k1 : ι → Float64Val) (σ : Float64Val) (i : ι) :
    Float64Val :=
  M.add_rn (M.add_rn (M.add_rn (D.B i).abs (g i)) (f i)) (M.mul_rn σ (k1 i))

/-- Lines 141-142: `A`. `room` is `room_A`, `mag` is `magnitude_A`, `σ` is `trial_charge`. -/
noncomputable def Aq (M : ArithModel) (D : Data ι) (room mag σ : Float64Val) (i : ι) : Float64Val :=
  M.sub_rn (M.sub_rn (M.sub_rn room σ)
    (M.mul_rn (c11 M) (M.add_rn (M.add_rn (D.aS i).abs (D.aOm i).abs) float64One))) (M.mul_rn (c13 M) mag)

/-- The product of `L0sq`, the level plus one and the frequency, in the margin of line 144. -/
noncomputable def lw (M : ArithModel) (D : Data ι) : Float64Val :=
  M.mul_rn (M.mul_rn D.L0sq (lit M ((D.lStar + 1 : ℕ) : ℝ))) D.omega1

/-- Lines 143-145: `B`. `room` is `room_B`, `τ` is the trial charge times `k_minus_one_sq`, `mag` is `magnitude_B`. -/
noncomputable def Bq (M : ArithModel) (D : Data ι) (room τ mag : Float64Val) (i : ι) : Float64Val :=
  M.sub_rn (M.sub_rn (M.add_rn room τ) (M.mul_rn (c11 M) (M.add_rn (D.B i).abs (lw M D)))) (M.mul_rn (c13 M) mag)

/-- Line 153: `charge`. -/
noncomputable def charge (M : ArithModel) (b v : Float64Val) : Float64Val := M.mul_rn (M.mul_rn b v) (UPWARD M)

/-- Line 156: `B_charged`. -/
noncomputable def Bch (M : ArithModel) (B d : Float64Val) : Float64Val :=
  M.sub_rn (M.sub_rn B d) (M.mul_rn (c13 M) (M.add_rn B.abs d))

/-- Line 20: `SHARES`. -/
noncomputable def shares : List ℝ := [0, 1 / 8, 1 / 4, 1 / 2, 3 / 4, 9 / 10]

/-- The results of the powers, one array for each power in the program. -/
structure Powers (ι : Type) where
  c72 : Float64Val             -- the square of the constant
  sf2v : ι → Float64Val        -- the square of `s_floor`, line 95
  sf2c : ι → Float64Val        -- the square of `s_floor`, line 103
  s2a : ι → Float64Val         -- the square of `s_up`, line 98
  s2b : ι → Float64Val         -- the square of `s_up`, line 101
  slo2 : ι → Float64Val        -- the square of `s_lo_or_one`
  g2 : ι → Float64Val          -- the square of the gradient number of the first ring
  inner : ι → Float64Val       -- the square of line 101
  tq1 : ι → Float64Val         -- the square of `tq`, line 126
  tq2 : ι → Float64Val         -- the square of `tq`, line 127
  slo : ι → Float64Val         -- the square of `s_lo`

/-- The relative error of a square (`Assumptions.md`, section 8, L7, and section 5). -/
noncomputable def sqErr : ℝ := 8 * u

/-- Each power may give any number within `sqErr` of the exact one. -/
structure Powers.Good (M : ArithModel) (D : Data ι) (sq : Float64Val) (P : Powers ι) : Prop where
  c72 : P.c72 ∈ Lib.rel sq.IsFin sqErr (sq.val ^ 2)
  sf2v : ∀ i, P.sf2v i ∈ Lib.rel (sf M D i).IsFin sqErr ((sf M D i).val ^ 2)
  sf2c : ∀ i, P.sf2c i ∈ Lib.rel (sf M D i).IsFin sqErr ((sf M D i).val ^ 2)
  s2a : ∀ i, P.s2a i ∈ Lib.rel (D.sUp i).IsFin sqErr ((D.sUp i).val ^ 2)
  s2b : ∀ i, P.s2b i ∈ Lib.rel (D.sUp i).IsFin sqErr ((D.sUp i).val ^ 2)
  slo2 : ∀ i, P.slo2 i ∈ Lib.rel (sOne D i).IsFin sqErr ((sOne D i).val ^ 2)
  g2 : ∀ i, P.g2 i ∈ Lib.rel (D.gradFirst i).IsFin sqErr ((D.gradFirst i).val ^ 2)
  inner : ∀ i, P.inner i ∈ Lib.rel (crossBase M D P.s2b i).IsFin sqErr ((crossBase M D P.s2b i).val ^ 2)
  tq1 : ∀ i, P.tq1 i ∈ Lib.rel (tq M D i).IsFin sqErr ((tq M D i).val ^ 2)
  tq2 : ∀ i, P.tq2 i ∈ Lib.rel (tq M D i).IsFin sqErr ((tq M D i).val ^ 2)
  slo : ∀ i, P.slo i ∈ Lib.rel (D.sLo i).IsFin sqErr ((D.sLo i).val ^ 2)
  -- the square of `±∞` is `+∞` and the square of no number is no number; `Lib.rel` says nothing there
  inner_top : ∀ i, ¬ (crossBase M D P.s2b i).IsFin → NonNegOrInf (P.inner i) ∧ ¬ (P.inner i).IsFin

/-- The arrays of one row `(n, l)`: `gA`, `omega_term`, `e_c_term`, `k_minus_one_sq`, `gB`, `far_charge`, `room_A`,
`room_B`. -/
structure Row (ι : Type) where
  gA : ι → Float64Val
  o : ι → Float64Val
  ec : ι → Float64Val
  k1 : ι → Float64Val
  gB : ι → Float64Val
  far : ι → Float64Val
  roomA : ι → Float64Val
  roomB : ι → Float64Val

open Classical in
/-- Lines 94-132 for `k = n m`. -/
noncomputable def row (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (P : Powers ι) : Row ι where
  gA := gA M D sq P.s2a
  o := omegaTerm M D (kSq M (n * D.m) 1 P.tq1) P.slo
  ec := ecTerm M D (kSq M (n * D.m) 2 P.tq2) P.slo
  k1 := kSq M (n * D.m) 1 P.tq1
  gB := gB M D sq
  far := far M D P.sf2c
  roomA := roomA M D (gA M D sq P.s2a) (omegaTerm M D (kSq M (n * D.m) 1 P.tq1) P.slo)
    (ecTerm M D (kSq M (n * D.m) 2 P.tq2) P.slo)
  roomB := roomB M D (gB M D sq) (far M D P.sf2c)

/-- `trial_charge` of one share at one mesh cell. -/
noncomputable def Row.σ (M : ArithModel) (W : Row ι) (share : ℝ) (i : ι) : Float64Val := trial M share (W.roomA i)

/-- `A` of one share at one mesh cell. -/
noncomputable def Row.A (M : ArithModel) (D : Data ι) (W : Row ι) (share : ℝ) (i : ι) : Float64Val :=
  Aq M D (W.roomA i) (magA M D W.gA W.o W.ec (W.σ M share i) i) (W.σ M share i) i

/-- `B` of one share at one mesh cell. -/
noncomputable def Row.B (M : ArithModel) (D : Data ι) (W : Row ι) (share : ℝ) (i : ι) : Float64Val :=
  Bq M D (W.roomB i) (M.mul_rn (W.σ M share i) (W.k1 i)) (magB M D W.gB W.far W.k1 (W.σ M share i) i) i

/-- Lines 153-157 for one share at one mesh cell; `v` is `velocity_scale`, `cr` is `cross_term_squared`. -/
def holds (M : ArithModel) (A B b v cr : Float64Val) : Prop :=
  float64Zero.le A ∧ float64Zero.le (Bch M B (charge M b v)) ∧
    (M.mul_rn cr (UPWARD M)).le (M.mul_rn (M.mul_rn (four M) A) (Bch M B (charge M b v)))

/-- The test of one mesh cell: some share holds. -/
def passes (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (P : Powers ι) (b : Float64Val) (i : ι) : Prop :=
  ∃ share ∈ shares, holds M ((row M D sq n P).A M D share i) ((row M D sq n P).B M D share i) b (V M D P.sf2v i)
    (cross M D P.c72 P.g2 P.slo2 P.inner i)

/-- `admissible_charges` for one row `(n, l)` and one rectangle. The result is the charge `b`. The proposal of lines
148-149 may be any finite number `≥ 0`; line 150 and the tests of lines 74, 122, 158 decide. `sq` is the double
`SQRT_7_2`. -/
noncomputable def admissible_charges (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (R : Rect) :
    Prog Float64Val := do
  let P ← Prog.any fun P : Powers ι => Powers.Good M D sq P
  Prog.require (block D R).Nonempty                                       -- line 74
  Prog.require (∀ i ∈ D.cells, float64Zero.le (D.eOm i))                  -- line 122, first half
  let b ← Prog.any fun b : Float64Val => b.IsFin ∧ 0 ≤ b.val              -- lines 148-150
  Prog.require (∀ i ∈ block D R, passes M D sq n P b i)                   -- lines 152-159
  pure b

/-- A finite `b ≥ 0` that passes the tests with every result of the powers is a result. -/
theorem admissible_charges.exists_result (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (R : Rect)
    (nonempty : (block D R).Nonempty) (eOm : ∀ i ∈ D.cells, float64Zero.le (D.eOm i))
    (b : Float64Val) (b_fin : b.IsFin) (b0 : 0 ≤ b.val)
    (ok : ∀ P : Powers ι, Powers.Good M D sq P → ∀ i ∈ block D R, passes M D sq n P b i) :
    b ∈ admissible_charges M D sq n R := by
  have h8 : u ≤ sqErr := by unfold sqErr; have := u_nonneg; linarith
  have ex : ∀ (p : Prop) (y : ℝ), ∃ x, x ∈ Lib.rel p sqErr y := fun _ _ => Lib.exists_rel h8
  have good : ∃ P : Powers ι, Powers.Good M D sq P := by
    obtain ⟨c72, h72⟩ := ex sq.IsFin (sq.val ^ 2)
    choose sf2v h1 using fun i => ex (sf M D i).IsFin ((sf M D i).val ^ 2)
    choose sf2c h2 using fun i => ex (sf M D i).IsFin ((sf M D i).val ^ 2)
    choose s2a h3 using fun i => ex (D.sUp i).IsFin ((D.sUp i).val ^ 2)
    choose s2b h4 using fun i => ex (D.sUp i).IsFin ((D.sUp i).val ^ 2)
    choose slo2 h5 using fun i => ex (sOne D i).IsFin ((sOne D i).val ^ 2)
    choose g2 h6 using fun i => ex (D.gradFirst i).IsFin ((D.gradFirst i).val ^ 2)
    have exI : ∀ x : Float64Val, ∃ r, r ∈ Lib.rel x.IsFin sqErr (x.val ^ 2) ∧
        (¬ x.IsFin → NonNegOrInf r ∧ ¬ r.IsFin) := by
      intro x
      by_cases hx : x.IsFin
      · obtain ⟨r, hr⟩ := ex x.IsFin (x.val ^ 2)
        exact ⟨r, hr, fun h => absurd hx h⟩
      · refine ⟨.posInf, ?_, fun _ => ⟨⟨by simp, fun f => f.elim⟩, fun f => f⟩⟩
        simp only [Lib.rel, Prog.mem_any]
        exact fun h => absurd h hx
    choose inner h7 h7' using fun i => exI (crossBase M D s2b i)
    choose tq1 h8' using fun i => ex (tq M D i).IsFin ((tq M D i).val ^ 2)
    choose tq2 h9 using fun i => ex (tq M D i).IsFin ((tq M D i).val ^ 2)
    choose slo h10 using fun i => ex (D.sLo i).IsFin ((D.sLo i).val ^ 2)
    exact ⟨⟨c72, sf2v, sf2c, s2a, s2b, slo2, g2, inner, tq1, tq2, slo⟩, ⟨h72, h1, h2, h3, h4, h5, h6, h7, h8', h9,
      h10, h7'⟩⟩
  obtain ⟨P, hP⟩ := good
  simp only [admissible_charges, Prog.mem_bind, Prog.mem_any, Prog.mem_require, Prog.mem_pure]
  exact ⟨P, hP, (), nonempty, (), eOm, b, ⟨b_fin, b0⟩, (), ok P hP, rfl⟩

/-! ### Sums with their rounding errors -/

/-- A held number `v` for the exact number `X`, with moduli of total size `S` and at most `k` roundings. -/
private def Acc (v : Float64Val) (X S : ℝ) (k : ℕ) : Prop := |v.val - X| ≤ (k : ℝ) * (2 * u) * S ∧ |X| ≤ S

private lemma acc_leaf (v : Float64Val) : Acc v v.val |v.val| 0 := ⟨by simp, le_rfl⟩

private lemma acc_weaken {v : Float64Val} {X S : ℝ} {j k : ℕ} (h : Acc v X S j) (jk : j ≤ k) : Acc v X S k := by
  refine ⟨h.1.trans ?_, h.2⟩
  have S0 : 0 ≤ S := (abs_nonneg _).trans h.2
  have u0 := u_nonneg
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast jk) (by positivity)) S0

/-- One sum: a rounding of the computed sum of two held numbers. -/
private lemma acc_step {r a b X Y S T : ℝ} {k : ℕ} (hk : k ≤ 40) (hr : |r - (a + b)| ≤ u * |a + b|)
    (ha : |a - X| ≤ (k : ℝ) * (2 * u) * S) (hX : |X| ≤ S) (hb : |b - Y| ≤ (k : ℝ) * (2 * u) * T) (hY : |Y| ≤ T) :
    |r - (X + Y)| ≤ ((k + 1 : ℕ) : ℝ) * (2 * u) * (S + T) ∧ |X + Y| ≤ S + T := by
  have u0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have S0 : 0 ≤ S := (abs_nonneg _).trans hX
  have T0 : 0 ≤ T := (abs_nonneg _).trans hY
  have XY : |X + Y| ≤ S + T := (abs_add_le _ _).trans (add_le_add hX hY)
  refine ⟨?_, XY⟩
  have e1 : |a + b - (X + Y)| ≤ (k : ℝ) * (2 * u) * (S + T) := by
    have h : a + b - (X + Y) = (a - X) + (b - Y) := by ring
    rw [h]
    exact (abs_add_le _ _).trans (le_trans (add_le_add ha hb) (le_of_eq (by ring)))
  have e2 : |a + b| ≤ (1 + (k : ℝ) * (2 * u)) * (S + T) := by
    have h := abs_sub_abs_le_abs_sub (a + b) (X + Y)
    linarith
  have ku : (k : ℝ) * (2 * u) ≤ 1 := by
    have h1 : (k : ℝ) ≤ 40 := by exact_mod_cast hk
    exact (mul_le_mul h1 (by linarith : 2 * u ≤ 2 / 10 ^ 15) (by positivity) (by norm_num)).trans (by norm_num)
  have h3 : |r - (X + Y)| ≤ |r - (a + b)| + |a + b - (X + Y)| := by
    have h : r - (X + Y) = (r - (a + b)) + (a + b - (X + Y)) := by ring
    rw [h]; exact abs_add_le _ _
  have h4 : u * |a + b| ≤ u * ((1 + (k : ℝ) * (2 * u)) * (S + T)) := mul_le_mul_of_nonneg_left e2 u0
  have h5 : u * ((1 + (k : ℝ) * (2 * u)) * (S + T)) ≤ u * (2 * (S + T)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg S0 T0)) u0
  refine h3.trans ((add_le_add (hr.trans (h4.trans h5)) e1).trans (le_of_eq ?_))
  push_cast; ring

private lemma acc_add (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) {X Y S T : ℝ} {j k N : ℕ}
    (ha : Acc a X S j) (hb : Acc b Y T k) (jN : j ≤ N) (kN : k ≤ N) (hN : N ≤ 40) :
    Acc (M.add_rn a b) (X + Y) (S + T) (N + 1) := by
  have ha' := acc_weaken ha jN
  have hb' := acc_weaken hb kN
  exact acc_step hN (add_rn_rel_err M f) ha'.1 ha'.2 hb'.1 hb'.2

private lemma acc_sub (M : ArithModel) {a b : Float64Val} (f : (M.sub_rn a b).IsFin) {X Y S T : ℝ} {j k N : ℕ}
    (ha : Acc a X S j) (hb : Acc b Y T k) (jN : j ≤ N) (kN : k ≤ N) (hN : N ≤ 40) :
    Acc (M.sub_rn a b) (X - Y) (S + T) (N + 1) := by
  have ha' := acc_weaken ha jN
  have hb' := acc_weaken hb kN
  have hr : |(M.sub_rn a b).val - (a.val + -b.val)| ≤ u * |a.val + -b.val| := by
    rw [← sub_eq_add_neg]; exact sub_rn_rel_err M f
  have h := acc_step (Y := -Y) (b := -b.val) hN hr ha'.1 ha'.2
    (by have e : -b.val - -Y = -(b.val - Y) := by ring
        rw [e, abs_neg]; exact hb'.1) (by rw [abs_neg]; exact hb'.2)
  rw [sub_eq_add_neg X]; exact h

/-- A held number is at least `(1-u)^k` times the exact sum of numbers that are not negative. -/
private def Low (v : Float64Val) (T : ℝ) (k : ℕ) : Prop := (1 - u) ^ k * T ≤ v.val ∧ 0 ≤ T

private lemma low_leaf {v : Float64Val} (h : 0 ≤ v.val) : Low v v.val 0 := ⟨by simp, h⟩

private lemma low_weaken {v : Float64Val} {T : ℝ} {j k : ℕ} (h : Low v T j) (jk : j ≤ k) : Low v T k :=
  ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one one_sub_u_nonneg one_sub_u_le_one jk) h.2).trans h.1, h.2⟩

private lemma low_nonneg {v : Float64Val} {T : ℝ} {k : ℕ} (h : Low v T k) : 0 ≤ v.val :=
  (mul_nonneg (pow_nonneg one_sub_u_nonneg k) h.2).trans h.1

private lemma low_add (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) {S T : ℝ} {j k N : ℕ}
    (ha : Low a S j) (hb : Low b T k) (jN : j ≤ N) (kN : k ≤ N) : Low (M.add_rn a b) (S + T) (N + 1) := by
  have ha' := low_weaken ha jN
  have hb' := low_weaken hb kN
  have o := pow_nonneg one_sub_u_nonneg N
  refine ⟨?_, add_nonneg ha.2 hb.2⟩
  have h := a_lo M f ha'.1 hb'.1 (mul_nonneg o ha.2) (mul_nonneg o hb.2)
  refine le_trans (le_of_eq ?_) h
  rw [pow_succ]; ring

private lemma val_mul_nonneg (M : ArithModel) {a b : Float64Val} (f : (M.mul_rn a b).IsFin) (a0 : 0 ≤ a.val)
    (b0 : 0 ≤ b.val) : 0 ≤ (M.mul_rn a b).val := by
  rw [mul_rn_val M f]; exact rn_nonneg M (mul_nonneg a0 b0)

/-- `x - m` with `m ≥ 0` for a double `x`: not above `x`, and at most `x - m + u |x| + u m`. -/
private lemma margin (M : ArithModel) {x m : Float64Val} (f : (M.sub_rn x m).IsFin) (m0 : 0 ≤ m.val) :
    (M.sub_rn x m).val ≤ x.val ∧ (M.sub_rn x m).val ≤ x.val - m.val + u * |x.val| + u * m.val := by
  have xf := (sub_rn_isFin_args M f).1
  constructor
  · rw [sub_rn_val M f]
    refine (rn_mono M (sub_le_self _ m0)).trans (le_of_eq ?_)
    exact rn_of_unbounded M (isFloat64Unbounded_val xf)
  · have h := (abs_le.1 (sub_rn_rel_err M f)).2
    have h1 : |x.val - m.val| ≤ |x.val| + m.val := by
      have := abs_sub x.val m.val
      rwa [abs_of_nonneg m0] at this
    have h2 := mul_le_mul_of_nonneg_left h1 u_nonneg
    linarith

private lemma margin2 (M : ArithModel) {x m : Float64Val} (f : (M.sub_rn x m).IsFin) {w : ℝ}
    (hw : IsFloat64Unbounded w) (xw : x.val ≤ w) (m0 : 0 ≤ m.val) :
    (M.sub_rn x m).val ≤ w - m.val + u * |w| + u * m.val := by
  rw [sub_rn_val M f]
  refine (rn_mono M (sub_le_sub_right xw _)).trans ?_
  have hm : IsFloat64Unbounded (-m.val) := by
    have h := isFloat64Unbounded_val (isFin_neg_iff.2 (sub_rn_isFin_args M f).2)
    rwa [val_neg] at h
  have h := (abs_le.1 (rn_add_err M hw hm)).2
  rw [← sub_eq_add_neg] at h
  have h1 : |w - m.val| ≤ |w| + m.val := by
    have := abs_sub w m.val
    rwa [abs_of_nonneg m0] at this
  have h2 := mul_le_mul_of_nonneg_left h1 u_nonneg
  linarith

private lemma npMin0_fin {a : Float64Val} (ha : a.IsFin) : (npMin0 a).IsFin ∧ (npMin0 a).val = min a.val 0 := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin ha
  unfold npMin0
  by_cases h : v < 0
  · rw [if_pos (Or.inr (show (Float64Val.finite v hv).lt float64Zero from h))]
    exact ⟨trivial, (min_eq_left h.le).symm⟩
  · have hn : ¬ (Float64Val.finite v hv = .nan ∨ (Float64Val.finite v hv).lt float64Zero) := by
      rintro (h' | h')
      · cases h'
      · exact h h'
    rw [if_neg hn]
    exact ⟨isFin_float64Zero, (min_eq_right (not_lt.1 h)).symm⟩

/-! ### The exact numbers -/

/-- The exact functions at the points (places with a speed), for the classes `(l_* + 1, l)`. `rho` is the distance to
the axis, `z` the height, `s = L0/(r + L0)`, `t = r/(r + L0)`, `Q` the sine of the polar angle. -/
structure Exact (Pt : Type) where
  rho : Pt → ℝ
  z : Pt → ℝ
  s : Pt → ℝ
  t : Pt → ℝ
  Q : Pt → ℝ
  lam : Pt → ℝ
  gp : Pt → ℝ
  g0 : Pt → ℝ
  h : Pt → ℝ
  e : Pt → ℝ
  aw : Pt → ℝ
  as : Pt → ℝ
  B : Pt → ℝ

/-- A bound from below by the factor `1 - u`, read as a bound from above. -/
private lemma le_of_one_sub_u_mul_le {x y : ℝ} (x0 : 0 ≤ x) (h : (1 - u) * x ≤ y) : x ≤ (1 + u + 2 * u ^ 2) * y := by
  have u0 := u_nonneg
  have u1 : u ≤ 1 / 2 := le_trans u_le (by norm_num)
  have k : 1 ≤ (1 + u + 2 * u ^ 2) * (1 - u) := by
    nlinarith only [mul_nonneg (mul_nonneg u0 u0) (show (0 : ℝ) ≤ 1 - 2 * u by linarith)]
  calc x = 1 * x := (one_mul x).symm
    _ ≤ (1 + u + 2 * u ^ 2) * (1 - u) * x := mul_le_mul_of_nonneg_right k x0
    _ = (1 + u + 2 * u ^ 2) * ((1 - u) * x) := by ring
    _ ≤ (1 + u + 2 * u ^ 2) * y :=
        mul_le_mul_of_nonneg_left h (by nlinarith only [u0, sq_nonneg u])

/-- What the callers' contracts say at a point `p` of the mesh cell `i` and of the rectangle. -/
structure PointBounds {Pt : Type} (D : Data ι) (X : Exact Pt) (i : ι) (p : Pt) : Prop where
  s_pos : 0 < X.s p
  t_pos : 0 < X.t p
  Q_pos : 0 < X.Q p
  geometry : X.rho p * X.s p = D.L0.val * X.t p * X.Q p       -- `rQ` with `r = L0 t/s`
  -- `s_up` and `inv_t` are rounded to nearest: the model gives these two one-sided bounds (IEEE gives `1 + u` above)
  s_up : (1 - u) * X.s p ≤ (D.sUp i).val
  s_lo : (D.sLo i).val ≤ (1 + u) * X.s p
  t_up : X.t p ≤ (D.tUp i).val
  Q_up : X.Q p ≤ (D.Qup i).val
  inv_t : D.first i = false → (1 - u) * (1 / X.t p) ≤ (D.invT i).val
  square : D.L0.val / (3 / 2 * D.H.val + D.L0.val) ≤ X.s p  -- the point lies in `[0, H]²`
  lam : (1 - 13 * u) * X.lam p ≤ (D.lam i).val              -- `area`
  gp_nonneg : 0 ≤ X.gp p
  g0_nonneg : 0 ≤ X.g0 p
  first_ring : D.first i = true → X.gp p ≤ (D.gradFirst i).val ∧ X.g0 p ≤ (D.gradFirst i).val
  off_ring : D.first i = false → X.gp p ≤ X.s p ^ 3 * (D.gradSup i).val / (D.L0.val ^ 2 * X.t p) ∧
    X.g0 p ≤ X.s p ^ 3 * (D.g0 i).val / (D.L0.val ^ 2 * X.t p)
  scaled : (D.sgb i).IsFin → (D.L0.val / X.s p) ^ 2 * X.gp p ≤ (1 + 21 * u) * (D.sgb i).val   -- `scaled_gradient`
  h_le : (D.eC i).val ≤ X.h p                                -- `coefficient_bounds`
  h_nonneg : 0 ≤ X.h p                                      -- `checks/clauses.py:873`
  e_le : (D.eOm i).val ≤ X.e p
  aw_le : (D.aOm i).val ≤ X.aw p
  as_le : (D.aS i).val ≤ X.as p
  B_le : (D.B i).val ≤ X.B p

/-- The tests and signs of the data of one mesh cell (conclusions of `tail_enclosures` and `certificate_cells`). -/
structure CellData (D : Data ι) (i : ι) : Prop where
  sLo_nonneg : 0 ≤ (D.sLo i).val
  sLo_first : D.first i = true → 0 < (D.sLo i).val
  sUp_fin : (D.sUp i).IsFin
  sLo_fin : (D.sLo i).IsFin
  invT_nonneg : 0 ≤ (D.invT i).val
  lam_nonneg : 0 ≤ (D.lam i).val
  gradFirst_nonneg : 0 ≤ (D.gradFirst i).val
  gradFirst_fin : (D.gradFirst i).IsFin
  gradSup_nonneg : 0 ≤ (D.gradSup i).val
  g0_nonneg : 0 ≤ (D.g0 i).val
  sgb_nonneg : 0 ≤ (D.sgb i).val
  ellLo_pos : 0 < (D.ellLo i).val
  ellLo_fin : (D.ellLo i).IsFin
  ellHi_nonneg : 0 ≤ (D.ellHi i).val
  ch0_nonneg : 0 ≤ (D.ch0 i).val
  ch1_nonneg : 0 ≤ (D.ch1 i).val
  ch2_nonneg : 0 ≤ (D.ch2 i).val
  -- `val` is 0 for `-∞`, so the signs above do not exclude it
  signs : D.lam i ≠ .negInf ∧ D.gradSup i ≠ .negInf ∧ D.ch0 i ≠ .negInf ∧ D.ch1 i ≠ .negInf

/-- The range monitor at the squares and at the array operations of one mesh cell: nothing is lost by underflow, and
the two products `tq_over`, `fourAB_over` of finite numbers do not overflow. -/
structure Kept (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (P : Powers ι) (b : Float64Val) (i : ι) :
    Prop where
  c72_range : InRange (sq.val ^ 2)
  sf_range : InRange ((sf M D i).val ^ 2)
  sUp_range : InRange ((D.sUp i).val ^ 2)
  sOne_range : InRange ((sOne D i).val ^ 2)
  g_range : InRange ((D.gradFirst i).val ^ 2)
  base_range : InRange ((crossBase M D P.s2b i).val ^ 2)
  tq_range : InRange ((tq M D i).val ^ 2)
  sLo_range : InRange ((D.sLo i).val ^ 2)
  far1 : Monitor.small ((lit M (3 / 2)).val * D.H.val) (M.mul_rn (lit M (3 / 2)) D.H) = false
  far2 : Monitor.small (D.L0.val / (M.add_rn (M.mul_rn (lit M (3 / 2)) D.H) D.L0).val) (farS M D) = false
  v1 : Monitor.small (D.L0sq.val / (P.sf2v i).val) (M.div_rn D.L0sq (P.sf2v i)) = false
  v2 : Monitor.small ((M.div_rn D.L0sq (P.sf2v i)).val * (UPWARD M).val) (V M D P.sf2v i) = false
  grad1 : D.first i = true →
    Monitor.small ((D.gradFirst i).val / (sOne D i).val) (M.div_rn (D.gradFirst i) (sOne D i)) = false
  grad2 : D.first i = false → Monitor.small ((P.s2a i).val * (D.gradSup i).val) (M.mul_rn (P.s2a i) (D.gradSup i)) = false
  grad3 : D.first i = false → Monitor.small ((M.mul_rn (P.s2a i) (D.gradSup i)).val * (D.invT i).val)
    (M.mul_rn (M.mul_rn (P.s2a i) (D.gradSup i)) (D.invT i)) = false
  grad4 : D.first i = false → Monitor.small
    ((M.mul_rn (M.mul_rn (P.s2a i) (D.gradSup i)) (D.invT i)).val / D.L0sq.val)
    (M.div_rn (M.mul_rn (M.mul_rn (P.s2a i) (D.gradSup i)) (D.invT i)) D.L0sq) = false
  base1 : D.first i = false → Monitor.small ((P.s2b i).val * (D.g0 i).val) (M.mul_rn (P.s2b i) (D.g0 i)) = false
  base2 : D.first i = false → Monitor.small ((M.mul_rn (P.s2b i) (D.g0 i)).val * (D.invT i).val)
    (M.mul_rn (M.mul_rn (P.s2b i) (D.g0 i)) (D.invT i)) = false
  base3 : D.first i = false → Monitor.small ((M.mul_rn (M.mul_rn (P.s2b i) (D.g0 i)) (D.invT i)).val / D.L0.val)
    (crossBase M D P.s2b i) = false
  cr1 : D.first i = true → Monitor.small ((P.g2 i).val * D.L0sq.val) (M.mul_rn (P.g2 i) D.L0sq) = false
  cr2 : D.first i = true → Monitor.small ((M.mul_rn (P.g2 i) D.L0sq).val / (P.slo2 i).val)
    (M.div_rn (M.mul_rn (P.g2 i) D.L0sq) (P.slo2 i)) = false
  cr3 : Monitor.small (P.c72.val *
      (if D.first i then M.div_rn (M.mul_rn (P.g2 i) D.L0sq) (P.slo2 i) else P.inner i).val)
    (M.mul_rn P.c72 (if D.first i then M.div_rn (M.mul_rn (P.g2 i) D.L0sq) (P.slo2 i) else P.inner i)) = false
  cr4 : Monitor.small
    ((M.mul_rn P.c72 (if D.first i then M.div_rn (M.mul_rn (P.g2 i) D.L0sq) (P.slo2 i) else P.inner i)).val
      * (UPWARD M).val) (cross M D P.c72 P.g2 P.slo2 P.inner i) = false
  hk : Monitor.small ((half M).val * sq.val) (plane.admissible_charge.hk M sq) = false
  gA1 : Monitor.small ((plane.admissible_charge.hk M sq).val * (gradBound M D P.s2a i).val)
    (M.mul_rn (plane.admissible_charge.hk M sq) (gradBound M D P.s2a i)) = false
  gA2 : Monitor.small ((M.mul_rn (plane.admissible_charge.hk M sq) (gradBound M D P.s2a i)).val * (D.ellHi i).val)
    (gA M D sq P.s2a i) = false
  gB1 : Monitor.small ((plane.admissible_charge.hk M sq).val * (D.sUp i).val)
    (M.mul_rn (plane.admissible_charge.hk M sq) (D.sUp i)) = false
  gB2 : Monitor.small ((M.mul_rn (plane.admissible_charge.hk M sq) (D.sUp i)).val * (D.sgb i).val)
    (M.mul_rn (M.mul_rn (plane.admissible_charge.hk M sq) (D.sUp i)) (D.sgb i)) = false
  gB3 : Monitor.small ((M.mul_rn (M.mul_rn (plane.admissible_charge.hk M sq) (D.sUp i)) (D.sgb i)).val / (D.ellLo i).val)
    (gB M D sq i) = false
  tq : Monitor.small ((D.tUp i).val * (D.Qup i).val) (plane.admissible_charge.tq M D i) = false
  k1 : Monitor.small ((lit M (((n * D.m - 1) ^ 2 : ℕ) : ℝ)).val / (P.tq1 i).val) (kSq M (n * D.m) 1 P.tq1 i) = false
  k2 : Monitor.small ((lit M (((n * D.m - 2) ^ 2 : ℕ) : ℝ)).val / (P.tq2 i).val) (kSq M (n * D.m) 2 P.tq2 i) = false
  o1 : Monitor.small ((D.eOm i).val * (kSq M (n * D.m) 1 P.tq1 i).val)
    (M.mul_rn (D.eOm i) (kSq M (n * D.m) 1 P.tq1 i)) = false
  o2 : Monitor.small ((M.mul_rn (D.eOm i) (kSq M (n * D.m) 1 P.tq1 i)).val * (P.slo i).val)
    (M.mul_rn (M.mul_rn (D.eOm i) (kSq M (n * D.m) 1 P.tq1 i)) (P.slo i)) = false
  o3 : Monitor.small ((M.mul_rn (M.mul_rn (D.eOm i) (kSq M (n * D.m) 1 P.tq1 i)) (P.slo i)).val / D.L0sq.val)
    ((row M D sq n P).o i) = false
  ec1 : Monitor.small ((npMax (D.eC i) float64Zero).val * (kSq M (n * D.m) 2 P.tq2 i).val)
    (M.mul_rn (npMax (D.eC i) float64Zero) (kSq M (n * D.m) 2 P.tq2 i)) = false
  ec2 : Monitor.small ((M.mul_rn (npMax (D.eC i) float64Zero) (kSq M (n * D.m) 2 P.tq2 i)).val * (P.slo i).val)
    (M.mul_rn (M.mul_rn (npMax (D.eC i) float64Zero) (kSq M (n * D.m) 2 P.tq2 i)) (P.slo i)) = false
  ec3 : Monitor.small
    ((M.mul_rn (M.mul_rn (npMax (D.eC i) float64Zero) (kSq M (n * D.m) 2 P.tq2 i)) (P.slo i)).val / D.L0sq.val)
    ((row M D sq n P).ec i) = false
  far3 : float64Zero.lt (D.ch2 i) → Monitor.small ((D.ch2 i).val * D.L0sq.val) (M.mul_rn (D.ch2 i) D.L0sq) = false
  far4 : float64Zero.lt (D.ch2 i) → Monitor.small ((M.mul_rn (D.ch2 i) D.L0sq).val / (P.sf2c i).val)
    (M.div_rn (M.mul_rn (D.ch2 i) D.L0sq) (P.sf2c i)) = false
  two_min : Monitor.small (float64Two.val * (npMin0 (Aom M D (row M D sq n P).o i)).val)
    (M.mul_rn float64Two (npMin0 (Aom M D (row M D sq n P).o i))) = false
  mag2 : Monitor.small (float64Two.val *
        (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) ((row M D sq n P).o i)) (D.ch0 i)).val)
      (M.mul_rn float64Two (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) ((row M D sq n P).o i)) (D.ch0 i)))
      = false
  τ : ∀ share ∈ shares,
    Monitor.small (((row M D sq n P).σ M share i).val * ((row M D sq n P).k1 i).val)
      (M.mul_rn ((row M D sq n P).σ M share i) ((row M D sq n P).k1 i)) = false
  m13A : ∀ share ∈ shares,
    Monitor.small ((c13 M).val *
        (magA M D (row M D sq n P).gA (row M D sq n P).o (row M D sq n P).ec ((row M D sq n P).σ M share i) i).val)
      (M.mul_rn (c13 M)
        (magA M D (row M D sq n P).gA (row M D sq n P).o (row M D sq n P).ec ((row M D sq n P).σ M share i) i)) = false
  m13B : ∀ share ∈ shares,
    Monitor.small ((c13 M).val *
        (magB M D (row M D sq n P).gB (row M D sq n P).far (row M D sq n P).k1 ((row M D sq n P).σ M share i) i).val)
      (M.mul_rn (c13 M)
        (magB M D (row M D sq n P).gB (row M D sq n P).far (row M D sq n P).k1 ((row M D sq n P).σ M share i) i))
      = false
  bv : Monitor.small (b.val * (V M D P.sf2v i).val) (M.mul_rn b (V M D P.sf2v i)) = false
  bvU : Monitor.small ((M.mul_rn b (V M D P.sf2v i)).val * (UPWARD M).val) (charge M b (V M D P.sf2v i)) = false
  m13C : ∀ share ∈ shares,
    Monitor.small ((c13 M).val * (M.add_rn ((row M D sq n P).B M D share i).abs (charge M b (V M D P.sf2v i))).val)
      (M.mul_rn (c13 M) (M.add_rn ((row M D sq n P).B M D share i).abs (charge M b (V M D P.sf2v i)))) = false
  crU : Monitor.small ((cross M D P.c72 P.g2 P.slo2 P.inner i).val * (UPWARD M).val)
    (M.mul_rn (cross M D P.c72 P.g2 P.slo2 P.inner i) (UPWARD M)) = false
  fourA : ∀ share ∈ shares, Monitor.small ((four M).val * ((row M D sq n P).A M D share i).val)
    (M.mul_rn (four M) ((row M D sq n P).A M D share i)) = false
  fourAB : ∀ share ∈ shares, Monitor.small
    ((M.mul_rn (four M) ((row M D sq n P).A M D share i)).val
      * (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i))).val)
    (M.mul_rn (M.mul_rn (four M) ((row M D sq n P).A M D share i))
      (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i)))) = false
  -- no overflow: `tq` (lines 126-127) and the right side of the third comparison (line 157)
  tq_over : (D.tUp i).IsFin → (D.Qup i).IsFin → (plane.admissible_charge.tq M D i).IsFin
  fourAB_over : ∀ share ∈ shares, ((row M D sq n P).A M D share i).IsFin →
    (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i))).IsFin →
    (M.mul_rn (M.mul_rn (four M) ((row M D sq n P).A M D share i))
      (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i)))).IsFin

/-! ### The contract -/

private lemma lit_small (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    (lit M x).IsFin ∧ (lit M x).val = M.rn x :=
  lit_val M (by rw [abs_of_nonneg x0]; exact x1.trans one_le_omegaMax)

private lemma c_val (M : ArithModel) {d : ℕ} (d0 : 0 < d) (dle : d ≤ 20) :
    (lit M (1 / 10 ^ d)).IsFin ∧ (1 - u) * (1 / 10 ^ d) ≤ (lit M (1 / 10 ^ d)).val := by
  have p1 : (1 : ℝ) ≤ 10 ^ d := one_le_pow₀ (by norm_num)
  have x0 : (0 : ℝ) ≤ 1 / 10 ^ d := by positivity
  have x1 : (1 : ℝ) / 10 ^ d ≤ 1 := by rw [div_le_one (by positivity)]; exact p1
  have h := lit_small M x0 x1
  refine ⟨h.1, ?_⟩
  rw [h.2]
  refine rn_ge_of_normal M ?_
  have h1 : (1 : ℝ) / 10 ^ 20 ≤ 1 / 10 ^ d :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) dle)
  refine le_trans ?_ h1
  have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-67 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact h2.trans (by norm_num)

private lemma share_unit {share : ℝ} (hs : share ∈ shares) : 0 ≤ share ∧ share ≤ 1 := by
  unfold shares at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h <;> subst h <;> norm_num

/-- The share is a number in `[0, 1]`, so `trial_charge ≥ 0`. -/
private lemma trial_nonneg (M : ArithModel) {share : ℝ} (hs : share ∈ shares) {room : Float64Val}
    (f : (trial M share room).IsFin) : 0 ≤ (trial M share room).val := by
  have s01 := share_unit hs
  have l := lit_small M s01.1 s01.2
  have l0 : 0 ≤ (lit M share).val := by rw [l.2]; exact rn_nonneg M s01.1
  unfold trial at f ⊢
  refine val_mul_nonneg M f l0 ?_
  have rf := (mul_rn_isFin_args M f).2
  unfold npMax at rf ⊢
  split_ifs at rf ⊢ with h1 h2
  · exact le_rfl
  · rw [val_float64Zero]
  · have nn : ¬ room.lt float64Zero := h2
    push Not at h1
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin rf
    rw [ev] at nn ⊢
    exact not_lt.1 nn

/-- The roundings of line 141-142 lose less than the margin of `1e-13`. -/
private lemma A_bound (M : ArithModel) {D : Data ι} {i : ι} {g o ec : ι → Float64Val} {σ : Float64Val}
    (d : CellData D i) (g0 : 0 ≤ (g i).val) (o0 : 0 ≤ (o i).val) (ec0 : 0 ≤ (ec i).val) (σ0 : 0 ≤ σ.val)
    (Af : (Aq M D (roomA M D g o ec i) (magA M D g o ec σ i) σ i).IsFin) (aof : (Aom M D o i).IsFin)
    (two : Monitor.small (float64Two.val * (npMin0 (Aom M D o i)).val) (M.mul_rn float64Two (npMin0 (Aom M D o i)))
      = false)
    (two' : Monitor.small (float64Two.val * (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) (o i)) (D.ch0 i)).val)
      (M.mul_rn float64Two (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) (o i)) (D.ch0 i))) = false)
    (m13 : Monitor.small ((c13 M).val * (magA M D g o ec σ i).val) (M.mul_rn (c13 M) (magA M D g o ec σ i)) = false) :
    (Aq M D (roomA M D g o ec i) (magA M D g o ec σ i) σ i).val
      ≤ (D.aS i).val - (g i).val - (D.ch1 i).val
        + 2 * min ((D.aOm i).val - (D.lam i).val + (o i).val - (D.ch0 i).val) 0 + (ec i).val - σ.val
        - 700 * u * (|(D.aS i).val| + (g i).val + (D.ch1 i).val
          + 2 * (|(D.aOm i).val| + (D.lam i).val + (o i).val + (D.ch0 i).val) + (ec i).val + σ.val) := by
  set T := |(D.aS i).val| + (g i).val + (D.ch1 i).val
          + 2 * (|(D.aOm i).val| + (D.lam i).val + (o i).val + (D.ch0 i).val) + (ec i).val + σ.val with hT
  have u0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have o1 := one_sub_u_nonneg
  have T0 : 0 ≤ T := by
    have := abs_nonneg (D.aS i).val
    have := abs_nonneg (D.aOm i).val
    have := d.lam_nonneg
    have := d.ch0_nonneg
    have := d.ch1_nonneg
    positivity
  unfold Aq at Af ⊢
  set w := M.sub_rn (roomA M D g o ec i) σ with hw
  set m1 := M.mul_rn (c11 M) (M.add_rn (M.add_rn (D.aS i).abs (D.aOm i).abs) float64One) with hm1
  set mag := magA M D g o ec σ i with hmag
  set m3 := M.mul_rn (c13 M) mag with hm3
  have x1f : (M.sub_rn w m1).IsFin := (sub_rn_isFin_args M Af).1
  have m3f : m3.IsFin := (sub_rn_isFin_args M Af).2
  have wf : w.IsFin := (sub_rn_isFin_args M x1f).1
  have m1f : m1.IsFin := (sub_rn_isFin_args M x1f).2
  have rf : (roomA M D g o ec i).IsFin := (sub_rn_isFin_args M wf).1
  -- `w` is `E` up to 14 `u` `T`
  have rf' := rf
  unfold roomA at rf'
  have r3f := (add_rn_isFin_args M rf').1
  have r2f := (add_rn_isFin_args M r3f).1
  have twof := (add_rn_isFin_args M r3f).2
  have r1f := (sub_rn_isFin_args M r2f).1
  have aof' := aof
  unfold Aom at aof'
  have p2 := (sub_rn_isFin_args M aof').1
  have p1 := (add_rn_isFin_args M p2).1
  have A1 := acc_sub M p1 (acc_leaf (D.aOm i)) (acc_leaf (D.lam i)) (N := 0) le_rfl le_rfl (by norm_num)
  have A2 := acc_add M p2 A1 (acc_leaf (o i)) (N := 1) le_rfl (by norm_num) (by norm_num)
  have A3 := acc_sub M aof' A2 (acc_leaf (D.ch0 i)) (N := 2) le_rfl (by norm_num) (by norm_num)
  change Acc (Aom M D o i) _ _ 3 at A3
  set Xo := (D.aOm i).val - (D.lam i).val + (o i).val - (D.ch0 i).val with hXo
  set So := |(D.aOm i).val| + |(D.lam i).val| + |(o i).val| + |(D.ch0 i).val| with hSo
  have So0 : 0 ≤ So := (abs_nonneg _).trans A3.2
  have mn := (npMin0_fin aof).2
  have A4 : Acc (M.mul_rn float64Two (npMin0 (Aom M D o i))) (2 * min Xo 0) (2 * So) 4 := by
    have lip : |min (Aom M D o i).val 0 - min Xo 0| ≤ |(Aom M D o i).val - Xo| := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    have mX : |min Xo 0| ≤ So := by
      refine le_trans ?_ A3.2
      rcases le_total Xo 0 with b | b
      · rw [min_eq_left b]
      · rw [min_eq_right b, abs_zero]; exact abs_nonneg _
    have er := mul_err M two twof
    rw [val_float64Two, mn] at er
    have a3 := A3.1
    push_cast at a3
    have mv : |min (Aom M D o i).val 0| ≤ So * (1 + 6 * u) := by
      have h := abs_sub_abs_le_abs_sub (min (Aom M D o i).val 0) (min Xo 0)
      linarith
    refine ⟨?_, by rw [abs_mul, abs_two]; linarith⟩
    have h1 : |(M.mul_rn float64Two (npMin0 (Aom M D o i))).val - 2 * min Xo 0|
        ≤ |(M.mul_rn float64Two (npMin0 (Aom M D o i))).val - 2 * min (Aom M D o i).val 0|
          + |2 * min (Aom M D o i).val 0 - 2 * min Xo 0| := abs_sub_le _ _ _
    have h2 : |2 * min (Aom M D o i).val 0 - 2 * min Xo 0| ≤ 2 * (3 * (2 * u) * So) := by
      rw [← mul_sub, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (lip.trans a3) zero_le_two
    have h3 : u * |2 * min (Aom M D o i).val 0| ≤ u * (2 * (So * (1 + 6 * u))) := by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mv zero_le_two) u0
    have h4 : u * (2 * (So * (1 + 6 * u))) ≤ u * (4 * So) := by
      refine mul_le_mul_of_nonneg_left ?_ u0
      have : So * (6 * u) ≤ So * 1 := mul_le_mul_of_nonneg_left (by linarith) So0
      linarith
    push_cast
    linarith
  have B1 := acc_sub M r1f (acc_leaf (D.aS i)) (acc_leaf (g i)) (N := 0) le_rfl le_rfl (by norm_num)
  have B2 := acc_sub M r2f B1 (acc_leaf (D.ch1 i)) (N := 1) le_rfl (by norm_num) (by norm_num)
  have B3 := acc_add M r3f B2 A4 (N := 4) (by norm_num) le_rfl (by norm_num)
  have B4 := acc_add M rf' B3 (acc_leaf (ec i)) (N := 5) le_rfl (by norm_num) (by norm_num)
  have B5 := acc_sub M wf B4 (acc_leaf σ) (N := 6) le_rfl (by norm_num) (by norm_num)
  change Acc w _ _ 7 at B5
  have eS : |(D.aS i).val| + |(g i).val| + |(D.ch1 i).val| + 2 * So + |(ec i).val| + |σ.val| = T := by
    rw [hSo, hT, abs_of_nonneg g0, abs_of_nonneg d.ch1_nonneg, abs_of_nonneg d.lam_nonneg, abs_of_nonneg o0,
      abs_of_nonneg d.ch0_nonneg, abs_of_nonneg ec0, abs_of_nonneg σ0]
  set E := (D.aS i).val - (g i).val - (D.ch1 i).val + 2 * min Xo 0 + (ec i).val - σ.val with hE
  have wE : |w.val - E| ≤ 14 * u * T := by
    have h := B5.1
    rw [eS] at h
    push_cast at h
    linarith
  have ET : |E| ≤ T := by
    have h := B5.2
    rwa [eS] at h
  -- the two margins
  have c1 := c_val M (d := 11) (by norm_num) (by norm_num)
  have c3 := c_val M (d := 13) (by norm_num) (by norm_num)
  change (c11 M).IsFin ∧ _ ≤ (c11 M).val at c1
  change (c13 M).IsFin ∧ _ ≤ (c13 M).val at c3
  have c10 : 0 ≤ (c11 M).val := le_trans (mul_nonneg o1 (by positivity)) c1.2
  have m10 : 0 ≤ m1.val := by
    have innerf := (mul_rn_isFin_args M m1f).2
    have i1 := (add_rn_isFin_args M innerf).1
    have h1 := low_add M i1 (low_leaf (v := (D.aS i).abs) (by rw [val_abs]; exact abs_nonneg _))
      (low_leaf (v := (D.aOm i).abs) (by rw [val_abs]; exact abs_nonneg _)) (N := 0) le_rfl le_rfl
    have h2 := low_add M innerf h1 (low_leaf (v := float64One) (by rw [val_float64One]; norm_num)) (N := 1) le_rfl
      (by norm_num)
    exact val_mul_nonneg M m1f c10 (low_nonneg h2)
  -- `magnitude_A`
  have magf : mag.IsFin := (mul_rn_isFin_args M m3f).2
  have magf' := magf
  rw [hmag] at magf'
  unfold magA at magf'
  have s5 := (add_rn_isFin_args M magf').1
  have s4 := (add_rn_isFin_args M s5).1
  have tw := (add_rn_isFin_args M s4).2
  have s3 := (add_rn_isFin_args M s4).1
  have s2 := (add_rn_isFin_args M s3).1
  have inner := (mul_rn_isFin_args M tw).2
  have t2 := (add_rn_isFin_args M inner).1
  have t1 := (add_rn_isFin_args M t2).1
  have nn : ∀ v : Float64Val, 0 ≤ v.abs.val := fun v => by rw [val_abs]; exact abs_nonneg _
  have L1 := low_add M s2 (low_leaf (nn (D.aS i))) (low_leaf g0) (N := 0) le_rfl le_rfl
  have L2 := low_add M s3 L1 (low_leaf d.ch1_nonneg) (N := 1) le_rfl (by norm_num)
  have K1 := low_add M t1 (low_leaf (nn (D.aOm i))) (low_leaf d.lam_nonneg) (N := 0) le_rfl le_rfl
  have K2 := low_add M t2 K1 (low_leaf o0) (N := 1) le_rfl (by norm_num)
  have K3 := low_add M inner K2 (low_leaf d.ch0_nonneg) (N := 2) le_rfl (by norm_num)
  have K4 : Low (M.mul_rn float64Two (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) (o i)) (D.ch0 i)))
      (2 * ((D.aOm i).abs.val + (D.lam i).val + (o i).val + (D.ch0 i).val)) 4 := by
    have h := m_lo M two' tw (x := 2) (y := (1 - u) ^ (2 + 1) * ((D.aOm i).abs.val + (D.lam i).val + (o i).val
      + (D.ch0 i).val)) (by rw [val_float64Two]) K3.1 zero_le_two (mul_nonneg (pow_nonneg o1 _) K3.2)
    refine ⟨le_trans (le_of_eq ?_) h, mul_nonneg zero_le_two K3.2⟩
    ring
  have L3 := low_add M s4 L2 K4 (N := 4) (by norm_num) le_rfl
  have L4 := low_add M s5 L3 (low_leaf ec0) (N := 5) le_rfl (by norm_num)
  have L5 := low_add M magf' L4 (low_leaf σ0) (N := 6) le_rfl (by norm_num)
  have magT : (1 - u) ^ 7 * T ≤ mag.val := by
    have e : (D.aS i).abs.val + (g i).val + (D.ch1 i).val
        + 2 * ((D.aOm i).abs.val + (D.lam i).val + (o i).val + (D.ch0 i).val) + (ec i).val + σ.val = T := by
      rw [hT, val_abs, val_abs]
    have h := L5.1
    rw [e] at h
    exact h
  have m3lo : 800 * u * T ≤ (1 - u) * m3.val := by
    have h := m_lo M m13 m3f c3.2 magT (mul_nonneg o1 (by positivity)) (mul_nonneg (pow_nonneg o1 7) T0)
    rw [← hm3] at h
    have k : 800 * u ≤ (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 13) * (1 - u) ^ 7)) := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_right k T0
    have h2 := mul_le_mul_of_nonneg_left h o1
    refine h1.trans (le_trans (le_of_eq (by ring)) h2)
  have m30 : 0 ≤ m3.val := by
    have h : 0 ≤ (1 - u) * m3.val := le_trans (mul_nonneg (by positivity) T0) m3lo
    exact nonneg_of_mul_nonneg_right h one_sub_u_pos
  have x1 := (margin M x1f m10).1
  have h1 := margin2 M Af (isFloat64Unbounded_val wf) x1 m30
  have wabs : |w.val| ≤ 2 * T := by
    have h := abs_sub_abs_le_abs_sub w.val E
    have : 14 * u * T ≤ 1 * T := mul_le_mul_of_nonneg_right (by linarith) T0
    linarith
  have wle : w.val ≤ E + 14 * u * T := by linarith [(abs_le.1 wE).2]
  have h2 : u * |w.val| ≤ u * (2 * T) := mul_le_mul_of_nonneg_left wabs u0
  have h3 : 0 ≤ u * T := mul_nonneg u0 T0
  linarith

/-- The same for `B`, lines 143-145. -/
private lemma B_bound (M : ArithModel) {D : Data ι} {i : ι} {g f k1 : ι → Float64Val} {σ : Float64Val}
    (g0 : 0 ≤ (g i).val) (f0 : 0 ≤ (f i).val) (τ0 : 0 ≤ (M.mul_rn σ (k1 i)).val)
    (L0sq0 : 0 ≤ D.L0sq.val) (om0 : 0 ≤ D.omega1.val)
    (Bf : (Bq M D (roomB M D g f i) (M.mul_rn σ (k1 i)) (magB M D g f k1 σ i) i).IsFin)
    (m13 : Monitor.small ((c13 M).val * (magB M D g f k1 σ i).val) (M.mul_rn (c13 M) (magB M D g f k1 σ i)) = false) :
    (Bq M D (roomB M D g f i) (M.mul_rn σ (k1 i)) (magB M D g f k1 σ i) i).val
      ≤ (D.B i).val - (g i).val - (f i).val + (M.mul_rn σ (k1 i)).val
        - 700 * u * (|(D.B i).val| + (g i).val + (f i).val + (M.mul_rn σ (k1 i)).val) := by
  set τ := M.mul_rn σ (k1 i) with hτ
  set T := |(D.B i).val| + (g i).val + (f i).val + τ.val with hT
  have u0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have o1 := one_sub_u_nonneg
  have T0 : 0 ≤ T := by have := abs_nonneg (D.B i).val; positivity
  unfold Bq at Bf ⊢
  set y := M.add_rn (roomB M D g f i) τ with hy
  set m1 := M.mul_rn (c11 M) (M.add_rn (D.B i).abs (lw M D)) with hm1
  set mag := magB M D g f k1 σ i with hmag
  set m3 := M.mul_rn (c13 M) mag with hm3
  have x1f : (M.sub_rn y m1).IsFin := (sub_rn_isFin_args M Bf).1
  have m3f : m3.IsFin := (sub_rn_isFin_args M Bf).2
  have yf : y.IsFin := (sub_rn_isFin_args M x1f).1
  have m1f : m1.IsFin := (sub_rn_isFin_args M x1f).2
  have rf : (roomB M D g f i).IsFin := (add_rn_isFin_args M yf).1
  have rf' := rf
  unfold roomB at rf'
  have r1f := (sub_rn_isFin_args M rf').1
  have B1 := acc_sub M r1f (acc_leaf (D.B i)) (acc_leaf (g i)) (N := 0) le_rfl le_rfl (by norm_num)
  have B2 := acc_sub M rf' B1 (acc_leaf (f i)) (N := 1) le_rfl (by norm_num) (by norm_num)
  have B3 := acc_add M yf B2 (acc_leaf τ) (N := 2) le_rfl (by norm_num) (by norm_num)
  change Acc y _ _ 3 at B3
  have eS : |(D.B i).val| + |(g i).val| + |(f i).val| + |τ.val| = T := by
    rw [hT, abs_of_nonneg g0, abs_of_nonneg f0, abs_of_nonneg τ0]
  set E := (D.B i).val - (g i).val - (f i).val + τ.val with hE
  have yE : |y.val - E| ≤ 6 * u * T := by
    have h := B3.1
    rw [eS] at h
    push_cast at h
    linarith
  have ET : |E| ≤ T := by
    have h := B3.2
    rwa [eS] at h
  have c1 := c_val M (d := 11) (by norm_num) (by norm_num)
  have c3 := c_val M (d := 13) (by norm_num) (by norm_num)
  change (c11 M).IsFin ∧ _ ≤ (c11 M).val at c1
  change (c13 M).IsFin ∧ _ ≤ (c13 M).val at c3
  have c10 : 0 ≤ (c11 M).val := le_trans (mul_nonneg o1 (by positivity)) c1.2
  have nn : ∀ v : Float64Val, 0 ≤ v.abs.val := fun v => by rw [val_abs]; exact abs_nonneg _
  have m10 : 0 ≤ m1.val := by
    have inner := (mul_rn_isFin_args M m1f).2
    have lwf := (add_rn_isFin_args M inner).2
    have lwf' := lwf
    unfold lw at lwf'
    have f1 := (mul_rn_isFin_args M lwf').1
    have litn : 0 ≤ (lit M ((D.lStar + 1 : ℕ) : ℝ)).val := by
      by_cases h : (lit M ((D.lStar + 1 : ℕ) : ℝ)).IsFin
      · have e : (lit M ((D.lStar + 1 : ℕ) : ℝ)) = roundRNVal M.rn M.rn_mem ((D.lStar + 1 : ℕ) : ℝ) := rfl
        rw [e] at h ⊢
        have r0 := rn_nonneg M (show (0 : ℝ) ≤ ((D.lStar + 1 : ℕ) : ℝ) from Nat.cast_nonneg _)
        unfold roundRNVal at h ⊢
        split_ifs at h ⊢
        · exact r0
        · exact h.elim
        · exact h.elim
      · have : (lit M ((D.lStar + 1 : ℕ) : ℝ)).val = 0 := by
          rcases e : lit M ((D.lStar + 1 : ℕ) : ℝ) with ⟨v, hv⟩ | _ | _ | _
          · rw [e] at h; exact absurd trivial h
          all_goals rfl
        rw [this]
    have lw0 : 0 ≤ (lw M D).val := by
      unfold lw
      exact val_mul_nonneg M lwf' (val_mul_nonneg M f1 L0sq0 litn) om0
    have h1 := low_add M inner (low_leaf (nn (D.B i))) (low_leaf lw0) (N := 0) le_rfl le_rfl
    exact val_mul_nonneg M m1f c10 (low_nonneg h1)
  have magf : mag.IsFin := (mul_rn_isFin_args M m3f).2
  have magf' := magf
  rw [hmag] at magf'
  unfold magB at magf'
  have s2 := (add_rn_isFin_args M magf').1
  have s1 := (add_rn_isFin_args M s2).1
  have L1 := low_add M s1 (low_leaf (nn (D.B i))) (low_leaf g0) (N := 0) le_rfl le_rfl
  have L2 := low_add M s2 L1 (low_leaf f0) (N := 1) le_rfl (by norm_num)
  have L3 := low_add M magf' L2 (low_leaf τ0) (N := 2) le_rfl (by norm_num)
  have magT : (1 - u) ^ 3 * T ≤ mag.val := by
    have e : (D.B i).abs.val + (g i).val + (f i).val + τ.val = T := by rw [hT, val_abs]
    have h := L3.1
    rw [e] at h
    exact h
  have m3lo : 800 * u * T ≤ (1 - u) * m3.val := by
    have h := m_lo M m13 m3f c3.2 magT (mul_nonneg o1 (by positivity)) (mul_nonneg (pow_nonneg o1 3) T0)
    rw [← hm3] at h
    have k : 800 * u ≤ (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 13) * (1 - u) ^ 3)) := by unfold u; norm_num
    have h1 := mul_le_mul_of_nonneg_right k T0
    have h2 := mul_le_mul_of_nonneg_left h o1
    refine h1.trans (le_trans (le_of_eq (by ring)) h2)
  have m30 : 0 ≤ m3.val := by
    have h : 0 ≤ (1 - u) * m3.val := le_trans (mul_nonneg (by positivity) T0) m3lo
    exact nonneg_of_mul_nonneg_right h one_sub_u_pos
  have x1 := (margin M x1f m10).1
  have h1 := margin2 M Bf (isFloat64Unbounded_val yf) x1 m30
  have yabs : |y.val| ≤ 2 * T := by
    have h := abs_sub_abs_le_abs_sub y.val E
    have : 6 * u * T ≤ 1 * T := mul_le_mul_of_nonneg_right (by linarith) T0
    linarith
  have yle : y.val ≤ E + 6 * u * T := by linarith [(abs_le.1 yE).2]
  have h2 : u * |y.val| ≤ u * (2 * T) := mul_le_mul_of_nonneg_left yabs u0
  have h3 : 0 ≤ u * T := mul_nonneg u0 T0
  linarith

/-! ### Step 2 of the page: a passed test gives finite terms -/

/-- `v` is not `+∞`, and it is at most `c` if it is finite. -/
private def Top (v : Float64Val) (c : ℝ) : Prop := v ≠ .posInf ∧ (v.IsFin → v.val ≤ c)

private lemma top_of_fin {v : Float64Val} (f : v.IsFin) : Top v v.val :=
  ⟨by intro e; rw [e] at f; exact f, fun _ => le_rfl⟩

private lemma top_rn (M : ArithModel) {z c : ℝ} (h : M.rn z ≤ c) (hc : c ≤ omegaMax) :
    Top (roundRNVal M.rn M.rn_mem z) c := by
  unfold roundRNVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => h⟩
  · exact absurd (abs_le.2 ⟨(neg_nonpos.2 omegaMax_nonneg).trans (rn_nonneg M h2.le), h.trans hc⟩) h1
  · exact ⟨by simp, fun f => f.elim⟩

private lemma top_add (M : ArithModel) {a b : Float64Val} {x y c : ℝ} (ha : Top a x) (hb : Top b y)
    (h : M.rn (x + y) ≤ c) (hc : c ≤ omegaMax) : Top (M.add_rn a b) c := by
  rw [M.add_rn_eq]
  cases a with
  | finite v hv =>
    cases b with
    | finite w hw => exact top_rn M ((rn_mono M (add_le_add (ha.2 trivial) (hb.2 trivial))).trans h) hc
    | posInf => exact absurd rfl hb.1
    | negInf => exact ⟨by simp [ieeeAdd], fun f => by simp [ieeeAdd, Float64Val.IsFin] at f⟩
    | nan => exact ⟨by simp [ieeeAdd], fun f => by simp [ieeeAdd, Float64Val.IsFin] at f⟩
  | posInf => exact absurd rfl ha.1
  | negInf =>
    cases b with
    | posInf => exact absurd rfl hb.1
    | finite _ _ => exact ⟨by simp [ieeeAdd], fun f => by simp [ieeeAdd, Float64Val.IsFin] at f⟩
    | negInf => exact ⟨by simp [ieeeAdd], fun f => by simp [ieeeAdd, Float64Val.IsFin] at f⟩
    | nan => exact ⟨by simp [ieeeAdd], fun f => by simp [ieeeAdd, Float64Val.IsFin] at f⟩
  | nan => cases b <;> exact ⟨by simp [ieeeAdd], fun f => by simp [ieeeAdd, Float64Val.IsFin] at f⟩

private lemma top_sub (M : ArithModel) {a b : Float64Val} {c : ℝ} (ha : Top a c) (hc : IsFloat64 c)
    (hb : NonNegOrInf b) : Top (M.sub_rn a b) c := by
  have cO : c ≤ omegaMax := (le_abs_self c).trans hc.2
  rw [M.sub_rn_eq]
  cases a with
  | finite v hv =>
    cases b with
    | finite w hw =>
      have h1 : v ≤ c := ha.2 trivial
      have h2 : 0 ≤ w := hb.2 trivial
      exact top_rn M ((rn_mono M (show v + -w ≤ c by linarith)).trans (rn_of_isFloat64 M hc).le) cO
    | negInf => exact absurd rfl hb.1
    | posInf => exact ⟨by simp [ieeeAdd, Float64Val.neg], fun f => by
        simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at f⟩
    | nan => exact ⟨by simp [ieeeAdd, Float64Val.neg], fun f => by
        simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at f⟩
  | posInf => exact absurd rfl ha.1
  | negInf =>
    cases b with
    | negInf => exact absurd rfl hb.1
    | finite _ _ => exact ⟨by simp [ieeeAdd, Float64Val.neg], fun f => by
        simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at f⟩
    | posInf => exact ⟨by simp [ieeeAdd, Float64Val.neg], fun f => by
        simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at f⟩
    | nan => exact ⟨by simp [ieeeAdd, Float64Val.neg], fun f => by
        simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at f⟩
  | nan => cases b <;> exact ⟨by simp [ieeeAdd, Float64Val.neg], fun f => by
        simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at f⟩

/-- `2 * np.minimum(a, 0)` is not above 0. -/
private lemma top_two (M : ArithModel) (a : Float64Val) : Top (M.mul_rn float64Two (npMin0 a)) 0 := by
  unfold npMin0
  split_ifs with h
  · cases a with
    | finite v hv =>
      have v0 : v < 0 := by
        rcases h with h | h
        · cases h
        · exact h
      rw [mul_rn_finite M isFin_float64Two (show (Float64Val.finite v hv).IsFin from trivial), val_float64Two]
      refine top_rn M (rn_nonpos M ?_) omegaMax_nonneg
      change 2 * v ≤ 0
      linarith
    | posInf =>
      rcases h with h | h
      · cases h
      · exact h.elim
    | negInf =>
      have e : M.mul_rn float64Two .negInf = .negInf := by rw [M.mul_rn_eq]; simp [ieeeMul, float64Two]
      rw [e]; exact ⟨by simp, fun f => f.elim⟩
    | nan =>
      have e : M.mul_rn float64Two .nan = .nan := by rw [M.mul_rn_eq]; simp [ieeeMul, float64Two]
      rw [e]; exact ⟨by simp, fun f => f.elim⟩
  · rw [mul_rn_finite M isFin_float64Two isFin_float64Zero, val_float64Two, val_float64Zero, mul_zero]
    exact top_rn M (by rw [rn_zero]) omegaMax_nonneg

/-- `0 <= x - m` with `m` not below 0: then `m` is finite. -/
private lemma le0_sub (M : ArithModel) {x m : Float64Val} (h : float64Zero.le (M.sub_rn x m))
    (hm : NonNegOrInf m) : m.IsFin := by
  rw [M.sub_rn_eq] at h
  cases m with
  | finite _ _ => trivial
  | posInf => cases x <;> simp [ieeeAdd, Float64Val.neg, Float64Val.le, float64Zero] at h
  | negInf => exact absurd rfl hm.1
  | nan => cases x <;> simp [ieeeAdd, Float64Val.neg, Float64Val.le, float64Zero] at h

private lemma fin_of_top {v : Float64Val} {c : ℝ} (h : float64Zero.le v) (t : Top v c) : v.IsFin := by
  cases v with
  | finite _ _ => trivial
  | posInf => exact absurd rfl t.1
  | negInf => simp [Float64Val.le, float64Zero] at h
  | nan => simp [Float64Val.le, float64Zero] at h

private lemma fin_of_le {v w : Float64Val} (h : v.le w) (nv : NonNegOrInf v) (fw : w.IsFin) : v.IsFin := by
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin fw
  cases v with
  | finite _ _ => trivial
  | posInf => simp [Float64Val.le] at h
  | negInf => exact absurd rfl nv.1
  | nan => simp [Float64Val.le] at h

private lemma fin_of_pos {v : Float64Val} (h : 0 < v.val) : v.IsFin := by
  cases v with
  | finite _ _ => trivial
  | posInf => exact absurd h (lt_irrefl (0 : ℝ))
  | negInf => exact absurd h (lt_irrefl (0 : ℝ))
  | nan => exact absurd h (lt_irrefl (0 : ℝ))

private lemma nni_of_zero_le {v : Float64Val} (h : float64Zero.le v) : NonNegOrInf v := by
  cases v with
  | finite _ _ => exact nonNegOrInf_of_fin trivial h
  | posInf => exact ⟨by simp, fun f => f.elim⟩
  | negInf => simp [Float64Val.le, float64Zero] at h
  | nan => simp [Float64Val.le, float64Zero] at h

/-- `np.maximum(a, 0)` is never below 0. -/
private lemma nni_npMax (a : Float64Val) : NonNegOrInf (npMax a float64Zero) := by
  unfold npMax
  split_ifs with h1 h2
  · exact ⟨by simp, fun f => f.elim⟩
  · exact nonNegOrInf_zero
  · cases a with
    | finite v hv => exact nonNegOrInf_of_fin trivial (not_lt.1 (show ¬ v < 0 from h2))
    | posInf => exact ⟨by simp, fun f => f.elim⟩
    | negInf => exact absurd (show Float64Val.negInf.lt float64Zero from trivial) h2
    | nan => exact absurd (Or.inl rfl) h1

private lemma nni_quot (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : b.IsFin) (b0 : 0 < b.val) :
    NonNegOrInf (M.div_rn a b) := by
  rcases a with ⟨v, hv⟩ | _ | _ | _
  · have v0 : 0 ≤ v := ha.2 trivial
    have q0 : 0 ≤ v / b.val := div_nonneg v0 b0.le
    rw [div_rn_finite M (a := .finite v hv) trivial hb b0.ne']
    change NonNegOrInf (roundRNVal M.rn M.rn_mem (v / b.val))
    have r0 := rn_nonneg M q0
    unfold roundRNVal
    split_ifs with h1 h2
    · exact nonNegOrInf_of_fin trivial r0
    · exact ⟨by simp, fun h => h.elim⟩
    · exact absurd q0 (fun q => h2 (lt_of_le_of_ne q (fun e => h1 (by
        rw [← e, rn_zero, abs_zero]; exact omegaMax_nonneg))))
  · obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin hb
    have w0 : 0 < w := b0
    have e : M.div_rn .posInf (.finite w hw) = .posInf := by
      rw [M.div_rn_posInf_fin_ne w hw w0.ne', if_pos w0]
    rw [e]; exact ⟨by simp, fun h => h.elim⟩
  · exact absurd rfl ha.1
  · rw [M.div_rn_nan_left]; exact ⟨by simp, fun h => h.elim⟩

private lemma up_add (M : ArithModel) {a b : Float64Val} (f : (M.add_rn a b).IsFin) (b0 : 0 ≤ b.val) :
    a.val ≤ (M.add_rn a b).val := by
  rw [add_rn_val M f]
  exact le_rn_of_le M (isFloat64Unbounded_val (add_rn_isFin_args M f).1) (le_add_of_nonneg_right b0)

/-- The held numbers of one mesh cell and one share that a passed test shows to be finite. -/
private structure Fins (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (P : Powers ι) (b : Float64Val)
    (i : ι) (share : ℝ) : Prop where
  tqf : (tq M D i).IsFin
  Af : ((row M D sq n P).A M D share i).IsFin
  aof : (Aom M D (row M D sq n P).o i).IsFin
  Bf : ((row M D sq n P).B M D share i).IsFin
  Df : (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i))).IsFin
  crUf : (M.mul_rn (cross M D P.c72 P.g2 P.slo2 P.inner i) (UPWARD M)).IsFin
  ff : (M.mul_rn (M.mul_rn (four M) ((row M D sq n P).A M D share i))
    (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i)))).IsFin
  crf : (cross M D P.c72 P.g2 P.slo2 P.inner i).IsFin
  basef : D.first i = false → (crossBase M D P.s2b i).IsFin

/-! ### One mesh cell -/

private lemma four_value (M : ArithModel) : (four M).IsFin ∧ (four M).val = 4 := by
  have h := lit_val M (x := 4) (by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) ten_pow_100_le_omegaMax)
  refine ⟨h.1, h.2.trans (rn_of_isFloat64 M ?_)⟩
  have := isFloat64_natCast (n := 4) (by norm_num)
  simpa using this

/-- The held numbers of one mesh cell against the exact ones at a point. `K1`, `K2` are `(k-1)²/(tQ)²`,
`(k-2)²/(tQ)²`. -/
private lemma held (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    {Pt : Type} {X : Exact Pt} {p : Pt}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (pb : PointBounds D X i p)
    (nm : 2 ≤ n * D.m) (memory : (n * D.m) ^ 2 < 2 ^ 53)
    (L0_pos : 0 < D.L0.val) (L0sq_fin : D.L0sq.IsFin) (eomle : float64Zero.le (D.eOm i))
    (L0sq_near : |D.L0sq.val - D.L0.val ^ 2| ≤ 8 * u * D.L0.val ^ 2)
    {share : ℝ} (hs : share ∈ shares) (fin : Fins M D sq n P b i share)
    (passed : holds M ((row M D sq n P).A M D share i) ((row M D sq n P).B M D share i) b (V M D P.sf2v i)
      (cross M D P.c72 P.g2 P.slo2 P.inner i)) :
    0 ≤ ((row M D sq n P).o i).val ∧ 0 ≤ ((row M D sq n P).ec i).val ∧
    0 ≤ ((row M D sq n P).k1 i).val ∧
    ((row M D sq n P).o i).val ≤ (1 + 40 * u) * (X.e p * ((((n * D.m : ℕ) : ℝ) - 1) ^ 2 / (X.t p * X.Q p) ^ 2
      * X.s p ^ 2 / D.L0.val ^ 2)) ∧
    ((row M D sq n P).ec i).val ≤ (1 + 40 * u) * (X.h p * ((((n * D.m : ℕ) : ℝ) - 2) ^ 2 / (X.t p * X.Q p) ^ 2
      * X.s p ^ 2 / D.L0.val ^ 2)) ∧
    ((row M D sq n P).k1 i).val
      ≤ (1 + 12 * u) * ((((n * D.m : ℕ) : ℝ) - 1) ^ 2 / (X.t p * X.Q p) ^ 2) := by
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0_pos 2
  have near8 := abs_le.1 L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have tQ : 0 < X.t p * X.Q p := mul_pos t0 Q0
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  -- finiteness, from the finiteness of `A`
  have Af := fin.Af
  unfold Row.A Aq at Af
  have x1f := (sub_rn_isFin_args M Af).1
  have wf := (sub_rn_isFin_args M x1f).1
  have rf := (sub_rn_isFin_args M wf).1
  have rf' := rf
  unfold row roomA at rf'
  have r3f := (add_rn_isFin_args M rf').1
  have ecf : ((row M D sq n P).ec i).IsFin := (add_rn_isFin_args M rf').2
  have r2f := (add_rn_isFin_args M r3f).1
  have r1f := (sub_rn_isFin_args M r2f).1
  have gf : ((row M D sq n P).gA i).IsFin := (sub_rn_isFin_args M r1f).2
  have aof : (Aom M D (row M D sq n P).o i).IsFin := fin.aof
  have aof' := aof
  unfold Aom at aof'
  have of' : ((row M D sq n P).o i).IsFin := (add_rn_isFin_args M (sub_rn_isFin_args M aof').1).2
  -- `tq`, `k1`, `k2`
  have o3f : (M.div_rn (M.mul_rn (M.mul_rn (D.eOm i) (kSq M (n * D.m) 1 P.tq1 i)) (P.slo i)) D.L0sq).IsFin := of'
  have o2f := div_rn_isFin_left M o3f
  have o1f := (mul_rn_isFin_args M o2f).1
  have slof := (mul_rn_isFin_args M o2f).2
  have k1f := (mul_rn_isFin_args M o1f).2
  have eomf := (mul_rn_isFin_args M o1f).1
  have e3f : (M.div_rn (M.mul_rn (M.mul_rn (npMax (D.eC i) float64Zero) (kSq M (n * D.m) 2 P.tq2 i)) (P.slo i))
      D.L0sq).IsFin := ecf
  have e2f := div_rn_isFin_left M e3f
  have e1f := (mul_rn_isFin_args M e2f).1
  have k2f := (mul_rn_isFin_args M e1f).2
  have ecmf := (mul_rn_isFin_args M e1f).1
  -- `tq ≥ (1-u) t Q`
  have k1f' := k1f
  unfold kSq at k1f'
  have litf := div_rn_isFin_left M k1f'
  have tqf : (tq M D i).IsFin := fin.tqf
  have tqf' := tqf
  unfold tq at tqf'
  have tUp0 : 0 ≤ (D.tUp i).val := t0.le.trans pb.t_up
  have tqlo : (1 - u) * (X.t p * X.Q p) ≤ (tq M D i).val := m_lo M kept.tq tqf' pb.t_up pb.Q_up t0.le Q0.le
  have tqpos : 0 < (tq M D i).val := lt_of_lt_of_le (mul_pos one_sub_u_pos tQ) tqlo
  -- the two quotients
  have quot : ∀ (j : ℕ) (tq2 : ι → Float64Val), j ≤ 2 →
      tq2 i ∈ Lib.rel (tq M D i).IsFin sqErr ((tq M D i).val ^ 2) →
      (kSq M (n * D.m) j tq2 i).IsFin →
      Monitor.small ((lit M (((n * D.m - j) ^ 2 : ℕ) : ℝ)).val / (tq2 i).val) (kSq M (n * D.m) j tq2 i) = false →
      0 ≤ (kSq M (n * D.m) j tq2 i).val ∧
      (kSq M (n * D.m) j tq2 i).val ≤ (1 + 12 * u) * ((((n * D.m : ℕ) : ℝ) - j) ^ 2 / (X.t p * X.Q p) ^ 2) := by
    intro j tq2 j2 mem f q
    have jk : j ≤ n * D.m := le_trans j2 nm
    have small : (n * D.m - j) ^ 2 ≤ 2 ^ 53 - 1 := by
      have h1 : (n * D.m - j) ^ 2 ≤ (n * D.m) ^ 2 := Nat.pow_le_pow_left (Nat.sub_le _ _) 2
      omega
    have N : ((((n * D.m - j) ^ 2 : ℕ)) : ℝ) = (((n * D.m : ℕ) : ℝ) - j) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_sub jk]
    have litv : (lit M (((n * D.m - j) ^ 2 : ℕ) : ℝ)).val = (((n * D.m - j) ^ 2 : ℕ) : ℝ) := by
      have hF : IsFloat64 ((((n * D.m - j) ^ 2 : ℕ)) : ℝ) := isFloat64_natCast small
      have h := lit_val M (x := (((n * D.m - j) ^ 2 : ℕ) : ℝ)) (by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : ((((n * D.m - j) ^ 2 : ℕ)) : ℝ) ≤ 2 ^ 53 := by
          exact_mod_cast (le_trans small (Nat.sub_le _ _))
        exact h1.trans (le_trans (by norm_num) ten_pow_100_le_omegaMax))
      exact h.2.trans (rn_of_isFloat64 M hF)
    have pw := rel_spec mem tqf kept.tq_range (sq_nonneg _)
    have low : (1 - sqErr) * ((1 - u) * (X.t p * X.Q p)) ^ 2 ≤ (tq2 i).val :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg o1 tQ.le) tqlo 2) P1).trans pw.2.1
    have lowpos : 0 < (1 - sqErr) * ((1 - u) * (X.t p * X.Q p)) ^ 2 := by
      refine mul_pos ?_ (pow_pos (mul_pos one_sub_u_pos tQ) 2)
      unfold sqErr u; norm_num
    have tq2pos : 0 < (tq2 i).val := lt_of_lt_of_le lowpos low
    have nn : (0 : ℝ) ≤ (lit M (((n * D.m - j) ^ 2 : ℕ) : ℝ)).val := by rw [litv]; exact Nat.cast_nonneg _
    have f' := f
    unfold kSq at f' q ⊢
    have up := d_hi M q f' pw.1 (x := (((n * D.m : ℕ) : ℝ) - j) ^ 2)
      (y := (1 - sqErr) * ((1 - u) * (X.t p * X.Q p)) ^ 2) (le_of_eq (litv.trans N)) low nn lowpos
    have pos : 0 ≤ (M.div_rn (lit M (((n * D.m - j) ^ 2 : ℕ) : ℝ)) (tq2 i)).val := by
      have h := d_lo M q f' pw.1 (x := (lit M (((n * D.m - j) ^ 2 : ℕ) : ℝ)).val) (y := (tq2 i).val) le_rfl le_rfl nn
        tq2pos
      exact (mul_nonneg o1 (div_nonneg nn tq2pos.le)).trans h
    refine ⟨pos, up.trans ?_⟩
    have e : (1 + u) * ((((n * D.m : ℕ) : ℝ) - j) ^ 2 / ((1 - sqErr) * ((1 - u) * (X.t p * X.Q p)) ^ 2))
        = ((1 + u) / ((1 - sqErr) * (1 - u) ^ 2)) * ((((n * D.m : ℕ) : ℝ) - j) ^ 2 / (X.t p * X.Q p) ^ 2) := by
      have h1 : (1 - sqErr) ≠ 0 := by unfold sqErr u; norm_num
      have h2 : (1 - u) ≠ 0 := one_sub_u_pos.ne'
      have h3 : X.t p ≠ 0 := t0.ne'
      have h4 : X.Q p ≠ 0 := Q0.ne'
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [div_le_iff₀ (mul_pos (by unfold sqErr u; norm_num) (pow_pos one_sub_u_pos 2))]
    unfold sqErr u; norm_num
  have K1 := quot 1 P.tq1 (by norm_num) (good.tq1 i) k1f kept.k1
  have K2 := quot 2 P.tq2 le_rfl (good.tq2 i) k2f kept.k2
  rw [Nat.cast_one] at K1
  rw [Nat.cast_two] at K2
  -- the square of `s_lo`
  have sloP := rel_spec (good.slo i) d.sLo_fin kept.sLo_range (sq_nonneg _)
  have slo0 : 0 ≤ (P.slo i).val := (mul_nonneg P1 (sq_nonneg _)).trans sloP.2.1
  have slohi : (P.slo i).val ≤ (1 + sqErr) * ((1 + u) * X.s p) ^ 2 :=
    sloP.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.sLo_nonneg pb.s_lo 2) (by linarith))
  -- `omega_term` and `e_c_term`: a common bound
  have term : ∀ (c k : Float64Val) (C K : ℝ), c.val ≤ C → 0 ≤ c.val → 0 ≤ k.val → k.val ≤ (1 + 12 * u) * K → 0 ≤ K →
      (M.div_rn (M.mul_rn (M.mul_rn c k) (P.slo i)) D.L0sq).IsFin →
      Monitor.small (c.val * k.val) (M.mul_rn c k) = false →
      Monitor.small ((M.mul_rn c k).val * (P.slo i).val) (M.mul_rn (M.mul_rn c k) (P.slo i)) = false →
      Monitor.small ((M.mul_rn (M.mul_rn c k) (P.slo i)).val / D.L0sq.val)
        (M.div_rn (M.mul_rn (M.mul_rn c k) (P.slo i)) D.L0sq) = false →
      0 ≤ (M.div_rn (M.mul_rn (M.mul_rn c k) (P.slo i)) D.L0sq).val ∧
      (M.div_rn (M.mul_rn (M.mul_rn c k) (P.slo i)) D.L0sq).val
        ≤ (1 + 40 * u) * (C * (K * X.s p ^ 2 / D.L0.val ^ 2)) := by
    intro c k C K cC c0 k0 kK K0 f q1 q2 q3
    have f2 := div_rn_isFin_left M f
    have f1 := (mul_rn_isFin_args M f2).1
    have C0 : 0 ≤ C := c0.trans cC
    have v1 := m_hi M q1 f1 (x := C) (y := (1 + 12 * u) * K) cC kK c0 k0
    have p1 : 0 ≤ (M.mul_rn c k).val := val_mul_nonneg M f1 c0 k0
    have v2 := m_hi M q2 f2 (x := (1 + u) * (C * ((1 + 12 * u) * K))) (y := (1 + sqErr) * ((1 + u) * X.s p) ^ 2)
      v1 slohi p1 slo0
    have p2 : 0 ≤ (M.mul_rn (M.mul_rn c k) (P.slo i)).val := val_mul_nonneg M f2 p1 slo0
    have v3 := d_hi M q3 f L0sq_fin (y := (1 - 8 * u) * D.L0.val ^ 2) v2 sqlo p2 (mul_pos h8 L2)
    have p3 : 0 ≤ (M.div_rn (M.mul_rn (M.mul_rn c k) (P.slo i)) D.L0sq).val := by
      have h := d_lo M q3 f L0sq_fin (x := (M.mul_rn (M.mul_rn c k) (P.slo i)).val) (y := D.L0sq.val) le_rfl le_rfl p2
        sqpos
      exact (mul_nonneg o1 (div_nonneg p2 sqpos.le)).trans h
    refine ⟨p3, v3.trans ?_⟩
    have e : (1 + u) * ((1 + u) * ((1 + u) * (C * ((1 + 12 * u) * K)) * ((1 + sqErr) * ((1 + u) * X.s p) ^ 2))
          / ((1 - 8 * u) * D.L0.val ^ 2))
        = ((1 + u) ^ 5 * (1 + 12 * u) * (1 + sqErr) / (1 - 8 * u)) * (C * (K * X.s p ^ 2 / D.L0.val ^ 2)) := by
      have h1 : (1 - 8 * u) ≠ 0 := h8.ne'
      have h2 : D.L0.val ≠ 0 := L0_pos.ne'
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_
      (mul_nonneg C0 (div_nonneg (mul_nonneg K0 (sq_nonneg _)) L2.le))
    rw [div_le_iff₀ h8]
    unfold sqErr u; norm_num
  have eom0 : 0 ≤ (D.eOm i).val := by
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin eomf
    rw [ev] at eomle ⊢
    exact eomle
  have To := term (D.eOm i) (kSq M (n * D.m) 1 P.tq1 i) (X.e p)
    ((((n * D.m : ℕ) : ℝ) - 1) ^ 2 / (X.t p * X.Q p) ^ 2) pb.e_le eom0 K1.1 K1.2
    (div_nonneg (sq_nonneg _) (sq_nonneg _)) o3f kept.o1 kept.o2 kept.o3
  have ecv : 0 ≤ (npMax (D.eC i) float64Zero).val ∧ (npMax (D.eC i) float64Zero).val ≤ X.h p := by
    have h1 := pb.h_le
    have h2 := pb.h_nonneg
    unfold npMax at ecmf ⊢
    split_ifs at ecmf ⊢ with c1 c2
    · exact ⟨le_rfl, h2⟩
    · exact ⟨by rw [val_float64Zero], by rw [val_float64Zero]; exact h2⟩
    · refine ⟨?_, h1⟩
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin ecmf
      rw [ev] at c2 ⊢
      exact not_lt.1 c2
  have Te := term (npMax (D.eC i) float64Zero) (kSq M (n * D.m) 2 P.tq2 i) (X.h p)
    ((((n * D.m : ℕ) : ℝ) - 2) ^ 2 / (X.t p * X.Q p) ^ 2) ecv.2 ecv.1 K2.1 K2.2
    (div_nonneg (sq_nonneg _) (sq_nonneg _)) e3f kept.ec1 kept.ec2 kept.ec3
  exact ⟨To.1, Te.1, K1.1, To.2, Te.2, K1.2⟩

/-- For every certificate cell that contains the point: its `ell` and its three numbers `c^h` against the arrays. -/
structure CellNumbers {Pt : Type} (D : Data ι) (X : Exact Pt) (i : ι) (p : Pt) (ell c0 c1 c2 : ℝ) : Prop where
  ell_pos : 0 < ell
  ell_lo : (D.ellLo i).val ≤ ell * X.s p
  ell_hi : ell * X.s p ≤ (D.ellHi i).val
  c0_nonneg : 0 ≤ c0
  c0_le : c0 ≤ (D.ch0 i).val
  c1_nonneg : 0 ≤ c1
  c1_le : c1 ≤ (D.ch1 i).val
  c2_nonneg : 0 ≤ c2
  c2_le : c2 ≤ (D.ch2 i).val

/-- The constants: `sq` is the double `SQRT_7_2`. -/
structure Constants (D : Data ι) (sq : Float64Val) : Prop where
  sq_fin : sq.IsFin
  sq_nonneg : 0 ≤ sq.val
  sq_near : 7 / 2 * (1 - 16 * u) ≤ sq.val ^ 2
  L0_fin : D.L0.IsFin
  L0_pos : 0 < D.L0.val
  L0sq_fin : D.L0sq.IsFin
  L0sq_near : |D.L0sq.val - D.L0.val ^ 2| ≤ 8 * u * D.L0.val ^ 2
  H_nonneg : 0 ≤ D.H.val
  omega_nonneg : 0 ≤ D.omega1.val
  -- `1.5 * H + L0` is a sum of Python numbers: the monitor does not see it overflow
  H_le : D.H.IsFin ∧ D.H.val ≤ 2 ^ (300 : ℤ)
  L0_le : D.L0.val ≤ 2 ^ (300 : ℤ)

/-- The denominator of line 94 and the value `farS` are finite. -/
private lemma farS_finite (M : ArithModel) {D : Data ι} {sq : Float64Val} (C : Constants D sq) :
    (M.add_rn (M.mul_rn (lit M (3 / 2)) D.H) D.L0).IsFin ∧ (farS M D).IsFin := by
  have c32 := lit_val M (x := 3 / 2) (by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (by norm_num) ten_pow_100_le_omegaMax)
  have c0 : 0 ≤ (lit M (3 / 2)).val := by rw [c32.2]; exact rn_nonneg M (by norm_num)
  have c2 : (lit M (3 / 2)).val ≤ 2 := by
    rw [c32.2]
    have h2 : IsFloat64Unbounded (2 : ℝ) := by
      have h := isFloat64Unbounded_zpow (e := 1) (by norm_num)
      rwa [zpow_one] at h
    exact rn_le_of_le M h2 (by norm_num)
  have H0 := C.H_nonneg
  have L0n := C.L0_pos.le
  have p1 : (lit M (3 / 2)).val * D.H.val ≤ 2 ^ (301 : ℤ) := by
    have h := mul_le_mul c2 C.H_le.2 H0 (by norm_num : (0 : ℝ) ≤ 2)
    refine h.trans (le_of_eq ?_)
    rw [show (301 : ℤ) = 300 + 1 from rfl, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_comm]
  have r1 : M.rn ((lit M (3 / 2)).val * D.H.val) ≤ 2 ^ (301 : ℤ) :=
    rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) p1
  have r0 : 0 ≤ M.rn ((lit M (3 / 2)).val * D.H.val) := rn_nonneg M (mul_nonneg c0 H0)
  have mf : (M.mul_rn (lit M (3 / 2)) D.H).IsFin := by
    rw [mul_rn_finite M c32.1 C.H_le.1, roundRNVal_isFin_iff, abs_of_nonneg r0]
    exact r1.trans (two_zpow_le_omegaMax (by norm_num))
  have mv : (M.mul_rn (lit M (3 / 2)) D.H).val = M.rn ((lit M (3 / 2)).val * D.H.val) := mul_rn_val M mf
  set m := M.mul_rn (lit M (3 / 2)) D.H
  have m0 : 0 ≤ m.val := mv ▸ r0
  have m1 : m.val ≤ 2 ^ (301 : ℤ) := mv ▸ r1
  have s1 : m.val + D.L0.val ≤ 2 ^ (302 : ℤ) := by
    have h := add_le_add m1 C.L0_le
    have e : (2 : ℝ) ^ (302 : ℤ) = 2 ^ (301 : ℤ) + 2 ^ (301 : ℤ) := by
      rw [show (302 : ℤ) = 301 + 1 from rfl, zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0), mul_two]
    rw [e]
    exact h.trans (add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have s0 : 0 ≤ M.rn (m.val + D.L0.val) := rn_nonneg M (add_nonneg m0 L0n)
  have df : (M.add_rn m D.L0).IsFin := by
    rw [add_rn_finite M mf C.L0_fin, roundRNVal_isFin_iff, abs_of_nonneg s0]
    exact (rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) s1).trans (two_zpow_le_omegaMax (by norm_num))
  have dge : D.L0.val ≤ (M.add_rn m D.L0).val := by
    rw [add_rn_val M df]
    exact le_rn_of_le M (isFloat64Unbounded_val C.L0_fin) (le_add_of_nonneg_left m0)
  have dpos : 0 < (M.add_rn m D.L0).val := lt_of_lt_of_le C.L0_pos dge
  refine ⟨df, ?_⟩
  have q0 : 0 ≤ D.L0.val / (M.add_rn m D.L0).val := div_nonneg L0n dpos.le
  have q1 : D.L0.val / (M.add_rn m D.L0).val ≤ 1 := (div_le_one dpos).2 dge
  change (M.div_rn D.L0 (M.add_rn m D.L0)).IsFin
  rw [div_rn_finite M C.L0_fin df dpos.ne', roundRNVal_isFin_iff]
  refine abs_rn_le_omegaMax M ?_
  rw [abs_of_nonneg q0]
  exact q1.trans one_le_omegaMax

private lemma sqrt_sq_le {sq : ℝ} (h0 : 0 ≤ sq) (h : 7 / 2 * (1 - 16 * u) ≤ sq ^ 2) :
    Real.sqrt (7 / 2) ≤ (1 + 9 * u) * sq := by
  have u0 := u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) h0, ?_⟩
  have k : 1 ≤ (1 + 9 * u) ^ 2 * (1 - 16 * u) := by unfold u; norm_num
  have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (1 + 9 * u))
  rw [mul_pow]
  nlinarith [h1, k]

/-- The gradient term of the class `l`, line 109, is large enough. -/
private lemma gradA_bound (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p) {ell c0 c1 c2 : ℝ}
    (cn : CellNumbers D X i p ell c0 c1 c2) (gf : (gA M D sq P.s2a i).IsFin) :
    0 ≤ (gA M D sq P.s2a i).val ∧
      Real.sqrt (7 / 2) / 2 * X.gp p * ell ≤ (1 + 40 * u) * (gA M D sq P.s2a i).val := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  -- `gradient_term_A`
  have halfv := half_value M
  have gf' := gf
  unfold gA at gf'
  have g1f := (mul_rn_isFin_args M gf').1
  have ellHif := (mul_rn_isFin_args M gf').2
  have hkf := (mul_rn_isFin_args M g1f).1
  have gbf := (mul_rn_isFin_args M g1f).2
  have hkf' := hkf
  unfold hk at hkf'
  have hklo : (1 - u) * (1 / 2 * sq.val) ≤ (hk M sq).val :=
    m_lo M kept.hk hkf' (le_of_eq halfv.2.symm) le_rfl (by norm_num) C.sq_nonneg
  have hk0 : 0 ≤ (hk M sq).val := le_trans (mul_nonneg o1 (mul_nonneg (by norm_num) C.sq_nonneg)) hklo
  have sUp0 : 0 < (D.sUp i).val := by
    have h := pos_of_mul_pos_right (lt_of_lt_of_le s0 (le_of_one_sub_u_mul_le s0.le pb.s_up))
      (by nlinarith only [u_nonneg, sq_nonneg u] : (0 : ℝ) ≤ 1 + u + 2 * u ^ 2)
    exact h
  have ellhi0 := d.ellHi_nonneg
  have sinv : X.gp p * ell ≤ X.gp p * ((D.ellHi i).val / X.s p) := by
    refine mul_le_mul_of_nonneg_left ?_ pb.gp_nonneg
    rw [le_div_iff₀ s0]; exact cn.ell_hi
  have grad : ∃ G : ℝ, 0 ≤ G ∧ G ≤ (gradBound M D P.s2a i).val ∧ X.gp p * ell ≤ (1 + 25 * u) * (G * (D.ellHi i).val) := by
    by_cases hf : D.first i = true
    · have gbf' := gbf
      unfold gradBound at gbf' ⊢
      rw [if_pos hf] at gbf' ⊢
      have sOf : (sOne D i).IsFin := by unfold sOne; rw [if_pos hf]; exact d.sLo_fin
      have sOv : (sOne D i).val = (D.sLo i).val := by unfold sOne; rw [if_pos hf]
      have sL := d.sLo_first hf
      have lo := d_lo M (kept.grad1 hf) gbf' sOf (x := (D.gradFirst i).val) (y := (D.sLo i).val) le_rfl (le_of_eq sOv)
        d.gradFirst_nonneg (by rw [sOv]; exact sL)
      have q0 : 0 ≤ (D.gradFirst i).val / (D.sLo i).val := div_nonneg d.gradFirst_nonneg sL.le
      refine ⟨(1 - u) * ((D.gradFirst i).val / (D.sLo i).val), mul_nonneg o1 q0, lo, ?_⟩
      have inv : 1 / X.s p ≤ (1 + u) / (D.sLo i).val := by
        rw [div_le_div_iff₀ s0 sL, one_mul]; exact pb.s_lo
      have h1 : X.gp p * ((D.ellHi i).val / X.s p)
          ≤ (D.gradFirst i).val * ((D.ellHi i).val * ((1 + u) / (D.sLo i).val)) := by
        refine mul_le_mul (pb.first_ring hf).1 ?_ (div_nonneg ellhi0 s0.le) d.gradFirst_nonneg
        have e : (D.ellHi i).val / X.s p = (D.ellHi i).val * (1 / X.s p) := by ring
        rw [e]; exact mul_le_mul_of_nonneg_left inv ellhi0
      have e : (D.gradFirst i).val * ((D.ellHi i).val * ((1 + u) / (D.sLo i).val))
          = (1 + u) * (((D.gradFirst i).val / (D.sLo i).val) * (D.ellHi i).val) := by ring
      have e2 : (1 + 25 * u) * ((1 - u) * ((D.gradFirst i).val / (D.sLo i).val) * (D.ellHi i).val)
          = ((1 + 25 * u) * (1 - u)) * (((D.gradFirst i).val / (D.sLo i).val) * (D.ellHi i).val) := by ring
      rw [e2]
      refine sinv.trans (h1.trans (e.le.trans ?_))
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg q0 ellhi0)
      unfold u; norm_num
    · have hf' : D.first i = false := by simpa using hf
      have gbf' := gbf
      unfold gradBound at gbf' ⊢
      rw [if_neg hf] at gbf' ⊢
      have a2 := div_rn_isFin_left M gbf'
      have a1 := (mul_rn_isFin_args M a2).1
      have invf := (mul_rn_isFin_args M a2).2
      have s2P := rel_spec (good.s2a i) d.sUp_fin kept.sUp_range (sq_nonneg _)
      have s2n : 0 ≤ (P.s2a i).val := (mul_nonneg P1 (sq_nonneg _)).trans s2P.2.1
      have P0 := d.gradSup_nonneg
      have i0 := d.invT_nonneg
      have v1 := m_lo M (kept.grad2 hf') a1 (x := (1 - sqErr) * (D.sUp i).val ^ 2) (y := (D.gradSup i).val) s2P.2.1
        le_rfl (mul_nonneg P1 (sq_nonneg _)) P0
      have v1n : 0 ≤ (1 - u) * ((1 - sqErr) * (D.sUp i).val ^ 2 * (D.gradSup i).val) :=
        mul_nonneg o1 (mul_nonneg (mul_nonneg P1 (sq_nonneg _)) P0)
      have v2 := m_lo M (kept.grad3 hf') a2 (y := (D.invT i).val) v1 le_rfl v1n i0
      have v2n := mul_nonneg o1 (mul_nonneg v1n i0)
      have v3 := d_lo M (kept.grad4 hf') gbf' C.L0sq_fin (y := (1 + 8 * u) * D.L0.val ^ 2) v2 sqhi v2n sqpos
      set Z := (D.sUp i).val ^ 2 * (D.gradSup i).val * (D.invT i).val / D.L0.val ^ 2 with hZ
      have Z0 : 0 ≤ Z := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) P0) i0) L2.le
      have eG : (1 - u) * ((1 - u) * ((1 - u) * ((1 - sqErr) * (D.sUp i).val ^ 2 * (D.gradSup i).val)
            * (D.invT i).val) / ((1 + 8 * u) * D.L0.val ^ 2))
          = ((1 - u) ^ 3 * (1 - sqErr) / (1 + 8 * u)) * Z := by
        have h1 : (1 + 8 * u) ≠ 0 := by positivity
        have h2 : D.L0.val ≠ 0 := L0p.ne'
        rw [hZ]; field_simp
      rw [eG] at v3
      have k0 : 0 ≤ (1 - u) ^ 3 * (1 - sqErr) / (1 + 8 * u) :=
        div_nonneg (mul_nonneg (pow_nonneg o1 3) P1) (by positivity)
      refine ⟨_, mul_nonneg k0 Z0, v3, ?_⟩
      have h1 : X.gp p * ((D.ellHi i).val / X.s p)
          ≤ (X.s p ^ 3 * (D.gradSup i).val / (D.L0.val ^ 2 * X.t p)) * ((D.ellHi i).val / X.s p) :=
        mul_le_mul_of_nonneg_right (pb.off_ring hf').1 (div_nonneg ellhi0 s0.le)
      have e1 : (X.s p ^ 3 * (D.gradSup i).val / (D.L0.val ^ 2 * X.t p)) * ((D.ellHi i).val / X.s p)
          = X.s p ^ 2 * (1 / X.t p) * ((D.gradSup i).val * (D.ellHi i).val / D.L0.val ^ 2) := by
        have h2 : D.L0.val ≠ 0 := L0p.ne'
        have h3 : X.t p ≠ 0 := t0.ne'
        have h4 : X.s p ≠ 0 := s0.ne'
        field_simp
      have h2 : X.s p ^ 2 * (1 / X.t p) ≤ ((1 + u + 2 * u ^ 2) * (D.sUp i).val) ^ 2 * ((1 + u + 2 * u ^ 2) * (D.invT i).val) :=
        mul_le_mul (pow_le_pow_left₀ s0.le (le_of_one_sub_u_mul_le s0.le pb.s_up) 2)
          (le_of_one_sub_u_mul_le (div_nonneg zero_le_one t0.le) (pb.inv_t hf'))
          (div_nonneg zero_le_one t0.le) (sq_nonneg _)
      have c0' : 0 ≤ (D.gradSup i).val * (D.ellHi i).val / D.L0.val ^ 2 := div_nonneg (mul_nonneg P0 ellhi0) L2.le
      have h3 := mul_le_mul_of_nonneg_right h2 c0'
      have e3 : ((1 + u + 2 * u ^ 2) * (D.sUp i).val) ^ 2 * ((1 + u + 2 * u ^ 2) * (D.invT i).val)
            * ((D.gradSup i).val * (D.ellHi i).val / D.L0.val ^ 2) = (1 + u + 2 * u ^ 2) ^ 3 * (Z * (D.ellHi i).val) := by
        rw [hZ]; ring
      have e4 : (1 + 25 * u) * ((1 - u) ^ 3 * (1 - sqErr) / (1 + 8 * u) * Z * (D.ellHi i).val)
          = ((1 + 25 * u) * ((1 - u) ^ 3 * (1 - sqErr) / (1 + 8 * u))) * (Z * (D.ellHi i).val) := by ring
      rw [e4]
      refine sinv.trans (h1.trans (e1.le.trans (h3.trans (e3.le.trans ?_))))
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg Z0 ellhi0)
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      unfold sqErr u; norm_num
  obtain ⟨G, G0, Gle, Gge⟩ := grad
  have gA1 := m_lo M kept.gA1 g1f hklo Gle (mul_nonneg o1 (mul_nonneg (by norm_num) C.sq_nonneg)) G0
  have gA1n : 0 ≤ (1 - u) * ((1 - u) * (1 / 2 * sq.val) * G) :=
    mul_nonneg o1 (mul_nonneg (mul_nonneg o1 (mul_nonneg (by norm_num) C.sq_nonneg)) G0)
  have gA2 := m_lo M kept.gA2 gf' (y := (D.ellHi i).val) gA1 le_rfl gA1n ellhi0
  have gA0 : 0 ≤ (gA M D sq P.s2a i).val := le_trans (mul_nonneg o1 (mul_nonneg gA1n ellhi0)) gA2
  have sqrt9 := sqrt_sq_le C.sq_nonneg C.sq_near
  have gAge : Real.sqrt (7 / 2) / 2 * X.gp p * ell ≤ (1 + 40 * u) * (gA M D sq P.s2a i).val := by
    have gpl : 0 ≤ X.gp p * ell := mul_nonneg pb.gp_nonneg cn.ell_pos.le
    have h1 : Real.sqrt (7 / 2) / 2 * (X.gp p * ell)
        ≤ (1 + 9 * u) * sq.val / 2 * ((1 + 25 * u) * (G * (D.ellHi i).val)) :=
      mul_le_mul (by linarith) Gge gpl (div_nonneg (mul_nonneg (by linarith) C.sq_nonneg) zero_le_two)
    have W0 : 0 ≤ sq.val * G * (D.ellHi i).val := mul_nonneg (mul_nonneg C.sq_nonneg G0) ellhi0
    have k : (1 + 9 * u) * (1 + 25 * u) ≤ (1 + 40 * u) * (1 - u) ^ 3 := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right k W0
    have h3 := mul_le_mul_of_nonneg_left gA2 (by linarith : (0 : ℝ) ≤ 1 + 40 * u)
    have e1 : (1 + 9 * u) * sq.val / 2 * ((1 + 25 * u) * (G * (D.ellHi i).val))
        = (1 + 9 * u) * (1 + 25 * u) * (sq.val * G * (D.ellHi i).val) / 2 := by ring
    have e3 : (1 - u) * ((1 - u) * ((1 - u) * (1 / 2 * sq.val) * G) * (D.ellHi i).val)
        = (1 - u) ^ 3 * (sq.val * G * (D.ellHi i).val) / 2 := by ring
    rw [e3] at h3
    rw [e1] at h1
    have h3' : (1 + 40 * u) * ((1 - u) ^ 3 * (sq.val * G * (D.ellHi i).val) / 2)
        ≤ (1 + 40 * u) * (gA M D sq P.s2a i).val := h3
    rw [mul_assoc (Real.sqrt (7 / 2) / 2)]
    linarith
  exact ⟨gA0, gAge⟩

/-- The gradient term of line 110 is large enough. -/
private lemma gradB_bound (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p) {ell c0 c1 c2 : ℝ}
    (cn : CellNumbers D X i p ell c0 c1 c2) (gBf : (gB M D sq i).IsFin) :
    0 ≤ (gB M D sq i).val ∧
      (D.L0.val / X.s p) ^ 2 * (Real.sqrt (7 / 2) / 2 * X.gp p / ell) ≤ (1 + 40 * u) * (gB M D sq i).val := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  have half := half_value M
  have sUp0 : 0 < (D.sUp i).val :=
    pos_of_mul_pos_right (lt_of_lt_of_le s0 (le_of_one_sub_u_mul_le s0.le pb.s_up))
      (by nlinarith only [u_nonneg, sq_nonneg u] : (0 : ℝ) ≤ 1 + u + 2 * u ^ 2)
  have g1f := (mul_rn_isFin_args M (div_rn_isFin_left M (show (M.div_rn (M.mul_rn (M.mul_rn (hk M sq) (D.sUp i))
    (D.sgb i)) (D.ellLo i)).IsFin from gBf))).1
  have hkf := (mul_rn_isFin_args M g1f).1
  have hkf' := hkf
  unfold hk at hkf'
  have hklo : (1 - u) * (1 / 2 * sq.val) ≤ (hk M sq).val :=
    m_lo M kept.hk hkf' (le_of_eq half.2.symm) le_rfl (by norm_num) C.sq_nonneg
  have sqrt9 := sqrt_sq_le C.sq_nonneg C.sq_near
  -- `gradient_term_B` and `far_charge`
  have gBf' := gBf
  unfold gB at gBf'
  have b2f := div_rn_isFin_left M gBf'
  have b1f := (mul_rn_isFin_args M b2f).1
  have ell0 := d.ellLo_pos
  have sgb0 := d.sgb_nonneg
  have sgbf : (D.sgb i).IsFin := (mul_rn_isFin_args M b2f).2
  have hksn : 0 ≤ (1 - u) * (1 / 2 * sq.val) := mul_nonneg o1 (mul_nonneg (by norm_num) C.sq_nonneg)
  have w1 := m_lo M kept.gB1 b1f hklo (le_refl (D.sUp i).val) hksn sUp0.le
  have w1n := mul_nonneg o1 (mul_nonneg hksn sUp0.le)
  have w2 := m_lo M kept.gB2 b2f (y := (D.sgb i).val) w1 le_rfl w1n sgb0
  have w2n := mul_nonneg o1 (mul_nonneg w1n sgb0)
  have w3 := d_lo M kept.gB3 gBf' d.ellLo_fin (y := (D.ellLo i).val) w2 le_rfl w2n ell0
  have gB0 : 0 ≤ (gB M D sq i).val := le_trans (mul_nonneg o1 (div_nonneg w2n ell0.le)) w3
  set scale := (D.L0.val / X.s p) ^ 2 with hscale
  have scale0 : 0 ≤ scale := sq_nonneg _
  have gBge : scale * (Real.sqrt (7 / 2) / 2 * X.gp p / ell) ≤ (1 + 40 * u) * (gB M D sq i).val := by
    set Z := sq.val * (D.sUp i).val * (D.sgb i).val / (D.ellLo i).val with hZ
    have Z0 : 0 ≤ Z := div_nonneg (mul_nonneg (mul_nonneg C.sq_nonneg sUp0.le) sgb0) ell0.le
    have eZ : (1 - u) * ((1 - u) * ((1 - u) * ((1 - u) * (1 / 2 * sq.val) * (D.sUp i).val) * (D.sgb i).val)
        / (D.ellLo i).val) = (1 - u) ^ 4 / 2 * Z := by rw [hZ]; ring
    rw [eZ] at w3
    have inv : 1 / ell ≤ (1 + u + 2 * u ^ 2) * (D.sUp i).val / (D.ellLo i).val := by
      rw [div_le_div_iff₀ cn.ell_pos ell0, one_mul]
      refine cn.ell_lo.trans ?_
      have h := mul_le_mul_of_nonneg_left (le_of_one_sub_u_mul_le s0.le pb.s_up) cn.ell_pos.le
      nlinarith [h]
    have sg : 0 ≤ scale * X.gp p := mul_nonneg scale0 pb.gp_nonneg
    have F : Real.sqrt (7 / 2) / 2 ≤ (1 + 9 * u) * sq.val / 2 := by linarith
    have h1 : Real.sqrt (7 / 2) / 2 * ((scale * X.gp p) * (1 / ell))
        ≤ (1 + 9 * u) * sq.val / 2 * (((1 + 21 * u) * (D.sgb i).val) * ((1 + u + 2 * u ^ 2) * (D.sUp i).val / (D.ellLo i).val)) := by
      refine mul_le_mul F ?_ (mul_nonneg sg (div_nonneg zero_le_one cn.ell_pos.le))
        (div_nonneg (mul_nonneg (by linarith) C.sq_nonneg) zero_le_two)
      exact mul_le_mul (pb.scaled sgbf) inv (div_nonneg zero_le_one cn.ell_pos.le) (mul_nonneg (by linarith) sgb0)
    have e1 : scale * (Real.sqrt (7 / 2) / 2 * X.gp p / ell)
        = Real.sqrt (7 / 2) / 2 * ((scale * X.gp p) * (1 / ell)) := by ring
    have e2 : (1 + 9 * u) * sq.val / 2 * (((1 + 21 * u) * (D.sgb i).val) * ((1 + u + 2 * u ^ 2) * (D.sUp i).val / (D.ellLo i).val))
        = ((1 + 9 * u) * (1 + 21 * u) * (1 + u + 2 * u ^ 2) / 2) * Z := by rw [hZ]; ring
    have k : (1 + 9 * u) * (1 + 21 * u) * (1 + u + 2 * u ^ 2) / 2 ≤ (1 + 40 * u) * ((1 - u) ^ 4 / 2) := by unfold u; norm_num
    have h2 := mul_le_mul_of_nonneg_right k Z0
    have h3 := mul_le_mul_of_nonneg_left w3 (by linarith : (0 : ℝ) ≤ 1 + 40 * u)
    rw [e1]
    refine h1.trans (e2.le.trans (h2.trans (le_trans (le_of_eq (by ring)) h3)))
  exact ⟨gB0, gBge⟩

/-- `s_floor`, line 94, is finite, positive and not far above `s` at the points of the square. -/
private lemma floor_bound (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p) :
    (sf M D i).IsFin ∧ 0 < (sf M D i).val ∧ (sf M D i).val ≤ (1 + 5 * u) * X.s p := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  -- `s_floor`
  obtain ⟨denf, farSf⟩ := farS_finite M C
  have hm : (M.mul_rn (lit M (3 / 2)) D.H).IsFin := (add_rn_isFin_args M denf).1
  have c32 : (1 - u) * (3 / 2) ≤ (lit M (3 / 2)).val := by
    have h := lit_val M (x := 3 / 2) (by
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) ten_pow_100_le_omegaMax)
    rw [h.2]
    refine rn_ge_of_normal M ?_
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact h2.trans (by norm_num)
  have L0n := L0p.le
  have H0 := C.H_nonneg
  have c32n : (0 : ℝ) ≤ (1 - u) * (3 / 2) := mul_nonneg o1 (by norm_num)
  have mlo := m_lo M kept.far1 hm (x := (1 - u) * (3 / 2)) (y := D.H.val) c32 le_rfl c32n H0
  have mn : 0 ≤ (1 - u) * ((1 - u) * (3 / 2) * D.H.val) := mul_nonneg o1 (mul_nonneg c32n H0)
  have dlo := a_lo M denf (x := (1 - u) * ((1 - u) * (3 / 2) * D.H.val)) (y := D.L0.val) mlo le_rfl mn L0n
  set den := M.add_rn (M.mul_rn (lit M (3 / 2)) D.H) D.L0 with hden
  have W0 : 0 < 3 / 2 * D.H.val + D.L0.val := by linarith
  have dlo' : (1 - u) ^ 3 * (3 / 2 * D.H.val + D.L0.val) ≤ den.val := by
    refine le_trans ?_ dlo
    have h : (1 - u) ^ 2 * (3 / 2 * D.H.val + D.L0.val) ≤ (1 - u) * ((1 - u) * (3 / 2) * D.H.val) + D.L0.val := by
      have e : (1 - u) ^ 2 * (3 / 2 * D.H.val + D.L0.val)
          = (1 - u) * ((1 - u) * (3 / 2) * D.H.val) + (1 - u) ^ 2 * D.L0.val := by ring
      have h2 : (1 - u) ^ 2 ≤ 1 := pow_le_one₀ o1 one_sub_u_le_one
      have h3 := mul_le_mul_of_nonneg_right h2 L0n
      rw [e]; linarith
    have h' := mul_le_mul_of_nonneg_left h o1
    refine le_trans (le_of_eq (by ring)) h'
  have W2 : 0 < (1 - u) ^ 3 * (3 / 2 * D.H.val + D.L0.val) := mul_pos (pow_pos o1p 3) W0
  have denpos : 0 < den.val := lt_of_lt_of_le W2 dlo'
  have farS' := farSf
  unfold farS at farS'
  rw [← hden] at farS'
  have fq : Monitor.small (D.L0.val / den.val) (M.div_rn D.L0 den) = false := by
    have h := kept.far2
    unfold farS at h
    exact h
  have fhi := d_hi M fq farS' denf (x := D.L0.val) (y := (1 - u) ^ 3 * (3 / 2 * D.H.val + D.L0.val)) le_rfl
    dlo' L0n W2
  have flo := d_lo M fq farS' denf (x := D.L0.val) (y := den.val) le_rfl le_rfl L0n denpos
  have farv : (M.div_rn D.L0 den).val = (farS M D).val := by rw [hden]; rfl
  rw [farv] at fhi flo
  have farSpos : 0 < (farS M D).val := lt_of_lt_of_le (mul_pos o1p (div_pos L0p denpos)) flo
  have farSle : (farS M D).val ≤ (1 + 5 * u) * X.s p := by
    have e : (1 + u) * (D.L0.val / ((1 - u) ^ 3 * (3 / 2 * D.H.val + D.L0.val)))
        = ((1 + u) / (1 - u) ^ 3) * (D.L0.val / (3 / 2 * D.H.val + D.L0.val)) := by
      have h1 : (1 - u) ≠ 0 := o1p.ne'
      have h2 : (3 / 2 * D.H.val + D.L0.val) ≠ 0 := W0.ne'
      field_simp
    rw [e] at fhi
    refine fhi.trans (mul_le_mul ?_ pb.square (div_nonneg L0n W0.le) (by linarith))
    rw [div_le_iff₀ (pow_pos o1p 3)]
    unfold u; norm_num
  have sfq : (sf M D i).IsFin ∧ 0 < (sf M D i).val ∧ (sf M D i).val ≤ (1 + 5 * u) * X.s p := by
    have sle : (D.sLo i).val ≤ (1 + 5 * u) * X.s p :=
      pb.s_lo.trans (mul_le_mul_of_nonneg_right (by linarith) s0.le)
    obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin d.sLo_fin
    obtain ⟨c, hc, ec'⟩ := exists_finite_of_isFin farSf
    unfold sf npMax
    rw [ea, ec']
    rw [ea] at sle
    rw [ec'] at farSpos farSle
    rw [if_neg (by rintro (h | h) <;> cases h)]
    by_cases hac : a < c
    · rw [if_pos (show (Float64Val.finite a ha).lt (.finite c hc) from hac)]
      exact ⟨trivial, farSpos, farSle⟩
    · rw [if_neg (show ¬ (Float64Val.finite a ha).lt (.finite c hc) from hac)]
      exact ⟨trivial, lt_of_lt_of_le farSpos (not_lt.1 hac), sle⟩
  exact sfq

/-- The square of `s_floor`. -/
private lemma floorSq_bound (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p)
    (q : Float64Val) (hq : q ∈ Lib.rel (sf M D i).IsFin sqErr ((sf M D i).val ^ 2)) :
    q.IsFin ∧ 0 < q.val ∧ q.val ≤ (1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2 := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  obtain ⟨sff, sfpos, sfle⟩ := floor_bound M good kept d C pb
  have sf2 : ∀ q : Float64Val, q ∈ Lib.rel (sf M D i).IsFin sqErr ((sf M D i).val ^ 2) →
      q.IsFin ∧ 0 < q.val ∧ q.val ≤ (1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2 := by
    intro q hq
    have h := rel_spec hq sff kept.sf_range (sq_nonneg _)
    refine ⟨h.1, lt_of_lt_of_le (mul_pos P1p (pow_pos sfpos 2)) h.2.1, h.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sfpos.le sfle 2) (by linarith)
  have W3 : 0 < (1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2 :=
    mul_pos (by linarith) (pow_pos (mul_pos (by linarith) s0) 2)
  exact sf2 q hq

/-- Step 2 of the page. -/
private lemma finite_of_passed (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val}
    {i : ι} (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    (nm : 2 ≤ n * D.m) (memory : (n * D.m) ^ 2 < 2 ^ 53) (eomle : float64Zero.le (D.eOm i))
    (b_fin : b.IsFin) (b_nonneg : 0 ≤ b.val) {share : ℝ} (hs : share ∈ shares)
    (passed : holds M ((row M D sq n P).A M D share i) ((row M D sq n P).B M D share i) b (V M D P.sf2v i)
      (cross M D P.c72 P.g2 P.slo2 P.inner i))
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p) {ell c0 c1 c2 : ℝ}
    (cn : CellNumbers D X i p ell c0 c1 c2) : Fins M D sq n P b i share := by
  obtain ⟨hA0, hB0, htest⟩ := passed
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have sq8 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr u; norm_num
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have sqpos : 0 < D.L0sq.val := by
    have h := (abs_le.1 C.L0sq_near).1
    have L2 := pow_pos C.L0_pos 2
    have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
    nlinarith [mul_pos h8 L2]
  have nL : NonNegOrInf D.L0sq := nonNegOrInf_of_fin C.L0sq_fin sqpos.le
  have power : ∀ {q x : Float64Val}, q ∈ Lib.rel x.IsFin sqErr (x.val ^ 2) → x.IsFin → InRange (x.val ^ 2) →
      q.IsFin ∧ (1 - sqErr) * x.val ^ 2 ≤ q.val ∧ NonNegOrInf q := by
    intro q x mem xf r
    have h := rel_spec mem xf r (sq_nonneg _)
    exact ⟨h.1, h.2.1, nonNegOrInf_of_fin h.1 (le_trans (mul_nonneg sq8 (sq_nonneg _)) h.2.1)⟩
  have tf : (tq M D i).IsFin :=
    kept.tq_over (fin_of_pos (lt_of_lt_of_le pb.t_pos pb.t_up)) (fin_of_pos (lt_of_lt_of_le pb.Q_pos pb.Q_up))
  have tqpos : 0 < (tq M D i).val :=
    lt_of_lt_of_le (mul_pos o1p (mul_pos pb.t_pos pb.Q_pos))
      (m_lo M kept.tq tf pb.t_up pb.Q_up pb.t_pos.le pb.Q_pos.le)
  have nk : ∀ (j : ℕ) (tq2 : ι → Float64Val), tq2 i ∈ Lib.rel (tq M D i).IsFin sqErr ((tq M D i).val ^ 2) →
      NonNegOrInf (kSq M (n * D.m) j tq2 i) := by
    intro j tq2 mem
    have h := power mem tf kept.tq_range
    have pos : 0 < (tq2 i).val := lt_of_lt_of_le (mul_pos P1p (pow_pos tqpos 2)) h.2.1
    have small : (((n * D.m - j) ^ 2 : ℕ) : ℝ) ≤ 10 ^ 100 := by
      have h1 : (n * D.m - j) ^ 2 ≤ 2 ^ 53 := le_trans (Nat.pow_le_pow_left (Nat.sub_le _ _) 2) memory.le
      have h2 : (((n * D.m - j) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ 53 : ℕ) : ℝ) := Nat.cast_le.2 h1
      exact h2.trans (by norm_num)
    have lf := lit_val M (x := (((n * D.m - j) ^ 2 : ℕ) : ℝ))
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact small.trans ten_pow_100_le_omegaMax)
    unfold kSq
    exact nni_quot M (nonNegOrInf_of_fin lf.1 (by rw [lf.2]; exact rn_nonneg M (Nat.cast_nonneg _))) h.1 pos
  have nk1 := nk 1 P.tq1 (good.tq1 i)
  have nk2 := nk 2 P.tq2 (good.tq2 i)
  have slo := power (good.slo i) d.sLo_fin kept.sLo_range
  have neom : NonNegOrInf (D.eOm i) := nni_of_zero_le eomle
  have nno : NonNegOrInf ((row M D sq n P).o i) :=
    nni_quot M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M neom nk1) slo.2.2) C.L0sq_fin sqpos
  have nec : NonNegOrInf ((row M D sq n P).ec i) :=
    nni_quot M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nni_npMax _) nk2) slo.2.2) C.L0sq_fin sqpos
  -- the gradient term
  have nsq : NonNegOrInf sq := nonNegOrInf_of_fin C.sq_fin C.sq_nonneg
  have nhalf : NonNegOrInf (half M) := nonNegOrInf_of_fin (half_value M).1 (by rw [(half_value M).2]; norm_num)
  have nhk : NonNegOrInf (hk M sq) := nonNegOrInf_mul_rn M nhalf nsq
  have ngb : NonNegOrInf (gradBound M D P.s2a i) := by
    unfold gradBound
    split_ifs with hf
    · have sOf : sOne D i = D.sLo i := by unfold sOne; rw [if_pos hf]
      rw [sOf]
      exact nni_quot M (nonNegOrInf_of_fin d.gradFirst_fin d.gradFirst_nonneg) d.sLo_fin (d.sLo_first hf)
    · have hf' : D.first i = false := by simpa using hf
      have s2 := power (good.s2a i) d.sUp_fin kept.sUp_range
      have ipos : 0 < (D.invT i).val :=
        lt_of_lt_of_le (mul_pos o1p (div_pos one_pos pb.t_pos)) (pb.inv_t hf')
      exact nni_quot M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M s2.2.2 ⟨d.signs.2.1, fun _ => d.gradSup_nonneg⟩)
        (nonNegOrInf_of_fin (fin_of_pos ipos) ipos.le)) C.L0sq_fin sqpos
  have ellpos : 0 < (D.ellHi i).val := lt_of_lt_of_le (mul_pos cn.ell_pos pb.s_pos) cn.ell_hi
  have ng : NonNegOrInf ((row M D sq n P).gA i) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M nhk ngb) (nonNegOrInf_of_fin (fin_of_pos ellpos) ellpos.le)
  -- the trial charge and `magnitude_A`
  have nσ : NonNegOrInf ((row M D sq n P).σ M share i) := by
    have s01 := share_unit hs
    have l := lit_small M s01.1 s01.2
    exact nonNegOrInf_mul_rn M (nonNegOrInf_of_fin l.1 (by rw [l.2]; exact rn_nonneg M s01.1)) (nni_npMax _)
  have nKk : NonNegOrInf (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) ((row M D sq n P).o i)) (D.ch0 i)) :=
    nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_abs _)
      ⟨d.signs.1, fun _ => d.lam_nonneg⟩) nno) ⟨d.signs.2.2.1, fun _ => d.ch0_nonneg⟩
  have ntwo : NonNegOrInf float64Two := nonNegOrInf_of_fin isFin_float64Two (by rw [val_float64Two]; norm_num)
  have nmag : NonNegOrInf (magA M D (row M D sq n P).gA (row M D sq n P).o (row M D sq n P).ec
      ((row M D sq n P).σ M share i) i) :=
    nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M
      (nonNegOrInf_abs _) ng) ⟨d.signs.2.2.2, fun _ => d.ch1_nonneg⟩) (nonNegOrInf_mul_rn M ntwo nKk)) nec) nσ
  have c11v := c_val M (d := 11) (by norm_num) (by norm_num)
  have c13v := c_val M (d := 13) (by norm_num) (by norm_num)
  have n11 : NonNegOrInf (c11 M) := nonNegOrInf_of_fin c11v.1 (le_trans (mul_nonneg o1 (by positivity)) c11v.2)
  have n13 : NonNegOrInf (c13 M) := nonNegOrInf_of_fin c13v.1 (le_trans (mul_nonneg o1 (by positivity)) c13v.2)
  -- `A >= 0`, so `magnitude_A` is finite, and with it each of its terms
  have hA1 := hA0
  unfold Row.A Aq at hA1
  have m3f := le0_sub M hA1 (nonNegOrInf_mul_rn M n13 nmag)
  have magf := (mul_rn_isFin_args M m3f).2
  unfold magA at magf
  obtain ⟨p4f, σf⟩ := add_rn_isFin_args M magf
  obtain ⟨p3f, ecf⟩ := add_rn_isFin_args M p4f
  obtain ⟨p2f, Kf⟩ := add_rn_isFin_args M p3f
  obtain ⟨p1f, ch1f⟩ := add_rn_isFin_args M p2f
  obtain ⟨aSf, gf⟩ := add_rn_isFin_args M p1f
  have Kkf := (mul_rn_isFin_args M Kf).2
  obtain ⟨k2f, ch0f⟩ := add_rn_isFin_args M Kkf
  obtain ⟨k1f, of'⟩ := add_rn_isFin_args M k2f
  obtain ⟨aOmf, lamf⟩ := add_rn_isFin_args M k1f
  have aSf' := isFin_abs_iff.1 aSf
  have aOmf' := isFin_abs_iff.1 aOmf
  -- `A_omega` is not `+∞`
  have aomTop : Top (Aom M D (row M D sq n P).o i)
      (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i)) ((row M D sq n P).o i)).val := by
    unfold Aom
    have t0 : Top (M.sub_rn (D.aOm i) (D.lam i)) (M.add_rn (D.aOm i).abs (D.lam i)).val := by
      rw [sub_rn_finite M aOmf' lamf]
      refine top_rn M ?_ (le_of_abs_le (abs_val_le_omegaMax k1f))
      have h1 : (D.aOm i).val - (D.lam i).val ≤ (D.aOm i).abs.val := by
        rw [val_abs]; linarith [le_abs_self (D.aOm i).val, d.lam_nonneg]
      have h2 : (D.aOm i).abs.val ≤ (M.add_rn (D.aOm i).abs (D.lam i)).val := up_add M k1f d.lam_nonneg
      exact (rn_mono M h1).trans ((rn_of_isFloat64 M (isFloat64_val aOmf)).le.trans h2)
    exact top_sub M (top_add M t0 (top_of_fin of') (add_rn_val M k2f).symm.le
      (le_of_abs_le (abs_val_le_omegaMax k2f))) (isFloat64_val k2f) ⟨d.signs.2.2.1, fun _ => d.ch0_nonneg⟩
  -- `room_A`, and `A`, are not `+∞`
  have aSTop : Top (D.aS i) (D.aS i).abs.val :=
    ⟨(top_of_fin aSf').1, fun _ => by rw [val_abs]; exact le_abs_self _⟩
  have S := isFloat64_val aSf
  have h1 : (D.aS i).abs.val ≤ (M.add_rn (D.aS i).abs ((row M D sq n P).gA i)).val := up_add M p1f (ng.2 gf)
  have h2 := h1.trans (up_add M p2f d.ch1_nonneg)
  have h3 := h2.trans (up_add M p3f ((nonNegOrInf_mul_rn M ntwo nKk).2 Kf))
  have room : Top ((row M D sq n P).roomA i) (M.add_rn (M.add_rn (M.add_rn (M.add_rn (D.aS i).abs
      ((row M D sq n P).gA i)) (D.ch1 i)) (M.mul_rn float64Two (M.add_rn (M.add_rn (M.add_rn (D.aOm i).abs (D.lam i))
      ((row M D sq n P).o i)) (D.ch0 i)))) ((row M D sq n P).ec i)).val := by
    have r1 := top_sub M aSTop S ng
    have r2 := top_sub M r1 S ⟨d.signs.2.2.2, fun _ => d.ch1_nonneg⟩
    have r3 := top_add M r2 (top_two M (Aom M D (row M D sq n P).o i)) (c := (D.aS i).abs.val)
      (by rw [add_zero]; exact (rn_of_isFloat64 M S).le) (le_of_abs_le (abs_val_le_omegaMax aSf))
    refine top_add M r3 (top_of_fin ecf) ?_ (le_of_abs_le (abs_val_le_omegaMax p4f))
    rw [add_rn_val M p4f]
    exact rn_mono M (add_le_add h3 le_rfl)
  have wn : NonNegOrInf (M.mul_rn (c11 M) (M.add_rn (M.add_rn (D.aS i).abs (D.aOm i).abs) float64One)) :=
    nonNegOrInf_mul_rn M n11 (nonNegOrInf_add_rn M (nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _))
      nonNegOrInf_one)
  have P4 := isFloat64_val p4f
  have Atop := top_sub M (top_sub M (top_sub M room P4 nσ) P4 wn) P4 (nonNegOrInf_mul_rn M n13 nmag)
  have Af : ((row M D sq n P).A M D share i).IsFin := fin_of_top hA0 Atop
  have aof : (Aom M D (row M D sq n P).o i).IsFin := by
    have h := Af
    unfold Row.A Aq at h
    have rf := (sub_rn_isFin_args M (sub_rn_isFin_args M (sub_rn_isFin_args M h).1).1).1
    change (roomA M D (row M D sq n P).gA (row M D sq n P).o (row M D sq n P).ec i).IsFin at rf
    unfold roomA at rf
    have tf2 := (add_rn_isFin_args M (add_rn_isFin_args M rf).1).2
    have mf := (mul_rn_isFin_args M tf2).2
    unfold npMin0 at mf
    split_ifs at mf with hc
    · exact mf
    · push Not at hc
      cases e : Aom M D (row M D sq n P).o i with
      | finite _ _ => trivial
      | posInf => exact absurd e aomTop.1
      | negInf => exact absurd (show (Aom M D (row M D sq n P).o i).lt float64Zero by rw [e]; trivial) hc.2
      | nan => exact absurd e hc.1
  -- the side of `B`: `0 <= B'` alone
  have q2 := floorSq_bound M good kept d C pb (P.sf2v i) (good.sf2v i)
  have nU : NonNegOrInf (UPWARD M) := nonNegOrInf_of_fin (up_ge M).1
    (le_trans (by have := u_nonneg; positivity) (up_ge M).2)
  have nV : NonNegOrInf (V M D P.sf2v i) := nonNegOrInf_mul_rn M (nni_quot M nL q2.1 q2.2.1) nU
  have nch : NonNegOrInf (charge M b (V M D P.sf2v i)) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_of_fin b_fin b_nonneg) nV) nU
  have nmB : NonNegOrInf (M.mul_rn (c13 M)
      (M.add_rn ((row M D sq n P).B M D share i).abs (charge M b (V M D P.sf2v i)))) :=
    nonNegOrInf_mul_rn M n13 (nonNegOrInf_add_rn M (nonNegOrInf_abs _) nch)
  have hB1 := hB0
  unfold Bch at hB1
  have mBf := le0_sub M hB1 nmB
  obtain ⟨Baf, chf⟩ := add_rn_isFin_args M (mul_rn_isFin_args M mBf).2
  have Bf := isFin_abs_iff.1 Baf
  have Df : (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i))).IsFin :=
    fin_of_top hB0 (top_sub M (top_sub M (top_of_fin Bf) (isFloat64_val Bf) nch) (isFloat64_val Bf) nmB)
  have ff := kept.fourAB_over share hs Af Df
  -- the cross term
  have c72 := power good.c72 C.sq_fin kept.c72_range
  have nY : NonNegOrInf
      (if D.first i then M.div_rn (M.mul_rn (P.g2 i) D.L0sq) (P.slo2 i) else P.inner i) := by
    split_ifs with hf
    · have sOf : (sOne D i).IsFin := by unfold sOne; rw [if_pos hf]; exact d.sLo_fin
      have sOv : 0 < (sOne D i).val := by unfold sOne; rw [if_pos hf]; exact d.sLo_first hf
      have g2 := power (good.g2 i) d.gradFirst_fin kept.g_range
      have slo2 := power (good.slo2 i) sOf kept.sOne_range
      exact nni_quot M (nonNegOrInf_mul_rn M g2.2.2 nL) slo2.1
        (lt_of_lt_of_le (mul_pos P1p (pow_pos sOv 2)) slo2.2.1)
    · by_cases bf : (crossBase M D P.s2b i).IsFin
      · exact (power (good.inner i) bf kept.base_range).2.2
      · exact (good.inner_top i bf).1
  have ncr : NonNegOrInf (cross M D P.c72 P.g2 P.slo2 P.inner i) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M c72.2.2 nY) nU
  have crUf : (M.mul_rn (cross M D P.c72 P.g2 P.slo2 P.inner i) (UPWARD M)).IsFin :=
    fin_of_le htest (nonNegOrInf_mul_rn M ncr nU) ff
  have crf := (mul_rn_isFin_args M crUf).1
  have basef : D.first i = false → (crossBase M D P.s2b i).IsFin := by
    intro hf
    by_contra bf
    have h := crf
    unfold cross at h
    have Yf := (mul_rn_isFin_args M (mul_rn_isFin_args M h).1).2
    rw [if_neg (by simp [hf])] at Yf
    exact (good.inner_top i bf).2 Yf
  exact ⟨tf, Af, aof, Bf, Df, crUf, ff, crf, basef⟩

/-- `far_charge`, line 103, is large enough. -/
private lemma far_bound (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p) {ell c0 c1 c2 : ℝ}
    (cn : CellNumbers D X i p ell c0 c1 c2) (farf : (far M D P.sf2c i).IsFin) :
    0 ≤ (far M D P.sf2c i).val ∧
      (D.L0.val / X.s p) ^ 2 * c2 ≤ (1 + 40 * u) * (far M D P.sf2c i).val := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  have L0n := L0p.le
  have sf2 := floorSq_bound M good kept d C pb
  have W3 : 0 < (1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2 :=
    mul_pos (by linarith) (pow_pos (mul_pos (by linarith) s0) 2)
  set scale := (D.L0.val / X.s p) ^ 2 with hscale
  have scale0 : 0 ≤ scale := sq_nonneg _
  have farge : (far M D P.sf2c i).val ≥ 0 ∧ scale * c2 ≤ (1 + 40 * u) * (far M D P.sf2c i).val := by
    have farf' := farf
    unfold far at farf' ⊢
    by_cases hc : float64Zero.lt (D.ch2 i)
    · rw [if_pos hc] at farf' ⊢
      have q2 := sf2 _ (good.sf2c i)
      have n1 := div_rn_isFin_left M farf'
      have ch20 := d.ch2_nonneg
      have v1 := m_lo M (kept.far3 hc) n1 (x := (D.ch2 i).val) (y := (1 - 8 * u) * D.L0.val ^ 2) le_rfl sqlo ch20
        (mul_nonneg h8.le L2.le)
      have v1n := mul_nonneg o1 (mul_nonneg ch20 (mul_nonneg h8.le L2.le))
      have v2 := d_lo M (kept.far4 hc) farf' q2.1 (y := (1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2) v1 q2.2.2 v1n q2.2.1
      refine ⟨le_trans (mul_nonneg o1 (div_nonneg v1n W3.le)) v2, ?_⟩
      have eF : (1 - u) * ((1 - u) * ((D.ch2 i).val * ((1 - 8 * u) * D.L0.val ^ 2))
            / ((1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2))
          = ((1 - u) ^ 2 * (1 - 8 * u) / ((1 + sqErr) * (1 + 5 * u) ^ 2)) * (scale * (D.ch2 i).val) := by
        have h1 : (1 + sqErr) ≠ 0 := by unfold sqErr u; norm_num
        have h2 : (1 + 5 * u) ≠ 0 := by positivity
        have h3 : X.s p ≠ 0 := s0.ne'
        rw [hscale]; field_simp
      rw [eF] at v2
      have k : 1 ≤ (1 + 40 * u) * ((1 - u) ^ 2 * (1 - 8 * u) / ((1 + sqErr) * (1 + 5 * u) ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (mul_pos (by linarith) (pow_pos (by linarith) 2)), one_mul]
        unfold sqErr u; norm_num
      have h1 := mul_le_mul_of_nonneg_right k (mul_nonneg scale0 ch20)
      have h2 := mul_le_mul_of_nonneg_left v2 (by linarith : (0 : ℝ) ≤ 1 + 40 * u)
      rw [one_mul, mul_assoc] at h1
      exact (mul_le_mul_of_nonneg_left cn.c2_le scale0).trans (h1.trans h2)
    · rw [if_neg hc]
      have le0 : (D.ch2 i).val ≤ 0 := by
        rcases e : D.ch2 i with ⟨v, hv⟩ | _ | _ | _
        · rw [e] at hc
          exact not_lt.1 hc
        · exact le_rfl
        · exact le_rfl
        · exact le_rfl
      have c20 : c2 = 0 := le_antisymm (cn.c2_le.trans le0) cn.c2_nonneg
      rw [val_float64Zero, c20]
      exact ⟨le_rfl, by simp⟩
  exact farge

/-- Lines 153 and 156: what remains of `B` after the charge `b V` is at most `β - (L0/s)² d`. -/
private lemma charge_bound (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p)
    (b_nonneg : 0 ≤ b.val) {share : ℝ} (hs : share ∈ shares) (fin : Fins M D sq n P b i share) {β dd : ℝ}
    (Bv : ((row M D sq n P).B M D share i).val ≤ β) (dd0 : 0 ≤ dd) (ddb : dd ≤ b.val) :
    (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i))).val
      ≤ β - (D.L0.val / X.s p) ^ 2 * dd := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  have L0n := L0p.le
  have sf2 := floorSq_bound M good kept d C pb
  have W3 : 0 < (1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2 :=
    mul_pos (by linarith) (pow_pos (mul_pos (by linarith) s0) 2)
  set scale := (D.L0.val / X.s p) ^ 2 with hscale
  have scale0 : 0 ≤ scale := sq_nonneg _
  -- the charge
  have Df := fin.Df
  have Bleβ : ((row M D sq n P).B M D share i).val ≤ β := Bv
  set Bqv := (row M D sq n P).B M D share i with hBqv
  set ch := charge M b (V M D P.sf2v i) with hch
  have Df' := Df
  unfold Bch at Df'
  have wDf := (sub_rn_isFin_args M Df').1
  have mDf := (sub_rn_isFin_args M Df').2
  have chf : ch.IsFin := (sub_rn_isFin_args M wDf).2
  have chf' := chf
  rw [hch] at chf'
  unfold charge at chf'
  have bvf := (mul_rn_isFin_args M chf').1
  have Vf := (mul_rn_isFin_args M bvf).2
  have Vf' := Vf
  unfold V at Vf'
  have qf := (mul_rn_isFin_args M Vf').1
  have q2v := sf2 _ (good.sf2v i)
  have v1 := d_lo M kept.v1 qf q2v.1 (x := (1 - 8 * u) * D.L0.val ^ 2) (y := (1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2)
    sqlo q2v.2.2 (mul_nonneg h8.le L2.le) q2v.2.1
  have v1n := mul_nonneg o1 (div_nonneg (mul_nonneg h8.le L2.le) W3.le)
  have v2 := m_lo M kept.v2 Vf' (y := 1 + 90000 * u) v1 Us.2 v1n (by positivity)
  have eV : (1 - u) * ((1 - u) * ((1 - 8 * u) * D.L0.val ^ 2 / ((1 + sqErr) * ((1 + 5 * u) * X.s p) ^ 2))
        * (1 + 90000 * u))
      = ((1 - u) ^ 2 * (1 - 8 * u) * (1 + 90000 * u) / ((1 + sqErr) * (1 + 5 * u) ^ 2)) * scale := by
    have h1 : (1 + sqErr) ≠ 0 := by unfold sqErr u; norm_num
    have h2 : (1 + 5 * u) ≠ 0 := by positivity
    have h3 : X.s p ≠ 0 := s0.ne'
    rw [hscale]; field_simp
  rw [eV] at v2
  have Vge : scale ≤ (V M D P.sf2v i).val := by
    have k : 1 ≤ (1 - u) ^ 2 * (1 - 8 * u) * (1 + 90000 * u) / ((1 + sqErr) * (1 + 5 * u) ^ 2) := by
      rw [le_div_iff₀ (mul_pos (by linarith) (pow_pos (by linarith) 2)), one_mul]
      unfold sqErr u; norm_num
    have h := mul_le_mul_of_nonneg_right k scale0
    rw [one_mul] at h
    exact h.trans v2
  have V0 : 0 ≤ (V M D P.sf2v i).val := scale0.trans Vge
  have c1' := m_lo M kept.bv bvf (x := b.val) (y := scale) le_rfl Vge b_nonneg scale0
  have c1n := mul_nonneg o1 (mul_nonneg b_nonneg scale0)
  have c2' := m_lo M kept.bvU chf' (y := 1 + 90000 * u) c1' Us.2 c1n (by positivity)
  have chge : scale * dd ≤ ch.val := by
    have k : 1 ≤ (1 - u) ^ 2 * (1 + 90000 * u) := by unfold u; norm_num
    have h := mul_le_mul_of_nonneg_right k (mul_nonneg b_nonneg scale0)
    have h2 := mul_le_mul_of_nonneg_left ddb scale0
    rw [hch]
    refine le_trans ?_ c2'
    nlinarith [h, h2]
  have ch0' : 0 ≤ ch.val := le_trans (mul_nonneg scale0 dd0) chge
  have B'le : (Bch M Bqv ch).val ≤ β - scale * dd := by
    refine le_trans ?_ (sub_le_sub Bleβ chge)
    unfold Bch
    have c3 := c_val M (d := 13) (by norm_num) (by norm_num)
    change (c13 M).IsFin ∧ _ ≤ (c13 M).val at c3
    have m3f := (mul_rn_isFin_args M mDf).2
    have absn : 0 ≤ Bqv.abs.val := by rw [val_abs]; exact abs_nonneg _
    have S0 : 0 ≤ |Bqv.val| + ch.val := add_nonneg (abs_nonneg _) ch0'
    have alo : (1 - u) * (|Bqv.val| + ch.val) ≤ (M.add_rn Bqv.abs ch).val :=
      a_lo M m3f (le_of_eq (val_abs _).symm) le_rfl (abs_nonneg _) ch0'
    have mlo' := m_lo M (kept.m13C share hs) mDf c3.2 alo (mul_nonneg o1 (by positivity)) (mul_nonneg o1 S0)
    have m0 : 0 ≤ (M.mul_rn (c13 M) (M.add_rn Bqv.abs ch)).val :=
      le_trans (mul_nonneg o1 (mul_nonneg (mul_nonneg o1 (by positivity)) (mul_nonneg o1 S0))) mlo'
    have h2 := (margin M Df' m0).2
    have werr := (abs_le.1 (sub_rn_rel_err M wDf)).2
    have wabs : |Bqv.val - ch.val| ≤ |Bqv.val| + ch.val := by
      have h := abs_sub Bqv.val ch.val
      rwa [abs_of_nonneg ch0'] at h
    have uw := mul_le_mul_of_nonneg_left wabs u0
    have wsize : |(M.sub_rn Bqv ch).val| ≤ 2 * (|Bqv.val| + ch.val) := by
      have h := abs_sub_abs_le_abs_sub (M.sub_rn Bqv ch).val (Bqv.val - ch.val)
      have h' := sub_rn_rel_err M wDf
      have : u * |Bqv.val - ch.val| ≤ 1 * (|Bqv.val| + ch.val) :=
        mul_le_mul (by linarith) wabs (abs_nonneg _) zero_le_one
      linarith
    have uw2 := mul_le_mul_of_nonneg_left wsize u0
    have um : u * (M.mul_rn (c13 M) (M.add_rn Bqv.abs ch)).val
        - (M.mul_rn (c13 M) (M.add_rn Bqv.abs ch)).val
        ≤ -(3 * u * (|Bqv.val| + ch.val)) := by
      have k : 3 * u ≤ (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 13) * (1 - u))) := by unfold u; norm_num
      have h1 := mul_le_mul_of_nonneg_right k S0
      have h3 := mul_le_mul_of_nonneg_left mlo' o1
      have e : (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 13) * (1 - u))) * (|Bqv.val| + ch.val)
          = (1 - u) * ((1 - u) * ((1 - u) * (1 / 10 ^ 13) * ((1 - u) * (|Bqv.val| + ch.val)))) := by ring
      rw [e] at h1
      have h4 := h1.trans h3
      linarith
    linarith
  exact B'le

/-- Lines 99-101: `cross_term_squared` is large enough. -/
private lemma cross_bound (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p) {share : ℝ} (fin : Fins M D sq n P b i share) :
    7 / 2 * ((D.L0.val / X.s p) ^ 2 * X.g0 p ^ 2) ≤ (cross M D P.c72 P.g2 P.slo2 P.inner i).val := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  have L0n := L0p.le
  set scale := (D.L0.val / X.s p) ^ 2 with hscale
  have scale0 : 0 ≤ scale := sq_nonneg _
  -- the cross term
  have crf := fin.crf
  have crf' := crf
  unfold cross at crf'
  have cYf := (mul_rn_isFin_args M crf').1
  have c72f := (mul_rn_isFin_args M cYf).1
  have Yf := (mul_rn_isFin_args M cYf).2
  have g00 := pb.g0_nonneg
  set need := scale * X.g0 p ^ 2 with hneed
  have need0 : 0 ≤ need := mul_nonneg scale0 (sq_nonneg _)
  have Yge : (1 - 50 * u) * need
      ≤ (if D.first i then M.div_rn (M.mul_rn (P.g2 i) D.L0sq) (P.slo2 i) else P.inner i).val := by
    by_cases hf : D.first i = true
    · rw [if_pos hf] at Yf ⊢
      have sOf : (sOne D i).IsFin := by unfold sOne; rw [if_pos hf]; exact d.sLo_fin
      have sOv : (sOne D i).val = (D.sLo i).val := by unfold sOne; rw [if_pos hf]
      have sL := d.sLo_first hf
      have g2P := rel_spec (good.g2 i) d.gradFirst_fin kept.g_range (sq_nonneg _)
      have sloP := rel_spec (good.slo2 i) sOf kept.sOne_range (sq_nonneg _)
      rw [sOv] at sloP
      have slopos : 0 < (P.slo2 i).val := lt_of_lt_of_le (mul_pos P1p (pow_pos sL 2)) sloP.2.1
      have n1 := div_rn_isFin_left M Yf
      have x1 := m_lo M (kept.cr1 hf) n1 (x := (1 - sqErr) * (D.gradFirst i).val ^ 2) (y := (1 - 8 * u) * D.L0.val ^ 2)
        g2P.2.1 sqlo (mul_nonneg P1 (sq_nonneg _)) (mul_nonneg h8.le L2.le)
      have x1n := mul_nonneg o1 (mul_nonneg (mul_nonneg P1 (sq_nonneg (D.gradFirst i).val)) (mul_nonneg h8.le L2.le))
      have x2 := d_lo M (kept.cr2 hf) Yf sloP.1 (y := (1 + sqErr) * (D.sLo i).val ^ 2) x1 sloP.2.2 x1n slopos
      refine le_trans ?_ x2
      set Z := (D.gradFirst i).val ^ 2 * D.L0.val ^ 2 / (D.sLo i).val ^ 2 with hZ
      have Z0 : 0 ≤ Z := div_nonneg (mul_nonneg (sq_nonneg _) L2.le) (sq_nonneg _)
      have eZ : (1 - u) * ((1 - u) * ((1 - sqErr) * (D.gradFirst i).val ^ 2 * ((1 - 8 * u) * D.L0.val ^ 2))
            / ((1 + sqErr) * (D.sLo i).val ^ 2))
          = ((1 - u) ^ 2 * (1 - sqErr) * (1 - 8 * u) / (1 + sqErr)) * Z := by
        have h1 : (1 + sqErr) ≠ 0 := by unfold sqErr u; norm_num
        have h2 : (D.sLo i).val ≠ 0 := sL.ne'
        rw [hZ]; field_simp
      rw [eZ]
      have needle : need ≤ (1 + u) ^ 2 * Z := by
        have inv : D.L0.val / X.s p ≤ (1 + u) * D.L0.val / (D.sLo i).val := by
          rw [div_le_div_iff₀ s0 sL]
          have h := mul_le_mul_of_nonneg_left pb.s_lo L0n
          nlinarith [h]
        have h1 := pow_le_pow_left₀ (div_nonneg L0n s0.le) inv 2
        have h2 := pow_le_pow_left₀ g00 (pb.first_ring hf).2 2
        have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        have e : ((1 + u) * D.L0.val / (D.sLo i).val) ^ 2 * (D.gradFirst i).val ^ 2 = (1 + u) ^ 2 * Z := by
          rw [hZ]; ring
        rw [hneed, hscale]
        exact h3.trans e.le
      have h50 : (0 : ℝ) ≤ 1 - 50 * u := by unfold u; norm_num
      have h1 := mul_le_mul_of_nonneg_left needle h50
      have k : (1 - 50 * u) * (1 + u) ^ 2 ≤ (1 - u) ^ 2 * (1 - sqErr) * (1 - 8 * u) / (1 + sqErr) := by
        rw [le_div_iff₀ (by linarith)]
        unfold sqErr u; norm_num
      have h2 := mul_le_mul_of_nonneg_right k Z0
      exact h1.trans (le_trans (le_of_eq (by ring)) h2)
    · have hf' : D.first i = false := by simpa using hf
      rw [if_neg hf] at Yf ⊢
      have basef : (crossBase M D P.s2b i).IsFin := fin.basef hf'
      have basef' := basef
      unfold crossBase at basef'
      have a2 := div_rn_isFin_left M basef'
      have a1 := (mul_rn_isFin_args M a2).1
      have s2P := rel_spec (good.s2b i) d.sUp_fin kept.sUp_range (sq_nonneg _)
      have P0 := d.g0_nonneg
      have i0 := d.invT_nonneg
      have v1 := m_lo M (kept.base1 hf') a1 (x := (1 - sqErr) * (D.sUp i).val ^ 2) (y := (D.g0 i).val) s2P.2.1 le_rfl
        (mul_nonneg P1 (sq_nonneg _)) P0
      have v1n : 0 ≤ (1 - u) * ((1 - sqErr) * (D.sUp i).val ^ 2 * (D.g0 i).val) :=
        mul_nonneg o1 (mul_nonneg (mul_nonneg P1 (sq_nonneg _)) P0)
      have v2 := m_lo M (kept.base2 hf') a2 (y := (D.invT i).val) v1 le_rfl v1n i0
      have v2n := mul_nonneg o1 (mul_nonneg v1n i0)
      have v3 := d_lo M (kept.base3 hf') basef' C.L0_fin (y := D.L0.val) v2 le_rfl v2n L0p
      have baseP := rel_spec (good.inner i) basef kept.base_range (sq_nonneg _)
      set Z := (D.sUp i).val ^ 2 * (D.g0 i).val * (D.invT i).val / D.L0.val with hZ
      have Z0 : 0 ≤ Z := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) P0) i0) L0n
      have eG : (1 - u) * ((1 - u) * ((1 - u) * ((1 - sqErr) * (D.sUp i).val ^ 2 * (D.g0 i).val)
            * (D.invT i).val) / D.L0.val) = ((1 - u) ^ 3 * (1 - sqErr)) * Z := by rw [hZ]; ring
      rw [eG] at v3
      have k0 : 0 ≤ (1 - u) ^ 3 * (1 - sqErr) := mul_nonneg (pow_nonneg o1 3) P1
      have needle : D.L0.val / X.s p * X.g0 p ≤ (1 + u + 2 * u ^ 2) ^ 3 * Z := by
        have h1 : D.L0.val / X.s p * X.g0 p
            ≤ D.L0.val / X.s p * (X.s p ^ 3 * (D.g0 i).val / (D.L0.val ^ 2 * X.t p)) :=
          mul_le_mul_of_nonneg_left (pb.off_ring hf').2 (div_nonneg L0n s0.le)
        have e1 : D.L0.val / X.s p * (X.s p ^ 3 * (D.g0 i).val / (D.L0.val ^ 2 * X.t p))
            = X.s p ^ 2 * (1 / X.t p) * ((D.g0 i).val / D.L0.val) := by
          have h2 : D.L0.val ≠ 0 := L0p.ne'
          have h3 : X.t p ≠ 0 := t0.ne'
          have h4 : X.s p ≠ 0 := s0.ne'
          field_simp
        have h2 : X.s p ^ 2 * (1 / X.t p) ≤ ((1 + u + 2 * u ^ 2) * (D.sUp i).val) ^ 2 * ((1 + u + 2 * u ^ 2) * (D.invT i).val) :=
          mul_le_mul (pow_le_pow_left₀ s0.le (le_of_one_sub_u_mul_le s0.le pb.s_up) 2)
          (le_of_one_sub_u_mul_le (div_nonneg zero_le_one t0.le) (pb.inv_t hf'))
          (div_nonneg zero_le_one t0.le) (sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_right h2 (div_nonneg P0 L0n)
        have e3 : ((1 + u + 2 * u ^ 2) * (D.sUp i).val) ^ 2 * ((1 + u + 2 * u ^ 2) * (D.invT i).val) * ((D.g0 i).val / D.L0.val)
            = (1 + u + 2 * u ^ 2) ^ 3 * Z := by rw [hZ]; ring
        exact h1.trans (e1.le.trans (h3.trans e3.le))
      have lg0 : 0 ≤ D.L0.val / X.s p * X.g0 p := mul_nonneg (div_nonneg L0n s0.le) g00
      have needeq : need = (D.L0.val / X.s p * X.g0 p) ^ 2 := by rw [hneed, hscale]; ring
      have h1 := pow_le_pow_left₀ lg0 needle 2
      have h2 := pow_le_pow_left₀ (mul_nonneg k0 Z0) v3 2
      have h3 := mul_le_mul_of_nonneg_left h2 P1
      have h50 : (0 : ℝ) ≤ 1 - 50 * u := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_left (needeq.le.trans h1) h50
      have k : (1 - 50 * u) * ((1 + u + 2 * u ^ 2) ^ 3) ^ 2 ≤ (1 - sqErr) * ((1 - u) ^ 3 * (1 - sqErr)) ^ 2 := by
        unfold sqErr u; norm_num
      have h5 := mul_le_mul_of_nonneg_right k (sq_nonneg Z)
      refine h4.trans (le_trans (le_of_eq (by ring)) (h5.trans (le_trans (le_of_eq (by ring)) (h3.trans baseP.2.1))))
  have c72P := rel_spec (good.c72) C.sq_fin kept.c72_range (sq_nonneg _)
  have h50 : (0 : ℝ) ≤ 1 - 50 * u := by unfold u; norm_num
  have h16 : (0 : ℝ) ≤ 1 - 16 * u := by unfold u; norm_num
  have c72lo : (1 - sqErr) * (7 / 2 * (1 - 16 * u)) ≤ P.c72.val :=
    (mul_le_mul_of_nonneg_left C.sq_near P1).trans c72P.2.1
  have c72n : 0 ≤ (1 - sqErr) * (7 / 2 * (1 - 16 * u)) := mul_nonneg P1 (mul_nonneg (by norm_num) h16)
  have y1 := m_lo M kept.cr3 cYf (y := (1 - 50 * u) * need) c72lo Yge c72n (mul_nonneg h50 need0)
  have y1n := mul_nonneg o1 (mul_nonneg c72n (mul_nonneg h50 need0))
  have y2 := m_lo M kept.cr4 crf' (y := 1 + 90000 * u) y1 Us.2 y1n (by positivity)
  have crge : 7 / 2 * need ≤ (cross M D P.c72 P.g2 P.slo2 P.inner i).val := by
    have k : 7 / 2 ≤ (1 - u) * ((1 - u) * (((1 - sqErr) * (7 / 2 * (1 - 16 * u))) * (1 - 50 * u))
        * (1 + 90000 * u)) := by unfold sqErr u; norm_num
    have h := mul_le_mul_of_nonneg_right k need0
    unfold cross
    refine h.trans (le_trans (le_of_eq (by ring)) y2)
  have cr0 : 0 ≤ (cross M D P.c72 P.g2 P.slo2 P.inner i).val :=
    le_trans (mul_nonneg (by norm_num) need0) crge
  exact crge

/-- Lines 153-157: what a passed test says about the exact values of the held numbers. -/
private lemma test_values (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val}
    {i : ι} (kept : Kept M D sq n P b i) {share : ℝ} (hs : share ∈ shares) (fin : Fins M D sq n P b i share)
    (passed : holds M ((row M D sq n P).A M D share i) ((row M D sq n P).B M D share i) b (V M D P.sf2v i)
      (cross M D P.c72 P.g2 P.slo2 P.inner i))
    (cr0 : 0 ≤ (cross M D P.c72 P.g2 P.slo2 P.inner i).val) :
    0 ≤ ((row M D sq n P).A M D share i).val ∧
    0 ≤ (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i))).val ∧
    (cross M D P.c72 P.g2 P.slo2 P.inner i).val ≤ 4 * ((row M D sq n P).A M D share i).val
      * (Bch M ((row M D sq n P).B M D share i) (charge M b (V M D P.sf2v i))).val := by
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have Us := up_ge M
  -- the test
  obtain ⟨hA0, hB0, htest⟩ := passed
  have Af := fin.Af
  have Df := fin.Df
  set Bqv := (row M D sq n P).B M D share i with hBqv
  set ch := charge M b (V M D P.sf2v i) with hch
  set Av := (row M D sq n P).A M D share i with hAv
  have A0 : 0 ≤ Av.val := by
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin Af
    rw [ev] at hA0 ⊢
    exact hA0
  have B'f : (Bch M Bqv ch).IsFin := Df
  have B'0 : 0 ≤ (Bch M Bqv ch).val := by
    obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin B'f
    rw [ev] at hB0 ⊢
    exact hB0
  have test : (cross M D P.c72 P.g2 P.slo2 P.inner i).val ≤ 4 * Av.val * (Bch M Bqv ch).val := by
    have lf := fin.crUf
    have rf4 := fin.ff
    rw [← hAv, ← hBqv, ← hch] at rf4
    have val_le : (M.mul_rn (cross M D P.c72 P.g2 P.slo2 P.inner i) (UPWARD M)).val
        ≤ (M.mul_rn (M.mul_rn (four M) Av) (Bch M Bqv ch)).val := by
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin lf
      obtain ⟨w, hw, ew⟩ := exists_finite_of_isFin rf4
      rw [ev, ew] at htest ⊢
      exact htest
    have f4 := four_value M
    have inner := (mul_rn_isFin_args M rf4).1
    have l1 := m_lo M kept.crU lf (x := (cross M D P.c72 P.g2 P.slo2 P.inner i).val) (y := 1 + 90000 * u) le_rfl Us.2
      cr0 (by positivity)
    have r1 := m_hi M (kept.fourA share hs) inner (x := 4) (y := Av.val) (le_of_eq f4.2) le_rfl
      (by rw [f4.2]; norm_num) A0
    have fourA0 : 0 ≤ (M.mul_rn (four M) Av).val := val_mul_nonneg M inner (by rw [f4.2]; norm_num) A0
    have r2 := m_hi M (kept.fourAB share hs) rf4 (x := (1 + u) * (4 * Av.val)) (y := (Bch M Bqv ch).val) r1 le_rfl
      fourA0 B'0
    have k : (1 + u) ^ 2 ≤ (1 - u) * (1 + 90000 * u) := by unfold u; norm_num
    have h := mul_le_mul_of_nonneg_right k cr0
    have all : (1 + u) ^ 2 * (cross M D P.c72 P.g2 P.slo2 P.inner i).val
        ≤ (1 + u) ^ 2 * (4 * Av.val * (Bch M Bqv ch).val) := by
      refine h.trans (le_trans (le_of_eq (by ring)) (l1.trans (val_le.trans (r2.trans (le_of_eq (by ring))))))
    exact le_of_mul_le_mul_left all (pow_pos one_add_u_pos 2)
  exact ⟨A0, B'0, test⟩

private lemma shrink {a b c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (b0 : 0 ≤ b) (h : a ≤ (1 + c) * b) : a - c * a ≤ b := by
  have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 c1)
  have h2 := mul_nonneg (mul_nonneg c0 c0) b0
  have e : (1 - c) * ((1 + c) * b) = b - c * c * b := by ring
  have e2 : a - c * a = (1 - c) * a := by ring
  linarith only [h1, h2, e, e2]

/-- (P) of the page at one point, from the tests of one mesh cell and one share. -/
private lemma cell (M : ArithModel) {D : Data ι} {sq : Float64Val} {n : ℕ} {P : Powers ι} {b : Float64Val} {i : ι}
    (good : Powers.Good M D sq P) (kept : Kept M D sq n P b i) (d : CellData D i) (C : Constants D sq)
    (nm : 2 ≤ n * D.m) (memory : (n * D.m) ^ 2 < 2 ^ 53) (eomle : float64Zero.le (D.eOm i))
    (b_fin : b.IsFin) (b_nonneg : 0 ≤ b.val) {share : ℝ} (hs : share ∈ shares)
    (passed : holds M ((row M D sq n P).A M D share i) ((row M D sq n P).B M D share i) b (V M D P.sf2v i)
      (cross M D P.c72 P.g2 P.slo2 P.inner i))
    {Pt : Type} {X : Exact Pt} {p : Pt} (pb : PointBounds D X i p) {ell c0 c1 c2 : ℝ}
    (cn : CellNumbers D X i p ell c0 c1 c2) {dd : ℝ} (dd0 : 0 ≤ dd) (ddb : dd ≤ b.val) :
    PointP (X.h p) (X.e p) (X.aw p) (X.as p) ((X.s p / D.L0.val) ^ 2 * X.B p - dd) (X.lam p) (X.gp p) (X.g0 p)
      (X.rho p) ell c0 c1 c2 0 (n * D.m) (((row M D sq n P).σ M share i).val) := by
  classical
  have u0 := u_nonneg
  have o1 := one_sub_u_nonneg
  have o1p := one_sub_u_pos
  have hu : u ≤ 1 / 10 ^ 15 := u_le
  have L0p := C.L0_pos
  have L2 : 0 < D.L0.val ^ 2 := pow_pos L0p 2
  have near8 := abs_le.1 C.L0sq_near
  have h8 : (0 : ℝ) < 1 - 8 * u := by unfold u; norm_num
  have sqlo : (1 - 8 * u) * D.L0.val ^ 2 ≤ D.L0sq.val := by linarith [near8.1]
  have sqhi : D.L0sq.val ≤ (1 + 8 * u) * D.L0.val ^ 2 := by linarith [near8.2]
  have sqpos : 0 < D.L0sq.val := lt_of_lt_of_le (mul_pos h8 L2) sqlo
  have s0 := pb.s_pos
  have t0 := pb.t_pos
  have Q0 := pb.Q_pos
  have P8 : (0 : ℝ) ≤ sqErr := by unfold sqErr; linarith
  have P1 : (0 : ℝ) ≤ 1 - sqErr := by unfold sqErr; linarith
  have P1p : (0 : ℝ) < 1 - sqErr := by unfold sqErr u; norm_num
  have Us := up_ge M
  have U0 : 0 ≤ (UPWARD M).val := le_trans (by positivity) Us.2
  have fin := finite_of_passed M good kept d C nm memory eomle b_fin b_nonneg hs passed pb cn
  have H := held M good kept d pb nm memory C.L0_pos C.L0sq_fin eomle C.L0sq_near hs fin passed
  obtain ⟨o0, ec0, k10, ole, ecle, k1le⟩ := H
  -- finiteness
  have Af := fin.Af
  have Bf := fin.Bf
  have Af' := Af
  unfold Row.A Aq at Af'
  have x1f := (sub_rn_isFin_args M Af').1
  have wf := (sub_rn_isFin_args M x1f).1
  have rf := (sub_rn_isFin_args M wf).1
  have σf : ((row M D sq n P).σ M share i).IsFin := (sub_rn_isFin_args M wf).2
  have rf' := rf
  unfold row roomA at rf'
  have r3f := (add_rn_isFin_args M rf').1
  have ecf : ((row M D sq n P).ec i).IsFin := (add_rn_isFin_args M rf').2
  have r2f := (add_rn_isFin_args M r3f).1
  have r1f := (sub_rn_isFin_args M r2f).1
  have gf : (gA M D sq P.s2a i).IsFin := (sub_rn_isFin_args M r1f).2
  have σ0 : 0 ≤ ((row M D sq n P).σ M share i).val := trial_nonneg M hs σf
  have Bf' := Bf
  unfold Row.B Bq at Bf'
  have y1f := (sub_rn_isFin_args M Bf').1
  have yf := (sub_rn_isFin_args M y1f).1
  have rBf := (add_rn_isFin_args M yf).1
  have τf := (add_rn_isFin_args M yf).2
  have rBf' := rBf
  unfold row roomB at rBf'
  have rB1 := (sub_rn_isFin_args M rBf').1
  have farf : (far M D P.sf2c i).IsFin := (sub_rn_isFin_args M rBf').2
  have gBf : (gB M D sq i).IsFin := (sub_rn_isFin_args M rB1).2
  have halfv := half_value M
  have gradA := gradA_bound M good kept d C pb cn gf
  obtain ⟨gA0, gAge⟩ := gradA
  -- the margins of `A`
  have Ab := A_bound M (D := D) (i := i) (g := (row M D sq n P).gA) (o := (row M D sq n P).o)
    (ec := (row M D sq n P).ec) (σ := (row M D sq n P).σ M share i) d gA0 o0 ec0 σ0 Af fin.aof kept.two_min
    kept.mag2 (kept.m13A share hs)
  change ((row M D sq n P).A M D share i).val ≤ _ at Ab
  have k1D : (0 : ℝ) ≤ (((n * D.m : ℕ) : ℝ) - 1) ^ 2 := sq_nonneg _
  have rho_eq : X.rho p = D.L0.val * (X.t p * X.Q p) / X.s p := by
    rw [eq_div_iff s0.ne', pb.geometry]; ring
  have rhoq : ∀ j : ℝ, (((n * D.m : ℕ) : ℝ) - j) ^ 2 / X.rho p ^ 2
      = (((n * D.m : ℕ) : ℝ) - j) ^ 2 / (X.t p * X.Q p) ^ 2 * X.s p ^ 2 / D.L0.val ^ 2 := by
    intro j
    have h2 : D.L0.val ≠ 0 := L0p.ne'
    have h3 : X.t p ≠ 0 := t0.ne'
    have h4 : X.s p ≠ 0 := s0.ne'
    have h5 : X.Q p ≠ 0 := Q0.ne'
    rw [rho_eq]; field_simp
  rw [← rhoq 1] at ole
  rw [← rhoq 2] at ecle
  have e0 : 0 ≤ X.e p := by
    have h : 0 ≤ (D.eOm i).val := by
      have o3f : ((row M D sq n P).o i).IsFin := by
        have aof' := fin.aof
        unfold Aom at aof'
        exact (add_rn_isFin_args M (sub_rn_isFin_args M aof').1).2
      have o2f := div_rn_isFin_left M o3f
      have o1f := (mul_rn_isFin_args M o2f).1
      have eomf := (mul_rn_isFin_args M o1f).1
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin eomf
      rw [ev] at eomle ⊢
      exact eomle
    exact h.trans pb.e_le
  have lam0 := d.lam_nonneg
  have lamle : X.lam p ≤ (1 + 14 * u) * (D.lam i).val := by
    have h13 : (0 : ℝ) < 1 - 13 * u := by unfold u; norm_num
    have k : 1 ≤ (1 + 14 * u) * (1 - 13 * u) := by unfold u; norm_num
    refine le_of_mul_le_mul_left ?_ h13
    refine pb.lam.trans ?_
    have h := mul_le_mul_of_nonneg_right k lam0
    rw [one_mul] at h
    exact h.trans (le_of_eq (by ring))
  set oh := ((row M D sq n P).o i).val with hoh
  set eh := ((row M D sq n P).ec i).val with heh
  set eK := X.e p * ((((n * D.m : ℕ) : ℝ) - 1) ^ 2 / X.rho p ^ 2) with heK
  set hK := X.h p * ((((n * D.m : ℕ) : ℝ) - 2) ^ 2 / X.rho p ^ 2) with hhK
  have eK0 : 0 ≤ eK := mul_nonneg e0 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hK0 : 0 ≤ hK := mul_nonneg pb.h_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have inv40 : ∀ a b : ℝ, 0 ≤ b → a ≤ (1 + 40 * u) * b → a - 40 * u * a ≤ b := fun a b b0 h =>
    shrink (mul_nonneg (by norm_num) u0) (by unfold u; norm_num) b0 h
  have olo := inv40 oh eK eK0 ole
  have eclo := inv40 eh hK hK0 ecle
  have Ale : ((row M D sq n P).A M D share i).val
      ≤ formA (X.h p) (X.e p) (X.aw p) (X.as p) (X.lam p) (X.gp p) (X.rho p) ell c0 c1 0 (n * D.m)
        - ((row M D sq n P).σ M share i).val := by
    have ch00 := d.ch0_nonneg
    have ch10 := d.ch1_nonneg
    set Xo := (D.aOm i).val - (D.lam i).val + oh - (D.ch0 i).val with hXo
    have inner : Xo - 14 * u * (D.lam i).val - 40 * u * oh ≤ X.aw p - X.lam p - c0 + eK := by
      rw [hXo]; linarith only [pb.aw_le, cn.c0_le, olo, lamle]
    have mn : min Xo 0 - 14 * u * (D.lam i).val - 40 * u * oh ≤ min (X.aw p - X.lam p - c0 + eK) 0 := by
      have a1 : 0 ≤ 14 * u * (D.lam i).val := mul_nonneg (by linarith) lam0
      have a2 : 0 ≤ 40 * u * oh := mul_nonneg (by linarith) o0
      refine le_min ?_ ?_
      · linarith only [min_le_left Xo 0, inner]
      · linarith only [min_le_right Xo 0, a1, a2]
    have gAA : (row M D sq n P).gA i = gA M D sq P.s2a i := rfl
    rw [gAA] at Ab
    unfold formA
    rw [← heK, ← hhK]
    have T1 : 0 ≤ u * |(D.aS i).val| := mul_nonneg u0 (abs_nonneg _)
    have T2 : 0 ≤ u * (gA M D sq P.s2a i).val := mul_nonneg u0 gA0
    have T3 : 0 ≤ u * (D.ch1 i).val := mul_nonneg u0 ch10
    have T4 : 0 ≤ u * |(D.aOm i).val| := mul_nonneg u0 (abs_nonneg _)
    have T5 : 0 ≤ u * (D.lam i).val := mul_nonneg u0 lam0
    have T6 : 0 ≤ u * oh := mul_nonneg u0 o0
    have T7 : 0 ≤ u * (D.ch0 i).val := mul_nonneg u0 ch00
    have T8 : 0 ≤ u * eh := mul_nonneg u0 ec0
    have T9 : 0 ≤ u * ((row M D sq n P).σ M share i).val := mul_nonneg u0 σ0
    linarith only [Ab, mn, pb.as_le, gAge, cn.c1_le, eclo, T1, T2, T3, T4, T5, T6, T7, T8, T9]
  -- the other gradient term and `far_charge`
  set scale := (D.L0.val / X.s p) ^ 2 with hscale
  have scale0 : 0 ≤ scale := sq_nonneg _
  obtain ⟨gB0, gBge⟩ := gradB_bound M good kept d C pb cn gBf
  obtain ⟨far0, farle⟩ := far_bound M good kept d C pb cn farf
  change scale * _ ≤ _ at gBge
  change scale * c2 ≤ _ at farle
  have farge : (far M D P.sf2c i).val ≥ 0 ∧ scale * c2 ≤ (1 + 40 * u) * (far M D P.sf2c i).val := ⟨far0, farle⟩
  -- the margins of `B`
  have τ0 : 0 ≤ (M.mul_rn ((row M D sq n P).σ M share i) ((row M D sq n P).k1 i)).val :=
    val_mul_nonneg M τf σ0 k10
  have Bb := B_bound M (D := D) (i := i) (g := (row M D sq n P).gB) (f := (row M D sq n P).far)
    (k1 := (row M D sq n P).k1) (σ := (row M D sq n P).σ M share i) gB0 farge.1 τ0 sqpos.le C.omega_nonneg Bf
    (kept.m13B share hs)
  change ((row M D sq n P).B M D share i).val ≤ _ at Bb
  set K1 := (((n * D.m : ℕ) : ℝ) - 1) ^ 2 / (X.t p * X.Q p) ^ 2 with hK1
  have K10 : 0 ≤ K1 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  set β := X.B p - scale * (Real.sqrt (7 / 2) / 2 * X.gp p / ell) - scale * c2
    + ((row M D sq n P).σ M share i).val * K1 with hβ
  have Bleβ : ((row M D sq n P).B M D share i).val ≤ β := by
    have τle : (M.mul_rn ((row M D sq n P).σ M share i) ((row M D sq n P).k1 i)).val
        ≤ (1 + 14 * u) * (((row M D sq n P).σ M share i).val * K1) := by
      have h := m_hi M (kept.τ share hs) τf (x := ((row M D sq n P).σ M share i).val) (y := (1 + 12 * u) * K1) le_rfl
        k1le σ0 k10
      have k : (1 + u) * (1 + 12 * u) ≤ 1 + 14 * u := by unfold u; norm_num
      have h' := mul_le_mul_of_nonneg_right k (mul_nonneg σ0 K10)
      refine h.trans (le_trans (le_of_eq (by ring)) h')
    have τlo : (M.mul_rn ((row M D sq n P).σ M share i) ((row M D sq n P).k1 i)).val
        - 14 * u * (M.mul_rn ((row M D sq n P).σ M share i) ((row M D sq n P).k1 i)).val
        ≤ ((row M D sq n P).σ M share i).val * K1 :=
      shrink (mul_nonneg (by norm_num) u0) (by unfold u; norm_num) (mul_nonneg σ0 K10) τle
    have gBB : (row M D sq n P).gB i = gB M D sq i := rfl
    have farB : (row M D sq n P).far i = far M D P.sf2c i := rfl
    rw [gBB, farB] at Bb
    have T1 : 0 ≤ u * |(D.B i).val| := mul_nonneg u0 (abs_nonneg _)
    have T2 : 0 ≤ u * (gB M D sq i).val := mul_nonneg u0 gB0
    have T3 : 0 ≤ u * (far M D P.sf2c i).val := mul_nonneg u0 farge.1
    have T4 : 0 ≤ u * (M.mul_rn ((row M D sq n P).σ M share i) ((row M D sq n P).k1 i)).val := mul_nonneg u0 τ0
    rw [hβ]
    linarith only [Bb, pb.B_le, gBge, farge.2, τlo, T1, T2, T3, T4]
  -- the charge, the cross term and the test
  have B'le := charge_bound M good kept d C pb b_nonneg hs fin Bleβ dd0 ddb
  change _ ≤ β - scale * dd at B'le
  have crge := cross_bound M good kept d C pb fin
  change 7 / 2 * (scale * X.g0 p ^ 2) ≤ _ at crge
  set need := scale * X.g0 p ^ 2 with hneed
  have cr0 : 0 ≤ (cross M D P.c72 P.g2 P.slo2 P.inner i).val :=
    le_trans (mul_nonneg (by norm_num) (mul_nonneg scale0 (sq_nonneg _))) crge
  obtain ⟨A0, B'0, test⟩ := test_values M kept hs fin passed cr0
  set Av := (row M D sq n P).A M D share i with hAv
  set Bqv := (row M D sq n P).B M D share i with hBqv
  set ch := charge M b (V M D P.sf2v i) with hch
  have ch0' : True := trivial
  -- (P)
  set inv := (X.s p / D.L0.val) ^ 2 with hinv
  have inv0 : 0 ≤ inv := sq_nonneg _
  have cancel : inv * scale = 1 := by
    rw [hinv, hscale, ← mul_pow]
    have h2 : D.L0.val ≠ 0 := L0p.ne'
    have h4 : X.s p ≠ 0 := s0.ne'
    field_simp
  set σv := ((row M D sq n P).σ M share i).val with hσv
  have Vσ : formV (inv * X.B p - dd) (X.gp p) ell c2 + σv * ((((n * D.m : ℕ) : ℝ) - 1) ^ 2 / X.rho p ^ 2)
      = inv * (β - scale * dd) := by
    have e1 : inv * (β - scale * dd) = inv * X.B p - (inv * scale) * (Real.sqrt (7 / 2) / 2 * X.gp p / ell)
        - (inv * scale) * c2 + inv * (σv * K1) - (inv * scale) * dd := by rw [hβ]; ring
    have e2 : σv * ((((n * D.m : ℕ) : ℝ) - 1) ^ 2 / X.rho p ^ 2) = inv * (σv * K1) := by
      rw [rhoq 1, ← hK1, hinv]; ring
    rw [e1, cancel, e2]
    unfold formV
    ring
  have VB : inv * (Bch M Bqv ch).val ≤ inv * (β - scale * dd) := mul_le_mul_of_nonneg_left B'le inv0
  have VB0 : 0 ≤ inv * (Bch M Bqv ch).val := mul_nonneg inv0 B'0
  refine ⟨pb.h_nonneg, e0, σ0, ?_, ?_, ?_⟩
  · linarith
  · rw [Vσ]; exact VB0.trans VB
  · rw [Vσ]
    have h1 : 7 / 2 * X.g0 p ^ 2 = inv * (7 / 2 * need) := by
      have e : inv * (7 / 2 * need) = (inv * scale) * (7 / 2 * X.g0 p ^ 2) := by rw [hneed]; ring
      rw [e, cancel, one_mul]
    have h2 : inv * (7 / 2 * need) ≤ inv * (4 * Av.val * (Bch M Bqv ch).val) :=
      mul_le_mul_of_nonneg_left (crge.trans test) inv0
    have Aσ : Av.val ≤ formA (X.h p) (X.e p) (X.aw p) (X.as p) (X.lam p) (X.gp p) (X.rho p) ell c0 c1 0 (n * D.m)
        - σv := Ale
    have h3 : Av.val * (inv * (Bch M Bqv ch).val)
        ≤ (formA (X.h p) (X.e p) (X.aw p) (X.as p) (X.lam p) (X.gp p) (X.rho p) ell c0 c1 0 (n * D.m) - σv)
          * (inv * (β - scale * dd)) :=
      mul_le_mul Aσ VB VB0 (A0.trans Aσ)
    rw [h1]
    refine h2.trans ?_
    have e : inv * (4 * Av.val * (Bch M Bqv ch).val) = 4 * (Av.val * (inv * (Bch M Bqv ch).val)) := by ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)

/-- The point lies in the mesh cell `i`, as far as the corners of the cell say. -/
def InCell (D : Data ι) (i : ι) (rho z : ℝ) : Prop :=
  (D.rhoLow i).IsFin ∧ (D.rhoLow i).val ≤ rho ∧
  (D.rhoHigh i = .posInf ∨ (D.rhoHigh i).IsFin ∧ rho ≤ (D.rhoHigh i).val) ∧
  (D.zLow i).IsFin ∧ (D.zLow i).val ≤ z ∧
  (D.zHigh i = .posInf ∨ (D.zHigh i).IsFin ∧ z ≤ (D.zHigh i).val)

private lemma fle_of {a b : Float64Val} (ha : a.IsFin) {x : ℝ} (ax : a.val ≤ x)
    (hb : b = .posInf ∨ b.IsFin ∧ x ≤ b.val) : NSOrbit.Rnd3a.fle a b = true := by
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin ha
  rcases hb with rfl | ⟨bf, xb⟩
  · simp [NSOrbit.Rnd3a.fle, NSOrbit.Rnd3a.flt]
  · obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin bf
    have vw : v ≤ w := le_trans ax xb
    rcases lt_or_eq_of_le vw with h | h
    · simp [NSOrbit.Rnd3a.fle, NSOrbit.Rnd3a.flt, h]
    · subst h
      simp [NSOrbit.Rnd3a.fle]

/-- Every point of the rectangle that lies in some mesh cell lies in a cell of the block. -/
theorem covered (D : Data ι) (R : Rect) (R1 : R.r1.IsFin) (R2 : R.r2.IsFin) (Za : R.za.IsFin) (Zb : R.zb.IsFin)
    {rho z : ℝ} (inR : R.r1.val ≤ rho ∧ rho ≤ R.r2.val ∧ R.za.val ≤ z ∧ z ≤ R.zb.val)
    (mesh : ∃ i ∈ D.cells, InCell D i rho z) : ∃ i ∈ block D R, InCell D i rho z := by
  classical
  obtain ⟨i, ic, h⟩ := mesh
  refine ⟨i, Finset.mem_filter.2 ⟨ic, ?_⟩, h⟩
  obtain ⟨lf, lr, hr, zf, lz, hz⟩ := h
  have a : NSOrbit.Rnd3a.fle R.r1 (D.rhoHigh i) = true := fle_of R1 inR.1 hr
  have b : NSOrbit.Rnd3a.fle (D.rhoLow i) R.r2 = true := fle_of lf lr (Or.inr ⟨R2, inR.2.1⟩)
  have c : NSOrbit.Rnd3a.fle R.za (D.zHigh i) = true := fle_of Za inR.2.2.1 hz
  have e : NSOrbit.Rnd3a.fle (D.zLow i) R.zb = true := fle_of zf lz (Or.inr ⟨Zb, inR.2.2.2⟩)
  unfold meets NSOrbit.Rnd5a.meshMeetsRect
  simp [a, b, c, e]

/-- `admissible_charges` for the row `(l_* + 1, l)` with `k = n m` and the rectangle `R`. The result `b` is finite
and `≥ 0`. Every mesh cell of the block has one number `σ ≥ 0` with which (P) holds at **all** points of the cell, for
every `d` in `[0, b]` and every certificate cell containing the point. Every point of the rectangle that lies in the
mesh lies in a cell of the block. `monitors` speaks about the returned `b`: nothing is lost by underflow, and the two
products of `Kept` do not overflow. -/
theorem admissible_charges.contract (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (R : Rect)
    (C : Constants D sq) (nm : 2 ≤ n * D.m) (memory : (n * D.m) ^ 2 < 2 ^ 53)
    (R1 : R.r1.IsFin) (R2 : R.r2.IsFin) (Za : R.za.IsFin) (Zb : R.zb.IsFin)
    (data : ∀ i ∈ block D R, CellData D i)
    (b : Float64Val) (result : b ∈ admissible_charges M D sq n R)
    (monitors : ∀ P : Powers ι, Powers.Good M D sq P → ∀ i ∈ block D R, Kept M D sq n P b i) :
    b.IsFin ∧ 0 ≤ b.val ∧
    (∀ i ∈ block D R, ∃ σ : ℝ, 0 ≤ σ ∧ ∀ {Pt : Type} (X : Exact Pt) (p : Pt), PointBounds D X i p →
      ∀ ell c0 c1 c2 : ℝ, CellNumbers D X i p ell c0 c1 c2 → ∀ d : ℝ, 0 ≤ d → d ≤ b.val →
        PointP (X.h p) (X.e p) (X.aw p) (X.as p) ((X.s p / D.L0.val) ^ 2 * X.B p - d) (X.lam p) (X.gp p) (X.g0 p)
          (X.rho p) ell c0 c1 c2 0 (n * D.m) σ) ∧
    (∀ rho z : ℝ, R.r1.val ≤ rho ∧ rho ≤ R.r2.val ∧ R.za.val ≤ z ∧ z ≤ R.zb.val →
      (∃ i ∈ D.cells, InCell D i rho z) → ∃ i ∈ block D R, InCell D i rho z) := by
  simp only [admissible_charges, Prog.mem_bind, Prog.mem_any, Prog.mem_require, Prog.mem_pure] at result
  obtain ⟨P, good, _, _, _, eom, b', ⟨bf, b0⟩, _, tests, rfl⟩ := result
  refine ⟨bf, b0, fun i hi => ?_, fun rho z inR mesh => covered D R R1 R2 Za Zb inR mesh⟩
  have ic : i ∈ D.cells := by
    classical
    exact (Finset.mem_filter.1 hi).1
  obtain ⟨share, hs, passed⟩ := tests i hi
  have kept := monitors P good i hi
  have σ0 : 0 ≤ ((row M D sq n P).σ M share i).val := by
    by_cases σf : ((row M D sq n P).σ M share i).IsFin
    · exact trial_nonneg M hs σf
    · generalize (row M D sq n P).σ M share i = v at σf ⊢
      cases v with
      | finite _ _ => exact absurd trivial σf
      | posInf => exact le_rfl
      | negInf => exact le_rfl
      | nan => exact le_rfl
  refine ⟨((row M D sq n P).σ M share i).val, σ0, ?_⟩
  intro Pt X p pb ell c0 c1 c2 cn d d0 db
  exact cell M good kept (data i hi) C nm memory (eom i ic) bf b0 hs passed pb cn d0 db

/-- The test of line 122, first half, which a call that returns has passed: the held lower number for `e` is `≥ 0`
on every mesh cell. The caller of `admissible_charges.contract` needs this for `PointBounds.e_le`, because
`coefficient_bounds` claims its bound for `e` only where the held number is `≥ 0`. -/
theorem admissible_charges.e_nonneg (M : ArithModel) (D : Data ι) (sq : Float64Val) (n : ℕ) (R : Rect)
    (b : Float64Val) (result : b ∈ admissible_charges M D sq n R) : ∀ i ∈ D.cells, float64Zero.le (D.eOm i) := by
  simp only [admissible_charges, Prog.mem_bind, Prog.mem_any, Prog.mem_require, Prog.mem_pure] at result
  obtain ⟨_, _, _, _, _, eom, _⟩ := result
  exact eom

/-- The same as the quadratic form of the page: with `|v| ≤ rho |s| / (k - 1)` the form is `≥ 0`. -/
theorem admissible_charges.form {h e aω aS vB lam gp g0 rho ell ch0 ch1 ch2 σ : ℝ} {k : ℕ}
    (p : PointP h e aω aS vB lam gp g0 rho ell ch0 ch1 ch2 0 k σ) (g0_nonneg : 0 ≤ g0) (k_pos : 1 ≤ k)
    (rho_pos : 0 < rho) {Xs Yv : ℝ} (Y_nonneg : 0 ≤ Yv) (X_ge : ((k : ℝ) - 1) * Yv / rho ≤ Xs) :
    0 ≤ formA h e aω aS lam gp rho ell ch0 ch1 0 k * Xs ^ 2 + formV vB gp ell ch2 * Yv ^ 2
      - Real.sqrt (7 / 2) * g0 * Xs * Yv :=
  PointP.form p g0_nonneg k_pos rho_pos Y_nonneg X_ge

/-! ### The hypotheses of the contract can hold together

One mesh cell off the first ring: `s = t = 1/2`, `Q = 1`, the distance to the axis 1, the potentials 0. The range
monitor hypothesis is shown for every result of the powers. The result `1/16` passes the test with the share 0. -/

private lemma fl {x : ℝ} (m e : ℤ) (h : x = (m : ℝ) * (2 : ℝ) ^ e := by norm_num)
    (hm : |m| ≤ 2 ^ 53 - 1 := by norm_num) (h1 : (-1074 : ℤ) ≤ e := by norm_num) (h2 : e ≤ 971 := by norm_num) :
    IsFloat64 x := by
  rw [h]; exact isFloat64_dyadic hm h1 h2

/-- `v` is finite and lies in `[lo, hi]`. -/
private def Btw (v : Float64Val) (lo hi : ℝ) : Prop := v.IsFin ∧ lo ≤ v.val ∧ v.val ≤ hi

private lemma btw_rn (M : ArithModel) {z lo hi : ℝ} (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (h1 : lo ≤ z)
    (h2 : z ≤ hi) : Btw (roundRNVal M.rn M.rn_mem z) lo hi := by
  have a : lo ≤ M.rn z := (rn_of_isFloat64 M flo).symm.le.trans (rn_mono M h1)
  have b : M.rn z ≤ hi := (rn_mono M h2).trans (rn_of_isFloat64 M fhi).le
  have f : (roundRNVal M.rn M.rn_mem z).IsFin :=
    (roundRNVal_isFin_iff M).2 (abs_le.2 ⟨(abs_le.1 flo.2).1.trans a, b.trans (abs_le.1 fhi.2).2⟩)
  refine ⟨f, ?_⟩
  rw [roundRNVal_val M f]
  exact ⟨a, b⟩

private lemma btw_add (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (h1 : lo ≤ al + bl) (h2 : ah + bh ≤ hi) : Btw (M.add_rn a b) lo hi := by
  rw [add_rn_finite M A.1 B.1]
  exact btw_rn M flo fhi (h1.trans (add_le_add A.2.1 B.2.1)) ((add_le_add A.2.2 B.2.2).trans h2)

private lemma btw_sub (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (h1 : lo ≤ al - bh) (h2 : ah - bl ≤ hi) : Btw (M.sub_rn a b) lo hi := by
  rw [sub_rn_finite M A.1 B.1]
  exact btw_rn M flo fhi (h1.trans (sub_le_sub A.2.1 B.2.2)) ((sub_le_sub A.2.2 B.2.1).trans h2)

private lemma btw_mul (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (a0 : 0 ≤ al) (b0 : 0 ≤ bl) (h1 : lo ≤ al * bl) (h2 : ah * bh ≤ hi) :
    Btw (M.mul_rn a b) lo hi := by
  rw [mul_rn_finite M A.1 B.1]
  exact btw_rn M flo fhi (h1.trans (mul_le_mul A.2.1 B.2.1 b0 (a0.trans A.2.1)))
    ((mul_le_mul A.2.2 B.2.2 (b0.trans B.2.1) (a0.trans (A.2.1.trans A.2.2))).trans h2)

private lemma btw_div (M : ArithModel) {a b : Float64Val} {al ah bl bh lo hi : ℝ} (A : Btw a al ah) (B : Btw b bl bh)
    (flo : IsFloat64 lo) (fhi : IsFloat64 hi) (a0 : 0 ≤ al) (b0 : 0 < bl) (h1 : lo ≤ al / bh) (h2 : ah / bl ≤ hi) :
    Btw (M.div_rn a b) lo hi := by
  have bpos : 0 < b.val := lt_of_lt_of_le b0 B.2.1
  rw [div_rn_finite M A.1 B.1 bpos.ne']
  exact btw_rn M flo fhi (h1.trans (div_le_div₀ (a0.trans A.2.1) A.2.1 bpos B.2.2))
    ((div_le_div₀ (a0.trans (A.2.1.trans A.2.2)) A.2.2 b0 B.2.1).trans h2)

private lemma btw_abs {a : Float64Val} {lo hi : ℝ} (A : Btw a lo hi) (h : 0 ≤ lo) : Btw a.abs lo hi := by
  refine ⟨isFin_abs_iff.2 A.1, ?_⟩
  rw [val_abs, abs_of_nonneg (h.trans A.2.1)]
  exact A.2

private lemma val0 {v : Float64Val} (h : Btw v 0 0) : v.val = 0 := le_antisymm h.2.2 h.2.1

private lemma le_of_btw {x y : Float64Val} {al ah bl bh : ℝ} (a : Btw x al ah) (b : Btw y bl bh) (h : ah ≤ bl) :
    x.le y := by
  have k : x.val ≤ y.val := a.2.2.trans (h.trans b.2.1)
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin a.1
  obtain ⟨w, hw, rfl⟩ := exists_finite_of_isFin b.1
  exact k

private lemma quiet0 {x : ℝ} {r : Float64Val} (h : x = 0) : Monitor.small x r = false :=
  (Monitor.small_eq_false _ _).2 fun _ _ => h

private lemma quietB {x lo hi : ℝ} {r : Float64Val} (R : Btw r lo hi) (h : 1 / 2 ^ 100 ≤ lo) :
    Monitor.small x r = false := by
  refine (Monitor.small_eq_false _ _).2 fun _ hs => absurd hs (not_lt.2 (le_trans ?_ (le_abs_self _)))
  have e : (2 : ℝ) ^ (-100 : ℤ) = 1 / 2 ^ 100 := by norm_num
  have k : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact (k.trans e.le).trans (h.trans R.2.1)

private lemma inR {y : ℝ} (h0 : y = 0 ∨ 1 / 64 ≤ y) (h1 : y ≤ 64) : InRange y := by
  have y0 : 0 ≤ y := by
    rcases h0 with h | h
    · exact h.ge
    · exact le_trans (by norm_num) h
  refine ⟨h0.imp id fun h => ?_, ?_⟩
  · rw [abs_of_nonneg y0]
    have k : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (k.trans (by norm_num)).trans h
  · rw [abs_of_nonneg y0]
    have k : (10 : ℝ) ^ 100 ≤ omegaMax := ten_pow_100_le_omegaMax
    have k2 : (128 : ℝ) ≤ 10 ^ 100 := by norm_num
    linarith

private lemma inR_of {x : Float64Val} {v : ℝ} (X : Btw x v v) (h0 : v ^ 2 = 0 ∨ 1 / 64 ≤ v ^ 2) (h1 : v ^ 2 ≤ 64) :
    InRange (x.val ^ 2) := by
  rw [le_antisymm X.2.2 X.2.1]; exact inR h0 h1

private lemma btw_rel {q x : Float64Val} {v lo hi : ℝ} (mem : q ∈ Lib.rel x.IsFin sqErr (x.val ^ 2)) (X : Btw x v v)
    (r : InRange (v ^ 2)) (h1 : lo ≤ (1 - sqErr) * v ^ 2) (h2 : (1 + sqErr) * v ^ 2 ≤ hi) : Btw q lo hi := by
  have e : x.val = v := le_antisymm X.2.2 X.2.1
  have h := rel_spec mem X.1 (by rw [e]; exact r) (sq_nonneg _)
  rw [e] at h
  exact ⟨h.1, h1.trans h.2.1, h.2.2.trans h2⟩

private noncomputable def halfD : Float64Val := .finite (1 / 2) (fl 1 (-1))

private noncomputable def exb : Float64Val := .finite (1 / 16) (fl 1 (-4))

private noncomputable def exD : Data Unit where
  cells := {()}
  first := fun _ => false
  sLo := fun _ => halfD
  sUp := fun _ => halfD
  tUp := fun _ => halfD
  invT := fun _ => float64Two
  Qup := fun _ => float64One
  rhoLow := fun _ => float64Zero
  rhoHigh := fun _ => float64One
  zLow := fun _ => float64Zero
  zHigh := fun _ => float64One
  lam := fun _ => float64Zero
  gradFirst := fun _ => float64Zero
  gradSup := fun _ => float64Zero
  g0 := fun _ => float64Zero
  sgb := fun _ => float64Zero
  ellLo := fun _ => float64One
  ellHi := fun _ => float64One
  ch0 := fun _ => float64Zero
  ch1 := fun _ => float64Zero
  ch2 := fun _ => float64Zero
  eC := fun _ => float64Zero
  eOm := fun _ => float64Zero
  aOm := fun _ => float64Zero
  aS := fun _ => float64One
  B := fun _ => float64One
  L0 := float64One
  L0sq := float64One
  H := float64One
  omega1 := float64Zero
  m := 2
  lStar := 0

private noncomputable def exR : Rect := ⟨float64Zero, float64One, float64Zero, float64One⟩

private noncomputable def exX : Exact Unit where
  rho := fun _ => 1
  z := fun _ => 0
  s := fun _ => 1 / 2
  t := fun _ => 1 / 2
  Q := fun _ => 1
  lam := fun _ => 0
  gp := fun _ => 0
  g0 := fun _ => 0
  h := fun _ => 0
  e := fun _ => 0
  aw := fun _ => 0
  as := fun _ => 1
  B := fun _ => 1

private lemma example_numbers (M : ArithModel) (P : Powers Unit) (good : Powers.Good M exD float64Two P) :
    Kept M exD float64Two 1 P exb () ∧
    holds M ((row M exD float64Two 1 P).A M exD 0 ()) ((row M exD float64Two 1 P).B M exD 0 ()) exb
      (V M exD P.sf2v ()) (cross M exD P.c72 P.g2 P.slo2 P.inner ()) := by
  have z : IsFloat64 (0 : ℝ) := fl 0 0
  have o : IsFloat64 (1 : ℝ) := fl 1 0
  have b0 : Btw float64Zero 0 0 := ⟨trivial, le_rfl, le_rfl⟩
  have b1 : Btw float64One 1 1 := ⟨trivial, le_rfl, le_rfl⟩
  have b2 : Btw float64Two 2 2 := ⟨trivial, le_rfl, le_rfl⟩
  have bh : Btw halfD (1 / 2) (1 / 2) := ⟨trivial, le_rfl, le_rfl⟩
  have bb : Btw exb (1 / 16) (1 / 16) := ⟨trivial, le_rfl, le_rfl⟩
  -- line 94
  have l32 : Btw (lit M (3 / 2)) (3 / 2) (3 / 2) := btw_rn M (fl 3 (-1)) (fl 3 (-1)) le_rfl le_rfl
  have p32 : Btw (M.mul_rn (lit M (3 / 2)) float64One) (3 / 2) (3 / 2) :=
    btw_mul M l32 b1 (fl 3 (-1)) (fl 3 (-1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have den : Btw (M.add_rn (M.mul_rn (lit M (3 / 2)) float64One) float64One) (5 / 2) (5 / 2) :=
    btw_add M p32 b1 (fl 5 (-1)) (fl 5 (-1)) (by norm_num) (by norm_num)
  have fS : Btw (farS M exD) (1 / 4) (1 / 2) :=
    btw_div M b1 den (fl 1 (-2)) (fl 1 (-1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsf : sf M exD () = halfD := by
    have n1 : ¬ (halfD = .nan ∨ farS M exD = .nan) := by
      rintro (h | h)
      · cases h
      · have k := fS.1; rw [h] at k; exact k
    have n2 : ¬ halfD.lt (farS M exD) := by
      obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin fS.1
      have k := fS.2.2
      rw [ev] at k ⊢
      exact not_lt.2 (show v ≤ 1 / 2 from k)
    change npMax halfD (farS M exD) = halfD
    unfold npMax
    rw [if_neg n1, if_neg n2]
  have sfb : Btw (sf M exD ()) (1 / 2) (1 / 2) := by rw [hsf]; exact bh
  have so : Btw (sOne exD ()) 1 1 := b1
  -- the powers
  have c72 : Btw P.c72 2 8 := btw_rel good.c72 b2 (inR (Or.inr (by norm_num)) (by norm_num))
    (by unfold sqErr u; norm_num) (by unfold sqErr u; norm_num)
  have quarter : ∀ {q x : Float64Val}, q ∈ Lib.rel x.IsFin sqErr (x.val ^ 2) → Btw x (1 / 2) (1 / 2) →
      Btw q (15 / 64) (17 / 64) := fun mem X =>
    btw_rel mem X (inR (Or.inr (by norm_num)) (by norm_num)) (by unfold sqErr u; norm_num)
      (by unfold sqErr u; norm_num)
  have nought : ∀ {q x : Float64Val}, q ∈ Lib.rel x.IsFin sqErr (x.val ^ 2) → Btw x 0 0 → Btw q 0 0 :=
    fun mem X => btw_rel mem X (inR (Or.inl (by norm_num)) (by norm_num)) (by norm_num) (by norm_num)
  have s2v : Btw (P.sf2v ()) (15 / 64) (17 / 64) := quarter (good.sf2v ()) sfb
  have s2c : Btw (P.sf2c ()) (15 / 64) (17 / 64) := quarter (good.sf2c ()) sfb
  have s2a : Btw (P.s2a ()) (15 / 64) (17 / 64) := quarter (good.s2a ()) bh
  have s2b : Btw (P.s2b ()) (15 / 64) (17 / 64) := quarter (good.s2b ()) bh
  have slo2 : Btw (P.slo2 ()) (1 / 2) 2 := btw_rel (good.slo2 ()) so (inR (Or.inr (by norm_num)) (by norm_num))
    (by unfold sqErr u; norm_num) (by unfold sqErr u; norm_num)
  have g2 : Btw (P.g2 ()) 0 0 := nought (good.g2 ()) b0
  -- lines 97-101
  have bm1 : Btw (M.mul_rn (P.s2b ()) float64Zero) 0 0 :=
    btw_mul M s2b b0 z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have bm2 : Btw (M.mul_rn (M.mul_rn (P.s2b ()) float64Zero) float64Two) 0 0 :=
    btw_mul M bm1 b2 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have base : Btw (crossBase M exD P.s2b ()) 0 0 :=
    btw_div M bm2 b1 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have inner : Btw (P.inner ()) 0 0 := nought (good.inner ()) base
  have tqb : Btw (tq M exD ()) (1 / 2) (1 / 2) :=
    btw_mul M bh b1 (fl 1 (-1)) (fl 1 (-1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have tq1 : Btw (P.tq1 ()) (15 / 64) (17 / 64) := quarter (good.tq1 ()) tqb
  have tq2 : Btw (P.tq2 ()) (15 / 64) (17 / 64) := quarter (good.tq2 ()) tqb
  have slo : Btw (P.slo ()) (15 / 64) (17 / 64) := quarter (good.slo ()) bh
  -- lines 126-130
  have lit1 : Btw (lit M (((1 * exD.m - 1) ^ 2 : ℕ) : ℝ)) 1 1 :=
    btw_rn M o o (by norm_num [exD]) (by norm_num [exD])
  have lit0 : Btw (lit M (((1 * exD.m - 2) ^ 2 : ℕ) : ℝ)) 0 0 :=
    btw_rn M z z (by norm_num [exD]) (by norm_num [exD])
  have k1b : Btw (kSq M (1 * exD.m) 1 P.tq1 ()) 3 5 :=
    btw_div M lit1 tq1 (fl 3 0) (fl 5 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have k2b : Btw (kSq M (1 * exD.m) 2 P.tq2 ()) 0 0 :=
    btw_div M lit0 tq2 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have om1 : Btw (M.mul_rn float64Zero (kSq M (1 * exD.m) 1 P.tq1 ())) 0 0 :=
    btw_mul M b0 k1b z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have om2 : Btw (M.mul_rn (M.mul_rn float64Zero (kSq M (1 * exD.m) 1 P.tq1 ())) (P.slo ())) 0 0 :=
    btw_mul M om1 slo z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have ob : Btw ((row M exD float64Two 1 P).o ()) 0 0 :=
    btw_div M om2 b1 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have eCm : npMax (exD.eC ()) float64Zero = float64Zero := by
    change npMax float64Zero float64Zero = float64Zero
    have n1 : ¬ (float64Zero = .nan ∨ float64Zero = .nan) := by rintro (h | h) <;> cases h
    have n2 : ¬ float64Zero.lt float64Zero := lt_irrefl (0 : ℝ)
    unfold npMax
    rw [if_neg n1, if_neg n2]
  have em1 : Btw (M.mul_rn (npMax (exD.eC ()) float64Zero) (kSq M (1 * exD.m) 2 P.tq2 ())) 0 0 := by
    rw [eCm]; exact btw_mul M b0 k2b z z le_rfl le_rfl (by norm_num) (by norm_num)
  have em2 : Btw (M.mul_rn (M.mul_rn (npMax (exD.eC ()) float64Zero) (kSq M (1 * exD.m) 2 P.tq2 ())) (P.slo ())) 0 0 :=
    btw_mul M em1 slo z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have ecb : Btw ((row M exD float64Two 1 P).ec ()) 0 0 :=
    btw_div M em2 b1 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  -- lines 109-110
  have halfb : Btw (half M) (1 / 2) (1 / 2) := btw_rn M (fl 1 (-1)) (fl 1 (-1)) le_rfl le_rfl
  have hkb : Btw (hk M float64Two) 1 1 :=
    btw_mul M halfb b2 o o (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have gm1 : Btw (M.mul_rn (P.s2a ()) float64Zero) 0 0 :=
    btw_mul M s2a b0 z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have gm2 : Btw (M.mul_rn (M.mul_rn (P.s2a ()) float64Zero) float64Two) 0 0 :=
    btw_mul M gm1 b2 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have gb : Btw (gradBound M exD P.s2a ()) 0 0 :=
    btw_div M gm2 b1 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hg : Btw (M.mul_rn (hk M float64Two) (gradBound M exD P.s2a ())) 0 0 :=
    btw_mul M hkb gb z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have gAb : Btw ((row M exD float64Two 1 P).gA ()) 0 0 :=
    btw_mul M hg b1 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hs1 : Btw (M.mul_rn (hk M float64Two) halfD) (1 / 2) (1 / 2) :=
    btw_mul M hkb bh (fl 1 (-1)) (fl 1 (-1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hs2 : Btw (M.mul_rn (M.mul_rn (hk M float64Two) halfD) float64Zero) 0 0 :=
    btw_mul M hs1 b0 z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have gBb : Btw ((row M exD float64Two 1 P).gB ()) 0 0 :=
    btw_div M hs2 b1 z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  -- lines 130-132
  have am1 : Btw (M.sub_rn float64Zero float64Zero) 0 0 := btw_sub M b0 b0 z z (by norm_num) (by norm_num)
  have am2 : Btw (M.add_rn (M.sub_rn float64Zero float64Zero) ((row M exD float64Two 1 P).o ())) 0 0 :=
    btw_add M am1 ob z z (by norm_num) (by norm_num)
  have aom : Btw (Aom M exD (row M exD float64Two 1 P).o ()) 0 0 := btw_sub M am2 b0 z z (by norm_num) (by norm_num)
  have npb : Btw (npMin0 (Aom M exD (row M exD float64Two 1 P).o ())) 0 0 := by
    have h := npMin0_fin aom.1
    rw [val0 aom, min_self] at h
    exact ⟨h.1, h.2.ge, h.2.le⟩
  have twob : Btw (M.mul_rn float64Two (npMin0 (Aom M exD (row M exD float64Two 1 P).o ()))) 0 0 :=
    btw_mul M b2 npb z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have r1 : Btw (M.sub_rn float64One ((row M exD float64Two 1 P).gA ())) 1 1 :=
    btw_sub M b1 gAb o o (by norm_num) (by norm_num)
  have r2 : Btw (M.sub_rn (M.sub_rn float64One ((row M exD float64Two 1 P).gA ())) float64Zero) 1 1 :=
    btw_sub M r1 b0 o o (by norm_num) (by norm_num)
  have r3 := btw_add M r2 twob o o (by norm_num) (by norm_num)
  have room : Btw ((row M exD float64Two 1 P).roomA ()) 1 1 := btw_add M r3 ecb o o (by norm_num) (by norm_num)
  have fz : far M exD P.sf2c () = float64Zero := by
    have n : ¬ float64Zero.lt (exD.ch2 ()) := lt_irrefl (0 : ℝ)
    unfold far
    rw [if_neg n]
  have farb : Btw ((row M exD float64Two 1 P).far ()) 0 0 := by
    change Btw (far M exD P.sf2c ()) 0 0
    rw [fz]; exact b0
  have rB1 : Btw (M.sub_rn float64One ((row M exD float64Two 1 P).gB ())) 1 1 :=
    btw_sub M b1 gBb o o (by norm_num) (by norm_num)
  have roomB' : Btw ((row M exD float64Two 1 P).roomB ()) 1 1 :=
    btw_sub M rB1 farb o o (by norm_num) (by norm_num)
  -- the constants of lines 141-156
  have h11 : Btw (c11 M) (1 / 2 ^ 45) (1 / 2 ^ 10) :=
    btw_rn M (fl 1 (-45)) (fl 1 (-10)) (by norm_num) (by norm_num)
  have h13 : Btw (c13 M) (1 / 2 ^ 45) (1 / 2 ^ 10) :=
    btw_rn M (fl 1 (-45)) (fl 1 (-10)) (by norm_num) (by norm_num)
  have U : Btw (UPWARD M) 1 (65 / 64) := btw_add M b1 h11 o (fl 65 (-6)) (by norm_num) (by norm_num)
  have q1 : Btw (M.div_rn float64One (P.sf2v ())) 3 5 :=
    btw_div M b1 s2v (fl 3 0) (fl 5 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Vb : Btw (V M exD P.sf2v ()) 3 6 :=
    btw_mul M q1 U (fl 3 0) (fl 6 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have bvb : Btw (M.mul_rn exb (V M exD P.sf2v ())) (3 / 16) (3 / 8) :=
    btw_mul M bb Vb (fl 3 (-4)) (fl 3 (-3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have chb : Btw (charge M exb (V M exD P.sf2v ())) (3 / 16) (1 / 2) :=
    btw_mul M bvb U (fl 3 (-4)) (fl 1 (-1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have cm : Btw (M.mul_rn P.c72 (P.inner ())) 0 0 :=
    btw_mul M c72 inner z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have crb : Btw (cross M exD P.c72 P.g2 P.slo2 P.inner ()) 0 0 :=
    btw_mul M cm U z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have crUb : Btw (M.mul_rn (cross M exD P.c72 P.g2 P.slo2 P.inner ()) (UPWARD M)) 0 0 :=
    btw_mul M crb U z z le_rfl (by norm_num) (by norm_num) (by norm_num)
  have aSa : Btw float64One.abs 1 1 := btw_abs b1 (by norm_num)
  have aOa : Btw float64Zero.abs 0 0 := btw_abs b0 le_rfl
  have kk1 : Btw (M.add_rn float64Zero.abs float64Zero) 0 0 := btw_add M aOa b0 z z (by norm_num) (by norm_num)
  have kk2 : Btw (M.add_rn (M.add_rn float64Zero.abs float64Zero) ((row M exD float64Two 1 P).o ())) 0 0 :=
    btw_add M kk1 ob z z (by norm_num) (by norm_num)
  have Kk : Btw (M.add_rn (M.add_rn (M.add_rn float64Zero.abs float64Zero) ((row M exD float64Two 1 P).o ()))
      float64Zero) 0 0 := btw_add M kk2 b0 z z (by norm_num) (by norm_num)
  have K2 := btw_mul M b2 Kk z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have p1 := btw_add M aSa gAb o o (by norm_num) (by norm_num)
  have p2 := btw_add M p1 b0 o o (by norm_num) (by norm_num)
  have p3 := btw_add M p2 K2 o o (by norm_num) (by norm_num)
  have p4 := btw_add M p3 ecb o o (by norm_num) (by norm_num)
  have ss : Btw (M.add_rn float64One.abs float64Zero.abs) 1 1 := btw_add M aSa aOa o o (by norm_num) (by norm_num)
  have ss1 : Btw (M.add_rn (M.add_rn float64One.abs float64Zero.abs) float64One) 2 2 :=
    btw_add M ss b1 (fl 2 0) (fl 2 0) (by norm_num) (by norm_num)
  have wA : Btw (M.mul_rn (c11 M) (M.add_rn (M.add_rn float64One.abs float64Zero.abs) float64One)) 0 (1 / 256) :=
    btw_mul M h11 ss1 z (fl 1 (-8)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lit1' : Btw (lit M ((exD.lStar + 1 : ℕ) : ℝ)) 1 1 := btw_rn M o o (by norm_num [exD]) (by norm_num [exD])
  have lw1 : Btw (M.mul_rn float64One (lit M ((exD.lStar + 1 : ℕ) : ℝ))) 1 1 :=
    btw_mul M b1 lit1' o o (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lwb : Btw (lw M exD) 0 0 := btw_mul M lw1 b0 z z (by norm_num) le_rfl (by norm_num) (by norm_num)
  have bl : Btw (M.add_rn float64One.abs (lw M exD)) 1 1 := btw_add M aSa lwb o o (by norm_num) (by norm_num)
  have wB : Btw (M.mul_rn (c11 M) (M.add_rn float64One.abs (lw M exD))) 0 (1 / 256) :=
    btw_mul M h11 bl z (fl 1 (-8)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have mB1 := btw_add M aSa gBb o o (by norm_num) (by norm_num)
  have mB2 := btw_add M mB1 farb o o (by norm_num) (by norm_num)
  have fourb : Btw (four M) 4 4 := ⟨(four_value M).1, (four_value M).2.ge, (four_value M).2.le⟩
  -- every share
  have per : ∀ share ∈ shares,
      (Btw ((row M exD float64Two 1 P).σ M share ()) 0 0 ∨
        Btw ((row M exD float64Two 1 P).σ M share ()) (1 / 8) (15 / 16)) ∧
      Btw (M.mul_rn (c13 M) (magA M exD (row M exD float64Two 1 P).gA (row M exD float64Two 1 P).o
        (row M exD float64Two 1 P).ec ((row M exD float64Two 1 P).σ M share ()) ())) (1 / 2 ^ 45) (1 / 256) ∧
      Btw (M.mul_rn (c13 M) (magB M exD (row M exD float64Two 1 P).gB (row M exD float64Two 1 P).far
        (row M exD float64Two 1 P).k1 ((row M exD float64Two 1 P).σ M share ()) ())) (1 / 2 ^ 45) (1 / 128) ∧
      Btw (M.mul_rn (c13 M) (M.add_rn ((row M exD float64Two 1 P).B M exD share ()).abs
        (charge M exb (V M exD P.sf2v ())))) (1 / 2 ^ 46) (1 / 128) ∧
      Btw ((row M exD float64Two 1 P).A M exD share ()) (1 / 32) 1 ∧
      Btw (Bch M ((row M exD float64Two 1 P).B M exD share ()) (charge M exb (V M exD P.sf2v ()))) (1 / 8) 6 ∧
      Btw (M.mul_rn (four M) ((row M exD float64Two 1 P).A M exD share ())) (1 / 8) 4 ∧
      Btw (M.mul_rn (M.mul_rn (four M) ((row M exD float64Two 1 P).A M exD share ()))
        (Bch M ((row M exD float64Two 1 P).B M exD share ()) (charge M exb (V M exD P.sf2v ())))) (1 / 64) 32 := by
    intro share hs
    have hl : Btw (lit M share) 0 0 ∨ Btw (lit M share) (1 / 8) (15 / 16) := by
      unfold shares at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with h | h | h | h | h | h <;> subst h
      · exact Or.inl (btw_rn M z z le_rfl le_rfl)
      all_goals exact Or.inr (btw_rn M (fl 1 (-3)) (fl 15 (-4)) (by norm_num) (by norm_num))
    have nr : npMax ((row M exD float64Two 1 P).roomA ()) float64Zero = (row M exD float64Two 1 P).roomA () := by
      have n1 : ¬ ((row M exD float64Two 1 P).roomA () = .nan ∨ float64Zero = .nan) := by
        rintro (h | h)
        · have k := room.1; rw [h] at k; exact k
        · cases h
      have n2 : ¬ ((row M exD float64Two 1 P).roomA ()).lt float64Zero := by
        obtain ⟨v, hv, ev⟩ := exists_finite_of_isFin room.1
        have k := room.2.1
        rw [ev] at k ⊢
        exact not_lt.2 (show (0 : ℝ) ≤ v from le_trans zero_le_one k)
      unfold npMax
      rw [if_neg n1, if_neg n2]
    have σb : Btw ((row M exD float64Two 1 P).σ M share ()) 0 0 ∨
        Btw ((row M exD float64Two 1 P).σ M share ()) (1 / 8) (15 / 16) := by
      change Btw (M.mul_rn (lit M share) (npMax ((row M exD float64Two 1 P).roomA ()) float64Zero)) 0 0 ∨
        Btw (M.mul_rn (lit M share) (npMax ((row M exD float64Two 1 P).roomA ()) float64Zero)) (1 / 8) (15 / 16)
      rw [nr]
      rcases hl with h | h
      · exact Or.inl (btw_mul M h room z z le_rfl (by norm_num) (by norm_num) (by norm_num))
      · exact Or.inr (btw_mul M h room (fl 1 (-3)) (fl 15 (-4)) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num))
    have σ01 : Btw ((row M exD float64Two 1 P).σ M share ()) 0 (15 / 16) := by
      rcases σb with h | h
      · exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩
      · exact ⟨h.1, le_trans (by norm_num) h.2.1, h.2.2⟩
    have magAb : Btw (magA M exD (row M exD float64Two 1 P).gA (row M exD float64Two 1 P).o
        (row M exD float64Two 1 P).ec ((row M exD float64Two 1 P).σ M share ()) ()) 1 2 :=
      btw_add M p4 σ01 o (fl 2 0) (by norm_num) (by norm_num)
    have mA : Btw (M.mul_rn (c13 M) (magA M exD (row M exD float64Two 1 P).gA (row M exD float64Two 1 P).o
        (row M exD float64Two 1 P).ec ((row M exD float64Two 1 P).σ M share ()) ())) (1 / 2 ^ 45) (1 / 256) :=
      btw_mul M h13 magAb (fl 1 (-45)) (fl 1 (-8)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have x1 := btw_sub M room σ01 (lo := 1 / 16) (hi := 1) (fl 1 (-4)) o (by norm_num) (by norm_num)
    have x2 := btw_sub M x1 wA (lo := 15 / 256) (hi := 1) (fl 15 (-8)) o (by norm_num) (by norm_num)
    have Ab : Btw ((row M exD float64Two 1 P).A M exD share ()) (1 / 32) 1 :=
      btw_sub M x2 mA (fl 1 (-5)) o (by norm_num) (by norm_num)
    have τb : Btw (M.mul_rn ((row M exD float64Two 1 P).σ M share ()) ((row M exD float64Two 1 P).k1 ())) 0 5 :=
      btw_mul M σ01 k1b z (fl 5 0) le_rfl (by norm_num) (by norm_num) (by norm_num)
    have magBb : Btw (magB M exD (row M exD float64Two 1 P).gB (row M exD float64Two 1 P).far
        (row M exD float64Two 1 P).k1 ((row M exD float64Two 1 P).σ M share ()) ()) 1 6 :=
      btw_add M mB2 τb o (fl 6 0) (by norm_num) (by norm_num)
    have mBb : Btw (M.mul_rn (c13 M) (magB M exD (row M exD float64Two 1 P).gB (row M exD float64Two 1 P).far
        (row M exD float64Two 1 P).k1 ((row M exD float64Two 1 P).σ M share ()) ())) (1 / 2 ^ 45) (1 / 128) :=
      btw_mul M h13 magBb (fl 1 (-45)) (fl 1 (-7)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have y0 := btw_add M roomB' τb (lo := 1) (hi := 6) o (fl 6 0) (by norm_num) (by norm_num)
    have y1 := btw_sub M y0 wB (lo := 255 / 256) (hi := 6) (fl 255 (-8)) (fl 6 0) (by norm_num) (by norm_num)
    have Bb : Btw ((row M exD float64Two 1 P).B M exD share ()) (3 / 4) 6 :=
      btw_sub M y1 mBb (fl 3 (-2)) (fl 6 0) (by norm_num) (by norm_num)
    have Ba := btw_abs Bb (by norm_num)
    have bc := btw_add M Ba chb (lo := 1 / 2) (hi := 8) (fl 1 (-1)) (fl 8 0) (by norm_num) (by norm_num)
    have mC : Btw (M.mul_rn (c13 M) (M.add_rn ((row M exD float64Two 1 P).B M exD share ()).abs
        (charge M exb (V M exD P.sf2v ())))) (1 / 2 ^ 46) (1 / 128) :=
      btw_mul M h13 bc (fl 1 (-46)) (fl 1 (-7)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have w := btw_sub M Bb chb (lo := 1 / 4) (hi := 6) (fl 1 (-2)) (fl 6 0) (by norm_num) (by norm_num)
    have Bchb : Btw (Bch M ((row M exD float64Two 1 P).B M exD share ()) (charge M exb (V M exD P.sf2v ())))
        (1 / 8) 6 := btw_sub M w mC (fl 1 (-3)) (fl 6 0) (by norm_num) (by norm_num)
    have fA : Btw (M.mul_rn (four M) ((row M exD float64Two 1 P).A M exD share ())) (1 / 8) 4 :=
      btw_mul M fourb Ab (fl 1 (-3)) (fl 4 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have fAB : Btw (M.mul_rn (M.mul_rn (four M) ((row M exD float64Two 1 P).A M exD share ()))
        (Bch M ((row M exD float64Two 1 P).B M exD share ()) (charge M exb (V M exD P.sf2v ())))) (1 / 64) 32 :=
      btw_mul M fA Bchb (fl 1 (-6)) (fl 32 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨σb, mA, mBb, mC, Ab, Bchb, fA, fAB⟩
  have zs : (0 : ℝ) ∈ shares := by simp [shares]
  obtain ⟨_, _, _, _, A0, B0, _, AB0⟩ := per 0 zs
  refine ⟨?_, le_of_btw b0 A0 (by norm_num), le_of_btw b0 B0 (by norm_num), le_of_btw crUb AB0 (by norm_num)⟩
  exact
    { c72_range := inR_of b2 (Or.inr (by norm_num)) (by norm_num)
      sf_range := inR_of sfb (Or.inr (by norm_num)) (by norm_num)
      sUp_range := inR_of bh (Or.inr (by norm_num)) (by norm_num)
      sOne_range := inR_of so (Or.inr (by norm_num)) (by norm_num)
      g_range := inR_of b0 (Or.inl (by norm_num)) (by norm_num)
      base_range := inR_of base (Or.inl (by norm_num)) (by norm_num)
      tq_range := inR_of tqb (Or.inr (by norm_num)) (by norm_num)
      sLo_range := inR_of bh (Or.inr (by norm_num)) (by norm_num)
      far1 := quietB p32 (by norm_num)
      far2 := quietB fS (by norm_num)
      v1 := quietB q1 (by norm_num)
      v2 := quietB Vb (by norm_num)
      grad1 := fun h => by cases h
      grad2 := fun _ => quiet0 (mul_zero _)
      grad3 := fun _ => quiet0 (by rw [show (M.mul_rn (P.s2a ()) (exD.gradSup ())).val = 0 from val0 gm1, zero_mul])
      grad4 := fun _ => quiet0 (by
        rw [show (M.mul_rn (M.mul_rn (P.s2a ()) (exD.gradSup ())) (exD.invT ())).val = 0 from val0 gm2, zero_div])
      base1 := fun _ => quiet0 (mul_zero _)
      base2 := fun _ => quiet0 (by rw [show (M.mul_rn (P.s2b ()) (exD.g0 ())).val = 0 from val0 bm1, zero_mul])
      base3 := fun _ => quiet0 (by
        rw [show (M.mul_rn (M.mul_rn (P.s2b ()) (exD.g0 ())) (exD.invT ())).val = 0 from val0 bm2, zero_div])
      cr1 := fun h => by cases h
      cr2 := fun h => by cases h
      cr3 := quiet0 (by
        change P.c72.val * (P.inner ()).val = 0
        rw [val0 inner, mul_zero])
      cr4 := quiet0 (by
        change (M.mul_rn P.c72 (P.inner ())).val * (UPWARD M).val = 0
        rw [val0 cm, zero_mul])
      hk := quietB hkb (by norm_num)
      gA1 := quiet0 (by rw [val0 gb, mul_zero])
      gA2 := quiet0 (by rw [val0 hg, zero_mul])
      gB1 := quietB hs1 (by norm_num)
      gB2 := quiet0 (mul_zero _)
      gB3 := quiet0 (by
        rw [show (M.mul_rn (M.mul_rn (plane.admissible_charge.hk M float64Two) (exD.sUp ())) (exD.sgb ())).val = 0
          from val0 hs2, zero_div])
      tq := quietB tqb (by norm_num)
      k1 := quietB k1b (by norm_num)
      k2 := quiet0 (by rw [val0 lit0, zero_div])
      o1 := quiet0 (zero_mul _)
      o2 := quiet0 (by
        rw [show (M.mul_rn (exD.eOm ()) (kSq M (1 * exD.m) 1 P.tq1 ())).val = 0 from val0 om1, zero_mul])
      o3 := quiet0 (by
        rw [show (M.mul_rn (M.mul_rn (exD.eOm ()) (kSq M (1 * exD.m) 1 P.tq1 ())) (P.slo ())).val = 0 from val0 om2,
          zero_div])
      ec1 := quiet0 (by rw [val0 k2b, mul_zero])
      ec2 := quiet0 (by rw [val0 em1, zero_mul])
      ec3 := quiet0 (by rw [val0 em2, zero_div])
      far3 := fun h => absurd h (lt_irrefl (0 : ℝ))
      far4 := fun h => absurd h (lt_irrefl (0 : ℝ))
      two_min := quiet0 (by rw [val0 npb, mul_zero])
      mag2 := quiet0 (by
        rw [show (M.add_rn (M.add_rn (M.add_rn (exD.aOm ()).abs (exD.lam ())) ((row M exD float64Two 1 P).o ()))
          (exD.ch0 ())).val = 0 from val0 Kk, mul_zero])
      τ := fun share hs => by
        rcases (per share hs).1 with h | h
        · exact quiet0 (by rw [val0 h, zero_mul])
        · exact quietB (btw_mul M h k1b (lo := 1 / 4) (hi := 5) (fl 1 (-2)) (fl 5 0) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)) (by norm_num)
      m13A := fun share hs => quietB (per share hs).2.1 (by norm_num)
      m13B := fun share hs => quietB (per share hs).2.2.1 (by norm_num)
      bv := quietB bvb (by norm_num)
      bvU := quietB chb (by norm_num)
      m13C := fun share hs => quietB (per share hs).2.2.2.1 (by norm_num)
      crU := quiet0 (by rw [val0 crb, zero_mul])
      fourA := fun share hs => quietB (per share hs).2.2.2.2.2.2.1 (by norm_num)
      fourAB := fun share hs => quietB (per share hs).2.2.2.2.2.2.2 (by norm_num)
      tq_over := fun _ _ => tqb.1
      fourAB_over := fun share hs _ _ => (per share hs).2.2.2.2.2.2.2.1 }

/-- All hypotheses of `admissible_charges.contract` hold together, for every rounding, and with a point of the mesh
cell that has the bounds of `PointBounds` and `CellNumbers`. -/
theorem admissible_charges.hypotheses_hold (M : ArithModel) :
    ∃ (D : Data Unit) (sq : Float64Val) (n : ℕ) (R : Rect) (b : Float64Val),
      Constants D sq ∧ 2 ≤ n * D.m ∧ (n * D.m) ^ 2 < 2 ^ 53 ∧
      (R.r1.IsFin ∧ R.r2.IsFin ∧ R.za.IsFin ∧ R.zb.IsFin) ∧
      (∀ i ∈ block D R, CellData D i) ∧ b ∈ admissible_charges M D sq n R ∧
      (∀ P : Powers Unit, Powers.Good M D sq P → ∀ i ∈ block D R, Kept M D sq n P b i) ∧
      (∃ i ∈ block D R, ∃ (X : Exact Unit) (p : Unit), PointBounds D X i p ∧
        ∃ ell c0 c1 c2 : ℝ, CellNumbers D X i p ell c0 c1 c2) ∧ 0 < b.val := by
  have u0 := u_nonneg
  have nonempty : ∃ i ∈ block exD exR, InCell exD i 1 0 := by
    refine covered exD exR trivial trivial trivial trivial ?_ ⟨(), Finset.mem_singleton_self _, ?_⟩
    · exact ⟨show (0 : ℝ) ≤ 1 from zero_le_one, show (1 : ℝ) ≤ 1 from le_rfl, show (0 : ℝ) ≤ 0 from le_rfl,
        show (0 : ℝ) ≤ 1 from zero_le_one⟩
    · exact ⟨trivial, show (0 : ℝ) ≤ 1 from zero_le_one, Or.inr ⟨trivial, show (1 : ℝ) ≤ 1 from le_rfl⟩, trivial,
        show (0 : ℝ) ≤ 0 from le_rfl, Or.inr ⟨trivial, show (0 : ℝ) ≤ 1 from zero_le_one⟩⟩
  obtain ⟨i, hi, -⟩ := nonempty
  have half0 : (0 : ℝ) < 1 / 2 := by norm_num
  have consts : Constants exD float64Two :=
    { sq_fin := trivial
      sq_nonneg := show (0 : ℝ) ≤ 2 by norm_num
      sq_near := by change 7 / 2 * (1 - 16 * u) ≤ (2 : ℝ) ^ 2; linarith
      L0_fin := trivial
      L0_pos := show (0 : ℝ) < 1 from one_pos
      L0sq_fin := trivial
      L0sq_near := by
        change |(1 : ℝ) - 1 ^ 2| ≤ 8 * u * 1 ^ 2
        rw [one_pow, sub_self, abs_zero]; linarith
      H_nonneg := show (0 : ℝ) ≤ 1 from zero_le_one
      omega_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      H_le := ⟨trivial, show (1 : ℝ) ≤ 2 ^ (300 : ℤ) from one_le_zpow₀ (by norm_num) (by norm_num)⟩
      L0_le := show (1 : ℝ) ≤ 2 ^ (300 : ℤ) from one_le_zpow₀ (by norm_num) (by norm_num) }
  have data : CellData exD () :=
    { sLo_nonneg := half0.le
      sLo_first := fun h => by cases h
      sUp_fin := trivial
      sLo_fin := trivial
      invT_nonneg := show (0 : ℝ) ≤ 2 by norm_num
      lam_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      gradFirst_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      gradFirst_fin := trivial
      gradSup_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      g0_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      sgb_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      ellLo_pos := show (0 : ℝ) < 1 from one_pos
      ellLo_fin := trivial
      ellHi_nonneg := show (0 : ℝ) ≤ 1 from zero_le_one
      ch0_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      ch1_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      ch2_nonneg := show (0 : ℝ) ≤ 0 from le_rfl
      signs := ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩ }
  have point : PointBounds exD exX () () :=
    { s_pos := half0
      t_pos := half0
      Q_pos := show (0 : ℝ) < 1 from one_pos
      geometry := show (1 : ℝ) * (1 / 2) = 1 * (1 / 2) * 1 by norm_num
      s_up := by change (1 - u) * (1 / 2) ≤ (1 / 2 : ℝ); linarith
      s_lo := by change (1 / 2 : ℝ) ≤ (1 + u) * (1 / 2); linarith
      t_up := show (1 / 2 : ℝ) ≤ 1 / 2 from le_rfl
      Q_up := show (1 : ℝ) ≤ 1 from le_rfl
      inv_t := fun _ => by change (1 - u) * (1 / (1 / 2)) ≤ (2 : ℝ); norm_num; linarith
      square := show (1 : ℝ) / (3 / 2 * 1 + 1) ≤ 1 / 2 by norm_num
      lam := by change (1 - 13 * u) * 0 ≤ (0 : ℝ); rw [mul_zero]
      gp_nonneg := le_rfl
      g0_nonneg := le_rfl
      first_ring := fun h => by cases h
      off_ring := fun _ => by
        change (0 : ℝ) ≤ (1 / 2) ^ 3 * 0 / (1 ^ 2 * (1 / 2)) ∧ (0 : ℝ) ≤ (1 / 2) ^ 3 * 0 / (1 ^ 2 * (1 / 2))
        norm_num
      scaled := fun _ => by
        change ((1 : ℝ) / (1 / 2)) ^ 2 * 0 ≤ (1 + 21 * u) * 0
        rw [mul_zero, mul_zero]
      h_le := show (0 : ℝ) ≤ 0 from le_rfl
      h_nonneg := le_rfl
      e_le := show (0 : ℝ) ≤ 0 from le_rfl
      aw_le := show (0 : ℝ) ≤ 0 from le_rfl
      as_le := show (1 : ℝ) ≤ 1 from le_rfl
      B_le := show (1 : ℝ) ≤ 1 from le_rfl }
  have numbers : CellNumbers exD exX () () 2 0 0 0 :=
    { ell_pos := by norm_num
      ell_lo := show (1 : ℝ) ≤ 2 * (1 / 2) by norm_num
      ell_hi := show 2 * (1 / 2) ≤ (1 : ℝ) by norm_num
      c0_nonneg := le_rfl
      c0_le := show (0 : ℝ) ≤ 0 from le_rfl
      c1_nonneg := le_rfl
      c1_le := show (0 : ℝ) ≤ 0 from le_rfl
      c2_nonneg := le_rfl
      c2_le := show (0 : ℝ) ≤ 0 from le_rfl }
  have b0 : (0 : ℝ) < exb.val := show (0 : ℝ) < 1 / 16 by norm_num
  have result : exb ∈ admissible_charges M exD float64Two 1 exR :=
    admissible_charges.exists_result M exD float64Two 1 exR ⟨i, hi⟩
      (fun _ _ => show (0 : ℝ) ≤ 0 from le_rfl) exb trivial b0.le
      (fun P good _ _ => ⟨0, by simp [shares], (example_numbers M P good).2⟩)
  exact ⟨exD, float64Two, 1, exR, exb, consts, by norm_num [exD], by norm_num [exD], ⟨trivial, trivial, trivial, trivial⟩,
    fun _ _ => data, result, fun P good _ _ => (example_numbers M P good).1,
    ⟨i, hi, exX, (), point, 2, 0, 0, 0, numbers⟩, b0⟩

end plane.admissible_charge

#print axioms plane.admissible_charge.admissible_charges.contract
#print axioms plane.admissible_charge.admissible_charges.hypotheses_hold
