import Audit.elimination.numeric
import NSOrbit.Proofs.LapRnd123Main
import NSOrbit.Proofs.Rnd131MainV2

/-!
# The packed front closed: the turn of `eliminate_fronts` from a run of `eliminate_front_packed`

The run of a large front is `NSOrbit.Rnd2aDefs.PackedInput` of the supporting files (it follows `eliminate_front_packed` and
`PackedFront.run` step by step), and `NSOrbit.rnd_123` bounds its rows. Here the data of `eliminate_fronts.PackedData`
are defined from that run, and the inequality that `eliminate_fronts.turn_packed` needs is proved for them.

`eliminate_fronts.PackedFacts` is not derived from the run here; `PackedFacts.lean` derives it from the calls. Its
fields speak of the words of the residuals and ask for upper bounds of the sums `r`; `rnd_123` gives neither, and the
inequality does not need them. So `turn_packed.spec` is not used: its
argument is repeated here from `conclude_algebra` on.

The results: `facts` (the turn), `form` (the form that the turn leaves), `count_le` (the number of negative
functionals), `matrix_eq` (the front matrix). `Audit/Common/PackedSupply.lean` uses `facts` to supply the hypothesis
`PackedTurn` of `eliminate_fronts.contract`.

What the model `PackedInput` takes for granted (nothing in Lean compares it with the program):
* **the rows of a pass**: the model gives each row the exponent `b`. The program takes it from a list of 65536
  entries (`factor.py` 148 and 170), and line 938 reads it with all rows of a pass if there are two chunks or more.
  So the model is the program only if `I.k <= I.w` or `I.rowsX <= 65536`. For the trees of the blocks a later test
  gives this (`checks/clauses.py` 906-913); for the last system no line tests it, and it is taken for granted
  ([glue], `Assumptions.md`, section 8, N27 (f)). `Run` does not ask it;
* free choices of the run: the row estimates `est` (`row_scales`), the candidate factor `cand`, the negative pivots of
  each block `negOf`, `col`, the two margins, the rows of a pass;
* a stored row is read back as it was written; the sign lists of all cards are the same;
* the checksums, the random vector test, the test of `max_neg` and the other `require` lines of the run are left out
  (they can only stop a run); `X_neg`, `e_neg`, `diag`, `rowmax`, the checksum of `S` and the report are not outputs
  here.
-/

open NSOrbit NSOrbit.KitFloat Common Cells
open NSOrbit.Rnd2aDefs (PackedInput FrontPart PartsOK pendingSurplus pendingExact assembledExact nParts packN
  exactPow2 f64 sumFactor fLe fLt PairMat PairEntry entryValue)
open NSOrbit.Rnd2aB (factorEntry packedFrontE)
open elimination.numeric
open elimination.stored_forms (SUM_FACTOR UNDERFLOW_FLOOR grid)
open scoped BigOperators ComplexConjugate Matrix

namespace elimination.packed_front

/-! ## The constants of the two models are the same numbers -/

lemma f64_eq_lit (M : ArithModel) {x : ℝ} (h : IsFloat64 x) : f64 x = lit M x := by
  unfold NSOrbit.Rnd2aDefs.f64 lit
  rw [dif_pos h, roundRNVal_eq_self M h]

private lemma isFloat64_nat_mul (m : ℕ) (e : ℤ) (h : m < 2 ^ 53) (lo : -1074 ≤ e) (hi : e ≤ 971) :
    IsFloat64 ((m : ℝ) * (2 : ℝ) ^ e) := elimination.factor.dyadic m e h lo hi

private lemma isFloat64_nat (m : ℕ) (h : m < 2 ^ 53) : IsFloat64 (m : ℝ) := by
  simpa using isFloat64_nat_mul m 0 h (by norm_num) (by norm_num)

private lemma sumFactor_eq : sumFactor = SUM_FACTOR := by
  have h : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
    have e : (1 : ℝ) + 2 ^ (-30 : ℤ) = ((2 ^ 30 + 1 : ℕ) : ℝ) * 2 ^ (-30 : ℤ) := by push_cast; norm_num
    rw [e]; exact isFloat64_nat_mul _ _ (by norm_num) (by norm_num) (by norm_num)
  unfold NSOrbit.Rnd2aDefs.sumFactor NSOrbit.Rnd2aDefs.f64
  rw [dif_pos h]
  rfl

private lemma floor_eq : f64 ((2 : ℝ) ^ (-900 : ℤ)) = UNDERFLOW_FLOOR := by
  have h : IsFloat64 ((2 : ℝ) ^ (-900 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  unfold NSOrbit.Rnd2aDefs.f64
  rw [dif_pos h]
  rfl

private lemma nParts_eq (cx : Bool) : nParts cx = cx.toNat + 1 := by cases cx <;> rfl

private lemma val_ext {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : a.val = b.val) : a = b := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  change x = y at h
  subst h
  rfl

private lemma pow_eq (x : ℤ) : arith.residue_product.exact_pow2 x = exactPow2 x := by
  obtain ⟨mid, low, high, -, -⟩ := arith.residue_product.exact_pow2.contract x
  unfold NSOrbit.Rnd2aDefs.exactPow2
  split_ifs with h1 h2
  · exact high h1
  · have h : IsFloat64 ((2 : ℝ) ^ x) := isFloat64_zpow h2 (by omega)
    have m := mid h2 (by omega)
    unfold NSOrbit.Rnd2aDefs.f64
    rw [dif_pos h]
    exact val_ext m.1 trivial m.2
  · exact low (by omega)

private lemma le_of_fLe {a b : Float64Val} (h : fLe a b) : Float64Val.le a b := by
  cases a <;> cases b <;> simp_all [NSOrbit.Rnd2aDefs.fLe, Float64Val.le]

private lemma lt_of_fLt {a b : Float64Val} (h : fLt a b) : Float64Val.lt a b := by
  cases a <;> cases b <;> simp_all [NSOrbit.Rnd2aDefs.fLt, Float64Val.lt]

private lemma val_lt_of_fLt {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (h : fLt a b) : a.val < b.val := by
  obtain ⟨x, hx, rfl⟩ := exists_finite_of_isFin ha
  obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin hb
  exact h

/-! ## `pending`: the old sum is `pending_surplus` of `factor.lean` -/

/-- The forms of the front as `pending_surplus` takes them: for a place of the front, the loss and the exponent of the
row of the form that lies there. -/
def pendingForms (I : PackedInput) : List (ℕ → Option (Float64Val × ℤ)) :=
  I.forms.map fun S i => ((List.range S.m).find? fun r => S.place r = i).map fun r => (S.sur r, S.expo r)

lemma pending_eq (M : ArithModel) (I : PackedInput) (e : ℕ → ℤ) (i : ℕ) :
    pendingSurplus M I.forms e i = elimination.factor.pending_surplus M (pendingForms I) e i := by
  unfold NSOrbit.Rnd2aDefs.pendingSurplus elimination.factor.pending_surplus pendingForms
  dsimp only
  rw [List.foldl_map, sumFactor_eq, floor_eq]
  refine congrArg (fun p => M.add_rn (M.mul_rn p SUM_FACTOR) UNDERFLOW_FLOOR) ?_
  refine congrArg (fun f => List.foldl f float64Zero I.forms) ?_
  funext p S
  dsimp only
  cases h : (List.range S.m).find? fun r => S.place r = i with
  | none => rfl
  | some r =>
    change _ = M.add_rn p (elimination.factor.pending_term M (e i) (S.sur r, S.expo r))
    unfold elimination.factor.pending_term
    dsimp only
    rw [pow_eq]

private lemma exact_eq (I : PackedInput) (parts : PartsOK I.cx I.n (I.forms.map FrontPart.form)) (e : ℕ → ℤ)
    (i : ℕ) :
    pendingExact (I.forms.map FrontPart.form) e i =
      (((pendingForms I).filterMap fun S => S i).map fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)).sum := by
  have inj : ∀ S ∈ I.forms, ∀ r < S.m, ∀ s < r, S.place s < S.place r := fun S hS =>
    (parts (FrontPart.form S) (List.mem_map_of_mem hS)).2.1
  unfold NSOrbit.Rnd2aDefs.pendingExact pendingForms
  rw [List.map_map, List.filterMap_map]
  have each : ∀ l : List NSOrbit.Rnd2aDefs.StoredForm, (∀ S ∈ l, S ∈ I.forms) →
      (l.map ((fun p => ∑ r ∈ Finset.range p.size,
          if p.place r = i then p.loss r * (4 : ℝ) ^ (p.expo r - e i) else 0) ∘ FrontPart.form)).sum =
      ((l.filterMap ((fun S => S i) ∘ fun S i => ((List.range S.m).find? fun r => S.place r = i).map
          fun r => (S.sur r, S.expo r))).map fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons S l ih =>
      intro sub
      have ih' := ih fun T hT => sub T (List.mem_cons_of_mem _ hT)
      have term : (∑ r ∈ Finset.range S.m,
          if S.place r = i then (S.sur r).val * (4 : ℝ) ^ (S.expo r - e i) else 0) =
          (((List.range S.m).find? fun r => S.place r = i).map fun r => (S.sur r, S.expo r)).elim 0
            (fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)) := by
        cases h : (List.range S.m).find? fun r => S.place r = i with
        | none =>
          refine Finset.sum_eq_zero fun r hr => if_neg fun c => ?_
          have := List.find?_eq_none.1 h r (List.mem_range.2 (Finset.mem_range.1 hr))
          simp [c] at this
        | some r =>
          have at_ : S.place r = i := by simpa using List.find?_some h
          have rm : r < S.m := List.mem_range.1 (List.mem_of_find?_eq_some h)
          change _ = (S.sur r).val * (4 : ℝ) ^ (S.expo r - e i)
          rw [Finset.sum_eq_single r]
          · rw [if_pos at_]
          · intro s hs ne
            refine if_neg fun c => ne ?_
            exact NSOrbit.LapRnd123Ent.place_inj (inj S (sub S List.mem_cons_self)) (Finset.mem_range.1 hs) rm
              (c.trans at_.symm)
          · exact fun c => absurd (Finset.mem_range.2 rm) c
      rw [List.map_cons, List.sum_cons, ih', List.filterMap_cons]
      change (∑ r ∈ Finset.range S.m,
          if S.place r = i then (S.sur r).val * (4 : ℝ) ^ (S.expo r - e i) else 0) + _ = _
      rw [term]
      simp only [Function.comp_apply]
      cases h : (List.range S.m).find? fun r => S.place r = i with
      | none => simp
      | some r => simp
  exact each I.forms fun _ h => h

/-! ## The run and what is asked of it -/

/-- A run of a large front with `k` pivots and `m` further rows, and the hypotheses on it. `I` holds the arguments of
`eliminate_front_packed` and the choices of the run; `site` names the call of `reduce_sum`. Line numbers without a
file are those of `elimination/factor.py`. No example in this file shows that all fields can hold at once.
No field bounds the rows of a pass: see the header, "takes for granted". -/
structure Run (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) : Prop where
  /-- Names the number of pivots. -/
  pivots : I.k = k
  /-- Names the number of rows below the pivots. -/
  order : I.n = k + m
  /-- The library facts of the supporting files (a standing assumption). `rnd_123` needs those on the card (square root and
  addition with directed rounding) and on `torch.sum` and `all_reduce` (a tree of additions). The bundle holds many
  more (processor, Arb, matrix products, long double, elementary functions); they are assumed here without need.
  Some `Lb` satisfies the bundle for each `M` (`Support/NSOrbit/Statements/OutsideFactsV5.lean`). -/
  libs : OutsideFactsV5 M Lb
  /-- The sizes and the shape of the parts. Sizes: tests at lines 669-671 and in the called code (the plan of the
  moduli, 4 to 6 digits, block width). The shape of the parts (`PartsOK`: places in the front and increasing, whole
  numbers at most `2^95`, real diagonal, finite losses `>= 0`) is supplied by the makers of the parts, not by a line
  of this file. -/
  require : I.Require
  /-- No report of a kernel of the main stream, and the tests of `q` and `amax` pass (words read at lines 848, 969,
  1147; tests at lines 847, 968, 1134-1135). -/
  reports : I.NoReport M Lb
  /-- Every non-zero entry was assembled with an exponent in `[-700, 600]`. Test `elimination/kernels/factor.cu`
  202-205 (bit 4). It is set on a side stream; that it is not lost is
  shown by reading (`factor.md`, `PackedFront.run`; `Assumptions.md`, section 8, N27 (e)). -/
  exponents : I.ExponentsRight M
  /-- The test of line 1148. -/
  accepted : I.Accepted M Lb site
  /-- Caller `elimination/numeric.py` 28 and 314. -/
  bits : I.bits = 90
  /-- **No line tests it** (`LIMITS.md`, row 24). -/
  forms : I.forms.length ≤ 2 ^ 20
  /-- No line of the elimination tests it. A later test does: after the run `checks/clauses.py` 821, 823 and
  `checks/side_conditions.py` 656 demand that no front of the trees or of the last system has order above 152642. -/
  size : I.n ≤ 2 ^ 21
  /-- The shift is the `delta` of `eliminate_fronts`, or 100 or 10^4 times it (`elimination/numeric.py` 307, 348),
  and line 108 tests `0 < delta <= 1e-9`. So it is finite and in `[0, 1]`. -/
  deltafin : I.delta.IsFin
  /-- See `deltafin`. -/
  delta0 : 0 ≤ I.delta.val
  /-- See `deltafin`. -/
  delta1 : I.delta.val ≤ 1
  /-- `pending` did not overflow (lines 684 and 967). No line tests `pending` itself. A later test then fails:
  `elimination.packed_run.RunCore.pendfin` (`Audit/Common/PackedRun.lean`) derives this field from the others. -/
  pendfin : ∀ i < I.n, if i < I.k then (I.pending1 M i).IsFin else (I.pending M i).IsFin
  /-- `exact_pow2` does not underflow where it matters. Test `elimination/kernels/factor.cu` 202-205 on the diagonal
  (if the report is not lost, see `exponents`); else losses at most `2^150` suffice (`factor.md`,
  `pending_surplus`). -/
  no_underflow : ∀ S ∈ I.forms, ∀ r < S.m, -304 ≤ S.expo r - I.e M (S.place r) ∨ (S.sur r).val ≤ 2 ^ (150 : ℤ)
  /-- The stored losses of the complement (line 1157) did not overflow. No line tests it. It follows from the other
  fields: `elimination.packed_stored.run_of_core` (`Audit/Common/PackedStored.lean`). -/
  stored : ∀ i : Fin m, (elimination.factor.PackedFront.conclude.stored M I.cx m (I.sur M Lb site (k + i))).IsFin

/-- What `rnd_123` says of the rows of a front, for a diagonal loss `D`. -/
def RowBound (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site : ℕ) (D : ℕ → ℝ) : Prop :=
  (∀ i < I.n, 0 ≤ D i) ∧
  ∀ i < I.n, (∑ j ∈ Finset.range I.n, ‖packedFrontE M Lb I D i j‖) + 40 * (I.n : ℝ) * u ^ 2
    ≤ (I.sur M Lb site i).val

open scoped Classical in
/-- The exact diagonal loss of the front: one that `rnd_123` gives (0 if there is none). -/
noncomputable def diag_loss (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site : ℕ) : ℕ → ℝ :=
  if h : ∃ D, RowBound M Lb I site D then h.choose else fun _ => 0

/-- The data of `turn_packed` that a run gives. `w` and `wh` (the words of the residuals) are not used by the turn. -/
noncomputable def run_data (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) :
    eliminate_fronts.PackedData k m :=
  let p : Fin (k + m) → ℝ := fun i => pendingExact (I.forms.map FrontPart.form) (I.e M) i
  { T := I.rounds + I.forms.length + 1
    N := I.forms.length
    rounds := I.rounds
    r := fun i => I.rAll M Lb site i
    q := fun i => I.q M Lb i
    amax := fun i => I.amax M i
    F := Matrix.of fun i c => factorEntry I.cx (I.F M Lb) k i c
    σ := fun c => I.sign c
    e := fun i => I.e M i
    Ns := fun a b => (packN M 92 ((I.C M Lb).entry (k + a) (k + b) 0),
      if I.cx then packN M 92 ((I.C M Lb).entry (k + a) (k + b) 1) else 0)
    x := fun i j => assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i j
    w := fun _ _ => 0
    wh := fun _ _ => 0
    v := fun i => p i + diag_loss M Lb I site i + (if (i : ℕ) < k then (I.shift M i).val - p i else 0)
    p := p }

/-! ## Consequences of the hypotheses -/

section Run

variable {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site k m : ℕ}

private lemma sur_nonneg (h : Run M Lb I site k m) :
    ∀ S ∈ I.forms, ∀ r < S.m, ∃ x hx, S.sur r = .finite x hx ∧ 0 ≤ x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, parts⟩ := h.require
  exact fun S hS => (parts (FrontPart.form S) (List.mem_map_of_mem hS)).2.2.2.2

private lemma parts_ok (h : Run M Lb I site k m) : PartsOK I.cx I.n (I.forms.map FrontPart.form) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, parts⟩ := h.require
  exact parts

/-- `pending` is at least the exact loss of the parts (`pending_surplus.contract`). -/
lemma pending_ge (h : Run M Lb I site k m) (e : ℕ → ℤ) (i : ℕ) (ei : e i = I.e M i)
    (fin : (pendingSurplus M I.forms e i).IsFin) :
    0 ≤ pendingExact (I.forms.map FrontPart.form) (I.e M) i ∧
      (1 + 2 ^ (-31 : ℤ)) * pendingExact (I.forms.map FrontPart.form) (I.e M) i ≤ (pendingSurplus M I.forms e i).val ∧
      pendingExact (I.forms.map FrontPart.form) (I.e M) i ≤ (pendingSurplus M I.forms e i).val := by
  have at_ : ∀ S ∈ pendingForms I, ∀ t, S i = some t →
      ∃ T ∈ I.forms, ∃ r < T.m, T.place r = i ∧ t = (T.sur r, T.expo r) := by
    intro S hS t ht
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hS
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 ht
    exact ⟨T, hT, r, List.mem_range.1 (List.mem_of_find?_eq_some hr), by simpa using List.find?_some hr, rfl⟩
  rw [pending_eq] at fin ⊢
  have c := elimination.factor.pending_surplus.contract M (pendingForms I) e i
    (fun S hS t ht => by
      obtain ⟨T, hT, r, rm, -, rfl⟩ := at_ S hS t ht
      obtain ⟨x, hx, ex, x0⟩ := sur_nonneg h T hT r rm
      change NonNegOrInf (T.sur r)
      rw [ex]
      exact nonNegOrInf_of_fin trivial x0)
    (fun S hS t ht => by
      obtain ⟨T, hT, r, rm, pl, rfl⟩ := at_ S hS t ht
      have := h.no_underflow T hT r rm
      rw [pl, ← ei] at this
      exact this)
    (by rw [pendingForms, List.length_map]; exact h.forms) fin
  have p0 : 0 ≤ (((pendingForms I).filterMap fun S => S i).map fun t => t.1.val * (4 : ℝ) ^ (t.2 - e i)).sum := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    obtain ⟨S, hS, eq⟩ := List.mem_filterMap.1 ht
    obtain ⟨T, hT, r, rm, -, rfl⟩ := at_ S hS t eq
    obtain ⟨y, hy, ey, y0⟩ := sur_nonneg h T hT r rm
    refine mul_nonneg ?_ (zpow_nonneg (by norm_num) _)
    change 0 ≤ (T.sur r).val
    rw [ey]; exact y0
  rw [exact_eq I (parts_ok h), ← ei]
  refine ⟨p0, c.2.1, le_trans ?_ c.2.1⟩
  exact le_mul_of_one_le_left p0 (le_add_of_nonneg_right (zpow_nonneg (by norm_num) _))

private lemma e_pivot (i : ℕ) (hi : i < I.k) : I.e1 M i = I.e M i := by
  unfold NSOrbit.Rnd2aDefs.PackedInput.e NSOrbit.Rnd2aDefs.PackedInput.e2
  rw [if_pos hi, add_zero]

private lemma pend_old (h : Run M Lb I site k m) : ∀ i < I.n,
    let pl := pendingExact (I.forms.map FrontPart.form) (I.e M) i
    if i < I.k then (I.pending1 M i).IsFin ∧ pl ≤ (I.pending1 M i).val
    else (I.pending M i).IsFin ∧ pl ≤ (I.pending M i).val := by
  intro i hi
  dsimp only
  have f := h.pendfin i hi
  split_ifs at f ⊢ with c
  · exact ⟨f, (pending_ge h (I.e1 M) i (e_pivot i c) f).2.2⟩
  · exact ⟨f, (pending_ge h (I.e M) i rfl f).2.2⟩

private lemma context (h : Run M Lb I site k m) : NSOrbit.LapRnd123V0.Ctx M Lb I site :=
  ⟨h.libs, h.require, h.reports, h.exponents, h.accepted, h.bits, h.forms, h.size, h.deltafin, h.delta0, h.delta1,
    pend_old h⟩

/-- `rnd_123` applies to the run. -/
lemma rows (h : Run M Lb I site k m) : RowBound M Lb I site (diag_loss M Lb I site) := by
  have ex : ∃ D, RowBound M Lb I site D :=
    NSOrbit.rnd_123 M Lb I site h.libs h.require h.reports h.exponents h.accepted h.bits h.forms h.size h.deltafin
      h.delta0 h.delta1 (pend_old h)
  unfold diag_loss
  rw [dif_pos ex]
  exact ex.choose_spec

/-! ### What the call `conclude` sees -/

/-- The loss of line 1139 in `factor.lean` is `sur` of the supporting model. -/
lemma loss_eq (h : Run M Lb I site k m) (i : ℕ) :
    elimination.factor.PackedFront.conclude.loss M I.cx (I.rAll M Lb site i) (I.rounds + I.forms.length + 1) (k + m)
      = I.sur M Lb site i := by
  have a : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have b : IsFloat64 (10 : ℝ) := by simpa using isFloat64_nat 10 (by norm_num)
  have c : IsFloat64 ((I.cx.toNat + 1 : ℕ) : ℝ) :=
    isFloat64_nat _ (by have : I.cx.toNat ≤ 1 := Bool.toNat_le _; omega)
  have d : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
    have e : (1 : ℝ) + 2 ^ (-51 : ℤ) = ((2 ^ 51 + 1 : ℕ) : ℝ) * 2 ^ (-51 : ℤ) := by push_cast; norm_num
    rw [e]; exact isFloat64_nat_mul _ _ (by norm_num) (by norm_num) (by norm_num)
  unfold elimination.factor.PackedFront.conclude.loss NSOrbit.Rnd2aDefs.PackedInput.sur
    NSOrbit.Rnd2aDefs.PackedInput.apriori
  rw [sumFactor_eq, nParts_eq, h.order, f64_eq_lit M a, f64_eq_lit M b, f64_eq_lit M c, f64_eq_lit M d]
  try rfl

/-- The tests of lines 1134-1135 and 1148 pass. -/
lemma tests (h : Run M Lb I site k m) :
    (∀ i : Fin (k + m), Float64Val.le (M.mul_rn (I.q M Lb i) SUM_FACTOR) (lit M (4 ^ 90)) ∧
      Float64Val.le (I.amax M i) (lit M (8 * ((I.cx.toNat + 1 : ℕ) : ℝ)))) ∧
    ((∀ i : Fin (k + m), (i : ℕ) < k → Float64Val.lt (I.sur M Lb site i) I.delta) ∧
      ∀ i : Fin (k + m), (I.sur M Lb site i).IsFin) := by
  have hn := h.order
  have hk := h.pivots
  have a : IsFloat64 ((4 : ℝ) ^ 90) := by
    have e : (4 : ℝ) ^ 90 = (2 : ℝ) ^ (180 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have b : IsFloat64 (8 * ((I.cx.toNat + 1 : ℕ) : ℝ)) := by
    have e : 8 * ((I.cx.toNat + 1 : ℕ) : ℝ) = ((8 * (I.cx.toNat + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [e]; exact isFloat64_nat _ (by have : I.cx.toNat ≤ 1 := Bool.toNat_le _; omega)
  refine ⟨fun i => ?_, fun i hi => ?_, fun i => ?_⟩
  · have t := h.reports.2.2.2.2 i (by omega)
    rw [sumFactor_eq, h.bits, nParts_eq, f64_eq_lit M a, f64_eq_lit M b] at t
    exact ⟨le_of_fLe t.1, le_of_fLe t.2⟩
  · exact lt_of_fLt (h.accepted.1 i (by omega))
  · exact h.accepted.2 i (by omega)

end Run

/-! ## The matrix that is left -/

private lemma units_herm {n : ℕ} (e : Fin n → ℤ) : (units e)ᴴ = units e := by
  unfold units
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext i
  simp [Pi.star_apply]

private lemma units_neg_cancel {n : ℕ} (e : Fin n → ℤ) (H : Matrix (Fin n) (Fin n) ℂ) :
    units (fun i => -e i) * (units e * H * units e) * units (fun i => -e i) = H := by
  have a : units (fun i => -e i) * units e = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold units
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have b : units e * units (fun i => -e i) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    unfold units
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    rw [← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero]
  rw [Matrix.mul_assoc (units e), ← Matrix.mul_assoc (units fun i => -e i), a, Matrix.one_mul, Matrix.mul_assoc, b,
    Matrix.mul_one]

/-- The Hermitian matrix that `C` (`R x R` after line 1064) stands for, with the real part on the diagonal. -/
noncomputable def left_matrix (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (k m : ℕ) :
    Matrix (Fin m) (Fin m) ℂ :=
  herm fun a b => (I.C M Lb).herm I.cx (k + a) (k + b)

private lemma pair_herm_swap (cx : Bool) (A : PairMat) (i j : ℕ) (h : i ≠ j) :
    A.herm cx i j = conj (A.herm cx j i) := by
  unfold NSOrbit.Rnd2aDefs.PairMat.herm
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · rw [if_neg (not_le.mpr h1), if_pos h1.le]
  · rw [if_pos h1.le, if_neg (not_le.mpr h1), Complex.conj_conj]

private lemma left_off (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (k m : ℕ) (a b : Fin m) (h : a ≠ b) :
    left_matrix M Lb I k m a b = (I.C M Lb).herm I.cx (k + a) (k + b) := by
  unfold left_matrix Cells.herm
  have ne : (a : ℕ) ≠ b := fun c => h (Fin.ext c)
  rcases Nat.lt_or_gt_of_ne ne with h1 | h1
  · have l : a < b := h1
    rw [if_neg (not_lt.2 l.le), if_pos l]
    exact (pair_herm_swap I.cx _ (k + a) (k + b) (by omega)).symm
  · have l : b < a := h1
    rw [if_pos l]

private lemma left_diag (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (k m : ℕ) (a : Fin m) :
    left_matrix M Lb I k m a a = (((I.C M Lb).herm I.cx (k + a) (k + a)).re : ℂ) := by
  simp [left_matrix, Cells.herm]

/-- Entry of the matrix left, placed in the front: the places outside `R x R` are 0. -/
private lemma placed (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (k m : ℕ) (i j : Fin (k + m)) :
    (i ≠ j → scatter (Fin.natAdd k) (Fin.natAdd k) (left_matrix M Lb I k m) i j
      = if k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) then (I.C M Lb).herm I.cx i j else 0) ∧
    (i = j → scatter (Fin.natAdd k) (Fin.natAdd k) (left_matrix M Lb I k m) i j
      = if k ≤ (i : ℕ) then (((I.C M Lb).herm I.cx i i).re : ℂ) else 0) := by
  have inj : Function.Injective (Fin.natAdd k : Fin m → Fin (k + m)) := Fin.natAdd_injective m k
  have out : ∀ i : Fin (k + m), ¬ k ≤ (i : ℕ) → ∀ q : Fin m, Fin.natAdd k q ≠ i := fun i hi q c => by
    refine hi ?_
    rw [← c, Fin.val_natAdd]; omega
  have in_ : ∀ i : Fin (k + m), k ≤ (i : ℕ) → ∃ q : Fin m, Fin.natAdd k q = i := fun i hi =>
    ⟨⟨(i : ℕ) - k, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
  refine ⟨fun ne => ?_, fun eq => ?_⟩
  · split_ifs with c
    · obtain ⟨a, rfl⟩ := in_ i c.1
      obtain ⟨b, rfl⟩ := in_ j c.2
      rw [elimination.factor.scatter_in inj, left_off M Lb I k m a b (fun e => ne (by rw [e]))]
      try rfl
    · refine elimination.factor.scatter_out _ _ ?_
      by_cases hi : k ≤ (i : ℕ)
      · exact Or.inr (out j fun hj => c ⟨hi, hj⟩)
      · exact Or.inl (out i hi)
  · subst eq
    split_ifs with c
    · obtain ⟨a, rfl⟩ := in_ i c
      rw [elimination.factor.scatter_in inj, left_diag]
      try rfl
    · exact elimination.factor.scatter_out _ _ (Or.inl (out i c))

/-! ## Lines 1157 and 1162: the stored losses and the stored words -/

/-- A finite stored loss is at least the loss plus `n2 (cx+1) 2^-92` (the lemma of `factor.lean`, which is private
there). -/
private lemma stored_loss_ge (M : ArithModel) (cx : Bool) {n2 : ℕ} {sur : Float64Val} (small : n2 < 2 ^ 30)
    (s0 : (2 : ℝ) ^ (-101 : ℤ) ≤ sur.val) (fin : (elimination.factor.PackedFront.conclude.stored M cx n2 sur).IsFin) :
    sur.val + (n2 * (cx.toNat + 1) : ℕ) * 2 ^ (-92 : ℤ)
      ≤ (elimination.factor.PackedFront.conclude.stored M cx n2 sur).val := by
  unfold elimination.factor.PackedFront.conclude.stored at fin ⊢
  obtain ⟨η, hη⟩ : ∃ η : ℝ, etaMin = 2 * η := ⟨etaMin / 2, by ring⟩
  have ηh : etaMin / 2 = η := by rw [hη]; ring
  have η0 : 0 ≤ η := by rw [← ηh]; unfold etaMin; positivity
  set w := n2 * (cx.toNat + 1) with hw
  have w53 : w < 2 ^ 53 := by
    have : cx.toNat + 1 ≤ 2 := by cases cx <;> simp
    have := Nat.mul_le_mul (le_of_lt small) this
    omega
  have gl := elimination.factor.lit_exact M (elimination.factor.dyadic w (-92) w53 (by norm_num) (by norm_num))
  have gv : (grid M cx n2).IsFin ∧ (grid M cx n2).val = (w : ℝ) * 2 ^ (-92 : ℤ) := gl
  have f1 := mul_rn_isFin_args M fin
  have f2 := add_rn_isFin_args M f1.1
  set g : ℝ := (w : ℝ) * 2 ^ (-92 : ℤ) with hg
  have g0 : 0 ≤ g := by positivity
  have sur0 : 0 ≤ sur.val := le_trans (by positivity) s0
  have u0 := one_sub_u_nonneg
  have t : (1 - u) * (sur.val + g) ≤ (M.add_rn sur (grid M cx n2)).val := by
    rw [add_rn_val M f1.1, gv.2]
    refine rn_add_ge M (isFloat64Unbounded_val f2.1) ?_ (add_nonneg sur0 g0)
    rw [← gv.2]; exact isFloat64Unbounded_val gv.1
  set t2 := M.add_rn sur (grid M cx n2) with ht2
  have t20 : 0 ≤ t2.val := le_trans (mul_nonneg u0 (add_nonneg sur0 g0)) t
  have sf : SUM_FACTOR.val = 1 + 2 ^ (-30 : ℤ) := rfl
  have sf0 : (0 : ℝ) ≤ 1 + 2 ^ (-30 : ℤ) := by norm_num
  have slow : (1 - u) * (t2.val * (1 + 2 ^ (-30 : ℤ))) - η ≤ (M.mul_rn t2 SUM_FACTOR).val := by
    rw [mul_rn_val M fin, sf, ← ηh]
    exact rn_ge M (mul_nonneg t20 sf0)
  have m : 1 + (2 : ℝ) ^ (-31 : ℤ) ≤ (1 - u) * (1 - u) * (1 + 2 ^ (-30 : ℤ)) := by unfold u; norm_num
  have h1 := mul_le_mul_of_nonneg_left t (mul_nonneg u0 sf0)
  have h2 := mul_le_mul_of_nonneg_right m (add_nonneg sur0 g0)
  have h3 : η ≤ (2 : ℝ) ^ (-31 : ℤ) * sur.val := by
    have a : (2 : ℝ) ^ (-132 : ℤ) ≤ (2 : ℝ) ^ (-31 : ℤ) * sur.val := by
      have h := mul_le_mul_of_nonneg_left s0 (show (0 : ℝ) ≤ 2 ^ (-31 : ℤ) by positivity)
      rwa [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    have b : etaMin ≤ (2 : ℝ) ^ (-132 : ℤ) := by
      unfold etaMin; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [a, b, hη, η0]
  have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-31 : ℤ) * g := by positivity
  linarith

/-- The stored loss of `factor.lean` is the stored loss of the supporting model. -/
lemma complement_loss (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) (hk : I.k = k)
    (hn : I.n = k + m) (small : m < 2 ^ 30) (a : ℕ) :
    (I.complement M Lb site).sur a =
      elimination.factor.PackedFront.conclude.stored M I.cx m (I.sur M Lb site (k + a)) := by
  have d2 : I.cx.toNat + 1 ≤ 2 := by cases I.cx <;> simp
  have w53 : m * (I.cx.toNat + 1) < 2 ^ 53 := by
    have := Nat.mul_le_mul (le_of_lt small) d2
    omega
  have p : IsFloat64 ((2 : ℝ) ^ (-92 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have q := elimination.factor.dyadic (m * (I.cx.toNat + 1)) (-92) w53 (by norm_num) (by norm_num)
  have l := elimination.factor.lit_exact M (isFloat64_nat _ w53)
  have g := elimination.factor.lit_exact M q
  have eq : M.mul_rn (lit M ((m * (I.cx.toNat + 1) : ℕ) : ℝ)) (f64 ((2 : ℝ) ^ (-92 : ℤ))) = grid M I.cx m := by
    have f : (f64 ((2 : ℝ) ^ (-92 : ℤ))).IsFin ∧ (f64 ((2 : ℝ) ^ (-92 : ℤ))).val = (2 : ℝ) ^ (-92 : ℤ) := by
      unfold NSOrbit.Rnd2aDefs.f64
      rw [dif_pos p]; exact ⟨trivial, rfl⟩
    have prod : (lit M ((m * (I.cx.toNat + 1) : ℕ) : ℝ)).val * (f64 ((2 : ℝ) ^ (-92 : ℤ))).val
        = ((m * (I.cx.toNat + 1) : ℕ) : ℝ) * 2 ^ (-92 : ℤ) := by rw [l.2, f.2]
    have fin : (M.mul_rn (lit M ((m * (I.cx.toNat + 1) : ℕ) : ℝ)) (f64 ((2 : ℝ) ^ (-92 : ℤ)))).IsFin :=
      (mul_rn_isFin_iff M).2 ⟨l.1, f.1, by rw [prod, rn_of_isFloat64 M q]; exact q.2⟩
    exact val_ext fin g.1 (by rw [mul_rn_val M fin, prod, rn_of_isFloat64 M q]; exact g.2.symm)
  have n2 : I.n - I.k = m := by omega
  change M.mul_rn (M.add_rn (I.sur M Lb site (I.k + a))
    (M.mul_rn (lit M (((I.n - I.k) * nParts I.cx : ℕ) : ℝ)) (f64 ((2 : ℝ) ^ (-92 : ℤ))))) sumFactor = _
  rw [n2, nParts_eq, eq, sumFactor_eq, hk]
  try rfl

/-! ## Three lemmas of `numeric.lean`, which are private there -/

private lemma norm_two_zpow_sq (a : ℤ) (z : ℂ) : ‖(2 : ℂ) ^ a * z‖ ^ 2 = (4 : ℝ) ^ a * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_zpow, Complex.norm_ofNat, mul_pow]
  congr 1
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_zpow, sq]

/-- **From the scale of the front to the units of the input.** `ElimIneq` for a matrix `Mx` in the scale `p`, below the
front matrix `A`, and a form `T` below the complement `S`. -/
private lemma close_turn {n m c : ℕ} (keep : Fin m → Fin n) (p : Fin n → ℤ) (A Mx : Matrix (Fin n) (Fin n) ℂ)
    (f : Fin c → Fin n → ℂ) (g : Fin n → ℝ) (S T : Matrix (Fin m) (Fin m) ℂ) (E : Cells.ElimIneq Mx f g keep S)
    (low : ∀ y, qf Mx y ≤ qf A (fun i => (2 : ℂ) ^ (-p i) * y i))
    (form : ∀ z, qf T z ≤ qf S (fun j => (2 : ℂ) ^ p (keep j) * z j)) (z : Fin n → ℂ) :
    ∑ i, (if i ∈ Finset.univ.image keep then 0 else g i * (4 : ℝ) ^ p i) * ‖z i‖ ^ 2 + qf T (z ∘ keep)
      ≤ qf A z + ∑ j, ‖star (fun i => f j i * (2 : ℂ) ^ p i) ⬝ᵥ z‖ ^ 2 := by
  set y : Fin n → ℂ := fun i => (2 : ℂ) ^ p i * z i with hy
  have h := E.2 y
  have a : qf Mx y ≤ qf A z := by
    refine (low y).trans_eq (congrArg (qf A) (funext fun i => ?_))
    change (2 : ℂ) ^ (-p i) * ((2 : ℂ) ^ p i * z i) = z i
    rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  have b : qf T (z ∘ keep) ≤ qf S (y ∘ keep) := form (z ∘ keep)
  have s : ∑ i, (if i ∈ Finset.univ.image keep then 0 else g i * (4 : ℝ) ^ p i) * ‖z i‖ ^ 2
      = ∑ i ∈ (Finset.univ.image keep)ᶜ, g i * ‖y i‖ ^ 2 := by
    rw [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : i ∈ Finset.univ.image keep
    · rw [if_pos q, if_neg (not_not.2 q), zero_mul]
    · rw [if_neg q, if_pos q, hy]
      dsimp only
      rw [norm_two_zpow_sq, mul_assoc]
  have v : ∀ j, star (fun i => f j i * (2 : ℂ) ^ p i) ⬝ᵥ z = star (f j) ⬝ᵥ y := by
    intro j
    refine Finset.sum_congr rfl fun i _ => ?_
    have r : star ((2 : ℂ) ^ p i) = (2 : ℂ) ^ p i := by simp
    simp only [Pi.star_apply, star_mul', r, hy]
    ring
  have vs : ∑ j, ‖star (fun i => f j i * (2 : ℂ) ^ p i) ⬝ᵥ z‖ ^ 2 = ∑ j, ‖star (f j) ⬝ᵥ y‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [v j]
  rw [s, vs]
  linarith

/-- The squares of the functionals of the columns with sign `-1` are those of all columns, with 0 for the others. -/
private lemma sum_negative {k n : ℕ} (P : Fin k → Prop) [DecidablePred P] (f : Fin k → Fin n → ℂ) (y : Fin n → ℂ) :
    ∑ j : Fin (Finset.univ.filter P).card, ‖star (f ((Finset.univ.filter P).equivFin.symm j)) ⬝ᵥ y‖ ^ 2
      = ∑ c : Fin k, ‖star (fun i => if P c then f c i else 0) ⬝ᵥ y‖ ^ 2 := by
  rw [Equiv.sum_comp (Finset.univ.filter P).equivFin.symm
      (fun c : (Finset.univ.filter P) => ‖star (f c) ⬝ᵥ y‖ ^ 2),
    Finset.sum_coe_sort (Finset.univ.filter P) (fun c => ‖star (f c) ⬝ᵥ y‖ ^ 2), Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rfl
  · have z : star (fun _ : Fin n => (0 : ℂ)) = 0 := by funext; simp
    rw [z, zero_dotProduct, norm_zero]; ring

private lemma mem_keep {k m : ℕ} (i : Fin (k + m)) : i ∈ Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m)) ↔
    ¬ (i : ℕ) < k := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, -, rfl⟩
    simp
  · intro h
    refine ⟨⟨(i : ℕ) - k, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

/-! ## The turn -/

/-- **The packed front.** For a run of a large front that ends without an exception and satisfies `Run`, the turn of
`numeric.lean` on the data of the run has a result, and every result satisfies the inequality of one turn: the pivot
terms and the complement are below the front matrix plus the negative squares. No hypothesis on the sums `r`, the
residuals or the chain of subtractions is left: `rnd_123` gives them. -/
theorem facts (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) (h : Run M Lb I site k m)
    (ids : Fin (k + m) → ℕ) :
    (∃ s, s ∈ eliminate_fronts.turn_packed M I.cx k m ids I.delta (run_data M Lb I site k m)) ∧
    ∀ s ∈ eliminate_fronts.turn_packed M I.cx k m ids I.delta (run_data M Lb I site k m),
      s.Good ∧ ∀ x : ℕ → ℂ,
        s.piv x + s.value x ≤ qf (run_data M Lb I site k m).matrix (x ∘ ids) + s.neg x := by
  have hk := h.pivots
  have hn := h.order
  obtain ⟨t1, t2⟩ := tests h
  set W := run_data M Lb I site k m with hW
  have le : ∀ i : Fin (k + m),
      elimination.factor.PackedFront.conclude.loss M I.cx (W.r i) W.T (k + m) = I.sur M Lb site i :=
    fun i => loss_eq h i
  refine ⟨?_, fun s out => ?_⟩
  · have c := elimination.factor.PackedFront.conclude.exists_result M I.cx (k + m) k W.T W.r W.q W.amax 90 I.delta t1
      (by simp only [le]; exact t2)
    exact Prog.exists_bind c fun _ _ => Prog.exists_pure _
  obtain ⟨o, ho, e⟩ := out
  obtain ⟨-, -, -, -, rfl⟩ := ho
  obtain rfl : s = _ := e
  dsimp only
  simp only [le]
  -- the rows of `rnd_123`
  obtain ⟨D0, row⟩ := rows h
  set D := diag_loss M Lb I site with hD
  have small : k + m < 2 ^ 30 := by have := h.size; omega
  have inn : ∀ i : Fin (k + m), (i : ℕ) < I.n := fun i => by have := i.isLt; omega
  set sur : Fin (k + m) → Float64Val := fun i => I.sur M Lb site i with hsur
  have surfin : ∀ i, (sur i).IsFin := t2.2
  have rowsum : ∀ i : Fin (k + m),
      (∑ j : Fin (k + m), ‖packedFrontE M Lb I D i j‖) + 40 * ((k + m : ℕ) : ℝ) * u ^ 2 ≤ (sur i).val := by
    intro i
    have := row i (inn i)
    rw [hn] at this
    rw [Fin.sum_univ_eq_sum_range (fun j => ‖packedFrontE M Lb I D i j‖)]
    exact this
  have surbig : ∀ i, (2 : ℝ) ^ (-101 : ℤ) ≤ (sur i).val := by
    intro i
    have s0 : 0 ≤ ∑ j : Fin (k + m), ‖packedFrontE M Lb I D i j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have n1 : (1 : ℝ) ≤ ((k + m : ℕ) : ℝ) := by
      have : 1 ≤ k + m := by have := i.isLt; omega
      exact_mod_cast this
    have a : (2 : ℝ) ^ (-101 : ℤ) ≤ 40 * u ^ 2 := by unfold u; norm_num
    have b : 40 * u ^ 2 ≤ 40 * ((k + m : ℕ) : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) n1) (sq_nonneg u)
    linarith [rowsum i]
  have surpos : ∀ i, 0 < (sur i).val := fun i => lt_of_lt_of_le (by positivity) (surbig i)
  -- the matrix of the front
  set H : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := herm W.x - Matrix.diagonal (fun i => (W.p i : ℂ)) with hH
  have Hh : H.IsHermitian := by
    refine (Cells.herm_isHermitian _).sub (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
    funext i; simp
  have Ah : W.matrix.IsHermitian := by
    have a := Matrix.isHermitian_conjTranspose_mul_mul (units W.e) Hh
    rw [units_herm] at a
    exact a
  set C := left_matrix M Lb I k m with hC
  have Ch : C.IsHermitian := Cells.herm_isHermitian _
  set t : Fin (k + m) → ℝ := fun i => W.v i - W.p i with ht
  set E : Matrix (Fin (k + m)) (Fin (k + m)) ℂ := H - W.F * Matrix.diagonal (fun c => (W.σ c : ℂ)) * W.Fᴴ
    - scatter (Fin.natAdd k) (Fin.natAdd k) C - Matrix.diagonal (fun i => (t i : ℂ)) with hE
  have signs : ∀ c, W.σ c = 1 ∨ W.σ c = -1 := fun c => by
    change I.sign c = 1 ∨ I.sign c = -1
    unfold NSOrbit.Rnd2aDefs.PackedInput.sign
    split_ifs <;> simp
  have Eh : E.IsHermitian := by
    refine ((Hh.sub ?_).sub ?_).sub ?_
    · refine Matrix.isHermitian_mul_mul_conjTranspose _ (Matrix.isHermitian_diagonal_of_self_adjoint _ ?_)
      funext i; simp [Pi.star_apply]
    · exact Matrix.isHermitian_conjTranspose_mul_mul _ Ch
    · refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
      funext i; simp [Pi.star_apply]
  have Fsum : ∀ i j : Fin (k + m), (W.F * Matrix.diagonal (fun c => (W.σ c : ℂ)) * W.Fᴴ) i j =
      ∑ c ∈ Finset.range I.k, (I.sign c : ℂ) * factorEntry I.cx (I.F M Lb) I.k i c *
        starRingEnd ℂ (factorEntry I.cx (I.F M Lb) I.k j c) := by
    intro i j
    rw [hk, ← Fin.sum_univ_eq_sum_range (fun c => (I.sign c : ℂ) * factorEntry I.cx (I.F M Lb) k i c *
      starRingEnd ℂ (factorEntry I.cx (I.F M Lb) k j c))]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    change factorEntry I.cx (I.F M Lb) k i c * (I.sign c : ℂ) * star (factorEntry I.cx (I.F M Lb) k j c) = _
    rw [starRingEnd_apply]
    ring
  -- `E` is the matrix `packedFrontE` of the supporting files, with the real part on the diagonal
  have Eoff : ∀ i j : Fin (k + m), i ≠ j → E i j = packedFrontE M Lb I D i j := by
    intro i j ne
    have ne' : (i : ℕ) ≠ j := fun c => ne (Fin.ext c)
    have Hx : H i j = assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i j := by
      rw [hH, Matrix.sub_apply, Matrix.diagonal_apply_ne _ ne, sub_zero]
      unfold Cells.herm
      rcases Nat.lt_or_gt_of_ne ne' with h1 | h1
      · have l : i < j := h1
        rw [if_neg (not_lt.2 l.le), if_pos l]
        change star (assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) j i) = _
        rw [NSOrbit.LapRnd123Main.exact_swap I.cx _ (I.e M) i j ne', ← starRingEnd_apply, Complex.conj_conj]
      · have l : j < i := h1
        rw [if_pos l]
        rfl
    have n1 : ¬ ((i : ℕ) = j ∧ (i : ℕ) < I.k) := fun c => ne' c.1
    rw [hE, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply_ne _ ne, sub_zero, Hx,
      Fsum, (placed M Lb I k m i j).1 ne]
    unfold NSOrbit.Rnd2aB.packedFrontE
    dsimp only
    rw [if_neg ne', if_neg ne', if_neg n1, sub_zero, sub_zero, sub_zero, hk]
    try rfl
  have Ediag : ∀ i : Fin (k + m), E i i = ((packedFrontE M Lb I D i i).re : ℂ) := by
    intro i
    set X := assembledExact I.cx (I.forms.map FrontPart.form) (I.e M) i i with hX
    set S := ∑ c ∈ Finset.range I.k, (I.sign c : ℂ) * factorEntry I.cx (I.F M Lb) I.k i c *
      starRingEnd ℂ (factorEntry I.cx (I.F M Lb) I.k i c) with hS
    set Y := (I.C M Lb).herm I.cx i i with hY
    have Sreal : S.im = 0 := by
      rw [hS, Complex.im_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_im]
    have Sre : S = (S.re : ℂ) := Complex.ext (by simp) (by simp [Sreal])
    have Hx : H i i = ((X.re - W.p i : ℝ) : ℂ) := by
      rw [hH, Matrix.sub_apply, Matrix.diagonal_apply_eq]
      have a : herm W.x i i = ((X.re : ℝ) : ℂ) := by
        unfold Cells.herm
        rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
        rfl
      rw [a, Complex.ofReal_sub]
    have ti : t i = D i + (if (i : ℕ) < k then (I.shift M i).val - W.p i else 0) := by
      change (W.p i + D i + (if (i : ℕ) < k then (I.shift M i).val - W.p i else 0)) - W.p i = _
      ring
    have sc : scatter (Fin.natAdd k) (Fin.natAdd k) C i i = (((if k ≤ (i : ℕ) then Y.re else 0) : ℝ) : ℂ) := by
      rw [(placed M Lb I k m i i).2 rfl]
      split_ifs <;> simp [hY]
    have P : packedFrontE M Lb I D i i = X - (W.p i : ℂ) - (D i : ℂ)
        - ((if (i : ℕ) < k then (I.shift M i).val - W.p i else 0 : ℝ) : ℂ) - S - (if k ≤ (i : ℕ) then Y else 0) := by
      unfold NSOrbit.Rnd2aB.packedFrontE
      dsimp only
      rw [if_pos rfl, if_pos rfl, ← hX, ← hS, ← hY]
      have a : ((if (i : ℕ) = i ∧ (i : ℕ) < I.k then
          (((I.shift M i).val - pendingExact (I.forms.map FrontPart.form) (I.e M) i : ℝ) : ℂ) else 0)) =
          ((if (i : ℕ) < k then (I.shift M i).val - W.p i else 0 : ℝ) : ℂ) := by
        rw [hk]
        by_cases c : (i : ℕ) < k
        · rw [if_pos ⟨rfl, c⟩, if_pos c]
          rfl
        · rw [if_neg (fun d => c d.2), if_neg c, Complex.ofReal_zero]
      have b : (if I.k ≤ (i : ℕ) ∧ I.k ≤ (i : ℕ) then Y else 0) = if k ≤ (i : ℕ) then Y else 0 := by
        rw [hk]; simp only [and_self]
      rw [a, b]
      try rfl
    have Pre : (packedFrontE M Lb I D i i).re = X.re - W.p i - D i
        - (if (i : ℕ) < k then (I.shift M i).val - W.p i else 0) - S.re - (if k ≤ (i : ℕ) then Y.re else 0) := by
      rw [P]
      simp only [Complex.sub_re, Complex.ofReal_re]
      split_ifs <;> simp
    rw [hE, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq, Hx, Fsum, ← hS, sc, Pre,
      ti, Sre]
    simp only [Complex.ofReal_re]
    push_cast
    ring
  have Erow : ∀ i, ∑ j, ‖E i j‖ ≤ (sur i).val := by
    intro i
    have each : ∀ j, ‖E i j‖ ≤ ‖packedFrontE M Lb I D i j‖ := by
      intro j
      by_cases c : i = j
      · subst c
        rw [Ediag, Complex.norm_real]
        exact Complex.abs_re_le_norm _
      · rw [Eoff i j c]
    have a : 0 ≤ 40 * ((k + m : ℕ) : ℝ) * u ^ 2 := by positivity
    linarith [rowsum i, Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j]
  have eq : Matrix.diagonal (fun i => (2 : ℂ) ^ (-W.e i)) * W.matrix * Matrix.diagonal (fun i => (2 : ℂ) ^ (-W.e i))
      = W.F * Matrix.diagonal (fun c => (W.σ c : ℂ)) * W.Fᴴ + scatter (Fin.natAdd k) (Fin.natAdd k) C
        + Matrix.diagonal (fun i => (t i : ℂ)) + E := by
    have a : W.matrix = units W.e * H * units W.e := rfl
    change units (fun i => -W.e i) * W.matrix * units (fun i => -W.e i) = _
    rw [a, units_neg_cancel, hE]
    abel
  -- line 1162: the stored words of the complement
  have pack1 : ∀ a b : Fin m, (b : ℕ) ≤ a → ∀ c < nParts I.cx,
      |(((I.C M Lb).entry (k + a) (k + b) c).1.val + ((I.C M Lb).entry (k + a) (k + b) c).2.val)
        - (2 : ℝ) ^ (-92 : ℤ) * (packN M 92 ((I.C M Lb).entry (k + a) (k + b) c) : ℝ)| ≤ (2 : ℝ) ^ (-92 : ℤ) := by
    intro a b ab c hc
    have rep := (h.reports.2.2.2.1 (k + a) (k + b) (by omega) (by omega) (by have := a.isLt; omega) c hc).2
    have p := (NSOrbit.rnd_131 M 92 _ _ (by norm_num) (by norm_num) rep).2.2
    set v := ((I.C M Lb).entry (k + a) (k + b) c).1.val + ((I.C M Lb).entry (k + a) (k + b) c).2.val with hv
    set N := (packN M 92 ((I.C M Lb).entry (k + a) (k + b) c) : ℝ) with hN
    change |v * (2 : ℝ) ^ (92 : ℤ) - N| ≤ 1 at p
    have e : v - (2 : ℝ) ^ (-92 : ℤ) * N = (2 : ℝ) ^ (-92 : ℤ) * (v * 2 ^ (92 : ℤ) - N) := by
      have one : (2 : ℝ) ^ (-92 : ℤ) * 2 ^ (92 : ℤ) = 1 := by norm_num
      linear_combination (-v) * one
    rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 : ℝ) ^ (-92 : ℤ) by positivity)]
    exact mul_le_of_le_one_right (by positivity) p
  set Q : Fin m → Fin m → ℂ := fun a b => (2 : ℂ) ^ (-92 : ℤ) * ⟨(W.Ns a b).1, (W.Ns a b).2⟩ with hQ
  have two : (2 : ℂ) ^ (-92 : ℤ) = (((2 : ℝ) ^ (-92 : ℤ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_zpow, Complex.ofReal_ofNat]
  have dn : (1 : ℝ) ≤ ((I.cx.toNat + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have low : ∀ a b : Fin m, (b : ℕ) ≤ a →
      |((I.C M Lb).herm I.cx (k + a) (k + b)).re - (Q a b).re| ≤ (2 : ℝ) ^ (-92 : ℤ) ∧
      |((I.C M Lb).herm I.cx (k + a) (k + b)).im - (Q a b).im| ≤ (I.cx.toNat : ℝ) * (2 : ℝ) ^ (-92 : ℤ) := by
    intro a b ab
    have v : (I.C M Lb).herm I.cx (k + a) (k + b) = entryValue I.cx ((I.C M Lb).entry (k + a) (k + b)) := by
      unfold NSOrbit.Rnd2aDefs.PairMat.herm
      rw [if_pos (by omega)]
    have qre : (Q a b).re = (2 : ℝ) ^ (-92 : ℤ) * ((W.Ns a b).1 : ℝ) := by
      rw [hQ]; dsimp only; rw [two, Complex.re_ofReal_mul]
    have qim : (Q a b).im = (2 : ℝ) ^ (-92 : ℤ) * ((W.Ns a b).2 : ℝ) := by
      rw [hQ]; dsimp only; rw [two, Complex.im_ofReal_mul]
    have np : 0 < nParts I.cx := by rw [nParts_eq]; omega
    rw [v, qre, qim]
    refine ⟨pack1 a b ab 0 np, ?_⟩
    change |(if I.cx then _ else (0 : ℝ)) - (2 : ℝ) ^ (-92 : ℤ) *
      (((if I.cx then packN M 92 ((I.C M Lb).entry (k + a) (k + b) 1) else 0 : ℤ)) : ℝ)| ≤ _
    cases hcx : I.cx with
    | false => simp
    | true =>
      have := pack1 a b ab 1 (by rw [nParts_eq, hcx]; decide)
      simpa using this
  have lowC : ∀ a b : Fin m, (b : ℕ) < a → ‖C a b - Q a b‖ ≤ ((I.cx.toNat + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-92 : ℤ) := by
    intro a b ab
    have ne : a ≠ b := fun c => by rw [c] at ab; exact lt_irrefl _ ab
    rw [hC, left_off M Lb I k m a b ne]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    have l := low a b ab.le
    have e : ((I.cx.toNat + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-92 : ℤ)
        = (2 : ℝ) ^ (-92 : ℤ) + (I.cx.toNat : ℝ) * (2 : ℝ) ^ (-92 : ℤ) := by push_cast; ring
    rw [e]
    exact add_le_add l.1 l.2
  have packC : ∀ i j, ‖C i j - herm Q i j‖ ≤ ((I.cx.toNat + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-92 : ℤ) := by
    intro i j
    rcases lt_trichotomy i j with l | l | l
    · have a : herm Q i j = star (Q j i) := by
        unfold Cells.herm
        rw [if_neg (not_lt.2 l.le), if_pos l]
      have b : C i j = star (C j i) := (Ch.apply i j).symm
      rw [a, b, ← star_sub, norm_star]
      exact lowC j i l
    · subst l
      have a : herm Q i i = (((Q i i).re : ℝ) : ℂ) := by simp [Cells.herm]
      rw [a, hC, left_diag, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (low i i le_rfl).1.trans ?_
      exact le_mul_of_one_le_left (by positivity) dn
    · have a : herm Q i j = Q i j := by
        unfold Cells.herm
        rw [if_pos l]
      rw [a]
      exact lowC i j l
  -- the pivot rows
  have below : ∀ i : Fin (k + m), (i : ℕ) < k → (sur i).val < t i := by
    intro i hi
    have hik : (i : ℕ) < I.k := by omega
    have ctx := context h
    have sh := (NSOrbit.LapRnd123V0.sub_spec ctx i (inn i)).1
    unfold NSOrbit.LapRnd123V0.sub at sh
    rw [if_pos hik] at sh
    have pf := h.pendfin i (inn i)
    rw [if_pos hik] at pf
    have pg := pending_ge h (I.e1 M) i (e_pivot i hik) pf
    have acc := val_lt_of_fLt (surfin i) h.deltafin (h.accepted.1 i hik)
    refine elimination.factor.shift_above M h.deltafin sh pg.1 pg.2.1 ?_ (surfin i) acc ?_
    · have a : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-101 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact a.trans ((surbig i).trans acc.le)
    · have a : t i = D i + ((I.shift M i).val - W.p i) := by
        change (W.p i + D i + (if (i : ℕ) < k then (I.shift M i).val - W.p i else 0)) - W.p i = _
        rw [if_pos hi]; ring
      rw [a]
      exact le_add_of_nonneg_left (D0 i (inn i))
  have tR : ∀ i : Fin m, 0 ≤ t (Fin.natAdd k i) := by
    intro i
    have nk : ¬ ((Fin.natAdd k i : Fin (k + m)) : ℕ) < k := by rw [Fin.val_natAdd]; omega
    have a : t (Fin.natAdd k i) = D (Fin.natAdd k i : Fin (k + m)) := by
      change (W.p (Fin.natAdd k i) + D (Fin.natAdd k i : Fin (k + m)) + (if _ then _ else 0)) - W.p (Fin.natAdd k i) = _
      rw [if_neg nk]; ring
    rw [a]
    exact D0 _ (inn _)
  have m2 : k + m - k = m := Nat.add_sub_cancel_left k m
  set st : Fin m → Float64Val :=
    fun i => elimination.factor.PackedFront.conclude.stored M I.cx (k + m - k) (sur (Fin.natAdd k i)) with hst
  have stfin : ∀ i, (st i).IsFin := fun i => by
    rw [hst]; dsimp only; rw [m2]; exact h.stored i
  have sge : ∀ i : Fin m, (sur (Fin.natAdd k i)).val + (m * (I.cx.toNat + 1) : ℕ) * 2 ^ (-92 : ℤ) ≤ (st i).val := by
    intro i
    have a := stored_loss_ge M I.cx (n2 := m) (sur := sur (Fin.natAdd k i)) (by omega) (surbig _) (h.stored i)
    rw [hst]; dsimp only; rw [m2]; exact a
  obtain ⟨stpos, El⟩ := elimination.factor.conclude_algebra (K := k) (d := I.cx.toNat + 1) W.matrix E W.F W.σ C t
    (fun i => (sur i).val) W.e (fun i => ids (Fin.natAdd k i)) W.Ns st signs Eh Ch eq Erow packC sge below tR surpos
  have pos : ∀ i : Fin (k + m), (i : ℕ) < k → 0 < (W.v i - W.p i - (sur i).val) * (4 : ℝ) ^ W.e i :=
    fun i hi => El.1 i (fun c => (mem_keep i).1 c hi)
  refine ⟨⟨fun i => ⟨stfin i, stpos i⟩, fun i => ?_, fun i hi => ?_⟩, fun x => ?_⟩
  · dsimp only
    split_ifs with c
    · exact (pos i c).le
    · exact le_rfl
  · change 0 < if (i : ℕ) < k then _ else (0 : ℝ)
    rw [if_pos hi]
    exact pos i hi
  have one : ∀ y : Fin (k + m) → ℂ, (fun i => (2 : ℂ) ^ (-(0 : ℤ)) * y i) = y := fun y => by
    funext i; simp
  have key := close_turn (Fin.natAdd k) (fun _ => (0 : ℤ)) W.matrix W.matrix _ _ _ _ El (fun y => by rw [one])
    (fun z => by
      refine le_of_eq (congrArg (qf _) (funext fun i => ?_))
      simp) (x ∘ ids)
  unfold eliminate_fronts.Left.piv eliminate_fronts.Left.value eliminate_fronts.Left.neg
  dsimp only
  have w : ∀ i : Fin (k + m), (if i ∈ Finset.univ.image (Fin.natAdd k : Fin m → Fin (k + m)) then (0 : ℝ) else
        (W.v i - W.p i - (sur i).val) * (4 : ℝ) ^ W.e i * (4 : ℝ) ^ (0 : ℤ)) * ‖(x ∘ ids) i‖ ^ 2
      = (if (i : ℕ) < k then (W.v i - W.p i - (sur i).val) * (4 : ℝ) ^ W.e i else 0) * ‖x (ids i)‖ ^ 2 := by
    intro i
    by_cases c : (i : ℕ) < k
    · rw [if_neg (fun d => (mem_keep i).1 d c), if_pos c, zpow_zero, mul_one]; rfl
    · rw [if_pos ((mem_keep i).2 c), if_neg c]; rfl
  rw [Finset.sum_congr rfl fun i _ => w i] at key
  simp only [zpow_zero, mul_one] at key ⊢
  have negs := sum_negative (fun c : Fin k => W.σ c < 0)
    (fun c (i : Fin (k + m)) => W.F i c * (2 : ℂ) ^ W.e i) (x ∘ ids)
  rw [negs]
  exact key

/-- The form that the turn leaves is the stored complement `S` of the supporting model: words, exponents and losses of lines
1154-1163, and the names of the rows of `R`. -/
theorem form (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) (h : Run M Lb I site k m)
    (ids : Fin (k + m) → ℕ) (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn_packed M I.cx k m ids I.delta (run_data M Lb I site k m)) :
    ∃ em : s.m = m, ∀ a : Fin s.m,
      (∀ b : Fin s.m, (s.form.N a b).1 = (I.complement M Lb site).N a b 0 ∧
        (s.form.N a b).2 = if I.cx then (I.complement M Lb site).N a b 1 else 0) ∧
      s.form.e a = (I.complement M Lb site).expo a ∧
      s.form.loss a = (I.complement M Lb site).sur a ∧
      s.form.ids a = ids (Fin.natAdd k (a.cast em)) := by
  have hk := h.pivots
  have small : m < 2 ^ 30 := by have := h.size; have := h.order; omega
  obtain ⟨o, ho, e⟩ := out
  obtain ⟨-, -, -, -, rfl⟩ := ho
  obtain rfl : s = _ := e
  refine ⟨rfl, fun a => ⟨fun b => ?_, ?_, ?_, rfl⟩⟩
  · subst hk
    exact ⟨rfl, rfl⟩
  · subst hk
    rfl
  · rw [complement_loss M Lb I site k m hk h.order small]
    change elimination.factor.PackedFront.conclude.stored M I.cx (k + m - k)
      (elimination.factor.PackedFront.conclude.loss M I.cx (I.rAll M Lb site (Fin.natAdd k a))
        (I.rounds + I.forms.length + 1) (k + m)) = _
    rw [loss_eq h, Nat.add_sub_cancel_left]
    try rfl

/-- The negative functionals of the turn are at most the `n_neg` of the program (lines 740 and 1173: the length of the
list `neg`). Equality would need that `neg` has no column twice and none from `k` on; the model does not ask it. -/
theorem count_le (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) (ids : Fin (k + m) → ℕ)
    (s : eliminate_fronts.Left)
    (out : s ∈ eliminate_fronts.turn_packed M I.cx k m ids I.delta (run_data M Lb I site k m)) :
    s.cnt ≤ I.nNeg := by
  obtain ⟨o, ho, e⟩ := out
  obtain ⟨-, -, -, -, rfl⟩ := ho
  obtain rfl : s = _ := e
  change (Finset.univ.filter fun c : Fin k => I.sign c < 0).card ≤ I.neg.length
  refine le_trans ?_ (List.toFinset_card_le I.neg)
  refine Finset.card_le_card_of_injOn (fun c => (c : ℕ)) (fun c hc => ?_) (fun a _ b _ h => Fin.ext h)
  have neg := (Finset.mem_filter.1 hc).2
  unfold NSOrbit.Rnd2aDefs.PackedInput.sign at neg
  refine Finset.mem_coe.2 (List.mem_toFinset.2 ?_)
  split_ifs at neg with h
  · exact h
  · norm_num at neg

/-- The front matrix of the data does not depend on the exponents of the run: it is the sum of the parts minus their
losses, with all exponents 0. So the hypothesis `represents` of `eliminate_fronts.contract` speaks of the parts only. -/
theorem matrix_eq (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (site k m : ℕ) :
    (run_data M Lb I site k m).matrix = eliminate_fronts.frontMatrix (n := k + m) (fun _ => 0)
      (fun i j => assembledExact I.cx (I.forms.map FrontPart.form) (fun _ => 0) i j)
      (fun i => pendingExact (I.forms.map FrontPart.form) (fun _ => 0) i) := by
  set parts := I.forms.map FrontPart.form with hp
  have entry : ∀ i j : ℕ, (2 : ℂ) ^ (I.e M i) * assembledExact I.cx parts (I.e M) i j * (2 : ℂ) ^ (I.e M j)
      = assembledExact I.cx parts (fun _ => 0) i j := by
    intro i j
    unfold NSOrbit.Rnd2aDefs.assembledExact
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · push_cast
      simp only [sub_zero]
      rw [zpow_sub₀ (two_ne_zero' ℂ), zpow_sub₀ (two_ne_zero' ℂ)]
      field_simp
    · ring
  have loss : ∀ i : ℕ, (4 : ℝ) ^ (I.e M i) * pendingExact parts (I.e M) i = pendingExact parts (fun _ => 0) i := by
    intro i
    unfold NSOrbit.Rnd2aDefs.pendingExact
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · rw [sub_zero, mul_left_comm, ← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
      congr 2; ring
    · rw [mul_zero]
  change units (fun i : Fin (k + m) => I.e M i) *
      (herm (fun i j : Fin (k + m) => assembledExact I.cx parts (I.e M) i j)
        - Matrix.diagonal (fun i : Fin (k + m) => (pendingExact parts (I.e M) i : ℂ))) *
      units (fun i : Fin (k + m) => I.e M i) =
    units (fun _ : Fin (k + m) => 0) *
      (herm (fun i j : Fin (k + m) => assembledExact I.cx parts (fun _ => 0) i j)
        - Matrix.diagonal (fun i : Fin (k + m) => (pendingExact parts (fun _ => 0) i : ℂ))) *
      units (fun _ : Fin (k + m) => 0)
  have one : units (fun _ : Fin (k + m) => (0 : ℤ)) = 1 := by
    unfold units
    simp
  rw [one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  unfold units
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.sub_apply]
  have h : herm (fun i j : Fin (k + m) => assembledExact I.cx parts (fun _ => 0) i j) i j
      = (2 : ℂ) ^ (I.e M i) * herm (fun i j : Fin (k + m) => assembledExact I.cx parts (I.e M) i j) i j
        * (2 : ℂ) ^ (I.e M j) := by
    have real : ∀ z : ℂ, ∀ a : ℤ, star ((2 : ℂ) ^ a * z) = (2 : ℂ) ^ a * star z := fun z a => by
      rw [star_mul', star_zpow₀]
      simp
    unfold Cells.herm
    dsimp only
    split_ifs with h1 h2
    · rw [entry]
    · rw [← entry j i, mul_comm ((2 : ℂ) ^ (I.e M j) * _), real, real]
      ring
    · have e : i = j := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      subst e
      rw [← entry i i]
      have c : (2 : ℂ) ^ (I.e M i) = (((2 : ℝ) ^ (I.e M i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_zpow, Complex.ofReal_ofNat]
      rw [c, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
      push_cast
      ring
  rw [h]
  by_cases c : i = j
  · subst c
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← loss i]
    have four : (((4 : ℝ) ^ (I.e M i) : ℝ) : ℂ) = (2 : ℂ) ^ (I.e M i) * (2 : ℂ) ^ (I.e M i) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_zpow, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_ofNat]
    rw [Complex.ofReal_mul, four]
    ring
  · rw [Matrix.diagonal_apply_ne _ c, Matrix.diagonal_apply_ne _ c]
    ring

/-! ## Two called functions, wired into the per-row models of `factor.lean`

`facts` above does not use these models: it goes through the run of the supporting files. The two lemmas here give two
hypotheses of those models from the theorems about the called functions. -/

section Wiring

open arith.kernels.exact_arith
open arith.kernels.residue_product (ModPlan CrtTables BytesGood parts plan_product exactly digit38)
open arith.kernels.front_kernels (ScaleCall scale_pow2_kernel Scaled width)
open arith.kernels.balls (Memory)
open elimination.kernels.factor (reconstruct)
open elimination.factor (DPair part Sub1 RowChunk update_Z)

/-- `W` is what one call of `reconstruct` with `alpha = -1`, 90 bits and no report leaves of the pairs `V`, where the
bytes of the entry are those of the number `z` in units of `2^-180`. -/
def ReconstructCall (M : ArithModel) (cx : Bool) (z : ℂ) (V W : DPair (parts cx)) : Prop :=
  ∃ (L B n v : ℕ) (res : ℤ → BitVec 8) (p chan_stride : ℤ) (basis : ModPlan) (root : ℕ → ℕ) (X Y : ℤ),
    CrtTables cx L basis root ∧ n * parts cx ≤ 4 ∧ v < n ∧
    (∀ m < basis.n_mod, BytesGood cx res p chan_stride basis root m v X Y) ∧ 2 ≤ L ∧
    (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ plan_product basis ∧
    (∀ l < L, basis.prod_digits l = exactly (digit38 (plan_product basis) l)) ∧
    ((basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
      (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val)) ∧
    180 ≤ B ∧ (X : ℝ) = z.re * 2 ^ 180 ∧ (Y : ℝ) = z.im * 2 ^ 180 ∧
    ¬ (reconstruct M L cx n res p chan_stride basis 90 float64One.neg v (fun c => (V c).1) (fun c => (V c).2)).bad ∧
    W = fun c =>
      ((reconstruct M L cx n res p chan_stride basis 90 float64One.neg v (fun c => (V c).1) (fun c => (V c).2)).hi c,
       (reconstruct M L cx n res p chan_stride basis 90 float64One.neg v (fun c => (V c).1) (fun c => (V c).2)).lo c)

/-- The field `sub` of `Callees`, from `reconstruct_sub`: every output of `C.sub` is that of a call of `reconstruct`
for the sum of the products of the earlier chunks, and the two rows of `F` have norm at most 1. -/
lemma callees_sub (M : ArithModel) (cx : Bool) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i K : ℕ) (C : RowChunk (parts cx))
    (signs : ∀ c, ‖σ c‖ ≤ 1) (inK : C.j0 ≤ K) (rowi : ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1)
    (rowj : ∀ j, ∑ c ∈ Finset.range K, ‖F (C.col j) c‖ ^ 2 ≤ 1)
    (call : 0 < C.j0 → ∀ j V W, W ∈ C.sub j V → ReconstructCall M cx (update_Z F F σ 0 C.j0 (i, C.col j)) V W) :
    0 < C.j0 → ∀ j V W, W ∈ C.sub j V → ∀ c, Sub1 (part c (update_Z F F σ 0 C.j0 (i, C.col j))) (V c) (W c) := by
  intro pos j V W out c
  obtain ⟨L, B, n, v, res, p, chan_stride, basis, root, X, Y, tables, size, vlt, bytes, two, sizeP, prod, quot, bplan,
    hX, hY, good, rfl⟩ := call pos j V W out
  exact elimination.factor.reconstruct_sub M (fun c => (V c).1) (fun c => (V c).2) tables size vlt bytes two sizeP
    prod quot bplan _ (elimination.factor.update_norm signs rowi (rowj j) 0 C.j0 inK) hX hY good c

/-- `V'` is what one run of `scale_pow2_kernel` with the exponent `E`, not strict and without a mark, leaves of the
pairs `V` of one entry. -/
def ScaleRun (M : ArithModel) {d : ℕ} (E : ℤ) (V V' : DPair d) : Prop :=
  ∃ (C : ScaleCall) (grid : ℕ × ℕ) (before after : Memory) (changes : List FaultWord.Change) (i j : ℕ) (lo : ℤ),
    grid = ((C.ncol + 255) / 256, C.nrow) ∧
    (∀ i j, C.Counted i j → -2 ^ 31 ≤ C.exp i j ∧ C.exp i j < 2 ^ 31) ∧
    (∀ i j i' j', C.Counted i j → C.Counted i' j' → (i : ℤ) * C.ld + j = i' * C.ld + j' → i = i' ∧ j = j') ∧
    (∀ lo, C.lo = some lo → ∀ i j i' j' c c', C.Counted i j → C.Counted i' j' → c < width C.cx →
      c' < width C.cx → C.hi + C.place i j c ≠ lo + C.place i' j' c') ∧
    (after, changes) ∈ scale_pow2_kernel M C grid before ∧ ¬ FaultWord.Mark changes ∧
    C.Counted i j ∧ C.exp i j = E ∧ C.strict = false ∧ C.lo = some lo ∧ width C.cx = d ∧
    ∀ c : Fin d, before (C.hi + C.place i j c) = (V c).1 ∧ before (lo + C.place i j c) = (V c).2 ∧
      after (C.hi + C.place i j c) = (V' c).1 ∧ after (lo + C.place i j c) = (V' c).2

/-- The scaling hypothesis of `rows_of_x.contract`, from `scale_pow2_kernel.contract`: every output of `scale` is that
of a run of the kernel with the exponent `-e2`. -/
lemma rows_scaled (M : ArithModel) {d : ℕ} (p : ℤ) (scale : DPair d → Prog (DPair d))
    (call : ∀ V V', V' ∈ scale V → ScaleRun M (-(max p 0)) V V') :
    ∀ V V', V' ∈ scale V → max p 0 ≤ 900 ∧ ∀ c,
      Scaled M false (-(max p 0)) (V c).1 (V' c).1 ∧ Scaled M false (-(max p 0)) (V c).2 (V' c).2 := by
  intro V V' out
  obtain ⟨C, grid, before, after, changes, i, j, lo, blocks, sums, places, apart, run, clean, counted, ex, strict,
    low, wd, words⟩ := call V V' out
  have con := arith.kernels.front_kernels.scale_pow2_kernel.contract M C grid before after changes blocks sums places
    apart run
  have h := con.2.2.2.2.1 clean i j counted
  have small : max p 0 ≤ 900 := by
    have a := h.1
    rw [ex, abs_neg, abs_of_nonneg (le_max_right p 0)] at a
    exact a
  have one : ∀ c : Fin d,
      Scaled M false (-(max p 0)) (V c).1 (V' c).1 ∧ Scaled M false (-(max p 0)) (V c).2 (V' c).2 := by
    intro c
    have k := h.2 c (by rw [wd]; exact c.isLt)
    dsimp only at k
    obtain ⟨w1, w2, w3, w4⟩ := words c
    have a := k.1.2.2
    have b := (k.2 lo low).1
    rw [strict, ex, w1, w3] at a
    rw [strict, ex, w2, w4] at b
    exact ⟨a, b⟩
  exact ⟨small, one⟩

end Wiring

end elimination.packed_front

#print axioms elimination.packed_front.facts
#print axioms elimination.packed_front.form
#print axioms elimination.packed_front.count_le
#print axioms elimination.packed_front.matrix_eq
#print axioms elimination.packed_front.callees_sub
#print axioms elimination.packed_front.rows_scaled
