import Audit.Common.Matrix
import Audit.Common.BallExpr
import Audit.cells.band_closing
import Audit.arith.front
import Audit.arith.residue_product
import NSOrbit.Proofs.LapRnd142V2NoBreakdown
import NSOrbit.Proofs.OutsideV5WitnessMain
import NSOrbit.Proofs.Rnd143Main
import Batteries.Tactic.OpenPrivate

/-!
# `cells/elimination.py`: the bounds of a ball matrix, and the test of an approximate factor

Page: `elimination.md`. Here: `_entry_bound`, `_line_sums_bound`, `inverse_factor`, `eliminate_y`, `batch_from_ball`.
`FrequencyForm` is in `FrequencyForm.lean` and the files `FrequencyForm*.lean` of this folder.

`M` is the rounded arithmetic. Matrices are complex.

`_entry_bound` rests on the step for one entry of the supporting theorem `RND-143` (`NSOrbit.Rnd143Main.entryBound_ge_norm`,
private there). The part of that theorem on whole line sums is not used: it lets equal lines get equal sums, and here
a sum may take a different order in every line. So the sums are shown anew. The matrix part uses
`Common.inverse_bound_of_line_sum` for the upper half; the lower half is shown here.

The calls into the backend object `ar` are the definitions of `Audit/arith/backends.lean`: `mm`, `hm`, `evaluate`,
`accumulate`. `M` is the arithmetic, and `S`, `dispatch`, `smw`, `keepLow` are the switches and tables of the one object
`ar` of a run (`dispatch = true` is the value 'smw' of the switch). The contracts assume `BackendFits S` (the tables of
moduli fit; only the long way reads them). The model of the short way is that of `summation = 'two_pass'` (the default;
the certified caller, `cells/block_leaves.py:276`, does not set it).
`eliminate_y` uses `form_below_ball` of `Audit/arith/front.lean`.

What the theorems take as a parameter:
* `short_product_batch` of `arith/balls.py` (`inverse_factor` for stacked `H` only). The contract has the visible
  hypothesis `Multiplies short_product_batch`; its supplier is `batch_mul_multiplies`
  (`FrequencyFormProofs.lean`), from the theorem of the call in `Common/MatrixCallsBatch.lean`.

What the examples do not show: `inverse_factor.exists_example` gives a run with `refine`, where nothing bounds `eps`;
`eliminate_y.exists_example` is at order 0 with no mode, where the program itself would stop (line 156 divides by `N`).

`eliminate_y`, `inverse_factor` and `batch_from_ball` use no stand-in. `BallBackend.hm.placeholder` and
`accumulate.placeholder` are still defined below; no theorem uses them any more.

Where the constants of the floating point errors come from: `u = 2^-53` is not measured and not derived here. It is the
IEEE 754 binary64 format together with the assumption of `ArithModel` that each basic operation is correctly rounded
(`Common/Assumptions.md`, section 1). The other constants (`1 + 2^-50`, `1 + 2^-30`, `10^-6`, `2^-20`) are written in
the program, and Lean checks that they are large or small enough under that assumption.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open cells.band_closing (LineSumsLe)
open NSOrbit.Rnd1b (WidePart WideSizeCond)
open scoped Matrix ComplexOrder

open private entryBound_ge_norm abs_quad_re_le roundUp_eq isFloat64_roundUp from NSOrbit.Proofs.Rnd143Main

namespace cells.elimination

variable {m n nb : ℕ}

/-! ### `_entry_bound` -/

/-- Line 23. -/
noncomputable def ROUND_UP (M : ArithModel) : Float64Val := lit M (1 + 2 ^ (-50 : ℤ))

/-- Line 24. -/
noncomputable def SUM_UP (M : ArithModel) : Float64Val := lit M (1 + 2 ^ (-30 : ℤ))

/-- `_entry_bound`, lines 49-51, one entry: `s = |Re h| + |Im h|`, `t = s ROUND_UP`, `c = t + r`, `c ROUND_UP`. -/
noncomputable def entryBound (M : ArithModel) (a : ComplexBall) : Float64Val :=
  M.mul_rn (M.add_rn (M.mul_rn (M.add_rn a.hi.abs a.ihi.abs) (ROUND_UP M)) a.rad) (ROUND_UP M)

/-- `_entry_bound`, lines 49-51: the array of the bounds. -/
noncomputable def _entry_bound (M : ArithModel) (E : BallMat .complex m n) : Fin m → Fin n → Float64Val :=
  fun i j => entryBound M (E i j)

private lemma ROUND_UP_spec (M : ArithModel) : (ROUND_UP M).IsFin ∧ (ROUND_UP M).val = 1 + 2 ^ (-50 : ℤ) := by
  obtain ⟨h1, h2⟩ := lit_val M (x := 1 + 2 ^ (-50 : ℤ)) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  exact ⟨h1, h2.trans (rn_of_isFloat64 M isFloat64_roundUp)⟩

private lemma SUM_UP_spec (M : ArithModel) : (SUM_UP M).IsFin ∧ (SUM_UP M).val = 1 + 2 ^ (-30 : ℤ) := by
  obtain ⟨h1, h2⟩ := lit_val M (x := 1 + 2 ^ (-30 : ℤ)) (by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
  exact ⟨h1, h2.trans (rn_of_isFloat64 M isFloat64_sumFactor)⟩

private lemma entryBound_spec (M : ArithModel) {a : ComplexBall} {v : ℂ} (h : EnclosesC a v) :
    NonNegOrInf (entryBound M a) ∧ ((entryBound M a).IsFin →
      a.hi.IsFin ∧ a.ihi.IsFin ∧ a.rad.IsFin ∧ ‖v‖ ≤ (entryBound M a).val) := by
  obtain ⟨u1, u2⟩ := ROUND_UP_spec M
  have hp : NonNegOrInf (ROUND_UP M) := nonNegOrInf_of_fin u1 (by rw [u2]; positivity)
  refine ⟨nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_mul_rn M
    (nonNegOrInf_add_rn M (nonNegOrInf_abs _) (nonNegOrInf_abs _)) hp) h.1) hp, fun fin => ?_⟩
  have f3 := (mul_rn_isFin_args M fin).1
  obtain ⟨f2, fr⟩ := add_rn_isFin_args M f3
  obtain ⟨fre, fim⟩ := add_rn_isFin_args M (mul_rn_isFin_args M f2).1
  have fh : a.hi.IsFin := isFin_abs_iff.1 fre
  have fi : a.ihi.IsFin := isFin_abs_iff.1 fim
  obtain ⟨fl, fil, low, ilow, dist⟩ := h.finite fr fh fi
  refine ⟨fh, fi, fr, ?_⟩
  let old : NSOrbit.Rnd2bDefs.BallMat :=
    ⟨fun _ _ c => if c = 0 then a.hi else a.ihi, fun _ _ c => if c = 0 then a.lo else a.ilo, fun _ _ _ => a.rad⟩
  have ru : NSOrbit.Rnd2bDefs.roundUp = ROUND_UP M := by
    rw [roundUp_eq]
    exact eq_of_isFin_val trivial u1 (by rw [u2]; rfl)
  have e : NSOrbit.Rnd2bDefs.entryBound M true old 0 0 = entryBound M a := by
    unfold NSOrbit.Rnd2bDefs.entryBound entryBound
    rw [ru]
    rfl
  have out := entryBound_ge_norm M true old 0 0 v fh fl (fun _ => ⟨fi, fil⟩) fr (h.1.2 fr) dist (fun c hc => by
    rcases c with _ | _ | c
    · exact low
    · exact ilow
    · simp [NSOrbit.Rnd2aDefs.nParts] at hc)
  rw [e] at out
  exact out fin

/-- `_entry_bound`: each bound is `≥ 0`, or `+∞`, or not a number; if it is finite, then high words and radius of its
entry are finite and the bound is at least `|V i j|`. -/
theorem _entry_bound.contract (M : ArithModel) {E : BallMat .complex m n} {V : Matrix (Fin m) (Fin n) ℂ}
    (E_encloses : EnclosesMat E V) (i : Fin m) (j : Fin n) :
    NonNegOrInf (_entry_bound M E i j) ∧ ((_entry_bound M E i j).IsFin →
      ((E i j).hi.IsFin ∧ (E i j).rad.IsFin) ∧ ‖V i j‖ ≤ (_entry_bound M E i j).val) := by
  obtain ⟨h1, h2⟩ := entryBound_spec M (a := E i j) (E_encloses i j)
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨a, b, c, d⟩ := h2 h
  exact ⟨⟨⟨a, b⟩, c⟩, d⟩

/-! ### Sums and maxima of bounds -/

/-- One line: the computed sum `q` of bounds against the exact numbers `v` below them. -/
private lemma line_spec (M : ArithModel) {x : Fin n → Float64Val} {v : Fin n → ℝ} {q : Float64Val}
    (hq : q ∈ torch.sum M x) (hx : ∀ j, NonNegOrInf (x j) ∧ ((x j).IsFin → v j ≤ (x j).val)) :
    NonNegOrInf q ∧ (q.IsFin → (∀ j, (x j).IsFin) ∧ (1 - u) ^ (n - 1) * ∑ j, v j ≤ q.val ∧
      (q.val < 2 ^ (-1022 : ℤ) → ∑ j, v j ≤ q.val)) := by
  obtain ⟨h1, h2⟩ := torch.sum_lower M hq fun j => (hx j).1
  refine ⟨h1, fun hf => ?_⟩
  obtain ⟨h3, h4⟩ := h2 hf
  have le : ∑ j, v j ≤ ∑ j, (x j).val := Finset.sum_le_sum fun j _ => (hx j).2 (h3 j)
  refine ⟨h3, (mul_le_mul_of_nonneg_left le (one_sub_u_pow_nonneg _)).trans h4, fun small => ?_⟩
  exact le.trans (torch.sum_small M hq (fun j => (hx j).1) hf small).le

/-- The largest of numbers that are never below 0. -/
private lemma max_spec {k : ℕ} {x : Fin k → Float64Val} {q : Float64Val} (hq : q ∈ torch.max x)
    (hx : ∀ i, NonNegOrInf (x i)) : NonNegOrInf q ∧ (q.IsFin → ∀ i, (x i).IsFin ∧ (x i).val ≤ q.val) := by
  obtain ⟨⟨i, rfl⟩, h⟩ := hq
  refine ⟨hx i, fun hf j => ?_⟩
  rcases h with h | h
  · rw [h] at hf; exact hf.elim
  · have h1 := h j
    have h2 := hx j
    revert h1 h2 hf
    rcases x i with ⟨a, ha⟩ | _ | _ | _ <;> rcases x j with ⟨b, hb⟩ | _ | _ | _ <;>
      simp +contextual [Float64Val.le, Float64Val.IsFin, Float64Val.val, NonNegOrInf]

private lemma maximum_spec {a b q : Float64Val} (hq : q ∈ torch.maximum a b) (ha : NonNegOrInf a)
    (hb : NonNegOrInf b) :
    NonNegOrInf q ∧ (q.IsFin → (a.IsFin ∧ a.val ≤ q.val) ∧ (b.IsFin ∧ b.val ≤ q.val)) := by
  obtain ⟨h1, h2⟩ := max_spec hq (by intro i; fin_cases i <;> [exact ha; exact hb])
  exact ⟨h1, fun h => ⟨h2 h 0, h2 h 1⟩⟩

/-- A sum of at most `2^20` terms loses at most the factor `1 + 2^-32`. -/
private lemma cover32 {k : ℕ} (order : k ≤ 2 ^ 20) {S r : ℝ} (S0 : 0 ≤ S) (h : (1 - u) ^ (k - 1) * S ≤ r) :
    S ≤ (1 + 2 ^ (-32 : ℤ)) * r := by
  have c1 := bernoulli_one_sub_u (k - 1)
  have c2 : ((k - 1 : ℕ) : ℝ) ≤ 2 ^ 20 := by exact_mod_cast (Nat.sub_le k 1).trans order
  have c3 : 1 - 2 ^ 20 * u ≤ (1 - u) ^ (k - 1) :=
    le_trans (by have := mul_le_mul_of_nonneg_right c2 u_nonneg; linarith) c1
  have cst : 1 ≤ (1 + 2 ^ (-32 : ℤ)) * (1 - 2 ^ 20 * u) := by rw [u_eq]; norm_num
  calc S ≤ ((1 + 2 ^ (-32 : ℤ)) * (1 - 2 ^ 20 * u)) * S := le_mul_of_one_le_left S0 cst
    _ = (1 + 2 ^ (-32 : ℤ)) * ((1 - 2 ^ 20 * u) * S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right c3 S0).trans h) (by positivity)

/-- The rounded product `r (1 + 2^-30)` covers a sum that exceeds `r` by at most the factor `1 + 2^-32`. -/
private lemma cover30 (M : ArithModel) {S : ℝ} {r : Float64Val} (rf : r.IsFin) (r0 : 0 ≤ r.val)
    (large : S ≤ (1 + 2 ^ (-32 : ℤ)) * r.val) (small : r.val < 2 ^ (-1022 : ℤ) → S ≤ r.val) :
    S ≤ M.rn (r.val * (1 + 2 ^ (-30 : ℤ))) := by
  have p0 : (0 : ℝ) ≤ 2 ^ (-30 : ℤ) := by positivity
  have mono : r.val ≤ r.val * (1 + 2 ^ (-30 : ℤ)) := le_mul_of_one_le_right r0 (le_add_of_nonneg_right p0)
  rcases lt_or_ge r.val (2 ^ (-1022 : ℤ)) with h | h
  · refine (small h).trans ?_
    exact (rn_of_unbounded M (isFloat64Unbounded_val rf)).symm.le.trans (rn_mono M mono)
  · refine large.trans (le_trans ?_ (rn_ge_of_normal M (h.trans mono)))
    have cst : (1 : ℝ) + 2 ^ (-32 : ℤ) ≤ (1 - u) * (1 + 2 ^ (-30 : ℤ)) := by rw [u_eq]; norm_num
    calc _ ≤ ((1 - u) * (1 + 2 ^ (-30 : ℤ))) * r.val := mul_le_mul_of_nonneg_right cst r0
      _ = _ := by ring

/-- For fewer than `2^13` terms and a result in the normal range, `r (1 + 2^-40)`, rounded, is enough. -/
private lemma cover40 (M : ArithModel) {k : ℕ} (order : k < 2 ^ 13) (pos : 0 < k) {S r : ℝ} (S0 : 0 ≤ S)
    (h : (1 - u) ^ (k - 1) * S ≤ r) (normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ r) :
    S ≤ M.rn (r * (1 + 2 ^ (-40 : ℤ))) := by
  have r0 : 0 ≤ r := le_trans (by positivity) normal
  have p0 : (0 : ℝ) ≤ 2 ^ (-40 : ℤ) := by positivity
  have mono : r ≤ r * (1 + 2 ^ (-40 : ℤ)) := le_mul_of_one_le_right r0 (le_add_of_nonneg_right p0)
  refine le_trans ?_ (rn_ge_of_normal M (normal.trans mono))
  have c1 := bernoulli_one_sub_u k
  have c2 : (k : ℝ) ≤ 8191 := by exact_mod_cast (by omega : k ≤ 8191)
  have c3 : 1 - 8191 * u ≤ (1 - u) ^ k :=
    le_trans (by have := mul_le_mul_of_nonneg_right c2 u_nonneg; linarith) c1
  have cst : 1 ≤ (1 + 2 ^ (-40 : ℤ)) * (1 - 8191 * u) := by rw [u_eq]; norm_num
  have split : (1 - u) ^ k = (1 - u) * (1 - u) ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have one : S ≤ (1 + 2 ^ (-40 : ℤ)) * ((1 - u) ^ k * S) := by
    refine le_trans (le_mul_of_one_le_left S0 cst) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c3 S0) (by positivity)
  refine one.trans ?_
  rw [split, mul_assoc]
  calc (1 + 2 ^ (-40 : ℤ)) * ((1 - u) * ((1 - u) ^ (k - 1) * S))
      ≤ (1 + 2 ^ (-40 : ℤ)) * ((1 - u) * r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h one_sub_u_nonneg) (by positivity)
    _ = _ := by ring

/-! ### `_line_sums_bound` -/

/-- `_line_sums_bound`, lines 54-57. -/
noncomputable irreducible_def _line_sums_bound (M : ArithModel) (E : BallMat .complex n n) : Prog Float64Val := do
  let b := _entry_bound M E
  let columns ← Prog.each fun j => torch.sum M fun i => b i j
  let largest_column ← torch.max columns
  let rows ← Prog.each fun i => torch.sum M fun j => b i j
  let largest_row ← torch.max rows
  torch.maximum largest_column largest_row

/-- With at least one row there is a result. -/
theorem _line_sums_bound.exists_result (M : ArithModel) (hn : 0 < n) (E : BallMat .complex n n) :
    ∃ r, r ∈ _line_sums_bound M E := by
  rw [_line_sums_bound_def]
  exact Prog.exists_bind (Prog.exists_each fun _ => torch.exists_sum M _) fun _ _ =>
    Prog.exists_bind (torch.exists_max hn _) fun _ _ =>
    Prog.exists_bind (Prog.exists_each fun _ => torch.exists_sum M _) fun _ _ =>
    Prog.exists_bind (torch.exists_max hn _) fun _ _ => torch.exists_maximum _ _

/-- The assumptions of `_line_sums_bound.contract` can hold together. -/
theorem _line_sums_bound.exists_example (M : ArithModel) :
    ∃ (E : BallMat .complex 1 1) (V : Matrix (Fin 1) (Fin 1) ℂ) (r : Float64Val),
      EnclosesMat E V ∧ 1 ≤ 2 ^ 20 ∧ r ∈ _line_sums_bound M E := by
  obtain ⟨r, hr⟩ := _line_sums_bound.exists_result M Nat.one_pos (fun _ _ => BallOf.unknown .complex)
  exact ⟨_, 0, r, fun _ _ => BallOf.unknown_encloses .complex (z := 0) (fun h => by cases h), by norm_num, hr⟩

/-- The ball matrix `E`, of order at most `2^20`, encloses `V`; `r` is the returned number.
It is `≥ 0`, or `+∞`, or not a number. If it is finite, then all high words and radii of `E` are finite and, for each
row and each column of `|V|`:
1. the sum is at most `(1 + 2^-32) r`; it is at most `r` if `r < 2^-1022`; hence it is at most `RN(r (1 + 2^-30))`;
2. if the order is below `2^13` and `r ≥ 2^-1022`, it is at most `RN(r (1 + 2^-40))`. -/
theorem _line_sums_bound.contract (M : ArithModel) {E : BallMat .complex n n} {V : Matrix (Fin n) (Fin n) ℂ}
    (E_encloses : EnclosesMat E V) (order : n ≤ 2 ^ 20) {r : Float64Val} (out : r ∈ _line_sums_bound M E) :
    NonNegOrInf r ∧ (r.IsFin →
      (∀ i j, (E i j).hi.IsFin ∧ (E i j).rad.IsFin) ∧
      LineSumsLe V ((1 + 2 ^ (-32 : ℤ)) * r.val) ∧
      (r.val < 2 ^ (-1022 : ℤ) → LineSumsLe V r.val) ∧
      LineSumsLe V (M.rn (r.val * (1 + 2 ^ (-30 : ℤ)))) ∧
      (n < 2 ^ 13 → (2 : ℝ) ^ (-1022 : ℤ) ≤ r.val → LineSumsLe V (M.rn (r.val * (1 + 2 ^ (-40 : ℤ)))))) := by
  rw [_line_sums_bound_def] at out
  simp only [Prog.mem_bind, Prog.mem_each] at out
  obtain ⟨cols, hcols, c, hc, rows, hrows, w, hw, hr⟩ := out
  have ent := fun i j => _entry_bound.contract M E_encloses i j
  have col := fun j => line_spec M (v := fun i => ‖V i j‖) (hcols j)
    fun i => ⟨(ent i j).1, fun h => ((ent i j).2 h).2⟩
  have row := fun i => line_spec M (v := fun j => ‖V i j‖) (hrows i)
    fun j => ⟨(ent i j).1, fun h => ((ent i j).2 h).2⟩
  obtain ⟨c0, c1⟩ := max_spec hc fun j => (col j).1
  obtain ⟨w0, w1⟩ := max_spec hw fun i => (row i).1
  obtain ⟨r0, r1⟩ := maximum_spec hr c0 w0
  refine ⟨r0, fun h => ?_⟩
  obtain ⟨⟨cf, cle⟩, ⟨wf, wle⟩⟩ := r1 h
  have rows_le : ∀ i, (1 - u) ^ (n - 1) * ∑ j, ‖V i j‖ ≤ r.val ∧
      (r.val < 2 ^ (-1022 : ℤ) → ∑ j, ‖V i j‖ ≤ r.val) := fun i => by
    obtain ⟨qf, qle⟩ := w1 wf i
    obtain ⟨-, a, b⟩ := (row i).2 qf
    exact ⟨a.trans (qle.trans wle), fun s => (b ((qle.trans wle).trans_lt s)).trans (qle.trans wle)⟩
  have cols_le : ∀ j, (1 - u) ^ (n - 1) * ∑ i, ‖V i j‖ ≤ r.val ∧
      (r.val < 2 ^ (-1022 : ℤ) → ∑ i, ‖V i j‖ ≤ r.val) := fun j => by
    obtain ⟨qf, qle⟩ := c1 cf j
    obtain ⟨-, a, b⟩ := (col j).2 qf
    exact ⟨a.trans (qle.trans cle), fun s => (b ((qle.trans cle).trans_lt s)).trans (qle.trans cle)⟩
  have s0 : ∀ i, 0 ≤ ∑ j, ‖V i j‖ := fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have t0 : ∀ j, 0 ≤ ∑ i, ‖V i j‖ := fun j => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have rnn := r0.2 h
  refine ⟨fun i j => ?_,
    ⟨fun i => cover32 order (s0 i) (rows_le i).1, fun j => cover32 order (t0 j) (cols_le j).1⟩,
    fun s => ⟨fun i => (rows_le i).2 s, fun j => (cols_le j).2 s⟩,
    ⟨fun i => cover30 M h rnn (cover32 order (s0 i) (rows_le i).1) (rows_le i).2,
      fun j => cover30 M h rnn (cover32 order (t0 j) (cols_le j).1) (cols_le j).2⟩,
    fun small normal => ⟨fun i => cover40 M small i.pos (s0 i) (rows_le i).1 normal,
      fun j => cover40 M small j.pos (t0 j) (cols_le j).1 normal⟩⟩
  obtain ⟨qf, -⟩ := w1 wf i
  exact ((ent i j).2 (((row i).2 qf).1 j)).1

/-! ### Exact balls

The loop of `inverse_factor` sets radii to 0. What is left is a pair of words for each part, and it stands for the
exact number `hi + lo`. -/

open Classical in
/-- The exact number of a pair of words; 0 if the high word is not finite. -/
noncomputable def part (h l : Float64Val) : ℝ := if h.IsFin then h.val + l.val else 0

/-- The exact number of a complex ball with radius 0. -/
noncomputable def exactOf (a : ComplexBall) : ℂ := ⟨part a.hi a.lo, part a.ihi a.ilo⟩

/-- The exact matrix of a ball matrix with radii 0. -/
noncomputable def exactMat (L : BallMat .complex m n) : Matrix (Fin m) (Fin n) ℂ := fun i j => exactOf (L i j)

/-- The low word is small: if `h` is finite, then so is `l`, and `|l| ≤ u |h|`. -/
private def Small (h l : Float64Val) : Prop := h.IsFin → l.IsFin ∧ |l.val| ≤ u * |h.val|

private structure Exact (a : ComplexBall) : Prop where
  rad : a.rad = float64Zero
  re : Small a.hi a.lo
  im : Small a.ihi a.ilo

private lemma widePart {h l : Float64Val} (s : Small h l) :
    WidePart h l 0 0 (part h l) ∧ partErrSq h l (part h l) = 0 := by
  rcases h with ⟨x, hx⟩ | _ | _ | _
  · obtain ⟨lf, low⟩ := s trivial
    obtain ⟨y, hy, rfl⟩ := exists_finite_of_isFin lf
    have e : part (.finite x hx) (.finite y hy) = x + y := if_pos trivial
    rw [e]
    exact ⟨⟨hx, hy, isFloat64_zero, le_rfl, Or.inl low⟩, by simp [partErrSq]⟩
  all_goals
    rcases l with ⟨y, hy⟩ | _ | _ | _ <;> simp [WidePart, partErrSq, part, Float64Val.IsFin]

/-- An exact ball encloses its exact number. -/
private lemma Exact.encloses {a : ComplexBall} (e : Exact a) : EnclosesC a (exactOf a) := by
  obtain ⟨hi, lo, ihi, ilo, rad⟩ := a
  obtain ⟨hr, re, im⟩ := e
  dsimp only at hr re im
  subst hr
  refine ⟨nonNegOrInf_zero, ?_⟩
  change (0 : ℝ) ≤ 0 ∧ Real.sqrt (partErrSq hi lo (part hi lo) + partErrSq ihi ilo (part ihi ilo)) ≤ 0 ∧
    WidePart hi lo 0 (0 - Real.sqrt (partErrSq hi lo (part hi lo) + partErrSq ihi ilo (part ihi ilo))) (part hi lo) ∧
    WidePart ihi ilo 0 (0 - Real.sqrt (partErrSq hi lo (part hi lo) + partErrSq ihi ilo (part ihi ilo)))
      (part ihi ilo)
  rw [(widePart re).2, (widePart im).2, add_zero, Real.sqrt_zero, sub_zero]
  exact ⟨le_rfl, le_rfl, (widePart re).1, (widePart im).1⟩

/-! ### `inverse_factor` -/

/-- A product of two batches of ball matrices; the mark is `true` if a bit of the fault word was set. -/
abbrev BatchProduct (nb n : ℕ) :=
  (Fin nb → BallMat .complex n n) → (Fin nb → BallMat .complex n n) →
    Prog ((Fin nb → BallMat .complex n n) × Bool)

/-- What the pages conclude for `mm` (`arith/backends.md`, `BallBackend.mm`, 1 and 3) and `short_product_batch`
(`arith/balls.md`): without a fault, each result encloses the product, and if all its radii are finite, then all high
words and radii of the left factor are finite. -/
def Multiplies (mul : BatchProduct nb n) : Prop :=
  ∀ A B P, (P, false) ∈ mul A B → ∀ X Y : Fin nb → Matrix (Fin n) (Fin n) ℂ,
    (∀ z, EnclosesMat (A z) (X z)) → (∀ z, EnclosesMat (B z) (Y z)) →
    ∀ z, EnclosesMat (P z) (X z * Y z) ∧
      ((∀ i j, (P z i j).rad.IsFin) → ∀ i s, (A z i s).hi.IsFin ∧ (A z i s).rad.IsFin)

/-- `ar.mm`, for each member. -/
noncomputable def mm_each (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) :
    BatchProduct nb n := fun A B => do
  let out : Fin nb → BallMat .complex n n × Bool ← Prog.each fun z =>
    BallBackend.mm M S dispatch smw (k₁ := .complex) (k₂ := .complex) (A z) (B z)
  return (fun z => (out z).1, decide (∃ z, (out z).2 = true))

theorem mm_each.multiplies (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) :
    Multiplies (mm_each (nb := nb) (n := n) M S dispatch smw) := by
  intro A B P h X Y hA hB z
  simp only [mm_each, Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq] at h
  obtain ⟨out, hout, hP, hf⟩ := h
  have f : (out z).2 = false := by
    have := of_decide_eq_false hf.symm
    simpa using fun e => this ⟨z, e⟩
  obtain ⟨a, b, -⟩ := BallBackend.mm.contract M S fits dispatch smw _ _ (hout z) f (X z) (Y z) (hA z) (hB z)
  rw [hP]
  exact ⟨a, fun fin i s => (b i ⟨0, i.pos⟩ (fin _ _)).1 s⟩

/-- On the short way of `mm` (for two complex factors: at most 100 columns, or the switch `dispatch`) there is a result
without a report. For the long way no such run is shown here. -/
theorem mm_each.exists_result (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (short : arith.MatrixCalls.mm_short .complex .complex dispatch smw n n n)
    (A B : Fin nb → BallMat .complex n n) : ∃ P, (P, false) ∈ mm_each M S dispatch smw A B := by
  have small : ¬ 2000000 < n := by
    rcases short with h | h
    · simp only [arith.MatrixCalls.isC, Bool.and_self, if_true] at h
      omega
    · have := h.2.1
      omega
  have one : ∀ z, ∃ P : BallMat .complex n n,
      (P, false) ∈ BallBackend.mm M S dispatch smw (k₁ := .complex) (k₂ := .complex) (A z) (B z) := fun z =>
    arith.MatrixCalls.exists_mm M dispatch smw (BallBackend.product_nt M S (A z) (fun i j => B z j i)) (A z) (B z)
      short (fun h => absurd h small)
  choose P hP using one
  refine ⟨P, ?_⟩
  simp only [mm_each, Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq]
  exact ⟨fun z => (P z, false), hP, rfl, by simp⟩

/-- Lines 279-284, `residual(L)`: `(L (H L^H) - I).evaluate()`. -/
noncomputable def residual (M : ArithModel) (mul : BatchProduct nb n) (H L : Fin nb → BallMat .complex n n) :
    Prog ((Fin nb → BallMat .complex n n) × Bool) := do
  let (Q, f₁) ← mul H (fun z => BallBackend.adjoint (L z))
  let (P, f₂) ← mul L Q
  let E : Fin nb → BallMat .complex n n ← Prog.each fun z =>
    BallBackend.evaluate M true (k₁ := .complex) (k₂ := .real) (P z) (BallBackend.data (eye n))
  return (E, f₁ || f₂)

/-- Line 290: the ball of `x` with radius 0. -/
noncomputable def zeroRad (a : ComplexBall) : ComplexBall := ⟨a.hi, a.lo, a.ihi, a.ilo, float64Zero⟩

/-- Lines 289-290. `D` is the array `.5 * (E.hi @ L.hi)`, a floating product about which nothing is assumed. The
formula `L - Ball.leaf(D)` is computed by `ball_add` and `ball_neg`. -/
noncomputable def refineStep (M : ArithModel) (L : Fin nb → BallMat .complex n n) :
    Prog (Fin nb → BallMat .complex n n) := do
  let D ← Prog.any (α := Fin nb → Arr .complex n n) fun _ => True
  return fun z i j =>
    zeroRad (BallOf.add M (k₁ := .complex) (k₂ := .complex) (L z i j)
      (BallOf.neg (BallOf.point (k := .complex) (D z i j))))

/-- Lines 286-295: at most `steps` steps. Whether the loop goes on (lines 292-295) may come out either way. -/
noncomputable def refineSteps (M : ArithModel) (mul : BatchProduct nb n) (H : Fin nb → BallMat .complex n n) :
    ℕ → (Fin nb → BallMat .complex n n) × (Fin nb → BallMat .complex n n) × Bool →
      Prog ((Fin nb → BallMat .complex n n) × (Fin nb → BallMat .complex n n) × Bool)
  | 0, s => pure s
  | k + 1, (L, _, f) => do
    let L' ← refineStep M L
    let (E', f') ← residual M mul H L'
    let again ← Prog.any (α := Bool) fun _ => True
    if again then refineSteps M mul H k (L', E', f || f') else pure (L', E', f || f')

/-- `inverse_factor`, lines 255-299, with ball arithmetic, for a batch of `nb` matrices (`nb = 1`: one matrix).
`stacked` is the test of line 276; then `short_product_batch` does the products. Returns the factor, `eps` and the
mark of the fault word. If a test fails, there is no result. The diagonal `d`, `rsqrt(d)` and the equilibrated matrix
only choose the numbers that `cholesky_ex` and `solve_triangular` see, and about their results nothing is assumed. -/
noncomputable irreducible_def inverse_factor (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (dispatch : Bool) (smw : ℕ) (stacked : Bool)
    (short_product_batch : BatchProduct nb n) (H : Fin nb → BallMat .complex n n) (refine : Bool) :
    Prog ((Fin nb → BallMat .complex n n) × (Fin nb → Float64Val) × Bool) := do
  let g := fun z => BallBackend.mid (H z)
  Prog.require (∀ z i, float64Zero.lt (g z i i).1)
  let C ← Prog.each fun z => torch.cholesky (g z)
  let failed ← Prog.any (α := Fin nb → Bool) fun _ => True
  Prog.require (refine = true ∨ ∀ z, failed z = false)
  let L₀ ← Prog.each fun z => torch.solve_triangular (C z)
  let L₁ : Fin nb → Arr .complex n n := fun z =>
    if refine && failed z then fun i j => ((eye n i j : Float64Val), float64Zero) else L₀ z
  let mul := if stacked then short_product_batch else mm_each M S dispatch smw
  let L₂ : Fin nb → BallMat .complex n n := fun z => BallBackend.data (L₁ z)
  let (E₀, f₀) ← residual M mul H L₂
  let (L, E, f) ← refineSteps M mul H (if refine then 5 else 0) (L₂, E₀, f₀)
  let b := fun z => _entry_bound M (E z)
  let rows ← Prog.each fun z => Prog.each fun i => torch.sum M fun j => b z i j
  let largest_row ← Prog.each fun z => torch.max (rows z)
  let columns ← Prog.each fun z => Prog.each fun j => torch.sum M fun i => b z i j
  let largest_column ← Prog.each fun z => torch.max (columns z)
  let largest ← Prog.each fun z => torch.maximum (largest_row z) (largest_column z)
  let eps := fun z => M.mul_rn (largest z) (SUM_UP M)
  Prog.require (refine = true ∨ ∀ z, (eps z).lt (lit M (1 / 10 ^ 6)))
  return (L, eps, f)

/-! #### Existence -/

private lemma exists_residual (M : ArithModel) {mul : BatchProduct nb n} (hmul : ∀ A B, ∃ P, (P, false) ∈ mul A B)
    (H L : Fin nb → BallMat .complex n n) : ∃ E, (E, false) ∈ residual M mul H L := by
  obtain ⟨Q, hQ⟩ := hmul H (fun z => BallBackend.adjoint (L z))
  obtain ⟨P, hP⟩ := hmul L Q
  choose E hE using fun z => BallBackend.evaluate.has_result M true (P z) (BallBackend.data (eye n))
  exact ⟨E, (Q, false), hQ, (P, false), hP, E, hE, rfl⟩

private lemma exists_refineSteps (M : ArithModel) {mul : BatchProduct nb n}
    (hmul : ∀ A B, ∃ P, (P, false) ∈ mul A B) (H L E : Fin nb → BallMat .complex n n) (k : ℕ) :
    ∃ L' E', (L', E', false) ∈ refineSteps M mul H k (L, E, false) := by
  cases k with
  | zero => exact ⟨L, E, rfl⟩
  | succ k =>
    obtain ⟨L', hL'⟩ : ∃ L', L' ∈ refineStep M L := ⟨_, fun _ _ _ => (float64Zero, float64Zero), trivial, rfl⟩
    obtain ⟨E', hE'⟩ := exists_residual M hmul H L'
    refine ⟨L', E', L', hL', (E', false), hE', false, trivial, ?_⟩
    rfl

/-- With `refine`, a positive diagonal and products that can run without a fault, there is a result without a fault.
For stacked matrices that is assumed of `short_product_batch`; for one matrix it is shown on the short way of `mm`. -/
theorem inverse_factor.exists_result (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (hn : 0 < n) (stacked : Bool) (short_product_batch : BatchProduct nb n)
    (runs : stacked = true → ∀ A B, ∃ P, (P, false) ∈ short_product_batch A B)
    (short : stacked = false → arith.MatrixCalls.mm_short .complex .complex dispatch smw n n n) (H : Fin nb → BallMat .complex n n)
    (diagonal : ∀ z i, float64Zero.lt (BallBackend.mid (H z) i i).1) :
    ∃ L eps, (L, eps, false) ∈ inverse_factor M S dispatch smw stacked short_product_batch H true := by
  have hmul : ∀ A B, ∃ P, (P, false) ∈
      (if stacked then short_product_batch else mm_each M S dispatch smw) A B := by
    cases stacked
    · exact mm_each.exists_result M S dispatch smw (short rfl)
    · exact runs rfl
  simp only [inverse_factor_def]
  obtain ⟨C, hC⟩ := Prog.exists_each fun z => torch.exists_cholesky (BallBackend.mid (H z))
  obtain ⟨L₀, hL₀⟩ := Prog.exists_each fun z => torch.exists_solve_triangular (C z)
  let L₂ : Fin nb → BallMat .complex n n := fun z => BallBackend.data
    (if true && false then fun i j => ((eye n i j : Float64Val), float64Zero) else L₀ z)
  obtain ⟨E₀, hE₀⟩ := exists_residual M hmul H L₂
  obtain ⟨L, E, hLE⟩ := exists_refineSteps M hmul H L₂ E₀ 5
  obtain ⟨rows, hrows⟩ := Prog.exists_each fun z => Prog.exists_each fun i =>
    torch.exists_sum M fun j => _entry_bound M (E z) i j
  obtain ⟨lr, hlr⟩ := Prog.exists_each fun z => torch.exists_max hn (rows z)
  obtain ⟨cols, hcols⟩ := Prog.exists_each fun z => Prog.exists_each fun j =>
    torch.exists_sum M fun i => _entry_bound M (E z) i j
  obtain ⟨lc, hlc⟩ := Prog.exists_each fun z => torch.exists_max hn (cols z)
  obtain ⟨l, hl⟩ := Prog.exists_each fun z => torch.exists_maximum (lr z) (lc z)
  exact ⟨L, fun z => M.mul_rn (l z) (SUM_UP M), (), diagonal, C, hC, fun _ => false, trivial, (), Or.inl trivial,
    L₀, hL₀, (E₀, false), hE₀, (L, E, false), hLE, rows, hrows, lr, hlr, cols, hcols, lc, hlc, l, hl, (),
    Or.inl trivial, rfl⟩

/-! #### The loop keeps the meaning of `L` and `E` -/

/-- `E` encloses `L X L^H - I` for the exact numbers of `L`; finite radii of `E` show that `L` is finite. -/
private def IsResidual (X : Fin nb → Matrix (Fin n) (Fin n) ℂ) (L E : Fin nb → BallMat .complex n n) : Prop :=
  ∀ z, EnclosesMat (E z) (exactMat (L z) * X z * (exactMat (L z))ᴴ - 1) ∧
    ((∀ i j, (E z i j).rad.IsFin) → ∀ i s, (L z i s).hi.IsFin)

private lemma residual_spec (M : ArithModel) {mul : BatchProduct nb n} (mulOK : Multiplies mul)
    {H L E : Fin nb → BallMat .complex n n} {X : Fin nb → Matrix (Fin n) (Fin n) ℂ}
    (hH : ∀ z, EnclosesMat (H z) (X z)) (hL : ∀ z i j, Exact (L z i j)) (out : (E, false) ∈ residual M mul H L) :
    IsResidual X L E := by
  simp only [residual, Prog.mem_bind, Prog.mem_pure, Prod.mk.injEq] at out
  obtain ⟨⟨Q, f₁⟩, hQ, ⟨P, f₂⟩, hP, E', hE, rfl, hf⟩ := out
  obtain ⟨rfl, rfl⟩ := Bool.or_eq_false_iff.1 hf.symm
  have eL : ∀ z, EnclosesMat (L z) (exactMat (L z)) := fun z i j => (hL z i j).encloses
  have eA : ∀ z, EnclosesMat (BallBackend.adjoint (L z)) (exactMat (L z))ᴴ := fun z =>
    (BallBackend.adjoint.contract (L z)).1 _ (eL z)
  intro z
  have q := mulOK _ _ _ hQ X (fun z => (exactMat (L z))ᴴ) hH eA
  have p := mulOK _ _ _ hP (fun z => exactMat (L z)) (fun z => X z * (exactMat (L z))ᴴ) eL (fun z => (q z).1) z
  have one : EnclosesMat (BallBackend.data (eye n)) (1 : Matrix (Fin n) (Fin n) ℂ) :=
    eye_exact n ▸ (BallBackend.data.contract (eye n)).2.1
  obtain ⟨d0, fin⟩ := BallBackend.evaluate.contract M true (hE z)
  have d := d0 _ _ p.1 one
  rw [if_pos rfl, ← Matrix.mul_assoc] at d
  exact ⟨d, fun h i s => (p.2 (fun i j => (fin i j (h i j)).1) i s).1⟩

private lemma refineStep_exact (M : ArithModel) {L L' : Fin nb → BallMat .complex n n}
    (hL : ∀ z i j, Exact (L z i j)) (out : L' ∈ refineStep M L) : ∀ z i j, Exact (L' z i j) := by
  simp only [refineStep, Prog.mem_bind, Prog.mem_pure] at out
  obtain ⟨D, -, rfl⟩ := out
  intro z i j
  have small2 : ∀ h l : Float64Val, Small h l → SmallLow h l := fun h l s hh =>
    ⟨(s hh).1, (s hh).2.trans (mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (abs_nonneg _))⟩
  have zero : ∀ x : Float64Val, SmallLow x.neg float64Zero.neg := fun x _ => by
    refine ⟨by simp [float64Zero, Float64Val.neg, Float64Val.IsFin], ?_⟩
    have : float64Zero.neg.val = 0 := by rw [val_neg, val_float64Zero, neg_zero]
    rw [this, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)
  set d : ComplexBall := ball_neg_C (BallOf.point (k := .complex) (D z i j))
  have hd : SmallLow d.hi d.lo ∧ SmallLow d.ihi d.ilo := by
    have e : d = ⟨(D z i j).1.neg, float64Zero.neg, (D z i j).2.neg, float64Zero.neg, float64Zero⟩ :=
      (ball_neg_C.contract (BallOf.point (k := .complex) (D z i j))).1
    rw [e]
    exact ⟨zero _, zero _⟩
  obtain ⟨-, -, -, re, im, -⟩ := ball_add_CC.contract M (L z i j) d
  have e : BallOf.add M (k₁ := .complex) (k₂ := .complex) (L z i j)
      (BallOf.neg (BallOf.point (k := .complex) (D z i j))) = ball_add_CC M (L z i j) d := rfl
  change Exact (zeroRad _)
  rw [e]
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, -, a, b, -⟩ := re (small2 _ _ (hL z i j).re) hd.1 h
    exact ⟨a, b⟩
  · obtain ⟨-, -, a, b, -⟩ := im (small2 _ _ (hL z i j).im) hd.2 h
    exact ⟨a, b⟩

private lemma refineSteps_spec (M : ArithModel) {mul : BatchProduct nb n} (mulOK : Multiplies mul)
    {H : Fin nb → BallMat .complex n n} {X : Fin nb → Matrix (Fin n) (Fin n) ℂ}
    (hH : ∀ z, EnclosesMat (H z) (X z)) (k : ℕ) :
    ∀ L E f L' E', (∀ z i j, Exact (L z i j)) → (f = false → IsResidual X L E) →
      (L', E', false) ∈ refineSteps M mul H k (L, E, f) →
      (∀ z i j, Exact (L' z i j)) ∧ IsResidual X L' E' := by
  induction k with
  | zero =>
    intro L E f L' E' hL hr out
    change (L', E', false) = (L, E, f) at out
    simp only [Prod.mk.injEq] at out
    obtain ⟨rfl, rfl, h⟩ := out
    exact ⟨hL, hr h.symm⟩
  | succ k ih =>
    intro L E f L' E' hL hr out
    simp only [refineSteps, Prog.mem_bind] at out
    obtain ⟨L1, h1, ⟨E1, f1⟩, h2, again, -, out⟩ := out
    have hL1 := refineStep_exact M hL h1
    have hr1 : (f || f1) = false → IsResidual X L1 E1 := fun h => by
      obtain ⟨-, rfl⟩ := Bool.or_eq_false_iff.1 h
      exact residual_spec M mulOK hH hL1 h2
    cases again
    · change (L', E', false) = (L1, E1, f || f1) at out
      simp only [Prod.mk.injEq] at out
      obtain ⟨rfl, rfl, h⟩ := out
      exact ⟨hL1, hr1 h.symm⟩
    · exact ih L1 E1 _ L' E' hL1 hr1 out

/-! #### The matrix facts -/

/-- If all line sums of `|L X L^H - 1|` are at most `e < 1`, then `X` is positive definite and `L^H L / (1 ± e)`
encloses `X⁻¹`. -/
private lemma sandwich (X L : Matrix (Fin n) (Fin n) ℂ) (e : ℝ) (hX : X.IsHermitian)
    (sums : LineSumsLe (L * X * Lᴴ - 1) e) (e0 : 0 ≤ e) (e1 : e < 1) :
    X.PosDef ∧ ∀ v : Fin n → ℂ,
      (∑ i, ‖(L *ᵥ v) i‖ ^ 2) / (1 + e) ≤ (star v ⬝ᵥ X⁻¹ *ᵥ v).re ∧
        (star v ⬝ᵥ X⁻¹ *ᵥ v).re ≤ (∑ i, ‖(L *ᵥ v) i‖ ^ 2) / (1 - e) := by
  obtain ⟨pd, upper⟩ := Common.inverse_bound_of_line_sum n X L e hX sums.1 e0 e1
  refine ⟨pd, fun v => ⟨?_, upper v⟩⟩
  have c0 : 0 < 1 + e := by linarith
  set w : Fin n → ℂ := L *ᵥ v
  set W : ℝ := ∑ i, ‖w i‖ ^ 2 with hW
  have self : ∀ y : Fin n → ℂ, (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
    intro y
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  set z : Fin n → ℂ := ((((1 + e)⁻¹ : ℝ)) : ℂ) • w with hz
  have zz : ∑ i, ‖z i‖ ^ 2 = ((1 + e)⁻¹) ^ 2 * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 c0.le),
      mul_pow]
  set y : Fin n → ℂ := Lᴴ *ᵥ z
  have sy : star y = star z ᵥ* L := by
    change star (Lᴴ *ᵥ z) = _
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have lin : (star y ⬝ᵥ v).re = (1 + e)⁻¹ * W := by
    rw [sy, ← Matrix.dotProduct_mulVec]
    change (star z ⬝ᵥ w).re = _
    rw [hz, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul,
      self]
  have quad : (star y ⬝ᵥ X *ᵥ y).re ≤ (1 + e) * ∑ i, ‖z i‖ ^ 2 := by
    have eq : star y ⬝ᵥ X *ᵥ y = star z ⬝ᵥ (L * X * Lᴴ) *ᵥ z := by
      change star y ⬝ᵥ X *ᵥ (Lᴴ *ᵥ z) = _
      rw [sy, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have split : L * X * Lᴴ = (L * X * Lᴴ - 1) + 1 := by rw [sub_add_cancel]
    have q := (abs_le.1 (abs_quad_re_le (L * X * Lᴴ - 1) e sums.1 sums.2 z)).2
    rw [eq, split, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re, self]
    linarith
  have key := (Common.quadratic_completion n X v pd).1 y
  have q2 : (1 + e) * ∑ i, ‖z i‖ ^ 2 = (1 + e)⁻¹ * W := by
    rw [zz]; field_simp
  rw [lin] at key
  rw [div_eq_inv_mul]
  linarith

/-! #### The contract -/

/-- `H` encloses, in all entries, a Hermitian matrix `X z` for each member; the order is at most `2^20`. For stacked
matrices the product `short_product_batch` is assumed to satisfy `Multiplies` (supplier:
`batch_mul_multiplies`). The call returns `(L, eps)` and no bit of the fault word was set. Then:
* `L` has radii 0 and stands for one exact matrix `exactMat (L z)` per member;
* without `refine`, `eps < 10^-6` for all members;
* for each member with `eps < 1` (false for "not a number"): `L` is finite, every row sum and column sum of
  `|L X L^H - 1|` is at most `eps`, `X` is positive definite, and `L^H L / (1 + eps) ≤ X⁻¹ ≤ L^H L / (1 - eps)`.
With `refine` nothing is said about the size of `eps`.
`S`, `dispatch`, `smw` are the backend object `ar`; `BackendFits S` is used only where `mm` takes the long way. -/
theorem inverse_factor.contract (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {stacked : Bool}
    {short_product_batch : BatchProduct nb n}
    (batch : stacked = true → Multiplies short_product_batch)
    {H : Fin nb → BallMat .complex n n} {X : Fin nb → Matrix (Fin n) (Fin n) ℂ}
    (H_encloses : ∀ z, EnclosesMat (H z) (X z)) (X_hermitian : ∀ z, (X z).IsHermitian) (order : n ≤ 2 ^ 20)
    {refine : Bool} {L : Fin nb → BallMat .complex n n} {eps : Fin nb → Float64Val} {fault : Bool}
    (out : (L, eps, fault) ∈ inverse_factor M S dispatch smw stacked short_product_batch H refine)
    (no_fault : fault = false) :
    (∀ z i j, (L z i j).rad = float64Zero ∧ (L z i j).Encloses (exactMat (L z) i j)) ∧
    (refine = false → ∀ z, (eps z).IsFin ∧ (eps z).val < 1 / 10 ^ 6) ∧
    ∀ z, (eps z).lt float64One →
      (∀ i j, (L z i j).hi.IsFin ∧ (L z i j).lo.IsFin) ∧
      ((eps z).IsFin ∧ 0 ≤ (eps z).val ∧ (eps z).val < 1) ∧
      LineSumsLe (exactMat (L z) * X z * (exactMat (L z))ᴴ - 1) (eps z).val ∧
      (X z).PosDef ∧
      ∀ v : Fin n → ℂ,
        (∑ i, ‖(exactMat (L z) *ᵥ v) i‖ ^ 2) / (1 + (eps z).val) ≤ (star v ⬝ᵥ (X z)⁻¹ *ᵥ v).re ∧
          (star v ⬝ᵥ (X z)⁻¹ *ᵥ v).re ≤ (∑ i, ‖(exactMat (L z) *ᵥ v) i‖ ^ 2) / (1 - (eps z).val) := by
  subst no_fault
  simp only [inverse_factor_def, Prog.mem_bind, Prog.mem_each, Prog.mem_require, Prog.mem_pure, Prod.mk.injEq] at out
  obtain ⟨-, -, C, -, failed, -, -, -, L₀, -, ⟨E₀, f₀⟩, h0, ⟨Lf, E, f⟩, hs, rows, hrows, lr, hlr, cols, hcols,
    lc, hlc, l, hl, -, test, rfl, rfl, rfl⟩ := out
  set mul := if stacked then short_product_batch else mm_each M S dispatch smw with hmul
  have mulOK : Multiplies mul := by
    rw [hmul]
    cases hst : stacked
    · exact mm_each.multiplies M S fits dispatch smw
    · exact batch hst
  set L₂ : Fin nb → BallMat .complex n n := fun z => BallBackend.data
    (if refine && failed z then fun i j => ((eye n i j : Float64Val), float64Zero) else L₀ z) with hL₂
  have exact0 : ∀ z i j, Exact (L₂ z i j) := by
    intro z i j
    have e : ∀ a : Arr .complex n n, BallBackend.data a i j = BallOf.point (k := .complex) (a i j) :=
      fun a => (BallBackend.data.contract a).1 i j
    rw [hL₂]
    dsimp only
    rw [e]
    have s : ∀ h : Float64Val, Small h float64Zero := fun h _ => ⟨by simp [float64Zero, Float64Val.IsFin], by
      simpa [float64Zero, Float64Val.val] using mul_nonneg u_nonneg (abs_nonneg _)⟩
    exact ⟨rfl, s _, s _⟩
  have res0 : f₀ = false → IsResidual X L₂ E₀ := fun h => by
    subst h; exact residual_spec M mulOK H_encloses exact0 h0
  obtain ⟨exactL, res⟩ := refineSteps_spec M mulOK H_encloses _ L₂ E₀ f₀ L E exact0 res0 hs
  -- the line sums
  have ent := fun z => fun i j => _entry_bound.contract M (res z).1 i j
  have lines : ∀ z, NonNegOrInf (l z) ∧ ((l z).IsFin → (∀ i j, (_entry_bound M (E z) i j).IsFin) ∧
      (∀ i, (1 - u) ^ (n - 1) * ∑ j, ‖(exactMat (L z) * X z * (exactMat (L z))ᴴ - 1) i j‖ ≤ (l z).val ∧
        ((l z).val < 2 ^ (-1022 : ℤ) →
          ∑ j, ‖(exactMat (L z) * X z * (exactMat (L z))ᴴ - 1) i j‖ ≤ (l z).val)) ∧
      (∀ j, (1 - u) ^ (n - 1) * ∑ i, ‖(exactMat (L z) * X z * (exactMat (L z))ᴴ - 1) i j‖ ≤ (l z).val ∧
        ((l z).val < 2 ^ (-1022 : ℤ) →
          ∑ i, ‖(exactMat (L z) * X z * (exactMat (L z))ᴴ - 1) i j‖ ≤ (l z).val))) := by
    intro z
    set V := exactMat (L z) * X z * (exactMat (L z))ᴴ - 1
    have row := fun i => line_spec M (v := fun j => ‖V i j‖) (hrows z i)
      fun j => ⟨(ent z i j).1, fun h => ((ent z i j).2 h).2⟩
    have col := fun j => line_spec M (v := fun i => ‖V i j‖) (hcols z j)
      fun i => ⟨(ent z i j).1, fun h => ((ent z i j).2 h).2⟩
    obtain ⟨w0, w1⟩ := max_spec (hlr z) fun i => (row i).1
    obtain ⟨c0, c1⟩ := max_spec (hlc z) fun j => (col j).1
    obtain ⟨r0, r1⟩ := maximum_spec (hl z) w0 c0
    refine ⟨r0, fun h => ?_⟩
    obtain ⟨⟨wf, wle⟩, ⟨cf, cle⟩⟩ := r1 h
    refine ⟨fun i j => ((row i).2 (w1 wf i).1).1 j, fun i => ?_, fun j => ?_⟩
    · obtain ⟨qf, qle⟩ := w1 wf i
      obtain ⟨-, a, b⟩ := (row i).2 qf
      exact ⟨a.trans (qle.trans wle), fun s => (b ((qle.trans wle).trans_lt s)).trans (qle.trans wle)⟩
    · obtain ⟨qf, qle⟩ := c1 cf j
      obtain ⟨-, a, b⟩ := (col j).2 qf
      exact ⟨a.trans (qle.trans cle), fun s => (b ((qle.trans cle).trans_lt s)).trans (qle.trans cle)⟩
  obtain ⟨sf, sv⟩ := SUM_UP_spec M
  have epsNN : ∀ z, NonNegOrInf (M.mul_rn (l z) (SUM_UP M)) := fun z =>
    nonNegOrInf_mul_rn M (lines z).1 (nonNegOrInf_of_fin sf (by rw [sv]; positivity))
  refine ⟨fun z i j => ⟨(exactL z i j).rad, (exactL z i j).encloses⟩, fun noRefine z => ?_, fun z small => ?_⟩
  · -- the test of line 298
    dsimp only at test ⊢
    have t := (test.resolve_left (by simp [noRefine])) z
    obtain ⟨f6, v6⟩ := lit_val M (x := 1 / 10 ^ 6) (by
      rw [abs_of_nonneg (by positivity)]; exact le_trans (by norm_num) two_le_omegaMax)
    have nn := epsNN z
    generalize M.mul_rn (l z) (SUM_UP M) = e at t nn ⊢
    obtain ⟨y, hy, ey⟩ := exists_finite_of_isFin f6
    rw [ey] at t v6
    have hfin : e.IsFin := by
      revert t nn
      rcases e with ⟨x, hx⟩ | _ | _ | _ <;> simp [Float64Val.lt, NonNegOrInf, Float64Val.IsFin]
    refine ⟨hfin, ?_⟩
    by_contra hge
    have h1 := le_trans (rn_mono M (not_lt.1 hge)) (rn_of_unbounded M (isFloat64Unbounded_val hfin)).le
    obtain ⟨x, hx, ex⟩ := exists_finite_of_isFin hfin
    rw [ex] at t h1
    change x < y at t
    change y = _ at v6
    rw [← v6] at h1
    exact absurd t (not_lt.2 h1)
  · dsimp only at small ⊢
    have nn := epsNN z
    have hfin : (M.mul_rn (l z) (SUM_UP M)).IsFin ∧ (M.mul_rn (l z) (SUM_UP M)).val < 1 := by
      revert small nn
      generalize M.mul_rn (l z) (SUM_UP M) = e
      rcases e with ⟨x, hx⟩ | _ | _ | _ <;>
        simp [float64One, Float64Val.lt, NonNegOrInf, Float64Val.IsFin, Float64Val.val]
      exact fun h _ => h
    have lf := (mul_rn_isFin_args M hfin.1).1
    have val : (M.mul_rn (l z) (SUM_UP M)).val = M.rn ((l z).val * (1 + 2 ^ (-30 : ℤ))) := by
      rw [mul_rn_val M hfin.1, sv]
    obtain ⟨bfin, rowsle, colsle⟩ := (lines z).2 lf
    have l0 := (lines z).1.2 lf
    have sums : LineSumsLe (exactMat (L z) * X z * (exactMat (L z))ᴴ - 1) (M.mul_rn (l z) (SUM_UP M)).val := by
      rw [val]
      have s0 : ∀ f : Fin n → ℂ, 0 ≤ ∑ j, ‖f j‖ := fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      exact ⟨fun i => cover30 M lf l0 (cover32 order (s0 _) (rowsle i).1) (rowsle i).2,
        fun j => cover30 M lf l0 (cover32 order (s0 _) (colsle j).1) (colsle j).2⟩
    have Efin : ∀ i j, (E z i j).rad.IsFin := fun i j => (((ent z i j).2 (bfin i j)).1).2
    have e0 := nn.2 hfin.1
    obtain ⟨pd, sw⟩ := sandwich (X z) (exactMat (L z)) _ (X_hermitian z) sums e0 hfin.2
    refine ⟨fun i j => ?_, ⟨hfin.1, e0, hfin.2⟩, sums, pd, sw⟩
    have hi := (res z).2 Efin i j
    exact ⟨hi, (exactL z i j).re hi.1 |>.1, (exactL z i j).im hi.2 |>.1⟩

/-- The assumptions of `inverse_factor.contract` can hold together: order 1, one matrix, `H` the point 1, a backend
object with 100 bits, `sharp` on and the tables of the program; a run without report exists for every value of
`dispatch`, `smw`. -/
theorem inverse_factor.exists_example (M : ArithModel) :
    ∃ (H : Fin 1 → BallMat .complex 1 1) (X : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (S : arith.MatrixCallsLong.Backend), arith.MatrixCallsLong.BackendFits S ∧
      (∀ z, EnclosesMat (H z) (X z)) ∧ (∀ z, (X z).IsHermitian) ∧ 1 ≤ 2 ^ 20 ∧
      ∀ (dispatch : Bool) (smw : ℕ), ∃ (L : Fin 1 → BallMat .complex 1 1) (eps : Fin 1 → Float64Val),
        (L, eps, false) ∈ inverse_factor M S dispatch smw false (mm_each M S dispatch smw) H true := by
  let H : Fin 1 → BallMat .complex 1 1 := fun _ _ _ => .point (float64One, float64Zero)
  obtain ⟨r, r40, -, -, fits⟩ := arith.MatrixCallsLow.exists_backendOf M (bits := 100) (by norm_num) (by norm_num) true
  have one : NumOf.val (k := .complex) (float64One, float64Zero) = 1 := by
    change (⟨float64One.val, float64Zero.val⟩ : ℂ) = 1
    rw [val_float64One, val_float64Zero]
    rfl
  refine ⟨H, fun _ _ _ => NumOf.val (k := .complex) (float64One, float64Zero), _, fits,
    fun _ _ _ => BallOf.point_encloses _,
    fun _ => Matrix.IsHermitian.ext fun _ _ => by rw [one, star_one], by norm_num, fun dispatch smw => ?_⟩
  have short : arith.MatrixCalls.mm_short .complex .complex dispatch smw 1 1 1 :=
    Or.inl (by simp [arith.MatrixCalls.isC])
  exact inverse_factor.exists_result M _ dispatch smw one_pos false (mm_each M _ dispatch smw)
    (fun h => by cases h) (fun _ => short) H (fun z i => by
      rw [BallBackend.mid.contract]
      change float64Zero.lt float64One
      simp [float64Zero, float64One, Float64Val.lt])

section Rest

open NSOrbit.Rnd2bDefs (columnWeights pow2Exponent exactPow2 fClampMin)
open arith.front (form_below_ball)

/-! ## `eliminate_y` (lines 125-252)

### Two old stand-ins and the exact value of a double

`eliminate_y` calls the definitions of `Audit/arith/backends.lean`. The two stand-ins that follow are not used in this
file; `cells/FrequencyForm.lean` still uses them. -/

/-- `BallBackend.hm` (`arith/backends.md`), PLACEHOLDER (old stand-in, not used here): without a report the result
encloses `A* B`. -/
def BallBackend.hm.placeholder {m p q : ℕ} (A : BallMat .complex m p) (B : BallMat .complex m q) :
    Prog (BallMat .complex p q × Bool) :=
  Prog.any fun out => out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y)

theorem BallBackend.hm.placeholder.exists_result {m p q : ℕ} (A : BallMat .complex m p) (B : BallMat .complex m q) :
    ∃ P, (P, false) ∈ BallBackend.hm.placeholder A B :=
  ⟨fun _ _ => .unknown .complex, fun _ _ _ _ _ _ _ => BallOf.unknown_encloses .complex fun h => by cases h⟩

/-- The place `t'` is `t`, or a finite high word of `t'` shows that both words of `t` are finite. -/
def Kept (t t' : ComplexBall) : Prop :=
  t' = t ∨ ((ComplexBall.hi t').IsFin → (ComplexBall.hi t).IsFin ∧ (ComplexBall.lo t).IsFin)

/-- `accumulate` (`arith/backends.md`, `arith/balls.md`) with a real factor `f`, place by place, PLACEHOLDER (old
stand-in, not used here). Without
a report and with no index twice: the places outside of the lists keep their balls. At a place of the lists the result
encloses `t + f x`, in the full sense if the old ball did, and in the weaker sense (`|l| ≤ 2u|h|`) if the old ball did;
and each place was either not touched, or a finite high word there shows that both old words were finite. The last
clause is not concluded by the sections of `accumulate`; it rests on `pair_sum`, conclusion 1 (`arith/kernels/balls.md`,
proved as `pair_sum.contract`): a finite high word of a sum of two pairs shows that all four inputs are finite. -/
def accumulate.placeholder {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m) (b : Fin q → Fin n)
    (X : BallMat .complex p q) (f : ℝ) : Prog (BallMat .complex m n × Bool) :=
  Prog.any fun out => out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    (∀ i j (x : ℂ), EnclosesC (X i j) x →
      (∀ t, EnclosesC (T (a i) (b j)) t → EnclosesC (out.1 (a i) (b j)) (t + (f : ℂ) * x)) ∧
      (∀ t, EnclosesLow (T (a i) (b j)) t → EnclosesLow (out.1 (a i) (b j)) (t + (f : ℂ) * x))) ∧
    ∀ i j, Kept (T i j) (out.1 i j)

theorem accumulate.placeholder.exists_result {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat .complex p q) (f : ℝ) :
    ∃ T', (T', false) ∈ accumulate.placeholder T a b X f := by
  classical
  let un : BallOf .complex := (⟨.nan, .nan, .nan, .nan, .posInf⟩ : ComplexBall)
  have nn : NonNegOrInf (Float64Val.posInf) := ⟨by simp, fun h => h.elim⟩
  refine ⟨fun i j => if i ∈ Set.range a ∧ j ∈ Set.range b then un else T i j, fun _ _ _ => ?_⟩
  refine ⟨fun i j h => if_neg fun c => h.elim (fun h => h c.1) (fun h => h c.2), fun i j x _ => ?_, fun i j => ?_⟩
  · have e : (if a i ∈ Set.range a ∧ b j ∈ Set.range b then un else T (a i) (b j)) = un :=
      if_pos ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    have nf : ¬ (Float64Val.nan).IsFin := fun h => h
    simp only [e]
    exact ⟨fun t _ => BallOf.unknown_encloses (z := t + (f : ℂ) * x) .complex fun h => (by cases h), fun t _ => ⟨nn, fun h => h.elim⟩⟩
  · by_cases h : i ∈ Set.range a ∧ j ∈ Set.range b
    · simp only [if_pos h]
      exact Or.inr fun h => h.elim
    · simp only [if_neg h]
      exact Or.inl rfl

/-! ### The exact value of a double as a fraction (`Exact(excess)`, lines 190, 217, 234) -/

open Classical in
/-- The fraction with the value of a double (0 for one that is not finite). -/
noncomputable def ratOf (x : Float64Val) : ℚ := if h : ∃ q : ℚ, (q : ℝ) = x.val then h.choose else 0

lemma ratOf_val (x : Float64Val) : (ratOf x : ℝ) = x.val := by
  have h : ∃ q : ℚ, (q : ℝ) = x.val := by
    rcases x with ⟨v, hv⟩ | _ | _ | _
    · change ∃ q : ℚ, (q : ℝ) = v
      obtain ⟨⟨a, e, -, -, h⟩, -⟩ := hv
      exact ⟨(a : ℚ) * (2 : ℚ) ^ e, by simp [h]⟩
    all_goals exact ⟨0, by simp [Float64Val.val]⟩
  rw [ratOf, dif_pos h]
  exact h.choose_spec

/-! ### One place of an array through a chain of `accumulate` -/

/-- What steps that add `c` to the ball `t` leave in `t'`. -/
private def Adds (t t' : ComplexBall) (c : ℂ) : Prop :=
  (∀ y, EnclosesC t y → EnclosesC t' (y + c)) ∧ (∀ y, EnclosesLow t y → EnclosesLow t' (y + c))

private lemma Adds.refl (t : ComplexBall) : Adds t t 0 :=
  ⟨fun y h => by rwa [add_zero], fun y h => by rwa [add_zero]⟩

private lemma Adds.trans {t t' t'' : ComplexBall} {c c' : ℂ} (h : Adds t t' c) (h' : Adds t' t'' c') :
    Adds t t'' (c + c') :=
  ⟨fun y hy => by rw [← add_assoc]; exact h'.1 _ (h.1 _ hy),
    fun y hy => by rw [← add_assoc]; exact h'.2 _ (h.2 _ hy)⟩

private lemma Kept.trans {t t' t'' : ComplexBall} (h : Kept t t') (h' : Kept t' t'') : Kept t t'' := by
  rcases h' with e | e'
  · rw [e]; exact h
  · rcases h with e | e0
    · exact Or.inr (e ▸ e')
    · exact Or.inr fun f => e0 (e' f).1

private lemma Adds.of_eq {m : ℕ} {T U : BallMat .complex m m} {p q P Q : Fin m} {c : ℂ} (hp : p = P) (hq : q = Q)
    (h : (∀ t, EnclosesC (T p q) t → EnclosesC (U p q) (t + c)) ∧
      (∀ t, EnclosesLow (T p q) t → EnclosesLow (U p q) (t + c))) : Adds (T P Q) (U P Q) c := by
  subst hp hq
  exact h

private lemma Adds.congr_left {t t' s : ComplexBall} {c : ℂ} (e : t = s) (h : Adds t t' c) : Adds s t' c := e ▸ h

private lemma Adds.congr_right {t t' s : ComplexBall} {c : ℂ} (e : s = t') (h : Adds t s c) : Adds t t' c := e ▸ h

/-! ### The panel loops (lines 190-193 and 231-234) -/

/-- Lines 190-193 and 231-234: for `a = 0, width, 2 width, …` below `q`, the panel `B[:, a:]* B[:, a:a+width]` is added
with the factor `f` to the rows `a … q-1` and the columns `a … a+width-1` of `T`. -/
noncomputable def panels (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) {m q r : ℕ} (width : ℕ) (B : BallMat .complex r q) (hq : q ≤ m) (f : ℚ)
    (T : BallMat .complex m m) : Prog (BallMat .complex m m × Bool) :=
  (List.range ((q + width - 1) / width)).foldlM (fun s k => do
    let col : Fin (q - k * width) → Fin q := fun c => ⟨k * width + c.val, by have := c.isLt; omega⟩
    let row : Fin (q - k * width) → Fin m := fun c => Fin.castLE hq (col c)
    let first : Fin (min width (q - k * width)) → Fin (q - k * width) :=
      fun c => Fin.castLE (min_le_right _ _) c
    let P ← BallBackend.hm M S dispatch smw (k₁ := .complex) (k₂ := .complex) (fun i c => B i (col c))
      (fun i c => B i (col (first c)))
    let T' ← BallBackend.accumulate M keepLow (k := .complex) s.1 row (fun c => row (first c)) P.1 f
    pure (T'.1, s.2 || P.2 || T'.2)) (T, false)

/-- On the short way of `hm` (at most 100 rows; with the switch `dispatch` also at most `2·10^7` entries) the panels
have a run without report. For the long way none is shown. -/
private lemma panels_exists (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) {m q r : ℕ} (width : ℕ) (B : BallMat .complex r q) (hq : q ≤ m) (f : ℚ)
    (fin : (lit M (f : ℝ)).IsFin) (rows : r ≤ 100) (cols : q < 262144) (size : q * width ≤ 20000000)
    (T : BallMat .complex m m) : ∃ T', (T', false) ∈ panels M S dispatch smw keepLow width B hq f T := by
  unfold panels
  generalize List.range ((q + width - 1) / width) = l
  induction l generalizing T with
  | nil => exact ⟨T, rfl⟩
  | cons k l ih =>
    set col : Fin (q - k * width) → Fin q := fun c => ⟨k * width + c.val, by have := c.isLt; omega⟩ with hcol
    set row : Fin (q - k * width) → Fin m := fun c => Fin.castLE hq (col c) with hrow
    set first : Fin (min width (q - k * width)) → Fin (q - k * width) := fun c => Fin.castLE (min_le_right _ _) c
    have short : arith.MatrixCalls.hm_short dispatch smw r (q - k * width) (min width (q - k * width)) := by
      unfold arith.MatrixCalls.hm_short
      split_ifs
      · refine Or.inl ⟨rows, le_trans (Nat.mul_le_mul (Nat.sub_le _ _) (min_le_left _ _)) size⟩
      · exact rows
    obtain ⟨P, hP⟩ := arith.MatrixCalls.exists_hm M dispatch smw (k₁ := .complex) (k₂ := .complex)
      (BallBackend.product_nt M S (BallBackend.adjoint (k := .complex) fun i c => B i (col c))
        (fun j i => B i (col (first j))))
      (fun i c => B i (col c)) (fun i c => B i (col (first c))) short (fun _ => ⟨by omega, by omega⟩)
    have rowinj : Function.Injective row := by
      intro x y e
      have := congrArg Fin.val e
      simp only [hrow, hcol, Fin.val_castLE] at this
      exact Fin.ext (by omega)
    obtain ⟨T1, hT1⟩ := arith.MatrixCalls.exists_accumulate M keepLow (k := .complex) T row (fun c => row (first c))
      P f rowinj (rowinj.comp (Fin.castLE_injective _)) fin
    obtain ⟨T2, hT2⟩ := ih T1
    refine ⟨T2, ?_⟩
    rw [List.foldlM_cons]
    exact ⟨(T1, false), ⟨(P, false), hP, (T1, false), hT1, rfl⟩, hT2⟩

/-- Without a report each place of the lower triangle of the first `q` rows and columns got `f (Z* Z)` there. -/
private lemma panels_spec (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool)
    {m q r width : ℕ} (hw : 0 < width) {B : BallMat .complex r q} {hq : q ≤ m} {f : ℚ}
    {T T' : BallMat .complex m m} (out : (T', false) ∈ panels M S dispatch smw keepLow width B hq f T)
    {Z : Matrix (Fin r) (Fin q) ℂ}
    (hZ : EnclosesMat B Z) (i j : Fin q) (hji : j ≤ i) :
    Adds (T (Fin.castLE hq i) (Fin.castLE hq j)) (T' (Fin.castLE hq i) (Fin.castLE hq j)) ((f : ℂ) * (Zᴴ * Z) i j) := by
  set k₀ := j.val / width with hk₀
  have hk₀1 : k₀ * width ≤ j.val := Nat.div_mul_le_self _ _
  have hk₀2 : j.val < k₀ * width + width := by
    exact Nat.lt_div_mul_add hw
  have mem : k₀ < (q + width - 1) / width := by
    refine Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hw).2 ?_)
    rw [Nat.succ_mul]
    have := j.isLt
    omega
  set P := Fin.castLE hq i with hP
  set Q := Fin.castLE hq j with hQ
  have key := Prog.foldlM_inv (σ := BallMat .complex m m × Bool) (α := ℕ)
    (I := fun l s => s.2 = false → (k₀ ∉ l → s.1 P Q = T P Q) ∧
      (k₀ ∈ l → Adds (T P Q) (s.1 P Q) ((f : ℂ) * (Zᴴ * Z) i j)))
    (List.range ((q + width - 1) / width)) (T, false) (T', false) (fun l₁ k l₂ t t' split inv step nofault => ?_)
    (fun _ => ⟨fun _ => rfl, fun h => by cases h⟩) out
  · exact (key rfl).2 (List.mem_range.2 mem)
  · simp only [Prog.mem_bind, Prog.mem_pure] at step
    obtain ⟨⟨X, f₁⟩, hX, ⟨U, f₂⟩, hU, rfl⟩ := step
    simp only [Bool.or_eq_false_iff] at nofault
    obtain ⟨⟨n0, n1⟩, n2⟩ := nofault
    obtain ⟨a0, a1⟩ := inv n0
    have nd : (l₁ ++ k :: l₂).Nodup := split ▸ List.nodup_range
    have knew : k ∉ l₁ := fun h => (List.nodup_append.1 nd).2.2 k h k List.mem_cons_self rfl
    have colinj : Function.Injective (fun c : Fin (q - k * width) =>
        (Fin.castLE hq ⟨k * width + c.val, by have := c.isLt; omega⟩ : Fin m)) := by
      intro x y e
      have := congrArg Fin.val e
      simp only [Fin.val_castLE] at this
      exact Fin.ext (by omega)
    have X_enc := (BallBackend.hm.contract M S fits dispatch smw _ _ hX n1
      (fun x c => Z x ⟨k * width + c.val, by have := c.isLt; omega⟩)
      (fun x c => Z x ⟨k * width + c.val, by
        have h1 := c.isLt
        have h2 := min_le_right width (q - k * width)
        omega⟩) (fun x c => hZ _ _) (fun x c => hZ _ _)).1
    have U_spec := BallBackend.accumulate.contract_place M keepLow _ _ _ _ _ hU n2 colinj
      (colinj.comp (Fin.castLE_injective _))
    dsimp only
    by_cases hk : k = k₀
    · subst hk
      have c1 : j.val - k₀ * width < min width (q - k₀ * width) := by have := j.isLt; omega
      have c2 : i.val - k₀ * width < q - k₀ * width := by
        have := i.isLt
        have : j.val ≤ i.val := hji
        omega
      have ei : (Fin.castLE hq ⟨k₀ * width + (i.val - k₀ * width), by have := i.isLt; omega⟩ : Fin m) = P :=
        Fin.ext (by have : j.val ≤ i.val := hji; simp only [hP, Fin.val_castLE]; omega)
      have ej : (Fin.castLE hq ⟨k₀ * width + (j.val - k₀ * width), by have := j.isLt; omega⟩ : Fin m) = Q :=
        Fin.ext (by simp only [hQ, Fin.val_castLE]; omega)
      have value : (Matrix.of (fun x c => Z x ⟨k₀ * width + c.val, by have := c.isLt; omega⟩) :
            Matrix (Fin r) (Fin (q - k₀ * width)) ℂ)ᴴ *
          (Matrix.of (fun x c => Z x ⟨k₀ * width + c.val, by
            have h1 := c.isLt
            have h2 := min_le_right width (q - k₀ * width)
            omega⟩) : Matrix (Fin r) (Fin (min width (q - k₀ * width))) ℂ) = Matrix.of (fun a b =>
              (Zᴴ * Z) ⟨k₀ * width + a.val, by have := a.isLt; omega⟩ ⟨k₀ * width + b.val, by
                have h1 := b.isLt
                have h2 := min_le_right width (q - k₀ * width)
                omega⟩) := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have x := X_enc ⟨i.val - k₀ * width, c2⟩ ⟨j.val - k₀ * width, c1⟩
      change EnclosesC (X _ _) _ at x
      have x' : EnclosesC (X ⟨i.val - k₀ * width, c2⟩ ⟨j.val - k₀ * width, c1⟩) ((Zᴴ * Z) i j) := by
        have v := congrFun (congrFun value ⟨i.val - k₀ * width, c2⟩) ⟨j.val - k₀ * width, c1⟩
        have ii : (⟨k₀ * width + (i.val - k₀ * width), by have := i.isLt; omega⟩ : Fin q) = i :=
          Fin.ext (by have : j.val ≤ i.val := hji; dsimp only; omega)
        have jj : (⟨k₀ * width + (j.val - k₀ * width), by have := j.isLt; omega⟩ : Fin q) = j :=
          Fin.ext (by dsimp only; omega)
        refine cast (congrArg _ (v.trans ?_)) x
        simp only [Matrix.of_apply, ii, jj]
      have A := Adds.of_eq (P := P) (Q := Q) ei ej (U_spec.2.2.1 _ _ _ x')
      refine ⟨fun h => absurd (List.mem_append_right _ List.mem_cons_self) h, fun _ => ?_⟩
      exact Adds.congr_left (a0 knew) A
    · have out_of : Q ∉ Set.range (fun c : Fin (min width (q - k * width)) =>
          (Fin.castLE hq ⟨k * width + (Fin.castLE (min_le_right width (q - k * width)) c).val, by
            have h1 := c.isLt
            have h2 := min_le_right width (q - k * width)
            simp only [Fin.val_castLE]; omega⟩ : Fin m)) := by
        rintro ⟨c, hc⟩
        have e := congrArg Fin.val hc
        simp only [hQ, Fin.val_castLE] at e
        have h1 := lt_of_lt_of_le c.isLt (min_le_left _ _)
        apply hk
        rw [hk₀]
        refine (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)).symm
      have same := U_spec.1 P Q (Or.inr out_of)
      dsimp only at same
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact same.trans (a0 fun m => h (List.mem_append_left _ m))
      · rcases List.mem_append.1 h with h | h
        · exact Adds.congr_right same.symm (a1 h)
        · exact absurd (List.mem_singleton.1 h).symm hk

/-- Without a report every place either keeps its ball, or a finite high word afterwards shows finite words before. -/
private lemma panels_kept (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) {m q r width : ℕ} {B : BallMat .complex r q} {hq : q ≤ m} {f : ℚ}
    {T T' : BallMat .complex m m} (out : (T', false) ∈ panels M S dispatch smw keepLow width B hq f T)
    (i j : Fin m) :
    Kept (T i j) (T' i j) := by
  have key := Prog.foldlM_inv (σ := BallMat .complex m m × Bool) (α := ℕ)
    (I := fun _ s => s.2 = false → Kept (T i j) (s.1 i j))
    (List.range ((q + width - 1) / width)) (T, false) (T', false) (fun l₁ k l₂ t t' split inv step nofault => ?_)
    (fun _ => Or.inl rfl) out
  · exact key rfl
  · simp only [Prog.mem_bind, Prog.mem_pure] at step
    obtain ⟨⟨X, f₁⟩, -, ⟨U, f₂⟩, hU, rfl⟩ := step
    simp only [Bool.or_eq_false_iff] at nofault
    obtain ⟨⟨n0, -⟩, n2⟩ := nofault
    have colinj : Function.Injective (fun c : Fin (q - k * width) =>
        (Fin.castLE hq ⟨k * width + c.val, by have := c.isLt; omega⟩ : Fin m)) := by
      intro x y e
      have := congrArg Fin.val e
      simp only [Fin.val_castLE] at this
      exact Fin.ext (by omega)
    have k := (BallBackend.accumulate.contract_place M keepLow _ _ _ _ _ hU n2 colinj
      (colinj.comp (Fin.castLE_injective _))).2.1 i j
    exact (inv n0).trans (k.imp_right And.left)

/-! ### The Hermitian view of the blocks (lines 165-168) -/

/-- `_real_diagonal` on one ball. -/
def zeroImag (b : ComplexBall) : ComplexBall := ⟨b.hi, b.lo, float64Zero, float64Zero, b.rad⟩

private lemma zeroImag_encloses {b : ComplexBall} {z : ℂ} (h : EnclosesC b z) (hz : z.im = 0) :
    EnclosesC (zeroImag b) z := by
  by_cases hr : b.rad.IsFin
  swap
  · exact .of_not_isFin _ h.1 hr
  refine ⟨h.1, ?_⟩
  obtain ⟨h1, l1, h2, l2, rad⟩ := b
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨-, h0, dist, p1, -⟩ := h
  have nn : 0 ≤ NSOrbit.partErrSq h2 l2 z.im := by
    unfold NSOrbit.partErrSq
    split
    · positivity
    · exact le_rfl
  have zz : NSOrbit.partErrSq float64Zero float64Zero z.im = 0 := by
    simp [NSOrbit.partErrSq, float64Zero, hz]
  have le : Real.sqrt (NSOrbit.partErrSq h1 l1 z.re + NSOrbit.partErrSq float64Zero float64Zero z.im) ≤
      Real.sqrt (NSOrbit.partErrSq h1 l1 z.re + NSOrbit.partErrSq h2 l2 z.im) :=
    Real.sqrt_le_sqrt (by rw [zz]; linarith)
  refine ⟨h0, le.trans dist, ?_, ?_⟩
  · dsimp only [zeroImag]
    revert p1
    generalize Real.sqrt (NSOrbit.partErrSq h1 l1 z.re + NSOrbit.partErrSq float64Zero float64Zero z.im) = d' at le ⊢
    generalize Real.sqrt (NSOrbit.partErrSq h1 l1 z.re + NSOrbit.partErrSq h2 l2 z.im) = d at le ⊢
    intro p1
    have mono : ∀ (x y : ℝ), WideSizeCond x y r (r - d) → WideSizeCond x y r (r - d') := by
      rintro x y ⟨a, b, c, e, f⟩
      refine ⟨a, b, c, e, f.imp id fun ⟨g, m, N, k1, k2, k3, k4, k5, k6⟩ =>
        ⟨g, m, N, k1, k2, k3, k4, k5, k6.imp id fun k => le_trans k (by linarith)⟩⟩
    revert p1
    unfold WidePart
    rcases h1 with _ | _ | _ | _ <;> rcases l1 with _ | _ | _ | _ <;> dsimp only <;> intro p1 <;>
      first
        | exact mono _ _ p1
        | exact p1
  · have d0 : Real.sqrt (NSOrbit.partErrSq h1 l1 z.re + NSOrbit.partErrSq float64Zero float64Zero z.im) ≤ r :=
      le.trans dist
    have s : ∀ dl : ℝ, WidePart float64Zero float64Zero r dl z.im := fun dl => by
      refine ⟨isFloat64_zero, isFloat64_zero, hr', h0, Or.inl ?_⟩
      simp
    exact s _

/-- Lines 165-168: the lower triangle of `H` and its adjoint, with a real diagonal. -/
noncomputable def hermLower {n : ℕ} (H : BallMat .complex n n) : BallMat .complex n n := fun i j =>
  if j < i then H i j else if i < j then BallOf.conj (k := .complex) (H j i) else zeroImag (H i i)

private lemma hermLower_encloses {n : ℕ} {H : BallMat .complex n n} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
    (h : ∀ i j, j ≤ i → (H i j).Encloses (X i j)) : EnclosesMat (hermLower H) X := by
  intro i j
  have key : ∀ (a b : BallOf .complex) (z : ℂ), a = b → b.Encloses z → a.Encloses z := fun a b z e h => e ▸ h
  by_cases h1 : j < i
  · have e : hermLower H i j = H i j := by
      unfold hermLower
      exact if_pos h1
    exact key _ _ _ e (h i j h1.le)
  by_cases h2 : i < j
  · have e : hermLower H i j = BallOf.conj (k := .complex) (H j i) := by
      unfold hermLower
      exact (if_neg h1).trans (if_pos h2)
    have c := BallOf.conj_encloses (k := .complex) (h j i h2.le)
    rw [hX.apply i j] at c
    exact key _ _ _ e c
  · have e : hermLower H i j = zeroImag (H i i) := by
      unfold hermLower
      exact (if_neg h1).trans (if_neg h2)
    obtain rfl : i = j := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    exact key _ _ _ e (zeroImag_encloses (h i i le_rfl) (Complex.conj_eq_iff_im.1 (hX.apply i i)))

/-! ### One mode (lines 163-183) -/

/-- What the loop over the modes keeps of one mode: the factor, the entry of line 177, the mark of `cholesky_ex`, the
rows for `LG`, and the mark of the fault word. -/
structure ModeOut (d p : ℕ) where
  L : Arr .complex d d
  excess : Float64Val
  failed : Bool
  rows : BallMat .complex d p
  fault : Bool

/-- Lines 163-183 for one mode: `H`, `G` are `Hyy[n]`, `Fy[n]`, and `ii` the list of its columns. The factor is a
proposal (lines 169-175), about which nothing is assumed. -/
noncomputable def mode (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {d N p : ℕ} (H : BallMat .complex d d) (G : BallMat .complex d N)
    (ii : Fin p → Fin N) : Prog (ModeOut d p) := do
  let L ← Prog.any (α := Arr .complex d d) fun _ => True
  let E ← residual M (mm_each M S dispatch smw) (fun _ : Fin 1 => hermLower H) (fun _ => BallBackend.data L)
  let r ← _line_sums_bound M (E.1 0)
  let failed ← Prog.any (α := Bool) fun _ => True
  let rows ← BallBackend.mm M S dispatch smw (k₁ := .complex) (k₂ := .complex) (BallBackend.data L)
    (fun a t => G a (ii t))
  pure ⟨L, M.mul_rn r (SUM_UP M), failed, rows.1, E.2 || rows.2⟩

/-- For at most 100 unknowns both products of a mode take the short way, so it has a run. -/
private lemma mode_exists (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {d N p : ℕ} (hd : 0 < d) (small : d ≤ 100) (H : BallMat .complex d d)
    (G : BallMat .complex d N) (ii : Fin p → Fin N) : ∃ o, o ∈ mode M S dispatch smw H G ii := by
  have short : ∀ m n : ℕ, arith.MatrixCalls.mm_short .complex .complex dispatch smw m d n := fun _ _ =>
    Or.inl (by simpa [arith.MatrixCalls.isC] using small)
  unfold mode
  obtain ⟨E, hE⟩ := exists_residual M (mm_each.exists_result M S dispatch smw (short d d))
    (fun _ : Fin 1 => hermLower H)
    (fun _ => BallBackend.data (fun _ _ => (float64Zero, float64Zero)))
  obtain ⟨r, hr⟩ := _line_sums_bound.exists_result M hd (E 0)
  obtain ⟨rows, hrows⟩ := arith.MatrixCalls.exists_mm M dispatch smw (k₁ := .complex) (k₂ := .complex)
    (BallBackend.product_nt M S
      (BallBackend.data (k := .complex) (m := d) (n := d) (fun _ _ => (float64Zero, float64Zero)))
      (fun t a => G a (ii t)))
    (BallBackend.data (k := .complex) (m := d) (n := d) (fun _ _ => (float64Zero, float64Zero))) (fun a t => G a (ii t))
    (short d p) (fun _ => ⟨by omega, by omega⟩)
  exact ⟨_, _, trivial, (E, false), hE, r, hr, false, trivial, (rows, false), hrows, rfl⟩

/-- The exact number of line 190. -/
noncomputable def factorOf (e : Float64Val) : ℝ := 1 / (1 - e.val)

/-- Line 177, read: the bound times `SUM_UP`, if finite, bounds every line sum. -/
private lemma sums_le (M : ArithModel) {d : ℕ} {E : BallMat .complex d d} {V : Matrix (Fin d) (Fin d) ℂ}
    (hE : EnclosesMat E V) (hd : d ≤ 2 ^ 20) {r : Float64Val} (hr : r ∈ _line_sums_bound M E)
    (xf : (M.mul_rn r (SUM_UP M)).IsFin) :
    LineSumsLe V (M.mul_rn r (SUM_UP M)).val ∧ 0 ≤ (M.mul_rn r (SUM_UP M)).val := by
  have rf : r.IsFin := (mul_rn_isFin_args M xf).1
  have s := ((_line_sums_bound.contract M hE hd hr).2 rf).2.2.2.1
  have v : (M.mul_rn r (SUM_UP M)).val = M.rn (r.val * (1 + 2 ^ (-30 : ℤ))) := by
    rw [mul_rn_val M xf, (SUM_UP_spec M).2]
  rw [← v] at s
  exact ⟨s, (Common.nonNegOrInf_mul_rn M (_line_sums_bound.contract M hE hd hr).1
    (nonNegOrInf_of_fin (SUM_UP_spec M).1 (by rw [(SUM_UP_spec M).2]; positivity))).2 xf⟩

/-- What a mode gives when the test of line 187 passes with the bound `e` of its group. -/
private lemma mode_spec (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) {d N p : ℕ}
    {H : BallMat .complex d d} {G : BallMat .complex d N}
    {ii : Fin p → Fin N} {o : ModeOut d p} (out : o ∈ mode M S dispatch smw H G ii) (nofault : o.fault = false)
    {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) (hH : ∀ i j, j ≤ i → (H i j).Encloses (X i j))
    (hd : d ≤ 2 ^ 20) {Gx : Matrix (Fin d) (Fin N) ℂ} (hG : EnclosesMat G Gx) {e : Float64Val} (le : o.excess.le e)
    (ef : e.IsFin) (e1 : e.val < 1) :
    EnclosesMat o.rows (exactMat (BallBackend.data o.L) * Gx.submatrix id ii) ∧ X.PosDef ∧
      ∀ v : Fin d → ℂ, (star v ⬝ᵥ X⁻¹ *ᵥ v).re ≤
        factorOf e * ∑ a, ‖(exactMat (BallBackend.data o.L) *ᵥ v) a‖ ^ 2 := by
  unfold mode at out
  simp only [Prog.mem_bind, Prog.mem_pure] at out
  obtain ⟨L, -, ⟨E, f₁⟩, hE, r, hr, failed, -, ⟨rows, f₂⟩, hrows, rfl⟩ := out
  simp only [Bool.or_eq_false_iff] at nofault
  obtain ⟨n1, n2⟩ := nofault
  subst n1 n2
  dsimp only at le ⊢
  have exactL : ∀ (z : Fin 1) i j, Exact ((fun _ : Fin 1 => BallBackend.data L) z i j) := by
    intro z i j
    have e := (BallBackend.data.contract L).1 i j
    have zero : Small (float64Zero) float64Zero := fun _ => ⟨trivial, by simp [float64Zero, Float64Val.val]⟩
    change Exact (BallBackend.data L i j)
    rw [e]
    refine ⟨rfl, fun _ => ⟨trivial, ?_⟩, fun _ => ⟨trivial, ?_⟩⟩
    · change |float64Zero.val| ≤ _
      simp only [float64Zero, Float64Val.val, abs_zero]
      exact mul_nonneg u_nonneg (abs_nonneg _)
    · change |float64Zero.val| ≤ _
      simp only [float64Zero, Float64Val.val, abs_zero]
      exact mul_nonneg u_nonneg (abs_nonneg _)
  have eL : EnclosesMat (BallBackend.data L) (exactMat (BallBackend.data L)) := fun i j => (exactL 0 i j).encloses
  have res := residual_spec M (X := fun _ => X) (mm_each.multiplies M S fits dispatch smw)
    (fun _ => hermLower_encloses hX hH) exactL hE 0
  set Lx := exactMat (BallBackend.data L) with hLx
  -- the bound of the sums
  have ef' := ef
  have xfin : (M.mul_rn r (SUM_UP M)).IsFin ∧ (M.mul_rn r (SUM_UP M)).val ≤ e.val := by
    have rnn := (_line_sums_bound.contract M res.1 hd hr).1
    have xnn : NonNegOrInf (M.mul_rn r (SUM_UP M)) := Common.nonNegOrInf_mul_rn M rnn (nonNegOrInf_of_fin (SUM_UP_spec M).1 (by rw [(SUM_UP_spec M).2]; positivity))
    revert le xnn
    generalize M.mul_rn r (SUM_UP M) = x
    intro le xnn
    rcases e with ⟨ev, he⟩ | _ | _ | _
    · rcases x with ⟨v, hv⟩ | _ | _ | _
      · exact ⟨trivial, le⟩
      · exact le.elim
      · exact absurd rfl xnn.1
      · exact le.elim
    all_goals exact ef'.elim
  obtain ⟨xf, xe⟩ := xfin
  obtain ⟨sums0, x0⟩ := sums_le M res.1 hd hr xf
  have sums : LineSumsLe (Lx * X * Lxᴴ - 1) e.val :=
    ⟨fun i => (sums0.1 i).trans xe, fun j => (sums0.2 j).trans xe⟩
  have e0 : 0 ≤ e.val := x0.trans xe
  obtain ⟨pd, bound⟩ := sandwich X Lx e.val hX sums e0 e1
  refine ⟨?_, pd, fun v => ?_⟩
  · have G' : EnclosesMat (fun a t => G a (ii t)) (Gx.submatrix id ii) := fun a t => hG a (ii t)
    exact (BallBackend.mm.contract M S fits dispatch smw _ _ hrows rfl _ _ eL G').1
  · refine (bound v).2.trans_eq ?_
    unfold factorOf
    ring

/-! ### A finite row bound shows that the words are finite (line 478, with `n_add ≠ 0`) -/

private lemma fin_of_result (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {n : ℕ} (hn : n + 256 < 2 ^ 32) (ball : BallMat .complex n n) (n_add : ℕ) (hadd : n_add ≠ 0)
    (weights : Option (ℕ × (ℕ → Float64Val))) (res : PairMat .complex n n × Float64Val)
    (hres : res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights) (i j : Fin n) (hji : j ≤ i) :
    ((ball i j).rad).IsFin ∧ (ComplexBall.hi (ball i j)).IsFin ∧ (ComplexBall.lo (ball i j)).IsFin ∧
      (j < i → (ComplexBall.ihi (ball i j)).IsFin ∧ (ComplexBall.ilo (ball i j)).IsFin) := by
  obtain ⟨hrb, -⟩ := arith.front.mem_form_below_ball M Lb frexpExp hFrexp hL11 ball n_add weights res hres
  have hf := hrb i i.2
  set h0 := Rnd2bDefs.zeroDiagImag true (arith.front.hiWords ball) with hh0
  set l0 := Rnd2bDefs.zeroDiagImag true (arith.front.loWords ball) with hl0
  have key : ∃ (w c : Float64Val), NonNegOrInf w ∧ NonNegOrInf c ∧
      ∃ iw : ℕ → Float64Val, (∀ a, NonNegOrInf (iw a)) ∧
      (arith.front.fbbOld M Lb ball n_add weights).2 i = Rnd2bDefs.fClampMin (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ)))
        (M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn
          (Rnd2aDefs.absSumsSame M false (arith.front.radWords ball) none n (some iw) (some 0) Rnd2bDefs.zeroVec i)
          (M.mul_rn (Rnd2aDefs.absSumsSame M true h0 (some l0) n (some iw) (some 0) Rnd2bDefs.zeroVec i) c)))
          Rnd2aDefs.sumFactor) Rnd2aDefs.sumFactor) := by
    unfold arith.front.fbbOld Rnd2bDefs.formBelowBall
    dsimp only
    rw [if_neg hadd]
    refine ⟨_, _, arith.front.nn_exactPow2 _, ?_, _, fun _ => arith.front.nn_exactPow2 _, rfl⟩
    have a : NonNegOrInf float64Pow2Neg103 :=
      nonNegOrInf_of_fin trivial (by simp [float64Pow2Neg103, Float64Val.val])
    have b : NonNegOrInf (Rnd2aDefs.f64 (n_add : ℝ)) := by
      unfold Rnd2aDefs.f64
      split
      · exact nonNegOrInf_of_fin trivial (by simp [Float64Val.val])
      · exact ⟨by simp, fun h => h.elim⟩
    exact Common.nonNegOrInf_mul_rn M a b
  obtain ⟨w, c, nw, nc, iw, niw, e⟩ := key
  set S := Rnd2aDefs.absSumsSame M false (arith.front.radWords ball) none n (some iw) (some 0) Rnd2bDefs.zeroVec i
    with hS
  set S1 := Rnd2aDefs.absSumsSame M true h0 (some l0) n (some iw) (some 0) Rnd2bDefs.zeroVec i with hS1
  have nS : NonNegOrInf S := arith.front.absSumsSame_nn M _ _ _ n iw niw _ _
  have nS1 : NonNegOrInf S1 := arith.front.absSumsSame_nn M _ _ _ n iw niw _ _
  have nsf : NonNegOrInf Rnd2aDefs.sumFactor := by
    unfold Rnd2aDefs.sumFactor Rnd2aDefs.f64
    split
    · exact nonNegOrInf_of_fin trivial (by simp [Float64Val.val]; positivity)
    · exact ⟨by simp, fun h => h.elim⟩
  set t := M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn S (M.mul_rn S1 c))) Rnd2aDefs.sumFactor)
    Rnd2aDefs.sumFactor with ht
  have nt : NonNegOrInf t :=
    Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M nw
      (nonNegOrInf_add_rn M nS (Common.nonNegOrInf_mul_rn M nS1 nc))) nsf) nsf
  have tf : t.IsFin := by
    rw [e] at hf
    unfold Rnd2bDefs.fClampMin at hf
    have lofin : (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ))).IsFin := by
      unfold Rnd2aDefs.f64
      rw [dif_pos (RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num))]
      trivial
    obtain ⟨v, hv, ev⟩ := NSOrbit.LapRnd119Main.isFin_fin lofin
    rw [ev] at hf
    generalize t = y at hf nt ⊢
    cases y with
    | finite a ha => trivial
    | posInf => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
    | negInf => exact absurd rfl nt.1
    | nan => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
  have h1 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ tf).1
  have h2 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h1).1
  have h3 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h2).2.1
  have Sf : S.IsFin := (NSOrbit.LapRnd147Aux1.add_fin M _ _ h3).1
  have S1f : S1.IsFin := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ (NSOrbit.LapRnd147Aux1.add_fin M _ _ h3).2.1).1
  rw [hS] at Sf
  rw [hS1] at S1f
  unfold Rnd2aDefs.absSumsSame at Sf S1f
  have r := arith.front.row_back_w M (NSOrbit.LapRnd118F.col_back M Sf) j j.2
    (arith.front.not_skip_lower hn i.2 hji) (NSOrbit.LapRnd118F.stored_tri hji j.2)
  have s := arith.front.row_back_w M (NSOrbit.LapRnd118F.col_back M S1f) j j.2
    (arith.front.not_skip_lower hn i.2 hji) (NSOrbit.LapRnd118F.stored_tri hji j.2)
  have radw : arith.front.radWords ball i j 0 = (ball i j).rad := by
    unfold arith.front.radWords; rw [arith.front.words_apply, if_pos rfl]
  have hiw : ∀ c, arith.front.hiWords ball i j c = arith.front.part (ball i j).hi c := fun c => by
    unfold arith.front.hiWords; rw [arith.front.words_apply]
  have low : ∀ c, arith.front.loWords ball i j c = arith.front.part (ball i j).lo c := fun c => by
    unfold arith.front.loWords; rw [arith.front.words_apply]
  have rad := (r 0 (by decide)).1
  rw [radw] at rad
  have w0 := s 0 (by decide)
  have z0 : ¬ (true = true ∧ (i : ℕ) = j ∧ (0 : ℕ) = 1) := by omega
  have e0 : h0 i j 0 = arith.front.hiWords ball i j 0 ∧ l0 i j 0 = arith.front.loWords ball i j 0 :=
    ⟨by rw [hh0]; exact if_neg z0, by rw [hl0]; exact if_neg z0⟩
  have a := w0.1
  have b := w0.2 _ rfl
  rw [e0.1, hiw] at a
  rw [e0.2, low] at b
  refine ⟨rad, a, b, fun hlt => ?_⟩
  have z1 : ¬ (true = true ∧ (i : ℕ) = j ∧ (1 : ℕ) = 1) := by
    intro h; exact hlt.ne' (Fin.ext h.2.1)
  have e1 : h0 i j 1 = arith.front.hiWords ball i j 1 ∧ l0 i j 1 = arith.front.loWords ball i j 1 :=
    ⟨by rw [hh0]; exact if_neg z1, by rw [hl0]; exact if_neg z1⟩
  have w1 := s 1 (by decide)
  have c := w1.1
  have d := w1.2 _ rfl
  rw [e1.1, hiw] at c
  rw [e1.2, low] at d
  exact ⟨c, d⟩

/-! ### `form_below_ball` with balls of the weaker sense -/

open arith.front in
/-- What an entry of the lower triangle says: the diagonal ball encloses in the full sense, the others in the weaker
one. -/
private lemma facts_low {n : ℕ} {ball : BallMat .complex n n} {X : Matrix (Fin n) (Fin n) ℂ} {i j : Fin n}
    (hdiag : (ball i i).Encloses (X i i)) (hoff : j < i → EnclosesLow (ball i j) (X i j)) (hji : j ≤ i)
    (hr : ((ball i j).rad).IsFin) :
    0 ≤ ((ball i j).rad).val ∧
    (i = j → (arith.front.part (ball i j).hi 0).IsFin →
      |(X i j).re - ((arith.front.part (ball i j).hi 0).val + (arith.front.part (ball i j).lo 0).val)| ≤
        ((ball i j).rad).val) ∧
    (i ≠ j → (arith.front.part (ball i j).hi 0).IsFin →
      (arith.front.isCx .complex = true → (arith.front.part (ball i j).hi 1).IsFin) →
      ‖X i j - (PairOf.ofBall (ball i j)).val‖ ≤ ((ball i j).rad).val) := by
  rcases eq_or_lt_of_le hji with e | hlt
  · subst e
    have f := arith.front.ball_facts hdiag hr
    exact ⟨f.1, fun _ h => f.2.2.1 h, fun h => (h rfl).elim⟩
  · have h := hoff hlt
    refine ⟨h.1.2 hr, fun e => (hlt.ne' e).elim, fun _ h0 h1 => ?_⟩
    have d := (h.2 hr h0 (h1 rfl)).2.2.2.2
    have ev : (PairOf.ofBall (k := .complex) (ball i j)).val = arith.kernels.balls.mid (ball i j) := by
      apply Complex.ext <;>
        simp [PairOf.ofBall, PairOf.val, NumOf.val, ComplexF.val, BallOf.hi, BallOf.lo, arith.kernels.balls.mid]
    rw [ev]
    exact d

open arith.front in
/-- `form_below_ball` again (lines 455-480), for complex balls of which off the diagonal only the weaker sense is known
(`|l| ≤ 2u|h|`), as after `accumulate` on a pair used as a ball (line 234). The proof is that of
`arith.front.form_below_ball.contract`; only what is read from the balls is different. -/
private theorem form_below_ball_facts (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {k : Kind} {n : ℕ} (hn : n + 256 < 2 ^ 32) (ball : BallMat k n n) (n_add : ℕ)
    (weights : Option (ℕ × (ℕ → Float64Val))) (res : PairMat k n n × Float64Val)
    (hres : res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights)
    (hfin : res.1.LowerFin) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian)
    (hfacts : ∀ i j : Fin n, j ≤ i → ((ball i j).rad).IsFin →
      0 ≤ ((ball i j).rad).val ∧
      (i = j → (arith.front.part (ball i j).hi 0).IsFin →
        |(X i j).re - ((arith.front.part (ball i j).hi 0).val + (arith.front.part (ball i j).lo 0).val)| ≤
          ((ball i j).rad).val) ∧
      (i ≠ j → (arith.front.part (ball i j).hi 0).IsFin →
        (arith.front.isCx k = true → (arith.front.part (ball i j).hi 1).IsFin) →
        ‖X i j - (PairOf.ofBall (ball i j)).val‖ ≤ ((ball i j).rad).val)) :
    ∀ x : Fin n → ℂ, Cells.qf res.1.herm x ≤ Cells.qf X x := by
  obtain ⟨hrb, hr1⟩ := mem_form_below_ball M Lb frexpExp hFrexp hL11 ball n_add weights res hres
  set h0 := Rnd2bDefs.zeroDiagImag (isCx k) (hiWords ball) with hh0
  set l0 := Rnd2bDefs.zeroDiagImag (isCx k) (loWords ball) with hl0
  set rb := (fbbOld M Lb ball n_add weights).2 with hrbdef
  set out := (fbbOld M Lb ball n_add weights).1 with hout
  have eout : out = Rnd2bDefs.diagAddMat M Lb (fun i => i < n) rb Rnd2bDefs.minusOne ⟨h0, l0⟩ := rfl
  have ohi : ∀ i j c, out.hi i j c = if i = j ∧ c = 0 ∧ i < n then
      (Rnd2aDefs.diagAdd M Lb (h0 i j c, l0 i j c) (rb i) Rnd2bDefs.minusOne).1 else h0 i j c :=
    fun _ _ _ => by
      rw [eout]
      unfold Rnd2bDefs.diagAddMat
      dsimp only
      split_ifs <;> rfl
  have olo : ∀ i j c, out.lo i j c = if i = j ∧ c = 0 ∧ i < n then
      (Rnd2aDefs.diagAdd M Lb (h0 i j c, l0 i j c) (rb i) Rnd2bDefs.minusOne).2 else l0 i j c :=
    fun _ _ _ => by
      rw [eout]
      unfold Rnd2bDefs.diagAddMat
      dsimp only
      split_ifs <;> rfl
  have rent : ∀ i j : Fin n, res.1 i j = ⟨num k (out.hi i j), num k (out.lo i j)⟩ :=
    fun i j => by rw [hr1]; rfl
  -- the words of the input
  have hiw : ∀ (i j : Fin n) c, hiWords ball i j c = arith.front.part (ball i j).hi c := fun i j c => by
    unfold hiWords; rw [words_apply]
  have low : ∀ (i j : Fin n) c, loWords ball i j c = arith.front.part (ball i j).lo c := fun i j c => by
    unfold loWords; rw [words_apply]
  have radw : ∀ i j : Fin n, radWords ball i j 0 = (ball i j).rad := fun i j => by
    unfold radWords; rw [words_apply, if_pos rfl]
  have h0off : ∀ i j c, ¬ (i = j ∧ c = 1) → h0 i j c = hiWords ball i j c ∧ l0 i j c = loWords ball i j c := by
    intro i j c h
    have : ¬ (isCx k = true ∧ i = j ∧ c = 1) := fun hh => h hh.2
    exact ⟨by rw [hh0]; exact if_neg this, by rw [hl0]; exact if_neg this⟩
  have h0diag : ∀ i : Fin n, h0 i i 1 = float64Zero ∧ l0 i i 1 = float64Zero := by
    intro i
    cases k with
    | real =>
      have a : hiWords ball i i 1 = float64Zero := by rw [hiw]; rfl
      have b : loWords ball i i 1 = float64Zero := by rw [low]; rfl
      have : ¬ (isCx .real = true ∧ (i : ℕ) = i ∧ 1 = 1) := by simp [isCx]
      exact ⟨by rw [hh0]; exact (if_neg this).trans a, by rw [hl0]; exact (if_neg this).trans b⟩
    | complex =>
      have : isCx .complex = true ∧ (i : ℕ) = i ∧ 1 = 1 := ⟨rfl, rfl, rfl⟩
      exact ⟨by rw [hh0]; exact if_pos this, by rw [hl0]; exact if_pos this⟩
  have odiag1 : ∀ i : Fin n, out.hi i i 1 = float64Zero ∧ out.lo i i 1 = float64Zero := by
    intro i
    have hc : ¬ ((i : ℕ) = i ∧ (1 : ℕ) = 0 ∧ (i : ℕ) < n) := by omega
    rw [ohi, olo, if_neg hc, if_neg hc]
    exact h0diag i
  -- finite words of the result
  have ofin : ∀ i j : Fin n, j ≤ i → ∀ c < Rnd2aDefs.nParts (isCx k),
      (out.hi i j c).IsFin ∧ (out.lo i j c).IsFin := by
    intro i j hji c hc
    have h := hfin i j hji
    rw [rent] at h
    have a := fin_num h.1
    have b := fin_num h.2
    cases k with
    | real =>
      have : c = 0 := by rw [nParts_isCx_real] at hc; omega
      subst this; exact ⟨a.1, b.1⟩
    | complex =>
      rw [nParts_isCx_complex] at hc
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact ⟨a.1, b.1⟩
      · exact ⟨a.2 rfl, b.2 rfl⟩
  have npos : 0 < Rnd2aDefs.nParts (isCx k) := by unfold Rnd2aDefs.nParts; split <;> omega
  -- the diagonal of the result
  have odiag0 : ∀ i : Fin n, (out.hi i i 0).IsFin ∧ (out.lo i i 0).IsFin ∧ (h0 i i 0).IsFin ∧ (l0 i i 0).IsFin ∧
      |(out.lo i i 0).val| ≤ u * |(out.hi i i 0).val| := by
    intro i
    have f := ofin i i le_rfl 0 npos
    have hc : (i : ℕ) = i ∧ (0 : ℕ) = 0 ∧ (i : ℕ) < n := ⟨rfl, rfl, i.2⟩
    have e1 := ohi i i 0
    have e2 := olo i i 0
    rw [if_pos hc] at e1 e2
    have f' := f
    rw [e1, e2] at f'
    have s := NSOrbit.LapRnd121Asm.diagAdd_spec hO (h0 i i 0, l0 i i 0) (rb i) f'.1 f'.2
    refine ⟨f.1, f.2, s.1, s.2.1, ?_⟩
    rw [e1, e2]
    exact low_rel M _ _ f'.1 f'.2
  have dim0 : ∀ i < n, (Rnd2bDefs.entryValue (isCx k) (fun c => (out.hi i i c, out.lo i i c))).im = 0 := by
    intro i hi
    have z := odiag1 ⟨i, hi⟩
    dsimp only at z
    show (if isCx k then (out.hi i i 1).val + (out.lo i i 1).val else 0) = 0
    rw [z.1, z.2]
    simp [float64Zero, Float64Val.val]
  have offw : ∀ i j : Fin n, i ≠ j → ∀ c, out.hi i j c = hiWords ball i j c ∧ out.lo i j c = loWords ball i j c := by
    intro i j hij c
    have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have hc : ¬ ((i : ℕ) = j ∧ c = 0 ∧ (i : ℕ) < n) := fun h => hv h.1
    rw [ohi, olo, if_neg hc, if_neg hc]
    exact h0off i j c fun h => hv h.1
  have off : ∀ i j : Fin n, i ≠ j → res.1 i j = PairOf.ofBall (ball i j) := by
    intro i j hij
    have e1 : out.hi i j = arith.front.part (ball i j).hi := funext fun c => by rw [(offw i j hij c).1, hiw]
    have e2 : out.lo i j = arith.front.part (ball i j).lo := funext fun c => by rw [(offw i j hij c).2, low]
    rw [rent, e1, e2, num_part, num_part]
    rfl
  -- the radii of the lower triangle are finite (test of line 478)
  have radfin : ∀ i j : Fin n, j ≤ i → ((ball i j).rad).IsFin := by
    intro i j hji
    have hf := hrb i i.2
    have key : ∃ (w s1 c : Float64Val), NonNegOrInf w ∧ NonNegOrInf s1 ∧ NonNegOrInf c ∧
        ∃ iw : ℕ → Float64Val, (∀ a, NonNegOrInf (iw a)) ∧
        rb i = Rnd2bDefs.fClampMin (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ)))
          (M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn
            (Rnd2aDefs.absSumsSame M false (radWords ball) none n (some iw) (some 0) Rnd2bDefs.zeroVec i)
            (M.mul_rn s1 c))) Rnd2aDefs.sumFactor) Rnd2aDefs.sumFactor) := by
      refine ⟨_, _, _, nn_exactPow2 _, ?_, ?_, _, fun _ => nn_exactPow2 _, rfl⟩
      · split
        · exact nonNegOrInf_zero
        · exact absSumsSame_nn M _ _ _ n _ (fun _ => nn_exactPow2 _) _ _
      · have a : NonNegOrInf float64Pow2Neg103 :=
          nonNegOrInf_of_fin trivial (by simp [float64Pow2Neg103, Float64Val.val])
        have b : NonNegOrInf (Rnd2aDefs.f64 (n_add : ℝ)) := by
          unfold Rnd2aDefs.f64
          split
          · exact nonNegOrInf_of_fin trivial (by simp [Float64Val.val])
          · exact ⟨by simp, fun h => h.elim⟩
        exact Common.nonNegOrInf_mul_rn M a b
    obtain ⟨w, s1, c, nw, ns, nc, iw, niw, e⟩ := key
    set S := Rnd2aDefs.absSumsSame M false (radWords ball) none n (some iw) (some 0) Rnd2bDefs.zeroVec i with hS
    have nS : NonNegOrInf S := absSumsSame_nn M _ _ _ n iw niw _ _
    have nsf : NonNegOrInf Rnd2aDefs.sumFactor := by
      unfold Rnd2aDefs.sumFactor Rnd2aDefs.f64
      split
      · exact nonNegOrInf_of_fin trivial (by simp [Float64Val.val]; positivity)
      · exact ⟨by simp, fun h => h.elim⟩
    set t := M.mul_rn (M.mul_rn (M.mul_rn w (M.add_rn S (M.mul_rn s1 c))) Rnd2aDefs.sumFactor)
      Rnd2aDefs.sumFactor with ht
    have nt : NonNegOrInf t :=
      Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M (Common.nonNegOrInf_mul_rn M nw
        (nonNegOrInf_add_rn M nS (Common.nonNegOrInf_mul_rn M ns nc))) nsf) nsf
    have tf : t.IsFin := by
      rw [e] at hf
      unfold Rnd2bDefs.fClampMin at hf
      have lofin : (Rnd2aDefs.f64 ((2 : ℝ) ^ (-600 : ℤ))).IsFin := by
        unfold Rnd2aDefs.f64
        rw [dif_pos (RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num))]
        trivial
      obtain ⟨v, hv, ev⟩ := NSOrbit.LapRnd119Main.isFin_fin lofin
      rw [ev] at hf
      generalize t = y at hf nt ⊢
      cases y with
      | finite a ha => trivial
      | posInf => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
      | negInf => exact absurd rfl nt.1
      | nan => simp [Rnd2bDefs.fMax, Float64Val.IsFin] at hf
    have Sf : S.IsFin := by
      have h1 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ tf).1
      have h2 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h1).1
      have h3 := (NSOrbit.LapRnd147Aux3.mul_fin M _ _ h2).2.1
      exact (NSOrbit.LapRnd147Aux1.add_fin M _ _ h3).1
    rw [hS] at Sf
    unfold Rnd2aDefs.absSumsSame at Sf
    have rowf := NSOrbit.LapRnd118F.col_back M Sf
    have h := row_back_w M rowf j j.2 (not_skip_lower hn i.2 hji)
      (NSOrbit.LapRnd118F.stored_tri hji j.2)
    have := (h 0 (by decide)).1
    rwa [radw] at this
  -- the mirrored ball of the supporting theorem
  set B' : Rnd2bDefs.BallMat := ⟨mirror (isCx k) (hiWords ball), mirror (isCx k) (loWords ball),
    mirrorRad (radWords ball)⟩ with hB'
  set X' : ℕ → ℕ → ℂ := fun i j => if h : i < n ∧ j < n then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 with hX'
  have Xv : ∀ i j : Fin n, X' i j = X i j := fun i j => by
    simp only [hX']; rw [dif_pos ⟨i.2, j.2⟩]
  have Xh : ∀ i j : Fin n, X j i = starRingEnd ℂ (X i j) := fun i j => (hX.apply j i).symm
  -- what the mirrored ball says on a place of the lower triangle
  have lowerC : ∀ i j : Fin n, j ≤ i →
      (∀ c < Rnd2aDefs.nParts (isCx k), (B'.hi i j c).IsFin ∧ (B'.lo i j c).IsFin) ∧
      (B'.rad i j 0).IsFin ∧ 0 ≤ (B'.rad i j 0).val ∧
      ‖X i j - Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i j c, B'.lo i j c))‖ ≤ (B'.rad i j 0).val := by
    intro i j hji
    have hjiv : (j : ℕ) ≤ i := hji
    have erad : B'.rad i j 0 = (ball i j).rad := by
      show mirrorRad (radWords ball) i j 0 = _
      unfold mirrorRad
      rw [if_pos hjiv, radw]
    have facts := hfacts i j hji (radfin i j hji)
    have ew : ∀ c, B'.hi i j c = h0 i j c ∧ B'.lo i j c = l0 i j c := by
      intro c
      show mirror (isCx k) (hiWords ball) i j c = _ ∧ mirror (isCx k) (loWords ball) i j c = _
      unfold mirror
      rw [if_pos hjiv, if_pos hjiv]
      exact ⟨rfl, rfl⟩
    have fins : ∀ c < Rnd2aDefs.nParts (isCx k), (B'.hi i j c).IsFin ∧ (B'.lo i j c).IsFin := by
      intro c hc
      rw [(ew c).1, (ew c).2]
      by_cases hij : i = j
      · subst hij
        rcases (show c = 0 ∨ c = 1 by
          have : Rnd2aDefs.nParts (isCx k) ≤ 2 := by unfold Rnd2aDefs.nParts; split <;> omega
          omega) with rfl | rfl
        · exact ⟨(odiag0 i).2.2.1, (odiag0 i).2.2.2.1⟩
        · rw [(h0diag i).1, (h0diag i).2]; exact ⟨trivial, trivial⟩
      · have o := ofin i j hji c hc
        have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        rw [(offw i j hij c).1, (offw i j hij c).2] at o
        rw [(h0off i j c fun h => hv h.1).1, (h0off i j c fun h => hv h.1).2]
        exact o
    refine ⟨fins, by rw [erad]; exact radfin i j hji, by rw [erad]; exact facts.1, ?_⟩
    rw [erad]
    by_cases hij : i = j
    · subst hij
      have hf0 := (fins 0 npos).1
      rw [(ew 0).1] at hf0
      have eh : h0 i i 0 = arith.front.part (ball i i).hi 0 := by rw [(h0off i i 0 (by omega)).1, hiw]
      have el : l0 i i 0 = arith.front.part (ball i i).lo 0 := by rw [(h0off i i 0 (by omega)).2, low]
      have re := facts.2.1 rfl (by rwa [eh] at hf0)
      have xim : (X i i).im = 0 := by
        have h := Xh i i
        have := congrArg Complex.im h
        rw [Complex.conj_im] at this
        linarith
      have ev : X i i - Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i i c, B'.lo i i c)) =
          (((X i i).re - ((arith.front.part (ball i i).hi 0).val + (arith.front.part (ball i i).lo 0).val) : ℝ) : ℂ) := by
        have v1 : (B'.hi i i 1).val = 0 := by rw [(ew 1).1, (h0diag i).1]; rfl
        have v2 : (B'.lo i i 1).val = 0 := by rw [(ew 1).2, (h0diag i).2]; rfl
        apply Complex.ext
        · simp only [Rnd2bDefs.entryValue, Complex.sub_re, Complex.ofReal_re, (ew 0).1, (ew 0).2, eh, el]
        · simp [Rnd2bDefs.entryValue, v1, v2, xim]
      rw [ev, Complex.norm_real, Real.norm_eq_abs]
      exact re
    · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      have eh : ∀ c, B'.hi i j c = arith.front.part (ball i j).hi c := fun c => by
        rw [(ew c).1, (h0off i j c fun h => hv h.1).1, hiw]
      have el : ∀ c, B'.lo i j c = arith.front.part (ball i j).lo c := fun c => by
        rw [(ew c).2, (h0off i j c fun h => hv h.1).2, low]
      have h4 := facts.2.2 hij (by have := (fins 0 npos).1; rwa [eh] at this) (fun hcx => by
        have := (fins 1 (by unfold Rnd2aDefs.nParts; rw [if_pos hcx]; omega)).1
        rwa [eh] at this)
      have ev : (PairOf.ofBall (ball i j)).val =
          Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i j c, B'.lo i j c)) := by
        have := val_pair k (arith.front.part (ball i j).hi) (arith.front.part (ball i j).lo)
        rw [num_part, num_part] at this
        refine this.trans ?_
        congr 1
        funext c
        rw [eh, el]
      rwa [ev] at h4
  have cont : B'.Contains (isCx k) n X' := by
    intro i hi j hj
    set a : Fin n := ⟨i, hi⟩ with ha
    set b : Fin n := ⟨j, hj⟩ with hb
    have p1 : 1 < Rnd2aDefs.nParts (isCx k) ↔ isCx k = true := by
      unfold Rnd2aDefs.nParts; cases isCx k <;> simp
    have Xab : X' i j = X a b := Xv a b
    rw [Xab]
    by_cases hji : j ≤ i
    · obtain ⟨f, r1, r2, r3⟩ := lowerC a b hji
      exact ⟨(f 0 npos).1, (f 0 npos).2, fun hcx => f 1 (p1.2 hcx), r1, r2, r3⟩
    · have hlt : i < j := by omega
      obtain ⟨f, r1, r2, r3⟩ := lowerC b a (le_of_lt hlt)
      have mh : ∀ (W : Rnd2aDefs.Words) c, mirror (isCx k) W i j c =
          if c = 1 then (mirror (isCx k) W j i c).neg else mirror (isCx k) W j i c := by
        intro W c
        have d : ¬ (isCx k = true ∧ j = i ∧ c = 1) := by omega
        have e : mirror (isCx k) W j i c = W j i c := by
          unfold mirror Rnd2bDefs.zeroDiagImag
          rw [if_pos hlt.le, if_neg d]
        rw [e]
        unfold mirror
        rw [if_neg hji]
      have er : B'.rad i j 0 = B'.rad j i 0 := by
        show mirrorRad _ i j 0 = mirrorRad _ j i 0
        unfold mirrorRad
        rw [if_neg hji, if_pos hlt.le]
      have h0c : (0 : ℕ) ≠ 1 := by norm_num
      have eh0 : B'.hi i j 0 = B'.hi j i 0 := (mh _ 0).trans (if_neg h0c)
      have el0 : B'.lo i j 0 = B'.lo j i 0 := (mh _ 0).trans (if_neg h0c)
      have eh1 : B'.hi i j 1 = (B'.hi j i 1).neg := (mh _ 1).trans (if_pos rfl)
      have el1 : B'.lo i j 1 = (B'.lo j i 1).neg := (mh _ 1).trans (if_pos rfl)
      refine ⟨by rw [eh0]; exact (f 0 npos).1, by rw [el0]; exact (f 0 npos).2,
        fun hcx => by rw [eh1, el1]; exact ⟨neg_fin (f 1 (p1.2 hcx)).1, neg_fin (f 1 (p1.2 hcx)).2⟩,
        by rw [er]; exact r1, by rw [er]; exact r2, ?_⟩
      have ev : Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi i j c, B'.lo i j c)) =
          starRingEnd ℂ (Rnd2bDefs.entryValue (isCx k) (fun c => (B'.hi j i c, B'.lo j i c))) := by
        apply Complex.ext
        · simp only [Rnd2bDefs.entryValue, Complex.conj_re, eh0, el0]
        · simp only [Rnd2bDefs.entryValue, Complex.conj_im, eh1, el1, neg_val]
          split <;> ring
      rw [er, ev, Xh b a, ← map_sub, Complex.norm_conj]
      exact r3
  have Xherm : ∀ i < n, ∀ j < n, X' j i = starRingEnd ℂ (X' i j) := by
    intro i hi j hj
    have h := Xh ⟨i, hi⟩ ⟨j, hj⟩
    rw [← Xv, ← Xv] at h
    exact h
  -- the old model on the mirrored ball gives the same lower triangle
  have mlow : ∀ (W : Rnd2aDefs.Words) i j c, j ≤ i →
      Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) W) i j c = Rnd2bDefs.zeroDiagImag (isCx k) W i j c := by
    intro W i j c hji
    unfold Rnd2bDefs.zeroDiagImag mirror
    by_cases hd : isCx k = true ∧ i = j ∧ c = 1
    · rw [if_pos hd, if_pos hd]
    · rw [if_neg hd, if_neg hd, if_pos hji]
      unfold Rnd2bDefs.zeroDiagImag
      rw [if_neg hd]
  have S0eq : ∀ (w : Option (ℕ → Float64Val)) (r : ℕ → Float64Val),
      Rnd2aDefs.absSumsSame M false (mirrorRad (radWords ball)) none n w (some 0) r =
        Rnd2aDefs.absSumsSame M false (radWords ball) none n w (some 0) r := fun w r => by
    refine absSumsSame_congr M false _ _ _ _ n w r fun ncol i j => ?_
    refine absEntry_congr M false _ _ ncol i j fun hji c => ?_
    unfold mirrorRad
    rw [if_pos hji]
  have S1eq : ∀ (w : Option (ℕ → Float64Val)) (r : ℕ → Float64Val),
      Rnd2aDefs.absSumsSame M (isCx k) (Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) (hiWords ball)))
          (some (Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) (loWords ball)))) n w (some 0) r =
        Rnd2aDefs.absSumsSame M (isCx k) (Rnd2bDefs.zeroDiagImag (isCx k) (hiWords ball))
          (some (Rnd2bDefs.zeroDiagImag (isCx k) (loWords ball))) n w (some 0) r := fun w r => by
    refine absSumsSame_congr M _ _ _ _ _ n w r fun ncol i j => ?_
    exact absEntry_congr' M _ _ _ _ _ ncol i j (fun hji c => mlow _ i j c hji) fun hji c => mlow _ i j c hji
  have sc : ∀ i, Rnd2bDefs.zeroDiagImag (isCx k) (mirror (isCx k) (hiWords ball)) i i 0 =
      Rnd2bDefs.zeroDiagImag (isCx k) (hiWords ball) i i 0 := fun i => mlow _ i i 0 le_rfl
  have rb' : (Rnd2bDefs.formBelowBall M Lb (isCx k) n n_add B' (shiftWeights weights)).2 = rb := by
    rw [hrbdef]
    unfold fbbOld Rnd2bDefs.formBelowBall
    simp only [hB', S0eq, S1eq, sc]
  set out' := (Rnd2bDefs.formBelowBall M Lb (isCx k) n n_add B' (shiftWeights weights)).1 with hout'
  have eout' : out' = Rnd2bDefs.diagAddMat M Lb (fun i => i < n) rb Rnd2bDefs.minusOne
      ⟨Rnd2bDefs.zeroDiagImag (isCx k) B'.hi, Rnd2bDefs.zeroDiagImag (isCx k) B'.lo⟩ := by
    rw [← rb']; rfl
  have same : ∀ i j, j ≤ i → ∀ c, out'.hi i j c = out.hi i j c ∧ out'.lo i j c = out.lo i j c := by
    intro i j hji c
    have a : Rnd2bDefs.zeroDiagImag (isCx k) B'.hi i j c = h0 i j c := mlow _ i j c hji
    have b : Rnd2bDefs.zeroDiagImag (isCx k) B'.lo i j c = l0 i j c := mlow _ i j c hji
    rw [eout', ohi, olo]
    simp only [Rnd2bDefs.diagAddMat, a, b]
    refine ⟨?_, ?_⟩ <;> trivial
  have sameE : ∀ i j, j ≤ i → out'.entry i j = out.entry i j := fun i j hji => funext fun c => by
    unfold Rnd2bDefs.PairMat.entry
    rw [(same i j hji c).1, (same i j hji c).2]
  have hermE : ∀ i j, Rnd2bDefs.PairMat.herm (isCx k) out' i j = Rnd2bDefs.PairMat.herm (isCx k) out i j := by
    intro i j
    unfold Rnd2bDefs.PairMat.herm
    split
    · rename_i h; rw [sameE i j h]
    · rename_i h; rw [sameE j i (by omega)]
  intro x
  · set x' : ℕ → ℂ := fun i => if h : i < n then x ⟨i, h⟩ else 0 with hx'
    have xv : ∀ i : Fin n, x' i = x i := fun i => by simp only [hx']; rw [dif_pos i.2]
    have h := NSOrbit.rnd_140 M Lb (isCx k) n n_add B' (shiftWeights weights) X' x' hO hn cont Xherm
      (fun i hi => by rw [rb']; exact hrb i hi)
      (fun i hi => by
        rw [← hout', (same i i le_rfl 0).1, (same i i le_rfl 0).2]
        exact ⟨(odiag0 ⟨i, hi⟩).1, (odiag0 ⟨i, hi⟩).2.1⟩)
    rw [← hout'] at h
    have e1 : Rnd2bDefs.formVal n (out'.herm (isCx k)) x' = Cells.qf res.1.herm x := by
      refine formVal_eq_qf _ _ (fun i j => ?_) x x' xv
      rw [hermE, hr1]
      exact herm_eq out.hi out.lo dim0 i j
    have e2 : Rnd2bDefs.formVal n X' x' = Cells.qf X x := formVal_eq_qf _ _ Xv x x' xv
    rwa [e1, e2] at h

private theorem form_below_ball_weak (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {n : ℕ} (hn : n + 256 < 2 ^ 32) (ball : BallMat .complex n n) (n_add : ℕ)
    (weights : Option (ℕ × (ℕ → Float64Val))) (res : PairMat .complex n n × Float64Val)
    (hres : res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights)
    (hfin : res.1.LowerFin) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian)
    (hdiag : ∀ i, (ball i i).Encloses (X i i)) (hoff : ∀ i j, j < i → EnclosesLow (ball i j) (X i j)) :
    ∀ x : Fin n → ℂ, Cells.qf res.1.herm x ≤ Cells.qf X x :=
  form_below_ball_facts M Lb hO frexpExp hFrexp hL11 hn ball n_add weights res hres hfin X hX
    fun i j hji hr => facts_low (hdiag i) (hoff i j) hji hr

/-! ### The groups of modes and step 3 (lines 135-200) -/

/-- Lines 142-193 for one group of `len` modes: the factors, the test of line 187, `LG`, and `F -= f LG* LG` with
`f = 1/(1 - excess)`. A column of `LG` that is named twice is written from one of the two places. -/
noncomputable def group (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) {N len : ℕ} {d p : Fin len → ℕ} (Hyy : ∀ k, BallMat .complex (d k) (d k))
    (Fy : ∀ k, BallMat .complex (d k) N) (ii : ∀ k, Fin (p k) → Fin N) (F : BallMat .complex N N) :
    Prog (BallMat .complex N N × Bool) := do
  let outs ← Prog.each fun k => mode M S dispatch smw (Hyy k) (Fy k) (ii k)
  let excess ← torch.max fun k => (outs k).excess
  Prog.require ((∀ k, (outs k).failed = false) ∧ float64Zero.le excess ∧ excess.lt (lit M (2 ^ (-20 : ℤ))))
  let LG : BallMat .complex (∑ k, d k) N := fun r c =>
    if h : ∃ t, ii (finSigmaFinEquiv.symm r).1 t = c then
      (outs (finSigmaFinEquiv.symm r).1).rows (finSigmaFinEquiv.symm r).2 h.choose
    else BallOf.point (k := .complex) (float64Zero, float64Zero)
  let F' ← panels M S dispatch smw keepLow 3072 LG le_rfl (-(1 / (1 - ratOf excess))) F
  pure (F'.1, F'.2 || decide (∃ k, (outs k).fault = true))

private lemma qf_gram {a n : ℕ} (A : Matrix (Fin a) (Fin n) ℂ) (w : Fin n → ℂ) :
    Cells.qf (Aᴴ * A) w = ∑ i, ‖(A *ᵥ w) i‖ ^ 2 := by
  unfold Cells.qf
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma qf_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    Cells.qf (A + B) w = Cells.qf A w + Cells.qf B w := by
  unfold Cells.qf
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private lemma qf_real_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    Cells.qf ((c : ℂ) • A) w = c * Cells.qf A w := by
  unfold Cells.qf
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma qf_sum {n : ℕ} {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    Cells.qf (∑ k ∈ s, A k) w = ∑ k ∈ s, Cells.qf (A k) w := by
  unfold Cells.qf
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

private lemma qf_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) : Cells.qf (-A) w = -Cells.qf A w := by
  unfold Cells.qf
  rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]

private lemma group_spec (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) {N len : ℕ}
    {d p : Fin len → ℕ} {Hyy : ∀ k, BallMat .complex (d k) (d k)}
    {Fy : ∀ k, BallMat .complex (d k) N} {ii : ∀ k, Fin (p k) → Fin N} {F F' : BallMat .complex N N}
    (out : (F', false) ∈ group M S dispatch smw keepLow Hyy Fy ii F) (hd : ∀ k, d k ≤ 2 ^ 20)
    {H : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hHyy : ∀ k i j, j ≤ i → (Hyy k i j).Encloses (H k i j)) {G : ∀ k, Matrix (Fin (d k)) (Fin N) ℂ}
    (hG : ∀ k, EnclosesMat (Fy k) (G k)) (hG0 : ∀ k a c, c ∉ Set.range (ii k) → G k a c = 0) :
    ∃ Δ : Matrix (Fin N) (Fin N) ℂ, Δ.IsHermitian ∧ (∀ i j, j ≤ i → Adds (F i j) (F' i j) (-Δ i j)) ∧
      (∀ k, (H k).PosDef) ∧ ∀ (w : Fin N → ℂ) (y : ∀ k, Fin (d k) → ℂ),
        0 ≤ Cells.qf Δ w + ∑ k, (Cells.qf (H k) (y k) + 2 * (star (y k) ⬝ᵥ (G k *ᵥ w)).re) := by
  unfold group at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨outs, houts, e, he, -, ⟨failed, epos, elt⟩, ⟨U, f₂⟩, hU, heq⟩ := out
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, hf⟩ := heq
  obtain ⟨n1, n2⟩ := Bool.or_eq_false_iff.1 hf.symm
  subst n1
  have nofault : ∀ k, (outs k).fault = false := fun k => by
    have := of_decide_eq_false n2
    simpa using fun h => this ⟨k, h⟩
  -- the largest entry
  have c20 : (lit M (2 ^ (-20 : ℤ))).IsFin ∧ (lit M (2 ^ (-20 : ℤ))).val = 2 ^ (-20 : ℤ) := by
    have f : IsFloat64 ((2 : ℝ) ^ (-20 : ℤ)) := RoundingBallsAux.isFloat64_zpow (-20) (by norm_num) (by norm_num)
    obtain ⟨p, q⟩ := lit_val M (x := (2 : ℝ) ^ (-20 : ℤ)) f.2
    exact ⟨p, q.trans (rn_of_isFloat64 M f)⟩
  have efin : e.IsFin ∧ e.val < 2 ^ (-20 : ℤ) := by
    obtain ⟨cf, cv⟩ := c20
    revert epos elt cf cv
    generalize lit M (2 ^ (-20 : ℤ)) = c
    intro epos elt cf cv
    rcases c with ⟨cv', hc⟩ | _ | _ | _
    · rcases e with ⟨ev, hev⟩ | _ | _ | _
      · exact ⟨trivial, lt_of_lt_of_eq elt cv⟩
      · exact elt.elim
      · exact epos.elim
      · exact epos.elim
    all_goals exact cf.elim
  obtain ⟨ef, elt'⟩ := efin
  have e1 : e.val < 1 := elt'.trans (by norm_num)
  have each_le : ∀ k, (outs k).excess.le e := fun k => by
    rcases he.2 with h | h
    · rw [h] at ef; exact ef.elim
    · exact h k
  have spec := fun k => mode_spec M S fits dispatch smw (houts k) (nofault k) (hH k) (hHyy k) (hd k) (hG k) (each_le k) ef e1
  set f := factorOf e with hf'
  set Lx : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ := fun k => exactMat (BallBackend.data (outs k).L) with hLx
  set Z : Matrix (Fin (∑ k, d k)) (Fin N) ℂ :=
    fun r c => (Lx (finSigmaFinEquiv.symm r).1 * G (finSigmaFinEquiv.symm r).1) (finSigmaFinEquiv.symm r).2 c with hZ
  have enc : EnclosesMat (n := N) (fun r c =>
      if h : ∃ t, ii (finSigmaFinEquiv.symm r).1 t = c then
        (outs (finSigmaFinEquiv.symm r).1).rows (finSigmaFinEquiv.symm r).2 h.choose
      else BallOf.point (k := .complex) (float64Zero, float64Zero)) Z := by
    intro r c
    simp only [hZ]
    generalize finSigmaFinEquiv.symm r = s
    obtain ⟨k, a⟩ := s
    dsimp only
    split_ifs with h
    · have t := (spec k).1 a h.choose
      have v : (Lx k * (G k).submatrix id (ii k)) a h.choose = (Lx k * G k) a c := by
        conv_rhs => rw [← h.choose_spec]
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact cast (congrArg _ v) t
    · have z : (Lx k * G k) a c = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun b _ => by rw [hG0 k b c (fun ⟨t, ht⟩ => h ⟨t, ht⟩), mul_zero]
      rw [z]
      have zv : NumOf.val (k := .complex) (float64Zero, float64Zero) = 0 := by
        simp [NumOf.val, ComplexF.val, float64Zero, Float64Val.val, Complex.ext_iff]
      have p := BallOf.point_encloses (k := .complex) (float64Zero, float64Zero)
      rwa [zv] at p
  have gram : Zᴴ * Z = ∑ k, (Lx k * G k)ᴴ * (Lx k * G k) := by
    ext i j
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have zz : ∀ c, Z (finSigmaFinEquiv ⟨k, a⟩) c = (Lx k * G k) a c := fun c =>
      congrArg (fun s : Σ k, Fin (d k) => (Lx s.1 * G s.1) s.2 c) (finSigmaFinEquiv.symm_apply_apply ⟨k, a⟩)
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, zz, zz]
  refine ⟨(f : ℂ) • (Zᴴ * Z), ?_, fun i j hji => ?_, fun k => (spec k).2.1, fun w y => ?_⟩
  · have h := Matrix.isHermitian_conjTranspose_mul_self Z
    exact Matrix.IsHermitian.smul h (by rw [isSelfAdjoint_iff]; simp)
  · have s := panels_spec M S fits dispatch smw keepLow (by norm_num) hU enc i j hji
    have q : ((-(1 / (1 - ratOf e)) : ℚ) : ℂ) = -(f : ℂ) := by
      rw [← Complex.ofReal_ratCast, hf', factorOf, ← ratOf_val e]
      push_cast
      ring
    have v : ((-(1 / (1 - ratOf e)) : ℚ) : ℂ) * (Zᴴ * Z) i j = -((f : ℂ) • (Zᴴ * Z)) i j := by
      rw [q, Matrix.smul_apply, smul_eq_mul, neg_mul]
    rw [v] at s
    exact s
  · rw [qf_real_smul, gram, qf_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [qf_gram, ← Matrix.mulVec_mulVec]
    have b := (spec k).2.2 (G k *ᵥ w)
    have c := (Common.quadratic_completion (d k) (H k) (G k *ᵥ w) (spec k).2.1).1 (-(y k))
    have e1 : star (-(y k)) ⬝ᵥ (G k *ᵥ w) = -(star (y k) ⬝ᵥ (G k *ᵥ w)) := by rw [star_neg, neg_dotProduct]
    have e2 : star (-(y k)) ⬝ᵥ (H k *ᵥ -(y k)) = star (y k) ⬝ᵥ (H k *ᵥ y k) := by
      rw [star_neg, Matrix.mulVec_neg, neg_dotProduct_neg]
    rw [e1, e2, Complex.neg_re] at c
    change _ ≤ f * _ at b
    unfold Cells.qf
    change 0 ≤ f * ∑ a, ‖(Lx k *ᵥ (G k *ᵥ w)) a‖ ^ 2 + _
    change (star (G k *ᵥ w) ⬝ᵥ (H k)⁻¹ *ᵥ (G k *ᵥ w)).re ≤ f * ∑ a, ‖(Lx k *ᵥ (G k *ᵥ w)) a‖ ^ 2 at b
    linarith

/-- The consecutive pieces of length `b` of `0, …, J-1`. -/
private lemma sum_pieces (f : ℕ → ℝ) (J b G : ℕ) :
    ∑ g ∈ Finset.range G, ∑ k ∈ Finset.range (min b (J - g * b)), f (g * b + k) =
      ∑ j ∈ Finset.range (min (G * b) J), f j := by
  induction G with
  | zero => simp
  | succ G ih =>
    have e : min ((G + 1) * b) J = min (G * b) J + min b (J - G * b) := by
      rw [Nat.add_mul, one_mul]; omega
    rw [Finset.sum_range_succ, ih, e, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    congr 1
    omega

/-- Lines 135-200: all groups of at most `batch` modes, then `form_below_ball` (line 197) with `n_add = 1` and weights
about which nothing is assumed (line 198). The second result is the mark of the fault word. -/
noncomputable def reduce (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) (Lb : ArithLibsV5) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ) {N : ℕ}
    (J batch : ℕ) {d p : ℕ → ℕ} (Hyy : ∀ j, BallMat .complex (d j) (d j)) (Fy : ∀ j, BallMat .complex (d j) N)
    (ii : ∀ j, Fin (p j) → Fin N) (F : BallMat .complex N N) : Prog (PairMat .complex N N × Bool) := do
  let s ← (List.range ((J + batch - 1) / batch)).foldlM (fun s g => do
    let t ← group M S dispatch smw keepLow (len := min batch (J - g * batch)) (fun k => Hyy (g * batch + k.val))
      (fun k => Fy (g * batch + k.val)) (fun k => ii (g * batch + k.val)) s.1
    pure (t.1, s.2 || t.2)) (F, false)
  let v ← Prog.any (α := ℕ → Float64Val) fun _ => True
  let P ← arith.front.form_below_ball M Lb clampNaN frexpExp s.1 1 (some (0, v))
  pure (P.1, s.2)

private lemma reduce_spec (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) (Lb : ArithLibsV5)
    (clampNaN : Float64Val) (frexpExp : ℝ → ℤ) {N : ℕ}
    {J batch : ℕ} (hb : 0 < batch) {d p : ℕ → ℕ} {Hyy : ∀ j, BallMat .complex (d j) (d j)}
    {Fy : ∀ j, BallMat .complex (d j) N} {ii : ∀ j, Fin (p j) → Fin N} {F : BallMat .complex N N}
    {P : PairMat .complex N N}
    (out : (P, false) ∈ reduce M S dispatch smw keepLow Lb clampNaN frexpExp J batch Hyy Fy ii F)
    (hd : ∀ j < J, d j ≤ 2 ^ 20) {H : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ} (hH : ∀ j < J, (H j).IsHermitian)
    (hHyy : ∀ j < J, ∀ a b, b ≤ a → (Hyy j a b).Encloses (H j a b)) {G : ∀ j, Matrix (Fin (d j)) (Fin N) ℂ}
    (hG : ∀ j < J, EnclosesMat (Fy j) (G j)) (hG0 : ∀ j < J, ∀ a c, c ∉ Set.range (ii j) → G j a c = 0)
    {F0 : Matrix (Fin N) (Fin N) ℂ} (hF0 : F0.IsHermitian) (hF : ∀ i j, j ≤ i → (F i j).Encloses (F0 i j)) :
    ∃ (F' : BallMat .complex N N) (X : Matrix (Fin N) (Fin N) ℂ) (v : ℕ → Float64Val) (w0 : Float64Val),
      (P, w0) ∈ arith.front.form_below_ball M Lb clampNaN frexpExp F' 1 (some (0, v)) ∧ X.IsHermitian ∧
      (∀ i j, j ≤ i → (F' i j).Encloses (X i j)) ∧ (∀ j < J, (H j).PosDef) ∧
      ∀ (w : Fin N → ℂ) (y : ∀ j, Fin (d j) → ℂ), Cells.qf X w ≤ Cells.qf F0 w +
        ∑ j ∈ Finset.range J, (Cells.qf (H j) (y j) + 2 * (star (y j) ⬝ᵥ (G j *ᵥ w)).re) := by
  unfold reduce at out
  simp only [Prog.mem_bind, Prog.mem_pure] at out
  obtain ⟨s, hs, v, -, ⟨P', w0⟩, hP, heq⟩ := out
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, hsf⟩ := heq
  set Gn := (J + batch - 1) / batch with hGn
  have inJ : ∀ g k, k < min batch (J - g * batch) → g * batch + k < J := fun g k h => by omega
  have key := Prog.foldlM_inv (σ := BallMat .complex N N × Bool) (α := ℕ)
    (I := fun l s => s.2 = false → ∃ Δ : Matrix (Fin N) (Fin N) ℂ, Δ.IsHermitian ∧
      (∀ i j, j ≤ i → Adds (F i j) (s.1 i j) (-Δ i j)) ∧
      (∀ g ∈ l, ∀ k < min batch (J - g * batch), ∀ h : g * batch + k < J, (H (g * batch + k)).PosDef) ∧
      ∀ (w : Fin N → ℂ) (y : ∀ j, Fin (d j) → ℂ), 0 ≤ Cells.qf Δ w +
        (l.map fun g => ∑ k ∈ Finset.range (min batch (J - g * batch)),
          (Cells.qf (H (g * batch + k)) (y (g * batch + k)) +
            2 * (star (y (g * batch + k)) ⬝ᵥ (G (g * batch + k) *ᵥ w)).re)).sum)
    (List.range Gn) (F, false) s (fun l₁ g l₂ t t' split inv step nofault => ?_)
    (fun _ => ⟨0, Matrix.isHermitian_zero, fun i j _ => by
      rw [Matrix.zero_apply, neg_zero]; exact Adds.refl _, fun g h => (List.not_mem_nil h).elim, fun w y => by
      simp [Cells.qf_zero]⟩) hs
  swap
  · simp only [Prog.mem_bind, Prog.mem_pure] at step
    obtain ⟨⟨U, f1⟩, hU, rfl⟩ := step
    obtain ⟨n0, n1⟩ := Bool.or_eq_false_iff.1 nofault
    subst n1
    obtain ⟨Δ, Δh, Δa, Δpd, Δq⟩ := inv n0
    obtain ⟨D, Dh, Da, Dpd, Dq⟩ := group_spec M S fits dispatch smw keepLow hU (fun k => hd _ (inJ g k.val k.isLt))
      (fun k => hH _ (inJ g k.val k.isLt)) (fun k => hHyy _ (inJ g k.val k.isLt))
      (fun k => hG _ (inJ g k.val k.isLt)) (fun k => hG0 _ (inJ g k.val k.isLt))
    refine ⟨Δ + D, Δh.add Dh, fun i j hji => ?_, fun g' hg' k hk h => ?_, fun w y => ?_⟩
    · have a := (Δa i j hji).trans (Da i j hji)
      rwa [← neg_add] at a
    · rcases List.mem_append.1 hg' with h' | h'
      · exact Δpd g' h' k hk h
      · obtain rfl := List.mem_singleton.1 h'
        exact Dpd ⟨k, hk⟩
    · have a := Δq w y
      have b := Dq w (fun k => y (g * batch + k.val))
      have c := Fin.sum_univ_eq_sum_range (fun k => Cells.qf (H (g * batch + k)) (y (g * batch + k)) +
        2 * (star (y (g * batch + k)) ⬝ᵥ (G (g * batch + k) *ᵥ w)).re) (min batch (J - g * batch))
      rw [c] at b
      rw [qf_add, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      linarith
  obtain ⟨Δ, Δh, Δa, Δpd, Δq⟩ := key hsf.symm
  have cover : J ≤ Gn * batch := by
    have h1 := Nat.div_add_mod (J + batch - 1) batch
    have h2 := Nat.mod_lt (J + batch - 1) hb
    rw [Nat.mul_comm, ← hGn] at h1
    omega
  refine ⟨s.1, F0 + -Δ, v, w0, hP, hF0.add Δh.neg, fun i j hji => ?_, fun j hj => ?_, fun w y => ?_⟩
  · exact (Δa i j hji).1 _ (hF i j hji)
  · have hg : j / batch < Gn := by
      have h1 := Nat.div_add_mod j batch
      have h2 := Nat.mod_lt j hb
      rw [Nat.lt_iff_add_one_le, hGn, Nat.le_div_iff_mul_le hb, Nat.add_mul, one_mul]
      have h3 := Nat.div_mul_le_self j batch
      omega
    have e : j / batch * batch + j % batch = j := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j batch
    have h2 := Nat.mod_lt j hb
    have p := Δpd (j / batch) (List.mem_range.2 hg) (j % batch) (by omega) (by omega)
    rwa [e] at p
  · have a := Δq w y
    have l : ∀ f : ℕ → ℝ, ((List.range Gn).map f).sum = ∑ g ∈ Finset.range Gn, f g := fun f => by
      induction Gn with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    rw [l, sum_pieces (fun j => Cells.qf (H j) (y j) + 2 * (star (y j) ⬝ᵥ (G j *ᵥ w)).re) J batch Gn,
      min_eq_right cover] at a
    rw [qf_add, qf_neg]
    linarith

/-! ### The row multipliers (lines 205-248) -/

/-- A pair used as a ball with radius 0 (lines 210, 223, 230). -/
def pairBall (p : PairOf .complex) : ComplexBall := ⟨p.hi.1, p.lo.1, p.hi.2, p.lo.2, float64Zero⟩

/-- The exact negative of a pair, as a ball with radius 0. -/
def negBall (p : PairOf .complex) : ComplexBall := ⟨p.hi.1.neg, p.lo.1.neg, p.hi.2.neg, p.lo.2.neg, float64Zero⟩

/-- The entry above the diagonal of line 210: minus the adjoint of the entry below. -/
def negAdjBall (p : PairOf .complex) : ComplexBall := ⟨p.hi.1.neg, p.lo.1.neg, p.hi.2, p.lo.2, float64Zero⟩

/-- Line 210: `D`, minus the lower triangle of the block of the multipliers and its adjoint. -/
noncomputable def multiplierBlock {nx nu : ℕ} (P : PairMat .complex (nx + nu) (nx + nu)) : BallMat .complex nu nu :=
  fun i j =>
    if j < i then negBall (P (Fin.natAdd nx i) (Fin.natAdd nx j))
    else if i < j then negAdjBall (P (Fin.natAdd nx j) (Fin.natAdd nx i))
    else negBall (P (Fin.natAdd nx i) (Fin.natAdd nx i))

/-- Lines 205-248, for `N > n_x`: `P` is the pair of step 3, the first `nx` indices are those of `z`. The proposal for
`L` is arbitrary. Lines 237-248 are `form_below_ball` with `n_add = 2` (`2^-103 · 2 = 2^-102`) on the block of `W`, with
weights about which nothing is assumed (line 240). The second result is the mark of the fault word. -/
noncomputable def multipliers (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) (Lb : ArithLibsV5) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ)
    {nx nu : ℕ} (P : PairMat .complex (nx + nu) (nx + nu)) : Prog (PairMat .complex nx nx × Bool) := do
  let L ← Prog.any (α := Arr .complex nu nu) fun _ => True
  let Q ← BallBackend.mm M S dispatch smw (k₁ := .complex) (k₂ := .complex) (multiplierBlock P)
    (BallBackend.adjoint (BallBackend.data L))
  let A ← BallBackend.mm M S dispatch smw (k₁ := .complex) (k₂ := .complex) (BallBackend.data L) Q.1
  let E ← BallBackend.evaluate M true (k₁ := .complex) (k₂ := .real) A.1 (BallBackend.data (eye nu))
  let r ← _line_sums_bound M E
  Prog.require ((M.mul_rn r (SUM_UP M)).lt (lit M (1 / 10 ^ 6)))
  let panel ← Prog.each fun k : Fin ((nx + 4095) / 4096) =>
    BallBackend.mm M S dispatch smw (k₁ := .complex) (k₂ := .complex) (BallBackend.data L)
      (fun i (c : Fin (min 4096 (nx - k.val * 4096))) =>
      pairBall (P (Fin.natAdd nx i) (Fin.castAdd nu ⟨k.val * 4096 + c.val, by have := c.isLt; omega⟩)))
  let LB : BallMat .complex nu nx := fun i c =>
    (panel ⟨c.val / 4096, by have := c.isLt; omega⟩).1 i ⟨c.val % 4096, by have := c.isLt; dsimp only; omega⟩
  let W ← panels M S dispatch smw keepLow 3072 LB (Nat.le_add_right nx nu) (1 - ratOf (M.mul_rn r (SUM_UP M)))
    (fun i j => pairBall (P i j))
  let v ← Prog.any (α := ℕ → Float64Val) fun _ => True
  let R ← arith.front.form_below_ball M Lb clampNaN frexpExp (k := .complex)
    (fun i j => W.1 (Fin.castAdd nu i) (Fin.castAdd nu j)) 2 (some (0, v))
  pure (R.1, Q.2 || A.2 || decide (∃ k, (panel k).2 = true) || W.2)

/-- Off the diagonal `form_below_ball` hands on the words, and its diagonal has imaginary words 0. -/
private lemma off_of_result (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {n : ℕ} (ball : BallMat .complex n n) (n_add : ℕ) (weights : Option (ℕ × (ℕ → Float64Val)))
    (res : PairMat .complex n n × Float64Val)
    (hres : res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights) :
    (∀ i j, i ≠ j → res.1 i j = PairOf.ofBall (ball i j)) ∧
      (∀ i, (res.1 i i).hi.2 = float64Zero ∧ (res.1 i i).lo.2 = float64Zero) ∧
      ∀ i, (res.1 i i).hi.1.IsFin → (res.1 i i).lo.1.IsFin → |(res.1 i i).lo.1.val| ≤ u * |(res.1 i i).hi.1.val| := by
  obtain ⟨-, hr1⟩ := arith.front.mem_form_below_ball M Lb frexpExp hFrexp hL11 ball n_add weights res hres
  set h0 := Rnd2bDefs.zeroDiagImag true (arith.front.hiWords ball) with hh0
  set l0 := Rnd2bDefs.zeroDiagImag true (arith.front.loWords ball) with hl0
  set rb := (arith.front.fbbOld M Lb ball n_add weights).2 with hrbdef
  set out := (arith.front.fbbOld M Lb ball n_add weights).1 with hout
  have eout : out = Rnd2bDefs.diagAddMat M Lb (fun i => i < n) rb Rnd2bDefs.minusOne ⟨h0, l0⟩ := rfl
  have ohi : ∀ i j c, out.hi i j c = if i = j ∧ c = 0 ∧ i < n then
      (Rnd2aDefs.diagAdd M Lb (h0 i j c, l0 i j c) (rb i) Rnd2bDefs.minusOne).1 else h0 i j c :=
    fun _ _ _ => by
      rw [eout]
      unfold Rnd2bDefs.diagAddMat
      dsimp only
      split_ifs <;> rfl
  have olo : ∀ i j c, out.lo i j c = if i = j ∧ c = 0 ∧ i < n then
      (Rnd2aDefs.diagAdd M Lb (h0 i j c, l0 i j c) (rb i) Rnd2bDefs.minusOne).2 else l0 i j c :=
    fun _ _ _ => by
      rw [eout]
      unfold Rnd2bDefs.diagAddMat
      dsimp only
      split_ifs <;> rfl
  have rent : ∀ i j : Fin n, res.1 i j =
      ⟨arith.front.num .complex (out.hi i j), arith.front.num .complex (out.lo i j)⟩ :=
    fun i j => by rw [hr1]; rfl
  have hiw : ∀ (i j : Fin n) c, arith.front.hiWords ball i j c = arith.front.part (ball i j).hi c := fun i j c => by
    unfold arith.front.hiWords; rw [arith.front.words_apply]
  have low : ∀ (i j : Fin n) c, arith.front.loWords ball i j c = arith.front.part (ball i j).lo c := fun i j c => by
    unfold arith.front.loWords; rw [arith.front.words_apply]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
  · have hv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have w : ∀ c, out.hi i j c = arith.front.hiWords ball i j c ∧ out.lo i j c = arith.front.loWords ball i j c := by
      intro c
      have hc : ¬ ((i : ℕ) = j ∧ c = 0 ∧ (i : ℕ) < n) := fun h => hv h.1
      have z : ¬ (true = true ∧ (i : ℕ) = j ∧ c = 1) := fun h => hv h.2.1
      rw [ohi, olo, if_neg hc, if_neg hc]
      exact ⟨by rw [hh0]; exact if_neg z, by rw [hl0]; exact if_neg z⟩
    have e1 : out.hi i j = arith.front.part (ball i j).hi := funext fun c => by rw [(w c).1, hiw]
    have e2 : out.lo i j = arith.front.part (ball i j).lo := funext fun c => by rw [(w c).2, low]
    rw [rent, e1, e2, arith.front.num_part, arith.front.num_part]
    rfl
  · have hc : ¬ ((i : ℕ) = i ∧ (1 : ℕ) = 0 ∧ (i : ℕ) < n) := by omega
    have z : (true = true ∧ (i : ℕ) = i ∧ (1 : ℕ) = 1) := ⟨rfl, rfl, rfl⟩
    have a : out.hi i i 1 = float64Zero := by rw [ohi, if_neg hc, hh0]; exact if_pos z
    have b : out.lo i i 1 = float64Zero := by rw [olo, if_neg hc, hl0]; exact if_pos z
    rw [rent]
    exact ⟨a, b⟩
  · have hc : ((i : ℕ) = i ∧ (0 : ℕ) = 0 ∧ (i : ℕ) < n) := ⟨rfl, rfl, i.isLt⟩
    rw [rent]
    change (out.hi i i 0).IsFin → (out.lo i i 0).IsFin → |(out.lo i i 0).val| ≤ u * |(out.hi i i 0).val|
    rw [ohi, olo, if_pos hc, if_pos hc]
    exact fun h1 h2 => arith.front.low_rel M _ _ h1 h2

/-- The pair of `form_below_ball` with `n_add ≠ 0` has finite words off the diagonal, below it. -/
private lemma off_fin (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {n : ℕ} (hn : n + 256 < 2 ^ 32) (ball : BallMat .complex n n) (n_add : ℕ) (hadd : n_add ≠ 0)
    (weights : Option (ℕ × (ℕ → Float64Val))) (res : PairMat .complex n n × Float64Val)
    (hres : res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights) (i j : Fin n) (hji : j < i) :
    (res.1 i j).IsFin := by
  obtain ⟨-, a, b, c⟩ := fin_of_result M Lb frexpExp hFrexp hL11 hn ball n_add hadd weights res hres i j hji.le
  rw [(off_of_result M Lb frexpExp hFrexp hL11 ball n_add weights res hres).1 i j hji.ne']
  exact ⟨⟨a, (c hji).1⟩, ⟨b, (c hji).2⟩⟩

/-- `add_rd` of two numbers whose sum is at most `2^973` in size stays there. -/
private lemma add_rd_mid {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb) {a b : Float64Val}
    (h : (Lb.add_rd a b).IsFin) (hs : |a.val + b.val| ≤ (2 : ℝ) ^ (973 : ℤ)) :
    |(Lb.add_rd a b).val| ≤ (2 : ℝ) ^ (973 : ℤ) := by
  have hab := NSOrbit.LapRnd121Asm.add_rd_fin hO h
  obtain ⟨av, ha, rfl⟩ := NSOrbit.LapRnd119Main.isFin_fin hab.1
  obtain ⟨bv, hb, rfl⟩ := NSOrbit.LapRnd119Main.isFin_fin hab.2
  have e : Lb.add_rd (.finite av ha) (.finite bv hb) =
      (M.add_ru (Float64Val.finite av ha).neg (Float64Val.finite bv hb).neg).neg := by
    rw [hO.out1_card.2.1]; rfl
  rw [e] at h ⊢
  rw [NSOrbit.LapRnd121Asm.neg_isFin] at h
  rw [M.add_ru_eq] at h ⊢
  have h973 : IsFloat64 ((2 : ℝ) ^ (973 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow 973 (by norm_num) (by norm_num)
  have h' : (roundRUVal M.ru M.ru_mem (-av + -bv)).IsFin := h
  change |(roundRUVal M.ru M.ru_mem (-av + -bv)).neg.val| ≤ _
  have hs' : |-av + -bv| ≤ (2 : ℝ) ^ (973 : ℤ) := by
    have e2 : -av + -bv = -(av + bv) := by ring
    rw [e2, abs_neg]; exact hs
  have hru1 : M.ru (-av + -bv) ≤ (2 : ℝ) ^ (973 : ℤ) :=
    M.ru_least _ _ h973.1 (le_of_abs_le hs')
  have hru2 : -(2 : ℝ) ^ (973 : ℤ) ≤ M.ru (-av + -bv) :=
    le_trans (neg_le_of_abs_le hs') (M.ru_ge _)
  have hsm : |M.ru (-av + -bv)| ≤ (2 : ℝ) ^ (973 : ℤ) := abs_le.mpr ⟨hru2, hru1⟩
  have hc : |M.ru (-av + -bv)| ≤ omegaMax := by
    refine le_trans hsm (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (973 : ℤ) ≤ 1023 by norm_num)) ?_)
    have h := (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2
    rwa [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)] at h
  unfold roundRUVal
  rw [dif_pos hc]
  change |-(M.ru (-av + -bv))| ≤ _
  rw [abs_neg]; exact hsm

/-- `diag_add_kernel` on one pair (line 479 of `arith/front.py` calls it): a finite high word of the result comes with a
finite low word, if the old low word is at most `2 u Ω`. -/
private lemma diagAdd_low_fin {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb) (p : Float64Val × Float64Val)
    (v : Float64Val) (h1 : (NSOrbit.Rnd2aDefs.diagAdd M Lb p v NSOrbit.Rnd2bDefs.minusOne).1.IsFin)
    (low : p.2.IsFin → |p.2.val| ≤ 2 * (u * omegaMax)) :
    (NSOrbit.Rnd2aDefs.diagAdd M Lb p v NSOrbit.Rnd2bDefs.minusOne).2.IsFin := by
  set x := M.mul_rn NSOrbit.Rnd2bDefs.minusOne v with hx
  set se := sumExact M p.1 x with hse
  set t := Lb.add_rd p.2 se.2 with ht
  have e : NSOrbit.Rnd2aDefs.diagAdd M Lb p v NSOrbit.Rnd2bDefs.minusOne = sumExact M se.1 t := rfl
  rw [e] at h1 ⊢
  have a1 := NSOrbit.LapRnd147Aux1.add_fin M se.1 t h1
  have rd := NSOrbit.LapRnd121Asm.add_rd_fin hO a1.2.1
  have back := NSOrbit.LapRnd121Asm.sumExact_back M (a := p.1) (b := x) rd.2
  have s2 : |se.2.val| ≤ u * omegaMax := NSOrbit.LapRnd119Main.sumExact_low M p.1 x back.1 rd.2
  have om : u * omegaMax ≤ (2 : ℝ) ^ (971 : ℤ) := by
    have h : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := by
      unfold omegaMax
      exact sub_le_self _ (zpow_nonneg (by norm_num) _)
    refine le_trans (mul_le_mul_of_nonneg_left h u_nonneg) (le_of_eq ?_)
    unfold u
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have four : (2 : ℝ) ^ (973 : ℤ) = 4 * (2 : ℝ) ^ (971 : ℤ) := by
    rw [show (973 : ℤ) = 2 + 971 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have bound : |p.2.val + se.2.val| ≤ (2 : ℝ) ^ (973 : ℤ) := by
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_nonneg (by norm_num) _
    have h2 := low rd.1
    refine le_trans (abs_add_le _ _) ((add_le_add (h2.trans (mul_le_mul_of_nonneg_left om zero_le_two))
      (s2.trans om)).trans ?_)
    rw [four]
    generalize (2 : ℝ) ^ (971 : ℤ) = q at h0 ⊢
    linarith
  have small := add_rd_mid hO a1.2.1 bound
  refine arith.front.eliminate_front.sumExact_fin M a1.1 a1.2.1 h1 (lt_of_le_of_lt small ?_)
  exact lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num) (show (973 : ℤ) < 1023 by norm_num))
    (two_zpow_le_omegaMax le_rfl)

/-- The real low word of a ball that encloses a number, if radius and real words are finite. -/
private lemma re_low {a : ComplexBall} {z : ℂ} (h : EnclosesC a z) (hr : a.rad.IsFin) (hh : a.hi.IsFin)
    (hl : a.lo.IsFin) : |a.lo.val| ≤ 2 * (u * omegaMax) := by
  obtain ⟨h1, l1, h2, l2, rad⟩ := a
  obtain ⟨r, hr', rfl⟩ := exists_finite_of_isFin hr
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin hh
  obtain ⟨l, hl', rfl⟩ := exists_finite_of_isFin hl
  obtain ⟨-, -, -, p1, -⟩ := h
  have s : |l| ≤ 2 * u * |v| := NSOrbit.Rnd39Aux1.wideSizeCond_lo_le_two_u p1
  change |l| ≤ 2 * (u * omegaMax)
  rw [← mul_assoc]
  exact s.trans (mul_le_mul_of_nonneg_left hv.2 (mul_nonneg zero_le_two u_nonneg))

/-- A finite high word on the diagonal of a result of `form_below_ball` with `n_add ≠ 0` comes with a finite low word, if
the ball at that place encloses a number. -/
private lemma diag_lo_fin (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {n : ℕ} (hn : n + 256 < 2 ^ 32) (ball : BallMat .complex n n) (n_add : ℕ) (hadd : n_add ≠ 0)
    (weights : Option (ℕ × (ℕ → Float64Val))) (res : PairMat .complex n n × Float64Val)
    (hres : res ∈ form_below_ball M Lb .nan frexpExp ball n_add weights) (i : Fin n) {z : ℂ}
    (enc : (ball i i).Encloses z) (hf : (res.1 i i).hi.1.IsFin) : (res.1 i i).lo.1.IsFin := by
  obtain ⟨rad, hh, hl, -⟩ := fin_of_result M Lb frexpExp hFrexp hL11 hn ball n_add hadd weights res hres i i le_rfl
  obtain ⟨-, hr1⟩ := arith.front.mem_form_below_ball M Lb frexpExp hFrexp hL11 ball n_add weights res hres
  set h0 := Rnd2bDefs.zeroDiagImag true (arith.front.hiWords ball) with hh0
  set l0 := Rnd2bDefs.zeroDiagImag true (arith.front.loWords ball) with hl0
  set rb := (arith.front.fbbOld M Lb ball n_add weights).2 with hrbdef
  set out := (arith.front.fbbOld M Lb ball n_add weights).1 with hout
  have eout : out = Rnd2bDefs.diagAddMat M Lb (fun i => i < n) rb Rnd2bDefs.minusOne ⟨h0, l0⟩ := rfl
  have hc : ((i : ℕ) = i ∧ (0 : ℕ) = 0 ∧ (i : ℕ) < n) := ⟨rfl, rfl, i.isLt⟩
  have ohi : out.hi i i 0 = (Rnd2aDefs.diagAdd M Lb (h0 i i 0, l0 i i 0) (rb i) Rnd2bDefs.minusOne).1 := by
    rw [eout]
    unfold Rnd2bDefs.diagAddMat
    dsimp only
    rw [if_pos hc]
  have olo : out.lo i i 0 = (Rnd2aDefs.diagAdd M Lb (h0 i i 0, l0 i i 0) (rb i) Rnd2bDefs.minusOne).2 := by
    rw [eout]
    unfold Rnd2bDefs.diagAddMat
    dsimp only
    rw [if_pos hc]
  have rent : res.1 i i = ⟨arith.front.num .complex (out.hi i i), arith.front.num .complex (out.lo i i)⟩ := by
    rw [hr1]; rfl
  have low : l0 i i 0 = (ComplexBall.lo (ball i i)) := by
    have z : ¬ (true = true ∧ (i : ℕ) = i ∧ (0 : ℕ) = 1) := by omega
    have e : l0 i i 0 = arith.front.loWords ball i i 0 := by rw [hl0]; exact if_neg z
    rw [e]
    unfold arith.front.loWords
    rw [arith.front.words_apply]
    rfl
  rw [rent] at hf ⊢
  change (out.hi i i 0).IsFin at hf
  change (out.lo i i 0).IsFin
  rw [ohi] at hf
  rw [olo]
  refine diagAdd_low_fin hO _ _ hf fun _ => ?_
  change |(l0 i i 0).val| ≤ 2 * (u * omegaMax)
  rw [low]
  exact re_low enc rad hh hl

/-- Zero words, or words with `|l| ≤ 2u|h|`, give a ball with radius 0 that encloses its value in the weaker sense. -/
private lemma low_ball {a : ComplexBall} {z : ℂ} (rad : a.rad = float64Zero) (lf : a.lo.IsFin) (lf' : a.ilo.IsFin)
    (s : |a.lo.val| ≤ 2 * u * |a.hi.val|) (s' : |a.ilo.val| ≤ 2 * u * |a.ihi.val|)
    (hz : z = arith.kernels.balls.mid a) : EnclosesLow a z := by
  refine ⟨by rw [rad]; exact nonNegOrInf_zero, fun _ _ _ => ⟨lf, lf', s, s', ?_⟩⟩
  rw [hz, sub_self, norm_zero, rad]
  simp [float64Zero, Float64Val.val]

private lemma pairBall_low {p : PairOf .complex} (f : p.IsFin) (low : p.Low (2 * u)) :
    EnclosesLow (pairBall p) p.val := by
  have a := low.1 f.1.1
  have b := low.2 f.1.2
  refine low_ball rfl a.1 b.1 a.2 b.2 ?_
  apply Complex.ext <;> simp [PairOf.val, NumOf.val, ComplexF.val, pairBall, arith.kernels.balls.mid]

private lemma negBall_low {p : PairOf .complex} (f : p.IsFin) (low : p.Low (2 * u)) :
    EnclosesLow (negBall p) (-p.val) := by
  have a := low.1 f.1.1
  have b := low.2 f.1.2
  refine low_ball rfl (arith.front.neg_fin a.1) (arith.front.neg_fin b.1)
    (by simpa only [negBall, arith.front.neg_val, abs_neg] using a.2)
    (by simpa only [negBall, arith.front.neg_val, abs_neg] using b.2) ?_
  apply Complex.ext <;>
    simp [PairOf.val, NumOf.val, ComplexF.val, negBall, arith.kernels.balls.mid, arith.front.neg_val] <;> ring

private lemma negAdjBall_low {p : PairOf .complex} (f : p.IsFin) (low : p.Low (2 * u)) :
    EnclosesLow (negAdjBall p) (-(star p.val)) := by
  have a := low.1 f.1.1
  have b := low.2 f.1.2
  refine low_ball rfl (arith.front.neg_fin a.1) b.1
    (by simpa only [negAdjBall, arith.front.neg_val, abs_neg] using a.2) b.2 ?_
  apply Complex.ext <;>
    simp [PairOf.val, NumOf.val, ComplexF.val, negAdjBall, arith.kernels.balls.mid, arith.front.neg_val] <;> ring

/-- A pair with real diagonal entry and `|l| ≤ u|h|`, as a ball with radius 0, encloses it in the full sense. -/
private lemma pairBall_full {p : PairOf .complex} (f : p.IsFin) (low : |p.lo.1.val| ≤ u * |p.hi.1.val|)
    (hi0 : p.hi.2 = float64Zero) (lo0 : p.lo.2 = float64Zero) : EnclosesC (pairBall p) ((p.val.re : ℝ) : ℂ) := by
  have e : Exact (pairBall p) := by
    refine ⟨rfl, fun _ => ⟨f.2.1, low⟩, fun _ => ⟨f.2.2, ?_⟩⟩
    change |p.lo.2.val| ≤ u * |p.hi.2.val|
    simp [hi0, lo0, float64Zero, Float64Val.val]
  have v : exactOf (pairBall p) = ((p.val.re : ℝ) : ℂ) := by
    have h1 : p.hi.1.IsFin := f.1.1
    have h2 : p.hi.2.IsFin := f.1.2
    apply Complex.ext
    · simp [exactOf, part, pairBall, h1, PairOf.val, NumOf.val, ComplexF.val]
    · simp only [exactOf, part, pairBall, if_pos h2, Complex.ofReal_im]
      refine Eq.trans (if_pos h2) ?_
      simp [hi0, lo0, float64Zero, Float64Val.val]
  rw [← v]
  exact e.encloses

/-- The form of a Hermitian matrix on two pieces of a vector. -/
private lemma qf_append {nx nu : ℕ} (A : Matrix (Fin (nx + nu)) (Fin (nx + nu)) ℂ) (hA : A.IsHermitian)
    (z : Fin nx → ℂ) (w : Fin nu → ℂ) :
    Cells.qf A (Fin.append z w) =
      Cells.qf (A.submatrix (Fin.castAdd nu) (Fin.castAdd nu)) z +
        2 * (star w ⬝ᵥ (A.submatrix (Fin.natAdd nx) (Fin.castAdd nu) *ᵥ z)).re -
        (star w ⬝ᵥ ((-(A.submatrix (Fin.natAdd nx) (Fin.natAdd nx))) *ᵥ w)).re := by
  have cross : star z ⬝ᵥ (A.submatrix (Fin.castAdd nu) (Fin.natAdd nx) *ᵥ w) =
      star (star w ⬝ᵥ (A.submatrix (Fin.natAdd nx) (Fin.castAdd nu) *ᵥ z)) := by
    rw [Matrix.star_dotProduct]
    congr 1
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_submatrix, hA.eq]
  have split : star (Fin.append z w) ⬝ᵥ (A *ᵥ Fin.append z w) =
      (star z ⬝ᵥ (A.submatrix (Fin.castAdd nu) (Fin.castAdd nu) *ᵥ z) +
        star z ⬝ᵥ (A.submatrix (Fin.castAdd nu) (Fin.natAdd nx) *ᵥ w)) +
      (star w ⬝ᵥ (A.submatrix (Fin.natAdd nx) (Fin.castAdd nu) *ᵥ z) +
        star w ⬝ᵥ (A.submatrix (Fin.natAdd nx) (Fin.natAdd nx) *ᵥ w)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_add, Pi.star_apply, Fin.append_left, Fin.append_right,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    abel
  unfold Cells.qf
  rw [split, cross, Matrix.neg_mulVec, dotProduct_neg]
  simp only [Complex.add_re, Complex.neg_re, Complex.star_def, Complex.conj_re]
  ring

/-- A finite diagonal of the result shows that the diagonal of `P` has finite words at the places of `z`. -/
private lemma multipliers_diag (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    (keepLow : Bool) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {nx nu : ℕ} (hn : nx + nu + 256 < 2 ^ 32) {P : PairMat .complex (nx + nu) (nx + nu)}
    {R : PairMat .complex nx nx} (out : (R, false) ∈ multipliers M S dispatch smw keepLow Lb .nan frexpExp P)
    (i : Fin nx) :
    (P (Fin.castAdd nu i) (Fin.castAdd nu i)).hi.1.IsFin ∧ (P (Fin.castAdd nu i) (Fin.castAdd nu i)).lo.1.IsFin := by
  unfold multipliers at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨L, -, ⟨Q, f₁⟩, -, ⟨A, f₂⟩, -, E, -, r, -, -, -, panel, hpanel, ⟨W, f₃⟩, hW, v, -, ⟨R', w0⟩, hR, heq⟩ := out
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, hf⟩ := heq
  obtain ⟨n123, n4⟩ := Bool.or_eq_false_iff.1 hf.symm
  subst n4
  have nx' : nx + 256 < 2 ^ 32 := by omega
  obtain ⟨-, wh, wl, -⟩ := fin_of_result M Lb frexpExp hFrexp hL11 nx' _ 2 (by norm_num) _ _ hR i i le_rfl
  have kept := panels_kept M S dispatch smw keepLow hW (Fin.castAdd nu i) (Fin.castAdd nu i)
  rcases kept with e | e
  · change (ComplexBall.hi (W (Fin.castAdd nu i) (Fin.castAdd nu i))).IsFin at wh
    change (ComplexBall.lo (W (Fin.castAdd nu i) (Fin.castAdd nu i))).IsFin at wl
    rw [e] at wh wl
    exact ⟨wh, wl⟩
  · exact e wh

/-- A stored matrix as a ball matrix encloses its exact matrix. -/
private lemma data_encloses {n : ℕ} (L : Arr .complex n n) :
    EnclosesMat (BallBackend.data L) (exactMat (BallBackend.data L)) := by
  intro i j
  have e := (BallBackend.data.contract L).1 i j
  have ex : Exact (BallBackend.data L i j) := by
    rw [e]
    refine ⟨rfl, fun _ => ⟨trivial, ?_⟩, fun _ => ⟨trivial, ?_⟩⟩
    · change |float64Zero.val| ≤ _
      simp only [float64Zero, Float64Val.val, abs_zero]
      exact mul_nonneg u_nonneg (abs_nonneg _)
    · change |float64Zero.val| ≤ _
      simp only [float64Zero, Float64Val.val, abs_zero]
      exact mul_nonneg u_nonneg (abs_nonneg _)
  exact ex.encloses

/-- Line 216: a passed test `excess < 10⁻⁶` means a finite number below 1. -/
private lemma test_216 (M : ArithModel) {x : Float64Val} (test : x.lt (lit M (1 / 10 ^ 6))) (xnn : NonNegOrInf x) :
    x.IsFin ∧ x.val < 1 := by
  have c6 : (lit M (1 / 10 ^ 6)).IsFin ∧ (lit M (1 / 10 ^ 6)).val ≤ 1 := by
    have f1 : IsFloat64 (1 : ℝ) := by
      simpa using RoundingBallsAux.isFloat64_zpow 0 (by norm_num) (by norm_num)
    have b : |(1 : ℝ) / 10 ^ 6| ≤ omegaMax := by
      have one' : (1 : ℝ) ≤ omegaMax := by
        have := f1.2
        rwa [abs_one] at this
      rw [abs_of_nonneg (by norm_num)]
      exact le_trans (by norm_num) one'
    obtain ⟨p, q⟩ := lit_val M b
    refine ⟨p, q.le.trans ?_⟩
    have m := rn_mono M (show (1 : ℝ) / 10 ^ 6 ≤ 1 by norm_num)
    rwa [rn_of_isFloat64 M f1] at m
  obtain ⟨cf, cv⟩ := c6
  revert test xnn cf cv
  generalize lit M (1 / 10 ^ 6) = c
  intro test xnn cf cv
  rcases c with ⟨cv', hc⟩ | _ | _ | _
  · rcases x with ⟨yv, hy⟩ | _ | _ | _
    · exact ⟨trivial, lt_of_lt_of_le (show yv < cv' from test) cv⟩
    · exact test.elim
    · exact absurd rfl xnn.1
    · exact test.elim
  all_goals exact cf.elim

/-- A ball with radius 0 encloses its midpoint in the weaker sense, if its low words are small where its high words are
finite. -/
private lemma low_mid {a : ComplexBall} (rad : a.rad = float64Zero)
    (h : a.hi.IsFin → a.ihi.IsFin → a.lo.IsFin ∧ a.ilo.IsFin ∧ |a.lo.val| ≤ 2 * u * |a.hi.val| ∧
      |a.ilo.val| ≤ 2 * u * |a.ihi.val|) : EnclosesLow a (arith.kernels.balls.mid a) := by
  refine ⟨by rw [rad]; exact nonNegOrInf_zero, fun _ h1 h2 => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h h1 h2
  refine ⟨a1, a2, a3, a4, ?_⟩
  rw [sub_self, norm_zero, rad]
  simp [float64Zero, Float64Val.val]

/-- The test of line 216 passes only if the diagonal of `P` at the multipliers has finite high words: the finite radii of
`E` go back through the two products to `D`. -/
private lemma multipliers_hi (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) (Lb : ArithLibsV5)
    (frexpExp : ℝ → ℤ) {nx nu : ℕ} (hu : nu ≤ 2 ^ 20)
    {P : PairMat .complex (nx + nu) (nx + nu)} (offP : ∀ i j, j < i → (P i j).IsFin ∧ (P i j).Low (2 * u))
    (Pim : ∀ i, (P i i).hi.2 = float64Zero ∧ (P i i).lo.2 = float64Zero)
    (Pd : ∀ i : Fin nu, (P (Fin.natAdd nx i) (Fin.natAdd nx i)).hi.1.IsFin →
      (P (Fin.natAdd nx i) (Fin.natAdd nx i)).lo.1.IsFin ∧
      |(P (Fin.natAdd nx i) (Fin.natAdd nx i)).lo.1.val| ≤ u * |(P (Fin.natAdd nx i) (Fin.natAdd nx i)).hi.1.val|)
    {R : PairMat .complex nx nx} (out : (R, false) ∈ multipliers M S dispatch smw keepLow Lb .nan frexpExp P)
    (i : Fin nu) : (P (Fin.natAdd nx i) (Fin.natAdd nx i)).hi.1.IsFin := by
  unfold multipliers at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨L, -, ⟨Q, f₁⟩, hQ, ⟨A, f₂⟩, hA, E, hE, r, hr, -, test, panel, -, ⟨W, f₃⟩, -, v, -, ⟨R', w0⟩, -,
    heq⟩ := out
  simp only [Prod.mk.injEq] at heq
  obtain ⟨-, hf⟩ := heq
  obtain ⟨n123, -⟩ := Bool.or_eq_false_iff.1 hf.symm
  obtain ⟨n12, -⟩ := Bool.or_eq_false_iff.1 n123
  obtain ⟨n1, n2⟩ := Bool.or_eq_false_iff.1 n12
  have key : ∀ (a b : BallOf .complex) (z : ℂ), a = b → EnclosesLow b z → EnclosesLow a z := fun a b z e h => e ▸ h
  have ex : ∀ a b : Fin nu, ∃ z, EnclosesLow (multiplierBlock P a b) z := by
    intro a b
    by_cases h1 : b < a
    · have e : multiplierBlock P a b = negBall (P (Fin.natAdd nx a) (Fin.natAdd nx b)) := by
        unfold multiplierBlock
        exact if_pos h1
      have h : Fin.natAdd nx b < Fin.natAdd nx a := (Fin.natAdd_lt_natAdd_iff nx).2 h1
      exact ⟨_, key _ _ _ e (negBall_low (offP _ _ h).1 (offP _ _ h).2)⟩
    by_cases h2 : a < b
    · have e : multiplierBlock P a b = negAdjBall (P (Fin.natAdd nx b) (Fin.natAdd nx a)) := by
        unfold multiplierBlock
        exact (if_neg h1).trans (if_pos h2)
      have h : Fin.natAdd nx a < Fin.natAdd nx b := (Fin.natAdd_lt_natAdd_iff nx).2 h2
      exact ⟨_, key _ _ _ e (negAdjBall_low (offP _ _ h).1 (offP _ _ h).2)⟩
    · have e : multiplierBlock P a b = negBall (P (Fin.natAdd nx a) (Fin.natAdd nx a)) := by
        unfold multiplierBlock
        exact (if_neg h1).trans (if_neg h2)
      refine ⟨_, key _ _ _ e (low_mid rfl fun f _ => ?_)⟩
      have f' : (P (Fin.natAdd nx a) (Fin.natAdd nx a)).hi.1.IsFin := by
        revert f
        change (P (Fin.natAdd nx a) (Fin.natAdd nx a)).hi.1.neg.IsFin → _
        cases (P (Fin.natAdd nx a) (Fin.natAdd nx a)).hi.1 <;> exact id
      obtain ⟨lf, small⟩ := Pd a f'
      obtain ⟨i1, i2⟩ := Pim (Fin.natAdd nx a)
      refine ⟨arith.front.neg_fin lf, ?_, ?_, ?_⟩
      · change (P (Fin.natAdd nx a) (Fin.natAdd nx a)).lo.2.neg.IsFin
        rw [i2]
        exact arith.front.neg_fin (show (float64Zero : Float64Val).IsFin from trivial)
      · change |(P (Fin.natAdd nx a) (Fin.natAdd nx a)).lo.1.neg.val| ≤
          2 * u * |(P (Fin.natAdd nx a) (Fin.natAdd nx a)).hi.1.neg.val|
        rw [arith.front.neg_val, arith.front.neg_val, abs_neg, abs_neg]
        exact small.trans (mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (abs_nonneg _))
      · change |(P (Fin.natAdd nx a) (Fin.natAdd nx a)).lo.2.neg.val| ≤
          2 * u * |(P (Fin.natAdd nx a) (Fin.natAdd nx a)).hi.2.neg.val|
        rw [arith.front.neg_val, arith.front.neg_val, i1, i2]
        simp [float64Zero, Float64Val.val]
  obtain ⟨D, Dlow⟩ : ∃ D : Matrix (Fin nu) (Fin nu) ℂ, ∀ a b, EnclosesLow (multiplierBlock P a b) (D a b) :=
    ⟨fun a b => (ex a b).choose, fun a b => (ex a b).choose_spec⟩
  set Lx := exactMat (BallBackend.data L) with hLx
  have eL : EnclosesMat (BallBackend.data L) Lx := data_encloses L
  have eLl : ∀ i j, EnclosesLow (BallBackend.data L i j) (Lx i j) := fun i j => enclosesLow_of_encloses (eL i j)
  have few : nu ≤ 2000000 := le_trans hu (by norm_num)
  have lowL : arith.MatrixCallsLow.LowEnclosesMat (k := .complex) (BallBackend.data L) Lx :=
    fun i j => ⟨eLl i j, fun e => by cases e⟩
  have qq := BallBackend.mm.contract_low M S fits dispatch smw _ _ hQ n1 (fun _ => few) (X := D) (Y := Lxᴴ)
    (fun i j => ⟨Dlow i j, fun e => by cases e⟩)
    (fun i j => arith.MatrixCallsLow.LowEncloses.of_encloses ((BallBackend.adjoint.contract _).1 _ eL i j))
  have aa := BallBackend.mm.contract_low M S fits dispatch smw _ _ hA n2 (fun _ => few) (X := Lx) (Y := D * Lxᴴ)
    lowL (fun i j => arith.MatrixCallsLow.LowEncloses.of_encloses (qq.1 i j))
  have one : EnclosesMat (BallBackend.data (eye nu)) (1 : Matrix (Fin nu) (Fin nu) ℂ) :=
    eye_exact nu ▸ (BallBackend.data.contract (eye nu)).2.1
  obtain ⟨evE, finE⟩ := BallBackend.evaluate.contract M true hE
  have eE := evE _ _ aa.1 one
  rw [if_pos rfl] at eE
  have xnn : NonNegOrInf (M.mul_rn r (SUM_UP M)) :=
    Common.nonNegOrInf_mul_rn M (_line_sums_bound.contract M eE hu hr).1
      (nonNegOrInf_of_fin (SUM_UP_spec M).1 (by rw [(SUM_UP_spec M).2]; positivity))
  have rf : r.IsFin := (mul_rn_isFin_args M (test_216 M test xnn).1).1
  have Efin := ((_line_sums_bound.contract M eE hu hr).2 rf).1
  have Arad : ∀ a b, (A a b).rad.IsFin := fun a b => (finE a b (Efin a b).2).1
  have Qrad : ∀ a b, (Q a b).rad.IsFin := fun a b => ((aa.2 a b (Arad a b)).2.2.2 a).2
  have Dfin := fun a b => (qq.2 a b (Qrad a b)).2.2.1
  have e : multiplierBlock P i i = negBall (P (Fin.natAdd nx i) (Fin.natAdd nx i)) := by
    unfold multiplierBlock
    exact (if_neg (lt_irrefl i)).trans (if_neg (lt_irrefl i))
  have f : (multiplierBlock P i i).hi.IsFin := (Dfin i i i).1
  have g : ∀ a b : BallOf .complex, a = b → a.hi.IsFin → b.hi.IsFin := fun a b e h => e ▸ h
  have f' := (g _ _ e f).1
  revert f'
  change (P (Fin.natAdd nx i) (Fin.natAdd nx i)).hi.1.neg.IsFin → _
  cases (P (Fin.natAdd nx i) (Fin.natAdd nx i)).hi.1 <;> exact id

/-- **Lines 205-248.** For the pair `P` of step 3, with finite lower triangle, small low words and real diagonal: if the
diagonal of the result is finite, then the result is finite below the diagonal too, and for every `z` there is a `u` with
`z* R z ≤ (z, u)* P (z, u)`. -/
private lemma multipliers_spec (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) (Lb : ArithLibsV5)
    (hO : OutsideFactsV5 M Lb) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {nx nu : ℕ} (hn : nx + nu + 256 < 2 ^ 32) (hu : nu ≤ 2 ^ 20) {P : PairMat .complex (nx + nu) (nx + nu)}
    (Pfin : P.LowerFin) (Plow : ∀ i j, j < i → (P i j).Low (2 * u))
    (Pdiag : ∀ i, (P i i).hi.2 = float64Zero ∧ (P i i).lo.2 = float64Zero ∧ |(P i i).lo.1.val| ≤ u * |(P i i).hi.1.val|)
    {R : PairMat .complex nx nx} (out : (R, false) ∈ multipliers M S dispatch smw keepLow Lb .nan frexpExp P)
    (Rdiag : ∀ i, (R i i).IsFin) :
    R.LowerFin ∧ ∀ z : Fin nx → ℂ, ∃ w : Fin nu → ℂ, Cells.qf R.herm z ≤ Cells.qf P.herm (Fin.append z w) := by
  unfold multipliers at out
  simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_require, Prog.mem_pure] at out
  obtain ⟨L, -, ⟨Q, f₁⟩, hQ, ⟨A, f₂⟩, hA, E, hE, r, hr, -, test, panel, hpanel, ⟨W, f₃⟩, hW, v, -, ⟨R', w0⟩, hR,
    heq⟩ := out
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, hf⟩ := heq
  obtain ⟨n123, n4⟩ := Bool.or_eq_false_iff.1 hf.symm
  obtain ⟨n12, n3⟩ := Bool.or_eq_false_iff.1 n123
  obtain ⟨n1, n2⟩ := Bool.or_eq_false_iff.1 n12
  subst n1 n2 n4
  have nof : ∀ k, (panel k).2 = false := fun k => by
    have := of_decide_eq_false n3
    simpa using fun h => this ⟨k, h⟩
  have nx' : nx + 256 < 2 ^ 32 := by omega
  -- the finite words of the result
  have Rfin : R.LowerFin := fun i j hji => by
    rcases eq_or_lt_of_le hji with e | hlt
    · subst e; exact Rdiag j
    · exact off_fin M Lb frexpExp hFrexp hL11 nx' _ 2 (by norm_num) _ _ hR i j hlt
  refine ⟨Rfin, fun z => ?_⟩
  -- the matrices
  set Pex := P.herm with hPex
  have Ph : Pex.IsHermitian := P.herm_isHermitian
  have below : ∀ i j, j < i → Pex i j = (P i j).val := fun i j h => by
    simp only [hPex, PairMat.herm, Cells.herm, if_pos h]; rfl
  have diag : ∀ i, Pex i i = (((P i i).val.re : ℝ) : ℂ) := fun i => by
    simp only [hPex, PairMat.herm, Cells.herm, lt_irrefl, if_false]; rfl
  have diag' : ∀ i, (P i i).val = Pex i i := fun i => by
    rw [diag]
    obtain ⟨a, b, -⟩ := Pdiag i
    apply Complex.ext
    · simp
    · simp [PairOf.val, NumOf.val, ComplexF.val, a, b, float64Zero, Float64Val.val]
  have Plow' : ∀ i, (P i i).Low (2 * u) := fun i => by
    obtain ⟨a, b, c⟩ := Pdiag i
    refine ⟨fun h => ⟨(Pfin i i le_rfl).2.1, c.trans ?_⟩, fun _ => ⟨(Pfin i i le_rfl).2.2, ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [u_nonneg]) (abs_nonneg _)
    · simp [a, b, float64Zero, Float64Val.val]
  set D := -(Pex.submatrix (Fin.natAdd nx) (Fin.natAdd nx)) with hDdef
  have Dh : D.IsHermitian := (Ph.submatrix _).neg
  have Dlow : ∀ i j, EnclosesLow (multiplierBlock P i j) (D i j) := by
    intro i j
    have key : ∀ (a b : BallOf .complex) (z : ℂ), a = b → EnclosesLow b z → EnclosesLow a z :=
      fun a b z e h => e ▸ h
    rw [hDdef, Matrix.neg_apply, Matrix.submatrix_apply]
    by_cases h1 : j < i
    · have e : multiplierBlock P i j = negBall (P (Fin.natAdd nx i) (Fin.natAdd nx j)) := by
        unfold multiplierBlock
        exact if_pos h1
      have h : Fin.natAdd nx j < Fin.natAdd nx i := (Fin.natAdd_lt_natAdd_iff nx).2 h1
      refine key _ _ _ e ?_
      rw [below _ _ h]
      exact negBall_low (Pfin _ _ h.le) (Plow _ _ h)
    by_cases h2 : i < j
    · have e : multiplierBlock P i j = negAdjBall (P (Fin.natAdd nx j) (Fin.natAdd nx i)) := by
        unfold multiplierBlock
        exact (if_neg h1).trans (if_pos h2)
      have h : Fin.natAdd nx i < Fin.natAdd nx j := (Fin.natAdd_lt_natAdd_iff nx).2 h2
      have e' : Pex (Fin.natAdd nx i) (Fin.natAdd nx j) = star (P (Fin.natAdd nx j) (Fin.natAdd nx i)).val := by
        rw [← below _ _ h, Ph.apply]
      refine key _ _ _ e ?_
      rw [e']
      exact negAdjBall_low (Pfin _ _ h.le) (Plow _ _ h)
    · have e : multiplierBlock P i j = negBall (P (Fin.natAdd nx i) (Fin.natAdd nx i)) := by
        unfold multiplierBlock
        exact (if_neg h1).trans (if_neg h2)
      obtain rfl : i = j := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      refine key _ _ _ e ?_
      rw [← diag']
      exact negBall_low (Pfin _ _ le_rfl) (Plow' _)
  set Lx := exactMat (BallBackend.data L) with hLx
  have eL : EnclosesMat (BallBackend.data L) Lx := data_encloses L
  have eLl : ∀ i j, EnclosesLow (BallBackend.data L i j) (Lx i j) := fun i j => enclosesLow_of_encloses (eL i j)
  have few : nu ≤ 2000000 := le_trans hu (by norm_num)
  have lowL : arith.MatrixCallsLow.LowEnclosesMat (k := .complex) (BallBackend.data L) Lx :=
    fun i j => ⟨eLl i j, fun e => by cases e⟩
  have qq := BallBackend.mm.contract_low M S fits dispatch smw _ _ hQ rfl (fun _ => few) (X := D) (Y := Lxᴴ)
    (fun i j => ⟨Dlow i j, fun e => by cases e⟩)
    (fun i j => arith.MatrixCallsLow.LowEncloses.of_encloses ((BallBackend.adjoint.contract _).1 _ eL i j))
  have aa := (BallBackend.mm.contract_low M S fits dispatch smw _ _ hA rfl (fun _ => few) (X := Lx) (Y := D * Lxᴴ)
    lowL (fun i j => arith.MatrixCallsLow.LowEncloses.of_encloses (qq.1 i j))).1
  have one : EnclosesMat (BallBackend.data (eye nu)) (1 : Matrix (Fin nu) (Fin nu) ℂ) :=
    eye_exact nu ▸ (BallBackend.data.contract (eye nu)).2.1
  have eE := (BallBackend.evaluate.contract M true hE).1 _ _ aa one
  rw [if_pos rfl, ← Matrix.mul_assoc] at eE
  -- the test of line 216
  set x := M.mul_rn r (SUM_UP M) with hx
  have xnn : NonNegOrInf x := Common.nonNegOrInf_mul_rn M (_line_sums_bound.contract M eE hu hr).1
    (nonNegOrInf_of_fin (SUM_UP_spec M).1 (by rw [(SUM_UP_spec M).2]; positivity))
  have xfin := test_216 M test xnn
  obtain ⟨xf, x1⟩ := xfin
  obtain ⟨sums, x0⟩ := sums_le M eE hu hr xf
  rw [← hx] at sums x0
  obtain ⟨pd, bound⟩ := sandwich D Lx x.val Dh sums x0 x1
  -- `LB`
  set Puz := Pex.submatrix (Fin.natAdd nx) (Fin.castAdd nu) with hPuz
  set Z := Lx * Puz with hZ
  have eLB : EnclosesMat (n := nx) (fun i c =>
      (panel ⟨c.val / 4096, by have := c.isLt; omega⟩).1 i ⟨c.val % 4096, by have := c.isLt; dsimp only; omega⟩) Z := by
    intro i c
    set k : Fin ((nx + 4095) / 4096) := ⟨c.val / 4096, by have := c.isLt; omega⟩ with hk
    have h := hpanel k
    have chunk : ∀ a (t : Fin (min 4096 (nx - k.val * 4096))),
        EnclosesLow (pairBall (P (Fin.natAdd nx a) (Fin.castAdd nu ⟨k.val * 4096 + t.val, by
          have := t.isLt; omega⟩))) (Puz a ⟨k.val * 4096 + t.val, by have := t.isLt; omega⟩) := by
      intro a t
      have lt : Fin.castAdd nu (⟨k.val * 4096 + t.val, by have := t.isLt; omega⟩ : Fin nx) < Fin.natAdd nx a := by
        rw [Fin.lt_def]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        have := t.isLt
        omega
      rw [hPuz, Matrix.submatrix_apply, below _ _ lt]
      exact pairBall_low (Pfin _ _ lt.le) (Plow _ _ lt)
    have o := (BallBackend.mm.contract_low M S fits dispatch smw _ _ h (nof k)
      (fun _ => le_trans (min_le_left _ _) (by norm_num)) (X := Lx)
      (Y := fun a t => Puz a ⟨k.val * 4096 + t.val, by have := t.isLt; omega⟩) lowL
      (fun a t => ⟨chunk a t, fun e => by cases e⟩)).1
      i ⟨c.val % 4096, by have := c.isLt; simp only [hk]; omega⟩
    have v : (Lx * Matrix.of (fun a (t : Fin (min 4096 (nx - k.val * 4096))) =>
        Puz a ⟨k.val * 4096 + t.val, by have := t.isLt; omega⟩)) i
          ⟨c.val % 4096, by have := c.isLt; simp only [hk]; omega⟩ = Z i c := by
      rw [hZ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e : (⟨k.val * 4096 + c.val % 4096, by have := c.isLt; simp only [hk]; omega⟩ : Fin nx) = c :=
        Fin.ext (by simp only [hk]; omega)
      simp only [Matrix.of_apply, e]
    exact cast (congrArg _ v) o
  -- the block `W`
  set f : ℝ := 1 - x.val with hfdef
  set Y := Pex.submatrix (Fin.castAdd nu) (Fin.castAdd nu) + (f : ℂ) • (Zᴴ * Z) with hY
  have Yh : Y.IsHermitian := by
    refine (Ph.submatrix _).add (Matrix.IsHermitian.smul (Matrix.isHermitian_conjTranspose_mul_self Z) ?_)
    rw [isSelfAdjoint_iff]; simp
  have places : ∀ i j : Fin nx, j ≤ i → Adds (pairBall (P (Fin.castAdd nu i) (Fin.castAdd nu j)))
      (W (Fin.castAdd nu i) (Fin.castAdd nu j)) ((f : ℂ) * (Zᴴ * Z) i j) := fun i j hji => by
    have q : ((1 - ratOf x : ℚ) : ℂ) = (f : ℂ) := by
      rw [← Complex.ofReal_ratCast, hfdef, ← ratOf_val x]
      push_cast
      ring
    rw [← q]
    exact panels_spec M S fits dispatch smw keepLow (by norm_num) hW eLB i j hji
  have Ye : ∀ i j, Y i j = Pex (Fin.castAdd nu i) (Fin.castAdd nu j) + (f : ℂ) * (Zᴴ * Z) i j := fun i j => by
    rw [hY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply]
  have low := form_below_ball_weak M Lb hO frexpExp hFrexp hL11 nx' _ 2 _ _ hR Rfin Y Yh (fun i => by
    have full : EnclosesC (pairBall (P (Fin.castAdd nu i) (Fin.castAdd nu i)))
        (Pex (Fin.castAdd nu i) (Fin.castAdd nu i)) := by
      obtain ⟨a, b, c⟩ := Pdiag (Fin.castAdd nu i)
      rw [diag]
      exact pairBall_full (Pfin _ _ le_rfl) c a b
    have h := (places i i le_rfl).1 _ full
    rwa [← Ye] at h) (fun i j hji => by
    have h : Fin.castAdd nu j < Fin.castAdd nu i := by
      rw [Fin.lt_def]; simpa using hji
    have weak : EnclosesLow (pairBall (P (Fin.castAdd nu i) (Fin.castAdd nu j)))
        (Pex (Fin.castAdd nu i) (Fin.castAdd nu j)) := by
      rw [below _ _ h]
      exact pairBall_low (Pfin _ _ h.le) (Plow _ _ h)
    have h' := (places i j hji.le).2 _ weak
    rwa [← Ye] at h') z
  -- the multipliers
  set vv := Puz *ᵥ z with hvv
  obtain ⟨-, attained, -⟩ := Common.quadratic_completion nu D vv pd
  refine ⟨D⁻¹ *ᵥ vv, low.trans ?_⟩
  rw [qf_append Pex Ph, hY, qf_add, qf_real_smul, qf_gram, ← hPuz, ← hvv, ← hDdef]
  have value : Z *ᵥ z = Lx *ᵥ vv := by rw [hZ, hvv, Matrix.mulVec_mulVec]
  rw [value]
  have b := (bound vv).1
  have s0 : 0 ≤ ∑ i, ‖(Lx *ᵥ vv) i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have le : f * ∑ i, ‖(Lx *ᵥ vv) i‖ ^ 2 ≤ (∑ i, ‖(Lx *ᵥ vv) i‖ ^ 2) / (1 + x.val) := by
    rw [le_div_iff₀ (by linarith)]
    have sq : ∀ t : ℝ, (1 - t) * (1 + t) ≤ 1 := fun t =>
      le_of_eq_of_le (show (1 - t) * (1 + t) = 1 - t ^ 2 by ring) (sub_le_self _ (sq_nonneg t))
    have h1 : f * (1 + x.val) ≤ 1 := (congrArg (fun t => t * (1 + x.val)) hfdef).le.trans (sq x.val)
    have h2 := mul_le_mul_of_nonneg_right h1 s0
    linarith
  linarith

/-! ### `eliminate_y` as a whole -/

/-- **`eliminate_y` with ball arithmetic** (lines 125-252). `F`, `Hyy`, `Fy` are the ball matrices of the form, `ii j`
the columns of mode `j` (the touch list and the added columns), `J` the number of modes, `batch` the number of modes of
one group (line 157; any positive number here), `nx` = `n_x`, `nu` = `N - n_x`. A result exists only if the tests of
lines 187 and 216 pass and no fault is reported. The numbers for reports (lines 186, 201, 251) are not modelled. -/
noncomputable irreducible_def eliminate_y (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) (keepLow : Bool) (Lb : ArithLibsV5) (clampNaN : Float64Val)
    (frexpExp : ℝ → ℤ) {nx nu : ℕ} (J batch : ℕ) {d p : ℕ → ℕ} (Hyy : ∀ j, BallMat .complex (d j) (d j))
    (Fy : ∀ j, BallMat .complex (d j) (nx + nu)) (ii : ∀ j, Fin (p j) → Fin (nx + nu))
    (F : BallMat .complex (nx + nu) (nx + nu)) : Prog (PairMat .complex nx nx) := do
  let s ← reduce M S dispatch smw keepLow Lb clampNaN frexpExp J batch Hyy Fy ii F
  if nu = 0 then do
    Prog.require (s.2 = false)
    pure fun i j => s.1 (Fin.castAdd nu i) (Fin.castAdd nu j)
  else do
    let R ← multipliers M S dispatch smw keepLow Lb clampNaN frexpExp s.1
    Prog.require (s.2 = false ∧ R.2 = false)
    pure R.1

private lemma herm_restrict {nx nu : ℕ} (P : PairMat .complex (nx + nu) (nx + nu)) :
    (PairMat.herm (k := .complex) fun i j => P (Fin.castAdd nu i) (Fin.castAdd nu j)) =
      P.herm.submatrix (Fin.castAdd nu) (Fin.castAdd nu) := by
  ext i j
  have lt : ∀ a b : Fin nx, Fin.castAdd nu a < Fin.castAdd nu b ↔ a < b := fun a b => by
    rw [Fin.lt_def, Fin.lt_def]; simp
  simp only [PairMat.herm, Cells.herm, Matrix.submatrix_apply, lt, PairMat.exact]

/-- Used in the proof of `eliminate_y.contract`: `out` comes from the pair `P` of step 3 (line 197). `P` is a result of
lines 135-200, and `out` is its restriction to `z` if there are no multipliers, and a result of lines 205-248 from it
otherwise. -/
private def FromPair (M : ArithModel) (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) (keepLow : Bool)
    (Lb : ArithLibsV5) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ) {nx nu : ℕ}
    (J batch : ℕ) {d p : ℕ → ℕ} (Hyy : ∀ j, BallMat .complex (d j) (d j))
    (Fy : ∀ j, BallMat .complex (d j) (nx + nu)) (ii : ∀ j, Fin (p j) → Fin (nx + nu))
    (F : BallMat .complex (nx + nu) (nx + nu)) (P : PairMat .complex (nx + nu) (nx + nu))
    (out : PairMat .complex nx nx) : Prop :=
  (P, false) ∈ reduce M S dispatch smw keepLow Lb clampNaN frexpExp J batch Hyy Fy ii F ∧
    if nu = 0 then out = fun i j => P (Fin.castAdd nu i) (Fin.castAdd nu j)
    else (out, false) ∈ multipliers M S dispatch smw keepLow Lb clampNaN frexpExp P

/-- **`eliminate_y`** (`elimination.md`). `F0` and the `H j` are Hermitian, the lower triangles of `F` and `Hyy j`
enclose theirs, `Fy j` encloses `G j`, and `G j` is 0 outside of the columns `ii j`.

Then every `H j` is positive definite, the words of the result `out` below the diagonal are finite, and its diagonal is
real. If the diagonal of `out` is finite, then the lower triangle of `out` is finite, and for every `z` there is a `u`
such that `z* A z ≤ q(y, z, u)` for every `y`, where `A` is the matrix that `out` stands for. That is
`z* A z ≤ sup_u inf_y q`.

Nothing is assumed about the pair `P` of step 3 in between. Its low words on the diagonal are finite where its high words
are (`diag_lo_fin`), since the balls that go into `form_below_ball` there have finite words and small low words. So the
test of `_check_normalised` at line 214 is not needed for this.

Assumed besides: the facts on the number system and the library (`hO`; `hL6`: `max` and `clamp` hand on "not a
number"; `hFrexp`, `hL11`: `frexp`), the sizes `N + 256 < 2^32`, `N - n_x ≤ 2^20`, orders of the modes `≤ 2^20`
(memory), and `BackendFits S` for the backend object (the tables of moduli of `moduli_plan` fit,
`Audit/arith/residue_product.lean`). No stand-in is used. -/
theorem eliminate_y.contract (M : ArithModel) (S : arith.MatrixCallsLong.Backend)
    (fits : arith.MatrixCallsLong.BackendFits S) (dispatch : Bool) (smw : ℕ) (keepLow : Bool) (Lb : ArithLibsV5)
    (hO : OutsideFactsV5 M Lb) (clampNaN : Float64Val)
    (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ) (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v)
    (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {nx nu J batch : ℕ} (batch_pos : 0 < batch) (memory : nx + nu + 256 < 2 ^ 32) (memory_u : nu ≤ 2 ^ 20)
    {d p : ℕ → ℕ} (order : ∀ j < J, d j ≤ 2 ^ 20) {Hyy : ∀ j, BallMat .complex (d j) (d j)}
    {Fy : ∀ j, BallMat .complex (d j) (nx + nu)} {ii : ∀ j, Fin (p j) → Fin (nx + nu)}
    {F : BallMat .complex (nx + nu) (nx + nu)} {F0 : Matrix (Fin (nx + nu)) (Fin (nx + nu)) ℂ}
    (F0_hermitian : F0.IsHermitian) (F_encloses : ∀ i j, j ≤ i → (F i j).Encloses (F0 i j))
    {H : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ} (H_hermitian : ∀ j < J, (H j).IsHermitian)
    (Hyy_encloses : ∀ j < J, ∀ a b, b ≤ a → (Hyy j a b).Encloses (H j a b))
    {G : ∀ j, Matrix (Fin (d j)) (Fin (nx + nu)) ℂ} (Fy_encloses : ∀ j < J, EnclosesMat (Fy j) (G j))
    (G_zero : ∀ j < J, ∀ a c, c ∉ Set.range (ii j) → G j a c = 0) {out : PairMat .complex nx nx}
    (h : out ∈ eliminate_y M S dispatch smw keepLow Lb clampNaN frexpExp J batch Hyy Fy ii F) :
    (∀ j < J, (H j).PosDef) ∧ (∀ i j, j < i → (out i j).IsFin) ∧ (∀ i, (out i i).val.im = 0) ∧
    ((∀ i, (out i i).IsFin) → out.LowerFin ∧
      ∀ z : Fin nx → ℂ, ∃ w : Fin nu → ℂ, ∀ y : ∀ j, Fin (d j) → ℂ,
        Cells.qf out.herm z ≤ Cells.qf F0 (Fin.append z w) +
          ∑ j ∈ Finset.range J, (Cells.qf (H j) (y j) + 2 * (star (y j) ⬝ᵥ (G j *ᵥ Fin.append z w)).re)) := by
  subst hL6
  rw [eliminate_y_def] at h
  obtain ⟨⟨P₀, sf⟩, hs₀, h⟩ := Prog.mem_bind.1 h
  have fault : sf = false := by
    split_ifs at h
    · simp only [Prog.mem_bind, Prog.mem_require] at h
      obtain ⟨-, e, -⟩ := h
      exact e
    · simp only [Prog.mem_bind, Prog.mem_require] at h
      obtain ⟨R, -, w, e, -⟩ := h
      exact e.1
  subst fault
  have last : FromPair M S dispatch smw keepLow Lb .nan frexpExp J batch Hyy Fy ii F P₀ out := by
    refine ⟨hs₀, ?_⟩
    split_ifs at h ⊢
    · simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at h
      obtain ⟨-, -, e⟩ := h
      exact e
    · simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at h
      obtain ⟨⟨R, rf⟩, hR, -, ⟨-, e⟩, rfl⟩ := h
      change rf = false at e
      subst e
      exact hR
  have all : ∀ P, FromPair M S dispatch smw keepLow Lb .nan frexpExp J batch Hyy Fy ii F P out →
      (∀ j < J, (H j).PosDef) ∧ (∀ i j, j < i → (out i j).IsFin) ∧ (∀ i, (out i i).val.im = 0) ∧
      ((∀ i, (out i i).IsFin) → out.LowerFin ∧
        ∀ z : Fin nx → ℂ, ∃ w : Fin nu → ℂ, ∀ y : ∀ j, Fin (d j) → ℂ,
          Cells.qf out.herm z ≤ Cells.qf F0 (Fin.append z w) +
            ∑ j ∈ Finset.range J, (Cells.qf (H j) (y j) + 2 * (star (y j) ⬝ᵥ (G j *ᵥ Fin.append z w)).re)) := by
    rintro P ⟨hs, hstep⟩
    obtain ⟨F', X, v, w0, hP, Xh, Xenc, Hpd, Xq⟩ := reduce_spec M S fits dispatch smw keepLow Lb .nan frexpExp
      batch_pos hs order H_hermitian Hyy_encloses Fy_encloses G_zero F0_hermitian F_encloses
    -- the pair of step 3
    have offP : ∀ i j, j < i → (P i j).IsFin := fun i j hji =>
      off_fin M Lb frexpExp hFrexp hL11 memory F' 1 one_ne_zero _ _ hP i j hji
    have imP := (off_of_result M Lb frexpExp hFrexp hL11 F' 1 _ _ hP).2.1
    -- the words of the result below the diagonal, and its real diagonal
    have shape : (∀ i j, j < i → (out i j).IsFin) ∧ ∀ i, (out i i).val.im = 0 := by
      have real : ∀ q : PairOf .complex, q.hi.2 = float64Zero → q.lo.2 = float64Zero → q.val.im = 0 := fun q a b => by
        simp [PairOf.val, NumOf.val, ComplexF.val, a, b, float64Zero, Float64Val.val]
      have h' := hstep
      split_ifs at h' with hnu
      · subst h'
        refine ⟨fun i j hji => offP _ _ ?_, fun i => real _ (imP _).1 (imP _).2⟩
        rw [Fin.lt_def]
        simpa using hji
      · unfold multipliers at h'
        simp only [Prog.mem_bind, Prog.mem_each, Prog.mem_require, Prog.mem_pure] at h'
        obtain ⟨L, -, ⟨Q, f₁⟩, -, ⟨A, f₂⟩, -, E, -, r, -, -, -, panel, -, ⟨W, f₃⟩, -, v', -, ⟨R', w1⟩, hR2,
          heq⟩ := h'
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, -⟩ := heq
        have nx' : nx + 256 < 2 ^ 32 := by omega
        exact ⟨fun i j hji => off_fin M Lb frexpExp hFrexp hL11 nx' _ 2 (by norm_num) _ _ hR2 i j hji,
          fun i => real _ ((off_of_result M Lb frexpExp hFrexp hL11 _ 2 _ _ hR2).2.1 i).1
            ((off_of_result M Lb frexpExp hFrexp hL11 _ 2 _ _ hR2).2.1 i).2⟩
    refine ⟨Hpd, shape.1, shape.2, fun outfin => ?_⟩
    have Pu : ∀ i, (P i i).hi.1.IsFin → (P i i).lo.1.IsFin := fun i =>
      diag_lo_fin M Lb hO frexpExp hFrexp hL11 memory F' 1 one_ne_zero _ _ hP i (Xenc i i le_rfl)
    have step3 : (∀ i, (P i i).hi.1.IsFin ∧ (P i i).lo.1.IsFin) → P.LowerFin ∧
        (∀ i j, j < i → (P i j).Low (2 * u)) ∧
        (∀ i, (P i i).hi.2 = float64Zero ∧ (P i i).lo.2 = float64Zero ∧ |(P i i).lo.1.val| ≤ u * |(P i i).hi.1.val|) ∧
        ∀ x, Cells.qf P.herm x ≤ Cells.qf X x := by
      intro dfin
      have Pfin : P.LowerFin := fun i j hji => by
        rcases eq_or_lt_of_le hji with e | hlt
        · subst e
          have z : (float64Zero : Float64Val).IsFin := trivial
          exact ⟨⟨(dfin j).1, (imP j).1 ▸ z⟩, ⟨(dfin j).2, (imP j).2 ▸ z⟩⟩
        · exact offP i j hlt
      have c := arith.front.form_below_ball.contract M Lb hO .nan rfl frexpExp hFrexp hL11 memory F' 1 _ _ hP Pfin
      have c3 := c.2.2 X Xh Xenc
      refine ⟨Pfin, fun i j h => c3.2 i j h.le, fun i => ?_, c3.1⟩
      exact ⟨(imP i).1, (imP i).2, ((c.1 i).2.2.2.1 (dfin i).1).2⟩
    have total : ∀ (w : Fin (nx + nu) → ℂ) (y : ∀ j, Fin (d j) → ℂ), Cells.qf X w ≤ Cells.qf F0 w +
        ∑ j ∈ Finset.range J, (Cells.qf (H j) (y j) + 2 * (star (y j) ⬝ᵥ (G j *ᵥ w)).re) := Xq
    split_ifs at hstep with hnu
    · subst hstep
      obtain ⟨Pfin, -, -, le⟩ := step3 fun i => by
        have c : Fin.castAdd nu (⟨i.val, by have := i.isLt; omega⟩ : Fin nx) = i := Fin.ext rfl
        have f := outfin ⟨i.val, by have := i.isLt; omega⟩
        dsimp only at f
        rw [c] at f
        exact ⟨f.1.1, f.2.1⟩
      have lc : ∀ a b : Fin nx, b ≤ a → Fin.castAdd nu b ≤ Fin.castAdd nu a := fun a b h => by
        rw [Fin.le_def]; simpa using h
      refine ⟨fun i j hji => Pfin _ _ (lc i j hji), fun z => ?_⟩
      refine ⟨fun c => 0, fun y => ?_⟩
      have e : Cells.qf P.herm (Fin.append z fun _ : Fin nu => 0) =
          Cells.qf (P.herm.submatrix (Fin.castAdd nu) (Fin.castAdd nu)) z := by
        have z0 : (fun _ : Fin nu => (0 : ℂ)) = 0 := rfl
        rw [qf_append P.herm P.herm_isHermitian, z0, star_zero]
        simp
      rw [herm_restrict, ← e]
      exact (le _).trans (total _ y)
    · have hR := hstep
      obtain ⟨Pfin, Plow, Pdiag, le⟩ := step3 fun i => by
        refine Fin.addCases (motive := fun i => (P i i).hi.1.IsFin ∧ (P i i).lo.1.IsFin)
          (fun a => ?_) (fun b => ?_) i
        · exact multipliers_diag M S dispatch smw keepLow Lb frexpExp hFrexp hL11 memory hR a
        · have small := (off_of_result M Lb frexpExp hFrexp hL11 F' 1 _ _ hP).2.2
          have offs : ∀ i j, j < i → (P i j).IsFin ∧ (P i j).Low (2 * u) := fun i j hji => by
            refine ⟨offP i j hji, ?_⟩
            have e : P i j = PairOf.ofBall (F' i j) :=
              (off_of_result M Lb frexpExp hFrexp hL11 F' 1 _ _ hP).1 i j hji.ne'
            have rad := (fin_of_result M Lb frexpExp hFrexp hL11 memory F' 1 one_ne_zero _ _ hP i j hji.le).1
            have f := offP i j hji
            rw [e] at f ⊢
            have low := (Xenc i j hji.le).finite rad (show (ComplexBall.hi (F' i j)).IsFin from f.1.1)
              (show (ComplexBall.ihi (F' i j)).IsFin from f.1.2)
            exact ⟨fun _ => ⟨f.2.1, low.2.2.1⟩, fun _ => ⟨f.2.2, low.2.2.2.1⟩⟩
          have hi := multipliers_hi M S fits dispatch smw keepLow Lb frexpExp memory_u offs imP
            (fun a f => ⟨Pu _ f, small _ f (Pu _ f)⟩) hR b
          exact ⟨hi, Pu _ hi⟩
      obtain ⟨Rfin, sup⟩ := multipliers_spec M S fits dispatch smw keepLow Lb hO frexpExp hFrexp hL11 memory memory_u
        Pfin Plow Pdiag hR outfin
      refine ⟨Rfin, fun z => ?_⟩
      obtain ⟨w, hw⟩ := sup z
      exact ⟨w, fun y => hw.trans ((le _).trans (total _ y))⟩
  exact all P₀ last

/-- The assumptions and the tests can be met: order 0 and no mode. No product is called, so the result is the same for
every backend object. For modes of positive order no run is shown. -/
theorem eliminate_y.exists_result (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {batch : ℕ} (batch_pos : 0 < batch) {d p : ℕ → ℕ} (Hyy : ∀ j, BallMat .complex (d j) (d j))
    (Fy : ∀ j, BallMat .complex (d j) (0 + 0)) (ii : ∀ j, Fin (p j) → Fin (0 + 0))
    (F : BallMat .complex (0 + 0) (0 + 0)) :
    ∃ out, ∀ (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) (keepLow : Bool),
      out ∈ eliminate_y M S dispatch smw keepLow Lb .nan frexpExp (nx := 0) (nu := 0) 0 batch Hyy Fy ii F := by
  obtain ⟨P, hP⟩ := arith.front.form_below_ball.exists_result M Lb frexpExp hFrexp hL11 (k := .complex) F 1
    (some (0, fun _ => float64Zero)) (fun i hi => by omega)
  refine ⟨fun i j => P.1 (Fin.castAdd 0 i) (Fin.castAdd 0 j), fun S dispatch smw keepLow => ?_⟩
  have hs : (P.1, false) ∈ reduce M S dispatch smw keepLow Lb .nan frexpExp 0 batch Hyy Fy ii F := by
    unfold reduce
    have e : (0 + batch - 1) / batch = 0 := Nat.div_eq_of_lt (by omega)
    rw [e]
    exact ⟨(F, false), rfl, fun _ => float64Zero, trivial, P, hP, rfl⟩
  rw [eliminate_y_def]
  refine Prog.mem_bind.2 ⟨(P.1, false), hs, ?_⟩
  rw [if_pos rfl]
  exact ⟨(), rfl, rfl⟩

/-! ### Diagonal dominance -/

/-- `X - H` is paid by its diagonal if each diagonal entry is at least the weighted row sum of the sizes off it. -/
private lemma qf_le_of_dom (X H : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (hH : H.IsHermitian)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (R : Fin n → Fin n → ℝ) (hR0 : ∀ i j, 0 ≤ R i j) (Rs : ∀ i j, R i j = R j i)
    (hR : ∀ i j, i ≠ j → ‖X i j - H i j‖ ≤ R i j)
    (hdiag : ∀ i, w i * (∑ j, R i j / w j) - R i i ≤ (X i i).re - (H i i).re) (v : Fin n → ℂ) :
    Cells.qf H v ≤ Cells.qf X v := by
  classical
  set D := X - H with hD
  have expand : Cells.qf X v - Cells.qf H v = ∑ i, ∑ j, (star (v i) * D i j * v j).re := by
    have e : ∀ A : Matrix (Fin n) (Fin n) ℂ, Cells.qf A v = ∑ i, ∑ j, (star (v i) * A i j * v j).re := by
      intro A
      simp only [Cells.qf, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, mul_assoc]
    rw [e, e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hD, Matrix.sub_apply, mul_sub, sub_mul, Complex.sub_re]
  set T : Fin n → Fin n → ℝ := fun i j => R i j * (w i / w j) * ‖v i‖ ^ 2 with hT
  have low : ∀ i j, (if i = j then (D i i).re * ‖v i‖ ^ 2 + T i i else 0) - (T i j + T j i) / 2 ≤
      (star (v i) * D i j * v j).re := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      have him : (D i i).im = 0 := by
        have a := Complex.conj_eq_iff_im.1 (hX.apply i i)
        have b := Complex.conj_eq_iff_im.1 (hH.apply i i)
        rw [hD, Matrix.sub_apply, Complex.sub_im, a, b, sub_zero]
      have e : (star (v i) * D i i * v i).re = (D i i).re * ‖v i‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, him]
        ring
      rw [e]; linarith
    · rw [if_neg h, zero_sub, neg_le]
      have a : -(star (v i) * D i j * v j).re ≤ R i j * (‖v i‖ * ‖v j‖) := by
        have b : -(star (v i) * D i j * v j).re ≤ ‖star (v i) * D i j * v j‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        rw [norm_mul, norm_mul, norm_star] at b
        refine b.trans ?_
        have c : ‖D i j‖ ≤ R i j := hR i j h
        calc ‖v i‖ * ‖D i j‖ * ‖v j‖ = ‖D i j‖ * (‖v i‖ * ‖v j‖) := by ring
          _ ≤ R i j * (‖v i‖ * ‖v j‖) := mul_le_mul_of_nonneg_right c (by positivity)
      refine a.trans ?_
      have hi := hw i
      have hj := hw j
      have am : ‖v i‖ * ‖v j‖ ≤ (w i / w j * ‖v i‖ ^ 2 + w j / w i * ‖v j‖ ^ 2) / 2 := by
        have key : w i / w j * ‖v i‖ ^ 2 + w j / w i * ‖v j‖ ^ 2 - 2 * (‖v i‖ * ‖v j‖) =
            (w i * ‖v i‖ - w j * ‖v j‖) ^ 2 / (w i * w j) := by
          field_simp
          ring
        have : 0 ≤ (w i * ‖v i‖ - w j * ‖v j‖) ^ 2 / (w i * w j) := div_nonneg (sq_nonneg _) (mul_nonneg hi.le hj.le)
        linarith
      have := mul_le_mul_of_nonneg_left am (hR0 i j)
      refine this.trans (le_of_eq ?_)
      simp only [hT]
      rw [Rs j i]; ring
  have total : ∑ i, ((D i i).re * ‖v i‖ ^ 2 + T i i - ∑ j, T i j) ≤ ∑ i, ∑ j, (star (v i) * D i j * v j).re := by
    have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => low i j
    refine le_trans (le_of_eq ?_) s
    have sw : ∑ i, ∑ j, T j i = ∑ i, ∑ j, T i j := Finset.sum_comm
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, add_div, Finset.sum_add_distrib,
      ← Finset.sum_div]
    rw [sw]; ring
  have nonneg : ∀ i, 0 ≤ (D i i).re * ‖v i‖ ^ 2 + T i i - ∑ j, T i j := by
    intro i
    have e1 : T i i = R i i * ‖v i‖ ^ 2 := by simp only [hT, div_self (hw i).ne', mul_one]
    have e2 : ∑ j, T i j = (w i * ∑ j, R i j / w j) * ‖v i‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hT]; ring
    have e3 : (D i i).re = (X i i).re - (H i i).re := by rw [hD, Matrix.sub_apply, Complex.sub_re]
    rw [e1, e2, e3]
    have := mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg ‖v i‖)
    linarith
  have := Finset.sum_nonneg (s := Finset.univ) fun i _ => nonneg i
  linarith

/-! ### The weaker enclosure through `hermitian_ball` -/

/-- A Hermitian matrix that the lower triangle encloses in full sense: its diagonal is enclosed in the weaker sense after
the imaginary parts are set to 0. -/
lemma zeroImag_low_of_encloses {b : ComplexBall} {z : ℂ} (h : EnclosesC b z) (hz : z.im = 0) :
    EnclosesLow (zeroImag b) z := enclosesLow_of_encloses (zeroImag_encloses h hz)

private lemma conj_low {a : ComplexBall} {z : ℂ} (h : EnclosesLow a z) :
    EnclosesLow (BallOf.conj (k := .complex) a) (star z) := by
  have nf : ∀ x : Float64Val, x.neg.IsFin → x.IsFin := fun x => by
    cases x <;> simp [Float64Val.neg, Float64Val.IsFin]
  refine ⟨h.1, fun hr hh hi => ?_⟩
  obtain ⟨l1, l2, b1, b2, d⟩ := h.2 hr hh (nf _ hi)
  refine ⟨l1, arith.front.neg_fin l2, b1, ?_, ?_⟩
  · change |(a.ilo.neg).val| ≤ 2 * u * |(a.ihi.neg).val|
    rw [arith.front.neg_val, arith.front.neg_val, abs_neg, abs_neg]
    exact b2
  · have e : star z - mid (BallOf.conj (k := .complex) a) = star (z - mid a) := by
      apply Complex.ext
      · simp [mid, BallOf.conj]
      · change -z.im - ((a.ihi.neg).val + (a.ilo.neg).val) = -(z.im - (a.ihi.val + a.ilo.val))
        rw [arith.front.neg_val, arith.front.neg_val]
        ring
    rw [e, norm_star]
    exact d

/-- `hermitian_ball` keeps the weaker enclosure: below the diagonal and, with the imaginary parts 0, on it. -/
lemma hermLower_low {n : ℕ} {H : BallMat .complex n n} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
    (below : ∀ i j, j < i → EnclosesLow (H i j) (X i j)) (diag : ∀ i, EnclosesLow (zeroImag (H i i)) (X i i)) :
    (∀ i j, EnclosesLow (hermLower H i j) (X i j)) ∧ ∀ i, EnclosesLow (zeroImag (hermLower H i i)) (X i i) := by
  have d : ∀ i, hermLower H i i = zeroImag (H i i) := fun i => by
    unfold hermLower
    exact (if_neg (lt_irrefl i)).trans (if_neg (lt_irrefl i))
  refine ⟨fun i j => ?_, fun i => by rw [d]; exact diag i⟩
  rcases lt_trichotomy j i with h | rfl | h
  · have e : hermLower H i j = H i j := by
      unfold hermLower
      exact if_pos h
    rw [e]; exact below i j h
  · rw [d]; exact diag j
  · have e : hermLower H i j = BallOf.conj (k := .complex) (H j i) := by
      unfold hermLower
      exact (if_neg (not_lt.2 h.le)).trans (if_pos h)
    rw [e, ← hX.apply i j]
    exact conj_low (below j i h)

/-! ### `batch_from_ball` -/

/-- The real part of a ball with finite radius and finite real high word, whatever its imaginary words are: after they
are set to 0, the weaker enclosure gives it. -/
private lemma re_part {a : ComplexBall} {z : ℂ} (h : EnclosesLow (zeroImag a) z) (hr : a.rad.IsFin) (hh : a.hi.IsFin) :
    |z.re - (a.hi.val + a.lo.val)| ≤ a.rad.val := by
  have d := (h.2 hr hh (show float64Zero.IsFin by trivial)).2.2.2.2
  have e : (z - mid (zeroImag a)).re = z.re - (a.hi.val + a.lo.val) := rfl
  rw [← e]
  exact (Complex.abs_re_le_norm _).trans d

/-- Lines 312-327, `batch_from_ball`, for a batch of `nb` complex ball matrices (as evaluated at line 313). The members
`lo`, `hi` of the result are the two arrays as pairs; line 314 sets the imaginary parts of their diagonals to 0, and
lines 325-326 overwrite the real parts of the diagonals. `column_weights` (`cells/field_products.py:91-96`) is the
function of the old models, `pow2_exponent` and `clamp` are those of `Audit/arith/front.lean` (`clampNaN` is what
`clamp` gives for "not a number"). The number of line 327, which only goes into reports, is not modelled. -/
noncomputable irreducible_def batch_from_ball (M : ArithModel) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ)
    (X : Fin nb → BallMat .complex n n) (n_cols : ℕ) : Prog (Fin nb → PairMat .complex n n) := do
  -- lines 314, 316: the weights from the real diagonal
  let d : Fin nb → ℕ → Float64Val := fun z i => if h : i < n then (X z ⟨i, h⟩ ⟨i, h⟩).hi.1 else float64Zero
  let w : Fin nb → Fin n → Float64Val := fun z i =>
    arith.residue_product.exact_pow2 (arith.front.pow2_exponent frexpExp (columnWeights M (d z) (n - n_cols) n i))
  -- line 317
  let q : Fin nb → Fin n → Fin n → Float64Val := fun z i j =>
    if j ≤ i then M.div_rn (M.div_rn (X z i j).rad (w z i)) (w z j) else float64Zero
  -- line 318
  let rows ← Prog.each fun z => Prog.each fun i => torch.sum M fun j => q z i j
  let columns ← Prog.each fun z => Prog.each fun i => torch.sum M fun j => q z j i
  let lowered : Fin nb → Fin n → Float64Val := fun z i => arith.front.clampMin clampNaN (lit M (2 ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (w z i) (w z i)) (M.add_rn (rows z i) (columns z i))) (lit M (1 + 2 ^ (-29 : ℤ))))
  -- line 319
  let rounding : Fin nb → Fin n → Float64Val := fun z i =>
    M.mul_rn (M.add_rn (d z i).abs (lowered z i)) float64Pow2Neg102
  -- lines 320-321
  let y : Fin nb → Fin n → RealBall := fun z i =>
    ball_add_RR M ⟨(X z i i).hi.1, (X z i i).lo.1, float64Zero⟩
      (ball_neg_R ⟨M.mul_rn (M.add_rn (lowered z i) (rounding z i)) (ROUND_UP M), float64Zero, float64Zero⟩)
  -- lines 323-324
  Prog.require (∀ z i, (y z i).rad.le (rounding z i) ∧ (lowered z i).IsFin)
  -- lines 325-327
  return fun z i j => if i = j then ⟨((y z i).hi, float64Zero), ((y z i).lo, float64Zero)⟩ else
    ⟨(X z i j).hi, (X z i j).lo⟩

/-- `lowered` of line 318 from below: `a` and `b` are the row and column of quotients, `s₁`, `s₂` their computed sums. -/
private lemma lowered_low (M : ArithModel) (hn : n < 2 ^ 22) (e : ℤ) (he : -149 ≤ e) (a b : Fin n → Float64Val)
    (ha : ∀ j, NonNegOrInf (a j)) (hb : ∀ j, NonNegOrInf (b j)) {s₁ s₂ : Float64Val} (h₁ : s₁ ∈ torch.sum M a)
    (h₂ : s₂ ∈ torch.sum M b) (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hab : ∀ j, (a j).IsFin → (b j).IsFin → (1 - u) ^ 2 * (c j / (2 : ℝ) ^ e) - (2 : ℝ) ^ (-925 : ℤ) ≤
      (a j).val + (b j).val)
    {L : Float64Val}
    (hL : L = arith.front.clampMin .nan (lit M (2 ^ (-600 : ℤ)))
      (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 e) (exactPow2 e)) (M.add_rn s₁ s₂)) (lit M (1 + 2 ^ (-29 : ℤ)))))
    (hfin : L.IsFin) :
    ((∀ j, (a j).IsFin) ∧ (2 : ℝ) ^ (-600 : ℤ) ≤ L.val) ∧
      (1 + (2 : ℝ) ^ (-30 : ℤ)) * ((2 : ℝ) ^ e * ∑ j, c j) -
        ((n : ℝ) * (2 : ℝ) ^ (-924 : ℤ) * ((2 : ℝ) ^ e) ^ 2 + (2 : ℝ) ^ (-1073 : ℤ)) ≤ L.val := by
  have h600 : IsFloat64 ((2 : ℝ) ^ (-600 : ℤ)) := RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num)
  have h29 : IsFloat64 (1 + (2 : ℝ) ^ (-29 : ℤ)) := by
    convert NSOrbit.Rnd2aDefs.isFloat64_dyadic (2 ^ 29 + 1) (-29) (by norm_num) (by norm_num) (by norm_num) using 1
    push_cast; norm_num
  have litv : ∀ x : ℝ, IsFloat64 x → (lit M x).IsFin ∧ (lit M x).val = x := fun x hx => by
    obtain ⟨p, q⟩ := lit_val M (x := x) hx.2
    exact ⟨p, q.trans (rn_of_isFloat64 M hx)⟩
  have l600 := litv _ h600
  have l29 := litv _ h29
  have hE : NonNegOrInf (exactPow2 e) := NSOrbit.Rnd141Aux.nonNegOrInf_exactPow2 e
  obtain ⟨S1nn, S1⟩ := torch.sum_lower M h₁ ha
  obtain ⟨S2nn, S2⟩ := torch.sum_lower M h₂ hb
  have hP1 := nonNegOrInf_mul_rn M hE hE
  have hA := nonNegOrInf_add_rn M S1nn S2nn
  have hP2 := nonNegOrInf_mul_rn M hP1 hA
  have hf : NonNegOrInf (lit M (1 + 2 ^ (-29 : ℤ))) := nonNegOrInf_of_fin l29.1 (by rw [l29.2]; positivity)
  have hP3 := nonNegOrInf_mul_rn M hP2 hf
  have c600 : NonNegOrInf (lit M (2 ^ (-600 : ℤ))) := nonNegOrInf_of_fin l600.1 (by rw [l600.2]; positivity)
  have cl : ∀ x : Float64Val, NonNegOrInf x → (arith.front.clampMin .nan (lit M (2 ^ (-600 : ℤ))) x).IsFin →
      x.IsFin ∧ (2 : ℝ) ^ (-600 : ℤ) ≤ (arith.front.clampMin .nan (lit M (2 ^ (-600 : ℤ))) x).val ∧
        x.val ≤ (arith.front.clampMin .nan (lit M (2 ^ (-600 : ℤ))) x).val := by
    intro x hx h
    rw [arith.front.clampMin_nan] at h ⊢
    have xf := NSOrbit.Rnd141Aux.isFin_fClampMin_right_of_ne_negInf l600.1 hx.1 h
    refine ⟨xf, ?_, NSOrbit.Rnd141Aux.fClampMin_val_ge_right l600.1 xf⟩
    have := NSOrbit.Rnd141Aux.fClampMin_val_ge_left (x := x) l600.1 xf
    rwa [l600.2] at this
  rw [hL] at hfin ⊢
  obtain ⟨p3fin, hge600, hgep3⟩ := cl _ hP3 hfin
  generalize arith.front.clampMin .nan (lit M (2 ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 e) (exactPow2 e)) (M.add_rn s₁ s₂)) (lit M (1 + 2 ^ (-29 : ℤ)))) = Lv
    at hge600 hgep3 ⊢
  obtain ⟨p2fin, _, _, _, hp3⟩ := NSOrbit.LapRnd121Float.mul_lo M hP2 hf p3fin
  obtain ⟨p1fin, Afin, _, _, hp2⟩ := NSOrbit.LapRnd121Float.mul_lo M hP1 hA p2fin
  obtain ⟨S1fin, S2fin, _, _, hAlo⟩ := NSOrbit.LapRnd121Float.add_lo M S1nn S2nn Afin
  obtain ⟨afin, hS1lo⟩ := S1 S1fin
  obtain ⟨bfin, hS2lo⟩ := S2 S2fin
  have wfin := (NSOrbit.Rnd141Aux.isFin_mul_rn_args p1fin).1
  have he' : e ≤ 1023 := by
    by_contra hc'
    unfold exactPow2 at wfin
    rw [if_pos (by omega : 1023 < e)] at wfin
    exact wfin
  have wval := (NSOrbit.Rnd141Aux.exactPow2_isFin_of_bounds (by omega : -1074 ≤ e) he').2
  have hP1v : (M.mul_rn (exactPow2 e) (exactPow2 e)).val = (2 : ℝ) ^ e * (2 : ℝ) ^ e := by
    rw [mul_rn_val M p1fin, wval]
    refine rn_of_unbounded M ⟨1, e + e, by norm_num, by omega, by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩
  have hu0 : (0 : ℝ) ≤ 1 - u := by unfold u; norm_num
  have hu1 : 1 - u ≤ 1 := by unfold u; norm_num
  have down : ∀ (x : Fin n → Float64Val) (s : ℝ), (1 - u) ^ (n - 1) * ∑ j, (x j).val ≤ s →
      (∀ j, 0 ≤ (x j).val) → (1 - u) ^ n * ∑ j, (x j).val ≤ s := fun x s h h0 =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu0 hu1 (Nat.sub_le n 1))
      (Finset.sum_nonneg fun j _ => h0 j)).trans h
  have hS1lo' := down a _ hS1lo fun j => (ha j).2 (afin j)
  have hS2lo' := down b _ hS2lo fun j => (hb j).2 (bfin j)
  refine ⟨⟨afin, hge600⟩, le_trans ?_ hgep3⟩
  rw [hP1v] at hp2
  rw [l29.2] at hp3
  generalize (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 e) (exactPow2 e)) (M.add_rn s₁ s₂))
    (lit M (1 + 2 ^ (-29 : ℤ)))).val = p3 at hp3 ⊢
  generalize (M.mul_rn (M.mul_rn (exactPow2 e) (exactPow2 e)) (M.add_rn s₁ s₂)).val = p2 at hp2 hp3
  generalize (M.add_rn s₁ s₂).val = A at hAlo hp2
  generalize s₁.val = S1v at hS1lo' hAlo
  generalize s₂.val = S2v at hS2lo' hAlo
  set W : ℝ := (2 : ℝ) ^ e with hW
  have hW0 : 0 < W := by positivity
  set T : ℝ := ∑ j, c j with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hc j
  set d : ℝ := (2 : ℝ) ^ (-925 : ℤ) with hd
  have hd0 : 0 < d := by positivity
  set g : ℝ := (2 : ℝ) ^ (-1075 : ℤ) with hg
  have hg0 : 0 < g := by positivity
  have hpow1 : ∀ k : ℕ, (1 - u) ^ k ≤ 1 := fun k => pow_le_one₀ hu0 hu1
  have hsum : (1 - u) ^ 2 * (T / W) - (n : ℝ) * d ≤ (∑ j, (a j).val) + ∑ j, (b j).val := by
    rw [← Finset.sum_add_distrib]
    have h : ∑ j : Fin n, ((1 - u) ^ 2 * (c j / W) - d) ≤ ∑ j, ((a j).val + (b j).val) :=
      Finset.sum_le_sum fun j _ => hab j (afin j) (bfin j)
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hT, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hS : (1 - u) ^ (n + 2) * (T / W) - (n : ℝ) * d ≤ S1v + S2v := by
    have h1 := mul_le_mul_of_nonneg_left hsum (pow_nonneg hu0 n)
    have h2 : (1 - u) ^ n * ((n : ℝ) * d) ≤ (n : ℝ) * d := mul_le_of_le_one_left (by positivity) (hpow1 n)
    have h3 : (1 - u) ^ n * ((1 - u) ^ 2 * (T / W) - (n : ℝ) * d) =
        (1 - u) ^ (n + 2) * (T / W) - (1 - u) ^ n * ((n : ℝ) * d) := by
      rw [pow_add]; ring
    rw [h3, mul_add] at h1
    linarith
  have hWS : (1 - u) ^ (n + 2) * (W * T) - (n : ℝ) * d * W ^ 2 ≤ W * W * (S1v + S2v) := by
    have h := mul_le_mul_of_nonneg_left hS (mul_nonneg hW0.le hW0.le)
    have e1 : W * W * ((1 - u) ^ (n + 2) * (T / W) - (n : ℝ) * d) =
        (1 - u) ^ (n + 2) * (W * T) - (n : ℝ) * d * W ^ 2 := by
      field_simp
    rwa [e1] at h
  have h2 : (1 - u) ^ (n + 4) * (W * T) - (n : ℝ) * d * W ^ 2 - g ≤ p2 := by
    have h1 : (1 - u) * (W * W * ((1 - u) * (S1v + S2v))) ≤ (1 - u) * (W * W * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAlo (mul_nonneg hW0.le hW0.le)) hu0
    have h3 := mul_le_mul_of_nonneg_left hWS (pow_nonneg hu0 2)
    have e1 : (1 - u) ^ 2 * ((1 - u) ^ (n + 2) * (W * T) - (n : ℝ) * d * W ^ 2) =
        (1 - u) ^ (n + 4) * (W * T) - (1 - u) ^ 2 * ((n : ℝ) * d * W ^ 2) := by
      rw [show n + 4 = 2 + (n + 2) by omega, pow_add (1 - u) 2 (n + 2)]; ring
    have e2 : (1 - u) * (W * W * ((1 - u) * (S1v + S2v))) = (1 - u) ^ 2 * (W * W * (S1v + S2v)) := by ring
    have h4 : (1 - u) ^ 2 * ((n : ℝ) * d * W ^ 2) ≤ (n : ℝ) * d * W ^ 2 :=
      mul_le_of_le_one_left (by positivity) (hpow1 2)
    rw [e1] at h3
    rw [e2] at h1
    linarith
  set f : ℝ := 1 + (2 : ℝ) ^ (-29 : ℤ) with hfdef
  have hf0 : 0 ≤ f := by positivity
  have hf2 : f ≤ 2 := by rw [hfdef]; norm_num
  have h3 : f * ((1 - u) ^ (n + 5) * (W * T)) - f * ((n : ℝ) * d * W ^ 2) - f * g - g ≤ p3 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hf0) hu0
    have e1 : (1 - u) * (((1 - u) ^ (n + 4) * (W * T) - (n : ℝ) * d * W ^ 2 - g) * f) =
        f * ((1 - u) ^ (n + 5) * (W * T)) - (1 - u) * (f * ((n : ℝ) * d * W ^ 2) + f * g) := by
      rw [show n + 5 = (n + 4) + 1 by omega, pow_succ (1 - u) (n + 4)]; ring
    have h4 : (1 - u) * (f * ((n : ℝ) * d * W ^ 2) + f * g) ≤ f * ((n : ℝ) * d * W ^ 2) + f * g :=
      mul_le_of_le_one_left (by positivity) hu1
    rw [e1] at h1
    linarith
  have hk : 1 + (2 : ℝ) ^ (-30 : ℤ) ≤ f * (1 - u) ^ (n + 5) := by
    have h1 := bernoulli_one_sub_u (n + 5)
    have h2 : ((n + 5 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 22 + 4 := by
      have : n + 5 ≤ 2 ^ 22 + 4 := by omega
      exact_mod_cast this
    have h3 : 1 - ((2 : ℝ) ^ 22 + 4) * u ≤ (1 - u) ^ (n + 5) := by
      refine le_trans ?_ h1
      linarith [mul_le_mul_of_nonneg_right h2 u_nonneg]
    have h4 : 1 + (2 : ℝ) ^ (-30 : ℤ) ≤ f * (1 - ((2 : ℝ) ^ 22 + 4) * u) := by
      rw [hfdef, u_eq]; norm_num
    exact le_trans h4 (mul_le_mul_of_nonneg_left h3 hf0)
  have h4 : (1 + (2 : ℝ) ^ (-30 : ℤ)) * (W * T) ≤ f * ((1 - u) ^ (n + 5) * (W * T)) := by
    rw [← mul_assoc f]
    exact mul_le_mul_of_nonneg_right hk (mul_nonneg hW0.le hT0)
  have h5 : f * ((n : ℝ) * d * W ^ 2) ≤ (n : ℝ) * (2 : ℝ) ^ (-924 : ℤ) * W ^ 2 := by
    have h : (2 : ℝ) ^ (-924 : ℤ) = 2 * d := by
      rw [hd, show (-924 : ℤ) = 1 + -925 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [h]
    have := mul_le_mul_of_nonneg_right hf2 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d * W ^ 2)
    linarith
  have h6 : f * g + g ≤ (2 : ℝ) ^ (-1073 : ℤ) := by
    have h : (2 : ℝ) ^ (-1073 : ℤ) = 4 * g := by
      rw [hg, show (-1073 : ℤ) = 2 + -1075 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [h]
    have := mul_le_mul_of_nonneg_right hf2 hg0.le
    linarith
  linarith

/-- Lines 320-321 from above: what the sum of the exact ball and the negated ball leaves of the diagonal. -/
private lemma lowered_diag (M : ArithModel) {h l L rho : Float64Val} (low : SmallLow h l) (hh : h.IsFin)
    (hL : (2 : ℝ) ^ (-600 : ℤ) ≤ L.val) (Lf : L.IsFin) (hrho : rho = M.mul_rn (M.add_rn h.abs L) float64Pow2Neg102)
    (hy : (ball_add_RR M ⟨h, l, float64Zero⟩
      (ball_neg_R ⟨M.mul_rn (M.add_rn L rho) (ROUND_UP M), float64Zero, float64Zero⟩)).hi.IsFin) :
    let y := ball_add_RR M ⟨h, l, float64Zero⟩
      (ball_neg_R ⟨M.mul_rn (M.add_rn L rho) (ROUND_UP M), float64Zero, float64Zero⟩)
    rho.IsFin ∧ 0 ≤ rho.val ∧ y.lo.IsFin ∧ y.hi.val + y.lo.val ≤ h.val + l.val - (L.val + 5 * u * rho.val) := by
  intro y
  set t := M.mul_rn (M.add_rn L rho) (ROUND_UP M) with ht
  set b : RealBall := ball_neg_R ⟨t, float64Zero, float64Zero⟩ with hb
  obtain ⟨⟨bhi, blo, -⟩, -⟩ := ball_neg_R.contract ⟨t, float64Zero, float64Zero⟩
  rw [← hb] at bhi blo
  dsimp only at bhi blo
  have blv : b.lo.IsFin ∧ b.lo.val = 0 := by
    rw [blo]; simp [float64Zero, Float64Val.neg, Float64Val.IsFin, Float64Val.val]
  have sb : SmallLow b.hi b.lo := fun _ => ⟨blv.1, by
    rw [blv.2, abs_zero]; exact mul_nonneg (mul_nonneg zero_le_two u_nonneg) (abs_nonneg _)⟩
  obtain ⟨-, bf, ylf, -, err⟩ := (ball_add_RR.contract M ⟨h, l, float64Zero⟩ b).2.2.2.1 low sb hy
  have tf : t.IsFin := by
    have := bf
    rw [bhi] at this
    exact arith.front.neg_fin this |> fun h => by
      revert h; cases t <;> simp [Float64Val.neg, Float64Val.IsFin]
  have bval : b.hi.val = -t.val := by rw [bhi, arith.front.neg_val]
  have sumfin := (mul_rn_isFin_args M tf).1
  obtain ⟨-, rhof⟩ := add_rn_isFin_args M sumfin
  have L0 : 0 ≤ L.val := le_trans (by positivity) hL
  have rho0 : 0 ≤ rho.val := by
    have p : NonNegOrInf float64Pow2Neg102 := by
      refine ⟨by simp [float64Pow2Neg102], fun _ => ?_⟩
      change (0 : ℝ) ≤ 2 ^ (-102 : ℤ)
      positivity
    have q : NonNegOrInf (M.mul_rn (M.add_rn h.abs L) float64Pow2Neg102) :=
      nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_abs h) (nonNegOrInf_of_fin Lf L0)) p
    rw [hrho] at rhof ⊢
    exact q.2 rhof
  refine ⟨rhof, rho0, ylf, ?_⟩
  -- `t` is at least `(L + rho)(1 + 5u)`
  have sv : (M.add_rn L rho).val = M.rn (L.val + rho.val) := add_rn_val M sumfin
  have tv : t.val = M.rn ((M.add_rn L rho).val * (1 + 2 ^ (-50 : ℤ))) := by
    have ru : (ROUND_UP M).val = 1 + 2 ^ (-50 : ℤ) := by
      have f : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
        convert NSOrbit.Rnd2aDefs.isFloat64_dyadic (2 ^ 50 + 1) (-50) (by norm_num) (by norm_num) (by norm_num) using 1
        push_cast; norm_num
      unfold ROUND_UP
      rw [(lit_val M f.2).2, rn_of_isFloat64 M f]
    rw [ht, mul_rn_val M tf, ru]
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ L.val + rho.val :=
    le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) (le_add_of_le_of_nonneg hL rho0)
  have s1 : (1 - u) * (L.val + rho.val) ≤ (M.add_rn L rho).val := by rw [sv]; exact rn_ge_of_normal M normal
  have s0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn L rho).val := by
    rw [sv]
    have a := rn_mono M normal
    rwa [rn_of_isFloat64 M (RoundingBallsAux.isFloat64_zpow (-1022) (by norm_num) (by norm_num))] at a
  have s0' : 0 ≤ (M.add_rn L rho).val := le_trans (by positivity) s0
  have t1 : (1 - u) * ((M.add_rn L rho).val * (1 + 2 ^ (-50 : ℤ))) ≤ t.val := by
    rw [tv]
    exact rn_ge_of_normal M (s0.trans (le_mul_of_one_le_right s0' (by
      have : (0 : ℝ) ≤ 2 ^ (-50 : ℤ) := by positivity
      linarith)))
  have big : (L.val + rho.val) * (1 + 5 * u) ≤ t.val := by
    refine le_trans ?_ t1
    have c : 1 + 5 * u ≤ (1 - u) * ((1 - u) * (1 + 2 ^ (-50 : ℤ))) := by rw [u_eq]; norm_num
    have f0 : (0 : ℝ) ≤ (1 - u) * (1 + 2 ^ (-50 : ℤ)) := mul_nonneg one_sub_u_nonneg (by positivity)
    calc (L.val + rho.val) * (1 + 5 * u) ≤ (L.val + rho.val) * ((1 - u) * ((1 - u) * (1 + 2 ^ (-50 : ℤ)))) :=
          mul_le_mul_of_nonneg_left c (add_nonneg L0 rho0)
      _ = ((1 - u) * (L.val + rho.val)) * ((1 - u) * (1 + 2 ^ (-50 : ℤ))) := by ring
      _ ≤ (M.add_rn L rho).val * ((1 - u) * (1 + 2 ^ (-50 : ℤ))) := mul_le_mul_of_nonneg_right s1 f0
      _ = _ := by ring
  -- the error of the two words of the sum
  have t0 : 0 ≤ t.val := le_trans (mul_nonneg (add_nonneg L0 rho0) (by have := u_nonneg; linarith)) big
  have e1 : (ball_add_RR M ⟨h, l, float64Zero⟩ b).hi.val + (ball_add_RR M ⟨h, l, float64Zero⟩ b).lo.val ≤
      h.val + l.val - t.val + 4 * u ^ 2 * (|h.val| + t.val) := by
    have a := (abs_le.1 err).2
    dsimp only at a
    rw [bval, blv.2, abs_neg, abs_of_nonneg t0] at a
    linarith
  change y.hi.val + y.lo.val ≤ h.val + l.val - t.val + 4 * u ^ 2 * (|h.val| + t.val) at e1
  have half : (2 : ℝ) ^ (-1 : ℤ) ≤ (1 - u) ^ 2 := by rw [u_eq]; norm_num
  have pw : ∀ a b c : ℤ, a ≤ b + c → (2 : ℝ) ^ a ≤ 2 ^ b * 2 ^ c := fun a b c h => by
    rw [← zpow_add₀ (two_ne_zero' ℝ)]; exact zpow_le_zpow_right₀ one_le_two h
  -- `rho` pays the error
  have rho1 : (1 - u) ^ 2 * (|h.val| + L.val) * 2 ^ (-102 : ℤ) - 2 ^ (-1075 : ℤ) ≤ rho.val := by
    have hf : (M.mul_rn (M.add_rn h.abs L) float64Pow2Neg102).IsFin := by rw [← hrho]; exact rhof
    have af := (mul_rn_isFin_args M hf).1
    have av : (M.add_rn h.abs L).val = M.rn (|h.val| + L.val) := by
      rw [add_rn_val M af]
      congr 2
      cases h <;> simp [Float64Val.abs, Float64Val.val]
    have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |h.val| + L.val :=
      le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) (le_add_of_nonneg_of_le (abs_nonneg _) hL)
    have a1 : (1 - u) * (|h.val| + L.val) ≤ (M.add_rn h.abs L).val := by rw [av]; exact rn_ge_of_normal M n1
    have a0 : (2 : ℝ) ^ (-600 : ℤ) * (1 - u) ≤ (M.add_rn h.abs L).val := by
      refine le_trans ?_ a1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (abs_nonneg _) hL) one_sub_u_nonneg
    have p102 : float64Pow2Neg102.val = (2 : ℝ) ^ (-102 : ℤ) := rfl
    have rv : rho.val = M.rn ((M.add_rn h.abs L).val * 2 ^ (-102 : ℤ)) := by
      rw [hrho, mul_rn_val M hf, p102]
    have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn h.abs L).val * 2 ^ (-102 : ℤ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right a0 (by positivity))
      refine (pw (-1022) (-601) (-102) (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have e : (2 : ℝ) ^ (-601 : ℤ) = 2 ^ (-600 : ℤ) * 2 ^ (-1 : ℤ) := by
        rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [u_eq]; norm_num
    have a2 : (1 - u) * ((M.add_rn h.abs L).val * 2 ^ (-102 : ℤ)) ≤ rho.val := by rw [rv]; exact rn_ge_of_normal M n2
    have a3 : (1 - u) ^ 2 * (|h.val| + L.val) * 2 ^ (-102 : ℤ) ≤
        (1 - u) * ((M.add_rn h.abs L).val * 2 ^ (-102 : ℤ)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a1 (show (0 : ℝ) ≤ 2 ^ (-102 : ℤ) by positivity))
        one_sub_u_nonneg
      refine le_trans (le_of_eq ?_) this
      ring
    have : (0 : ℝ) ≤ 2 ^ (-1075 : ℤ) := by positivity
    linarith
  have pay : 4 * u ^ 2 * (|h.val| + t.val) ≤ t.val - L.val - 5 * u * rho.val := by
    have rho2 : (1 - u) ^ 2 * (|h.val| + L.val) * 2 ^ (-102 : ℤ) ≤ 2 * rho.val := by
      have small : (2 : ℝ) ^ (-1075 : ℤ) ≤ rho.val := by
        have a : (2 : ℝ) ^ (-1074 : ℤ) ≤ (1 - u) ^ 2 * L.val * 2 ^ (-102 : ℤ) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (sq_nonneg _)) (by positivity))
          refine (pw (-1074) (-601) (-102) (by norm_num)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have e : (2 : ℝ) ^ (-601 : ℤ) = 2 ^ (-1 : ℤ) * 2 ^ (-600 : ℤ) := by
            rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
          rw [e]
          exact mul_le_mul_of_nonneg_right half (by positivity)
        have b : (1 - u) ^ 2 * L.val * 2 ^ (-102 : ℤ) ≤ (1 - u) ^ 2 * (|h.val| + L.val) * 2 ^ (-102 : ℤ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
            (sq_nonneg _)) (by positivity)
        have c : (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) := by
          rw [← zpow_one_add₀ (two_ne_zero' ℝ)]; norm_num
        linarith
      linarith
    have c : 4 * u ^ 2 ≤ (1 - u) ^ 2 * 2 ^ (-102 : ℤ) * (3 / 10) := by rw [u_eq]; norm_num
    have hb0 : 0 ≤ |h.val| + L.val := add_nonneg (abs_nonneg _) L0
    have d : 4 * u ^ 2 * (|h.val| + L.val) ≤ 6 / 10 * rho.val := by
      calc 4 * u ^ 2 * (|h.val| + L.val) ≤
            (1 - u) ^ 2 * 2 ^ (-102 : ℤ) * (3 / 10) * (|h.val| + L.val) := mul_le_mul_of_nonneg_right c hb0
        _ = 3 / 10 * ((1 - u) ^ 2 * (|h.val| + L.val) * 2 ^ (-102 : ℤ)) := by ring
        _ ≤ 3 / 10 * (2 * rho.val) := mul_le_mul_of_nonneg_left rho2 (by norm_num)
        _ = 6 / 10 * rho.val := by ring
    have u1 : u ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have u0 := u_nonneg
    have us : 4 * u ^ 2 ≤ 1 / 1000 := by rw [u_eq]; norm_num
    have g : 0 ≤ 5 * u * L.val := mul_nonneg (by linarith) L0
    have g' : 0 ≤ 5 * u * rho.val := mul_nonneg (by linarith) rho0
    have tl : L.val + rho.val + (5 * u * L.val + 5 * u * rho.val) ≤ t.val := by
      refine le_trans (le_of_eq ?_) big
      ring
    have tL : 0 ≤ t.val - L.val := by linarith
    have f : 4 * u ^ 2 * (t.val - L.val) ≤ (t.val - L.val) / 1000 := by
      have := mul_le_mul_of_nonneg_right us tL
      linarith
    have h5 : 5 * u * rho.val ≤ rho.val / 100 := by
      have := mul_le_mul_of_nonneg_right (show 5 * u ≤ 1 / 100 by linarith) rho0
      linarith
    have h6 : 4 * u ^ 2 * (|h.val| + t.val) = 4 * u ^ 2 * (|h.val| + L.val) + 4 * u ^ 2 * (t.val - L.val) := by ring
    linarith
  linarith

/-- With at least the tests passed there is a result; here: the one matrix of order 0. -/
theorem batch_from_ball.exists_result (M : ArithModel) (clampNaN : Float64Val) (frexpExp : ℝ → ℤ)
    (X : Fin nb → BallMat .complex 0 0) (n_cols : ℕ) : ∃ r, r ∈ batch_from_ball M clampNaN frexpExp X n_cols := by
  simp only [batch_from_ball_def]
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun i => i.elim0) fun _ _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun _ => Prog.exists_each fun i => i.elim0) fun _ _ => ?_
  exact Prog.exists_bind (Prog.exists_require fun _ i => i.elim0) fun _ _ => Prog.exists_pure _

/-- **`batch_from_ball`** (`elimination.md`). For each member `z` the lower triangle of the ball matrix `X z` encloses
that of a Hermitian `Y z`, in the weaker sense; on the diagonal this is asked of the ball with the imaginary words 0, as
line 314 leaves it. Full enclosure gives both (`enclosesLow_of_encloses`, `zeroImag_low_of_encloses`). If the stored lower triangle of the result is finite, the pair stands for a matrix that is
`≤ Y z`. The call itself does not test that it is finite. Assumed: `n < 2^22` (memory), `clamp` hands on "not a number"
(`hL6`, L6), and `torch.frexp` splits `v = m 2^e` with `1/2 ≤ m < 1` (`hFrexp`, `hL11`; L11). -/
theorem batch_from_ball.contract (M : ArithModel) (clampNaN : Float64Val) (hL6 : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    (order : n < 2 ^ 22) {X : Fin nb → BallMat .complex n n} {n_cols : ℕ} {Y : Fin nb → Matrix (Fin n) (Fin n) ℂ}
    (Y_hermitian : ∀ z, (Y z).IsHermitian) (X_below : ∀ z i j, j < i → EnclosesLow (X z i j) (Y z i j))
    (X_diag : ∀ z i, EnclosesLow (zeroImag (X z i i)) (Y z i i))
    {out : Fin nb → PairMat .complex n n} (h : out ∈ batch_from_ball M clampNaN frexpExp X n_cols) :
    ∀ z, (out z).LowerFin → ∀ v : Fin n → ℂ, Cells.qf (out z).herm v ≤ Cells.qf (Y z) v := by
  subst hL6
  simp only [batch_from_ball_def, Prog.mem_bind, Prog.mem_each, Prog.mem_require, Prog.mem_pure,
    arith.front.pow2_exponent_eq frexpExp hFrexp hL11, arith.residue_product.exact_pow2_eq_old] at h
  obtain ⟨rows, hrows, cols, hcols, -, test, rfl⟩ := h
  intro z fin v
  set d : ℕ → Float64Val := fun i => if h : i < n then (X z ⟨i, h⟩ ⟨i, h⟩).hi.1 else float64Zero with hd
  set e : Fin n → ℤ := fun i => pow2Exponent (columnWeights M d (n - n_cols) n i) with he
  set q : Fin n → Fin n → Float64Val := fun i j =>
    if j ≤ i then M.div_rn (M.div_rn (X z i j).rad (exactPow2 (e i))) (exactPow2 (e j)) else float64Zero with hq
  have dd : ∀ i : Fin n, d i = (X z i i).hi.1 := fun i => by simp only [hd, dif_pos i.2]
  -- the radii are never below 0
  have radnn : ∀ i j, j ≤ i → NonNegOrInf (X z i j).rad := fun i j hji => by
    rcases lt_or_eq_of_le hji with h | rfl
    · exact (X_below z i j h).1
    · exact (X_diag z j).1
  have e149 : ∀ i, -149 ≤ e i := fun i => NSOrbit.Rnd141Aux.pow2Exponent_ge _
  have elow := fun i => (test z i).2
  have erad := fun i => (test z i).1
  have rowsq : ∀ i, rows z i ∈ torch.sum M (q i) := fun i => hrows z i
  have colsq : ∀ i, cols z i ∈ torch.sum M (fun j => q j i) := fun i => hcols z i
  change ∀ i, Float64Val.IsFin (arith.front.clampMin .nan (lit M (2 ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 (e i)) (exactPow2 (e i))) (M.add_rn (rows z i) (cols z i)))
      (lit M (1 + 2 ^ (-29 : ℤ))))) at elow
  set L : Fin n → Float64Val := fun i => arith.front.clampMin .nan (lit M (2 ^ (-600 : ℤ)))
    (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 (e i)) (exactPow2 (e i))) (M.add_rn (rows z i) (cols z i)))
      (lit M (1 + 2 ^ (-29 : ℤ)))) with hL
  set rho : Fin n → Float64Val := fun i => M.mul_rn (M.add_rn (d i).abs (L i)) float64Pow2Neg102 with hrho
  set y : Fin n → RealBall := fun i => ball_add_RR M ⟨(X z i i).hi.1, (X z i i).lo.1, float64Zero⟩
    (ball_neg_R ⟨M.mul_rn (M.add_rn (L i) (rho i)) (ROUND_UP M), float64Zero, float64Zero⟩) with hy
  set P : PairMat .complex n n := fun i j => if i = j then ⟨((y i).hi, float64Zero), ((y i).lo, float64Zero)⟩ else
    ⟨(X z i j).hi, (X z i j).lo⟩ with hP
  change PairMat.LowerFin P at fin
  change Cells.qf P.herm v ≤ Cells.qf (Y z) v
  -- the words of the diagonal
  have yfin : ∀ i, (y i).hi.IsFin := fun i => by
    have a := (fin i i le_rfl).1
    simp only [hP, if_pos] at a
    exact a.1
  -- the column weights
  have dfin : ∀ i : Fin n, (d i).IsFin := fun i => by
    have a := yfin i
    have sb : (y i).hi.IsFin := a
    have := (pair_sum.contract M (show pair_sum M (X z i i).hi.1 (X z i i).lo.1
      (ball_neg_R ⟨M.mul_rn (M.add_rn (L i) (rho i)) (ROUND_UP M), float64Zero, float64Zero⟩).hi
      (ball_neg_R ⟨M.mul_rn (M.add_rn (L i) (rho i)) (ROUND_UP M), float64Zero, float64Zero⟩).lo
      = ((y i).hi, (y i).lo) by simp only [hy, ball_add_RR_def])).2.1 sb
    rw [dd]; exact this.1
  have hwf : ∀ i : Fin n, e i ≤ 513 ∧ (1 ≤ e i → ((2 : ℝ) ^ e i) ^ 2 / 5 ≤ (d i).abs.val) := fun i =>
    NSOrbit.LapRnd142V2NB.weight_facts M d (n - n_cols) n i (dfin i)
  have hW : ∀ i, (exactPow2 (e i)).IsFin ∧ (exactPow2 (e i)).val = (2 : ℝ) ^ e i := fun i =>
    NSOrbit.Rnd141Aux.exactPow2_isFin_of_bounds (by have := e149 i; omega) (by have := (hwf i).1; omega)
  -- the sums and the radii
  have qnn : ∀ i j, NonNegOrInf (q i j) := by
    intro i j
    simp only [hq]
    split_ifs with h
    · have ipos : ∀ k, NonNegOrInf (exactPow2 (e k)) := fun k => NSOrbit.Rnd141Aux.nonNegOrInf_exactPow2 _
      by_cases rf : (X z i j).rad.IsFin
      · exact (NSOrbit.LapRnd142V2NB.q_lo M rf ((radnn i j h).2 rf) (ei := e i) (e149 j) (hW i).1 (hW i).2
          (hW j).1 (hW j).2).1
      · have r : (X z i j).rad = .posInf ∨ (X z i j).rad = .nan := by
          have a := (radnn i j h).1
          revert a rf
          cases (X z i j).rad <;> simp [Float64Val.IsFin]
        have dv : ∀ (a w : Float64Val), (a = .posInf ∨ a = .nan) → w.IsFin → 0 < w.val →
            (M.div_rn a w = .posInf ∨ M.div_rn a w = .nan) := by
          intro a w ha wf wp
          obtain ⟨wv, hwv, rfl⟩ := exists_finite_of_isFin wf
          rcases ha with rfl | rfl
          · left; rw [M.div_rn_posInf_fin_ne _ hwv wp.ne', if_pos (show 0 < wv from wp)]
          · right; rw [M.div_rn_nan_left]
        have p : ∀ k, 0 < (exactPow2 (e k)).val := fun k => by rw [(hW k).2]; positivity
        rcases dv _ _ (dv _ _ r (hW i).1 (p i)) (hW j).1 (p j) with a | a <;> rw [a] <;>
          exact ⟨by simp, fun h => h.elim⟩
    · exact nonNegOrInf_zero
  have qfin_rad : ∀ i j, j ≤ i → (q i j).IsFin → (X z i j).rad.IsFin := by
    intro i j h f
    simp only [hq, if_pos h] at f
    have dv : ∀ (a w : Float64Val), w.IsFin → 0 < w.val → (M.div_rn a w).IsFin → a.IsFin := by
      intro a w wf wp f
      obtain ⟨wv, hwv, rfl⟩ := exists_finite_of_isFin wf
      cases a with
      | finite _ _ => trivial
      | posInf => rw [M.div_rn_posInf_fin_ne _ hwv wp.ne', if_pos (show 0 < wv from wp)] at f; exact f.elim
      | negInf => rw [M.div_rn_negInf_fin_ne _ hwv wp.ne', if_pos (show 0 < wv from wp)] at f; exact f.elim
      | nan => rw [M.div_rn_nan_left] at f; exact f.elim
    have p : ∀ k, 0 < (exactPow2 (e k)).val := fun k => by rw [(hW k).2]; positivity
    exact dv _ _ (hW i).1 (p i) (dv _ _ (hW j).1 (p j) f)
  set R : Fin n → Fin n → ℝ := fun i j => if j ≤ i then (X z i j).rad.val else (X z j i).rad.val with hR
  have Rs : ∀ i j, R i j = R j i := by
    intro i j
    simp only [hR]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg (not_le.2 h), if_pos h.le]
    · rfl
    · rw [if_pos h.le, if_neg (not_le.2 h)]
  -- every radius of the lower triangle is finite
  have radfin : ∀ i j, j ≤ i → (X z i j).rad.IsFin := by
    intro i j h
    have a := (lowered_low M order (e i) (e149 i) (q i) (fun k => q k i) (qnn i) (fun k => qnn k i)
      (rowsq i) (colsq i) (fun _ => 0) (fun _ => le_rfl) (fun k hk1 hk2 => by
        have h1 := (qnn i k).2 hk1
        have h2 := (qnn k i).2 hk2
        have : (0 : ℝ) ≤ 2 ^ (-925 : ℤ) := by positivity
        simp only [zero_div, mul_zero]; linarith) rfl (elow i)).1.1
    exact qfin_rad i j h (a j)
  have R0 : ∀ i j, 0 ≤ R i j := by
    intro i j
    simp only [hR]
    split_ifs with h
    · exact (radnn i j h).2 (radfin i j h)
    · exact (radnn j i (le_of_not_ge h)).2 (radfin j i (le_of_not_ge h))
  -- words and distance of each entry of the lower triangle
  have words : ∀ i j, j < i → ‖Y z i j - (P i j).val‖ ≤ (X z i j).rad.val := by
    intro i j h
    have f := fin i j h.le
    simp only [hP, if_neg h.ne'] at f
    have a := (X_below z i j h).2 (radfin i j h.le) f.1.1 f.1.2
    have pv : (P i j).val = ⟨(X z i j).hi.1.val + (X z i j).lo.1.val, (X z i j).hi.2.val + (X z i j).lo.2.val⟩ := by
      simp only [hP, if_neg h.ne']
      apply Complex.ext <;> simp [PairOf.val, NumOf.val, ComplexF.val]
    rw [pv]
    exact a.2.2.2.2
  refine qf_le_of_dom (Y z) P.herm (Y_hermitian z) P.herm_isHermitian (fun i => (2 : ℝ) ^ e i)
    (fun i => by positivity) R R0 Rs (fun i j hij => ?_) (fun i => ?_) v
  · have off : ∀ i j, j < i → P.herm i j = (P i j).val := fun i j h => by
      simp only [PairMat.herm, Cells.herm, if_pos h]; rfl
    rcases lt_or_gt_of_ne hij with h | h
    · have e1 : P.herm i j = star (P.herm j i) := (P.herm_isHermitian.apply i j).symm
      rw [e1, off j i h, ← (Y_hermitian z).apply i j, ← star_sub, norm_star, Rs]
      simp only [hR, if_pos h.le]
      exact words j i h
    · rw [off i j h]
      simp only [hR, if_pos h.le]
      exact words i j h
  · have Pd : (P.herm i i).re = (y i).hi.val + (y i).lo.val := by
      simp only [PairMat.herm, Cells.herm, lt_irrefl, if_false, Complex.ofReal_re, PairMat.exact, hP, if_pos]
      simp [PairOf.val, NumOf.val, ComplexF.val]
    have c : ∀ j, 0 ≤ R i j / (2 : ℝ) ^ e j := fun j => div_nonneg (R0 i j) (by positivity)
    have pair : ∀ j, (q i j).IsFin → (q j i).IsFin →
        (1 - u) ^ 2 * (R i j / (2 : ℝ) ^ e j / (2 : ℝ) ^ e i) - (2 : ℝ) ^ (-925 : ℤ) ≤ (q i j).val + (q j i).val := by
      intro j f1 f2
      have n1 := (qnn i j).2 f1
      have n2 := (qnn j i).2 f2
      have one : ∀ a b, b ≤ a → (q a b).IsFin →
          (1 - u) ^ 2 * ((X z a b).rad.val / ((2 : ℝ) ^ e a * (2 : ℝ) ^ e b)) - (2 : ℝ) ^ (-925 : ℤ) ≤ (q a b).val := by
        intro a b h f
        have l := NSOrbit.LapRnd142V2NB.q_lo M (radfin a b h) ((radnn a b h).2 (radfin a b h)) (ei := e a)
          (e149 b) (hW a).1 (hW a).2 (hW b).1 (hW b).2
        have eq : q a b = M.div_rn (M.div_rn (X z a b).rad (exactPow2 (e a))) (exactPow2 (e b)) := by
          simp only [hq, if_pos h]
        rw [eq] at f ⊢
        exact l.2 f
      by_cases h : j ≤ i
      · have a := one i j h f1
        have r : R i j = (X z i j).rad.val := by simp only [hR, if_pos h]
        rw [r, div_div, mul_comm ((2 : ℝ) ^ e j)]
        linarith
      · have h' : i ≤ j := le_of_not_ge h
        have a := one j i h' f2
        have r : R i j = (X z j i).rad.val := by simp only [hR, if_neg h]
        rw [r, div_div]
        linarith
    obtain ⟨⟨-, hL600⟩, hLlo⟩ := lowered_low M order (e i) (e149 i) (q i) (fun k => q k i) (qnn i) (fun k => qnn k i)
      (rowsq i) (colsq i) (fun j => R i j / (2 : ℝ) ^ e j) c pair (L := L i) rfl (elow i)
    have low : SmallLow (X z i i).hi.1 (X z i i).lo.1 :=
      fun hh => by
        have a := (X_diag z i).2 (radfin i i le_rfl) hh (show float64Zero.IsFin by trivial)
        exact ⟨a.1, a.2.2.1⟩
    have hh : ((X z i i).hi.1).IsFin := by rw [← dd]; exact dfin i
    obtain ⟨rhof, rho0, -, hsum⟩ := lowered_diag M low hh hL600 (elow i) (rho := rho i) (by simp only [hrho, dd])
      (yfin i)
    change (y i).hi.val + (y i).lo.val ≤ _ at hsum
    have Q0 : 0 ≤ (2 : ℝ) ^ e i * ∑ j, R i j / (2 : ℝ) ^ e j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => c j)
    have habs := NSOrbit.LapRnd142V2NB.absorb order Q0 hL600 hLlo rho0 (H := (d i).abs.val) (fun h1 =>
      ⟨(hwf i).2 h1, fun hbig => NSOrbit.LapRnd142V2NB.rounding_lo M (dfin i) hbig (elow i)
        (le_trans (by positivity) hL600) rhof⟩)
    have Yre : (X z i i).hi.1.val + (X z i i).lo.1.val - R i i ≤ (Y z i i).re := by
      have a0 := re_part (a := X z i i) (z := Y z i i) (X_diag z i) (radfin i i le_rfl) hh
      change |(Y z i i).re - ((X z i i).hi.1.val + (X z i i).lo.1.val)| ≤ (X z i i).rad.val at a0
      have a := (abs_le.1 a0).1
      have r : R i i = (X z i i).rad.val := by simp only [hR, if_pos le_rfl]
      linarith
    rw [Pd]
    linarith


private lemma frexp_high : ∀ v : ℝ, 0 < v → v < 2 ^ (Int.log 2 v + 1) := fun v _ =>
  Int.lt_zpow_succ_log_self (b := 2) one_lt_two v

private lemma frexp_low : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (Int.log 2 v + 1 - 1) ≤ v := fun v h => by
  rw [add_sub_cancel_right]
  exact Int.zpow_log_le_self (b := 2) one_lt_two h

/-- The assumptions of `eliminate_y.contract` and the tests can be met together: order 0 and no mode, with the number
system and the library of the old witness, and a backend object with 100 bits, `sharp` on and the tables of the
program. -/
theorem eliminate_y.exists_example : ∃ (M : ArithModel) (Lb : ArithLibsV5) (frexpExp : ℝ → ℤ)
    (F : BallMat .complex (0 + 0) (0 + 0)) (out : PairMat .complex 0 0), OutsideFactsV5 M Lb ∧
    (∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) ∧ (∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) ∧
    (∀ i j, j ≤ i → (F i j).Encloses ((0 : Matrix (Fin (0 + 0)) (Fin (0 + 0)) ℂ) i j)) ∧
    (∃ S, arith.MatrixCallsLong.BackendFits S) ∧
    (∀ (S : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ) (keepLow : Bool),
      out ∈ eliminate_y M S dispatch smw keepLow Lb .nan frexpExp (nx := 0) (nu := 0) 0 1 (d := fun _ => 0)
        (p := fun _ => 0) (fun _ i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0) F) ∧
    (∀ i, (out i i).IsFin) := by
  obtain ⟨M, Lb, hO⟩ := NSOrbit.outside_v5_witness
  obtain ⟨out, h⟩ := eliminate_y.exists_result M Lb (fun v => Int.log 2 v + 1) frexp_high frexp_low (batch := 1)
    one_pos (d := fun _ => 0) (p := fun _ => 0) (fun _ i => i.elim0) (fun _ i => i.elim0) (fun _ i => i.elim0)
    (fun i => i.elim0)
  obtain ⟨r, r40, -, -, fits⟩ := arith.MatrixCallsLow.exists_backendOf M (bits := 100) (by norm_num) (by norm_num) true
  exact ⟨M, Lb, _, fun i => i.elim0, out, hO, frexp_high, frexp_low, fun i => i.elim0, ⟨_, fits⟩, h,
    fun i => i.elim0⟩

/-- The assumptions of `batch_from_ball.contract` and the test can be met together: one member of order 0. -/
theorem batch_from_ball.exists_example : ∃ (M : ArithModel) (frexpExp : ℝ → ℤ)
    (X : Fin 1 → BallMat .complex 0 0) (out : Fin 1 → PairMat .complex 0 0),
    (∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) ∧ (∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) ∧
    (∀ z i j, j ≤ i → (X z i j).Encloses ((0 : Matrix (Fin 0) (Fin 0) ℂ) i j)) ∧
    out ∈ batch_from_ball M .nan frexpExp X 0 ∧ ∀ z, (out z).LowerFin := by
  obtain ⟨M, -, -⟩ := NSOrbit.outside_v5_witness
  obtain ⟨out, h⟩ := batch_from_ball.exists_result M .nan (fun v => Int.log 2 v + 1) (nb := 1) (fun _ i => i.elim0) 0
  exact ⟨M, _, _, out, frexp_high, frexp_low, fun _ i => i.elim0, h, fun _ i => i.elim0⟩

end Rest

end cells.elimination

#print axioms cells.elimination._entry_bound.contract
#print axioms cells.elimination._line_sums_bound.contract
#print axioms cells.elimination._line_sums_bound.exists_result
#print axioms cells.elimination._line_sums_bound.exists_example
#print axioms cells.elimination.inverse_factor.contract
#print axioms cells.elimination.inverse_factor.exists_example
#print axioms cells.elimination.eliminate_y.contract
#print axioms cells.elimination.eliminate_y.exists_result
#print axioms cells.elimination.eliminate_y.exists_example
#print axioms cells.elimination.batch_from_ball.contract
#print axioms cells.elimination.batch_from_ball.exists_result
#print axioms cells.elimination.batch_from_ball.exists_example
