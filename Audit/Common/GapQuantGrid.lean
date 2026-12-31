import Audit.Common.GapSubEntry

/-!
# The quantised rows of the factor: `Quantised`

`factor.py`, lines 259 and 288-289: `to_integers(X, bits, residue_plan, quantise=True, row_exp)` writes back `X`
rounded to integers times `2^-row_exp` and returns `int_norm`, the norm of the integer row. `quantRun` is that step as
the loops of `elimination/factor.lean` see it: rows `i0 .. i1-1`, columns `a .. b-1`, the new entries and `int_norm`.
Proved, for the plan of the program (`choose_moduli(180, cx)`, 90 bits, `row_exp = 90`), from `to_integers.contract`
alone (no hypothesis):
`quantRun_quantised : Quantised OnGrid (quantRun M cx r)`: every new entry is on the grid `2^-90`, each row has norm
at most 1, `int_norm` is finite and at least 0, and `int_norm 2^-90` is an upper bound of the norm.

`quant_grid`: for the same call, the rows that are written back (0 behind their length) are the stored integers times
`2^-90` (`Grid90`): what `residual_entries` (`GapSubEntry.lean`) asks of the first factor, together with
`IntegersCall.factorOk`.

Not proved here: that the slices handed to `to_integers` in `diagonal` and `panel` are these rows (read off the
program); that no report is lost (`Assumptions.md`, section 8, N27 (e); in `quantRun` through `IntegersCall.no_report`); at most 65,536
rows (`Assumptions.md`, section 8, N27 (f); in `IntegersCall.row_exp`). A run without report on rows that are not 0 is shown nowhere.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Int

namespace Common.GapSub

open arith.residue_product arith.kernels.residue_product arith.MatrixCalls arith.MatrixCallsLong arith.MatrixCallsLow
open elimination.factor (Quantised)

/-- `z` is on the grid `2^-90`. -/
def OnGrid (z : ℂ) : Prop := ∃ n m : ℤ, z.re = n * (2 : ℝ) ^ (-90 : ℤ) ∧ z.im = m * (2 : ℝ) ^ (-90 : ℤ)

/-- The quantising call of `to_integers` on the rows `i0 .. i1-1` and columns `a .. b-1` of a front, without report:
the entries written back and `int_norm`. -/
def quantRun (M : ArithModel) (cx : Bool) (r : List (ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)) := fun i0 i1 a b => Prog.any fun q =>
  ∃ (g : RowIntegerArgs) (beforeR : RowArrays) (beforeN : Norms) (beforeQ : Rests) (aN : Norms) (aR : RowArrays)
    (aQ : Rests), IntegersCall M cx r g beforeR beforeN beforeQ aN aR aQ ∧ g.quantise = true ∧ g.conj = false ∧
    g.n_rows = i1 - i0 ∧ g.n_inner = b - a ∧
    (∀ i ∈ Finset.Ico i0 i1, ∀ c ∈ Finset.Ico a b,
      q.1 i c = cval cx (fun p => (g.rows cx aR).x (i - i0) ((c - a) * parts cx + p))) ∧
    ∀ i ∈ Finset.Ico i0 i1, q.2 i = aQ.int_norm (i - i0)

theorem quantRun_quantised (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx) :
    Quantised OnGrid (quantRun M cx r) := by
  intro i0 i1 a b q hq i hi
  obtain ⟨g, beforeR, beforeN, beforeQ, aN, aR, aQ, call, quantise, -, nr, ni, entry, norm⟩ := hq
  have t := call.toRun run
  have rows := (to_integers.contract M t.bits_range t.words t.padded t.length t.layout t.exps t.tables
    t.channel_stride t.channels_apart t.normsRun t.integersRun t.restsRun t.same_exp t.no_report).2
  have hi' := Finset.mem_Ico.1 hi
  have row : i - i0 < g.n_rows := by omega
  obtain ⟨-, -, -, restOk, -, quantised, -⟩ := rows (i - i0) row
  have e90 : g.row_exp (i - i0) = 90 := call.row_exp _ row
  have new := (quantised quantise (Or.inr (by rw [e90]; norm_num))).1
  set D := g.rows cx beforeR with hD
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  have nv : D.n_vals = (b - a) * parts cx := by rw [← ni]; rfl
  have e0 : ∀ p, D.e p = 0 := fun p => by
    change inner_e (if cx then 1 else 0) g.inner_exp g.inner_sign p = 0
    simp [inner_e, call.inner]
  -- every part of an entry is an integer times 2^-90
  have part : ∀ k < b - a, ∀ p < parts cx, (g.rows cx aR).x (i - i0) (k * parts cx + p) =
      (D.integer 90 (i - i0) (k * parts cx + p) : ℝ) * (2 : ℝ) ^ (-90 : ℤ) := by
    intro k hk p hp
    have lt : k * parts cx + p < D.n_vals := by
      rw [nv]
      calc k * parts cx + p < (k + 1) * parts cx := by rw [Nat.succ_mul]; omega
        _ ≤ (b - a) * parts cx := Nat.mul_le_mul_right _ hk
    rw [(new _ lt).2, e90, e0, sub_zero]
  have form : ∀ k < b - a, q.1 i (a + k) =
      (cval cx fun p => (D.integer 90 (i - i0) (k * parts cx + p) : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) := by
    intro k hk
    have h0 := part k hk 0 P0
    rw [add_zero] at h0
    rw [entry i hi (a + k) (Finset.mem_Ico.2 (by omega)), show a + k - a = k by omega]
    cases cx with
    | false =>
      apply Complex.ext <;> simp only [cval, h0, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Bool.false_eq_true, if_false, mul_zero, zero_mul, sub_zero, add_zero] <;> simp
    | true =>
      have h1 := part k hk 1 (by simp [parts])
      apply Complex.ext <;> simp only [cval, h0, h1, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, if_true, mul_zero, zero_mul, sub_zero, add_zero] <;> simp
  have grid : ∀ c ∈ Finset.Ico a b, OnGrid (q.1 i c) := by
    intro c hc
    have hc' := Finset.mem_Ico.1 hc
    have f := form (c - a) (by omega)
    rw [show a + (c - a) = c by omega] at f
    refine ⟨D.integer 90 (i - i0) ((c - a) * parts cx + 0),
      if cx then D.integer 90 (i - i0) ((c - a) * parts cx + 1) else 0, ?_, ?_⟩
    · rw [f, Complex.re_mul_ofReal]; rfl
    · rw [f, Complex.im_mul_ofReal]
      cases cx <;> simp [cval]
  -- the norm
  rw [e90] at restOk
  obtain ⟨⟨-, -, nf, n0⟩, -, -, -, squares, top, -⟩ := restOk
  have sum : ∑ c ∈ Finset.Ico a b, ‖q.1 i c‖ ^ 2 =
      (∑ p ∈ Finset.range D.n_vals, (D.integer 90 (i - i0) p : ℝ) ^ 2) * ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, nv, sum_by_parts cx (fun p => (D.integer 90 (i - i0) p : ℝ) ^ 2),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [form k (Finset.mem_range.1 hk), norm_mul, mul_pow, norm_cval_sq, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have first : ∑ c ∈ Finset.Ico a b, ‖q.1 i c‖ ^ 2 ≤ ((q.2 i).val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2 := by
    rw [sum, mul_pow, norm i hi]
    exact mul_le_mul_of_nonneg_right squares (sq_nonneg _)
  refine ⟨grid, first.trans ?_, by rw [norm i hi]; exact nf, by rw [norm i hi]; exact n0, first⟩
  rw [norm i hi, mul_pow]
  refine (mul_le_mul_of_nonneg_right top (sq_nonneg _)).trans (le_of_eq ?_)
  norm_num

/-- The form `rest_run` (`Audit/Common/SweepLink.lean`) asks for. -/
theorem quantRun_quantised_true (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx) :
    Quantised (fun _ => True) (quantRun M cx r) := fun i0 i1 a b q hq i hi =>
  have h := quantRun_quantised M run i0 i1 a b q hq i hi
  ⟨fun _ _ => trivial, h.2⟩

/-- **The factor that the quantising call makes**: the rows written back, 0 behind their length, are on the grid with
the integers whose residues are stored (`gridA` of `residual_entries`; `okA` is `IntegersCall.factorOk`). -/
theorem quant_grid (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx)
    {g : RowIntegerArgs} {beforeR : RowArrays} {beforeN : Norms} {beforeQ : Rests} {aN : Norms} {aR : RowArrays}
    {aQ : Rests} (call : IntegersCall M cx r g beforeR beforeN beforeQ aN aR aQ) (quantise : g.quantise = true)
    (plain : g.conj = false) :
    Grid90 cx g.inner_padded g.n_rows (to_integers.ints cx g (g.rows cx beforeR))
      (rawRows cx g (g.rows cx aR)) := by
  have t := call.toRun run
  have rows := (to_integers.contract M t.bits_range t.words t.padded t.length t.layout t.exps t.tables
    t.channel_stride t.channels_apart t.normsRun t.integersRun t.restsRun t.same_exp t.no_report).2
  intro i hi k _
  obtain ⟨-, -, -, -, -, quantised, -⟩ := rows i hi
  have e90 : g.row_exp i = 90 := call.row_exp i hi
  have new := (quantised quantise (Or.inr (by rw [e90]; norm_num))).1
  set D := g.rows cx beforeR with hD
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  have e0 : ∀ p, D.e p = 0 := fun p => by
    change inner_e (if cx then 1 else 0) g.inner_exp g.inner_sign p = 0
    simp [inner_e, call.inner]
  have pos : ∀ c < parts cx, (k * parts cx + c) / parts cx = k ∧ (k * parts cx + c) % parts cx = c := by
    intro c hc
    cases cx
    · obtain rfl : c = 0 := by simpa [parts] using hc
      simp [parts, Nat.mod_one]
    · have : c < 2 := hc
      simp only [parts, if_true]
      omega
  have ints : ∀ c < parts cx, to_integers.ints cx g D i (k * parts cx + c) =
      if k < g.n_inner then D.integer 90 i (k * parts cx + c) else 0 := by
    intro c hc
    unfold to_integers.ints stored_integer
    rw [(pos c hc).1, (pos c hc).2, e90, plain]
    simp [hc]
  unfold rawRows
  split_ifs with inside
  swap
  · have z : (cval cx fun c => (to_integers.ints cx g D i (k * parts cx + c) : ℝ)) = 0 := by
      have h0 := ints 0 P0
      rw [add_zero, if_neg inside] at h0
      cases cx with
      | false => apply Complex.ext <;> simp [cval, h0]
      | true =>
        have h1 := ints 1 (by simp [parts])
        rw [if_neg inside] at h1
        apply Complex.ext <;> simp [cval, h0, h1]
    rw [z, zero_mul]
  have part : ∀ c < parts cx, (g.rows cx aR).x i (k * parts cx + c) =
      (to_integers.ints cx g D i (k * parts cx + c) : ℝ) * (2 : ℝ) ^ (-90 : ℤ) := by
    intro c hc
    have lt : k * parts cx + c < D.n_vals := by
      change k * parts cx + c < g.n_inner * parts cx
      calc k * parts cx + c < (k + 1) * parts cx := by rw [Nat.succ_mul]; omega
        _ ≤ g.n_inner * parts cx := Nat.mul_le_mul_right _ inside
    rw [(new _ lt).2, e90, e0, sub_zero, ints c hc, if_pos inside]
  have h0 := part 0 P0
  rw [add_zero] at h0
  cases cx with
  | false =>
    apply Complex.ext <;> simp only [cval, h0, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Bool.false_eq_true, if_false, mul_zero, zero_mul, sub_zero, add_zero] <;> simp
  | true =>
    have h1 := part 1 (by simp [parts])
    apply Complex.ext <;> simp only [cval, h0, h1, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, if_true, mul_zero, zero_mul, sub_zero, add_zero] <;> simp

/-- `quantRun` has results. No row, so this shows only that the facts of the call do not contradict each other. -/
example (M : ArithModel) : ∃ (r : List (ℕ × ℕ)) (q : (ℕ → ℕ → ℂ) × (ℕ → Float64Val)),
    r ∈ choose_moduli 180 false ∧ q ∈ quantRun M false r 0 0 0 1 := by
  obtain ⟨r, run⟩ := plan_exists false
  let g : RowIntegerArgs := ⟨1, 0, 1, 128, fun _ => 90, none, 1, false, true, 0, false, false⟩
  let beforeR : RowArrays := exampleArrays
  let beforeN : Norms := ⟨fun _ => .nan, none, False⟩
  let beforeQ : Rests := ⟨fun _ => .nan, fun _ => .nan, False⟩
  let aN := row_norms_by_warp M (g.rows false beforeR) 0 0 90 beforeN
  obtain ⟨aR, integers⟩ := row_integers.exists_result M false 3 g (basisOf M 180 false r 3) ((g.n_rows + 3) / 4)
    ((g.inner_padded + 511) / 512) beforeR
  let aQ := row_rests M aR.partial_ ((g.inner_padded + 511) / 512) g.n_rows ((g.n_rows + 127) / 128) aN.norm
    g.row_exp 90 beforeQ
  refine ⟨r, (fun _ _ => 0, fun _ => float64Zero), run, g, beforeR, beforeN, beforeQ, aN, aR, aQ,
    ?_, rfl, rfl, rfl, rfl, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  exact
    { padded := dvd_refl 128
      length := by simp [g]
      layout := by simp [g, parts]
      inner := rfl
      row_exp := fun i hi => absurd hi (Nat.not_lt_zero i)
      channels := rfl
      stride := by simp [g]
      normsRun := Or.inl ⟨0, le_refl _, rfl⟩
      integersRun := integers
      restsRun := rfl
      given := by simp only [aN, row_norms_by_warp_def, beforeN]; rfl
      no_report := ⟨by
          simp only [aN, row_norms_by_warp_def]
          rintro ⟨i, w, -⟩
          exact Nat.not_lt_zero i w.1,
        by
          simp only [aQ, row_rests_def]
          rintro ⟨i, w, -⟩
          exact Nat.not_lt_zero i w.1⟩ }

end Common.GapSub

#print axioms Common.GapSub.quantRun_quantised
#print axioms Common.GapSub.quantRun_quantised_true
#print axioms Common.GapSub.quant_grid
