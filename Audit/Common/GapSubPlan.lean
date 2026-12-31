import Audit.Common.MatrixCallsLow

/-!
# The plans, moduli and bit counts of the packed elimination, and the rows of the factor on the grid

What the program passes (by reading `elimination/numeric.py`, `elimination/factor.py`, `elimination/stored_forms.py`):

* bits of the factor: `BITS = 90` (`numeric.py:28`, handed over at `:314` and `:322`);
* plan of the residues: `moduli_plan(2 * 90 = 180, cx)` (`factor.py:143, 673`), that is the moduli `r` of
  `choose_moduli(180, cx)`; both factors of a subtraction have 90 bits, so `90 + 90 <= B = 180`;
* words: 3 for `to_integers` and `packed_residues` (`device_struct(3)`), 2 for `crt_tile` and `reconstruct`
  (`device_struct(2)`); `alpha = -1`.
The second plan `moduli_plan(204, cx)` (`factor.py:144`) is used by `panel` only, not by what is proved here.

Proved here, for every list `r` that `choose_moduli(180, cx)` returns (such lists exist):
1. `plan_fits3`, `plan_ok2`: the tables of the program meet the hypotheses of the kernels (from
   `MatrixCallsLow.planOf_fits`, which speaks of a Lean description of `device_struct` made by reading).
2. `IntegersCall.toRun`: a call of `to_integers` of the program with the facts of the call gives the hypotheses of
   `to_integers.contract`.
3. `ResiduesCall.grid`, `grid_norm`: after `residues_of` without report, the rows are on the grid `2^-90`, the
   integers are those whose residues are stored, and each row has norm at most 1.
4. `zero_no_fail`, `zero_digits`: with zero residues `crt_finish` does not report (used by the examples).

Not proved here: that the moduli are 25 real ones, or 20 and 6 (the page's count); that no report is lost
(`Assumptions.md`, section 8, N27 (e)); that a pass has at most 65,536 rows, so that `row_exp` has an entry for each row (`Assumptions.md`,
section 8, N27 (f)). The last two are inside the hypotheses `no_report` and `row_exp`.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Int

namespace Common.GapSub

open arith.residue_product arith.kernels.residue_product arith.MatrixCalls arith.MatrixCallsLong arith.MatrixCallsLow
open arith.kernels.exact_arith (sum_exact)

/-! ## The plan of `moduli_plan(180, cx)` -/

/-- The roots of -1 of the plan for 180 bits. -/
def root90 (cx : Bool) (r : List (ℕ × ℕ)) : ℕ → ℕ := (⟨180, cx, r⟩ : NSOrbit.Rnd2aDefs.ModuliPlan).rootJ

/-- `channel_table` (lines 201-206): the modulus of each channel. -/
def chan90 (r : List (ℕ × ℕ)) : ℕ → ℕ := fun ch => (r.flatMap fun x => List.replicate (x.2 + 1) x.1).getD ch 0

/-- Both lists of moduli of the program exist. -/
theorem plan_exists (cx : Bool) : ∃ r, r ∈ choose_moduli 180 cx := choose_moduli.exists_result (by norm_num) cx

/-- The struct with 3 words, which `to_integers` (90 bits) and `packed_residues` read. -/
theorem plan_fits3 (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx) :
    PlanFits cx 90 (planOf M 180 cx r 3) :=
  planOf_fits M (bits := 90) run (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The struct with 2 words, which `crt_tile` and `reconstruct` read. -/
theorem plan_ok2 (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx) :
    PlanOk cx (basisOf M 180 cx r 2) (root90 cx r) 180 (chan90 r) :=
  (planOf_fits M (bits := 40) run (by norm_num) (by norm_num) (by norm_num) (by norm_num)).ok

/-! ## Zero residues give no report -/

private lemma r0 (M : ArithModel) : roundRNVal M.rn M.rn_mem 0 = float64Zero := by
  rw [roundRNVal_eq_self M isFloat64_zero]; rfl

private lemma fma0 (M : ArithModel) {b : Float64Val} (hb : b.IsFin) :
    M.fma_rn float64Zero b float64Zero = float64Zero := by
  rw [fma_rn_finite M isFin_float64Zero hb isFin_float64Zero, val_float64Zero, zero_mul, zero_add, r0]

private lemma mul0 (M : ArithModel) {b : Float64Val} (hb : b.IsFin) : M.mul_rn float64Zero b = float64Zero := by
  rw [mul_rn_finite M isFin_float64Zero hb, val_float64Zero, zero_mul, r0]

/-- With a variable exponent, so that nothing tries to compute the power. -/
private lemma mul_pow0 (M : ArithModel) {e : ℤ} (low : -1022 ≤ e) (high : e ≤ 1023) :
    M.mul_rn float64Zero (pow2i e) = float64Zero :=
  mul0 M (arith.kernels.residue_product.pow2i_val low high).1

private lemma add0 (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero := by
  rw [add_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, add_zero, r0]

private lemma sub0 (M : ArithModel) : M.sub_rn float64Zero float64Zero = float64Zero := by
  rw [sub_rn_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, sub_zero, r0]

private lemma neg0 : float64Zero.neg = float64Zero :=
  eq_of_isFin_val (isFin_neg_iff.2 isFin_float64Zero) isFin_float64Zero
    (show float64Zero.neg.val = float64Zero.val by rw [val_neg, val_float64Zero, neg_zero])

private lemma rint0 : rint float64Zero = float64Zero := by
  have e : float64Zero = .finite 0 isFloat64_zero := rfl
  rw [e, rint_finite]
  have z : rintZ 0 = 0 := by simpa using rintZ_intCast 0
  simp only [z, Int.cast_zero]

private lemma push0 (M : ArithModel) : push_triple M float64Zero float64Zero float64Zero float64Zero =
    (float64Zero, float64Zero, float64Zero) := by
  have sum : sum_exact M float64Zero float64Zero = (float64Zero, float64Zero) := by
    rw [arith.kernels.exact_arith.sum_exact_def]
    simp only [add0, sub0]
  unfold push_triple
  simp only [sum, add0]

/-- `crt_finish` with all digits 0 does not report: the quotient and the leading sum are 0. -/
lemma zero_no_fail (M : ArithModel) {L : ℕ} (L2 : 2 ≤ L) (L7 : L ≤ 7) {a : ℕ → Float64Val}
    (za : ∀ l, a l = float64Zero) {basis : ModPlan} (prod : ∀ l < L, (basis.prod_digits l).IsFin)
    (quot : basis.quot1.IsFin ∧ basis.quot2.IsFin ∧ basis.quot3.IsFin)
    {bound sc1 sc2 c_hi c_lo : Float64Val} (le : Float64Val.le float64Zero bound) :
    ¬(crt_finish M L a basis bound sc1 sc2 c_hi c_lo).fail := by
  have a0 : a = fun _ => float64Zero := funext za
  subst a0
  have q : crt_q M L (fun _ => float64Zero) basis = float64Zero := by
    unfold crt_q
    dsimp only
    have below : (if 2 < L then M.mul_rn float64Zero basis.quot3 else float64Zero) = float64Zero := by
      split_ifs
      · exact mul0 M quot.2.2
      · rfl
    rw [below, fma0 M quot.2.1, fma0 M quot.1, rint0]
  have b : crt_digits M L (fun _ => float64Zero) basis = fun _ => float64Zero := by
    obtain ⟨p38, -⟩ := arith.kernels.residue_product.pow2i_val (e := -38) (by norm_num) (by norm_num)
    obtain ⟨P38, -⟩ := arith.kernels.residue_product.pow2i_val (e := 38) (by norm_num) (by norm_num)
    have start : (fun l => if l < L then M.fma_rn float64Zero (basis.prod_digits l) float64Zero else float64Zero)
        = fun _ => float64Zero := by
      funext l
      split_ifs with h
      · exact fma0 M (prod l h)
      · rfl
    have carry : ∀ l, crt_carry M (fun _ => float64Zero) l = fun _ => float64Zero := by
      intro l
      unfold crt_carry
      simp only [mul0 M p38, rint0, neg0, fma0 M P38, add0]
      funext x
      simp only [Function.update_apply, ite_self]
    have fold : ∀ s : List ℕ, s.foldl (crt_carry M) (fun _ => float64Zero) = fun _ => float64Zero := by
      intro s
      induction s with
      | nil => rfl
      | cons x s ih => rw [List.foldl_cons, carry x, ih]
    unfold crt_digits
    simp only [q, neg0, start, fold]
  have lead : crt_leading M L (fun _ => float64Zero) = (float64Zero, float64Zero, float64Zero) := by
    have at_ : ∀ l : ℕ, l < 7 → M.mul_rn float64Zero (pow2i (38 * (l : ℤ))) = float64Zero :=
      fun l hl => mul_pow0 M (by omega) (by omega)
    have fold : ∀ s : List ℕ, (∀ l ∈ s, l < 7) → s.foldl
        (fun t (l : ℕ) => push_triple M (M.mul_rn float64Zero (pow2i (38 * (l : ℤ)))) t.1 t.2.1 t.2.2)
        (float64Zero, float64Zero, float64Zero) = (float64Zero, float64Zero, float64Zero) := by
      intro s
      induction s with
      | nil => intro _; rfl
      | cons x s ih =>
        intro h
        rw [List.foldl_cons, at_ x (h x List.mem_cons_self)]
        dsimp only
        rw [push0]
        exact ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    unfold crt_leading
    rw [at_ (L - 1) (by omega)]
    refine fold _ fun l hl => ?_
    have := List.mem_range.1 (List.mem_reverse.1 hl)
    omega
  rw [crt_finish_def]
  simp only [q, b, lead]
  rw [not_or, not_not, not_not]
  have z : float64Zero.abs = float64Zero :=
    eq_of_isFin_val (isFin_abs_iff.2 isFin_float64Zero) isFin_float64Zero
      (show float64Zero.abs.val = float64Zero.val by rw [val_abs, val_float64Zero, abs_zero])
  rw [z]
  refine ⟨?_, le⟩
  obtain ⟨p15, v15⟩ := arith.kernels.residue_product.pow2i_val (e := 15) (by norm_num) (by norm_num)
  revert p15 v15
  cases pow2i 15 with
  | finite t ht =>
    intro _ v15
    change (0 : ℝ) < t
    change t = 2 ^ (15 : ℤ) at v15
    rw [v15]; positivity
  | posInf => exact fun f => f.elim
  | negInf => exact fun f => f.elim
  | nan => exact fun f => f.elim

/-- Real residues that are all 0 give digits that are all 0. -/
lemma zero_digits (M : ArithModel) {L V : ℕ} {res : ℤ → BitVec 8} {p chan_stride : ℤ} {basis : ModPlan}
    {root : ℕ → ℕ} (tables : CrtTables false L basis root) (V4 : V ≤ 4)
    (bytes : ∀ m < basis.n_mod, ∀ v < V, entry_byte res p chan_stride basis m 0 v = 0)
    {v : ℕ} (hv : v < V) (l : ℕ) :
    accumulate_digits M L false V (fun _ _ _ => float64Zero) res p chan_stride basis v 0 l = float64Zero := by
  by_cases hl : l < L
  swap
  · have con := accumulate_digits.contract M (digits := fun _ _ _ => float64Zero) (res := res) (p := p)
      (chan_stride := chan_stride) tables (V := V) (by simpa [parts] using V4) (fun _ _ _ => rfl) rfl
    exact con.1 v 0 l fun h => hl h.2.2
  have ex : ∀ m, ∃ w : ℕ, m < basis.n_mod → ∀ l < L, basis.crt_re m l = exactly (digit38 w l) := by
    intro m
    by_cases hm : m < basis.n_mod
    · obtain ⟨w, -, h, -⟩ := tables.weights m hm 0 (by simp [parts])
      exact ⟨w, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose w hw using ex
  have small : ∀ m < basis.n_mod, BytesSmall false res p chan_stride basis m v := by
    intro m hm c' hc'
    obtain rfl : c' = 0 := by simpa [n_channels] using hc'
    rw [bytes m hm v hv]
    exact tables.positive m hm
  obtain ⟨-, fin, val⟩ := accumulate_digits_exact M (V := V) (res := res) (p := p) (chan_stride := chan_stride)
    (digits := fun _ _ _ => float64Zero) tables (fun _ _ _ => rfl) hv (show 0 < parts false by simp [parts]) small
    (w := w) (fun m hm l hl => by simpa using hw m hm l hl) hl
  refine eq_of_isFin_val fin isFin_float64Zero (show Float64Val.val _ = float64Zero.val from ?_)
  have z : ∑ m ∈ Finset.range basis.n_mod,
      (coefficient false res p chan_stride basis m v 0).toNat * digit38 (w m) l = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coefficient_real, if_pos (show v < 4 by omega), bytes m (Finset.mem_range.1 hm) v hv, zero_mul]
  rw [val, z, Nat.cast_zero, val_float64Zero]

/-! ## A call of `to_integers` of the program -/

/-- The facts of one call of `to_integers` of the packed elimination: 90 bits, the plan of `moduli_plan(180, cx)`, the
row exponents given (`row_exp` of `TileElimination`, all 90, `factor.py:148`), no inner exponents, residues wanted.

Suppliers. `padded`, `length`, `layout`, `stride`, the three runs, `channels`, `inner`, `given`: the code of
`to_integers` (`arith/residue_product.py:368-413`; sizes of the arrays it makes). `row_exp`: `factor.py:148, 170`; it
needs at most 65,536 rows (**Assumptions.md, section 8, N27 (f)**). `no_report`: the test of the fault word (**Assumptions.md, section 8, N27 (e)**). -/
structure IntegersCall (M : ArithModel) (cx : Bool) (r : List (ℕ × ℕ)) (g : RowIntegerArgs) (beforeR : RowArrays)
    (beforeN : Norms) (beforeQ : Rests) (aN : Norms) (aR : RowArrays) (aQ : Rests) : Prop where
  padded : 128 ∣ g.inner_padded
  length : g.n_inner ≤ g.inner_padded
  layout : ((g.n_inner * parts cx : ℕ) : ℤ) ≤ g.ld
  inner : g.inner_exp = none
  row_exp : ∀ i < g.n_rows, g.row_exp i = 90
  channels : g.no_channels = false
  stride : (4 : ℤ) ∣ g.chan_stride ∧ (g.n_rows : ℤ) * g.inner_padded ≤ g.chan_stride
  normsRun : (∃ blocks, g.n_rows ≤ blocks * 4 ∧
      row_norms_by_warp M (g.rows cx beforeR) g.n_rows blocks 90 beforeN = aN) ∨
    aN ∈ row_norms_by_block M (g.rows cx beforeR) g.n_rows 90 beforeN
  integersRun : aR ∈ row_integers M cx 3 g (basisOf M 180 cx r 3) ((g.n_rows + 3) / 4)
    ((g.inner_padded + 511) / 512) beforeR
  restsRun : row_rests M aR.partial_ ((g.inner_padded + 511) / 512) g.n_rows ((g.n_rows + 127) / 128) aN.norm
    g.row_exp 90 beforeQ = aQ
  given : aN.row_exp = none
  no_report : ¬aN.fault ∧ ¬aQ.fault

/-- The plan, the bit count and the facts of the call give the assumptions of `to_integers.contract`. -/
theorem IntegersCall.toRun {M : ArithModel} {cx : Bool} {r : List (ℕ × ℕ)} {g : RowIntegerArgs}
    {beforeR : RowArrays} {beforeN : Norms} {beforeQ : Rests} {aN : Norms} {aR : RowArrays} {aQ : Rests}
    (run : r ∈ choose_moduli 180 cx) (h : IntegersCall M cx r g beforeR beforeN beforeQ aN aR aQ) :
    ToIntegersRun M cx g (basisOf M 180 cx r 3) (root90 cx r) 90 beforeR beforeN beforeQ aN aR aQ :=
  { bits_range := ⟨by norm_num, by norm_num⟩
    words := (plan_fits3 M run).words
    padded := h.padded
    length := h.length
    layout := h.layout
    exps := fun a _ => by simp [Rows.e, RowIntegerArgs.rows, inner_e, h.inner]
    tables := fun _ => (plan_fits3 M run).tables
    channel_stride := h.stride
    channels_apart := (plan_fits3 M run).apart
    normsRun := h.normsRun
    integersRun := h.integersRun
    restsRun := h.restsRun
    same_exp := fun e he => by rw [h.given] at he; cases he
    no_report := h.no_report }

/-- A call of `residues_of` without report (`factor.py:165-175`): the call of `to_integers` and the test of line 172,
every `rest` is 0. -/
structure ResiduesCall (M : ArithModel) (cx : Bool) (r : List (ℕ × ℕ)) (g : RowIntegerArgs) (beforeR : RowArrays)
    (beforeN : Norms) (beforeQ : Rests) (aN : Norms) (aR : RowArrays) (aQ : Rests) : Prop
    extends IntegersCall M cx r g beforeR beforeN beforeQ aN aR aQ where
  tested : ∀ i < g.n_rows, (aQ.rest i).IsFin ∧ (aQ.rest i).val = 0

/-- The rows `F` are the integers `N` (both parts of an entry one after the other) times `2^-90`. -/
def Grid90 (cx : Bool) (K n : ℕ) (N : ℕ → ℕ → ℤ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∀ i < n, ∀ k < K, F i k = (cval cx fun c => (N i (k * parts cx + c) : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ)

lemma norm_cval_sq (cx : Bool) (f : ℕ → ℝ) : ‖cval cx f‖ ^ 2 = ∑ c ∈ Finset.range (parts cx), f c ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases cx <;> simp [cval, parts, Finset.sum_range_succ, pow_two]

lemma sum_by_parts (cx : Bool) (f : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (n * parts cx), f a =
      ∑ k ∈ Finset.range n, ∑ c ∈ Finset.range (parts cx), f (k * parts cx + c) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- Rows on the grid whose integer rows are at most `int_norm <= 2^90` have norm at most 1. -/
lemma grid_norm {cx : Bool} {basis : ModPlan} {root : ℕ → ℕ} {K n : ℕ} {A : Factor} {N : ℕ → ℕ → ℤ}
    {F : ℕ → ℕ → ℂ} (ok : FactorOk cx basis root K n 90 A N) (grid : Grid90 cx K n N F) {i : ℕ} (hi : i < n) :
    ∑ k ∈ Finset.range K, ‖F i k‖ ^ 2 ≤ ((A.int_norm i).val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2 ∧
    ∑ k ∈ Finset.range K, ‖F i k‖ ^ 2 ≤ 1 := by
  have each : ∀ k < K, ‖F i k‖ ^ 2 =
      (∑ c ∈ Finset.range (parts cx), (N i (k * parts cx + c) : ℝ) ^ 2) * ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 := by
    intro k hk
    rw [grid i hi k hk, norm_mul, mul_pow, norm_cval_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have sum : ∑ k ∈ Finset.range K, ‖F i k‖ ^ 2 =
      (∑ p ∈ Finset.range (K * parts cx), (N i p : ℝ) ^ 2) * ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 := by
    rw [Finset.sum_congr rfl fun k hk => each k (Finset.mem_range.1 hk), ← Finset.sum_mul,
      sum_by_parts cx (fun p => (N i p : ℝ) ^ 2)]
  have first : ∑ k ∈ Finset.range K, ‖F i k‖ ^ 2 ≤ ((A.int_norm i).val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2 := by
    rw [sum, mul_pow]
    exact mul_le_mul_of_nonneg_right (ok.norm i hi) (sq_nonneg _)
  refine ⟨first, first.trans ?_⟩
  obtain ⟨-, i0, top⟩ := ok.int_norm i hi
  have e : (2 : ℝ) ^ (90 : ℕ) * (2 : ℝ) ^ (-90 : ℤ) = 1 := by norm_num
  have le : (A.int_norm i).val * (2 : ℝ) ^ (-90 : ℤ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right top (by positivity)).trans_eq e
  exact pow_le_one₀ (mul_nonneg i0 (by positivity)) le

/-- What `crt_tile` reads of the factor that `to_integers` made, with the struct of 2 words. -/
theorem IntegersCall.factorOk {M : ArithModel} {cx : Bool} {r : List (ℕ × ℕ)} {g : RowIntegerArgs}
    {beforeR : RowArrays} {beforeN : Norms} {beforeQ : Rests} {aN : Norms} {aR : RowArrays} {aQ : Rests}
    (run : r ∈ choose_moduli 180 cx) (h : IntegersCall M cx r g beforeR beforeN beforeQ aN aR aQ) :
    FactorOk cx (basisOf M 180 cx r 2) (root90 cx r) g.inner_padded g.n_rows 90 (to_integers.factor_of g aR aQ)
      (to_integers.ints cx g (g.rows cx beforeR)) := by
  have f := (to_integers.factor M (h.toRun run) h.channels).1
  exact ⟨f.residues, f.norm, f.int_norm, f.exps⟩

/-- **`residues_of` without report**: the rows that were given are on the grid. `entries` are the numbers `h + l` of
the rows (conjugated if `conj`), 0 behind the length of a row. -/
theorem ResiduesCall.grid {M : ArithModel} {cx : Bool} {r : List (ℕ × ℕ)} {g : RowIntegerArgs}
    {beforeR : RowArrays} {beforeN : Norms} {beforeQ : Rests} {aN : Norms} {aR : RowArrays} {aQ : Rests}
    (run : r ∈ choose_moduli 180 cx) (h : ResiduesCall M cx r g beforeR beforeN beforeQ aN aR aQ) :
    Grid90 cx g.inner_padded g.n_rows (to_integers.ints cx g (g.rows cx beforeR))
      (to_integers.entries cx g (g.rows cx beforeR)) := by
  have near := (to_integers.factor M (h.toIntegersCall.toRun run) h.channels).2.1
  intro i hi k hk
  have zero := (h.tested i hi).2
  have s := near.x_rest i hi
  rw [zero, zero_pow two_ne_zero] at s
  have one := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
    (le_antisymm s (Finset.sum_nonneg fun _ _ => sq_nonneg _)) k (Finset.mem_range.2 hk)
  have p0 : to_integers.inner g k = 0 := by simp [to_integers.inner, inner_e, h.inner]
  rw [p0, zpow_zero, mul_one, pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at one
  rw [one]
  unfold arith.residue_product.grid
  change _ * (((2 : ℝ) ^ (-g.row_exp i - to_integers.inner g k) : ℝ) : ℂ) = _
  rw [p0, h.row_exp i hi, sub_zero]

/-- The hypotheses of `ResiduesCall` can hold together. No row, so this shows only that the facts of the call do not
contradict each other. A run of `to_integers` without report on rows that are not 0 is shown nowhere in Lean. -/
example (M : ArithModel) : ∃ (r : List (ℕ × ℕ)) (g : RowIntegerArgs) (beforeR : RowArrays) (beforeN : Norms)
    (beforeQ : Rests) (aN : Norms) (aR : RowArrays) (aQ : Rests), r ∈ choose_moduli 180 false ∧
    ResiduesCall M false r g beforeR beforeN beforeQ aN aR aQ := by
  obtain ⟨r, run⟩ := plan_exists false
  let g : RowIntegerArgs := ⟨1, 0, 1, 128, fun _ => 90, none, 1, false, false, 0, false, false⟩
  let beforeR : RowArrays := exampleArrays
  let beforeN : Norms := ⟨fun _ => .nan, none, False⟩
  let beforeQ : Rests := ⟨fun _ => .nan, fun _ => .nan, False⟩
  let aN := row_norms_by_warp M (g.rows false beforeR) 0 0 90 beforeN
  obtain ⟨aR, integers⟩ := row_integers.exists_result M false 3 g (basisOf M 180 false r 3) ((g.n_rows + 3) / 4)
    ((g.inner_padded + 511) / 512) beforeR
  let aQ := row_rests M aR.partial_ ((g.inner_padded + 511) / 512) g.n_rows ((g.n_rows + 127) / 128) aN.norm
    g.row_exp 90 beforeQ
  refine ⟨r, g, beforeR, beforeN, beforeQ, aN, aR, aQ, run, ?_⟩
  refine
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
          exact Nat.not_lt_zero i w.1⟩
      tested := fun i hi => absurd hi (Nat.not_lt_zero i) }

end Common.GapSub

#print axioms Common.GapSub.plan_fits3
#print axioms Common.GapSub.zero_no_fail
#print axioms Common.GapSub.zero_digits
#print axioms Common.GapSub.ResiduesCall.grid
#print axioms Common.GapSub.grid_norm
#print axioms Common.GapSub.IntegersCall.factorOk
