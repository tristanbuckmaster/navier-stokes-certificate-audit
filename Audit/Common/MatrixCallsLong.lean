import Audit.Common.MatrixCalls
import Audit.Common.ProductOfIntegers

/-!
# `arith/backends.py`: the long way of the matrix products, and the sum of `evaluate`

Page: `backends.md`. `BallBackend.product` (lines 239-242), `BallBackend.product_nt` (lines 247-287), the long way of
`mm` and `hm` (lines 292-309) and `evaluate` of a sum and a difference (lines 228-229). The names that the list of
functions asks for stand in `Audit/arith/backends.lean`; here are the models and the proofs.

The model of `IntegerOperand` (`arith/balls.py:797-816`) is here: the rows that `to_integers` reads are the words of
the balls, and `rad_norms` is what `row_norms` gives for the radii. Both are part of the definition, by reading.
A product returns its result and a mark: `true` if one of its kernels set a bit in the fault word on the card. With the
mark on, nothing is claimed. A failed test of the program ends a call without a result.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.balls arith.residue_product arith.kernels.residue_product arith.kernels.balls arith.MatrixCalls
open scoped Matrix BigOperators

namespace arith.MatrixCallsLong

/-! ### The tables of moduli -/

/-- What `moduli_plan(2 bits, cx)` hands over. -/
structure Plan where
  basis : ModPlan
  root : ℕ → ℕ
  B : ℕ
  chan_mod : ℕ → ℕ

/-- The table fits factors of `bits` bits. Supplier: `ModuliPlan.__init__` and `device_struct` (page of
`arith/residue_product.py`; `choose_moduli.contract`). -/
structure PlanFits (cx : Bool) (bits : ℕ) (P : Plan) : Prop where
  ok : PlanOk cx P.basis P.root P.B P.chan_mod
  bits_fit : bits + bits ≤ P.B
  words : P.basis.n_words = to_integers.n_words bits
  tables : EmitTables cx P.basis.n_words P.basis P.root
  apart : ∀ m < P.basis.n_mod, ∀ m' < P.basis.n_mod, m ≠ m' →
    P.basis.chan0 m + n_channels cx (P.basis.kind m) ≤ P.basis.chan0 m' ∨
    P.basis.chan0 m' + n_channels cx (P.basis.kind m') ≤ P.basis.chan0 m

/-- The object `BallBackend`: the number of bits, the switch `sharp`, and the tables that its calls ask for. -/
structure Backend where
  bits : ℕ
  sharp : Bool
  /-- `moduli_plan(2 bits, complex)` -/
  plan : Bool → Plan
  /-- `moduli_plan(80, 0)` of the second product of `ball_product_sharp` -/
  plan40 : Plan

/-- Supplier: the callers make the object with 64, 80 or 100 bits (page of `arith/backends.py`, `product_nt`); the
tables as in `PlanFits`. -/
structure BackendFits (S : Backend) : Prop where
  bits_range : 24 ≤ S.bits ∧ S.bits ≤ 124
  plan : ∀ cx, PlanFits cx S.bits (S.plan cx)
  plan40 : PlanFits false 40 S.plan40

/-! ### One call of `to_integers` -/

/-- The arrays of one call of `to_integers`. -/
structure Call where
  g : RowIntegerArgs
  beforeR : RowArrays
  beforeN : Norms
  beforeQ : Rests
  aN : Norms
  aR : RowArrays
  aQ : Rests

/-- A kernel of the call set a bit. -/
def Call.fault (o : Call) : Prop := o.aN.fault ∨ o.aQ.fault

/-- The factor as the products read it. -/
def Call.factor (o : Call) : Factor := to_integers.factor_of o.g o.aR o.aQ

/-- `ceil(L / 128) * 128`, the padded length of the rows. -/
def padded (L : ℕ) : ℕ := (L + 127) / 128 * 128

/-- `ceil(m / 256) * 256`, the padded number of rows. -/
def paddedRows (m : ℕ) : ℕ := (m + 255) / 256 * 256

/-- The word of part `c` of a stored number. -/
def part : (k : Kind) → NumOf k → ℕ → Float64Val
  | .real, x, _ => (x : Float64Val)
  | .complex, z, c => if c = 0 then (z : ComplexF).1 else (z : ComplexF).2

/-- `to_integers` (`arith/residue_product.py:368-413`, by reading) on the rows with the high words `hi` and the low
words `lo`, with `bits` bits and the table `P`; no inner exponents, not `conj`, not `quantise`, exponents made. -/
structure CallOf (M : ArithModel) (P : Plan) (bits : ℕ) {k : Kind} {m L : ℕ} (hi : Arr k m L)
    (lo : Option (Arr k m L)) (o : Call) : Prop where
  n_rows : o.g.n_rows = m
  n_inner : o.g.n_inner = L
  inner_padded : o.g.inner_padded = padded L
  chan_stride : o.g.chan_stride = ((paddedRows m * padded L : ℕ) : ℤ)
  layout : ((L * parts (complexKind k) : ℕ) : ℤ) ≤ o.g.ld
  inner_exp : o.g.inner_exp = none
  conj : o.g.conj = false
  quantise : o.g.quantise = false
  channels : o.g.no_channels = false
  has_lo : o.g.has_lo = lo.isSome
  high : ∀ (i : Fin m) (j : Fin L), ∀ c < parts (complexKind k),
    o.beforeR.hi (((i : ℕ) : ℤ) * o.g.ld + (((j : ℕ) * parts (complexKind k) + c : ℕ) : ℤ)) = part k (hi i j) c
  low : ∀ l, lo = some l → ∀ (i : Fin m) (j : Fin L), ∀ c < parts (complexKind k),
    o.beforeR.lo (((i : ℕ) : ℤ) * o.g.ld + (((j : ℕ) * parts (complexKind k) + c : ℕ) : ℤ)) = part k (l i j) c
  exps_made : o.beforeN.row_exp.isSome
  normsRun : (∃ blocks, o.g.n_rows ≤ blocks * 4 ∧
      row_norms_by_warp M (o.g.rows (complexKind k) o.beforeR) o.g.n_rows blocks bits o.beforeN = o.aN) ∨
    o.aN ∈ row_norms_by_block M (o.g.rows (complexKind k) o.beforeR) o.g.n_rows bits o.beforeN
  integersRun : o.aR ∈ row_integers M (complexKind k) P.basis.n_words o.g P.basis ((o.g.n_rows + 3) / 4)
    ((o.g.inner_padded + 511) / 512) o.beforeR
  restsRun : row_rests M o.aR.partial_ ((o.g.inner_padded + 511) / 512) o.g.n_rows ((o.g.n_rows + 127) / 128)
    o.aN.norm o.g.row_exp bits o.beforeQ = o.aQ
  same_exp : ∀ e, o.aN.row_exp = some e → ∀ i < o.g.n_rows, o.g.row_exp i = e i

/-- Any call of `to_integers` on these rows. -/
def toInts (M : ArithModel) (P : Plan) (bits : ℕ) {k : Kind} {m L : ℕ} (hi : Arr k m L) (lo : Option (Arr k m L)) :
    Prog Call :=
  Prog.any (CallOf M P bits hi lo)

/-- `rad_norms` of line 816: `row_norms` of the matrix of the radii. -/
def RadRows (M : ArithModel) {k : Kind} {m L : ℕ} (a : BallMat k m L) (r : ℕ → Float64Val) : Prop :=
  ∃ (D : Rows) (before after : Norms), D.lo = none ∧ D.n_vals = L ∧ D.inner_exp = none ∧
    (∀ (i : Fin m) (j : Fin L), D.high i j = (a i j).rad) ∧
    ((∃ blocks, m ≤ blocks * 4 ∧ row_norms_by_warp M D m blocks 0 before = after) ∨
      after ∈ row_norms_by_block M D m 0 before) ∧ r = after.norm

/-- An operand of the integer products: the ball matrix, its integers and `rad_norms`. -/
structure IntOperand (k : Kind) (m L : ℕ) where
  ball : BallMat k m L
  call : Call
  radNorms : ℕ → Float64Val

/-- `IntegerOperand(X, bits, residue_plan)`, `arith/balls.py:797-816`, `real` not set. -/
def IntegerOperand (M : ArithModel) (P : Plan) (bits : ℕ) {k : Kind} {m L : ℕ} (a : BallMat k m L) :
    Prog (IntOperand k m L) := do
  let o ← toInts M P bits (fun i j => (a i j).hi) (some fun i j => (a i j).lo)
  let r ← Prog.any (RadRows M a)
  pure ⟨a, o, r⟩

/-! ### What a call of `to_integers` gives -/

private lemma parts_pos (cx : Bool) : 0 < parts cx := by cases cx <;> simp [parts]

private lemma place_lt {L p j c : ℕ} (hj : j < L) (hc : c < p) : j * p + c < L * p := by
  have := Nat.mul_le_mul_right p (show j + 1 ≤ L by omega)
  rw [Nat.add_mul, one_mul] at this
  omega

private lemma cval_part : (k : Kind) → (x : NumOf k) → cval (complexKind k) (fun c => (part k x c).val) = x.val
  | .real, x => by apply Complex.ext <;> simp [cval, complexKind, part, NumOf.val]
  | .complex, z => by apply Complex.ext <;> simp [cval, complexKind, part, NumOf.val, ComplexF.val]

private lemma cval_eq_add {cx : Bool} {f g e : ℕ → ℝ} (h : ∀ c < parts cx, f c = g c + e c) :
    cval cx f = cval cx g + cval cx e := by
  cases cx
  · have h0 := h 0 (by simp [parts])
    apply Complex.ext <;> simp [cval, h0]
  · have h0 := h 0 (by simp [parts])
    have h1 := h 1 (by simp [parts])
    apply Complex.ext <;> simp [cval, h0, h1]

private lemma cval_eq {cx : Bool} {f g : ℕ → ℝ} (h : ∀ c < parts cx, f c = g c) : cval cx f = cval cx g := by
  cases cx
  · have h0 := h 0 (by simp [parts])
    apply Complex.ext <;> simp [cval, h0]
  · have h0 := h 0 (by simp [parts])
    have h1 := h 1 (by simp [parts])
    apply Complex.ext <;> simp [cval, h0, h1]

private lemma isFin_of_part : (k : Kind) → (x : NumOf k) → (∀ c < parts (complexKind k), (part k x c).IsFin) → x.IsFin
  | .real, _, h => h 0 (by simp [complexKind, parts])
  | .complex, _, h => ⟨h 0 (by simp [complexKind, parts]), h 1 (by simp [complexKind, parts])⟩

/-- What a call without a report gives to the products and to `error_bound`. -/
private structure Facts (P : Plan) (bits : ℕ) {k : Kind} {m L : ℕ} (hi : Arr k m L) (lo : Option (Arr k m L))
    (o : Call) : Prop where
  factor : FactorOk (complexKind k) P.basis P.root (padded L) m bits o.factor
    (to_integers.ints (complexKind k) o.g (o.g.rows (complexKind k) o.beforeR))
  near : FactorNear (complexKind k) (padded L) m o.factor
    (to_integers.ints (complexKind k) o.g (o.g.rows (complexKind k) o.beforeR)) o.aN.norm o.aQ.rest (fun _ => 0)
    (to_integers.entries (complexKind k) o.g (o.g.rows (complexKind k) o.beforeR))
  entries : ∀ (i : Fin m) (t : ℕ), to_integers.entries (complexKind k) o.g (o.g.rows (complexKind k) o.beforeR) i t =
    if h : t < L then (hi i ⟨t, h⟩).val + lo.elim 0 (fun l => (l i ⟨t, h⟩).val) else 0
  finite : ∀ (i : Fin m) (j : Fin L), (hi i j).IsFin ∧ ∀ l, lo = some l → (l i j).IsFin
  exps : ∀ i < m, (bits : ℤ) - 349 ≤ o.factor.row_exp i ∧ o.factor.row_exp i ≤ bits + 340

private lemma facts (M : ArithModel) {P : Plan} {bits : ℕ} {k : Kind} {m L : ℕ} {hi : Arr k m L}
    {lo : Option (Arr k m L)} {o : Call} (fit : PlanFits (complexKind k) bits P) (range : 24 ≤ bits ∧ bits ≤ 124)
    (c : CallOf M P bits hi lo o) (ok : ¬o.fault) : Facts P bits hi lo o := by
  have e0 : ∀ a, (o.g.rows (complexKind k) o.beforeR).e a = 0 := by
    intro a
    show inner_e _ o.g.inner_exp _ _ = 0
    rw [c.inner_exp]; rfl
  have nv : (o.g.rows (complexKind k) o.beforeR).n_vals = L * parts (complexKind k) := by
    show o.g.n_inner * _ = _
    rw [c.n_inner]
  have run : ToIntegersRun M (complexKind k) o.g P.basis P.root bits o.beforeR o.beforeN o.beforeQ o.aN o.aR o.aQ :=
    { bits_range := range
      words := fit.words
      padded := by rw [c.inner_padded]; exact Dvd.intro_left _ rfl
      length := by rw [c.n_inner, c.inner_padded]; unfold padded; omega
      layout := by rw [c.n_inner]; exact c.layout
      exps := fun a _ => by rw [e0]; simp
      tables := fun _ => fit.tables
      channel_stride := by
        rw [c.chan_stride, c.n_rows, c.inner_padded]
        constructor
        · have : 4 ∣ paddedRows m := by unfold paddedRows; exact Dvd.dvd.mul_left (by norm_num) _
          exact_mod_cast Dvd.dvd.mul_right this (padded L)
        · exact_mod_cast Nat.mul_le_mul_right (padded L) (show m ≤ paddedRows m by unfold paddedRows; omega)
      channels_apart := fit.apart
      normsRun := c.normsRun
      integersRun := c.integersRun
      restsRun := c.restsRun
      same_exp := c.same_exp
      no_report := not_or.1 ok }
  have norms : NormsOk M (o.g.rows (complexKind k) o.beforeR) o.g.n_rows bits o.beforeN o.aN := by
    have ex : ∀ a < (o.g.rows (complexKind k) o.beforeR).n_vals, |(o.g.rows (complexKind k) o.beforeR).e a| ≤ 1022 :=
      fun a _ => by rw [e0]; simp
    rcases c.normsRun with ⟨blocks, le, r⟩ | r
    · exact row_norms_by_warp.contract M ex le r
    · exact row_norms_by_block.contract M ex r
  have made : o.aN.row_exp.isSome := by rw [norms.2.2.1]; exact c.exps_made
  obtain ⟨f, near, rows⟩ := to_integers.factor M run c.channels
  rw [c.inner_padded, c.n_rows] at f near
  rw [c.n_rows] at rows
  have p0 : to_integers.inner o.g = fun _ => (0 : ℤ) := by
    funext t
    unfold to_integers.inner
    rw [c.inner_exp]; rfl
  rw [p0] at near
  refine ⟨f, near, fun i t => ?_, fun i j => ?_, fun i hi' => (rows i hi').2 made⟩
  · show (if t < o.g.n_inner then cval (complexKind k) (fun c' => (if c' = 1 ∧ o.g.conj = true then -1 else 1) *
      (o.g.rows (complexKind k) o.beforeR).x i (t * parts (complexKind k) + c')) else 0) = _
    rw [c.n_inner]
    split_ifs with h
    swap
    · rfl
    simp only [c.conj, Bool.false_eq_true, and_false, if_false, one_mul]
    have high : ∀ c' < parts (complexKind k), (o.g.rows (complexKind k) o.beforeR).h i
        (t * parts (complexKind k) + c') = (part k (hi i ⟨t, h⟩) c').val := fun c' hc =>
      congrArg Float64Val.val (c.high i ⟨t, h⟩ c' hc)
    cases lo with
    | none =>
      have nolo : (o.g.rows (complexKind k) o.beforeR).lo = none := by
        show (if o.g.has_lo then some _ else none) = none
        rw [c.has_lo]; rfl
      have x : ∀ c' < parts (complexKind k), (o.g.rows (complexKind k) o.beforeR).x i
          (t * parts (complexKind k) + c') = (part k (hi i ⟨t, h⟩) c').val := by
        intro c' hc
        unfold Rows.x Rows.l Rows.low
        rw [nolo, high c' hc]
        exact add_zero _
      rw [cval_eq x, cval_part]
      exact (add_zero _).symm
    | some l =>
      have haslo : (o.g.rows (complexKind k) o.beforeR).lo = some o.beforeR.lo := by
        show (if o.g.has_lo then some _ else none) = some _
        rw [c.has_lo]; rfl
      have x : ∀ c' < parts (complexKind k), (o.g.rows (complexKind k) o.beforeR).x i
          (t * parts (complexKind k) + c') = (part k (hi i ⟨t, h⟩) c').val + (part k (l i ⟨t, h⟩) c').val := by
        intro c' hc
        unfold Rows.x Rows.l Rows.low
        rw [haslo, high c' hc]
        exact congrArg (_ + ·) (congrArg Float64Val.val (c.low l rfl i ⟨t, h⟩ c' hc))
      rw [cval_eq_add x, cval_part, cval_part]
      rfl
  · have fin : ∀ c' < parts (complexKind k),
        (o.g.rows (complexKind k) o.beforeR).finite i ((j : ℕ) * parts (complexKind k) + c') := fun c' hc =>
      (rows i i.isLt).1 _ (by rw [nv]; exact place_lt j.isLt hc)
    refine ⟨isFin_of_part k _ fun c' hc => ?_, fun l el => isFin_of_part k _ fun c' hc => ?_⟩
    · exact c.high i j c' hc ▸ (fin c' hc).1
    · have haslo : (o.g.rows (complexKind k) o.beforeR).lo = some o.beforeR.lo := by
        show (if o.g.has_lo then some _ else none) = some _
        rw [c.has_lo, el]; rfl
      have low : (o.g.rows (complexKind k) o.beforeR).low i =
          some (fun a : ℕ => o.beforeR.lo (((i : ℕ) : ℤ) * o.g.ld + (a : ℤ))) := by
        unfold Rows.low
        rw [haslo]; rfl
      exact c.low l el i j c' hc ▸ (fin c' hc).2 _ low

/-- `rad_norms`: never below 0; where finite, the radii of the row are finite and their squares sum to at most its
square. From `row_norms_by_warp.contract` and `row_norms_by_block.contract`. -/
private lemma radRows_spec (M : ArithModel) {k : Kind} {m L : ℕ} {a : BallMat k m L} {r : ℕ → Float64Val}
    (h : RadRows M a r) (i : Fin m) :
    NonNegOrInf (r i) ∧ ((r i).IsFin → (∀ t, (a i t).rad.IsFin) ∧ ∑ t, (a i t).rad.val ^ 2 ≤ (r i).val ^ 2) := by
  obtain ⟨D, before, after, nolo, nv, noexp, high, run, rfl⟩ := h
  have e0 : ∀ t, D.e t = 0 := by
    intro t
    show inner_e _ D.inner_exp _ _ = 0
    rw [noexp]; rfl
  have norms : NormsOk M D m 0 before after := by
    have ex : ∀ t < D.n_vals, |D.e t| ≤ 1022 := fun t _ => by rw [e0]; simp
    rcases run with ⟨blocks, le, r⟩ | r
    · exact row_norms_by_warp.contract M ex le r
    · exact row_norms_by_block.contract M ex r
  obtain ⟨s, ⟨nn, fin, -⟩, -⟩ := norms.1 i i.isLt
  refine ⟨nn, fun f => ?_⟩
  obtain ⟨finite, sum, -⟩ := fin f
  refine ⟨fun t => high i t ▸ (finite t (by rw [nv]; exact t.isLt)).1, le_trans (le_of_eq ?_) sum⟩
  rw [nv, ← Fin.sum_univ_eq_sum_range (fun t => D.weighted i t) L]
  refine Finset.sum_congr rfl fun t _ => ?_
  have low : D.low i = none := by unfold Rows.low; rw [nolo]; rfl
  have ex : inner_e D.shift D.inner_exp D.inner_sign t = 0 := e0 t
  unfold Rows.weighted weighted_sq
  rw [low, ex, high i t]
  simp [low_val]

/-! ### Calls exist -/

/-- An array that holds part `c` of entry `(i, j)` at place `i L p + j p + c`. -/
private noncomputable def words (k : Kind) {m L : ℕ} (a : Arr k m L) : ℤ → Float64Val := fun x =>
  if h : x.toNat / (L * parts (complexKind k)) < m ∧
      x.toNat % (L * parts (complexKind k)) / parts (complexKind k) < L then
    part k (a ⟨_, h.1⟩ ⟨_, h.2⟩) (x.toNat % (L * parts (complexKind k)) % parts (complexKind k))
  else float64Zero

private lemma words_at (k : Kind) {m L : ℕ} (a : Arr k m L) (i : Fin m) (j : Fin L) (c : ℕ)
    (hc : c < parts (complexKind k)) :
    words k a (((i : ℕ) : ℤ) * ((L * parts (complexKind k) : ℕ) : ℤ) +
      (((j : ℕ) * parts (complexKind k) + c : ℕ) : ℤ)) = part k (a i j) c := by
  set p := parts (complexKind k) with hp
  have p0 : 0 < p := parts_pos _
  have lt : (j : ℕ) * p + c < L * p := place_lt j.isLt hc
  have Lp : 0 < L * p := lt_of_le_of_lt (Nat.zero_le _) lt
  have at_ : (((i : ℕ) : ℤ) * ((L * p : ℕ) : ℤ) + (((j : ℕ) * p + c : ℕ) : ℤ)).toNat =
      (L * p) * (i : ℕ) + ((j : ℕ) * p + c) := by
    rw [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast, Nat.mul_comm (i : ℕ)]
  have eI : ((L * p) * (i : ℕ) + ((j : ℕ) * p + c)) / (L * p) = i := by
    rw [Nat.mul_add_div Lp, Nat.div_eq_of_lt lt, add_zero]
  have eR : ((L * p) * (i : ℕ) + ((j : ℕ) * p + c)) % (L * p) = (j : ℕ) * p + c := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt lt]
  have eJ : ((j : ℕ) * p + c) / p = j := by
    rw [Nat.mul_comm, Nat.mul_add_div p0, Nat.div_eq_of_lt hc, add_zero]
  have eC : ((j : ℕ) * p + c) % p = c := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have key : ∀ x : ℕ, x / (L * p) = i → x % (L * p) / p = j → x % (L * p) % p = c →
      (if h : x / (L * p) < m ∧ x % (L * p) / p < L then
        part k (a ⟨_, h.1⟩ ⟨_, h.2⟩) (x % (L * p) % p) else float64Zero) = part k (a i j) c := by
    intro x h1 h2 h3
    have h : x / (L * p) < m ∧ x % (L * p) / p < L := ⟨by rw [h1]; exact i.isLt, by rw [h2]; exact j.isLt⟩
    rw [dif_pos h, h3]
    have a1 : (⟨x / (L * p), h.1⟩ : Fin m) = i := Fin.ext h1
    have a2 : (⟨x % (L * p) / p, h.2⟩ : Fin L) = j := Fin.ext h2
    rw [a1, a2]
  unfold words
  exact key _ (by rw [at_]; exact eI) (by rw [at_, eR]; exact eJ) (by rw [at_, eR]; exact eC)

private lemma exists_toInts (M : ArithModel) (P : Plan) (bits : ℕ) {k : Kind} {m L : ℕ} (hi : Arr k m L)
    (lo : Option (Arr k m L)) : ∃ o, o ∈ toInts M P bits hi lo := by
  let g0 : RowIntegerArgs :=
    { ld := ((L * parts (complexKind k) : ℕ) : ℤ), n_rows := m, n_inner := L, inner_padded := padded L,
      row_exp := fun _ => 0, inner_exp := none, inner_sign := 1, conj := false, quantise := false,
      chan_stride := ((paddedRows m * padded L : ℕ) : ℤ), no_channels := false, has_lo := lo.isSome }
  let beforeR : RowArrays :=
    { hi := words k hi, lo := lo.elim (fun _ => float64Zero) (words k), out := fun _ => 0,
      partial_ := fun _ => float64Zero }
  let beforeN : Norms := { norm := fun _ => float64Zero, row_exp := some fun _ => 0, fault := False }
  let beforeQ : Rests := { rest := fun _ => float64Zero, int_norm := fun _ => float64Zero, fault := False }
  obtain ⟨aN, hN⟩ := row_norms_by_block.exists_result M (g0.rows (complexKind k) beforeR) m bits beforeN
  have norms := row_norms_by_block.contract M (D := g0.rows (complexKind k) beforeR) (fun a _ => by
    show |(0 : ℤ)| ≤ 1022
    simp) hN
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (show aN.row_exp.isSome by rw [norms.2.2.1]; rfl)
  let g : RowIntegerArgs := { g0 with row_exp := e }
  obtain ⟨aR, hR⟩ := row_integers.exists_result M (complexKind k) P.basis.n_words g P.basis ((m + 3) / 4)
    ((padded L + 511) / 512) beforeR
  refine ⟨⟨g, beforeR, beforeN, beforeQ, aN, aR,
    row_rests M aR.partial_ ((padded L + 511) / 512) m ((m + 127) / 128) aN.norm e bits beforeQ⟩, ?_⟩
  exact
    { n_rows := rfl, n_inner := rfl, inner_padded := rfl, chan_stride := rfl, layout := le_rfl, inner_exp := rfl,
      conj := rfl, quantise := rfl, channels := rfl, has_lo := rfl
      high := fun i j c hc => words_at k hi i j c hc
      low := fun l el i j c hc => by
        show lo.elim (fun _ => float64Zero) (words k) _ = _
        rw [el]; exact words_at k l i j c hc
      exps_made := rfl
      normsRun := Or.inr hN
      integersRun := hR
      restsRun := rfl
      same_exp := fun e' he' i _ => by
        have : some e = some e' := he.symm.trans he'
        cases this; rfl }

private lemma exists_radRows (M : ArithModel) {k : Kind} {m L : ℕ} (a : BallMat k m L) : ∃ r, RadRows M a r := by
  let D : Rows :=
    { hi := words .real (m := m) (L := L) (fun i j => (a i j).rad), lo := none, ld := (L : ℤ), n_vals := L, shift := 0,
      inner_exp := none, inner_sign := 1 }
  let before : Norms := { norm := fun _ => float64Zero, row_exp := none, fault := False }
  obtain ⟨after, run⟩ := row_norms_by_block.exists_result M D m 0 before
  refine ⟨after.norm, D, before, after, rfl, rfl, rfl, fun i j => ?_, Or.inr run, rfl⟩
  have := words_at .real (fun i j => (a i j).rad) i j 0 (by simp [complexKind, parts])
  simpa [D, Rows.high, complexKind, parts, part] using this

/-- There is an operand for every ball matrix. -/
theorem IntegerOperand.exists_result (M : ArithModel) (P : Plan) (bits : ℕ) {k : Kind} {m L : ℕ}
    (a : BallMat k m L) : ∃ o, o ∈ IntegerOperand M P bits a := by
  unfold IntegerOperand
  refine Prog.exists_bind (exists_toInts M P bits _ _) fun o _ => ?_
  refine Prog.exists_bind (exists_radRows M a) fun r _ => ?_
  exact Prog.exists_pure _

private lemma mem_operand {M : ArithModel} {P : Plan} {bits : ℕ} {k : Kind} {m L : ℕ} {a : BallMat k m L}
    {o : IntOperand k m L} (h : o ∈ IntegerOperand M P bits a) :
    o.ball = a ∧ CallOf M P bits (fun i j => (a i j).hi) (some fun i j => (a i j).lo) o.call ∧
      RadRows M a o.radNorms := by
  unfold IntegerOperand toInts at h
  obtain ⟨c, hc, h⟩ := Prog.mem_bind.1 h
  obtain ⟨r, hr, h⟩ := Prog.mem_bind.1 h
  obtain rfl : o = ⟨a, c, r⟩ := h
  exact ⟨rfl, hc, hr⟩

/-! ### `product_of_integers` and `error_bound` on two calls -/

/-- `rp.product_of_integers` on two factors with `alpha = 1` and no `C`; `has_o_lo`: the low words are asked for. The
result: the arrays and the row length of the output. The test of line 419 compares the padded lengths. -/
noncomputable def intProduct (M : ArithModel) (cx : Bool) (P : Plan) (m n : ℕ) (a b : Call) (has_o_lo : Bool) :
    Prog (CrtArrays × ℤ) := do
  Prog.require (a.g.inner_padded = b.g.inner_padded)
  let ld ← Prog.any fun ld : ℤ => ((n * parts cx : ℕ) : ℤ) ≤ ld
  let ld_c ← Prog.any fun _ : ℤ => True
  let has_o_3 ← Prog.any fun _ : Bool => True
  let junk ← Prog.any fun _ : Tile → ℕ → ℕ → ℕ → ℕ => True
  let before ← Prog.any fun _ : CrtArrays => True
  let after ← product_of_integers M cx P.basis P.chan_mod a.g.inner_padded a.factor b.factor m n float64One none none
    ld_c has_o_lo has_o_3 ld false junk before
  pure (after, ld)

/-- `rp.error_bound` of two factors, `alpha = 1`. -/
noncomputable def errorBound (M : ArithModel) (a b : Call) (m n : ℕ) : ErrorBound m n :=
  error_bound M (fun i : Fin m => a.aN.norm i) (fun i => a.aQ.rest i) (fun j : Fin n => b.aN.norm j)
    (fun j => b.aQ.rest j) float64One

private lemma mem_intProduct {M : ArithModel} {cx : Bool} {P : Plan} {m n : ℕ} {a b : Call} {lo : Bool}
    {C : CrtArrays × ℤ} (h : C ∈ intProduct M cx P m n a b lo) :
    ((n * parts cx : ℕ) : ℤ) ≤ C.2 ∧ ∃ ld_c has_o_3 junk before,
      C.1 ∈ product_of_integers M cx P.basis P.chan_mod a.g.inner_padded a.factor b.factor m n float64One none none
        ld_c lo has_o_3 C.2 false junk before := by
  unfold intProduct at h
  obtain ⟨_, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨ld, hld, h⟩ := Prog.mem_bind.1 h
  obtain ⟨ld_c, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨o3, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨junk, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨before, -, h⟩ := Prog.mem_bind.1 h
  obtain ⟨after, run, h⟩ := Prog.mem_bind.1 h
  obtain rfl : C = (after, ld) := h
  exact ⟨hld, ld_c, o3, junk, before, run⟩

private lemma exists_intProduct (M : ArithModel) (cx : Bool) (P : Plan) (m n : ℕ) (a b : Call) (lo : Bool)
    (same : a.g.inner_padded = b.g.inner_padded) : ∃ C, C ∈ intProduct M cx P m n a b lo := by
  have test : float64One.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |float64One.val| = (2 : ℝ) ^ e :=
    ⟨trivial, 0, by norm_num, by norm_num, by simp [float64One, Float64Val.val]⟩
  unfold intProduct
  refine Prog.exists_bind (Prog.exists_require same) fun _ _ => ?_
  refine Prog.exists_bind ⟨((n * parts cx : ℕ) : ℤ), le_refl ((n * parts cx : ℕ) : ℤ)⟩ fun ld _ => ?_
  refine Prog.exists_bind ⟨0, trivial⟩ fun ld_c _ => ?_
  refine Prog.exists_bind ⟨false, trivial⟩ fun o3 _ => ?_
  refine Prog.exists_bind ⟨fun _ _ _ _ => 0, trivial⟩ fun junk _ => ?_
  refine Prog.exists_bind ⟨⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, False⟩, trivial⟩
    fun before _ => ?_
  refine Prog.exists_bind (product_of_integers.exists_result M cx P.basis P.chan_mod a.g.inner_padded a.factor b.factor
    m n test none none ld_c lo o3 ld false junk before) fun after _ => ?_
  exact Prog.exists_pure _

/-- The high words of the product are finite (page of `arith/residue_product.py`, `crt_tile`, point 3), with the
exponents that `to_integers` makes. -/
private lemma high_finite (M : ArithModel) {k : Kind} {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ} {chan_mod : ℕ → ℕ}
    (plan : PlanOk (complexKind k) basis root B chan_mod) {K n_a n_b bits_a bits_b : ℕ} {Fa Fb : Factor}
    {Na Nb : ℕ → ℕ → ℤ} (fa : FactorOk (complexKind k) basis root K n_a bits_a Fa Na)
    (fb : FactorOk (complexKind k) basis root K n_b bits_b Fb Nb) (bits : bits_a + bits_b ≤ B)
    (length : 128 ∣ K ∧ 0 < K) (exps_a : ∀ i < n_a, (bits_a : ℤ) - 349 ≤ Fa.row_exp i)
    (exps_b : ∀ j < n_b, (bits_b : ℤ) - 349 ≤ Fb.row_exp j)
    {ld_c ld_o : ℤ} {lo has_o_3 : Bool} {junk : Tile → ℕ → ℕ → ℕ → ℕ}
    (layout : ((n_b * parts (complexKind k) : ℕ) : ℤ) ≤ ld_o) {before after : CrtArrays}
    (run : after ∈ product_of_integers M (complexKind k) basis chan_mod K Fa Fb n_a n_b float64One none none ld_c lo
      has_o_3 ld_o false junk before)
    (no_report : ¬after.fault) (i : Fin n_a) (j : Fin n_b) : (readEntry k after.o_hi ld_o i j).IsFin := by
  have done := (product_of_integers.contract M plan fa fb bits length layout run no_report).1
  obtain ⟨d, -⟩ := done i i.isLt j j.isLt (fun h => Bool.noConfusion h)
  have fin : ∀ c < parts (complexKind k), (after.o_hi (place (complexKind k) ld_o i j c)).IsFin := by
    intro c hc
    obtain ⟨out, eh, -, -, -, finite_out, -⟩ := d c hc
    have big : |(float64Zero).val| ≤ (2 : ℝ) ^ (1000 : ℤ) := by rw [val_float64Zero, abs_zero]; positivity
    exact eh ▸ finite_out ⟨exps_a i i.isLt, exps_b j j.isLt⟩ isFin_float64Zero isFin_float64Zero big big
  cases k with
  | real => exact fin 0 (by simp [complexKind, parts])
  | complex => exact ⟨fin 0 (by simp [complexKind, parts]), fin 1 (by simp [complexKind, parts])⟩

/-! ### `BallBackend.product`, lines 239-242 -/

/-- What a product concludes for one entry `z` of the result, from the row `a` of the left and the row `b` of the right
factor, which enclose `x` and `y`. -/
structure Entry {L : ℕ} {k₁ k₂ k₃ : Kind} (a : Fin L → BallOf k₁) (b : Fin L → BallOf k₂) (z : BallOf k₃)
    (x y : Fin L → ℂ) : Prop where
  /-- `|l| ≤ u |h|` in each part with finite `h`. -/
  low : (PairOf.mk z.hi z.lo).Low u
  /-- The high words are finite. -/
  high : z.hi.IsFin
  /-- All high and low words of the two rows are finite. -/
  words : ∀ t, ((a t).hi.IsFin ∧ (a t).lo.IsFin) ∧ (b t).hi.IsFin ∧ (b t).lo.IsFin
  /-- Where the radius is finite, the radii of the two rows are. -/
  radii : z.rad.IsFin → ∀ t, (a t).rad.IsFin ∧ (b t).rad.IsFin
  /-- The ball encloses the exact entry of `A Bᵀ`, without conjugation. -/
  encloses : z.Encloses (∑ t, x t * y t)

/-- Every entry. -/
def Concluded {m n L : ℕ} {k₁ k₂ k₃ : Kind} (A : BallMat k₁ m L) (B : BallMat k₂ n L) (Z : BallMat k₃ m n)
    (X : Matrix (Fin m) (Fin L) ℂ) (Y : Matrix (Fin n) (Fin L) ℂ) : Prop :=
  ∀ i j, Entry (A i) (B j) (Z i j) (X i) (Y j)

theorem Concluded.encloses {m n L : ℕ} {k₁ k₂ k₃ : Kind} {A : BallMat k₁ m L} {B : BallMat k₂ n L}
    {Z : BallMat k₃ m n} {X : Matrix (Fin m) (Fin L) ℂ} {Y : Matrix (Fin n) (Fin L) ℂ} (h : Concluded A B Z X Y) :
    EnclosesMat Z (X * Yᵀ) := fun i j => by
  rw [Matrix.mul_apply]
  exact (h i j).encloses

open Classical in
/-- `BallBackend.product`, lines 239-242, with the `evaluate` of its caller: `ball_product_sharp` if `sharp` is on
(`arith/balls.py:863-888`), else `ball_product` (lines 831-842). -/
noncomputable def product (M : ArithModel) (S : Backend) {k : Kind} {m n L : ℕ} (a : IntOperand k m L)
    (b : IntOperand k n L) : Prog (BallMat k m n × Bool) := do
  let C ← intProduct M (complexKind k) (S.plan (complexKind k)) m n a.call b.call true
  let E := errorBound M a.call b.call m n
  let h : Arr k m n := fun i j => readEntry k C.1.o_hi C.2 i j
  let l : Arr k m n := fun i j => readEntry k C.1.o_lo C.2 i j
  if S.sharp = true then do
    let ra ← toInts M S.plan40 40 (k := .real) (m := m) (L := L + L)
      (fun i s => sharpLeft M (a.ball i) (finSumFinEquiv.symm s)) none
    let rb ← toInts M S.plan40 40 (k := .real) (m := n) (L := L + L)
      (fun j s => sharpRight M (b.ball j) (finSumFinEquiv.symm s)) none
    let R ← intProduct M false S.plan40 m n ra rb false
    let F := errorBound M ra rb m n
    pure (ball_product_sharp M h l E.row1 E.row2 E.col1 E.col2 (fun i j => R.1.o_hi (place false R.2 i j 0))
        F.row1 F.row2 F.col1 F.col2,
      decide (a.call.fault ∨ b.call.fault ∨ C.1.fault ∨ ra.fault ∨ rb.fault ∨ R.1.fault))
  else
    pure (ball_product M h l E.row1 E.row2 (fun i => a.radNorms i) E.col1 E.col2 (fun j => b.radNorms j),
      decide (a.call.fault ∨ b.call.fault ∨ C.1.fault))

private lemma norm_le {P : Plan} {bits : ℕ} {k : Kind} {m L : ℕ} {a : BallMat k m L} {o : Call}
    (f : Facts P bits (fun i j => (a i j).hi) (some fun i j => (a i j).lo) o) (i : Fin m) :
    ∑ t : Fin L, ‖midpoint (a i t)‖ ^ 2 ≤ (o.aN.norm i).val ^ 2 := by
  refine le_trans ?_ (f.near.x_norm i i.isLt)
  have le : L ≤ padded L := by unfold padded; omega
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
    fun _ _ _ => sq_nonneg _)
  rw [← Fin.sum_univ_eq_sum_range (fun t => (‖to_integers.entries (complexKind k) o.g
    (o.g.rows (complexKind k) o.beforeR) i t‖ * (2 : ℝ) ^ (0 : ℤ)) ^ 2) L]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [f.entries i t, dif_pos t.isLt, zpow_zero, mul_one]
  rfl

private lemma error_norms (M : ArithModel) {a b : Call} {m n : ℕ}
    (sa : ∀ i < m, RowSize (a.aN.norm i) (a.aQ.rest i)) (sb : ∀ j < n, RowSize (b.aN.norm j) (b.aQ.rest j)) :
    (∀ i : Fin m, (a.aN.norm i).val ^ 2 ≤ ((errorBound M a b m n).row2 i).val ^ 2) ∧
    ∀ j : Fin n, (b.aN.norm j).val ^ 2 ≤ ((errorBound M a b m n).col1 j).val ^ 2 := by
  have one : float64One.IsFin ∧ |float64One.val| = (2 : ℝ) ^ (0 : ℤ) := ⟨trivial, by simp [float64One, Float64Val.val]⟩
  have one_val : float64One.val = 1 := by simp [float64One, Float64Val.val]
  have nonneg : ∀ {norm rest : Float64Val}, RowSize norm rest → NonNegOrInf norm ∧ NonNegOrInf rest := fun s =>
    ⟨nonNegOrInf_of_fin s.finite.1 s.norm_range.1, nonNegOrInf_of_fin s.finite.2 s.rest_range.1⟩
  have bound := error_bound.contract M (m := m) (n := n) (norm_a := fun i : Fin m => a.aN.norm i)
    (rest_a := fun i => a.aQ.rest i) (norm_b := fun j : Fin n => b.aN.norm j) (rest_b := fun j => b.aQ.rest j)
    (alpha := float64One) (g := 0) ⟨by norm_num, by norm_num⟩ one (fun i => nonneg (sa i i.isLt))
    (fun j => nonneg (sb j j.isLt))
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have s := sa i i.isLt
    obtain ⟨-, -, -, le, -⟩ := bound.2.2.1 i s
    rw [one_val, abs_one, one_mul] at le
    refine pow_le_pow_left₀ s.norm_range.1 (le_trans ?_ le) 2
    linarith [s.rest_range.1]
  · have s := sb j j.isLt
    obtain ⟨-, -, le, -⟩ := bound.2.2.2.1 j s
    refine pow_le_pow_left₀ s.norm_range.1 (le_trans ?_ le) 2
    linarith [s.rest_range.1]

/-- `ball_product_sharp.contract` for two operands of one type. -/
private lemma sharp_any (M : ArithModel) {m n L : ℕ} (k : Kind) {A : BallMat k m L} {B : BallMat k n L}
    {X : Fin m → Fin L → ℂ} {Y : Fin n → Fin L → ℂ} {h l : Arr k m n} {row1 row2 : Fin m → Float64Val}
    {col1 col2 : Fin n → Float64Val} {r0 : Fin m → Fin n → Float64Val} {r0lo : Fin m → Fin n → ℝ}
    {fRow1 fRow2 : Fin m → Float64Val} {fCol1 fCol2 : Fin n → Float64Val}
    (encA : ∀ i t, (A i t).Encloses (X i t)) (finA : ∀ i t, (A i t).hi.IsFin)
    (encB : ∀ j t, (B j t).Encloses (Y j t)) (finB : ∀ j t, (B j t).hi.IsFin)
    (product : MiddleFits h l row1 row2 col1 col2 fun i j => ∑ t, midpoint (A i t) * midpoint (B j t))
    (second : SecondFits (fun i => sharpLeft M (A i)) (fun j => sharpRight M (B j)) r0 r0lo fRow1 fRow2 fCol1 fCol2)
    (i : Fin m) (j : Fin n) :
    let s := ball_product_sharp M h l row1 row2 col1 col2 r0 fRow1 fRow2 fCol1 fCol2 i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (∀ t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) ∧ s.Encloses (∑ t, X i t * Y j t) := by
  cases k
  · exact ball_product_sharp.contract M (ka := .real) (kb := .real) encA finA encB finB product second i j
  · exact ball_product_sharp.contract M (ka := .complex) (kb := .complex) encA finA encB finB product second i j

/-- `ball_product.contract` for two operands of one type. -/
private lemma plain_any (M : ArithModel) {m n L : ℕ} (k : Kind) {A : BallMat k m L} {B : BallMat k n L}
    {X : Fin m → Fin L → ℂ} {Y : Fin n → Fin L → ℂ} {h l : Arr k m n} {row1 row2 radA : Fin m → Float64Val}
    {col1 col2 radB : Fin n → Float64Val} (left : RowsFit A X radA) (right : RowsFit B Y radB)
    (product : MiddleFits h l row1 row2 col1 col2 fun i j => ∑ t, midpoint (A i t) * midpoint (B j t))
    (norm_a : ∀ i, ∑ t, ‖midpoint (A i t)‖ ^ 2 ≤ (row2 i).val ^ 2)
    (norm_b : ∀ j, ∑ t, ‖midpoint (B j t)‖ ^ 2 ≤ (col1 j).val ^ 2) (i : Fin m) (j : Fin n) :
    let s := ball_product M h l row1 row2 radA col1 col2 radB i j
    (s.hi = h i j ∧ s.lo = l i j ∧ (PairOf.mk s.hi s.lo).Low u) ∧ NonNegOrInf s.rad ∧
    (s.rad.IsFin → ∀ t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) ∧ s.Encloses (∑ t, X i t * Y j t) := by
  cases k
  · exact ball_product.contract M (ka := .real) (kb := .real) left right product norm_a norm_b i j
  · exact ball_product.contract M (ka := .complex) (kb := .complex) left right product norm_a norm_b i j

/-- **Contract of `BallBackend.product`.** The operands are those of `A` and `B`; the two have the same length `L ≥ 1`
(supplier: `product_nt`, the only caller). If the mark is off and `A`, `B` enclose `X`, `Y`: every entry of the result
is as `Entry` says; with `sharp` on all radii of the two rows are finite. -/
theorem product.contract (M : ArithModel) (S : Backend) (fits : BackendFits S) {k : Kind} {m n L : ℕ} (len : 0 < L)
    {A : BallMat k m L} {B : BallMat k n L} {a : IntOperand k m L} {b : IntOperand k n L}
    (ha : a ∈ IntegerOperand M (S.plan (complexKind k)) S.bits A)
    (hb : b ∈ IntegerOperand M (S.plan (complexKind k)) S.bits B) {out : BallMat k m n × Bool}
    (h : out ∈ product M S a b) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) :
    Concluded A B out.1 X Y ∧
      (S.sharp = true → ∀ (i : Fin m) (j : Fin n) t, (A i t).rad.IsFin ∧ (B j t).rad.IsFin) := by
  obtain ⟨ea, ca, ra⟩ := mem_operand ha
  obtain ⟨eb, cb, rb⟩ := mem_operand hb
  unfold product at h
  obtain ⟨C, hC, h⟩ := Prog.mem_bind.1 h
  obtain ⟨lay, ld_c, o3, junk, before, run⟩ := mem_intProduct hC
  rw [ca.inner_padded] at run
  have pad : 128 ∣ padded L ∧ 0 < padded L := ⟨Dvd.intro_left _ rfl, by unfold padded; omega⟩
  have le : L ≤ padded L := by unfold padded; omega
  -- what follows from the two factors and the product of the middles, once their marks are off
  have middle : ¬a.call.fault → ¬b.call.fault → ¬C.1.fault →
      let E := errorBound M a.call b.call m n
      RowsFit A X (fun i : Fin m => a.radNorms i) ∧ RowsFit B Y (fun j : Fin n => b.radNorms j) ∧
      MiddleFits (k := k) (fun i j => readEntry k C.1.o_hi C.2 i j) (fun i j => readEntry k C.1.o_lo C.2 i j)
        E.row1 E.row2 E.col1 E.col2 (fun i j => ∑ t, midpoint (A i t) * midpoint (B j t)) ∧
      (∀ i : Fin m, ∑ t, ‖midpoint (A i t)‖ ^ 2 ≤ (E.row2 i).val ^ 2) ∧
      (∀ j : Fin n, ∑ t, ‖midpoint (B j t)‖ ^ 2 ≤ (E.col1 j).val ^ 2) ∧
      (∀ (i : Fin m) (j : Fin n), (readEntry k C.1.o_hi C.2 i j).IsFin) ∧
      (∀ (i : Fin m) t, (A i t).hi.IsFin ∧ (A i t).lo.IsFin) ∧
      ∀ (j : Fin n) t, (B j t).hi.IsFin ∧ (B j t).lo.IsFin := by
    intro na nb nc E
    have fa := facts M (fits.plan _) fits.bits_range ca na
    have fb := facts M (fits.plan _) fits.bits_range cb nb
    have wa : ∀ (i : Fin m) t, (A i t).hi.IsFin ∧ (A i t).lo.IsFin := fun i t =>
      ⟨(fa.finite i t).1, (fa.finite i t).2 _ rfl⟩
    have wb : ∀ (j : Fin n) t, (B j t).hi.IsFin ∧ (B j t).lo.IsFin := fun j t =>
      ⟨(fb.finite j t).1, (fb.finite j t).2 _ rfl⟩
    have mid := product_of_integers.middleFits M (k := k) (ka := k) (kb := k) (fits.plan _).ok fa.factor fb.factor
      (fits.plan _).bits_fit pad (p := fun _ => 0) fa.near (by simp only [neg_zero]; exact fb.near)
      (L := L) (a := A) (b := B) le
      (fun i t => by
        rw [fa.entries i t]
        split_ifs <;> rfl)
      (fun j t => by
        rw [fb.entries j t]
        split_ifs <;> rfl)
      lay run nc
    have errs := error_norms M (a := a.call) (b := b.call) (m := m) (n := n) fa.near.size fb.near.size
    refine ⟨⟨hX, fun i t => (wa i t).1, fun i => (radRows_spec M ra i).1, fun i => (radRows_spec M ra i).2⟩,
      ⟨hY, fun j t => (wb j t).1, fun j => (radRows_spec M rb j).1, fun j => (radRows_spec M rb j).2⟩, mid,
      fun i => le_trans (norm_le fa i) (errs.1 i), fun j => le_trans (norm_le fb j) (errs.2 j), ?_, wa, wb⟩
    exact high_finite M (fits.plan _).ok fa.factor fb.factor (fits.plan _).bits_fit pad
      (fun i hi => (fa.exps i hi).1) (fun j hj => (fb.exps j hj).1) lay run nc
  by_cases sharp : S.sharp = true
  · rw [if_pos sharp] at h
    obtain ⟨sa, csa, h⟩ := Prog.mem_bind.1 h
    obtain ⟨sb, csb, h⟩ := Prog.mem_bind.1 h
    obtain ⟨R, hR, h⟩ := Prog.mem_bind.1 h
    obtain rfl := Prog.mem_pure.1 h
    simp only [decide_eq_false_iff_not, not_or] at no_report
    obtain ⟨na, nb, nc, nsa, nsb, nr⟩ := no_report
    obtain ⟨-, -, mid, -, -, hfin, wa, wb⟩ := middle na nb nc
    change CallOf M S.plan40 40 _ none sa at csa
    change CallOf M S.plan40 40 _ none sb at csb
    have fsa := facts M (k := .real) fits.plan40 (by omega) csa nsa
    have fsb := facts M (k := .real) fits.plan40 (by omega) csb nsb
    obtain ⟨lay2, ld_c2, o32, junk2, before2, run2⟩ := mem_intProduct hR
    rw [csa.inner_padded] at run2
    have second := product_of_integers.secondFits M (L := L) fits.plan40.ok fsa.factor fsb.factor
      fits.plan40.bits_fit ⟨Dvd.intro_left _ rfl, by unfold padded; omega⟩ fsa.near fsb.near
      (fun i hi => (fsa.exps i hi).1) (fun j hj => (fsb.exps j hj).1)
      (fun i hi j hj => by
        have h1 := (fsa.exps i hi).2
        have h2 := (fsb.exps j hj).2
        omega)
      (X := fun i t => sharpLeft M (A i) t) (Y := fun j t => sharpRight M (B j) t)
      (by unfold padded; omega)
      ⟨fun i t => by
          have f := (fsa.finite i (finSumFinEquiv t)).1
          rw [ea] at f
          simpa [NumOf.IsFin] using f,
        fun j t => by
          have f := (fsb.finite j (finSumFinEquiv t)).1
          rw [eb] at f
          simpa [NumOf.IsFin] using f⟩
      (fun i t => by
        rw [fsa.entries i t]
        split_ifs
        · simp [NumOf.val, ea]
        · rfl)
      (fun j t => by
        rw [fsb.entries j t]
        split_ifs
        · simp [NumOf.val, eb]
        · rfl)
      lay2 run2 nr
    obtain ⟨r0lo, second⟩ := second
    have entry := fun (i : Fin m) (j : Fin n) =>
      sharp_any M k (A := A) (B := B) (X := X) (Y := Y) hX (fun i t => (wa i t).1) hY (fun j t => (wb j t).1) mid
        second i j
    refine ⟨fun i j => ?_, fun _ i j t => (entry i j).2.2.1 t⟩
    obtain ⟨⟨eh, -, low⟩, -, rads, enc⟩ := entry i j
    exact ⟨low, eh ▸ hfin i j, fun t => ⟨wa i t, wb j t⟩, fun _ => rads, enc⟩
  · rw [if_neg sharp] at h
    obtain rfl := Prog.mem_pure.1 h
    simp only [decide_eq_false_iff_not, not_or] at no_report
    obtain ⟨na, nb, nc⟩ := no_report
    obtain ⟨left, right, mid, norm_a, norm_b, hfin, wa, wb⟩ := middle na nb nc
    have entry := fun (i : Fin m) (j : Fin n) =>
      plain_any M k (A := A) (B := B) (X := X) (Y := Y) left right mid norm_a norm_b i j
    refine ⟨fun i j => ?_, fun s => absurd s sharp⟩
    obtain ⟨⟨eh, -, low⟩, -, rads, enc⟩ := entry i j
    exact ⟨low, eh ▸ hfin i j, fun t => ⟨wa i t, wb j t⟩, rads, enc⟩

/-- A product of two operands has a result. -/
theorem product.exists_result (M : ArithModel) (S : Backend) {k : Kind} {m n L : ℕ} {A : BallMat k m L}
    {B : BallMat k n L} {P Q : Plan} {bits bits' : ℕ} {a : IntOperand k m L} {b : IntOperand k n L}
    (ha : a ∈ IntegerOperand M P bits A) (hb : b ∈ IntegerOperand M Q bits' B) : ∃ out, out ∈ product M S a b := by
  obtain ⟨-, ca, -⟩ := mem_operand ha
  obtain ⟨-, cb, -⟩ := mem_operand hb
  unfold product
  refine Prog.exists_bind (exists_intProduct M _ _ _ _ _ _ _ (by rw [ca.inner_padded, cb.inner_padded])) fun C _ => ?_
  split_ifs
  · refine Prog.exists_bind (exists_toInts M _ _ _ _) fun ra hra => ?_
    refine Prog.exists_bind (exists_toInts M _ _ _ _) fun rb hrb => ?_
    change CallOf M S.plan40 40 _ none ra at hra
    change CallOf M S.plan40 40 _ none rb at hrb
    refine Prog.exists_bind (exists_intProduct M _ _ _ _ _ _ _ (by rw [hra.inner_padded, hrb.inner_padded]))
      fun R _ => ?_
    exact Prog.exists_pure _
  · exact Prog.exists_pure _

/-! ### `BallBackend.product_nt`, lines 247-287 -/

/-- `rows` of lines 251-252. Only that it is at least 1 is used. -/
def blockRows (L : ℕ) : ℕ := max 256 (2500000000 / (90 * max L 128) / 256 * 256)

private lemma blockRows_pos (L : ℕ) : 0 < blockRows L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- The number of starts `0, r, 2 r, ...` below `n`. -/
def blockCount (r n : ℕ) : ℕ := (n + r - 1) / r

/-- Row `t` of the block that starts at `p r`. -/
def blockAt (r n p : ℕ) (t : Fin (min r (n - p * r))) : Fin n :=
  ⟨p * r + t, by have := t.isLt; omega⟩

private lemma block_of {r n i : ℕ} (hr : 0 < r) (hi : i < n) :
    i / r < blockCount r n ∧ i % r < min r (n - i / r * r) := by
  have e : i / r * r + i % r = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i r
  constructor
  · unfold blockCount
    refine (Nat.le_div_iff_mul_le hr).2 ?_
    rw [Nat.succ_mul]
    omega
  · exact lt_min (Nat.mod_lt _ hr) (by omega)

open Classical in
/-- Lines 255-264: the result in blocks of at most `r × r`, each one `product`. -/
noncomputable def tiles (M : ArithModel) (S : Backend) (r : ℕ) (hr : 0 < r) {k : Kind} {m n L : ℕ}
    (A : BallMat k m L) (B : BallMat k n L) : Prog (BallMat k m n × Bool) := do
  let T ← Prog.each fun p : Fin (blockCount r m) => Prog.each fun q : Fin (blockCount r n) => do
    let a ← IntegerOperand M (S.plan (complexKind k)) S.bits (fun i => A (blockAt r m p i))
    let b ← IntegerOperand M (S.plan (complexKind k)) S.bits (fun j => B (blockAt r n q j))
    product M S a b
  pure (fun i j => (T ⟨i / r, (block_of hr i.isLt).1⟩ ⟨j / r, (block_of hr j.isLt).1⟩).1
      ⟨i % r, (block_of hr i.isLt).2⟩ ⟨j % r, (block_of hr j.isLt).2⟩,
    decide (∃ p q, (T p q).2 = true))

/-- Exact zeros with radius 0 (`BallBackend.zeros`). -/
noncomputable def zeros (k : Kind) (m n : ℕ) : BallMat k m n := fun _ _ => BallOf.point (zeroNum k)

/-- Both factors of one type: blocks, or zeros for length 0, or one product. -/
noncomputable def sameKind (M : ArithModel) (S : Backend) {k : Kind} {m n L : ℕ} (A : BallMat k m L)
    (B : BallMat k n L) : Prog (BallMat k m n × Bool) :=
  if blockRows L < max m n then do
    Prog.require (0 < L)
    tiles M S (blockRows L) (blockRows_pos L) A B
  else if L = 0 then pure (zeros k m n, false)
  else do
    let a ← IntegerOperand M (S.plan (complexKind k)) S.bits A
    let b ← IntegerOperand M (S.plan (complexKind k)) S.bits B
    product M S a b

/-- Lines 272-279: the real and the imaginary part of row `j` become the rows `2 j` and `2 j + 1`, both with the
radius of the entry. -/
noncomputable def splitRows {n L : ℕ} (B : BallMat .complex n L) : BallMat .real (n * 2) L := fun p t =>
  if (finProdFinEquiv.symm p).2 = 0 then ball_re_C (B (finProdFinEquiv.symm p).1 t)
  else ball_im (B (finProdFinEquiv.symm p).1 t)

/-- Line 286: one radius for the real and the imaginary part, `(r₁ + r₂)(1 + 2⁻⁵¹)`, rounded to nearest twice. -/
noncomputable def joinRad (M : ArithModel) (r1 r2 : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn r1 r2) (lit M (1 + 2 ^ (-51 : ℤ)))

/-- Lines 280-287: two columns to one complex column. -/
noncomputable def joinColumns (M : ArithModel) {m n : ℕ} (Q : BallMat .real m (n * 2)) : BallMat .complex m n :=
  fun i j =>
    let a : RealBall := Q i (finProdFinEquiv (j, 0))
    let b : RealBall := Q i (finProdFinEquiv (j, 1))
    (⟨a.hi, a.lo, b.hi, b.lo, joinRad M a.rad b.rad⟩ : ComplexBall)

/-- The step of line 286. The two real balls are the two columns that `ball_product_sharp` gives for the real and the
imaginary part: the balls enclose (`re`, `im`), the low words are small, and a finite radius has a finite high word.
Then line 287 makes a complex ball that encloses `x + i y`. -/
theorem joinRad.contract (M : ArithModel) {h1 l1 r1 h2 l2 r2 : Float64Val} {x y : ℝ}
    (re : _root_.Encloses ⟨h1, l1, r1⟩ x) (im : _root_.Encloses ⟨h2, l2, r2⟩ y)
    (low_re : h1.IsFin → l1.IsFin ∧ |l1.val| ≤ u * |h1.val|)
    (low_im : h2.IsFin → l2.IsFin ∧ |l2.val| ≤ u * |h2.val|)
    (mid_re : r1.IsFin → h1.IsFin) (mid_im : r2.IsFin → h2.IsFin) :
    EnclosesC ⟨h1, l1, h2, l2, joinRad M r1 r2⟩ ⟨x, y⟩ ∧
    ((joinRad M r1 r2).IsFin → r1.IsFin ∧ r2.IsFin ∧ h1.IsFin ∧ h2.IsFin ∧
      r1.val + r2.val ≤ (joinRad M r1 r2).val) := by
  have h4 : IsFloat64 (1 + (2 : ℝ) ^ (-51 : ℤ)) := by
    refine ⟨⟨2 ^ 51 + 1, -51, by norm_num, by norm_num, by norm_num⟩, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ two_le_omegaMax
    norm_num
  have c1 : (lit M (1 + 2 ^ (-51 : ℤ))).IsFin ∧ (lit M (1 + 2 ^ (-51 : ℤ))).val = 1 + (2 : ℝ) ^ (-51 : ℤ) := by
    obtain ⟨a, b⟩ := lit_val M (x := 1 + 2 ^ (-51 : ℤ)) h4.2
    exact ⟨a, b.trans (rn_of_isFloat64 M h4)⟩
  set c := lit M (1 + 2 ^ (-51 : ℤ)) with hc
  have c4 : c.val = 1 + 4 * u := by rw [c1.2, u_eq]; norm_num
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have nn : NonNegOrInf (joinRad M r1 r2) :=
    nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M re.1 im.1)
      (nonNegOrInf_of_fin c1.1 (by rw [c4]; linarith))
  have fin : (joinRad M r1 r2).IsFin → r1.IsFin ∧ r2.IsFin ∧ h1.IsFin ∧ h2.IsFin ∧
      r1.val + r2.val ≤ (joinRad M r1 r2).val := by
    intro hf
    unfold joinRad at hf ⊢
    rw [← hc] at hf ⊢
    have hp := (mul_rn_isFin_args M hf).1
    obtain ⟨f1, f2⟩ := add_rn_isFin_args M hp
    refine ⟨f1, f2, mid_re f1, mid_im f2, ?_⟩
    have n1 : 0 ≤ r1.val := re.1.2 f1
    have n2 : 0 ≤ r2.val := im.1.2 f2
    set p := M.add_rn r1 r2 with hpdef
    have p0 : 0 ≤ p.val := (nonNegOrInf_add_rn M re.1 im.1).2 hp
    have up : p.val ≤ (M.mul_rn p c).val := by
      rw [mul_rn_val M hf]
      exact le_rn_of_le M (isFloat64Unbounded_val hp) (le_mul_of_one_le_right p0 (by rw [c4]; linarith))
    by_cases small : p.val < 2 ^ (-1022 : ℤ)
    · have := add_rn_small M hp n1 n2 small
      linarith
    · have big := not_lt.1 small
      have s : (1 - u) * (r1.val + r2.val) ≤ p.val := one_sub_mul_le_add_rn M hp (add_nonneg n1 n2)
      have pc : (2 : ℝ) ^ (-1022 : ℤ) ≤ p.val * c.val :=
        le_trans big (le_mul_of_one_le_right p0 (by rw [c4]; linarith))
      have e := rn_rel_err_pos M pc
      rw [mul_rn_val M hf]
      have e1 := (abs_le.1 e).1
      have u1 : u ≤ 1 / 100 := by rw [u_eq]; norm_num
      have k : 1 ≤ (1 - u) * (1 - u) * (1 + 4 * u) := by nlinarith [mul_nonneg u0 u0]
      have s0 : 0 ≤ r1.val + r2.val := add_nonneg n1 n2
      calc r1.val + r2.val ≤ (1 - u) * (1 - u) * (1 + 4 * u) * (r1.val + r2.val) := le_mul_of_one_le_left s0 k
        _ = (1 - u) * (((1 - u) * (r1.val + r2.val)) * (1 + 4 * u)) := by ring
        _ ≤ (1 - u) * (p.val * (1 + 4 * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s (by linarith)) (by linarith)
        _ ≤ M.rn (p.val * c.val) := by rw [← c4]; linarith
  refine ⟨?_, fin⟩
  by_cases hf : (joinRad M r1 r2).IsFin
  swap
  · exact EnclosesC.of_not_isFin _ nn hf
  obtain ⟨f1, f2, g1, g2, sum⟩ := fin hf
  obtain ⟨m1, lw1⟩ := low_re g1
  obtain ⟨m2, lw2⟩ := low_im g2
  have d1 := (re.finite f1 g1).2.2
  have d2 := (im.finite f2 g2).2.2
  dsimp only at d1 d2
  refine ⟨nn, ?_⟩
  obtain ⟨r, hr, er⟩ := exists_finite_of_isFin hf
  obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin g1
  obtain ⟨b, hb, rfl⟩ := exists_finite_of_isFin g2
  obtain ⟨c', hc', rfl⟩ := exists_finite_of_isFin m1
  obtain ⟨d', hd', rfl⟩ := exists_finite_of_isFin m2
  rw [er] at sum ⊢
  change r1.val + r2.val ≤ r at sum
  change |x - (a + c')| ≤ r1.val at d1
  change |y - (b + d')| ≤ r2.val at d2
  have n1 : 0 ≤ r1.val := le_trans (abs_nonneg _) d1
  have n2 : 0 ≤ r2.val := le_trans (abs_nonneg _) d2
  have r0 : 0 ≤ r := le_trans (add_nonneg n1 n2) sum
  have dist : Real.sqrt ((x - a - c') ^ 2 + (y - b - d') ^ 2) ≤ r := by
    refine (Real.sqrt_le_left r0).2 ?_
    rw [sub_sub, sub_sub]
    have q1 : (x - (a + c')) ^ 2 ≤ r1.val ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d1 2
    have q2 : (y - (b + d')) ^ 2 ≤ r2.val ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) d2 2
    have q3 := pow_le_pow_left₀ (add_nonneg n1 n2) sum 2
    nlinarith [mul_nonneg n1 n2]
  exact ⟨r0, dist, ⟨ha, hc', hr, r0, Or.inl lw1⟩, ⟨hb, hd', hr, r0, Or.inl lw2⟩⟩

open Classical in
/-- X real, Y complex (lines 272-287): one real `ball_product_sharp`, whatever the switch `sharp` says. -/
noncomputable def splitProduct (M : ArithModel) (S : Backend) {m n L : ℕ} (A : BallMat .real m L)
    (B : BallMat .complex n L) : Prog (BallMat .complex m n × Bool) := do
  let a ← IntegerOperand M (S.plan false) S.bits A
  let b ← IntegerOperand M (S.plan false) S.bits (splitRows B)
  let Q ← product M { S with sharp := true } a b
  pure (joinColumns M Q.1, Q.2)

/-- The four cases of `product_nt` by the types of the factors. -/
noncomputable def longWay (M : ArithModel) (S : Backend) : (k₁ k₂ : Kind) → {m n L : ℕ} → BallMat k₁ m L →
    BallMat k₂ n L → Prog (BallMat (Kind.join k₁ k₂) m n × Bool)
  | .real, .real, _, _, _, A, B => sameKind M S (k := .real) A B
  | .complex, .complex, _, _, _, A, B => sameKind M S (k := .complex) A B
  | .real, .complex, m, n, L, A, B =>
    if L = 0 then pure (zeros .complex m n, false) else splitProduct M S A B
  | .complex, .real, m, n, L, A, B =>
    if L = 0 then pure (zeros .complex m n, false) else do
      let R ← splitProduct M S B A
      pure ((fun i j => R.1 j i), R.2)

private lemma tiles_contract (M : ArithModel) (S : Backend) (fits : BackendFits S) (r : ℕ) (hr : 0 < r) {k : Kind}
    {m n L : ℕ} (len : 0 < L) {A : BallMat k m L} {B : BallMat k n L} {out : BallMat k m n × Bool}
    (h : out ∈ tiles M S r hr A B) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) : Concluded A B out.1 X Y := by
  unfold tiles at h
  obtain ⟨T, hT, h⟩ := Prog.mem_bind.1 h
  obtain rfl := Prog.mem_pure.1 h
  have marks := of_decide_eq_false no_report
  intro i j
  set p : Fin (blockCount r m) := ⟨i / r, (block_of hr i.isLt).1⟩ with hp
  set q : Fin (blockCount r n) := ⟨j / r, (block_of hr j.isLt).1⟩ with hq
  have run := hT p q
  obtain ⟨a, ha, run⟩ := Prog.mem_bind.1 run
  obtain ⟨b, hb, run⟩ := Prog.mem_bind.1 run
  have nf : (T p q).2 = false := by
    cases e : (T p q).2 with
    | false => rfl
    | true => exact absurd ⟨p, q, e⟩ marks
  have c := (product.contract M S fits len ha hb run nf
    (X := fun t => X (blockAt r m p t)) (Y := fun t => Y (blockAt r n q t))
    (fun t s => hX _ s) (fun t s => hY _ s)).1 ⟨i % r, (block_of hr i.isLt).2⟩ ⟨j % r, (block_of hr j.isLt).2⟩
  have ei : blockAt r m p ⟨i % r, (block_of hr i.isLt).2⟩ = i := by
    refine Fin.ext ?_
    show i / r * r + i % r = i
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have ej : blockAt r n q ⟨j % r, (block_of hr j.isLt).2⟩ = j := by
    refine Fin.ext ?_
    show j / r * r + j % r = j
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  dsimp only at c
  rw [ei, ej] at c
  exact c

private lemma zeros_concluded {k₁ k₂ k₃ : Kind} {m n L : ℕ} (len : L = 0) (A : BallMat k₁ m L) (B : BallMat k₂ n L)
    (X : Matrix (Fin m) (Fin L) ℂ) (Y : Matrix (Fin n) (Fin L) ℂ) : Concluded A B (zeros k₃ m n) X Y := by
  subst len
  have f0 : float64Zero.IsFin := trivial
  have low : (PairOf.mk (BallOf.point (zeroNum k₃)).hi (BallOf.point (zeroNum k₃)).lo).Low u ∧
      (BallOf.point (zeroNum k₃)).hi.IsFin := by
    have w : LowWord u float64Zero float64Zero := fun _ => ⟨f0, by rw [val_float64Zero, abs_zero, mul_zero]⟩
    cases k₃ with
    | real => exact ⟨w, f0⟩
    | complex => exact ⟨⟨w, w⟩, f0, f0⟩
  intro i j
  refine ⟨low.1, low.2, fun t => t.elim0, fun _ t => t.elim0, ?_⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  exact zero_encloses k₃

private lemma sameKind_contract (M : ArithModel) (S : Backend) (fits : BackendFits S) {k : Kind} {m n L : ℕ}
    {A : BallMat k m L} {B : BallMat k n L} {out : BallMat k m n × Bool} (h : out ∈ sameKind M S A B)
    (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ} {Y : Matrix (Fin n) (Fin L) ℂ} (hX : EnclosesMat A X)
    (hY : EnclosesMat B Y) : Concluded A B out.1 X Y := by
  unfold sameKind at h
  split_ifs at h with big zero
  · obtain ⟨_, len, h⟩ := Prog.mem_bind.1 h
    exact tiles_contract M S fits _ (blockRows_pos L) len h no_report hX hY
  · obtain rfl := Prog.mem_pure.1 h
    exact zeros_concluded zero A B X Y
  · obtain ⟨a, ha, h⟩ := Prog.mem_bind.1 h
    obtain ⟨b, hb, h⟩ := Prog.mem_bind.1 h
    exact (product.contract M S fits (Nat.pos_of_ne_zero zero) ha hb h no_report hX hY).1

private lemma splitProduct_contract (M : ArithModel) (S : Backend) (fits : BackendFits S) {m n L : ℕ} (len : 0 < L)
    {A : BallMat .real m L} {B : BallMat .complex n L} {out : BallMat .complex m n × Bool}
    (h : out ∈ splitProduct M S A B) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) : Concluded A B out.1 X Y := by
  unfold splitProduct at h
  obtain ⟨a, ha, h⟩ := Prog.mem_bind.1 h
  obtain ⟨b, hb, h⟩ := Prog.mem_bind.1 h
  obtain ⟨Q, hQ, h⟩ := Prog.mem_bind.1 h
  obtain rfl := Prog.mem_pure.1 h
  let Y' : Matrix (Fin (n * 2)) (Fin L) ℂ := fun p t =>
    if (finProdFinEquiv.symm p).2 = 0 then ((Y (finProdFinEquiv.symm p).1 t).re : ℂ)
    else ((Y (finProdFinEquiv.symm p).1 t).im : ℂ)
  have hY' : EnclosesMat (splitRows B) Y' := by
    intro p t
    have e := hY (finProdFinEquiv.symm p).1 t
    by_cases c : (finProdFinEquiv.symm p).2 = 0
    · have h1 : splitRows B p t = (show BallOf .real from ball_re_C (B (finProdFinEquiv.symm p).1 t)) := if_pos c
      have h2 : Y' p t = ((Y (finProdFinEquiv.symm p).1 t).re : ℂ) := if_pos c
      rw [h1, h2]
      exact ⟨(ball_re_C.contract _).2 (Y (finProdFinEquiv.symm p).1 t) e, Complex.ofReal_im _⟩
    · have h1 : splitRows B p t = (show BallOf .real from ball_im (B (finProdFinEquiv.symm p).1 t)) := if_neg c
      have h2 : Y' p t = ((Y (finProdFinEquiv.symm p).1 t).im : ℂ) := if_neg c
      rw [h1, h2]
      exact ⟨(ball_im.contract _).2 (Y (finProdFinEquiv.symm p).1 t) e, Complex.ofReal_im _⟩
  have fits' : BackendFits { S with sharp := true } := ⟨fits.bits_range, fits.plan, fits.plan40⟩
  have c := product.contract M { S with sharp := true } fits' (k := .real) len ha hb hQ no_report hX hY'
  intro i j
  have q1 := c.1 i (finProdFinEquiv (j, 0))
  have q2 := c.1 i (finProdFinEquiv (j, 1))
  have r1 := c.2 rfl i (finProdFinEquiv (j, 0))
  have row1 : ∀ t, splitRows B (finProdFinEquiv (j, 0)) t = ball_re_C (B j t) := fun t => by
    unfold splitRows
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  have row2 : ∀ t, splitRows B (finProdFinEquiv (j, 1)) t = ball_im (B j t) := fun t => by
    unfold splitRows
    rw [Equiv.symm_apply_apply]
    exact if_neg (show ¬(1 : Fin 2) = 0 by decide)
  have y1 : ∀ t, Y' (finProdFinEquiv (j, 0)) t = ((Y j t).re : ℂ) := fun t => by
    dsimp only [Y']
    rw [Equiv.symm_apply_apply]
    exact if_pos rfl
  have y2 : ∀ t, Y' (finProdFinEquiv (j, 1)) t = ((Y j t).im : ℂ) := fun t => by
    dsimp only [Y']
    rw [Equiv.symm_apply_apply]
    exact if_neg (show ¬(1 : Fin 2) = 0 by decide)
  have w1 : ∀ t, ball_re_C (B j t) =
      (⟨ComplexBall.hi (B j t), ComplexBall.lo (B j t), ComplexBall.rad (B j t)⟩ : RealBall) :=
    fun t => (ball_re_C.contract (B j t)).1
  have w2 : ∀ t, ball_im (B j t) =
      (⟨ComplexBall.ihi (B j t), ComplexBall.ilo (B j t), ComplexBall.rad (B j t)⟩ : RealBall) :=
    fun t => (ball_im.contract (B j t)).1
  have sum1 : (∑ t, X i t * Y' (finProdFinEquiv (j, 0)) t).re = (∑ t, X i t * Y j t).re := by
    rw [Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have im : (X i t).im = 0 := (hX i t).im_eq_zero rfl
    rw [y1 t, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, im]
    ring
  have sum2 : (∑ t, X i t * Y' (finProdFinEquiv (j, 1)) t).re = (∑ t, X i t * Y j t).im := by
    rw [Complex.re_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have im : (X i t).im = 0 := (hX i t).im_eq_zero rfl
    rw [y2 t, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, im]
    ring
  have enc1 := q1.encloses.1
  have enc2 := q2.encloses.1
  rw [sum1] at enc1
  rw [sum2] at enc2
  have step := joinRad.contract M enc1 enc2 q1.low q2.low (fun _ => q1.high) (fun _ => q2.high)
  refine ⟨⟨q1.low, q2.low⟩, ⟨q1.high, q2.high⟩, fun t => ?_, fun _ t => ?_, step.1⟩
  · have a1 := q1.words t
    have a2 := q2.words t
    rw [row1 t, w1 t] at a1
    rw [row2 t, w2 t] at a2
    exact ⟨a1.1, ⟨a1.2.1, a2.2.1⟩, ⟨a1.2.2, a2.2.2⟩⟩
  · have a1 := r1 t
    rw [row1 t, w1 t] at a1
    exact a1

private lemma Entry.swap {L : ℕ} {k₁ k₂ k₃ : Kind} {a : Fin L → BallOf k₁} {b : Fin L → BallOf k₂} {z : BallOf k₃}
    {x y : Fin L → ℂ} (h : Entry a b z x y) : Entry b a z y x :=
  ⟨h.low, h.high, fun t => ⟨(h.words t).2, (h.words t).1⟩, fun f t => ⟨(h.radii f t).2, (h.radii f t).1⟩, by
    rw [Finset.sum_congr rfl fun t _ => mul_comm (y t) (x t)]; exact h.encloses⟩

/-- **The long way**, for the four pairs of types. -/
theorem longWay.contract (M : ArithModel) (S : Backend) (fits : BackendFits S) (k₁ k₂ : Kind) {m n L : ℕ}
    {A : BallMat k₁ m L} {B : BallMat k₂ n L} {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ longWay M S k₁ k₂ A B) (no_report : out.2 = false) {X : Matrix (Fin m) (Fin L) ℂ}
    {Y : Matrix (Fin n) (Fin L) ℂ} (hX : EnclosesMat A X) (hY : EnclosesMat B Y) : Concluded A B out.1 X Y := by
  cases k₁ <;> cases k₂
  · exact sameKind_contract M S fits (k := .real) h no_report hX hY
  · change out ∈ (if L = 0 then pure (zeros .complex m n, false) else splitProduct M S A B) at h
    split_ifs at h with zero
    · obtain rfl := Prog.mem_pure.1 h
      exact zeros_concluded zero A B X Y
    · exact splitProduct_contract M S fits (Nat.pos_of_ne_zero zero) h no_report hX hY
  · change out ∈ (if L = 0 then pure (zeros .complex m n, false) else
      splitProduct M S B A >>= fun R => pure ((fun i j => R.1 j i), R.2)) at h
    split_ifs at h with zero
    · obtain rfl := Prog.mem_pure.1 h
      exact zeros_concluded zero A B X Y
    · obtain ⟨R, hR, h⟩ := Prog.mem_bind.1 h
      obtain rfl := Prog.mem_pure.1 h
      have c := splitProduct_contract M S fits (Nat.pos_of_ne_zero zero) hR no_report hY hX
      exact fun i j => (c j i).swap
  · exact sameKind_contract M S fits (k := .complex) h no_report hX hY

private lemma exists_sameKind (M : ArithModel) (S : Backend) {k : Kind} {m n L : ℕ} (A : BallMat k m L)
    (B : BallMat k n L) (size : 0 < L ∨ max m n ≤ blockRows L) : ∃ out, out ∈ sameKind M S A B := by
  unfold sameKind
  split_ifs with big zero
  · have len : 0 < L := size.resolve_right (by omega)
    refine Prog.exists_bind (Prog.exists_require len) fun _ _ => ?_
    unfold tiles
    refine Prog.exists_bind (Prog.exists_each fun p => Prog.exists_each fun q => ?_) fun _ _ => Prog.exists_pure _
    refine Prog.exists_bind (IntegerOperand.exists_result M _ _ _) fun a ha => ?_
    refine Prog.exists_bind (IntegerOperand.exists_result M _ _ _) fun b hb => ?_
    exact product.exists_result M S ha hb
  · exact Prog.exists_pure _
  · refine Prog.exists_bind (IntegerOperand.exists_result M _ _ _) fun a ha => ?_
    refine Prog.exists_bind (IntegerOperand.exists_result M _ _ _) fun b hb => ?_
    exact product.exists_result M S ha hb

private lemma exists_splitProduct (M : ArithModel) (S : Backend) {m n L : ℕ} (A : BallMat .real m L)
    (B : BallMat .complex n L) : ∃ out, out ∈ splitProduct M S A B := by
  unfold splitProduct
  refine Prog.exists_bind (IntegerOperand.exists_result M _ _ _) fun a ha => ?_
  refine Prog.exists_bind (IntegerOperand.exists_result M _ _ _) fun b hb => ?_
  exact Prog.exists_bind (product.exists_result M _ ha hb) fun _ _ => Prog.exists_pure _

/-- The model has a result, except for length 0 with more than `rows` rows, where the card refuses the empty job.
Nothing is said about its mark. For a factor without a row the card may refuse the empty job too (page); that case is
not taken out here. -/
theorem longWay.exists_result (M : ArithModel) (S : Backend) (k₁ k₂ : Kind) {m n L : ℕ} (A : BallMat k₁ m L)
    (B : BallMat k₂ n L) (size : 0 < L ∨ max m n ≤ blockRows L) : ∃ out, out ∈ longWay M S k₁ k₂ A B := by
  cases k₁ <;> cases k₂
  · exact exists_sameKind M S (k := .real) A B size
  · change ∃ out, out ∈ (if L = 0 then pure (zeros .complex m n, false) else splitProduct M S A B)
    split_ifs
    · exact Prog.exists_pure _
    · exact exists_splitProduct M S A B
  · change ∃ out, out ∈ (if L = 0 then pure (zeros .complex m n, false) else
      splitProduct M S B A >>= fun R => pure ((fun i j => R.1 j i), R.2))
    split_ifs
    · exact Prog.exists_pure _
    · exact Prog.exists_bind (exists_splitProduct M S B A) fun _ _ => Prog.exists_pure _
  · exact exists_sameKind M S (k := .complex) A B size

/-! ### `evaluate` of a sum and a difference, lines 228-229 -/

/-- One entry of `P + Q` in the fused kernel. The operands of an `add` are sorted by their names, so for two balls of
one type either one may stand first; of a real and a complex ball the complex one stands first in `ball_add_CR`. -/
noncomputable def addEntry (M : ArithModel) (swap : Bool) : (k₁ k₂ : Kind) → BallOf k₁ → BallOf k₂ →
    BallOf (Kind.join k₁ k₂)
  | .real, .real, a, b => (if swap then ball_add_RR M b a else ball_add_RR M a b : RealBall)
  | .complex, .complex, a, b => (if swap then ball_add_CC M b a else ball_add_CC M a b : ComplexBall)
  | .complex, .real, a, b => (ball_add_CR M a b : ComplexBall)
  | .real, .complex, a, b => (ball_add_CR M b a : ComplexBall)

/-- The high word of the real part is finite. -/
def realFin : (k : Kind) → BallOf k → Prop
  | .real, a => (RealBall.hi a).IsFin
  | .complex, a => (ComplexBall.hi a).IsFin

private lemma addEntry_spec (M : ArithModel) (swap : Bool) (k₁ k₂ : Kind) (a : BallOf k₁) (b : BallOf k₂) :
    (∀ x y : ℂ, a.Encloses x → b.Encloses y → (addEntry M swap k₁ k₂ a b).Encloses (x + y)) ∧
    ((addEntry M swap k₁ k₂ a b).rad.IsFin → a.rad.IsFin ∧ b.rad.IsFin ∧ realFin k₁ a ∧ realFin k₂ b ∧
      (k₁ = k₂ → a.hi.IsFin ∧ b.hi.IsFin)) := by
  cases k₁ <;> cases k₂
  · change RealBall at a b
    cases swap
    · have c := ball_add_RR.contract M a b
      refine ⟨fun x y hx hy => ⟨c.1 _ _ hx.1 hy.1, by rw [Complex.add_im, hx.2, hy.2, add_zero]⟩, fun f => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := c.2.2.1 f
      exact ⟨h1, h2, h3, h4, fun _ => ⟨h3, h4⟩⟩
    · have c := ball_add_RR.contract M b a
      refine ⟨fun x y hx hy => ⟨?_, by rw [Complex.add_im, hx.2, hy.2, add_zero]⟩, fun f => ?_⟩
      · rw [add_comm x y]; exact c.1 _ _ hy.1 hx.1
      · obtain ⟨h1, h2, h3, h4⟩ := c.2.2.1 f
        exact ⟨h2, h1, h4, h3, fun _ => ⟨h4, h3⟩⟩
  · change RealBall at a
    change ComplexBall at b
    have c := ball_add_CR.contract M b a
    refine ⟨fun x y hx hy => ?_, fun f => ?_⟩
    · have e : (x.re : ℂ) = x := by apply Complex.ext <;> simp [hx.2]
      show EnclosesC (ball_add_CR M b a) (x + y)
      rw [add_comm x y, ← e]
      exact c.1 y x.re hy hx.1
    · obtain ⟨h1, h2, h3, h4⟩ := c.2.2.1 f
      exact ⟨h2, h1, h4, h3, fun h => Kind.noConfusion h⟩
  · change ComplexBall at a
    change RealBall at b
    have c := ball_add_CR.contract M a b
    refine ⟨fun x y hx hy => ?_, fun f => ?_⟩
    · have e : (y.re : ℂ) = y := by apply Complex.ext <;> simp [hy.2]
      show EnclosesC (ball_add_CR M a b) (x + y)
      rw [← e]
      exact c.1 x y.re hx hy.1
    · obtain ⟨h1, h2, h3, h4⟩ := c.2.2.1 f
      exact ⟨h1, h2, h3, h4, fun h => Kind.noConfusion h⟩
  · change ComplexBall at a b
    cases swap
    · have c := ball_add_CC.contract M a b
      refine ⟨fun x y hx hy => c.1 x y (enclosesLow_of_encloses hx) (enclosesLow_of_encloses hy), fun f => ?_⟩
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := c.2.2.1 f
      exact ⟨h1, h2, h3, h5, fun _ => ⟨⟨h3, h4⟩, ⟨h5, h6⟩⟩⟩
    · have c := ball_add_CC.contract M b a
      refine ⟨fun x y hx hy => ?_, fun f => ?_⟩
      · show EnclosesC (ball_add_CC M b a) (x + y)
        rw [add_comm x y]
        exact c.1 y x (enclosesLow_of_encloses hy) (enclosesLow_of_encloses hx)
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := c.2.2.1 f
        exact ⟨h2, h1, h5, h3, fun _ => ⟨⟨h5, h6⟩, ⟨h3, h4⟩⟩⟩

private lemma negB_spec : (k : Kind) → (a : BallOf k) →
    (negB a).rad = a.rad ∧ (realFin k (negB a) → realFin k a) ∧ ((negB a).hi.IsFin → a.hi.IsFin)
  | .real, a => by
    change RealBall at a
    have h : (ball_neg_R a).hi = a.hi.neg := (ball_neg_R.contract a).1.1
    have r : (ball_neg_R a).rad = a.rad := (ball_neg_R.contract a).1.2.2
    have fin : (ball_neg_R a).hi.IsFin → a.hi.IsFin := fun f => by
      rw [h] at f
      cases e : a.hi <;> rw [e] at f <;> trivial
    exact ⟨r, fin, fin⟩
  | .complex, a => by
    change ComplexBall at a
    have e := (ball_neg_C.contract a).1
    have neg : ∀ v : Float64Val, v.neg.IsFin → v.IsFin := fun v f => by
      cases v <;> trivial
    refine ⟨?_, ?_, ?_⟩
    · show (ball_neg_C a).rad = a.rad
      rw [e]
    · show (ComplexBall.hi (ball_neg_C a)).IsFin → (ComplexBall.hi a).IsFin
      rw [e]; exact neg _
    · show (ball_neg_C a).hi.IsFin ∧ (ball_neg_C a).ihi.IsFin → a.hi.IsFin ∧ a.ihi.IsFin
      rw [e]; exact fun f => ⟨neg _ f.1, neg _ f.2⟩

/-- `evaluate` of `P + Q`, or with `minus` of `P - Q = P + (-Q)`, for two stored ball matrices. -/
def evaluate (M : ArithModel) (minus : Bool) {k₁ k₂ : Kind} {m n : ℕ} (P : BallMat k₁ m n) (Q : BallMat k₂ m n) :
    Prog (BallMat (Kind.join k₁ k₂) m n) :=
  Prog.any fun D => ∀ i j, ∃ swap, D i j = addEntry M swap k₁ k₂ (P i j) (if minus then negB (Q i j) else Q i j)

/-- **Conclusions 1 and 2 of the page for `P ± Q`.** The result encloses the exact sum or difference. Where its radius is
finite, the radii of `P` and `Q` are finite and so are the high words of their real parts; all high words if the two
have one type. -/
theorem evaluate.contract (M : ArithModel) (minus : Bool) {k₁ k₂ : Kind} {m n : ℕ} {P : BallMat k₁ m n}
    {Q : BallMat k₂ m n} {D : BallMat (Kind.join k₁ k₂) m n} (h : D ∈ evaluate M minus P Q) :
    (∀ X Y, EnclosesMat P X → EnclosesMat Q Y → EnclosesMat D (if minus then X - Y else X + Y)) ∧
    ∀ i j, (D i j).rad.IsFin → (P i j).rad.IsFin ∧ (Q i j).rad.IsFin ∧ realFin k₁ (P i j) ∧ realFin k₂ (Q i j) ∧
      (k₁ = k₂ → (P i j).hi.IsFin ∧ (Q i j).hi.IsFin) := by
  refine ⟨fun X Y hX hY i j => ?_, fun i j f => ?_⟩
  · obtain ⟨swap, e⟩ := h i j
    rw [e]
    cases minus
    · exact (addEntry_spec M swap _ _ _ _).1 _ _ (hX i j) (hY i j)
    · rw [if_pos rfl, if_pos rfl, Matrix.sub_apply, sub_eq_add_neg]
      exact (addEntry_spec M swap _ _ _ _).1 _ _ (hX i j) (negB_encloses (hY i j))
  · obtain ⟨swap, e⟩ := h i j
    rw [e] at f
    have s := (addEntry_spec M swap _ _ _ _).2 f
    cases minus
    · exact s
    · rw [if_pos rfl] at s
      have n := negB_spec k₂ (Q i j)
      exact ⟨s.1, n.1 ▸ s.2.1, s.2.2.1, n.2.1 s.2.2.2.1, fun h => ⟨(s.2.2.2.2 h).1, n.2.2 (s.2.2.2.2 h).2⟩⟩

theorem evaluate.exists_result (M : ArithModel) (minus : Bool) {k₁ k₂ : Kind} {m n : ℕ} (P : BallMat k₁ m n)
    (Q : BallMat k₂ m n) : ∃ D, D ∈ evaluate M minus P Q :=
  ⟨fun i j => addEntry M false k₁ k₂ (P i j) (if minus then negB (Q i j) else Q i j), fun _ _ => ⟨false, rfl⟩⟩

/-! ### The assumptions on the tables can be met

Thirteen primes below 256, with their product above `2^100`: enough for `B = 80`, the most that is asked here
(`plan40`, and `bits = 24` for the other two). Real matrices: kind 0, one channel each. Complex matrices: kind 2, three
channels each. The program's own tables are those of `choose_moduli`; this table only shows that `BackendFits` is not
empty. -/

private def exMod (m : ℕ) : ℕ := [251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181].getD m 1

private def exWeight (m : ℕ) : ℕ :=
  [781356930181602818376111123527,
    625983368897485820020440127690,
    513994831951270933031726600961,
    1738936509994315605977075493892,
    781131960577442848276285955969,
    2022253258377258628011910199793,
    1662284600098563882862734412108,
    520918184639065552733326310727,
    281580171537088740003451388378,
    1181515237539068957468601569508,
    960335403683885352016553818394,
    372359441499005589126593891961,
    1488377978534866639945995173375].getD m 0

private def exP : ℕ := 2155171312918486894641801011047

private def exChannels (cx : Bool) : ℕ := if cx then 3 else 1

private noncomputable def exPlan (cx : Bool) : Plan :=
  { root := fun _ => 0
    B := 80
    chan_mod := fun ch => exMod (ch / exChannels cx)
    basis :=
      { n_mod := 13, n_chan := 13 * exChannels cx, n_digits := 3, n_words := 2
        modulus := exMod
        magic := fun m => BitVec.ofNat 32 ((2 ^ 32 + exMod m - 1) / exMod m)
        kind := fun _ => if cx then 2 else 0
        chan0 := fun m => exChannels cx * m
        byte_w := fun m t => BitVec.ofNat 32 (byte_weights (exMod m) 1 t)
        byte_w_j := fun _ _ => 0
        off_re := fun m => BitVec.ofNat 32 (nonneg_mod (-(2 ^ 63)) (exMod m) + exMod m / 2)
        off_plus := fun m => BitVec.ofNat 32 (nonneg_mod (-2 * 2 ^ 63) (exMod m) + exMod m / 2)
        off_minus := fun _ => 0
        crt_re := fun m l => exactly (digit38 (exWeight m) l)
        crt_im := fun m l => exactly (digit38 (exWeight m) l)
        prod_digits := fun l => exactly (digit38 exP l)
        quot1 := float64Zero, quot2 := float64Zero, quot3 := float64Zero } }

private lemma exPlan_fits (cx : Bool) (bits : ℕ) (small : bits + bits ≤ 80) (two : to_integers.n_words bits = 2) :
    PlanFits cx bits (exPlan cx) := by
  have range : ∀ m < 13, 2 ≤ exMod m ∧ exMod m ≤ 256 := by decide
  have coprime : ∀ m < 13, ∀ m' < 13, m ≠ m' → Nat.Coprime (exMod m) (exMod m') := by decide
  have weights : ∀ m < 13, exWeight m < exP ∧ exWeight m % exMod m = 1 ∧
      ∀ m' < 13, m' ≠ m → exWeight m % exMod m' = 0 := by decide
  have one : ∀ m < 13, (1 : ℕ) % exMod m = 1 := by decide
  have bytes : ∀ m < 13, ∀ t < 2, byte_weights (exMod m) 1 t < 2 ^ 32 := by decide
  have magic : ∀ m < 13, (2 ^ 32 + exMod m - 1) / exMod m < 2 ^ 32 := by decide
  have off0 : ∀ m < 13, nonneg_mod (-(2 ^ 63)) (exMod m) + exMod m / 2 < 2 ^ 32 := by decide
  have off2 : ∀ m < 13, nonneg_mod (-2 * 2 ^ 63) (exMod m) + exMod m / 2 < 2 ^ 32 := by decide
  have product : plan_product (exPlan cx).basis = exP := by
    show ∏ m ∈ Finset.range 13, exMod m = exP
    decide
  have size : ∑ m ∈ Finset.range 13, exMod m * ((if cx then 2 else 0) + 1) < 2 ^ 15 := by
    cases cx <;> decide
  have channels : n_channels cx (if cx then 2 else 0) = exChannels cx := by cases cx <;> rfl
  have pos : 0 < exChannels cx := by cases cx <;> decide
  have tables : CrtTables cx 3 (exPlan cx).basis (fun _ => 0) := by
    refine ⟨fun m hm => (by have := (range m hm).1; show 0 < exMod m; omega), coprime, fun m _ => ?_, size,
      (by norm_num), ?_, fun m hm c _ => ?_⟩
    · cases cx <;> simp [exPlan]
    · rw [product]; norm_num [exP]
    · obtain ⟨lt, self, others⟩ := weights m hm
      refine ⟨exWeight m, product ▸ lt, fun l _ => ?_, fun m' hm' ne => Nat.dvd_of_mod_eq_zero (others m' hm' ne), ?_⟩
      · split_ifs <;> rfl
      · have unit : weight_unit cx ((exPlan cx).basis.kind m) 0 c = 1 := by
          cases cx <;> simp [weight_unit, exPlan]
        rw [unit, one_mul]
        show exWeight m % exMod m = 1 % exMod m
        rw [self, one m hm]
  refine
    { ok :=
        { L_range := (by show 2 ≤ 3 ∧ 3 ≤ 7; omega)
          tables := tables
          prod := fun l _ => by rw [product]; rfl
          quot := by
            have z : float64Zero.IsFin ∧ 0 ≤ float64Zero.val := ⟨trivial, le_of_eq val_float64Zero.symm⟩
            exact ⟨z, z, z⟩
          size_P := by
            rw [product]
            show (2 : ℝ) ^ (80 + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ (exP : ℝ)
            norm_num [exP]
          range := range
          split := fun h m _ k1 => by
            subst h
            exact absurd k1 (show ¬(2 = 1) by omega)
          channels := fun m _ c hc => by
            change c < n_channels cx (if cx then 2 else 0) at hc
            rw [channels] at hc
            show exMod ((exChannels cx * m + c) / exChannels cx) = exMod m
            rw [Nat.mul_add_div pos, Nat.div_eq_of_lt hc, add_zero] }
      bits_fit := small
      words := two.symm
      tables := ?_
      apart := fun m _ m' _ ne => ?_ }
  · refine
      { words := Or.inl rfl
        count := (by show 13 ≤ 48; omega)
        range := range
        magic := fun m hm => ?_
        kinds := fun m _ => by cases cx <;> simp [exPlan]
        weight := fun m hm t ht => ?_
        off_re := fun m hm _ => ?_
        split := fun m _ k1 => by
          exfalso
          cases cx <;> simp [exPlan] at k1
        inert := fun m hm _ => ?_ }
    · show (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (magic m hm)]
      rfl
    · show (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bytes m hm t ht)]
      rfl
    · show (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (off0 m hm)]
      rfl
    · show (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (off2 m hm)]
      rfl
  · show exChannels cx * m + n_channels cx (if cx then 2 else 0) ≤ exChannels cx * m' ∨
      exChannels cx * m' + n_channels cx (if cx then 2 else 0) ≤ exChannels cx * m
    rw [channels]
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · left
      have := Nat.mul_le_mul_left (exChannels cx) h
      rwa [Nat.mul_succ] at this
    · right
      have := Nat.mul_le_mul_left (exChannels cx) h
      rwa [Nat.mul_succ] at this

/-- `BackendFits` can be met, with `sharp` on and off. -/
theorem BackendFits.exists_backend (sharp : Bool) : ∃ S : Backend, S.sharp = sharp ∧ BackendFits S :=
  ⟨⟨24, sharp, exPlan, exPlan false⟩, rfl, (by show 24 ≤ 24 ∧ 24 ≤ 124; omega),
    fun cx => exPlan_fits cx 24 (by omega) (by decide), exPlan_fits false 40 (by omega) (by decide)⟩

end arith.MatrixCallsLong

#print axioms arith.MatrixCallsLong.product.contract
#print axioms arith.MatrixCallsLong.longWay.contract
#print axioms arith.MatrixCallsLong.longWay.exists_result
#print axioms arith.MatrixCallsLong.evaluate.contract
#print axioms arith.MatrixCallsLong.BackendFits.exists_backend
-- the contracts of the two files under this one, printed here for the second reading
#print axioms arith.residue_product.crt_tile.contract
#print axioms arith.residue_product.product_of_integers.once
#print axioms arith.residue_product.product_of_integers.contract
#print axioms arith.residue_product.product_of_integers.middleFits
#print axioms arith.residue_product.product_of_integers.secondFits
