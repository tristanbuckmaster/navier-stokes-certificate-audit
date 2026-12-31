import Audit.Common.SweepLinkAbs

/-!
# `scale_pow2` in `eliminate_front_dense`: a model of the wrapper over the kernel, and `Scales` for it

`arith/front.py:57-76`, written here by hand: the wrapper walks over chunks of 32,768 rows and starts
`fk_scale_pow2` for each; with `lower` a chunk below the first one treats all columns left of its bottom. `scale e n0 n`
is what `eliminate_front_dense` does with it: at `n0 = 0` one call on the lower triangle (`factor.py:1202`), else the
columns left of `n0` and then the block `[n0, n)` (`factor.py:1242-1243`), with the exponents `-e`.

Proved: `scales`: `Scales` (`FactorAux.lean`) for the model, from `scale_pow2_kernel.contract`. `scale_example`: a
result exists for data that are not 0.

Assumed inside the model:
* no report is lost: the bit of the fault word is not set in any call of a result (`raise_if_fault`; `Assumptions.md`, section 8, N27 (e));
* the exponents are C ints, below `2^30` in size;
* the memory layout (`ScaleFits`): the two arrays have one stride and do not overlap.
The columns left of `n0` get no column exponents (`None`, line 1242) if `e` is 0 there, which holds at the only call
with `n0 > 0` (`dense_rest`); for other `e` the model passes `-e`, so that `Scales` holds for all `e`.
Not proved: that the model is the program.
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open arith.kernels.front_kernels
open arith.kernels.balls (Memory)
open Common.SweepLink (word isCx)

namespace Common.GapDense

/-- A block of pairs, by (row, column). -/
abbrev Block (k : Kind) := ℕ → ℕ → PairOf k

/-- Where the two arrays of one call lie, and what is in the memory before it. -/
structure ScaleLayout where
  hi : ℤ
  lo : ℤ
  ld : ℤ
  before : Memory

/-- The arguments of one start of `fk_scale_pow2` (`front.py:72-76`; `strict = 0`). -/
def scaleCall (k : Kind) (lower : Bool) (nrow ncol : ℕ) (er : ℕ → ℤ) (ec : Option (ℕ → ℤ)) (l : ScaleLayout) :
    ScaleCall :=
  { cx := isCx k, hi := l.hi, lo := some l.lo, ld := l.ld, nrow := nrow, ncol := ncol, e_row := some er, e_col := ec,
    lower := lower, strict := false }

/-- The memory holds the two words of the block, the entries have different places, the two arrays do not overlap. -/
structure ScaleFits {k : Kind} (C : ScaleCall) (V : Block k) (l : ScaleLayout) : Prop where
  his : ∀ i < C.nrow, ∀ j < C.ncol, ∀ c < width C.cx, l.before (l.hi + C.place i j c) = word (V i j).hi c
  los : ∀ i < C.nrow, ∀ j < C.ncol, ∀ c < width C.cx, l.before (l.lo + C.place i j c) = word (V i j).lo c
  places : ∀ i j i' j' : ℕ, j < C.ncol → j' < C.ncol → (i : ℤ) * C.ld + j = i' * C.ld + j' → i = i' ∧ j = j'
  apart : ∀ i j i' j' c c' : ℕ, i < C.nrow → i' < C.nrow → j < C.ncol → j' < C.ncol → c < width C.cx →
    c' < width C.cx → l.hi + C.place i j c ≠ l.lo + C.place i' j' c'

/-- The number whose words lie at `base + place c`. -/
def readWord : (k : Kind) → Memory → ℤ → (ℕ → ℤ) → NumOf k
  | .real, m, base, p => (m (base + p 0) : Float64Val)
  | .complex, m, base, p => ((m (base + p 0), m (base + p 1)) : ComplexF)

/-- One start of the kernel on a block, then no report. -/
noncomputable def kernelBlock (M : ArithModel) {k : Kind} (lower : Bool) (nrow ncol : ℕ) (er : ℕ → ℤ)
    (ec : Option (ℕ → ℤ)) (V : Block k) : Prog (Block k) := do
  let l ← Prog.any fun l : ScaleLayout => ScaleFits (scaleCall k lower nrow ncol er ec l) V l
  let o ← scale_pow2_kernel M (scaleCall k lower nrow ncol er ec l) ((ncol + 255) / 256, nrow) l.before
  Prog.require (¬ FaultWord.Mark o.2)
  let C := scaleCall k lower nrow ncol er ec l
  pure fun i j => if i < nrow ∧ j < ncol then
    ⟨readWord k o.1 l.hi (C.place i j), readWord k o.1 l.lo (C.place i j)⟩ else V i j

/-- Lines 65-76: chunk number `t` of the rows. -/
noncomputable def chunkStep (M : ArithModel) {k : Kind} (lower : Bool) (rows cols : ℕ) (er : ℕ → ℤ)
    (ec : Option (ℕ → ℤ)) (t : ℕ) (W : Block k) : Prog (Block k) := do
  let top := t * 32768
  let bottom := min rows (top + 32768)
  let B ← kernelBlock M (lower && t == 0) (bottom - top) (if lower = true ∧ 0 < t then bottom else cols)
    (fun i => er (top + i)) ec (fun i j => W (top + i) j)
  pure fun i j => if top ≤ i ∧ i < bottom then B (i - top) j else W i j

/-- The first `t` chunks. -/
noncomputable def chunks (M : ArithModel) {k : Kind} (lower : Bool) (rows cols : ℕ) (er : ℕ → ℤ)
    (ec : Option (ℕ → ℤ)) (V : Block k) : ℕ → Prog (Block k)
  | 0 => pure V
  | t + 1 => chunks M lower rows cols er ec V t >>= chunkStep M lower rows cols er ec t

/-- `scale_pow2(h, l, row_exp, col_exp, lower)` on a block with `rows` rows and `cols` columns. -/
noncomputable def scalePow2 (M : ArithModel) {k : Kind} (lower : Bool) (rows cols : ℕ) (er : ℕ → ℤ)
    (ec : Option (ℕ → ℤ)) (V : Block k) : Prog (Block k) :=
  chunks M lower rows cols er ec V ((rows + 32767) / 32768)

/-- The scalings of `eliminate_front_dense` (`factor.py:1202` and `1242-1243`). -/
noncomputable def scale (M : ArithModel) {k : Kind} (e : ℕ → ℤ) (n0 n : ℕ) (V : ℕ × ℕ → PairOf k) :
    Prog (ℕ × ℕ → PairOf k) := do
  Prog.require (∀ i < n, |e i| < 2 ^ 30)
  let A ← (if n0 = 0 then pure fun i j => V (n0 + i, j) else
    scalePow2 M false (n - n0) n0 (fun i => -e (n0 + i))
      (if ∀ j < n0, e j = 0 then none else some fun j => -e j) (fun i j => V (n0 + i, j)) : Prog (Block k))
  let B ← scalePow2 M true (n - n0) (n - n0) (fun i => -e (n0 + i)) (some fun j => -e (n0 + j))
    (fun i j => V (n0 + i, n0 + j))
  pure fun p => if n0 ≤ p.1 ∧ p.1 < n ∧ p.2 < n then
    (if p.2 < n0 then A (p.1 - n0) p.2 else B (p.1 - n0) (p.2 - n0)) else V p

/-- What a scaled entry `w` has to do with the entry `v`, at the exponent `E`. -/
def Done {k : Kind} (E : ℤ) (v w : PairOf k) : Prop :=
  |E| ≤ 900 ∧ (ImZero v → ImZero w) ∧
    (w.IsFin → v.IsFin ∧ abs1 (w.val - ((2 : ℝ) ^ E : ℝ) * v.val) ≤ (2 : ℝ) ^ (-1073 : ℤ))

private lemma mul_zero_pow2 (M : ArithModel) (E : ℤ) (h : |E| ≤ 900) :
    M.mul_rn float64Zero (Rnd2aDefs.pow2i E) = float64Zero := by
  have e := abs_le.1 h
  have f2 : (Rnd2aDefs.pow2i E).IsFin := by
    rw [Rnd2aDefs.pow2i_eq E (by omega) (by omega)]; trivial
  rw [mul_rn_finite M isFin_float64Zero f2]
  have z : float64Zero.val = 0 := val_float64Zero
  have r : M.rn 0 = 0 := rn_of_unbounded M isFloat64Unbounded_zero
  have f : (roundRNVal M.rn M.rn_mem (0 : ℝ)).IsFin := by
    rw [roundRNVal_isFin_iff, r, abs_zero]; exact omegaMax_nonneg
  have v : (roundRNVal M.rn M.rn_mem (0 : ℝ)).val = 0 := by rw [roundRNVal_val M f, r]
  rw [z, zero_mul]
  obtain ⟨a, ha, q⟩ := exists_finite_of_isFin f
  rw [q] at v ⊢
  change a = 0 at v
  subst v
  rfl

/-- One word, from what the kernel says without a report. -/
private def WordDone (M : ArithModel) (E : ℤ) (x y : Float64Val) : Prop :=
  y = M.mul_rn x (Rnd2aDefs.pow2i E) ∧ (x.IsFin → |y.val - x.val * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ))

private lemma wordDone_of_scaled {M : ArithModel} {E : ℤ} {x y : Float64Val} (h : Scaled M false E x y) :
    WordDone M E x y := by
  refine ⟨h.1, fun f => ?_⟩
  rcases (h.2 f).2.2 with e | ⟨-, -, -, -, b⟩
  · rw [e, sub_self, abs_zero]; positivity
  · exact b

private lemma two_le : 4 * (2 : ℝ) ^ (-1075 : ℤ) = (2 : ℝ) ^ (-1073 : ℤ) := by
  rw [show (-1073 : ℤ) = -1075 + 2 by norm_num, zpow_add₀ (two_ne_zero' ℝ), mul_comm]
  norm_num

/-- The pair from its words. -/
private lemma done_of_words (M : ArithModel) {k : Kind} (E : ℤ) (small : |E| ≤ 900) (v w : PairOf k)
    (hi : ∀ c < width (isCx k), (word v.hi c).IsFin ∧ (word w.hi c).IsFin ∧ WordDone M E (word v.hi c) (word w.hi c))
    (lo : ∀ c < width (isCx k), WordDone M E (word v.lo c) (word w.lo c) ∧
      (¬ (word v.lo c).IsFin → ¬ (word w.lo c).IsFin)) : Done E v w := by
  refine ⟨small, ?_⟩
  have pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-1075 : ℤ) := by positivity
  cases k with
  | real =>
    have w1 : 0 < width (isCx .real) := by simp [isCx, width]
    obtain ⟨hf, -, hd⟩ := hi 0 w1
    obtain ⟨ld, ln⟩ := lo 0 w1
    refine ⟨fun _ => trivial, fun fin => ?_⟩
    have lf : (word v.lo 0).IsFin := by
      by_contra c
      exact ln c fin.2
    refine ⟨⟨hf, lf⟩, ?_⟩
    have a := hd.2 hf
    have b := ld.2 lf
    have e : w.val - ((2 : ℝ) ^ E : ℝ) * v.val = ((((word w.hi 0).val - (word v.hi 0).val * (2 : ℝ) ^ E)
        + ((word w.lo 0).val - (word v.lo 0).val * (2 : ℝ) ^ E) : ℝ) : ℂ) := by
      change ((Float64Val.val w.hi : ℝ) : ℂ) + ((Float64Val.val w.lo : ℝ) : ℂ) - (((2 : ℝ) ^ E : ℝ) : ℂ) *
        (((Float64Val.val v.hi : ℝ) : ℂ) + ((Float64Val.val v.lo : ℝ) : ℂ)) = _
      change _ = ((((Float64Val.val w.hi - Float64Val.val v.hi * (2 : ℝ) ^ E)
        + (Float64Val.val w.lo - Float64Val.val v.lo * (2 : ℝ) ^ E) : ℝ)) : ℂ)
      push_cast; ring
    rw [e]
    unfold abs1
    rw [Complex.ofReal_re, Complex.ofReal_im, abs_zero, add_zero, ← two_le]
    refine (abs_add_le _ _).trans ?_
    linarith
  | complex =>
    have w0 : 0 < width (isCx .complex) := by simp [isCx, width]
    have w1 : 1 < width (isCx .complex) := by simp [isCx, width]
    obtain ⟨hf0, -, hd0⟩ := hi 0 w0
    obtain ⟨hf1, -, hd1⟩ := hi 1 w1
    obtain ⟨ld0, ln0⟩ := lo 0 w0
    obtain ⟨ld1, ln1⟩ := lo 1 w1
    refine ⟨fun iz => ?_, fun fin => ?_⟩
    · obtain ⟨z1, z2⟩ := iz
      have e1 : word w.hi 1 = float64Zero := by
        have zz : word v.hi 1 = float64Zero := z1
        rw [hd1.1, zz]; exact mul_zero_pow2 M E small
      have e2 : word w.lo 1 = float64Zero := by
        have zz : word v.lo 1 = float64Zero := z2
        rw [ld1.1, zz]; exact mul_zero_pow2 M E small
      exact ⟨e1, e2⟩
    have lf0 : (word v.lo 0).IsFin := by
      by_contra c
      exact ln0 c fin.2.1
    have lf1 : (word v.lo 1).IsFin := by
      by_contra c
      exact ln1 c fin.2.2
    refine ⟨⟨⟨hf0, hf1⟩, ⟨lf0, lf1⟩⟩, ?_⟩
    have a0 := hd0.2 hf0
    have a1 := hd1.2 hf1
    have b0 := ld0.2 lf0
    have b1 := ld1.2 lf1
    have re : (w.val - ((2 : ℝ) ^ E : ℝ) * v.val).re = ((word w.hi 0).val - (word v.hi 0).val * (2 : ℝ) ^ E)
        + ((word w.lo 0).val - (word v.lo 0).val * (2 : ℝ) ^ E) := by
      simp [PairOf.val, NumOf.val, ComplexF.val, word, -Complex.ofReal_zpow]
      ring
    have im : (w.val - ((2 : ℝ) ^ E : ℝ) * v.val).im = ((word w.hi 1).val - (word v.hi 1).val * (2 : ℝ) ^ E)
        + ((word w.lo 1).val - (word v.lo 1).val * (2 : ℝ) ^ E) := by
      simp [PairOf.val, NumOf.val, ComplexF.val, word, -Complex.ofReal_zpow]
      ring
    unfold abs1
    rw [re, im, ← two_le]
    refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
    linarith

private lemma word_readWord {k : Kind} (m : Memory) (base : ℤ) (p : ℕ → ℤ) (c : ℕ) (hc : c < width (isCx k)) :
    word (readWord k m base p) c = m (base + p c) := by
  cases k with
  | real =>
    obtain rfl : c = 0 := by simp [isCx, width] at hc; omega
    rfl
  | complex =>
    have : c = 0 ∨ c = 1 := by simp [isCx, width] at hc; omega
    rcases this with rfl | rfl <;> rfl

private lemma readWord_eq {k : Kind} (m : Memory) (base : ℤ) (p : ℕ → ℤ) (x : NumOf k)
    (h : ∀ c < width (isCx k), m (base + p c) = word x c) : readWord k m base p = x := by
  cases k with
  | real => exact h 0 (by simp [isCx, width])
  | complex =>
    exact Prod.ext (h 0 (by simp [isCx, width])) (h 1 (by simp [isCx, width]))

/-- All words of the pair are 0, word by word. -/
private lemma zero_words {k : Kind} (v : PairOf k) (h : ZeroPair v) (c : ℕ) (hc : c < width (isCx k)) :
    word v.hi c = float64Zero ∧ word v.lo c = float64Zero := by
  cases k with
  | real => exact h
  | complex =>
    have : c = 0 ∨ c = 1 := by simp [isCx, width] at hc; omega
    obtain ⟨a, b⟩ := h
    have a' : (v.hi : ComplexF) = (float64Zero, float64Zero) := a
    have b' : (v.lo : ComplexF) = (float64Zero, float64Zero) := b
    rcases this with rfl | rfl
    · exact ⟨congrArg Prod.fst a', congrArg Prod.fst b'⟩
    · exact ⟨congrArg Prod.snd a', congrArg Prod.snd b'⟩

/-- **One start of the kernel** without a report. -/
private lemma kernelBlock_spec (M : ArithModel) {k : Kind} {lower : Bool} {nrow ncol : ℕ} {er : ℕ → ℤ}
    {ec : Option (ℕ → ℤ)} {V W : Block k} (out : W ∈ kernelBlock M lower nrow ncol er ec V)
    (bound : ∀ i < nrow, ∀ j < ncol, -2 ^ 31 ≤ er i + ec.elim 0 (fun b => b j) ∧
      er i + ec.elim 0 (fun b => b j) < 2 ^ 31) :
    (∀ i j, ¬ (i < nrow ∧ j < ncol ∧ (lower = true → j ≤ i)) → W i j = V i j) ∧
    (∀ i < nrow, ∀ j < ncol, (lower = true → j ≤ i) → Done (er i + ec.elim 0 (fun b => b j)) (V i j) (W i j)) ∧
    ∀ i j, ZeroPair (V i j) → W i j = V i j := by
  unfold kernelBlock at out
  obtain ⟨l, hl, ⟨after, changes⟩, ho, _, quiet, e⟩ := out
  have eW := Prog.mem_pure.1 e
  subst eW
  set C := scaleCall k lower nrow ncol er ec l with hC
  have counted : ∀ i j, C.Counted i j ↔ i < nrow ∧ j < ncol ∧ (lower = true → j ≤ i) := fun _ _ => Iff.rfl
  have expo : ∀ i j, C.exp i j = er i + ec.elim 0 (fun b => b j) := fun _ _ => rfl
  have con := scale_pow2_kernel.contract M C ((ncol + 255) / 256, nrow) l.before after changes rfl
    (fun i j h => by
      rw [expo]; exact bound i ((counted i j).1 h).1 j ((counted i j).1 h).2.1)
    (fun i j i' j' h h' q => hl.places i j i' j' ((counted i j).1 h).2.1 ((counted i' j').1 h').2.1 q)
    (fun lo hlo i j i' j' c c' h h' hc hc' => by
      obtain rfl : l.lo = lo := Option.some.inj hlo
      exact hl.apart i j i' j' c c' ((counted i j).1 h).1 ((counted i' j').1 h').1 ((counted i j).1 h).2.1
        ((counted i' j').1 h').2.1 hc hc') ho
  obtain ⟨-, -, unchanged, -, ok, -⟩ := con
  have ok' := ok quiet
  have keep : ∀ i j, i < nrow → j < ncol → ¬ (lower = true → j ≤ i) → ∀ c < width C.cx,
      after (l.hi + C.place i j c) = l.before (l.hi + C.place i j c) ∧
      after (l.lo + C.place i j c) = l.before (l.lo + C.place i j c) := by
    intro i j hi hj nc c hc
    have same : ∀ i' j' c', C.Counted i' j' → c' < width C.cx → C.place i j c = C.place i' j' c' → False := by
      intro i' j' c' h' hc' q
      have h'' := (counted i' j').1 h'
      have key : (i : ℤ) * C.ld + j = i' * C.ld + j' := by
        unfold ScaleCall.place at q
        have w : (width C.cx : ℤ) = 1 ∨ (width C.cx : ℤ) = 2 := by unfold width; split_ifs <;> simp
        rcases w with w | w <;> rw [w] at q
        · have : width C.cx = 1 := by exact_mod_cast w
          omega
        · have : width C.cx = 2 := by exact_mod_cast w
          omega
      obtain ⟨rfl, rfl⟩ := hl.places i j i' j' hj h''.2.1 key
      exact nc h''.2.2
    constructor
    · refine unchanged _ fun i' j' h' _ ⟨c', hc', q⟩ => ?_
      rcases q with q | ⟨lo, hlo, q⟩
      · exact same i' j' c' h' hc' (add_left_cancel q)
      · obtain rfl : l.lo = lo := Option.some.inj hlo
        exact hl.apart i j i' j' c c' hi ((counted i' j').1 h').1 hj ((counted i' j').1 h').2.1 hc hc' q
    · refine unchanged _ fun i' j' h' _ ⟨c', hc', q⟩ => ?_
      rcases q with q | ⟨lo, hlo, q⟩
      · exact hl.apart i' j' i j c' c ((counted i' j').1 h').1 hi ((counted i' j').1 h').2.1 hj hc' hc q.symm
      · obtain rfl : l.lo = lo := Option.some.inj hlo
        exact same i' j' c' h' hc' (add_left_cancel q)
  have kept : ∀ i j, i < nrow → j < ncol → ¬ (lower = true → j ≤ i) →
      (⟨readWord k after l.hi (C.place i j), readWord k after l.lo (C.place i j)⟩ : PairOf k) = V i j := by
    intro i j hi hj nc
    have a : readWord k after l.hi (C.place i j) = (V i j).hi := readWord_eq _ _ _ _ fun c hc => by
      rw [(keep i j hi hj nc c hc).1]; exact hl.his i hi j hj c hc
    have b : readWord k after l.lo (C.place i j) = (V i j).lo := readWord_eq _ _ _ _ fun c hc => by
      rw [(keep i j hi hj nc c hc).2]; exact hl.los i hi j hj c hc
    rw [a, b]
  have words : ∀ i j, i < nrow → j < ncol → (lower = true → j ≤ i) →
      |C.exp i j| ≤ 900 ∧ ∀ c < width (isCx k),
        ((word (V i j).hi c).IsFin ∧ (word (readWord k after l.hi (C.place i j)) c).IsFin ∧
          WordDone M (C.exp i j) (word (V i j).hi c) (word (readWord k after l.hi (C.place i j)) c)) ∧
        (WordDone M (C.exp i j) (word (V i j).lo c) (word (readWord k after l.lo (C.place i j)) c) ∧
          (¬ (word (V i j).lo c).IsFin → ¬ (word (readWord k after l.lo (C.place i j)) c).IsFin)) := by
    intro i j hi hj low
    obtain ⟨small, q⟩ := ok' i j ((counted i j).2 ⟨hi, hj, low⟩)
    refine ⟨small, fun c hc => ?_⟩
    obtain ⟨⟨xf, -, sc⟩, lw⟩ := q c hc
    obtain ⟨sl, nf, -⟩ := lw l.lo rfl
    rw [word_readWord _ _ _ _ hc, word_readWord _ _ _ _ hc]
    have eh : l.before (C.hi + C.place i j c) = word (V i j).hi c := hl.his i hi j hj c hc
    have el : l.before (l.lo + C.place i j c) = word (V i j).lo c := hl.los i hi j hj c hc
    rw [eh] at xf sc
    rw [el] at sl nf
    have f := xf
    exact ⟨⟨f, (sc.2 f).1, wordDone_of_scaled sc⟩, wordDone_of_scaled sl, nf⟩
  refine ⟨fun i j nc => ?_, fun i hi j hj low => ?_, fun i j z => ?_⟩
  all_goals dsimp only
  · by_cases h : i < nrow ∧ j < ncol
    · rw [if_pos h]
      exact kept i j h.1 h.2 fun q => nc ⟨h.1, h.2, q⟩
    · rw [if_neg h]
  · rw [if_pos ⟨hi, hj⟩]
    obtain ⟨small, q⟩ := words i j hi hj low
    exact done_of_words M _ small _ _ (fun c hc => (q c hc).1) (fun c hc => (q c hc).2)
  · by_cases h : i < nrow ∧ j < ncol
    swap
    · rw [if_neg h]
    rw [if_pos h]
    by_cases low : lower = true → j ≤ i
    swap
    · exact kept i j h.1 h.2 low
    obtain ⟨small, q⟩ := words i j h.1 h.2 low
    have a : readWord k after l.hi (C.place i j) = (V i j).hi := by
      refine readWord_eq _ _ _ _ fun c hc => ?_
      have r := (q c hc).1.2.2.1
      rw [word_readWord _ _ _ _ hc, (zero_words _ z c hc).1] at r
      rw [r, (zero_words _ z c hc).1]; exact mul_zero_pow2 M _ small
    have b : readWord k after l.lo (C.place i j) = (V i j).lo := by
      refine readWord_eq _ _ _ _ fun c hc => ?_
      have r := (q c hc).2.1.1
      rw [word_readWord _ _ _ _ hc, (zero_words _ z c hc).2] at r
      rw [r, (zero_words _ z c hc).2]; exact mul_zero_pow2 M _ small
    rw [a, b]

/-- **The chunks**: rows below the first `t` chunks and columns from `cols` on are unchanged, the entries of the chunks
(with `lower`: on and below the diagonal) are scaled, pairs of zeros stay. -/
private lemma chunks_spec (M : ArithModel) {k : Kind} (lower : Bool) (rows cols : ℕ) (er : ℕ → ℤ)
    (ec : Option (ℕ → ℤ)) (V : Block k) (square : lower = true → rows ≤ cols)
    (bound : ∀ i < rows, ∀ j < cols, -2 ^ 31 ≤ er i + ec.elim 0 (fun b => b j) ∧
      er i + ec.elim 0 (fun b => b j) < 2 ^ 31) :
    ∀ t W, W ∈ chunks M lower rows cols er ec V t →
      (∀ i j, (min rows (t * 32768) ≤ i ∨ cols ≤ j) → W i j = V i j) ∧
      (∀ i < min rows (t * 32768), ∀ j < cols, (lower = true → j ≤ i) →
        Done (er i + ec.elim 0 (fun b => b j)) (V i j) (W i j)) ∧
      ∀ i j, ZeroPair (V i j) → W i j = V i j := by
  intro t
  induction t with
  | zero =>
    intro W out
    obtain rfl := Prog.mem_pure.1 out
    exact ⟨fun _ _ _ => rfl, fun i hi => absurd hi (by omega), fun _ _ _ => rfl⟩
  | succ t ih =>
    intro W' out
    obtain ⟨W, hW, hs⟩ := out
    obtain ⟨outside, done, zeros⟩ := ih W hW
    unfold chunkStep at hs
    obtain ⟨B, hB, e⟩ := hs
    have eW := Prog.mem_pure.1 e
    subst eW
    set top := t * 32768 with htop
    set bottom := min rows (top + 32768) with hbot
    set nc := (if lower = true ∧ 0 < t then bottom else cols) with hnc
    have next : (t + 1) * 32768 = top + 32768 := by rw [htop]; ring
    have ncle : nc ≤ cols := by
      rw [hnc]; split
      · rename_i h
        have := square h.1
        omega
      · exact le_rfl
    obtain ⟨bk, bd, bz⟩ := kernelBlock_spec M hB (fun i hi j hj => bound (top + i) (by omega) j (by omega))
    clear_value top bottom nc
    refine ⟨fun i j h => ?_, fun i hi j hj low => ?_, fun i j z => ?_⟩
    all_goals dsimp only
    · rw [next, ← hbot] at h
      by_cases c : top ≤ i ∧ i < bottom
      · rw [if_pos c]
        have hj : cols ≤ j := by omega
        rw [bk (i - top) j (fun q => by omega), Nat.add_sub_cancel' c.1]
        exact outside i j (Or.inr hj)
      · rw [if_neg c]
        refine outside i j ?_
        omega
    · rw [next, ← hbot] at hi
      by_cases c : top ≤ i
      · rw [if_pos ⟨c, hi⟩]
        have hjn : j < nc := by
          rw [hnc]; split
          · rename_i h
            have := low h.1
            omega
          · exact hj
        have low' : (lower && t == 0) = true → j ≤ i - top := fun q => by
          rw [Bool.and_eq_true, beq_iff_eq] at q
          have := low q.1
          omega
        have d := bd (i - top) (by omega) j hjn low'
        rw [Nat.add_sub_cancel' c] at d
        rwa [outside i j (Or.inl (by omega))] at d
      · rw [if_neg (fun q => c q.1)]
        exact done i (by omega) j hj low
    · by_cases c : top ≤ i ∧ i < bottom
      · rw [if_pos c]
        have q := zeros i j z
        have z' : ZeroPair (W (top + (i - top)) j) := by rw [Nat.add_sub_cancel' c.1, q]; exact z
        rw [bz (i - top) j z', Nat.add_sub_cancel' c.1]
        exact q
      · rw [if_neg c]
        exact zeros i j z

private lemma scalePow2_spec (M : ArithModel) {k : Kind} (lower : Bool) (rows cols : ℕ) (er : ℕ → ℤ)
    (ec : Option (ℕ → ℤ)) (V W : Block k) (square : lower = true → rows ≤ cols)
    (bound : ∀ i < rows, ∀ j < cols, -2 ^ 31 ≤ er i + ec.elim 0 (fun b => b j) ∧
      er i + ec.elim 0 (fun b => b j) < 2 ^ 31) (out : W ∈ scalePow2 M lower rows cols er ec V) :
    (∀ i < rows, ∀ j < cols, (lower = true → j ≤ i) → Done (er i + ec.elim 0 (fun b => b j)) (V i j) (W i j)) ∧
      ∀ i j, ZeroPair (V i j) → W i j = V i j := by
  obtain ⟨-, done, zeros⟩ := chunks_spec M lower rows cols er ec V square bound _ W out
  refine ⟨fun i hi => done i ?_, zeros⟩
  omega

/-- **`Scales`** (the hypothesis `hscale`) for the model of the scalings. -/
theorem scales (M : ArithModel) (k : Kind) : Scales (scale M (k := k)) := by
  intro e n0 n V W out
  unfold scale at out
  obtain ⟨_, small, A, hA, B, hB, q⟩ := out
  have eW := Prog.mem_pure.1 q
  subst eW
  have size : ∀ i < n, -2 ^ 30 < e i ∧ e i < 2 ^ 30 := fun i hi => abs_lt.1 (small i hi)
  have vB := scalePow2_spec M true (n - n0) (n - n0) (fun i => -e (n0 + i)) (some fun j => -e (n0 + j))
    (fun i j => V (n0 + i, n0 + j)) B (fun _ => le_rfl) (fun i hi j hj => by
      have a := size (n0 + i) (by omega)
      have b := size (n0 + j) (by omega)
      simp only [Option.elim_some]
      omega) hB
  have vA : n0 ≠ 0 → (∀ i < n - n0, ∀ j < n0, Done (-(e (n0 + i) + e j)) (V (n0 + i, j)) (A i j)) ∧
      ∀ i j, ZeroPair (V (n0 + i, j)) → A i j = V (n0 + i, j) := by
    intro ne
    rw [if_neg ne] at hA
    set ec : Option (ℕ → ℤ) := (if ∀ j < n0, e j = 0 then none else some fun j => -e j) with hec
    have val : ∀ j < n0, ec.elim 0 (fun b => b j) = -e j := by
      intro j hj
      rw [hec]; split
      · rename_i h
        simp [h j hj]
      · rfl
    have v := scalePow2_spec M false (n - n0) n0 (fun i => -e (n0 + i)) ec (fun i j => V (n0 + i, j)) A
      (fun h => absurd h (by simp)) (fun i hi j hj => by
        have a := size (n0 + i) (by omega)
        have b := size j (by omega)
        rw [val j hj]
        omega) hA
    refine ⟨fun i hi j hj => ?_, v.2⟩
    have d := v.1 i hi j hj (by simp)
    rw [val j hj] at d
    have q : -e (n0 + i) + -e j = -(e (n0 + i) + e j) := by ring
    rwa [q] at d
  have entry : ∀ i j, n0 ≤ i → i < n → j ≤ i → Done (-(e i + e j)) (V (i, j))
      (if j < n0 then A (i - n0) j else B (i - n0) (j - n0)) := by
    intro i j h0 hi ji
    by_cases c : j < n0
    · rw [if_pos c]
      have d := (vA (by omega)).1 (i - n0) (by omega) j c
      rwa [Nat.add_sub_cancel' h0] at d
    · rw [if_neg c]
      have d := vB.1 (i - n0) (by omega) (j - n0) (by omega) (fun _ => by omega)
      simp only [Option.elim_some] at d
      rw [Nat.add_sub_cancel' h0, Nat.add_sub_cancel' (by omega : n0 ≤ j)] at d
      have q : -e i + -e j = -(e i + e j) := by ring
      rwa [q] at d
  refine ⟨fun i h0 hi => ?_, fun p h => if_neg (fun q => h ⟨q.1, q.2.1⟩), fun p above z => ?_,
    fun i j h0 hi ji => ?_⟩
  · have d := (entry i i h0 hi le_rfl).1
    rw [abs_neg, ← two_mul] at d
    exact d
  · dsimp only
    split
    swap
    · rfl
    rename_i h
    split
    · rename_i c
      omega
    · rename_i c
      have at' : (n0 + (p.1 - n0), n0 + (p.2 - n0)) = p := by
        rw [Nat.add_sub_cancel' h.1, Nat.add_sub_cancel' (by omega : n0 ≤ p.2)]
      have z' : ZeroPair (V (n0 + (p.1 - n0), n0 + (p.2 - n0))) := by rw [at']; exact z
      rw [vB.2 _ _ z', at']
  · have cond : n0 ≤ i ∧ i < n ∧ j < n := ⟨h0, hi, lt_of_le_of_lt ji hi⟩
    dsimp only
    rw [if_pos cond]
    exact (entry i j h0 hi ji).2

/-- The hypotheses hold together and the call returns, for data that are not 0: one real entry with high word 1. -/
theorem scale_example (M : ArithModel) :
    ∃ W, W ∈ scale M (k := .real) (fun _ => 0) 0 1 (fun _ => ⟨float64One, float64Zero⟩) := by
  have p0 : Rnd2aDefs.pow2i 0 = float64One := by
    rw [Rnd2aDefs.pow2i_eq 0 (by omega) (by omega)]
    simp [float64One]
  have mone : M.mul_rn float64One float64One = float64One := by
    rw [mul_rn_finite M (a := float64One) (b := float64One) trivial trivial]
    have r : M.rn 1 = 1 := by
      have h := lit_exact M (x := 1) (by simpa using dyadic 1 0 (by omega) (by norm_num) (by norm_num))
      have v := (lit_val M (x := 1) (by simpa using one_le_omegaMax)).2
      rw [← v]; exact h.2
    have f : (roundRNVal M.rn M.rn_mem (1 : ℝ)).IsFin := by
      rw [roundRNVal_isFin_iff, r, abs_one]; exact one_le_omegaMax
    have v : (roundRNVal M.rn M.rn_mem (1 : ℝ)).val = 1 := by rw [roundRNVal_val M f, r]
    rw [val_float64One, one_mul]
    obtain ⟨a, ha, q⟩ := exists_finite_of_isFin f
    rw [q] at v ⊢
    change a = 1 at v
    subst v
    rfl
  have mzero : M.mul_rn float64Zero float64One = float64Zero := by
    rw [← p0]; exact mul_zero_pow2 M 0 (by norm_num)
  set before : Memory := fun a => if a = 0 then float64One else float64Zero with hb
  set l : ScaleLayout := ⟨0, 1, 1, before⟩ with hl
  set er : ℕ → ℤ := fun i => -(fun _ : ℕ => (0 : ℤ)) (0 + i) with her
  set ec : Option (ℕ → ℤ) := some fun j => -(fun _ : ℕ => (0 : ℤ)) (0 + j) with hec
  set C := scaleCall .real true 1 1 er ec l with hC
  have place : ∀ i j c : ℕ, i < 1 → j < 1 → c < 1 → C.place i j c = 0 := by
    intro i j c hi hj hc
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain rfl : c = 0 := by omega
    simp [hC, scaleCall, ScaleCall.place, hl]
  have fits : ScaleFits (k := .real) C (fun _ _ => ⟨float64One, float64Zero⟩) l := by
    refine ⟨fun i hi j hj c hc => ?_, fun i hi j hj c hc => ?_, fun i j i' j' hj hj' q => ?_,
      fun i j i' j' c c' hi hi' hj hj' hc hc' q => ?_⟩
    · rw [place i j c hi hj hc]
      rfl
    · rw [place i j c hi hj hc]
      rfl
    · change j < 1 at hj
      change j' < 1 at hj'
      change (i : ℤ) * 1 + j = (i' : ℤ) * 1 + j' at q
      omega
    · rw [place i j c hi hj hc, place i' j' c' hi' hj' hc'] at q
      change (0 : ℤ) + 0 = 1 + 0 at q
      omega
  obtain ⟨⟨after, changes⟩, ho⟩ := scale_pow2_kernel.exists_result M C ((1 + 255) / 256, 1) l.before
  have counted : ∀ i j, C.Counted i j → i = 0 ∧ j = 0 := by
    intro i j h
    have a : i < 1 := h.1
    have b : j < 1 := h.2.1
    omega
  have e0 : C.exp 0 0 = 0 := by simp [hC, scaleCall, ScaleCall.exp, her, hec]
  have quiet : ¬ FaultWord.Mark changes := by
    have con := scale_pow2_kernel.contract M C ((1 + 255) / 256, 1) l.before after changes rfl
      (fun i j h => by
        obtain ⟨rfl, rfl⟩ := counted i j h
        rw [e0]; norm_num)
      (fun i j i' j' h h' _ => by
        obtain ⟨rfl, rfl⟩ := counted i j h
        obtain ⟨rfl, rfl⟩ := counted i' j' h'
        exact ⟨rfl, rfl⟩)
      (fun lo hlo i j i' j' c c' h h' hc hc' q => by
        obtain rfl : l.lo = lo := Option.some.inj hlo
        obtain ⟨rfl, rfl⟩ := counted i j h
        obtain ⟨rfl, rfl⟩ := counted i' j' h'
        have c0 : c = 0 := by change c < 1 at hc; omega
        have c0' : c' = 0 := by change c' < 1 at hc'; omega
        subst c0 c0'
        change l.hi + C.place 0 0 0 = l.lo + C.place 0 0 0 at q
        rw [place 0 0 0 (by omega) (by omega) (by omega)] at q
        simp [hl] at q) ho
    intro mark
    obtain ⟨i, j, h, bad⟩ := con.2.1.1 mark
    obtain ⟨rfl, rfl⟩ := counted i j h
    rw [e0] at bad
    have keptOne : ¬ Lost M false 0 float64One := by
      intro q
      apply q.1
      rw [neg_zero, p0, mone, mone]
      simp [float64One, Rnd2aDefs.fEq]
    have keptZero : ¬ Lost M false 0 float64Zero := by
      intro q
      apply q.1
      rw [neg_zero, p0, mzero, mzero]
      simp [float64Zero, Rnd2aDefs.fEq]
    rcases bad with bad | ⟨c, hc, bad⟩
    · norm_num at bad
    have c0 : c = 0 := by change c < 1 at hc; omega
    subst c0
    have p00 : C.place 0 0 0 = 0 := place 0 0 0 (by omega) (by omega) (by omega)
    have eh : l.before (C.hi + C.place 0 0 0) = float64One := by rw [p00]; rfl
    rcases bad with high | ⟨lo, hlo, low⟩
    · rw [eh] at high
      rcases high with high | high
      · apply high
        rw [p0, mone]
        have big : (10 : ℝ) ^ 300 ≤ omegaMax := by
          refine le_trans ?_ (two_zpow_le_omegaMax (e := 1000) (by norm_num))
          change (10 : ℝ) ^ (3 * 100) ≤ (2 : ℝ) ^ (((10 * 100 : ℕ)) : ℤ)
          rw [zpow_natCast, pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) 100
        have v := lit_val M (x := 10 ^ 300) (by rw [abs_of_nonneg (by positivity)]; exact big)
        have two : (2 : ℝ) ≤ M.rn (10 ^ 300) := by
          have h2 := lit_exact M (x := 2) (by simpa using dyadic 2 0 (by omega) (by norm_num) (by norm_num))
          have v2 := (lit_val M (x := 2) (by
            rw [abs_two]
            exact le_trans (by norm_num) (two_zpow_le_omegaMax (e := 1) (by norm_num)))).2
          have r2 : M.rn 2 = 2 := by rw [← v2]; exact h2.2
          rw [← r2]
          exact rn_mono M (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
        obtain ⟨t, ht, q⟩ := exists_finite_of_isFin v.1
        have tv : t = M.rn (10 ^ 300) := by
          have := v.2
          rw [q] at this
          exact this
        rw [q]
        change |(1 : ℝ)| < t
        rw [abs_one, tv]
        linarith
      · exact keptOne high
    · obtain rfl : l.lo = lo := Option.some.inj hlo
      have el : l.before (l.lo + C.place 0 0 0) = float64Zero := by rw [p00]; rfl
      rw [el] at low
      exact keptZero low
  have kb : ∃ B, B ∈ kernelBlock M (k := .real) true 1 1 er ec (fun _ _ => ⟨float64One, float64Zero⟩) := by
    unfold kernelBlock
    exact ⟨fun i j => if i < 1 ∧ j < 1 then ⟨readWord .real after l.hi (C.place i j),
        readWord .real after l.lo (C.place i j)⟩ else ⟨float64One, float64Zero⟩,
      l, fits, (after, changes), ho, (), quiet, rfl⟩
  obtain ⟨B, hB⟩ := kb
  have sb : ∃ B', B' ∈ scalePow2 M (k := .real) true 1 1 er ec (fun _ _ => ⟨float64One, float64Zero⟩) := by
    change ∃ B', B' ∈ chunks M (k := .real) true 1 1 er ec (fun _ _ => ⟨float64One, float64Zero⟩) 1
    refine Prog.exists_bind (Prog.exists_pure _) fun W hW => ?_
    obtain rfl := Prog.mem_pure.1 hW
    unfold chunkStep
    exact Prog.exists_bind ⟨B, hB⟩ fun _ _ => Prog.exists_pure _
  obtain ⟨B', hB'⟩ := sb
  unfold scale
  refine Prog.exists_bind ⟨(), show ∀ i < 1, |(0 : ℤ)| < 2 ^ 30 from fun _ _ => by norm_num⟩ fun _ _ => ?_
  refine Prog.exists_bind ?_ fun _ _ => Prog.exists_bind ⟨B', hB'⟩ fun _ _ => Prog.exists_pure _
  rw [if_pos rfl]
  exact Prog.exists_pure _

end Common.GapDense

#print axioms Common.GapDense.scales
#print axioms Common.GapDense.scale_example
