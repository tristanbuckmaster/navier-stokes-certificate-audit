import Audit.arith.kernels.balls
import Audit.Common.FaultWord
import NSOrbit.Statements.Rnd2aDefsA
import Mathlib.Tactic.IrreducibleDef

/-!
# `arith/kernels/front_kernels.cuh`: rounding downwards, sums of moduli, the diagonal, powers of two

Page: `front_kernels.md`. `M` is the rounded arithmetic of the card. `Memory` gives the number at every address; addresses
count numbers, not entries. A start of a kernel is `run` of `arith/kernels/balls.lean`, or `KernelRun.run_flag` if the
threads also set bits of the fault word. Whole numbers are exact ("Size" on the page).

For each contract function: a definition that follows its steps, and one theorem `name.contract` that says all that the
page concludes.

The definition of `abs_sums_kernel` treats a whole block of threads as one step, because its threads work together.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.exact_arith
open arith.kernels.balls (Memory Writes run exists_run ApartRange)
open Assume.cuda (by_warp)

/-! ## Rules for starts of kernels (other files can use them) -/

namespace KernelRun

/-- A place that no thread ever writes keeps its number. -/
theorem run_unchanged {ι : Type} {thread : ι → Memory → Writes} {before after : Memory}
    (out : after ∈ run thread before) {a : ℤ} (never : ∀ t m v, (a, v) ∉ thread t m) : after a = before a := by
  obtain ⟨found, -, ha⟩ := out
  rcases ha a with ⟨t, ht⟩ | ⟨e, -⟩
  · exact absurd ht (never t _ _)
  · exact e

/-- A start in which no thread reads a place that another thread writes, and in which two threads that write the same
place write the same number: the result is determined. `R t` are the places that thread `t` reads. -/
theorem run_det {ι : Type} {thread : ι → Memory → Writes} {before after : Memory} (out : after ∈ run thread before)
    (R : ι → Set ℤ) (reads : ∀ t m, (∀ a ∈ R t, m a = before a) → thread t m = thread t before)
    (apart : ∀ t s, s ≠ t → ∀ m, ∀ w ∈ thread s m, w.1 ∉ R t)
    (single : ∀ t s a v v', (a, v) ∈ thread t before → (a, v') ∈ thread s before → v = v') :
    (∀ t, ∀ w ∈ thread t before, after w.1 = w.2) ∧
      (∀ a, (∀ t v, (a, v) ∉ thread t before) → after a = before a) := by
  obtain ⟨found, hf, ha⟩ := out
  have same : ∀ t, thread t (found t) = thread t before := by
    intro t
    refine reads t _ fun a h => ?_
    rcases hf t a with e | ⟨s, hs, hw⟩
    · exact e
    · exact absurd h (apart t s hs _ _ hw)
  refine ⟨fun t w hw => ?_, fun a h => ?_⟩
  · rcases ha w.1 with ⟨s, hs⟩ | ⟨-, hn⟩
    · rw [same] at hs
      exact single s t _ _ _ hs hw
    · exact absurd (show (w.1, w.2) ∈ thread t (found t) by rw [same]; exact hw) (hn t w.2)
  · rcases ha a with ⟨s, hs⟩ | ⟨e, -⟩
    · rw [same] at hs; exact absurd hs (h s _)
    · exact e

/-- `run` for a kernel whose threads may also set bits of the fault word: a thread returns its writes and whether it sets
the bits. The changes of the word are a list of settings of `bits`; it is empty if and only if no thread sets them. -/
def run_flag {ι : Type} (thread : ι → Memory → Writes × Bool) (bits : BitVec 32) (before : Memory) :
    Prog (Memory × List FaultWord.Change) := Prog.any fun r =>
  ∃ found : ι → Memory,
    (∀ t a, found t a = before a ∨ ∃ s, s ≠ t ∧ (a, found t a) ∈ (thread s (found s)).1) ∧
    (∀ a, (∃ t, (a, r.1 a) ∈ (thread t (found t)).1) ∨ (r.1 a = before a ∧ ∀ t v, (a, v) ∉ (thread t (found t)).1)) ∧
    (∀ c ∈ r.2, c = .set bits) ∧ (r.2 ≠ [] ↔ ∃ t, (thread t (found t)).2 = true)

theorem exists_run_flag {ι : Type} (thread : ι → Memory → Writes × Bool) (bits : BitVec 32) (before : Memory) :
    ∃ r, r ∈ run_flag thread bits before := by
  classical
  refine ⟨(fun a => if h : ∃ v, ∃ t, (a, v) ∈ (thread t before).1 then h.choose else before a,
    if ∃ t, (thread t before).2 = true then [.set bits] else []), fun _ => before, fun _ _ => Or.inl rfl,
    fun a => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact Or.inl h.choose_spec
    · exact Or.inr ⟨rfl, fun t v hv => h ⟨v, t, hv⟩⟩
  · dsimp only; split_ifs <;> simp
  · dsimp only; split_ifs with h <;> simp [h]

/-- `run_det` for `run_flag`: then the mark says whether a thread sets the bits on the numbers before the start. -/
theorem run_flag_det {ι : Type} {thread : ι → Memory → Writes × Bool} {bits : BitVec 32} {before : Memory}
    {r : Memory × List FaultWord.Change} (out : r ∈ run_flag thread bits before)
    (R : ι → Set ℤ) (reads : ∀ t m, (∀ a ∈ R t, m a = before a) → thread t m = thread t before)
    (apart : ∀ t s, s ≠ t → ∀ m, ∀ w ∈ (thread s m).1, w.1 ∉ R t)
    (single : ∀ t s a v v', (a, v) ∈ (thread t before).1 → (a, v') ∈ (thread s before).1 → v = v') :
    (∀ t, ∀ w ∈ (thread t before).1, r.1 w.1 = w.2) ∧
      (∀ a, (∀ t v, (a, v) ∉ (thread t before).1) → r.1 a = before a) ∧
      (∀ c ∈ r.2, c = .set bits) ∧ (bits ≠ 0 → (FaultWord.Mark r.2 ↔ ∃ t, (thread t before).2 = true)) := by
  obtain ⟨found, hf, ha, hc, hm⟩ := out
  have same : ∀ t, thread t (found t) = thread t before := by
    intro t
    refine reads t _ fun a h => ?_
    rcases hf t a with e | ⟨s, hs, hw⟩
    · exact e
    · exact absurd h (apart t s hs _ _ hw)
  refine ⟨fun t w hw => ?_, fun a h => ?_, hc, fun nz => ?_⟩
  · rcases ha w.1 with ⟨s, hs⟩ | ⟨-, hn⟩
    · rw [same] at hs
      exact single s t _ _ _ hs hw
    · exact absurd (show (w.1, w.2) ∈ (thread t (found t)).1 by rw [same]; exact hw) (hn t w.2)
  · rcases ha a with ⟨s, hs⟩ | ⟨e, -⟩
    · rw [same] at hs; exact absurd hs (h s _)
    · exact e
  · have e : (∃ t, (thread t (found t)).2 = true) ↔ ∃ t, (thread t before).2 = true :=
      exists_congr fun t => by rw [same]
    rw [← e, ← hm]
    constructor
    · rintro ⟨b, hb, -⟩ h
      rw [h] at hb; simp at hb
    · intro h
      obtain ⟨c, l, hl⟩ := List.exists_cons_of_ne_nil h
      have hcc : c = .set bits := hc c (by rw [hl]; exact List.mem_cons_self)
      exact ⟨bits, by rw [hl, ← hcc]; exact List.mem_cons_self, nz⟩

end KernelRun

/-! ## Sums rounded upwards (other files can use them) -/

namespace Upward

lemma val_nonneg {x : Float64Val} (h : NonNegOrInf x) : 0 ≤ x.val := by
  cases x with
  | finite v hv => exact h.2 trivial
  | posInf => exact le_rfl
  | negInf => exact le_rfl
  | nan => exact le_rfl

lemma sum_map_range (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ a ∈ Finset.range n, f a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma sum_blocks (f : ℕ → ℝ) (m n : ℕ) :
    ∑ t ∈ Finset.range (n * m), f t = ∑ w ∈ Finset.range n, ∑ k ∈ Finset.range m, f (m * w + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add, Nat.mul_comm m n]

/-- A sum rounded upwards of numbers that are never below 0. -/
lemma add_fold (M : ArithModel) {α : Type} (l : List α) (f : α → Float64Val) (init : Float64Val)
    (h0 : NonNegOrInf init) (hf : ∀ x ∈ l, NonNegOrInf (f x)) :
    NonNegOrInf (l.foldl (fun s x => M.add_ru s (f x)) init) ∧
    ((l.foldl (fun s x => M.add_ru s (f x)) init).IsFin → init.IsFin ∧ (∀ x ∈ l, (f x).IsFin) ∧
      init.val + (l.map fun x => (f x).val).sum ≤ (l.foldl (fun s x => M.add_ru s (f x)) init).val) := by
  have nn : ∀ (l : List α) (init : Float64Val), NonNegOrInf init → (∀ x ∈ l, NonNegOrInf (f x)) →
      NonNegOrInf (l.foldl (fun s x => M.add_ru s (f x)) init) := by
    intro l
    induction l with
    | nil => intro init h _; exact h
    | cons y l ih =>
      intro init h hf
      exact ih _ (nonNegOrInf_add_ru M h (hf y List.mem_cons_self)) fun x hx => hf x (List.mem_cons_of_mem _ hx)
  refine ⟨nn l init h0 hf, fun fin => ?_⟩
  obtain ⟨h1, h2⟩ := foldl_add_ru_isFin_args M l f init fin
  exact ⟨h1, h2, (foldl_add_ru_bounds M l f init fin (val_nonneg h0) fun x hx => val_nonneg (hf x hx)).1⟩

/-- A column of products added with `fma_ru`; the places with `skip` are left out. -/
lemma fma_fold (M : ArithModel) (skip : ℕ → Prop) [DecidablePred skip] (a v : ℕ → Float64Val) (l : List ℕ)
    (init : Float64Val) (ha : ∀ i ∈ l, NonNegOrInf (a i)) (hv : ∀ i ∈ l, NonNegOrInf (v i)) (h0 : NonNegOrInf init) :
    NonNegOrInf (l.foldl (fun c i => if skip i then c else M.fma_ru (a i) (v i) c) init) ∧
    ((l.foldl (fun c i => if skip i then c else M.fma_ru (a i) (v i) c) init).IsFin →
      init.IsFin ∧ (∀ i ∈ l, ¬ skip i → (a i).IsFin ∧ (v i).IsFin) ∧
      init.val + (l.map fun i => if skip i then 0 else (a i).val * (v i).val).sum ≤
        (l.foldl (fun c i => if skip i then c else M.fma_ru (a i) (v i) c) init).val) := by
  induction l generalizing init with
  | nil => exact ⟨h0, fun h => ⟨h, by simp, by simp⟩⟩
  | cons x l ih =>
    have ha' : ∀ i ∈ l, NonNegOrInf (a i) := fun i hi => ha i (List.mem_cons_of_mem _ hi)
    have hv' : ∀ i ∈ l, NonNegOrInf (v i) := fun i hi => hv i (List.mem_cons_of_mem _ hi)
    simp only [List.foldl_cons]
    by_cases hp : skip x
    · rw [if_pos hp]
      obtain ⟨n, h⟩ := ih init ha' hv' h0
      refine ⟨n, fun f => ?_⟩
      obtain ⟨f1, f2, f3⟩ := h f
      refine ⟨f1, fun i hi hn => ?_, by simpa [hp] using f3⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · exact absurd hp hn
      · exact f2 i hi hn
    · rw [if_neg hp]
      have nnx := nonNegOrInf_fma_ru M (ha x List.mem_cons_self) (hv x List.mem_cons_self) h0
      obtain ⟨n, h⟩ := ih _ ha' hv' nnx
      refine ⟨n, fun f => ?_⟩
      obtain ⟨f1, f2, f3⟩ := h f
      obtain ⟨g1, g2, g3⟩ := fma_ru_isFin_args M f1
      refine ⟨g3, fun i hi hn => ?_, ?_⟩
      · rcases List.mem_cons.1 hi with rfl | hi
        · exact ⟨g1, g2⟩
        · exact f2 i hi hn
      · have := le_fma_ru_val M f1
        simp only [List.map_cons, List.sum_cons, if_neg hp]
        linarith

end Upward

namespace arith.kernels.front_kernels

/-- The `n` numbers from address `p` on. -/
def InRange (p : ℤ) (n : ℕ) (a : ℤ) : Prop := p ≤ a ∧ a < p + n

/-! ## `add_rd`, line 16 -/

/-- `add_rd`: the sum rounded towards `−∞`. The model of the card has only rounding upwards. IEEE 754 rounding is
symmetric, also for numbers that are not finite: `RD (x + y) = −RU ((−x) + (−y))`. -/
noncomputable irreducible_def add_rd (M : ArithModel) (x y : Float64Val) : Float64Val := (M.add_ru x.neg y.neg).neg

theorem add_rd.contract (M : ArithModel) {x y r : Float64Val} (out : add_rd M x y = r) :
    (r.IsFin → x.IsFin ∧ y.IsFin ∧ r.val ≤ x.val + y.val) ∧
    (¬ (x.IsFin ∧ y.IsFin) → ¬ r.IsFin) ∧
    (x.IsFin → y.IsFin → omegaMax < x.val + y.val → r.IsFin ∧ r.val = omegaMax) ∧
    (x.IsFin → y.IsFin → x.val + y.val < -omegaMax → r = .negInf) ∧
    (x.IsFin → y.IsFin → -omegaMax ≤ x.val + y.val →
      r.IsFin ∧ r.val ≤ x.val + y.val ∧ ∀ f, IsFloat64 f → f ≤ x.val + y.val → f ≤ r.val) := by
  subst out
  rw [add_rd_def, M.add_ru_eq]
  rcases x with ⟨a, ha⟩ | _ | _ | _ <;> rcases y with ⟨b, hb⟩ | _ | _ | _
  · have low : IsFloat64Unbounded (-omegaMax) := isFloat64Unbounded_neg isFloat64Unbounded_omegaMax
    have hge := M.ru_ge (-a + -b)
    have om := omegaMax_nonneg
    simp only [Float64Val.neg, ieeeAdd, Float64Val.val]
    unfold roundRUVal
    split_ifs with h1 h2
    · have h1' := abs_le.mp h1
      simp only [Float64Val.IsFin]
      refine ⟨fun _ => ⟨trivial, trivial, by linarith⟩, fun h => absurd ⟨trivial, trivial⟩ h, fun _ _ h => ⟨trivial, ?_⟩,
        fun _ _ h => by exfalso; linarith [h1'.2], fun _ _ h => ⟨trivial, by linarith, fun f hf h' => ?_⟩⟩
      · have := M.ru_least (-a + -b) (-omegaMax) low (by linarith)
        linarith [h1'.1]
      · have := M.ru_least (-a + -b) (-f) (isFloat64Unbounded_neg hf.1) (by linarith)
        linarith
    · simp only [Float64Val.IsFin]
      exact ⟨fun h => h.elim, fun h => absurd ⟨trivial, trivial⟩ h, fun _ _ h => by exfalso; linarith,
        fun _ _ _ => trivial, fun _ _ h => by exfalso; linarith⟩
    · have hup := M.ru_least (-a + -b) omegaMax isFloat64Unbounded_omegaMax (le_of_not_gt h2)
      have hlow : M.ru (-a + -b) < -omegaMax := by
        by_contra hc
        exact h1 (abs_le.mpr ⟨le_of_not_gt hc, hup⟩)
      simp only [Float64Val.IsFin, neg_neg]
      exact ⟨fun _ => ⟨trivial, trivial, by linarith⟩, fun h => absurd ⟨trivial, trivial⟩ h,
        fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ h => by exfalso; linarith,
        fun _ _ _ => ⟨trivial, by linarith, fun f hf _ => le_of_abs_le hf.2⟩⟩
  all_goals simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin]

/-- Numbers per entry: two for a complex one. -/
def width (cx : Bool) : ℕ := if cx then 2 else 1

/-! ## `abs_sums_kernel`, lines 439-485 -/

/-- The arguments of `abs_sums_kernel` that describe the matrix and the weights. `hi`, `lo`, `row_w`, `col_w` are
addresses; `none`: the array is not given. -/
structure SumsCall where
  cx : Bool
  hi : ℤ
  lo : Option ℤ
  ld : ℤ
  nrow : ℕ
  ncol : ℕ
  row_w : Option ℤ
  col_w : Option ℤ
  lower : Bool
  dshift : ℤ

/-- The weight number `i`; 1 if the list is not given. -/
def weight (m : Memory) (w : Option ℤ) (i : ℕ) : Float64Val := w.elim float64One fun p => m (p + i)

namespace SumsCall

def place (C : SumsCall) (i j c : ℕ) : ℤ := ((i : ℤ) * C.ld + j) * width C.cx + c

/-- The entry `(i, j)` belongs to the set `S` of the page. -/
def Counts (C : SumsCall) (i j : ℕ) : Prop := C.lower = true → (j : ℤ) ≤ i + C.dshift

/-- The entry that the column sums leave out. -/
def Diag (C : SumsCall) (i j : ℕ) : Prop := C.lower = true ∧ (j : ℤ) = i + C.dshift

instance (C : SumsCall) (i j : ℕ) : Decidable (C.Counts i j) := by unfold Counts; infer_instance
instance (C : SumsCall) (i j : ℕ) : Decidable (C.Diag i j) := by unfold Diag; infer_instance

/-- All words of the entry `(i, j)` are finite. -/
def WordsFin (C : SumsCall) (m : Memory) (i j : ℕ) : Prop :=
  ∀ c < width C.cx, (m (C.hi + C.place i j c)).IsFin ∧ ∀ lo, C.lo = some lo → (m (lo + C.place i j c)).IsFin

/-- `b_ij`: the sum of the moduli of all words of the entry `(i, j)`. -/
noncomputable def b (C : SumsCall) (m : Memory) (i j : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (width C.cx),
    (|(m (C.hi + C.place i j c)).val| + C.lo.elim 0 fun lo => |(m (lo + C.place i j c)).val|)

/-- The addresses that the kernel reads: the words of the entries in `S`, and the weights. -/
def Reads (C : SumsCall) : Set ℤ := {a |
  (∃ i j c, i < C.nrow ∧ j < C.ncol ∧ C.Counts i j ∧ c < width C.cx ∧
    (a = C.hi + C.place i j c ∨ ∃ lo, C.lo = some lo ∧ a = lo + C.place i j c)) ∨
  (∃ p i, C.row_w = some p ∧ i < C.nrow ∧ a = p + (i : ℕ)) ∨
  (∃ p j, C.col_w = some p ∧ j < C.ncol ∧ a = p + (j : ℕ))}

end SumsCall

/-- Lines 456-466: `a` for an entry that counts. -/
noncomputable def abs_words (M : ArithModel) (C : SumsCall) (m : Memory) (i j : ℕ) : Float64Val :=
  let a := (m (C.hi + C.place i j 0)).abs
  let a := if C.cx then M.add_ru a (m (C.hi + C.place i j 1)).abs else a
  C.lo.elim a fun lo =>
    let a := M.add_ru a (m (lo + C.place i j 0)).abs
    if C.cx then M.add_ru a (m (lo + C.place i j 1)).abs else a

/-- Lines 454-466: `a` of thread `j` in row `i`. -/
noncomputable def abs_a (M : ArithModel) (C : SumsCall) (m : Memory) (i j : ℕ) : Float64Val :=
  if j < C.ncol ∧ C.Counts i j then abs_words M C m i j else float64Zero

/-- Line 450: `wj`. -/
def abs_wj (C : SumsCall) (m : Memory) (j : ℕ) : Float64Val :=
  if j < C.ncol then weight m C.col_w j else float64Zero

/-- Line 448: the tile is skipped. The comparison is between unsigned 32-bit numbers. -/
def abs_skip (C : SumsCall) (bx by_ : ℕ) : Prop :=
  C.lower = true ∧ ((by_ : ℤ) * 64 + 63 + C.dshift) % 2 ^ 32 < ((bx : ℤ) * 256) % 2 ^ 32

instance (C : SumsCall) (bx by_ : ℕ) : Decidable (abs_skip C bx by_) := by unfold abs_skip; infer_instance

/-- The rows of the tile number `by_`, lines 453-454. -/
def tile_rows (C : SumsCall) (by_ : ℕ) : List ℕ := List.range' (by_ * 64) (min 64 (C.nrow - by_ * 64))

/-- Line 470: the sums over the eight warps in row `i`; thread `τ` of the block is column `256 bx + τ`. -/
noncomputable def abs_warps (M : ArithModel) (C : SumsCall) (m : Memory) (bx i : ℕ) : Fin 256 → Float64Val :=
  by_warp (by norm_num) (warp_sum_ru M) fun τ =>
    M.mul_ru (abs_a M C m i (bx * 256 + τ.val)) (abs_wj C m (bx * 256 + τ.val))

/-- Lines 471-481: the number that is written to `part_r` for row `i` of the tile: the eight numbers that the first
threads of the warps stored, added upwards. -/
noncomputable def abs_row (M : ArithModel) (C : SumsCall) (m : Memory) (bx by_ i : ℕ) : Float64Val :=
  if abs_skip C bx by_ then float64Zero
  else (List.finRange 8).foldl (fun s w => M.add_ru s (abs_warps M C m bx i ⟨32 * w.val, by omega⟩)) float64Zero

/-- Lines 449, 467-468: the number `col` of thread `j`. -/
noncomputable def abs_col (M : ArithModel) (C : SumsCall) (m : Memory) (bx by_ j : ℕ) : Float64Val :=
  if abs_skip C bx by_ then float64Zero
  else (tile_rows C by_).foldl
    (fun col i => if C.Diag i j then col else M.fma_ru (abs_a M C m i j) (weight m C.row_w i) col) float64Zero

/-- Lines 476-484: all writes of the block `(bx, by_)`. -/
noncomputable def abs_sums_block (M : ArithModel) (C : SumsCall) (part_r part_c : ℤ) (bx by_ : ℕ) (m : Memory) : Writes :=
  (tile_rows C by_).map (fun i => (part_r + (bx * C.nrow + i : ℕ), abs_row M C m bx by_ i)) ++
  (List.range' (bx * 256) (min 256 (C.ncol - bx * 256))).map
    (fun j => (part_c + (by_ * C.ncol + j : ℕ), abs_col M C m bx by_ j))

/-- `abs_sums_kernel`: the blocks of the grid work in any order. -/
noncomputable irreducible_def abs_sums_kernel (M : ArithModel) (C : SumsCall) (part_r part_c : ℤ) (grid : ℕ × ℕ)
    (before : Memory) : Prog Memory :=
  run (fun (t : Fin grid.1 × Fin grid.2) m => abs_sums_block M C part_r part_c t.1.val t.2.val m) before

theorem abs_sums_kernel.exists_result (M : ArithModel) (C : SumsCall) (part_r part_c : ℤ) (grid : ℕ × ℕ)
    (before : Memory) : ∃ after, after ∈ abs_sums_kernel M C part_r part_c grid before := by
  rw [abs_sums_kernel_def]; exact exists_run _ _

private lemma abs_words_spec (M : ArithModel) (C : SumsCall) (m : Memory) (i j : ℕ) :
    NonNegOrInf (abs_words M C m i j) ∧
      ((abs_words M C m i j).IsFin → C.WordsFin m i j ∧ C.b m i j ≤ (abs_words M C m i j).val) := by
  have step : ∀ a x : Float64Val, NonNegOrInf a → NonNegOrInf (M.add_ru a x.abs) ∧
      ((M.add_ru a x.abs).IsFin → a.IsFin ∧ x.IsFin ∧ a.val + |x.val| ≤ (M.add_ru a x.abs).val) := by
    intro a x ha
    refine ⟨nonNegOrInf_add_ru M ha (nonNegOrInf_abs x), fun h => ?_⟩
    obtain ⟨h1, h2⟩ := add_ru_isFin_args M h
    refine ⟨h1, isFin_abs_iff.1 h2, ?_⟩
    have := le_add_ru_val M h
    rwa [val_abs] at this
  unfold abs_words SumsCall.WordsFin SumsCall.b width
  rcases hlo : C.lo with _ | lo <;> cases hcx : C.cx
  · simp only [Option.elim_none, Bool.false_eq_true, if_false, Finset.sum_range_one, add_zero]
    refine ⟨nonNegOrInf_abs _, fun h => ⟨fun c hc => ?_, by rw [val_abs]⟩⟩
    obtain rfl : c = 0 := by omega
    exact ⟨isFin_abs_iff.1 h, by simp⟩
  · simp only [Option.elim_none, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    have s1 := step (m (C.hi + C.place i j 0)).abs (m (C.hi + C.place i j 1)) (nonNegOrInf_abs _)
    refine ⟨s1.1, fun h => ?_⟩
    obtain ⟨f0, f1, le⟩ := s1.2 h
    refine ⟨fun c hc => ?_, by rwa [val_abs] at le⟩
    interval_cases c
    · exact ⟨isFin_abs_iff.1 f0, by simp⟩
    · exact ⟨f1, by simp⟩
  · simp only [Option.elim_some, Bool.false_eq_true, if_false, Finset.sum_range_one]
    have s1 := step (m (C.hi + C.place i j 0)).abs (m (lo + C.place i j 0)) (nonNegOrInf_abs _)
    refine ⟨s1.1, fun h => ?_⟩
    obtain ⟨f0, f1, le⟩ := s1.2 h
    refine ⟨fun c hc => ?_, by rwa [val_abs] at le⟩
    obtain rfl : c = 0 := by omega
    exact ⟨isFin_abs_iff.1 f0, fun l hl => by cases hl; exact f1⟩
  · simp only [Option.elim_some, if_true, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have s1 := step (m (C.hi + C.place i j 0)).abs (m (C.hi + C.place i j 1)) (nonNegOrInf_abs _)
    have s2 := step _ (m (lo + C.place i j 0)) s1.1
    have s3 := step _ (m (lo + C.place i j 1)) s2.1
    refine ⟨s3.1, fun h => ?_⟩
    obtain ⟨g2, l1, le3⟩ := s3.2 h
    obtain ⟨g1, l0, le2⟩ := s2.2 g2
    obtain ⟨h0, h1, le1⟩ := s1.2 g1
    rw [val_abs] at le1
    refine ⟨fun c hc => ?_, by linarith⟩
    interval_cases c
    · exact ⟨isFin_abs_iff.1 h0, fun l hl => by cases hl; exact l0⟩
    · exact ⟨h1, fun l hl => by cases hl; exact l1⟩

private lemma abs_a_nonneg (M : ArithModel) (C : SumsCall) (m : Memory) (i j : ℕ) : NonNegOrInf (abs_a M C m i j) := by
  unfold abs_a; split_ifs
  · exact (abs_words_spec M C m i j).1
  · exact nonNegOrInf_zero

/-- A tile that has an entry of `S` is not skipped. -/
private lemma not_skip (C : SumsCall) {bx by_ i j : ℕ} (_rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31) (hi : i ∈ tile_rows C by_)
    (low : 256 * bx ≤ j) (hj : j < C.ncol) (counts : C.Counts i j) : ¬ abs_skip C bx by_ := by
  unfold tile_rows at hi
  rw [List.mem_range'_1] at hi
  rintro ⟨hl, h⟩
  have := counts hl
  norm_num at cols shift h
  omega

/-- The row sum of one tile: eight warps, lines 470-481. -/
private lemma abs_row_spec (M : ArithModel) (C : SumsCall) (m : Memory) {bx by_ i : ℕ} (rows : C.nrow < 2 ^ 30)
    (cols : C.ncol < 2 ^ 30) (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (weights : ∀ j < C.ncol, NonNegOrInf (weight m C.col_w j)) (hi : i ∈ tile_rows C by_) :
    NonNegOrInf (abs_row M C m bx by_ i) ∧ ((abs_row M C m bx by_ i).IsFin →
      (∀ j, 256 * bx ≤ j → j < 256 * (bx + 1) → j < C.ncol → C.Counts i j →
        C.WordsFin m i j ∧ (weight m C.col_w j).IsFin) ∧
      ∑ j ∈ (Finset.range C.ncol).filter (fun j => 256 * bx ≤ j ∧ j < 256 * (bx + 1) ∧ C.Counts i j),
        C.b m i j * (weight m C.col_w j).val ≤ (abs_row M C m bx by_ i).val) := by
  unfold abs_row
  split_ifs with skip
  · refine ⟨nonNegOrInf_zero, fun _ => ⟨fun j h1 _ h3 h4 => absurd skip (not_skip C rows cols shift hi h1 h3 h4), ?_⟩⟩
    rw [Finset.filter_false_of_mem, Finset.sum_empty]
    · exact le_rfl
    · intro j hj h
      exact not_skip C rows cols shift hi h.1 (Finset.mem_range.1 hj) h.2.2 skip
  · set x : Fin 256 → Float64Val := fun τ =>
      M.mul_ru (abs_a M C m i (bx * 256 + τ.val)) (abs_wj C m (bx * 256 + τ.val)) with hx
    have wj : ∀ j, NonNegOrInf (abs_wj C m j) := fun j => by
      unfold abs_wj; split_ifs with h
      · exact weights j h
      · exact nonNegOrInf_zero
    have xnn : ∀ τ, NonNegOrInf (x τ) := fun τ => nonNegOrInf_mul_ru M (abs_a_nonneg M C m i _) (wj _)
    have warp : ∀ w : Fin 8, NonNegOrInf (abs_warps M C m bx i ⟨32 * w.val, by omega⟩) ∧
        ((abs_warps M C m bx i ⟨32 * w.val, by omega⟩).IsFin →
          (∀ k : Fin 32, (x ⟨32 * w.val + k.val, by omega⟩).IsFin) ∧
          ∑ k : Fin 32, (x ⟨32 * w.val + k.val, by omega⟩).val ≤
            (abs_warps M C m bx i ⟨32 * w.val, by omega⟩).val) := by
      intro w
      have e : abs_warps M C m bx i ⟨32 * w.val, by omega⟩ =
          warp_sum_ru M (fun k => x ⟨32 * w.val + k.val, by omega⟩) ⟨0, by omega⟩ := by
        unfold abs_warps by_warp
        rw [← hx]
        have f : (fun k : Fin 32 => x ⟨32 * w.val / 32 * 32 + k.val, by omega⟩) =
            fun k : Fin 32 => x ⟨32 * w.val + k.val, by omega⟩ := by
          funext k; congr 1; apply Fin.ext; simp only; omega
        have z : (⟨32 * w.val % 32, by omega⟩ : Fin 32) = ⟨0, by omega⟩ := by apply Fin.ext; simp only; omega
        simp only [f, z]
      rw [e]
      exact warp_sum_ru.contract M (x := fun k => x ⟨32 * w.val + k.val, by omega⟩) (fun k => xnn _) rfl ⟨0, by omega⟩
    obtain ⟨nn, sum⟩ := Upward.add_fold M (List.finRange 8)
      (fun w => abs_warps M C m bx i ⟨32 * w.val, by omega⟩) float64Zero nonNegOrInf_zero (fun w _ => (warp w).1)
    refine ⟨nn, fun fin => ?_⟩
    obtain ⟨-, fins, le⟩ := sum fin
    have lanes : ∀ w : Fin 8, _ := fun w => (warp w).2 (fins w (List.mem_finRange w))
    have xfin : ∀ t (h : t < 256), (x ⟨t, h⟩).IsFin := by
      intro t h
      have := (lanes ⟨t / 32, by omega⟩).1 ⟨t % 32, by omega⟩
      convert this using 2
      apply Fin.ext; simp only; omega
    set X : ℕ → ℝ := fun j => (M.mul_ru (abs_a M C m i j) (abs_wj C m j)).val with hX
    have total : ∑ t ∈ Finset.range 256, X (bx * 256 + t) ≤
        ((List.finRange 8).foldl (fun s w => M.add_ru s (abs_warps M C m bx i ⟨32 * w.val, by omega⟩)) float64Zero).val := by
      have split := Upward.sum_blocks (fun t => X (bx * 256 + t)) 32 8
      norm_num only at split
      rw [split]
      have each : ∀ w : Fin 8, ∑ k ∈ Finset.range 32, X (bx * 256 + (32 * w.val + k)) ≤
          (abs_warps M C m bx i ⟨32 * w.val, by omega⟩).val := by
        intro w
        rw [← Fin.sum_univ_eq_sum_range (fun k => X (bx * 256 + (32 * w.val + k)))]
        exact (lanes w).2
      rw [← Fin.sum_univ_eq_sum_range (fun w => ∑ k ∈ Finset.range 32, X (bx * 256 + (32 * w + k)))]
      refine (Finset.sum_le_sum fun w _ => each w).trans ?_
      rw [Fin.sum_univ_def]
      have z : (float64Zero : Float64Val).val = 0 := rfl
      rw [z, zero_add] at le
      exact le
    have entry : ∀ j, 256 * bx ≤ j → j < 256 * (bx + 1) → j < C.ncol → C.Counts i j →
        C.WordsFin m i j ∧ (weight m C.col_w j).IsFin ∧ C.b m i j * (weight m C.col_w j).val ≤ X j := by
      intro j h1 h2 h3 h4
      have f := xfin (j - bx * 256) (by omega)
      simp only [hx, show bx * 256 + (j - bx * 256) = j by omega] at f
      obtain ⟨fa, fw⟩ := mul_ru_isFin_args M f
      have le' := le_mul_ru_val M f
      have ea : abs_a M C m i j = abs_words M C m i j := by rw [abs_a, if_pos ⟨h3, h4⟩]
      have ew : abs_wj C m j = weight m C.col_w j := by rw [abs_wj, if_pos h3]
      rw [ea] at fa
      rw [ew] at fw
      obtain ⟨wf, bl⟩ := (abs_words_spec M C m i j).2 fa
      refine ⟨wf, fw, ?_⟩
      simp only [hX]
      rw [ea, ew] at le' ⊢
      exact (mul_le_mul_of_nonneg_right bl (Upward.val_nonneg (weights j h3))).trans le'
    refine ⟨fun j h1 h2 h3 h4 => ⟨(entry j h1 h2 h3 h4).1, (entry j h1 h2 h3 h4).2.1⟩, ?_⟩
    refine le_trans ?_ total
    have img : ∑ t ∈ Finset.range 256, X (bx * 256 + t) =
        ∑ j ∈ (Finset.range 256).image (fun t => bx * 256 + t), X j := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [img]
    refine le_trans (Finset.sum_le_sum (g := X) fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ =>
        Upward.val_nonneg (nonNegOrInf_mul_ru M (abs_a_nonneg M C m i j) (wj j)))
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact (entry j hj.2.1 hj.2.2.1 hj.1 hj.2.2.2).2.2
    · simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨j - bx * 256, by omega, by omega⟩

/-- The column sum of one tile, lines 449 and 467-468. -/
private lemma abs_col_spec (M : ArithModel) (C : SumsCall) (m : Memory) {bx by_ j : ℕ} (rows : C.nrow < 2 ^ 30)
    (cols : C.ncol < 2 ^ 30) (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (weights : ∀ i < C.nrow, NonNegOrInf (weight m C.row_w i)) (low : 256 * bx ≤ j) (hj : j < C.ncol) :
    NonNegOrInf (abs_col M C m bx by_ j) ∧ ((abs_col M C m bx by_ j).IsFin →
      (∀ i, 64 * by_ ≤ i → i < 64 * (by_ + 1) → i < C.nrow → C.Counts i j → ¬ C.Diag i j →
        C.WordsFin m i j ∧ (weight m C.row_w i).IsFin) ∧
      ∑ i ∈ (Finset.range C.nrow).filter (fun i => 64 * by_ ≤ i ∧ i < 64 * (by_ + 1) ∧ C.Counts i j ∧ ¬ C.Diag i j),
        C.b m i j * (weight m C.row_w i).val ≤ (abs_col M C m bx by_ j).val) := by
  have mem : ∀ i, i ∈ tile_rows C by_ ↔ 64 * by_ ≤ i ∧ i < 64 * (by_ + 1) ∧ i < C.nrow := fun i => by
    unfold tile_rows; rw [List.mem_range'_1]; omega
  unfold abs_col
  split_ifs with skip
  · have no : ∀ i, 64 * by_ ≤ i → i < 64 * (by_ + 1) → i < C.nrow → C.Counts i j → False := fun i h1 h2 h3 h4 =>
      not_skip C rows cols shift ((mem i).2 ⟨h1, h2, h3⟩) low hj h4 skip
    refine ⟨nonNegOrInf_zero, fun _ => ⟨fun i h1 h2 h3 h4 _ => (no i h1 h2 h3 h4).elim, ?_⟩⟩
    rw [Finset.filter_false_of_mem, Finset.sum_empty]
    · exact le_rfl
    · intro i hi h
      exact no i h.1 h.2.1 (Finset.mem_range.1 hi) h.2.2.1
  · have wnn : ∀ i ∈ tile_rows C by_, NonNegOrInf (weight m C.row_w i) := fun i hi => weights i ((mem i).1 hi).2.2
    obtain ⟨nn, sum⟩ := Upward.fma_fold M (fun i => C.Diag i j) (fun i => abs_a M C m i j)
      (fun i => weight m C.row_w i) (tile_rows C by_) float64Zero (fun i _ => abs_a_nonneg M C m i j) wnn
      nonNegOrInf_zero
    refine ⟨nn, fun fin => ?_⟩
    obtain ⟨-, fins, le⟩ := sum fin
    set X : ℕ → ℝ := fun i => if C.Diag i j then 0 else (abs_a M C m i j).val * (weight m C.row_w i).val with hX
    have entry : ∀ i, 64 * by_ ≤ i → i < 64 * (by_ + 1) → i < C.nrow → C.Counts i j → ¬ C.Diag i j →
        C.WordsFin m i j ∧ (weight m C.row_w i).IsFin ∧ C.b m i j * (weight m C.row_w i).val ≤ X i := by
      intro i h1 h2 h3 h4 h5
      have hi := (mem i).2 ⟨h1, h2, h3⟩
      obtain ⟨fa, fw⟩ := fins i hi h5
      have ea : abs_a M C m i j = abs_words M C m i j := by rw [abs_a, if_pos ⟨hj, h4⟩]
      rw [ea] at fa
      obtain ⟨wf, bl⟩ := (abs_words_spec M C m i j).2 fa
      refine ⟨wf, fw, ?_⟩
      simp only [hX, if_neg h5, ea]
      exact mul_le_mul_of_nonneg_right bl (Upward.val_nonneg (wnn i hi))
    refine ⟨fun i h1 h2 h3 h4 h5 => ⟨(entry i h1 h2 h3 h4 h5).1, (entry i h1 h2 h3 h4 h5).2.1⟩, ?_⟩
    have nodup : (tile_rows C by_).Nodup := List.nodup_range'
    have z : (float64Zero : Float64Val).val = 0 := rfl
    rw [z, zero_add, ← List.sum_toFinset X nodup] at le
    refine le_trans ?_ le
    refine le_trans (Finset.sum_le_sum (g := X) fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact (entry i hi.2.1 hi.2.2.1 hi.1 hi.2.2.2.1 hi.2.2.2.2).2.2
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [List.mem_toFinset, mem]
      exact ⟨hi.2.1, hi.2.2.1, hi.1⟩
    · simp only [hX]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (Upward.val_nonneg (abs_a_nonneg M C m i j))
          (Upward.val_nonneg (wnn i (List.mem_toFinset.1 hi)))

/-- "Entries outside `S` are not read": the writes of a block depend only on the addresses `C.Reads`. -/
private lemma abs_sums_block_reads (M : ArithModel) (C : SumsCall) (part_r part_c : ℤ) (bx by_ : ℕ) (m m' : Memory)
    (same : ∀ a ∈ C.Reads, m a = m' a) :
    abs_sums_block M C part_r part_c bx by_ m = abs_sums_block M C part_r part_c bx by_ m' := by
  have rows : ∀ i ∈ tile_rows C by_, i < C.nrow := fun i hi => by
    unfold tile_rows at hi; rw [List.mem_range'_1] at hi; omega
  have ha : ∀ i < C.nrow, ∀ j, abs_a M C m i j = abs_a M C m' i j := by
    intro i hi j
    unfold abs_a
    split_ifs with h
    · have w : ∀ c < width C.cx, m (C.hi + C.place i j c) = m' (C.hi + C.place i j c) ∧
          ∀ lo, C.lo = some lo → m (lo + C.place i j c) = m' (lo + C.place i j c) := fun c hc =>
        ⟨same _ (Or.inl ⟨i, j, c, hi, h.1, h.2, hc, Or.inl rfl⟩),
          fun lo hlo => same _ (Or.inl ⟨i, j, c, hi, h.1, h.2, hc, Or.inr ⟨lo, hlo, rfl⟩⟩)⟩
      have w0 := w 0 (by unfold width; split_ifs <;> omega)
      unfold abs_words
      cases hcx : C.cx
      · rcases hlo : C.lo with _ | lo
        · simp [w0.1]
        · simp [w0.1, w0.2 lo hlo]
      · have w1 := w 1 (by simp [width, hcx])
        rcases hlo : C.lo with _ | lo
        · simp [w0.1, w1.1]
        · simp [w0.1, w1.1, w0.2 lo hlo, w1.2 lo hlo]
    · rfl
  have hr : ∀ i < C.nrow, weight m C.row_w i = weight m' C.row_w i := by
    intro i hi
    unfold weight
    rcases hw : C.row_w with _ | p
    · rfl
    · exact same _ (Or.inr (Or.inl ⟨p, i, hw, hi, rfl⟩))
  have hw : ∀ j, abs_wj C m j = abs_wj C m' j := by
    intro j
    unfold abs_wj
    split_ifs with h
    · unfold weight
      rcases hw : C.col_w with _ | p
      · rfl
      · exact same _ (Or.inr (Or.inr ⟨p, j, hw, h, rfl⟩))
    · rfl
  unfold abs_sums_block
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    have : abs_warps M C m bx i = abs_warps M C m' bx i := by
      unfold abs_warps
      congr 1
      funext τ
      rw [ha i (rows i hi), hw]
    unfold abs_row
    rw [this]
  · refine List.map_congr_left fun j _ => ?_
    unfold abs_col
    congr 2
    refine List.foldl_ext _ _ _ fun col i hi => ?_
    rw [ha i (rows i hi), hr i (rows i hi)]

/-- Sums of moduli, rounded upwards. The blocks of the grid `⌈ncol/256⌉ × ⌈nrow/64⌉` write one number for each row and
one for each column of their tile: place `A nrow + i` of `part_r` bounds the weighted sum of row `i` over the columns of
tile `A`, and place `B ncol + j` of `part_c` that of column `j` over the rows of tile `B`, without the diagonal if `lower`.
A finite number also says that all words and weights in its sum are finite. No other word is changed, and the kernel
reads only `C.Reads`. -/
theorem abs_sums_kernel.contract (M : ArithModel) (C : SumsCall) (part_r part_c : ℤ) (grid : ℕ × ℕ)
    (before after : Memory) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (blocks : grid = ((C.ncol + 255) / 256, (C.nrow + 63) / 64))
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (apart : ∀ a, InRange part_r (grid.1 * C.nrow) a → ¬ InRange part_c (grid.2 * C.ncol) a)
    (apart_in : ∀ a ∈ C.Reads, ¬ InRange part_r (grid.1 * C.nrow) a ∧ ¬ InRange part_c (grid.2 * C.ncol) a)
    (out : after ∈ abs_sums_kernel M C part_r part_c grid before) :
    (∀ A < grid.1, ∀ i < C.nrow,
      let P := after (part_r + (A * C.nrow + i : ℕ))
      NonNegOrInf P ∧ (P.IsFin →
        (∀ j, 256 * A ≤ j → j < 256 * (A + 1) → j < C.ncol → C.Counts i j →
          C.WordsFin before i j ∧ (weight before C.col_w j).IsFin) ∧
        ∑ j ∈ (Finset.range C.ncol).filter (fun j => 256 * A ≤ j ∧ j < 256 * (A + 1) ∧ C.Counts i j),
          C.b before i j * (weight before C.col_w j).val ≤ P.val)) ∧
    (∀ B < grid.2, ∀ j < C.ncol,
      let Q := after (part_c + (B * C.ncol + j : ℕ))
      NonNegOrInf Q ∧ (Q.IsFin →
        (∀ i, 64 * B ≤ i → i < 64 * (B + 1) → i < C.nrow → C.Counts i j → ¬ C.Diag i j →
          C.WordsFin before i j ∧ (weight before C.row_w i).IsFin) ∧
        ∑ i ∈ (Finset.range C.nrow).filter (fun i => 64 * B ≤ i ∧ i < 64 * (B + 1) ∧ C.Counts i j ∧ ¬ C.Diag i j),
          C.b before i j * (weight before C.row_w i).val ≤ Q.val)) ∧
    (∀ a, ¬ InRange part_r (grid.1 * C.nrow) a → ¬ InRange part_c (grid.2 * C.ncol) a → after a = before a) ∧
    (∀ m : Memory, (∀ a ∈ C.Reads, m a = before a) → ∀ bx by_,
      abs_sums_block M C part_r part_c bx by_ m = abs_sums_block M C part_r part_c bx by_ before) := by
  have reads : ∀ m : Memory, (∀ a ∈ C.Reads, m a = before a) → ∀ bx by_,
      abs_sums_block M C part_r part_c bx by_ m = abs_sums_block M C part_r part_c bx by_ before :=
    fun m h bx by_ => abs_sums_block_reads M C part_r part_c bx by_ m before h
  have tile : ∀ by_ i, i ∈ tile_rows C by_ ↔ i < C.nrow ∧ i / 64 = by_ := fun by_ i => by
    unfold tile_rows; rw [List.mem_range'_1]; omega
  have colm : ∀ bx j, j ∈ List.range' (bx * 256) (min 256 (C.ncol - bx * 256)) ↔ j < C.ncol ∧ j / 256 = bx :=
    fun bx j => by rw [List.mem_range'_1]; omega
  have inr : ∀ (p : ℤ) (g n A i : ℕ), A < g → i < n → InRange p (g * n) (p + (A * n + i : ℕ)) := by
    intro p g n A i hA hi
    have : A * n + i < g * n := by
      calc A * n + i < A * n + n := by omega
        _ = (A + 1) * n := by ring
        _ ≤ g * n := Nat.mul_le_mul_right _ hA
    unfold InRange; omega
  have uniq : ∀ (n A i A' i' : ℕ), i < n → i' < n → A * n + i = A' * n + i' → A = A' ∧ i = i' := by
    intro n A i A' i' h h' e
    have n0 : 0 < n := by omega
    have hA : A = A' := by
      have := congrArg (· / n) e
      simpa [Nat.add_comm (_ * n), Nat.add_mul_div_right _ _ n0, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h'] using this
    subst hA; exact ⟨rfl, by omega⟩
  have writes : ∀ (t : Fin grid.1 × Fin grid.2) (m : Memory) (w : ℤ × Float64Val),
      w ∈ abs_sums_block M C part_r part_c t.1.val t.2.val m →
      (∃ i, i < C.nrow ∧ i / 64 = t.2.val ∧ w.1 = part_r + (t.1.val * C.nrow + i : ℕ) ∧
          w.2 = abs_row M C m t.1.val t.2.val i) ∨
      (∃ j, j < C.ncol ∧ j / 256 = t.1.val ∧ w.1 = part_c + (t.2.val * C.ncol + j : ℕ) ∧
          w.2 = abs_col M C m t.1.val t.2.val j) := by
    intro t m w hw
    unfold abs_sums_block at hw
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
      exact Or.inl ⟨i, ((tile _ _).1 hi).1, ((tile _ _).1 hi).2, rfl, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact Or.inr ⟨j, ((colm _ _).1 hj).1, ((colm _ _).1 hj).2, rfl, rfl⟩
  have where_ : ∀ (t : Fin grid.1 × Fin grid.2) (m : Memory) (w : ℤ × Float64Val),
      w ∈ abs_sums_block M C part_r part_c t.1.val t.2.val m →
      InRange part_r (grid.1 * C.nrow) w.1 ∨ InRange part_c (grid.2 * C.ncol) w.1 := by
    intro t m w hw
    rcases writes t m w hw with ⟨i, hi, -, e, -⟩ | ⟨j, hj, -, e, -⟩
    · rw [e]; exact Or.inl (inr _ _ _ _ _ t.1.isLt hi)
    · rw [e]; exact Or.inr (inr _ _ _ _ _ t.2.isLt hj)
  rw [abs_sums_kernel_def] at out
  have det := KernelRun.run_det out (fun _ => C.Reads) (fun t m h => reads m h _ _)
    (fun t s _ m w hw hr => by
      rcases where_ s m w hw with h | h
      · exact (apart_in _ hr).1 h
      · exact (apart_in _ hr).2 h)
    (fun t s a v v' h h' => by
      rcases writes t before _ h with ⟨i, hi, hb, e, ev⟩ | ⟨j, hj, hb, e, ev⟩ <;>
        rcases writes s before _ h' with ⟨i', hi', hb', e', ev'⟩ | ⟨j', hj', hb', e', ev'⟩ <;>
        simp only at e ev e' ev'
      · obtain ⟨x, y⟩ := uniq C.nrow t.1.val i s.1.val i' hi hi' (by omega)
        subst y
        rw [ev, ev', x, show t.2.val = s.2.val by omega]
      · exact absurd (show InRange part_c (grid.2 * C.ncol) a by rw [e']; exact inr _ _ _ _ _ s.2.isLt hj')
          (apart a (by rw [e]; exact inr _ _ _ _ _ t.1.isLt hi))
      · exact absurd (show InRange part_c (grid.2 * C.ncol) a by rw [e]; exact inr _ _ _ _ _ t.2.isLt hj)
          (apart a (by rw [e']; exact inr _ _ _ _ _ s.1.isLt hi'))
      · obtain ⟨x, y⟩ := uniq C.ncol t.2.val j s.2.val j' hj hj' (by omega)
        subst y
        rw [ev, ev', x, show t.1.val = s.1.val by omega])
  refine ⟨fun A hA i hi => ?_, fun B hB j hj => ?_, fun a h1 h2 => ?_, reads⟩
  · have hB : i / 64 < grid.2 := by rw [blocks]; dsimp only; omega
    have mem : (part_r + (A * C.nrow + i : ℕ), abs_row M C before A (i / 64) i) ∈
        abs_sums_block M C part_r part_c A (i / 64) before :=
      List.mem_append_left _ (List.mem_map.2 ⟨i, (tile _ _).2 ⟨hi, rfl⟩, rfl⟩)
    have e := det.1 (⟨A, hA⟩, ⟨i / 64, hB⟩) _ mem
    dsimp only at e
    intro P
    simp only [P, e]
    exact abs_row_spec M C before rows cols shift col_w_nonneg ((tile _ _).2 ⟨hi, rfl⟩)
  · have hA : j / 256 < grid.1 := by rw [blocks]; dsimp only; omega
    have mem : (part_c + (B * C.ncol + j : ℕ), abs_col M C before (j / 256) B j) ∈
        abs_sums_block M C part_r part_c (j / 256) B before :=
      List.mem_append_right _ (List.mem_map.2 ⟨j, (colm _ _).2 ⟨hj, rfl⟩, rfl⟩)
    have e := det.1 (⟨j / 256, hA⟩, ⟨B, hB⟩) _ mem
    dsimp only at e
    intro Q
    simp only [Q, e]
    exact abs_col_spec M C before rows cols shift row_w_nonneg (by omega) hj
  · refine det.2 a fun t v hv => ?_
    rcases where_ t before _ hv with h | h
    · exact h1 h
    · exact h2 h

/-- A 1 × 1 matrix 0 at address 0, the two results at 10 and 20: all assumptions hold, and there is a result. -/
example (M : ArithModel) : ∃ after, after ∈ abs_sums_kernel M ⟨false, 0, none, 1, 1, 1, none, none, false, 0⟩ 10 20 (1, 1)
    (fun _ => float64Zero) ∧ NonNegOrInf (after 10) := by
  obtain ⟨after, out⟩ := abs_sums_kernel.exists_result M ⟨false, 0, none, 1, 1, 1, none, none, false, 0⟩ 10 20 (1, 1)
    (fun _ => float64Zero)
  refine ⟨after, out, ?_⟩
  have h := (abs_sums_kernel.contract M _ 10 20 (1, 1) _ after (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ => by exact nonNegOrInf_one) (fun _ _ => by exact nonNegOrInf_one)
    (fun a h1 h2 => by simp only [InRange] at h1 h2; omega)
    (fun a ha => by
      have : a = 0 := by
        rcases ha with ⟨i, j, c, hi, hj, -, hc, h | ⟨lo, hlo, -⟩⟩ | ⟨p, i, hp, -⟩ | ⟨p, j, hp, -⟩
        · simp only [width, Bool.false_eq_true, if_false] at hi hj hc
          obtain rfl : i = 0 := by omega
          obtain rfl : j = 0 := by omega
          obtain rfl : c = 0 := by omega
          simpa [SumsCall.place] using h
        · exact absurd hlo (by simp)
        · exact absurd hp (by simp)
        · exact absurd hp (by simp)
      subst this
      simp [InRange]) out).1 0 (by norm_num) 0 (by norm_num)
  simpa using h.1

/-! ## `sum_parts_ru_kernel`, lines 488-497 -/

/-- Thread `q`. -/
noncomputable def sum_parts_thread (M : ArithModel) (part : ℤ) (n_part length : ℕ) (sums : ℤ) (m : Memory) (q : ℕ) :
    Writes :=
  if q < length then
    [(sums + q, (List.range n_part).foldl (fun s a => M.add_ru s (m (part + (a * length + q : ℕ)))) (m (sums + q)))]
  else []

/-- `sum_parts_ru_kernel` with `blocks` blocks of 128 threads; `sums` is the array `out`. -/
noncomputable irreducible_def sum_parts_ru_kernel (M : ArithModel) (part : ℤ) (n_part length : ℕ) (sums : ℤ)
    (blocks : ℕ) (before : Memory) : Prog Memory :=
  run (fun (t : Fin blocks × Fin 128) m => sum_parts_thread M part n_part length sums m (t.1.val * 128 + t.2.val)) before

theorem sum_parts_ru_kernel.exists_result (M : ArithModel) (part : ℤ) (n_part length : ℕ) (sums : ℤ) (blocks : ℕ)
    (before : Memory) : ∃ after, after ∈ sum_parts_ru_kernel M part n_part length sums blocks before := by
  rw [sum_parts_ru_kernel_def]; exact exists_run _ _

/-- A start of `sum_parts_ru_kernel` changes only the `length` places of `out`, whatever the numbers are. -/
theorem sum_parts_ru_kernel.unchanged (M : ArithModel) (part : ℤ) (n_part length : ℕ) (sums : ℤ) (blocks : ℕ)
    (before after : Memory) (out : after ∈ sum_parts_ru_kernel M part n_part length sums blocks before)
    (a : ℤ) (h : ¬ InRange sums length a) : after a = before a := by
  rw [sum_parts_ru_kernel_def] at out
  refine KernelRun.run_unchanged out fun t m v hv => h ?_
  unfold sum_parts_thread at hv
  split_ifs at hv with hq
  · simp only [List.mem_singleton, Prod.mk.injEq] at hv
    unfold InRange; omega
  · exact absurd hv List.not_mem_nil

theorem sum_parts_ru_kernel.contract (M : ArithModel) (part : ℤ) (n_part length : ℕ) (sums : ℤ) (blocks : ℕ)
    (before after : Memory) (enough : length ≤ 128 * blocks)
    (apart : ∀ a, InRange part (n_part * length) a → ¬ InRange sums length a)
    (nonneg : ∀ q < length, NonNegOrInf (before (sums + q)) ∧
      ∀ a < n_part, NonNegOrInf (before (part + (a * length + q : ℕ))))
    (out : after ∈ sum_parts_ru_kernel M part n_part length sums blocks before) :
    (∀ q < length,
      let r := after (sums + q)
      NonNegOrInf r ∧ (r.IsFin →
        (before (sums + q)).IsFin ∧ (∀ a < n_part, (before (part + (a * length + q : ℕ))).IsFin) ∧
        (before (sums + q)).val + ∑ a ∈ Finset.range n_part, (before (part + (a * length + q : ℕ))).val ≤ r.val)) ∧
    (∀ a, ¬ InRange sums length a → after a = before a) := by
  refine ⟨fun q hq => ?_, fun a h => sum_parts_ru_kernel.unchanged M _ _ _ _ _ _ _ out a h⟩
  rw [sum_parts_ru_kernel_def] at out
  have inp : ∀ q a, q < length → a < n_part → InRange part (n_part * length) (part + (a * length + q : ℕ)) := by
    intro q a hq ha
    have : a * length + q < n_part * length := by
      calc a * length + q < a * length + length := by omega
        _ = (a + 1) * length := by ring
        _ ≤ n_part * length := Nat.mul_le_mul_right _ ha
    unfold InRange; omega
  have writes : ∀ (m : Memory) (q : ℕ) (w : ℤ × Float64Val), w ∈ sum_parts_thread M part n_part length sums m q →
      q < length ∧ w.1 = sums + q ∧
      w.2 = (List.range n_part).foldl (fun s a => M.add_ru s (m (part + (a * length + q : ℕ)))) (m (sums + q)) := by
    intro m q w hw
    unfold sum_parts_thread at hw
    split_ifs at hw with h
    · rw [List.mem_singleton] at hw; subst hw; exact ⟨h, rfl, rfl⟩
    · exact absurd hw List.not_mem_nil
  have det := KernelRun.run_det out
    (fun t => {x | t.1.val * 128 + t.2.val < length ∧ (x = sums + (t.1.val * 128 + t.2.val : ℕ) ∨
      ∃ a < n_part, x = part + (a * length + (t.1.val * 128 + t.2.val) : ℕ))})
    (fun t m h => by
      unfold sum_parts_thread
      split_ifs with hl
      · rw [h _ ⟨hl, Or.inl rfl⟩]
        congr 2
        refine List.foldl_ext _ _ _ fun s a ha => ?_
        rw [h _ ⟨hl, Or.inr ⟨a, List.mem_range.1 ha, rfl⟩⟩]
      · rfl)
    (fun t s hs m w hw hr => by
      obtain ⟨hq', e, -⟩ := writes _ _ _ hw
      obtain ⟨hl, h | ⟨a, ha, h⟩⟩ := hr
      · apply hs
        have : s.1.val * 128 + s.2.val = t.1.val * 128 + t.2.val := by omega
        have := s.2.isLt
        have := t.2.isLt
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · refine apart w.1 (h ▸ inp _ _ hl ha) ?_
        rw [e]; unfold InRange; omega)
    (fun t s a v v' h h' => by
      obtain ⟨-, e, ev⟩ := writes _ _ _ h
      obtain ⟨-, e', ev'⟩ := writes _ _ _ h'
      simp only at e ev e' ev'
      rw [ev, ev', show t.1.val * 128 + t.2.val = s.1.val * 128 + s.2.val by omega])
  have hb : q / 128 < blocks := by omega
  have mem : (sums + q,
      (List.range n_part).foldl (fun s a => M.add_ru s (before (part + (a * length + q : ℕ)))) (before (sums + q))) ∈
      sum_parts_thread M part n_part length sums before (q / 128 * 128 + q % 128) := by
    rw [show q / 128 * 128 + q % 128 = q by omega, sum_parts_thread, if_pos hq]
    exact List.mem_singleton_self _
  have e := det.1 (⟨q / 128, hb⟩, ⟨q % 128, by omega⟩) _ mem
  dsimp only at e
  intro r
  simp only [r, e]
  obtain ⟨nn, sum⟩ := Upward.add_fold M (List.range n_part) (fun a => before (part + (a * length + q : ℕ)))
    (before (sums + q)) (nonneg q hq).1 (fun a ha => (nonneg q hq).2 a (List.mem_range.1 ha))
  refine ⟨nn, fun fin => ?_⟩
  obtain ⟨h0, h1, le⟩ := sum fin
  refine ⟨h0, fun a ha => h1 a (List.mem_range.2 ha), ?_⟩
  rwa [Upward.sum_map_range (fun a => (before (part + (a * length + q : ℕ))).val)] at le

/-- One sum of one part: the old number at 0, the part at 1. -/
example (M : ArithModel) : ∃ after, after ∈ sum_parts_ru_kernel M 1 1 1 0 1 (fun _ => float64Zero) ∧
    NonNegOrInf (after 0) := by
  obtain ⟨after, out⟩ := sum_parts_ru_kernel.exists_result M 1 1 1 0 1 (fun _ => float64Zero)
  refine ⟨after, out, ?_⟩
  have h := (sum_parts_ru_kernel.contract M 1 1 1 0 1 _ after (by norm_num)
    (fun a h1 h2 => by simp only [InRange] at h1 h2; omega)
    (fun _ _ => ⟨nonNegOrInf_zero, fun _ _ => nonNegOrInf_zero⟩) out).1 0 (by norm_num)
  simpa using h.1

/-! ## `fk_abs_sums`, lines 499-518 -/

/-- A grid that CUDA refuses for its size: a side 0, or more than 65,535 in the direction y. -/
def BadGrid (gx gy : ℕ) : Prop := gx = 0 ∨ gy = 0 ∨ 65535 < gy

/-- `Assumptions.md`, section 8, N2: the error of a refused start is still there after later starts that succeed.
Documents: the row N2. `refused k`: start number `k` was refused. -/
def ErrorStays (refused : Fin 3 → Bool) (code : ℤ) : Prop := (∃ k, refused k = true) → code ≠ 0

/-- `fk_abs_sums`: the three starts and the returned code. A refused start does nothing, the later ones are still made;
CUDA refuses a bad grid and may refuse any other. Returns the memory, the code, and which starts were refused. The code
is 0 or 1, and 1 if the last start was refused. Nothing else is fixed here: without N2 the error of an earlier refused
start may be gone, and `cudaGetLastError` also returns an older error that nobody has collected, so the code can be 1
although no start was refused. -/
noncomputable irreducible_def fk_abs_sums (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ)
    (before : Memory) : Prog (Memory × ℤ × (Fin 3 → Bool)) :=
  let gx := (C.ncol + 255) / 256
  let gy := (C.nrow + 63) / 64
  let part_r := work
  let part_c := work + (gx * C.nrow : ℕ)
  do
    let refused ← Prog.any fun refused : Fin 3 → Bool =>
      (BadGrid gx gy → refused 0 = true) ∧ ((C.nrow + 127) / 128 = 0 → refused 1 = true) ∧
        ((C.ncol + 127) / 128 = 0 → refused 2 = true)
    let m1 ← (if refused 0 = true then pure before else abs_sums_kernel M C part_r part_c (gx, gy) before : Prog Memory)
    let m2 ← (if refused 1 = true then pure m1
      else sum_parts_ru_kernel M part_r gx C.nrow row_sums ((C.nrow + 127) / 128) m1 : Prog Memory)
    let m3 ← (if refused 2 = true then pure m2
      else sum_parts_ru_kernel M part_c gy C.ncol col_sums ((C.ncol + 127) / 128) m2 : Prog Memory)
    let code ← Prog.any fun code : ℤ => (code = 0 ∨ code = 1) ∧ (refused 2 = true → code = 1)
    pure (m3, code, refused)

theorem fk_abs_sums.exists_result (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ) (before : Memory) :
    ∃ r, r ∈ fk_abs_sums M C row_sums col_sums work before := by
  refine ⟨(before, 1, fun _ => true), ?_⟩
  rw [fk_abs_sums_def]
  refine ⟨fun _ => true, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, before, ?_, before, ?_, before, ?_, 1,
    ⟨Or.inr rfl, fun _ => rfl⟩, rfl⟩ <;> simp

/-- Upper bounds of the weighted row sums and column sums are added to the two vectors. The code is 0 or 1; a matrix with
no rows, no columns or too many rows gets a refused start. If the code is 0 (and N2 holds), then every new number is `≥ 0`
or `+∞` or not a number, and if it is finite, then so are the old number and all words and weights in its sum, and it is at
least their exact sum: the row sums over `S`, the column sums over `S` without the diagonal. With `lower`, `d = 0`, a square
matrix and one vector for both, the new number is at least the old one plus the whole row sum of the Hermitian matrix with
this lower triangle. No address outside the two vectors and `work` changes. -/
theorem fk_abs_sums.contract (M : ArithModel) (C : SumsCall) (row_sums col_sums work : ℤ) (before after : Memory)
    (code : ℤ) (refused : Fin 3 → Bool) (rows : C.nrow < 2 ^ 30) (cols : C.ncol < 2 ^ 30)
    (shift : C.dshift + C.nrow + 64 ≤ 2 ^ 31)
    (row_w_nonneg : ∀ i < C.nrow, NonNegOrInf (weight before C.row_w i))
    (col_w_nonneg : ∀ j < C.ncol, NonNegOrInf (weight before C.col_w j))
    (R_nonneg : ∀ i < C.nrow, NonNegOrInf (before (row_sums + i)))
    (C_nonneg : ∀ j < C.ncol, NonNegOrInf (before (col_sums + j)))
    (work_apart : ∀ a, InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a →
      a ∉ C.Reads ∧ ¬ InRange row_sums C.nrow a ∧ ¬ InRange col_sums C.ncol a)
    (out : (after, code, refused) ∈ fk_abs_sums M C row_sums col_sums work before) :
    (code = 0 ∨ code = 1) ∧
    (∀ a, ¬ InRange row_sums C.nrow a → ¬ InRange col_sums C.ncol a →
      ¬ InRange work ((C.ncol + 255) / 256 * C.nrow + (C.nrow + 63) / 64 * C.ncol) a → after a = before a) ∧
    (C.nrow = 0 ∨ C.ncol = 0 ∨ 4194240 < C.nrow → refused 0 = true ∧ (ErrorStays refused code → code = 1)) ∧
    (ErrorStays refused code → code = 0 →
      (∀ i < C.nrow,
        let R' := after (row_sums + i)
        NonNegOrInf R' ∧ (R'.IsFin →
          (before (row_sums + i)).IsFin ∧
          (∀ j < C.ncol, C.Counts i j → C.WordsFin before i j ∧ (weight before C.col_w j).IsFin) ∧
          (before (row_sums + i)).val +
            ∑ j ∈ (Finset.range C.ncol).filter (fun j => C.Counts i j),
              C.b before i j * (weight before C.col_w j).val ≤ R'.val)) ∧
      (∀ j < C.ncol,
        let C' := after (col_sums + j)
        NonNegOrInf C' ∧ (C'.IsFin →
          (before (col_sums + j)).IsFin ∧
          (∀ i < C.nrow, C.Counts i j → ¬ C.Diag i j → C.WordsFin before i j ∧ (weight before C.row_w i).IsFin) ∧
          (before (col_sums + j)).val +
            ∑ i ∈ (Finset.range C.nrow).filter (fun i => C.Counts i j ∧ ¬ C.Diag i j),
              C.b before i j * (weight before C.row_w i).val ≤ C'.val)) ∧
      (C.lower = true → C.dshift = 0 → C.nrow = C.ncol → row_sums = col_sums → C.row_w = C.col_w → ∀ i < C.nrow,
        let R' := after (row_sums + i)
        R'.IsFin →
          (∀ j < C.ncol, i < j → C.WordsFin before j i ∧ (weight before C.col_w j).IsFin) ∧
          (before (row_sums + i)).val +
            ∑ j ∈ (Finset.range C.ncol).filter (fun j => j ≤ i), C.b before i j * (weight before C.col_w j).val +
            ∑ j ∈ (Finset.range C.ncol).filter (fun j => i < j), C.b before j i * (weight before C.col_w j).val ≤
              R'.val)) := by
  set gx := (C.ncol + 255) / 256 with hgx
  set gy := (C.nrow + 63) / 64 with hgy
  rw [fk_abs_sums_def] at out
  obtain ⟨refused', ⟨bad, -, -⟩, m1, h1, m2, h2, m3, h3, code', ⟨hc, -⟩, eq⟩ := out
  simp only [Prog.mem_pure, Prod.mk.injEq] at eq
  obtain ⟨e1, e2, e3⟩ := eq
  rw [e1, e2, e3]
  rw [← hgx, ← hgy] at bad
  simp only [← hgx, ← hgy] at h1 h2 h3
  have pr : ∀ a, InRange work (gx * C.nrow) a → InRange work (gx * C.nrow + gy * C.ncol) a := fun a h => by
    unfold InRange at h ⊢; omega
  have pc : ∀ a, InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a →
      InRange work (gx * C.nrow + gy * C.ncol) a := fun a h => by
    unfold InRange at h ⊢; omega
  have apart : ∀ a, InRange work (gx * C.nrow) a → ¬ InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a :=
    fun a h h' => by unfold InRange at h h'; omega
  have apart_in : ∀ a ∈ C.Reads,
      ¬ InRange work (gx * C.nrow) a ∧ ¬ InRange (work + (gx * C.nrow : ℕ)) (gy * C.ncol) a :=
    fun a ha => ⟨fun h => (work_apart a (pr a h)).1 ha, fun h => (work_apart a (pc a h)).1 ha⟩
  have sums := fun (h : refused' 0 ≠ true) => by
    rw [if_neg h] at h1
    exact abs_sums_kernel.contract M C work (work + (gx * C.nrow : ℕ)) (gx, gy) before m1 rows cols shift
      (by rw [hgx, hgy]) row_w_nonneg col_w_nonneg apart apart_in h1
  refine ⟨hc, fun a na nb nw => ?_, fun empty => ?_, fun stays zero => ?_⟩
  · have e1 : m1 a = before a := by
      by_cases h : refused' 0 = true
      · rw [if_pos h] at h1; rw [show m1 = before from h1]
      · exact (sums h).2.2.1 a (fun c => nw (pr a c)) (fun c => nw (pc a c))
    have e2 : m2 a = m1 a := by
      split_ifs at h2 with h
      · rw [show m2 = m1 from h2]
      · exact sum_parts_ru_kernel.unchanged M _ _ _ _ _ _ _ h2 a na
    have e3 : m3 a = m2 a := by
      split_ifs at h3 with h
      · rw [show m3 = m2 from h3]
      · exact sum_parts_ru_kernel.unchanged M _ _ _ _ _ _ _ h3 a nb
    rw [e3, e2, e1]
  · have h0 : refused' 0 = true := bad (by
      unfold BadGrid; omega)
    refine ⟨h0, fun st => ?_⟩
    rcases hc with h | h
    · exact absurd h (st ⟨0, h0⟩)
    · exact h
  · have all : ∀ k, refused' k ≠ true := fun k h => stays ⟨k, h⟩ zero
    rw [if_neg (all 1)] at h2
    rw [if_neg (all 2)] at h3
    obtain ⟨sr, sc, su, -⟩ := sums (all 0)
    dsimp only at sr sc su
    have inR : ∀ i < C.nrow, InRange row_sums C.nrow (row_sums + i) := fun i hi => by unfold InRange; omega
    have inC : ∀ j < C.ncol, InRange col_sums C.ncol (col_sums + j) := fun j hj => by unfold InRange; omega
    have inw : ∀ (g n A i : ℕ) (p : ℤ), A < g → i < n → InRange p (g * n) (p + (A * n + i : ℕ)) := by
      intro g n A i p hA hi
      have : A * n + i < g * n := by
        calc A * n + i < A * n + n := by omega
          _ = (A + 1) * n := by ring
          _ ≤ g * n := Nat.mul_le_mul_right _ hA
      unfold InRange; omega
    have old1 : ∀ a, InRange row_sums C.nrow a ∨ InRange col_sums C.ncol a → m1 a = before a := by
      intro a h
      refine su a (fun c => ?_) (fun c => ?_)
      · rcases h with h | h
        · exact (work_apart a (pr a c)).2.1 h
        · exact (work_apart a (pr a c)).2.2 h
      · rcases h with h | h
        · exact (work_apart a (pc a c)).2.1 h
        · exact (work_apart a (pc a c)).2.2 h
    have rowk := sum_parts_ru_kernel.contract M work gx C.nrow row_sums ((C.nrow + 127) / 128) m1 m2 (by omega)
      (fun a h h' => (work_apart a (pr a h)).2.1 h')
      (fun q hq => ⟨by rw [old1 _ (Or.inl (inR q hq))]; exact R_nonneg q hq,
        fun a ha => (sr a ha q hq).1⟩) h2
    have partc : ∀ B < gy, ∀ j < C.ncol,
        m2 (work + (gx * C.nrow : ℕ) + (B * C.ncol + j : ℕ)) =
          m1 (work + (gx * C.nrow : ℕ) + (B * C.ncol + j : ℕ)) := by
      intro B hB j hj
      refine rowk.2 _ fun c => ?_
      exact (work_apart _ (pc _ (inw _ _ _ _ _ hB hj))).2.1 c
    have mid : ∀ j < C.ncol, NonNegOrInf (m2 (col_sums + j)) ∧
        ((m2 (col_sums + j)).IsFin → (before (col_sums + j)).IsFin ∧
          (before (col_sums + j)).val ≤ (m2 (col_sums + j)).val) := by
      intro j hj
      by_cases h : InRange row_sums C.nrow (col_sums + j)
      · obtain ⟨q, hq, e⟩ : ∃ q < C.nrow, col_sums + (j : ℤ) = row_sums + q := by
          unfold InRange at h
          exact ⟨(col_sums + j - row_sums).toNat, by omega, by omega⟩
        rw [e]
        obtain ⟨nn, f⟩ := rowk.1 q hq
        refine ⟨nn, fun fin => ?_⟩
        obtain ⟨f0, -, le⟩ := f fin
        rw [old1 _ (Or.inl (inR q hq))] at f0 le
        refine ⟨f0, le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun a ha => ?_)) le⟩
        exact Upward.val_nonneg (sr a (Finset.mem_range.1 ha) q hq).1
      · rw [rowk.2 _ h, old1 _ (Or.inr (inC j hj))]
        exact ⟨C_nonneg j hj, fun f => ⟨f, le_rfl⟩⟩
    have colk := sum_parts_ru_kernel.contract M (work + (gx * C.nrow : ℕ)) gy C.ncol col_sums ((C.ncol + 127) / 128)
      m2 m3 (by omega) (fun a h h' => (work_apart a (pc a h)).2.2 h')
      (fun q hq => ⟨(mid q hq).1, fun a ha => by rw [partc a ha q hq]; exact (sc a ha q hq).1⟩) h3
    -- what the row sums give
    have rowb : ∀ i < C.nrow, NonNegOrInf (m2 (row_sums + i)) ∧ ((m2 (row_sums + i)).IsFin →
        (before (row_sums + i)).IsFin ∧
        (∀ j < C.ncol, C.Counts i j → C.WordsFin before i j ∧ (weight before C.col_w j).IsFin) ∧
        (before (row_sums + i)).val +
          ∑ j ∈ (Finset.range C.ncol).filter (fun j => C.Counts i j),
            C.b before i j * (weight before C.col_w j).val ≤ (m2 (row_sums + i)).val) := by
      intro i hi
      obtain ⟨nn, f⟩ := rowk.1 i hi
      refine ⟨nn, fun fin => ?_⟩
      obtain ⟨f0, fp, le⟩ := f fin
      rw [old1 _ (Or.inl (inR i hi))] at f0 le
      have tiles := fun A (hA : A < gx) => (sr A hA i hi).2 (fp A hA)
      refine ⟨f0, fun j hj hcnt => ?_, le_trans (add_le_add le_rfl ?_) le⟩
      · have hA : j / 256 < gx := by omega
        exact (tiles _ hA).1 j (by omega) (by omega) hj hcnt
      · have maps : ∀ j ∈ (Finset.range C.ncol).filter (fun j => C.Counts i j), j / 256 ∈ Finset.range gx := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          omega
        rw [← Finset.sum_fiberwise_of_maps_to maps]
        refine Finset.sum_le_sum fun A hA => ?_
        refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (tiles A (Finset.mem_range.1 hA)).2
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by omega, by omega, b⟩
        · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, d⟩, by omega⟩
    -- what the column sums give
    have colb : ∀ j < C.ncol, NonNegOrInf (m3 (col_sums + j)) ∧ ((m3 (col_sums + j)).IsFin →
        (m2 (col_sums + j)).IsFin ∧
        (∀ i < C.nrow, C.Counts i j → ¬ C.Diag i j → C.WordsFin before i j ∧ (weight before C.row_w i).IsFin) ∧
        (m2 (col_sums + j)).val +
          ∑ i ∈ (Finset.range C.nrow).filter (fun i => C.Counts i j ∧ ¬ C.Diag i j),
            C.b before i j * (weight before C.row_w i).val ≤ (m3 (col_sums + j)).val) := by
      intro j hj
      obtain ⟨nn, f⟩ := colk.1 j hj
      refine ⟨nn, fun fin => ?_⟩
      obtain ⟨f0, fp, le⟩ := f fin
      have tiles := fun B (hB : B < gy) =>
        (sc B hB j hj).2 (by rw [← partc B hB j hj]; exact fp B hB)
      refine ⟨f0, fun i hi hcnt hd => ?_, le_trans (add_le_add le_rfl ?_) le⟩
      · have hB : i / 64 < gy := by omega
        exact (tiles _ hB).1 i (by omega) (by omega) hi hcnt hd
      · have maps : ∀ i ∈ (Finset.range C.nrow).filter (fun i => C.Counts i j ∧ ¬ C.Diag i j),
            i / 64 ∈ Finset.range gy := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        rw [← Finset.sum_fiberwise_of_maps_to maps]
        refine Finset.sum_le_sum fun B hB => ?_
        rw [partc B (Finset.mem_range.1 hB) j hj]
        refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (tiles B (Finset.mem_range.1 hB)).2
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by omega, by omega, b⟩
        · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, d⟩, by omega⟩
    -- a row place after the column sums
    have later : ∀ i < C.nrow, NonNegOrInf (m3 (row_sums + i)) ∧ ((m3 (row_sums + i)).IsFin →
        (m2 (row_sums + i)).IsFin ∧ (m2 (row_sums + i)).val ≤ (m3 (row_sums + i)).val) := by
      intro i hi
      by_cases h : InRange col_sums C.ncol (row_sums + i)
      · obtain ⟨q, hq, e⟩ : ∃ q < C.ncol, row_sums + (i : ℤ) = col_sums + q := by
          unfold InRange at h
          exact ⟨(row_sums + i - col_sums).toNat, by omega, by omega⟩
        rw [e]
        refine ⟨(colb q hq).1, fun fin => ?_⟩
        obtain ⟨f0, -, le⟩ := (colb q hq).2 fin
        refine ⟨f0, le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k hk => ?_)) le⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine mul_nonneg ?_ (Upward.val_nonneg (row_w_nonneg k hk.1))
        exact Finset.sum_nonneg fun c _ => add_nonneg (abs_nonneg _) (by cases C.lo <;> simp)
      · rw [colk.2 _ h]
        exact ⟨(rowb i hi).1, fun f => ⟨f, le_rfl⟩⟩
    refine ⟨fun i hi => ?_, fun j hj => ?_, fun low d0 square same w i hi => ?_⟩
    · intro R'
      refine ⟨(later i hi).1, fun fin => ?_⟩
      obtain ⟨f2, le2⟩ := (later i hi).2 fin
      obtain ⟨g0, g1, g2⟩ := (rowb i hi).2 f2
      exact ⟨g0, g1, g2.trans le2⟩
    · intro C'
      refine ⟨(colb j hj).1, fun fin => ?_⟩
      obtain ⟨f2, g1, g2⟩ := (colb j hj).2 fin
      obtain ⟨g0, le⟩ := (mid j hj).2 f2
      exact ⟨g0, g1, le_trans (add_le_add le le_rfl) g2⟩
    · intro R' fin
      have hj : i < C.ncol := by omega
      have e : row_sums + (i : ℤ) = col_sums + i := by rw [same]
      have fin3 : (m3 (col_sums + i)).IsFin := by rw [← e]; exact fin
      obtain ⟨f2, g1, g2⟩ := (colb i hj).2 fin3
      have f2' : (m2 (row_sums + i)).IsFin := by rw [e]; exact f2
      obtain ⟨-, -, r2⟩ := (rowb i hi).2 f2'
      have lowc : ∀ k, C.Counts i k ↔ k ≤ i := fun k => by
        unfold SumsCall.Counts; simp only [low, d0, forall_const]; omega
      have upc : ∀ k, C.Counts k i ∧ ¬ C.Diag k i ↔ i < k := fun k => by
        unfold SumsCall.Counts SumsCall.Diag; simp only [low, d0, forall_const, true_and]; omega
      refine ⟨fun j hj' hij => ?_, ?_⟩
      · have := g1 j (by omega) ((upc j).2 hij).1 ((upc j).2 hij).2
        rw [w] at this
        exact this
      · have s1 : (Finset.range C.ncol).filter (fun j => C.Counts i j) = (Finset.range C.ncol).filter (fun j => j ≤ i) :=
          Finset.filter_congr fun k _ => lowc k
        have s2 : (Finset.range C.nrow).filter (fun k => C.Counts k i ∧ ¬ C.Diag k i) =
            (Finset.range C.ncol).filter (fun j => i < j) := by
          rw [square]; exact Finset.filter_congr fun k _ => upc k
        rw [s1] at r2
        rw [s2, w, ← e] at g2
        exact le_trans (add_le_add r2 le_rfl) g2

/-- A 1 × 1 matrix 0 at address 0, `R` at 10, `C` at 20, `work` at 30: all assumptions hold, and there is a result with
code 0 in which no start was refused. -/
example (M : ArithModel) : ∃ after,
    (after, 0, fun _ => false) ∈ fk_abs_sums M ⟨false, 0, none, 1, 1, 1, none, none, false, 0⟩ 10 20 30
      (fun _ => float64Zero) ∧ ErrorStays (fun _ => false) 0 ∧ NonNegOrInf (after 10) := by
  obtain ⟨m1, h1⟩ := abs_sums_kernel.exists_result M ⟨false, 0, none, 1, 1, 1, none, none, false, 0⟩ 30 31 (1, 1)
    (fun _ => float64Zero)
  obtain ⟨m2, h2⟩ := sum_parts_ru_kernel.exists_result M 30 1 1 10 1 m1
  obtain ⟨m3, h3⟩ := sum_parts_ru_kernel.exists_result M 31 1 1 20 1 m2
  have out : (m3, 0, fun _ => false) ∈ fk_abs_sums M ⟨false, 0, none, 1, 1, 1, none, none, false, 0⟩ 10 20 30
      (fun _ => float64Zero) := by
    rw [fk_abs_sums_def]
    refine ⟨fun _ => false, ⟨fun h => by simp [BadGrid] at h, fun h => by simp at h, fun h => by simp at h⟩,
      m1, h1, m2, h2, m3, h3, 0, ⟨Or.inl rfl, fun h => by simp at h⟩, rfl⟩
  have stays : ErrorStays (fun _ => false) 0 := fun ⟨_, h⟩ => by simp at h
  refine ⟨m3, out, stays, ?_⟩
  have reads : ∀ a ∈ SumsCall.Reads ⟨false, 0, none, 1, 1, 1, none, none, false, 0⟩, a = 0 := by
    intro a ha
    rcases ha with ⟨i, j, c, hi, hj, -, hc, h | ⟨lo, hlo, -⟩⟩ | ⟨p, i, hp, -⟩ | ⟨p, j, hp, -⟩
    · simp only [width, Bool.false_eq_true, if_false] at hi hj hc
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      obtain rfl : c = 0 := by omega
      simpa [SumsCall.place] using h
    · exact absurd hlo (by simp)
    · exact absurd hp (by simp)
    · exact absurd hp (by simp)
  have h := (fk_abs_sums.contract M _ 10 20 30 _ m3 0 (fun _ => false) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => by exact nonNegOrInf_one) (fun _ _ => by exact nonNegOrInf_one) (fun _ _ => by exact nonNegOrInf_zero)
    (fun _ _ => by exact nonNegOrInf_zero)
    (fun a ha => by
      simp only [InRange] at ha ⊢
      refine ⟨fun c => ?_, by omega, by omega⟩
      have := reads a c
      omega) out).2.2.2 stays rfl
  simpa using (h.1 0 (by norm_num)).1

/-! ## `diag_add_kernel`, lines 524-538 -/

/-- Thread `i`. `v`: the address of the list, `none`: the number `v_const`; `ld` is the step between two diagonal
entries, in numbers. -/
noncomputable def diag_add_thread (M : ArithModel) (hi lo ld : ℤ) (n : ℕ) (v : Option ℤ) (v_const sgn : Float64Val)
    (m : Memory) (i : ℕ) : Writes :=
  if i < n then
    let h := m (hi + i * ld)
    let l := m (lo + i * ld)
    let x := M.mul_rn sgn (v.elim v_const fun p => m (p + i))
    let se := sum_exact M h x
    let l := add_rd M l se.2
    let r := sum_exact M se.1 l
    [(hi + i * ld, r.1), (lo + i * ld, r.2)]
  else []

/-- `diag_add_kernel` with `blocks` blocks of 128 threads. -/
noncomputable irreducible_def diag_add_kernel (M : ArithModel) (hi lo ld : ℤ) (n : ℕ) (v : Option ℤ)
    (v_const sgn : Float64Val) (blocks : ℕ) (before : Memory) : Prog Memory :=
  run (fun (t : Fin blocks × Fin 128) m =>
    diag_add_thread M hi lo ld n v v_const sgn m (t.1.val * 128 + t.2.val)) before

theorem diag_add_kernel.exists_result (M : ArithModel) (hi lo ld : ℤ) (n : ℕ) (v : Option ℤ)
    (v_const sgn : Float64Val) (blocks : ℕ) (before : Memory) :
    ∃ after, after ∈ diag_add_kernel M hi lo ld n v v_const sgn blocks before := by
  rw [diag_add_kernel_def]; exact exists_run _ _

private lemma u_two_pow : u * (2 : ℝ) ^ 1024 = 2 ^ 971 := by
  have e : u = ((2 : ℝ) ^ 53)⁻¹ := by
    unfold u; rw [zpow_neg, show (53 : ℤ) = ((53 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [e, show (1024 : ℕ) = 53 + 971 from rfl, pow_add, inv_mul_cancel_left₀ (by positivity)]

/-- The arithmetic of one diagonal entry, lines 534-537. -/
private lemma diag_entry (M : ArithModel) {h l v sgn s e h' l' : Float64Val}
    (sign : sgn = float64One ∨ sgn = float64One.neg) (first : sum_exact M h (M.mul_rn sgn v) = (s, e))
    (second : sum_exact M s (add_rd M l e) = (h', l')) :
    (l'.IsFin → h.IsFin ∧ l.IsFin ∧ v.IsFin ∧ h'.IsFin ∧ (M.add_rn h (M.mul_rn sgn v)).IsFin ∧
      h'.val + l'.val ≤ h.val + l.val + sgn.val * v.val ∧ |l'.val| ≤ u * |h'.val| ∧
      (v.val = 0 → h'.val + l'.val = h.val + l.val)) ∧
    (h'.IsFin → |l.val| ≤ 2 ^ 1000 → l'.IsFin) ∧
    (h'.IsFin → |l.val| ≤ u * |h.val| → l'.IsFin) := by
  have sv : sgn.IsFin ∧ (sgn.val = 1 ∨ sgn.val = -1) := by
    rcases sign with rfl | rfl
    · exact ⟨trivial, Or.inl rfl⟩
    · exact ⟨trivial, Or.inr rfl⟩
  obtain ⟨a1, a2, a3, -, -⟩ := sum_exact.contract M first
  obtain ⟨b1, b2, b3, -, b5⟩ := sum_exact.contract M second
  obtain ⟨r1, -, -, -, r5⟩ := add_rd.contract M (x := l) (y := e) rfl
  have xval : (M.mul_rn sgn v).IsFin → v.IsFin ∧ (M.mul_rn sgn v).val = sgn.val * v.val := by
    intro f
    have hv := (mul_rn_isFin_args M f).2
    refine ⟨hv, ?_⟩
    rw [mul_rn_val M f]
    refine rn_of_unbounded M ?_
    have ub := isFloat64Unbounded_val hv
    rcases sv.2 with h1 | h1 <;> rw [h1]
    · rwa [one_mul]
    · rw [neg_one_mul]; exact isFloat64Unbounded_neg ub
  have big : h'.IsFin → |l.val| ≤ 2 ^ 1000 → l'.IsFin := by
    intro fh hl
    have fs := (b2 fh).1
    have f1 := (b2 fh).2.1
    obtain ⟨fl, fe, -⟩ := r1 f1
    refine b5 fh ?_
    obtain ⟨es, -, eb⟩ := a3 fe
    have sΩ : |s.val| ≤ omegaMax := by
      obtain ⟨sval, hs, rfl⟩ := exists_finite_of_isFin es
      exact hs.2
    have e971 : |e.val| ≤ 2 ^ 971 := by
      refine eb.trans ?_
      have : |s.val| ≤ (2 : ℝ) ^ 1024 := by
        refine sΩ.trans (le_of_lt ?_)
        have := omegaMax_lt_two_zpow
        exact_mod_cast this
      calc u * |s.val| ≤ u * (2 : ℝ) ^ 1024 := mul_le_mul_of_nonneg_left this u_nonneg
        _ = 2 ^ 971 := u_two_pow
    have hom : (2 : ℝ) ^ 1001 < omegaMax := by
      have h1 : (2 : ℝ) ^ (1002 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
      have h2 : (2 : ℝ) ^ 1001 < (2 : ℝ) ^ (1002 : ℤ) := by
        rw [show (1002 : ℤ) = ((1002 : ℕ) : ℤ) by norm_num, zpow_natCast]
        exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
      exact h2.trans_le h1
    have small : (2 : ℝ) ^ 1000 + 2 ^ 971 ≤ 2 ^ 1001 := by
      have : (2 : ℝ) ^ 971 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc (2 : ℝ) ^ 1000 + 2 ^ 971 ≤ 2 ^ 1000 + 2 ^ 1000 := add_le_add le_rfl this
        _ = 2 ^ 1001 := by rw [pow_succ (2 : ℝ) 1000, mul_two]
    have hl' := abs_le.mp hl
    have he' := abs_le.mp e971
    have f2 : IsFloat64 (-(2 : ℝ) ^ (1001 : ℤ)) := isFloat64_neg (isFloat64_zpow (by norm_num) (by norm_num))
    have eq1001 : (2 : ℝ) ^ (1001 : ℤ) = 2 ^ 1001 := by
      rw [show (1001 : ℤ) = ((1001 : ℕ) : ℤ) by norm_num, zpow_natCast]
    rw [eq1001] at f2
    generalize (2 : ℝ) ^ 1000 = P at hl' small
    generalize (2 : ℝ) ^ 971 = Q at he' small
    generalize (2 : ℝ) ^ 1001 = R at small hom f2
    have ge : -omegaMax ≤ l.val + e.val := by linarith [hl'.1, he'.1]
    obtain ⟨-, up, down⟩ := r5 fl fe ge
    have lo1 := down _ f2 (by linarith [hl'.1, he'.1])
    refine lt_of_le_of_lt (abs_le.mpr ⟨lo1, ?_⟩) hom
    linarith [hl'.2, he'.2]
  refine ⟨fun fin => ?_, big, fun fh hl => big fh ?_⟩
  · obtain ⟨fh, sum2, bound⟩ := b3 fin
    have fs := (b2 fh).1
    have f1 := (b2 fh).2.1
    obtain ⟨fl, fe, le1⟩ := r1 f1
    obtain ⟨es, sum1, -⟩ := a3 fe
    obtain ⟨fh0, fx, sval⟩ := a2 es
    obtain ⟨fv, xv⟩ := xval fx
    refine ⟨fh0, fl, fv, fh, a1 ▸ es, by linarith, bound, fun v0 => ?_⟩
    have x0 : (M.mul_rn sgn v).val = 0 := by rw [xv, v0, mul_zero]
    have sh : s.val = h.val := by
      rw [sval, x0, add_zero]
      exact rn_of_unbounded M (isFloat64Unbounded_val fh0)
    have e0 : e.val = 0 := by linarith
    have ge : -omegaMax ≤ l.val + e.val := by
      rw [e0, add_zero]
      obtain ⟨lv, hlv, rfl⟩ := exists_finite_of_isFin fl
      exact (abs_le.mp hlv.2).1
    have flo : IsFloat64 l.val := by
      obtain ⟨lv, hlv, rfl⟩ := exists_finite_of_isFin fl
      exact hlv
    have down := (r5 fl fe ge).2.2 _ flo (by rw [e0, add_zero])
    linarith
  · have hΩ : |h.val| ≤ (2 : ℝ) ^ 1024 := by
      have fs := (b2 fh).1
      obtain ⟨fh0, -, -⟩ := a2 fs
      obtain ⟨hv, hh, rfl⟩ := exists_finite_of_isFin fh0
      refine hh.2.trans (le_of_lt ?_)
      have := omegaMax_lt_two_zpow
      exact_mod_cast this
    refine hl.trans ?_
    calc u * |h.val| ≤ u * (2 : ℝ) ^ 1024 := mul_le_mul_of_nonneg_left hΩ u_nonneg
      _ = 2 ^ 971 := u_two_pow
      _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- `σ v_i` is added to the diagonal entry `i`, `σ = ±1`, rounded downwards: if the new low word `l'` is finite, then the
new pair is finite, at most the exact sum, and normal; if `v_i = 0`, it has the value of the old pair. Only the two words
of the `n` diagonal entries change. A finite `h'` with `|l| ≤ 2^1000` (or `|l| ≤ u |h|`) has a finite `l'`. -/
theorem diag_add_kernel.contract (M : ArithModel) (hi lo ld : ℤ) (n : ℕ) (v : Option ℤ) (v_const sgn : Float64Val)
    (blocks : ℕ) (before after : Memory) (enough : n ≤ 128 * blocks)
    (distinct : ∀ i < n, ∀ j < n, (i : ℤ) * ld = j * ld → i = j)
    (arrays : ∀ i < n, ∀ j < n, hi + i * ld ≠ lo + j * ld)
    (list : ∀ p, v = some p → ∀ i < n, ∀ j < n, p + i ≠ hi + j * ld ∧ p + i ≠ lo + j * ld)
    (sign : sgn = float64One ∨ sgn = float64One.neg)
    (out : after ∈ diag_add_kernel M hi lo ld n v v_const sgn blocks before) :
    (∀ a, (∀ i < n, a ≠ hi + i * ld ∧ a ≠ lo + i * ld) → after a = before a) ∧
    ∀ i < n,
      let h := before (hi + i * ld)
      let l := before (lo + i * ld)
      let vi := v.elim v_const fun p => before (p + i)
      let h' := after (hi + i * ld)
      let l' := after (lo + i * ld)
      (l'.IsFin → h.IsFin ∧ l.IsFin ∧ vi.IsFin ∧ h'.IsFin ∧ (M.add_rn h (M.mul_rn sgn vi)).IsFin ∧
        h'.val + l'.val ≤ h.val + l.val + sgn.val * vi.val ∧ |l'.val| ≤ u * |h'.val| ∧
        (vi.val = 0 → h'.val + l'.val = h.val + l.val)) ∧
      (h'.IsFin → |l.val| ≤ 2 ^ 1000 → l'.IsFin) ∧
      (h'.IsFin → |l.val| ≤ u * |h.val| → l'.IsFin) := by
  rw [diag_add_kernel_def] at out
  have writes : ∀ (m : Memory) (i : ℕ) (w : ℤ × Float64Val), w ∈ diag_add_thread M hi lo ld n v v_const sgn m i →
      i < n ∧
      let se := sum_exact M (m (hi + i * ld)) (M.mul_rn sgn (v.elim v_const fun p => m (p + i)))
      let r := sum_exact M se.1 (add_rd M (m (lo + i * ld)) se.2)
      w = (hi + i * ld, r.1) ∨ w = (lo + i * ld, r.2) := by
    intro m i w hw
    unfold diag_add_thread at hw
    split_ifs at hw with h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      exact ⟨h, hw⟩
    · exact absurd hw List.not_mem_nil
  have det := KernelRun.run_det out
    (fun t => {x | t.1.val * 128 + t.2.val < n ∧ (x = hi + (t.1.val * 128 + t.2.val : ℕ) * ld ∨
      x = lo + (t.1.val * 128 + t.2.val : ℕ) * ld ∨
      ∃ p, v = some p ∧ x = p + (t.1.val * 128 + t.2.val : ℕ))})
    (fun t m h => by
      unfold diag_add_thread
      split_ifs with hl
      · have e1 := h _ ⟨hl, Or.inl rfl⟩
        have e2 := h _ ⟨hl, Or.inr (Or.inl rfl)⟩
        have e3 : (v.elim v_const fun p => m (p + (t.1.val * 128 + t.2.val : ℕ))) =
            v.elim v_const fun p => before (p + (t.1.val * 128 + t.2.val : ℕ)) := by
          rcases hv : v with _ | p
          · rfl
          · exact h _ ⟨hl, Or.inr (Or.inr ⟨p, hv, rfl⟩)⟩
        simp only [e1, e2, e3]
      · rfl)
    (fun t s hs m w hw hr => by
      obtain ⟨hq, hw⟩ := writes _ _ _ hw
      obtain ⟨hl, h⟩ := hr
      have ne : s.1.val * 128 + s.2.val ≠ t.1.val * 128 + t.2.val := by
        intro e
        have := s.2.isLt
        have := t.2.isLt
        exact hs (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      have w1 : w.1 = hi + (s.1.val * 128 + s.2.val : ℕ) * ld ∨ w.1 = lo + (s.1.val * 128 + s.2.val : ℕ) * ld := by
        rcases hw with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases w1 with e | e <;> rcases h with h | h | ⟨p, hp, h⟩ <;> rw [e] at h
      · exact ne (distinct _ hq _ hl (by omega))
      · exact arrays _ hq _ hl h
      · exact (list p hp _ hl _ hq).1 h.symm
      · exact arrays _ hl _ hq h.symm
      · exact ne (distinct _ hq _ hl (by omega))
      · exact (list p hp _ hl _ hq).2 h.symm)
    (fun t s a x x' h h' => by
      obtain ⟨hq, h⟩ := writes _ _ _ h
      obtain ⟨hq', h'⟩ := writes _ _ _ h'
      simp only [Prod.mk.injEq] at h h'
      rcases h with ⟨e, ex⟩ | ⟨e, ex⟩ <;> rcases h' with ⟨e', ex'⟩ | ⟨e', ex'⟩
      · have q := distinct _ hq _ hq' (by omega)
        rw [ex, ex', q]
      · exact absurd (e.symm.trans e') (arrays _ hq _ hq')
      · exact absurd (e'.symm.trans e) (arrays _ hq' _ hq)
      · have q := distinct _ hq _ hq' (by omega)
        rw [ex, ex', q])
  refine ⟨fun a h => det.2 a fun t x hx => ?_, fun i hi' => ?_⟩
  · obtain ⟨hq, hx⟩ := writes _ _ _ hx
    simp only [Prod.mk.injEq] at hx
    rcases hx with ⟨e, -⟩ | ⟨e, -⟩
    · exact (h _ hq).1 e
    · exact (h _ hq).2 e
  · have hb : i / 128 < blocks := by omega
    set se := sum_exact M (before (hi + i * ld)) (M.mul_rn sgn (v.elim v_const fun p => before (p + i))) with hse
    set r := sum_exact M se.1 (add_rd M (before (lo + i * ld)) se.2) with hr
    have thread : diag_add_thread M hi lo ld n v v_const sgn before (i / 128 * 128 + i % 128) =
        [(hi + i * ld, r.1), (lo + i * ld, r.2)] := by
      rw [show i / 128 * 128 + i % 128 = i by omega, diag_add_thread, if_pos hi']
    have e1 := det.1 (⟨i / 128, hb⟩, ⟨i % 128, by omega⟩) (hi + i * ld, r.1) (by
      dsimp only; rw [thread]; exact List.mem_cons_self)
    have e2 := det.1 (⟨i / 128, hb⟩, ⟨i % 128, by omega⟩) (lo + i * ld, r.2) (by
      dsimp only; rw [thread]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    dsimp only at e1 e2
    intro h l vi h' l'
    simp only [h', l', e1, e2]
    exact diag_entry M sign (s := se.1) (e := se.2) rfl rfl

/-- One entry: the pair at 0 and 1, the number `v = 0`, `σ = 1`. -/
example (M : ArithModel) : ∃ after,
    after ∈ diag_add_kernel M 0 1 2 1 none float64Zero float64One 1 (fun _ => float64Zero) ∧ after 5 = float64Zero := by
  obtain ⟨after, out⟩ := diag_add_kernel.exists_result M 0 1 2 1 none float64Zero float64One 1 (fun _ => float64Zero)
  refine ⟨after, out, ?_⟩
  exact (diag_add_kernel.contract M 0 1 2 1 none float64Zero float64One 1 _ after (by norm_num)
    (fun _ _ _ _ _ => by omega) (fun i hi j hj => by omega) (fun p hp => by simp at hp) (Or.inl rfl) out).1 5
    (fun i hi => by omega)

/-! ## `scale_pow2_kernel`, lines 601-633 -/

/-- The arguments. `hi`, `lo` are addresses; `e_row`, `e_col` are the values of the two lists of 32-bit numbers, `none`:
not given. -/
structure ScaleCall where
  cx : Bool
  hi : ℤ
  lo : Option ℤ
  ld : ℤ
  nrow : ℕ
  ncol : ℕ
  e_row : Option (ℕ → ℤ)
  e_col : Option (ℕ → ℤ)
  lower : Bool
  strict : Bool

namespace ScaleCall

def place (C : ScaleCall) (i j c : ℕ) : ℤ := ((i : ℤ) * C.ld + j) * width C.cx + c

/-- `E = a_i + b_j`, line 610. -/
def exp (C : ScaleCall) (i j : ℕ) : ℤ := C.e_row.elim 0 (fun a => a i) + C.e_col.elim 0 (fun b => b j)

/-- The entries that the call treats. -/
def Counted (C : ScaleCall) (i j : ℕ) : Prop := i < C.nrow ∧ j < C.ncol ∧ (C.lower = true → j ≤ i)

/-- `a` is the address of a word of the entry `(i, j)`. -/
def IsWord (C : ScaleCall) (a : ℤ) (i j : ℕ) : Prop :=
  ∃ c < width C.cx, a = C.hi + C.place i j c ∨ ∃ lo, C.lo = some lo ∧ a = lo + C.place i j c

/-- The addresses that the call reads. -/
def Reads (C : ScaleCall) : Set ℤ := {a | ∃ i j, C.Counted i j ∧ C.IsWord a i j}

end ScaleCall

/-- Lines 620-621 and 630: the word `x` counts as damaged. -/
def Lost (M : ArithModel) (strict : Bool) (E : ℤ) (x : Float64Val) : Prop :=
  let y := M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i E)
  ¬ NSOrbit.Rnd2aDefs.fEq (M.mul_rn y (NSOrbit.Rnd2aDefs.pow2i (-E))) x ∧
    ((strict = true ∨ E < -400) ∨ Float64Val.lt (lit M (1 / 10 ^ 290)) y.abs)

/-- Line 622: a high word sets the bit. -/
def HighBad (M : ArithModel) (strict : Bool) (E : ℤ) (x : Float64Val) : Prop :=
  ¬ Float64Val.lt (M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i E)).abs (lit M (10 ^ 300)) ∨ Lost M strict E x

open Classical in
/-- The thread of row `row` and column `col`: its writes, and whether it sets bit 4. -/
noncomputable def scale_thread (M : ArithModel) (C : ScaleCall) (m : Memory) (row col : ℕ) : Writes × Bool :=
  if C.ncol ≤ col ∨ (C.lower = true ∧ row < col) then ([], false)
  else if 900 < C.exp row col ∨ C.exp row col < -900 then ([], true)
  else
    ((List.range (width C.cx)).flatMap fun c =>
        (C.hi + C.place row col c,
            M.mul_rn (m (C.hi + C.place row col c)) (NSOrbit.Rnd2aDefs.pow2i (C.exp row col))) ::
          C.lo.toList.map fun lo =>
            (lo + C.place row col c, M.mul_rn (m (lo + C.place row col c)) (NSOrbit.Rnd2aDefs.pow2i (C.exp row col))),
     (List.range (width C.cx)).any fun c =>
        decide (HighBad M C.strict (C.exp row col) (m (C.hi + C.place row col c))) ||
          C.lo.elim false fun lo => decide (Lost M C.strict (C.exp row col) (m (lo + C.place row col c))))

/-- `scale_pow2_kernel` on the grid `grid`: block `(bx, row)`, thread `τ`, column `256 bx + τ`. Returns the memory and
the changes of the fault word. -/
noncomputable irreducible_def scale_pow2_kernel (M : ArithModel) (C : ScaleCall) (grid : ℕ × ℕ) (before : Memory) :
    Prog (Memory × List FaultWord.Change) :=
  KernelRun.run_flag (fun (t : (Fin grid.1 × Fin grid.2) × Fin 256) m =>
    scale_thread M C m t.1.2.val (t.1.1.val * 256 + t.2.val)) 4 before

theorem scale_pow2_kernel.exists_result (M : ArithModel) (C : ScaleCall) (grid : ℕ × ℕ) (before : Memory) :
    ∃ r, r ∈ scale_pow2_kernel M C grid before := by
  rw [scale_pow2_kernel_def]; exact KernelRun.exists_run_flag _ _ _

/-- What the page says of a word `x` that is replaced by `y`, if the bit is not set. -/
def Scaled (M : ArithModel) (strict : Bool) (E : ℤ) (x y : Float64Val) : Prop :=
  y = M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i E) ∧
  (x.IsFin → y.IsFin ∧ y.val = M.rn (x.val * (2 : ℝ) ^ E) ∧
    (y.val = x.val * (2 : ℝ) ^ E ∨
      (strict = false ∧ -400 ≤ E ∧ E < 0 ∧ |y.val| ≤ (2 : ℝ) ^ (-1022 : ℤ) ∧
        |y.val - x.val * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ))))

private lemma pow2i_fin (E : ℤ) (h1 : -900 ≤ E) (h2 : E ≤ 900) :
    (NSOrbit.Rnd2aDefs.pow2i E).IsFin ∧ (NSOrbit.Rnd2aDefs.pow2i E).val = (2 : ℝ) ^ E := by
  rw [NSOrbit.Rnd2aDefs.pow2i_eq E (by omega) (by omega)]
  exact ⟨trivial, rfl⟩

private lemma exists_mantissa {a : ℝ} (ha : IsFloat64Unbounded a) (E : ℤ) :
    ∃ m e : ℤ, |m| ≤ 2 ^ 53 - 1 ∧ -1074 ≤ e ∧ a = (m : ℝ) * (2 : ℝ) ^ e ∧
      a * (2 : ℝ) ^ E = (m : ℝ) * (2 : ℝ) ^ (e + E) := by
  obtain ⟨m, e, hm, he, rfl⟩ := ha
  exact ⟨m, e, hm, he, rfl, by rw [zpow_add₀ (two_ne_zero' ℝ)]; ring⟩

/-- A number with a mantissa below `2^53` and size at least `2^k` has an exponent above `k − 53`. -/
private lemma exponent_of_size {m e k : ℤ} (hm : |m| ≤ 2 ^ 53 - 1) (h : (2 : ℝ) ^ k ≤ |(m : ℝ) * (2 : ℝ) ^ e|) :
    k - 53 < e := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos two_pos _
  have hm' : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
    have : |m| < 2 ^ 53 := by omega
    exact_mod_cast this
  rw [abs_mul, abs_of_pos h2] at h
  have : (2 : ℝ) ^ k < (2 : ℝ) ^ (53 + e) := by
    rw [zpow_add₀ (two_ne_zero' ℝ)]
    exact h.trans_lt (mul_lt_mul_of_pos_right hm' h2)
  have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 this
  omega

/-- One word, lines 617-630: without a report it is the rounded product, and exact except far below the normal numbers. -/
private lemma scale_word (M : ArithModel) (strict : Bool) (E : ℤ) (h1 : -900 ≤ E) (h2 : E ≤ 900) (x : Float64Val)
    (ok : ¬ Lost M strict E x) : Scaled M strict E x (M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i E)) := by
  refine ⟨rfl, fun hx => ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_finite_of_isFin hx
  obtain ⟨ffin, fval⟩ := pow2i_fin E h1 h2
  obtain ⟨gfin, gval⟩ := pow2i_fin (-E) (by omega) (by omega)
  have yfin : (M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E)).IsFin := by
    by_contra h
    apply ok
    have gpos : (0 : ℝ) < 2 ^ (-E) := zpow_pos two_pos _
    have fpos : (0 : ℝ) < 2 ^ E := zpow_pos two_pos _
    have inf : M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E) = .posInf ∨
        M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E) = .negInf := by
      rw [mul_rn_finite M (a := .finite a ha) trivial ffin] at h ⊢
      unfold roundRNVal at h ⊢
      split_ifs at h ⊢
      · exact absurd trivial h
      · exact Or.inl rfl
      · exact Or.inr rfl
    have geq : NSOrbit.Rnd2aDefs.pow2i (-E) = .finite (2 ^ (-E)) (isFloat64_zpow (by omega) (by omega)) :=
      NSOrbit.Rnd2aDefs.pow2i_eq (-E) (by omega) (by omega)
    refine ⟨?_, Or.inr ?_⟩
    · rcases inf with e | e <;> rw [e, geq, M.mul_rn_eq] <;>
        simp [ieeeMul, fpos, fpos.ne', NSOrbit.Rnd2aDefs.fEq]
    · have lf := (lit_val M (x := 1 / 10 ^ 290) (by
        rw [abs_of_nonneg (by positivity)]
        refine le_trans ?_ one_le_omegaMax
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num))).1
      obtain ⟨t, ht, e'⟩ := exists_finite_of_isFin lf
      rcases inf with e | e <;> rw [e, e'] <;> simp [Float64Val.abs, Float64Val.lt]
  have yval : (M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E)).val = M.rn (a * (2 : ℝ) ^ E) := by
    rw [mul_rn_val M yfin, fval]; rfl
  refine ⟨yfin, yval, ?_⟩
  change (M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E)).val = a * (2 : ℝ) ^ E ∨ _
  by_cases fl : IsFloat64Unbounded (a * (2 : ℝ) ^ E)
  · exact Or.inl (by rw [yval]; exact rn_of_unbounded M fl)
  right
  obtain ⟨m, e, hm, he, -, hme⟩ := exists_mantissa ha.1 E
  have neg : E < 0 := by
    by_contra c
    exact fl ⟨m, e + E, hm, by omega, hme⟩
  have tiny : |a * (2 : ℝ) ^ E| < (2 : ℝ) ^ (-1022 : ℤ) := by
    by_contra c
    have := exponent_of_size hm (hme ▸ le_of_not_gt c)
    exact fl ⟨m, e + E, hm, by omega, hme⟩
  have ybound : |(M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E)).val| ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [yval]; exact abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) tiny.le
  have err : |(M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E)).val - a * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
    rw [yval, ← etaMin_half_eq]
    refine ((NSOrbit.KitFloat.Facts.facts M).2.2.2.1 _).2.trans (max_le ?_ le_rfl)
    rw [etaMin_half_eq_u_mul]
    exact mul_le_mul_of_nonneg_left tiny.le u_nonneg
  have notexact : (M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E)).val ≠ a * (2 : ℝ) ^ E := by
    intro c
    refine fl ?_
    rw [← c, yval]; exact M.rn_mem _
  have back : ¬ NSOrbit.Rnd2aDefs.fEq (M.mul_rn (M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E))
      (NSOrbit.Rnd2aDefs.pow2i (-E))) (.finite a ha) := by
    set y := M.mul_rn (.finite a ha) (NSOrbit.Rnd2aDefs.pow2i E) with hy
    obtain ⟨m', e', hm', he', hy', hmy⟩ := exists_mantissa (isFloat64Unbounded_val yfin) (-E)
    have ub : IsFloat64Unbounded (y.val * (2 : ℝ) ^ (-E)) := ⟨m', e' + -E, hm', by omega, hmy⟩
    have le : |y.val * (2 : ℝ) ^ (-E)| ≤ omegaMax := by
      rw [abs_mul, abs_of_pos (zpow_pos two_pos (-E) : (0 : ℝ) < 2 ^ (-E))]
      refine le_trans (mul_le_mul ybound (zpow_le_zpow_right₀ (one_le_two) (show -E ≤ 900 by omega))
        (zpow_nonneg two_pos.le _) (zpow_nonneg two_pos.le _)) ?_
      rw [← zpow_add₀ (two_ne_zero' ℝ)]
      exact two_zpow_le_omegaMax (by norm_num)
    have rr : M.rn (y.val * (2 : ℝ) ^ (-E)) = y.val * (2 : ℝ) ^ (-E) := rn_of_unbounded M ub
    have prod : M.mul_rn y (NSOrbit.Rnd2aDefs.pow2i (-E)) = roundRNVal M.rn M.rn_mem (y.val * (2 : ℝ) ^ (-E)) := by
      rw [mul_rn_finite M yfin gfin, gval]
    have pfin : (M.mul_rn y (NSOrbit.Rnd2aDefs.pow2i (-E))).IsFin := by
      rw [prod, roundRNVal_isFin_iff, rr]; exact le
    have pval : (M.mul_rn y (NSOrbit.Rnd2aDefs.pow2i (-E))).val = y.val * (2 : ℝ) ^ (-E) := by
      rw [mul_rn_val M pfin, gval, rr]
    obtain ⟨p, hp, pe⟩ := exists_finite_of_isFin pfin
    rw [pe] at pval ⊢
    intro c
    have pa : p = a := c
    refine notexact ?_
    have : y.val * (2 : ℝ) ^ (-E) = a := by rw [← pval, ← pa]; rfl
    rw [← this, mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ), neg_add_cancel, zpow_zero, mul_one]
  have nr : ¬ (strict = true ∨ E < -400) := fun c => ok ⟨back, Or.inl c⟩
  rw [not_or] at nr
  exact ⟨by simpa using nr.1, by omega, neg, ybound, err⟩

/-- A pair `h, l` with `|l| ≤ u |h|` after the scaling. -/
private lemma scale_pair (M : ArithModel) (E : ℤ) (h1 : -900 ≤ E) (h2 : E ≤ 900) (h l : Float64Val) (hh : h.IsFin)
    (hl : l.IsFin) (small : |l.val| ≤ u * |h.val|) (yfin : (M.mul_rn h (NSOrbit.Rnd2aDefs.pow2i E)).IsFin) :
    let h' := M.mul_rn h (NSOrbit.Rnd2aDefs.pow2i E)
    let l' := M.mul_rn l (NSOrbit.Rnd2aDefs.pow2i E)
    |l'.val| ≤ 2 * u * |h'.val| ∧ ((2 : ℝ) ^ (-969 : ℤ) ≤ |h'.val| → |l'.val| ≤ u * |h'.val|) := by
  intro h' l'
  obtain ⟨ffin, fval⟩ := pow2i_fin E h1 h2
  have hv : h'.val = M.rn (h.val * (2 : ℝ) ^ E) := by
    simp only [h']; rw [mul_rn_val M yfin, fval]
  have lp : l' = roundRNVal M.rn M.rn_mem (l.val * (2 : ℝ) ^ E) := by
    simp only [l']; rw [mul_rn_finite M hl ffin, fval]
  have hrn : |M.rn (h.val * (2 : ℝ) ^ E)| ≤ omegaMax := by
    have f := yfin
    rw [mul_rn_finite M hh ffin, roundRNVal_isFin_iff, fval] at f
    exact f
  have pos : (0 : ℝ) < 2 ^ E := zpow_pos two_pos _
  have le : |l.val * (2 : ℝ) ^ E| ≤ u * |h.val * (2 : ℝ) ^ E| := by
    rw [abs_mul, abs_mul, abs_of_pos pos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right small pos.le
  have lval : |M.rn (l.val * (2 : ℝ) ^ E)| ≤ omegaMax → l'.val = M.rn (l.val * (2 : ℝ) ^ E) := by
    intro f
    rw [lp]; exact roundRNVal_val M ((roundRNVal_isFin_iff M).2 f)
  set X := h.val * (2 : ℝ) ^ E with hX
  set Y := l.val * (2 : ℝ) ^ E with hY
  have u0 := u_nonneg
  have half : u * (2 : ℝ) ^ (-1022 : ℤ) = etaMin / 2 := etaMin_half_eq_u_mul.symm
  by_cases big : (2 : ℝ) ^ (-1022 : ℤ) ≤ |X|
  · obtain ⟨m, e, hm, he, -, hme⟩ := exists_mantissa (isFloat64Unbounded_val hh) E
    rw [← hX] at hme
    have ee := exponent_of_size hm (hme ▸ big)
    have Xf : IsFloat64Unbounded X := ⟨m, e + E, hm, by omega, hme⟩
    have hX' : h'.val = X := by rw [hv]; exact rn_of_unbounded M Xf
    have XΩ : |X| ≤ omegaMax := by rwa [rn_of_unbounded M Xf] at hrn
    have YΩ : |M.rn Y| ≤ omegaMax := by
      refine abs_rn_le_of_abs_le M isFloat64Unbounded_omegaMax (le.trans ?_)
      calc u * |X| ≤ 1 * omegaMax := mul_le_mul u_lt_one.le XΩ (abs_nonneg _) zero_le_one
        _ = omegaMax := one_mul _
    rw [lval YΩ, hX']
    by_cases large : (2 : ℝ) ^ (-969 : ℤ) ≤ |X|
    · have ee' := exponent_of_size hm (hme ▸ large)
      have uf : IsFloat64Unbounded (u * |X|) := by
        refine ⟨|m|, e + E - 53, by rwa [abs_abs], by omega, ?_⟩
        rw [hme, abs_mul, abs_of_pos (zpow_pos two_pos _ : (0 : ℝ) < 2 ^ (e + E)), Int.cast_abs,
          zpow_sub₀ (two_ne_zero' ℝ)]
        unfold u
        rw [zpow_neg]
        norm_num
        ring
      have b := abs_rn_le_of_abs_le M uf le
      refine ⟨b.trans ?_, fun _ => b⟩
      nlinarith [mul_nonneg u0 (abs_nonneg X)]
    · refine ⟨?_, fun c => absurd c large⟩
      have Ys : |Y| < (2 : ℝ) ^ (-1022 : ℤ) := by
        have : |X| < (2 : ℝ) ^ (-969 : ℤ) := lt_of_not_ge large
        refine lt_of_le_of_lt le ?_
        calc u * |X| < u * (2 : ℝ) ^ (-969 : ℤ) := mul_lt_mul_of_pos_left this u_pos
          _ = (2 : ℝ) ^ (-1022 : ℤ) := by unfold u; rw [← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      have err : |M.rn Y - Y| ≤ etaMin / 2 := by
        refine ((NSOrbit.KitFloat.Facts.facts M).2.2.2.1 _).2.trans (max_le ?_ le_rfl)
        rw [← half]; exact mul_le_mul_of_nonneg_left Ys.le u0
      have tri : |M.rn Y| ≤ |Y| + etaMin / 2 := by
        have := abs_sub_abs_le_abs_sub (M.rn Y) Y
        linarith
      have : etaMin / 2 ≤ u * |X| := by rw [← half]; exact mul_le_mul_of_nonneg_left big u0
      linarith
  · have Xs : |X| < (2 : ℝ) ^ (-1022 : ℤ) := lt_of_not_ge big
    have Ys : |Y| < etaMin / 2 := by
      refine lt_of_le_of_lt le ?_
      rw [← half]
      exact mul_lt_mul_of_pos_left Xs u_pos
    have Y0 : M.rn Y = 0 := by
      have near : |M.rn Y - Y| ≤ |Y| := by
        have := M.rn_nearest Y 0 isFloat64Unbounded_zero
        rwa [zero_sub, abs_neg] at this
      obtain ⟨n, hn⟩ := exists_int_mul_etaMin (M.rn_mem Y)
      have two : |M.rn Y| < etaMin := by
        have := abs_sub_abs_le_abs_sub (M.rn Y) Y
        linarith
      rw [hn, abs_mul, abs_of_pos etaMin_pos] at two
      have : |(n : ℝ)| < 1 := by
        by_contra c
        exact absurd two (not_lt.2 (le_mul_of_one_le_left etaMin_nonneg (le_of_not_gt c)))
      have : n = 0 := by
        have : |n| < 1 := by exact_mod_cast this
        exact Int.abs_lt_one_iff.1 this
      rw [hn, this]; simp
    have l0 : l'.val = 0 := by
      rw [lval (by rw [Y0, abs_zero]; exact omegaMax_nonneg), Y0]
    have hb : |h'.val| ≤ (2 : ℝ) ^ (-1022 : ℤ) := by
      rw [hv]; exact abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) Xs.le
    rw [l0, abs_zero]
    exact ⟨mul_nonneg (mul_nonneg two_pos.le u0) (abs_nonneg _), fun _ => mul_nonneg u0 (abs_nonneg _)⟩

/-- A low word that is not finite: `±∞` is never reported, "not a number" only if `strict` or `E < −400`. -/
private lemma lost_not_finite (M : ArithModel) (strict : Bool) (E : ℤ) (h1 : -900 ≤ E) (h2 : E ≤ 900) :
    ¬ Lost M strict E .posInf ∧ ¬ Lost M strict E .negInf ∧ (Lost M strict E .nan ↔ strict = true ∨ E < -400) := by
  have f : NSOrbit.Rnd2aDefs.pow2i E = .finite (2 ^ E) (isFloat64_zpow (by omega) (by omega)) :=
    NSOrbit.Rnd2aDefs.pow2i_eq E (by omega) (by omega)
  have g : NSOrbit.Rnd2aDefs.pow2i (-E) = .finite (2 ^ (-E)) (isFloat64_zpow (by omega) (by omega)) :=
    NSOrbit.Rnd2aDefs.pow2i_eq (-E) (by omega) (by omega)
  have p : (0 : ℝ) < 2 ^ E := zpow_pos two_pos _
  have q : (0 : ℝ) < 2 ^ (-E) := zpow_pos two_pos _
  have nanlt : ∀ a : Float64Val, ¬ Float64Val.lt a (Float64Val.abs .nan) := fun a h => by
    cases a <;> simp [Float64Val.abs, Float64Val.lt] at h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h, -⟩
    apply h
    simp [f, g, M.mul_rn_eq, ieeeMul, p, p.ne', NSOrbit.Rnd2aDefs.fEq]
  · rintro ⟨h, -⟩
    apply h
    simp [f, g, M.mul_rn_eq, ieeeMul, p, p.ne', NSOrbit.Rnd2aDefs.fEq]
  · have y : M.mul_rn .nan (NSOrbit.Rnd2aDefs.pow2i E) = .nan := by rw [f, M.mul_rn_eq]; rfl
    have z : M.mul_rn .nan (NSOrbit.Rnd2aDefs.pow2i (-E)) = .nan := by rw [g, M.mul_rn_eq]; rfl
    unfold Lost
    simp only [y, z, NSOrbit.Rnd2aDefs.fEq, not_false_eq_true, true_and, nanlt, or_false]

/-- Multiplication by powers of two. The call changes only words of treated entries with `|E| ≤ 900`, and reads only words
of treated entries. It sets bit 4, and never clears anything; the bit is set exactly if an entry has `|E| > 900`, or a high
word is bad, or a low word is lost. Without the bit every treated entry has `|E| ≤ 900`, every word is replaced by the
rounded product, which is exact unless `strict = false`, `-400 ≤ E < 0` and the result is at most `2^-1022`; high words are
finite and below `10^300`; a pair stays a pair. -/
theorem scale_pow2_kernel.contract (M : ArithModel) (C : ScaleCall) (grid : ℕ × ℕ) (before after : Memory)
    (changes : List FaultWord.Change) (blocks : grid = ((C.ncol + 255) / 256, C.nrow))
    (sums : ∀ i j, C.Counted i j → -2 ^ 31 ≤ C.exp i j ∧ C.exp i j < 2 ^ 31)
    (places : ∀ i j i' j', C.Counted i j → C.Counted i' j' → (i : ℤ) * C.ld + j = i' * C.ld + j' → i = i' ∧ j = j')
    (apart : ∀ lo, C.lo = some lo → ∀ i j i' j' c c', C.Counted i j → C.Counted i' j' → c < width C.cx →
      c' < width C.cx → C.hi + C.place i j c ≠ lo + C.place i' j' c')
    (out : (after, changes) ∈ scale_pow2_kernel M C grid before) :
    (∀ c ∈ changes, c = .set 4) ∧
    (FaultWord.Mark changes ↔ ∃ i j, C.Counted i j ∧ (900 < |C.exp i j| ∨ ∃ c < width C.cx,
      HighBad M C.strict (C.exp i j) (before (C.hi + C.place i j c)) ∨
      ∃ lo, C.lo = some lo ∧ Lost M C.strict (C.exp i j) (before (lo + C.place i j c)))) ∧
    (∀ a, (∀ i j, C.Counted i j → |C.exp i j| ≤ 900 → ¬ C.IsWord a i j) → after a = before a) ∧
    (∀ i j, C.Counted i j → 900 < |C.exp i j| → ∀ a, C.IsWord a i j → after a = before a) ∧
    (¬ FaultWord.Mark changes → ∀ i j, C.Counted i j → |C.exp i j| ≤ 900 ∧ ∀ c < width C.cx,
      let x := before (C.hi + C.place i j c)
      let y := after (C.hi + C.place i j c)
      (x.IsFin ∧ Float64Val.lt y.abs (lit M (10 ^ 300)) ∧ Scaled M C.strict (C.exp i j) x y) ∧
      ∀ lo, C.lo = some lo →
        let xl := before (lo + C.place i j c)
        let yl := after (lo + C.place i j c)
        Scaled M C.strict (C.exp i j) xl yl ∧ (¬ xl.IsFin → ¬ yl.IsFin) ∧
        (xl.IsFin → |xl.val| ≤ u * |x.val| →
          |yl.val| ≤ 2 * u * |y.val| ∧ ((2 : ℝ) ^ (-969 : ℤ) ≤ |y.val| → |yl.val| ≤ u * |y.val|))) ∧
    (∀ m : Memory, (∀ a ∈ C.Reads, m a = before a) → ∀ row col, row < C.nrow →
      scale_thread M C m row col = scale_thread M C before row col) ∧
    (∀ E : ℤ, -900 ≤ E → E ≤ 900 →
      ¬ Lost M C.strict E .posInf ∧ ¬ Lost M C.strict E .negInf ∧
      (Lost M C.strict E .nan ↔ C.strict = true ∨ E < -400)) := by
  have _ := sums
  rw [scale_pow2_kernel_def] at out
  have hw : ∀ i j c, C.Counted i j → c < width C.cx → C.IsWord (C.hi + C.place i j c) i j :=
    fun i j c _ hc => ⟨c, hc, Or.inl rfl⟩
  have lw : ∀ i j c lo, C.Counted i j → c < width C.cx → C.lo = some lo → C.IsWord (lo + C.place i j c) i j :=
    fun i j c lo _ hc hlo => ⟨c, hc, Or.inr ⟨lo, hlo, rfl⟩⟩
  -- two words of treated entries are at the same address only if they are the same word
  have same_word : ∀ i j i' j' c c', C.Counted i j → C.Counted i' j' → c < width C.cx → c' < width C.cx →
      C.place i j c = C.place i' j' c' → i = i' ∧ j = j' ∧ c = c' := by
    intro i j i' j' c c' h h' hc hc' e
    unfold ScaleCall.place at e
    have w : (width C.cx : ℤ) = 1 ∨ (width C.cx : ℤ) = 2 := by unfold width; split_ifs <;> simp
    have key : (i : ℤ) * C.ld + j = i' * C.ld + j' ∧ c = c' := by
      rcases w with w | w <;> rw [w] at e
      · have : width C.cx = 1 := by exact_mod_cast w
        omega
      · have : width C.cx = 2 := by exact_mod_cast w
        omega
    obtain ⟨a, b⟩ := places _ _ _ _ h h' key.1
    exact ⟨a, b, key.2⟩
  have word_entry : ∀ a i j i' j', C.Counted i j → C.Counted i' j' → C.IsWord a i j → C.IsWord a i' j' →
      i = i' ∧ j = j' := by
    intro a i j i' j' h h' ⟨c, hc, e⟩ ⟨c', hc', e'⟩
    rcases e with e | ⟨lo, hlo, e⟩ <;> rcases e' with e' | ⟨lo', hlo', e'⟩
    · obtain ⟨x, y, -⟩ := same_word _ _ _ _ _ _ h h' hc hc' (by omega)
      exact ⟨x, y⟩
    · exact absurd (e.symm.trans e') (apart lo' hlo' _ _ _ _ _ _ h h' hc hc')
    · exact absurd (e'.symm.trans e) (apart lo hlo _ _ _ _ _ _ h' h hc' hc)
    · have : lo = lo' := Option.some.inj (hlo.symm.trans hlo')
      subst this
      obtain ⟨x, y, -⟩ := same_word _ _ _ _ _ _ h h' hc hc' (by omega)
      exact ⟨x, y⟩
  have counted : ∀ row col, row < C.nrow → ¬ (C.ncol ≤ col ∨ (C.lower = true ∧ row < col)) → C.Counted row col := by
    intro row col hr h
    rw [not_or] at h
    exact ⟨hr, by omega, fun hl => Nat.le_of_not_lt fun c => h.2 ⟨hl, c⟩⟩
  have abs900 : ∀ E : ℤ, ¬ (900 < E ∨ E < -900) → |E| ≤ 900 := fun E h => by rw [abs_le]; omega
  have writes : ∀ (m : Memory) row col (w : ℤ × Float64Val), row < C.nrow → w ∈ (scale_thread M C m row col).1 →
      C.Counted row col ∧ |C.exp row col| ≤ 900 ∧ ∃ c < width C.cx,
        (w = (C.hi + C.place row col c,
            M.mul_rn (m (C.hi + C.place row col c)) (NSOrbit.Rnd2aDefs.pow2i (C.exp row col)))) ∨
        ∃ lo, C.lo = some lo ∧ w = (lo + C.place row col c,
            M.mul_rn (m (lo + C.place row col c)) (NSOrbit.Rnd2aDefs.pow2i (C.exp row col))) := by
    intro m row col w hr hmem
    unfold scale_thread at hmem
    split_ifs at hmem with h1 h2
    · exact absurd hmem List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
    · obtain ⟨c, hc, hm⟩ := List.mem_flatMap.1 hmem
      refine ⟨counted _ _ hr h1, abs900 _ h2, c, List.mem_range.1 hc, ?_⟩
      rcases List.mem_cons.1 hm with h | h
      · exact Or.inl h
      · obtain ⟨lo, hlo, e⟩ := List.mem_map.1 h
        exact Or.inr ⟨lo, by simpa using hlo, e.symm⟩
  have addr : ∀ (m : Memory) row col (w : ℤ × Float64Val), row < C.nrow → w ∈ (scale_thread M C m row col).1 →
      C.Counted row col ∧ |C.exp row col| ≤ 900 ∧ C.IsWord w.1 row col := by
    intro m row col w hr hmem
    obtain ⟨h1, h2, c, hc, h | ⟨lo, hlo, h⟩⟩ := writes m row col w hr hmem
    · exact ⟨h1, h2, h ▸ hw _ _ _ h1 hc⟩
    · exact ⟨h1, h2, h ▸ lw _ _ _ _ h1 hc hlo⟩
  have reads : ∀ (m : Memory) row col, row < C.nrow →
      (C.Counted row col → ∀ a, C.IsWord a row col → m a = before a) →
      scale_thread M C m row col = scale_thread M C before row col := by
    intro m row col hr h
    unfold scale_thread
    split_ifs with h1 h2
    · rfl
    · rfl
    have cnt := counted _ _ hr h1
    have eh : ∀ c ∈ List.range (width C.cx), m (C.hi + C.place row col c) = before (C.hi + C.place row col c) :=
      fun c hc => h cnt _ (hw _ _ _ cnt (List.mem_range.1 hc))
    have el : ∀ c ∈ List.range (width C.cx), ∀ lo, C.lo = some lo →
        m (lo + C.place row col c) = before (lo + C.place row col c) :=
      fun c hc lo hlo => h cnt _ (lw _ _ _ _ cnt (List.mem_range.1 hc) hlo)
    refine Prod.ext ?_ ?_
    · refine List.flatMap_congr fun c hc => ?_
      rw [eh c hc]
      congr 1
      refine List.map_congr_left fun lo hlo => ?_
      rw [el c hc lo (by simpa using hlo)]
    · rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine exists_congr fun c => and_congr_right fun hc => ?_
      rw [eh c hc]
      rcases hlo : C.lo with _ | lo
      · rfl
      · simp only [Option.elim_some]
        rw [el c hc lo hlo]
  have hr : ∀ t : (Fin grid.1 × Fin grid.2) × Fin 256, t.1.2.val < C.nrow := fun t => by
    have := t.1.2.isLt
    have e : grid.2 = C.nrow := by rw [blocks]
    omega
  have det := KernelRun.run_flag_det out
    (fun t => {a | C.Counted t.1.2.val (t.1.1.val * 256 + t.2.val) ∧
      C.IsWord a t.1.2.val (t.1.1.val * 256 + t.2.val)})
    (fun t m h => reads m _ _ (hr t) fun c a ha => h a ⟨c, ha⟩)
    (fun t s ne m w hmem hR => by
      obtain ⟨cs, -, ws⟩ := addr m _ _ w (hr s) hmem
      obtain ⟨ct, wt⟩ := hR
      obtain ⟨x, y⟩ := word_entry _ _ _ _ _ cs ct ws wt
      apply ne
      have := s.2.isLt
      have := t.2.isLt
      exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (Fin.ext (by omega)))
    (fun t s a v v' h h' => by
      have ct := (addr before _ _ _ (hr t) h)
      have cs := (addr before _ _ _ (hr s) h')
      obtain ⟨x, y⟩ := word_entry _ _ _ _ _ ct.1 cs.1 ct.2.2 cs.2.2
      have ts : t = s := by
        have := s.2.isLt
        have := t.2.isLt
        exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (Fin.ext (by omega))
      subst ts
      obtain ⟨cnt, -, c, hc, e⟩ := writes before _ _ _ (hr t) h
      obtain ⟨-, -, c', hc', e'⟩ := writes before _ _ _ (hr t) h'
      simp only [Prod.mk.injEq] at e e'
      rcases e with ⟨e, ev⟩ | ⟨lo, hlo, e, ev⟩ <;> rcases e' with ⟨e', ev'⟩ | ⟨lo', hlo', e', ev'⟩
      · obtain ⟨-, -, q⟩ := same_word _ _ _ _ _ _ cnt cnt hc hc' (by omega)
        rw [ev, ev', q]
      · exact absurd (e.symm.trans e') (apart lo' hlo' _ _ _ _ _ _ cnt cnt hc hc')
      · exact absurd (e'.symm.trans e) (apart lo hlo _ _ _ _ _ _ cnt cnt hc' hc)
      · have : lo = lo' := Option.some.inj (hlo.symm.trans hlo')
        subst this
        obtain ⟨-, -, q⟩ := same_word _ _ _ _ _ _ cnt cnt hc hc' (by omega)
        rw [ev, ev', q])
  obtain ⟨det1, det2, det3, det4⟩ := det
  dsimp only at det1 det2
  have mark := det4 (by decide)
  -- the thread of a treated entry
  have thread_of : ∀ i j, C.Counted i j → ∃ t : (Fin grid.1 × Fin grid.2) × Fin 256,
      t.1.2.val = i ∧ t.1.1.val * 256 + t.2.val = j := by
    intro i j h
    have a : j / 256 < grid.1 := by
      rw [blocks]; have := h.2.1; dsimp only; omega
    have b : i < grid.2 := by rw [blocks]; exact h.1
    exact ⟨((⟨j / 256, a⟩, ⟨i, b⟩), ⟨j % 256, by omega⟩), rfl, by simp only; omega⟩
  have not_skipped : ∀ i j, C.Counted i j → ¬ (C.ncol ≤ j ∨ (C.lower = true ∧ i < j)) := by
    intro i j h
    rw [not_or]
    exact ⟨by have := h.2.1; omega, fun c => by have := h.2.2 c.1; omega⟩
  have flag : ∀ i j, C.Counted i j → ((scale_thread M C before i j).2 = true ↔
      900 < |C.exp i j| ∨ ∃ c < width C.cx,
        HighBad M C.strict (C.exp i j) (before (C.hi + C.place i j c)) ∨
        ∃ lo, C.lo = some lo ∧ Lost M C.strict (C.exp i j) (before (lo + C.place i j c))) := by
    intro i j h
    unfold scale_thread
    rw [if_neg (not_skipped i j h)]
    split_ifs with big
    · refine iff_of_true rfl (Or.inl ?_)
      rw [lt_abs]; omega
    · have nb : ¬ 900 < |C.exp i j| := not_lt.2 (abs900 _ big)
      simp only [nb, false_or, List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
      refine exists_congr fun c => and_congr_right fun _ => or_congr_right ?_
      rcases hlo : C.lo with _ | lo
      · simp
      · simp
  have marked : FaultWord.Mark changes ↔ ∃ i j, C.Counted i j ∧ (900 < |C.exp i j| ∨ ∃ c < width C.cx,
      HighBad M C.strict (C.exp i j) (before (C.hi + C.place i j c)) ∨
      ∃ lo, C.lo = some lo ∧ Lost M C.strict (C.exp i j) (before (lo + C.place i j c))) := by
    rw [mark]
    constructor
    · rintro ⟨t, ht⟩
      have cnt : C.Counted t.1.2.val (t.1.1.val * 256 + t.2.val) := by
        refine counted _ _ (hr t) fun c => ?_
        unfold scale_thread at ht
        rw [if_pos c] at ht
        exact Bool.false_ne_true ht
      exact ⟨_, _, cnt, (flag _ _ cnt).1 ht⟩
    · rintro ⟨i, j, cnt, h⟩
      obtain ⟨t, ti, tj⟩ := thread_of i j cnt
      exact ⟨t, by rw [ti, tj]; exact (flag i j cnt).2 h⟩
  have keep : ∀ a, (∀ i j, C.Counted i j → |C.exp i j| ≤ 900 → ¬ C.IsWord a i j) → after a = before a := by
    intro a h
    refine det2 a fun t v hv => ?_
    obtain ⟨cnt, small, wd⟩ := addr before _ _ _ (hr t) hv
    exact h _ _ cnt small wd
  refine ⟨det3, marked, keep, fun i j cnt big a wd => keep a fun i' j' cnt' small wd' => ?_, fun nomark i j cnt => ?_,
    fun m h row col hrow => reads m row col hrow fun c a ha => h a ⟨row, col, c, ha⟩,
    fun E h1 h2 => lost_not_finite M C.strict E h1 h2⟩
  · obtain ⟨x, y⟩ := word_entry _ _ _ _ _ cnt cnt' wd wd'
    rw [x, y] at big
    omega
  have good : ¬ (900 < |C.exp i j| ∨ ∃ c < width C.cx,
      HighBad M C.strict (C.exp i j) (before (C.hi + C.place i j c)) ∨
      ∃ lo, C.lo = some lo ∧ Lost M C.strict (C.exp i j) (before (lo + C.place i j c))) :=
    fun c => nomark (marked.2 ⟨i, j, cnt, c⟩)
  rw [not_or] at good
  obtain ⟨g1, g2⟩ := good
  have small : |C.exp i j| ≤ 900 := le_of_not_gt g1
  refine ⟨small, fun c hc => ?_⟩
  have E12 := abs_le.1 small
  have nb : ¬ (900 < C.exp i j ∨ C.exp i j < -900) := by omega
  have hb : ¬ HighBad M C.strict (C.exp i j) (before (C.hi + C.place i j c)) := fun h => g2 ⟨c, hc, Or.inl h⟩
  unfold HighBad at hb
  rw [not_or, not_not] at hb
  obtain ⟨t, ti, tj⟩ := thread_of i j cnt
  have mem : ∀ w, (w = (C.hi + C.place i j c,
        M.mul_rn (before (C.hi + C.place i j c)) (NSOrbit.Rnd2aDefs.pow2i (C.exp i j))) ∨
      ∃ lo, C.lo = some lo ∧ w = (lo + C.place i j c,
        M.mul_rn (before (lo + C.place i j c)) (NSOrbit.Rnd2aDefs.pow2i (C.exp i j)))) → after w.1 = w.2 := by
    intro w h
    refine det1 t w ?_
    rw [ti, tj]
    unfold scale_thread
    rw [if_neg (not_skipped i j cnt), if_neg nb]
    refine List.mem_flatMap.2 ⟨c, List.mem_range.2 hc, ?_⟩
    rcases h with h | ⟨lo, hlo, h⟩
    · exact h ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨lo, by simp [hlo], h.symm⟩)
  have eh := mem _ (Or.inl rfl)
  dsimp only at eh
  have sh := scale_word M C.strict (C.exp i j) E12.1 E12.2 (before (C.hi + C.place i j c)) hb.2
  have xfin : (before (C.hi + C.place i j c)).IsFin := by
    refine (mul_rn_isFin_args M (b := NSOrbit.Rnd2aDefs.pow2i (C.exp i j)) ?_).1
    have l := hb.1
    have lf := (lit_val M (x := 10 ^ 300) (by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ (two_zpow_le_omegaMax (e := 1000) (by norm_num))
      rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast]
      calc (10 : ℝ) ^ 300 ≤ (2 ^ 4) ^ 250 := by
            rw [← pow_mul]
            calc (10 : ℝ) ^ 300 ≤ 16 ^ 250 := by
                  rw [show (300 : ℕ) = 6 * 50 by norm_num, show (250 : ℕ) = 5 * 50 by norm_num, pow_mul, pow_mul]
                  exact pow_le_pow_left₀ (by positivity) (by norm_num) _
              _ = 2 ^ (4 * 250) := by rw [pow_mul]; norm_num
        _ = 2 ^ 1000 := by rw [← pow_mul])).1
    obtain ⟨tv, htv, te⟩ := exists_finite_of_isFin lf
    rw [te] at l
    rcases hy : M.mul_rn (before (C.hi + C.place i j c)) (NSOrbit.Rnd2aDefs.pow2i (C.exp i j)) with
      ⟨v, hv⟩ | _ | _ | _
    · trivial
    all_goals
      rw [hy] at l
      simp [Float64Val.abs, Float64Val.lt] at l
  intro x y
  have ey : y = M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i (C.exp i j)) := eh
  refine ⟨⟨xfin, ey ▸ hb.1, ey ▸ sh⟩, fun lo hlo => ?_⟩
  intro xl yl
  have el := mem _ (Or.inr ⟨lo, hlo, rfl⟩)
  dsimp only at el
  have ly : yl = M.mul_rn xl (NSOrbit.Rnd2aDefs.pow2i (C.exp i j)) := el
  have nl : ¬ Lost M C.strict (C.exp i j) xl := fun h => g2 ⟨c, hc, Or.inr ⟨lo, hlo, h⟩⟩
  refine ⟨ly ▸ scale_word M C.strict (C.exp i j) E12.1 E12.2 xl nl, fun nf f => ?_, fun xf sm => ?_⟩
  · rw [ly] at f
    exact nf (mul_rn_isFin_args M f).1
  · have yfin : (M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i (C.exp i j))).IsFin := (sh.2 xfin).1
    have pr := scale_pair M (C.exp i j) E12.1 E12.2 x xl xfin xf sm yfin
    rw [ey, ly]
    exact pr

/-- One real entry with a low word, `E = 0`: all assumptions hold, and there is a result without fault. -/
example (M : ArithModel) : ∃ after changes,
    (after, changes) ∈ scale_pow2_kernel M ⟨false, 0, some 1, 1, 1, 1, none, none, false, false⟩ (1, 1)
      (fun _ => float64Zero) ∧ ¬ FaultWord.Mark changes := by
  obtain ⟨⟨after, changes⟩, out⟩ := scale_pow2_kernel.exists_result M
    ⟨false, 0, some 1, 1, 1, 1, none, none, false, false⟩ (1, 1) (fun _ => float64Zero)
  refine ⟨after, changes, out, fun mark => ?_⟩
  have places : ∀ i j i' j', ScaleCall.Counted ⟨false, 0, some 1, 1, 1, 1, none, none, false, false⟩ i j →
      ScaleCall.Counted ⟨false, 0, some 1, 1, 1, 1, none, none, false, false⟩ i' j' →
      (i : ℤ) * 1 + j = i' * 1 + j' → i = i' ∧ j = j' := by
    intro i j i' j' h h' _
    have a := h.1
    have b := h.2.1
    have c := h'.1
    have d := h'.2.1
    simp only at a b c d
    omega
  have h := ((scale_pow2_kernel.contract M ⟨false, 0, some 1, 1, 1, 1, none, none, false, false⟩ (1, 1) _ after changes
    (by norm_num) (fun _ _ _ => by simp [ScaleCall.exp]) places (fun lo hlo i j i' j' c c' h h' hc hc' => by
      have a := h.1
      have b := h.2.1
      have d := h'.1
      have e := h'.2.1
      simp only at a b d e
      simp only [width, Bool.false_eq_true, if_false] at hc hc'
      obtain rfl : lo = 1 := (Option.some.inj hlo).symm
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      obtain rfl : i' = 0 := by omega
      obtain rfl : j' = 0 := by omega
      obtain rfl : c = 0 := by omega
      obtain rfl : c' = 0 := by omega
      simp [ScaleCall.place]) out).2.1).1 mark
  -- the word 0 times 1 is 0: it is not lost, and it is below 10^300
  have one : NSOrbit.Rnd2aDefs.pow2i 0 = .finite 1 (isFloat64_val (x := float64One) trivial) := by
    rw [NSOrbit.Rnd2aDefs.pow2i_eq 0 (by norm_num) (by norm_num)]; simp
  have zero : ∀ E : ℤ, E = 0 → M.mul_rn float64Zero (NSOrbit.Rnd2aDefs.pow2i E) = float64Zero := by
    rintro E rfl
    rw [one, M.mul_rn_eq]
    change roundRNVal M.rn M.rn_mem (0 * 1) = float64Zero
    rw [zero_mul]
    exact roundRNVal_eq_self M (isFloat64_val (x := float64Zero) trivial)
  have kept : ¬ Lost M false 0 float64Zero := fun c => by
    refine c.1 ?_
    rw [zero 0 rfl, zero (-0) neg_zero]
    exact rfl
  have below : Float64Val.lt float64Zero.abs (lit M (10 ^ 300)) := by
    have big : |(10 : ℝ) ^ 300| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      refine le_trans ?_ (two_zpow_le_omegaMax (e := 1000) (by norm_num))
      rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast]
      calc (10 : ℝ) ^ 300 ≤ 16 ^ 250 := by
            rw [show (300 : ℕ) = 6 * 50 by norm_num, show (250 : ℕ) = 5 * 50 by norm_num, pow_mul, pow_mul]
            exact pow_le_pow_left₀ (by positivity) (by norm_num) _
        _ = 2 ^ 1000 := by
            rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
    obtain ⟨fin, val⟩ := lit_val M big
    have pos : 0 < (lit M (10 ^ 300)).val := by
      rw [val]
      exact lt_of_lt_of_le one_pos (le_rn_of_le M isFloat64Unbounded_one (one_le_pow₀ (by norm_num)))
    obtain ⟨t, ht, e⟩ := exists_finite_of_isFin fin
    rw [e] at pos ⊢
    simpa [float64Zero, Float64Val.abs, Float64Val.lt, Float64Val.val] using pos
  obtain ⟨i, j, -, big | ⟨c, -, bad⟩⟩ := h
  · simp [ScaleCall.exp] at big
  · have E : ScaleCall.exp ⟨false, 0, some 1, 1, 1, 1, none, none, false, false⟩ i j = 0 := by simp [ScaleCall.exp]
    rw [E] at bad
    rcases bad with high | ⟨lo, -, low⟩
    · rcases high with high | high
      · rw [zero 0 rfl] at high
        exact high below
      · exact kept high
    · exact kept low

end arith.kernels.front_kernels

#print axioms KernelRun.run_det
#print axioms KernelRun.run_flag_det
#print axioms arith.kernels.front_kernels.add_rd.contract
#print axioms arith.kernels.front_kernels.abs_sums_kernel.contract
#print axioms arith.kernels.front_kernels.sum_parts_ru_kernel.contract
#print axioms arith.kernels.front_kernels.fk_abs_sums.contract
#print axioms arith.kernels.front_kernels.diag_add_kernel.contract
#print axioms arith.kernels.front_kernels.scale_pow2_kernel.contract
