import Audit.arith.kernels.fma_product
import Audit.Common.BallMatrix

/-!
# `arith/fma_products.py`: products of matrices with a known number of roundings

Page: `fma_products.md`. `M0` is the rounded arithmetic of the card (the page writes `M` for a number of rows). For
`split_of_inner`, `batched_product`, `product`, `matrix_vector`, `inner_product` and `install`: a definition that follows
the steps of the file, and one theorem `name.contract`.

The kernels are those of `arith/kernels/fma_product.lean`. New here: the arrays of PyTorch as places in the memory of the
card (`Layout`), and the bound (P) of the page (`BoundP`).

`lastError` is what `cudaGetLastError` may return, as in `fma_product`; the two facts about it are assumptions of the
contracts. `install` registers functions in PyTorch and computes nothing with numbers: its model is the table of the
registrations.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls (Memory ApartRange)
open arith.kernels.fma_product
open FmaLemmas (SumUpTo ProductNonNeg exists_foldlM)

namespace arith.fma_products

/-! ## `split_of_inner` -/

/-- `_ceil_div`, lines 43-44: `⌈a / b⌉`. -/
def ceil_div (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Line 53: the second template argument of the kernel. -/
def sub_of (is_complex : Bool) (rows cols : ℕ) : ℕ := if is_complex = false ∧ 64 < rows ∧ 64 < cols then 8 else 4

/-- `split_of_inner`, lines 47-61: integers only. Returns `(S, P, L)`. Line 56 is a test. A division by 0 (`tiles · batch`
is 0) raises an error in Python; here it is a test too. -/
def split_of_inner (batch rows cols inner : ℕ) (is_complex : Bool) : Prog (ℕ × ℕ × ℕ) := do
  let sub := sub_of is_complex rows cols
  let side := 16 * sub
  let tiles := ceil_div rows side * ceil_div cols side
  Prog.require (tiles < 2 ^ 31)
  Prog.require (0 < tiles * batch)
  let pieces := max 1 (min (ceil_div 528 (tiles * batch)) (inner / 256))
  if pieces = 1 then pure (sub, 1, inner)
  else
    let piece_len := ceil_div inner (16 * pieces) * 16
    pure (sub, ceil_div inner piece_len, piece_len)

lemma le_ceil_div_mul (a : ℕ) {b : ℕ} (b0 : 0 < b) : a ≤ ceil_div a b * b := by
  have h1 := Nat.div_add_mod' (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) b0
  unfold ceil_div
  omega

lemma ceil_div_mul_lt (a : ℕ) {b : ℕ} (b0 : 0 < b) : ceil_div a b * b < a + b := by
  have h1 := Nat.div_add_mod' (a + b - 1) b
  unfold ceil_div
  omega

lemma ceil_div_pos {a b : ℕ} (a0 : 0 < a) (b0 : 0 < b) : 0 < ceil_div a b :=
  Nat.div_pos (by omega) b0

/-- There is a result if the sizes are at least 1 and the number of squares passes the test of line 56. -/
theorem exists_split_of_inner {batch rows cols : ℕ} (inner : ℕ) (is_complex : Bool) (batch_pos : 1 ≤ batch)
    (rows_pos : 1 ≤ rows) (cols_pos : 1 ≤ cols) (room : ceil_div rows 64 * ceil_div cols 64 < 2 ^ 31) :
    ∃ r, r ∈ split_of_inner batch rows cols inner is_complex := by
  have side : 64 ≤ 16 * sub_of is_complex rows cols := by unfold sub_of; split_ifs <;> omega
  have le : ∀ a s, 64 ≤ s → ceil_div a s ≤ ceil_div a 64 := by
    intro a s hs
    have h := le_ceil_div_mul a (show 0 < 64 by norm_num)
    have : ceil_div a s < ceil_div a 64 + 1 := by
      unfold ceil_div at h ⊢
      refine (Nat.div_lt_iff_lt_mul (by omega)).2 ?_
      have : (a + 64 - 1) / 64 * 64 ≤ (a + 64 - 1) / 64 * s := Nat.mul_le_mul_left _ hs
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  have tiles : ceil_div rows (16 * sub_of is_complex rows cols) * ceil_div cols (16 * sub_of is_complex rows cols) <
      2 ^ 31 := lt_of_le_of_lt (Nat.mul_le_mul (le _ _ side) (le _ _ side)) room
  have pos : 0 < ceil_div rows (16 * sub_of is_complex rows cols) *
      ceil_div cols (16 * sub_of is_complex rows cols) * batch :=
    Nat.mul_pos (Nat.mul_pos (ceil_div_pos rows_pos (by omega)) (ceil_div_pos cols_pos (by omega))) batch_pos
  unfold split_of_inner
  refine Prog.exists_bind (Prog.exists_require tiles) fun _ _ => Prog.exists_bind (Prog.exists_require pos) fun _ _ => ?_
  dsimp only
  split_ifs <;> exact Prog.exists_pure _

/-- **`split_of_inner`.** `K ≥ 1`. Then: `S` is 8 for a real product with more than 64 rows and columns, else 4; there are
fewer than `2^31` squares of side `16 S`; `P = 1` and `L = K`, or `2 ≤ P ≤ 528`, `K ≥ 512` and `16 ∣ L`;
`(P-1) L < K ≤ P L`; and **`L + P - 1 ≤ K`, `2 L + P - 1 ≤ 2 K`**. -/
theorem split_of_inner.contract {batch rows cols inner S P L : ℕ} {is_complex : Bool}
    (result : (S, P, L) ∈ split_of_inner batch rows cols inner is_complex) (inner_pos : 1 ≤ inner) :
    S = sub_of is_complex rows cols ∧ ceil_div rows (16 * S) * ceil_div cols (16 * S) < 2 ^ 31 ∧
    (P = 1 ∧ L = inner ∨ 2 ≤ P ∧ P ≤ 528 ∧ 512 ≤ inner ∧ 16 ∣ L) ∧
    ((P - 1) * L < inner ∧ inner ≤ P * L) ∧
    (L + P - 1 ≤ inner ∧ 2 * L + P - 1 ≤ 2 * inner) := by
  unfold split_of_inner at result
  obtain ⟨_, htiles, result⟩ := Prog.mem_bind.1 result
  obtain ⟨_, hpos, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_require] at htiles hpos
  dsimp only at result
  obtain ⟨t, ht⟩ : ∃ t, t = ceil_div rows (16 * sub_of is_complex rows cols) *
      ceil_div cols (16 * sub_of is_complex rows cols) * batch := ⟨_, rfl⟩
  rw [← ht] at result hpos
  obtain ⟨p, hp⟩ : ∃ p, p = max 1 (min (ceil_div 528 t) (inner / 256)) := ⟨_, rfl⟩
  rw [← hp] at result
  split_ifs at result with one
  · simp only [Prog.mem_pure, Prod.mk.injEq] at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    exact ⟨rfl, htiles, Or.inl ⟨rfl, rfl⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  simp only [Prog.mem_pure, Prod.mk.injEq] at result
  obtain ⟨rfl, hP, hL⟩ := result
  have p2 : 2 ≤ p := by omega
  have p528 : p ≤ 528 := by
    have h : ceil_div 528 t ≤ 528 := by
      unfold ceil_div
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hpos).2 (by omega))
    omega
  have p256 : 256 * p ≤ inner := by
    have h : p ≤ inner / 256 := by omega
    have := Nat.div_mul_le_self inner 256
    omega
  have c1 := le_ceil_div_mul inner (show 0 < 16 * p by omega)
  have c2 := ceil_div_mul_lt inner (show 0 < 16 * p by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = ceil_div inner (16 * p) := ⟨_, rfl⟩
  rw [← hq] at c1 c2 hL hP
  have q0 : 0 < q := hq ▸ ceil_div_pos (by omega) (by omega)
  have L0 : 0 < L := by omega
  have d1 := le_ceil_div_mul inner (show 0 < q * 16 by omega)
  have d2 := ceil_div_mul_lt inner (show 0 < q * 16 by omega)
  rw [← hL] at hP d1 d2
  rw [← hP] at d1 d2
  have Lp1 : inner ≤ L * p := by
    have : q * (16 * p) = L * p := by rw [hL]; ring
    omega
  have Lp2 : L * p < inner + 16 * p := by
    have : q * (16 * p) = L * p := by rw [hL]; ring
    omega
  have Pp : P ≤ p := by
    have h1 : P * L < (p + 1) * L := by
      have : (p + 1) * L = L * p + L := by ring
      omega
    exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right h1)
  have L_lt : L < inner := by
    have : L * 2 ≤ L * p := Nat.mul_le_mul_left _ p2
    omega
  have P2 : 2 ≤ P := by
    by_contra h
    have : P * L ≤ 1 * L := Nat.mul_le_mul_right _ (by omega)
    omega
  have P0 : (P - 1) * L + L = P * L := by
    rw [← Nat.succ_mul]; congr 1; omega
  have sum : L + p ≤ inner + 1 := by
    have h1 : (L + p) * p ≤ (inner + 1) * p := by
      have e1 : (L + p) * p = L * p + p * p := by ring
      have e2 : (inner + 1) * p = inner * p + p := by ring
      have h2 : p * p + 15 * p + inner ≤ inner * p + 1 := by
        have h3 : 256 * p * (p - 1) ≤ inner * (p - 1) := Nat.mul_le_mul_right _ p256
        have h4 : inner * (p - 1) + inner = inner * p := by
          rw [← Nat.mul_succ]; congr 1; omega
        have h5 : p * p + 15 * p ≤ 256 * p * (p - 1) := by
          obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
          have : r + 2 - 1 = r + 1 := by omega
          rw [this]; nlinarith
        omega
      omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  refine ⟨rfl, htiles, Or.inr ⟨P2, le_trans Pp p528, by omega, ?_⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  rw [hL]; exact Nat.dvd_mul_left _ _

/-! ## Arrays of PyTorch in the memory of the card -/

/-- The entries of a complex array are complex, those of a real array real. -/
def is_complex_of : Kind → Bool
  | .real => false
  | .complex => true

/-- A stored number as a pair (real part, imaginary part); a real number has the imaginary part 0. -/
def as_complex : {k : Kind} → NumOf k → ComplexF
  | .real, x => (x, float64Zero)
  | .complex, z => z

/-- Entry number `i` of the array at `p`, as a number of its type. -/
def of_memory : (k : Kind) → Memory → ℤ → ℤ → NumOf k
  | .real, m, p, i => (m (p + i) : Float64Val)
  | .complex, m, p, i => ((m (p + 2 * i), m (p + (2 * i + 1))) : ComplexF)

/-- The number 0. -/
def zero_of : (k : Kind) → NumOf k
  | .real => (float64Zero : Float64Val)
  | .complex => ((float64Zero, float64Zero) : ComplexF)

/-- The double `part` (0 real part, 1 imaginary part) of a pair. -/
def part_of (z : ComplexF) (part : ℕ) : Float64Val := if part = 0 then z.1 else z.2

lemma as_complex_of_memory (k : Kind) (m : Memory) (p i : ℤ) :
    as_complex (of_memory k m p i) = entry (is_complex_of k) m p i := by
  cases k <;> rfl

lemma of_memory_of_entry {k : Kind} {m : Memory} {p i : ℤ} {z : NumOf k}
    (h : entry (is_complex_of k) m p i = as_complex z) : of_memory k m p i = z := by
  cases k
  · exact (Prod.mk.inj h).1
  · exact h

lemma part_of_memory (k : Kind) (m : Memory) (p i : ℤ) {part : ℕ} (h : part < width (is_complex_of k)) :
    part_of (as_complex (of_memory k m p i)) part = m (p + width (is_complex_of k) * i + part) := by
  cases k
  · have : part = 0 := by simpa [width, is_complex_of] using h
    subst this
    simp [part_of, as_complex, of_memory, width, is_complex_of]
  · have : part = 0 ∨ part = 1 := by simp [width, is_complex_of] at h; omega
    rcases this with rfl | rfl <;> simp [part_of, as_complex, of_memory, width, is_complex_of, add_assoc]

lemma part_of_zero (k : Kind) (part : ℕ) : part_of (as_complex (zero_of k)) part = float64Zero := by
  cases k <;> simp [part_of, as_complex, zero_of]

/-- Entries of an array that starts `d` entries later. -/
lemma entry_shift (cplx : Bool) (m : Memory) (p d i : ℤ) :
    entry cplx m (p + width cplx * d) i = entry cplx m p (d + i) := by
  cases cplx
  · simp only [entry, width, Bool.false_eq_true, if_false, Nat.cast_one, one_mul, add_assoc]
  · have e1 : p + ((2 : ℕ) : ℤ) * d + 2 * i = p + 2 * (d + i) := by push_cast; ring
    have e2 : p + ((2 : ℕ) : ℤ) * d + (2 * i + 1) = p + (2 * (d + i) + 1) := by push_cast; ring
    simp only [entry, width, if_true, e1, e2]

/-- An entry depends only on its own doubles. -/
lemma entry_congr (cplx : Bool) {m m' : Memory} {p i : ℤ}
    (h : ∀ w < width cplx, m' (p + width cplx * i + w) = m (p + width cplx * i + w)) :
    entry cplx m' p i = entry cplx m p i := by
  cases cplx
  · have h0 := h 0 (by simp [width])
    simp only [width, Bool.false_eq_true, if_false, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at h0
    simp only [entry, Bool.false_eq_true, if_false, h0]
  · have h0 := h 0 (by simp [width])
    have h1 := h 1 (by simp [width])
    simp only [width, if_true, Nat.cast_ofNat, Nat.cast_zero, add_zero, Nat.cast_one, add_assoc] at h0 h1
    simp only [entry, if_true, h0, h1]

/-- Where the arrays lie: the data pointers of `a`, `b` and of the new array `out`, and the steps that PyTorch gives for
`a` and `b`, counted in entries. -/
structure Layout where
  pa : ℤ
  pb : ℤ
  pz : ℤ
  sa0 : ℤ
  sa1 : ℤ
  sa2 : ℤ
  sb0 : ℤ
  sb1 : ℤ
  sb2 : ℤ

namespace Layout

variable (lay : Layout)

/-- The address of the double `w` of the entry `(bi, m, q)` of `a`. -/
def address_a (cplx : Bool) (bi m q w : ℕ) : ℤ := lay.pa + width cplx * (bi * lay.sa0 + m * lay.sa1 + q * lay.sa2) + w

/-- The address of the double `w` of the entry `(bi, q, j)` of `b`. -/
def address_b (cplx : Bool) (bi q j w : ℕ) : ℤ := lay.pb + width cplx * (bi * lay.sb0 + q * lay.sb1 + j * lay.sb2) + w

/-- No double of `a` or `b` lies among the `len` doubles from `p` on. -/
def InputsOutside (cplx : Bool) (n rows inner cols : ℕ) (p len : ℤ) : Prop :=
  (∀ bi < n, ∀ m < rows, ∀ q < inner, ∀ w < width cplx, ¬ InRange p len (lay.address_a cplx bi m q w)) ∧
  (∀ bi < n, ∀ q < inner, ∀ j < cols, ∀ w < width cplx, ¬ InRange p len (lay.address_b cplx bi q j w))

/-- The memory `mem` holds the numbers of `a` and `b` at their places. -/
def Holds (mem : Memory) {k : Kind} {n rows inner cols : ℕ} (a : Fin n → Arr k rows inner)
    (b : Fin n → Arr k inner cols) : Prop :=
  (∀ (bi : Fin n) (m : Fin rows) (q : Fin inner),
    entry (is_complex_of k) mem lay.pa (bi.val * lay.sa0 + m.val * lay.sa1 + q.val * lay.sa2) = as_complex (a bi m q)) ∧
  (∀ (bi : Fin n) (q : Fin inner) (j : Fin cols),
    entry (is_complex_of k) mem lay.pb (bi.val * lay.sb0 + q.val * lay.sb1 + j.val * lay.sb2) = as_complex (b bi q j))

lemma Holds.of_eq {mem mem' : Memory} {k : Kind} {n rows inner cols : ℕ} {a : Fin n → Arr k rows inner}
    {b : Fin n → Arr k inner cols} (h : lay.Holds mem a b)
    (eq_a : ∀ bi < n, ∀ m < rows, ∀ q < inner, ∀ w < width (is_complex_of k),
      mem' (lay.address_a (is_complex_of k) bi m q w) = mem (lay.address_a (is_complex_of k) bi m q w))
    (eq_b : ∀ bi < n, ∀ q < inner, ∀ j < cols, ∀ w < width (is_complex_of k),
      mem' (lay.address_b (is_complex_of k) bi q j w) = mem (lay.address_b (is_complex_of k) bi q j w)) :
    lay.Holds mem' a b :=
  ⟨fun bi m q => (entry_congr _ fun w hw => eq_a _ bi.isLt _ m.isLt _ q.isLt w hw).trans (h.1 bi m q),
    fun bi q j => (entry_congr _ fun w hw => eq_b _ bi.isLt _ q.isLt _ j.isLt w hw).trans (h.2 bi q j)⟩

end Layout

/-! ## `batched_product` -/

/-- What `batched_product` leaves behind: the new array `out`, and `a` and `b` as they stand in memory after the call. -/
structure Out (k : Kind) (n rows inner cols : ℕ) where
  Z : Fin n → Arr k rows cols
  A : Fin n → Arr k rows inner
  B : Fin n → Arr k inner cols

/-- Lines 107-122: the arguments of the call of the kernel for the group number `g`. `partial` is the pointer `part_ptr`. -/
def group_call (cplx : Bool) (sub n rows cols inner P L : ℕ) (lay : Layout) (g : ℕ) (part_ptr : ℤ) : FmaCall :=
  let step := 65535 / P
  let b0 := g * step
  { A := lay.pa + width cplx * (b0 * lay.sa0)
    B := lay.pb + width cplx * (b0 * lay.sb0)
    Z := part_ptr
    batch := min (n - b0) step
    rows := rows
    cols := cols
    inner := inner
    a_batch := lay.sa0
    a_row := lay.sa1
    a_inner := lay.sa2
    b_batch := lay.sb0
    b_inner := lay.sb1
    b_col := lay.sb2
    pieces := P
    piece_len := L
    is_complex := cplx
    sub := sub
    out := lay.pz + width cplx * (b0 * rows * cols : ℕ) }

/-- One turn of the loop, lines 106-122. For `P > 1` the array `partial` is new: any place apart from `a`, `b` and `out`.
For `P = 1` it is the part of `out` itself. Line 122 is a test. -/
noncomputable def group (M0 : ArithModel) (lastError : List Bool → Prog ℤ) (cplx : Bool)
    (sub n rows cols inner P L : ℕ) (lay : Layout) (g : ℕ) (mem : Memory) : Prog Memory := do
  let step := 65535 / P
  let c := min (n - g * step) step
  let part_ptr ← (if 1 < P then
      Prog.any fun p =>
        lay.InputsOutside cplx n rows inner cols p (width cplx * (P * c * rows * cols : ℕ)) ∧
        ApartRange p (width cplx * (P * c * rows * cols : ℕ)) lay.pz (width cplx * (n * rows * cols : ℕ))
    else pure (lay.pz + width cplx * (g * step * rows * cols : ℕ)))
  let r ← fma_product M0 lastError (group_call cplx sub n rows cols inner P L lay g part_ptr) mem
  Prog.require (r.1 = 0)
  pure r.2

/-- `batched_product`, lines 80-123. The tests of lines 82-91 are the types of `a` and `b`; the copies of lines 92-93
hold the same numbers. The places of the arrays are chosen by PyTorch: any places at which the memory holds `a` and `b`
and the new array `out` meets neither. -/
noncomputable def batched_product (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind}
    {n rows inner cols : ℕ} (a : Fin n → Arr k rows inner) (b : Fin n → Arr k inner cols) :
    Prog (Out k n rows inner cols) :=
  if n * rows * cols = 0 then pure ⟨fun _ _ _ => zero_of k, a, b⟩
  else if inner = 0 then pure ⟨fun _ _ _ => zero_of k, a, b⟩
  else do
    let (sub, pieces, piece_len) ← split_of_inner n rows cols inner (is_complex_of k)
    let lay ← Prog.any fun lay : Layout => lay.InputsOutside (is_complex_of k) n rows inner cols lay.pz
      (width (is_complex_of k) * (n * rows * cols : ℕ))
    let mem ← Prog.any fun mem => lay.Holds mem a b
    let step := 65535 / pieces
    let mem ← (List.range ((n + step - 1) / step)).foldlM
      (fun mem g => group M0 lastError (is_complex_of k) sub n rows cols inner pieces piece_len lay g mem) mem
    pure ⟨fun bi m j => of_memory k mem lay.pz (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ),
      fun bi m q => of_memory k mem lay.pa (bi.val * lay.sa0 + m.val * lay.sa1 + q.val * lay.sa2),
      fun bi q j => of_memory k mem lay.pb (bi.val * lay.sb0 + q.val * lay.sb1 + j.val * lay.sb2)⟩

/-! ### The bound (P) -/

/-- `n u / (1 - n u)`. -/
noncomputable def gamma (n : ℕ) : ℝ := n * u / (1 - n * u)

/-- The exact number that the part `part` of an entry stands for: `∑_q` of the exact products of this part. -/
noncomputable def exact_sum (cplx : Bool) (part : ℕ) {K : ℕ} (x y : Fin K → ComplexF) : ℝ :=
  ∑ q, ∑ s ∈ Finset.range (width cplx), term cplx part s (x q) (y q)

/-- The sum of the moduli of the same products. -/
noncomputable def size_sum (cplx : Bool) (part : ℕ) {K : ℕ} (x y : Fin K → ComplexF) : ℝ :=
  ∑ q, ∑ s ∈ Finset.range (width cplx), |term cplx part s (x q) (y q)|

/-- For real numbers the exact number is `∑ x y`. -/
lemma exact_sum_real {K : ℕ} (x y : Fin K → ComplexF) :
    exact_sum false 0 x y = ∑ q, (x q).1.val * (y q).1.val := by
  simp [exact_sum, width, term, factors]

/-- For complex numbers the real part stands for `∑ (p r - q s)` with `x = p + i q`, `y = r + i s`. -/
lemma exact_sum_re {K : ℕ} (x y : Fin K → ComplexF) :
    exact_sum true 0 x y = ∑ q, ((x q).1.val * (y q).1.val - (x q).2.val * (y q).2.val) := by
  simp [exact_sum, width, term, factors, val_neg, Finset.sum_range_succ, sub_eq_add_neg]

/-- The imaginary part stands for `∑ (p s + q r)`. -/
lemma exact_sum_im {K : ℕ} (x y : Fin K → ComplexF) :
    exact_sum true 1 x y = ∑ q, ((x q).1.val * (y q).2.val + (x q).2.val * (y q).1.val) := by
  simp [exact_sum, width, term, factors, Finset.sum_range_succ]

/-- Page, `batched_product`, "Concludes": the bound (P) with its remarks, for the part `part` of a number `w` that stands
for `∑_q x q · y q`. `d` = `width` is 1 for real and 2 for complex numbers.
`finite`: if `w` is finite, so are all numbers of these terms, in both parts.
`error`: then `|w - exact| ≤ γ(d K) · size + 2 d K etaMin`.
`one_real`: if each term has a real factor, `K` stands in place of `d K`.
`sign`: if none of the exact products that enter the part is below 0, then `w` is `≥ 0`, `+∞` or not a number.
`empty`: for `K = 0` the number is 0. -/
structure BoundP (cplx : Bool) (part : ℕ) {K : ℕ} (x y : Fin K → ComplexF) (w : Float64Val) : Prop where
  finite : w.IsFin → ∀ q, (x q).IsFin ∧ (y q).IsFin
  error : w.IsFin → |w.val - exact_sum cplx part x y| ≤
    gamma (width cplx * K) * size_sum cplx part x y + 2 * (width cplx * K : ℕ) * etaMin
  one_real : (∀ q, (x q).2.val = 0 ∨ (y q).2.val = 0) → w.IsFin →
    |w.val - exact_sum cplx part x y| ≤ gamma K * size_sum cplx part x y + 2 * (K : ℕ) * etaMin
  sign : (∀ q, ∀ s < width cplx,
      ProductNonNeg (factors cplx part s (x q) (y q)).1 (factors cplx part s (x q) (y q)).2) → NonNegOrInf w
  empty : K = 0 → w = float64Zero

/-- From a sum with factors to the bound `γ(N)`. -/
lemma bound_of_sum {ι : Type} {s : Finset ι} {t : ι → ℝ} {J N : ℕ} {e w : ℝ} (h : SumUpTo s t J e w) (JN : J ≤ N)
    (small : (N : ℝ) * u < 1) : |w - ∑ i ∈ s, t i| ≤ gamma N * ∑ i ∈ s, |t i| + e := by
  obtain ⟨θ, h1, h2⟩ := h.mono JN le_rfl
  have u0 := u_nonneg
  have Nu : 0 ≤ (N : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) u0
  have den : 0 < 1 - (N : ℝ) * u := by linarith
  have g0 : (N : ℝ) * u ≤ gamma N := by
    unfold gamma
    rw [le_div_iff₀ den]
    nlinarith
  have down := bernoulli_one_sub_u N
  have up : (1 + u) ^ N * (1 - (N : ℝ) * u) ≤ 1 := by
    have p1 : (1 + u) ^ N * (1 - u) ^ N ≤ 1 := by
      rw [← mul_pow]
      refine pow_le_one₀ (mul_nonneg (by linarith) one_sub_u_nonneg) ?_
      nlinarith
    exact (mul_le_mul_of_nonneg_left down (pow_nonneg (by linarith) _)).trans p1
  have close : ∀ i ∈ s, |θ i - 1| ≤ gamma N := by
    intro i hi
    obtain ⟨a, b⟩ := h1 i hi
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    have : (1 + u) ^ N ≤ 1 + gamma N := by
      have e : 1 + gamma N = 1 / (1 - (N : ℝ) * u) := by
        unfold gamma; field_simp; ring
      rw [e, le_div_iff₀ den]
      exact up
    linarith
  have diff : |∑ i ∈ s, t i * θ i - ∑ i ∈ s, t i| ≤ gamma N * ∑ i ∈ s, |t i| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have : t i * θ i - t i = (θ i - 1) * t i := by ring
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_right (close i hi) (abs_nonneg _)
  have := abs_sub_le w (∑ i ∈ s, t i * θ i) (∑ i ∈ s, t i)
  linarith

/-- The numbers of a row or column, continued by 0: the form that `PartOf` takes. -/
def pad {K : ℕ} (x : Fin K → ComplexF) (q : ℕ) : ComplexF :=
  if h : q < K then x ⟨q, h⟩ else (float64Zero, float64Zero)

lemma pad_val {K : ℕ} (x : Fin K → ComplexF) (q : Fin K) : pad x q.val = x q := by
  unfold pad; rw [dif_pos q.isLt]

/-- Page, `batched_product`, "Why": what `fma_product` says about an entry, with `L + P - 1 ≤ K` and `2 L + P - 1 ≤ 2 K`,
gives the bound (P). -/
lemma BoundP.of_partOf {cplx : Bool} {part : ℕ} {K J J' : ℕ} {x y : Fin K → ComplexF} {w : Float64Val}
    (h : PartOf cplx part (pad x) (pad y) (Finset.range K) J J' (2 * width cplx * K * etaMin) (2 * K * etaMin) w)
    (K_pos : 0 < K) (short : K < 2 ^ 50) (hJ : J ≤ width cplx * K) (hJ' : J' ≤ K) : BoundP cplx part x y w := by
  have small : ∀ N, N ≤ 2 * K → (N : ℝ) * u < 1 := by
    intro N hN
    have h1 : (N : ℝ) ≤ 2 ^ 51 := by
      have : N ≤ 2 ^ 51 := by omega
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ 51 * u = 1 / 4 := by unfold u; norm_num
    have := mul_le_mul_of_nonneg_right h1 u_nonneg
    linarith
  have d2 : width cplx ≤ 2 := by unfold width; split_ifs <;> omega
  have d1 : 1 ≤ width cplx := by unfold width; split_ifs <;> omega
  have dK : width cplx * K ≤ 2 * K := Nat.mul_le_mul_right _ d2
  have reindex : ∀ g : ℕ → ComplexF → ComplexF → ℝ,
      ∑ kj ∈ Finset.range K ×ˢ Finset.range (width cplx), g kj.2 (pad x kj.1) (pad y kj.1) =
        ∑ q : Fin K, ∑ s ∈ Finset.range (width cplx), g s (x q) (y q) := by
    intro g
    rw [Finset.sum_product, ← Fin.sum_univ_eq_sum_range]
    simp only [pad_val]
  have exact_eq := reindex (term cplx part)
  have size_eq := reindex fun s a b => |term cplx part s a b|
  have finite : w.IsFin → ∀ q, (x q).IsFin ∧ (y q).IsFin := by
    intro hw q
    have := h.finite hw q.val (Finset.mem_range.2 q.isLt)
    rwa [pad_val, pad_val] at this
  have general : w.IsFin → |w.val - exact_sum cplx part x y| ≤
      gamma (width cplx * K) * size_sum cplx part x y + 2 * (width cplx * K : ℕ) * etaMin := by
    intro hw
    have := bound_of_sum (h.sum hw) hJ (small _ dK)
    rw [exact_eq, size_eq] at this
    unfold exact_sum size_sum
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  refine ⟨finite, general, fun one hw => ?_, fun nonneg => ?_, fun h0 => by omega⟩
  · by_cases hc : cplx = true
    · have one' : ∀ q ∈ Finset.range K, (pad x q).2.val = 0 ∨ (pad y q).2.val = 0 := by
        intro q hq
        have := one ⟨q, Finset.mem_range.1 hq⟩
        unfold pad
        rwa [dif_pos (Finset.mem_range.1 hq), dif_pos (Finset.mem_range.1 hq)]
      have := bound_of_sum (h.one_real hc one' hw) hJ' (small _ (by omega))
      rw [exact_eq, size_eq] at this
      exact this
    · have w1 : width cplx = 1 := by simp [width, hc]
      have := general hw
      rwa [w1, Nat.one_mul] at this
  · refine h.sign fun q hq s hs => ?_
    have := nonneg ⟨q, Finset.mem_range.1 hq⟩ s hs
    unfold pad
    rwa [dif_pos (Finset.mem_range.1 hq), dif_pos (Finset.mem_range.1 hq)]

/-- The number 0 has the bound (P) for an empty sum. -/
lemma BoundP.of_empty (cplx : Bool) (part : ℕ) (x y : Fin 0 → ComplexF) : BoundP cplx part x y float64Zero := by
  have h0 : exact_sum cplx part x y = 0 := by simp [exact_sum]
  have h1 : size_sum cplx part x y = 0 := by simp [size_sum]
  refine ⟨fun _ q => q.elim0, fun _ => ?_, fun _ _ => ?_, fun _ => nonNegOrInf_zero, fun _ => rfl⟩
  · rw [h0, h1, val_float64Zero]; simp
  · rw [h0, h1, val_float64Zero]; simp

/-- What is proved of the entry `(bi, m, j)` of `out` once its group is done. -/
def Done (cplx : Bool) (rows cols inner P L : ℕ) (lay : Layout) {n : ℕ} (x : Fin n → Fin rows → Fin inner → ComplexF)
    (y : Fin n → Fin inner → Fin cols → ComplexF) (mem : Memory) (bi : Fin n) : Prop :=
  ∀ (m : Fin rows) (j : Fin cols), ∀ part < width cplx,
    PartOf cplx part (pad (x bi m)) (pad fun q => y bi q j) (Finset.range inner) (width cplx * L + P - 1) (L + P - 1)
      (2 * width cplx * inner * etaMin) (2 * inner * etaMin)
      (mem (lay.pz + width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part))

lemma PartOf.congr {cplx : Bool} {part : ℕ} {x y x' y' : ℕ → ComplexF} {I : Finset ℕ} {J J' : ℕ} {e e' : ℝ}
    {w : Float64Val} (h : PartOf cplx part x y I J J' e e' w) (hx : ∀ q ∈ I, x q = x' q) (hy : ∀ q ∈ I, y q = y' q) :
    PartOf cplx part x' y' I J J' e e' w := by
  have sum : ∀ N d, SumUpTo (I ×ˢ Finset.range (width cplx)) (fun kj => term cplx part kj.2 (x kj.1) (y kj.1)) N d
      w.val → SumUpTo (I ×ˢ Finset.range (width cplx)) (fun kj => term cplx part kj.2 (x' kj.1) (y' kj.1)) N d w.val := by
    rintro N d ⟨θ, h1, h2⟩
    refine ⟨θ, h1, ?_⟩
    have e : ∑ kj ∈ I ×ˢ Finset.range (width cplx), term cplx part kj.2 (x' kj.1) (y' kj.1) * θ kj =
        ∑ kj ∈ I ×ˢ Finset.range (width cplx), term cplx part kj.2 (x kj.1) (y kj.1) * θ kj :=
      Finset.sum_congr rfl fun kj hkj => by
        have := (Finset.mem_product.1 hkj).1
        rw [hx _ this, hy _ this]
    rwa [e]
  refine ⟨fun hw q hq => ?_, fun hw => sum _ _ (h.sum hw), fun nonneg => h.sign fun q hq s hs => ?_,
    fun hc one hw => sum _ _ (h.one_real hc (fun q hq => ?_) hw)⟩
  · rw [← hx q hq, ← hy q hq]; exact h.finite hw q hq
  · rw [hx q hq, hy q hq]; exact nonneg q hq s hs
  · rw [hx q hq, hy q hq]; exact one q hq

/-- One group: the inputs stay, the entries of the earlier groups stay, those of this group are done. -/
lemma group_result (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {n rows inner cols sub P L g : ℕ}
    {lay : Layout} {a : Fin n → Arr k rows inner} {b : Fin n → Arr k inner cols} {mem mem' : Memory}
    (result : mem' ∈ group M0 lastError (is_complex_of k) sub n rows cols inner P L lay g mem)
    (clear : lay.InputsOutside (is_complex_of k) n rows inner cols lay.pz
      (width (is_complex_of k) * (n * rows * cols : ℕ)))
    (hold : lay.Holds mem a b) (inside : g * (65535 / P) < n)
    (rows_pos : 1 ≤ rows) (cols_pos : 1 ≤ cols) (inner_pos : 1 ≤ inner) (short : inner < 2 ^ 50)
    (sub_eq : sub = sub_of (is_complex_of k) rows cols)
    (tiles : ceil_div rows (16 * sub) * ceil_div cols (16 * sub) < 2 ^ 31)
    (P_pos : 1 ≤ P) (P_le : P ≤ 528) (L_pos : 1 ≤ L) (cover : (P - 1) * L < inner ∧ inner ≤ P * L)
    (LP : L + P - 1 ≤ inner)
    (last_reported : ∀ l r, r ∈ lastError (l ++ [false]) → r ≠ 0)
    (kept : ∀ r, r ∈ lastError [false, true] → r ≠ 0) :
    lay.Holds mem' a b ∧ ∀ bi : Fin n, bi.val < (g + 1) * (65535 / P) →
      (bi.val < g * (65535 / P) → Done (is_complex_of k) rows cols inner P L lay (fun bi m q => as_complex (a bi m q))
        (fun bi q j => as_complex (b bi q j)) mem bi) →
      Done (is_complex_of k) rows cols inner P L lay (fun bi m q => as_complex (a bi m q))
        (fun bi q j => as_complex (b bi q j)) mem' bi := by
  obtain ⟨cplx, hcplx⟩ : ∃ c, c = is_complex_of k := ⟨_, rfl⟩
  rw [← hcplx] at result clear sub_eq ⊢
  obtain ⟨step, hstep⟩ : ∃ s, s = 65535 / P := ⟨_, rfl⟩
  rw [← hstep] at inside ⊢
  have step_pos : 1 ≤ step := by
    rw [hstep]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = min (n - g * step) step := ⟨_, rfl⟩
  have c_pos : 1 ≤ c := by omega
  have bc : g * step + c ≤ n := by omega
  unfold group at result
  obtain ⟨pp, hpp, result⟩ := Prog.mem_bind.1 result
  obtain ⟨⟨status, m2⟩, call, result⟩ := Prog.mem_bind.1 result
  obtain ⟨_, req, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_require] at req
  rw [Prog.mem_pure] at result
  rw [result]
  dsimp only at req call ⊢
  rw [← hstep] at hpp
  rw [← hc] at hpp
  have width_pos : 0 < width cplx := by unfold width; split_ifs <;> omega
  -- offsets in `out`
  obtain ⟨o, ho⟩ : ∃ o : ℤ, o = width cplx * (g * step * rows * cols : ℕ) := ⟨_, rfl⟩
  obtain ⟨len, hlen⟩ : ∃ l : ℤ, l = width cplx * (c * rows * cols : ℕ) := ⟨_, rfl⟩
  obtain ⟨tot, htot⟩ : ∃ t : ℤ, t = width cplx * (n * rows * cols : ℕ) := ⟨_, rfl⟩
  have olen : o + len ≤ tot := by
    have : width cplx * (g * step * rows * cols) + width cplx * (c * rows * cols) ≤ width cplx * (n * rows * cols) := by
      rw [← Nat.mul_add]
      refine Nat.mul_le_mul_left _ ?_
      have e : g * step * rows * cols + c * rows * cols = (g * step + c) * rows * cols := by ring
      rw [e]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bc)
    rw [ho, hlen, htot]; exact_mod_cast this
  have o0 : 0 ≤ o := by rw [ho]; positivity
  -- the call
  obtain ⟨F, hF⟩ : ∃ F, F = group_call cplx sub n rows cols inner P L lay g pp := ⟨_, rfl⟩
  rw [← hF] at call
  have Fbatch : F.batch = c := by rw [hF, hc, hstep]; rfl
  have Frows : F.rows = rows := by rw [hF]; rfl
  have Fcols : F.cols = cols := by rw [hF]; rfl
  have Finner : F.inner = inner := by rw [hF]; rfl
  have FP : F.pieces = P := by rw [hF]; rfl
  have FL : F.piece_len = L := by rw [hF]; rfl
  have Fc : F.is_complex = cplx := by rw [hF]; rfl
  have FZ : F.Z = pp := by rw [hF]; rfl
  have Fout : F.out = lay.pz + o := by rw [hF, ho, hstep]; rfl
  have Flen : (F.len : ℤ) = len := by
    unfold FmaCall.len
    rw [Fbatch, Frows, Fcols, Fc, hlen]; push_cast; ring
  have FPlen : ((F.pieces * F.len : ℕ) : ℤ) = width cplx * (P * c * rows * cols : ℕ) := by
    unfold FmaCall.len
    rw [FP, Fbatch, Frows, Fcols, Fc]; push_cast; ring
  have FS : F.S = sub := by
    unfold FmaCall.S
    have : F.sub = (sub : ℤ) := by rw [hF]; rfl
    rw [Fc, this, sub_eq]
    unfold sub_of
    cases cplx
    · simp only [Bool.false_eq_true, if_false, true_and]
      split_ifs <;> omega
    · simp
  have FA : ∀ bi m q w : ℕ, F.A + width F.is_complex * (bi * F.a_batch + m * F.a_row + q * F.a_inner) + w =
      lay.address_a cplx (g * step + bi) m q w := by
    intro bi m q w
    have e1 : F.A = lay.pa + width cplx * ((g * step : ℕ) * lay.sa0) := by rw [hF, hstep]; rfl
    have e2 : F.a_batch = lay.sa0 := by rw [hF]; rfl
    have e3 : F.a_row = lay.sa1 := by rw [hF]; rfl
    have e4 : F.a_inner = lay.sa2 := by rw [hF]; rfl
    rw [e1, e2, e3, e4, Fc]; unfold Layout.address_a; push_cast; ring
  have FB : ∀ bi q j w : ℕ, F.B + width F.is_complex * (bi * F.b_batch + q * F.b_inner + j * F.b_col) + w =
      lay.address_b cplx (g * step + bi) q j w := by
    intro bi q j w
    have e1 : F.B = lay.pb + width cplx * ((g * step : ℕ) * lay.sb0) := by rw [hF, hstep]; rfl
    have e2 : F.b_batch = lay.sb0 := by rw [hF]; rfl
    have e3 : F.b_inner = lay.sb1 := by rw [hF]; rfl
    have e4 : F.b_col = lay.sb2 := by rw [hF]; rfl
    rw [e1, e2, e3, e4, Fc]; unfold Layout.address_b; push_cast; ring
  -- `partial`
  have pp_in : lay.InputsOutside cplx n rows inner cols pp (width cplx * (P * c * rows * cols : ℕ)) := by
    split_ifs at hpp with h1
    · exact hpp.1
    · rw [Prog.mem_pure] at hpp
      have P1 : P = 1 := by omega
      rw [hpp, ← ho, P1, Nat.one_mul, ← hlen]
      rw [← htot] at clear
      refine ⟨fun bi hb m hm q hq w hw h => clear.1 bi hb m hm q hq w hw ?_,
        fun bi hb q hq j hj w hw h => clear.2 bi hb q hq j hj w hw ?_⟩
      · unfold InRange at h ⊢; omega
      · unfold InRange at h ⊢; omega
  have pp_apart : 1 < P → ApartRange pp (width cplx * (P * c * rows * cols : ℕ)) lay.pz tot := by
    intro h1
    rw [if_pos h1] at hpp
    rw [htot]; exact hpp.2
  have pp_one : ¬ 1 < P → pp = lay.pz + o := by
    intro h1
    rw [if_neg h1, Prog.mem_pure] at hpp
    rw [hpp, ho]
  have out_in : lay.InputsOutside cplx n rows inner cols (lay.pz + o) len := by
    rw [← htot] at clear
    refine ⟨fun bi hb m hm q hq w hw h => clear.1 bi hb m hm q hq w hw ?_,
      fun bi hb q hq j hj w hw h => clear.2 bi hb q hq j hj w hw ?_⟩
    · unfold InRange at h ⊢; omega
    · unfold InRange at h ⊢; omega
  have avoid : ∀ p l, lay.InputsOutside cplx n rows inner cols p l → F.Avoid F.is_complex p l := by
    intro p l h
    refine ⟨fun bi hb m hm q hq w hw => ?_, fun bi hb q hq j hj w hw => ?_⟩
    · rw [FA]
      exact h.1 _ (by omega) m (by omega) q (by omega) w (Fc ▸ hw)
    · rw [FB]
      exact h.2 _ (by omega) q (by omega) j (by omega) w (Fc ▸ hw)
  have facts := fma_product.contract M0 lastError F call
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by rw [FP, FL, Finner]; exact cover.1, by rw [FP, FL, Finner]; exact cover.2⟩
    ⟨by
      rw [FS]
      unfold ChainCall.squares ChainCall.col_squares
      rw [Frows, Fcols]
      exact tiles, by
      rw [Fbatch, FP]
      have h1 : c * P ≤ step * P := Nat.mul_le_mul_right _ (by omega)
      have h2 : step * P ≤ 65535 := hstep ▸ Nat.div_mul_le_self _ _
      omega⟩
    (fun h => by rw [FZ, Fout]; exact pp_one (by omega))
    (fun h => by
      have h1 : 1 < P := by omega
      rw [FZ, Fout, FPlen, Flen]
      have := pp_apart h1
      unfold ApartRange at this ⊢
      omega)
    ⟨by rw [FZ, FPlen]; exact avoid _ _ pp_in, by rw [Fout, Flen]; exact avoid _ _ out_in⟩
    (by
      rw [FL, FP]
      have h1 : L + P ≤ 2 ^ 50 := by omega
      have h2 : (L : ℝ) + P ≤ 2 ^ 50 := by exact_mod_cast h1
      have h3 : (2 : ℝ) ^ 50 * (2 * u) = 1 / 4 := by unfold u; norm_num
      have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 2 * u by linarith [u_nonneg])
      linarith)
    last_reported kept req
  obtain ⟨values, frame, -, -⟩ := facts
  have frame' : ∀ x : ℤ, ¬ InRange pp (width cplx * (P * c * rows * cols : ℕ)) x → ¬ InRange (lay.pz + o) len x →
      m2 x = mem x := by
    intro x h1 h2
    refine frame x (by rwa [FZ, FPlen]) (by rwa [Fout, Flen])
  refine ⟨?_, fun bi hbi old => ?_⟩
  · refine Layout.Holds.of_eq lay hold (fun bi hb m hm q hq w hw => ?_) (fun bi hb q hq j hj w hw => ?_)
    · rw [← hcplx] at hw ⊢
      exact frame' _ (pp_in.1 bi hb m hm q hq w hw) (out_in.1 bi hb m hm q hq w hw)
    · rw [← hcplx] at hw ⊢
      exact frame' _ (pp_in.2 bi hb q hq j hj w hw) (out_in.2 bi hb q hq j hj w hw)
  intro m j part hpart
  have m_lt := m.isLt
  have j_lt := j.isLt
  by_cases earlier : bi.val < g * step
  · have idx : width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ)) + part <
        width cplx * (g * step * rows * cols) := by
      have h1 : (bi.val * rows + m.val) * cols + j.val < g * step * rows * cols := by
        have h2 : bi.val * rows + m.val < g * step * rows := by
          calc bi.val * rows + m.val < bi.val * rows + rows := by omega
            _ = (bi.val + 1) * rows := by ring
            _ ≤ g * step * rows := Nat.mul_le_mul_right _ earlier
        calc (bi.val * rows + m.val) * cols + j.val < (bi.val * rows + m.val) * cols + cols := by omega
          _ = (bi.val * rows + m.val + 1) * cols := by ring
          _ ≤ g * step * rows * cols := Nat.mul_le_mul_right _ h2
      calc _ < width cplx * (((bi.val * rows + m.val) * cols + j.val) + 1) := by rw [Nat.mul_add_one]; omega
        _ ≤ _ := Nat.mul_le_mul_left _ h1
    obtain ⟨x, hx⟩ : ∃ x : ℤ, x = width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part := ⟨_, rfl⟩
    have x_lt : x < o := by rw [hx, ho]; exact_mod_cast idx
    have x0 : 0 ≤ x := by rw [hx]; positivity
    have at_x : lay.pz + width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part = lay.pz + x := by
      rw [hx]; ring
    have same : m2 (lay.pz + x) = mem (lay.pz + x) := by
      refine frame' _ (fun h => ?_) (fun h => ?_)
      · by_cases h1 : 1 < P
        · have := pp_apart h1
          unfold ApartRange at this
          unfold InRange at h
          omega
        · rw [pp_one h1] at h
          unfold InRange at h
          omega
      · unfold InRange at h
        omega
    have := old earlier m j part hpart
    rw [at_x] at this ⊢
    rw [same]; exact this
  · obtain ⟨bi', hbi'⟩ : ∃ d, bi.val = g * step + d := ⟨bi.val - g * step, by omega⟩
    have bi'_lt : bi' < c := by
      have : (g + 1) * step = g * step + step := by ring
      have := bi.isLt
      omega
    have := values bi' (by omega) m (by omega) j (by omega) part (Fc ▸ hpart)
    have at_out : F.out + width F.is_complex * (((bi' * F.rows + m.val) * F.cols + j.val : ℕ) : ℤ) + part =
        lay.pz + width cplx * (((bi.val * rows + m.val) * cols + j.val : ℕ) : ℤ) + part := by
      rw [Fout, Frows, Fcols, Fc, ho, hbi']; push_cast; ring
    rw [at_out, Fc, FL, FP, Finner] at this
    refine PartOf.congr this (fun q hq => ?_) (fun q hq => ?_)
    · have hq' := Finset.mem_range.1 hq
      have e1 : F.A = lay.pa + width cplx * ((g * step : ℕ) * lay.sa0) := by rw [hF, hstep]; rfl
      have e2 : F.a_batch = lay.sa0 := by rw [hF]; rfl
      have e3 : F.a_row = lay.sa1 := by rw [hF]; rfl
      have e4 : F.a_inner = lay.sa2 := by rw [hF]; rfl
      have h := hold.1 bi m ⟨q, hq'⟩
      rw [← hcplx] at h
      unfold ChainCall.xs pad
      dsimp only
      rw [dif_pos hq', e1, e2, e3, e4, entry_shift, ← h, hbi']
      congr 1
      push_cast; ring
    · have hq' := Finset.mem_range.1 hq
      have e1 : F.B = lay.pb + width cplx * ((g * step : ℕ) * lay.sb0) := by rw [hF, hstep]; rfl
      have e2 : F.b_batch = lay.sb0 := by rw [hF]; rfl
      have e3 : F.b_inner = lay.sb1 := by rw [hF]; rfl
      have e4 : F.b_col = lay.sb2 := by rw [hF]; rfl
      have h := hold.2 bi ⟨q, hq'⟩ j
      rw [← hcplx] at h
      unfold ChainCall.ys pad
      dsimp only
      rw [dif_pos hq', e1, e2, e3, e4, entry_shift, ← h, hbi']
      congr 1
      push_cast; ring

/-- **`batched_product`.** `a` has the shape `(n, M, K)` and `b` the shape `(n, K, N)`, both real or both complex;
`K < 2^50`; the two facts about `cudaGetLastError` of `fma_product`. Nothing is assumed about the entries.
If there is a result: `a` and `b` are unchanged, and every part of every entry `(bi, m, j)` of `out` has the bound (P)
(`BoundP`) for `∑_k a[bi, m, k] · b[bi, k, j]`. -/
theorem batched_product.contract (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {n rows inner cols : ℕ}
    {a : Fin n → Arr k rows inner} {b : Fin n → Arr k inner cols} {r : Out k n rows inner cols}
    (result : r ∈ batched_product M0 lastError a b) (short : inner < 2 ^ 50)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0) :
    r.A = a ∧ r.B = b ∧
    ∀ (bi : Fin n) (m : Fin rows) (j : Fin cols), ∀ part < width (is_complex_of k),
      BoundP (is_complex_of k) part (fun q => as_complex (a bi m q)) (fun q => as_complex (b bi q j))
        (part_of (as_complex (r.Z bi m j)) part) := by
  unfold batched_product at result
  split_ifs at result with none empty
  · rw [Prog.mem_pure] at result
    subst result
    refine ⟨rfl, rfl, fun bi m j => ?_⟩
    have := bi.isLt
    have := m.isLt
    have := j.isLt
    exact absurd none (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  · rw [Prog.mem_pure] at result
    subst result
    refine ⟨rfl, rfl, fun bi m j part _ => ?_⟩
    subst empty
    dsimp only
    rw [part_of_zero]
    exact BoundP.of_empty _ _ _ _
  obtain ⟨⟨sub, P, L⟩, split, result⟩ := Prog.mem_bind.1 result
  obtain ⟨lay, clear, result⟩ := Prog.mem_bind.1 result
  obtain ⟨mem0, hold0, result⟩ := Prog.mem_bind.1 result
  obtain ⟨mem, loop, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  rw [Prog.mem_any] at clear hold0
  have n_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.zero_mul, Nat.zero_mul])
  have rows_pos : 1 ≤ rows := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.mul_zero, Nat.zero_mul])
  have cols_pos : 1 ≤ cols := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.mul_zero])
  have inner_pos : 1 ≤ inner := Nat.pos_of_ne_zero empty
  obtain ⟨sub_eq, tiles, form, cover, LP, LP2⟩ := split_of_inner.contract split inner_pos
  have P_pos : 1 ≤ P := by rcases form with h | h <;> omega
  have P_le : P ≤ 528 := by rcases form with h | h <;> omega
  have L_pos : 1 ≤ L := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at cover
    omega
  have step_pos : 1 ≤ 65535 / P := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have inv := Prog.foldlM_inv (fun l mem => lay.Holds mem a b ∧ ∀ bi : Fin n, bi.val < l.length * (65535 / P) →
      Done (is_complex_of k) rows cols inner P L lay (fun bi m q => as_complex (a bi m q))
        (fun bi q j => as_complex (b bi q j)) mem bi)
    (List.range ((n + 65535 / P - 1) / (65535 / P))) mem0 mem ?_ ⟨hold0, fun bi h => by simp at h⟩ loop
  swap
  · intro l₁ g l₂ m1 m2 hl h1 h2
    have hg : g = l₁.length := by
      have len := congrArg List.length hl
      simp only [List.length_range, List.length_append, List.length_cons] at len
      have h := congrArg (fun l => l[l₁.length]?) hl
      simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h
      rw [List.getElem?_range (by omega)] at h
      exact (Option.some.inj h).symm
    have inside : g * (65535 / P) < n := by
      have mem_g : g ∈ List.range ((n + 65535 / P - 1) / (65535 / P)) := by rw [hl]; simp
      have h := List.mem_range.1 mem_g
      rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega), Nat.succ_mul] at h
      omega
    obtain ⟨hold2, done⟩ := group_result M0 lastError h2 clear h1.1 inside rows_pos cols_pos inner_pos short sub_eq
      tiles P_pos P_le L_pos cover LP last_reported kept
    refine ⟨hold2, fun bi hbi => ?_⟩
    have e : (l₁ ++ [g]).length = g + 1 := by rw [List.length_append, List.length_singleton, hg]
    rw [e] at hbi
    exact done bi hbi fun h => h1.2 bi (hg ▸ h)
  obtain ⟨hold, done⟩ := inv
  refine ⟨?_, ?_, fun bi m j part hpart => ?_⟩
  · funext bi m q
    exact of_memory_of_entry (hold.1 bi m q)
  · funext bi q j
    exact of_memory_of_entry (hold.2 bi q j)
  have all : bi.val < (List.range ((n + 65535 / P - 1) / (65535 / P))).length * (65535 / P) := by
    rw [List.length_range]
    refine lt_of_lt_of_le bi.isLt ?_
    have h1 := Nat.div_add_mod' (n + 65535 / P - 1) (65535 / P)
    have h2 := Nat.mod_lt (n + 65535 / P - 1) (show 0 < 65535 / P by omega)
    omega
  have h := done bi all m j part hpart
  dsimp only
  rw [part_of_memory k mem lay.pz _ hpart]
  refine BoundP.of_partOf h (by omega) short ?_ (by omega)
  unfold width
  split_ifs <;> omega

/-! ### A result exists -/

/-- Line 92-104 can be met: arrays without gaps one after the other (`a`, then `b`, then `out`). -/
def plain_layout (cplx : Bool) (n rows inner cols : ℕ) : Layout where
  pa := 0
  pb := width cplx * (n * rows * inner : ℕ)
  pz := width cplx * (n * rows * inner : ℕ) + width cplx * (n * inner * cols : ℕ)
  sa0 := rows * inner
  sa1 := inner
  sa2 := 1
  sb0 := inner * cols
  sb1 := cols
  sb2 := 1

lemma offset_lt {d x X w : ℕ} (hx : x < X) (hw : w < d) : d * x + w < d * X := by
  calc d * x + w < d * (x + 1) := by rw [Nat.mul_add_one]; omega
    _ ≤ d * X := Nat.mul_le_mul_left _ hx

lemma index_lt {bi m q n rows inner : ℕ} (h1 : bi < n) (h2 : m < rows) (h3 : q < inner) :
    (bi * rows + m) * inner + q < n * rows * inner := by
  have h : bi * rows + m < n * rows := by
    calc bi * rows + m < (bi + 1) * rows := by rw [Nat.succ_mul]; omega
      _ ≤ n * rows := Nat.mul_le_mul_right _ h1
  calc (bi * rows + m) * inner + q < (bi * rows + m + 1) * inner := by rw [Nat.succ_mul]; omega
    _ ≤ n * rows * inner := Nat.mul_le_mul_right _ h

lemma plain_address_a (cplx : Bool) (n rows inner cols bi m q w : ℕ) :
    (plain_layout cplx n rows inner cols).address_a cplx bi m q w =
      ((width cplx * ((bi * rows + m) * inner + q) + w : ℕ) : ℤ) := by
  unfold Layout.address_a plain_layout; push_cast; ring

lemma plain_address_b (cplx : Bool) (n rows inner cols bi q j w : ℕ) :
    (plain_layout cplx n rows inner cols).address_b cplx bi q j w =
      ((width cplx * (n * rows * inner) + (width cplx * ((bi * inner + q) * cols + j) + w) : ℕ) : ℤ) := by
  unfold Layout.address_b plain_layout; push_cast; ring

/-- The inputs of the plain layout lie before `out`. -/
lemma plain_outside (cplx : Bool) (n rows inner cols : ℕ) (p len : ℤ) (after : (plain_layout cplx n rows inner cols).pz ≤ p) :
    (plain_layout cplx n rows inner cols).InputsOutside cplx n rows inner cols p len := by
  have pz : (plain_layout cplx n rows inner cols).pz =
      ((width cplx * (n * rows * inner) + width cplx * (n * inner * cols) : ℕ) : ℤ) := by
    unfold plain_layout; push_cast; ring
  refine ⟨fun bi hb m hm q hq w hw h => ?_, fun bi hb q hq j hj w hw h => ?_⟩
  · have h1 := offset_lt (index_lt hb hm hq) hw
    rw [plain_address_a] at h
    have h2 : (((width cplx * ((bi * rows + m) * inner + q) + w : ℕ)) : ℤ) <
        (plain_layout cplx n rows inner cols).pz := by
      rw [pz]; exact_mod_cast (by omega : width cplx * ((bi * rows + m) * inner + q) + w <
        width cplx * (n * rows * inner) + width cplx * (n * inner * cols))
    unfold InRange at h
    omega
  · have h1 := offset_lt (index_lt hb hq hj) hw
    rw [plain_address_b] at h
    have h2 : (((width cplx * (n * rows * inner) + (width cplx * ((bi * inner + q) * cols + j) + w) : ℕ)) : ℤ) <
        (plain_layout cplx n rows inner cols).pz := by
      rw [pz]; exact_mod_cast (by omega : width cplx * (n * rows * inner) +
        (width cplx * ((bi * inner + q) * cols + j) + w) <
        width cplx * (n * rows * inner) + width cplx * (n * inner * cols))
    unfold InRange at h
    omega

/-- There is a memory that holds `a` and `b` in the plain layout. -/
lemma exists_holds {k : Kind} {n rows inner cols : ℕ} (a : Fin n → Arr k rows inner) (b : Fin n → Arr k inner cols) :
    ∃ mem, (plain_layout (is_complex_of k) n rows inner cols).Holds mem a b := by
  obtain ⟨cplx, hcplx⟩ : ∃ c, c = is_complex_of k := ⟨_, rfl⟩
  rw [← hcplx]
  let f : (Fin n × Fin rows × Fin inner × Fin (width cplx)) ⊕ (Fin n × Fin inner × Fin cols × Fin (width cplx)) → ℤ :=
    Sum.elim (fun i => (plain_layout cplx n rows inner cols).address_a cplx i.1.val i.2.1.val i.2.2.1.val i.2.2.2.val)
      (fun i => (plain_layout cplx n rows inner cols).address_b cplx i.1.val i.2.1.val i.2.2.1.val i.2.2.2.val)
  let g : (Fin n × Fin rows × Fin inner × Fin (width cplx)) ⊕ (Fin n × Fin inner × Fin cols × Fin (width cplx)) →
      Float64Val :=
    Sum.elim (fun i => part_of (as_complex (a i.1 i.2.1 i.2.2.1)) i.2.2.2.val)
      (fun i => part_of (as_complex (b i.1 i.2.1 i.2.2.1)) i.2.2.2.val)
  have inj : Function.Injective f := by
    rintro (⟨bi, m, q, w⟩ | ⟨bi, q, j, w⟩) (⟨bi', m', q', w'⟩ | ⟨bi', q', j', w'⟩) h <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, plain_address_a, plain_address_b, Nat.cast_inj] at h
    · rw [Nat.mul_comm, Nat.mul_comm (width cplx)] at h
      obtain ⟨h1, h2⟩ := two_digits h w.isLt w'.isLt
      obtain ⟨h3, h4⟩ := two_digits h1 q.isLt q'.isLt
      obtain ⟨h5, h6⟩ := two_digits h3 m.isLt m'.isLt
      rw [Fin.ext h5, Fin.ext h6, Fin.ext h4, Fin.ext h2]
    · have := offset_lt (index_lt bi.isLt m.isLt q.isLt) w.isLt
      omega
    · have := offset_lt (index_lt bi'.isLt m'.isLt q'.isLt) w'.isLt
      omega
    · have h' : ((bi.val * inner + q.val) * cols + j.val) * width cplx + w.val =
          ((bi'.val * inner + q'.val) * cols + j'.val) * width cplx + w'.val := by
        rw [Nat.mul_comm, Nat.mul_comm _ (width cplx)]; omega
      obtain ⟨h1, h2⟩ := two_digits h' w.isLt w'.isLt
      obtain ⟨h3, h4⟩ := two_digits h1 j.isLt j'.isLt
      obtain ⟨h5, h6⟩ := two_digits h3 q.isLt q'.isLt
      rw [Fin.ext h5, Fin.ext h6, Fin.ext h4, Fin.ext h2]
  let mem : Memory := Function.extend f g fun _ => float64Zero
  have at_f : ∀ i, mem (f i) = g i := fun i => inj.extend_apply _ _ i
  have get : ∀ (p i : ℤ) (z : NumOf k), (∀ w : Fin (width cplx), mem (p + width cplx * i + w.val) =
      part_of (as_complex z) w.val) → entry cplx mem p i = as_complex z := by
    intro p i z h
    subst hcplx
    cases k
    · have h0 := h ⟨0, by simp [width, is_complex_of]⟩
      simp only [is_complex_of, width, Bool.false_eq_true, if_false, Nat.cast_one, one_mul, Nat.cast_zero,
        add_zero] at h0
      show (mem (p + i), float64Zero) = ((show Float64Val from z), float64Zero)
      rw [h0]; rfl
    · have h0 := h ⟨0, by simp [width, is_complex_of]⟩
      have h1 := h ⟨1, by simp [width, is_complex_of]⟩
      simp only [is_complex_of, width, if_true, Nat.cast_ofNat, Nat.cast_zero, add_zero, Nat.cast_one,
        add_assoc] at h0 h1
      show (mem (p + 2 * i), mem (p + (2 * i + 1))) = (show ComplexF from z)
      rw [h0, h1]; rfl
  refine ⟨mem, ?_, ?_⟩
  · intro bi m q
    rw [← hcplx]
    refine get _ _ _ fun w => ?_
    exact at_f (Sum.inl (bi, m, q, w))
  · intro bi q j
    rw [← hcplx]
    refine get _ _ _ fun w => ?_
    exact at_f (Sum.inr (bi, q, j, w))

/-- One turn of the loop has a result in the plain layout: `partial` can be taken behind `out`. -/
lemma exists_group (M0 : ArithModel) {lastError : List Bool → Prog ℤ} (one : (0 : ℤ) ∈ lastError [true])
    (two : (0 : ℤ) ∈ lastError [true, true]) (cplx : Bool) (sub n rows cols inner P L : ℕ) (mem : Memory) (g : ℕ) :
    ∃ mem', mem' ∈ group M0 lastError cplx sub n rows cols inner P L (plain_layout cplx n rows inner cols) g mem := by
  have part : ∃ pp, pp ∈ (if 1 < P then Prog.any fun p =>
        (plain_layout cplx n rows inner cols).InputsOutside cplx n rows inner cols p
          (width cplx * (P * min (n - g * (65535 / P)) (65535 / P) * rows * cols : ℕ)) ∧
        ApartRange p (width cplx * (P * min (n - g * (65535 / P)) (65535 / P) * rows * cols : ℕ))
          (plain_layout cplx n rows inner cols).pz (width cplx * (n * rows * cols : ℕ))
      else pure ((plain_layout cplx n rows inner cols).pz +
        width cplx * (g * (65535 / P) * rows * cols : ℕ))) := by
    split_ifs
    · exact ⟨(plain_layout cplx n rows inner cols).pz + width cplx * (n * rows * cols : ℕ),
        plain_outside _ _ _ _ _ _ _ (le_add_of_nonneg_right (by positivity)), Or.inr le_rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ := part
  obtain ⟨after, hafter⟩ := exists_fma_product_accepted M0 one two
    (group_call cplx sub n rows cols inner P L (plain_layout cplx n rows inner cols) g pp) mem
  unfold group
  exact ⟨after, Prog.mem_bind.2 ⟨pp, hpp, Prog.mem_bind.2 ⟨(0, after), hafter, Prog.mem_bind.2 ⟨(), rfl, rfl⟩⟩⟩⟩

/-- There is a result if `cudaGetLastError` may return 0 after accepted starts and the number of squares of side 64 is
below `2^31`. -/
theorem exists_batched_product (M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {k : Kind} {n rows inner cols : ℕ}
    (a : Fin n → Arr k rows inner) (b : Fin n → Arr k inner cols)
    (room : ceil_div rows 64 * ceil_div cols 64 < 2 ^ 31) : ∃ r, r ∈ batched_product M0 lastError a b := by
  unfold batched_product
  split_ifs with none empty
  · exact Prog.exists_pure _
  · exact Prog.exists_pure _
  have n_pos : 1 ≤ n := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.zero_mul, Nat.zero_mul])
  have rows_pos : 1 ≤ rows := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.mul_zero, Nat.zero_mul])
  have cols_pos : 1 ≤ cols := Nat.pos_of_ne_zero fun h => none (by rw [h, Nat.mul_zero])
  obtain ⟨mem0, hold0⟩ := exists_holds a b
  obtain ⟨⟨sub, P, L⟩, hs⟩ := exists_split_of_inner inner (is_complex_of k) n_pos rows_pos cols_pos room
  obtain ⟨mem, hmem⟩ := exists_foldlM (f := fun m g => group M0 lastError (is_complex_of k) sub n rows cols inner P L
    (plain_layout (is_complex_of k) n rows inner cols) g m)
    (exists_group M0 one two _ sub n rows cols inner P L) (List.range ((n + 65535 / P - 1) / (65535 / P))) mem0
  exact ⟨_, Prog.mem_bind.2 ⟨(sub, P, L), hs, Prog.mem_bind.2
    ⟨plain_layout (is_complex_of k) n rows inner cols, plain_outside _ _ _ _ _ _ _ le_rfl,
      Prog.mem_bind.2 ⟨mem0, hold0, Prog.mem_bind.2 ⟨mem, hmem, rfl⟩⟩⟩⟩⟩

/-! ## `product`, `matrix_vector`, `inner_product` -/

/-- `product`, lines 126-128: `batched_product` with `n = 1`, the first matrix of the result. -/
noncomputable def product (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {rows inner cols : ℕ}
    (a : Arr k rows inner) (b : Arr k inner cols) : Prog (Arr k rows cols) := do
  let r ← batched_product M0 lastError (n := 1) (fun _ => a) (fun _ => b)
  pure (r.Z 0)

/-- `matrix_vector`, lines 131-133: `v` as a matrix with one column; the one column of the product. -/
noncomputable def matrix_vector (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {rows inner : ℕ}
    (a : Arr k rows inner) (v : Fin inner → NumOf k) : Prog (Fin rows → NumOf k) := do
  let r ← product M0 lastError a (cols := 1) (fun q _ => v q)
  pure fun m => r m 0

/-- `inner_product`, lines 136-138: `v` as a row, `w` as a column; the only entry of the product. -/
noncomputable def inner_product (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {inner : ℕ}
    (v w : Fin inner → NumOf k) : Prog (NumOf k) := do
  let r ← product M0 lastError (rows := 1) (cols := 1) (fun _ q => v q) (fun q _ => w q)
  pure (r 0 0)

/-- **`product`.** `a` is a matrix `M × K`, `b` a matrix `K × N`; the rest as in `batched_product`. Every part of every
entry `(m, j)` of the result has the bound (P) for `∑_k a[m, k] · b[k, j]`. -/
theorem product.contract (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {rows inner cols : ℕ}
    {a : Arr k rows inner} {b : Arr k inner cols} {r : Arr k rows cols} (result : r ∈ product M0 lastError a b)
    (short : inner < 2 ^ 50) (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0) :
    ∀ (m : Fin rows) (j : Fin cols), ∀ part < width (is_complex_of k),
      BoundP (is_complex_of k) part (fun q => as_complex (a m q)) (fun q => as_complex (b q j))
        (part_of (as_complex (r m j)) part) := by
  unfold product at result
  obtain ⟨o, ho, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  intro m j part hpart
  exact (batched_product.contract M0 lastError ho short last_reported kept).2.2 0 m j part hpart

/-- **`matrix_vector`.** `a` is a matrix `M × K`, `v` a vector of length `K`; the rest as in `batched_product`. Every part
of every entry `m` of the result has the bound (P) for `∑_k a[m, k] · v[k]`. -/
theorem matrix_vector.contract (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {rows inner : ℕ}
    {a : Arr k rows inner} {v : Fin inner → NumOf k} {r : Fin rows → NumOf k}
    (result : r ∈ matrix_vector M0 lastError a v) (short : inner < 2 ^ 50)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0) :
    ∀ (m : Fin rows), ∀ part < width (is_complex_of k),
      BoundP (is_complex_of k) part (fun q => as_complex (a m q)) (fun q => as_complex (v q))
        (part_of (as_complex (r m)) part) := by
  unfold matrix_vector at result
  obtain ⟨o, ho, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  intro m part hpart
  exact product.contract M0 lastError ho short last_reported kept m 0 part hpart

/-- **`inner_product`.** `v` and `w` are vectors of length `K`; the rest as in `batched_product`. Every part of the result
has the bound (P) for `∑_k v[k] · w[k]`: **nothing is conjugated**. -/
theorem inner_product.contract (M0 : ArithModel) (lastError : List Bool → Prog ℤ) {k : Kind} {inner : ℕ}
    {v w : Fin inner → NumOf k} {r : NumOf k} (result : r ∈ inner_product M0 lastError v w) (short : inner < 2 ^ 50)
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0)
    (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0) :
    ∀ part < width (is_complex_of k),
      BoundP (is_complex_of k) part (fun q => as_complex (v q)) (fun q => as_complex (w q))
        (part_of (as_complex r) part) := by
  unfold inner_product at result
  obtain ⟨o, ho, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_pure] at result
  subst result
  intro part hpart
  exact product.contract M0 lastError ho short last_reported kept 0 0 part hpart

theorem exists_product (M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {k : Kind} {rows inner cols : ℕ}
    (a : Arr k rows inner) (b : Arr k inner cols) (room : ceil_div rows 64 * ceil_div cols 64 < 2 ^ 31) :
    ∃ r, r ∈ product M0 lastError a b := by
  unfold product
  exact Prog.exists_bind (exists_batched_product M0 one two _ _ room) fun _ _ => Prog.exists_pure _

theorem exists_matrix_vector (M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {k : Kind} {rows inner : ℕ}
    (a : Arr k rows inner) (v : Fin inner → NumOf k) (room : ceil_div rows 64 < 2 ^ 31) :
    ∃ r, r ∈ matrix_vector M0 lastError a v := by
  unfold matrix_vector
  refine Prog.exists_bind (exists_product M0 one two _ _ ?_) fun _ _ => Prog.exists_pure _
  have : ceil_div 1 64 = 1 := rfl
  rwa [this, Nat.mul_one]

theorem exists_inner_product (M0 : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true]) {k : Kind} {inner : ℕ}
    (v w : Fin inner → NumOf k) : ∃ r, r ∈ inner_product M0 lastError v w := by
  unfold inner_product
  refine Prog.exists_bind (exists_product M0 one two _ _ ?_) fun _ _ => Prog.exists_pure _
  have : ceil_div 1 64 = 1 := rfl
  rw [this]; norm_num

/-! ## `install` -/

/-- The four operators of line 164-169. -/
inductive Op | mm | bmm | mv | dot

/-- What is registered for a name: the product of this file for an operator (`mm`: `product`, `bmm`: `batched_product`,
`mv`: `matrix_vector`, `dot`: `inner_product`); its form with a given place for the result (`_into`: the same numbers,
copied to that place); or a function that only raises an error (`_refusal`). -/
inductive Registered
  | route (o : Op)
  | with_out (o : Op)
  | refuse (name : String)

/-- The eight names of lines 170-172. -/
def routed : List (String × Registered) :=
  [("mm", .route .mm), ("mm.out", .with_out .mm), ("bmm", .route .bmm), ("bmm.out", .with_out .bmm),
    ("mv", .route .mv), ("mv.out", .with_out .mv), ("dot", .route .dot), ("dot.out", .with_out .dot)]

/-- All registrations, lines 164-174. `refused` is the list of names of lines 22-38. -/
def registrations (refused : List String) : List (String × Registered) :=
  routed ++ refused.map fun name => (name, .refuse name)

/-- `install`, lines 158-175. `state` is the entry "library" of `_state`: the registrations, if there are any. PyTorch
raises an error at a second registration for one name (`Assumptions.md`, section 8, N19): a test here. A name that is not
registered keeps the function of PyTorch. -/
def install (refused : List String) (state : Option (List (String × Registered))) :
    Prog (Option (List (String × Registered))) :=
  match state with
  | some t => pure (some t)
  | none => do
    Prog.require ((registrations refused).map Prod.fst).Nodup
    pure (some (registrations refused))

lemma lookup_refused (refused : List String) (name : String) :
    (refused.map fun n => (n, Registered.refuse n)).lookup name =
      if name ∈ refused then some (.refuse name) else none := by
  induction refused with
  | nil => rfl
  | cons n l ih =>
    rw [List.map_cons, List.lookup_cons, ih]
    by_cases h : name = n
    · subst h; simp
    · have : (name == n) = false := by simpa using h
      simp [this, h]

/-- **`install`.** A second call changes nothing. A first call registers: for `mm`, `bmm`, `mv`, `dot` the four products;
for their forms with a given place the same; for each name of `refused` an error; **nothing else**. -/
theorem install.contract {refused : List String} {state r : Option (List (String × Registered))}
    (result : r ∈ install refused state) :
    (∀ t, state = some t → r = some t) ∧
    (state = none → ∃ t, r = some t ∧
      (t.lookup "mm" = some (.route .mm) ∧ t.lookup "bmm" = some (.route .bmm) ∧
        t.lookup "mv" = some (.route .mv) ∧ t.lookup "dot" = some (.route .dot)) ∧
      (t.lookup "mm.out" = some (.with_out .mm) ∧ t.lookup "bmm.out" = some (.with_out .bmm) ∧
        t.lookup "mv.out" = some (.with_out .mv) ∧ t.lookup "dot.out" = some (.with_out .dot)) ∧
      (∀ name ∈ refused, t.lookup name = some (.refuse name)) ∧
      ∀ name, name ∉ routed.map Prod.fst → name ∉ refused → t.lookup name = none) := by
  refine ⟨fun t h => ?_, fun h => ?_⟩
  · subst h
    exact result
  subst h
  obtain ⟨_, nodup, result⟩ := Prog.mem_bind.1 result
  rw [Prog.mem_require] at nodup
  rw [Prog.mem_pure] at result
  refine ⟨_, result, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, fun name hn => ?_, fun name h1 h2 => ?_⟩
  · have other : name ∉ routed.map Prod.fst := by
      intro h
      unfold registrations at nodup
      rw [List.map_append, List.nodup_append] at nodup
      refine nodup.2.2 name h name ?_ rfl
      rw [List.map_map]
      exact List.mem_map.2 ⟨name, hn, rfl⟩
    have first : routed.lookup name = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have : name ≠ p.1 := fun e => other (e ▸ List.mem_map_of_mem hp)
      simpa using this
    unfold registrations
    rw [List.lookup_append, first, lookup_refused, if_pos hn]
    rfl
  · have first : routed.lookup name = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have : name ≠ p.1 := fun e => h1 (e ▸ List.mem_map_of_mem hp)
      simpa using this
    unfold registrations
    rw [List.lookup_append, first, lookup_refused, if_neg h2]
    rfl

/-- There is a result if no name is registered twice. -/
theorem exists_install (refused : List String) (state : Option (List (String × Registered)))
    (once : ((registrations refused).map Prod.fst).Nodup) : ∃ r, r ∈ install refused state := by
  cases state with
  | some t => exact Prog.exists_pure _
  | none => exact Prog.exists_bind (Prog.exists_require once) fun _ _ => Prog.exists_pure _

/-! ## The assumptions can be met -/

/-- `split_of_inner.contract`: 1000 terms give more than one piece. -/
example : (∃ r, r ∈ split_of_inner 1 1 1 1000 false) ∧ 1 ≤ 1000 :=
  ⟨exists_split_of_inner _ _ le_rfl le_rfl le_rfl (by decide), by omega⟩

/-- `batched_product.contract`, `product.contract`: one real product of a row and a column with two entries. -/
example (M0 : ArithModel) (a : Fin 1 → Arr .real 1 2) (b : Fin 1 → Arr .real 2 1) :
    (∃ r, r ∈ batched_product M0 lastError_exact a b) ∧ (∃ r, r ∈ product M0 lastError_exact (a 0) (b 0)) ∧ 2 < 2 ^ 50 ∧
    (∀ l s, s ∈ lastError_exact (l ++ [false]) → s ≠ 0) ∧ ∀ s, s ∈ lastError_exact [false, true] → s ≠ 0 := by
  have one : (0 : ℤ) ∈ lastError_exact [true] := show _ ↔ _ by simp
  have two : (0 : ℤ) ∈ lastError_exact [true, true] := show _ ↔ _ by simp
  refine ⟨exists_batched_product M0 one two _ _ (by decide), exists_product M0 one two _ _ (by decide), by norm_num,
    fun l s h e => ?_, fun s h e => ?_⟩
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))

/-- `matrix_vector.contract` and `inner_product.contract`: vectors with two complex entries. -/
example (M0 : ArithModel) (a : Arr .complex 1 2) (v w : Fin 2 → NumOf .complex) :
    (∃ r, r ∈ matrix_vector M0 lastError_exact a v) ∧ (∃ r, r ∈ inner_product M0 lastError_exact v w) ∧ 2 < 2 ^ 50 ∧
    (∀ l s, s ∈ lastError_exact (l ++ [false]) → s ≠ 0) ∧ ∀ s, s ∈ lastError_exact [false, true] → s ≠ 0 := by
  have one : (0 : ℤ) ∈ lastError_exact [true] := show _ ↔ _ by simp
  have two : (0 : ℤ) ∈ lastError_exact [true, true] := show _ ↔ _ by simp
  refine ⟨exists_matrix_vector M0 one two _ _ (by decide), exists_inner_product M0 one two _ _, by norm_num,
    fun l s h e => ?_, fun s h e => ?_⟩
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))
  · exact Bool.false_ne_true ((show _ ↔ _ from h).1 e false (by simp))

/-- `install.contract`: one refused name. -/
example : ∃ r, r ∈ install ["vdot"] none := exists_install _ _ (by decide)

end arith.fma_products

#print axioms arith.fma_products.split_of_inner.contract
#print axioms arith.fma_products.batched_product.contract
#print axioms arith.fma_products.product.contract
#print axioms arith.fma_products.matrix_vector.contract
#print axioms arith.fma_products.inner_product.contract
#print axioms arith.fma_products.install.contract
#print axioms arith.fma_products.exists_batched_product
