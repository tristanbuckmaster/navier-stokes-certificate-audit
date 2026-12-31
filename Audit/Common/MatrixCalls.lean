import Audit.Common.Tensor
import Audit.Common.Prog
import Audit.Common.BallMatrix
import Audit.Common.Cells
import Audit.arith.balls
import Audit.arith.kernels.balls
import Audit.arith.kernels.short_products

/-!
# The matrix calls of `arith/backends.py`, down to the kernels

`accumulate` (lines 316-318), `add_into` (338-344), `scale` (220-226), `hm` (299-309) and `mm` (292-297). Each definition
follows the steps of the function; each theorem has the form that the callers ask of a call. They are not placeholders:
they rest on the kernel contracts of `arith/kernels/balls` and `arith/kernels/short_products` and on `arith/balls`.

For an `X` without entries the program stops in `add_into` (the card refuses the empty job); the definitions of
`add_into` here return a result all the same. So their existence theorems say nothing true of the program there.

The kernels read and write a memory. PyTorch keeps every matrix in arrays of its own. Here a memory with one block for
each matrix is built: that the blocks do not overlap is all that the kernel contracts ask.

`mm` and `hm` go by size to a short product or to the residue product (`product_nt`). Only the short way is defined here.
The long way is an argument `long` of the definition, about which nothing is claimed. Each theorem has the size test of
the program as a hypothesis.
-/

open NSOrbit NSOrbit.KitFloat Common arith.kernels.balls arith.kernels.short_products
open scoped Matrix ComplexOrder

namespace arith.MatrixCalls

/-! ### Balls of both kinds -/

/-- `true` for the complex kind (`complex_` of the program). -/
def isC : Kind → Bool
  | .real => false
  | .complex => true

theorem isC_join (k₁ k₂ : Kind) : (isC k₁ || isC k₂) = isC (Kind.join k₁ k₂) := by cases k₁ <;> cases k₂ <;> rfl

/-- A ball as a complex ball (`ball_to_complex` for a real one). -/
noncomputable def toC : {k : Kind} → BallOf k → ComplexBall
  | .real, a => ball_to_complex_R a
  | .complex, a => a

/-- The ball of kind `k` that stands in a complex ball (`ball_re` for a real kind). -/
noncomputable def ofC : (k : Kind) → ComplexBall → BallOf k
  | .real, a => ball_re_C a
  | .complex, a => a

theorem rad_ofC : (k : Kind) → (x : ComplexBall) → (ofC k x).rad = x.rad
  | .real, x => by show (ball_re_C x).rad = x.rad; rw [ball_re_C_def]
  | .complex, _ => rfl

theorem toC_encloses : {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → EnclosesC (toC a) z
  | .real, a, z, h => by
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h.2])
    exact e ▸ (ball_to_complex_R.contract a).2 z.re h.1
  | .complex, _, _, h => h

/-- A complex ball that encloses `z`, read at kind `k`, encloses `z` if `z` is real for a real kind. -/
theorem ofC_encloses : (k : Kind) → {x : ComplexBall} → {z : ℂ} → EnclosesC x z → (k = .real → z.im = 0) →
    (ofC k x).Encloses z
  | .real, x, _, h, r => ⟨(ball_re_C.contract x).2 _ h, r rfl⟩
  | .complex, _, _, h, _ => h

theorem fin_of_toC : {k : Kind} → (a : BallOf k) → (toC a).hi.IsFin → (toC a).ihi.IsFin → (toC a).rad.IsFin →
    a.hi.IsFin ∧ a.rad.IsFin
  | .real, a, h1, _, h3 => by
    have e : toC (k := .real) a = ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩ := (ball_to_complex_R.contract a).1
    rw [e] at h1 h3
    exact ⟨h1, h3⟩
  | .complex, _, h1, h2, h3 => ⟨⟨h1, h2⟩, h3⟩

/-- The number 0 of kind `k`. -/
def zeroNum : (k : Kind) → NumOf k
  | .real => float64Zero
  | .complex => (float64Zero, float64Zero)

theorem zeroNum_val : (k : Kind) → (zeroNum k).val = 0
  | .real => by show (((float64Zero).val : ℝ) : ℂ) = 0; simp [val_float64Zero]
  | .complex => by
    show (⟨(float64Zero).val, (float64Zero).val⟩ : ℂ) = 0
    exact Complex.ext (by simp [val_float64Zero]) (by simp [val_float64Zero])

theorem zero_encloses (k : Kind) : (BallOf.point (zeroNum k)).Encloses 0 :=
  zeroNum_val k ▸ BallOf.point_encloses (zeroNum k)

/-! ### Blocks of memory -/

/-- The ball at the place `i n + j` of the row-major array of a matrix. -/
noncomputable def flat {k : Kind} {m n : ℕ} (A : BallMat k m n) (t : ℕ) : ComplexBall :=
  if h : t / n < m ∧ t % n < n then toC (A ⟨t / n, h.1⟩ ⟨t % n, h.2⟩)
  else ⟨float64Zero, float64Zero, float64Zero, float64Zero, float64Zero⟩

theorem flat_at {k : Kind} {m n : ℕ} (A : BallMat k m n) (i : Fin m) (j : Fin n) :
    flat A (i.1 * n + j.1) = toC (A i j) := by
  have hn : 0 < n := j.pos
  have e1 : (i.1 * n + j.1) / n = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have e2 : (i.1 * n + j.1) % n = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have h : (i.1 * n + j.1) / n < m ∧ (i.1 * n + j.1) % n < n := by rw [e1, e2]; exact ⟨i.2, j.2⟩
  rw [flat, dif_pos h, show (⟨_, h.1⟩ : Fin m) = i from Fin.ext e1, show (⟨_, h.2⟩ : Fin n) = j from Fin.ext e2]

/-- The word at the offset `d` of a block of `n` balls: the high words, then the low words, then the radii. A complex
block (`cx`) has two words for each ball in the first two parts. -/
noncomputable def word (cx : Bool) (n : ℕ) (A : ℕ → ComplexBall) (d : ℤ) : Float64Val :=
  if d < 2 * n then
    if cx then (if d % 2 = 0 then (A (d / 2).toNat).hi else (A (d / 2).toNat).ihi) else (A d.toNat).hi
  else if d < 4 * n then
    if cx then (if (d - 2 * n) % 2 = 0 then (A ((d - 2 * n) / 2).toNat).lo else (A ((d - 2 * n) / 2).toNat).ilo)
    else (A (d - 2 * n).toNat).lo
  else (A (d - 4 * n).toNat).rad

/-- The three arrays of a block of `n` balls that begins at `base`, to be read. -/
def inArr (base : ℤ) (n : ℕ) : BallArray := ⟨base, some (base + 2 * n), some (base + 4 * n)⟩

/-- The same, to be written. -/
def outArr (base : ℤ) (n : ℕ) : OutArray := ⟨base, base + 2 * n, base + 4 * n⟩

theorem toRead_outArr (base : ℤ) (n : ℕ) : (outArr base n).toRead = inArr base n := rfl

/-- The memory holds at `base` the block of the `n` balls `A`. -/
def HoldsBlock (mem : Memory) (cx : Bool) (base : ℤ) (n : ℕ) (A : ℕ → ComplexBall) : Prop :=
  ∀ d : ℤ, 0 ≤ d → d < 5 * n → mem (base + d) = word cx n A d

/-- A memory with two blocks, one behind the other, from the address 0 on. -/
noncomputable def twoBlocks (c₁ c₂ : Bool) (a b : ℕ → ComplexBall) (la lb : ℕ) : Memory := fun d =>
  if d < 5 * (la : ℤ) then word c₁ la a d else word c₂ lb b (d - 5 * (la : ℤ))

theorem twoBlocks_left (c₁ c₂ : Bool) (a b : ℕ → ComplexBall) (la lb : ℕ) :
    HoldsBlock (twoBlocks c₁ c₂ a b la lb) c₁ 0 la a := by
  intro d _ d5
  rw [zero_add, twoBlocks, if_pos d5]

theorem twoBlocks_right (c₁ c₂ : Bool) (a b : ℕ → ComplexBall) (la lb : ℕ) :
    HoldsBlock (twoBlocks c₁ c₂ a b la lb) c₂ (5 * (la : ℤ)) lb b := by
  intro d d0 _
  rw [twoBlocks, if_neg (by omega), add_sub_cancel_left]

private theorem load_real {mem : Memory} {base : ℤ} {n : ℕ} {A : ℕ → ComplexBall} (h : HoldsBlock mem false base n A)
    {t : ℕ} (ht : t < n) : load_rball mem (inArr base n) t = ⟨(A t).hi, (A t).lo, (A t).rad⟩ := by
  have w : ∀ (d : ℤ) v, 0 ≤ d → d < 5 * n → word false n A d = v → mem (base + d) = v :=
    fun d v a b c => (h d a b).trans c
  have h1 : mem (base + t) = (A t).hi := w _ _ (by omega) (by omega) (by
    unfold word
    rw [if_pos (show (t : ℤ) < 2 * n by omega), if_neg Bool.false_ne_true, Int.toNat_natCast])
  have h2 : mem (base + 2 * n + t) = (A t).lo := by
    rw [add_assoc]
    refine w _ _ (by omega) (by omega) ?_
    unfold word
    rw [if_neg (show ¬ (2 * (n : ℤ) + t) < 2 * n by omega), if_pos (show (2 * (n : ℤ) + t) < 4 * n by omega),
      if_neg Bool.false_ne_true, add_sub_cancel_left, Int.toNat_natCast]
  have h3 : mem (base + 4 * n + t) = (A t).rad := by
    rw [add_assoc]
    refine w _ _ (by omega) (by omega) ?_
    unfold word
    rw [if_neg (show ¬ (4 * (n : ℤ) + t) < 2 * n by omega), if_neg (show ¬ (4 * (n : ℤ) + t) < 4 * n by omega),
      add_sub_cancel_left, Int.toNat_natCast]
  rw [load_rball_def]
  simp only [inArr, readOr0, Option.elim_some, h1, h2, h3]

private theorem load_complex {mem : Memory} {base : ℤ} {n : ℕ} {A : ℕ → ComplexBall}
    (h : HoldsBlock mem true base n A) {t : ℕ} (ht : t < n) : load_cball mem (inArr base n) t = A t := by
  have w : ∀ (d : ℤ) v, 0 ≤ d → d < 5 * n → word true n A d = v → mem (base + d) = v :=
    fun d v a b c => (h d a b).trans c
  have q0 : (2 * (t : ℤ)) / 2 = t := by omega
  have q1 : (2 * (t : ℤ) + 1) / 2 = t := by omega
  have h1 : mem (base + 2 * t) = (A t).hi := w _ _ (by omega) (by omega) (by
    unfold word
    rw [if_pos (show (2 * (t : ℤ)) < 2 * n by omega), if_pos rfl, if_pos (show (2 * (t : ℤ)) % 2 = 0 by omega), q0,
      Int.toNat_natCast])
  have h2 : mem (base + (2 * t + 1)) = (A t).ihi := w _ _ (by omega) (by omega) (by
    unfold word
    rw [if_pos (show (2 * (t : ℤ) + 1) < 2 * n by omega), if_pos rfl,
      if_neg (show ¬ (2 * (t : ℤ) + 1) % 2 = 0 by omega), q1, Int.toNat_natCast])
  have h3 : mem (base + 2 * n + 2 * t) = (A t).lo := by
    rw [add_assoc]
    refine w _ _ (by omega) (by omega) ?_
    unfold word
    rw [if_neg (show ¬ (2 * (n : ℤ) + 2 * t) < 2 * n by omega),
      if_pos (show (2 * (n : ℤ) + 2 * t) < 4 * n by omega), if_pos rfl, add_sub_cancel_left,
      if_pos (show (2 * (t : ℤ)) % 2 = 0 by omega), q0, Int.toNat_natCast]
  have h4 : mem (base + 2 * n + (2 * t + 1)) = (A t).ilo := by
    rw [add_assoc]
    refine w _ _ (by omega) (by omega) ?_
    unfold word
    rw [if_neg (show ¬ (2 * (n : ℤ) + (2 * t + 1)) < 2 * n by omega),
      if_pos (show (2 * (n : ℤ) + (2 * t + 1)) < 4 * n by omega), if_pos rfl, add_sub_cancel_left,
      if_neg (show ¬ (2 * (t : ℤ) + 1) % 2 = 0 by omega), q1, Int.toNat_natCast]
  have h5 : mem (base + 4 * n + t) = (A t).rad := by
    rw [add_assoc]
    refine w _ _ (by omega) (by omega) ?_
    unfold word
    rw [if_neg (show ¬ (4 * (n : ℤ) + t) < 2 * n by omega), if_neg (show ¬ (4 * (n : ℤ) + t) < 4 * n by omega),
      add_sub_cancel_left, Int.toNat_natCast]
  rw [load_cball_def]
  simp only [inArr, readOr0, Option.elim_some, h1, h2, h3, h4, h5]

/-- A kernel loads from a block of balls of kind `k` the balls of the matrix. -/
theorem load_block {k : Kind} {mem : Memory} {base : ℤ} {n : ℕ} {A : ℕ → ComplexBall}
    (h : HoldsBlock mem (isC k) base n A) {t : ℕ} (ht : t < n) {a : BallOf k} (e : A t = toC a) :
    load_as_complex (isC k) mem (inArr base n) t = toC a := by
  rw [(load_as_complex.contract _ _ _ _).1]
  cases k with
  | real =>
    simp only [isC, Bool.false_eq_true, if_false]
    have e' : toC (k := .real) a = ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩ := (ball_to_complex_R.contract a).1
    rw [load_real h ht, e, e']
    exact e'
  | complex =>
    simp only [isC, if_true]
    rw [load_complex h ht, e]

/-- A block of balls that enclose numbers is stored in the sense of the kernel contracts. -/
theorem stored_block {k : Kind} {mem : Memory} {base : ℤ} {n : ℕ} {A : ℕ → ComplexBall}
    (h : HoldsBlock mem (isC k) base n A) {t : ℕ} (ht : t < n) {a : BallOf k} (e : A t = toC a) {z : ℂ}
    (enc : a.Encloses z) : Stored (isC k) mem (inArr base n) t z := by
  cases k with
  | real =>
    have l := load_real h ht
    rw [e] at l
    simp only [Stored, isC, Bool.false_eq_true, if_false]
    have e' : toC (k := .real) a = ⟨a.hi, a.lo, float64Zero, float64Zero, a.rad⟩ := (ball_to_complex_R.contract a).1
    rw [l, e']
    exact enc
  | complex =>
    have l := load_complex h ht
    simp only [Stored, isC, if_true]
    rw [l, e]
    exact enc

/-! ### Addresses -/

private theorem addresses_inArr {cx : Bool} {base t a : ℤ} {n : ℕ} (t0 : 0 ≤ t) (tn : t < n)
    (h : a ∈ (inArr base n).addresses cx t) : base ≤ a ∧ a < base + 5 * n := by
  cases cx with
  | true =>
    simp only [BallArray.addresses, inArr, if_true, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left'] at h
    rcases h with h | h | (h | h) | h <;> omega
  | false =>
    simp only [BallArray.addresses, inArr, Bool.false_eq_true, if_false, Set.mem_ofPred_eq, Option.some.injEq,
      exists_eq_left'] at h
    rcases h with h | h | h <;> omega

private theorem apart_outArr (cx : Bool) (base : ℤ) (n : ℕ) : (outArr base n).Apart cx n := by
  cases cx with
  | true =>
    simp only [OutArray.Apart, ApartRange, outArr, if_true]
    omega
  | false =>
    simp only [OutArray.Apart, ApartRange, outArr, Bool.false_eq_true, if_false]
    omega

/-- A block below the output, or above it, does not meet it. -/
private theorem avoids_outside {cx : Bool} {base a : ℤ} {n : ℕ} (h : a < base ∨ base + 5 * n ≤ a) :
    (outArr base n).Avoids cx n a := fun i i0 i_n m => by
  rw [toRead_outArr] at m
  have := addresses_inArr i0 i_n m
  omega

private theorem storeAs_address {cx : Bool} {O : OutArray} {p : ℤ} {b : ComplexBall} {w : ℤ × Float64Val}
    (h : w ∈ storeAs cx O p b) : w.1 ∈ O.toRead.addresses cx p := by
  cases cx with
  | true =>
    simp only [storeAs, if_true, (store_ball_C.contract O p b).1, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [BallArray.addresses, OutArray.toRead, if_true, Set.mem_ofPred_eq, Option.some.injEq, exists_eq_left']
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  | false =>
    simp only [storeAs, Bool.false_eq_true, if_false, (store_ball_R.contract O p _).1, List.mem_cons, List.not_mem_nil,
      or_false] at h
    simp only [BallArray.addresses, OutArray.toRead, Bool.false_eq_true, if_false, Set.mem_ofPred_eq, Option.some.injEq,
      exists_eq_left']
    rcases h with rfl | rfl | rfl <;> simp

private theorem storeAs_fun {cx : Bool} {O : OutArray} {N p : ℤ} {b : ComplexBall} (apart : O.Apart cx N) (p0 : 0 ≤ p)
    (pN : p < N) {w v : ℤ × Float64Val} (hw : w ∈ storeAs cx O p b) (hv : v ∈ storeAs cx O p b) (e : w.1 = v.1) :
    w.2 = v.2 := by
  cases cx with
  | true =>
    simp only [storeAs, if_true, (store_ball_C.contract O p b).1, List.mem_cons, List.not_mem_nil, or_false] at hw hv
    simp only [OutArray.Apart, ApartRange, if_true] at apart
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only at e; omega)
  | false =>
    simp only [storeAs, Bool.false_eq_true, if_false, (store_ball_R.contract O p _).1, List.mem_cons, List.not_mem_nil,
      or_false] at hw hv
    simp only [OutArray.Apart, ApartRange, Bool.false_eq_true, if_false] at apart
    rcases hw with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only at e; omega)

/-- Threads with writes that are fixed beforehand: if at most one ball goes to each place, every ball arrives. -/
private theorem run_stores {ι : Type} {thread : ι → Writes} {cx : Bool} {O : OutArray} {N : ℤ} (apart : O.Apart cx N)
    (items : ι → ℤ → ComplexBall → Prop)
    (writes : ∀ t w, w ∈ thread t ↔ ∃ p b, items t p b ∧ w ∈ storeAs cx O p b)
    (range : ∀ t p b, items t p b → 0 ≤ p ∧ p < N)
    (unique : ∀ t t' p b b', items t p b → items t' p b' → b = b')
    {before after : Memory} (result : after ∈ run (fun t _ => thread t) before) {t : ι} {p : ℤ} {b : ComplexBall}
    (h : items t p b) : ∀ w ∈ storeAs cx O p b, after w.1 = w.2 := by
  intro w hw
  obtain ⟨found, -, h2⟩ := result
  rcases h2 w.1 with ⟨t', m'⟩ | ⟨-, nw⟩
  · obtain ⟨p', b', i', m''⟩ := (writes t' _).1 m'
    obtain ⟨r1, r2⟩ := range t p b h
    obtain ⟨r1', r2'⟩ := range t' p' b' i'
    have a1 : w.1 ∈ O.toRead.addresses cx p' := storeAs_address (w := (w.1, after w.1)) m''
    have a2 : w.1 ∈ O.toRead.addresses cx p := storeAs_address hw
    have ep : p' = p := address_place apart r1' r2' r1 r2 a1 a2
    subst ep
    obtain rfl := unique t t' p' b b' h i'
    exact storeAs_fun apart r1 r2 m'' hw rfl
  · exact absurd ((writes t w).2 ⟨p, b, h, hw⟩) (nw t w.2)

/-- What is loaded from a place where `storeAs` has stored. -/
private theorem load_written {cx : Bool} {O : OutArray} {p : ℤ} {b : ComplexBall} {after : Memory}
    (h : ∀ w ∈ storeAs cx O p b, after w.1 = w.2) :
    load_as_complex cx after O.toRead p = if cx then b else ball_to_complex_R ⟨b.hi, b.lo, b.rad⟩ := by
  rw [(load_as_complex.contract _ _ _ _).1]
  cases cx with
  | true =>
    simp only [if_true]
    exact (store_ball_C.contract O p b).2 after h
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [(store_ball_R.contract O p _).2 after h]

/-! ### `accumulate`, lines 316-318, with `bl.accumulate` -/

/-- The arguments of `accumulate_kernel` for the lists of rows `a` and columns `b`. The target block has `m n` places at
the address 0, the block of `X` follows it. `factor` is the ball of the factor and its kind. -/
noncomputable def accCall (k : Kind) (m n p q : ℕ) (a : Fin p → Fin m) (b : Fin q → Fin n) (factor : ComplexBall × ℤ) :
    AccumulateCall :=
  { cb := isC k, target := outArr 0 (m * n), ld := n,
    rows := some fun i => if h : i < p then ((a ⟨i, h⟩).1 : ℤ) else 0,
    cols := some fun j => if h : j < q then ((b ⟨j, h⟩).1 : ℤ) else 0,
    b := inArr (5 * ((m * n : ℕ) : ℤ)) (p * q), s0 := q, s1 := 1, conj_b := false, mq := p, nq := q,
    f := factor.1, f_kind := factor.2 }

/-- `BallBackend.accumulate`, lines 316-318: `T[a, b] += f X`. The switch `adjoint` of the program is not an argument
here: for `adjoint` take `X := BallBackend.adjoint X`. This is by reading: the kernel then reads the stored block with
rows and columns exchanged and applies `ball_conj` to a complex entry, so it loads the same balls. Nothing is done for
`f = 0` or an empty `X`.
`guard_indices` sets a bit for a list with a repeated place; then the mark is on. Otherwise the factor goes through
`rational_to_ball` (which ends without a result if `f` overflows) and `accumulate_kernel` runs with `(p q + 127) / 128`
blocks. `keepLow` is the switch of `scaled_low_part`. -/
noncomputable def accumulate (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) : Prog (BallMat .complex m n × Bool) :=
  if f = 0 ∨ p * q = 0 then pure (T, false)
  else if Function.Injective a ∧ Function.Injective b then do
    let factor ← arith.balls.accumulate M f 0
    let after ← accumulate_kernel M keepLow (accCall k m n p q a b factor) ((p * q + 127) / 128)
      (twoBlocks true (isC k) (flat T) (flat X) (m * n) (p * q))
    pure ((fun i j => load_cball after (accCall k m n p q a b factor).target.toRead ((i.1 * n + j.1 : ℕ) : ℤ)), false)
  else Prog.any fun out => out.2 = true

/-- The entry `(r, c)` of `scatter a b Z`. -/
theorem scatter_entry {m n p q : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n) (Z : Matrix (Fin p) (Fin q) ℂ)
    (r : Fin m) (c : Fin n) : Cells.scatter a b Z r c = ∑ i, ∑ j, if a i = r ∧ b j = c then Z i j else 0 := by
  simp only [Cells.scatter, Cells.sel, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : a i = r <;> by_cases h2 : b j = c <;> simp [h1, h2]

theorem scatter_inside {m n p q : ℕ} {a : Fin p → Fin m} {b : Fin q → Fin n} (ha : Function.Injective a)
    (hb : Function.Injective b) (Z : Matrix (Fin p) (Fin q) ℂ) (i : Fin p) (j : Fin q) :
    Cells.scatter a b Z (a i) (b j) = Z i j := by
  rw [scatter_entry, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · rw [if_pos ⟨rfl, rfl⟩]
  · exact fun j' _ ne => if_neg fun c => ne (hb c.2)
  · exact fun c => absurd (Finset.mem_univ j) c
  · exact fun i' _ ne => Finset.sum_eq_zero fun j' _ => if_neg fun c => ne (ha c.1)
  · exact fun c => absurd (Finset.mem_univ i) c

theorem scatter_off {m n p q : ℕ} (a : Fin p → Fin m) (b : Fin q → Fin n) (Z : Matrix (Fin p) (Fin q) ℂ) {r : Fin m}
    {c : Fin n} (h : r ∉ Set.range a ∨ c ∉ Set.range b) : Cells.scatter a b Z r c = 0 := by
  rw [scatter_entry]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => if_neg fun e => ?_
  exact h.elim (fun x => x ⟨i, e.1⟩) fun x => x ⟨j, e.2⟩

/-- What a run of the kernel gives, entry by entry. -/
private theorem accumulate_run (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    {a : Fin p → Fin m} {b : Fin q → Fin n} (X : BallMat k p q) (f : ℚ) {factor : ComplexBall × ℤ}
    (hf : factor ∈ arith.balls.accumulate M f 0) {after : Memory}
    (ha : after ∈ accumulate_kernel M keepLow (accCall k m n p q a b factor) ((p * q + 127) / 128)
      (twoBlocks true (isC k) (flat T) (flat X) (m * n) (p * q)))
    (inj_a : Function.Injective a) (inj_b : Function.Injective b) {Z : Matrix (Fin p) (Fin q) ℂ}
    (encX : EnclosesMat X Z) :
    let out : BallMat .complex m n := fun i j =>
      load_cball after (accCall k m n p q a b factor).target.toRead ((i.1 * n + j.1 : ℕ) : ℤ)
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out i j = T i j) ∧
    (∀ i j t, EnclosesC (T (a i) (b j)) t → EnclosesC (out (a i) (b j)) (t + (f : ℂ) * Z i j)) ∧
    (∀ i j t, EnclosesLow (T (a i) (b j)) t → EnclosesLow (out (a i) (b j)) (t + (f : ℂ) * Z i j)) := by
  intro out
  set A := accCall k m n p q a b factor with hA
  set before := twoBlocks true (isC k) (flat T) (flat X) (m * n) (p * q) with hbefore
  have rowA : ∀ (i : Fin p), A.row i = ((a i).1 : ℤ) := fun i => by
    show (if h : (i : ℕ) < p then ((a ⟨i, h⟩).1 : ℤ) else 0) = _
    rw [dif_pos i.2]
  have colA : ∀ (j : Fin q), A.col j = ((b j).1 : ℤ) := fun j => by
    show (if h : (j : ℕ) < q then ((b ⟨j, h⟩).1 : ℤ) else 0) = _
    rw [dif_pos j.2]
  have placeA : ∀ (i : Fin p) (j : Fin q), A.place i j = (((a i).1 * n + (b j).1 : ℕ) : ℤ) := fun i j => by
    rw [AccumulateCall.place, rowA, colA]
    show ((a i).1 : ℤ) * (n : ℤ) + _ = _
    push_cast; ring
  have mn : ∀ (r : Fin m) (c : Fin n), r.1 * n + c.1 < m * n := fun r c => place_lt c.2 r.2
  have target : ∀ (r : Fin m) (c : Fin n), load_cball before A.target.toRead ((r.1 * n + c.1 : ℕ) : ℤ) = T r c := by
    intro r c
    have h := load_complex (twoBlocks_left true (isC k) (flat T) (flat X) (m * n) (p * q)) (mn r c)
    rw [flat_at] at h
    exact h
  have summand : ∀ i < A.mq, ∀ j < A.nq, Stored A.cb before A.b (i * A.s0 + j * A.s1)
      (if h : i < p ∧ j < q then Z ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) := by
    intro i (hi : i < p) j (hj : j < q)
    rw [dif_pos ⟨hi, hj⟩]
    have e : (i : ℤ) * A.s0 + (j : ℤ) * A.s1 = ((i * q + j : ℕ) : ℤ) := by
      show (i : ℤ) * (q : ℤ) + (j : ℤ) * 1 = _
      push_cast; ring
    rw [e]
    exact stored_block (twoBlocks_right true (isC k) (flat T) (flat X) (m * n) (p * q)) (place_lt hj hi)
      (flat_at X ⟨i, hi⟩ ⟨j, hj⟩) (encX ⟨i, hi⟩ ⟨j, hj⟩)
  obtain ⟨fac, -, kind⟩ := arith.balls.accumulate.contract M f 0 hf
  have phi : (⟨(f : ℝ), ((0 : ℚ) : ℝ)⟩ : ℂ) = (f : ℂ) := Complex.ext (by simp) (by simp)
  rw [phi] at fac kind
  have rows_range : ∀ i < A.mq, 0 ≤ A.row i ∧ A.row i < (m : ℤ) := fun i (hi : i < p) => by
    rw [rowA ⟨i, hi⟩]
    have := (a ⟨i, hi⟩).2
    omega
  have cols_range : ∀ j < A.nq, 0 ≤ A.col j ∧ A.col j < A.ld := fun j (hj : j < q) => by
    rw [colA ⟨j, hj⟩]
    have := (b ⟨j, hj⟩).2
    show (0 : ℤ) ≤ _ ∧ _ < (n : ℤ)
    omega
  have rows_diff : ∀ i < A.mq, ∀ i' < A.mq, A.row i = A.row i' → i = i' := fun i (hi : i < p) i' (hi' : i' < p) e => by
    rw [rowA ⟨i, hi⟩, rowA ⟨i', hi'⟩] at e
    exact congrArg Fin.val (inj_a (Fin.ext (by exact_mod_cast e)))
  have cols_diff : ∀ j < A.nq, ∀ j' < A.nq, A.col j = A.col j' → j = j' := fun j (hj : j < q) j' (hj' : j' < q) e => by
    rw [colA ⟨j, hj⟩, colA ⟨j', hj'⟩] at e
    exact congrArg Fin.val (inj_b (Fin.ext (by exact_mod_cast e)))
  have size : (m : ℤ) * A.ld = ((m * n : ℕ) : ℤ) := by
    show (m : ℤ) * (n : ℤ) = _
    push_cast; ring
  have apart : A.target.Apart true ((m : ℤ) * A.ld) := by rw [size]; exact apart_outArr true 0 (m * n)
  have input : ∀ i < A.mq, ∀ j < A.nq, ∀ x ∈ A.b.addresses A.cb (i * A.s0 + j * A.s1),
      A.target.Avoids true ((m : ℤ) * A.ld) x := by
    intro i (hi : i < p) j (hj : j < q) x hx
    have e : (i : ℤ) * A.s0 + (j : ℤ) * A.s1 = ((i * q + j : ℕ) : ℤ) := by
      show (i : ℤ) * (q : ℤ) + (j : ℤ) * 1 = _
      push_cast; ring
    rw [e] at hx
    have := addresses_inArr (base := 5 * ((m * n : ℕ) : ℤ)) (n := p * q) (Int.natCast_nonneg _)
      (by exact_mod_cast place_lt hj hi) hx
    rw [size]
    exact avoids_outside (Or.inr (by omega))
  have grid : A.mq * A.nq ≤ 128 * ((p * q + 127) / 128) := by
    show p * q ≤ _
    omega
  have entry : ∀ (i : Fin p) (j : Fin q),
      A.entry (fun i j => if h : i < p ∧ j < q then Z ⟨i, h.1⟩ ⟨j, h.2⟩ else 0) i j = Z i j := by
    intro i j
    have c : A.conj_b = false := rfl
    simp only [AccumulateCall.entry, c, Bool.and_false, Bool.false_eq_true, if_false]
    rw [dif_pos ⟨i.2, j.2⟩]
  have keep : ∀ (r : Fin m) (c : Fin n), (r ∉ Set.range a ∨ c ∉ Set.range b) →
      (∀ x, (∀ i < A.mq, ∀ j < A.nq, x ∉ A.target.toRead.addresses true (A.place i j)) → after x = before x) →
      out r c = T r c := by
    intro r c off same
    have hsame : ∀ x ∈ A.target.toRead.addresses true ((r.1 * n + c.1 : ℕ) : ℤ), after x = before x := by
      intro x hx
      refine same x fun i (hi : i < p) j (hj : j < q) hx' => ?_
      rw [placeA ⟨i, hi⟩ ⟨j, hj⟩] at hx'
      have eq := address_place (apart_outArr true 0 (m * n)) (Int.natCast_nonneg _) (by exact_mod_cast mn r c)
        (Int.natCast_nonneg _) (by exact_mod_cast mn (a ⟨i, hi⟩) (b ⟨j, hj⟩)) hx hx'
      have eq' : r.1 * n + c.1 = (a ⟨i, hi⟩).1 * n + (b ⟨j, hj⟩).1 := by exact_mod_cast eq
      obtain ⟨e1, e2⟩ := unique_div c.2 (b ⟨j, hj⟩).2 eq'
      exact off.elim (fun o => o ⟨⟨i, hi⟩, Fin.ext e1.symm⟩) fun o => o ⟨⟨j, hj⟩, Fin.ext e2.symm⟩
    have l := load_congr (cplx := true) hsame
    rw [(load_as_complex.contract _ _ _ _).1, (load_as_complex.contract _ _ _ _).1] at l
    simp only [if_true] at l
    exact l.trans (target r c)
  have old : ∀ (i : Fin p) (j : Fin q),
      load_cball before A.target.toRead (A.place i j) = T (a i) (b j) := fun i j => by
    rw [placeA]; exact target _ _
  have new : ∀ (i : Fin p) (j : Fin q),
      load_cball after A.target.toRead (A.place i j) = out (a i) (b j) := fun i j => by rw [placeA]
  refine ⟨fun r c off => ?_, fun i j t ht => ?_, fun i j t ht => ?_⟩
  · have k := accumulate_kernel.contract M keepLow A ha grid (nrows := (m : ℤ)) (T := fun _ _ => 0) summand fac
      (kind A rfl rfl) rows_range cols_range rows_diff cols_diff apart input
    exact keep r c off k.2.2.1
  · have K := accumulate_kernel.contract M keepLow A ha grid (nrows := (m : ℤ)) (T := fun _ _ => t) summand fac
      (kind A rfl rfl) rows_range cols_range rows_diff cols_diff apart input
    have st : Stored true before A.target.toRead (A.place i j) t := by
      simp only [Stored, if_true]; rw [old]; exact ht
    have res := K.2.1 i.1 i.2 j.1 j.2 (by rw [old]; exact enclosesLow_of_encloses ht) (Or.inr st)
    simp only [Stored, if_true] at res
    rw [new, entry] at res
    exact res
  · have K := accumulate_kernel.contract M keepLow A ha grid (nrows := (m : ℤ)) (T := fun _ _ => t) summand fac
      (kind A rfl rfl) rows_range cols_range rows_diff cols_diff apart input
    have res := K.1 i.1 i.2 j.1 j.2 (by rw [old]; exact ht)
    rw [new, entry] at res
    exact res

/-- **`accumulate`.** `T` complex, `X` of either kind, any rational `f` (every finite double is one). If the mark is off and
neither list repeats a place: outside of the block nothing changes, and the result encloses `Y + f · scatter a b Z` for all
exact `Y`, `Z` in the balls that go in. -/
theorem accumulate.contract (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) {out : BallMat .complex m n × Bool}
    (h : out ∈ accumulate M keepLow T a b X f) :
    out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + (f : ℂ) • Cells.scatter a b Z) := by
  intro _ inj_a inj_b
  unfold accumulate at h
  split_ifs at h with zero inj
  · obtain rfl := Prog.mem_pure.1 h
    refine ⟨fun _ _ _ => rfl, fun Y Z hY _ i j => ?_⟩
    have e : (Y + (f : ℂ) • Cells.scatter a b Z) i j = Y i j := by
      rw [Matrix.add_apply, Matrix.smul_apply]
      rcases zero with rfl | pq
      · simp
      · have s : Cells.scatter a b Z i j = 0 := by
          rw [scatter_entry]
          rcases Nat.mul_eq_zero.1 pq with rfl | rfl <;> simp
        rw [s, smul_zero, add_zero]
    rw [e]; exact hY i j
  · simp only [Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨factor, hf, after, ha, rfl⟩ := h
    constructor
    · intro i j off
      -- the balls of `X` play no role here; they enclose something, or the radius is made infinite
      have keepT : ∀ (x : ℤ), (∀ i' < p, ∀ j' < q, x ∉ (accCall k m n p q a b factor).target.toRead.addresses true
          ((accCall k m n p q a b factor).place i' j')) →
          after x = twoBlocks true (isC k) (flat T) (flat X) (m * n) (p * q) x := by
        intro x hx
        rw [accumulate_kernel_def] at ha
        obtain ⟨found, -, h2⟩ := ha
        rcases h2 x with ⟨t, mt⟩ | ⟨e, -⟩
        · exfalso
          unfold accumulate_thread at mt
          dsimp only at mt
          split_ifs at mt with c1 c2
          · simp at mt
          · simp at mt
          · have hq : 0 < (accCall k m n p q a b factor).nq := Nat.pos_of_ne_zero fun z => by
              apply c1; rw [z, Nat.mul_zero]; exact Nat.zero_le _
            have n1 : (t.1.1 * 128 + t.2.1) / (accCall k m n p q a b factor).nq < p :=
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (not_le.1 c1) (Nat.mul_comm _ _))
            have n2 : (t.1.1 * 128 + t.2.1) % (accCall k m n p q a b factor).nq < q := Nat.mod_lt _ hq
            exact hx _ n1 _ n2 (storeAs_address (cx := true) (by simpa [storeAs] using mt))
        · exact e
      have hsame : ∀ x ∈ (accCall k m n p q a b factor).target.toRead.addresses true ((i.1 * n + j.1 : ℕ) : ℤ),
          after x = twoBlocks true (isC k) (flat T) (flat X) (m * n) (p * q) x := by
        intro x hx
        refine keepT x fun i' hi' j' hj' hx' => ?_
        have e : (accCall k m n p q a b factor).place i' j' = (((a ⟨i', hi'⟩).1 * n + (b ⟨j', hj'⟩).1 : ℕ) : ℤ) := by
          show (if h : i' < p then ((a ⟨i', h⟩).1 : ℤ) else 0) * (n : ℤ) +
            (if h : j' < q then ((b ⟨j', h⟩).1 : ℤ) else 0) = _
          rw [dif_pos hi', dif_pos hj']; push_cast; ring
        rw [e] at hx'
        have eq := address_place (apart_outArr true 0 (m * n)) (Int.natCast_nonneg _)
          (by exact_mod_cast place_lt j.2 i.2) (Int.natCast_nonneg _)
          (by exact_mod_cast place_lt (b ⟨j', hj'⟩).2 (a ⟨i', hi'⟩).2) hx hx'
        have eq' : i.1 * n + j.1 = (a ⟨i', hi'⟩).1 * n + (b ⟨j', hj'⟩).1 := by exact_mod_cast eq
        obtain ⟨e1, e2⟩ := unique_div j.2 (b ⟨j', hj'⟩).2 eq'
        exact off.elim (fun o => o ⟨⟨i', hi'⟩, Fin.ext e1.symm⟩) fun o => o ⟨⟨j', hj'⟩, Fin.ext e2.symm⟩
      have l := load_congr (cplx := true) hsame
      rw [(load_as_complex.contract _ _ _ _).1, (load_as_complex.contract _ _ _ _).1] at l
      simp only [if_true] at l
      have t := load_complex (twoBlocks_left true (isC k) (flat T) (flat X) (m * n) (p * q)) (place_lt j.2 i.2)
      rw [flat_at] at t
      exact l.trans t
    · intro Y Z hY hZ i j
      obtain ⟨c1, c2, -⟩ := accumulate_run M keepLow T X f hf ha inj_a inj_b hZ
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i ∈ Set.range a ∧ j ∈ Set.range b
      · obtain ⟨⟨i', rfl⟩, ⟨j', rfl⟩⟩ := hij
        rw [scatter_inside inj_a inj_b]
        exact c2 i' j' _ (hY _ _)
      · rw [scatter_off a b Z (not_and_or.1 hij), mul_zero, add_zero]
        have e := c1 i j (not_and_or.1 hij)
        exact Eq.mpr (congrArg (fun x : ComplexBall => EnclosesC x (Y i j)) e) (hY i j)
  · exact absurd (Prog.mem_any.1 h) (by rename_i hm; simp [hm])

/-- The same in the weaker sense of `accumulate_kernel` (conclusion 1), entry by entry. -/
theorem accumulate.contract_low (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) {out : BallMat .complex m n × Bool}
    (h : out ∈ accumulate M keepLow T a b X f) :
    out.2 = false → Function.Injective a → Function.Injective b → ∀ Z, EnclosesMat X Z →
    ∀ i j t, EnclosesLow (T (a i) (b j)) t → EnclosesLow (out.1 (a i) (b j)) (t + (f : ℂ) * Z i j) := by
  intro mark inj_a inj_b Z hZ i j t ht
  unfold accumulate at h
  split_ifs at h with zero inj
  · obtain rfl := Prog.mem_pure.1 h
    rcases zero with rfl | pq
    · simpa using ht
    · rcases Nat.mul_eq_zero.1 pq with rfl | rfl
      · exact i.elim0
      · exact j.elim0
  · simp only [Prog.mem_bind, Prog.mem_pure] at h
    obtain ⟨factor, hf, after, ha, rfl⟩ := h
    exact (accumulate_run M keepLow T X f hf ha inj_a inj_b hZ).2.2 i j t ht
  · exact absurd ⟨inj_a, inj_b⟩ inj

/-- A result with the mark off exists, if neither list repeats a place and `f` does not overflow. -/
theorem exists_accumulate (M : ArithModel) (keepLow : Bool) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n)
    (a : Fin p → Fin m) (b : Fin q → Fin n) (X : BallMat k p q) (f : ℚ) (inj_a : Function.Injective a)
    (inj_b : Function.Injective b) (fin : (lit M (f : ℝ)).IsFin) :
    ∃ T', (T', false) ∈ accumulate M keepLow T a b X f := by
  unfold accumulate
  split_ifs with zero inj
  · exact ⟨T, rfl⟩
  · have z : (lit M ((0 : ℚ) : ℝ)).IsFin := by
      have e : lit M ((0 : ℚ) : ℝ) = .finite 0 isFloat64_zero := by
        rw [Rat.cast_zero]; exact roundRNVal_eq_self M isFloat64_zero
      rw [e]; trivial
    obtain ⟨factor, hf⟩ := arith.balls.exists_accumulate M f 0 fin z
    obtain ⟨after, ha⟩ := exists_accumulate_kernel M keepLow (accCall k m n p q a b factor) ((p * q + 127) / 128)
      (twoBlocks true (isC k) (flat T) (flat X) (m * n) (p * q))
    exact ⟨_, factor, hf, after, ha, rfl⟩
  · exact absurd ⟨inj_a, inj_b⟩ inj

/-! ### `add_into`, lines 338-344 -/

/-- One entry of `S[i, j] + X`, in the fused kernel of `evaluate`. The operands of an `add` are sorted by their names, so
for two complex balls either one may stand first; with a real `X` the complex ball stands first in `ball_add_CR`. -/
noncomputable def addBall (M : ArithModel) (swap : Bool) (t : ComplexBall) : {k : Kind} → BallOf k → ComplexBall
  | .real, x => ball_add_CR M t x
  | .complex, x => if swap then ball_add_CC M x t else ball_add_CC M t x

/-- `BallBackend.add_into`, lines 338-344: `S[a, b] += X`. `guard_indices` sets a bit for a repeated place. -/
noncomputable def add_into (M : ArithModel) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat k p q) : Prog (BallMat .complex m n × Bool) :=
  if Function.Injective a ∧ Function.Injective b then
    Prog.any fun out => out.2 = false ∧ (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
      ∀ i j, ∃ swap, out.1 (a i) (b j) = addBall M swap (T (a i) (b j)) (X i j)
  else Prog.any fun out => out.2 = true

private theorem addBall_encloses (M : ArithModel) (swap : Bool) {t : ComplexBall} {y : ℂ} (ht : EnclosesC t y) :
    {k : Kind} → {x : BallOf k} → {z : ℂ} → x.Encloses z → EnclosesC (addBall M swap t x) (y + z)
  | .real, x, z, h => by
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h.2])
    exact e ▸ (ball_add_CR.contract M t x).1 y z.re ht h.1
  | .complex, x, z, h => by
    cases swap with
    | true =>
      show EnclosesC (ball_add_CC M x t) (y + z)
      rw [add_comm y z]
      exact (ball_add_CC.contract M x t).1 z y (enclosesLow_of_encloses h) (enclosesLow_of_encloses ht)
    | false =>
      exact (ball_add_CC.contract M t x).1 y z (enclosesLow_of_encloses ht) (enclosesLow_of_encloses h)

theorem add_into.contract (M : ArithModel) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat k p q) {out : BallMat .complex m n × Bool} (h : out ∈ add_into M T a b X) :
    out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + ((1 : ℚ) : ℂ) • Cells.scatter a b Z) := by
  intro _ inj_a inj_b
  unfold add_into at h
  rw [if_pos ⟨inj_a, inj_b⟩] at h
  obtain ⟨-, off, on⟩ := Prog.mem_any.1 h
  refine ⟨off, fun Y Z hY hZ i j => ?_⟩
  rw [Rat.cast_one, one_smul, Matrix.add_apply]
  by_cases hij : i ∈ Set.range a ∧ j ∈ Set.range b
  · obtain ⟨⟨i', rfl⟩, ⟨j', rfl⟩⟩ := hij
    rw [scatter_inside inj_a inj_b]
    obtain ⟨swap, e⟩ := on i' j'
    show EnclosesC _ _
    rw [e]
    exact addBall_encloses M swap (hY _ _) (hZ i' j')
  · rw [scatter_off a b Z (not_and_or.1 hij), add_zero]
    show EnclosesC _ _
    rw [off i j (not_and_or.1 hij)]
    exact hY i j

theorem exists_add_into (M : ArithModel) {k : Kind} {m n p q : ℕ} (T : BallMat .complex m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat k p q) (inj_a : Function.Injective a) (inj_b : Function.Injective b) :
    ∃ T', (T', false) ∈ add_into M T a b X := by
  classical
  unfold add_into
  rw [if_pos ⟨inj_a, inj_b⟩]
  refine ⟨fun r c => if h : (∃ i, a i = r) ∧ ∃ j, b j = c then
    addBall M false (T r c) (X h.1.choose h.2.choose) else T r c, rfl, fun i j off => ?_, fun i j => ⟨false, ?_⟩⟩
  · exact dif_neg fun h => off.elim (fun o => o h.1) fun o => o h.2
  · have h : (∃ i', a i' = a i) ∧ ∃ j', b j' = b j := ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact (dif_pos h).trans (congrArg₂ (fun i' j' => addBall M false (T (a i) (b j)) (X i' j'))
      (inj_a h.1.choose_spec) (inj_b h.2.choose_spec))

/-- The assumptions of `add_into.contract` can hold together. -/
example (M : ArithModel) : ∃ T', (T', false) ∈ add_into M (k := .complex) (m := 1) (n := 1) (p := 1) (q := 1)
      (fun _ _ => BallOf.point (zeroNum .complex)) id id (fun _ _ => BallOf.point (zeroNum .complex)) ∧
    EnclosesMat T' ((0 : Matrix (Fin 1) (Fin 1) ℂ) + ((1 : ℚ) : ℂ) • Cells.scatter id id 0) := by
  obtain ⟨T', hT⟩ := exists_add_into M (k := .complex) (m := 1) (n := 1) (p := 1) (q := 1)
    (fun _ _ => BallOf.point (zeroNum .complex)) id id (fun _ _ => BallOf.point (zeroNum .complex))
    Function.injective_id Function.injective_id
  exact ⟨T', hT, (add_into.contract M _ _ _ _ hT rfl Function.injective_id Function.injective_id).2 0 0
    (fun _ _ => zero_encloses .complex) (fun _ _ => zero_encloses .complex)⟩

/-! ### `add_into` into a real matrix, lines 338-344 (`cells/cell_geometry.py:604`) -/

/-- `BallBackend.add_into` for a real `S` and a real `X`: the branch of the only caller with a real `S`. The two operands
of the `add` may stand in either order. -/
noncomputable def add_into_real (M : ArithModel) {m n p q : ℕ} (T : BallMat .real m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat .real p q) : Prog (BallMat .real m n × Bool) :=
  if Function.Injective a ∧ Function.Injective b then
    Prog.any fun out => out.2 = false ∧ (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
      ∀ i j, ∃ swap : Bool, out.1 (a i) (b j) =
        if swap then ball_add_RR M (X i j) (T (a i) (b j)) else ball_add_RR M (T (a i) (b j)) (X i j)
  else Prog.any fun out => out.2 = true

private theorem addReal_encloses (M : ArithModel) (swap : Bool) {t x : RealBall} {y z : ℂ}
    (ht : BallOf.Encloses (k := .real) t y) (hx : BallOf.Encloses (k := .real) x z) :
    BallOf.Encloses (k := .real) (if swap then ball_add_RR M x t else ball_add_RR M t x) (y + z) := by
  refine ⟨?_, by rw [Complex.add_im, ht.2, hx.2, add_zero]⟩
  rw [Complex.add_re]
  cases swap with
  | true =>
    show Encloses (ball_add_RR M x t) (y.re + z.re)
    rw [add_comm]
    exact (ball_add_RR.contract M x t).1 z.re y.re hx.1 ht.1
  | false => exact (ball_add_RR.contract M t x).1 y.re z.re ht.1 hx.1

theorem add_into_real.contract (M : ArithModel) {m n p q : ℕ} (T : BallMat .real m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat .real p q) {out : BallMat .real m n × Bool} (h : out ∈ add_into_real M T a b X) :
    out.2 = false → Function.Injective a → Function.Injective b →
    (∀ i j, (i ∉ Set.range a ∨ j ∉ Set.range b) → out.1 i j = T i j) ∧
    ∀ Y Z, EnclosesMat T Y → EnclosesMat X Z → EnclosesMat out.1 (Y + Cells.scatter a b Z) := by
  intro _ inj_a inj_b
  unfold add_into_real at h
  rw [if_pos ⟨inj_a, inj_b⟩] at h
  obtain ⟨-, off, on⟩ := Prog.mem_any.1 h
  refine ⟨off, fun Y Z hY hZ i j => ?_⟩
  rw [Matrix.add_apply]
  by_cases hij : i ∈ Set.range a ∧ j ∈ Set.range b
  · obtain ⟨⟨i', rfl⟩, ⟨j', rfl⟩⟩ := hij
    rw [scatter_inside inj_a inj_b]
    obtain ⟨swap, e⟩ := on i' j'
    rw [e]
    exact addReal_encloses M swap (hY _ _) (hZ i' j')
  · rw [scatter_off a b Z (not_and_or.1 hij), add_zero, off i j (not_and_or.1 hij)]
    exact hY i j

theorem exists_add_into_real (M : ArithModel) {m n p q : ℕ} (T : BallMat .real m n) (a : Fin p → Fin m)
    (b : Fin q → Fin n) (X : BallMat .real p q) (inj_a : Function.Injective a) (inj_b : Function.Injective b) :
    ∃ T', (T', false) ∈ add_into_real M T a b X := by
  classical
  unfold add_into_real
  rw [if_pos ⟨inj_a, inj_b⟩]
  refine ⟨fun r c => if h : (∃ i, a i = r) ∧ ∃ j, b j = c then
    ball_add_RR M (T r c) (X h.1.choose h.2.choose) else T r c, rfl, fun i j off => ?_, fun i j => ⟨false, ?_⟩⟩
  · exact dif_neg fun h => off.elim (fun o => o h.1) fun o => o h.2
  · have h : (∃ i', a i' = a i) ∧ ∃ j', b j' = b j := ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact (dif_pos h).trans (congrArg₂ (fun i' j' => ball_add_RR M (T (a i) (b j)) (X i' j'))
      (inj_a h.1.choose_spec) (inj_b h.2.choose_spec))

/-- The assumptions of `add_into_real.contract` can hold together. -/
example (M : ArithModel) : ∃ T', (T', false) ∈ add_into_real M (m := 1) (n := 1) (p := 1) (q := 1)
      (fun _ _ => BallOf.point (zeroNum .real)) id id (fun _ _ => BallOf.point (zeroNum .real)) ∧
    EnclosesMat (k := .real) T' ((0 : Matrix (Fin 1) (Fin 1) ℂ) + Cells.scatter id id 0) := by
  obtain ⟨T', hT⟩ := exists_add_into_real M (m := 1) (n := 1) (p := 1) (q := 1)
    (fun _ _ => BallOf.point (zeroNum .real)) id id (fun _ _ => BallOf.point (zeroNum .real))
    Function.injective_id Function.injective_id
  exact ⟨T', hT, (add_into_real.contract M _ _ _ _ hT rfl Function.injective_id Function.injective_id).2 0 0
    (fun _ _ => zero_encloses .real) (fun _ _ => zero_encloses .real)⟩

/-! ### `scale`, lines 220-226, with `Ball.__mul__` -/

/-- `-X`, one entry. -/
noncomputable def negB : {k : Kind} → BallOf k → BallOf k
  | .real, a => ball_neg_R a
  | .complex, a => ball_neg_C a

theorem negB_encloses : {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → (negB a).Encloses (-z)
  | .real, a, z, h => ⟨(ball_neg_R.contract a).2 z.re h.1, by simp [h.2]⟩
  | .complex, a, z, h => (ball_neg_C.contract a).2 z h

/-- `ball_times_i`, one entry. -/
noncomputable def timesI : {k : Kind} → BallOf k → ComplexBall
  | .real, a => ball_times_i_R a
  | .complex, a => ball_times_i_C a

theorem timesI_encloses : {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → EnclosesC (timesI a) (Complex.I * z)
  | .real, a, z, h => by
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h.2])
    exact e ▸ (ball_times_i_R.contract a).2 z.re h.1
  | .complex, a, z, h => (ball_times_i_C.contract a).2 z h

/-- One entry times a real constant; the two operands of the `mul` may stand in either order. -/
noncomputable def mulReal (M : ArithModel) (swap : Bool) : {k : Kind} → BallOf k → RealBall → BallOf k
  | .real, a, c => if swap then ball_mul_RR M c a else ball_mul_RR M a c
  | .complex, a, c => ball_mul_CR M a c

theorem mulReal_encloses (M : ArithModel) (swap : Bool) {c : RealBall} {x : ℝ} (hc : Encloses c x) :
    {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → (mulReal M swap a c).Encloses ((x : ℂ) * z)
  | .real, a, z, h => by
    refine ⟨?_, by simp [h.2]⟩
    have e : ((x : ℂ) * z).re = x * z.re := by simp
    rw [e]
    cases swap with
    | true => exact (ball_mul_RR.contract M c a).1 x z.re hc h.1
    | false =>
      show Encloses (ball_mul_RR M a c) (x * z.re)
      rw [mul_comm]
      exact (ball_mul_RR.contract M a c).1 z.re x h.1 hc
  | .complex, a, z, h => by
    show EnclosesC (ball_mul_CR M a c) ((x : ℂ) * z)
    rw [mul_comm]
    exact (ball_mul_CR.contract M a c).1 z x h hc

/-- `BallBackend.scale`, lines 220-226, for a real factor. `0`: exact zeros, the kind of `X`. `1` and `-1` (`literal`):
the matrix and its negative, nothing is rounded. Otherwise the ball of `rational_to_ball` times every entry. The kind is
that of `X`. -/
noncomputable def scale (M : ArithModel) {k : Kind} {m n : ℕ} (f : ℚ) (A : BallMat k m n) : Prog (BallMat k m n) :=
  if f = 0 then pure fun _ _ => BallOf.point (zeroNum k)
  else if f = 1 then pure A
  else if f = -1 then pure fun i j => negB (A i j)
  else do
    let c ← arith.balls.rational_to_ball M f
    Prog.any fun out => ∀ i j, ∃ swap, out i j = mulReal M swap (A i j) c

theorem scale.contract (M : ArithModel) {k : Kind} {m n : ℕ} (f : ℚ) (A : BallMat k m n) {out : BallMat k m n}
    (h : out ∈ scale M f A) : ∀ X, EnclosesMat A X → EnclosesMat out ((f : ℂ) • X) := by
  intro X hX i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold scale at h
  split_ifs at h with h0 h1 h2
  · obtain rfl := Prog.mem_pure.1 h
    subst h0
    rw [Rat.cast_zero, zero_mul]
    exact zero_encloses k
  · obtain rfl := Prog.mem_pure.1 h
    subst h1
    rw [Rat.cast_one, one_mul]
    exact hX i j
  · obtain rfl := Prog.mem_pure.1 h
    subst h2
    rw [Rat.cast_neg, Rat.cast_one, neg_one_mul]
    exact negB_encloses (hX i j)
  · simp only [Prog.mem_bind, Prog.mem_any] at h
    obtain ⟨c, hc, hout⟩ := h
    obtain ⟨swap, e⟩ := hout i j
    rw [e]
    have enc := (arith.balls.rational_to_ball.contract M f hc).2.2.2.2.2.2.1
    have cast : ((f : ℝ) : ℂ) = (f : ℂ) := by norm_cast
    exact cast ▸ mulReal_encloses M swap enc (hX i j)

theorem exists_scale (M : ArithModel) {k : Kind} {m n : ℕ} (f : ℚ) (A : BallMat k m n)
    (fin : (lit M (f : ℝ)).IsFin) : ∃ out, out ∈ scale M f A := by
  unfold scale
  split_ifs
  · exact Prog.exists_pure _
  · exact Prog.exists_pure _
  · exact Prog.exists_pure _
  · obtain ⟨c, hc⟩ := arith.balls.exists_rational_to_ball M f fin
    exact ⟨fun i j => mulReal M false (A i j) c, c, hc, fun _ _ => ⟨false, rfl⟩⟩

/-- One entry times a complex constant. -/
noncomputable def mulConst (M : ArithModel) (swap : Bool) (c : ComplexBall) : {k : Kind} → BallOf k → ComplexBall
  | .real, a => ball_mul_CR M c a
  | .complex, a => if swap then ball_mul_CC M c a else ball_mul_CC M a c

private theorem mulConst_encloses (M : ArithModel) (swap : Bool) {c : ComplexBall} {x : ℂ} (hc : EnclosesC c x) :
    {k : Kind} → {a : BallOf k} → {z : ℂ} → a.Encloses z → EnclosesC (mulConst M swap c a) (x * z)
  | .real, a, z, h => by
    have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h.2])
    exact e ▸ (ball_mul_CR.contract M c a).1 x z.re hc h.1
  | .complex, a, z, h => by
    cases swap with
    | true => exact (ball_mul_CC.contract M c a).1 x z hc h
    | false =>
      show EnclosesC (ball_mul_CC M a c) (x * z)
      rw [mul_comm]
      exact (ball_mul_CC.contract M a c).1 z x h hc

/-- `BallBackend.scale` for the factor `re + i im`; the result is taken as complex (for the factor 0 and a real `X`
the program returns real zeros). `re = 0` (`Ball.__mul__`): the matrix
times `im`, then `ball_times_i`. `im = 0`: `scale`, then the ball as a complex one. Otherwise the constant of
`FusedKernel.__init__` times every entry. -/
noncomputable def scaleC (M : ArithModel) {k : Kind} {m n : ℕ} (re im : ℚ) (A : BallMat k m n) :
    Prog (BallMat .complex m n) :=
  if re = 0 ∧ im = 0 then pure fun _ _ => BallOf.point (zeroNum .complex)
  else if re = 0 then do
    let Y ← scale M im A
    pure fun i j => timesI (Y i j)
  else if im = 0 then do
    let Y ← scale M re A
    pure fun i j => toC (Y i j)
  else do
    let c ← arith.balls.FusedKernel.__init__ M re im
    Prog.any fun out => ∀ i j, ∃ swap, out i j = mulConst M swap c (A i j)

theorem scaleC.contract (M : ArithModel) {k : Kind} {m n : ℕ} (re im : ℚ) (A : BallMat k m n)
    {out : BallMat .complex m n} (h : out ∈ scaleC M re im A) :
    ∀ X, EnclosesMat A X → EnclosesMat out ((⟨(re : ℝ), (im : ℝ)⟩ : ℂ) • X) := by
  intro X hX i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold scaleC at h
  split_ifs at h with h0 h1 h2
  · obtain rfl := Prog.mem_pure.1 h
    have e : (⟨(re : ℝ), (im : ℝ)⟩ : ℂ) = 0 := Complex.ext (by simp [h0.1]) (by simp [h0.2])
    rw [e, zero_mul]
    exact zero_encloses .complex
  · simp only [Prog.mem_bind] at h
    obtain ⟨Y, hY, rfl⟩ := h
    have e : (⟨(re : ℝ), (im : ℝ)⟩ : ℂ) = Complex.I * (im : ℂ) :=
      Complex.ext (by simp [h1]) (by simp)
    have s := scale.contract M im A hY X hX i j
    rw [Matrix.smul_apply, smul_eq_mul] at s
    rw [e, mul_assoc]
    exact timesI_encloses s
  · simp only [Prog.mem_bind] at h
    obtain ⟨Y, hY, rfl⟩ := h
    have e : (⟨(re : ℝ), (im : ℝ)⟩ : ℂ) = (re : ℂ) := Complex.ext (by simp) (by simp [h2])
    have s := scale.contract M re A hY X hX i j
    rw [Matrix.smul_apply, smul_eq_mul] at s
    rw [e]
    exact toC_encloses s
  · simp only [Prog.mem_bind, Prog.mem_any] at h
    obtain ⟨c, hc, hout⟩ := h
    obtain ⟨swap, e⟩ := hout i j
    show EnclosesC _ _
    rw [e]
    exact mulConst_encloses M swap (arith.balls.FusedKernel.__init__.contract M re im hc).1 (hX i j)

theorem exists_scaleC (M : ArithModel) {k : Kind} {m n : ℕ} (re im : ℚ) (A : BallMat k m n)
    (f1 : (lit M (re : ℝ)).IsFin) (f2 : (lit M (im : ℝ)).IsFin) : ∃ out, out ∈ scaleC M re im A := by
  unfold scaleC
  split_ifs
  · exact Prog.exists_pure _
  · exact Prog.exists_bind (exists_scale M im A f2) fun _ _ => Prog.exists_pure _
  · exact Prog.exists_bind (exists_scale M re A f1) fun _ _ => Prog.exists_pure _
  · obtain ⟨c, hc⟩ := arith.balls.exists_init M re im f1 f2
    exact ⟨fun i j => mulConst M false c (A i j), c, hc, fun _ _ => ⟨false, rfl⟩⟩

/-! ### `bl.short_product`, lines 1071-1096 of `arith/balls.py` -/

/-- The test of `_check_normalised` passes for the pair `(h, l)`. -/
def Normal52 (h l : Float64Val) : Prop := l.IsFin ∧ (l.val = 0 ∨ (h.IsFin ∧ |l.val| * 2 ^ 52 ≤ |h.val|))

/-- All entries pass the test of `_check_normalised`. -/
def Normalised {k : Kind} {m n : ℕ} (A : BallMat k m n) : Prop :=
  ∀ i j, Normal52 (toC (A i j)).hi (toC (A i j)).lo ∧ Normal52 (toC (A i j)).ihi (toC (A i j)).ilo

/-- The direct way for an `m × k` by `k × n` product: `_direct_product`, lines 1030-1052. The blocks of memory: the left
factor as it is stored (`m k` balls), then the right one (`k n`), then the result. -/
noncomputable def directCall (M : ArithModel) (k₁ k₂ : Kind) (m k n : ℕ) (a_rs a_ks : ℤ) (conj : Bool) : ShortCall :=
  { ca := isC k₁, cb := isC k₂, a := inArr 0 (m * k), a_rs := a_rs, a_ks := a_ks, conj_a := conj,
    b := inArr (5 * ((m * k : ℕ) : ℤ)) (k * n), b_ks := n, b_cs := 1, nrow := m, ncol := n, klen := k,
    c_rel := arith.balls._short_constant M (if isC k₁ && isC k₂ then 2 * k else k),
    out := outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n) }

/-- The same arguments for `tile_product`. -/
def tileCall (k₁ k₂ : Kind) (m k n : ℕ) (a_rs a_ks : ℤ) (conj : Bool) : TileCall :=
  { ca := isC k₁, cb := isC k₂, a := inArr 0 (m * k), a_zs := 0, a_rs := a_rs, a_ks := a_ks, conj_a := conj,
    b := inArr (5 * ((m * k : ℕ) : ℤ)) (k * n), b_zs := 0, b_ks := n, b_cs := 1, nrow := m, ncol := n, depth := k,
    out := outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n) }

/-- The grid of `gx × gy` blocks of `tile_product`. -/
noncomputable def launch (M : ArithModel) (T : TileCall) (f : Form) (gx gy : ℕ) (before : Memory) : Prog Memory := do
  let writes ← Prog.each fun t : Fin gx × Fin gy => tile_product M T f t.1 t.2 0 before
  run (fun t _ => writes t) before

/-- The two-pass way: `short_product_two_pass` or `short_product_staged`, by the number of tiles and the number of
terms. It returns -1 if a side of a grid is above 65535. -/
noncomputable def twoPass (M : ArithModel) (T : TileCall) (before : Memory) : Prog Memory := do
  Prog.require ((T.ncol + 63) / 64 ≤ 65535 ∧ (T.ncol + 31) / 32 ≤ 65535)
  if 200 ≤ (T.nrow + 15) / 16 * ((T.ncol + 63) / 64) ∨ T.depth < 64 then
    launch M T whole_form ((T.nrow + 15) / 16) ((T.ncol + 63) / 64) before
  else launch M T split_form ((T.nrow + 1) / 2) ((T.ncol + 31) / 32) before

/-- The kernels of `short_product`: the direct way for more than 2000000 columns, which ends without a result for sizes
that are too large for it; else the two-pass way. -/
noncomputable def shortKernels (M : ArithModel) (k₁ k₂ : Kind) (m k n : ℕ) (a_rs a_ks : ℤ) (conj : Bool)
    (before : Memory) : Prog Memory :=
  if 2000000 < n then do
    Prog.require (k < 2048 ∧ m < 262144)
    short_product_direct M (directCall M k₁ k₂ m k n a_rs a_ks conj) ((n + 127) / 128) ((m + 3) / 4) before
  else twoPass M (tileCall k₁ k₂ m k n a_rs a_ks conj) before

/-- `bl.short_product`: the left factor is the `m × k` matrix whose entry `(i, s)` is stored in `a` at the place
`i a_rs + s a_ks`, conjugated if `conj`; the right factor is stored row-major in `b`. The sizes must pass the test
`k < 2^20`; for more than 2000000 columns the direct way is taken. The mark is off if `normal` holds (the test of
`_check_normalised`); nothing is said otherwise. -/
noncomputable def short_product (M : ArithModel) (k₁ k₂ : Kind) (m k n : ℕ) (a b : ℕ → ComplexBall) (a_rs a_ks : ℤ)
    (conj : Bool) (normal : Prop) : Prog (BallMat (Kind.join k₁ k₂) m n × Bool) := do
  Prog.require (k < 2 ^ 20)
  let before := twoBlocks (isC k₁) (isC k₂) a b (m * k) (k * n)
  let after ← shortKernels M k₁ k₂ m k n a_rs a_ks conj before
  let mark ← Prog.any fun fault : Bool => normal → fault = false
  pure ((fun i j => ofC (Kind.join k₁ k₂) (load_as_complex (isC (Kind.join k₁ k₂)) after
    (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead ((i.1 * n + j.1 : ℕ) : ℤ))), mark)

/-- What holds for the entry `(i, j)` in the memory after the kernels: `x` is the ball that was stored. -/
private structure Stores (k₁ k₂ : Kind) (m k n : ℕ) (after : Memory) (i j : ℕ) (x : ComplexBall) : Prop where
  loaded : load_as_complex (isC (Kind.join k₁ k₂)) after
    (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead ((i * n + j : ℕ) : ℤ) =
    if isC (Kind.join k₁ k₂) then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩

/-- A run of a grid of `tile_product`. -/
private theorem launch_stores (M : ArithModel) {k₁ k₂ : Kind} {m k n : ℕ} {a_rs a_ks : ℤ} {conj : Bool} {f : Form}
    (form : f = whole_form ∨ f = split_form) {gx gy : ℕ} (gridx : ∀ i < m, i / f.rows < gx)
    (gridy : ∀ j < n, j / f.cols < gy) (depth : k < 2 ^ 20) {before after : Memory} {X Y : ℕ → ℕ → ℂ}
    (factors : (tileCall k₁ k₂ m k n a_rs a_ks conj).Factors 1 before (fun _ => X) fun _ => Y)
    (result : after ∈ launch M (tileCall k₁ k₂ m k n a_rs a_ks conj) f gx gy before) {i j : ℕ} (im : i < m)
    (jn : j < n) : ∃ x, (tileCall k₁ k₂ m k n a_rs a_ks conj).EntryResult before (fun _ => X) (fun _ => Y) 0 i j x ∧
      Stores k₁ k₂ m k n after i j x := by
  set T := tileCall k₁ k₂ m k n a_rs a_ks conj with hT
  unfold launch at result
  simp only [Prog.mem_bind, Prog.mem_each] at result
  obtain ⟨writes, hw, hr⟩ := result
  have tc := fun t : Fin gx × Fin gy => (tile_product.contract M T form (z := 0) (count := 1) Nat.one_pos depth
    factors (hw t)).1
  choose ball hwr hres _ using tc
  have apart : T.out.Apart T.cx ((m * n : ℕ) : ℤ) := apart_outArr _ _ _
  have owns : T.Owns f (i / f.rows) (j / f.cols) i j := ⟨im, jn, rfl, rfl⟩
  set t₀ : Fin gx × Fin gy := (⟨i / f.rows, gridx i im⟩, ⟨j / f.cols, gridy j jn⟩) with ht₀
  refine ⟨ball t₀ i j, hres t₀ i j owns, ⟨?_⟩⟩
  have written : ∀ w ∈ storeAs T.cx T.out (T.place 0 i j) (ball t₀ i j), after w.1 = w.2 := by
    refine run_stores apart (fun (t : Fin gx × Fin gy) p b => ∃ i j, T.Owns f t.1 t.2 i j ∧ p = T.place 0 i j ∧
      b = ball t i j) (fun t w => ?_) (fun t p b h => ?_) (fun t t' p b b' h h' => ?_) hr (t := t₀)
      ⟨i, j, owns, rfl, rfl⟩
    · rw [hwr t w]
      constructor
      · rintro ⟨i, j, o, mw⟩
        exact ⟨_, _, ⟨i, j, o, rfl, rfl⟩, mw⟩
      · rintro ⟨p, b, ⟨i, j, o, rfl, rfl⟩, mw⟩
        exact ⟨i, j, o, mw⟩
    · obtain ⟨i', j', o, rfl, -⟩ := h
      have r := T.place_range (count := 1) (z := 0) Nat.one_pos o.1 o.2.1
      rw [Nat.one_mul] at r
      exact r
    · obtain ⟨i1, j1, o1, rfl, rfl⟩ := h
      obtain ⟨i2, j2, o2, e, rfl⟩ := h'
      obtain ⟨-, rfl, rfl⟩ := T.place_inj o1.1 o1.2.1 o2.1 o2.2.1 e
      have : t = t' := Prod.ext (Fin.ext (o1.2.2.1.symm.trans o2.2.2.1)) (Fin.ext (o1.2.2.2.symm.trans o2.2.2.2))
      rw [this]
  have l := load_written written
  have p : T.place 0 i j = ((i * n + j : ℕ) : ℤ) := by
    show (((0 * m + i) * n + j : ℕ) : ℤ) = _
    rw [Nat.zero_mul, Nat.zero_add]
  have c : T.cx = isC (Kind.join k₁ k₂) := isC_join k₁ k₂
  rw [p, c] at l
  exact l

/-- **`short_product`.** `A` is `m × k` and `B` is `k × n`, of any two kinds; the left factor of the product is `A`, or `A`
conjugated entry by entry (`conj`). `α i s` is the place of the block where the kernel reads entry `(i, s)`. 1. The result
encloses the product for all exact matrices in the balls that go in. 2. A finite radius of entry `(i, j)` implies finite
high words and radii of row `i` of the left factor, and, for at most 2000000 columns, of column `j` of the right one. -/
theorem short_product.contract (M : ArithModel) {k₁ k₂ : Kind} {m k n : ℕ} (A : BallMat k₁ m k) (B : BallMat k₂ k n)
    (a : ℕ → ComplexBall) (a_rs a_ks : ℤ) (conj : Bool) (normal : Prop) (α : Fin m → Fin k → ℕ)
    (αlt : ∀ i s, α i s < m * k) (αeq : ∀ (i : Fin m) (s : Fin k), (α i s : ℤ) = i.1 * a_rs + s.1 * a_ks)
    (αval : ∀ i s, a (α i s) = toC (A i s)) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ short_product M k₁ k₂ m k n a (flat B) a_rs a_ks conj normal) :
    ∀ X Y, EnclosesMat A X → EnclosesMat B Y →
      EnclosesMat out.1 ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) ∧
      ∀ i j, (out.1 i j).rad.IsFin → (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (n ≤ 2000000 → ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin) := by
  unfold short_product at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_any, Prog.mem_pure] at h
  obtain ⟨-, depth, after, hafter, mark, -, rfl⟩ := h
  set before := twoBlocks (isC k₁) (isC k₂) a (flat B) (m * k) (k * n) with hbefore
  have left := twoBlocks_left (isC k₁) (isC k₂) a (flat B) (m * k) (k * n)
  have right := twoBlocks_right (isC k₁) (isC k₂) a (flat B) (m * k) (k * n)
  rw [← hbefore] at left right
  have la : ∀ (i : Fin m) (s : Fin k), load_as_complex (isC k₁) before (inArr 0 (m * k))
      (0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks) = toC (A i s) := fun i s => by
    rw [zero_add, ← αeq]
    exact load_block left (αlt i s) (αval i s)
  have lb : ∀ (s : Fin k) (j : Fin n), load_as_complex (isC k₂) before (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n))
      ((s.1 * n + j.1 : ℕ) : ℤ) = toC (B s j) := fun s j =>
    load_block right (place_lt j.2 s.2) (flat_at B s j)
  have eb : ∀ (s j : ℕ), (0 : ℤ) + (s : ℤ) * (n : ℤ) + (j : ℤ) * 1 = ((s * n + j : ℕ) : ℤ) := fun s j => by
    push_cast; ring
  -- the addresses of the inputs are below the output
  have aa : ∀ (i : Fin m) (s : Fin k), ∀ x ∈ (inArr 0 (m * k)).addresses (isC k₁)
      (0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks),
      (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).Avoids (isC k₁ || isC k₂)
        ((m * n : ℕ) : ℤ) x := fun i s x hx => by
    rw [zero_add, ← αeq] at hx
    have := addresses_inArr (base := 0) (n := m * k) (Int.natCast_nonneg _) (by exact_mod_cast αlt i s) hx
    exact avoids_outside (Or.inl (by omega))
  have ab : ∀ (s : Fin k) (j : Fin n), ∀ x ∈ (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n)).addresses (isC k₂)
      ((s.1 * n + j.1 : ℕ) : ℤ),
      (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).Avoids (isC k₁ || isC k₂)
        ((m * n : ℕ) : ℤ) x := fun s j x hx => by
    have := addresses_inArr (base := 5 * ((m * k : ℕ) : ℤ)) (n := k * n) (Int.natCast_nonneg _)
      (by exact_mod_cast place_lt j.2 s.2) hx
    exact avoids_outside (Or.inl (by omega))
  -- what the kernels give for one entry, for any exact factors
  have main : ∀ X Y, EnclosesMat A X → EnclosesMat B Y → ∀ (i : Fin m) (j : Fin n),
      ∃ x : ComplexBall, load_as_complex (isC (Kind.join k₁ k₂)) after
          (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead ((i.1 * n + j.1 : ℕ) : ℤ) =
          (if isC (Kind.join k₁ k₂) then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) ∧
        EnclosesC x (((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j) ∧
        (x.rad.IsFin → (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
          (n ≤ 2000000 → ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin)) := by
    intro X Y hX hY i j
    set X' : ℕ → ℕ → ℂ := fun i s => if h : i < m ∧ s < k then X ⟨i, h.1⟩ ⟨s, h.2⟩ else 0 with hX'
    set Y' : ℕ → ℕ → ℂ := fun s j => if h : s < k ∧ j < n then Y ⟨s, h.1⟩ ⟨j, h.2⟩ else 0 with hY'
    have eX : ∀ (i : Fin m) (s : Fin k), X' i s = X i s := fun i s => by
      simp only [hX', dif_pos (show (i.1 < m ∧ s.1 < k) from ⟨i.2, s.2⟩), Fin.eta]
    have eY : ∀ (s : Fin k) (j : Fin n), Y' s j = Y s j := fun s j => by
      simp only [hY', dif_pos (show (s.1 < k ∧ j.1 < n) from ⟨s.2, j.2⟩), Fin.eta]
    have sa : ∀ (i : Fin m) (s : Fin k),
        Stored (isC k₁) before (inArr 0 (m * k)) (0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks) (X i s) := fun i s => by
      rw [zero_add, ← αeq]
      exact stored_block left (αlt i s) (αval i s) (hX i s)
    have sb : ∀ (s : Fin k) (j : Fin n),
        Stored (isC k₂) before (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n)) ((s.1 * n + j.1 : ℕ) : ℤ) (Y s j) :=
      fun s j => stored_block right (place_lt j.2 s.2) (flat_at B s j) (hY s j)
    have sum : (∑ s ∈ Finset.range k, (if isC k₁ && conj then starRingEnd ℂ (X' i s) else X' i s) * Y' s j) =
        ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range
        (fun s => (if isC k₁ && conj then starRingEnd ℂ (X' i s) else X' i s) * Y' s j)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [eX, eY, Matrix.of_apply]
      congr 1
      cases conj with
      | false => simp
      | true =>
        cases k₁ with
        | complex => simp [isC]
        | real =>
          have z : (X i s).im = 0 := (hX i s).im_eq_zero rfl
          have e : star (X i s) = X i s := Complex.ext (by simp) (by simp [z])
          simp [isC, e]
    unfold shortKernels at hafter
    by_cases big : 2000000 < n
    · rw [if_pos big] at hafter
      simp only [Prog.mem_bind, Prog.mem_require] at hafter
      obtain ⟨-, ⟨k2048, -⟩, hd⟩ := hafter
      set S := directCall M k₁ k₂ m k n a_rs a_ks conj with hS
      have fits : S.ConstantFits := by
        have le : (if isC k₁ && isC k₂ then 2 * k else k) ≤ 4095 := by split_ifs <;> omega
        have c := arith.balls._short_constant.contract M le
        refine ⟨show k ≤ 2047 by omega, c.2.2.1, fun _ => ?_⟩
        exact c.2.2.2
      have holds : S.Holds before 0 0 X' Y' := by
        refine ⟨fun i (hi : i < m) s (hs : s < k) => ?_, fun s (hs : s < k) j (hj : j < n) => ?_⟩
        · have := sa ⟨i, hi⟩ ⟨s, hs⟩
          rw [← eX ⟨i, hi⟩ ⟨s, hs⟩] at this
          exact this
        · have := sb ⟨s, hs⟩ ⟨j, hj⟩
          rw [← eY ⟨s, hs⟩ ⟨j, hj⟩] at this
          show Stored (isC k₂) before (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n))
            (0 + (s : ℤ) * (n : ℤ) + (j : ℤ) * 1) (Y' s j)
          rw [eb]
          exact this
      have apart : S.out.Apart (S.ca || S.cb) ((S.nrow * S.ncol : ℕ) : ℤ) := apart_outArr _ _ _
      have input : S.InputApart ((S.nrow * S.ncol : ℕ) : ℤ) 0 0 := by
        refine ⟨fun i (hi : i < m) s (hs : s < k) x hx => aa ⟨i, hi⟩ ⟨s, hs⟩ x hx,
          fun s (hs : s < k) j (hj : j < n) x hx => ?_⟩
        refine ab ⟨s, hs⟩ ⟨j, hj⟩ x ?_
        have hx' : x ∈ (inArr (5 * ((m * k : ℕ) : ℤ)) (k * n)).addresses (isC k₂)
            (0 + (s : ℤ) * (n : ℤ) + (j : ℤ) * 1) := hx
        rwa [eb] at hx'
      have grid : S.ncol ≤ 128 * ((n + 127) / 128) ∧ S.nrow ≤ 4 * ((m + 3) / 4) := by
        show n ≤ _ ∧ m ≤ _
        omega
      obtain ⟨c1, -, c3⟩ := short_product_direct.contract M S hd grid fits holds apart input
      have st : Stored (S.ca || S.cb) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ) (S.entry X' Y' i j) :=
        (c1 i i.2 j j.2).1
      have entry : S.entry X' Y' i j = ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j := sum
      have cj : (S.ca || S.cb) = isC (Kind.join k₁ k₂) := isC_join k₁ k₂
      rw [entry, cj] at st
      have fin := c3 i i.2 j j.2
      rw [cj] at fin
      set l := load_as_complex (isC (Kind.join k₁ k₂)) after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ) with hl
      refine ⟨l, ?_, (load_as_complex.contract _ _ _ _).2 _ st, fun fr => ⟨fun s => ?_, fun small => ?_⟩⟩
      · show l = _
        split_ifs with c
        · rfl
        · have e : l = ball_to_complex_R (load_rball after S.out.toRead ((i.1 * n + j.1 : ℕ) : ℤ)) := by
            rw [hl, (load_as_complex.contract _ _ _ _).1, if_neg c]
          rw [e]
          simp only [ball_to_complex_R_def]
      · have lf := fin fr s.1 s.2
        have e : load_as_complex S.ca before S.a (0 + (i.1 : ℤ) * S.a_rs + (s.1 : ℤ) * S.a_ks) = toC (A i s) :=
          la i s
        dsimp only at lf
        rw [e] at lf
        exact fin_of_toC _ lf.1 lf.2.1 lf.2.2
      · exact absurd big (not_lt.2 small)
    · rw [if_neg big] at hafter
      unfold twoPass at hafter
      simp only [Prog.mem_bind, Prog.mem_require] at hafter
      obtain ⟨-, -, hl⟩ := hafter
      set T := tileCall k₁ k₂ m k n a_rs a_ks conj with hT
      have factors : T.Factors 1 before (fun _ => X') fun _ => Y' := by
        refine ⟨fun z hz i (hi : i < m) s (hs : s < k) => ?_, fun z hz j (hj : j < n) s (hs : s < k) => ?_⟩
        · obtain rfl : z = 0 := by omega
          have := StoredLow.of_stored (sa ⟨i, hi⟩ ⟨s, hs⟩)
          rw [← eX ⟨i, hi⟩ ⟨s, hs⟩] at this
          have e : T.a_row 0 i + (s : ℤ) * T.a_ks = 0 + (i : ℤ) * a_rs + (s : ℤ) * a_ks := by
            show ((0 : ℕ) : ℤ) * 0 + (i : ℤ) * a_rs + (s : ℤ) * a_ks = _
            push_cast; ring
          rw [e]
          exact this
        · obtain rfl : z = 0 := by omega
          have := StoredLow.of_stored (sb ⟨s, hs⟩ ⟨j, hj⟩)
          rw [← eY ⟨s, hs⟩ ⟨j, hj⟩] at this
          have e : T.b_col 0 j + (s : ℤ) * T.b_ks = ((s * n + j : ℕ) : ℤ) := by
            show ((0 : ℕ) : ℤ) * 0 + (j : ℤ) * 1 + (s : ℤ) * (n : ℤ) = _
            push_cast; ring
          rw [e]
          exact this
      have one : ∃ x, T.EntryResult before (fun _ => X') (fun _ => Y') 0 i j x ∧ Stores k₁ k₂ m k n after i j x := by
        split_ifs at hl
        · refine launch_stores M (Or.inl rfl) (fun i' hi' => ?_) (fun j' hj' => ?_) depth factors hl i.2 j.2
          · have r : whole_form.rows = 16 := rfl
            have e : T.nrow = m := rfl
            rw [r, e]; omega
          · have c : whole_form.cols = 64 := rfl
            have e : T.ncol = n := rfl
            rw [c, e]; omega
        · refine launch_stores M (Or.inr rfl) (fun i' hi' => ?_) (fun j' hj' => ?_) depth factors hl i.2 j.2
          · have r : split_form.rows = 2 := rfl
            have e : T.nrow = m := rfl
            rw [r, e]; omega
          · have c : split_form.cols = 32 := rfl
            have e : T.ncol = n := rfl
            rw [c, e]; omega
      obtain ⟨x, res, st⟩ := one
      have entry : (∑ s ∈ Finset.Ico 0 T.depth, exact_term T (fun s => X' i s) (fun s => Y' s j) s) =
          ((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j := by
        rw [← sum, Finset.range_eq_Ico]
        rfl
      refine ⟨x, st.loaded, entry ▸ res.encloses, fun fr => ⟨fun s => ?_, fun _ s => ?_⟩⟩
      · have f := (res.factors fr s.1 (Finset.mem_Ico.2 ⟨Nat.zero_le _, s.2⟩)).1
        have e : loadA T before (T.a_row 0 i) s = toC (A i s) := by
          have e' : T.a_row 0 i + ((s.1 : ℕ) : ℤ) * T.a_ks = 0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks := by
            show ((0 : ℕ) : ℤ) * 0 + (i.1 : ℤ) * a_rs + (s.1 : ℤ) * a_ks = _
            push_cast; ring
          rw [loadA, e']
          exact la i s
        rw [e] at f
        exact fin_of_toC _ f.1 f.2.2.1 f.2.2.2.2
      · have f := (res.factors fr s.1 (Finset.mem_Ico.2 ⟨Nat.zero_le _, s.2⟩)).2
        have e : loadB T before (T.b_col 0 j) s = toC (B s j) := by
          have e' : T.b_col 0 j + ((s.1 : ℕ) : ℤ) * T.b_ks = ((s.1 * n + j.1 : ℕ) : ℤ) := by
            show ((0 : ℕ) : ℤ) * 0 + (j.1 : ℤ) * 1 + (s.1 : ℤ) * (n : ℤ) = _
            push_cast; ring
          rw [loadB, e']
          exact lb s j
        rw [e] at f
        exact fin_of_toC _ f.1 f.2.2.1 f.2.2.2.2
  -- a real result has a real exact value
  have real : ∀ X Y, EnclosesMat A X → EnclosesMat B Y → ∀ (i : Fin m) (j : Fin n), Kind.join k₁ k₂ = .real →
      (((Matrix.of fun i s => if conj then star (X i s) else X i s) * Y) i j).im = 0 := by
    intro X Y hX hY i j hk
    obtain ⟨h1, h2⟩ := Kind.join_eq_real.1 hk
    rw [Matrix.mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have z1 : (X i s).im = 0 := (hX i s).im_eq_zero h1
    have z2 : (Y s j).im = 0 := (hY s j).im_eq_zero h2
    rw [Matrix.of_apply, Complex.mul_im, z2]
    cases conj <;> simp [z1]
  have value : ∀ (i : Fin m) (j : Fin n) (x : ComplexBall),
      load_as_complex (isC (Kind.join k₁ k₂)) after
          (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead ((i.1 * n + j.1 : ℕ) : ℤ) =
          (if isC (Kind.join k₁ k₂) then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) →
      ∀ z, EnclosesC x z → (Kind.join k₁ k₂ = .real → z.im = 0) →
      (ofC (Kind.join k₁ k₂) (load_as_complex (isC (Kind.join k₁ k₂)) after
        (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead
          ((i.1 * n + j.1 : ℕ) : ℤ))).Encloses z ∧
      (ofC (Kind.join k₁ k₂) (load_as_complex (isC (Kind.join k₁ k₂)) after
        (outArr (5 * ((m * k : ℕ) : ℤ) + 5 * ((k * n : ℕ) : ℤ)) (m * n)).toRead
          ((i.1 * n + j.1 : ℕ) : ℤ))).rad = x.rad := by
    intro i j x e z hz hr
    rw [e]
    have key : ∀ K : Kind, (K = .real → z.im = 0) →
        (ofC K (if isC K then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩)).Encloses z ∧
        (ofC K (if isC K then x else ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩)).rad = x.rad := by
      intro K hK
      cases K with
      | complex => exact ⟨hz, rfl⟩
      | real =>
        have s : ofC .real (ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) = (⟨x.hi, x.lo, x.rad⟩ : RealBall) := by
          show ball_re_C (ball_to_complex_R ⟨x.hi, x.lo, x.rad⟩) = _
          rw [ball_re_C_def, ball_to_complex_R_def]
        have r : (⟨x.hi, x.lo, x.rad⟩ : RealBall) = ball_re_C x := by rw [ball_re_C_def]
        simp only [isC, Bool.false_eq_true, if_false]
        rw [s]
        exact ⟨⟨r ▸ (ball_re_C.contract x).2 z hz, hK rfl⟩, rfl⟩
    exact key _ hr
  intro X Y hX hY
  refine ⟨fun i j => ?_, fun i j fr => ?_⟩
  · obtain ⟨x, e, enc, -⟩ := main X Y hX hY i j
    exact (value i j x e _ enc (real X Y hX hY i j)).1
  · obtain ⟨x, e, enc, fin⟩ := main X Y hX hY i j
    have v := (value i j x e _ enc (real X Y hX hY i j)).2
    exact fin (v ▸ fr)

/-- A result with the mark off exists: `k < 2^20`, and for more than 2000000 columns also the test of the direct way. -/
theorem exists_short_product (M : ArithModel) (k₁ k₂ : Kind) (m k n : ℕ) (a b : ℕ → ComplexBall) (a_rs a_ks : ℤ)
    (conj : Bool) (normal : Prop) (depth : k < 2 ^ 20) (direct : 2000000 < n → k < 2048 ∧ m < 262144) :
    ∃ P, (P, false) ∈ short_product M k₁ k₂ m k n a b a_rs a_ks conj normal := by
  have grid : ∀ (T : TileCall) (f : Form) (gx gy : ℕ) (before : Memory), ∃ after, after ∈ launch M T f gx gy before :=
    fun T f gx gy before => Prog.exists_bind (Prog.exists_each fun _ => exists_tile_product _ _ _ _ _ _ _)
      fun _ _ => exists_run _ _
  have run : ∃ after, after ∈ shortKernels M k₁ k₂ m k n a_rs a_ks conj
      (twoBlocks (isC k₁) (isC k₂) a b (m * k) (k * n)) := by
    unfold shortKernels
    split_ifs with big
    · exact Prog.exists_bind (Prog.exists_require (direct big)) fun _ _ => exists_short_product_direct _ _ _ _ _
    · have e : (tileCall k₁ k₂ m k n a_rs a_ks conj).ncol = n := rfl
      unfold twoPass
      refine Prog.exists_bind (Prog.exists_require (by rw [e]; omega)) fun _ _ => ?_
      split_ifs <;> exact grid _ _ _ _ _
  obtain ⟨after, ha⟩ := run
  exact ⟨_, (), depth, after, ha, false, fun _ => rfl, rfl⟩

/-! ### `mm`, lines 292-297, and `hm`, lines 299-309 -/

/-- `short_by_size`, lines 289-290: `dispatch` says whether `self.dispatch == 'smw'` (the default); `smw` is `4e8`
unless the caller of `BallBackend` gives another number. -/
def short_by_size (dispatch : Bool) (smw inner terms : ℕ) : Prop := dispatch = true ∧ inner < 2048 ∧ terms ≤ smw

/-- The test of `mm` for an `m × k` by `k × n` product: `limit` is 100 for two complex factors and 160 otherwise. -/
def mm_short (k₁ k₂ : Kind) (dispatch : Bool) (smw m k n : ℕ) : Prop :=
  k ≤ (if isC k₁ && isC k₂ then 100 else 160) ∨ short_by_size dispatch smw k (m * k * n)

/-- The test of `hm` for `A^* B` with `A` of size `k × m` and `B` of size `k × n`. -/
def hm_short (dispatch : Bool) (smw k m n : ℕ) : Prop :=
  if dispatch then (k ≤ 100 ∧ m * n ≤ 20000000) ∨ short_by_size dispatch smw k (k * m * n) else k ≤ 100

open Classical in
/-- `BallBackend.mm`, lines 292-297: `A B`. `long` stands for `product_nt` (the residue product). -/
noncomputable def mm (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m k n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ m k) (B : BallMat k₂ k n) :
    Prog (BallMat (Kind.join k₁ k₂) m n × Bool) :=
  if mm_short k₁ k₂ dispatch smw m k n then
    short_product M k₁ k₂ m k n (flat A) (flat B) k 1 false (Normalised A ∧ Normalised B)
  else long

open Classical in
/-- `BallBackend.hm`, lines 299-309 (`lower` plays a part only on the long way): `A^* B`. -/
noncomputable def hm (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m k n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ k m) (B : BallMat k₂ k n) :
    Prog (BallMat (Kind.join k₁ k₂) m n × Bool) :=
  if hm_short dispatch smw k m n then
    short_product M k₁ k₂ m k n (flat A) (flat B) 1 m true (Normalised A ∧ Normalised B)
  else long

/-- **`mm`, on the short way.** For all exact matrices in the balls that go in the result encloses the exact product; and a
finite radius says that the factors are finite, as `closing_factor` uses it. Nothing about the long way. -/
theorem mm.contract (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m k n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ m k) (B : BallMat k₂ k n)
    (short : mm_short k₁ k₂ dispatch smw m k n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ mm M dispatch smw long A B) :
    out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (X * Y) ∧
      ∀ i j, (out.1 i j).rad.IsFin → (∀ s, (A i s).hi.IsFin ∧ (A i s).rad.IsFin) ∧
        (n ≤ 2000000 → ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin) := by
  classical
  unfold mm at h
  rw [if_pos short] at h
  have c := short_product.contract M A B (flat A) k 1 false _ (fun i s => i.1 * k + s.1)
    (fun i s => place_lt s.2 i.2) (fun i s => by push_cast; ring) (fun i s => flat_at A i s) h
  intro _ X Y hX hY
  have e : (Matrix.of fun i s => if false = true then star (X i s) else X i s) = X := by
    ext i s; simp
  have r := c X Y hX hY
  rwa [e] at r

/-- **`hm`, on the short way.** The same for `A^* B`. -/
theorem hm.contract (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m k n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ k m) (B : BallMat k₂ k n)
    (short : hm_short dispatch smw k m n) {out : BallMat (Kind.join k₁ k₂) m n × Bool}
    (h : out ∈ hm M dispatch smw long A B) :
    out.2 = false → ∀ X Y, EnclosesMat A X → EnclosesMat B Y → EnclosesMat out.1 (Xᴴ * Y) ∧
      ∀ i j, (out.1 i j).rad.IsFin → (∀ s, (A s i).hi.IsFin ∧ (A s i).rad.IsFin) ∧
        (n ≤ 2000000 → ∀ s, (B s j).hi.IsFin ∧ (B s j).rad.IsFin) := by
  classical
  unfold hm at h
  rw [if_pos short] at h
  have c := short_product.contract M (fun i s => A s i) B (flat A) 1 m true _ (fun i s => s.1 * m + i.1)
    (fun i s => by rw [Nat.mul_comm m k]; exact place_lt i.2 s.2) (fun i s => by push_cast; ring)
    (fun i s => flat_at A s i) h
  intro _ X Y hX hY
  have e : (Matrix.of fun i s => if true = true then star (Matrix.transpose X i s) else Matrix.transpose X i s) = Xᴴ := by
    ext i s; simp [Matrix.conjTranspose_apply]
  have r := c (Matrix.transpose X) Y (fun i s => hX s i) hY
  rwa [e] at r

private theorem short_depth {dispatch : Bool} {smw k x y : ℕ} (h : k ≤ x ∨ short_by_size dispatch smw k y)
    (hx : x ≤ 160) : k < 2 ^ 20 := by
  rcases h with h | h
  · omega
  · have := h.2.1; omega

theorem exists_mm (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m k n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ m k) (B : BallMat k₂ k n)
    (short : mm_short k₁ k₂ dispatch smw m k n) (direct : 2000000 < n → k < 2048 ∧ m < 262144) :
    ∃ P, (P, false) ∈ mm M dispatch smw long A B := by
  classical
  unfold mm
  rw [if_pos short]
  refine exists_short_product M k₁ k₂ m k n _ _ _ _ _ _ (short_depth short ?_) direct
  split_ifs <;> omega

theorem exists_hm (M : ArithModel) (dispatch : Bool) (smw : ℕ) {k₁ k₂ : Kind} {m k n : ℕ}
    (long : Prog (BallMat (Kind.join k₁ k₂) m n × Bool)) (A : BallMat k₁ k m) (B : BallMat k₂ k n)
    (short : hm_short dispatch smw k m n) (direct : 2000000 < n → k < 2048 ∧ m < 262144) :
    ∃ P, (P, false) ∈ hm M dispatch smw long A B := by
  classical
  have depth : k < 2 ^ 20 := by
    have s := short
    unfold hm_short at s
    split_ifs at s
    · exact short_depth (x := 100) (s.imp_left And.left) (by omega)
    · omega
  unfold hm
  rw [if_pos short]
  exact exists_short_product M k₁ k₂ m k n _ _ _ _ _ _ depth direct

/-! ### The assumptions can hold together -/

/-- `accumulate`: `0 + 1 · (0)` in one place. -/
example (M : ArithModel) : ∃ T', (T', false) ∈ accumulate M false (k := .complex) (m := 1) (n := 1) (p := 1) (q := 1)
      (fun _ _ => BallOf.point (zeroNum .complex)) id id (fun _ _ => BallOf.point (zeroNum .complex)) 1 ∧
    EnclosesMat T' ((0 : Matrix (Fin 1) (Fin 1) ℂ) + ((1 : ℚ) : ℂ) • Cells.scatter id id 0) := by
  have one : (lit M (((1 : ℚ)) : ℝ)).IsFin := by
    have h : IsFloat64 (1 : ℝ) := by simpa using isFloat64_zpow (e := 0) (by norm_num) (by norm_num)
    have e : lit M (((1 : ℚ)) : ℝ) = .finite 1 h := by rw [Rat.cast_one]; exact roundRNVal_eq_self M h
    rw [e]; trivial
  obtain ⟨T', hT⟩ := exists_accumulate M false (k := .complex) (m := 1) (n := 1) (p := 1) (q := 1)
    (fun _ _ => BallOf.point (zeroNum .complex)) id id (fun _ _ => BallOf.point (zeroNum .complex)) 1
    Function.injective_id Function.injective_id one
  exact ⟨T', hT, (accumulate.contract M false _ _ _ _ _ hT rfl Function.injective_id Function.injective_id).2 0 0
    (fun _ _ => zero_encloses .complex) (fun _ _ => zero_encloses .complex)⟩

/-- `mm`: the product of two zeros of size `1 × 1`. -/
example (M : ArithModel) (long : Prog (BallMat (Kind.join .real .complex) 1 1 × Bool)) :
    ∃ P, (P, false) ∈ mm M true 400000000 long (k := 1) (fun _ _ => BallOf.point (zeroNum .real))
        (fun _ _ => BallOf.point (zeroNum .complex)) ∧ EnclosesMat P (0 * 0) := by
  have short : mm_short .real .complex true 400000000 1 1 1 := Or.inl (by simp [isC])
  obtain ⟨P, hP⟩ := exists_mm M true 400000000 long (fun _ _ => BallOf.point (zeroNum .real))
    (fun _ _ => BallOf.point (zeroNum .complex)) short (fun h => absurd h (by omega))
  exact ⟨P, hP, ((mm.contract M true 400000000 long _ _ short hP) rfl 0 0 (fun _ _ => zero_encloses .real)
    fun _ _ => zero_encloses .complex).1⟩

/-- `hm`: the same for `A^* B`. -/
example (M : ArithModel) (long : Prog (BallMat (Kind.join .complex .complex) 1 1 × Bool)) :
    ∃ P, (P, false) ∈ hm M true 400000000 long (k := 1) (fun _ _ => BallOf.point (zeroNum .complex))
        (fun _ _ => BallOf.point (zeroNum .complex)) ∧ EnclosesMat P ((0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * 0) := by
  have short : hm_short true 400000000 1 1 1 := Or.inl (by omega)
  obtain ⟨P, hP⟩ := exists_hm M true 400000000 long (fun _ _ => BallOf.point (zeroNum .complex))
    (fun _ _ => BallOf.point (zeroNum .complex)) short (fun h => absurd h (by omega))
  exact ⟨P, hP, ((hm.contract M true 400000000 long _ _ short hP) rfl 0 0 (fun _ _ => zero_encloses .complex)
    fun _ _ => zero_encloses .complex).1⟩

end arith.MatrixCalls

#print axioms arith.MatrixCalls.accumulate.contract
#print axioms arith.MatrixCalls.accumulate.contract_low
#print axioms arith.MatrixCalls.exists_accumulate
#print axioms arith.MatrixCalls.add_into.contract
#print axioms arith.MatrixCalls.exists_add_into
#print axioms arith.MatrixCalls.add_into_real.contract
#print axioms arith.MatrixCalls.exists_add_into_real
#print axioms arith.MatrixCalls.scale.contract
#print axioms arith.MatrixCalls.exists_scale
#print axioms arith.MatrixCalls.scaleC.contract
#print axioms arith.MatrixCalls.exists_scaleC
#print axioms arith.MatrixCalls.short_product.contract
#print axioms arith.MatrixCalls.exists_short_product
#print axioms arith.MatrixCalls.mm.contract
#print axioms arith.MatrixCalls.exists_mm
#print axioms arith.MatrixCalls.hm.contract
#print axioms arith.MatrixCalls.exists_hm
