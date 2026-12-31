import Audit.elimination.numeric

/-!
# `Rescales`: the step of `pack_form` that changes the units

`eliminate_fronts.contract` assumes of the step which `_pack_form` makes before it packs (`Rescales`): the further
units `d` are `>= 0`; if all are 0 the pair is not touched; else `|2 d| <= 900` and a finite scaled word comes from a
finite one, with an error of at most `2^-1074`. Here this step is modelled and `Rescales` is proved.

**The model** (`rescale`), written by hand from the source; no Lean statement compares it with the program:
* `propose` gives the increments of the at most 8 rounds of `_candidate_units` (`stored_forms.py:425-444`); each is a
  `clamp(min=0)` of at most half of a binary exponent of a double (`raised_exponents`, lines 82-86), so it lies in
  `0 .. 1024`. Which values they have is left open. With `clean` and small entries the program proposes nothing (the
  case `d = 0`);
* if some `d_i` is not 0, `scale_pow2(H, L, -d, -d, True)` runs (`_pack_form`; `arith/front.py:58-76`): the kernel
  `scale_pow2_kernel`, not strict, over the rows in pieces of 32,768; the first piece takes the lower triangle, a later
  one the whole rectangle up to its last row. The model lays the pair out alone (leading dimension `m`, the low words
  after the high words); in the program it is a view inside the front, with the leading dimension of the front;
* **no report**: the program reads the fault word before it returns the form (`stored_forms.py:523`). A report that is
  lost is item (e) of N27 (`Assumptions.md`, section 8); the hand proof is needed for it and this file says nothing.

The proof uses `scale_pow2_kernel.contract` only.

Also proved: the step keeps imaginary words 0 on the diagonal (`rescale_imzero`), which the next front needs.
Not here: `raised_exponents` and the loop of `_candidate_units` themselves (their values are a proposal).
-/

open NSOrbit NSOrbit.KitFloat Common

namespace elimination.gap_gather

open elimination.numeric
open elimination.factor (ImZero)
open arith.kernels.front_kernels (ScaleCall scale_pow2_kernel width Scaled)
open arith.kernels.balls (Memory)

/-! ## The words of a number and of a matrix -/

/-- The `cx` of a kind. -/
def cxOf : Kind → Bool
  | .real => false
  | .complex => true

/-- Word `c` of a stored number: the number itself, or the real and the imaginary part. -/
def part : {κ : Kind} → NumOf κ → ℕ → Float64Val
  | .real, x, _ => x
  | .complex, z, c => if c = 0 then (z : ComplexF).1 else (z : ComplexF).2

/-- The number with the words `f 0`, `f 1`. -/
def join : {κ : Kind} → (ℕ → Float64Val) → NumOf κ
  | .real, f => f 0
  | .complex, f => ((f 0, f 1) : ComplexF)

private lemma join_part {κ : Kind} (x : NumOf κ) : join (fun c => part x c) = x := by cases κ <;> rfl

private lemma part_join {κ : Kind} (f : ℕ → Float64Val) (c : ℕ) (hc : c < width (cxOf κ)) :
    part (join f : NumOf κ) c = f c := by
  cases κ with
  | real =>
    have : c = 0 := by
      change c < 1 at hc
      omega
    rw [this]; rfl
  | complex =>
    change c < 2 at hc
    rcases (show c = 0 ∨ c = 1 by omega) with e | e <;> rw [e] <;> rfl

private lemma join_congr {κ : Kind} (f g : ℕ → Float64Val) (h : ∀ c < width (cxOf κ), f c = g c) :
    (join f : NumOf κ) = join g := by
  cases κ with
  | real => exact h 0 (by decide)
  | complex =>
    change ((f 0, f 1) : ComplexF) = (g 0, g 1)
    rw [h 0 (by decide), h 1 (by decide)]

private lemma join_isFin {κ : Kind} (f : ℕ → Float64Val) (h : (join f : NumOf κ).IsFin) :
    ∀ c < width (cxOf κ), (f c).IsFin := by
  cases κ with
  | real =>
    intro c hc
    have : c = 0 := by
      change c < 1 at hc
      omega
    rw [this]; exact h
  | complex =>
    intro c hc
    change c < 2 at hc
    have h' : (f 0).IsFin ∧ (f 1).IsFin := h
    rcases (show c = 0 ∨ c = 1 by omega) with e | e <;> rw [e]
    exacts [h'.1, h'.2]

private lemma part_isFin {κ : Kind} (x : NumOf κ) (h : ∀ c < width (cxOf κ), (part x c).IsFin) : x.IsFin := by
  cases κ with
  | real => exact h 0 (by decide)
  | complex => exact ⟨h 0 (by decide), h 1 (by decide)⟩

private lemma width_pos (b : Bool) : 0 < width b := by cases b <;> decide

private lemma div_mod (x w c : ℕ) (hc : c < w) : (x * w + c) / w = x ∧ (x * w + c) % w = c := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < w), Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

/-- The number of words of one half of the pair. -/
def half (κ : Kind) (m : ℕ) : ℕ := m * m * width (cxOf κ)

/-- The place of word `c` of the entry `(i, j)` in one half. -/
def spot (κ : Kind) (m i j c : ℕ) : ℕ := (i * m + j) * width (cxOf κ) + c

private lemma spot_lt {κ : Kind} {m i j c : ℕ} (hi : i < m) (hj : j < m) (hc : c < width (cxOf κ)) :
    spot κ m i j c < half κ m := by
  unfold spot half
  have h1 : i * m + j + 1 ≤ m * m := by
    calc i * m + j + 1 ≤ i * m + m := by omega
      _ = (i + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right _ hi
  calc (i * m + j) * width (cxOf κ) + c < (i * m + j) * width (cxOf κ) + width (cxOf κ) := by omega
    _ = (i * m + j + 1) * width (cxOf κ) := by ring
    _ ≤ m * m * width (cxOf κ) := Nat.mul_le_mul_right _ h1

private lemma spot_inj {κ : Kind} {m i j c i' j' c' : ℕ} (hj : j < m) (hj' : j' < m) (hc : c < width (cxOf κ))
    (hc' : c' < width (cxOf κ)) (e : spot κ m i j c = spot κ m i' j' c') : i = i' ∧ j = j' ∧ c = c' := by
  unfold spot at e
  have a := div_mod (i * m + j) _ c hc
  have b := div_mod (i' * m + j') _ c' hc'
  rw [e] at a
  have e1 : i * m + j = i' * m + j' := a.1.symm.trans b.1
  have e2 : c = c' := a.2.symm.trans b.2
  have x := div_mod i m j hj
  have y := div_mod i' m j' hj'
  rw [e1] at x
  exact ⟨x.1.symm.trans y.1, x.2.symm.trans y.2, e2⟩

/-- Word number `q` of one half of the pair. -/
noncomputable def cell {κ : Kind} {m : ℕ} (H : PairMat κ m m) (sel : PairOf κ → NumOf κ) (q : ℕ) : Float64Val :=
  if h : 0 < m then
    part (sel (H ⟨q / width (cxOf κ) / m % m, Nat.mod_lt _ h⟩ ⟨q / width (cxOf κ) % m, Nat.mod_lt _ h⟩))
      (q % width (cxOf κ))
  else float64Zero

/-- The memory of the pair: the high words, then the low words, row after row. -/
noncomputable def load {κ : Kind} {m : ℕ} (H : PairMat κ m m) : Memory := fun a =>
  if a.toNat < half κ m then cell H PairOf.hi a.toNat else cell H PairOf.lo (a.toNat - half κ m)

/-- The pair that a memory holds. -/
noncomputable def store (κ : Kind) (m : ℕ) (mem : Memory) : PairMat κ m m := fun i j =>
  ⟨join fun c => mem (spot κ m i j c : ℕ), join fun c => mem ((half κ m + spot κ m i j c : ℕ) : ℤ)⟩

private lemma cell_spot {κ : Kind} {m : ℕ} (H : PairMat κ m m) (sel : PairOf κ → NumOf κ) (i j : Fin m) (c : ℕ)
    (hc : c < width (cxOf κ)) : cell H sel (spot κ m i j c) = part (sel (H i j)) c := by
  have h0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have a := div_mod (i.val * m + j.val) _ c hc
  have b := div_mod i.val m j.val j.isLt
  have q : spot κ m i j c / width (cxOf κ) = i.val * m + j.val := a.1
  have r : spot κ m i j c % width (cxOf κ) = c := a.2
  have e1 : (⟨spot κ m i j c / width (cxOf κ) / m % m, Nat.mod_lt _ h0⟩ : Fin m) = i :=
    Fin.ext (by
      change spot κ m i j c / width (cxOf κ) / m % m = i.val
      rw [q, b.1, Nat.mod_eq_of_lt i.isLt])
  have e2 : (⟨spot κ m i j c / width (cxOf κ) % m, Nat.mod_lt _ h0⟩ : Fin m) = j :=
    Fin.ext (by
      change spot κ m i j c / width (cxOf κ) % m = j.val
      rw [q, b.2])
  unfold cell
  rw [dif_pos h0, e1, e2, r]

private lemma load_hi {κ : Kind} {m : ℕ} (H : PairMat κ m m) (i j : Fin m) (c : ℕ) (hc : c < width (cxOf κ)) :
    load H (spot κ m i j c : ℕ) = part (H i j).hi c := by
  unfold load
  rw [Int.toNat_natCast, if_pos (spot_lt i.isLt j.isLt hc), cell_spot H _ i j c hc]

private lemma load_lo {κ : Kind} {m : ℕ} (H : PairMat κ m m) (i j : Fin m) (c : ℕ) (hc : c < width (cxOf κ)) :
    load H ((half κ m + spot κ m i j c : ℕ) : ℤ) = part (H i j).lo c := by
  unfold load
  rw [Int.toNat_natCast, if_neg (by omega), Nat.add_sub_cancel_left, cell_spot H _ i j c hc]

private lemma store_load {κ : Kind} {m : ℕ} (H : PairMat κ m m) : store κ m (load H) = H := by
  funext i j
  have a : (join fun c => load H (spot κ m i j c : ℕ)) = (H i j).hi :=
    (join_congr _ _ fun c hc => load_hi H i j c hc).trans (join_part _)
  have b : (join fun c => load H ((half κ m + spot κ m i j c : ℕ) : ℤ)) = (H i j).lo :=
    (join_congr _ _ fun c hc => load_lo H i j c hc).trans (join_part _)
  unfold store
  rw [a, b]

/-! ## The calls of the kernel -/

/-- The exponent `-d_a` of a row or column. -/
def expo {m : ℕ} (d : Fin m → ℤ) (a : ℕ) : ℤ := if h : a < m then -d ⟨a, h⟩ else 0

private lemma expo_val {m : ℕ} (d : Fin m → ℤ) (i : Fin m) : expo d i = -d i := by
  unfold expo
  rw [dif_pos i.isLt]

/-- The call for the piece number `t` of 32,768 rows (`arith/front.py:65-76`). -/
def chunk (κ : Kind) (m : ℕ) (d : Fin m → ℤ) (t : ℕ) : ScaleCall where
  cx := cxOf κ
  hi := (spot κ m (t * 32768) 0 0 : ℕ)
  lo := some ((half κ m + spot κ m (t * 32768) 0 0 : ℕ) : ℤ)
  ld := m
  nrow := min m (t * 32768 + 32768) - t * 32768
  ncol := if t = 0 then m else min m (t * 32768 + 32768)
  e_row := some fun a => expo d (t * 32768 + a)
  e_col := some (expo d)
  lower := decide (t = 0)
  strict := false

/-- The grid of blocks that `fk_scale_pow2` starts. -/
def blocks (C : ScaleCall) : ℕ × ℕ := ((C.ncol + 255) / 256, C.nrow)

/-- The pieces `0 .. t-1`, each followed by the reading of the fault word. -/
noncomputable def scale_chunks (M : ArithModel) (κ : Kind) (m : ℕ) (d : Fin m → ℤ) : ℕ → Memory → Prog Memory
  | 0, mem => pure mem
  | t + 1, mem => scale_chunks M κ m d t mem >>= fun mem' =>
      scale_pow2_kernel M (chunk κ m d t) (blocks (chunk κ m d t)) mem' >>= fun r =>
        Prog.require (¬ FaultWord.Mark r.2) >>= fun _ => pure r.1

private lemma chunk_hi (κ : Kind) (m : ℕ) (d : Fin m → ℤ) (t a j c : ℕ) :
    (chunk κ m d t).hi + (chunk κ m d t).place a j c = (spot κ m (t * 32768 + a) j c : ℕ) := by
  unfold ScaleCall.place chunk spot
  push_cast
  ring

private lemma chunk_lo (κ : Kind) (m : ℕ) (d : Fin m → ℤ) (t a j c : ℕ) :
    ((half κ m + spot κ m (t * 32768) 0 0 : ℕ) : ℤ) + (chunk κ m d t).place a j c
      = (half κ m + spot κ m (t * 32768 + a) j c : ℕ) := by
  unfold ScaleCall.place chunk spot
  push_cast
  ring

private lemma chunk_counted {κ : Kind} {m : ℕ} {d : Fin m → ℤ} {t a b : ℕ} (h : (chunk κ m d t).Counted a b) :
    t * 32768 + a < m ∧ t * 32768 + a < t * 32768 + 32768 ∧ b < m := by
  obtain ⟨h1, h2, -⟩ := h
  change a < min m (t * 32768 + 32768) - t * 32768 at h1
  change b < (if t = 0 then m else min m (t * 32768 + 32768)) at h2
  refine ⟨by omega, by omega, ?_⟩
  split_ifs at h2 <;> omega

private lemma chunk_exp {κ : Kind} {m : ℕ} {d : Fin m → ℤ} {t a b : ℕ} (i j : Fin m) (hi : t * 32768 + a = i)
    (hj : b = j) : (chunk κ m d t).exp a b = -d i + -d j := by
  change expo d (t * 32768 + a) + expo d b = _
  rw [hi, hj, expo_val, expo_val]

/-- What the step has done to word `c` of the entry `(i, j)`. -/
def Done (M : ArithModel) {κ : Kind} {m : ℕ} (d : Fin m → ℤ) (before after : Memory) (i j : Fin m) (c : ℕ) : Prop :=
  |d i + d j| ≤ 900 ∧
  ((before (spot κ m i j c : ℕ)).IsFin ∧
    Scaled M false (-d i + -d j) (before (spot κ m i j c : ℕ)) (after (spot κ m i j c : ℕ))) ∧
  (Scaled M false (-d i + -d j) (before ((half κ m + spot κ m i j c : ℕ) : ℤ))
      (after ((half κ m + spot κ m i j c : ℕ) : ℤ)) ∧
    (¬ (before ((half κ m + spot κ m i j c : ℕ) : ℤ)).IsFin →
      ¬ (after ((half κ m + spot κ m i j c : ℕ) : ℤ)).IsFin))

/-- **One piece**: its rows are scaled on and below the diagonal, the other rows are not touched. -/
private lemma chunk_step (M : ArithModel) {κ : Kind} {m : ℕ} (d : Fin m → ℤ) (bound : ∀ i, 0 ≤ d i ∧ d i ≤ 8200)
    (t : ℕ) (before : Memory) (r : Memory × List FaultWord.Change)
    (out : r ∈ scale_pow2_kernel M (chunk κ m d t) (blocks (chunk κ m d t)) before) (ok : ¬ FaultWord.Mark r.2) :
    (∀ i j : Fin m, ∀ c < width (cxOf κ), t * 32768 ≤ (i : ℕ) → (i : ℕ) < t * 32768 + 32768 → j ≤ i →
      Done M (κ := κ) d before r.1 i j c) ∧
    (∀ i j c : ℕ, i < m → j < m → c < width (cxOf κ) → i < t * 32768 ∨ t * 32768 + 32768 ≤ i →
      r.1 (spot κ m i j c : ℕ) = before (spot κ m i j c : ℕ) ∧
      r.1 ((half κ m + spot κ m i j c : ℕ) : ℤ) = before ((half κ m + spot κ m i j c : ℕ) : ℤ)) := by
  set C := chunk κ m d t with hC
  have ranged : ∀ a b, C.Counted a b → -2 ^ 31 ≤ C.exp a b ∧ C.exp a b < 2 ^ 31 := by
    intro a b h
    obtain ⟨h1, -, h3⟩ := chunk_counted h
    have e := chunk_exp (κ := κ) (d := d) (t := t) (a := a) (b := b) ⟨_, h1⟩ ⟨_, h3⟩ rfl rfl
    have x := bound ⟨_, h1⟩
    have y := bound ⟨_, h3⟩
    rw [hC, e]
    constructor <;> omega
  have places : ∀ a b a' b', C.Counted a b → C.Counted a' b' →
      (a : ℤ) * C.ld + b = a' * C.ld + b' → a = a' ∧ b = b' := by
    intro a b a' b' h h' e
    have e' : a * m + b = a' * m + b' := by
      change (a : ℤ) * (m : ℤ) + (b : ℤ) = (a' : ℤ) * (m : ℤ) + (b' : ℤ) at e
      exact_mod_cast e
    have x := div_mod a m b (chunk_counted h).2.2
    have y := div_mod a' m b' (chunk_counted h').2.2
    rw [e'] at x
    exact ⟨x.1.symm.trans y.1, x.2.symm.trans y.2⟩
  have apart : ∀ lo, C.lo = some lo → ∀ a b a' b' c c', C.Counted a b → C.Counted a' b' → c < width C.cx →
      c' < width C.cx → C.hi + C.place a b c ≠ lo + C.place a' b' c' := by
    intro lo hlo a b a' b' c c' h _ hc _ e
    have l : lo = ((half κ m + spot κ m (t * 32768) 0 0 : ℕ) : ℤ) := (Option.some.inj hlo).symm
    rw [l, hC, chunk_hi, chunk_lo] at e
    have e' := Int.ofNat_inj.1 e
    have := spot_lt (κ := κ) (chunk_counted h).1 (chunk_counted h).2.2 hc
    omega
  have con := arith.kernels.front_kernels.scale_pow2_kernel.contract M C (blocks C) before r.1 r.2 rfl ranged places
    apart out
  obtain ⟨-, -, frame, -, done, -⟩ := con
  constructor
  · intro i j c hc lo hi ji
    have ji' : (j : ℕ) ≤ i := Fin.le_def.1 ji
    have im := i.isLt
    set a := (i : ℕ) - t * 32768 with ha
    have ea : t * 32768 + a = i := by omega
    have counted : C.Counted a j := by
      refine ⟨?_, ?_, fun low => ?_⟩
      · change a < min m (t * 32768 + 32768) - t * 32768
        omega
      · change (j : ℕ) < if t = 0 then m else min m (t * 32768 + 32768)
        split_ifs
        exacts [j.isLt, by omega]
      · have t0 : t = 0 := of_decide_eq_true low
        omega
    obtain ⟨e900, words⟩ := done ok a j counted
    have ex : C.exp a j = -d i + -d j := chunk_exp i j ea rfl
    obtain ⟨⟨xf, -, sc⟩, low⟩ := words c hc
    obtain ⟨sl, nf, -⟩ := low _ rfl
    have A : C.hi + C.place a j c = (spot κ m i j c : ℕ) := by rw [hC, chunk_hi, ea]
    have B : ((half κ m + spot κ m (t * 32768) 0 0 : ℕ) : ℤ) + C.place a j c
        = (half κ m + spot κ m i j c : ℕ) := by rw [hC, chunk_lo, ea]
    rw [ex] at e900 sc sl
    rw [A] at xf sc
    rw [B] at sl nf
    have e900' : |d i + d j| ≤ 900 := by
      rw [← abs_neg, neg_add]; exact e900
    exact ⟨e900', ⟨xf, sc⟩, sl, nf⟩
  · intro i j c im jm hc outside
    have away : ∀ a b, C.Counted a b → ∀ c' < width (cxOf κ), t * 32768 + a ≠ i ∨ b ≠ j ∨ c' ≠ c := by
      intro a b h c' _
      have := chunk_counted h
      left
      omega
    have keep : ∀ x : ℤ, x = (spot κ m i j c : ℕ) ∨ x = ((half κ m + spot κ m i j c : ℕ) : ℤ) →
        r.1 x = before x := by
      intro x hx
      refine frame x fun a b h _ word => ?_
      obtain ⟨c', hc', w⟩ := word
      have hc'' : c' < width (cxOf κ) := hc'
      have cnt := chunk_counted h
      have small := spot_lt (κ := κ) cnt.1 cnt.2.2 hc''
      have small' := spot_lt (κ := κ) im jm hc
      have same : spot κ m (t * 32768 + a) b c' = spot κ m i j c := by
        rcases w with w | ⟨lo, hlo, w⟩
        · rw [hC, chunk_hi] at w
          rcases hx with hx | hx <;> rw [hx] at w <;> have w' := Int.ofNat_inj.1 w <;> omega
        · have l : lo = ((half κ m + spot κ m (t * 32768) 0 0 : ℕ) : ℤ) := (Option.some.inj hlo).symm
          rw [l, hC, chunk_lo] at w
          rcases hx with hx | hx <;> rw [hx] at w <;> have w' := Int.ofNat_inj.1 w <;> omega
      obtain ⟨e1, -, -⟩ := spot_inj cnt.2.2 jm hc'' hc same
      omega
    exact ⟨keep _ (Or.inl rfl), keep _ (Or.inr rfl)⟩

private lemma chunks_spec (M : ArithModel) {κ : Kind} {m : ℕ} (d : Fin m → ℤ) (bound : ∀ i, 0 ≤ d i ∧ d i ≤ 8200)
    (before : Memory) : ∀ t : ℕ, ∀ after ∈ scale_chunks M κ m d t before,
    (∀ i j : Fin m, ∀ c < width (cxOf κ), (i : ℕ) < t * 32768 → j ≤ i → Done M (κ := κ) d before after i j c) ∧
    (∀ i j c : ℕ, i < m → j < m → c < width (cxOf κ) → t * 32768 ≤ i →
      after (spot κ m i j c : ℕ) = before (spot κ m i j c : ℕ) ∧
      after ((half κ m + spot κ m i j c : ℕ) : ℤ) = before ((half κ m + spot κ m i j c : ℕ) : ℤ)) := by
  intro t
  induction t with
  | zero =>
    intro after h
    obtain rfl : after = before := h
    exact ⟨fun i j c _ h => absurd h (by omega), fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | succ t ih =>
    intro after h
    obtain ⟨mem, hmem, r, hr, _, ok, e⟩ := h
    obtain rfl : after = r.1 := e
    obtain ⟨d1, d2⟩ := ih mem hmem
    obtain ⟨s1, s2⟩ := chunk_step M d bound t mem r hr ok
    constructor
    · intro i j c hc hi ji
      have jm := j.isLt
      have im := i.isLt
      by_cases old : (i : ℕ) < t * 32768
      · obtain ⟨a, b, c'⟩ := d1 i j c hc old ji
        obtain ⟨k1, k2⟩ := s2 i j c im jm hc (Or.inl old)
        unfold Done
        rw [k1, k2]
        exact ⟨a, b, c'⟩
      · have new := s1 i j c hc (by omega) (by omega) ji
        obtain ⟨k1, k2⟩ := d2 i j c im jm hc (by omega)
        unfold Done at new ⊢
        rw [k1, k2] at new
        exact new
    · intro i j c im jm hc hi
      have low : t * 32768 ≤ i := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ t)) hi
      obtain ⟨k1, k2⟩ := d2 i j c im jm hc low
      have up : t * 32768 + 32768 ≤ i := le_trans (le_of_eq (by ring)) hi
      obtain ⟨l1, l2⟩ := s2 i j c im jm hc (Or.inr up)
      exact ⟨l1.trans k1, l2.trans k2⟩

/-! ## The step -/

/-- The units that the increments of the at most 8 rounds add up to. -/
def units_of {m : ℕ} (inc : Fin 8 → Fin m → Fin 1025) (i : Fin m) : ℤ := ∑ r, ((inc r i : ℕ) : ℤ)

/-- **The step of `_pack_form` before the packing**: a proposal of units, then `scale_pow2` if one is not 0. -/
noncomputable def rescale (M : ArithModel) {κ : Kind} {m : ℕ}
    (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025)) (H : PairMat κ m m) :
    Prog ((Fin m → ℤ) × PairMat κ m m) :=
  propose H >>= fun inc =>
    (open Classical in if ∃ i, units_of inc i ≠ 0 then
        scale_chunks M κ m (units_of inc) ((m + 32767) / 32768) (load H)
      else pure (load H)) >>= fun mem => pure (units_of inc, store κ m mem)

private lemma units_bound {m : ℕ} (inc : Fin 8 → Fin m → Fin 1025) (i : Fin m) :
    0 ≤ units_of inc i ∧ units_of inc i ≤ 8200 := by
  unfold units_of
  refine ⟨Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _, ?_⟩
  refine (Finset.sum_le_sum (g := fun _ => (1024 : ℤ)) fun r _ => ?_).trans (by simp)
  have := (inc r i).isLt
  omega

/-- A result of the step: either nothing was to do, or every word on and below the diagonal is `Done`. -/
private lemma rescale_cases (M : ArithModel) {κ : Kind} {m : ℕ}
    (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025)) (H : PairMat κ m m) (r : (Fin m → ℤ) × PairMat κ m m)
    (out : r ∈ rescale M propose H) :
    (∀ i, 0 ≤ r.1 i) ∧
    (((∀ i, r.1 i = 0) ∧ r.2 = H) ∨
      ((∃ i, r.1 i ≠ 0) ∧ ∃ mem, r.2 = store κ m mem ∧
        ∀ i j : Fin m, ∀ c < width (cxOf κ), j ≤ i → Done M (κ := κ) r.1 (load H) mem i j c)) := by
  obtain ⟨inc, -, mem, hmem, e⟩ := out
  obtain rfl : r = (units_of inc, store κ m mem) := e
  refine ⟨fun i => (units_bound inc i).1, ?_⟩
  dsimp only
  by_cases c : ∃ i, units_of inc i ≠ 0
  · rw [if_pos c] at hmem
    refine Or.inr ⟨c, mem, rfl, fun i j w hw ji => ?_⟩
    refine (chunks_spec M _ (units_bound inc) (load H) _ mem hmem).1 i j w hw ?_ ji
    have := i.isLt
    omega
  · rw [if_neg c] at hmem
    obtain rfl : mem = load H := hmem
    exact Or.inl ⟨fun i => by_contra fun h => c ⟨i, h⟩, store_load H⟩

/-- A finite word after the scaling is within `2^-1075` of the exact product. -/
private lemma scaled_close (M : ArithModel) {E : ℤ} {x y : Float64Val} (fx : x.IsFin) (s : Scaled M false E x y) :
    |y.val - x.val * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
  rcases (s.2 fx).2.2 with e | ⟨-, -, -, -, h⟩
  · rw [e, sub_self, abs_zero]; positivity
  · exact h

private lemma val_re {κ : Kind} (x : NumOf κ) : x.val.re = (part x 0).val := by
  cases κ with
  | real => exact Complex.ofReal_re _
  | complex => rfl

private lemma val_im {κ : Kind} (x : NumOf κ) :
    x.val.im = if width (cxOf κ) = 2 then (part x 1).val else 0 := by
  cases κ with
  | real => exact Complex.ofReal_im _
  | complex => rfl

/-- **`Rescales`** for the model of the step. -/
theorem rescales (M : ArithModel) {κ : Kind} {m : ℕ}
    (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025)) :
    eliminate_fronts.Rescales (rescale M propose) := by
  intro H r out
  obtain ⟨d0, cases⟩ := rescale_cases M propose H r out
  refine ⟨d0, fun zero => ?_, fun moved => ?_⟩
  · rcases cases with ⟨-, h⟩ | ⟨⟨i, hi⟩, -⟩
    · exact h
    · exact absurd (zero i) hi
  rcases cases with ⟨zero, -⟩ | ⟨-, mem, e2, done⟩
  · obtain ⟨i, hi⟩ := moved
    exact absurd (zero i) hi
  have w0 : 0 < width (cxOf κ) := width_pos _
  refine ⟨fun i => ?_, fun i j ji fin => ?_⟩
  · have h := (done i i 0 w0 le_rfl).1
    rwa [← two_mul] at h
  rw [e2] at fin ⊢
  have hi : ∀ c < width (cxOf κ), (mem (spot κ m i j c : ℕ)).IsFin := join_isFin _ fin.1
  have lo : ∀ c < width (cxOf κ), (mem ((half κ m + spot κ m i j c : ℕ) : ℤ)).IsFin := join_isFin _ fin.2
  have fins : ∀ c < width (cxOf κ), (part (H i j).hi c).IsFin ∧ (part (H i j).lo c).IsFin := by
    intro c hc
    obtain ⟨-, ⟨xf, -⟩, -, nf⟩ := done i j c hc ji
    rw [load_hi H i j c hc] at xf
    rw [load_lo H i j c hc] at nf
    exact ⟨xf, by_contra fun h => nf h (lo c hc)⟩
  have close : ∀ c < width (cxOf κ),
      |((mem (spot κ m i j c : ℕ)).val + (mem ((half κ m + spot κ m i j c : ℕ) : ℤ)).val)
        - ((part (H i j).hi c).val + (part (H i j).lo c).val) * (2 : ℝ) ^ (-r.1 i) * (2 : ℝ) ^ (-r.1 j)|
      ≤ (2 : ℝ) ^ (-1074 : ℤ) := by
    intro c hc
    obtain ⟨-, ⟨-, sc⟩, sl, -⟩ := done i j c hc ji
    rw [load_hi H i j c hc] at sc
    rw [load_lo H i j c hc] at sl
    have a := scaled_close M (fins c hc).1 sc
    have b := scaled_close M (fins c hc).2 sl
    have two : (2 : ℝ) ^ (-1074 : ℤ) = 2 ^ (-1075 : ℤ) + 2 ^ (-1075 : ℤ) := by
      rw [show (-1074 : ℤ) = -1075 + 1 by norm_num, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
    have pw : (2 : ℝ) ^ (-r.1 i + -r.1 j) = 2 ^ (-r.1 i) * 2 ^ (-r.1 j) := zpow_add₀ (by norm_num) _ _
    rw [two]
    rw [pw] at a b
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add a b))
    ring
  refine ⟨⟨part_isFin _ fun c hc => (fins c hc).1, part_isFin _ fun c hc => (fins c hc).2⟩, ?_, ?_⟩
  · have h := close 0 w0
    unfold PairOf.val store
    simp only [Complex.add_re, val_re]
    rw [part_join _ 0 w0, part_join _ 0 w0]
    exact h
  · unfold PairOf.val store
    simp only [Complex.add_im, val_im]
    split_ifs with two
    · have w1 : 1 < width (cxOf κ) := by omega
      rw [part_join _ 1 w1, part_join _ 1 w1]
      exact close 1 w1
    · simp

/-- **Imaginary words 0 on the diagonal stay 0.** -/
theorem rescale_imzero (M : ArithModel) {κ : Kind} {m : ℕ}
    (propose : PairMat κ m m → Prog (Fin 8 → Fin m → Fin 1025)) (H : PairMat κ m m) (r : (Fin m → ℤ) × PairMat κ m m)
    (out : r ∈ rescale M propose H) (i : Fin m) (zero : ImZero (H i i)) : ImZero (r.2 i i) := by
  obtain ⟨-, ⟨-, h⟩ | ⟨-, mem, e2, done⟩⟩ := rescale_cases M propose H r out
  · rw [h]; exact zero
  rw [e2]
  cases κ with
  | real => trivial
  | complex =>
    have one : (1 : ℕ) < width (cxOf .complex) := by decide
    obtain ⟨-, ⟨-, sc⟩, sl, -⟩ := done i i 1 one le_rfl
    rw [load_hi H i i 1 one] at sc
    rw [load_lo H i i 1 one] at sl
    have z : ∀ (x y : Float64Val) (E : ℤ), x = float64Zero → Scaled M false E x y → y = float64Zero := by
      intro x y E hx s
      have fx : x.IsFin := hx ▸ isFin_float64Zero
      obtain ⟨yf, yv, -⟩ := s.2 fx
      refine eq_of_isFin_val yf isFin_float64Zero ?_
      rw [yv, hx, val_float64Zero, zero_mul, rn_zero]
    exact ⟨z _ _ _ zero.1 sc, z _ _ _ zero.2 sl⟩

/-- The step has a result with data that are not zero and that are scaled: the matrix `(1)` with the unit 1 more. -/
example (M : ArithModel) : ∃ r, r ∈ rescale M (κ := .real) (m := 1)
    (fun _ => pure fun t _ => if t = 0 then 1 else 0) (fun _ _ => ⟨float64One, float64Zero⟩) ∧ r.1 0 = 1 := by
  set H : PairMat .real 1 1 := fun _ _ => ⟨float64One, float64Zero⟩ with hH
  set inc : Fin 8 → Fin 1 → Fin 1025 := fun t _ => if t = 0 then 1 else 0 with hinc
  have d1 : units_of inc = fun _ => 1 := by
    funext i
    simp [units_of, hinc, Fin.sum_univ_succ]
  have moved : ∃ i, units_of inc i ≠ 0 := ⟨0, by rw [d1]; norm_num⟩
  have run : ∃ mem, mem ∈ scale_chunks M .real 1 (units_of inc) 1 (load H) := by
    set C := chunk .real 1 (units_of inc) 0 with hC
    obtain ⟨⟨after, changes⟩, out⟩ := arith.kernels.front_kernels.scale_pow2_kernel.exists_result M C (blocks C)
      (load H)
    have only : ∀ a b, C.Counted a b → a = 0 ∧ b = 0 := by
      intro a b h
      have := chunk_counted h
      omega
    have noMark : ¬ FaultWord.Mark changes := by
      have con := arith.kernels.front_kernels.scale_pow2_kernel.contract M C (blocks C) (load H) after changes rfl
        (fun a b h => by
          obtain ⟨rfl, rfl⟩ := only a b h
          have e := chunk_exp (κ := .real) (m := 1) (d := units_of inc) (t := 0) (a := 0) (b := 0) 0 0 rfl rfl
          rw [hC, e, d1]; norm_num)
        (fun a b a' b' h h' _ => by
          obtain ⟨rfl, rfl⟩ := only a b h
          obtain ⟨rfl, rfl⟩ := only a' b' h'
          exact ⟨rfl, rfl⟩)
        (fun lo hlo a b a' b' c c' h h' hc hc' e => by
          obtain ⟨rfl, rfl⟩ := only a b h
          obtain ⟨rfl, rfl⟩ := only a' b' h'
          have l : lo = ((half .real 1 + spot .real 1 (0 * 32768) 0 0 : ℕ) : ℤ) := (Option.some.inj hlo).symm
          rw [l, hC, chunk_hi, chunk_lo] at e
          change c < 1 at hc
          change c' < 1 at hc'
          have e' := Int.ofNat_inj.1 e
          have h0 : half .real 1 = 1 := rfl
          have s0 : ∀ x, spot .real 1 0 0 x = x := fun x => by
            change (0 * 1 + 0) * 1 + x = x
            omega
          rw [Nat.zero_mul, Nat.zero_add, s0, s0, h0] at e'
          omega) out
      rw [con.2.1]
      rintro ⟨a, b, h, bad⟩
      obtain ⟨rfl, rfl⟩ := only a b h
      have e : C.exp 0 0 = -2 := by
        have e := chunk_exp (κ := .real) (m := 1) (d := units_of inc) (t := 0) (a := 0) (b := 0) 0 0 rfl rfl
        rw [hC, e, d1]; norm_num
      rcases bad with big | ⟨c, hc, bad⟩
      · rw [e] at big; norm_num at big
      have c0 : c = 0 := by
        change c < 1 at hc
        omega
      subst c0
      have A : load H (C.hi + C.place 0 0 0) = float64One := by
        rw [hC, chunk_hi]
        exact load_hi H 0 0 0 (by decide)
      have B : ∀ lo, C.lo = some lo → load H (lo + C.place 0 0 0) = float64Zero := by
        intro lo hlo
        have l : lo = ((half .real 1 + spot .real 1 (0 * 32768) 0 0 : ℕ) : ℤ) := (Option.some.inj hlo).symm
        rw [l, hC, chunk_lo]
        exact load_lo H 0 0 0 (by decide)
      have p : ∀ k : ℤ, -1022 ≤ k → k ≤ 1023 → (NSOrbit.Rnd2aDefs.pow2i k).IsFin ∧
          (NSOrbit.Rnd2aDefs.pow2i k).val = (2 : ℝ) ^ k := fun k h1 h2 => by
        rw [NSOrbit.Rnd2aDefs.pow2i_eq k h1 h2]; exact ⟨trivial, rfl⟩
      have prod : ∀ (x : Float64Val) (k : ℤ) (v : ℝ), x.IsFin → -1022 ≤ k → k ≤ 1023 → IsFloat64 v →
          x.val * (2 : ℝ) ^ k = v → (M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i k)).IsFin ∧
            (M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i k)).val = v := by
        intro x k v fx h1 h2 fv e
        have q := p k h1 h2
        have r : M.rn (x.val * (NSOrbit.Rnd2aDefs.pow2i k).val) = v := by
          rw [q.2, e]; exact rn_of_unbounded M fv.1
        have f : (M.mul_rn x (NSOrbit.Rnd2aDefs.pow2i k)).IsFin :=
          (mul_rn_isFin_iff M).2 ⟨fx, q.1, by rw [r]; exact fv.2⟩
        exact ⟨f, (mul_rn_val M f).trans r⟩
      have f4 : IsFloat64 ((2 : ℝ) ^ (-2 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
      have y := prod float64One (-2) _ trivial (by norm_num) (by norm_num) f4
        (by rw [val_float64One, one_mul])
      have back := prod _ 2 1 y.1 (by norm_num) (by norm_num) isFloat64_one
        (by rw [y.2, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num)
      have feq : ∀ a b : Float64Val, a.IsFin → b.IsFin → a.val = b.val → NSOrbit.Rnd2aDefs.fEq a b := by
        intro a b fa fb h
        rw [eq_of_isFin_val fa fb h]
        obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fb
        rfl
      rcases bad with high | ⟨lo, hlo, lost⟩
      · rw [e, A] at high
        rcases high with high | lost
        · refine high ?_
          have big : |(10 : ℝ) ^ 300| ≤ omegaMax := by
            rw [abs_of_nonneg (by positivity)]
            have h : (10 : ℝ) ^ 300 ≤ 2 ^ 1000 := by
              calc (10 : ℝ) ^ 300 = (10 ^ 3) ^ 100 := by rw [← pow_mul]
                _ ≤ (2 ^ 10) ^ 100 := pow_le_pow_left₀ (by positivity) (by norm_num) _
                _ = 2 ^ 1000 := by rw [← pow_mul]
            refine h.trans (le_trans ?_ (two_zpow_le_omegaMax (e := 1000) (by norm_num)))
            rw [show (1000 : ℤ) = ((1000 : ℕ) : ℤ) by norm_num, zpow_natCast]
          have l := lit_val M big
          have one : (1 : ℝ) ≤ (lit M (10 ^ 300)).val := by
            rw [l.2]; exact le_rn_of_le M isFloat64Unbounded_one (one_le_pow₀ (by norm_num))
          have small : (M.mul_rn float64One (NSOrbit.Rnd2aDefs.pow2i (-2))).abs.val < 1 := by
            rw [val_abs, y.2]; norm_num
          have fa : (M.mul_rn float64One (NSOrbit.Rnd2aDefs.pow2i (-2))).abs.IsFin := isFin_abs_iff.2 y.1
          obtain ⟨a, ha, ea⟩ := exists_finite_of_isFin fa
          obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin l.1
          rw [ea] at small ⊢
          rw [eb] at one ⊢
          exact lt_of_lt_of_le small one
        · refine lost.1 (feq _ _ ?_ trivial ?_)
          · rw [neg_neg]; exact back.1
          · rw [neg_neg, val_float64One]; exact back.2
      · rw [e, B lo hlo] at lost
        have z := prod float64Zero (-2) 0 trivial (by norm_num) (by norm_num) isFloat64_zero
          (by rw [val_float64Zero, zero_mul])
        have zb := prod _ 2 0 z.1 (by norm_num) (by norm_num) isFloat64_zero (by rw [z.2, zero_mul])
        refine lost.1 (feq _ _ ?_ trivial ?_)
        · rw [neg_neg]; exact zb.1
        · rw [neg_neg, val_float64Zero]; exact zb.2
    exact ⟨after, load H, rfl, (after, changes), out, (), noMark, rfl⟩
  obtain ⟨mem, hmem⟩ := run
  refine ⟨(units_of inc, store .real 1 mem), ⟨inc, rfl, mem, ?_, rfl⟩, by rw [d1]⟩
  rw [if_pos moved]
  exact hmem

#print axioms rescales
#print axioms rescale_imzero

end elimination.gap_gather
