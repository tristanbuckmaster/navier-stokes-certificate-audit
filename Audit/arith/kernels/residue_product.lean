import Audit.Common.Float
import Audit.Common.Prog
import Audit.arith.kernels.exact_arith
import Mathlib.Tactic.IrreducibleDef

/-!
# `arith/kernels/residue_product.cu`: exact matrix products through remainders modulo small numbers

Page: `residue_product.md`. For each function of the page: a definition that follows its steps, and one theorem
`name.contract` with all that the page concludes. `M` is the rounded arithmetic of the card. Only the functions of
`LEAN_SCOPE.md` have Lean: the functions `rp_...` that start a kernel only pass it on (their facts on the threads stand on the
page, and the contracts of the kernels have them as hypotheses).

The list `#print axioms` at the end names the contracts.

**What the model takes for granted** (standing assumptions; none of them is proved here):
- integer operations on 32 and 128 bits are exact modulo the size of the word; `__dp4a` adds the four products of the
  bytes; `__umulhi` gives the upper word of a product;
- `__dsqrt_ru` rounds the root upwards (`dsqrt_ru`); `rint` and `__double2ll_rn` round to the nearest whole number,
  ties to the even one; `pow2i` and the loads of bytes (little-endian) do not round;
- a kernel is a function of the arrays before the call, or the set `Prog` of the arrays that agree with all writes of
  all threads (`Written`). A thread reads an array at a place only where no other thread writes (the layouts in the
  contracts make this so). Atomic `or` on the fault word: the bit is set if some thread sets it;
- the 32-bit counters of the loops and of the thread numbers do not wrap, since all lengths are below `2^31`
  (page, `row_square_sum`, Assumes). The model counts with unbounded numbers.

`__double2ll_rn` of a number that is not finite is given some value here; no contract reads it.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.exact_arith
open scoped BigOperators Classical Int

namespace arith.kernels.residue_product

/-! ## Operations that the shared files do not have -/

/-- The number `z` as a stored number; not a number if `z` is not a 64-bit number. -/
noncomputable def exactly (z : ℝ) : Float64Val := if h : IsFloat64 z then .finite z h else .nan

/-- The whole number nearest to `x`, ties to the even one. -/
noncomputable def rintZ (x : ℝ) : ℤ :=
  if Int.fract x < 1 / 2 then ⌊x⌋ else if 1 / 2 < Int.fract x then ⌊x⌋ + 1
  else if Even ⌊x⌋ then ⌊x⌋ else ⌊x⌋ + 1

/-- `rint` of the card. -/
noncomputable def rint : Float64Val → Float64Val
  | .finite x _ => exactly (rintZ x)
  | v => v

/-- `pow2i`, `exact_arith.cuh` line 27: the number whose upper word is `(e + 1023) << 20` and whose lower word is 0.
It is `2^e` for `-1022 ≤ e ≤ 1023`. -/
noncomputable def pow2i (e : ℤ) : Float64Val :=
  let b := (e + 1023) % 4096
  let E := b % 2048
  if E = 0 then float64Zero else if E = 2047 then (if b < 2048 then .posInf else .negInf)
  else if b < 2048 then exactly (2 ^ (E - 1023)) else (exactly (2 ^ (E - 1023))).neg

/-- `__dsqrt_ru`: the root, rounded upwards. -/
noncomputable def dsqrt_ru (M : ArithModel) : Float64Val → Float64Val
  | .finite x _ => if 0 ≤ x then roundRUVal M.ru M.ru_mem (Real.sqrt x) else .nan
  | .posInf => .posInf
  | _ => .nan

/-- `__double2ll_rn`: the nearest whole number, cut to the signed 64-bit range. -/
noncomputable def double2ll : Float64Val → ℤ
  | .finite x _ => max (-(2 : ℤ) ^ 63) (min ((2 : ℤ) ^ 63 - 1) (rintZ x))
  | .posInf => (2 : ℤ) ^ 63 - 1
  | _ => -(2 : ℤ) ^ 63

/-- `__umulhi`: the upper 32 bits of the product of two unsigned words. -/
def umulhi (x y : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (x.toNat * y.toNat / 2 ^ 32)

/-- Byte `e` of a word; byte 0 is the lowest. -/
def byte (w : BitVec 32) (e : ℕ) : BitVec 8 := w.extractLsb' (8 * e) 8

/-- `__dp4a` of unsigned words: `c` plus the four products of the bytes of `a` and `b`. -/
def dp4a (a b c : BitVec 32) : BitVec 32 :=
  c + BitVec.ofNat 32 (∑ e ∈ Finset.range 4, (byte a e).toNat * (byte b e).toNat)

/-- `after` is `before` after all the writes: at a written place stands one of the numbers written there, every other
place is unchanged. -/
def Written {β : Type} (writes : List (ℤ × β)) (before after : ℤ → β) : Prop :=
  ∀ x, (x, after x) ∈ writes ∨ (after x = before x ∧ ∀ v, (x, v) ∉ writes)

theorem exists_written {β : Type} (writes : List (ℤ × β)) (before : ℤ → β) : ∃ after, Written writes before after := by
  refine ⟨fun x => if h : ∃ v, (x, v) ∈ writes then h.choose else before x, fun x => ?_⟩
  by_cases h : ∃ v, (x, v) ∈ writes
  · left; simp only [dif_pos h]; exact h.choose_spec
  · right; exact ⟨by simp only [dif_neg h], fun v hv => h ⟨v, hv⟩⟩

/-- A place that is written, always with the same number, holds that number. -/
theorem Written.eq {β : Type} {writes : List (ℤ × β)} {before after : ℤ → β} (w : Written writes before after)
    {x : ℤ} {v : β} (mem : (x, v) ∈ writes) (one : ∀ v', (x, v') ∈ writes → v' = v) : after x = v := by
  rcases w x with h | ⟨-, h⟩
  · exact one _ h
  · exact absurd mem (h v)

/-- A place that no thread writes is unchanged. -/
theorem Written.unchanged {β : Type} {writes : List (ℤ × β)} {before after : ℤ → β} (w : Written writes before after)
    {x : ℤ} (no : ∀ v, (x, v) ∉ writes) : after x = before x := by
  rcases w x with h | ⟨h, -⟩
  · exact absurd h (no _)
  · exact h

/-! ## Small facts that others may use -/

/-- `pow2i e` is `2^e` in the range of the normal numbers. -/
lemma pow2i_val {e : ℤ} (low : -1022 ≤ e) (high : e ≤ 1023) : (pow2i e).IsFin ∧ (pow2i e).val = (2 : ℝ) ^ e := by
  have b : (e + 1023) % 4096 = e + 1023 := Int.emod_eq_of_lt (by omega) (by omega)
  have E : (e + 1023) % 2048 = e + 1023 := Int.emod_eq_of_lt (by omega) (by omega)
  have fl : IsFloat64 ((2 : ℝ) ^ e) := isFloat64_zpow (by omega) high
  unfold pow2i
  simp only [b, E]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show e + 1023 - 1023 = e by ring]
  unfold exactly; rw [dif_pos fl]
  exact ⟨trivial, rfl⟩

/-- A finite number that is not 0 is at least the smallest subnormal number. -/
lemma etaMin_le_abs {x : Float64Val} (fin : x.IsFin) (ne : x.val ≠ 0) : etaMin ≤ |x.val| := by
  obtain ⟨m, e, -, low, h⟩ := (isFloat64_val fin).1
  have m0 : m ≠ 0 := fun h0 => ne (by rw [h, h0]; simp)
  have one : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs m0
  rw [h, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity), etaMin_eq]
  calc (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) low
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(m : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right one (by positivity)

/-- Rounding upwards keeps a number that is not negative so. -/
lemma nonNegOrInf_roundRU (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) : NonNegOrInf (roundRUVal M.ru M.ru_mem x) := by
  unfold roundRUVal
  split_ifs with h1 h2
  · exact ⟨by simp, fun _ => ru_nonneg M hx⟩
  · exact ⟨by simp, fun h => h.elim⟩
  · refine absurd ?_ h1
    rw [abs_of_nonneg (ru_nonneg M hx)]
    exact M.ru_least x _ isFloat64Unbounded_omegaMax (le_of_not_gt h2)

/-- The root of a sum of squares, rounded upwards. -/
lemma dsqrt_ru_spec (M : ArithModel) {x : Float64Val} (h : NonNegOrInf x) :
    NonNegOrInf (dsqrt_ru M x) ∧ ((dsqrt_ru M x).IsFin → x.IsFin ∧ Real.sqrt x.val ≤ (dsqrt_ru M x).val) := by
  cases x with
  | finite v hv =>
    have v0 : 0 ≤ v := h.2 trivial
    simp only [dsqrt_ru, if_pos v0]
    exact ⟨nonNegOrInf_roundRU M (Real.sqrt_nonneg _), fun fin => ⟨trivial, le_roundRUVal_val M fin⟩⟩
  | posInf => exact ⟨⟨by simp [dsqrt_ru], fun f => f.elim⟩, fun f => f.elim⟩
  | negInf => exact absurd rfl h.1
  | nan => exact ⟨⟨by simp [dsqrt_ru], fun f => f.elim⟩, fun f => f.elim⟩

/-- Rounding to nearest takes a whole number to a whole number. -/
lemma rn_intCast (M : ArithModel) (z : ℤ) : ∃ w : ℤ, M.rn z = w := by
  by_cases h : |z| ≤ 2 ^ 53 - 1
  · exact ⟨z, rn_of_isFloat64 M (isFloat64_int h)⟩
  · have hz : (2 : ℤ) ^ 53 ≤ |z| := by omega
    have hz' : (2 : ℝ) ^ (53 : ℤ) ≤ |(z : ℝ)| := by exact_mod_cast hz
    refine exists_int_of_two_pow_52_le (M.rn_mem _) ?_
    rw [← rn_abs M]
    calc (2 : ℝ) ^ (52 : ℤ) ≤ 2 ^ (53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = M.rn (2 ^ (53 : ℤ)) := (rn_of_isFloat64 M (isFloat64_zpow (by norm_num) (by norm_num))).symm
      _ ≤ M.rn |(z : ℝ)| := rn_mono M hz'

/-! ## The plan -/

/-- `ModPlan`, lines 18-31. Only the first `n_mod` moduli and the first `n_digits` digits are used. -/
structure ModPlan where
  n_mod : ℕ
  n_chan : ℕ
  n_digits : ℕ
  n_words : ℕ
  modulus : ℕ → ℕ
  magic : ℕ → BitVec 32
  kind : ℕ → ℕ
  chan0 : ℕ → ℕ
  byte_w : ℕ → ℕ → BitVec 32
  byte_w_j : ℕ → ℕ → BitVec 32
  off_re : ℕ → BitVec 32
  off_plus : ℕ → BitVec 32
  off_minus : ℕ → BitVec 32
  crt_re : ℕ → ℕ → Float64Val
  crt_im : ℕ → ℕ → Float64Val
  prod_digits : ℕ → Float64Val
  quot1 : Float64Val
  quot2 : Float64Val
  quot3 : Float64Val

/-- The product `P` of the moduli. -/
def plan_product (basis : ModPlan) : ℕ := ∏ m ∈ Finset.range basis.n_mod, basis.modulus m

/-- Real numbers in one entry: 1, or 2 for a complex matrix (`CX + 1`). -/
def parts (cx : Bool) : ℕ := if cx then 2 else 1

/-- Channels that a modulus of kind `kind` uses, as the code does. -/
def n_channels (cx : Bool) (kind : ℕ) : ℕ := if cx then (if kind = 1 then 2 else 3) else 1

/-- Digit `l` of `w` to the base `2^38`. -/
def digit38 (w l : ℕ) : ℕ := w / 2 ^ (38 * l) % 2 ^ 38

/-! ## `nearest_int128` -/

/-- `nearest_int128`, lines 49-60. Returns the word `v` and the two numbers `rest` and `y`. -/
noncomputable irreducible_def nearest_int128 (M : ArithModel) (x f : Float64Val) : BitVec 128 × Float64Val × Float64Val :=
  let q := M.mul_rn x f
  let y := rint q
  let rest := M.sub_rn q y
  let rest := if Float64Val.lt q.abs (pow2i (-400)) ∧ x ≠ float64Zero then pow2i (-400) else rest
  let y1 := rint (M.mul_rn y (pow2i (-63)))
  let y0 := M.fma_rn y1.neg (pow2i 63) y
  let v := (BitVec.ofInt 128 (double2ll y1) <<< 63) + BitVec.ofInt 128 (double2ll y0)
  (v, rest, y)

/-- The whole number nearest to `x` is at most `1/2` away. -/
lemma rintZ_abs_sub (x : ℝ) : |x - rintZ x| ≤ 1 / 2 := by
  have f0 := Int.fract_nonneg x
  have f1 := Int.fract_lt_one x
  have e : x - (⌊x⌋ : ℝ) = Int.fract x := Int.self_sub_floor x
  unfold rintZ
  split_ifs <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

/-- A whole number is its own nearest whole number. -/
lemma rintZ_intCast (z : ℤ) : rintZ (z : ℝ) = z := by
  unfold rintZ; rw [Int.fract_intCast, if_pos (by norm_num), Int.floor_intCast]

/-- 0 is not nearer to `x` than the nearest whole number. -/
lemma abs_sub_rintZ_le (x : ℝ) : |x - rintZ x| ≤ |x| := by
  by_cases h : rintZ x = 0
  · rw [h]; simp
  · have one : (1 : ℝ) ≤ |(rintZ x : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have a := rintZ_abs_sub x
    have := abs_sub_abs_le_abs_sub (rintZ x : ℝ) x
    rw [abs_sub_comm] at this
    linarith

/-- Below `1/2` the nearest whole number is 0. -/
lemma rintZ_small {x : ℝ} (h : |x| < 1 / 2) : rintZ x = 0 := by
  have a := abs_sub_rintZ_le x
  have b := abs_sub_abs_le_abs_sub (rintZ x : ℝ) x
  rw [abs_sub_comm] at b
  have c : |(rintZ x : ℝ)| < 1 := by linarith
  have d : |rintZ x| < 1 := by exact_mod_cast c
  exact Int.abs_lt_one_iff.1 d

/-- Rounding to a whole number keeps a whole bound. -/
lemma abs_rintZ_le {x : ℝ} {n : ℤ} (h : |x| ≤ n) : |rintZ x| ≤ n := by
  have a := rintZ_abs_sub x
  have b := abs_sub_abs_le_abs_sub (rintZ x : ℝ) x
  rw [abs_sub_comm] at b
  have c : ((|rintZ x| : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have d : |rintZ x| < n + 1 := by exact_mod_cast c
  omega

/-- The difference of a 64-bit number and its nearest whole number is a 64-bit number. -/
lemma isFloat64_sub_rintZ {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (x - rintZ x) := by
  obtain ⟨m, e, hm, low, h⟩ := hx.1
  by_cases c : 0 ≤ e
  · have w : x = ((m * 2 ^ e.toNat : ℤ) : ℝ) := by
      push_cast; rw [h, ← zpow_natCast, Int.toNat_of_nonneg c]
    have z : x - rintZ x = 0 := by rw [w, rintZ_intCast, sub_self]
    rw [z]; simpa using isFloat64_int (n := 0) (by norm_num)
  · have two : (2 : ℝ) ^ (-e).toNat * 2 ^ e = 1 := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]; simp
    have eq : x - rintZ x = ((m - rintZ x * 2 ^ (-e).toNat : ℤ) : ℝ) * 2 ^ e := by
      push_cast; rw [sub_mul, mul_assoc, two, mul_one, ← h]
    have kb : |m - rintZ x * 2 ^ (-e).toNat| ≤ |m| := by
      have a := abs_sub_rintZ_le x
      have b : |x| = |(m : ℝ)| * |(2 : ℝ) ^ e| := by rw [← abs_mul, ← h]
      rw [eq, b, abs_mul] at a
      have := le_of_mul_le_mul_right a (show (0 : ℝ) < |(2 : ℝ) ^ e| by positivity)
      exact_mod_cast this
    rw [eq]; exact isFloat64_dyadic (le_trans kb hm) low (by omega)

/-- So the nearest whole number of a 64-bit number is one. -/
lemma isFloat64_rintZ {x : ℝ} (hx : IsFloat64 x) : IsFloat64 (rintZ x : ℝ) := by
  by_cases h : (2 : ℝ) ^ (52 : ℤ) ≤ |x|
  · obtain ⟨n, rfl⟩ := exists_int_of_two_pow_52_le hx.1 h
    rwa [rintZ_intCast]
  · refine isFloat64_int ?_
    have b : |x| ≤ ((2 ^ 52 : ℤ) : ℝ) := by
      have := (not_le.1 h).le
      norm_num at this ⊢
      exact this
    have := abs_rintZ_le b
    omega

/-- `rint` of a finite number. -/
lemma rint_finite {v : ℝ} (hv : IsFloat64 v) : rint (.finite v hv) = .finite (rintZ v) (isFloat64_rintZ hv) := by
  change exactly (rintZ v) = _
  unfold exactly; rw [dif_pos]

/-- `x 2^t` (either sign) is exact, unless it is below the normal range. -/
lemma scaled_or_tiny {x f : ℝ} {t : ℤ} (hx : IsFloat64 x) (hf : |f| = (2 : ℝ) ^ t) :
    IsFloat64Unbounded (x * f) ∨ |x * f| ≤ (2 : ℝ) ^ (-1021 : ℤ) := by
  obtain ⟨m, e, hm, low, h⟩ := hx.1
  by_cases c : -1074 ≤ e + t
  · left
    rcases (abs_eq (by positivity)).1 hf with k | k
    · exact ⟨m, e + t, hm, c, by rw [h, k, zpow_add₀ (two_ne_zero)]; ring⟩
    · exact ⟨-m, e + t, by rwa [abs_neg], c, by rw [h, k, zpow_add₀ (two_ne_zero)]; push_cast; ring⟩
  · right
    have mb : |(m : ℝ)| ≤ (2 : ℝ) ^ (53 : ℤ) := by
      have : |m| ≤ 2 ^ 53 := by omega
      exact_mod_cast this
    rw [abs_mul, hf, h, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ e by positivity), mul_assoc,
      ← zpow_add₀ (two_ne_zero)]
    calc |(m : ℝ)| * 2 ^ (e + t) ≤ 2 ^ (53 : ℤ) * 2 ^ (-1074 : ℤ) :=
          mul_le_mul mb (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      _ = 2 ^ (-1021 : ℤ) := by rw [← zpow_add₀ (two_ne_zero)]; norm_num

/-- Page, `nearest_int128`, conclusions 1 to 3. `f = ±2^t`. Stronger than the page in one point: `y` is the whole number
nearest to `x f`, ties to even. -/
theorem nearest_int128.contract (M : ArithModel) {x f : Float64Val} {t : ℤ} {v : BitVec 128} {rest y : Float64Val}
    (t_low : -1022 ≤ t) (t_high : t ≤ 1023) (f_fin : f.IsFin) (f_val : |f.val| = (2 : ℝ) ^ t)
    (out : nearest_int128 M x f = (v, rest, y)) :
    (y.IsFin → |y.val| ≤ 2 ^ 124 →
      x.IsFin ∧ y.val = rintZ (x.val * f.val) ∧ v = BitVec.ofInt 128 (rintZ (x.val * f.val)) ∧ rest.IsFin ∧
      |x.val * f.val - rintZ (x.val * f.val)| ≤ |rest.val| ∧ |rest.val| ≤ 1 / 2 ∧
      (rest.val = 0 → x.val * f.val = rintZ (x.val * f.val))) ∧
    (x.IsFin → |x.val * f.val| ≤ 2 ^ 124 → y.IsFin ∧ |y.val| ≤ 2 ^ 124) ∧
    (¬x.IsFin ∨ ¬(M.mul_rn x f).IsFin → ¬y.IsFin ∧ rest = .nan) := by
  rw [nearest_int128_def] at out
  simp only [Prod.mk.injEq] at out
  obtain ⟨hv, hrest, hy⟩ := out
  obtain ⟨p4f, p4v⟩ := pow2i_val (e := -400) (by norm_num) (by norm_num)
  have omega_big : ∀ z : ℝ, |z| ≤ 2 ^ (124 : ℕ) → |z| ≤ omegaMax := fun z h => by
    refine le_omegaMax_of_le_two_zpow (le_trans h ?_)
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have tiny_small : (2 : ℝ) ^ (-1021 : ℤ) < 2 ^ (-400 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have small_half : (2 : ℝ) ^ (-400 : ℤ) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have pos4 : (0 : ℝ) < 2 ^ (-400 : ℤ) := by positivity
  refine ⟨fun yfin ybig => ?_, fun xfin xbig => ?_, fun bad => ?_⟩
  · have qfin : (M.mul_rn x f).IsFin := by
      rw [← hy] at yfin
      cases hc : M.mul_rn x f with
      | finite v h => trivial
      | posInf => rw [hc] at yfin; exact yfin.elim
      | negInf => rw [hc] at yfin; exact yfin.elim
      | nan => rw [hc] at yfin; exact yfin.elim
    have xfin := (mul_rn_isFin_args M qfin).1
    have qval := mul_rn_val M qfin
    obtain ⟨q, qh, hq⟩ := exists_finite_of_isFin qfin
    rw [hq] at hv hrest hy qval
    change q = M.rn (x.val * f.val) at qval
    rw [rint_finite qh] at hv hrest hy
    have two_cases : q = x.val * f.val ∨
        (|q| ≤ (2 : ℝ) ^ (-1021 : ℤ) ∧ |x.val * f.val| ≤ (2 : ℝ) ^ (-1021 : ℤ)) := by
      rcases scaled_or_tiny (isFloat64_val xfin) f_val with h | h
      · exact Or.inl (qval.trans (rn_of_unbounded M h))
      · refine Or.inr ⟨?_, h⟩
        rw [qval]
        exact abs_rn_le_of_abs_le M (isFloat64_zpow (by norm_num) (by norm_num)).1 h
    have same : rintZ q = rintZ (x.val * f.val) := by
      rcases two_cases with h | ⟨h1, h2⟩
      · rw [h]
      · have half := lt_trans tiny_small small_half
        rw [rintZ_small (lt_of_le_of_lt h1 half), rintZ_small (lt_of_le_of_lt h2 half)]
    have yval : y.val = rintZ q := by rw [← hy]; rfl
    have Ybig : |rintZ q| ≤ 2 ^ 124 := by
      rw [yval] at ybig
      exact_mod_cast ybig
    refine ⟨xfin, by rw [yval, same], ?_, ?_⟩
    · -- the word
      set Y : ℤ := rintZ q with hY
      have Yfl : IsFloat64 (Y : ℝ) := isFloat64_rintZ qh
      obtain ⟨mf, mv⟩ := pow2i_val (e := -63) (by norm_num) (by norm_num)
      obtain ⟨m63, m63h, hm63⟩ := exists_finite_of_isFin mf
      have m63v : m63 = (2 : ℝ) ^ (-63 : ℤ) := by rw [hm63] at mv; exact mv
      obtain ⟨pf, pv⟩ := pow2i_val (e := 63) (by norm_num) (by norm_num)
      obtain ⟨p63, p63h, hp63⟩ := exists_finite_of_isFin pf
      have p63v : p63 = (2 : ℝ) ^ (63 : ℤ) := by rw [hp63] at pv; exact pv
      set s : ℝ := (Y : ℝ) * (2 : ℝ) ^ (-63 : ℤ) with hs
      have sun : IsFloat64Unbounded s := by
        have af : |(2 : ℝ) ^ (-63 : ℤ)| = 2 ^ (-63 : ℤ) := abs_of_pos (by positivity)
        rcases scaled_or_tiny Yfl af with h | h
        · exact h
        by_cases Y0 : Y = 0
        · rw [hs, Y0]; simpa using (isFloat64_int (n := 0) (by norm_num)).1
        · exfalso
          have one : (1 : ℝ) ≤ |(Y : ℝ)| := by exact_mod_cast Int.one_le_abs Y0
          rw [abs_mul, af] at h
          have le : (2 : ℝ) ^ (-63 : ℤ) ≤ 2 ^ (-1021 : ℤ) :=
            le_trans (le_mul_of_one_le_left (by positivity) one) h
          exact absurd le (not_le.2 (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
      have sbig : |s| ≤ ((2 ^ 61 : ℤ) : ℝ) := by
        have Yb : |(Y : ℝ)| ≤ 2 ^ 124 := by exact_mod_cast Ybig
        rw [hs, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-63 : ℤ) by positivity)]
        refine le_trans (mul_le_mul_of_nonneg_right Yb (by positivity)) ?_
        rw [zpow_neg, show (63 : ℤ) = ((63 : ℕ) : ℤ) by norm_num, zpow_natCast]
        norm_num
      have sfl : IsFloat64 s := ⟨sun, omega_big s (le_trans sbig (by norm_num))⟩
      have y1 : rint (M.mul_rn (.finite (Y : ℝ) Yfl) (pow2i (-63))) = .finite (rintZ s) (isFloat64_rintZ sfl) := by
        have m : M.mul_rn (.finite (Y : ℝ) Yfl) (pow2i (-63)) = .finite s sfl := by
          rw [hm63, mul_rn_finite M (a := .finite _ Yfl) (b := .finite _ m63h) trivial trivial,
            ← roundRNVal_eq_self M sfl]
          change roundRNVal M.rn M.rn_mem ((Y : ℝ) * m63) = _
          rw [m63v]
        rw [m, rint_finite]
      set Z : ℤ := rintZ s with hZ
      have Zbig : |Z| ≤ 2 ^ 61 := abs_rintZ_le sbig
      have rem : ((Y - Z * 2 ^ 63 : ℤ) : ℝ) = (s - Z) * (2 : ℝ) ^ (63 : ℕ) := by
        have one : (2 : ℝ) ^ (-63 : ℤ) * 2 ^ (63 : ℕ) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero)]; simp
        rw [sub_mul, hs, mul_assoc, one, mul_one]
        push_cast
        ring
      have rem_big : |Y - Z * 2 ^ 63| ≤ 2 ^ 62 := by
        have h := rintZ_abs_sub s
        rw [← hZ] at h
        have : |((Y - Z * 2 ^ 63 : ℤ) : ℝ)| ≤ ((2 ^ 62 : ℤ) : ℝ) := by
          rw [rem, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (63 : ℕ) by positivity)]
          refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
          norm_num
        exact_mod_cast this
      have rfl_ : IsFloat64 ((Y - Z * 2 ^ 63 : ℤ) : ℝ) := by
        refine ⟨?_, omega_big _ ?_⟩
        · obtain ⟨m, e, hm, low, h⟩ := (isFloat64_sub_rintZ sfl).1
          rw [← hZ] at h
          refine ⟨m, e + 63, hm, by omega, ?_⟩
          rw [rem, h, zpow_add₀ (two_ne_zero), mul_assoc]
          norm_num
        · have : |((Y - Z * 2 ^ 63 : ℤ) : ℝ)| ≤ ((2 ^ 62 : ℤ) : ℝ) := by exact_mod_cast rem_big
          exact le_trans this (by norm_num)
      have y0 : M.fma_rn (Float64Val.finite (Z : ℝ) (isFloat64_rintZ sfl)).neg (pow2i 63) (.finite (Y : ℝ) Yfl) =
          .finite _ rfl_ := by
        rw [hp63, fma_rn_finite M (a := (Float64Val.finite (Z : ℝ) (isFloat64_rintZ sfl)).neg)
          (b := .finite _ p63h) (c := .finite _ Yfl) (isFin_neg_iff.2 trivial) trivial trivial,
          ← roundRNVal_eq_self M rfl_, val_neg]
        congr 1
        change -(Z : ℝ) * p63 + (Y : ℝ) = _
        rw [p63v, show (63 : ℤ) = ((63 : ℕ) : ℤ) by norm_num, zpow_natCast]
        push_cast
        ring
      rw [← same, ← hv, y1, y0]
      have l1 : double2ll (.finite (Z : ℝ) (isFloat64_rintZ sfl)) = Z := by
        simp only [double2ll, rintZ_intCast]
        have := abs_le.1 Zbig
        omega
      have l0 : double2ll (.finite _ rfl_) = Y - Z * 2 ^ 63 := by
        simp only [double2ll, rintZ_intCast]
        have := abs_le.1 rem_big
        omega
      rw [l1, l0, BitVec.shiftLeft_eq_mul_twoPow,
        show BitVec.twoPow 128 63 = BitVec.ofInt 128 (2 ^ 63) by decide, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
      congr 1
      ring
    · -- the rest
      have dfl := isFloat64_sub_rintZ qh
      have r0 : M.sub_rn (.finite q qh) (.finite (rintZ q : ℝ) (isFloat64_rintZ qh)) = .finite _ dfl := by
        rw [sub_rn_finite M (a := .finite _ qh) (b := .finite _ (isFloat64_rintZ qh)) trivial trivial,
          ← roundRNVal_eq_self M dfl]
        rfl
      rw [r0] at hrest
      obtain ⟨p4, p4h, hp4⟩ := exists_finite_of_isFin p4f
      have p4e : p4 = (2 : ℝ) ^ (-400 : ℤ) := by rw [hp4] at p4v; exact p4v
      have cond : Float64Val.lt (Float64Val.finite q qh).abs (pow2i (-400)) ↔ |q| < (2 : ℝ) ^ (-400 : ℤ) := by
        rw [hp4, ← p4e]; exact Iff.rfl
      rw [← same]
      by_cases c : Float64Val.lt (Float64Val.finite q qh).abs (pow2i (-400)) ∧ x ≠ float64Zero
      · rw [if_pos c] at hrest
        subst hrest
        have q4 := cond.1 c.1
        rw [p4v, abs_of_pos pos4]
        refine ⟨p4f, ?_, small_half.le, fun h => absurd h pos4.ne'⟩
        rcases two_cases with h | ⟨h1, h2⟩
        · rw [rintZ_small (lt_trans q4 small_half), ← h, Int.cast_zero, sub_zero]; exact q4.le
        · rw [same, rintZ_small (lt_of_le_of_lt h2 (lt_trans tiny_small small_half)), Int.cast_zero, sub_zero]
          exact le_trans h2 tiny_small.le
      · rw [if_neg c] at hrest
        subst hrest
        change True ∧ |x.val * f.val - rintZ q| ≤ |q - rintZ q| ∧ |q - rintZ q| ≤ 1 / 2 ∧
          (q - rintZ q = 0 → x.val * f.val = rintZ q)
        refine ⟨trivial, ?_⟩
        rcases two_cases with h | ⟨h1, h2⟩
        · refine ⟨by rw [← h], rintZ_abs_sub q, fun z => ?_⟩
          rw [← h]; exact sub_eq_zero.1 z
        · have x0 : x = float64Zero := by
            by_contra ne
            exact c ⟨cond.2 (lt_of_le_of_lt h1 tiny_small), ne⟩
          have xv : x.val = 0 := by rw [x0]; rfl
          have Y0 : rintZ q = 0 := rintZ_small (lt_of_le_of_lt h1 (lt_trans tiny_small small_half))
          refine ⟨?_, rintZ_abs_sub q, fun _ => by rw [xv, Y0]; simp⟩
          rw [xv, Y0]; simp
  · have bound : |M.rn (x.val * f.val)| ≤ ((2 ^ 124 : ℤ) : ℝ) := by
      have e : ((2 ^ 124 : ℤ) : ℝ) = (2 : ℝ) ^ (124 : ℤ) := by norm_num
      have xb : |x.val * f.val| ≤ (2 : ℝ) ^ (124 : ℤ) := by rw [← e]; exact_mod_cast xbig
      rw [e]
      exact abs_rn_le_of_abs_le M (isFloat64_zpow (by norm_num) (by norm_num)).1 xb
    have qfin : (M.mul_rn x f).IsFin := by
      rw [mul_rn_finite M xfin f_fin, roundRNVal_isFin_iff]
      exact omega_big _ (le_trans bound (by norm_num))
    have qval := mul_rn_val M qfin
    obtain ⟨q, qh, hq⟩ := exists_finite_of_isFin qfin
    rw [hq] at hy qval
    change q = M.rn (x.val * f.val) at qval
    rw [rint_finite qh] at hy
    subst hy
    refine ⟨trivial, ?_⟩
    change |((rintZ q : ℤ) : ℝ)| ≤ 2 ^ 124
    have := abs_rintZ_le (x := q) (n := 2 ^ 124) (by rw [qval]; exact bound)
    exact_mod_cast this
  · have nq : ¬(M.mul_rn x f).IsFin := by
      rcases bad with h | h
      · exact fun k => h (mul_rn_isFin_args M k).1
      · exact h
    have both : ∀ q : Float64Val, ¬q.IsFin → ¬(rint q).IsFin ∧ M.sub_rn q (rint q) = .nan ∧
        ¬Float64Val.lt q.abs (pow2i (-400)) := by
      intro q h
      obtain ⟨p4, p4h, hp4⟩ := exists_finite_of_isFin p4f
      rw [hp4, M.sub_rn_eq]
      cases q with
      | finite v hv => exact absurd trivial h
      | posInf => exact ⟨fun k => k, rfl, fun k => k⟩
      | negInf => exact ⟨fun k => k, rfl, fun k => k⟩
      | nan => exact ⟨fun k => k, rfl, fun k => k⟩
    obtain ⟨a, b, c⟩ := both _ nq
    rw [if_neg (fun k => c k.1), b] at hrest
    exact ⟨hy ▸ a, hrest.symm⟩

/-! ## `emit_residues` and its parts -/

/-- `centred_mod`, lines 63-66. -/
def centred_mod (x p magic : BitVec 32) : BitVec 32 := x - umulhi x magic * p - p / 2

/-- `pack_bytes`, lines 69-72. -/
def pack_bytes (r : ℕ → BitVec 32) : BitVec 32 :=
  (r 0 &&& 0xff) ||| ((r 1 &&& 0xff) <<< 8) ||| ((r 2 &&& 0xff) <<< 16) ||| (r 3 <<< 24)

/-- `dot_bytes<W>`, lines 76-81. -/
def dot_bytes (W : ℕ) (x w : ℕ → BitVec 32) (acc : BitVec 32) : BitVec 32 :=
  (List.range W).foldl (fun acc t => dp4a (x t) (w t) acc) acc

/-- `emit_residues<CX, W, 4>`, lines 86-123. `words e c t` is word `t` of part `c` of entry `e`. Returns the writes:
for each, the place in words from `out`, and the word. -/
def emit_residues (cx : Bool) (W : ℕ) (words : ℕ → ℕ → ℕ → BitVec 32) (basis : ModPlan) (chan_stride : ℤ) :
    List (ℤ × BitVec 32) :=
  (List.range basis.n_mod).flatMap fun m =>
    let p : BitVec 32 := BitVec.ofNat 32 (basis.modulus m)
    let magic := basis.magic m
    let channel : ℤ := basis.chan0 m * chan_stride
    if cx = false then
      let x := fun e => centred_mod (dot_bytes W (words e 0) (basis.byte_w m) (basis.off_re m)) p magic
      [(channel, pack_bytes x)]
    else if basis.kind m = 1 then
      let re := fun e => dot_bytes W (words e 0) (basis.byte_w m) 0
      let im := fun e => dot_bytes W (words e 1) (basis.byte_w_j m) 0
      let x := fun e => centred_mod (re e + im e + basis.off_plus m) p magic
      let y := fun e => centred_mod (re e - im e + basis.off_minus m) p magic
      [(channel, pack_bytes x), (channel + chan_stride, pack_bytes y)]
    else
      let re := fun e => dot_bytes W (words e 0) (basis.byte_w m) 0
      let im := fun e => dot_bytes W (words e 1) (basis.byte_w m) 0
      let x := fun e => centred_mod (re e + basis.off_re m) p magic
      let y := fun e => centred_mod (im e + basis.off_re m) p magic
      let z := fun e => centred_mod (re e + im e + basis.off_plus m) p magic
      [(channel, pack_bytes x), (channel + chan_stride, pack_bytes y), (channel + 2 * chan_stride, pack_bytes z)]

/-- The number of `W` words to the base `2^32`, minus `2^(32 W - 1)`: the integer `N_e` of the page. -/
def word_int (W : ℕ) (w : ℕ → BitVec 32) : ℤ :=
  (∑ t ∈ Finset.range W, ((w t).toNat : ℤ) * 2 ^ (32 * t)) - 2 ^ (32 * W - 1)

/-- The number to which the bytes of channel `c` are congruent: `j` is the root of -1 of a split modulus, `N` and `N'`
the two parts of the integer. -/
def residue_target (cx : Bool) (kind j c : ℕ) (N N' : ℤ) : ℤ :=
  if cx = false then N
  else if kind = 1 then (if c = 0 then N + j * N' else N - j * N')
  else (if c = 0 then N else if c = 1 then N' else N + N')

/-- A byte read as a number from -128 to 127: between `-⌊p/2⌋` and `p - 1 - ⌊p/2⌋` and congruent to `target`. -/
def ResidueByte (p : ℕ) (target : ℤ) (b : BitVec 8) : Prop :=
  -((p / 2 : ℕ) : ℤ) ≤ b.toInt ∧ b.toInt ≤ (p : ℤ) - 1 - (p / 2 : ℕ) ∧ b.toInt ≡ target [ZMOD p]

/-- The four weights `j 256^(4 t + e) mod p`, one in each byte. -/
def byte_weights (p j t : ℕ) : ℕ := ∑ e ∈ Finset.range 4, (j * (256 ^ (4 * t + e) % p) % p) * 256 ^ e

/-- `z mod p` in `0 .. p - 1`. -/
def nonneg_mod (z : ℤ) (p : ℕ) : ℕ := (z % (p : ℤ)).toNat

/-- The tables of the plan that `emit_residues` uses are right (page, `emit_residues`, Assumes). `root m` is the number
`j` of a split modulus. -/
structure EmitTables (cx : Bool) (W : ℕ) (basis : ModPlan) (root : ℕ → ℕ) : Prop where
  words : W = 2 ∨ W = 3 ∨ W = 4
  count : basis.n_mod ≤ 48
  range : ∀ m < basis.n_mod, 2 ≤ basis.modulus m ∧ basis.modulus m ≤ 256
  magic : ∀ m < basis.n_mod, (basis.magic m).toNat = (2 ^ 32 + basis.modulus m - 1) / basis.modulus m
  kinds : ∀ m < basis.n_mod, if cx then basis.kind m = 1 ∨ basis.kind m = 2 else basis.kind m = 0
  weight : ∀ m < basis.n_mod, ∀ t < W, (basis.byte_w m t).toNat = byte_weights (basis.modulus m) 1 t
  off_re : ∀ m < basis.n_mod, basis.kind m ≠ 1 → (basis.off_re m).toNat =
    nonneg_mod (-(2 ^ (32 * W - 1))) (basis.modulus m) + basis.modulus m / 2
  split : ∀ m < basis.n_mod, basis.kind m = 1 →
    root m ^ 2 % basis.modulus m = basis.modulus m - 1 ∧
    (∀ t < W, (basis.byte_w_j m t).toNat = byte_weights (basis.modulus m) (root m) t) ∧
    (basis.off_plus m).toNat =
      nonneg_mod (-(1 + (root m : ℤ)) * 2 ^ (32 * W - 1)) (basis.modulus m) + basis.modulus m / 2 ∧
    (basis.off_minus m).toNat =
      nonneg_mod (((root m : ℤ) - 1) * 2 ^ (32 * W - 1)) (basis.modulus m) + basis.modulus m / 2 +
        basis.modulus m * ((2 ^ 20 + basis.modulus m - 1) / basis.modulus m)
  inert : ∀ m < basis.n_mod, basis.kind m = 2 → (basis.off_plus m).toNat =
    nonneg_mod (-2 * 2 ^ (32 * W - 1)) (basis.modulus m) + basis.modulus m / 2

/-- Page, `emit_residues`, Why, third paragraph: the quotient by one multiplication is right, so the lowest byte of
`centred_mod` is `x mod p - ⌊p/2⌋`. -/
lemma centred_mod_byte {x p magic : BitVec 32} (p_low : 2 ≤ p.toNat) (p_high : p.toNat ≤ 256)
    (magic_val : magic.toNat = (2 ^ 32 + p.toNat - 1) / p.toNat) (x_small : x.toNat < 2 ^ 21) :
    (byte (centred_mod x p magic) 0).toInt = (x.toNat % p.toNat : ℕ) - (p.toNat / 2 : ℕ) := by
  have quot : x.toNat * magic.toNat / 2 ^ 32 = x.toNat / p.toNat := by
    have P0 : 0 < p.toNat := by omega
    have low : 2 ^ 32 ≤ magic.toNat * p.toNat ∧ magic.toNat * p.toNat < 2 ^ 32 + p.toNat := by
      rw [magic_val]
      have h1 := Nat.div_add_mod (2 ^ 32 + p.toNat - 1) p.toNat
      have h2 := Nat.mod_lt (2 ^ 32 + p.toNat - 1) P0
      rw [Nat.mul_comm] at h1
      omega
    obtain ⟨r, hr, rp⟩ : ∃ r, magic.toNat * p.toNat = 2 ^ 32 + r ∧ r < p.toNat :=
      ⟨magic.toNat * p.toNat - 2 ^ 32, by omega, by omega⟩
    have xr : x.toNat * r < 2 ^ 32 :=
      lt_of_le_of_lt (Nat.mul_le_mul (le_of_lt x_small) (show r ≤ 256 by omega)) (by norm_num)
    have split := Nat.div_add_mod x.toNat p.toNat
    have s_lt := Nat.mod_lt x.toNat P0
    refine Nat.div_eq_of_lt_le ?_ ?_
    · calc x.toNat / p.toNat * 2 ^ 32 ≤ x.toNat / p.toNat * (magic.toNat * p.toNat) := Nat.mul_le_mul_left _ low.1
        _ = x.toNat / p.toNat * p.toNat * magic.toNat := by ring
        _ ≤ x.toNat * magic.toNat := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    · refine Nat.lt_of_mul_lt_mul_right (a := p.toNat) ?_
      have e1 : x.toNat * magic.toNat * p.toNat = x.toNat * 2 ^ 32 + x.toNat * r := by
        rw [Nat.mul_assoc, hr, Nat.mul_add]
      have e2 : (x.toNat / p.toNat + 1) * 2 ^ 32 * p.toNat =
          (p.toNat * (x.toNat / p.toNat)) * 2 ^ 32 + p.toNat * 2 ^ 32 := by ring
      have e3 : x.toNat * 2 ^ 32 =
          (p.toNat * (x.toNat / p.toNat)) * 2 ^ 32 + (x.toNat % p.toNat) * 2 ^ 32 := by
        rw [← Nat.add_mul, split]
      have e4 : (x.toNat % p.toNat) * 2 ^ 32 + 2 ^ 32 ≤ p.toNat * 2 ^ 32 := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ s_lt
      rw [e1, e2, e3]; omega
  have h1 : (x - umulhi x magic * p).toNat = x.toNat % p.toNat := by
    have fits : x.toNat / p.toNat < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
    have le : x.toNat / p.toNat * p.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
    have split := Nat.div_add_mod x.toNat p.toNat
    rw [Nat.mul_comm] at split
    rw [umulhi, quot, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      Nat.mod_eq_of_lt (lt_of_le_of_lt le x.isLt)]
    have := x.isLt
    omega
  have h2 : (p / 2).toNat = p.toNat / 2 := by simp [BitVec.toNat_udiv]
  have s_lt := Nat.mod_lt x.toNat (show 0 < p.toNat by omega)
  unfold centred_mod byte
  rw [BitVec.toInt_eq_toNat_cond, BitVec.extractLsb'_toNat, BitVec.toNat_sub, h1, h2]
  simp only [Nat.mul_zero, Nat.shiftRight_zero]
  split_ifs <;> omega

/-- Byte `e` of `pack_bytes` is the lowest byte of the number `e`. -/
lemma pack_bytes_byte (r : ℕ → BitVec 32) {e : ℕ} (he : e < 4) : byte (pack_bytes r) e = byte (r e) 0 := by
  unfold byte pack_bytes
  interval_cases e <;> ext i hi <;> interval_cases i <;>
    simp [BitVec.getElem_extractLsb']

/-- `dot_bytes` is exact modulo `2^32`. -/
lemma dot_bytes_toNat (W : ℕ) (x w : ℕ → BitVec 32) (acc : BitVec 32) :
    (dot_bytes W x w acc).toNat =
      (acc.toNat + ∑ t ∈ Finset.range W, ∑ e ∈ Finset.range 4, (byte (x t) e).toNat * (byte (w t) e).toNat) %
        2 ^ 32 := by
  unfold dot_bytes
  induction W with
  | zero => simp [Nat.mod_eq_of_lt acc.isLt]
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Finset.sum_range_succ (fun t => ∑ e ∈ Finset.range 4, (byte (x t) e).toNat * (byte (w t) e).toNat)]
    unfold dp4a at ih ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, ih]
    omega

/-- Equal numbers are congruent. -/
lemma int_modEq_of_eq {a b n : ℤ} (h : a = b) : a ≡ b [ZMOD n] := h ▸ Int.ModEq.refl _

/-- A word is the sum of its four bytes. -/
lemma toNat_bytes (w : BitVec 32) : w.toNat = ∑ e ∈ Finset.range 4, (byte w e).toNat * 256 ^ e := by
  have v : ∀ e, (byte w e).toNat = w.toNat / 256 ^ e % 256 := fun e => by
    rw [byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
  simp only [v, Finset.sum_range_succ, Finset.sum_range_zero]
  have step : ∀ n k : ℕ, n / 256 ^ k = n / 256 ^ k % 256 + 256 * (n / 256 ^ (k + 1)) := fun n k => by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ _).symm
  have h0 := step w.toNat 0
  have h1 := step w.toNat 1
  have h2 := step w.toNat 2
  have h3 := step w.toNat 3
  have top : w.toNat / 256 ^ (3 + 1) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le w.isLt (by norm_num))
  rw [top] at h3
  rw [pow_zero, Nat.div_one] at h0 ⊢
  norm_num only at h0 h1 h2 h3 ⊢
  generalize w.toNat / 256 % 256 = a1 at *
  generalize w.toNat / 65536 % 256 = a2 at *
  generalize w.toNat / 16777216 % 256 = a3 at *
  generalize w.toNat % 256 = a0 at *
  generalize w.toNat / 256 = b1 at *
  generalize w.toNat / 65536 = b2 at *
  generalize w.toNat / 16777216 = b3 at *
  omega

/-- Byte `e` of four bytes put into a word. -/
lemma byte_ofNat_sum (d : ℕ → ℕ) (small : ∀ e < 4, d e < 256) {e : ℕ} (he : e < 4) :
    (byte (BitVec.ofNat 32 (∑ k ∈ Finset.range 4, d k * 256 ^ k)) e).toNat = d e := by
  have h0 := small 0 (by norm_num)
  have h1 := small 1 (by norm_num)
  have h2 := small 2 (by norm_num)
  have h3 := small 3 (by norm_num)
  have sum : ∑ k ∈ Finset.range 4, d k * 256 ^ k = d 0 + 256 * (d 1 + 256 * (d 2 + 256 * d 3)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have fits : d 0 + 256 * (d 1 + 256 * (d 2 + 256 * d 3)) < 2 ^ 32 := by
    norm_num only; omega
  have low : ∀ a b : ℕ, a < 256 → (a + 256 * b) % 256 = a := fun a b h => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  have up : ∀ a b : ℕ, a < 256 → (a + 256 * b) / 256 = b := fun a b h => by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h, Nat.zero_add]
  rw [byte, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, sum, Nat.mod_eq_of_lt fits, Nat.shiftRight_eq_div_pow,
    pow_mul, show (2 : ℕ) ^ 8 = 256 by norm_num]
  have pows : (256 : ℕ) ^ 0 = 1 ∧ (256 : ℕ) ^ 1 = 256 ∧ (256 : ℕ) ^ 2 = 256 * 256 ∧
      (256 : ℕ) ^ 3 = 256 * 256 * 256 := by norm_num
  interval_cases e
  · rw [pows.1, Nat.div_one, low _ _ h0]
  · rw [pows.2.1, up _ _ h0, low _ _ h1]
  · rw [pows.2.2.1, ← Nat.div_div_eq_div_mul, up _ _ h0, up _ _ h1, low _ _ h2]
  · rw [pows.2.2.2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, up _ _ h0, up _ _ h1, up _ _ h2,
      Nat.mod_eq_of_lt h3]

/-- `dot_bytes` with the weights `j 256^i mod p`: it adds a number `D` that is small and congruent to `j` times the
number that the words form. -/
lemma dot_weights {p j W : ℕ} (p_pos : 0 < p) (p_le : p ≤ 256) (W_le : W ≤ 4) (x w : ℕ → BitVec 32)
    (hw : ∀ t < W, (w t).toNat = byte_weights p j t) :
    ∃ D : ℕ, (∀ acc, (dot_bytes W x w acc).toNat = (acc.toNat + D) % 2 ^ 32) ∧ D ≤ 1040400 ∧
      (D : ℤ) ≡ j * ∑ t ∈ Finset.range W, ((x t).toNat : ℤ) * 2 ^ (32 * t) [ZMOD p] := by
  set d : ℕ → ℕ → ℕ := fun t e => j * (256 ^ (4 * t + e) % p) % p with hd
  have small : ∀ t e, d t e < 256 := fun t e => lt_of_lt_of_le (Nat.mod_lt _ p_pos) p_le
  have weight : ∀ t < W, ∀ e < 4, (byte (w t) e).toNat = d t e := by
    intro t ht e he
    have : w t = BitVec.ofNat 32 (∑ k ∈ Finset.range 4, d t k * 256 ^ k) := by
      rw [show (∑ k ∈ Finset.range 4, d t k * 256 ^ k) = byte_weights p j t from rfl, ← hw t ht,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [this, byte_ofNat_sum (d t) (fun e _ => small t e) he]
  refine ⟨∑ t ∈ Finset.range W, ∑ e ∈ Finset.range 4, (byte (x t) e).toNat * d t e, fun acc => ?_, ?_, ?_⟩
  · rw [dot_bytes_toNat]
    congr 2
    refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun e he => ?_
    rw [weight t (Finset.mem_range.1 ht) e (Finset.mem_range.1 he)]
  · have one : ∀ t ∈ Finset.range W, ∑ e ∈ Finset.range 4, (byte (x t) e).toNat * d t e ≤ 260100 := by
      intro t _
      refine le_trans (Finset.sum_le_card_nsmul _ _ 65025 fun e _ => ?_) (by simp)
      have a : (byte (x t) e).toNat ≤ 255 := Nat.le_of_lt_succ (byte (x t) e).isLt
      have b : d t e ≤ 255 := Nat.le_of_lt_succ (small t e)
      exact Nat.mul_le_mul a b
    refine le_trans (Finset.sum_le_card_nsmul _ _ 260100 one) ?_
    rw [Finset.card_range, smul_eq_mul]; omega
  · push_cast
    rw [Finset.mul_sum]
    refine Int.ModEq.sum fun t _ => ?_
    rw [toNat_bytes (x t)]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Int.ModEq.sum fun e _ => ?_
    have h : (d t e : ℤ) ≡ j * 256 ^ (4 * t + e) [ZMOD p] := by
      have n : d t e ≡ j * 256 ^ (4 * t + e) [MOD p] :=
        (Nat.mod_modEq _ _).trans (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _))
      exact_mod_cast Int.natCast_modEq_iff.2 n
    have pow : (256 : ℤ) ^ (4 * t + e) = 256 ^ e * 2 ^ (32 * t) := by
      have two : (2 : ℤ) ^ (32 * t) = 256 ^ (4 * t) := by
        rw [show (256 : ℤ) = 2 ^ 8 by norm_num, ← pow_mul]; ring_nf
      rw [pow_add, two, mul_comm]
    have := h.mul_left ((byte (x t) e).toNat : ℤ)
    refine this.trans (int_modEq_of_eq ?_)
    rw [pow]; ring

/-- A remainder in `0 .. p - 1` is congruent to the number. -/
lemma nonneg_mod_modEq {p : ℕ} (p_pos : 0 < p) (z : ℤ) : (nonneg_mod z p : ℤ) ≡ z [ZMOD p] ∧ nonneg_mod z p < p := by
  have nn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg _ (by omega)
  have lt : z % (p : ℤ) < p := Int.emod_lt_of_pos _ (by omega)
  unfold nonneg_mod
  refine ⟨?_, by omega⟩
  rw [Int.toNat_of_nonneg nn]
  exact Int.mod_modEq _ _

/-- The byte that `centred_mod` leaves of a number `X` congruent to `target + p/2`. -/
lemma residue_byte_of {p : ℕ} {magic X : BitVec 32} {target : ℤ} (p_low : 2 ≤ p) (p_high : p ≤ 256)
    (magic_val : magic.toNat = (2 ^ 32 + p - 1) / p) (small : X.toNat < 2 ^ 21)
    (cong : (X.toNat : ℤ) ≡ target + (p / 2 : ℕ) [ZMOD p]) :
    ResidueByte p target (byte (centred_mod X (BitVec.ofNat 32 p) magic) 0) := by
  have pv : (BitVec.ofNat 32 p).toNat = p := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h := centred_mod_byte (x := X) (p := BitVec.ofNat 32 p) (magic := magic) (by omega) (by omega)
    (by rw [pv]; exact magic_val) small
  rw [pv] at h
  have lt := Nat.mod_lt X.toNat (show 0 < p by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [h]
  have m : ((X.toNat % p : ℕ) : ℤ) ≡ target + (p / 2 : ℕ) [ZMOD p] := by
    rw [Int.natCast_mod]; exact (Int.mod_modEq _ _).trans cong
  have := m.sub_right ((p / 2 : ℕ) : ℤ)
  rwa [add_sub_cancel_right] at this

/-- Page, `emit_residues`: one word in each channel of each modulus and nothing else; byte `e` of it is the remainder of
the integer of entry `e`. -/
theorem emit_residues.contract {cx : Bool} {W : ℕ} {words : ℕ → ℕ → ℕ → BitVec 32} {basis : ModPlan}
    {chan_stride : ℤ} {root : ℕ → ℕ} (tables : EmitTables cx W basis root) :
    ∃ word : ℕ → ℕ → BitVec 32,
      emit_residues cx W words basis chan_stride =
        (List.range basis.n_mod).flatMap (fun m => (List.range (n_channels cx (basis.kind m))).map fun c =>
          (((basis.chan0 m + c : ℕ) : ℤ) * chan_stride, word m c)) ∧
      ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m), ∀ e < 4,
        ResidueByte (basis.modulus m)
          (residue_target cx (basis.kind m) (root m) c (word_int W (words e 0)) (word_int W (words e 1)))
          (byte (word m c) e) := by
  set re := fun (m e : ℕ) => dot_bytes W (words e 0) (basis.byte_w m) 0 with hre
  set im := fun (m e : ℕ) => dot_bytes W (words e 1) (basis.byte_w m) 0 with him
  set imj := fun (m e : ℕ) => dot_bytes W (words e 1) (basis.byte_w_j m) 0 with himj
  -- the number whose remainder goes into byte `e` of channel `c` of modulus `m`
  set X : ℕ → ℕ → ℕ → BitVec 32 := fun m c e =>
    if cx = false then dot_bytes W (words e 0) (basis.byte_w m) (basis.off_re m)
    else if basis.kind m = 1 then
      (if c = 0 then re m e + imj m e + basis.off_plus m else re m e - imj m e + basis.off_minus m)
    else (if c = 0 then re m e + basis.off_re m else if c = 1 then im m e + basis.off_re m
      else re m e + im m e + basis.off_plus m) with hX
  refine ⟨fun m c => pack_bytes fun e => centred_mod (X m c e) (BitVec.ofNat 32 (basis.modulus m)) (basis.magic m),
    ?_, fun m hm c hc e he => ?_⟩
  · unfold emit_residues
    refine List.flatMap_congr fun m _ => ?_
    by_cases h0 : cx = false
    · simp [n_channels, hX, h0, List.range_succ]
    · have h1 : cx = true := by cases cx <;> simp at h0 ⊢
      by_cases k : basis.kind m = 1
      · simp [n_channels, hX, h1, k, List.range_succ, hre, himj, add_mul]
      · simp [n_channels, hX, h1, k, List.range_succ, hre, him, add_mul]
  · rw [pack_bytes_byte _ he]
    obtain ⟨p_low, p_high⟩ := tables.range m hm
    have p_pos : 0 < basis.modulus m := by omega
    have W_le : W ≤ 4 := by rcases tables.words with h | h | h <;> omega
    suffices h : (X m c e).toNat < 2 ^ 21 ∧ ((X m c e).toNat : ℤ) ≡
        residue_target cx (basis.kind m) (root m) c (word_int W (words e 0)) (word_int W (words e 1)) +
          (basis.modulus m / 2 : ℕ) [ZMOD basis.modulus m] from
      residue_byte_of p_low p_high (tables.magic m hm) h.1 h.2
    have O : ∀ e c, (∑ t ∈ Finset.range W, ((words e c t).toNat : ℤ) * 2 ^ (32 * t)) =
        word_int W (words e c) + 2 ^ (32 * W - 1) := fun e c => by unfold word_int; ring
    -- the sums with the weights `256^i`, for both parts
    have D : ∀ c, ∃ D : ℕ, (∀ acc, (dot_bytes W (words e c) (basis.byte_w m) acc).toNat = (acc.toNat + D) % 2 ^ 32) ∧
        D ≤ 1040400 ∧ (D : ℤ) ≡ word_int W (words e c) + 2 ^ (32 * W - 1) [ZMOD basis.modulus m] := by
      intro c
      obtain ⟨D, h1, h2, h3⟩ := dot_weights (j := 1) p_pos p_high W_le (words e c) (basis.byte_w m)
        (tables.weight m hm)
      rw [Nat.cast_one, one_mul, O] at h3
      exact ⟨D, h1, h2, h3⟩
    obtain ⟨D0, d0, d0le, d0m⟩ := D 0
    have z : (0 : BitVec 32).toNat = 0 := rfl
    have v0 : (re m e).toNat = D0 := by rw [hre]; simp only; rw [d0, z]; omega
    by_cases h0 : cx = false
    · have k0 : basis.kind m = 0 := by have := tables.kinds m hm; rwa [h0] at this
      have off := tables.off_re m hm (by omega)
      obtain ⟨om, olt⟩ := nonneg_mod_modEq p_pos (-(2 ^ (32 * W - 1)))
      have v : (X m c e).toNat = nonneg_mod (-(2 ^ (32 * W - 1))) (basis.modulus m) + basis.modulus m / 2 + D0 := by
        simp only [hX, if_pos h0]; rw [d0, off]; omega
      refine ⟨by rw [v]; omega, ?_⟩
      rw [v, show residue_target cx (basis.kind m) (root m) c (word_int W (words e 0)) (word_int W (words e 1)) =
        word_int W (words e 0) by simp [residue_target, h0]]
      push_cast
      refine ((om.add_right _).add d0m).trans (int_modEq_of_eq ?_)
      ring
    · have h1 : cx = true := by cases cx <;> simp at h0 ⊢
      have parts2 : basis.kind m = 1 ∨ basis.kind m = 2 := by have := tables.kinds m hm; rwa [h1] at this
      obtain ⟨D1, d1, d1le, d1m⟩ := D 1
      have v1 : (im m e).toNat = D1 := by rw [him]; simp only; rw [d1, z]; omega
      rcases parts2 with k | k
      · obtain ⟨-, wj, plus, minus⟩ := tables.split m hm k
        obtain ⟨Dj, dj, djle, djm⟩ := dot_weights (j := root m) p_pos p_high W_le (words e 1) (basis.byte_w_j m) wj
        rw [O] at djm
        have vj : (imj m e).toNat = Dj := by rw [himj]; simp only; rw [dj, z]; omega
        have c2 : c = 0 ∨ c = 1 := by simp [n_channels, h1, k] at hc; omega
        rcases c2 with rfl | rfl
        · obtain ⟨om, olt⟩ := nonneg_mod_modEq p_pos (-(1 + (root m : ℤ)) * 2 ^ (32 * W - 1))
          have v : (X m 0 e).toNat =
              D0 + Dj + (nonneg_mod (-(1 + (root m : ℤ)) * 2 ^ (32 * W - 1)) (basis.modulus m) +
                basis.modulus m / 2) := by
            simp only [hX, if_neg h0, if_pos k, if_true]
            rw [BitVec.toNat_add, BitVec.toNat_add, v0, vj, plus]; omega
          refine ⟨by rw [v]; omega, ?_⟩
          rw [v, show residue_target cx (basis.kind m) (root m) 0 (word_int W (words e 0)) (word_int W (words e 1)) =
            word_int W (words e 0) + root m * word_int W (words e 1) by simp [residue_target, h1, k]]
          push_cast
          refine ((d0m.add djm).add (om.add_right _)).trans (int_modEq_of_eq ?_)
          ring
        · obtain ⟨om, olt⟩ := nonneg_mod_modEq p_pos (((root m : ℤ) - 1) * 2 ^ (32 * W - 1))
          set Q := basis.modulus m * ((2 ^ 20 + basis.modulus m - 1) / basis.modulus m) with hQ
          have Qb : 2 ^ 20 ≤ Q ∧ Q < 2 ^ 20 + basis.modulus m := by
            have h1 := Nat.div_add_mod (2 ^ 20 + basis.modulus m - 1) (basis.modulus m)
            have h2 := Nat.mod_lt (2 ^ 20 + basis.modulus m - 1) p_pos
            rw [hQ]; omega
          have v : (X m 1 e).toNat =
              D0 + (nonneg_mod (((root m : ℤ) - 1) * 2 ^ (32 * W - 1)) (basis.modulus m) +
                basis.modulus m / 2 + Q) - Dj := by
            simp only [hX, if_neg h0, if_pos k, if_neg one_ne_zero]
            rw [BitVec.toNat_add, BitVec.toNat_sub, v0, vj, minus]; omega
          refine ⟨by rw [v]; omega, ?_⟩
          rw [v, show residue_target cx (basis.kind m) (root m) 1 (word_int W (words e 0)) (word_int W (words e 1)) =
            word_int W (words e 0) - root m * word_int W (words e 1) by simp [residue_target, h1, k]]
          have Q0 : (Q : ℤ) ≡ 0 [ZMOD basis.modulus m] :=
            Int.modEq_zero_iff_dvd.2 (by rw [hQ, Nat.cast_mul]; exact dvd_mul_right _ _)
          rw [Nat.cast_sub (by omega)]
          push_cast
          refine ((d0m.add ((om.add_right _).add Q0)).sub djm).trans (int_modEq_of_eq ?_)
          ring
      · have k1 : basis.kind m ≠ 1 := by omega
        have off := tables.off_re m hm k1
        have plus := tables.inert m hm k
        obtain ⟨om, olt⟩ := nonneg_mod_modEq p_pos (-(2 ^ (32 * W - 1)))
        obtain ⟨pm, plt⟩ := nonneg_mod_modEq p_pos (-2 * 2 ^ (32 * W - 1))
        have c3 : c = 0 ∨ c = 1 ∨ c = 2 := by simp [n_channels, h1, k] at hc; omega
        rcases c3 with rfl | rfl | rfl
        · have v : (X m 0 e).toNat =
              D0 + (nonneg_mod (-(2 ^ (32 * W - 1))) (basis.modulus m) + basis.modulus m / 2) := by
            simp only [hX, if_neg h0, if_neg k1, if_true]
            rw [BitVec.toNat_add, v0, off]; omega
          refine ⟨by rw [v]; omega, ?_⟩
          rw [v, show residue_target cx (basis.kind m) (root m) 0 (word_int W (words e 0)) (word_int W (words e 1)) =
            word_int W (words e 0) by simp [residue_target, h1, k]]
          push_cast
          refine (d0m.add (om.add_right _)).trans (int_modEq_of_eq ?_)
          ring
        · have v : (X m 1 e).toNat =
              D1 + (nonneg_mod (-(2 ^ (32 * W - 1))) (basis.modulus m) + basis.modulus m / 2) := by
            simp only [hX, if_neg h0, if_neg k1, if_neg one_ne_zero, if_true]
            rw [BitVec.toNat_add, v1, off]; omega
          refine ⟨by rw [v]; omega, ?_⟩
          rw [v, show residue_target cx (basis.kind m) (root m) 1 (word_int W (words e 0)) (word_int W (words e 1)) =
            word_int W (words e 1) by simp [residue_target, h1, k]]
          push_cast
          refine (d1m.add (om.add_right _)).trans (int_modEq_of_eq ?_)
          ring
        · have v : (X m 2 e).toNat =
              D0 + D1 + (nonneg_mod (-2 * 2 ^ (32 * W - 1)) (basis.modulus m) + basis.modulus m / 2) := by
            simp only [hX, if_neg h0, if_neg k1, if_neg (show (2 : ℕ) ≠ 0 by norm_num),
              if_neg (show (2 : ℕ) ≠ 1 by norm_num)]
            rw [BitVec.toNat_add, BitVec.toNat_add, v0, v1, plus]; omega
          refine ⟨by rw [v]; omega, ?_⟩
          rw [v, show residue_target cx (basis.kind m) (root m) 2 (word_int W (words e 0)) (word_int W (words e 1)) =
            word_int W (words e 0) + word_int W (words e 1) by simp [residue_target, h1, k]]
          push_cast
          refine ((d0m.add d1m).add (pm.add_right _)).trans (int_modEq_of_eq ?_)
          ring

/-! ## `accumulate_digits` and its part -/

/-- `u32_to_double`, lines 129-132: the double with the upper word `0x43300000` and the lower word `c` is `2^52 + c`;
then `2^52` is subtracted. -/
noncomputable def u32_to_double (M : ArithModel) (c : BitVec 32) : Float64Val :=
  M.sub_rn (exactly (2 ^ 52 + c.toNat)) (exactly (2 ^ 52))

/-- A load of 16 bits, the lowest byte first. -/
def load_u16 (res : ℤ → BitVec 8) (p : ℤ) : BitVec 32 := (res (p + 1) ++ res p).setWidth 32

/-- A load of 32 bits, the lowest byte first. -/
def load_u32 (res : ℤ → BitVec 8) (p : ℤ) : BitVec 32 :=
  (res (p + 3) ++ res (p + 2) ++ res (p + 1) ++ res p).setWidth 32

/-- The integer `c` that modulus `m` contributes to part `c` of entry `v` (lines 153 and 162-171). -/
def coefficient (cx : Bool) (res : ℤ → BitVec 8) (p chan_stride : ℤ) (basis : ModPlan) (m v c : ℕ) : BitVec 32 :=
  let b := p + basis.chan0 m * chan_stride
  if cx = false then (load_u32 res b >>> (8 * v)) &&& 0xff
  else
    let q : BitVec 32 := BitVec.ofNat 32 (basis.modulus m)
    let u0 := load_u16 res b
    let u1 := load_u16 res (b + chan_stride)
    let u2 := if basis.kind m = 2 then load_u16 res (b + 2 * chan_stride) else 0
    let r0 := (u0 >>> (8 * v)) &&& 0xff
    let r1 := (u1 >>> (8 * v)) &&& 0xff
    let r2 := (u2 >>> (8 * v)) &&& 0xff
    if c = 0 then (if basis.kind m = 2 then r0 + q - r1 else r0 + r1)
    else (if basis.kind m = 2 then r2 + 2 * q - r0 - r1 else r0 + q - r1)

/-- The pass of the loop over the moduli for modulus `m`: one rounded `fma` for each entry, part and digit. -/
noncomputable def accumulate_step (M : ArithModel) (L : ℕ) (cx : Bool) (V : ℕ) (res : ℤ → BitVec 8)
    (p chan_stride : ℤ) (basis : ModPlan) (digits : ℕ → ℕ → ℕ → Float64Val) (m : ℕ) : ℕ → ℕ → ℕ → Float64Val :=
  fun v c l =>
    if v < V ∧ c < parts cx ∧ l < L then
      M.fma_rn (u32_to_double M (coefficient cx res p chan_stride basis m v c))
        (if c = 0 then basis.crt_re m l else basis.crt_im m l) (digits v c l)
    else digits v c l

/-- `accumulate_digits<L, CX, V>`, lines 146-180. `digits v c l` is digit `l` of part `c` of entry `v`; `p` is the
place of entry 0 in the first channel. -/
noncomputable irreducible_def accumulate_digits (M : ArithModel) (L : ℕ) (cx : Bool) (V : ℕ)
    (digits : ℕ → ℕ → ℕ → Float64Val) (res : ℤ → BitVec 8) (p chan_stride : ℤ) (basis : ModPlan) :
    ℕ → ℕ → ℕ → Float64Val :=
  (List.range basis.n_mod).foldl (accumulate_step M L cx V res p chan_stride basis) digits

/-- The number by which the weight of modulus `m` for part `c` must give 1 modulo `p`: `2` and `2 j` for a split
modulus, 1 else. -/
def weight_unit (cx : Bool) (kind j c : ℕ) : ℕ := if cx = true ∧ kind = 1 then (if c = 0 then 2 else 2 * j) else 1

/-- The tables of the plan that `accumulate_digits` uses are right (page, `accumulate_digits`, Assumes). -/
structure CrtTables (cx : Bool) (L : ℕ) (basis : ModPlan) (root : ℕ → ℕ) : Prop where
  positive : ∀ m < basis.n_mod, 0 < basis.modulus m
  coprime : ∀ m < basis.n_mod, ∀ m' < basis.n_mod, m ≠ m' → Nat.Coprime (basis.modulus m) (basis.modulus m')
  kinds : ∀ m < basis.n_mod, if cx then basis.kind m = 1 ∨ basis.kind m = 2 else basis.kind m = 0
  size : ∑ m ∈ Finset.range basis.n_mod, basis.modulus m * (basis.kind m + 1) < 2 ^ 15
  digits : L ≤ 7
  holds : plan_product basis < 2 ^ (38 * L)
  weights : ∀ m < basis.n_mod, ∀ c < parts cx, ∃ w : ℕ, w < plan_product basis ∧
    (∀ l < L, (if c = 0 then basis.crt_re m l else basis.crt_im m l) = exactly (digit38 w l)) ∧
    (∀ m' < basis.n_mod, m' ≠ m → basis.modulus m' ∣ w) ∧
    weight_unit cx (basis.kind m) (root m) c * w % basis.modulus m = 1 % basis.modulus m

/-- The byte of channel `c'` of modulus `m` for the entry at place `p + v`. -/
def entry_byte (res : ℤ → BitVec 8) (p chan_stride : ℤ) (basis : ModPlan) (m c' v : ℕ) : ℕ :=
  (res (p + (basis.chan0 m + c' : ℕ) * chan_stride + v)).toNat

/-- The bytes of modulus `m` are numbers below `p`. -/
def BytesSmall (cx : Bool) (res : ℤ → BitVec 8) (p chan_stride : ℤ) (basis : ModPlan) (m v : ℕ) : Prop :=
  ∀ c' < n_channels cx (basis.kind m), entry_byte res p chan_stride basis m c' v < basis.modulus m

/-- The bytes of modulus `m` belong to the integer `X + i Y` (page, `accumulate_digits`, Assumes, second point). -/
def BytesGood (cx : Bool) (res : ℤ → BitVec 8) (p chan_stride : ℤ) (basis : ModPlan) (root : ℕ → ℕ) (m v : ℕ)
    (X Y : ℤ) : Prop :=
  let r : ℕ → ℤ := fun c' => entry_byte res p chan_stride basis m c' v
  let q : ℤ := basis.modulus m
  BytesSmall cx res p chan_stride basis m v ∧
  (cx = false → r 0 ≡ X [ZMOD q]) ∧
  (cx = true → basis.kind m = 1 → r 0 ≡ X + root m * Y [ZMOD q] ∧ r 1 ≡ X - root m * Y [ZMOD q]) ∧
  (cx = true → basis.kind m = 2 → X ≡ r 0 - r 1 [ZMOD q] ∧ Y ≡ r 2 - r 0 - r 1 [ZMOD q])

/-- The digits of part `c` of entry `v` are whole numbers from 0 to `(2^15-1)(2^38-1)` that represent `Z` modulo `Q`. -/
def DigitsOf (out : ℕ → ℕ → ℕ → Float64Val) (L v c : ℕ) (Z : ℤ) (Q : ℕ) : Prop :=
  ∃ S : ℕ → ℕ, (∀ l < L, (out v c l).IsFin ∧ (out v c l).val = S l ∧ S l ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1)) ∧
    (∑ l ∈ Finset.range L, (S l : ℤ) * 2 ^ (38 * l)) ≡ Z [ZMOD Q]

/-- Page, `accumulate_digits`, Why, first paragraph: a congruence for every modulus is one modulo the product. -/
lemma modEq_prod {n : ℕ} {p : ℕ → ℕ} (coprime : ∀ m < n, ∀ m' < n, m ≠ m' → Nat.Coprime (p m) (p m'))
    {a b : ℤ} (each : ∀ m < n, a ≡ b [ZMOD (p m : ℕ)]) : a ≡ b [ZMOD (∏ m ∈ Finset.range n, p m : ℕ)] := by
  rw [Int.modEq_iff_dvd, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun i hi j hj ne => ?_) fun m hm => ?_
  · exact Nat.isCoprime_iff_coprime.2 (coprime i (by simpa using hi) j (by simpa using hj) ne)
  · exact Int.modEq_iff_dvd.1 (each m (Finset.mem_range.1 hm))

/-- A load of 32 bits is the number that its four bytes form. -/
lemma load_u32_eq (res : ℤ → BitVec 8) (b : ℤ) :
    load_u32 res b = BitVec.ofNat 32 (∑ k ∈ Finset.range 4, (res (b + (k : ℤ))).toNat * 256 ^ k) := by
  unfold load_u32
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append]
  refine congrArg (· % 2 ^ 32) ?_
  have a := (res (b + 1)).isLt
  have c := (res (b + 2)).isLt
  have d := (res b).isLt
  have app : ∀ x y : ℕ, y < 2 ^ 8 → x <<< 8 ||| y = x * 256 + y := fun x y h => by
    rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  rw [app _ _ d, app _ _ a, app _ _ c]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  ring

/-- A load of 16 bits is the number that its two bytes form. -/
lemma load_u16_eq (res : ℤ → BitVec 8) (b : ℤ) :
    load_u16 res b = BitVec.ofNat 32 (∑ k ∈ Finset.range 4,
      (if k < 2 then (res (b + (k : ℤ))).toNat else 0) * 256 ^ k) := by
  unfold load_u16
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_append]
  refine congrArg (· % 2 ^ 32) ?_
  have d := (res b).isLt
  have app : ∀ x y : ℕ, y < 2 ^ 8 → x <<< 8 ||| y = x * 256 + y := fun x y h => by
    rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]
  rw [app _ _ d]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, add_zero]
  norm_num
  ring

/-- A shift by `8 v` and the mask `0xff` give byte `v`. -/
lemma byte_of_and (w : BitVec 32) (v : ℕ) : ((w >>> (8 * v)) &&& 0xff).toNat = (byte w v).toNat := by
  rw [byte, BitVec.toNat_and, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

/-- A load of 32 bits holds the byte `v < 4` at the bit `8 v`. -/
lemma load_u32_byte (res : ℤ → BitVec 8) (b : ℤ) {v : ℕ} (hv : v < 4) :
    ((load_u32 res b >>> (8 * v)) &&& 0xff).toNat = (res (b + v)).toNat := by
  rw [byte_of_and, load_u32_eq]
  exact byte_ofNat_sum (fun k => (res (b + (k : ℤ))).toNat) (fun k _ => (res _).isLt) hv

/-- A load of 16 bits holds the byte `v < 2` at the bit `8 v`. -/
lemma load_u16_byte (res : ℤ → BitVec 8) (b : ℤ) {v : ℕ} (hv : v < 2) :
    ((load_u16 res b >>> (8 * v)) &&& 0xff).toNat = (res (b + v)).toNat := by
  rw [byte_of_and, load_u16_eq,
    byte_ofNat_sum (fun k => if k < 2 then (res (b + (k : ℤ))).toNat else 0)
      (fun k _ => by split_ifs; exacts [(res _).isLt, by norm_num]) (show v < 4 by omega), if_pos hv]

/-- Past the loaded bytes there is nothing. -/
lemma load_past (x : BitVec 32) {k : ℕ} (hx : x.toNat < 2 ^ k) {v : ℕ} (hv : k ≤ 8 * v) :
    ((x >>> (8 * v)) &&& 0xff).toNat = 0 := by
  have : x >>> (8 * v) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hv))
  rw [this]; rfl

/-- The integer `c` of a real matrix: the byte of the entry, or 0 past the four that are loaded. -/
lemma coefficient_real (res : ℤ → BitVec 8) (p chan_stride : ℤ) (basis : ModPlan) (m v c : ℕ) :
    (coefficient false res p chan_stride basis m v c).toNat =
      if v < 4 then entry_byte res p chan_stride basis m 0 v else 0 := by
  simp only [coefficient, if_true]
  split_ifs with h
  · rw [load_u32_byte res _ h]; simp [entry_byte]
  · exact load_past _ (load_u32 res _).isLt (by omega)

/-- The integers `c` of a complex matrix, from the bytes `r 0`, `r 1`, `r 2` of the entry (0 past the two loaded). -/
lemma coefficient_complex {res : ℤ → BitVec 8} {p chan_stride : ℤ} {basis : ModPlan} {m v : ℕ} {r : ℕ → ℕ}
    (hr : ∀ k, r k = if v < 2 then entry_byte res p chan_stride basis m k v else 0)
    (q_small : basis.modulus m < 2 ^ 15) (r0 : r 0 < basis.modulus m) (r1 : r 1 < basis.modulus m)
    (r2 : basis.kind m = 2 → r 2 < basis.modulus m) (c : ℕ) :
    (coefficient true res p chan_stride basis m v c).toNat =
      if c = 0 then (if basis.kind m = 2 then r 0 + basis.modulus m - r 1 else r 0 + r 1)
      else (if basis.kind m = 2 then r 2 + 2 * basis.modulus m - r 0 - r 1 else r 0 + basis.modulus m - r 1) := by
  have load : ∀ k : ℕ, ((load_u16 res (p + basis.chan0 m * chan_stride + k * chan_stride) >>> (8 * v)) &&& 0xff).toNat =
      r k := by
    intro k
    rw [hr]
    split_ifs with h
    · rw [load_u16_byte res _ h]
      unfold entry_byte
      congr 2
      push_cast; ring_nf
    · refine load_past _ (k := 16) ?_ (by omega)
      unfold load_u16
      rw [BitVec.toNat_setWidth]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)
  have e0 := load 0
  have e1 := load 1
  have e2 := load 2
  rw [Nat.cast_zero, zero_mul, add_zero] at e0
  rw [Nat.cast_one, one_mul] at e1
  rw [Nat.cast_ofNat] at e2
  have q : (BitVec.ofNat 32 (basis.modulus m)).toNat = basis.modulus m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have two : (2 : BitVec 32).toNat = 2 := rfl
  simp only [coefficient, Bool.true_eq_false, if_false]
  by_cases k2 : basis.kind m = 2
  · have r2 := r2 k2
    simp only [if_pos k2]
    generalize (load_u16 res (p + basis.chan0 m * chan_stride) >>> (8 * v)) &&& 0xff = R0 at e0 ⊢
    generalize (load_u16 res (p + basis.chan0 m * chan_stride + chan_stride) >>> (8 * v)) &&& 0xff = R1 at e1 ⊢
    generalize (load_u16 res (p + basis.chan0 m * chan_stride + 2 * chan_stride) >>> (8 * v)) &&& 0xff = R2 at e2 ⊢
    split_ifs
    · rw [BitVec.toNat_sub, BitVec.toNat_add, e0, e1, q]; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, two, q, e0, e1, e2]; omega
  · simp only [if_neg k2]
    generalize (load_u16 res (p + basis.chan0 m * chan_stride) >>> (8 * v)) &&& 0xff = R0 at e0 ⊢
    generalize (load_u16 res (p + basis.chan0 m * chan_stride + chan_stride) >>> (8 * v)) &&& 0xff = R1 at e1 ⊢
    split_ifs
    · rw [BitVec.toNat_add, e0, e1]; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_add, e0, e1, q]; omega

/-- With small bytes the integer `c` of a modulus is below `p (kind + 1)`. -/
lemma coefficient_lt {cx : Bool} {L : ℕ} {res : ℤ → BitVec 8} {p chan_stride : ℤ} {basis : ModPlan}
    {root : ℕ → ℕ} (tables : CrtTables cx L basis root) {m v : ℕ} (hm : m < basis.n_mod)
    (small : BytesSmall cx res p chan_stride basis m v) (c : ℕ) :
    (coefficient cx res p chan_stride basis m v c).toNat < basis.modulus m * (basis.kind m + 1) := by
  have q_pos := tables.positive m hm
  have q_small : basis.modulus m < 2 ^ 15 := by
    refine lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (basis.kind m))) ?_) tables.size
    exact Finset.single_le_sum (f := fun m => basis.modulus m * (basis.kind m + 1)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hm)
  have kinds := tables.kinds m hm
  cases cx with
  | false =>
    have k0 : basis.kind m = 0 := kinds
    rw [coefficient_real, k0]
    split_ifs
    · have := small 0 (by simp [n_channels]); omega
    · omega
  | true =>
    have k12 : basis.kind m = 1 ∨ basis.kind m = 2 := kinds
    obtain ⟨r, hr⟩ : ∃ r : ℕ → ℕ, ∀ k, r k = if v < 2 then entry_byte res p chan_stride basis m k v else 0 :=
      ⟨_, fun _ => rfl⟩
    have byte : ∀ k < n_channels true (basis.kind m), r k < basis.modulus m := fun k hk => by
      rw [hr]
      split_ifs
      · exact small k hk
      · exact q_pos
    have two : 2 ≤ n_channels true (basis.kind m) := by simp only [n_channels, if_true]; split_ifs <;> omega
    have r0 := byte 0 (by omega)
    have r1 := byte 1 (by omega)
    have r2 : basis.kind m = 2 → r 2 < basis.modulus m := fun k2 => byte 2 (by simp [n_channels, k2])
    rw [coefficient_complex hr q_small r0 r1 r2]
    rcases k12 with k | k
    · rw [k]; simp only [show (1 : ℕ) ≠ 2 by norm_num, if_false]; split_ifs <;> omega
    · have r2 := r2 k
      rw [k]; simp only [if_true]; split_ifs <;> omega

/-- `u32_to_double` is exact. -/
lemma u32_to_double_val (M : ArithModel) (c : BitVec 32) :
    (u32_to_double M c).IsFin ∧ (u32_to_double M c).val = c.toNat := by
  have hc := c.isLt
  have f1 : IsFloat64 ((2 : ℝ) ^ 52 + c.toNat) := by
    have h := isFloat64_natCast (n := 2 ^ 52 + c.toNat) (by omega)
    rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h
  have f2 : IsFloat64 ((2 : ℝ) ^ 52) := by
    have h := isFloat64_natCast (n := 2 ^ 52) (by norm_num)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have e1 : exactly (2 ^ 52 + c.toNat) = .finite _ f1 := by unfold exactly; rw [dif_pos f1]
  have e2 : exactly (2 ^ 52) = .finite _ f2 := by unfold exactly; rw [dif_pos f2]
  have fc : IsFloat64 (c.toNat : ℝ) := isFloat64_natCast (by omega)
  have out : u32_to_double M c = .finite _ fc := by
    unfold u32_to_double
    rw [e1, e2, sub_rn_finite M (a := .finite _ f1) (b := .finite _ f2) trivial trivial, ← roundRNVal_eq_self M fc]
    congr 1
    change (2 : ℝ) ^ 52 + c.toNat - 2 ^ 52 = c.toNat
    ring
  rw [out]; exact ⟨trivial, rfl⟩

/-- The digits to the base `2^38` give back the number. -/
lemma sum_digit38 (w L : ℕ) : ∑ l ∈ Finset.range L, digit38 w l * 2 ^ (38 * l) = w % 2 ^ (38 * L) := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 38 * (n + 1) = 38 * n + 38 by ring, pow_add, Nat.mod_mul]
    unfold digit38; ring

/-- Page, `accumulate_digits`, Why, second paragraph: with small bytes no step rounds, the digit is the sum of
coefficient times digit of the weight. -/
lemma accumulate_digits_exact (M : ArithModel) {cx : Bool} {L V : ℕ} {res : ℤ → BitVec 8} {p chan_stride : ℤ}
    {basis : ModPlan} {root : ℕ → ℕ} {digits : ℕ → ℕ → ℕ → Float64Val} (tables : CrtTables cx L basis root)
    (zero : ∀ v c l, digits v c l = float64Zero) {v c : ℕ} (hv : v < V) (hc : c < parts cx)
    (small : ∀ m < basis.n_mod, BytesSmall cx res p chan_stride basis m v)
    {w : ℕ → ℕ} (hw : ∀ m < basis.n_mod, ∀ l < L,
      (if c = 0 then basis.crt_re m l else basis.crt_im m l) = exactly (digit38 (w m) l))
    {l : ℕ} (hl : l < L) :
    let S := ∑ m ∈ Finset.range basis.n_mod, (coefficient cx res p chan_stride basis m v c).toNat * digit38 (w m) l
    S ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) ∧
    (accumulate_digits M L cx V digits res p chan_stride basis v c l).IsFin ∧
    (accumulate_digits M L cx V digits res p chan_stride basis v c l).val = S := by
  intro S
  have coef : ∀ m < basis.n_mod,
      (coefficient cx res p chan_stride basis m v c).toNat < basis.modulus m * (basis.kind m + 1) :=
    fun m hm => coefficient_lt tables hm (small m hm) c
  have digit : ∀ m, digit38 (w m) l ≤ 2 ^ 38 - 1 := fun m => by
    have := Nat.mod_lt (w m / 2 ^ (38 * l)) (show 0 < 2 ^ 38 by norm_num)
    unfold digit38; omega
  have part : ∀ n ≤ basis.n_mod, ∑ m ∈ Finset.range n,
      (coefficient cx res p chan_stride basis m v c).toNat * digit38 (w m) l ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) := by
    intro n hn
    have sub : ∑ m ∈ Finset.range n, basis.modulus m * (basis.kind m + 1) ≤
        ∑ m ∈ Finset.range basis.n_mod, basis.modulus m * (basis.kind m + 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hn)
    have co : ∑ m ∈ Finset.range n, (coefficient cx res p chan_stride basis m v c).toNat ≤
        ∑ m ∈ Finset.range n, basis.modulus m * (basis.kind m + 1) :=
      Finset.sum_le_sum fun m hm => (coef m (lt_of_lt_of_le (Finset.mem_range.1 hm) hn)).le
    calc ∑ m ∈ Finset.range n, (coefficient cx res p chan_stride basis m v c).toNat * digit38 (w m) l
        ≤ ∑ m ∈ Finset.range n, (coefficient cx res p chan_stride basis m v c).toNat * (2 ^ 38 - 1) :=
          Finset.sum_le_sum fun m _ => Nat.mul_le_mul_left _ (digit m)
      _ = (∑ m ∈ Finset.range n, (coefficient cx res p chan_stride basis m v c).toNat) * (2 ^ 38 - 1) := by
          rw [Finset.sum_mul]
      _ ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          have := tables.size
          omega
  have fold : ∀ n ≤ basis.n_mod,
      (((List.range n).foldl (accumulate_step M L cx V res p chan_stride basis) digits) v c l).IsFin ∧
      (((List.range n).foldl (accumulate_step M L cx V res p chan_stride basis) digits) v c l).val =
        ((∑ m ∈ Finset.range n, (coefficient cx res p chan_stride basis m v c).toNat * digit38 (w m) l : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [List.range_zero, List.foldl_nil, zero]
      exact ⟨isFin_float64Zero, by simp [val_float64Zero]⟩
    | succ n ih =>
      intro hn
      obtain ⟨f, e⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl (accumulate_step M L cx V res p chan_stride basis) digits = d at f e ⊢
      unfold accumulate_step
      rw [if_pos ⟨hv, hc, hl⟩, hw n (by omega) l hl]
      have dg : IsFloat64 (digit38 (w n) l : ℝ) := isFloat64_natCast (by have := digit n; omega)
      have de : exactly (digit38 (w n) l) = .finite _ dg := by unfold exactly; rw [dif_pos dg]
      obtain ⟨cf, cv⟩ := u32_to_double_val M (coefficient cx res p chan_stride basis n v c)
      have total : IsFloat64 ((∑ m ∈ Finset.range (n + 1),
          (coefficient cx res p chan_stride basis m v c).toNat * digit38 (w m) l : ℕ) : ℝ) :=
        isFloat64_natCast (le_trans (part (n + 1) hn) (by norm_num))
      have step : M.fma_rn (u32_to_double M (coefficient cx res p chan_stride basis n v c))
          (exactly (digit38 (w n) l)) (d v c l) = .finite _ total := by
        rw [de, fma_rn_finite M (b := .finite _ dg) cf trivial f, ← roundRNVal_eq_self M total, cv, e]
        congr 1
        change ((coefficient cx res p chan_stride basis n v c).toNat : ℝ) * (digit38 (w n) l : ℝ) + _ = _
        rw [Finset.sum_range_succ]
        push_cast
        ring
      rw [step]
      exact ⟨trivial, rfl⟩
  refine ⟨part _ le_rfl, ?_⟩
  rw [accumulate_digits_def]
  exact fold _ le_rfl

/-- Page, `accumulate_digits`, Concludes, with the clause on one wrong modulus. `size`: four entries for real, two for
complex matrices (page, Assumes, last point); a load has no more. -/
theorem accumulate_digits.contract (M : ArithModel) {cx : Bool} {L V : ℕ} {res : ℤ → BitVec 8} {p chan_stride : ℤ}
    {basis : ModPlan} {root : ℕ → ℕ} {digits out : ℕ → ℕ → ℕ → Float64Val} (tables : CrtTables cx L basis root)
    (size : V * parts cx ≤ 4) (zero : ∀ v c l, digits v c l = float64Zero)
    (run : accumulate_digits M L cx V digits res p chan_stride basis = out) :
    (∀ v c l, ¬(v < V ∧ c < parts cx ∧ l < L) → out v c l = digits v c l) ∧
    ∀ v < V, ∀ X Y : ℤ,
      ((∀ m < basis.n_mod, BytesGood cx res p chan_stride basis root m v X Y) →
        DigitsOf out L v 0 X (plan_product basis) ∧ (cx = true → DigitsOf out L v 1 Y (plan_product basis))) ∧
      (∀ m0 < basis.n_mod, (∀ m < basis.n_mod, m ≠ m0 → BytesGood cx res p chan_stride basis root m v X Y) →
        BytesSmall cx res p chan_stride basis m0 v →
        DigitsOf out L v 0 X (plan_product basis / basis.modulus m0) ∧
        (cx = true → DigitsOf out L v 1 Y (plan_product basis / basis.modulus m0))) := by
  subst run
  have outside : ∀ n v c l, ¬(v < V ∧ c < parts cx ∧ l < L) →
      ((List.range n).foldl (accumulate_step M L cx V res p chan_stride basis) digits) v c l = digits v c l := by
    intro n v c l out_
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold accumulate_step
      rw [if_neg out_]
      exact ih
  refine ⟨fun v c l out_ => by rw [accumulate_digits_def]; exact outside _ v c l out_, fun v hv X Y => ?_⟩
  -- the digits of a part are those of the sum of the coefficients times the weights
  have digits_of : (∀ m < basis.n_mod, BytesSmall cx res p chan_stride basis m v) → ∀ c < parts cx,
      ∀ (Z : ℤ) (Q : ℕ), (∀ w : ℕ → ℕ, (∀ m < basis.n_mod,
          (∀ m' < basis.n_mod, m' ≠ m → basis.modulus m' ∣ w m) ∧
          weight_unit cx (basis.kind m) (root m) c * w m % basis.modulus m = 1 % basis.modulus m) →
        (∑ m ∈ Finset.range basis.n_mod, ((coefficient cx res p chan_stride basis m v c).toNat : ℤ) * w m) ≡
          Z [ZMOD Q]) →
      DigitsOf (accumulate_digits M L cx V digits res p chan_stride basis) L v c Z Q := by
    intro small c hc Z Q cong
    have ex : ∀ m, ∃ w : ℕ, m < basis.n_mod → w < plan_product basis ∧
        (∀ l < L, (if c = 0 then basis.crt_re m l else basis.crt_im m l) = exactly (digit38 w l)) ∧
        (∀ m' < basis.n_mod, m' ≠ m → basis.modulus m' ∣ w) ∧
        weight_unit cx (basis.kind m) (root m) c * w % basis.modulus m = 1 % basis.modulus m := by
      intro m
      by_cases hm : m < basis.n_mod
      · obtain ⟨w, h⟩ := tables.weights m hm c hc; exact ⟨w, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose w hw using ex
    refine ⟨fun l => ∑ m ∈ Finset.range basis.n_mod,
      (coefficient cx res p chan_stride basis m v c).toNat * digit38 (w m) l, fun l hl => ?_, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := accumulate_digits_exact M tables zero hv hc small (w := w)
        (fun m hm => (hw m hm).2.1) hl
      exact ⟨h2, h3, h1⟩
    · have sum : (∑ l ∈ Finset.range L, ((∑ m ∈ Finset.range basis.n_mod,
            (coefficient cx res p chan_stride basis m v c).toNat * digit38 (w m) l : ℕ) : ℤ) * 2 ^ (38 * l)) =
          ∑ m ∈ Finset.range basis.n_mod, ((coefficient cx res p chan_stride basis m v c).toNat : ℤ) * w m := by
        simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm := Finset.mem_range.1 hm
        have lt : w m < 2 ^ (38 * L) := lt_trans (hw m hm).1 tables.holds
        have back : ∑ l ∈ Finset.range L, (digit38 (w m) l : ℤ) * 2 ^ (38 * l) = w m := by
          exact_mod_cast (sum_digit38 (w m) L).trans (Nat.mod_eq_of_lt lt)
        rw [← back, Finset.mul_sum]
        simp only [mul_assoc]
      rw [sum]
      exact cong w fun m hm => ⟨(hw m hm).2.2.1, (hw m hm).2.2.2⟩
  -- the term of a modulus whose bytes belong to `X + i Y` is congruent to the part asked for
  have term : ∀ m < basis.n_mod, BytesGood cx res p chan_stride basis root m v X Y → ∀ c < parts cx, ∀ w : ℕ,
      weight_unit cx (basis.kind m) (root m) c * w % basis.modulus m = 1 % basis.modulus m →
      ((coefficient cx res p chan_stride basis m v c).toNat : ℤ) * w ≡
        (if c = 0 then X else Y) [ZMOD basis.modulus m] := by
    intro m hm good c hc w unit
    have unit' : ((weight_unit cx (basis.kind m) (root m) c * w : ℕ) : ℤ) ≡ 1 [ZMOD basis.modulus m] := by
      exact_mod_cast Int.natCast_modEq_iff.2 unit
    have q_pos := tables.positive m hm
    have q_small : basis.modulus m < 2 ^ 15 := by
      refine lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos (basis.kind m))) ?_) tables.size
      exact Finset.single_le_sum (f := fun m => basis.modulus m * (basis.kind m + 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hm)
    have kinds := tables.kinds m hm
    obtain ⟨small, re, sp, inert⟩ := good
    cases cx with
    | false =>
      obtain rfl : c = 0 := by simpa [parts] using hc
      have v4 : v < 4 := by simp [parts] at size; omega
      rw [coefficient_real, if_pos v4, if_pos rfl]
      have w1 : (w : ℤ) ≡ 1 [ZMOD basis.modulus m] := by simpa [weight_unit] using unit'
      have := (re rfl).mul w1
      rwa [mul_one] at this
    | true =>
      have v2 : v < 2 := by simp [parts] at size; omega
      have two : 2 ≤ n_channels true (basis.kind m) := by simp only [n_channels, if_true]; split_ifs <;> omega
      have r0 := small 0 (by omega)
      have r1 := small 1 (by omega)
      have r2 : basis.kind m = 2 → entry_byte res p chan_stride basis m 2 v < basis.modulus m :=
        fun k2 => small 2 (by simp [n_channels, k2])
      rw [coefficient_complex (r := fun k => entry_byte res p chan_stride basis m k v)
        (fun _ => (if_pos v2).symm) q_small r0 r1 r2]
      have c01 : c = 0 ∨ c = 1 := by simp [parts] at hc; omega
      have q0 : (basis.modulus m : ℤ) ≡ 0 [ZMOD basis.modulus m] := Int.modEq_zero_iff_dvd.2 dvd_rfl
      have k12 : basis.kind m = 1 ∨ basis.kind m = 2 := kinds
      rcases k12 with k | k
      · have k' : basis.kind m ≠ 2 := by omega
        obtain ⟨h0, h1⟩ := sp rfl k
        rcases c01 with rfl | rfl
        · simp only [if_neg k', if_true]
          have u2 : (2 : ℤ) * w ≡ 1 [ZMOD basis.modulus m] := by simpa [weight_unit, k] using unit'
          have s : ((entry_byte res p chan_stride basis m 0 v + entry_byte res p chan_stride basis m 1 v : ℕ) : ℤ) ≡
              2 * X [ZMOD basis.modulus m] := by
            rw [Nat.cast_add]
            exact (h0.add h1).trans (int_modEq_of_eq (by ring))
          refine (s.mul_right _).trans ?_
          have := u2.mul_left X
          rw [mul_one] at this
          exact (int_modEq_of_eq (by ring)).trans this
        · simp only [if_neg k', if_neg one_ne_zero]
          have u2 : (2 * (root m : ℤ)) * w ≡ 1 [ZMOD basis.modulus m] := by
            simpa [weight_unit, k] using unit'
          have s : ((entry_byte res p chan_stride basis m 0 v + basis.modulus m -
              entry_byte res p chan_stride basis m 1 v : ℕ) : ℤ) ≡ 2 * root m * Y [ZMOD basis.modulus m] := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
            exact ((h0.add q0).sub h1).trans (int_modEq_of_eq (by ring))
          refine (s.mul_right _).trans ?_
          have := u2.mul_left Y
          rw [mul_one] at this
          exact (int_modEq_of_eq (by ring)).trans this
      · have k' : basis.kind m ≠ 1 := by omega
        obtain ⟨h0, h1⟩ := inert rfl k
        have w1 : (w : ℤ) ≡ 1 [ZMOD basis.modulus m] := by simpa [weight_unit, k] using unit'
        have r2 := r2 k
        rcases c01 with rfl | rfl
        · simp only [if_pos k, if_true]
          have s : ((entry_byte res p chan_stride basis m 0 v + basis.modulus m -
              entry_byte res p chan_stride basis m 1 v : ℕ) : ℤ) ≡ X [ZMOD basis.modulus m] := by
            rw [Nat.cast_sub (by omega), Nat.cast_add]
            exact ((Int.ModEq.add_left _ q0).sub_right _).trans ((int_modEq_of_eq (by ring)).trans h0.symm)
          have := s.mul w1
          rwa [mul_one] at this
        · simp only [if_pos k, if_neg one_ne_zero]
          have s : ((entry_byte res p chan_stride basis m 2 v + 2 * basis.modulus m -
              entry_byte res p chan_stride basis m 0 v - entry_byte res p chan_stride basis m 1 v : ℕ) : ℤ) ≡
              Y [ZMOD basis.modulus m] := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]
            have q2 : ((2 : ℕ) : ℤ) * basis.modulus m ≡ 0 [ZMOD basis.modulus m] :=
              Int.modEq_zero_iff_dvd.2 (dvd_mul_left _ _)
            exact (((Int.ModEq.add_left _ q2).sub_right _).sub_right _).trans
              ((int_modEq_of_eq (by ring)).trans h1.symm)
          have := s.mul w1
          rwa [mul_one] at this
  have smallOf : ∀ m, BytesGood cx res p chan_stride basis root m v X Y → BytesSmall cx res p chan_stride basis m v :=
    fun m h => h.1
  have part_lt : cx = true → (1 : ℕ) < parts cx := fun h => by simp [parts, h]
  have part0 : (0 : ℕ) < parts cx := by unfold parts; split_ifs <;> omega
  -- all moduli good
  have all : (∀ m < basis.n_mod, BytesGood cx res p chan_stride basis root m v X Y) → ∀ c < parts cx,
      DigitsOf (accumulate_digits M L cx V digits res p chan_stride basis) L v c (if c = 0 then X else Y)
        (plan_product basis) := by
    intro good c hc
    refine digits_of (fun m hm => smallOf m (good m hm)) c hc _ _ fun w hw => ?_
    unfold plan_product
    refine modEq_prod tables.coprime fun m' hm' => ?_
    refine Int.ModEq.trans ?_ (term m' hm' (good m' hm') c hc (w m') (hw m' hm').2)
    have rest : ∀ m ∈ Finset.range basis.n_mod, m ≠ m' →
        ((coefficient cx res p chan_stride basis m v c).toNat : ℤ) * w m ≡ 0 [ZMOD basis.modulus m'] := by
      intro m hm ne
      refine Int.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right ?_ _)
      exact_mod_cast (hw m (Finset.mem_range.1 hm)).1 m' hm' ne.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hm')]
    refine (Int.ModEq.add_left _ ?_).trans (int_modEq_of_eq (add_zero _))
    refine Int.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun m hm => ?_)
    rw [Finset.mem_erase] at hm
    exact Int.modEq_zero_iff_dvd.1 (rest m hm.2 hm.1)
  -- one modulus with any small bytes
  have one : ∀ m0 < basis.n_mod, (∀ m < basis.n_mod, m ≠ m0 → BytesGood cx res p chan_stride basis root m v X Y) →
      BytesSmall cx res p chan_stride basis m0 v → ∀ c < parts cx,
      DigitsOf (accumulate_digits M L cx V digits res p chan_stride basis) L v c (if c = 0 then X else Y)
        (plan_product basis / basis.modulus m0) := by
    intro m0 hm0 good small0 c hc
    have small : ∀ m < basis.n_mod, BytesSmall cx res p chan_stride basis m v := fun m hm => by
      by_cases h : m = m0
      · exact h ▸ small0
      · exact smallOf m (good m hm h)
    refine digits_of small c hc _ _ fun w hw => ?_
    -- the moduli with `p_m0` replaced by 1
    set q : ℕ → ℕ := fun m => if m = m0 then 1 else basis.modulus m with hq
    have prod : ∏ m ∈ Finset.range basis.n_mod, q m = plan_product basis / basis.modulus m0 := by
      have split : basis.modulus m0 * ∏ m ∈ Finset.range basis.n_mod, q m = plan_product basis := by
        unfold plan_product
        rw [← Finset.mul_prod_erase _ basis.modulus (Finset.mem_range.2 hm0),
          ← Finset.mul_prod_erase _ q (Finset.mem_range.2 hm0), show q m0 = 1 by rw [hq]; exact if_pos rfl, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [hq]; exact if_neg (Finset.mem_erase.1 hm).1
      rw [← split, Nat.mul_div_cancel_left _ (tables.positive m0 hm0)]
    rw [← prod]
    have coprime : ∀ m < basis.n_mod, ∀ m' < basis.n_mod, m ≠ m' → Nat.Coprime (q m) (q m') := by
      intro m hm m' hm' ne
      rw [hq]
      simp only
      split_ifs with a b
      · exact Nat.coprime_one_left _
      · exact Nat.coprime_one_left _
      · exact Nat.coprime_one_right _
      · exact tables.coprime m hm m' hm' ne
    refine modEq_prod coprime fun m' hm' => ?_
    by_cases h : m' = m0
    · rw [show q m' = 1 by rw [hq]; exact if_pos h, Nat.cast_one]; exact Int.modEq_one
    rw [show q m' = basis.modulus m' by rw [hq]; exact if_neg h]
    refine Int.ModEq.trans ?_ (term m' hm' (good m' hm' h) c hc (w m') (hw m' hm').2)
    have rest : ∀ m ∈ Finset.range basis.n_mod, m ≠ m' →
        ((coefficient cx res p chan_stride basis m v c).toNat : ℤ) * w m ≡ 0 [ZMOD basis.modulus m'] := by
      intro m hm ne
      refine Int.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right ?_ _)
      exact_mod_cast (hw m (Finset.mem_range.1 hm)).1 m' hm' ne.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hm')]
    refine (Int.ModEq.add_left _ ?_).trans (int_modEq_of_eq (add_zero _))
    refine Int.modEq_zero_iff_dvd.2 (Finset.dvd_sum fun m hm => ?_)
    rw [Finset.mem_erase] at hm
    exact Int.modEq_zero_iff_dvd.1 (rest m hm.2 hm.1)
  refine ⟨fun good => ⟨?_, fun h => ?_⟩, fun m0 hm0 good small0 => ⟨?_, fun h => ?_⟩⟩
  · exact all good 0 part0
  · exact all good 1 (part_lt h)
  · exact one m0 hm0 good small0 0 part0
  · exact one m0 hm0 good small0 1 (part_lt h)

/-! ## `crt_finish` and its part -/

/-- `push_triple`, lines 135-141. Returns the new `(h, m, r)`. -/
noncomputable def push_triple (M : ArithModel) (x h m r : Float64Val) : Float64Val × Float64Val × Float64Val :=
  let (h, e) := sum_exact M h x
  let (m, e2) := sum_exact M m e
  (h, m, M.add_rn r e2)

/-- Lines 189-192: the proposal `q` for the quotient. -/
noncomputable def crt_q (M : ArithModel) (L : ℕ) (a : ℕ → Float64Val) (basis : ModPlan) : Float64Val :=
  let below := if 2 < L then M.mul_rn (a (L - 3)) basis.quot3 else float64Zero
  rint (M.fma_rn (a (L - 1)) basis.quot1 (M.fma_rn (a (L - 2)) basis.quot2 below))

/-- One carry, lines 198-200. -/
noncomputable def crt_carry (M : ArithModel) (a : ℕ → Float64Val) (l : ℕ) : ℕ → Float64Val :=
  let carry := rint (M.mul_rn (a l) (pow2i (-38)))
  Function.update (Function.update a l (M.fma_rn carry.neg (pow2i 38) (a l))) (l + 1) (M.add_rn (a (l + 1)) carry)

/-- Lines 194-201: `q` times the digits of `P` is taken off, then the carries. -/
noncomputable def crt_digits (M : ArithModel) (L : ℕ) (a : ℕ → Float64Val) (basis : ModPlan) : ℕ → Float64Val :=
  let q := crt_q M L a basis
  let a := fun l => if l < L then M.fma_rn q.neg (basis.prod_digits l) (a l) else a l
  (List.range (L - 1)).foldl (crt_carry M) a

/-- Lines 202-205: the leading sum, as a triple `(h, m, r)`. -/
noncomputable def crt_leading (M : ArithModel) (L : ℕ) (b : ℕ → Float64Val) : Float64Val × Float64Val × Float64Val :=
  (List.range (L - 1)).reverse.foldl
    (fun s l => push_triple M (M.mul_rn (b l) (pow2i (38 * l))) s.1 s.2.1 s.2.2)
    (M.mul_rn (b (L - 1)) (pow2i (38 * ((L - 1 : ℕ) : ℤ))), float64Zero, float64Zero)

/-- Lines 207-209: one number times `sc1`, then times `sc2`. -/
noncomputable def crt_scale (M : ArithModel) (x sc1 sc2 : Float64Val) : Float64Val := M.mul_rn (M.mul_rn x sc1) sc2

/-- Lines 212-216: the four last sums. Returns `(out_hi, out_lo, out_3)`. -/
noncomputable def crt_sums (M : ArithModel) (h m r : Float64Val) : Float64Val × Float64Val × Float64Val :=
  let (m, t1) := sum_exact M m r
  let (h, t2) := sum_exact M h m
  let (lo, out_3) := sum_exact M t2 t1
  let (out_hi, out_lo) := sum_exact M h lo
  (out_hi, out_lo, out_3)

/-- Lines 210-216: the addends are pushed, then the four last sums. -/
noncomputable def crt_tail (M : ArithModel) (h m r c_hi c_lo : Float64Val) : Float64Val × Float64Val × Float64Val :=
  let s := push_triple M c_hi h m r
  let s := push_triple M c_lo s.1 s.2.1 s.2.2
  crt_sums M s.1 s.2.1 s.2.2

/-- What `crt_finish` returns: the mark (`fail`), and the three numbers written to the caller. -/
structure CrtOut where
  fail : Prop
  out_hi : Float64Val
  out_lo : Float64Val
  out_3 : Float64Val

/-- `crt_finish<L>`, lines 186-218. The array `a` is overwritten in the program and not read again. -/
noncomputable irreducible_def crt_finish (M : ArithModel) (L : ℕ) (a : ℕ → Float64Val) (basis : ModPlan)
    (bound sc1 sc2 c_hi c_lo : Float64Val) : CrtOut :=
  let q := crt_q M L a basis
  let b := crt_digits M L a basis
  let s := crt_leading M L b
  let fail := ¬Float64Val.lt q.abs (pow2i 15) ∨ ¬Float64Val.le s.1.abs bound
  let out := crt_tail M (crt_scale M s.1 sc1 sc2) (crt_scale M s.2.1 sc1 sc2) (crt_scale M s.2.2 sc1 sc2) c_hi c_lo
  ⟨fail, out.1, out.2.1, out.2.2⟩

/-- A whole number below `2^53` in modulus is stored and rounded to itself. -/
private lemma crt_rn_int (M : ArithModel) {z : ℤ} (h : |z| ≤ 2 ^ 53 - 1) : M.rn z = z :=
  rn_of_isFloat64 M (isFloat64_int h)

/-- A number that rounds to at most `2^1021` is finite. -/
private lemma crt_rn_le (M : ArithModel) {x : ℝ} (h : |x| ≤ 2 ^ (1021 : ℤ)) : |M.rn x| ≤ omegaMax :=
  (abs_rn_le_of_abs_le M (isFloat64Unbounded_zpow (by norm_num)) h).trans
    (le_omegaMax_of_le_two_zpow (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- A fused multiply-add of finite numbers with a whole, small exact result is exact. -/
private lemma crt_fma_int (M : ArithModel) {a b c : Float64Val} (ha : a.IsFin) (hb : b.IsFin) (hc : c.IsFin) {z : ℤ}
    (val : a.val * b.val + c.val = z) (small : |z| ≤ 2 ^ 53 - 1) :
    (M.fma_rn a b c).IsFin ∧ (M.fma_rn a b c).val = z := by
  have fin : (M.fma_rn a b c).IsFin := by
    rw [fma_rn_finite M ha hb hc, roundRNVal_isFin_iff, val, crt_rn_int M small]
    exact (isFloat64_int small).2
  exact ⟨fin, by rw [fma_rn_val M fin, val, crt_rn_int M small]⟩

/-- `exactly` of a whole, small number. -/
private lemma crt_exactly {z : ℤ} (small : |z| ≤ 2 ^ 53 - 1) :
    (exactly (z : ℝ)).IsFin ∧ (exactly (z : ℝ)).val = z := by
  unfold exactly
  rw [dif_pos (isFloat64_int small)]
  exact ⟨trivial, rfl⟩

/-- A proposal `q` that passes the test is a whole number from `0` to `2^15 - 1`. -/
private lemma crt_q_range (M : ArithModel) {L : ℕ} {a : ℕ → Float64Val} {basis : ModPlan}
    (digits : ∀ l < L, NonNegOrInf (a l)) (L_low : 2 ≤ L)
    (quot : (basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
      (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val))
    (q_small : Float64Val.lt (crt_q M L a basis).abs (pow2i 15)) :
    ∃ q : ℕ, q < 2 ^ 15 ∧ (crt_q M L a basis).IsFin ∧ (crt_q M L a basis).val = q := by
  obtain ⟨⟨f1, p1⟩, ⟨f2, p2⟩, ⟨f3, p3⟩⟩ := quot
  have below : NonNegOrInf (if 2 < L then M.mul_rn (a (L - 3)) basis.quot3 else float64Zero) := by
    split_ifs with h
    · exact nonNegOrInf_mul_rn M (digits _ (by omega)) (nonNegOrInf_of_fin f3 p3)
    · exact nonNegOrInf_zero
  have w : NonNegOrInf (M.fma_rn (a (L - 1)) basis.quot1 (M.fma_rn (a (L - 2)) basis.quot2
      (if 2 < L then M.mul_rn (a (L - 3)) basis.quot3 else float64Zero))) :=
    nonNegOrInf_fma_rn M (digits _ (by omega)) (nonNegOrInf_of_fin f1 p1)
      (nonNegOrInf_fma_rn M (digits _ (by omega)) (nonNegOrInf_of_fin f2 p2) below)
  unfold crt_q at q_small ⊢
  simp only at q_small ⊢
  generalize M.fma_rn (a (L - 1)) basis.quot1 (M.fma_rn (a (L - 2)) basis.quot2
      (if 2 < L then M.mul_rn (a (L - 3)) basis.quot3 else float64Zero)) = y at w q_small ⊢
  obtain ⟨p15, v15⟩ := pow2i_val (e := 15) (by norm_num) (by norm_num)
  obtain ⟨t, htf, ht, tv⟩ : ∃ (t : ℝ) (ht : IsFloat64 t), pow2i 15 = .finite t ht ∧ t = 2 ^ (15 : ℤ) := by
    revert p15 v15
    cases pow2i 15 with
    | finite t ht => exact fun _ v => ⟨t, ht, rfl, v⟩
    | posInf => exact fun f => f.elim
    | negInf => exact fun f => f.elim
    | nan => exact fun f => f.elim
  rw [ht] at q_small
  cases y with
  | finite v hv =>
    have v0 : 0 ≤ v := w.2 trivial
    rw [rint_finite hv] at q_small ⊢
    have z0 : 0 ≤ rintZ v := by
      unfold rintZ
      have : 0 ≤ ⌊v⌋ := Int.floor_nonneg.2 v0
      split_ifs <;> omega
    have lt : (rintZ v : ℝ) < 2 ^ (15 : ℤ) := by
      have h : |(rintZ v : ℝ)| < t := q_small
      rw [tv] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    have ltZ : rintZ v < 2 ^ 15 := by
      have : (rintZ v : ℝ) < ((2 ^ 15 : ℤ) : ℝ) := by
        refine lt_of_lt_of_le lt (le_of_eq ?_)
        norm_num
      exact_mod_cast this
    refine ⟨(rintZ v).toNat, by omega, trivial, ?_⟩
    show (rintZ v : ℝ) = ((rintZ v).toNat : ℝ)
    exact_mod_cast (Int.toNat_of_nonneg z0).symm
  | posInf => exact q_small.elim
  | negInf => exact absurd rfl w.1
  | nan => exact q_small.elim

/-- One carry: digit `k` is left with at most `2^37`, and the carry goes to digit `k + 1`. -/
private lemma crt_carry_step (M : ArithModel) {a : ℕ → Float64Val} {k : ℕ} {x y : ℤ}
    (hx : (a k).IsFin ∧ (a k).val = x) (hy : (a (k + 1)).IsFin ∧ (a (k + 1)).val = y)
    (x_le : |x| ≤ 2 ^ 53 - 2 ^ 38 + 1) (y_le : |y| ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1)) :
    ∃ c : ℤ, |x - c * 2 ^ 38| ≤ 2 ^ 37 ∧ |y + c| ≤ 2 ^ 53 - 2 ^ 38 + 1 ∧
      ((crt_carry M a k k).IsFin ∧ (crt_carry M a k k).val = ((x - c * 2 ^ 38 : ℤ) : ℝ)) ∧
      ((crt_carry M a k (k + 1)).IsFin ∧ (crt_carry M a k (k + 1)).val = ((y + c : ℤ) : ℝ)) ∧
      (∀ l, l ≠ k → l ≠ k + 1 → crt_carry M a k l = a l) := by
  obtain ⟨m38, v38⟩ := pow2i_val (e := -38) (by norm_num) (by norm_num)
  obtain ⟨p38, w38⟩ := pow2i_val (e := 38) (by norm_num) (by norm_num)
  have x53 : |x| ≤ 2 ^ 53 - 1 := le_trans x_le (by norm_num)
  have scaled : IsFloat64Unbounded ((x : ℝ) * 2 ^ (-38 : ℤ)) := isFloat64Unbounded_dyadic x53 (by norm_num)
  have scaled_le : |(x : ℝ) * 2 ^ (-38 : ℤ)| ≤ 32767 + 1 / 4 := by
    have h : |(x : ℝ)| ≤ 2 ^ 53 - 2 ^ 38 + 1 := by exact_mod_cast x_le
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-38 : ℤ) by positivity)]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    norm_num
  have q_fin : (M.mul_rn (a k) (pow2i (-38))).IsFin := by
    rw [mul_rn_finite M hx.1 m38, roundRNVal_isFin_iff, hx.2, v38, rn_of_unbounded M scaled]
    refine scaled_le.trans (le_omegaMax_of_le_two_zpow ?_)
    exact le_trans (by norm_num : (32767 : ℝ) + 1 / 4 ≤ 2 ^ (15 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have q_val : (M.mul_rn (a k) (pow2i (-38))).val = (x : ℝ) * 2 ^ (-38 : ℤ) := by
    rw [mul_rn_val M q_fin, hx.2, v38, rn_of_unbounded M scaled]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = rintZ ((x : ℝ) * 2 ^ (-38 : ℤ)) := ⟨_, rfl⟩
  have near := rintZ_abs_sub ((x : ℝ) * 2 ^ (-38 : ℤ))
  rw [← hc] at near
  have c_le : |c| ≤ 2 ^ 15 - 1 := by
    have h : |(c : ℝ)| ≤ 32767 + 3 / 4 := by
      have e := abs_le.1 scaled_le
      have n := abs_le.1 near
      rw [abs_le]
      constructor <;> linarith [e.1, e.2, n.1, n.2]
    have h' : |(c : ℝ)| < 32768 := lt_of_le_of_lt h (by norm_num)
    have : |c| < 32768 := by exact_mod_cast h'
    omega
  have rest : |x - c * 2 ^ 38| ≤ 2 ^ 37 := by
    have h : |((x - c * 2 ^ 38 : ℤ) : ℝ)| ≤ 2 ^ 37 := by
      have e : ((x - c * 2 ^ 38 : ℤ) : ℝ) = ((x : ℝ) * 2 ^ (-38 : ℤ) - c) * 2 ^ 38 := by
        have two : (2 : ℝ) ^ (-38 : ℤ) * 2 ^ 38 = 1 := by norm_num
        push_cast
        rw [sub_mul, mul_assoc, two, mul_one]
        norm_num
      rw [e, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 38 by positivity)]
      refine (mul_le_mul_of_nonneg_right near (by positivity)).trans (le_of_eq ?_)
      norm_num
    exact_mod_cast h
  have carried : |y + c| ≤ 2 ^ 53 - 2 ^ 38 + 1 := by
    refine (abs_add_le _ _).trans ((add_le_add y_le c_le).trans ?_)
    norm_num
  have c53 : |c| ≤ 2 ^ 53 - 1 := le_trans c_le (by norm_num)
  have carry_eq : rint (M.mul_rn (a k) (pow2i (-38))) = exactly (c : ℝ) := by
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin q_fin
    have vv : v = (x : ℝ) * 2 ^ (-38 : ℤ) := by rw [← q_val, e]; rfl
    rw [e, rint_finite hv, hc, ← vv]
    unfold exactly
    rw [dif_pos (isFloat64_rintZ hv)]
  have cf := crt_exactly c53
  have cn : (exactly (c : ℝ)).neg.IsFin ∧ (exactly (c : ℝ)).neg.val = -(c : ℝ) :=
    ⟨isFin_neg_iff.2 cf.1, by rw [val_neg, cf.2]⟩
  have low := crt_fma_int M cn.1 p38 hx.1 (z := x - c * 2 ^ 38)
    (by rw [cn.2, w38, hx.2]; push_cast; norm_num; ring) (le_trans rest (by norm_num))
  have carried53 : |y + c| ≤ 2 ^ 53 - 1 := le_trans carried (by norm_num)
  have hsum : (a (k + 1)).val + (exactly (c : ℝ)).val = ((y + c : ℤ) : ℝ) := by rw [hy.2, cf.2]; push_cast; rfl
  have high_fin : (M.add_rn (a (k + 1)) (exactly (c : ℝ))).IsFin := by
    rw [add_rn_finite M hy.1 cf.1, roundRNVal_isFin_iff, hsum, crt_rn_int M carried53]
    exact (isFloat64_int carried53).2
  have high : (M.add_rn (a (k + 1)) (exactly (c : ℝ))).val = ((y + c : ℤ) : ℝ) := by
    rw [add_rn_val M high_fin, hsum, crt_rn_int M carried53]
  have at_k : crt_carry M a k k = M.fma_rn (exactly (c : ℝ)).neg (pow2i 38) (a k) := by
    unfold crt_carry
    simp only [carry_eq]
    rw [Function.update_of_ne (by omega), Function.update_self]
  have at_k1 : crt_carry M a k (k + 1) = M.add_rn (a (k + 1)) (exactly (c : ℝ)) := by
    unfold crt_carry
    simp only [carry_eq]
    rw [Function.update_self]
  refine ⟨c, rest, carried, by rw [at_k]; exact low, by rw [at_k1]; exact ⟨high_fin, high⟩, fun l h1 h2 => ?_⟩
  unfold crt_carry
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

/-- The state after the first `k` carries. -/
private lemma crt_carries (M : ArithModel) {L : ℕ} {a : ℕ → Float64Val} {d : ℕ → ℤ}
    (start : ∀ l < L, (a l).IsFin ∧ (a l).val = d l)
    (d_le : ∀ l < L, |d l| ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1)) :
    ∀ k, k + 1 ≤ L → ∃ b : ℕ → ℤ,
      (∀ l < L, ((List.range k).foldl (crt_carry M) a l).IsFin ∧ ((List.range k).foldl (crt_carry M) a l).val = b l) ∧
      (∀ l < k, |b l| ≤ 2 ^ 37) ∧ |b k| ≤ 2 ^ 53 - 2 ^ 38 + 1 ∧ (∀ l < L, k < l → b l = d l) ∧
      ∑ l ∈ Finset.range L, b l * 2 ^ (38 * l) = ∑ l ∈ Finset.range L, d l * 2 ^ (38 * l) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact ⟨d, fun l hl => by simpa using start l hl, fun l hl => absurd hl (Nat.not_lt_zero _),
      le_trans (d_le 0 (by omega)) (by norm_num), fun _ _ _ => rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨b, fin, low, here, above, sum⟩ := ih (by omega)
    have next : b (k + 1) = d (k + 1) := above _ (by omega) (by omega)
    obtain ⟨c, rest, carried, at_k, at_k1, other⟩ := crt_carry_step M (fin k (by omega)) (fin (k + 1) (by omega)) here
      (by rw [next]; exact d_le _ (by omega))
    have fold : (List.range (k + 1)).foldl (crt_carry M) a = crt_carry M ((List.range k).foldl (crt_carry M) a) k := by
      rw [List.range_succ, List.foldl_append]; rfl
    refine ⟨Function.update (Function.update b k (b k - c * 2 ^ 38)) (k + 1) (b (k + 1) + c), ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      rw [fold]
      by_cases h1 : l = k + 1
      · subst h1; rw [Function.update_self]; exact at_k1
      by_cases h0 : l = k
      · subst h0; rw [Function.update_of_ne h1, Function.update_self]; exact at_k
      rw [other l h0 h1, Function.update_of_ne h1, Function.update_of_ne h0]; exact fin l hl
    · intro l hl
      rw [Function.update_of_ne (by omega)]
      by_cases h0 : l = k
      · subst h0; rw [Function.update_self]; exact rest
      rw [Function.update_of_ne h0]; exact low l (by omega)
    · rw [Function.update_self]; exact carried
    · intro l hl kl
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact above l hl (by omega)
    · rw [← sum]
      have split : ∀ l, Function.update (Function.update b k (b k - c * 2 ^ 38)) (k + 1) (b (k + 1) + c) l *
            2 ^ (38 * l) = b l * 2 ^ (38 * l) +
          ((if l = k + 1 then c * 2 ^ (38 * (k + 1)) else 0) - (if l = k then c * 2 ^ (38 * (k + 1)) else 0)) := by
        intro l
        by_cases h1 : l = k + 1
        · subst h1
          rw [Function.update_self, if_pos rfl, if_neg (by omega)]; ring
        by_cases h0 : l = k
        · subst h0
          rw [Function.update_of_ne h1, Function.update_self, if_neg h1, if_pos rfl,
            show 38 * (l + 1) = 38 * l + 38 by ring, pow_add]
          ring
        rw [Function.update_of_ne h1, Function.update_of_ne h0, if_neg h1, if_neg h0]; ring
      rw [Finset.sum_congr rfl fun l _ => split l, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_ite_eq' (Finset.range L), Finset.sum_ite_eq' (Finset.range L),
        if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega)), sub_self, add_zero]

/-- Page, `crt_finish`, Why, step 1: if `q` passes the test, the reduction and the carries are exact. The new digits
`b` represent the old sum minus `q P`, all but the highest are at most `2^37` in modulus. -/
lemma crt_digits_exact (M : ArithModel) {L P : ℕ} {a : ℕ → Float64Val} {basis : ModPlan} {aZ : ℕ → ℕ}
    (L_low : 2 ≤ L) (L_high : L ≤ 7)
    (digits : ∀ l < L, (a l).IsFin ∧ (a l).val = aZ l ∧ aZ l ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1))
    (holds : P < 2 ^ (38 * L)) (prod : ∀ l < L, basis.prod_digits l = exactly (digit38 P l))
    (quot : (basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
      (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val))
    (q_small : Float64Val.lt (crt_q M L a basis).abs (pow2i 15)) :
    ∃ (q : ℕ) (b : ℕ → ℤ), q < 2 ^ 15 ∧
      (∀ l < L, (crt_digits M L a basis l).IsFin ∧ (crt_digits M L a basis l).val = b l) ∧
      (∀ l, l + 1 < L → |b l| ≤ 2 ^ 37) ∧ |b (L - 1)| ≤ 2 ^ 53 ∧
      ∑ l ∈ Finset.range L, b l * 2 ^ (38 * l) = (∑ l ∈ Finset.range L, (aZ l : ℤ) * 2 ^ (38 * l)) - q * P := by
  obtain ⟨q, q_lt, qf, qv⟩ := crt_q_range M
    (fun l hl => nonNegOrInf_of_fin (digits l hl).1 (by rw [(digits l hl).2.1]; positivity)) L_low quot q_small
  set d : ℕ → ℤ := fun l => (aZ l : ℤ) - q * (digit38 P l : ℤ) with hd
  have range : ∀ l < L, |d l| ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) := by
    intro l hl
    have h1 : (aZ l : ℤ) ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) := by
      have h : (aZ l : ℤ) ≤ (((2 ^ 15 - 1) * (2 ^ 38 - 1) : ℕ) : ℤ) := by exact_mod_cast (digits l hl).2.2
      exact h.trans (by norm_num)
    have h2 : (digit38 P l : ℤ) ≤ 2 ^ 38 - 1 := by
      have : digit38 P l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
      have : (digit38 P l : ℤ) < 2 ^ 38 := by exact_mod_cast this
      omega
    have h3 : (q : ℤ) ≤ 2 ^ 15 - 1 := by
      have : (q : ℤ) < 2 ^ 15 := by exact_mod_cast q_lt
      omega
    have h4 := mul_le_mul h3 h2 (Int.natCast_nonneg _) (by norm_num)
    have h5 : 0 ≤ (q : ℤ) * (digit38 P l : ℤ) := by positivity
    have h0 : (0 : ℤ) ≤ aZ l := Int.natCast_nonneg _
    have e : d l = (aZ l : ℤ) - q * (digit38 P l : ℤ) := rfl
    rw [abs_le, e]
    constructor <;> linarith
  have start : ∀ l < L, (if l < L then M.fma_rn (crt_q M L a basis).neg (basis.prod_digits l) (a l) else a l).IsFin ∧
      (if l < L then M.fma_rn (crt_q M L a basis).neg (basis.prod_digits l) (a l) else a l).val = d l := by
    intro l hl
    rw [if_pos hl, prod l hl]
    have dsmall : |(digit38 P l : ℤ)| ≤ 2 ^ 53 - 1 := by
      have : digit38 P l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
      rw [Nat.abs_cast]
      have : (digit38 P l : ℤ) < 2 ^ 38 := by exact_mod_cast this
      omega
    have e := crt_exactly dsmall
    rw [Int.cast_natCast] at e
    refine crt_fma_int M (isFin_neg_iff.2 qf) e.1 (digits l hl).1 (z := d l) ?_ (le_trans (range l hl) (by norm_num))
    rw [val_neg, qv, e.2, (digits l hl).2.1, hd]
    push_cast
    ring
  obtain ⟨b, fin, low, top, -, sum⟩ := crt_carries M start range (L - 1) (by omega)
  refine ⟨q, b, q_lt, fun l hl => fin l hl, fun l hl => low l (by omega), le_trans top (by norm_num), ?_⟩
  have digitsP : ∑ l ∈ Finset.range L, (digit38 P l : ℤ) * 2 ^ (38 * l) = P := by
    have h := sum_digit38 P L
    rw [Nat.mod_eq_of_lt holds] at h
    exact_mod_cast h
  rw [sum, ← digitsP, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hd]; ring

/-- Page, `crt_finish`, Why, step 2: the sums of the upper digits are at most `2.01` times the whole number. -/
lemma crt_partial_sums {L : ℕ} {b : ℕ → ℤ} (low : ∀ l, l + 1 < L → |b l| ≤ 2 ^ 37) {l : ℕ} (hl : l < L) :
    100 * |∑ k ∈ Finset.Ico l L, b k * 2 ^ (38 * k)| ≤ 201 * |∑ k ∈ Finset.range L, b k * 2 ^ (38 * k)| := by
  have split : ∑ k ∈ Finset.range L, b k * 2 ^ (38 * k) =
      ∑ k ∈ Finset.range l, b k * 2 ^ (38 * k) + ∑ k ∈ Finset.Ico l L, b k * 2 ^ (38 * k) :=
    (Finset.sum_range_add_sum_Ico _ hl.le).symm
  have lower : ∀ n ≤ l, (2 ^ 38 - 1) * |∑ k ∈ Finset.range n, b k * 2 ^ (38 * k)| ≤ 2 ^ 37 * (2 ^ (38 * n) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have before := ih (by omega)
      have hb := low n (by omega)
      rw [Finset.sum_range_succ]
      have tri := abs_add_le (∑ k ∈ Finset.range n, b k * 2 ^ (38 * k)) (b n * 2 ^ (38 * n))
      have last : |b n * 2 ^ (38 * n)| ≤ 2 ^ 37 * 2 ^ (38 * n) := by
        rw [abs_mul, abs_pow, abs_two]; exact mul_le_mul_of_nonneg_right hb (by positivity)
      rw [show 38 * (n + 1) = 38 * n + 38 by ring, pow_add]
      nlinarith
  have low_l := lower l le_rfl
  have dvd : (2 : ℤ) ^ (38 * l) ∣ ∑ k ∈ Finset.Ico l L, b k * 2 ^ (38 * k) :=
    Finset.dvd_sum fun k hk => Dvd.dvd.mul_left (pow_dvd_pow 2 (by simp at hk; omega)) _
  by_cases zero : ∑ k ∈ Finset.Ico l L, b k * 2 ^ (38 * k) = 0
  · rw [zero]; simp
  · have big : (2 : ℤ) ^ (38 * l) ≤ |∑ k ∈ Finset.Ico l L, b k * 2 ^ (38 * k)| :=
      Int.le_of_dvd (abs_pos.2 zero) ((dvd_abs _ _).2 dvd)
    rw [split]
    generalize ∑ k ∈ Finset.Ico l L, b k * 2 ^ (38 * k) = U at big ⊢
    generalize ∑ k ∈ Finset.range l, b k * 2 ^ (38 * k) = V at low_l ⊢
    generalize (2 : ℤ) ^ (38 * l) = Q at big low_l
    have tri : |U| ≤ |V + U| + |V| := by
      have h := abs_add_le (V + U) (-V)
      rwa [show V + U + -V = U by ring, abs_neg] at h
    have small : 1000 * |V| ≤ 501 * Q := by
      have := abs_nonneg V
      omega
    have := abs_nonneg U
    linarith

/-- Page, `crt_finish`, Why, steps 3 and 6: after `k` numbers with exact sum `X` have been pushed, each partial sum at
most `A`, the triple `(h, m, r)` is this far from `X`. -/
def TripleInv (k : ℕ) (A X h m r : ℝ) : Prop :=
  |h - X| ≤ k * (1 + k * (2 : ℝ) ^ (-48 : ℤ)) * u * A ∧
  |h + m - X| ≤ k * (k + 1) / 2 * (1 + k * (2 : ℝ) ^ (-47 : ℤ)) * u ^ 2 * A ∧
  |h + m + r - X| ≤ k * (k + 1) * (k + 2) / 6 * (1 + k * (2 : ℝ) ^ (-45 : ℤ)) * u ^ 3 * A

/-- One push keeps `TripleInv`. A finite new `r` shows that all numbers involved are finite. -/
lemma push_triple_step (M : ArithModel) {k : ℕ} {A X : ℝ} {x h m r h' m' r' : Float64Val} (few : k < 8)
    (inv : TripleInv k A X h.val m.val r.val) (bound : |X + x.val| ≤ A)
    (out : push_triple M x h m r = (h', m', r')) (fin : r'.IsFin) :
    (x.IsFin ∧ h.IsFin ∧ m.IsFin ∧ r.IsFin ∧ h'.IsFin ∧ m'.IsFin) ∧
    TripleInv (k + 1) A (X + x.val) h'.val m'.val r'.val := by
  unfold push_triple at out
  generalize h1 : sum_exact M h x = p1 at out
  obtain ⟨s1, e1⟩ := p1
  generalize h2 : sum_exact M m e1 = p2 at out
  simp only [h2] at out
  obtain ⟨s2, e2⟩ := p2
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl, rfl⟩ := out
  have c1 := sum_exact.contract M h1
  have c2 := sum_exact.contract M h2
  have a := add_rn_isFin_args M fin
  obtain ⟨fs2, sum2, err2⟩ := c2.2.2.1 a.2
  obtain ⟨fm, fe1, -⟩ := c2.2.1 fs2
  obtain ⟨fs1, sum1, err1⟩ := c1.2.2.1 fe1
  obtain ⟨fh, fx, -⟩ := c1.2.1 fs1
  refine ⟨⟨fx, fh, fm, a.1, fs1, fs2⟩, ?_⟩
  have rerr := rn_add_err M (isFloat64Unbounded_val a.1) (isFloat64Unbounded_val a.2)
  rw [← add_rn_val M fin] at rerr
  obtain ⟨i1, i2, i3⟩ := inv
  have A0 : 0 ≤ A := (abs_nonneg _).trans bound
  -- the three constants grow enough
  have n1 : (k : ℝ) * (1 + k * 2 ^ (-48 : ℤ)) * u + (1 + k * (1 + k * 2 ^ (-48 : ℤ)) * u) * u / (1 - u) ≤
      (k + 1) * (1 + (k + 1) * 2 ^ (-48 : ℤ)) * u := by
    unfold u; interval_cases k <;> norm_num
  have n2 : (k : ℝ) * (k + 1) / 2 * (1 + k * 2 ^ (-47 : ℤ)) * u ^ 2 +
      (k * (k + 1) / 2 * (1 + k * 2 ^ (-47 : ℤ)) * u ^ 2 +
        (k + 1) * (1 + (k + 1) * 2 ^ (-48 : ℤ)) * u) * u / (1 - u) ≤
      (k + 1) * (k + 1 + 1) / 2 * (1 + (k + 1) * 2 ^ (-47 : ℤ)) * u ^ 2 := by
    unfold u; interval_cases k <;> norm_num
  have n3 : (k : ℝ) * (k + 1) * (k + 2) / 6 * (1 + k * 2 ^ (-45 : ℤ)) * u ^ 3 +
      (k * (k + 1) * (k + 2) / 6 * (1 + k * 2 ^ (-45 : ℤ)) * u ^ 3 +
        (k + 1) * (k + 1 + 1) / 2 * (1 + (k + 1) * 2 ^ (-47 : ℤ)) * u ^ 2) * u ≤
      (k + 1) * (k + 1 + 1) * (k + 1 + 2) / 6 * (1 + (k + 1) * 2 ^ (-45 : ℤ)) * u ^ 3 := by
    unfold u; interval_cases k <;> norm_num
  set c1k : ℝ := (k : ℝ) * (1 + k * 2 ^ (-48 : ℤ)) * u with hc1
  set c2k : ℝ := (k : ℝ) * (k + 1) / 2 * (1 + k * 2 ^ (-47 : ℤ)) * u ^ 2 with hc2
  set c3k : ℝ := (k : ℝ) * (k + 1) * (k + 2) / 6 * (1 + k * 2 ^ (-45 : ℤ)) * u ^ 3 with hc3
  set d1 : ℝ := ((k : ℝ) + 1) * (1 + (k + 1) * 2 ^ (-48 : ℤ)) * u with hd1
  set d2 : ℝ := ((k : ℝ) + 1) * (k + 1 + 1) / 2 * (1 + (k + 1) * 2 ^ (-47 : ℤ)) * u ^ 2 with hd2
  set d3 : ℝ := ((k : ℝ) + 1) * (k + 1 + 1) * (k + 1 + 2) / 6 * (1 + (k + 1) * 2 ^ (-45 : ℤ)) * u ^ 3 with hd3
  replace i1 : |h.val - X| ≤ c1k * A := i1
  replace i2 : |h.val + m.val - X| ≤ c2k * A := i2
  replace i3 : |h.val + m.val + r.val - X| ≤ c3k * A := i3
  have uu : (0 : ℝ) < 1 - u := by have := u_lt_one; linarith
  have u0 := u_nonneg
  -- the leading number
  have E1 : |e1.val| ≤ (1 + c1k) * u / (1 - u) * A := by
    have hs : (1 - u) * |s1.val| ≤ |h.val + x.val| := by
      have t := abs_sub_abs_le_abs_sub s1.val (h.val + x.val)
      rw [show s1.val - (h.val + x.val) = -e1.val by linarith, abs_neg] at t
      linarith
    have hb : |h.val + x.val| ≤ (1 + c1k) * A := by
      rw [show h.val + x.val = (X + x.val) + (h.val - X) by ring]
      exact (abs_add_le _ _).trans (by rw [add_mul, one_mul]; exact add_le_add bound i1)
    rw [div_mul_eq_mul_div, le_div_iff₀ uu]
    calc |e1.val| * (1 - u) ≤ u * |s1.val| * (1 - u) := mul_le_mul_of_nonneg_right err1 uu.le
      _ = u * ((1 - u) * |s1.val|) := by ring
      _ ≤ u * ((1 + c1k) * A) := mul_le_mul_of_nonneg_left (hs.trans hb) u0
      _ = (1 + c1k) * u * A := by ring
  have T1 : |s1.val - (X + x.val)| ≤ d1 * A := by
    rw [show s1.val - (X + x.val) = (h.val - X) - e1.val by linarith]
    refine (abs_sub _ _).trans ((add_le_add i1 E1).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ A0
    have : (1 + c1k) * u / (1 - u) = (1 + k * (1 + k * 2 ^ (-48 : ℤ)) * u) * u / (1 - u) := by rw [hc1]
    rw [this]; exact n1
  -- the second number
  have E2 : |e2.val| ≤ (c2k + d1) * u / (1 - u) * A := by
    have hs : (1 - u) * |s2.val| ≤ |m.val + e1.val| := by
      have t := abs_sub_abs_le_abs_sub s2.val (m.val + e1.val)
      rw [show s2.val - (m.val + e1.val) = -e2.val by linarith, abs_neg] at t
      linarith
    have hb : |m.val + e1.val| ≤ (c2k + d1) * A := by
      rw [show m.val + e1.val = (h.val + m.val - X) - (s1.val - (X + x.val)) by linarith, add_mul]
      exact (abs_sub _ _).trans (add_le_add i2 T1)
    rw [div_mul_eq_mul_div, le_div_iff₀ uu]
    calc |e2.val| * (1 - u) ≤ u * |s2.val| * (1 - u) := mul_le_mul_of_nonneg_right err2 uu.le
      _ = u * ((1 - u) * |s2.val|) := by ring
      _ ≤ u * ((c2k + d1) * A) := mul_le_mul_of_nonneg_left (hs.trans hb) u0
      _ = (c2k + d1) * u * A := by ring
  have T2 : |s1.val + s2.val - (X + x.val)| ≤ d2 * A := by
    rw [show s1.val + s2.val - (X + x.val) = (h.val + m.val - X) - e2.val by linarith]
    refine (abs_sub _ _).trans ((add_le_add i2 E2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right n2 A0
  -- the third number
  have T3 : |s1.val + s2.val + (M.add_rn r e2).val - (X + x.val)| ≤ d3 * A := by
    have split : s1.val + s2.val + (M.add_rn r e2).val - (X + x.val) =
        (h.val + m.val + r.val - X) + ((M.add_rn r e2).val - (r.val + e2.val)) := by linarith
    have re : |r.val + e2.val| ≤ (c3k + d2) * A := by
      rw [show r.val + e2.val = (h.val + m.val + r.val - X) - (s1.val + s2.val - (X + x.val)) by linarith, add_mul]
      exact (abs_sub _ _).trans (add_le_add i3 T2)
    rw [split]
    refine (abs_add_le _ _).trans ?_
    have delta : |(M.add_rn r e2).val - (r.val + e2.val)| ≤ (c3k + d2) * u * A := by
      refine rerr.trans ?_
      calc u * |r.val + e2.val| ≤ u * ((c3k + d2) * A) := mul_le_mul_of_nonneg_left re u0
        _ = (c3k + d2) * u * A := by ring
    refine (add_le_add i3 delta).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right n3 A0
  unfold TripleInv
  push_cast
  exact ⟨T1, T2, T3⟩

/-- A push of whole numbers gives whole numbers. -/
lemma push_triple_int (M : ArithModel) {x h m r h' m' r' : Float64Val}
    (ints : ∃ a b c d : ℤ, x.val = a ∧ h.val = b ∧ m.val = c ∧ r.val = d)
    (out : push_triple M x h m r = (h', m', r')) (fin : r'.IsFin) :
    ∃ b c d : ℤ, h'.val = b ∧ m'.val = c ∧ r'.val = d := by
  unfold push_triple at out
  generalize h1 : sum_exact M h x = p1 at out
  obtain ⟨s1, e1⟩ := p1
  generalize h2 : sum_exact M m e1 = p2 at out
  simp only [h2] at out
  obtain ⟨s2, e2⟩ := p2
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl, rfl⟩ := out
  have c1 := sum_exact.contract M h1
  have c2 := sum_exact.contract M h2
  have a := add_rn_isFin_args M fin
  obtain ⟨fs2, sum2, -⟩ := c2.2.2.1 a.2
  obtain ⟨-, fe1, v2⟩ := c2.2.1 fs2
  obtain ⟨fs1, sum1, -⟩ := c1.2.2.1 fe1
  obtain ⟨-, -, v1⟩ := c1.2.1 fs1
  obtain ⟨xi, hi_, mi, ri, ex, eh, em, er⟩ := ints
  have r' := add_rn_val M fin
  obtain ⟨w1, hw1⟩ := rn_intCast M (hi_ + xi)
  have s1v : s1.val = (w1 : ℝ) := by rw [v1, eh, ex, ← hw1]; push_cast; ring_nf
  have e1v : e1.val = ((hi_ + xi - w1 : ℤ) : ℝ) := by
    push_cast; rw [← eh, ← ex, ← s1v]; linarith
  obtain ⟨w2, hw2⟩ := rn_intCast M (mi + (hi_ + xi - w1))
  have s2v : s2.val = (w2 : ℝ) := by rw [v2, em, e1v, ← hw2]; push_cast; ring_nf
  have e2v : e2.val = ((mi + (hi_ + xi - w1) - w2 : ℤ) : ℝ) := by
    rw [show ((mi + (hi_ + xi - w1) - w2 : ℤ) : ℝ) = (mi : ℝ) + ((hi_ + xi - w1 : ℤ) : ℝ) - w2 by push_cast; ring,
      ← em, ← e1v, ← s2v]
    linarith
  obtain ⟨w3, hw3⟩ := rn_intCast M (ri + (mi + (hi_ + xi - w1) - w2))
  refine ⟨w1, w2, w3, s1v, s2v, ?_⟩
  rw [r', er, e2v, ← hw3]; push_cast; ring_nf

/-- Page, `crt_finish`, Why, step 5: the two scalings of a whole number are exact. -/
lemma crt_scale_exact (M : ArithModel) {x sc1 sc2 : Float64Val} {g1 g2 n : ℤ} (x_int : x.val = n)
    (s1 : sc1.IsFin ∧ |sc1.val| = (2 : ℝ) ^ g1) (s2 : sc2.IsFin ∧ sc2.val = (2 : ℝ) ^ g2)
    (g_low : -1022 ≤ g1) (g_sum : -1022 ≤ g1 + g2) (fin : (crt_scale M x sc1 sc2).IsFin) :
    x.IsFin ∧ (crt_scale M x sc1 sc2).val = x.val * sc1.val * sc2.val := by
  have f1 := mul_rn_isFin_args M (a := M.mul_rn x sc1) (b := sc2) fin
  have f2 := mul_rn_isFin_args M f1.1
  refine ⟨f2.1, ?_⟩
  -- a double that is a whole number has a form with an exponent that is not negative
  obtain ⟨mx, e, hm, e0, he⟩ : ∃ mx e : ℤ, |mx| ≤ 2 ^ 53 - 1 ∧ 0 ≤ e ∧ x.val = (mx : ℝ) * 2 ^ e := by
    obtain ⟨mx, e, hm, -, he⟩ := isFloat64Unbounded_val f2.1
    by_cases e0 : 0 ≤ e
    · exact ⟨mx, e, hm, e0, he⟩
    · refine ⟨n, 0, ?_, le_rfl, by rw [x_int, zpow_zero, mul_one]⟩
      have h : (n : ℝ) * 2 ^ (-e).toNat = mx := by
        rw [← x_int, he, ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (two_ne_zero),
          add_neg_cancel, zpow_zero, mul_one]
      have h' : n * 2 ^ (-e).toNat = mx := by exact_mod_cast h
      refine le_trans ?_ hm
      rw [← h', abs_mul, abs_pow, abs_two]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))
  have form : ∀ g : ℤ, -1022 ≤ g → IsFloat64Unbounded (x.val * 2 ^ g) := fun g hg =>
    ⟨mx, e + g, hm, by omega, by rw [he, mul_assoc, ← zpow_add₀ (two_ne_zero)]⟩
  have neg : ∀ y : ℝ, IsFloat64Unbounded y → IsFloat64Unbounded (-y) := fun y hy => isFloat64Unbounded_neg hy
  have a : IsFloat64Unbounded (x.val * sc1.val) := by
    rcases (abs_eq (by positivity)).1 s1.2 with h | h <;> rw [h]
    · exact form g1 g_low
    · rw [mul_neg]; exact neg _ (form g1 g_low)
  have b : IsFloat64Unbounded (x.val * sc1.val * sc2.val) := by
    rw [s2.2]
    rcases (abs_eq (by positivity)).1 s1.2 with h | h <;> rw [h]
    · rw [mul_assoc, ← zpow_add₀ (two_ne_zero)]; exact form _ g_sum
    · rw [mul_neg, neg_mul, mul_assoc, ← zpow_add₀ (two_ne_zero)]; exact neg _ (form _ g_sum)
  have v1 : (M.mul_rn x sc1).val = x.val * sc1.val := by rw [mul_rn_val M f1.1, rn_of_unbounded M a]
  unfold crt_scale
  rw [mul_rn_val M (a := M.mul_rn x sc1) (b := sc2) fin, v1, rn_of_unbounded M b]

/-- Page, `crt_finish`, Why, steps 5 and 7: the four last sums are exact, and the third word is small. -/
lemma crt_sums_exact (M : ArithModel) {h m r out_hi out_lo out_3 : Float64Val} {A : ℝ}
    (m_small : |m.val| ≤ 801 / 100 * u * A) (r_small : |r.val| ≤ 37 * u ^ 2 * A)
    (out : crt_sums M h m r = (out_hi, out_lo, out_3)) (fin : out_hi.IsFin) :
    (h.IsFin ∧ m.IsFin ∧ r.IsFin ∧ out_lo.IsFin ∧ out_3.IsFin) ∧
    out_hi.val + out_lo.val + out_3.val = h.val + m.val + r.val ∧
    |out_lo.val| ≤ u * |out_hi.val| ∧ out_hi.val = M.rn (out_hi.val + out_lo.val) ∧
    |out_3.val| ≤ 6 / 5 * u ^ 2 * |out_hi.val| + 73 * u ^ 3 * A := by
  unfold crt_sums at out
  generalize h1 : sum_exact M m r = p1 at out
  obtain ⟨s1, t1⟩ := p1
  simp only at out
  generalize h2 : sum_exact M h s1 = p2 at out
  obtain ⟨s2, t2⟩ := p2
  simp only at out
  generalize h3 : sum_exact M t2 t1 = p3 at out
  obtain ⟨s3, e3⟩ := p3
  simp only at out
  generalize h4 : sum_exact M s2 s3 = p4 at out
  obtain ⟨s4, e4⟩ := p4
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl, rfl⟩ := out
  have c1 := sum_exact.contract M h1
  have c2 := sum_exact.contract M h2
  have c3 := sum_exact.contract M h3
  have c4 := sum_exact.contract M h4
  obtain ⟨f2, f3, v4⟩ := c4.2.1 fin
  obtain ⟨ft2, ft1, v3⟩ := c3.2.1 f3
  obtain ⟨g2, sum2, -⟩ := c2.2.2.1 ft2
  obtain ⟨fh, g1, -⟩ := c2.2.1 g2
  obtain ⟨g1', sum1, -⟩ := c1.2.2.1 ft1
  obtain ⟨fm, fr, v1⟩ := c1.2.1 g1'
  have u0 := u_nonneg
  have u_small : u ≤ 1 / 1000 := by unfold u; norm_num
  have om : (0 : ℝ) < omegaMax := lt_of_lt_of_le one_pos one_le_omegaMax
  have big : ∀ y : Float64Val, y.IsFin → |y.val| ≤ omegaMax := fun y hy => (isFloat64_val hy).2
  have t1_le : |t1.val| ≤ u * |s1.val| := (c1.2.2.1 ft1).2.2
  have t2_le : |t2.val| ≤ u * |s2.val| := (c2.2.2.1 ft2).2.2
  -- the fourth sum is small
  have G : |s3.val| ≤ (1 + u) * u * (|s2.val| + |s1.val|) := by
    have err := rn_add_err M (isFloat64Unbounded_val ft2) (isFloat64Unbounded_val ft1)
    rw [← v3] at err
    have t := abs_sub_abs_le_abs_sub s3.val (t2.val + t1.val)
    have s := abs_add_le t2.val t1.val
    calc |s3.val| ≤ (1 + u) * |t2.val + t1.val| := by linarith
      _ ≤ (1 + u) * (u * |s2.val| + u * |s1.val|) :=
        mul_le_mul_of_nonneg_left (s.trans (add_le_add t2_le t1_le)) (by linarith)
      _ = (1 + u) * u * (|s2.val| + |s1.val|) := by ring
  have fin_lo : e4.IsFin := by
    refine c4.2.2.2.2 fin (lt_of_le_of_lt G ?_)
    have a := big _ f2
    have b := big _ g1'
    have k : (1 + u) * u ≤ 1 / 500 := by nlinarith
    calc (1 + u) * u * (|s2.val| + |s1.val|) ≤ 1 / 500 * (omegaMax + omegaMax) :=
          mul_le_mul k (add_le_add a b) (by positivity) (by norm_num)
      _ < omegaMax := by linarith
  have fin_3 : e3.IsFin := by
    refine c3.2.2.2.2 f3 (lt_of_le_of_lt t1_le ?_)
    calc u * |s1.val| ≤ 1 / 1000 * omegaMax := mul_le_mul u_small (big _ g1') (abs_nonneg _) (by norm_num)
      _ < omegaMax := by linarith
  obtain ⟨-, sum4, lo_le⟩ := c4.2.2.1 fin_lo
  obtain ⟨-, sum3, e3_le⟩ := c3.2.2.1 fin_3
  refine ⟨⟨fh, fm, fr, fin_lo, fin_3⟩, by linarith, lo_le, ?_, ?_⟩
  · rw [sum4]; exact v4
  have A0 : 0 ≤ A := by
    by_contra h
    have : 801 / 100 * u * A < 0 := mul_neg_of_pos_of_neg (by have := u_pos; positivity) (lt_of_not_ge h)
    linarith [abs_nonneg m.val]
  have Q : |s1.val| ≤ 9 * u * A := by
    have err := rn_add_err M (isFloat64Unbounded_val fm) (isFloat64Unbounded_val fr)
    rw [← v1] at err
    have t := abs_sub_abs_le_abs_sub s1.val (m.val + r.val)
    have s := (abs_add_le m.val r.val).trans (add_le_add m_small r_small)
    have h1 : |s1.val| ≤ (1 + u) * (801 / 100 * u * A + 37 * u ^ 2 * A) := by
      calc |s1.val| ≤ (1 + u) * |m.val + r.val| := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left s (by linarith)
    have h2 : (1 + u) * (801 / 100 * u + 37 * u ^ 2) ≤ 9 * u := by
      have : (1 + u) * (801 / 100 + 37 * u) ≤ 9 := by nlinarith
      calc (1 + u) * (801 / 100 * u + 37 * u ^ 2) = (1 + u) * (801 / 100 + 37 * u) * u := by ring
        _ ≤ 9 * u := mul_le_mul_of_nonneg_right this u0
    calc |s1.val| ≤ (1 + u) * (801 / 100 * u + 37 * u ^ 2) * A := h1.trans (le_of_eq (by ring))
      _ ≤ 9 * u * A := mul_le_mul_of_nonneg_right h2 A0
  have P2 : |s2.val| ≤ (1 + u) * |s4.val| + |s3.val| := by
    have t := abs_sub_abs_le_abs_sub s2.val (s4.val + e4.val)
    rw [show s2.val - (s4.val + e4.val) = -s3.val by linarith, abs_neg] at t
    have s := (abs_add_le s4.val e4.val).trans (add_le_add le_rfl lo_le)
    linarith
  have P : |s2.val| ≤ 11 / 10 * |s4.val| + 1 / 10 * |s1.val| := by
    have k : (1 + u) * u ≤ 1 / 100 := by nlinarith
    have hG := G.trans (mul_le_mul_of_nonneg_right k (by positivity))
    have h4 := mul_le_mul_of_nonneg_right (show 1 + u ≤ 1001 / 1000 by linarith) (abs_nonneg s4.val)
    have := abs_nonneg s4.val
    have := abs_nonneg s1.val
    linarith
  have G' : |s3.val| ≤ 6 / 5 * u * (|s4.val| + |s1.val|) := by
    refine G.trans ?_
    have k : (1 + u) * (11 / 10) ≤ 6 / 5 := by linarith
    have sum : |s2.val| + |s1.val| ≤ 11 / 10 * (|s4.val| + |s1.val|) := by
      have := abs_nonneg s1.val
      linarith
    calc (1 + u) * u * (|s2.val| + |s1.val|) ≤ (1 + u) * u * (11 / 10 * (|s4.val| + |s1.val|)) :=
          mul_le_mul_of_nonneg_left sum (by positivity)
      _ = (1 + u) * (11 / 10) * u * (|s4.val| + |s1.val|) := by ring
      _ ≤ 6 / 5 * u * (|s4.val| + |s1.val|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k u0) (by positivity)
  have u2 : 0 ≤ u ^ 2 := sq_nonneg _
  have last : |e3.val| ≤ 6 / 5 * u ^ 2 * (|s4.val| + |s1.val|) := by
    refine e3_le.trans ((mul_le_mul_of_nonneg_left G' u0).trans (le_of_eq (by ring)))
  have Q' := mul_le_mul_of_nonneg_left Q (show 0 ≤ 6 / 5 * u ^ 2 by positivity)
  have u3 : 0 ≤ u ^ 3 * A := mul_nonneg (pow_nonneg u0 3) A0
  have e : 6 / 5 * u ^ 2 * (9 * u * A) = 54 / 5 * (u ^ 3 * A) := by ring
  rw [e] at Q'
  rw [mul_add] at last
  linarith

/-- A sum of two finite numbers far below the overflow limit, and its error, are finite. -/
private lemma crt_sum_small (M : ArithModel) {a b s e : Float64Val} {K : ℝ} (out : sum_exact M a b = (s, e))
    (fa : a.IsFin) (fb : b.IsFin) (h : |a.val| + |b.val| ≤ K) (K_le : K ≤ 2 ^ (1020 : ℤ)) :
    s.IsFin ∧ e.IsFin ∧ |s.val| ≤ 2 * K ∧ |e.val| ≤ K := by
  have c := sum_exact.contract M out
  have ab : |a.val + b.val| ≤ K := (abs_add_le _ _).trans h
  have K0 : 0 ≤ K := (abs_nonneg _).trans ab
  have step : (2 : ℝ) ^ (1020 : ℤ) < 2 ^ (1021 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have big : (2 : ℝ) ^ (1021 : ℤ) ≤ omegaMax :=
    le_omegaMax_of_le_two_zpow (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have fs : s.IsFin := by
    rw [c.1, add_rn_finite M fa fb, roundRNVal_isFin_iff]
    exact crt_rn_le M (ab.trans (K_le.trans step.le))
  have sv := (c.2.1 fs).2.2
  have u_small : u ≤ 1 / 1000 := by unfold u; norm_num
  have u0 := u_nonneg
  have s_le : |s.val| ≤ 2 * K := by
    have err := rn_add_err M (isFloat64Unbounded_val fa) (isFloat64Unbounded_val fb)
    rw [← sv] at err
    have t := abs_sub_abs_le_abs_sub s.val (a.val + b.val)
    have m := mul_le_mul u_small ab (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith
  have fe : e.IsFin := by
    refine c.2.2.2.2 fs (lt_of_le_of_lt ?_ (lt_of_lt_of_le step big))
    have := abs_nonneg a.val
    linarith
  refine ⟨fs, fe, s_le, ((c.2.2.1 fe).2.2).trans ?_⟩
  have m := mul_le_mul u_small s_le (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
  linarith

/-- A push of small finite numbers stays finite, and grows at most eight times. -/
private lemma crt_push_small (M : ArithModel) {x h m r h' m' r' : Float64Val} {K : ℝ}
    (out : push_triple M x h m r = (h', m', r'))
    (fx : x.IsFin ∧ |x.val| ≤ K) (fh : h.IsFin ∧ |h.val| ≤ K) (fm : m.IsFin ∧ |m.val| ≤ K)
    (fr : r.IsFin ∧ |r.val| ≤ K) (K_le : K ≤ 2 ^ (1016 : ℤ)) :
    (h'.IsFin ∧ |h'.val| ≤ 8 * K) ∧ (m'.IsFin ∧ |m'.val| ≤ 8 * K) ∧ (r'.IsFin ∧ |r'.val| ≤ 8 * K) := by
  unfold push_triple at out
  generalize h1 : sum_exact M h x = p1 at out
  obtain ⟨s1, e1⟩ := p1
  generalize h2 : sum_exact M m e1 = p2 at out
  simp only [h2] at out
  obtain ⟨s2, e2⟩ := p2
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl, rfl⟩ := out
  have K0 : 0 ≤ K := (abs_nonneg _).trans fx.2
  have top : 8 * K ≤ 2 ^ (1020 : ℤ) := by
    refine (mul_le_mul_of_nonneg_left K_le (by norm_num)).trans ?_
    rw [show (1020 : ℤ) = 4 + 1016 by norm_num, zpow_add₀ (two_ne_zero)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨f1, g1, a1, b1⟩ := crt_sum_small M (K := 2 * K) h1 fh.1 fx.1 (by linarith [fh.2, fx.2]) (le_trans (by linarith : 2 * K ≤ 8 * K) top)
  obtain ⟨f2, g2, a2, b2⟩ := crt_sum_small M (K := 3 * K) h2 fm.1 g1 (by linarith [fm.2]) (le_trans (by linarith : 3 * K ≤ 8 * K) top)
  have re : |r.val + e2.val| ≤ 4 * K := (abs_add_le _ _).trans (by linarith [fr.2])
  have fin : (M.add_rn r e2).IsFin := by
    rw [add_rn_finite M fr.1 g2, roundRNVal_isFin_iff]
    refine crt_rn_le M (re.trans (le_trans (by linarith) (top.trans ?_)))
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have rle : |(M.add_rn r e2).val| ≤ 8 * K := by
    have err := rn_add_err M (isFloat64Unbounded_val fr.1) (isFloat64Unbounded_val g2)
    rw [← add_rn_val M fin] at err
    have t := abs_sub_abs_le_abs_sub (M.add_rn r e2).val (r.val + e2.val)
    have u_small : u ≤ 1 / 1000 := by unfold u; norm_num
    have m := mul_le_mul u_small re (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith
  exact ⟨⟨f1, by linarith⟩, ⟨f2, by linarith⟩, ⟨fin, rle⟩⟩

/-- A finite third number after a push shows that the summands of the push were finite. -/
private lemma crt_push_fin (M : ArithModel) {x h m r h' m' r' : Float64Val}
    (out : push_triple M x h m r = (h', m', r')) (fin : r'.IsFin) :
    x.IsFin ∧ h.IsFin ∧ m.IsFin ∧ r.IsFin := by
  unfold push_triple at out
  generalize h1 : sum_exact M h x = p1 at out
  obtain ⟨s1, e1⟩ := p1
  generalize h2 : sum_exact M m e1 = p2 at out
  simp only [h2] at out
  obtain ⟨s2, e2⟩ := p2
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl, rfl⟩ := out
  have c1 := sum_exact.contract M h1
  have c2 := sum_exact.contract M h2
  have a := add_rn_isFin_args M fin
  obtain ⟨fs2, -, -⟩ := c2.2.2.1 a.2
  obtain ⟨fm, fe1, -⟩ := c2.2.1 fs2
  obtain ⟨fs1, -, -⟩ := c1.2.2.1 fe1
  obtain ⟨fh, fx, -⟩ := c1.2.1 fs1
  exact ⟨fx, fh, fm, a.1⟩

/-- A finite first word at the end shows that the three numbers before the last sums were finite. -/
private lemma crt_sums_fin (M : ArithModel) {h m r out_hi out_lo out_3 : Float64Val}
    (out : crt_sums M h m r = (out_hi, out_lo, out_3)) (fin : out_hi.IsFin) : h.IsFin ∧ m.IsFin ∧ r.IsFin := by
  unfold crt_sums at out
  generalize h1 : sum_exact M m r = p1 at out
  obtain ⟨s1, t1⟩ := p1
  simp only at out
  generalize h2 : sum_exact M h s1 = p2 at out
  obtain ⟨s2, t2⟩ := p2
  simp only at out
  generalize h3 : sum_exact M t2 t1 = p3 at out
  obtain ⟨s3, e3⟩ := p3
  simp only at out
  generalize h4 : sum_exact M s2 s3 = p4 at out
  obtain ⟨s4, e4⟩ := p4
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl, rfl⟩ := out
  have c1 := sum_exact.contract M h1
  have c2 := sum_exact.contract M h2
  have c3 := sum_exact.contract M h3
  have c4 := sum_exact.contract M h4
  obtain ⟨-, f3, -⟩ := c4.2.1 fin
  obtain ⟨ft2, ft1, -⟩ := c3.2.1 f3
  obtain ⟨g2, -, -⟩ := c2.2.2.1 ft2
  obtain ⟨fh, -, -⟩ := c2.2.1 g2
  obtain ⟨g1, -, -⟩ := c1.2.2.1 ft1
  obtain ⟨fm, fr, -⟩ := c1.2.1 g1
  exact ⟨fh, fm, fr⟩

/-- The last sums of small finite numbers give a finite first word. -/
private lemma crt_sums_small (M : ArithModel) {h m r out_hi out_lo out_3 : Float64Val} {K : ℝ}
    (out : crt_sums M h m r = (out_hi, out_lo, out_3))
    (fh : h.IsFin ∧ |h.val| ≤ K) (fm : m.IsFin ∧ |m.val| ≤ K) (fr : r.IsFin ∧ |r.val| ≤ K)
    (K_le : K ≤ 2 ^ (1010 : ℤ)) : out_hi.IsFin := by
  unfold crt_sums at out
  generalize h1 : sum_exact M m r = p1 at out
  obtain ⟨s1, t1⟩ := p1
  simp only at out
  generalize h2 : sum_exact M h s1 = p2 at out
  obtain ⟨s2, t2⟩ := p2
  simp only at out
  generalize h3 : sum_exact M t2 t1 = p3 at out
  obtain ⟨s3, e3⟩ := p3
  simp only at out
  generalize h4 : sum_exact M s2 s3 = p4 at out
  obtain ⟨s4, e4⟩ := p4
  simp only [Prod.mk.injEq] at out
  obtain ⟨rfl, rfl, rfl⟩ := out
  have K0 : 0 ≤ K := (abs_nonneg _).trans fh.2
  have top : 32 * K ≤ 2 ^ (1020 : ℤ) := by
    refine (mul_le_mul_of_nonneg_left K_le (by norm_num)).trans ?_
    rw [show (1020 : ℤ) = 10 + 1010 by norm_num, zpow_add₀ (two_ne_zero)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨f1, g1, a1, b1⟩ := crt_sum_small M (K := 2 * K) h1 fm.1 fr.1 (by linarith [fm.2, fr.2]) (le_trans (by linarith : 2 * K ≤ 32 * K) top)
  obtain ⟨f2, g2, a2, b2⟩ := crt_sum_small M (K := 5 * K) h2 fh.1 f1 (by linarith [fh.2]) (le_trans (by linarith : 5 * K ≤ 32 * K) top)
  obtain ⟨f3, -, a3, -⟩ := crt_sum_small M (K := 7 * K) h3 g2 g1 (by linarith) (le_trans (by linarith : 7 * K ≤ 32 * K) top)
  exact (crt_sum_small M (K := 24 * K) h4 f2 f3 (by linarith) (le_trans (by linarith : 24 * K ≤ 32 * K) top)).1

/-- A whole number of at most `2^53` times a power of two is a 64-bit number. -/
private lemma crt_dyadic {b e : ℤ} (small : |b| ≤ 2 ^ 53) (low : 0 ≤ e) : IsFloat64Unbounded ((b : ℝ) * 2 ^ e) := by
  by_cases h : |b| ≤ 2 ^ 53 - 1
  · exact isFloat64Unbounded_dyadic h (by omega)
  · have eq : |b| = 2 ^ 53 := by omega
    have pow : IsFloat64Unbounded ((2 : ℝ) ^ (53 + e)) := isFloat64Unbounded_zpow (by omega)
    rw [zpow_add₀ (two_ne_zero)] at pow
    rcases (abs_eq (by positivity)).1 eq with h' | h'
    · have hb : (b : ℝ) = (2 : ℝ) ^ (53 : ℤ) := by rw [h']; norm_num
      rw [hb]
      exact pow
    · have hb : (b : ℝ) = -(2 : ℝ) ^ (53 : ℤ) := by rw [h']; norm_num
      rw [hb, neg_mul]
      exact isFloat64Unbounded_neg pow

/-- A double that is a whole number stays a double under a scaling by `2^g` with `g ≥ -1022`. -/
private lemma crt_int_scaled {x : Float64Val} {n g : ℤ} (fin : x.IsFin) (x_int : x.val = n) (g_low : -1022 ≤ g) :
    IsFloat64Unbounded (x.val * 2 ^ g) := by
  obtain ⟨mx, e, hm, e0, he⟩ : ∃ mx e : ℤ, |mx| ≤ 2 ^ 53 - 1 ∧ 0 ≤ e ∧ x.val = (mx : ℝ) * 2 ^ e := by
    obtain ⟨mx, e, hm, -, he⟩ := isFloat64Unbounded_val fin
    by_cases e0 : 0 ≤ e
    · exact ⟨mx, e, hm, e0, he⟩
    · refine ⟨n, 0, ?_, le_rfl, by rw [x_int, zpow_zero, mul_one]⟩
      have h : (n : ℝ) * 2 ^ (-e).toNat = mx := by
        rw [← x_int, he, ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add₀ (two_ne_zero),
          add_neg_cancel, zpow_zero, mul_one]
      have h' : n * 2 ^ (-e).toNat = mx := by exact_mod_cast h
      refine le_trans ?_ hm
      rw [← h', abs_mul, abs_pow, abs_two]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))
  exact ⟨mx, e + g, hm, by omega, by rw [he, mul_assoc, ← zpow_add₀ (two_ne_zero)]⟩

/-- The two scalings of a whole number whose products are far below the overflow limit. -/
private lemma crt_scale_small (M : ArithModel) {x sc1 sc2 : Float64Val} {g1 g2 n : ℤ} (fin : x.IsFin)
    (x_int : x.val = n) (s1 : sc1.IsFin ∧ |sc1.val| = (2 : ℝ) ^ g1) (s2 : sc2.IsFin ∧ sc2.val = (2 : ℝ) ^ g2)
    (g_low : -1022 ≤ g1) (g_sum : -1022 ≤ g1 + g2) (b1 : |x.val * sc1.val| ≤ 2 ^ (901 : ℤ))
    (b2 : |x.val * sc1.val * sc2.val| ≤ 2 ^ (901 : ℤ)) :
    (crt_scale M x sc1 sc2).IsFin ∧ (crt_scale M x sc1 sc2).val = x.val * sc1.val * sc2.val := by
  have top : (2 : ℝ) ^ (901 : ℤ) ≤ 2 ^ (1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have a : IsFloat64Unbounded (x.val * sc1.val) := by
    rcases (abs_eq (by positivity)).1 s1.2 with h | h <;> rw [h]
    · exact crt_int_scaled fin x_int g_low
    · rw [mul_neg]; exact isFloat64Unbounded_neg (crt_int_scaled fin x_int g_low)
  have b : IsFloat64Unbounded (x.val * sc1.val * sc2.val) := by
    rw [s2.2]
    rcases (abs_eq (by positivity)).1 s1.2 with h | h <;> rw [h]
    · rw [mul_assoc, ← zpow_add₀ (two_ne_zero)]; exact crt_int_scaled fin x_int g_sum
    · rw [mul_neg, neg_mul, mul_assoc, ← zpow_add₀ (two_ne_zero)]
      exact isFloat64Unbounded_neg (crt_int_scaled fin x_int g_sum)
  have f1 : (M.mul_rn x sc1).IsFin := by
    rw [mul_rn_finite M fin s1.1, roundRNVal_isFin_iff]
    exact crt_rn_le M (b1.trans top)
  have v1 : (M.mul_rn x sc1).val = x.val * sc1.val := by rw [mul_rn_val M f1, rn_of_unbounded M a]
  have f2 : (M.mul_rn (M.mul_rn x sc1) sc2).IsFin := by
    rw [mul_rn_finite M f1 s2.1, roundRNVal_isFin_iff, v1]
    exact crt_rn_le M (b2.trans top)
  unfold crt_scale
  exact ⟨f2, by rw [mul_rn_val M f2, v1, rn_of_unbounded M b]⟩

/-- `TripleInv` holds with every larger bound of the partial sums. -/
private lemma crt_inv_mono {k : ℕ} {A A' X h m r : ℝ} (inv : TripleInv k A X h m r) (le : A ≤ A') :
    TripleInv k A' X h m r := by
  have u0 := u_nonneg
  exact ⟨inv.1.trans (mul_le_mul_of_nonneg_left le (by positivity)),
    inv.2.1.trans (mul_le_mul_of_nonneg_left le (by positivity)),
    inv.2.2.trans (mul_le_mul_of_nonneg_left le (by positivity))⟩

/-- `TripleInv` after a scaling of all numbers. -/
private lemma crt_inv_scale {k : ℕ} {A X h m r : ℝ} (inv : TripleInv k A X h m r) (c : ℝ) :
    TripleInv k (|c| * A) (X * c) (h * c) (m * c) (r * c) := by
  obtain ⟨i1, i2, i3⟩ := inv
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_mul, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left i1 (abs_nonneg c)).trans (le_of_eq (by ring))
  · rw [← add_mul, ← sub_mul, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left i2 (abs_nonneg c)).trans (le_of_eq (by ring))
  · rw [← add_mul, ← add_mul, ← sub_mul, abs_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left i3 (abs_nonneg c)).trans (le_of_eq (by ring))

/-- Page, `crt_finish`, Why, steps 6 and 7: after at most eight numbers, the sizes of the triple. -/
private lemma crt_inv_bounds {k : ℕ} {A X h m r : ℝ} (inv : TripleInv k A X h m r) (le : k ≤ 8) (A0 : 0 ≤ A) :
    |h - X| ≤ 9 * u * A ∧ |m| ≤ 801 / 100 * u * A ∧ |r| ≤ 37 * u ^ 2 * A ∧ |h + m + r - X| ≤ 121 * u ^ 3 * A := by
  obtain ⟨i1, i2, i3⟩ := inv
  have u0 := u_nonneg
  have c1 : (k : ℝ) * (1 + k * 2 ^ (-48 : ℤ)) * u ≤ 8 * (1 + 8 * 2 ^ (-48 : ℤ)) * u := by
    unfold u; interval_cases k <;> norm_num
  have c2 : (k : ℝ) * (k + 1) / 2 * (1 + k * 2 ^ (-47 : ℤ)) * u ^ 2 ≤ 36 * (1 + 8 * 2 ^ (-47 : ℤ)) * u ^ 2 := by
    unfold u; interval_cases k <;> norm_num
  have c3 : (k : ℝ) * (k + 1) * (k + 2) / 6 * (1 + k * 2 ^ (-45 : ℤ)) * u ^ 3 ≤
      120 * (1 + 8 * 2 ^ (-45 : ℤ)) * u ^ 3 := by
    unfold u; interval_cases k <;> norm_num
  replace i1 := i1.trans (mul_le_mul_of_nonneg_right c1 A0)
  replace i2 := i2.trans (mul_le_mul_of_nonneg_right c2 A0)
  replace i3 := i3.trans (mul_le_mul_of_nonneg_right c3 A0)
  have k1 : 8 * (1 + 8 * 2 ^ (-48 : ℤ)) * u ≤ 9 * u := by unfold u; norm_num
  have km : 36 * (1 + 8 * 2 ^ (-47 : ℤ)) * u ^ 2 + 8 * (1 + 8 * 2 ^ (-48 : ℤ)) * u ≤ 801 / 100 * u := by
    unfold u; norm_num
  have kr : 120 * (1 + 8 * 2 ^ (-45 : ℤ)) * u ^ 3 + 36 * (1 + 8 * 2 ^ (-47 : ℤ)) * u ^ 2 ≤ 37 * u ^ 2 := by
    unfold u; norm_num
  have k3 : 120 * (1 + 8 * 2 ^ (-45 : ℤ)) * u ^ 3 ≤ 121 * u ^ 3 := by unfold u; norm_num
  refine ⟨i1.trans (mul_le_mul_of_nonneg_right k1 A0), ?_, ?_, i3.trans (mul_le_mul_of_nonneg_right k3 A0)⟩
  · have t : |m| ≤ |h + m - X| + |h - X| := by
      have s := abs_sub (h + m - X) (h - X)
      rwa [show h + m - X - (h - X) = m by ring] at s
    refine t.trans ((add_le_add i2 i1).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right km A0
  · have t : |r| ≤ |h + m + r - X| + |h + m - X| := by
      have s := abs_sub (h + m + r - X) (h + m - X)
      rwa [show h + m + r - X - (h + m - X) = r by ring] at s
    refine t.trans ((add_le_add i3 i2).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right kr A0

/-- Page, `crt_finish`, Why, steps 2 and 3: the leading sum of the digits `b` of a whole number is a triple of finite
whole numbers that satisfies `TripleInv` after `L - 1` additions. -/
private lemma crt_leading_spec (M : ArithModel) {L : ℕ} {d : ℕ → Float64Val} {b : ℕ → ℤ} (L_low : 2 ≤ L)
    (L_high : L ≤ 7) (val : ∀ l < L, (d l).IsFin ∧ (d l).val = b l) (low : ∀ l, l + 1 < L → |b l| ≤ 2 ^ 37)
    (top : |b (L - 1)| ≤ 2 ^ 53) {h m r : Float64Val} (out : crt_leading M L d = (h, m, r)) :
    (h.IsFin ∧ m.IsFin ∧ r.IsFin) ∧ (∃ x y z : ℤ, h.val = x ∧ m.val = y ∧ r.val = z) ∧
    TripleInv (L - 1) (201 / 100 * |((∑ l ∈ Finset.range L, b l * 2 ^ (38 * l) : ℤ) : ℝ)|)
      ((∑ l ∈ Finset.range L, b l * 2 ^ (38 * l) : ℤ) : ℝ) h.val m.val r.val := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∑ l ∈ Finset.range L, b l * 2 ^ (38 * l) = N := ⟨_, rfl⟩
  rw [hN]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, 201 / 100 * |(N : ℝ)| = A := ⟨_, rfl⟩
  rw [hA]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ n, S n = ∑ l ∈ Finset.Ico n L, b l * 2 ^ (38 * l) := ⟨_, fun _ => rfl⟩
  have part : ∀ n < L, |(S n : ℝ)| ≤ A := by
    intro n hn
    have p := crt_partial_sums low hn
    rw [← hS, hN] at p
    have p' : 100 * |(S n : ℝ)| ≤ 201 * |(N : ℝ)| := by exact_mod_cast p
    rw [← hA]; linarith
  have term : ∀ l < L, (M.mul_rn (d l) (pow2i (38 * l))).IsFin ∧
      (M.mul_rn (d l) (pow2i (38 * l))).val = ((b l * 2 ^ (38 * l) : ℤ) : ℝ) ∧
      |(M.mul_rn (d l) (pow2i (38 * l))).val| ≤ 2 ^ (281 : ℤ) := by
    intro l hl
    have b53 : |b l| ≤ 2 ^ 53 := by
      by_cases h : l + 1 < L
      · exact (low l h).trans (by norm_num)
      · rw [show l = L - 1 by omega]; exact top
    -- `pow2i` of a variable exponent is given a name: a linter cannot unfold it
    obtain ⟨p, hp, pf, pv⟩ : ∃ p : Float64Val, pow2i (38 * (l : ℤ)) = p ∧ p.IsFin ∧ p.val = 2 ^ (38 * (l : ℤ)) :=
      ⟨_, rfl, pow2i_val (by omega) (by omega)⟩
    rw [hp]
    have dy : IsFloat64Unbounded ((b l : ℝ) * 2 ^ (38 * (l : ℤ))) := crt_dyadic b53 (by omega)
    have size : |(b l : ℝ) * 2 ^ (38 * (l : ℤ))| ≤ 2 ^ (281 : ℤ) := by
      have h : |(b l : ℝ)| ≤ 2 ^ (53 : ℤ) := by exact_mod_cast b53
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (38 * (l : ℤ)) by positivity),
        show (281 : ℤ) = 53 + 228 by norm_num, zpow_add₀ (two_ne_zero)]
      exact mul_le_mul h (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
    have fin : (M.mul_rn (d l) p).IsFin := by
      rewrite [mul_rn_finite M (val l hl).1 pf, roundRNVal_isFin_iff, (val l hl).2, pv]
      have hpow : (2 : ℝ) ^ (281 : ℤ) ≤ 2 ^ (1021 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (281 : ℤ) ≤ 1021)
      exact crt_rn_le M (le_trans size hpow)
    have v : (M.mul_rn (d l) p).val = (b l : ℝ) * 2 ^ (38 * (l : ℤ)) := by
      rw [mul_rn_val M fin, (val l hl).2, pv, rn_of_unbounded M dy]
    refine ⟨fin, ?_, by rw [v]; exact size⟩
    rw [v, show (38 * (l : ℤ)) = ((38 * l : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    push_cast; ring
  have main : ∀ n, n + 1 ≤ L → ∀ s : Float64Val × Float64Val × Float64Val,
      (s.1.IsFin ∧ |s.1.val| ≤ 2 ^ (281 : ℤ) * 8 ^ (L - 1 - n)) →
      (s.2.1.IsFin ∧ |s.2.1.val| ≤ 2 ^ (281 : ℤ) * 8 ^ (L - 1 - n)) →
      (s.2.2.IsFin ∧ |s.2.2.val| ≤ 2 ^ (281 : ℤ) * 8 ^ (L - 1 - n)) →
      (∃ x y z : ℤ, s.1.val = x ∧ s.2.1.val = y ∧ s.2.2.val = z) →
      TripleInv (L - 1 - n) A (S n) s.1.val s.2.1.val s.2.2.val →
      let t := (List.range n).reverse.foldl
        (fun s l => push_triple M (M.mul_rn (d l) (pow2i (38 * l))) s.1 s.2.1 s.2.2) s
      (t.1.IsFin ∧ t.2.1.IsFin ∧ t.2.2.IsFin) ∧ (∃ x y z : ℤ, t.1.val = x ∧ t.2.1.val = y ∧ t.2.2.val = z) ∧
        TripleInv (L - 1) A N t.1.val t.2.1.val t.2.2.val := by
    intro n
    induction n with
    | zero =>
      intro _ s f1 f2 f3 ints inv
      have e : S 0 = N := by rw [hS, ← hN, Finset.range_eq_Ico]
      rw [e] at inv
      exact ⟨⟨f1.1, f2.1, f3.1⟩, ints, inv⟩
    | succ n ih =>
      intro hn s f1 f2 f3 ints inv
      have hnL : n < L := by omega
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldl_cons]
      generalize out' : push_triple M (M.mul_rn (d n) (pow2i (38 * n))) s.1 s.2.1 s.2.2 = s'
      obtain ⟨h', m', r'⟩ := s'
      obtain ⟨xf, xv, xs⟩ := term n hnL
      have count : L - 1 - n = L - 1 - (n + 1) + 1 := by omega
      have grow : (1 : ℝ) ≤ 8 ^ (L - 1 - (n + 1)) := one_le_pow₀ (by norm_num)
      have size : (2 : ℝ) ^ (281 : ℤ) * 8 ^ (L - 1 - (n + 1)) ≤ 2 ^ (1016 : ℤ) := by
        have h : (8 : ℝ) ^ (L - 1 - (n + 1)) ≤ 8 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
        refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
        rw [show (8 : ℝ) ^ 6 = 2 ^ (18 : ℤ) by norm_num, ← zpow_add₀ (two_ne_zero)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have small := crt_push_small M (K := 2 ^ (281 : ℤ) * 8 ^ (L - 1 - (n + 1))) out'
        ⟨xf, xs.trans (le_mul_of_one_le_right (by positivity) grow)⟩ f1 f2 f3 size
      have next : 2 ^ (281 : ℤ) * (8 : ℝ) ^ (L - 1 - n) = 8 * (2 ^ (281 : ℤ) * 8 ^ (L - 1 - (n + 1))) := by
        rw [count, pow_succ]; ring
      have sum : (S (n + 1) : ℝ) + (M.mul_rn (d n) (pow2i (38 * n))).val = (S n : ℝ) := by
        have e : S n = b n * 2 ^ (38 * n) + S (n + 1) := by
          rw [hS, hS]; exact Finset.sum_eq_sum_Ico_succ_bot hnL _
        rw [xv, e]; push_cast; ring
      have step := push_triple_step M (k := L - 1 - (n + 1)) (A := A) (X := S (n + 1)) (by omega) inv
        (by rw [sum]; exact part n hnL) out' small.2.2.1
      have ints' : ∃ x y z : ℤ, h'.val = x ∧ m'.val = y ∧ r'.val = z := by
        obtain ⟨x, y, z, e1, e2, e3⟩ := ints
        exact push_triple_int M ⟨_, x, y, z, xv, e1, e2, e3⟩ out' small.2.2.1
      refine ih (by omega) (h', m', r') ?_ ?_ ?_ ints' ?_
      · rw [next]; exact small.1
      · rw [next]; exact small.2.1
      · rw [next]; exact small.2.2
      · rw [count, ← sum]; exact step.2
  obtain ⟨tf, tv, ts⟩ := term (L - 1) (by omega)
  have start : S (L - 1) = b (L - 1) * 2 ^ (38 * (L - 1)) := by
    have e : S (L - 1) = b (L - 1) * 2 ^ (38 * (L - 1)) + S (L - 1 + 1) := by
      rw [hS, hS]; exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have z : S (L - 1 + 1) = 0 := by
      rw [hS, show L - 1 + 1 = L by omega, Finset.Ico_self, Finset.sum_empty]
    rw [e, z, add_zero]
  have hzero : float64Zero.IsFin ∧ |float64Zero.val| ≤ 2 ^ (281 : ℤ) * 8 ^ (L - 1 - (L - 1)) := by
    refine ⟨trivial, ?_⟩
    show |(0 : ℝ)| ≤ _
    rw [abs_zero]; positivity
  have res := main (L - 1) (by omega)
    (M.mul_rn (d (L - 1)) (pow2i (38 * ((L - 1 : ℕ) : ℤ))), float64Zero, float64Zero)
    ⟨tf, by simpa using ts⟩ hzero hzero ⟨_, 0, 0, tv, by simp [float64Zero, Float64Val.val], by simp [float64Zero, Float64Val.val]⟩
    (by
      have v : (M.mul_rn (d (L - 1)) (pow2i (38 * ((L - 1 : ℕ) : ℤ)))).val = (S (L - 1) : ℝ) := by
        rw [tv, start]
      have z : float64Zero.val = 0 := rfl
      simp only [Nat.sub_self]
      refine ⟨?_, ?_, ?_⟩ <;> simp [v, z])
  unfold crt_leading at out
  rw [out] at res
  exact res

/-- Page, `crt_finish`, Why, steps 5 to 7: the addends are pushed and the four last sums are taken. `Z` is the exact
scaled number that the triple `(h, m, r)` represents. -/
private lemma crt_tail_spec (M : ArithModel) {k : ℕ} {Z : ℝ} {h m r c_hi c_lo out_hi out_lo out_3 : Float64Val}
    (few : k ≤ 6) (inv : TripleInv k (201 / 100 * |Z|) Z h.val m.val r.val)
    (out : crt_tail M h m r c_hi c_lo = (out_hi, out_lo, out_3)) (fin : out_hi.IsFin) :
    let A : ℝ := 201 / 100 * |Z| + |c_hi.val| + |c_lo.val|
    (c_hi.IsFin ∧ c_lo.IsFin ∧ out_lo.IsFin ∧ out_3.IsFin) ∧
    |out_hi.val + out_lo.val + out_3.val - (Z + c_hi.val + c_lo.val)| ≤ 121 * u ^ 3 * A ∧
    |out_hi.val + out_lo.val - (Z + c_hi.val + c_lo.val)| ≤ 6 / 5 * u ^ 2 * |out_hi.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
    |out_lo.val| ≤ u * |out_hi.val| ∧ out_hi.val = M.rn (out_hi.val + out_lo.val) := by
  intro A
  unfold crt_tail at out
  generalize p1 : push_triple M c_hi h m r = s at out
  obtain ⟨h1, m1, r1⟩ := s
  simp only at out
  generalize p2 : push_triple M c_lo h1 m1 r1 = s at out
  obtain ⟨h2, m2, r2⟩ := s
  simp only at out
  have f2 := crt_sums_fin M out fin
  have g2 := crt_push_fin M p2 f2.2.2
  have g1 := crt_push_fin M p1 g2.2.2.2
  have A0 : 0 ≤ A := by positivity
  have Z_le : |Z| ≤ 201 / 100 * |Z| := by linarith [abs_nonneg Z]
  have inv0 := crt_inv_mono inv (show 201 / 100 * |Z| ≤ A by
    have := abs_nonneg c_hi.val
    have := abs_nonneg c_lo.val
    show _ ≤ 201 / 100 * |Z| + |c_hi.val| + |c_lo.val|
    linarith)
  have b1 : |Z + c_hi.val| ≤ A := by
    refine (abs_add_le _ _).trans ?_
    have := abs_nonneg c_lo.val
    show _ ≤ 201 / 100 * |Z| + |c_hi.val| + |c_lo.val|
    linarith
  have b2 : |Z + c_hi.val + c_lo.val| ≤ A := by
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le Z c_hi.val
    show _ ≤ 201 / 100 * |Z| + |c_hi.val| + |c_lo.val|
    linarith
  have st1 := push_triple_step M (by omega) inv0 b1 p1 g2.2.2.2
  have st2 := push_triple_step M (by omega) st1.2 b2 p2 f2.2.2
  obtain ⟨-, m_le, r_le, all⟩ := crt_inv_bounds st2.2 (by omega) A0
  have mr : |m2.val| ≤ 801 / 100 * u * A := by
    have t := st2.2
    exact m_le
  obtain ⟨⟨-, -, -, flo, f3⟩, sum, lo, rnd, three⟩ := crt_sums_exact M mr r_le out fin
  have first : |out_hi.val + out_lo.val + out_3.val - (Z + c_hi.val + c_lo.val)| ≤ 121 * u ^ 3 * A := by
    rw [sum]; exact all
  refine ⟨⟨g1.1, g2.1, flo, f3⟩, first, ?_, lo, rnd⟩
  clear_value A
  have t : |out_hi.val + out_lo.val - (Z + c_hi.val + c_lo.val)| ≤
      |out_hi.val + out_lo.val + out_3.val - (Z + c_hi.val + c_lo.val)| + |out_3.val| := by
    have s := abs_sub (out_hi.val + out_lo.val + out_3.val - (Z + c_hi.val + c_lo.val)) out_3.val
    rwa [show out_hi.val + out_lo.val + out_3.val - (Z + c_hi.val + c_lo.val) - out_3.val =
      out_hi.val + out_lo.val - (Z + c_hi.val + c_lo.val) by ring] at s
  have k : 194 * u ^ 3 ≤ (2 : ℝ) ^ (-151 : ℤ) := by unfold u; norm_num
  have kA := mul_le_mul_of_nonneg_right k A0
  refine t.trans ((add_le_add first three).trans ?_)
  linear_combination kA

/-- Page, `crt_finish`, Concludes: conclusions 1 to 3, no overflow, and "one wrong modulus is always noticed". The
digits are `aZ`, `N` is the integer, `Z = N sc1 sc2`, `A = 2.01 |Z| + |c_hi| + |c_lo|`. `P < 2^(38 L)` says that `L`
digits hold `P`. -/
theorem crt_finish.contract (M : ArithModel) {L P B : ℕ} {a : ℕ → Float64Val} {basis : ModPlan}
    {bound sc1 sc2 c_hi c_lo : Float64Val} {N g1 g2 : ℤ} {aZ : ℕ → ℕ} {out : CrtOut}
    (L_low : 2 ≤ L) (L_high : L ≤ 7)
    (digits : ∀ l < L, (a l).IsFin ∧ (a l).val = aZ l ∧ aZ l ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1))
    (size_N : |N| ≤ 2 ^ B) (size_P : (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ P) (holds : P < 2 ^ (38 * L))
    (prod : ∀ l < L, basis.prod_digits l = exactly (digit38 P l))
    (quot : (basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
      (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val))
    (bound_le : bound ≠ .posInf ∧ (bound.IsFin → bound.val ≤ 2 ^ B * (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (s1 : sc1.IsFin ∧ |sc1.val| = (2 : ℝ) ^ g1) (s2 : sc2.IsFin ∧ sc2.val = (2 : ℝ) ^ g2)
    (g_low : -1022 ≤ g1) (g_sum : -1022 ≤ g1 + g2)
    (result : crt_finish M L a basis bound sc1 sc2 c_hi c_lo = out) :
    let T : ℤ := ∑ l ∈ Finset.range L, (aZ l : ℤ) * 2 ^ (38 * l)
    let Z : ℝ := N * sc1.val * sc2.val
    let A : ℝ := 201 / 100 * |Z| + |c_hi.val| + |c_lo.val|
    (T ≡ N [ZMOD P] → ¬out.fail → out.out_hi.IsFin →
      (c_hi.IsFin ∧ c_lo.IsFin ∧ out.out_lo.IsFin ∧ out.out_3.IsFin) ∧
      |out.out_hi.val + out.out_lo.val + out.out_3.val - (Z + c_hi.val + c_lo.val)| ≤ 121 * u ^ 3 * A ∧
      |out.out_hi.val + out.out_lo.val - (Z + c_hi.val + c_lo.val)| ≤
        6 / 5 * u ^ 2 * |out.out_hi.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
      |out.out_lo.val| ≤ u * |out.out_hi.val| ∧ out.out_hi.val = M.rn (out.out_hi.val + out.out_lo.val)) ∧
    (T ≡ N [ZMOD P] → ¬out.fail → c_hi.IsFin → c_lo.IsFin → |c_hi.val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
      |c_lo.val| ≤ (2 : ℝ) ^ (1000 : ℤ) → |(N : ℝ) * sc1.val| ≤ (2 : ℝ) ^ (900 : ℤ) → |Z| ≤ (2 : ℝ) ^ (900 : ℤ) →
      out.out_hi.IsFin) ∧
    (∀ p0 : ℕ, 0 < p0 → p0 ≤ 256 → p0 ∣ P → T ≡ N [ZMOD (P / p0 : ℕ)] → ¬T ≡ N [ZMOD P] → out.fail) := by
  intro T Z A
  rw [crt_finish_def] at result
  simp only at result
  generalize lead : crt_leading M L (crt_digits M L a basis) = s at result
  obtain ⟨h, m, r⟩ := s
  simp only at result
  generalize tail : crt_tail M (crt_scale M h sc1 sc2) (crt_scale M m sc1 sc2) (crt_scale M r sc1 sc2) c_hi c_lo = o
    at result
  obtain ⟨o1, o2, o3⟩ := o
  subst result
  have P0 : (0 : ℤ) < P := by
    have h0 : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) size_P
    have : 0 < P := by exact_mod_cast h0
    exact_mod_cast this
  -- an unmarked result: the digits, the leading sum, and how near the new whole number is to `N`
  have core : ¬(¬Float64Val.lt (crt_q M L a basis).abs (pow2i 15) ∨ ¬Float64Val.le h.abs bound) →
      ∃ (q : ℕ) (W : ℤ), W = T - q * P ∧ 256 * |W - N| < P ∧ (h.IsFin ∧ m.IsFin ∧ r.IsFin) ∧
        (∃ x y z : ℤ, h.val = x ∧ m.val = y ∧ r.val = z) ∧
        TripleInv (L - 1) (201 / 100 * |(W : ℝ)|) (W : ℝ) h.val m.val r.val := by
    intro nf
    rw [not_or, not_not, not_not] at nf
    obtain ⟨q, b, -, val, low, top, sum⟩ := crt_digits_exact M L_low L_high digits holds prod quot nf.1
    obtain ⟨fins, ints, inv⟩ := crt_leading_spec M L_low L_high val low top lead
    set W : ℤ := ∑ l ∈ Finset.range L, b l * 2 ^ (38 * l) with hW
    refine ⟨q, W, sum, ?_, fins, ints, inv⟩
    have hb : bound.IsFin ∧ |h.val| ≤ bound.val := by
      have le := nf.2
      have hf := fins.1
      cases h with
      | finite v hv =>
        cases bound with
        | finite w hw => exact ⟨trivial, le⟩
        | posInf => exact absurd rfl bound_le.1
        | negInf => exact le.elim
        | nan => exact le.elim
      | posInf => exact hf.elim
      | negInf => exact hf.elim
      | nan => exact hf.elim
    have hB : |h.val| ≤ 2 ^ B * (1 + (2 : ℝ) ^ (-40 : ℤ)) := hb.2.trans (bound_le.2 hb.1)
    have near := (crt_inv_bounds inv (by omega) (by positivity)).1
    have W_le : |(W : ℝ)| ≤ 2 ^ B * (1 + (2 : ℝ) ^ (-39 : ℤ)) := by
      have t := abs_sub_abs_le_abs_sub (W : ℝ) h.val
      rw [abs_sub_comm (W : ℝ)] at t
      have k : 9 * u * (201 / 100) ≤ 20 * u := by have := u_nonneg; linarith
      have k' := mul_le_mul_of_nonneg_right k (abs_nonneg (W : ℝ))
      have one : (1 - 20 * u) * |(W : ℝ)| ≤ 2 ^ B * (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
        have e : 9 * u * (201 / 100 * |(W : ℝ)|) = 9 * u * (201 / 100) * |(W : ℝ)| := by ring
        rw [e] at near
        linarith
      have pos : (0 : ℝ) < 1 - 20 * u := by unfold u; norm_num
      have two : (1 + (2 : ℝ) ^ (-40 : ℤ)) ≤ (1 - 20 * u) * (1 + (2 : ℝ) ^ (-39 : ℤ)) := by unfold u; norm_num
      refine le_of_mul_le_mul_left (one.trans ?_) pos
      refine (mul_le_mul_of_nonneg_left two (by positivity)).trans (le_of_eq (by ring))
    have N_le : |(N : ℝ)| ≤ 2 ^ B := by exact_mod_cast size_N
    have d : |((W - N : ℤ) : ℝ)| ≤ 2 ^ B * (2 + (2 : ℝ) ^ (-39 : ℤ)) := by
      push_cast
      refine (abs_sub _ _).trans ((add_le_add W_le N_le).trans (le_of_eq (by ring)))
    have big : (256 : ℝ) * |((W - N : ℤ) : ℝ)| < P := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left d (by norm_num)) (lt_of_lt_of_le ?_ size_P)
      have k : (256 : ℝ) * (2 + (2 : ℝ) ^ (-39 : ℤ)) < 2 ^ 9 * (1 + (2 : ℝ) ^ (-20 : ℤ)) := by norm_num
      have := mul_lt_mul_of_pos_left k (show (0 : ℝ) < 2 ^ B by positivity)
      rw [pow_add]
      linarith
    exact_mod_cast big
  -- a right remainder modulo `P` gives `N` itself
  have exact_N : T ≡ N [ZMOD P] → ∀ (q : ℕ) (W : ℤ), W = T - q * P → 256 * |W - N| < P → W = N := by
    intro cong q W e small
    have dvd : (P : ℤ) ∣ W - N := by
      have d := Int.modEq_iff_dvd.1 cong
      have e' : W - N = -(N - T) - q * P := by rw [e]; ring
      rw [e']
      exact dvd_sub (dvd_neg.2 d) (dvd_mul_left _ _)
    have lt : |W - N| < P := by
      have := abs_nonneg (W - N)
      omega
    have := Int.eq_zero_of_abs_lt_dvd dvd lt
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro cong nf fin
    obtain ⟨q, W, e, small, fins, ⟨x, y, z, hx, hy, hz⟩, inv⟩ := core nf
    have WN := exact_N cong q W e small
    subst WN
    have fin' : o1.IsFin := fin
    -- the scaled triple is finite, so the two scalings were exact
    have scaled : (crt_scale M h sc1 sc2).IsFin ∧ (crt_scale M m sc1 sc2).IsFin ∧ (crt_scale M r sc1 sc2).IsFin := by
      have t := tail
      unfold crt_tail at t
      generalize p1 : push_triple M c_hi (crt_scale M h sc1 sc2) (crt_scale M m sc1 sc2) (crt_scale M r sc1 sc2) = s
        at t
      obtain ⟨u1, v1, w1⟩ := s
      simp only at t
      generalize p2 : push_triple M c_lo u1 v1 w1 = s at t
      obtain ⟨u2, v2, w2⟩ := s
      simp only at t
      have f2 := crt_sums_fin M t fin'
      have k2 := crt_push_fin M p2 f2.2.2
      have k1 := crt_push_fin M p1 k2.2.2.2
      exact k1.2
    have eh := (crt_scale_exact M hx s1 s2 g_low g_sum scaled.1).2
    have em := (crt_scale_exact M hy s1 s2 g_low g_sum scaled.2.1).2
    have er := (crt_scale_exact M hz s1 s2 g_low g_sum scaled.2.2).2
    have inv' := crt_inv_scale inv (sc1.val * sc2.val)
    have ez : (W : ℝ) * (sc1.val * sc2.val) = Z := by
      show _ = (W : ℝ) * sc1.val * sc2.val
      ring
    have eA : |sc1.val * sc2.val| * (201 / 100 * |(W : ℝ)|) = 201 / 100 * |Z| := by
      rw [← ez, abs_mul (W : ℝ)]; ring
    rw [ez, eA] at inv'
    simp only [← mul_assoc] at inv'
    rw [← eh, ← em, ← er] at inv'
    exact crt_tail_spec M (by omega) inv' tail fin'
  · intro cong nf fhi flo chi clo Ns Zs
    obtain ⟨q, W, e, small, fins, ⟨x, y, z, hx, hy, hz⟩, inv⟩ := core nf
    have WN := exact_N cong q W e small
    subst WN
    obtain ⟨near, m_le, r_le, -⟩ := crt_inv_bounds inv (by omega) (by positivity)
    have W0 := abs_nonneg (W : ℝ)
    have h_le : |h.val| ≤ 2 * |(W : ℝ)| := by
      have t := abs_sub_abs_le_abs_sub h.val (W : ℝ)
      have k : 9 * u * (201 / 100) ≤ 1 := by unfold u; norm_num
      have k' := mul_le_mul_of_nonneg_right k W0
      have e' : 9 * u * (201 / 100 * |(W : ℝ)|) = 9 * u * (201 / 100) * |(W : ℝ)| := by ring
      rw [e'] at near
      linarith
    have m_le' : |m.val| ≤ 2 * |(W : ℝ)| := by
      have k : 801 / 100 * u * (201 / 100) ≤ 2 := by unfold u; norm_num
      have k' := mul_le_mul_of_nonneg_right k W0
      refine m_le.trans (le_trans (le_of_eq (by ring)) k')
    have r_le' : |r.val| ≤ 2 * |(W : ℝ)| := by
      have k : 37 * u ^ 2 * (201 / 100) ≤ 2 := by unfold u; norm_num
      have k' := mul_le_mul_of_nonneg_right k W0
      refine r_le.trans (le_trans (le_of_eq (by ring)) k')
    have two : (2 : ℝ) * 2 ^ (900 : ℤ) = 2 ^ (901 : ℤ) := by
      rw [show (901 : ℤ) = 1 + 900 by norm_num, zpow_add₀ (two_ne_zero), zpow_one]
    have scale : ∀ (v : Float64Val) (n : ℤ), v.IsFin → v.val = n → |v.val| ≤ 2 * |(W : ℝ)| →
        (crt_scale M v sc1 sc2).IsFin ∧ |(crt_scale M v sc1 sc2).val| ≤ 2 ^ (1000 : ℤ) := by
      intro v n fv ev le
      have p1 : |v.val * sc1.val| ≤ 2 ^ (901 : ℤ) := by
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right le (abs_nonneg _)).trans ?_
        rw [mul_assoc, ← abs_mul, ← two]
        exact mul_le_mul_of_nonneg_left Ns (by norm_num)
      have p2 : |v.val * sc1.val * sc2.val| ≤ 2 ^ (901 : ℤ) := by
        rw [abs_mul, abs_mul]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (abs_nonneg _)) (abs_nonneg _)).trans ?_
        rw [mul_assoc, mul_assoc, ← abs_mul, ← abs_mul, ← mul_assoc (W : ℝ), ← two]
        exact mul_le_mul_of_nonneg_left Zs (by norm_num)
      obtain ⟨f, ev'⟩ := crt_scale_small M fv ev s1 s2 g_low g_sum p1 p2
      exact ⟨f, by rw [ev']; exact p2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩
    have sh := scale h x fins.1 hx h_le
    have sm := scale m y fins.2.1 hy m_le'
    have sr := scale r z fins.2.2 hz r_le'
    show o1.IsFin
    have t := tail
    unfold crt_tail at t
    generalize p1 : push_triple M c_hi (crt_scale M h sc1 sc2) (crt_scale M m sc1 sc2) (crt_scale M r sc1 sc2) = s
      at t
    obtain ⟨u1, v1, w1⟩ := s
    simp only at t
    generalize p2 : push_triple M c_lo u1 v1 w1 = s at t
    obtain ⟨u2, v2, w2⟩ := s
    simp only at t
    have eight : ∀ n : ℤ, (8 : ℝ) * 2 ^ n = 2 ^ (3 + n) := by
      intro n; rw [zpow_add₀ (two_ne_zero)]; norm_num
    have q1 := crt_push_small M (K := 2 ^ (1000 : ℤ)) p1 ⟨fhi, chi⟩ sh sm sr
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [eight] at q1
    have q2 := crt_push_small M (K := 2 ^ (3 + 1000 : ℤ)) p2
      ⟨flo, clo.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))⟩ q1.1 q1.2.1 q1.2.2
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [eight] at q2
    exact crt_sums_small M t q2.1 q2.2.1 q2.2.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  · intro p0 p00 p0le p0P cong wrong
    show ¬Float64Val.lt (crt_q M L a basis).abs (pow2i 15) ∨ ¬Float64Val.le h.abs bound
    by_contra nf
    obtain ⟨q, W, e, small, -⟩ := core nf
    have split : ((P / p0 : ℕ) : ℤ) * p0 = P := by exact_mod_cast Nat.div_mul_cancel p0P
    have dvd : ((P / p0 : ℕ) : ℤ) ∣ W - N := by
      have d := Int.modEq_iff_dvd.1 cong
      have e' : W - N = -(N - T) - q * P := by rw [e]; ring
      rw [e']
      have dP : ((P / p0 : ℕ) : ℤ) ∣ (P : ℤ) := ⟨p0, split.symm⟩
      exact dvd_sub (dvd_neg.2 d) (dP.mul_left _)
    have lt : |W - N| < ((P / p0 : ℕ) : ℤ) := by
      have h256 : (P : ℤ) ≤ ((P / p0 : ℕ) : ℤ) * 256 := by
        rw [← split]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast p0le) (Int.natCast_nonneg _)
      omega
    have zero := Int.eq_zero_of_abs_lt_dvd dvd lt
    apply wrong
    rw [Int.modEq_iff_dvd]
    exact ⟨-q, by linear_combination (-1 : ℤ) * zero + e⟩

/-! ## `row_square_sum` -/

/-- The inner exponent of position `a`: `±p` of entry `a >> shift`, or 0 without exponents. -/
def inner_e (shift : ℕ) (inner_exp : Option (ℕ → ℤ)) (inner_sign : ℤ) (a : ℕ) : ℤ :=
  match inner_exp with
  | none => 0
  | some p => inner_sign * p (a >>> shift)

/-- The positions that the loop visits: `first`, `first + step`, ... below `n_vals`. -/
def row_positions (n_vals first step : ℕ) : List ℕ :=
  (List.range n_vals).filter fun a => first ≤ a ∧ (a - first) % step = 0

/-- Lines 229-233: the size of one position. -/
noncomputable def row_size (M : ArithModel) (hi : ℕ → Float64Val) (lo : Option (ℕ → Float64Val)) (shift : ℕ)
    (inner_exp : Option (ℕ → ℤ)) (inner_sign : ℤ) (a : ℕ) : Float64Val :=
  let size := (hi a).abs
  let size := match lo with
    | none => size
    | some l => M.add_ru size (l a).abs
  match inner_exp with
  | none => size
  | some p => M.mul_ru size (pow2i (inner_sign * p (a >>> shift)))

/-- `row_square_sum`, lines 224-237, of one thread. `hi` and `lo` are the two rows. -/
noncomputable irreducible_def row_square_sum (M : ArithModel) (hi : ℕ → Float64Val) (lo : Option (ℕ → Float64Val))
    (n_vals shift : ℕ) (inner_exp : Option (ℕ → ℤ)) (inner_sign : ℤ) (first step : ℕ) : Float64Val :=
  (row_positions n_vals first step).foldl
    (fun sq a =>
      let size := row_size M hi lo shift inner_exp inner_sign a
      M.fma_ru size size sq)
    float64Zero

/-- The value of the low word of position `a`; 0 without low part. -/
noncomputable def low_val (lo : Option (ℕ → Float64Val)) (a : ℕ) : ℝ :=
  match lo with
  | none => 0
  | some l => (l a).val

/-- The words of position `a` are finite. -/
def finite_at (hi : ℕ → Float64Val) (lo : Option (ℕ → Float64Val)) (a : ℕ) : Prop :=
  (hi a).IsFin ∧ ∀ l, lo = some l → (l a).IsFin

/-- `(|h_a| + |l_a|)² 4^(e_a)`: the square of the weighted size of position `a`. -/
noncomputable def weighted_sq (hi : ℕ → Float64Val) (lo : Option (ℕ → Float64Val)) (shift : ℕ)
    (inner_exp : Option (ℕ → ℤ)) (inner_sign : ℤ) (a : ℕ) : ℝ :=
  ((|(hi a).val| + |low_val lo a|) * (2 : ℝ) ^ inner_e shift inner_exp inner_sign a) ^ 2

/-- Page, `row_square_sum`, Concludes. -/
theorem row_square_sum.contract (M : ArithModel) {hi : ℕ → Float64Val} {lo : Option (ℕ → Float64Val)}
    {n_vals shift : ℕ} {inner_exp : Option (ℕ → ℤ)} {inner_sign : ℤ} {first step : ℕ} {sq : Float64Val}
    (exps : ∀ a < n_vals, |inner_e shift inner_exp inner_sign a| ≤ 1022)
    (out : row_square_sum M hi lo n_vals shift inner_exp inner_sign first step = sq) :
    NonNegOrInf sq ∧ (sq.IsFin →
      (∀ a ∈ row_positions n_vals first step, finite_at hi lo a) ∧
      ((row_positions n_vals first step).map (weighted_sq hi lo shift inner_exp inner_sign)).sum ≤ sq.val ∧
      (sq.val = 0 → ∀ a ∈ row_positions n_vals first step, (hi a).val = 0 ∧ low_val lo a = 0) ∧
      (sq.val ≠ 0 → etaMin ≤ sq.val)) := by
  subst out
  rw [row_square_sum_def]
  have one : ∀ a < n_vals, NonNegOrInf (row_size M hi lo shift inner_exp inner_sign a) ∧
      ((row_size M hi lo shift inner_exp inner_sign a).IsFin → finite_at hi lo a ∧
        (|(hi a).val| + |low_val lo a|) * (2 : ℝ) ^ inner_e shift inner_exp inner_sign a ≤
          (row_size M hi lo shift inner_exp inner_sign a).val) := by
    intro a ha
    have ex := exps a ha
    -- `b`: the size of the position before the scaling
    obtain ⟨b, hb, h1, h2⟩ : ∃ b : Float64Val, row_size M hi lo shift inner_exp inner_sign a =
          (match inner_exp with
            | none => b
            | some p => M.mul_ru b (pow2i (inner_sign * p (a >>> shift)))) ∧
        NonNegOrInf b ∧ (b.IsFin → finite_at hi lo a ∧ |(hi a).val| + |low_val lo a| ≤ b.val) := by
      cases lo with
      | none =>
        refine ⟨(hi a).abs, by cases inner_exp <;> rfl, nonNegOrInf_abs _,
          fun fin => ⟨⟨isFin_abs_iff.1 fin, fun l h => by simp at h⟩, ?_⟩⟩
        simp [low_val, val_abs]
      | some l =>
        refine ⟨M.add_ru (hi a).abs (l a).abs, by cases inner_exp <;> rfl,
          nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _), fun fin => ?_⟩
        have args := add_ru_isFin_args M fin
        refine ⟨⟨isFin_abs_iff.1 args.1, fun l' h => ?_⟩, ?_⟩
        · obtain rfl := Option.some.inj h; exact isFin_abs_iff.1 args.2
        · have := le_add_ru_val M fin
          rwa [val_abs, val_abs] at this
    rw [hb]
    cases inner_exp with
    | none =>
      refine ⟨h1, fun fin => ⟨(h2 fin).1, ?_⟩⟩
      simpa [inner_e] using (h2 fin).2
    | some p =>
      simp only [inner_e] at ex ⊢
      rw [abs_le] at ex
      have two := pow2i_val (e := inner_sign * p (a >>> shift)) (by omega) (by omega)
      have nn2 : NonNegOrInf (pow2i (inner_sign * p (a >>> shift))) :=
        nonNegOrInf_of_fin two.1 (by rw [two.2]; positivity)
      refine ⟨nonNegOrInf_mul_ru M h1 nn2, fun fin => ?_⟩
      have args := mul_ru_isFin_args M fin
      have le := le_mul_ru_val M fin
      rw [two.2] at le
      exact ⟨(h2 args.1).1, le_trans (mul_le_mul_of_nonneg_right (h2 args.1).2 (by positivity)) le⟩
  have fold : ∀ l : List ℕ, (∀ a ∈ l, a < n_vals) → ∀ sq0, NonNegOrInf sq0 →
      let sq := l.foldl (fun sq a => M.fma_ru (row_size M hi lo shift inner_exp inner_sign a)
        (row_size M hi lo shift inner_exp inner_sign a) sq) sq0
      NonNegOrInf sq ∧ (sq.IsFin → sq0.IsFin ∧ (∀ a ∈ l, finite_at hi lo a) ∧
        sq0.val + (l.map (weighted_sq hi lo shift inner_exp inner_sign)).sum ≤ sq.val) := by
    intro l
    induction l with
    | nil => intro _ sq0 h0; exact ⟨h0, fun fin => ⟨fin, by simp, by simp⟩⟩
    | cons a l ih =>
      intro mem sq0 h0
      obtain ⟨s1, s2⟩ := one a (mem a (by simp))
      have h1 := nonNegOrInf_fma_ru M s1 s1 h0
      obtain ⟨t1, t2⟩ := ih (fun b hb => mem b (by simp [hb])) _ h1
      refine ⟨t1, fun fin => ?_⟩
      obtain ⟨f1, f2, f3⟩ := t2 fin
      have args := fma_ru_isFin_args M f1
      have step := le_fma_ru_val M f1
      obtain ⟨g1, g2⟩ := s2 args.1
      refine ⟨args.2.2, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact g1
        · exact f2 b hb
      · have le : weighted_sq hi lo shift inner_exp inner_sign a ≤
            (row_size M hi lo shift inner_exp inner_sign a).val *
              (row_size M hi lo shift inner_exp inner_sign a).val := by
          unfold weighted_sq; rw [pow_two]; exact mul_self_le_mul_self (by positivity) g2
        simp only [List.map_cons, List.sum_cons, List.foldl_cons]
        linarith
  have mem : ∀ a ∈ row_positions n_vals first step, a < n_vals := fun a ha => by
    unfold row_positions at ha
    exact List.mem_range.1 (List.mem_filter.1 ha).1
  obtain ⟨nn, fin⟩ := fold _ mem float64Zero nonNegOrInf_zero
  refine ⟨nn, fun f => ?_⟩
  obtain ⟨-, all, sum⟩ := fin f
  rw [val_float64Zero, zero_add] at sum
  refine ⟨all, sum, fun zero a ha => ?_, fun ne => ?_⟩
  · have terms : ∀ y ∈ (row_positions n_vals first step).map (weighted_sq hi lo shift inner_exp inner_sign), 0 ≤ y := by
      intro y hy
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      exact sq_nonneg _
    have le := List.single_le_sum terms _ (List.mem_map_of_mem (f := weighted_sq hi lo shift inner_exp inner_sign) ha)
    have w0 : weighted_sq hi lo shift inner_exp inner_sign a = 0 :=
      le_antisymm (le.trans (le_of_le_of_eq sum zero)) (sq_nonneg _)
    have two : (2 : ℝ) ^ inner_e shift inner_exp inner_sign a ≠ 0 := zpow_ne_zero _ (by norm_num)
    have both : |(hi a).val| + |low_val lo a| = 0 := by
      unfold weighted_sq at w0
      exact (mul_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 w0)).resolve_right two
    have h1 := abs_nonneg (hi a).val
    have h2 := abs_nonneg (low_val lo a)
    exact ⟨abs_eq_zero.1 (by linarith), abs_eq_zero.1 (by linarith)⟩
  · have := etaMin_le_abs f ne
    rwa [abs_of_nonneg (nn.2 f)] at this

/-! ## `store_row_norm` -/

/-- The 11 exponent bits of a number (line 253). -/
noncomputable def exp_field : Float64Val → ℤ
  | .finite w _ => if |w| < (2 : ℝ) ^ (-1022 : ℤ) then 0 else Int.log 2 |w| + 1023
  | _ => 2047

/-- What `store_row_norm` writes: `norm[i]`, the number for `row_exp[i]` (written only if that array is given), and
whether it sets bit 1. -/
structure NormOut where
  norm : Float64Val
  row_exp : ℤ
  fault : Prop

/-- `store_row_norm`, lines 241-257. -/
noncomputable irreducible_def store_row_norm (M : ArithModel) (sq : Float64Val) (bits : ℤ) : NormOut :=
  let nrm := dsqrt_ru M sq
  let moderate := Float64Val.lt nrm (lit M (10 ^ 105))
  let s := if Float64Val.lt float64Zero nrm ∧ moderate then
      let w := M.mul_ru nrm (exactly (1 + (2 : ℝ) ^ (-10 : ℤ)))
      let e := exp_field w
      bits - max (-340) (e - 1022)
    else bits
  ⟨nrm, s, ¬moderate⟩

/-- Page, `store_row_norm`, conclusion 3, for the norm `nrm` and the exponent `s`. `lit M (10^105)` is the double next
to `10^105`. -/
def StoreOk (M : ArithModel) (bits : ℤ) (nrm : Float64Val) (s : ℤ) : Prop :=
  (Float64Val.lt nrm (lit M (10 ^ 105)) → nrm.IsFin ∧
    nrm.val * (2 : ℝ) ^ s < (2 : ℝ) ^ bits / (1 + (2 : ℝ) ^ (-10 : ℤ)) ∧
    bits - 349 ≤ s ∧ s ≤ bits + 340 ∧ |s| ≤ 480) ∧
  (¬Float64Val.lt nrm (lit M (10 ^ 105)) → s = bits)

/-- Page, `store_row_norm`, conclusions 1 to 3. 1 and 2 hold for every `bits`. -/
theorem store_row_norm.contract (M : ArithModel) {sq : Float64Val} {bits : ℤ} {out : NormOut}
    (sq_nonneg : NonNegOrInf sq) (run : store_row_norm M sq bits = out) :
    NonNegOrInf out.norm ∧
    (out.norm.IsFin → sq.IsFin ∧ sq.val ≤ out.norm.val ^ 2 ∧ (out.norm.val = 0 → sq.val = 0) ∧
      (out.norm.val ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ out.norm.val)) ∧
    (out.fault ↔ ¬Float64Val.lt out.norm (lit M (10 ^ 105))) ∧
    (24 ≤ bits → bits ≤ 124 → StoreOk M bits out.norm out.row_exp) := by
  subst run
  rw [store_row_norm_def]
  obtain ⟨nn, root⟩ := dsqrt_ru_spec M sq_nonneg
  refine ⟨nn, fun fin => ?_, Iff.rfl, fun b1 b2 => ⟨fun moderate => ?_, fun big => if_neg fun h => big h.2⟩⟩
  · change (dsqrt_ru M sq).IsFin at fin
    change sq.IsFin ∧ sq.val ≤ (dsqrt_ru M sq).val ^ 2 ∧ ((dsqrt_ru M sq).val = 0 → sq.val = 0) ∧
      ((dsqrt_ru M sq).val ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ (dsqrt_ru M sq).val)
    obtain ⟨sf, le⟩ := root fin
    have s0 : 0 ≤ sq.val := sq_nonneg.2 sf
    have r0 := Real.sqrt_nonneg sq.val
    refine ⟨sf, ?_, fun zero => ?_, fun ne => ?_⟩
    · have := mul_self_le_mul_self r0 le
      rwa [Real.mul_self_sqrt s0, ← pow_two] at this
    · exact (Real.sqrt_eq_zero s0).1 (le_antisymm (zero ▸ le) r0)
    · have pos : sq.val ≠ 0 := by
        intro z
        obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin sf
        change v = 0 at z
        subst z
        have zz : IsFloat64 (0 : ℝ) := by
          have := isFloat64_int (n := 0) (by norm_num)
          rwa [Int.cast_zero] at this
        refine ne ?_
        simp only [dsqrt_ru, if_pos le_rfl, Real.sqrt_zero, roundRUVal_eq_self M zz]
        rfl
      have tiny := etaMin_le_abs sf pos
      rw [abs_of_nonneg s0, etaMin_eq] at tiny
      refine le_trans (Real.le_sqrt_of_sq_le ?_) le
      rw [show ((2 : ℝ) ^ (-537 : ℤ)) ^ 2 = 2 ^ (-1074 : ℤ) by rw [← zpow_natCast, ← zpow_mul]; norm_num]
      exact tiny
  · change Float64Val.lt (dsqrt_ru M sq) (lit M (10 ^ 105)) at moderate
    have big : (10 : ℝ) ^ 105 ≤ omegaMax := by
      refine le_omegaMax_of_le_two_zpow ?_
      calc (10 : ℝ) ^ 105 ≤ (2 ^ 4) ^ 105 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = 2 ^ 420 := by rw [← pow_mul]
        _ ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ = 2 ^ (1023 : ℤ) := (zpow_natCast _ 1023).symm
    have lv := lit_val M (x := (10 : ℝ) ^ 105) (by rwa [abs_of_nonneg (by positivity)])
    obtain ⟨l, hl, el⟩ := exists_finite_of_isFin lv.1
    have lr : l = M.rn (10 ^ 105) := by
      have h := lv.2; rw [el] at h; exact h
    have f_float : IsFloat64 (((1023 : ℤ) : ℝ) * 2 ^ (339 : ℤ)) :=
      isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
    have l_le : l ≤ ((1023 : ℤ) : ℝ) * 2 ^ (339 : ℤ) := by
      rw [lr]; refine rn_le_of_le M f_float.1 ?_
      calc (10 : ℝ) ^ 105 = 5 ^ 105 * 2 ^ 105 := by rw [← mul_pow]; norm_num
        _ ≤ 1023 * 2 ^ 234 * 2 ^ 105 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((1023 : ℤ) : ℝ) * 2 ^ (339 : ℤ) := by
          rw [mul_assoc, ← pow_add, show (339 : ℤ) = ((234 + 105 : ℕ) : ℤ) by norm_num, zpow_natCast,
            Int.cast_ofNat]
    have nfin : (dsqrt_ru M sq).IsFin ∧ (dsqrt_ru M sq).val < ((1023 : ℤ) : ℝ) * 2 ^ (339 : ℤ) := by
      rw [el] at moderate
      revert moderate nn
      cases dsqrt_ru M sq with
      | finite v hv => exact fun _ h => ⟨trivial, lt_of_lt_of_le h l_le⟩
      | posInf => exact fun _ h => h.elim
      | negInf => exact fun h _ => absurd rfl h.1
      | nan => exact fun _ h => h.elim
    have n0 : 0 ≤ (dsqrt_ru M sq).val := nn.2 nfin.1
    have cond : (Float64Val.lt float64Zero (dsqrt_ru M sq) ∧ Float64Val.lt (dsqrt_ru M sq) (lit M (10 ^ 105))) ↔
        0 < (dsqrt_ru M sq).val := by
      rw [and_iff_left moderate]
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin nfin.1
      rw [e]; rfl
    change (dsqrt_ru M sq).IsFin ∧ _
    refine ⟨nfin.1, ?_⟩
    simp only [cond]
    by_cases pos : 0 < (dsqrt_ru M sq).val
    swap
    · have zero : (dsqrt_ru M sq).val = 0 := le_antisymm (le_of_not_gt pos) n0
      rw [if_neg pos]
      refine ⟨?_, by omega, by omega, by rw [abs_le]; omega⟩
      rw [zero, zero_mul]; positivity
    rw [if_pos pos]
    set c : ℝ := 1 + (2 : ℝ) ^ (-10 : ℤ) with hc
    have c_float : IsFloat64 c := by
      have h := isFloat64_dyadic (m := 1025) (e := -10) (by norm_num) (by norm_num) (by norm_num)
      rwa [show ((1025 : ℤ) : ℝ) * 2 ^ (-10 : ℤ) = c by rw [hc]; norm_num] at h
    have c_eq : exactly c = .finite c c_float := by unfold exactly; rw [dif_pos c_float]
    have c_pos : (0 : ℝ) < c := by rw [hc]; positivity
    have g_float : IsFloat64 (((1048575 : ℤ) : ℝ) * 2 ^ (329 : ℤ)) :=
      isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
    have same : ((1023 : ℤ) : ℝ) * 2 ^ (339 : ℤ) * c = ((1048575 : ℤ) : ℝ) * 2 ^ (329 : ℤ) := by
      rw [hc, show (339 : ℤ) = 329 + 10 by norm_num, zpow_add₀ (two_ne_zero)]
      generalize (2 : ℝ) ^ (329 : ℤ) = T
      norm_num; ring
    have prod : (dsqrt_ru M sq).val * c ≤ ((1048575 : ℤ) : ℝ) * 2 ^ (329 : ℤ) :=
      le_trans (mul_le_mul_of_nonneg_right nfin.2.le c_pos.le) same.le
    have up : M.ru ((dsqrt_ru M sq).val * c) ≤ ((1048575 : ℤ) : ℝ) * 2 ^ (329 : ℤ) := ru_le_of_le M g_float.1 prod
    have w_nonneg : 0 ≤ M.ru ((dsqrt_ru M sq).val * c) := ru_nonneg M (mul_nonneg n0 c_pos.le)
    have w_fin : |M.ru ((dsqrt_ru M sq).val * c)| ≤ omegaMax := by
      rw [abs_of_nonneg w_nonneg]
      refine up.trans (le_trans ?_ g_float.2)
      exact le_abs_self _
    have w_eq : M.mul_ru (dsqrt_ru M sq) (exactly c) =
        .finite (M.ru ((dsqrt_ru M sq).val * c)) ⟨M.ru_mem _, w_fin⟩ := by
      have cf : (exactly c).IsFin := by rw [c_eq]; trivial
      rw [mul_ru_finite M nfin.1 cf, show (exactly c).val = c by rw [c_eq]; rfl]
      unfold roundRUVal; rw [dif_pos w_fin]
    rw [w_eq]
    set W := M.ru ((dsqrt_ru M sq).val * c) with hW
    have W_pos : 0 < W := lt_of_lt_of_le (mul_pos pos c_pos) (M.ru_ge _)
    have W_lt : W < (2 : ℝ) ^ (349 : ℤ) := by
      refine lt_of_le_of_lt up ?_
      rw [show (349 : ℤ) = 20 + 329 by norm_num, zpow_add₀ (two_ne_zero)]
      exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    have field : exp_field (.finite W ⟨hW ▸ M.ru_mem _, hW ▸ w_fin⟩) - 1022 ≤ 349 ∧
        W < (2 : ℝ) ^ (exp_field (.finite W ⟨hW ▸ M.ru_mem _, hW ▸ w_fin⟩) - 1022) := by
      simp only [exp_field, abs_of_pos W_pos]
      split_ifs with small
      · exact ⟨by norm_num, by simpa using small⟩
      · have up1 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) W
        have up2 : Int.log 2 W < 349 := by
          exact (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) W_pos).1 (by exact_mod_cast W_lt)
        refine ⟨by omega, ?_⟩
        rw [show Int.log 2 W + 1023 - 1022 = Int.log 2 W + 1 by ring]
        exact_mod_cast up1
    obtain ⟨f1, f2⟩ := field
    generalize exp_field (.finite W ⟨hW ▸ M.ru_mem _, hW ▸ w_fin⟩) = E at f1 f2 ⊢
    set m := max (-340) (E - 1022) with hm
    have m1 : E - 1022 ≤ m := le_max_right _ _
    have m2 : -340 ≤ m := le_max_left _ _
    have m3 : m ≤ 349 := max_le (by norm_num) f1
    refine ⟨?_, by omega, by omega, by rw [abs_le]; omega⟩
    rw [lt_div_iff₀ (show (0 : ℝ) < c from c_pos)]
    have key : (dsqrt_ru M sq).val * c < (2 : ℝ) ^ m :=
      lt_of_le_of_lt (hW ▸ M.ru_ge _) (lt_of_lt_of_le f2 (zpow_le_zpow_right₀ (by norm_num) m1))
    calc (dsqrt_ru M sq).val * (2 : ℝ) ^ (bits - m) * c
        = (dsqrt_ru M sq).val * c * (2 : ℝ) ^ (bits - m) := by ring
      _ < (2 : ℝ) ^ m * (2 : ℝ) ^ (bits - m) := mul_lt_mul_of_pos_right key (by positivity)
      _ = (2 : ℝ) ^ bits := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring

/-! ## The rows, and the two norm kernels -/

/-- The rows handed to the norm kernels: row `i` begins at place `i * ld` of `hi` and `lo`; it has `n_vals` numbers,
`shift = 1` for complex matrices. -/
structure Rows where
  hi : ℤ → Float64Val
  lo : Option (ℤ → Float64Val)
  ld : ℤ
  n_vals : ℕ
  shift : ℕ
  inner_exp : Option (ℕ → ℤ)
  inner_sign : ℤ

namespace Rows

def high (D : Rows) (i a : ℕ) : Float64Val := D.hi (i * D.ld + a)

def low (D : Rows) (i : ℕ) : Option (ℕ → Float64Val) := D.lo.map fun l a => l (i * D.ld + a)

/-- `e_a` of the page. -/
def e (D : Rows) (a : ℕ) : ℤ := inner_e D.shift D.inner_exp D.inner_sign a

/-- `h_a` of row `i`. -/
noncomputable def h (D : Rows) (i a : ℕ) : ℝ := (D.high i a).val

/-- `l_a` of row `i`. -/
noncomputable def l (D : Rows) (i a : ℕ) : ℝ := low_val (D.low i) a

/-- `x_a = h_a + l_a`. -/
noncomputable def x (D : Rows) (i a : ℕ) : ℝ := D.h i a + D.l i a

def finite (D : Rows) (i a : ℕ) : Prop := finite_at (D.high i) (D.low i) a

/-- `(|h_a| + |l_a|)² 4^(e_a)`; their sum is the square of the weighted norm of the row. -/
noncomputable def weighted (D : Rows) (i a : ℕ) : ℝ :=
  weighted_sq (D.high i) (D.low i) D.shift D.inner_exp D.inner_sign a

/-- `row_square_sum` of one thread for row `i`. -/
noncomputable def square_sum (M : ArithModel) (D : Rows) (i first step : ℕ) : Float64Val :=
  row_square_sum M (D.high i) (D.low i) D.n_vals D.shift D.inner_exp D.inner_sign first step

end Rows

/-- The words that the norm kernels write; `fault`: the kernel sets bit 1. `row_exp = none`: no such array. -/
structure Norms where
  norm : ℕ → Float64Val
  row_exp : Option (ℕ → ℤ)
  fault : Prop

/-- What the norm kernels conclude for row `i`, with `nrm` written to `norm[i]` and `s` the exponent. -/
def RowNormOk (M : ArithModel) (D : Rows) (i : ℕ) (bits : ℤ) (nrm : Float64Val) (s : ℤ) : Prop :=
  NonNegOrInf nrm ∧
  (nrm.IsFin → (∀ a < D.n_vals, D.finite i a) ∧ ∑ a ∈ Finset.range D.n_vals, D.weighted i a ≤ nrm.val ^ 2 ∧
    (nrm.val = 0 → ∀ a < D.n_vals, D.h i a = 0 ∧ D.l i a = 0) ∧
    (nrm.val ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ nrm.val)) ∧
  (24 ≤ bits → bits ≤ 124 → StoreOk M bits nrm s)

/-- What both norm kernels conclude: every row below `n_rows`, nothing else written, and the bit. -/
def NormsOk (M : ArithModel) (D : Rows) (n_rows : ℕ) (bits : ℤ) (before after : Norms) : Prop :=
  (∀ i < n_rows, ∃ s, RowNormOk M D i bits (after.norm i) s ∧ ∀ e, after.row_exp = some e → e i = s) ∧
  (∀ i, n_rows ≤ i → after.norm i = before.norm i) ∧
  after.row_exp.isSome = before.row_exp.isSome ∧
  (∀ e0 e, before.row_exp = some e0 → after.row_exp = some e → ∀ i, n_rows ≤ i → e i = e0 i) ∧
  (after.fault ↔ ∃ i < n_rows, ¬Float64Val.lt (after.norm i) (lit M (10 ^ 105)))

/-- The threads `0 .. T - 1` of a sum visit every position below `n` exactly once. -/
lemma sum_row_positions (n T : ℕ) (T_pos : 0 < T) (f : ℕ → ℝ) :
    ∑ τ : Fin T, ((row_positions n τ.val T).map f).sum = ∑ a ∈ Finset.range n, f a := by
  have one : ∀ τ : Fin T, ((row_positions n τ.val T).map f).sum =
      ∑ a ∈ Finset.range n with a % T = τ.val, f a := by
    intro τ
    have nodup : (row_positions n τ.val T).Nodup := List.nodup_range.filter _
    rw [← List.sum_toFinset f nodup]
    refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
    have τlt := τ.isLt
    simp only [row_positions, List.toFinset_filter, List.toFinset_range, Finset.mem_filter, decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨fun ⟨le, zero⟩ => ?_, fun h => ⟨?_, ?_⟩⟩
    · have e : a = τ.val + (a - τ.val) := by omega
      rw [e, Nat.add_mod, zero, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt τlt]
    · rw [← h]; exact Nat.mod_le _ _
    · rw [← h]; exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
  simp only [one]
  have maps : ∀ a ∈ Finset.range n, a % T ∈ Finset.range T := fun a _ => Finset.mem_range.2 (Nat.mod_lt _ T_pos)
  rw [← Finset.sum_fiberwise_of_maps_to maps f, ← Fin.sum_univ_eq_sum_range]

/-- A position below `n` is visited by thread `a % T`. -/
lemma mem_row_positions_mod {n T a : ℕ} (ha : a < n) : a ∈ row_positions n (a % T) T := by
  unfold row_positions
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨ha, Nat.mod_le _ _, Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm⟩

/-- What `store_row_norm` makes of a sum `sq` that bounds the weighted squares of row `i`. -/
lemma row_norm_of_sum (M : ArithModel) {D : Rows} {i : ℕ} {bits : ℤ} {sq : Float64Val} (nn : NonNegOrInf sq)
    (all : sq.IsFin → (∀ a < D.n_vals, D.finite i a) ∧ ∑ a ∈ Finset.range D.n_vals, D.weighted i a ≤ sq.val) :
    RowNormOk M D i bits (store_row_norm M sq bits).norm (store_row_norm M sq bits).row_exp := by
  obtain ⟨c1, c2, -, c4⟩ := store_row_norm.contract M (bits := bits) nn rfl
  refine ⟨c1, fun fin => ?_, c4⟩
  obtain ⟨sq_fin, le, zero, low⟩ := c2 fin
  obtain ⟨f, sum⟩ := all sq_fin
  refine ⟨f, sum.trans le, fun z a ha => ?_, low⟩
  have nonneg : ∀ b ∈ Finset.range D.n_vals, 0 ≤ D.weighted i b := fun b _ => sq_nonneg _
  have w0 : D.weighted i a = 0 := le_antisymm
    ((Finset.single_le_sum nonneg (Finset.mem_range.2 ha)).trans (le_of_le_of_eq sum (zero z)))
    (nonneg a (Finset.mem_range.2 ha))
  have two : (2 : ℝ) ^ inner_e D.shift D.inner_exp D.inner_sign a ≠ 0 := zpow_ne_zero _ (by norm_num)
  have both : |(D.high i a).val| + |low_val (D.low i) a| = 0 := by
    unfold Rows.weighted weighted_sq at w0
    exact (mul_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 w0)).resolve_right two
  have h1 := abs_nonneg (D.high i a).val
  have h2 := abs_nonneg (low_val (D.low i) a)
  exact ⟨abs_eq_zero.1 (show |(D.high i a).val| = 0 by linarith),
    abs_eq_zero.1 (show |low_val (D.low i) a| = 0 by linarith)⟩

/-- `row_norms_by_warp`, lines 260-274 (lines 269-273: the sums upwards over 32 classes of
positions), on `blocks` blocks of 128 threads. Warp `w` of block `b` has row `4 b + w`;
its thread `lane` adds the positions `lane, lane + 32, ...`; thread 0 of the warp stores. -/
noncomputable irreducible_def row_norms_by_warp (M : ArithModel) (D : Rows) (n_rows blocks : ℕ) (bits : ℤ)
    (before : Norms) : Norms :=
  let out := fun i => store_row_norm M (warp_sum_ru M (fun lane => D.square_sum M i lane.val 32) 0) bits
  let written := fun i => i < n_rows ∧ i < blocks * 4
  { norm := fun i => if written i then (out i).norm else before.norm i
    row_exp := before.row_exp.map fun e i => if written i then (out i).row_exp else e i
    fault := ∃ i, written i ∧ (out i).fault }

/-- Page, `row_norms_by_warp`, Concludes. -/
theorem row_norms_by_warp.contract (M : ArithModel) {D : Rows} {n_rows blocks : ℕ} {bits : ℤ} {before after : Norms}
    (exps : ∀ a < D.n_vals, |D.e a| ≤ 1022) (enough : n_rows ≤ blocks * 4)
    (run : row_norms_by_warp M D n_rows blocks bits before = after) : NormsOk M D n_rows bits before after := by
  subst run
  rw [row_norms_by_warp_def]
  have rows : ∀ i, RowNormOk M D i bits
      (store_row_norm M (warp_sum_ru M (fun lane : Fin 32 => D.square_sum M i lane.val 32) 0) bits).norm
      (store_row_norm M (warp_sum_ru M (fun lane : Fin 32 => D.square_sum M i lane.val 32) 0) bits).row_exp := by
    intro i
    have thread := fun lane : Fin 32 => row_square_sum.contract M (hi := D.high i) (lo := D.low i)
      (first := lane.val) (step := 32) (sq := D.square_sum M i lane.val 32) exps rfl
    obtain ⟨nn, sum⟩ := warp_sum_ru.contract M (x := fun lane : Fin 32 => D.square_sum M i lane.val 32)
      (fun lane => (thread lane).1) rfl 0
    refine row_norm_of_sum M nn fun fin => ?_
    obtain ⟨all, le⟩ := sum fin
    have t := fun lane => (thread lane).2 (all lane)
    refine ⟨fun a ha => ?_, ?_⟩
    · exact (t ⟨a % 32, by omega⟩).1 a (mem_row_positions_mod ha)
    · rw [← sum_row_positions D.n_vals 32 (by norm_num) (D.weighted i)]
      exact le_trans (Finset.sum_le_sum fun lane _ => (t lane).2.1) le
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun e0 e h0 h1 i hi => ?_, ?_⟩
  · have w : i < n_rows ∧ i < blocks * 4 := ⟨hi, by omega⟩
    refine ⟨(store_row_norm M (warp_sum_ru M (fun lane : Fin 32 => D.square_sum M i lane.val 32) 0) bits).row_exp,
      by simp only [if_pos w]; exact rows i, fun e he => ?_⟩
    simp only [Option.map_eq_some_iff] at he
    obtain ⟨e0, -, rfl⟩ := he
    simp only [if_pos w]
  · have w : ¬(i < n_rows ∧ i < blocks * 4) := by omega
    simp only [if_neg w]
  · simp only [Option.isSome_map]
  · have w : ¬(i < n_rows ∧ i < blocks * 4) := by omega
    simp only [h0, Option.map_some, Option.some.injEq] at h1
    subst h1
    simp only [if_neg w]
  · have bit : ∀ sq, (store_row_norm M sq bits).fault ↔
        ¬Float64Val.lt (store_row_norm M sq bits).norm (lit M (10 ^ 105)) := fun sq => by
      rw [store_row_norm_def]
    constructor
    · rintro ⟨i, w, f⟩
      exact ⟨i, w.1, by simp only [if_pos w]; exact (bit _).1 f⟩
    · rintro ⟨i, hi, f⟩
      have w : i < n_rows ∧ i < blocks * 4 := ⟨hi, by omega⟩
      simp only [if_pos w] at f
      exact ⟨i, w, (bit _).2 f⟩

/-- `row_norms_by_block`, lines 277-289 (lines 284-288: the same over 256 classes), on `n_rows`
blocks of 256 threads. Thread `t` of block `i` adds the positions
`t, t + 256, ...` of row `i`; `per_warp` is the shared array of the block; thread 0 stores. -/
noncomputable irreducible_def row_norms_by_block (M : ArithModel) (D : Rows) (n_rows : ℕ) (bits : ℤ)
    (before : Norms) : Prog Norms := do
  let sq ← Prog.each fun i : Fin n_rows => do
    let per_warp ← Prog.any fun _ : Fin 32 → Float64Val => True
    let r ← block_sum_ru M (B := 256) (P := 32) (by norm_num) (fun t => D.square_sum M i.val t.val 256) per_warp
    pure (r.1 0)
  let out := fun (i : ℕ) (h : i < n_rows) => store_row_norm M (sq ⟨i, h⟩) bits
  pure
    { norm := fun i => if h : i < n_rows then (out i h).norm else before.norm i
      row_exp := before.row_exp.map fun e i => if h : i < n_rows then (out i h).row_exp else e i
      fault := ∃ i, ∃ h : i < n_rows, (out i h).fault }

theorem row_norms_by_block.exists_result (M : ArithModel) (D : Rows) (n_rows : ℕ) (bits : ℤ) (before : Norms) :
    ∃ after, after ∈ row_norms_by_block M D n_rows bits before := by
  rw [row_norms_by_block_def]
  refine Prog.exists_bind (Prog.exists_each fun i => ?_) fun _ _ => Prog.exists_pure _
  exact Prog.exists_bind ⟨fun _ => float64Zero, trivial⟩ fun _ _ =>
    Prog.exists_bind (block_sum_ru.exists_result M _ _ _) fun _ _ => Prog.exists_pure _

/-- Page, `row_norms_by_block`, Concludes: the same as `row_norms_by_warp`. -/
theorem row_norms_by_block.contract (M : ArithModel) {D : Rows} {n_rows : ℕ} {bits : ℤ} {before after : Norms}
    (exps : ∀ a < D.n_vals, |D.e a| ≤ 1022)
    (run : after ∈ row_norms_by_block M D n_rows bits before) : NormsOk M D n_rows bits before after := by
  rw [row_norms_by_block_def] at run
  obtain ⟨sq, each, run⟩ := Prog.mem_bind.1 run
  rw [Prog.mem_pure] at run
  subst run
  have rows : ∀ i : Fin n_rows, RowNormOk M D i.val bits (store_row_norm M (sq i) bits).norm
      (store_row_norm M (sq i) bits).row_exp := by
    intro i
    obtain ⟨per_warp, -, h⟩ := Prog.mem_bind.1 (Prog.mem_each.1 each i)
    obtain ⟨r, hr, h⟩ := Prog.mem_bind.1 h
    rw [Prog.mem_pure] at h
    have thread := fun t : Fin 256 => row_square_sum.contract M (hi := D.high i.val) (lo := D.low i.val)
      (first := t.val) (step := 256) (sq := D.square_sum M i.val t.val 256) exps rfl
    obtain ⟨threads, -, -⟩ := block_sum_ru.contract M (B := 256) (P := 32) (by norm_num) (by norm_num)
      (by norm_num) (x := fun t : Fin 256 => D.square_sum M i.val t.val 256) (s := r.1) (after := r.2)
      (fun t => (thread t).1) hr
    obtain ⟨nn, sum⟩ := threads 0
    rw [← h] at nn sum
    refine row_norm_of_sum M nn fun fin => ?_
    obtain ⟨all, le⟩ := sum fin
    have t := fun τ => (thread τ).2 (all τ)
    refine ⟨fun a ha => ?_, ?_⟩
    · exact (t ⟨a % 256, by omega⟩).1 a (mem_row_positions_mod ha)
    · rw [← sum_row_positions D.n_vals 256 (by norm_num) (D.weighted i.val)]
      exact le_trans (Finset.sum_le_sum fun τ _ => (t τ).2.1) le
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun e0 e h0 h1 i hi => ?_, ?_⟩
  · refine ⟨(store_row_norm M (sq ⟨i, hi⟩) bits).row_exp, by simp only [dif_pos hi]; exact rows ⟨i, hi⟩,
      fun e he => ?_⟩
    simp only [Option.map_eq_some_iff] at he
    obtain ⟨e0, -, rfl⟩ := he
    simp only [dif_pos hi]
  · have w : ¬i < n_rows := by omega
    simp only [dif_neg w]
  · simp only [Option.isSome_map]
  · have w : ¬i < n_rows := by omega
    simp only [h0, Option.map_some, Option.some.injEq] at h1
    subst h1
    simp only [dif_neg w]
  · have bit : ∀ x, (store_row_norm M x bits).fault ↔
        ¬Float64Val.lt (store_row_norm M x bits).norm (lit M (10 ^ 105)) := fun x => by
      rw [store_row_norm_def]
    constructor
    · rintro ⟨i, hi, f⟩
      exact ⟨i, hi, by simp only [dif_pos hi]; exact (bit _).1 f⟩
    · rintro ⟨i, hi, f⟩
      simp only [dif_pos hi] at f
      exact ⟨i, hi, (bit _).2 f⟩

/-! ## The integers of a row; `row_rests` -/

/-- The words that `row_rests` writes; `fault`: the kernel sets bit 4. -/
structure Rests where
  rest : ℕ → Float64Val
  int_norm : ℕ → Float64Val
  fault : Prop

/-- Lines 298-302: the sum of the partial sums of row `i`, its root and `2^-500`. -/
noncomputable def row_rho (M : ArithModel) (partial_ : ℤ → Float64Val) (n_part : ℕ) (norm : Float64Val) (i : ℕ) :
    Float64Val :=
  let rho := (List.range n_part).foldl (fun rho k => M.add_ru rho (partial_ (i * n_part + k))) float64Zero
  if Float64Val.lt float64Zero rho ∨ Float64Val.lt float64Zero norm then
    M.add_ru (dsqrt_ru M rho) (if Float64Val.lt float64Zero rho then pow2i (-500) else float64Zero)
  else rho

/-- `row_rests`, lines 292-313, on `blocks` blocks of 128 threads; thread number `i` has row `i`. -/
noncomputable irreducible_def row_rests (M : ArithModel) (partial_ : ℤ → Float64Val) (n_part n_rows blocks : ℕ)
    (norm : ℕ → Float64Val) (row_exp : ℕ → ℤ) (bits : ℤ) (before : Rests) : Rests :=
  let runs := fun i => i < n_rows ∧ i < blocks * 128
  let skips := fun i => 480 < row_exp i ∨ row_exp i < -480
  let rho := fun i => row_rho M partial_ n_part (norm i) i
  let n := fun i => M.add_ru (M.mul_ru (norm i) (pow2i (row_exp i))) (rho i)
  { rest := fun i => if runs i ∧ ¬skips i then M.mul_ru (rho i) (pow2i (-row_exp i)) else before.rest i
    int_norm := fun i => if runs i ∧ ¬skips i then n i else before.int_norm i
    fault := ∃ i, runs i ∧ (skips i ∨ ¬Float64Val.le (n i) (pow2i bits)) }

namespace Rows

/-- `N_a` of the page for row exponent `s`: the whole number nearest to `h_a f_a` plus that nearest to `l_a f_a`,
`f_a = 2^(s + e_a)`. -/
noncomputable def integer (D : Rows) (s : ℤ) (i a : ℕ) : ℤ :=
  rintZ (D.h i a * (2 : ℝ) ^ (s + D.e a)) + rintZ (D.l i a * (2 : ℝ) ^ (s + D.e a))

/-- `d_a + d'_a` of the page: the two distances from the nearest whole numbers. -/
noncomputable def distance (D : Rows) (s : ℤ) (i a : ℕ) : ℝ :=
  |D.h i a * (2 : ℝ) ^ (s + D.e a) - rintZ (D.h i a * (2 : ℝ) ^ (s + D.e a))| +
  |D.l i a * (2 : ℝ) ^ (s + D.e a) - rintZ (D.l i a * (2 : ℝ) ^ (s + D.e a))|

/-- The words of position `a` are finite and at most `2^bits` after scaling. -/
def Fits (D : Rows) (s bits : ℤ) (i a : ℕ) : Prop :=
  D.finite i a ∧ |D.h i a| * (2 : ℝ) ^ (s + D.e a) ≤ (2 : ℝ) ^ bits ∧
    |D.l i a| * (2 : ℝ) ^ (s + D.e a) ≤ (2 : ℝ) ^ bits

/-- The positions of row `i` in part `k` of the partial sums: entries `512 k` to `512 k + 511`. -/
def block (D : Rows) (k : ℕ) : Finset ℕ := (Finset.range D.n_vals).filter fun a => (a >>> D.shift) / 512 = k

end Rows

/-- Conclusion 1 of `row_integers` for `partial[i, k] = P`, which is what `row_rests` takes from it. -/
def PartialOk (D : Rows) (s bits : ℤ) (i k : ℕ) (P : Float64Val) : Prop :=
  NonNegOrInf P ∧
  ((|s| ≤ 480 ∧ ∀ a < D.n_vals, D.Fits s bits i a) →
    P.IsFin ∧ ∑ a ∈ D.block k, D.distance s i a ^ 2 ≤ P.val ∧ (P.val = 0 → ∀ a ∈ D.block k, D.distance s i a = 0))

/-- Page, `row_rests`, conclusions 1 to 5, for row `i`. -/
def RestOk (D : Rows) (s bits : ℤ) (i : ℕ) (rest int_norm : Float64Val) : Prop :=
  (rest.IsFin ∧ 0 ≤ rest.val ∧ int_norm.IsFin ∧ 0 ≤ int_norm.val) ∧
  (∀ a < D.n_vals, D.Fits s bits i a) ∧
  ∑ a ∈ Finset.range D.n_vals, ((D.x i a - D.integer s i a * (2 : ℝ) ^ (-s - D.e a)) * (2 : ℝ) ^ D.e a) ^ 2
    ≤ rest.val ^ 2 ∧
  ∑ a ∈ Finset.range D.n_vals, (D.distance s i a * (2 : ℝ) ^ (-s)) ^ 2 ≤ rest.val ^ 2 ∧
  ∑ a ∈ Finset.range D.n_vals, ((D.integer s i a : ℤ) : ℝ) ^ 2 ≤ int_norm.val ^ 2 ∧
  int_norm.val ^ 2 ≤ ((2 : ℝ) ^ bits) ^ 2 ∧
  (rest.val = 0 → ∀ a < D.n_vals, (D.integer s i a : ℝ) = D.x i a * (2 : ℝ) ^ (s + D.e a)) ∧
  (rest.val ≠ 0 → (2 : ℝ) ^ (-980 : ℤ) ≤ rest.val)

/-- The sum of the partial sums of one row, rounded upwards. -/
lemma fold_partial (M : ArithModel) (f : ℕ → Float64Val) (n : ℕ) (nn : ∀ k < n, NonNegOrInf (f k)) :
    NonNegOrInf ((List.range n).foldl (fun rho k => M.add_ru rho (f k)) float64Zero) ∧
    (((List.range n).foldl (fun rho k => M.add_ru rho (f k)) float64Zero).IsFin →
      (∀ k < n, (f k).IsFin) ∧ ∑ k ∈ Finset.range n, (f k).val ≤
        ((List.range n).foldl (fun rho k => M.add_ru rho (f k)) float64Zero).val) := by
  have val_nn : ∀ k < n, 0 ≤ (f k).val := by
    intro k hk
    by_cases h : (f k).IsFin
    · exact (nn k hk).2 h
    · cases e : f k <;> rw [e] at h <;> first | exact absurd trivial h | exact le_of_eq rfl
  have step : ∀ (L : List ℕ), (∀ k ∈ L, k < n) → ∀ init, NonNegOrInf init →
      NonNegOrInf (L.foldl (fun rho k => M.add_ru rho (f k)) init) := by
    intro L
    induction L with
    | nil => intro _ init h; exact h
    | cons y L ih =>
      intro sub init h
      exact ih (fun k hk => sub k (List.mem_cons_of_mem _ hk)) _
        (nonNegOrInf_add_ru M h (nn y (sub y List.mem_cons_self)))
  refine ⟨step _ (fun k hk => List.mem_range.1 hk) _ nonNegOrInf_zero, fun fin => ?_⟩
  obtain ⟨-, all⟩ := foldl_add_ru_isFin_args M _ f _ fin
  refine ⟨fun k hk => all k (List.mem_range.2 hk), ?_⟩
  have h := (foldl_add_ru_bounds M (List.range n) f float64Zero fin le_rfl
    (fun k hk => val_nn k (List.mem_range.1 hk))).1
  have e : ((List.range n).map fun x => (f x).val).sum = ∑ k ∈ Finset.range n, (f k).val := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [e, val_float64Zero, zero_add] at h
  exact h

/-- What `row_rho` gives, if it is finite. -/
lemma row_rho_spec (M : ArithModel) {partial_ : ℤ → Float64Val} {n_part : ℕ} {norm : Float64Val} {i : ℕ}
    (nn : ∀ k < n_part, NonNegOrInf (partial_ (i * n_part + k))) :
    NonNegOrInf (row_rho M partial_ n_part norm i) ∧ ((row_rho M partial_ n_part norm i).IsFin →
      (∀ k < n_part, (partial_ (i * n_part + k)).IsFin) ∧
      ∑ k ∈ Finset.range n_part, (partial_ (i * n_part + k)).val ≤ (row_rho M partial_ n_part norm i).val ^ 2 ∧
      ((row_rho M partial_ n_part norm i).val ≠ 0 → (2 : ℝ) ^ (-500 : ℤ) ≤ (row_rho M partial_ n_part norm i).val)) := by
  unfold row_rho
  simp only [bind_pure_comp, List.map_eq_map, List.foldl_map]
  obtain ⟨Rnn, Rsum⟩ := fold_partial M (fun k => partial_ (i * n_part + k)) n_part nn
  set R := (List.range n_part).foldl (fun rho (k : ℕ) => M.add_ru rho (partial_ (i * n_part + k))) float64Zero with hR
  clear_value R
  obtain ⟨p5f, p5v⟩ := pow2i_val (e := -500) (by norm_num) (by norm_num)
  have pos5 : (0 : ℝ) < 2 ^ (-500 : ℤ) := by positivity
  have c_nn : NonNegOrInf (if Float64Val.lt float64Zero R then pow2i (-500) else float64Zero) := by
    split_ifs
    · exact nonNegOrInf_of_fin p5f (by rw [p5v]; exact pos5.le)
    · exact nonNegOrInf_zero
  have c_fin : (if Float64Val.lt float64Zero R then pow2i (-500) else float64Zero).IsFin := by
    split_ifs
    · exact p5f
    · exact isFin_float64Zero
  by_cases h : Float64Val.lt float64Zero R ∨ Float64Val.lt float64Zero norm
  swap
  · rw [if_neg h]
    refine ⟨Rnn, fun Rfin => ?_⟩
    obtain ⟨all, sum⟩ := Rsum Rfin
    have R0 : 0 ≤ R.val := Rnn.2 Rfin
    have Rz : R.val = 0 := by
      obtain ⟨v, hv, e⟩ := exists_finite_of_isFin Rfin
      rw [e] at h R0 ⊢
      exact le_antisymm (not_lt.1 fun c => h (Or.inl c)) R0
    exact ⟨all, by rw [Rz] at sum ⊢; simpa using sum, fun ne => absurd Rz ne⟩
  · rw [if_pos h]
    obtain ⟨dnn, dfin⟩ := dsqrt_ru_spec M Rnn
    refine ⟨nonNegOrInf_add_ru M dnn c_nn, fun fin => ?_⟩
    have dF := (add_ru_isFin_args M fin).1
    obtain ⟨Rfin, sle⟩ := dfin dF
    obtain ⟨all, sum⟩ := Rsum Rfin
    have R0 : 0 ≤ R.val := Rnn.2 Rfin
    have add := le_add_ru_val M fin
    have cv : 0 ≤ (if Float64Val.lt float64Zero R then pow2i (-500) else float64Zero).val := c_nn.2 c_fin
    have s0 := Real.sqrt_nonneg R.val
    refine ⟨all, sum.trans ?_, fun ne => ?_⟩
    · have le : Real.sqrt R.val ≤ (M.add_ru (dsqrt_ru M R)
          (if Float64Val.lt float64Zero R then pow2i (-500) else float64Zero)).val := by linarith
      have := mul_self_le_mul_self s0 le
      rwa [Real.mul_self_sqrt R0, ← pow_two] at this
    · by_cases Rpos : Float64Val.lt float64Zero R
      · rw [if_pos Rpos] at add ⊢
        rw [p5v] at add
        linarith
      · exfalso
        have Rz : R.val = 0 := by
          obtain ⟨v, hv, e⟩ := exists_finite_of_isFin Rfin
          rw [e] at Rpos R0 ⊢
          exact le_antisymm (not_lt.1 Rpos) R0
        apply ne
        have dz : (dsqrt_ru M R).val = 0 := by
          obtain ⟨v, hv, e⟩ := exists_finite_of_isFin Rfin
          rw [e] at Rz dF ⊢
          change v = 0 at Rz
          subst Rz
          simp only [dsqrt_ru, if_pos (le_refl (0 : ℝ)), Real.sqrt_zero] at dF ⊢
          rw [roundRUVal_eq_self M isFloat64_zero]; rfl
        rw [if_neg Rpos] at fin ⊢
        rw [add_ru_finite M dF isFin_float64Zero, dz, val_float64Zero, add_zero,
          roundRUVal_eq_self M isFloat64_zero]
        rfl

/-- Cauchy-Schwarz: two bounds of norms add. -/
lemma sum_add_sq_bound (n : ℕ) (f g : ℕ → ℝ) {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hf : ∑ a ∈ Finset.range n, f a ^ 2 ≤ A ^ 2) (hg : ∑ a ∈ Finset.range n, g a ^ 2 ≤ B ^ 2) :
    ∑ a ∈ Finset.range n, (f a + g a) ^ 2 ≤ (A + B) ^ 2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f g
  have f0 : 0 ≤ ∑ a ∈ Finset.range n, f a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g0 : 0 ≤ ∑ a ∈ Finset.range n, g a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have prod : (∑ a ∈ Finset.range n, f a * g a) ^ 2 ≤ (A * B) ^ 2 := by
    rw [mul_pow]
    exact cs.trans (mul_le_mul hf hg g0 (sq_nonneg _))
  have cross := (abs_le_of_sq_le_sq' prod (mul_nonneg A0 B0)).2
  have e : ∑ a ∈ Finset.range n, (f a + g a) ^ 2 = ∑ a ∈ Finset.range n, f a ^ 2 +
      2 * ∑ a ∈ Finset.range n, f a * g a + ∑ a ∈ Finset.range n, g a ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]; nlinarith

/-- Page, `row_rests`, Concludes. `from_norms` is what the norm kernels give, `from_integers` what `row_integers`
gives. -/
theorem row_rests.contract (M : ArithModel) {D : Rows} {partial_ : ℤ → Float64Val} {n_part n_rows blocks : ℕ}
    {norm : ℕ → Float64Val} {row_exp : ℕ → ℤ} {bits : ℤ} {before after : Rests}
    (parts_enough : ∀ a < D.n_vals, (a >>> D.shift) / 512 < n_part) (exps : ∀ a < D.n_vals, |D.e a| ≤ 500)
    (bits_low : 24 ≤ bits) (bits_high : bits ≤ 124) (enough : n_rows ≤ blocks * 128)
    (from_norms : ∀ i < n_rows, NonNegOrInf (norm i) ∧ ((norm i).IsFin →
      (∀ a < D.n_vals, D.finite i a) ∧ ∑ a ∈ Finset.range D.n_vals, D.weighted i a ≤ (norm i).val ^ 2))
    (from_integers : ∀ i < n_rows, ∀ k < n_part, PartialOk D (row_exp i) bits i k (partial_ (i * n_part + k)))
    (run : row_rests M partial_ n_part n_rows blocks norm row_exp bits before = after) :
    (after.fault ↔ ∃ i < n_rows, 480 < |row_exp i| ∨ ¬Float64Val.le (after.int_norm i) (pow2i bits)) ∧
    (∀ i, n_rows ≤ i → after.rest i = before.rest i ∧ after.int_norm i = before.int_norm i) ∧
    ∀ i < n_rows,
      (480 < |row_exp i| → after.rest i = before.rest i ∧ after.int_norm i = before.int_norm i) ∧
      (|row_exp i| ≤ 480 → Float64Val.le (after.int_norm i) (pow2i bits) →
        RestOk D (row_exp i) bits i (after.rest i) (after.int_norm i)) := by
  subst run
  rw [row_rests_def]
  dsimp only
  have skip_iff : ∀ i, (480 < row_exp i ∨ row_exp i < -480) ↔ 480 < |row_exp i| := fun i => by
    rw [lt_abs, lt_neg]
  have runs : ∀ i < n_rows, i < n_rows ∧ i < blocks * 128 := fun i h => ⟨h, lt_of_lt_of_le h enough⟩
  refine ⟨?_, fun i hi => ?_, fun i hi => ⟨fun big => ?_, fun small ok => ?_⟩⟩
  · constructor
    · rintro ⟨i, r, h⟩
      refine ⟨i, r.1, ?_⟩
      by_cases s : 480 < row_exp i ∨ row_exp i < -480
      · exact Or.inl ((skip_iff i).1 s)
      · refine Or.inr ?_
        rw [if_pos ⟨r, s⟩]
        exact h.resolve_left s
    · rintro ⟨i, hi, h⟩
      refine ⟨i, runs i hi, ?_⟩
      by_cases s : 480 < row_exp i ∨ row_exp i < -480
      · exact Or.inl s
      · refine Or.inr ?_
        rw [if_pos ⟨runs i hi, s⟩] at h
        exact h.resolve_left fun c => s ((skip_iff i).2 c)
  · have no : ∀ q : Prop, ¬((i < n_rows ∧ i < blocks * 128) ∧ q) := fun q c => absurd c.1.1 (not_lt.2 hi)
    exact ⟨if_neg (no _), if_neg (no _)⟩
  · have s := (skip_iff i).2 big
    exact ⟨if_neg fun c => c.2 s, if_neg fun c => c.2 s⟩
  · have ns : ¬(480 < row_exp i ∨ row_exp i < -480) := fun c => absurd ((skip_iff i).1 c) (not_lt.2 small)
    rw [if_pos ⟨runs i hi, ns⟩] at ok
    rw [if_pos ⟨runs i hi, ns⟩, if_pos ⟨runs i hi, ns⟩]
    set s := row_exp i with hs
    have sb := abs_le.1 small
    obtain ⟨norm_nn, from_n⟩ := from_norms i hi
    have part_nn : ∀ k < n_part, NonNegOrInf (partial_ (i * n_part + k)) := fun k hk => (from_integers i hi k hk).1
    obtain ⟨rho_nn, rho_spec⟩ := row_rho_spec M (norm := norm i) (i := i) part_nn
    set rho := row_rho M partial_ n_part (norm i) i with hrho
    clear_value rho
    obtain ⟨psf, psv⟩ := pow2i_val (e := s) (by omega) (by omega)
    obtain ⟨pmf, pmv⟩ := pow2i_val (e := -s) (by omega) (by omega)
    obtain ⟨pbf, pbv⟩ := pow2i_val (e := bits) (by omega) (by omega)
    have pos_s : (0 : ℝ) < 2 ^ s := by positivity
    have pos_m : (0 : ℝ) < 2 ^ (-s) := by positivity
    have pos_b : (0 : ℝ) < 2 ^ bits := by positivity
    have mul_nn : NonNegOrInf (M.mul_ru (norm i) (pow2i s)) :=
      nonNegOrInf_mul_ru M norm_nn (nonNegOrInf_of_fin psf (by rw [psv]; exact pos_s.le))
    have n_nn : NonNegOrInf (M.add_ru (M.mul_ru (norm i) (pow2i s)) rho) := nonNegOrInf_add_ru M mul_nn rho_nn
    set n := M.add_ru (M.mul_ru (norm i) (pow2i s)) rho with hn
    have n_fin : n.IsFin ∧ n.val ≤ (2 : ℝ) ^ bits := by
      obtain ⟨b, hb, eb⟩ := exists_finite_of_isFin pbf
      have bv : b = (2 : ℝ) ^ bits := by rw [eb] at pbv; exact pbv
      rw [eb] at ok
      cases e : n with
      | finite v hv => rw [e] at ok; exact ⟨trivial, bv ▸ (ok : v ≤ b)⟩
      | posInf => rw [e] at ok; exact ok.elim
      | negInf => exact absurd e n_nn.1
      | nan => rw [e] at ok; exact ok.elim
    obtain ⟨nf, nle⟩ := n_fin
    have n0 : 0 ≤ n.val := n_nn.2 nf
    have args := add_ru_isFin_args M (hn ▸ nf)
    have rho_fin : rho.IsFin := args.2
    have mul_fin := args.1
    have norm_fin : (norm i).IsFin := (mul_ru_isFin_args M mul_fin).1
    have nu0 : 0 ≤ (norm i).val := norm_nn.2 norm_fin
    have rho0 : 0 ≤ rho.val := rho_nn.2 rho_fin
    have n_ge : (norm i).val * 2 ^ s + rho.val ≤ n.val := by
      have a := le_add_ru_val M (hn ▸ nf)
      rw [← hn] at a
      have b := le_mul_ru_val M mul_fin
      rw [psv] at b
      linarith
    have nus : (norm i).val * 2 ^ s ≤ 2 ^ bits := by linarith
    have rhob : rho.val ≤ 2 ^ bits := by
      have := mul_nonneg nu0 pos_s.le
      linarith
    obtain ⟨fin, wsum⟩ := from_n norm_fin
    have w_le : ∀ a < D.n_vals, (|D.h i a| + |D.l i a|) * (2 : ℝ) ^ D.e a ≤ (norm i).val := by
      intro a ha
      have one : D.weighted i a ≤ (norm i).val ^ 2 :=
        (Finset.single_le_sum (f := fun a => D.weighted i a) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 ha)).trans wsum
      have e : D.weighted i a = ((|D.h i a| + |D.l i a|) * (2 : ℝ) ^ D.e a) ^ 2 := rfl
      rw [e] at one
      exact (abs_le_of_sq_le_sq' one nu0).2
    have fits : ∀ a < D.n_vals, D.Fits s bits i a := by
      intro a ha
      have h1 := abs_nonneg (D.h i a)
      have h2 := abs_nonneg (D.l i a)
      have two : (0 : ℝ) < 2 ^ D.e a := by positivity
      have split : ∀ t : ℝ, t ≤ |D.h i a| + |D.l i a| → 0 ≤ t → t * (2 : ℝ) ^ (s + D.e a) ≤ 2 ^ bits := by
        intro t ht t0
        rw [zpow_add₀ two_ne_zero]
        calc t * (2 ^ s * 2 ^ D.e a) = t * 2 ^ D.e a * 2 ^ s := by ring
          _ ≤ (norm i).val * 2 ^ s :=
              mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ht two.le).trans (w_le a ha)) pos_s.le
          _ ≤ 2 ^ bits := nus
      exact ⟨fin a ha, split _ (by linarith) h1, split _ (by linarith) h2⟩
    obtain ⟨-, rsum, rlow⟩ := rho_spec rho_fin
    have dsum : ∑ a ∈ Finset.range D.n_vals, D.distance s i a ^ 2 ≤ rho.val ^ 2 := by
      have maps : ∀ a ∈ Finset.range D.n_vals, (a >>> D.shift) / 512 ∈ Finset.range n_part := fun a ha =>
        Finset.mem_range.2 (parts_enough a (Finset.mem_range.1 ha))
      rw [← Finset.sum_fiberwise_of_maps_to maps]
      refine le_trans (Finset.sum_le_sum fun k hk => ?_) rsum
      exact (((from_integers i hi k (Finset.mem_range.1 hk)).2 ⟨small, fits⟩).2.1 :
        ∑ a ∈ D.block k, D.distance s i a ^ 2 ≤ (partial_ (i * n_part + k)).val)
    have d0 : ∀ a, 0 ≤ D.distance s i a := fun a => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have prod_nn : 0 ≤ rho.val * 2 ^ (-s) := mul_nonneg rho0 pos_m.le
    have rest_eq : M.mul_ru rho (pow2i (-s)) = roundRUVal M.ru M.ru_mem (rho.val * 2 ^ (-s)) := by
      rw [mul_ru_finite M rho_fin pmf, pmv]
    have big : rho.val * 2 ^ (-s) ≤ 2 ^ (604 : ℤ) := by
      refine le_trans (mul_le_mul rhob (zpow_le_zpow_right₀ (by norm_num) (show -s ≤ 480 by omega)) pos_m.le
        pos_b.le) ?_
      rw [← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have rest_fin : (M.mul_ru rho (pow2i (-s))).IsFin := by
      rw [rest_eq]
      have r1 : M.ru (rho.val * 2 ^ (-s)) ≤ 2 ^ (604 : ℤ) :=
        ru_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) big
      have r2 : |M.ru (rho.val * 2 ^ (-s))| ≤ omegaMax := by
        rw [abs_of_nonneg (ru_nonneg M prod_nn)]
        exact r1.trans (two_zpow_le_omegaMax (by norm_num))
      unfold roundRUVal
      rw [dif_pos r2]
      trivial
    have rest_ge : rho.val * 2 ^ (-s) ≤ (M.mul_ru rho (pow2i (-s))).val := by
      have := le_mul_ru_val M rest_fin
      rwa [pmv] at this
    set rest := M.mul_ru rho (pow2i (-s)) with hrest
    have rest0 : 0 ≤ rest.val := prod_nn.trans rest_ge
    have sq_le : (rho.val * 2 ^ (-s)) ^ 2 ≤ rest.val ^ 2 := by
      exact pow_le_pow_left₀ prod_nn rest_ge 2
    have dscaled : ∑ a ∈ Finset.range D.n_vals, (D.distance s i a * (2 : ℝ) ^ (-s)) ^ 2 ≤ rest.val ^ 2 := by
      refine le_trans ?_ sq_le
      simp only [mul_pow]
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right dsum (sq_nonneg _)
    have unscale : ∀ a, (2 : ℝ) ^ (-s - D.e a) * 2 ^ D.e a = 2 ^ (-s) := fun a => by
      rw [← zpow_add₀ two_ne_zero]; ring_nf
    have back : ∀ a, (2 : ℝ) ^ (s + D.e a) * 2 ^ (-s - D.e a) = 1 := fun a => by
      rw [← zpow_add₀ two_ne_zero, show s + D.e a + (-s - D.e a) = 0 by ring, zpow_zero]
    have int_eq : ∀ a, (D.integer s i a : ℝ) =
        (rintZ (D.h i a * (2 : ℝ) ^ (s + D.e a)) : ℝ) + (rintZ (D.l i a * (2 : ℝ) ^ (s + D.e a)) : ℝ) := by
      intro a; simp only [Rows.integer, Int.cast_add]
    have dist_eq : ∀ a, |D.x i a * (2 : ℝ) ^ (s + D.e a) - D.integer s i a| ≤ D.distance s i a := by
      intro a
      unfold Rows.distance Rows.x
      rw [int_eq, add_mul]
      refine le_trans (le_of_eq (congrArg _ ?_)) (abs_add_le _ _)
      ring
    refine ⟨⟨rest_fin, rest0, nf, n0⟩, fits, ?_, dscaled, ?_, pow_le_pow_left₀ n0 nle 2, fun z a ha => ?_,
      fun ne => ?_⟩
    · refine le_trans (Finset.sum_le_sum fun a _ => ?_) dscaled
      have e : (D.x i a - D.integer s i a * (2 : ℝ) ^ (-s - D.e a)) * (2 : ℝ) ^ D.e a =
          (D.x i a * (2 : ℝ) ^ (s + D.e a) - D.integer s i a) * 2 ^ (-s) := by
        rw [← unscale a]
        linear_combination (-(D.x i a * (2 : ℝ) ^ D.e a)) * back a
      rw [e]
      refine sq_le_sq.2 ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (d0 a)]
      exact mul_le_mul_of_nonneg_right (dist_eq a) (abs_nonneg _)
    · have scaled : ∑ a ∈ Finset.range D.n_vals, (|D.x i a| * (2 : ℝ) ^ (s + D.e a)) ^ 2
          ≤ ((norm i).val * 2 ^ s) ^ 2 := by
        have le : ∀ a ∈ Finset.range D.n_vals,
            (|D.x i a| * (2 : ℝ) ^ (s + D.e a)) ^ 2 ≤ D.weighted i a * ((2 : ℝ) ^ s) ^ 2 := by
          intro a _
          have e : D.weighted i a * ((2 : ℝ) ^ s) ^ 2 = ((|D.h i a| + |D.l i a|) * (2 : ℝ) ^ (s + D.e a)) ^ 2 := by
            rw [show D.weighted i a = ((|D.h i a| + |D.l i a|) * (2 : ℝ) ^ D.e a) ^ 2 from rfl,
              zpow_add₀ two_ne_zero]
            ring
          rw [e]
          refine pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (by positivity)) ?_ 2
          exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
        refine le_trans (Finset.sum_le_sum le) ?_
        rw [← Finset.sum_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right wsum (sq_nonneg _)
      have both := sum_add_sq_bound D.n_vals _ _ (mul_nonneg nu0 pos_s.le) rho0 scaled dsum
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) (both.trans
        (pow_le_pow_left₀ (add_nonneg (mul_nonneg nu0 pos_s.le) rho0) n_ge 2))
      have le : |(D.integer s i a : ℝ)| ≤ |D.x i a| * (2 : ℝ) ^ (s + D.e a) + D.distance s i a := by
        have t := abs_sub_abs_le_abs_sub (D.integer s i a : ℝ) (D.x i a * (2 : ℝ) ^ (s + D.e a))
        rw [abs_sub_comm (D.integer s i a : ℝ), abs_mul,
          abs_of_pos (show (0 : ℝ) < 2 ^ (s + D.e a) by positivity)] at t
        have := dist_eq a
        linarith
      refine sq_le_sq.2 (le.trans (le_abs_self _))
    · have rz : rho.val = 0 := by
        have h0 : rho.val * 2 ^ (-s) = 0 := le_antisymm (z ▸ rest_ge) prod_nn
        exact (mul_eq_zero.1 h0).resolve_right pos_m.ne'
      have dz : D.distance s i a = 0 := by
        have one : D.distance s i a ^ 2 ≤ rho.val ^ 2 :=
          (Finset.single_le_sum (f := fun a => D.distance s i a ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_range.2 ha)).trans dsum
        rw [rz] at one
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using one) (sq_nonneg _))
      have := dist_eq a
      rw [dz] at this
      have := abs_nonpos_iff.1 this
      linarith
    · have rne : rho.val ≠ 0 := by
        intro h0
        apply ne
        rw [rest_eq, h0, zero_mul, roundRUVal_eq_self M isFloat64_zero]
        rfl
      refine le_trans ?_ rest_ge
      have e : (2 : ℝ) ^ (-980 : ℤ) = 2 ^ (-500 : ℤ) * 2 ^ (-480 : ℤ) := by
        rw [← zpow_add₀ two_ne_zero]; norm_num
      rw [e]
      exact mul_le_mul (rlow rne) (zpow_le_zpow_right₀ (by norm_num) (show -480 ≤ -s by omega)) (by positivity) rho0

/-! ## `row_integers` -/

/-- `RowIntegerArgs`, lines 315-325, without the arrays; `has_lo`: a low part is given. `chan_stride` counts bytes.
`row_exp i` is what the kernel reads at place `i`. That `row_integers`, `row_rests` and `crt_entries` read the same
number there needs an array of at least `n_rows` places. For `elimination/factor.py:938` nobody supplies this (page,
`row_integers`, Open), and no contract here claims it. -/
structure RowIntegerArgs where
  ld : ℤ
  n_rows : ℕ
  n_inner : ℕ
  inner_padded : ℕ
  row_exp : ℕ → ℤ
  inner_exp : Option (ℕ → ℤ)
  inner_sign : ℤ
  conj : Bool
  quantise : Bool
  chan_stride : ℤ
  no_channels : Bool
  has_lo : Bool

/-- The arrays that `row_integers` reads and writes. -/
structure RowArrays where
  hi : ℤ → Float64Val
  lo : ℤ → Float64Val
  out : ℤ → BitVec 8
  partial_ : ℤ → Float64Val

/-- What one pass of lines 345-364 finds for part `c` of entry `a < n_inner`. -/
structure EntryNumber where
  /-- the integer as a 128-bit word, before the sign for `conj` and before the offset -/
  v : BitVec 128
  /-- `r = RU(|rest_hi| + |rest_lo|)` -/
  size : Float64Val
  /-- the number written to `hi` with `quantise` -/
  hi : Float64Val
  /-- the number written to `lo` with `quantise` -/
  lo : Float64Val

noncomputable def entry_number (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays) (i a c : ℕ) :
    EntryNumber :=
  let ex := g.row_exp i + inner_e 0 g.inner_exp g.inner_sign a
  let scale := pow2i ex
  let inv_scale := pow2i (-ex)
  let at_ : ℤ := i * g.ld + (a * parts cx + c : ℕ)
  let high := nearest_int128 M (m.hi at_) scale
  let low := if g.has_lo then nearest_int128 M (m.lo at_) scale else (0, float64Zero, float64Zero)
  { v := high.1 + low.1
    size := M.add_ru high.2.1.abs low.2.1.abs
    hi := M.mul_rn high.2.2 inv_scale
    lo := M.mul_rn low.2.2 inv_scale }

/-- Lines 342-370: the `W` words of the entries `a0 + e`, `e < 4`: the integer (0 past the length, with the other sign
for the imaginary part under `conj`) plus `2^(32 W - 1)`. -/
noncomputable def entry_words (M : ArithModel) (cx : Bool) (W : ℕ) (g : RowIntegerArgs) (m : RowArrays) (i a0 : ℕ) :
    ℕ → ℕ → ℕ → BitVec 32 :=
  fun e c t =>
    let a := a0 + e
    let v : BitVec 128 :=
      if a < g.n_inner then
        (if c = 1 ∧ g.conj = true then -(entry_number M cx g m i a c).v else (entry_number M cx g m i a c).v)
      else 0
    let v := v + ((1 : BitVec 128) <<< (32 * W - 1))
    (v >>> (32 * t)).setWidth 32

/-- `a0` of line 339: the first of the four entries of segment `seg` for thread `lane` of block `γ`. -/
def first_entry (γ lane seg : ℕ) : ℕ := ((γ * 4 + seg) * 32 + lane) * 4

/-- The segments of the loop; it stops at the first that begins past the padded length. -/
def thread_segments (g : RowIntegerArgs) (γ lane : ℕ) : List ℕ :=
  (List.range 4).filter fun seg => first_entry γ lane seg < g.inner_padded

/-- `rest_sq` of one thread before the warp sum, lines 337-364. -/
noncomputable def thread_rest_sq (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays) (i γ lane : ℕ) :
    Float64Val :=
  (thread_segments g γ lane).foldl (fun sq seg =>
    (List.range 4).foldl (fun sq e =>
      (List.range (parts cx)).foldl (fun sq c =>
        let a := first_entry γ lane seg + e
        if a < g.n_inner then
          let r := (entry_number M cx g m i a c).size
          M.fma_ru r r sq
        else sq) sq) sq) float64Zero

/-- The numbers `(a, c)` below the length that a thread treats. -/
def thread_numbers (cx : Bool) (g : RowIntegerArgs) (γ lane : ℕ) : List (ℕ × ℕ) :=
  (thread_segments g γ lane).flatMap fun seg => (List.range 4).flatMap fun e =>
    if first_entry γ lane seg + e < g.n_inner then
      (List.range (parts cx)).map fun c => (first_entry γ lane seg + e, c)
    else []

noncomputable def thread_hi_writes (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays) (i γ lane : ℕ) :
    List (ℤ × Float64Val) :=
  if g.quantise then
    (thread_numbers cx g γ lane).map fun ac =>
      ((i : ℤ) * g.ld + (ac.1 * parts cx + ac.2 : ℕ), (entry_number M cx g m i ac.1 ac.2).hi)
  else []

noncomputable def thread_lo_writes (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays) (i γ lane : ℕ) :
    List (ℤ × Float64Val) :=
  if g.quantise ∧ g.has_lo then
    (thread_numbers cx g γ lane).map fun ac =>
      ((i : ℤ) * g.ld + (ac.1 * parts cx + ac.2 : ℕ), (entry_number M cx g m i ac.1 ac.2).lo)
  else []

/-- Lines 372-375: the channel words of `emit_residues`, stored as four bytes each, the lowest first. -/
noncomputable def thread_byte_writes (M : ArithModel) (cx : Bool) (W : ℕ) (g : RowIntegerArgs) (basis : ModPlan)
    (m : RowArrays) (i γ lane : ℕ) : List (ℤ × BitVec 8) :=
  if g.no_channels then []
  else
    (thread_segments g γ lane).flatMap fun seg =>
      let a0 := first_entry γ lane seg
      (emit_residues cx W (entry_words M cx W g m i a0) basis (g.chan_stride / 4)).flatMap fun w =>
        (List.range 4).map fun (b : ℕ) => ((i : ℤ) * g.inner_padded + a0 + 4 * w.1 + b, byte w.2 b)

/-- Lines 377-379: thread 0 of the warp writes the sum of the warp. -/
noncomputable def warp_partial_write (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays)
    (i γ grid_y : ℕ) : ℤ × Float64Val :=
  ((i : ℤ) * grid_y + γ, warp_sum_ru M (fun lane => thread_rest_sq M cx g m i γ lane.val) 0)

/-- The warps that have a row: warp `w` of block `(b, γ)` has row `4 b + w`. Listed as `(row, γ)`. -/
def row_warps (n_rows grid_x grid_y : ℕ) : List (ℕ × ℕ) :=
  (List.range grid_x).flatMap fun b => (List.range grid_y).flatMap fun γ =>
    (List.range 4).flatMap fun w => if b * 4 + w < n_rows then [(b * 4 + w, γ)] else []

/-- `row_integers<W, CX>`, lines 330-380, on a grid of `grid_x × grid_y` blocks of 128 threads. -/
noncomputable irreducible_def row_integers (M : ArithModel) (cx : Bool) (W : ℕ) (g : RowIntegerArgs)
    (basis : ModPlan) (grid_x grid_y : ℕ) (before : RowArrays) : Prog RowArrays :=
  Prog.any fun after =>
    let warps := row_warps g.n_rows grid_x grid_y
    Written (warps.flatMap fun w => (List.range 32).flatMap fun lane => thread_hi_writes M cx g before w.1 w.2 lane)
      before.hi after.hi ∧
    Written (warps.flatMap fun w => (List.range 32).flatMap fun lane => thread_lo_writes M cx g before w.1 w.2 lane)
      before.lo after.lo ∧
    Written
      (warps.flatMap fun w => (List.range 32).flatMap fun lane =>
        thread_byte_writes M cx W g basis before w.1 w.2 lane) before.out after.out ∧
    Written (warps.map fun w => warp_partial_write M cx g before w.1 w.2 grid_y) before.partial_ after.partial_

theorem row_integers.exists_result (M : ArithModel) (cx : Bool) (W : ℕ) (g : RowIntegerArgs) (basis : ModPlan)
    (grid_x grid_y : ℕ) (before : RowArrays) : ∃ after, after ∈ row_integers M cx W g basis grid_x grid_y before := by
  rw [row_integers_def]
  obtain ⟨hi, h1⟩ := exists_written ((row_warps g.n_rows grid_x grid_y).flatMap fun w =>
    (List.range 32).flatMap fun lane => thread_hi_writes M cx g before w.1 w.2 lane) before.hi
  obtain ⟨lo, h2⟩ := exists_written ((row_warps g.n_rows grid_x grid_y).flatMap fun w =>
    (List.range 32).flatMap fun lane => thread_lo_writes M cx g before w.1 w.2 lane) before.lo
  obtain ⟨o, h3⟩ := exists_written ((row_warps g.n_rows grid_x grid_y).flatMap fun w =>
    (List.range 32).flatMap fun lane => thread_byte_writes M cx W g basis before w.1 w.2 lane) before.out
  obtain ⟨pa, h4⟩ := exists_written ((row_warps g.n_rows grid_x grid_y).map fun w =>
    warp_partial_write M cx g before w.1 w.2 grid_y) before.partial_
  exact ⟨⟨hi, lo, o, pa⟩, h1, h2, h3, h4⟩

/-- The rows as `row_integers` reads them. -/
def RowIntegerArgs.rows (g : RowIntegerArgs) (cx : Bool) (m : RowArrays) : Rows :=
  { hi := m.hi
    lo := if g.has_lo then some m.lo else none
    ld := g.ld
    n_vals := g.n_inner * parts cx
    shift := if cx then 1 else 0
    inner_exp := g.inner_exp
    inner_sign := g.inner_sign }

/-- What `row_integers` needs about the call (page, `row_integers`, Assumes, without the points on single rows). -/
structure RowCall (cx : Bool) (W : ℕ) (g : RowIntegerArgs) (basis : ModPlan) (root : ℕ → ℕ) (bits : ℤ)
    (grid_x grid_y : ℕ) (before : RowArrays) : Prop where
  padded : 128 ∣ g.inner_padded
  length : g.n_inner ≤ g.inner_padded
  rows_covered : g.n_rows ≤ grid_x * 4
  entries_covered : g.inner_padded ≤ grid_y * 512
  layout : ((g.n_inner * parts cx : ℕ) : ℤ) ≤ g.ld
  exps : ∀ a < (g.rows cx before).n_vals, |(g.rows cx before).e a| ≤ 500
  bits_range : 0 ≤ bits ∧ bits ≤ 124
  words : bits ≤ 32 * (W : ℤ) - 2
  tables : g.no_channels = false → EmitTables cx W basis root
  channel_stride : (4 : ℤ) ∣ g.chan_stride ∧ (g.n_rows : ℤ) * g.inner_padded ≤ g.chan_stride
  channels_apart : ∀ m < basis.n_mod, ∀ m' < basis.n_mod, m ≠ m' →
    basis.chan0 m + n_channels cx (basis.kind m) ≤ basis.chan0 m' ∨
    basis.chan0 m' + n_channels cx (basis.kind m') ≤ basis.chan0 m

/-- The integer of entry `a` whose residues are stored: part 0, or part 1 with the sign of `conj`; 0 past the length. -/
noncomputable def stored_integer (cx : Bool) (g : RowIntegerArgs) (D : Rows) (s : ℤ) (i a c : ℕ) : ℤ :=
  if a < g.n_inner ∧ c < parts cx then
    (if c = 1 ∧ g.conj = true then -D.integer s i (a * parts cx + c) else D.integer s i (a * parts cx + c))
  else 0

/-! ### One word and one entry -/

/-- What `nearest_int128` gives for the number `X = x f`. -/
def WordOk (o : BitVec 128 × Float64Val × Float64Val) (X : ℝ) : Prop :=
  o.1 = BitVec.ofInt 128 (rintZ X) ∧ o.2.1.IsFin ∧ |X - rintZ X| ≤ |o.2.1.val| ∧ |o.2.1.val| ≤ 1 / 2 ∧
    o.2.2.IsFin ∧ o.2.2.val = rintZ X

lemma word_ok (M : ArithModel) {x : Float64Val} {t bits : ℤ} (fin : x.IsFin) (t_low : -1022 ≤ t) (t_high : t ≤ 1023)
    (bits_high : bits ≤ 124) (small : |x.val| * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ bits) :
    WordOk (nearest_int128 M x (pow2i t)) (x.val * (2 : ℝ) ^ t) := by
  obtain ⟨pf, pv⟩ := pow2i_val t_low t_high
  have pos : (0 : ℝ) < 2 ^ t := by positivity
  obtain ⟨h1, h2, -⟩ := nearest_int128.contract M (x := x) (f := pow2i t) (t := t) t_low t_high pf
    (by rw [pv, abs_of_pos pos]) rfl
  have big : |x.val * (pow2i t).val| ≤ 2 ^ 124 := by
    rw [pv, abs_mul, abs_of_pos pos]
    refine small.trans ?_
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  obtain ⟨yf, yb⟩ := h2 fin big
  obtain ⟨-, yv, vv, rf, dist, half, -⟩ := h1 yf yb
  rw [pv] at yv vv dist
  exact ⟨vv, rf, dist, half, yf, yv⟩

/-- Without a low part the code uses 0, 0, 0. -/
lemma word_zero : WordOk (0, float64Zero, float64Zero) 0 := by
  have r : rintZ (0 : ℝ) = 0 := by simpa using rintZ_intCast 0
  refine ⟨?_, trivial, ?_, ?_, trivial, ?_⟩ <;> simp [r, val_float64Zero]

/-- A number that is not negative and at most the whole number `n` is rounded upwards to at most `n`. -/
lemma ru_small (M : ArithModel) {x : ℝ} (x0 : 0 ≤ x) {n : ℕ} (hn : n ≤ 10000) (hx : x ≤ n) :
    (roundRUVal M.ru M.ru_mem x).IsFin ∧ x ≤ (roundRUVal M.ru M.ru_mem x).val ∧
      (roundRUVal M.ru M.ru_mem x).val ≤ n := by
  have fl : IsFloat64Unbounded ((n : ℤ) : ℝ) := isFloat64Unbounded_int (by rw [Nat.abs_cast]; omega)
  rw [Int.cast_natCast] at fl
  have le : M.ru x ≤ n := ru_le_of_le M fl hx
  have om : (n : ℝ) ≤ omegaMax := by
    refine le_omegaMax_of_le_two_zpow (le_trans (show (n : ℝ) ≤ 10000 by exact_mod_cast hn) ?_)
    calc (10000 : ℝ) ≤ 2 ^ (14 : ℤ) := by norm_num
      _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fin : (roundRUVal M.ru M.ru_mem x).IsFin := by
    unfold roundRUVal
    rw [dif_pos (show |M.ru x| ≤ omegaMax by rw [abs_of_nonneg (ru_nonneg M x0)]; exact le.trans om)]
    trivial
  have v := roundRUVal_val M (le_trans (neg_nonpos.2 omegaMax_nonneg) x0) fin
  exact ⟨fin, le_roundRUVal_val M fin, v ▸ le⟩

/-- The size of one entry: at least the two distances, at most 1. -/
lemma size_ok (M : ArithModel) {o p : BitVec 128 × Float64Val × Float64Val} {X Y : ℝ} (ho : WordOk o X)
    (hp : WordOk p Y) :
    (M.add_ru o.2.1.abs p.2.1.abs).IsFin ∧
      |X - rintZ X| + |Y - rintZ Y| ≤ (M.add_ru o.2.1.abs p.2.1.abs).val ∧
      (M.add_ru o.2.1.abs p.2.1.abs).val ≤ 1 := by
  obtain ⟨-, f1, d1, h1, -⟩ := ho
  obtain ⟨-, f2, d2, h2, -⟩ := hp
  rw [add_ru_finite M (isFin_abs_iff.2 f1) (isFin_abs_iff.2 f2), val_abs, val_abs]
  obtain ⟨a, b, c⟩ := ru_small M (x := |o.2.1.val| + |p.2.1.val|) (by positivity) (n := 1) (by norm_num)
    (by push_cast; linarith)
  exact ⟨a, (add_le_add d1 d2).trans b, by simpa using c⟩

/-- A word `y` that holds a whole number, times `2^-t`, is exact. -/
lemma quant_exact (M : ArithModel) {y : Float64Val} {n t : ℤ} (fin : y.IsFin) (val : y.val = n)
    (t_low : -980 ≤ -t) (t_high : -t ≤ 980) (small : |(n : ℝ)| * (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (849 : ℤ)) :
    (M.mul_rn y (pow2i (-t))).IsFin ∧ (M.mul_rn y (pow2i (-t))).val = n * (2 : ℝ) ^ (-t) := by
  obtain ⟨pf, pv⟩ := pow2i_val (e := -t) (by omega) (by omega)
  have pos : (0 : ℝ) < 2 ^ (-t) := by positivity
  have fl : IsFloat64 ((n : ℝ) * 2 ^ (-t)) := by
    have nf : IsFloat64 (n : ℝ) := val ▸ isFloat64_val fin
    refine ⟨?_, ?_⟩
    · rcases scaled_or_tiny (f := 2 ^ (-t)) (t := -t) nf (abs_of_pos pos) with h | h
      · exact h
      · have n0 : n = 0 := by
          by_contra c
          have one : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs c
          rw [abs_mul, abs_of_pos pos] at h
          have low : (2 : ℝ) ^ (-980 : ℤ) ≤ |(n : ℝ)| * 2 ^ (-t) :=
            (zpow_le_zpow_right₀ (by norm_num) t_low).trans (le_mul_of_one_le_left pos.le one)
          have : (2 : ℝ) ^ (-1021 : ℤ) < 2 ^ (-980 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
          linarith
        rw [n0, Int.cast_zero, zero_mul]; exact isFloat64Unbounded_zero
    · rw [abs_mul, abs_of_pos pos]
      exact small.trans (two_zpow_le_omegaMax (by norm_num))
  have eq : y.val * (pow2i (-t)).val = (n : ℝ) * 2 ^ (-t) := by rw [val, pv]
  rw [mul_rn_of_exact M fin pf (eq ▸ fl)]
  exact ⟨trivial, eq⟩

/-- Finite words are at most `2^bits` after scaling; so the two words of position `p = (a, c)` are as they should. -/
lemma entry_ok (M : ArithModel) {cx : Bool} {g : RowIntegerArgs} {m : RowArrays} {i a c p : ℕ} {bits : ℤ}
    (bits_high : bits ≤ 124) (hp : p = a * parts cx + c) (hc : c < parts cx)
    (s_range : |g.row_exp i| ≤ 480) (e_range : |(g.rows cx m).e p| ≤ 500)
    (fits : (g.rows cx m).Fits (g.row_exp i) bits i p) :
    ∃ hw lw : BitVec 128 × Float64Val × Float64Val,
      WordOk hw ((g.rows cx m).h i p * (2 : ℝ) ^ (g.row_exp i + (g.rows cx m).e p)) ∧
      WordOk lw ((g.rows cx m).l i p * (2 : ℝ) ^ (g.row_exp i + (g.rows cx m).e p)) ∧
      entry_number M cx g m i a c =
        { v := hw.1 + lw.1, size := M.add_ru hw.2.1.abs lw.2.1.abs,
          hi := M.mul_rn hw.2.2 (pow2i (-(g.row_exp i + (g.rows cx m).e p))),
          lo := M.mul_rn lw.2.2 (pow2i (-(g.row_exp i + (g.rows cx m).e p))) } := by
  have ex : g.row_exp i + inner_e 0 g.inner_exp g.inner_sign a = g.row_exp i + (g.rows cx m).e p := by
    have shift : p >>> (if cx then 1 else 0) = a >>> 0 := by
      subst hp
      cases cx
      · have : c = 0 := by simp [parts] at hc; omega
        simp [parts, this]
      · have : c < 2 := by simpa [parts] using hc
        simp [parts, Nat.shiftRight_eq_div_pow]; omega
    unfold Rows.e RowIntegerArgs.rows inner_e
    cases g.inner_exp with
    | none => rfl
    | some q => simp only; rw [shift]
  have sb := abs_le.1 s_range
  have eb := abs_le.1 e_range
  set t := g.row_exp i + (g.rows cx m).e p with ht
  have t_low : -1022 ≤ t := by omega
  have t_high : t ≤ 1023 := by omega
  obtain ⟨⟨hfin, lfin⟩, hsmall, lsmall⟩ := fits
  have at_ : ((i : ℤ) * g.ld + ((a * parts cx + c : ℕ) : ℤ)) = (i : ℤ) * g.ld + (p : ℤ) := by rw [hp]
  have hh : (g.rows cx m).h i p = (m.hi ((i : ℤ) * g.ld + p)).val := rfl
  have hf : (m.hi ((i : ℤ) * g.ld + p)).IsFin := hfin
  have wh : WordOk (nearest_int128 M (m.hi (i * g.ld + p)) (pow2i t)) ((g.rows cx m).h i p * (2 : ℝ) ^ t) :=
    word_ok M hf t_low t_high bits_high hsmall
  refine ⟨_, if g.has_lo then nearest_int128 M (m.lo (i * g.ld + p)) (pow2i t) else (0, float64Zero, float64Zero),
    wh, ?_, ?_⟩
  · by_cases lo : g.has_lo = true
    · rw [if_pos lo]
      have low : (g.rows cx m).low i = some (fun a : ℕ => m.lo ((i : ℤ) * g.ld + a)) := by
        unfold Rows.low RowIntegerArgs.rows; simp [lo]
      have lv : (g.rows cx m).l i p = (m.lo ((i : ℤ) * g.ld + p)).val := by
        unfold Rows.l low_val; rw [low]
      rw [lv]
      refine word_ok M (lfin _ low) t_low t_high bits_high ?_
      rw [← lv]; exact lsmall
    · rw [if_neg lo]
      have low : (g.rows cx m).low i = none := by
        unfold Rows.low RowIntegerArgs.rows; simp [lo]
      have lv : (g.rows cx m).l i p = 0 := by
        unfold Rows.l low_val; rw [low]
      rw [lv, zero_mul]
      exact word_zero
  · unfold entry_number
    simp only [ex, at_]

/-! ### The sums upwards -/

/-- A left fold in which every step adds at least `w x` and raises the value by at most `k`. -/
lemma fold_acc {α : Type*} (L : List α) (step : Float64Val → α → Float64Val) (w : α → ℝ) (k : ℕ)
    (one : ∀ x ∈ L, ∀ (sq : Float64Val) (n : ℕ), n + k ≤ 10000 → sq.IsFin → 0 ≤ sq.val → sq.val ≤ n →
      (step sq x).IsFin ∧ 0 ≤ (step sq x).val ∧ sq.val + w x ≤ (step sq x).val ∧ (step sq x).val ≤ (n + k : ℕ))
    (sq : Float64Val) (n : ℕ) (bound : n + k * L.length ≤ 10000) (fin : sq.IsFin) (nn : 0 ≤ sq.val)
    (le : sq.val ≤ n) :
    (L.foldl step sq).IsFin ∧ 0 ≤ (L.foldl step sq).val ∧ sq.val + (L.map w).sum ≤ (L.foldl step sq).val ∧
      (L.foldl step sq).val ≤ (n + k * L.length : ℕ) := by
  induction L generalizing sq n with
  | nil => simpa using ⟨fin, nn, le⟩
  | cons y L ih =>
    rw [List.length_cons, Nat.mul_succ] at bound
    obtain ⟨f1, n1, a1, b1⟩ := one y List.mem_cons_self sq n (by omega) fin nn le
    obtain ⟨f2, n2, a2, b2⟩ := ih (fun x hx => one x (List.mem_cons_of_mem _ hx)) (step sq y) (n + k)
      (by omega) f1 n1 b1
    refine ⟨f2, n2, ?_, ?_⟩
    · rw [List.foldl_cons, List.map_cons, List.sum_cons]; linarith
    · rw [List.foldl_cons, List.length_cons, Nat.mul_succ, show n + (k * L.length + k) = n + k + k * L.length by omega]
      exact b2

/-- A fold that keeps a property keeps it to the end. -/
lemma fold_keep {α β : Type*} (P : β → Prop) (step : β → α → β) (L : List α) (h : ∀ b x, P b → P (step b x)) :
    ∀ b, P b → P (L.foldl step b) := by
  induction L with
  | nil => intro b hb; exact hb
  | cons y L ih => intro b hb; exact ih _ (h b y hb)

lemma thread_nonneg (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays) (i γ lane : ℕ)
    (size : ∀ a c, NonNegOrInf (entry_number M cx g m i a c).size) :
    NonNegOrInf (thread_rest_sq M cx g m i γ lane) := by
  unfold thread_rest_sq
  refine fold_keep NonNegOrInf _ _ (fun sq seg h => ?_) _ nonNegOrInf_zero
  refine fold_keep NonNegOrInf _ _ (fun sq e h => ?_) _ h
  refine fold_keep NonNegOrInf _ _ (fun sq c h => ?_) _ h
  dsimp only
  split_ifs
  · exact nonNegOrInf_fma_ru M (size _ _) (size _ _) h
  · exact h

lemma size_nonneg (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays) (i a c : ℕ) :
    NonNegOrInf (entry_number M cx g m i a c).size :=
  nonNegOrInf_add_ru M (nonNegOrInf_abs _) (nonNegOrInf_abs _)

lemma list_range_sum (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The sum of one thread, if every size below the length is finite and at most 1. -/
lemma thread_bound (M : ArithModel) (cx : Bool) (g : RowIntegerArgs) (m : RowArrays) (i γ lane : ℕ)
    (length : g.n_inner ≤ g.inner_padded)
    (size : ∀ a < g.n_inner, ∀ c < parts cx, (entry_number M cx g m i a c).size.IsFin ∧
      0 ≤ (entry_number M cx g m i a c).size.val ∧ (entry_number M cx g m i a c).size.val ≤ 1) :
    (thread_rest_sq M cx g m i γ lane).IsFin ∧ (thread_rest_sq M cx g m i γ lane).val ≤ (32 : ℕ) ∧
    ∑ seg ∈ Finset.range 4, ∑ e ∈ Finset.range 4, ∑ c ∈ Finset.range (parts cx),
      (if first_entry γ lane seg + e < g.n_inner then
        (entry_number M cx g m i (first_entry γ lane seg + e) c).size.val ^ 2 else 0)
      ≤ (thread_rest_sq M cx g m i γ lane).val := by
  have two : parts cx ≤ 2 := by cases cx <;> simp [parts]
  set F : ℕ → ℕ → ℕ → ℝ := fun seg e c =>
    if first_entry γ lane seg + e < g.n_inner then
      (entry_number M cx g m i (first_entry γ lane seg + e) c).size.val ^ 2 else 0 with hF
  have segs : (thread_segments g γ lane).length ≤ 4 := by
    unfold thread_segments
    exact le_trans (List.length_filter_le _ _) (by simp)
  have main := fold_acc (thread_segments g γ lane)
    (fun sq seg => (List.range 4).foldl (fun sq e => (List.range (parts cx)).foldl (fun sq c =>
      let a := first_entry γ lane seg + e
      if a < g.n_inner then
        let r := (entry_number M cx g m i a c).size
        M.fma_ru r r sq
      else sq) sq) sq)
    (fun seg => ∑ e ∈ Finset.range 4, ∑ c ∈ Finset.range (parts cx), F seg e c) 8
    (fun seg _ sq n hn fin nn le => by
      have mid := fold_acc (List.range 4)
        (fun sq e => (List.range (parts cx)).foldl (fun sq c =>
          let a := first_entry γ lane seg + e
          if a < g.n_inner then
            let r := (entry_number M cx g m i a c).size
            M.fma_ru r r sq
          else sq) sq)
        (fun e => ∑ c ∈ Finset.range (parts cx), F seg e c) 2
        (fun e _ sq n hn fin nn le => by
          have inner := fold_acc (List.range (parts cx))
            (fun sq c =>
              let a := first_entry γ lane seg + e
              if a < g.n_inner then
                let r := (entry_number M cx g m i a c).size
                M.fma_ru r r sq
              else sq)
            (fun c => F seg e c) 1
            (fun c hc sq n hn fin nn le => by
              dsimp only
              by_cases h : first_entry γ lane seg + e < g.n_inner
              · rw [if_pos h]
                obtain ⟨rf, r0, r1⟩ := size _ h c (List.mem_range.1 hc)
                set r := (entry_number M cx g m i (first_entry γ lane seg + e) c).size with hr
                have rr : r.val * r.val ≤ 1 := mul_le_one₀ r1 r0 r1
                have x0 : 0 ≤ r.val * r.val + sq.val := add_nonneg (mul_nonneg r0 r0) nn
                rw [fma_ru_finite M rf rf fin]
                obtain ⟨a, b, d⟩ := ru_small M x0 (n := n + 1) hn (by push_cast; linarith)
                refine ⟨a, x0.trans b, le_trans (le_of_eq ?_) b, d⟩
                have : F seg e c = r.val ^ 2 := by rw [hF]; exact if_pos h
                rw [this]; ring
              · rw [if_neg h]
                have : F seg e c = 0 := by rw [hF]; exact if_neg h
                refine ⟨fin, nn, by rw [this, add_zero], le.trans (by exact_mod_cast Nat.le_add_right n 1)⟩)
            sq n (by rw [List.length_range]; omega) fin nn le
          rw [list_range_sum, List.length_range] at inner
          obtain ⟨a, b, c, d⟩ := inner
          exact ⟨a, b, c, d.trans (by exact_mod_cast (show n + 1 * parts cx ≤ n + 2 by omega))⟩)
        sq n (by rw [List.length_range]; omega) fin nn le
      rw [list_range_sum, List.length_range] at mid
      exact mid)
    float64Zero 0 (by omega) isFin_float64Zero (le_of_eq val_float64Zero.symm) (by simp [val_float64Zero])
  obtain ⟨fin, -, low, up⟩ := main
  refine ⟨fin, up.trans (by exact_mod_cast (show 0 + 8 * (thread_segments g γ lane).length ≤ 32 by omega)), ?_⟩
  rw [val_float64Zero, zero_add] at low
  refine le_trans (le_of_eq ?_) low
  have nodup : (thread_segments g γ lane).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ nodup]
  symm
  refine Finset.sum_subset (fun seg h => ?_) (fun seg hs no => ?_)
  · rw [List.mem_toFinset] at h
    unfold thread_segments at h
    exact Finset.mem_range.2 (List.mem_range.1 (List.mem_of_mem_filter h))
  · have past : ¬first_entry γ lane seg < g.inner_padded := by
      intro c
      apply no
      rw [List.mem_toFinset]
      unfold thread_segments
      rw [List.mem_filter]
      exact ⟨List.mem_range.2 (Finset.mem_range.1 hs), by simpa using c⟩
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun c _ => ?_
    exact if_neg (by omega)

/-! ### The warp sum -/

lemma warp_finite (M : ArithModel) (x : Fin 32 → Float64Val)
    (h : ∀ k, (x k).IsFin ∧ 0 ≤ (x k).val ∧ (x k).val ≤ (32 : ℕ)) (k : Fin 32) : (warp_sum_ru M x k).IsFin := by
  have round : ∀ (s : Fin 32 → Float64Val) (stride : Fin 32) (N : ℕ), N + N ≤ 10000 →
      (∀ k, (s k).IsFin ∧ 0 ≤ (s k).val ∧ (s k).val ≤ N) → ∀ k,
      (M.add_ru (s k) (Assume.cuda.shfl_xor s stride k)).IsFin ∧
      0 ≤ (M.add_ru (s k) (Assume.cuda.shfl_xor s stride k)).val ∧
      (M.add_ru (s k) (Assume.cuda.shfl_xor s stride k)).val ≤ (N + N : ℕ) := by
    intro s stride N hN hs k
    obtain ⟨f1, n1, b1⟩ := hs k
    obtain ⟨f2, n2, b2⟩ := hs (k ^^^ stride)
    change (M.add_ru (s k) (s (k ^^^ stride))).IsFin ∧ 0 ≤ (M.add_ru (s k) (s (k ^^^ stride))).val ∧
      (M.add_ru (s k) (s (k ^^^ stride))).val ≤ (N + N : ℕ)
    rw [add_ru_finite M f1 f2]
    obtain ⟨a, b, c⟩ := ru_small M (add_nonneg n1 n2) (n := N + N) hN (by push_cast; linarith)
    exact ⟨a, (add_nonneg n1 n2).trans b, c⟩
  have r16 := round x 16 32 (by norm_num) h
  have r8 := round _ 8 _ (by norm_num) r16
  have r4 := round _ 4 _ (by norm_num) r8
  have r2 := round _ 2 _ (by norm_num) r4
  have r1 := round _ 1 _ (by norm_num) r2
  rw [warp_sum_ru_def]
  exact (r1 k).1

/-- The entries of one block and part are all visited by the warp. -/
lemma block_sum (cx : Bool) (g : RowIntegerArgs) (B : Finset ℕ) (k : ℕ) (d : ℕ → ℝ) (F : ℕ → ℕ → ℕ → ℕ → ℝ)
    (F0 : ∀ lane seg e c, 0 ≤ F lane seg e c)
    (inB : ∀ p ∈ B, p < g.n_inner * parts cx ∧ (p / parts cx) / 512 = k)
    (le : ∀ lane seg e c p, p ∈ B → c < parts cx → p = (first_entry k lane seg + e) * parts cx + c →
      d p ≤ F lane seg e c) :
    ∑ p ∈ B, d p ≤ ∑ lane ∈ Finset.range 32, ∑ seg ∈ Finset.range 4, ∑ e ∈ Finset.range 4,
      ∑ c ∈ Finset.range (parts cx), F lane seg e c := by
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  set ψ : ℕ → ℕ × ℕ × ℕ × ℕ := fun p =>
    ((p / parts cx) % 128 / 4, (p / parts cx) % 512 / 128, (p / parts cx) % 4, p % parts cx) with hψ
  have back : ∀ p ∈ B, p = (first_entry k (ψ p).1 (ψ p).2.1 + (ψ p).2.2.1) * parts cx + (ψ p).2.2.2 := by
    intro p hp
    have h := (inB p hp).2
    have e : first_entry k (ψ p).1 (ψ p).2.1 + (ψ p).2.2.1 = p / parts cx := by
      simp only [hψ, first_entry]; omega
    rw [e]
    simp only [hψ]
    rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have inj : Set.InjOn ψ B := by
    intro a ha b hb h
    rw [back a ha, back b hb, h]
  set T := Finset.range 32 ×ˢ (Finset.range 4 ×ˢ (Finset.range 4 ×ˢ Finset.range (parts cx))) with hT
  have sum : ∑ lane ∈ Finset.range 32, ∑ seg ∈ Finset.range 4, ∑ e ∈ Finset.range 4,
      ∑ c ∈ Finset.range (parts cx), F lane seg e c = ∑ t ∈ T, F t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    rw [hT]; simp only [Finset.sum_product]
  rw [sum]
  have maps : B.image ψ ⊆ T := by
    intro t ht
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ht
    simp only [hT, hψ, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, by omega, by omega, Nat.mod_lt _ P0⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg maps fun t _ _ => F0 _ _ _ _)
  rw [Finset.sum_image inj]
  refine Finset.sum_le_sum fun p hp => ?_
  exact le _ _ _ _ p hp (Nat.mod_lt _ P0) (back p hp)

/-! ### Which thread writes where -/

lemma mem_warps {n_rows grid_x grid_y i γ : ℕ} (cover : n_rows ≤ grid_x * 4) :
    (i, γ) ∈ row_warps n_rows grid_x grid_y ↔ i < n_rows ∧ γ < grid_y := by
  unfold row_warps
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨b, -, γ', hγ, w, -, h⟩
    split_ifs at h with c
    · rw [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨c, hγ⟩
    · simp at h
  · rintro ⟨hi, hγ⟩
    refine ⟨i / 4, by omega, γ, hγ, i % 4, by omega, ?_⟩
    have e : i / 4 * 4 + i % 4 = i := by omega
    rw [e, if_pos hi]
    exact List.mem_singleton.2 rfl

lemma mem_thread_numbers {cx : Bool} {g : RowIntegerArgs} {γ lane a c : ℕ} :
    (a, c) ∈ thread_numbers cx g γ lane ↔ ∃ seg < 4, first_entry γ lane seg < g.inner_padded ∧
      ∃ e < 4, first_entry γ lane seg + e < g.n_inner ∧ a = first_entry γ lane seg + e ∧ c < parts cx := by
  unfold thread_numbers thread_segments
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨seg, ⟨hs, hp⟩, e, he, h⟩
    split_ifs at h with q
    · rw [List.mem_map] at h
      obtain ⟨c', hc, h⟩ := h
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨seg, hs, hp, e, he, q, rfl, List.mem_range.1 hc⟩
    · simp at h
  · rintro ⟨seg, hs, hp, e, he, q, rfl, hc⟩
    refine ⟨seg, ⟨hs, hp⟩, e, he, ?_⟩
    rw [if_pos q, List.mem_map]
    exact ⟨c, List.mem_range.2 hc, rfl⟩

/-- The writes of `hi` or `lo` with `quantise`: the place of position `p` of row `i` holds the number of that
position. -/
lemma written_position {cx : Bool} {g : RowIntegerArgs} {grid_x grid_y : ℕ} (f : ℕ → ℕ → ℕ → Float64Val)
    {before after : ℤ → Float64Val}
    (w : Written ((row_warps g.n_rows grid_x grid_y).flatMap fun w => (List.range 32).flatMap fun lane =>
      (thread_numbers cx g w.2 lane).map fun ac => ((w.1 : ℤ) * g.ld + (ac.1 * parts cx + ac.2 : ℕ), f w.1 ac.1 ac.2))
      before after)
    (cover : g.n_rows ≤ grid_x * 4) (length : g.n_inner ≤ g.inner_padded) (entries : g.inner_padded ≤ grid_y * 512)
    (layout : ((g.n_inner * parts cx : ℕ) : ℤ) ≤ g.ld) {i p : ℕ} (hi : i < g.n_rows) (hp : p < g.n_inner * parts cx) :
    after (i * g.ld + p) = f i (p / parts cx) (p % parts cx) := by
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  have pa : p / parts cx < g.n_inner := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have pc : p % parts cx < parts cx := Nat.mod_lt _ P0
  have pe : p / parts cx * parts cx + p % parts cx = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  generalize ha : p / parts cx = a at pa pe ⊢
  refine w.eq ?_ ?_
  · rw [List.mem_flatMap]
    refine ⟨(i, a / 512), (mem_warps cover).2 ⟨hi, by omega⟩, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a % 128 / 4, List.mem_range.2 (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨(a, p % parts cx), mem_thread_numbers.2 ?_, by rw [pe]⟩
    have e : first_entry (a / 512) (a % 128 / 4) (a % 512 / 128) + a % 4 = a := by unfold first_entry; omega
    have lt1 : first_entry (a / 512) (a % 128 / 4) (a % 512 / 128) < g.inner_padded :=
      lt_of_le_of_lt (le_of_le_of_eq (Nat.le_add_right _ (a % 4)) e) (lt_of_lt_of_le pa length)
    have lt2 : first_entry (a / 512) (a % 128 / 4) (a % 512 / 128) + a % 4 < g.n_inner := lt_of_eq_of_lt e pa
    exact ⟨a % 512 / 128, by omega, lt1, a % 4, by omega, lt2, e.symm, pc⟩
  · intro v hv
    rw [List.mem_flatMap] at hv
    obtain ⟨⟨i', γ⟩, -, hv⟩ := hv
    rw [List.mem_flatMap] at hv
    obtain ⟨lane, -, hv⟩ := hv
    rw [List.mem_map] at hv
    obtain ⟨⟨a', c'⟩, hn, hv⟩ := hv
    rw [Prod.mk.injEq] at hv
    obtain ⟨addr, rfl⟩ := hv
    obtain ⟨seg, -, -, e, -, hq, ea, hc'⟩ := mem_thread_numbers.1 hn
    rw [← ea] at hq
    have small : a' * parts cx + c' < g.n_inner * parts cx := by
      calc a' * parts cx + c' < a' * parts cx + parts cx := by omega
        _ = (a' + 1) * parts cx := by ring
        _ ≤ g.n_inner * parts cx := Nat.mul_le_mul_right _ hq
    have both : i' = i ∧ a' * parts cx + c' = p := by
      have h1 : ((a' * parts cx + c' : ℕ) : ℤ) < g.ld := lt_of_lt_of_le (by exact_mod_cast small) layout
      have h2 : (p : ℤ) < g.ld := lt_of_lt_of_le (by exact_mod_cast hp) layout
      have h3 := Int.natCast_nonneg (a' * parts cx + c')
      have h4 := Int.natCast_nonneg p
      have L0 : 0 < g.ld := lt_of_le_of_lt h4 h2
      have q : ∀ (j : ℕ) (r : ℤ), 0 ≤ r → r < g.ld → ((j : ℤ) * g.ld + r) / g.ld = j ∧ ((j : ℤ) * g.ld + r) % g.ld = r := by
        intro j r r0 r1
        constructor
        · rw [Int.add_comm, Int.add_mul_ediv_right _ _ L0.ne', Int.ediv_eq_zero_of_lt r0 r1, zero_add]
        · rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt r0 r1]
      have A := q i' _ h3 h1
      have B := q i _ h4 h2
      rw [addr] at A
      exact ⟨by exact_mod_cast A.1.symm.trans B.1, by exact_mod_cast A.2.symm.trans B.2⟩
    obtain ⟨rfl, eq⟩ := both
    have : a' = a := by
      rw [← ha, ← eq, Nat.mul_comm, Nat.mul_add_div P0, Nat.div_eq_of_lt hc', Nat.add_zero]
    have : c' = p % parts cx := by
      rw [← eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
    congr 1

/-- The place of row `i`, part `k`, of `partial` holds the warp sum of that row and part. -/
lemma written_partial (M : ArithModel) {cx : Bool} {g : RowIntegerArgs} {m : RowArrays} {grid_x grid_y : ℕ}
    {after : ℤ → Float64Val}
    (w : Written ((row_warps g.n_rows grid_x grid_y).map fun w => warp_partial_write M cx g m w.1 w.2 grid_y)
      m.partial_ after) (cover : g.n_rows ≤ grid_x * 4) {i k : ℕ} (hi : i < g.n_rows) (hk : k < grid_y) :
    after (i * grid_y + k) = warp_sum_ru M (fun lane => thread_rest_sq M cx g m i k lane.val) 0 := by
  refine w.eq ?_ ?_
  · rw [List.mem_map]
    exact ⟨(i, k), (mem_warps cover).2 ⟨hi, hk⟩, rfl⟩
  · intro v hv
    rw [List.mem_map] at hv
    obtain ⟨⟨i', γ⟩, hw, hv⟩ := hv
    have hγ := ((mem_warps cover).1 hw).2
    unfold warp_partial_write at hv
    rw [Prod.mk.injEq] at hv
    obtain ⟨addr, rfl⟩ := hv
    dsimp only at addr
    have q : ∀ (j r : ℕ), r < grid_y → (j * grid_y + r) / grid_y = j ∧ (j * grid_y + r) % grid_y = r := by
      intro j r h
      have G : 0 < grid_y := by omega
      constructor
      · rw [Nat.mul_comm, Nat.mul_add_div G, Nat.div_eq_of_lt h, Nat.add_zero]
      · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    have addr' : i' * grid_y + γ = i * grid_y + k := by exact_mod_cast addr
    have A := q i' γ hγ
    have B := q i k hk
    rw [addr'] at A
    obtain rfl : i' = i := A.1.symm.trans B.1
    obtain rfl : γ = k := A.2.symm.trans B.2
    rfl

/-! ### The integers in the words -/

/-- The `W` words to the base `2^32` of a number `v` have the value `v mod 2^(32 W)`. -/
lemma words_value (n W : ℕ) :
    ∑ t ∈ Finset.range W, (n / 2 ^ (32 * t) % 2 ^ 32) * 2 ^ (32 * t) = n % 2 ^ (32 * W) := by
  induction W with
  | zero => simp [Nat.mod_one]
  | succ W ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_add, Nat.mul_one, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (32 * W))]

/-- The words of `v = z + 2^(32 W - 1)` give back `z`. -/
lemma word_int_of {W : ℕ} (W1 : 1 ≤ W) (W4 : W ≤ 4) {z : ℤ} (low : -(2 : ℤ) ^ (32 * W - 2) ≤ z)
    (high : z ≤ (2 : ℤ) ^ (32 * W - 2)) {w : ℕ → BitVec 32}
    (hw : ∀ t < W, w t = ((BitVec.ofInt 128 z + ((1 : BitVec 128) <<< (32 * W - 1))) >>> (32 * t)).setWidth 32) :
    word_int W w = z := by
  have half : (2 : ℤ) ^ (32 * W - 1) = 2 * 2 ^ (32 * W - 2) := by
    rw [← pow_succ', show 32 * W - 2 + 1 = 32 * W - 1 by omega]
  have full : (2 : ℤ) ^ (32 * W) = 2 * 2 ^ (32 * W - 1) := by
    rw [← pow_succ', show 32 * W - 1 + 1 = 32 * W by omega]
  have pos : (0 : ℤ) < 2 ^ (32 * W - 2) := by positivity
  have top : (2 : ℤ) ^ (32 * W) ≤ 2 ^ 128 := pow_le_pow_right₀ (by norm_num) (by omega)
  set y : ℤ := z + 2 ^ (32 * W - 1) with hy
  have y0 : 0 ≤ y := by omega
  have y1 : y < 2 ^ (32 * W) := by omega
  have one : (1 : BitVec 128) <<< (32 * W - 1) = BitVec.ofInt 128 (2 ^ (32 * W - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have lt : 2 ^ (32 * W - 1) < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have cast : (2 : ℤ) ^ (32 * W - 1) = ((2 ^ (32 * W - 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [BitVec.toNat_shiftLeft, cast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp
  have v : (BitVec.ofInt 128 z + ((1 : BitVec 128) <<< (32 * W - 1))).toNat = y.toNat := by
    rw [one, ← BitVec.ofInt_add, ← hy, BitVec.toNat_ofInt,
      Int.emod_eq_of_lt y0 (lt_of_lt_of_le y1 (by exact_mod_cast top))]
  have yn : y.toNat < 2 ^ (32 * W) := by
    have : ((y.toNat : ℕ) : ℤ) < ((2 ^ (32 * W) : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg y0]; push_cast; exact y1
    exact_mod_cast this
  have sum : ∑ t ∈ Finset.range W, (w t).toNat * 2 ^ (32 * t) = y.toNat := by
    have each : ∀ t ∈ Finset.range W, (w t).toNat * 2 ^ (32 * t) = (y.toNat / 2 ^ (32 * t) % 2 ^ 32) * 2 ^ (32 * t) := by
      intro t ht
      rw [hw t (Finset.mem_range.1 ht), BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, v,
        Nat.shiftRight_eq_div_pow]
    rw [Finset.sum_congr rfl each, words_value, Nat.mod_eq_of_lt yn]
  have cast : (∑ t ∈ Finset.range W, ((w t).toNat : ℤ) * 2 ^ (32 * t)) = y := by
    rw [← Int.toNat_of_nonneg y0, ← sum]; push_cast; rfl
  unfold word_int
  rw [cast, hy]; ring

/-! ### The contract -/

/-- A byte place of row `i` holds the byte of the word that the thread of its four entries forms. No assumption on the
numbers of the row. -/
lemma byte_at (M : ArithModel) {cx : Bool} {W : ℕ} {g : RowIntegerArgs} {basis : ModPlan} {root : ℕ → ℕ} {bits : ℤ}
    {grid_x grid_y : ℕ} {before : RowArrays} {after : ℤ → BitVec 8}
    (call : RowCall cx W g basis root bits grid_x grid_y before)
    (wout : Written ((row_warps g.n_rows grid_x grid_y).flatMap fun w => (List.range 32).flatMap fun lane =>
      thread_byte_writes M cx W g basis before w.1 w.2 lane) before.out after)
    (channels : g.no_channels = false) {i a m c : ℕ} (hi : i < g.n_rows) (ha : a < g.inner_padded)
    (hm : m < basis.n_mod) (hc : c < n_channels cx (basis.kind m)) {word : ℕ → ℕ → BitVec 32}
    (list : emit_residues cx W (entry_words M cx W g before i (a - a % 4)) basis (g.chan_stride / 4) =
      (List.range basis.n_mod).flatMap (fun m => (List.range (n_channels cx (basis.kind m))).map fun c =>
        (((basis.chan0 m + c : ℕ) : ℤ) * (g.chan_stride / 4), word m c))) :
    after (((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a) = byte (word m c) (a % 4) := by
  have tables := call.tables channels
  set P := g.inner_padded with hP
  set S := g.chan_stride with hS
  have S4 : S / 4 * 4 = S := Int.ediv_mul_cancel call.channel_stride.1
  have P4 : 4 ∣ P := dvd_trans (by norm_num) call.padded
  -- the words of the four entries from `a0` on
  have words := fun i0 a0 : ℕ => emit_residues.contract (chan_stride := S / 4)
    (words := entry_words M cx W g before i0 a0) tables
  -- the value of every write to the place
  have value : ∀ v, (((basis.chan0 m + c : ℕ) : ℤ) * S + i * P + a, v) ∈
      (row_warps g.n_rows grid_x grid_y).flatMap (fun w => (List.range 32).flatMap fun lane =>
        thread_byte_writes M cx W g basis before w.1 w.2 lane) →
      v = byte (word m c) (a % 4) := by
    intro v hv
    rw [List.mem_flatMap] at hv
    obtain ⟨⟨i', γ⟩, hw, hv⟩ := hv
    rw [List.mem_flatMap] at hv
    obtain ⟨lane, -, hv⟩ := hv
    unfold thread_byte_writes at hv
    rw [channels, if_neg Bool.false_ne_true, List.mem_flatMap] at hv
    obtain ⟨seg, hseg, hv⟩ := hv
    dsimp only at hv
    rw [List.mem_flatMap] at hv
    obtain ⟨w, hw', hv⟩ := hv
    rw [List.mem_map] at hv
    obtain ⟨b, hb, hv⟩ := hv
    rw [List.mem_range] at hb
    rw [Prod.mk.injEq] at hv
    obtain ⟨addr, rfl⟩ := hv
    have i'_lt := ((mem_warps call.rows_covered).1 hw).1
    have a0_lt : first_entry γ lane seg < P := by
      unfold thread_segments at hseg
      rw [List.mem_filter] at hseg
      simpa using hseg.2
    set a0 := first_entry γ lane seg with ha0
    have a04 : 4 ∣ a0 := ⟨(γ * 4 + seg) * 32 + lane, by rw [ha0, first_entry, Nat.mul_comm]⟩
    obtain ⟨word', list', -⟩ := words i' a0
    rw [← hS, list', List.mem_flatMap] at hw'
    obtain ⟨m', hm', hw'⟩ := hw'
    rw [List.mem_map] at hw'
    obtain ⟨c', hc', rfl⟩ := hw'
    rw [List.mem_range] at hm' hc'
    dsimp only at addr ⊢
    have addr' : ((basis.chan0 m' + c' : ℕ) : ℤ) * S + ((i' * P + (a0 + b) : ℕ) : ℤ) =
        ((basis.chan0 m + c : ℕ) : ℤ) * S + ((i * P + a : ℕ) : ℤ) := by
      push_cast at addr ⊢
      linear_combination addr - ((basis.chan0 m' : ℤ) + c') * S4
    have inP : a0 + b < P := by omega
    have inS : ∀ (j x : ℕ), j < g.n_rows → x < P → ((j * P + x : ℕ) : ℤ) < S := by
      intro j x hj hx
      have h1 : j * P + x < g.n_rows * P :=
        calc j * P + x < j * P + P := by omega
          _ = (j + 1) * P := by ring
          _ ≤ g.n_rows * P := Nat.mul_le_mul_right _ hj
      exact lt_of_lt_of_le (by exact_mod_cast h1) call.channel_stride.2
    have r1 := inS i' _ i'_lt inP
    have r2 := inS i a hi ha
    have r10 := Int.natCast_nonneg (i' * P + (a0 + b))
    have r20 := Int.natCast_nonneg (i * P + a)
    have S0 : 0 < S := lt_of_le_of_lt r20 r2
    have q : ∀ (j r : ℤ), 0 ≤ r → r < S → (j * S + r) / S = j ∧ (j * S + r) % S = r := by
      intro j r h0 h1
      constructor
      · rw [Int.add_comm, Int.add_mul_ediv_right _ _ S0.ne', Int.ediv_eq_zero_of_lt h0 h1, zero_add]
      · rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
    have A := q ((basis.chan0 m' + c' : ℕ) : ℤ) _ r10 r1
    have B := q ((basis.chan0 m + c : ℕ) : ℤ) _ r20 r2
    rw [addr'] at A
    have chan : basis.chan0 m' + c' = basis.chan0 m + c := by exact_mod_cast A.1.symm.trans B.1
    have rest : i' * P + (a0 + b) = i * P + a := by exact_mod_cast A.2.symm.trans B.2
    have Pos : 0 < P := by omega
    have d : ∀ (j x : ℕ), x < P → (j * P + x) / P = j ∧ (j * P + x) % P = x := by
      intro j x h
      constructor
      · rw [Nat.mul_comm, Nat.mul_add_div Pos, Nat.div_eq_of_lt h, Nat.add_zero]
      · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    have C := d i' _ inP
    have E := d i a ha
    rw [rest] at C
    obtain rfl : i' = i := C.1.symm.trans E.1
    have low : a0 + b = a := C.2.symm.trans E.2
    have ea : a0 = a - a % 4 := by omega
    have eb : b = a % 4 := by omega
    have em : m' = m := by
      by_contra ne
      rcases call.channels_apart m' hm' m hm ne with h | h <;> omega
    subst em
    have ec : c' = c := by omega
    subst ec
    have same : word' m' c' = word m' c' := by
      rw [ea] at list'
      rw [list] at list'
      have mem : (((basis.chan0 m' + c' : ℕ) : ℤ) * (S / 4), word' m' c') ∈
          (List.range basis.n_mod).flatMap (fun m => (List.range (n_channels cx (basis.kind m))).map fun c =>
            (((basis.chan0 m + c : ℕ) : ℤ) * (S / 4), word' m c)) :=
        List.mem_flatMap.2 ⟨m', List.mem_range.2 hm', List.mem_map.2 ⟨c', List.mem_range.2 hc', rfl⟩⟩
      rw [← list', List.mem_flatMap] at mem
      obtain ⟨m2, hm2, mem⟩ := mem
      rw [List.mem_map] at mem
      obtain ⟨c2, hc2, mem⟩ := mem
      rw [List.mem_range] at hm2 hc2
      rw [Prod.mk.injEq] at mem
      obtain ⟨pos, val⟩ := mem
      have S40 : S / 4 ≠ 0 := by
        intro z; rw [z, zero_mul] at S4; omega
      have chan2 : basis.chan0 m2 + c2 = basis.chan0 m' + c' := by
        exact_mod_cast mul_right_cancel₀ S40 pos
      have e2 : m2 = m' := by
        by_contra ne
        rcases call.channels_apart m2 hm2 m' hm' ne with h | h <;> omega
      subst e2
      have : c2 = c' := by omega
      subst this
      exact val.symm
    rw [same, eb]
  have written : (((basis.chan0 m + c : ℕ) : ℤ) * S + i * P + a, byte (word m c) (a % 4)) ∈
      (row_warps g.n_rows grid_x grid_y).flatMap (fun w => (List.range 32).flatMap fun lane =>
        thread_byte_writes M cx W g basis before w.1 w.2 lane) := by
    have entries := call.entries_covered
    rw [← hP] at entries
    have e : first_entry (a / 512) (a % 128 / 4) (a % 512 / 128) = a - a % 4 := by unfold first_entry; omega
    rw [List.mem_flatMap]
    refine ⟨(i, a / 512), (mem_warps call.rows_covered).2 ⟨hi, by omega⟩, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨a % 128 / 4, List.mem_range.2 (by omega), ?_⟩
    unfold thread_byte_writes
    rw [channels, if_neg Bool.false_ne_true, List.mem_flatMap]
    refine ⟨a % 512 / 128, ?_, ?_⟩
    · unfold thread_segments
      rw [List.mem_filter]
      refine ⟨List.mem_range.2 (by omega), ?_⟩
      rw [e, ← hP, decide_eq_true_eq]; omega
    · dsimp only
      rw [e, List.mem_flatMap]
      refine ⟨(((basis.chan0 m + c : ℕ) : ℤ) * (S / 4), word m c), ?_, ?_⟩
      · rw [← hS, list]
        exact List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩⟩
      · rw [List.mem_map]
        refine ⟨a % 4, List.mem_range.2 (by omega), ?_⟩
        rw [Prod.mk.injEq]
        refine ⟨?_, rfl⟩
        have e4 : ((a - a % 4 : ℕ) : ℤ) + ((a % 4 : ℕ) : ℤ) = (a : ℤ) := by
          exact_mod_cast Nat.sub_add_cancel (Nat.mod_le a 4)
        rw [← hP]
        push_cast at e4 ⊢
        linear_combination e4 + ((basis.chan0 m : ℤ) + c) * S4
  exact wout.eq written value

/-- Page, `row_integers`, Concludes. Conclusion 1 is `PartialOk`. Conclusion 2 (the bytes) also needs `|N_a| ≤ 2^bits`,
which `row_rests` gives afterwards (its conclusion 4). Conclusion 3 (`quantise`) also needs `s_i ≥ bits - 349`, which
`store_row_norm` gives. The last clauses: nothing else is written. -/
theorem row_integers.contract (M : ArithModel) {cx : Bool} {W : ℕ} {g : RowIntegerArgs} {basis : ModPlan}
    {root : ℕ → ℕ} {bits : ℤ} {grid_x grid_y : ℕ} {before after : RowArrays}
    (call : RowCall cx W g basis root bits grid_x grid_y before)
    (run : after ∈ row_integers M cx W g basis grid_x grid_y before) :
    let D := g.rows cx before
    (∀ i < g.n_rows, ∀ k < grid_y, PartialOk D (g.row_exp i) bits i k (after.partial_ (i * grid_y + k))) ∧
    (∀ i < g.n_rows, |g.row_exp i| ≤ 480 → (∀ p < D.n_vals, D.Fits (g.row_exp i) bits i p) →
      (g.no_channels = false → (∀ p < D.n_vals, |(D.integer (g.row_exp i) i p : ℝ)| ≤ (2 : ℝ) ^ bits) →
        ∀ a < g.inner_padded, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
          ResidueByte (basis.modulus m)
            (residue_target cx (basis.kind m) (root m) c
              (stored_integer cx g D (g.row_exp i) i a 0) (stored_integer cx g D (g.row_exp i) i a 1))
            (after.out (((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a))) ∧
      (g.quantise = true → bits - 349 ≤ g.row_exp i → ∀ p < D.n_vals,
        let ex := g.row_exp i + D.e p
        (after.hi (i * g.ld + p)).IsFin ∧
        (after.hi (i * g.ld + p)).val = rintZ (D.h i p * (2 : ℝ) ^ ex) * (2 : ℝ) ^ (-ex) ∧
        (g.has_lo = true → (after.lo (i * g.ld + p)).IsFin ∧
          (after.lo (i * g.ld + p)).val = rintZ (D.l i p * (2 : ℝ) ^ ex) * (2 : ℝ) ^ (-ex)) ∧
        (g.rows cx after).integer (g.row_exp i) i p = D.integer (g.row_exp i) i p ∧
        (g.rows cx after).distance (g.row_exp i) i p = 0)) ∧
    (g.quantise = false → after.hi = before.hi ∧ after.lo = before.lo) ∧
    (g.has_lo = false → after.lo = before.lo) ∧
    (g.no_channels = true → after.out = before.out) ∧
    (∀ x, (∀ i < g.n_rows, ∀ p < D.n_vals, x ≠ i * g.ld + p) → after.hi x = before.hi x ∧ after.lo x = before.lo x) ∧
    (∀ x, (∀ i < g.n_rows, ∀ a < g.inner_padded, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
      x ≠ ((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a) → after.out x = before.out x) ∧
    (∀ x, (∀ i < g.n_rows, ∀ k < grid_y, x ≠ (i : ℤ) * grid_y + k) → after.partial_ x = before.partial_ x) := by
  intro D
  rw [row_integers_def] at run
  obtain ⟨whi, wlo, wout, wpart⟩ := run
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  have nv : D.n_vals = g.n_inner * parts cx := rfl
  have split : ∀ p < g.n_inner * parts cx, p / parts cx < g.n_inner ∧ p % parts cx < parts cx ∧
      p = p / parts cx * parts cx + p % parts cx := fun p hp =>
    ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ P0,
      by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm⟩
  have joined : ∀ a < g.n_inner, ∀ c < parts cx, a * parts cx + c < g.n_inner * parts cx := fun a ha c hc =>
    calc a * parts cx + c < a * parts cx + parts cx := by omega
      _ = (a + 1) * parts cx := by ring
      _ ≤ g.n_inner * parts cx := Nat.mul_le_mul_right _ ha
  have bits_high := call.bits_range.2
  -- every entry of a row that fits
  have entry : ∀ i, |g.row_exp i| ≤ 480 → (∀ p < D.n_vals, D.Fits (g.row_exp i) bits i p) →
      ∀ a < g.n_inner, ∀ c < parts cx, ∃ hw lw : BitVec 128 × Float64Val × Float64Val,
        WordOk hw (D.h i (a * parts cx + c) * (2 : ℝ) ^ (g.row_exp i + D.e (a * parts cx + c))) ∧
        WordOk lw (D.l i (a * parts cx + c) * (2 : ℝ) ^ (g.row_exp i + D.e (a * parts cx + c))) ∧
        entry_number M cx g before i a c =
          { v := hw.1 + lw.1, size := M.add_ru hw.2.1.abs lw.2.1.abs,
            hi := M.mul_rn hw.2.2 (pow2i (-(g.row_exp i + D.e (a * parts cx + c)))),
            lo := M.mul_rn lw.2.2 (pow2i (-(g.row_exp i + D.e (a * parts cx + c)))) } := by
    intro i s_range fits a ha c hc
    have hp := joined a ha c hc
    exact entry_ok M bits_high rfl hc s_range (call.exps _ hp) (fits _ hp)
  have partial_at : ∀ i < g.n_rows, ∀ k < grid_y, after.partial_ (i * grid_y + k) =
      warp_sum_ru M (fun lane => thread_rest_sq M cx g before i k lane.val) 0 := fun i hi k hk =>
    written_partial M wpart call.rows_covered hi hk
  have position := fun (f : ℕ → ℕ → ℕ → Float64Val) (b a : ℤ → Float64Val) w {i p : ℕ} (hi : i < g.n_rows)
      (hp : p < g.n_inner * parts cx) =>
    written_position (cx := cx) (g := g) (grid_x := grid_x) (grid_y := grid_y) f (before := b) (after := a) w
      call.rows_covered call.length call.entries_covered call.layout hi hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the partial sums
  · intro i hi k hk
    rw [partial_at i hi k hk]
    have nn : ∀ lane : Fin 32, NonNegOrInf (thread_rest_sq M cx g before i k lane.val) := fun lane =>
      thread_nonneg M cx g before i k _ (fun a c => size_nonneg M cx g before i a c)
    obtain ⟨wnn, wsum⟩ := warp_sum_ru.contract M nn rfl 0
    refine ⟨wnn, fun ⟨s_range, fits⟩ => ?_⟩
    have size : ∀ a < g.n_inner, ∀ c < parts cx, (entry_number M cx g before i a c).size.IsFin ∧
        0 ≤ (entry_number M cx g before i a c).size.val ∧ (entry_number M cx g before i a c).size.val ≤ 1 ∧
        D.distance (g.row_exp i) i (a * parts cx + c) ≤ (entry_number M cx g before i a c).size.val := by
      intro a ha c hc
      obtain ⟨hw, lw, ho, lo, e⟩ := entry i s_range fits a ha c hc
      obtain ⟨f, d, one⟩ := size_ok M ho lo
      rw [e]
      exact ⟨f, (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans d, one, d⟩
    have thread := fun lane : ℕ => thread_bound M cx g before i k lane call.length
      (fun a ha c hc => ⟨(size a ha c hc).1, (size a ha c hc).2.1, (size a ha c hc).2.2.1⟩)
    have fin : (warp_sum_ru M (fun lane => thread_rest_sq M cx g before i k lane.val) 0).IsFin :=
      warp_finite M _ (fun lane => ⟨(thread lane.val).1, (nn lane).2 (thread lane.val).1, (thread lane.val).2.1⟩) 0
    obtain ⟨-, total⟩ := wsum fin
    have dsum : ∑ p ∈ D.block k, D.distance (g.row_exp i) i p ^ 2 ≤
        (warp_sum_ru M (fun lane => thread_rest_sq M cx g before i k lane.val) 0).val := by
      refine le_trans ?_ total
      rw [Fin.sum_univ_eq_sum_range (fun lane => (thread_rest_sq M cx g before i k lane).val) 32]
      refine le_trans ?_ (Finset.sum_le_sum fun lane _ => (thread lane).2.2)
      refine block_sum cx g (D.block k) k (fun p => D.distance (g.row_exp i) i p ^ 2)
        (fun lane seg e c => if first_entry k lane seg + e < g.n_inner then
          (entry_number M cx g before i (first_entry k lane seg + e) c).size.val ^ 2 else 0)
        (fun lane seg e c => by split_ifs <;> positivity) (fun p hp => ?_) (fun lane seg e c p hp hc ep => ?_)
      · unfold Rows.block at hp
        rw [Finset.mem_filter, Finset.mem_range] at hp
        refine ⟨hp.1, ?_⟩
        have shift : p >>> D.shift = p / parts cx := by
          change p >>> (if cx then 1 else 0) = p / parts cx
          cases cx <;> simp [parts, Nat.shiftRight_eq_div_pow]
        rw [← shift]; exact hp.2
      · have hp' : p < g.n_inner * parts cx := by
          unfold Rows.block at hp
          rw [Finset.mem_filter, Finset.mem_range] at hp
          exact hp.1
        have ha : first_entry k lane seg + e < g.n_inner := by
          by_contra h
          have : g.n_inner * parts cx ≤ (first_entry k lane seg + e) * parts cx :=
            Nat.mul_le_mul_right _ (not_lt.1 h)
          omega
        rw [if_pos ha, ep]
        exact pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (size _ ha c hc).2.2.2 2
    refine ⟨fin, dsum, fun zero p hp => ?_⟩
    have one := (Finset.single_le_sum (f := fun p => D.distance (g.row_exp i) i p ^ 2) (fun _ _ => sq_nonneg _)
      hp).trans dsum
    rw [zero] at one
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm one (sq_nonneg _))
  -- the bytes and the matrix
  · intro i hi s_range fits
    constructor
    · intro channels small a ha m hm c hc
      have tables := call.tables channels
      have W2 : 2 ≤ W ∧ W ≤ 4 := by rcases tables.words with h | h | h <;> omega
      obtain ⟨word, list, good⟩ := emit_residues.contract (chan_stride := g.chan_stride / 4)
        (words := entry_words M cx W g before i (a - a % 4)) tables
      rw [byte_at M call wout channels hi ha hm hc list]
      -- the integers in the words
      have integers : ∀ c' < parts cx, word_int W (entry_words M cx W g before i (a - a % 4) (a % 4) c') =
          stored_integer cx g D (g.row_exp i) i a c' := by
        intro c' hc'
        have ea : a - a % 4 + a % 4 = a := Nat.sub_add_cancel (Nat.mod_le a 4)
        have kb : |stored_integer cx g D (g.row_exp i) i a c'| ≤ 2 ^ (32 * W - 2) ∧
            (if a < g.n_inner then
              (if c' = 1 ∧ g.conj = true then -(entry_number M cx g before i a c').v
                else (entry_number M cx g before i a c').v)
              else 0) = BitVec.ofInt 128 (stored_integer cx g D (g.row_exp i) i a c') := by
          by_cases han : a < g.n_inner
          · have hp := joined a han c' hc'
            have st : stored_integer cx g D (g.row_exp i) i a c' =
                if c' = 1 ∧ g.conj = true then -D.integer (g.row_exp i) i (a * parts cx + c')
                else D.integer (g.row_exp i) i (a * parts cx + c') := if_pos ⟨han, hc'⟩
            have size : |D.integer (g.row_exp i) i (a * parts cx + c')| ≤ 2 ^ (32 * W - 2) := by
              have h := small _ hp
              have le : (2 : ℝ) ^ bits ≤ 2 ^ (32 * W - 2) := by
                rw [← zpow_natCast]
                exact zpow_le_zpow_right₀ (by norm_num) (by have := call.words; omega)
              have := h.trans le
              exact_mod_cast this
            have v : (entry_number M cx g before i a c').v =
                BitVec.ofInt 128 (D.integer (g.row_exp i) i (a * parts cx + c')) := by
              obtain ⟨hw, lw, ho, lo, e⟩ := entry i s_range fits a han c' hc'
              rw [e]
              change hw.1 + lw.1 = _
              rw [ho.1, lo.1, ← BitVec.ofInt_add]
              rfl
            rw [st, if_pos han, v]
            split_ifs
            · exact ⟨by rwa [abs_neg], by rw [BitVec.ofInt_neg]⟩
            · exact ⟨size, rfl⟩
          · have st : stored_integer cx g D (g.row_exp i) i a c' = 0 := if_neg fun h => han h.1
            rw [st, if_neg han]
            exact ⟨by rw [abs_zero]; positivity, by simp⟩
        obtain ⟨b1, b2⟩ := kb
        have ab := abs_le.1 b1
        refine word_int_of (by omega) W2.2 ab.1 ab.2 (fun t _ => ?_)
        unfold entry_words
        dsimp only
        rw [ea, b2]
      have good' := good m hm c hc (a % 4) (Nat.mod_lt _ (by norm_num))
      have target : residue_target cx (basis.kind m) (root m) c
          (stored_integer cx g D (g.row_exp i) i a 0) (stored_integer cx g D (g.row_exp i) i a 1) =
          residue_target cx (basis.kind m) (root m) c
          (word_int W (entry_words M cx W g before i (a - a % 4) (a % 4) 0))
          (word_int W (entry_words M cx W g before i (a - a % 4) (a % 4) 1)) := by
        rw [integers 0 P0]
        by_cases h : cx = false
        · unfold residue_target; rw [if_pos h, if_pos h]
        · have one : 1 < parts cx := by
            have : cx = true := by cases cx <;> simp at h ⊢
            simp [parts, this]
          rw [integers 1 one]
      rw [target]
      exact good'
    · intro quantise s_low p hp ex
      rw [nv] at hp
      obtain ⟨pa, pc, pe⟩ := split p hp
      set a := p / parts cx with ha
      set c := p % parts cx with hc
      have entries := entry i s_range fits a pa c pc
      rw [← pe] at entries
      obtain ⟨hw, lw, ho, lo, e⟩ := entries
      have hi_w : Written ((row_warps g.n_rows grid_x grid_y).flatMap fun w => (List.range 32).flatMap fun lane =>
          (thread_numbers cx g w.2 lane).map fun ac => ((w.1 : ℤ) * g.ld + (ac.1 * parts cx + ac.2 : ℕ),
            (entry_number M cx g before w.1 ac.1 ac.2).hi)) before.hi after.hi := by
        have h := whi
        simp only [thread_hi_writes, quantise, if_true] at h
        exact h
      have hi_val : after.hi (i * g.ld + p) = M.mul_rn hw.2.2 (pow2i (-ex)) := by
        have h := position (fun i a c => (entry_number M cx g before i a c).hi) _ _ hi_w hi hp
        rw [h, ← ha, ← hc, e]
      have sb := abs_le.1 s_range
      have eb := abs_le.1 (call.exps p hp)
      have exv : -980 ≤ -ex ∧ -ex ≤ 980 := by
        change -500 ≤ D.e p ∧ D.e p ≤ 500 at eb
        have : ex = g.row_exp i + D.e p := rfl
        omega
      have pos : (0 : ℝ) < 2 ^ ex := by positivity
      have exact_ : ∀ (y : Float64Val) (z : ℝ), y.IsFin → y.val = rintZ (z * 2 ^ ex) → |z| * (2 : ℝ) ^ ex ≤ 2 ^ bits →
          (M.mul_rn y (pow2i (-ex))).IsFin ∧ (M.mul_rn y (pow2i (-ex))).val = rintZ (z * 2 ^ ex) * (2 : ℝ) ^ (-ex) := by
        intro y z yf yv size
        refine quant_exact M yf yv exv.1 exv.2 ?_
        have b0 : 0 ≤ bits := call.bits_range.1
        have cast : (2 : ℝ) ^ bits = (((2 : ℤ) ^ bits.toNat : ℤ) : ℝ) := by
          push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg b0]
        have n_le : |(rintZ (z * 2 ^ ex) : ℝ)| ≤ 2 ^ bits := by
          have h : |z * 2 ^ ex| ≤ (((2 : ℤ) ^ bits.toNat : ℤ) : ℝ) := by
            rw [abs_mul, abs_of_pos pos, ← cast]; exact size
          rw [cast]
          exact_mod_cast abs_rintZ_le h
        refine le_trans (mul_le_mul_of_nonneg_right n_le (by positivity)) ?_
        rw [← zpow_add₀ two_ne_zero]
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        have : ex = g.row_exp i + D.e p := rfl
        change -500 ≤ D.e p ∧ D.e p ≤ 500 at eb
        omega
      obtain ⟨-, hsize, lsize⟩ := fits p hp
      obtain ⟨hif, hiv⟩ := exact_ hw.2.2 (D.h i p) ho.2.2.2.2.1 ho.2.2.2.2.2 hsize
      rw [← hi_val] at hif hiv
      have lo_val : g.has_lo = true → (after.lo (i * g.ld + p)).IsFin ∧
          (after.lo (i * g.ld + p)).val = rintZ (D.l i p * (2 : ℝ) ^ ex) * (2 : ℝ) ^ (-ex) := by
        intro has
        have lo_w : Written ((row_warps g.n_rows grid_x grid_y).flatMap fun w => (List.range 32).flatMap fun lane =>
            (thread_numbers cx g w.2 lane).map fun ac => ((w.1 : ℤ) * g.ld + (ac.1 * parts cx + ac.2 : ℕ),
              (entry_number M cx g before w.1 ac.1 ac.2).lo)) before.lo after.lo := by
          have h := wlo
          simp only [thread_lo_writes, quantise, has, and_self, if_true] at h
          exact h
        have l_val : after.lo (i * g.ld + p) = M.mul_rn lw.2.2 (pow2i (-ex)) := by
          have h := position (fun i a c => (entry_number M cx g before i a c).lo) _ _ lo_w hi hp
          rw [h, ← ha, ← hc, e]
        rw [l_val]
        exact exact_ lw.2.2 (D.l i p) lo.2.2.2.2.1 lo.2.2.2.2.2 lsize
      have again : ∀ z : ℝ, (rintZ (z * 2 ^ ex) : ℝ) * 2 ^ (-ex) * 2 ^ ex = rintZ (z * 2 ^ ex) := by
        intro z
        rw [mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
      have h' : (g.rows cx after).h i p * (2 : ℝ) ^ ex = rintZ (D.h i p * 2 ^ ex) := by
        change (after.hi (i * g.ld + p)).val * 2 ^ ex = _
        rw [hiv, again]
      have l' : (g.rows cx after).l i p * (2 : ℝ) ^ ex = rintZ (D.l i p * 2 ^ ex) := by
        by_cases has : g.has_lo = true
        · have low : ∀ m : RowArrays, (g.rows cx m).l i p = (m.lo (i * g.ld + p)).val := by
            intro m
            unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
          rw [low after, (lo_val has).2, again]
        · have low : ∀ m : RowArrays, (g.rows cx m).l i p = 0 := by
            intro m
            unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
          rw [low after, show D.l i p = 0 from low before]
          simp [show rintZ (0 : ℝ) = 0 by simpa using rintZ_intCast 0]
      have ee : (g.rows cx after).e p = D.e p := rfl
      refine ⟨hif, hiv, lo_val, ?_, ?_⟩
      · unfold Rows.integer
        rw [ee, show g.row_exp i + D.e p = ex from rfl, h', l', rintZ_intCast, rintZ_intCast]
      · unfold Rows.distance
        rw [ee, show g.row_exp i + D.e p = ex from rfl, h', l', rintZ_intCast, rintZ_intCast]
        simp
  -- nothing else is written
  · intro quantise
    have no : ¬(g.quantise = true) := by rw [quantise]; exact Bool.false_ne_true
    constructor
    · funext x
      refine whi.unchanged fun v hv => ?_
      simp [thread_hi_writes, no] at hv
    · funext x
      refine wlo.unchanged fun v hv => ?_
      simp [thread_lo_writes, no] at hv
  · intro has
    funext x
    refine wlo.unchanged fun v hv => ?_
    simp [thread_lo_writes, has] at hv
  · intro channels
    funext x
    refine wout.unchanged fun v hv => ?_
    simp [thread_byte_writes, channels] at hv
  · intro x other
    have no : ∀ i γ, (i, γ) ∈ row_warps g.n_rows grid_x grid_y → ∀ lane, ∀ ac ∈ thread_numbers cx g γ lane,
        (i : ℤ) * g.ld + (ac.1 * parts cx + ac.2 : ℕ) ≠ x := by
      intro i γ hw lane ac hac eq
      obtain ⟨seg, -, -, e, -, hq, ea, hc⟩ := mem_thread_numbers.1 (show (ac.1, ac.2) ∈ thread_numbers cx g γ lane from hac)
      rw [← ea] at hq
      exact other i ((mem_warps call.rows_covered).1 hw).1 _ (joined _ hq _ hc) eq.symm
    constructor
    · refine whi.unchanged fun v hv => ?_
      rw [List.mem_flatMap] at hv
      obtain ⟨⟨i, γ⟩, hw, hv⟩ := hv
      rw [List.mem_flatMap] at hv
      obtain ⟨lane, -, hv⟩ := hv
      unfold thread_hi_writes at hv
      split_ifs at hv with q
      · rw [List.mem_map] at hv
        obtain ⟨ac, hac, h⟩ := hv
        exact no i γ hw lane ac hac (Prod.mk.inj h).1
      · simp at hv
    · refine wlo.unchanged fun v hv => ?_
      rw [List.mem_flatMap] at hv
      obtain ⟨⟨i, γ⟩, hw, hv⟩ := hv
      rw [List.mem_flatMap] at hv
      obtain ⟨lane, -, hv⟩ := hv
      unfold thread_lo_writes at hv
      split_ifs at hv with q
      · rw [List.mem_map] at hv
        obtain ⟨ac, hac, h⟩ := hv
        exact no i γ hw lane ac hac (Prod.mk.inj h).1
      · simp at hv
  · intro x other
    refine wout.unchanged fun v hv => ?_
    rw [List.mem_flatMap] at hv
    obtain ⟨⟨i, γ⟩, hw, hv⟩ := hv
    rw [List.mem_flatMap] at hv
    obtain ⟨lane, -, hv⟩ := hv
    unfold thread_byte_writes at hv
    split_ifs at hv with channels
    · simp at hv
    have channels' : g.no_channels = false := by simpa using channels
    have tables := call.tables channels'
    rw [List.mem_flatMap] at hv
    obtain ⟨seg, hseg, hv⟩ := hv
    dsimp only at hv
    rw [List.mem_flatMap] at hv
    obtain ⟨w, hw', hv⟩ := hv
    rw [List.mem_map] at hv
    obtain ⟨b, hb, hv⟩ := hv
    rw [List.mem_range] at hb
    have a0_lt : first_entry γ lane seg < g.inner_padded := by
      unfold thread_segments at hseg
      rw [List.mem_filter] at hseg
      simpa using hseg.2
    have a04 : 4 ∣ first_entry γ lane seg := ⟨(γ * 4 + seg) * 32 + lane, by rw [first_entry, Nat.mul_comm]⟩
    have P4 : 4 ∣ g.inner_padded := dvd_trans (by norm_num) call.padded
    obtain ⟨word, list, -⟩ := emit_residues.contract (chan_stride := g.chan_stride / 4)
      (words := entry_words M cx W g before i (first_entry γ lane seg)) tables
    rw [list, List.mem_flatMap] at hw'
    obtain ⟨m, hm, hw'⟩ := hw'
    rw [List.mem_map] at hw'
    obtain ⟨c, hc, rfl⟩ := hw'
    rw [List.mem_range] at hm hc
    have S4 : g.chan_stride / 4 * 4 = g.chan_stride := Int.ediv_mul_cancel call.channel_stride.1
    refine other i ((mem_warps call.rows_covered).1 hw).1 (first_entry γ lane seg + b) (by omega) m hm c hc ?_
    rw [← (Prod.mk.inj hv).1]
    dsimp only
    push_cast
    linear_combination ((basis.chan0 m : ℤ) + c) * S4
  · intro x other
    refine wpart.unchanged fun v hv => ?_
    rw [List.mem_map] at hv
    obtain ⟨⟨i, γ⟩, hw, h⟩ := hv
    obtain ⟨hi, hγ⟩ := (mem_warps call.rows_covered).1 hw
    exact other i hi γ hγ (Prod.mk.inj h).1.symm

/-! ### The second call -/

/-- `emit_residues` reads only the parts 0 and, for complex numbers, 1. -/
lemma emit_congr {cx : Bool} {W : ℕ} {words words' : ℕ → ℕ → ℕ → BitVec 32} {basis : ModPlan} {s : ℤ}
    (h : ∀ e c, c < parts cx → words e c = words' e c) :
    emit_residues cx W words basis s = emit_residues cx W words' basis s := by
  have h0 : ∀ e, words e 0 = words' e 0 := fun e => h e 0 (by cases cx <;> simp [parts])
  unfold emit_residues
  cases cx
  · simp only [h0, if_true]
  · have h1 : ∀ e, words e 1 = words' e 1 := fun e => h e 1 (by simp [parts])
    simp only [h0, h1]

lemma abs_zero64 : float64Zero.abs = float64Zero :=
  eq_of_isFin_val (isFin_abs_iff.2 isFin_float64Zero) isFin_float64Zero (by rw [val_abs, val_float64Zero, abs_zero])

lemma add_ru_zeros (M : ArithModel) : M.add_ru float64Zero float64Zero = float64Zero := by
  rw [add_ru_finite M isFin_float64Zero isFin_float64Zero, val_float64Zero, add_zero,
    roundRUVal_eq_self M isFloat64_zero]
  rfl

lemma fma_ru_zeros (M : ArithModel) : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by
  rw [fma_ru_finite M isFin_float64Zero isFin_float64Zero isFin_float64Zero, val_float64Zero, mul_zero, add_zero,
    roundRUVal_eq_self M isFloat64_zero]
  rfl

/-- A word that already holds `n / f` is read without a rest. -/
lemma reread (M : ArithModel) {x : Float64Val} {t n : ℤ} (fin : x.IsFin) (t_low : -1022 ≤ t) (t_high : t ≤ 1023)
    (nf : IsFloat64 (n : ℝ)) (val : x.val * (2 : ℝ) ^ t = n) :
    (nearest_int128 M x (pow2i t)).2.1 = float64Zero := by
  obtain ⟨pf, pv⟩ := pow2i_val t_low t_high
  obtain ⟨p4f, p4v⟩ := pow2i_val (e := -400) (by norm_num) (by norm_num)
  have eq : x.val * (pow2i t).val = n := by rw [pv, val]
  have q : M.mul_rn x (pow2i t) = .finite (n : ℝ) nf := by
    rw [mul_rn_of_exact M fin pf (eq ▸ nf)]
    exact eq_of_isFin_val trivial trivial eq
  have r : rint (.finite (n : ℝ) nf) = .finite (n : ℝ) nf := by
    rw [rint_finite nf]
    exact eq_of_isFin_val trivial trivial (by change ((rintZ (n : ℝ) : ℤ) : ℝ) = n; rw [rintZ_intCast])
  have s : M.sub_rn (.finite (n : ℝ) nf) (.finite (n : ℝ) nf) = float64Zero := by
    rw [sub_rn_finite M (a := .finite (n : ℝ) nf) (b := .finite (n : ℝ) nf) trivial trivial]
    change roundRNVal M.rn M.rn_mem ((n : ℝ) - n) = float64Zero
    rw [sub_self, roundRNVal_eq_self M isFloat64_zero]
    rfl
  have no : ¬(Float64Val.lt (Float64Val.finite (n : ℝ) nf).abs (pow2i (-400)) ∧ x ≠ float64Zero) := by
    rintro ⟨small, ne⟩
    apply ne
    obtain ⟨w, hw, e⟩ := exists_finite_of_isFin p4f
    have wv : w = (2 : ℝ) ^ (-400 : ℤ) := by rw [e] at p4v; exact p4v
    rw [e] at small
    change |(n : ℝ)| < w at small
    have n0 : n = 0 := by
      by_contra c
      have one : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs c
      have : (2 : ℝ) ^ (-400 : ℤ) < 1 := by
        rw [← zpow_zero (2 : ℝ)]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
      linarith
    have x0 : x.val = 0 := by
      rw [n0, Int.cast_zero] at val
      exact (mul_eq_zero.1 val).resolve_right (zpow_ne_zero _ (by norm_num))
    exact eq_of_isFin_val fin isFin_float64Zero (by rw [x0, val_float64Zero])
  rw [nearest_int128_def]
  dsimp only
  rw [q, r, s, if_neg no]

/-- Page, `row_integers`, conclusion 3, last sentence but one: after a call with `quantise` whose row passed the tests,
a second call with the same exponents finds the same integers (conclusion 3 of the contract), writes `partial = 0` for
the row and changes nothing of it: neither its numbers nor its bytes. -/
theorem row_integers.second_call (M : ArithModel) {cx : Bool} {W : ℕ} {g : RowIntegerArgs} {basis : ModPlan}
    {root : ℕ → ℕ} {bits : ℤ} {grid_x grid_y : ℕ} {before after again : RowArrays}
    (call : RowCall cx W g basis root bits grid_x grid_y before) (quantise : g.quantise = true)
    (run : after ∈ row_integers M cx W g basis grid_x grid_y before)
    (run' : again ∈ row_integers M cx W g basis grid_x grid_y after) {i : ℕ} (hi_ : i < g.n_rows)
    (exp_range : |g.row_exp i| ≤ 480 ∧ bits - 349 ≤ g.row_exp i)
    (fits : ∀ p < (g.rows cx before).n_vals, (g.rows cx before).Fits (g.row_exp i) bits i p) :
    (∀ k < grid_y, (again.partial_ (i * grid_y + k)).IsFin ∧ (again.partial_ (i * grid_y + k)).val = 0) ∧
    (∀ p < (g.rows cx before).n_vals,
      again.hi (i * g.ld + p) = after.hi (i * g.ld + p) ∧ again.lo (i * g.ld + p) = after.lo (i * g.ld + p)) ∧
    ∀ a < g.inner_padded, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
      again.out (((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a) =
        after.out (((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a) := by
  obtain ⟨s_range, s_low⟩ := exp_range
  have first := ((row_integers.contract M call run).2.1 i hi_ s_range fits).2 quantise s_low
  have call' : RowCall cx W g basis root bits grid_x grid_y after :=
    ⟨call.padded, call.length, call.rows_covered, call.entries_covered, call.layout, call.exps, call.bits_range,
      call.words, call.tables, call.channel_stride, call.channels_apart⟩
  have scaled : ∀ (p : ℕ) (z : ℝ), |z| * (2 : ℝ) ^ (g.row_exp i + (g.rows cx before).e p) ≤ 2 ^ bits →
      |(rintZ (z * 2 ^ (g.row_exp i + (g.rows cx before).e p)) : ℝ) *
        2 ^ (-(g.row_exp i + (g.rows cx before).e p))| * (2 : ℝ) ^ (g.row_exp i + (g.rows cx before).e p)
        ≤ 2 ^ bits := by
    intro p z size
    set ex := g.row_exp i + (g.rows cx before).e p
    have pos : (0 : ℝ) < 2 ^ ex := by positivity
    have b0 : 0 ≤ bits := call.bits_range.1
    have cast : (2 : ℝ) ^ bits = (((2 : ℤ) ^ bits.toNat : ℤ) : ℝ) := by
      push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg b0]
    have h : |z * 2 ^ ex| ≤ (((2 : ℤ) ^ bits.toNat : ℤ) : ℝ) := by
      rw [abs_mul, abs_of_pos pos, ← cast]; exact size
    have n_le : |(rintZ (z * 2 ^ ex) : ℝ)| ≤ 2 ^ bits := by rw [cast]; exact_mod_cast abs_rintZ_le h
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-ex) by positivity), mul_assoc, ← zpow_add₀ two_ne_zero,
      neg_add_cancel, zpow_zero, mul_one]
    exact n_le
  have fits' : ∀ p < (g.rows cx after).n_vals, (g.rows cx after).Fits (g.row_exp i) bits i p := by
    intro p hp
    obtain ⟨hif, hiv, lov, -, -⟩ := first p hp
    obtain ⟨-, hsize, lsize⟩ := fits p hp
    have ee : (g.rows cx after).e p = (g.rows cx before).e p := rfl
    have hh : (g.rows cx after).h i p = (after.hi (i * g.ld + p)).val := rfl
    refine ⟨⟨hif, fun l hl => ?_⟩, ?_, ?_⟩
    · by_cases has : g.has_lo = true
      · have low : (g.rows cx after).low i = some (fun a : ℕ => after.lo ((i : ℤ) * g.ld + a)) := by
          unfold Rows.low RowIntegerArgs.rows; simp [has]
        rw [show (g.rows cx after).low i = some l from hl, Option.some.injEq] at low
        subst low
        exact (lov has).1
      · have low : (g.rows cx after).low i = none := by
          unfold Rows.low RowIntegerArgs.rows; simp [has]
        rw [show (g.rows cx after).low i = some l from hl] at low
        cases low
    · rw [ee, hh, hiv]; exact scaled p _ hsize
    · rw [ee]
      by_cases has : g.has_lo = true
      · have low : (g.rows cx after).l i p = (after.lo (i * g.ld + p)).val := by
          unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
        rw [low, (lov has).2]; exact scaled p _ lsize
      · have low : (g.rows cx after).l i p = 0 := by
          unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
        rw [low, abs_zero, zero_mul]; positivity
  have second := ((row_integers.contract M call' run').2.1 i hi_ s_range fits').2 quantise s_low
  have again_ : ∀ (ex : ℤ) (z : ℝ),
      (rintZ (z * 2 ^ ex) : ℝ) * 2 ^ (-ex) * 2 ^ ex = rintZ (z * 2 ^ ex) := by
    intro ex z
    rw [mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, mul_one]
  have numbers : ∀ p < (g.rows cx before).n_vals,
      again.hi (i * g.ld + p) = after.hi (i * g.ld + p) ∧ again.lo (i * g.ld + p) = after.lo (i * g.ld + p) := by
    intro p hp
    obtain ⟨hif, hiv, lov, -, -⟩ := first p hp
    obtain ⟨hif2, hiv2, lov2, -, -⟩ := second p hp
    have ee : (g.rows cx after).e p = (g.rows cx before).e p := rfl
    refine ⟨eq_of_isFin_val hif2 hif ?_, ?_⟩
    · rw [hiv2, hiv, ee]
      change (rintZ ((after.hi (i * g.ld + p)).val * _) : ℝ) * _ = _
      rw [hiv, again_, rintZ_intCast]
    · by_cases has : g.has_lo = true
      · refine eq_of_isFin_val (lov2 has).1 (lov has).1 ?_
        have low : (g.rows cx after).l i p = (after.lo (i * g.ld + p)).val := by
          unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
        rw [(lov2 has).2, (lov has).2, ee, low, (lov has).2, again_, rintZ_intCast]
      · have no : g.has_lo = false := by simpa using has
        rw [(row_integers.contract M call' run').2.2.2.1 no]
  -- the second call reads the same integers
  have same : ∀ a < g.n_inner, ∀ c < parts cx,
      (entry_number M cx g after i a c).v = (entry_number M cx g before i a c).v ∧
      (entry_number M cx g after i a c).size = float64Zero := by
    intro a ha c hc
    have hp : a * parts cx + c < (g.rows cx before).n_vals := by
      change a * parts cx + c < g.n_inner * parts cx
      calc a * parts cx + c < a * parts cx + parts cx := by omega
        _ = (a + 1) * parts cx := by ring
        _ ≤ g.n_inner * parts cx := Nat.mul_le_mul_right _ ha
    set p := a * parts cx + c with hp_def
    obtain ⟨hw, lw, ho, lo, e1⟩ := entry_ok M (m := before) (p := p) call.bits_range.2 hp_def hc s_range
      (call.exps p hp) (fits p hp)
    obtain ⟨hw', lw', ho', lo', e2⟩ := entry_ok M (m := after) (p := p) call.bits_range.2 hp_def hc s_range
      (call'.exps p hp) (fits' p hp)
    have ex : (g.rows cx after).e p = (g.rows cx before).e p := rfl
    have eb := abs_le.1 (call.exps p hp)
    have sb := abs_le.1 s_range
    obtain ⟨hif, hiv, lov, -, -⟩ := first p hp
    set t := g.row_exp i + (g.rows cx before).e p with ht
    have t_low : -1022 ≤ t := by omega
    have t_high : t ≤ 1023 := by omega
    have nh : IsFloat64 (rintZ ((g.rows cx before).h i p * 2 ^ t) : ℝ) := ho.2.2.2.2.2 ▸ isFloat64_val ho.2.2.2.2.1
    have nl : IsFloat64 (rintZ ((g.rows cx before).l i p * 2 ^ t) : ℝ) := lo.2.2.2.2.2 ▸ isFloat64_val lo.2.2.2.2.1
    have rh : (nearest_int128 M (after.hi (i * g.ld + p)) (pow2i t)).2.1 = float64Zero :=
      reread M hif t_low t_high nh (by rw [hiv]; exact again_ t _)
    have rl : g.has_lo = true → (nearest_int128 M (after.lo (i * g.ld + p)) (pow2i t)).2.1 = float64Zero :=
      fun has => reread M (lov has).1 t_low t_high nl (by rw [(lov has).2]; exact again_ t _)
    have words : (entry_number M cx g after i a c).v = (entry_number M cx g before i a c).v := by
      have h1 : (g.rows cx after).h i p * (2 : ℝ) ^ t = rintZ ((g.rows cx before).h i p * 2 ^ t) := by
        change (after.hi (i * g.ld + p)).val * 2 ^ t = _
        rw [hiv]; exact again_ t _
      have l1 : (g.rows cx after).l i p * (2 : ℝ) ^ t = rintZ ((g.rows cx before).l i p * 2 ^ t) := by
        by_cases has : g.has_lo = true
        · have low : (g.rows cx after).l i p = (after.lo (i * g.ld + p)).val := by
            unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
          rw [low, (lov has).2]; exact again_ t _
        · have low : ∀ m : RowArrays, (g.rows cx m).l i p = 0 := by
            intro m
            unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
          rw [low after, low before]
          simp [show rintZ (0 : ℝ) = 0 by simpa using rintZ_intCast 0]
      rw [e1, e2]
      change hw'.1 + lw'.1 = hw.1 + lw.1
      rw [ho.1, lo.1, ho'.1, lo'.1, ex, ← ht, h1, l1, rintZ_intCast, rintZ_intCast]
    refine ⟨words, ?_⟩
    have size : (entry_number M cx g after i a c).size = M.add_ru
        (nearest_int128 M (after.hi (i * g.ld + p)) (pow2i t)).2.1.abs
        (if g.has_lo then nearest_int128 M (after.lo (i * g.ld + p)) (pow2i t)
          else (0, float64Zero, float64Zero)).2.1.abs := by
      have shift : g.row_exp i + inner_e 0 g.inner_exp g.inner_sign a = t := by
        have h1 : p >>> (if cx then 1 else 0) = a >>> 0 := by
          rw [hp_def]
          cases cx
          · have : c = 0 := by simp [parts] at hc; omega
            simp [parts, this]
          · have : c < 2 := by simpa [parts] using hc
            simp [parts, Nat.shiftRight_eq_div_pow]; omega
        rw [ht]
        unfold Rows.e RowIntegerArgs.rows inner_e
        cases g.inner_exp with
        | none => rfl
        | some q => simp only; rw [h1]
      unfold entry_number
      simp only [shift, ← hp_def]
    rw [size]
    have second_zero : (if g.has_lo then nearest_int128 M (after.lo (i * g.ld + p)) (pow2i t)
        else (0, float64Zero, float64Zero)).2.1 = float64Zero := by
      split_ifs with has
      · exact rl has
      · rfl
    rw [rh, second_zero, abs_zero64, add_ru_zeros]
  have threads : ∀ k, (fun lane : Fin 32 => thread_rest_sq M cx g after i k lane.val) = fun _ => float64Zero := by
    intro k
    funext lane
    unfold thread_rest_sq
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq seg h => ?_) _ rfl
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq e h => ?_) _ h
    have : ∀ (L : List ℕ), (∀ c ∈ L, c < parts cx) → ∀ sq, sq = float64Zero → L.foldl (fun sq c =>
        let a := first_entry k lane.val seg + e
        if a < g.n_inner then
          let r := (entry_number M cx g after i a c).size
          M.fma_ru r r sq
        else sq) sq = float64Zero := by
      intro L
      induction L with
      | nil => intro _ sq h; exact h
      | cons y L ih =>
        intro sub sq h
        refine ih (fun c hc => sub c (List.mem_cons_of_mem _ hc)) _ ?_
        dsimp only
        split_ifs with q
        · rw [(same _ q y (sub y List.mem_cons_self)).2, h, fma_ru_zeros]
        · exact h
    exact this _ (fun c hc => List.mem_range.1 hc) sq h
  have sum : warp_sum_ru M (fun _ => float64Zero) = fun _ => float64Zero := by
    rw [warp_sum_ru_def]
    simp only [List.foldl_cons, List.foldl_nil, Assume.cuda.shfl_xor, add_ru_zeros]
  refine ⟨?_, numbers, fun a ha m hm c hc => ?_⟩
  swap
  · have run2 := run'
    have run1 := run
    rw [row_integers_def] at run1 run2
    by_cases channels : g.no_channels = false
    · have tables := call.tables channels
      obtain ⟨word, list, -⟩ := emit_residues.contract (chan_stride := g.chan_stride / 4)
        (words := entry_words M cx W g before i (a - a % 4)) tables
      have list2 : emit_residues cx W (entry_words M cx W g after i (a - a % 4)) basis (g.chan_stride / 4) =
          (List.range basis.n_mod).flatMap (fun m => (List.range (n_channels cx (basis.kind m))).map fun c =>
            (((basis.chan0 m + c : ℕ) : ℤ) * (g.chan_stride / 4), word m c)) := by
        rw [← list]
        refine emit_congr (fun e c hc => ?_)
        funext t
        unfold entry_words
        dsimp only
        by_cases h : a - a % 4 + e < g.n_inner
        · rw [if_pos h, if_pos h, (same _ h c hc).1]
        · rw [if_neg h, if_neg h]
      rw [byte_at M call' run2.2.2.1 channels hi_ ha hm hc list2,
        byte_at M call run1.2.2.1 channels hi_ ha hm hc list]
    · rw [(row_integers.contract M call' run').2.2.2.2.1 (by simpa using channels)]
  intro k hk
  have partial_zero : again.partial_ (i * grid_y + k) = float64Zero := by
    rw [row_integers_def] at run'
    rw [written_partial M run'.2.2.2 call.rows_covered hi_ hk, threads k, sum]
  rw [partial_zero]
  exact ⟨isFin_float64Zero, val_float64Zero⟩

/-! ## `crt_entries` -/

/-- `CrtArgs`, lines 383-395, without the output arrays; `has_o_lo`, `has_o_3`: these arrays are given. -/
structure CrtArgs where
  res : ℤ → BitVec 8
  chan_stride : ℤ
  cols_padded : ℤ
  n_rows : ℕ
  n_cols : ℕ
  row_exp : ℕ → ℤ
  col_exp : ℕ → ℤ
  int_norm_a : ℕ → Float64Val
  int_norm_b : ℕ → Float64Val
  alpha : Float64Val
  c_hi : Option (ℤ → Float64Val)
  c_lo : Option (ℤ → Float64Val)
  ld_c : ℤ
  has_o_lo : Bool
  has_o_3 : Bool
  ld_o : ℤ
  lower : Bool
  row_off : ℤ
  col_off : ℤ

/-- The arrays of the result; `fault`: the kernel sets bit 2. The addend `c_hi`, `c_lo` of `CrtArgs` holds the numbers
before the call, also when it is the same storage as the result: a thread reads an entry before it writes it. -/
structure CrtArrays where
  o_hi : ℤ → Float64Val
  o_lo : ℤ → Float64Val
  o_3 : ℤ → Float64Val
  fault : Prop

/-- `PER`: entries of one thread. -/
def per (cx : Bool) : ℕ := if cx then 2 else 4

/-- The groups of columns of a row. -/
def groups (cx : Bool) (n_cols : ℕ) : ℕ := (n_cols + per cx - 1) / per cx

/-- The entry `(i, j)` of the tile is requested. -/
def CrtArgs.requested (g : CrtArgs) (i j : ℕ) : Prop :=
  i < g.n_rows ∧ j < g.n_cols ∧ (g.lower = true → (j : ℤ) + g.col_off ≤ i + g.row_off)

/-- Lines 413-427 for part `c` of entry `v` of the thread with row `i` and first column `j0`. -/
noncomputable def crt_entry (M : ArithModel) (L : ℕ) (cx : Bool) (g : CrtArgs) (basis : ModPlan) (i j0 v c : ℕ) :
    CrtOut :=
  let digits := accumulate_digits M L cx (per cx) (fun _ _ _ => float64Zero) g.res (i * g.cols_padded + j0)
    g.chan_stride basis
  let sc1 := M.mul_rn g.alpha (pow2i (-g.row_exp i))
  let na := g.int_norm_a i
  let j := j0 + v
  let sc2 := pow2i (-g.col_exp j)
  let bound := M.mul_ru (M.mul_ru na (g.int_norm_b j)) (exactly (1 + (2 : ℝ) ^ (-40 : ℤ)))
  let in_at : ℤ := i * g.ld_c + (j * parts cx + c : ℕ)
  crt_finish M L (fun l => digits v c l) basis bound sc1 sc2
    (g.c_hi.elim float64Zero fun h => h in_at) (g.c_lo.elim float64Zero fun h => h in_at)

/-- The entries `(i, j0, v, c)` that thread number `k` finishes (lines 405-425). -/
noncomputable def thread_entries (cx : Bool) (g : CrtArgs) (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let i := k / groups cx g.n_cols
  let j0 := k % groups cx g.n_cols * per cx
  if i ≥ g.n_rows ∨ j0 ≥ g.n_cols ∨ (g.lower = true ∧ (j0 : ℤ) + g.col_off > i + g.row_off) then []
  else
    (List.range (per cx)).flatMap fun v =>
      if j0 + v ≥ g.n_cols ∨ (g.lower = true ∧ ((j0 + v : ℕ) : ℤ) + g.col_off > i + g.row_off) then []
      else (List.range (parts cx)).map fun c => (i, j0, v, c)

/-- The place in the result of the entry `(i, j0, v, c)`. -/
def out_at (cx : Bool) (g : CrtArgs) (t : ℕ × ℕ × ℕ × ℕ) : ℤ :=
  (t.1 : ℤ) * g.ld_o + ((t.2.1 + t.2.2.1) * parts cx + t.2.2.2 : ℕ)

/-- `crt_entries<L, CX>`, lines 399-439, on `blocks` blocks of 128 threads. The scales and the
bound of lines 414 and 421-422 and `crt_finish` for one entry (`crt_entry`); the rest says which entry goes where. -/
noncomputable irreducible_def crt_entries (M : ArithModel) (L : ℕ) (cx : Bool) (g : CrtArgs) (basis : ModPlan)
    (blocks : ℕ) (before : CrtArrays) : Prog CrtArrays :=
  Prog.any fun after =>
    let entries := (List.range (blocks * 128)).flatMap (thread_entries cx g)
    let res := fun t : ℕ × ℕ × ℕ × ℕ => crt_entry M L cx g basis t.1 t.2.1 t.2.2.1 t.2.2.2
    Written (entries.map fun t => (out_at cx g t, (res t).out_hi)) before.o_hi after.o_hi ∧
    Written (if g.has_o_lo then entries.map (fun t => (out_at cx g t, (res t).out_lo)) else []) before.o_lo
      after.o_lo ∧
    Written (if g.has_o_3 then entries.map (fun t => (out_at cx g t, (res t).out_3)) else []) before.o_3 after.o_3 ∧
    (after.fault ↔ ∃ t ∈ entries, (res t).fail)

theorem crt_entries.exists_result (M : ArithModel) (L : ℕ) (cx : Bool) (g : CrtArgs) (basis : ModPlan) (blocks : ℕ)
    (before : CrtArrays) : ∃ after, after ∈ crt_entries M L cx g basis blocks before := by
  rw [crt_entries_def]
  let entries := (List.range (blocks * 128)).flatMap (thread_entries cx g)
  let res := fun t : ℕ × ℕ × ℕ × ℕ => crt_entry M L cx g basis t.1 t.2.1 t.2.2.1 t.2.2.2
  obtain ⟨hi, h1⟩ := exists_written (entries.map fun t => (out_at cx g t, (res t).out_hi)) before.o_hi
  obtain ⟨lo, h2⟩ := exists_written
    (if g.has_o_lo then entries.map (fun t => (out_at cx g t, (res t).out_lo)) else []) before.o_lo
  obtain ⟨o3, h3⟩ := exists_written
    (if g.has_o_3 then entries.map (fun t => (out_at cx g t, (res t).out_3)) else []) before.o_3
  exact ⟨⟨hi, lo, o3, ∃ t ∈ entries, (res t).fail⟩, h1, h2, h3, Iff.rfl⟩

/-- A sum over `2 n` places, taken in pairs. -/
lemma sum_range_pairs {β : Type} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ∑ p ∈ Finset.range (n * 2), f p = ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * 2 = n * 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun k => f (2 * k) + f (2 * k + 1)), add_assoc, Nat.mul_comm n 2]

/-- Cauchy and Schwarz with bounds for the two norms. -/
lemma abs_sum_mul_le {n : ℕ} {f g : ℕ → ℝ} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hf : ∑ p ∈ Finset.range n, f p ^ 2 ≤ a ^ 2) (hg : ∑ p ∈ Finset.range n, g p ^ 2 ≤ b ^ 2) :
    |∑ p ∈ Finset.range n, f p * g p| ≤ a * b := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg a0 b0)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans
    (mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg a))

/-- Part `c` of `Σ_k N_k N'_k` for two rows of `n` entries, given position by position as in `row_rests`: entry `k` is
at `k` (real), or its two parts are at `2 k` and `2 k + 1`. -/
def product_part (cx : Bool) (n : ℕ) (N N' : ℕ → ℤ) (c : ℕ) : ℤ :=
  if cx then
    if c = 0 then ∑ k ∈ Finset.range n, (N (2 * k) * N' (2 * k) - N (2 * k + 1) * N' (2 * k + 1))
    else ∑ k ∈ Finset.range n, (N (2 * k) * N' (2 * k + 1) + N (2 * k + 1) * N' (2 * k))
  else ∑ k ∈ Finset.range n, N k * N' k

/-- Page, `crt_entries`, Why, first sentence: `G_bound` of `CrtCall` follows from what the page assumes, that the two
numbers `int_norm` are at least the 2-norms of the integer rows (`row_rests`, conclusion 4). `N'` is the second row as
it enters the product; changes of sign (`conj`, columns) do not change its norm. -/
theorem abs_product_part_le {cx : Bool} {n : ℕ} {N N' : ℕ → ℤ} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (hN : ∑ p ∈ Finset.range (n * parts cx), (N p : ℝ) ^ 2 ≤ a ^ 2)
    (hN' : ∑ p ∈ Finset.range (n * parts cx), (N' p : ℝ) ^ 2 ≤ b ^ 2) (c : ℕ) :
    |(product_part cx n N N' c : ℝ)| ≤ a * b := by
  cases cx
  · simp only [parts, Bool.false_eq_true, if_false, mul_one] at hN hN'
    simp only [product_part, Bool.false_eq_true, if_false, Int.cast_sum, Int.cast_mul]
    exact abs_sum_mul_le a0 b0 hN hN'
  · simp only [parts, if_true] at hN hN'
    have even : ∀ k : ℕ, 2 * k % 2 = 0 := fun k => by omega
    have odd : ∀ k : ℕ, (2 * k + 1) % 2 ≠ 0 := fun k => by omega
    by_cases hc : c = 0
    · have h := abs_sum_mul_le (f := fun p => (N p : ℝ))
        (g := fun p => if p % 2 = 0 then (N' p : ℝ) else -(N' p : ℝ)) a0 b0 hN
        (le_of_eq_of_le (Finset.sum_congr rfl fun p _ => by split <;> simp) hN')
      rw [sum_range_pairs] at h
      refine le_of_eq_of_le (congrArg abs ?_) h
      simp only [product_part, if_true, if_pos hc, Int.cast_sum, Int.cast_sub, Int.cast_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_pos (even k), if_neg (odd k)]; ring
    · have swapped : ∑ p ∈ Finset.range (n * 2), (if p % 2 = 0 then (N' (p + 1) : ℝ) else (N' (p - 1) : ℝ)) ^ 2
          = ∑ p ∈ Finset.range (n * 2), (N' p : ℝ) ^ 2 := by
        rw [sum_range_pairs, sum_range_pairs]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_pos (even k), if_neg (odd k), Nat.add_sub_cancel, add_comm]
      have h := abs_sum_mul_le (f := fun p => (N p : ℝ))
        (g := fun p => if p % 2 = 0 then (N' (p + 1) : ℝ) else (N' (p - 1) : ℝ)) a0 b0 hN
        (le_of_eq_of_le swapped hN')
      rw [sum_range_pairs] at h
      refine le_of_eq_of_le (congrArg abs ?_) h
      simp only [product_part, if_true, if_neg hc, Int.cast_sum, Int.cast_add, Int.cast_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_pos (even k), if_neg (odd k), Nat.add_sub_cancel]

/-- What `crt_entries` needs (page, `crt_entries`, Assumes). `G c i j` is part `c` of `G_ij`. `G_bound` is what Cauchy
and Schwarz give from the norms of the integer rows (`abs_product_part_le`). The page also asks `b_a, b_b ≥ 24`; no
conclusion needs it. -/
structure CrtCall (cx : Bool) (L : ℕ) (g : CrtArgs) (basis : ModPlan) (root : ℕ → ℕ) (B ba bb : ℕ)
    (G : ℕ → ℕ → ℕ → ℤ) (blocks : ℕ) : Prop where
  L_range : 2 ≤ L ∧ L ≤ 7
  tables : CrtTables cx L basis root
  prod : ∀ l < L, basis.prod_digits l = exactly (digit38 (plan_product basis) l)
  quot : (basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
    (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val)
  size_P : (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ plan_product basis
  bytes : ∀ i j, g.requested i j → ∀ m < basis.n_mod,
    BytesGood cx g.res (i * g.cols_padded + j) g.chan_stride basis root m 0 (G 0 i j) (G 1 i j)
  norm_a : ∀ i j, g.requested i j → (g.int_norm_a i).IsFin ∧ 0 ≤ (g.int_norm_a i).val ∧
    (g.int_norm_a i).val ≤ (2 : ℝ) ^ ba
  norm_b : ∀ i j, g.requested i j → (g.int_norm_b j).IsFin ∧ 0 ≤ (g.int_norm_b j).val ∧
    (g.int_norm_b j).val ≤ (2 : ℝ) ^ bb
  bits_sum : ba + bb ≤ B
  G_bound : ∀ i j, g.requested i j → ∀ c < parts cx,
    |(G c i j : ℝ)| ≤ (g.int_norm_a i).val * (g.int_norm_b j).val
  exps : ∀ i j, g.requested i j → |g.row_exp i| ≤ 480 ∧ |g.col_exp j| ≤ 480
  alpha : g.alpha.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |g.alpha.val| = (2 : ℝ) ^ e
  threads : g.n_rows * groups cx g.n_cols ≤ blocks * 128
  layout : ((g.n_cols * parts cx : ℕ) : ℤ) ≤ g.ld_o

/-- Page, `crt_entries`, conclusions 1 to 3 for one part of one entry: `Z` the exact term, `c_hi`, `c_lo` the addend,
`out` the numbers found. -/
def EntryOk (M : ArithModel) (Z : ℝ) (c_hi c_lo : Float64Val) (out : CrtOut) : Prop :=
  let c := c_hi.val + c_lo.val
  let A := 201 / 100 * |Z| + |c_hi.val| + |c_lo.val|
  out.out_hi.IsFin →
    c_hi.IsFin ∧ c_lo.IsFin ∧ out.out_lo.IsFin ∧ out.out_3.IsFin ∧
    |out.out_hi.val + out.out_lo.val - (c + Z)| ≤ 6 / 5 * u ^ 2 * |out.out_hi.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
    |out.out_lo.val| ≤ u * |out.out_hi.val| ∧ out.out_hi.val = M.rn (out.out_hi.val + out.out_lo.val) ∧
    |out.out_hi.val - (c + Z)| ≤
      u * |out.out_hi.val| + 6 / 5 * u ^ 2 * |out.out_hi.val| + (2 : ℝ) ^ (-151 : ℤ) * A ∧
    |out.out_hi.val + out.out_lo.val + out.out_3.val - (c + Z)| ≤ 121 * u ^ 3 * A

/-- Page, `crt_entries`, Why: the bound handed to `crt_finish` is finite and at most `2^B (1 + 2^-40)`. -/
lemma crt_entries_bound_le (M : ArithModel) {na nb : Float64Val} {ba bb B : ℕ} (ha : na.IsFin) (ha0 : 0 ≤ na.val)
    (ha1 : na.val ≤ (2 : ℝ) ^ ba) (hb : nb.IsFin) (hb0 : 0 ≤ nb.val) (hb1 : nb.val ≤ (2 : ℝ) ^ bb)
    (sum : ba + bb ≤ B) (small : B ≤ 300) :
    let bound := M.mul_ru (M.mul_ru na nb) (exactly (1 + (2 : ℝ) ^ (-40 : ℤ)))
    bound ≠ .posInf ∧ (bound.IsFin → bound.val ≤ 2 ^ B * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by
  intro bound
  have roundUp : ∀ {x y : Float64Val} {f : ℝ}, x.IsFin → y.IsFin → 0 ≤ x.val * y.val → x.val * y.val ≤ f →
      IsFloat64 f → (M.mul_ru x y).IsFin ∧ 0 ≤ (M.mul_ru x y).val ∧ (M.mul_ru x y).val ≤ f := by
    intro x y f hx hy h0 h1 hf
    have up : M.ru (x.val * y.val) ≤ f := M.ru_least _ _ hf.1 h1
    have low : 0 ≤ M.ru (x.val * y.val) := ru_nonneg M h0
    have fin : (M.mul_ru x y).IsFin := by
      rw [mul_ru_finite M hx hy]
      unfold roundRUVal
      have : |M.ru (x.val * y.val)| ≤ omegaMax := by
        rw [abs_of_nonneg low]
        exact up.trans ((le_abs_self f).trans hf.2)
      rw [dif_pos this]
      trivial
    have v := mul_ru_val M (le_trans (neg_nonpos.2 omegaMax_nonneg) h0) fin
    exact ⟨fin, v ▸ low, v ▸ up⟩
  have n : ba + bb ≤ 300 := sum.trans small
  have p2 : IsFloat64 ((2 : ℝ) ^ (ba + bb)) := by
    rw [← zpow_natCast]; exact isFloat64_zpow (by omega) (by omega)
  have kf : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
    have e : (1 + (2 : ℝ) ^ (-40 : ℤ)) = ((2 ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
      rw [show (-40 : ℤ) = -((40 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      push_cast
      field_simp
      norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num)
  have pkf : IsFloat64 ((2 : ℝ) ^ (ba + bb) * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by
    have e : (2 : ℝ) ^ (ba + bb) * (1 + (2 : ℝ) ^ (-40 : ℤ)) =
        ((2 ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (((ba + bb : ℕ) : ℤ) - 40) := by
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
        show (-40 : ℤ) = -((40 : ℕ) : ℤ) by norm_num, show (40 : ℤ) = ((40 : ℕ) : ℤ) by norm_num,
        zpow_neg, zpow_natCast]
      push_cast
      field_simp
      norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by omega) (by omega)
  obtain ⟨kfin, kval⟩ : (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))).IsFin ∧
      (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))).val = 1 + (2 : ℝ) ^ (-40 : ℤ) := by
    unfold exactly; rw [dif_pos kf]; exact ⟨trivial, rfl⟩
  have k0 : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-40 : ℤ) := by positivity
  obtain ⟨f1, l1, u1⟩ := roundUp (f := (2 : ℝ) ^ (ba + bb)) ha hb (mul_nonneg ha0 hb0)
    (by rw [pow_add]; exact mul_le_mul ha1 hb1 hb0 (by positivity)) p2
  obtain ⟨f2, -, u2⟩ := roundUp (f := (2 : ℝ) ^ (ba + bb) * (1 + (2 : ℝ) ^ (-40 : ℤ))) f1 kfin
    (by rw [kval]; exact mul_nonneg l1 k0) (by rw [kval]; exact mul_le_mul_of_nonneg_right u1 k0) pkf
  refine ⟨fun h => ?_, fun _ => u2.trans ?_⟩
  · have : bound.IsFin := f2
    rw [h] at this
    exact this
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) sum) k0

/-- Page, `crt_entries`, conclusions 1 to 3 and "`o_hi` is finite", for part `c` of the entry `(i, j)`, `j = j0 + v`,
as the thread with first column `j0` computes it. -/
lemma crt_entries_value (M : ArithModel) {cx : Bool} {L : ℕ} {g : CrtArgs} {basis : ModPlan} {root : ℕ → ℕ}
    {B ba bb : ℕ} {G : ℕ → ℕ → ℕ → ℤ} {blocks : ℕ} (call : CrtCall cx L g basis root B ba bb G blocks)
    {i j0 v c : ℕ} (req : g.requested i (j0 + v)) (hv : v < per cx) (hc : c < parts cx) :
    let out := crt_entry M L cx g basis i j0 v c
    let in_at : ℤ := i * g.ld_c + ((j0 + v) * parts cx + c : ℕ)
    let c_hi := g.c_hi.elim float64Zero fun h => h in_at
    let c_lo := g.c_lo.elim float64Zero fun h => h in_at
    let Z : ℝ := g.alpha.val * (2 : ℝ) ^ (-g.row_exp i - g.col_exp (j0 + v)) * G c i (j0 + v)
    ¬out.fail → EntryOk M Z c_hi c_lo out ∧
      ((ba : ℤ) - 349 ≤ g.row_exp i → (bb : ℤ) - 349 ≤ g.col_exp (j0 + v) → c_hi.IsFin → c_lo.IsFin →
        |c_hi.val| ≤ (2 : ℝ) ^ (1000 : ℤ) → |c_lo.val| ≤ (2 : ℝ) ^ (1000 : ℤ) → out.out_hi.IsFin) := by
  intro out in_at c_hi c_lo Z good
  -- the digits
  have size : per cx * parts cx ≤ 4 := by cases cx <;> decide
  have acc := accumulate_digits.contract M (cx := cx) (L := L) (V := per cx) (res := g.res)
    (p := i * g.cols_padded + j0) (chan_stride := g.chan_stride) (basis := basis) (root := root)
    (digits := fun _ _ _ => float64Zero) call.tables size (fun _ _ _ => rfl) rfl
  have bytes : ∀ m < basis.n_mod, BytesGood cx g.res (i * g.cols_padded + j0) g.chan_stride basis root m v
      (G 0 i (j0 + v)) (G 1 i (j0 + v)) := by
    intro m hm
    have h := call.bytes i (j0 + v) req m hm
    have place : ∀ m c', entry_byte g.res (i * g.cols_padded + ((j0 + v : ℕ) : ℤ)) g.chan_stride basis m c' 0 =
        entry_byte g.res (i * g.cols_padded + j0) g.chan_stride basis m c' v := by
      intro m c'
      unfold entry_byte
      congr 2
      push_cast
      ring
    simpa only [BytesGood, BytesSmall, place] using h
  have both := ((acc.2 v hv (G 0 i (j0 + v)) (G 1 i (j0 + v))).1 bytes)
  have digitsOf : DigitsOf (accumulate_digits M L cx (per cx) (fun _ _ _ => float64Zero) g.res
      (i * g.cols_padded + j0) g.chan_stride basis) L v c (G c i (j0 + v)) (plan_product basis) := by
    have two : c = 0 ∨ (c = 1 ∧ cx = true) := by
      cases cx
      · left; simp [parts] at hc; exact hc
      · simp [parts] at hc ⊢; omega
    rcases two with rfl | ⟨rfl, h⟩
    · exact both.1
    · exact both.2 h
  obtain ⟨S, digits, congr_⟩ := digitsOf
  -- the sizes
  obtain ⟨afin, a0, a1⟩ := call.norm_a i (j0 + v) req
  obtain ⟨bfin, b0, b1⟩ := call.norm_b i (j0 + v) req
  have B_small : B ≤ 300 := by
    have P_small : (plan_product basis : ℝ) < (2 : ℝ) ^ 266 := by
      have h : (plan_product basis : ℝ) < (2 : ℝ) ^ (38 * L) := by exact_mod_cast call.tables.holds
      exact h.trans_le (pow_le_pow_right₀ (by norm_num) (by have := call.L_range.2; omega))
    have one : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-20 : ℤ) := le_add_of_nonneg_right (by positivity)
    have h : (2 : ℝ) ^ (B + 9) < (2 : ℝ) ^ 266 :=
      ((le_mul_of_one_le_right (by positivity) one).trans call.size_P).trans_lt P_small
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  have G_le : |(G c i (j0 + v) : ℝ)| ≤ (2 : ℝ) ^ (ba + bb) := by
    refine (call.G_bound i (j0 + v) req c hc).trans ?_
    rw [pow_add]
    exact mul_le_mul a1 b1 b0 (by positivity)
  have G_le_B : |G c i (j0 + v)| ≤ 2 ^ B := by
    have h : |(G c i (j0 + v) : ℝ)| ≤ (2 : ℝ) ^ B := G_le.trans (pow_le_pow_right₀ (by norm_num) call.bits_sum)
    exact_mod_cast h
  have bound_le := crt_entries_bound_le M afin a0 a1 bfin b0 b1 call.bits_sum B_small
  -- the scales
  obtain ⟨si, tj⟩ := call.exps i (j0 + v) req
  rw [abs_le] at si tj
  obtain ⟨alfin, e, e_low, e_high, al⟩ := call.alpha
  obtain ⟨p1fin, p1val⟩ := pow2i_val (e := -g.row_exp i) (by omega) (by omega)
  obtain ⟨p2fin, p2val⟩ := pow2i_val (e := -g.col_exp (j0 + v)) (by omega) (by omega)
  have prod_abs : |g.alpha.val * (2 : ℝ) ^ (-g.row_exp i)| = (2 : ℝ) ^ (e - g.row_exp i) := by
    rw [abs_mul, al, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
  have prod_fl : IsFloat64 (g.alpha.val * (2 : ℝ) ^ (-g.row_exp i)) := by
    have h : IsFloat64 ((2 : ℝ) ^ (e - g.row_exp i)) := isFloat64_zpow (by omega) (by omega)
    rw [← prod_abs] at h
    rcases abs_choice (g.alpha.val * (2 : ℝ) ^ (-g.row_exp i)) with k | k
    · rwa [k] at h
    · rw [k] at h; exact isFloat64_neg_iff.1 h
  have sc1_eq : M.mul_rn g.alpha (pow2i (-g.row_exp i)) = .finite (g.alpha.val * (2 : ℝ) ^ (-g.row_exp i)) prod_fl := by
    have r : M.rn (g.alpha.val * (pow2i (-g.row_exp i)).val) = g.alpha.val * (2 : ℝ) ^ (-g.row_exp i) := by
      rw [p1val]; exact rn_of_isFloat64 M prod_fl
    have fin : (M.mul_rn g.alpha (pow2i (-g.row_exp i))).IsFin :=
      (mul_rn_isFin_iff M).2 ⟨alfin, p1fin, by rw [r]; exact prod_fl.2⟩
    have val := (mul_rn_val M fin).trans r
    revert fin val
    cases M.mul_rn g.alpha (pow2i (-g.row_exp i)) with
    | finite x hx => intro _ val; simp only [Float64Val.val] at val; subst val; rfl
    | posInf => intro fin; exact fin.elim
    | negInf => intro fin; exact fin.elim
    | nan => intro fin; exact fin.elim
  have sc1 : (M.mul_rn g.alpha (pow2i (-g.row_exp i))).IsFin ∧
      |(M.mul_rn g.alpha (pow2i (-g.row_exp i))).val| = (2 : ℝ) ^ (e - g.row_exp i) := by
    rw [sc1_eq]; exact ⟨trivial, prod_abs⟩
  have sc1_val : (M.mul_rn g.alpha (pow2i (-g.row_exp i))).val = g.alpha.val * (2 : ℝ) ^ (-g.row_exp i) := by
    rw [sc1_eq]; rfl
  -- `crt_finish`
  have out_eq : crt_finish M L (fun l => accumulate_digits M L cx (per cx) (fun _ _ _ => float64Zero) g.res
      (i * g.cols_padded + j0) g.chan_stride basis v c l) basis
      (M.mul_ru (M.mul_ru (g.int_norm_a i) (g.int_norm_b (j0 + v))) (exactly (1 + (2 : ℝ) ^ (-40 : ℤ))))
      (M.mul_rn g.alpha (pow2i (-g.row_exp i))) (pow2i (-g.col_exp (j0 + v))) c_hi c_lo = out := rfl
  have fin := crt_finish.contract M (B := B) (N := G c i (j0 + v)) (g1 := e - g.row_exp i)
    (g2 := -g.col_exp (j0 + v)) (aZ := S) call.L_range.1 call.L_range.2 digits G_le_B call.size_P call.tables.holds
    call.prod call.quot bound_le sc1 ⟨p2fin, p2val⟩ (by omega) (by omega) out_eq
  dsimp only at fin
  obtain ⟨sound, finite, -⟩ := fin
  have Z_eq : (G c i (j0 + v) : ℝ) * (M.mul_rn g.alpha (pow2i (-g.row_exp i))).val *
      (pow2i (-g.col_exp (j0 + v))).val = Z := by
    rw [sc1_val, p2val]
    show _ = g.alpha.val * (2 : ℝ) ^ (-g.row_exp i - g.col_exp (j0 + v)) * G c i (j0 + v)
    rw [show -g.row_exp i - g.col_exp (j0 + v) = -g.row_exp i + -g.col_exp (j0 + v) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [Z_eq] at sound finite
  refine ⟨?_, fun s_low t_low hfin lfin hsize lsize => ?_⟩
  · intro hfin
    obtain ⟨⟨chf, clf, lof, o3f⟩, three, two, lo, rn⟩ := sound congr_ good hfin
    refine ⟨chf, clf, lof, o3f, ?_, lo, rn, ?_, ?_⟩
    · rwa [add_comm (c_hi.val + c_lo.val) Z, ← add_assoc]
    · have t := abs_add_le (out.out_hi.val + out.out_lo.val - (Z + c_hi.val + c_lo.val)) (-out.out_lo.val)
      rw [abs_neg] at t
      rw [show c_hi.val + c_lo.val + Z = Z + c_hi.val + c_lo.val by ring,
        show out.out_hi.val - (Z + c_hi.val + c_lo.val) =
          out.out_hi.val + out.out_lo.val - (Z + c_hi.val + c_lo.val) + -out.out_lo.val by ring]
      linarith
    · rwa [add_comm (c_hi.val + c_lo.val) Z, ← add_assoc]
  · have two0 : (2 : ℝ) ≠ 0 := by norm_num
    have GZ : |(G c i (j0 + v) : ℝ)| ≤ (2 : ℝ) ^ ((ba + bb : ℕ) : ℤ) := by rw [zpow_natCast]; exact G_le
    have bb_le : bb ≤ 300 := by have := call.bits_sum; omega
    have N1 : |(G c i (j0 + v) : ℝ) * (M.mul_rn g.alpha (pow2i (-g.row_exp i))).val| ≤
        (2 : ℝ) ^ (((ba + bb : ℕ) : ℤ) + (e - g.row_exp i)) := by
      rw [abs_mul, sc1.2, zpow_add₀ two0]
      exact mul_le_mul_of_nonneg_right GZ (zpow_nonneg (by norm_num) _)
    have N2 : |Z| ≤ (2 : ℝ) ^ (((ba + bb : ℕ) : ℤ) + (e - g.row_exp i) + -g.col_exp (j0 + v)) := by
      rw [← Z_eq, abs_mul, p2val, abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), zpow_add₀ two0]
      exact mul_le_mul_of_nonneg_right N1 (zpow_nonneg (by norm_num) _)
    exact finite congr_ good hfin lfin hsize lsize
      (N1.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
      (N2.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))

/-- Page, `crt_entries`, Concludes. Every requested entry gets the result `out`; all other places keep their content.
If the bit is not set, `out` is right. "`o_hi` is finite" needs `s_i ≥ b_a - 349` and `t_j ≥ b_b - 349`. -/
theorem crt_entries.contract (M : ArithModel) {cx : Bool} {L : ℕ} {g : CrtArgs} {basis : ModPlan} {root : ℕ → ℕ}
    {B ba bb : ℕ} {G : ℕ → ℕ → ℕ → ℤ} {blocks : ℕ} {before after : CrtArrays}
    (call : CrtCall cx L g basis root B ba bb G blocks)
    (run : after ∈ crt_entries M L cx g basis blocks before) :
    (∀ i j, g.requested i j → ∀ c < parts cx,
      let at_ : ℤ := i * g.ld_o + (j * parts cx + c : ℕ)
      let in_at : ℤ := i * g.ld_c + (j * parts cx + c : ℕ)
      let c_hi := g.c_hi.elim float64Zero fun h => h in_at
      let c_lo := g.c_lo.elim float64Zero fun h => h in_at
      let Z : ℝ := g.alpha.val * (2 : ℝ) ^ (-g.row_exp i - g.col_exp j) * G c i j
      ∃ out : CrtOut, after.o_hi at_ = out.out_hi ∧ (g.has_o_lo = true → after.o_lo at_ = out.out_lo) ∧
        (g.has_o_3 = true → after.o_3 at_ = out.out_3) ∧
        (¬after.fault → EntryOk M Z c_hi c_lo out ∧
          ((ba : ℤ) - 349 ≤ g.row_exp i → (bb : ℤ) - 349 ≤ g.col_exp j → c_hi.IsFin → c_lo.IsFin →
            |c_hi.val| ≤ (2 : ℝ) ^ (1000 : ℤ) → |c_lo.val| ≤ (2 : ℝ) ^ (1000 : ℤ) → out.out_hi.IsFin))) ∧
    (∀ x : ℤ, (∀ i j, g.requested i j → ∀ c < parts cx, x ≠ i * g.ld_o + (j * parts cx + c : ℕ)) →
      after.o_hi x = before.o_hi x ∧ after.o_lo x = before.o_lo x ∧ after.o_3 x = before.o_3 x) ∧
    (g.has_o_lo = false → after.o_lo = before.o_lo) ∧ (g.has_o_3 = false → after.o_3 = before.o_3) := by
  rw [crt_entries_def] at run
  obtain ⟨whi, wlo, w3, wf⟩ := run
  set entries := (List.range (blocks * 128)).flatMap (thread_entries cx g) with entries_def
  set res := fun t : ℕ × ℕ × ℕ × ℕ => crt_entry M L cx g basis t.1 t.2.1 t.2.2.1 t.2.2.2 with res_def
  have per_pos : 0 < per cx := by cases cx <;> decide
  -- what an entry of the list is
  have shape : ∀ t ∈ entries, g.requested t.1 (t.2.1 + t.2.2.1) ∧ t.2.2.1 < per cx ∧ t.2.2.2 < parts cx ∧
      per cx ∣ t.2.1 := by
    intro t ht
    rw [entries_def, List.mem_flatMap] at ht
    obtain ⟨k, -, ht⟩ := ht
    unfold thread_entries at ht
    dsimp only at ht
    split_ifs at ht with out_
    · simp at ht
    · rw [List.mem_flatMap] at ht
      obtain ⟨v, hv, ht⟩ := ht
      rw [List.mem_range] at hv
      split_ifs at ht with skip
      · simp at ht
      · rw [List.mem_map] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        rw [List.mem_range] at hc
        rw [not_or] at out_ skip
        refine ⟨?_, hv, hc, dvd_mul_left _ _⟩
        dsimp only [CrtArgs.requested]
        refine ⟨by omega, by omega, fun low => ?_⟩
        have h : ¬_ := fun k => skip.2 ⟨low, k⟩
        exact not_lt.1 h
  -- every requested entry is in the list
  have covered : ∀ i j, g.requested i j → ∀ c < parts cx, (i, j / per cx * per cx, j % per cx, c) ∈ entries := by
    intro i j req c hc
    obtain ⟨hi, hj, hl⟩ := req
    have split : j / per cx * per cx + j % per cx = j := Nat.div_add_mod' j (per cx)
    have col : j / per cx < groups cx g.n_cols := by
      unfold groups
      rw [Nat.div_lt_iff_lt_mul per_pos]
      have h := Nat.div_add_mod' (g.n_cols + per cx - 1) (per cx)
      have := Nat.mod_lt (g.n_cols + per cx - 1) per_pos
      omega
    have grp : 0 < groups cx g.n_cols := lt_of_le_of_lt (Nat.zero_le _) col
    set k := i * groups cx g.n_cols + j / per cx with k_def
    have kdiv : k / groups cx g.n_cols = i := by
      rw [k_def, Nat.add_comm, Nat.add_mul_div_right _ _ grp, Nat.div_eq_of_lt col, Nat.zero_add]
    have kmod : k % groups cx g.n_cols = j / per cx := by
      rw [k_def, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col]
    have klt : k < blocks * 128 := by
      refine lt_of_lt_of_le ?_ call.threads
      calc k < i * groups cx g.n_cols + groups cx g.n_cols := by omega
        _ = (i + 1) * groups cx g.n_cols := by ring
        _ ≤ g.n_rows * groups cx g.n_cols := Nat.mul_le_mul_right _ hi
    rw [entries_def, List.mem_flatMap]
    refine ⟨k, List.mem_range.2 klt, ?_⟩
    unfold thread_entries
    dsimp only
    rw [kdiv, kmod]
    have first : ¬(i ≥ g.n_rows ∨ j / per cx * per cx ≥ g.n_cols ∨
        (g.lower = true ∧ ((j / per cx * per cx : ℕ) : ℤ) + g.col_off > i + g.row_off)) := by
      rintro (h | h | ⟨low, h⟩)
      · omega
      · omega
      · have := hl low
        omega
    rw [if_neg first, List.mem_flatMap]
    refine ⟨j % per cx, List.mem_range.2 (Nat.mod_lt _ per_pos), ?_⟩
    have second : ¬(j / per cx * per cx + j % per cx ≥ g.n_cols ∨
        (g.lower = true ∧ ((j / per cx * per cx + j % per cx : ℕ) : ℤ) + g.col_off > i + g.row_off)) := by
      rw [split]
      rintro (h | ⟨low, h⟩)
      · omega
      · have := hl low
        omega
    rw [if_neg second, List.mem_map]
    exact ⟨c, List.mem_range.2 hc, rfl⟩
  -- only that entry of the list writes at its place
  have only : ∀ i j, g.requested i j → ∀ c < parts cx, ∀ t ∈ entries,
      out_at cx g t = i * g.ld_o + (j * parts cx + c : ℕ) → t = (i, j / per cx * per cx, j % per cx, c) := by
    intro i j req c hc t ht at_eq
    obtain ⟨treq, tv, tc, tdvd⟩ := shape t ht
    obtain ⟨ti, tj0, tv', tc'⟩ := t
    dsimp only at treq tv tc tdvd
    unfold out_at at at_eq
    dsimp only at at_eq
    have inside : ∀ j c : ℕ, j < g.n_cols → c < parts cx →
        (0 : ℤ) ≤ (j * parts cx + c : ℕ) ∧ ((j * parts cx + c : ℕ) : ℤ) < g.ld_o := by
      intro j c hj hc
      refine ⟨Int.natCast_nonneg _, lt_of_lt_of_le ?_ call.layout⟩
      have h : j * parts cx + c < g.n_cols * parts cx :=
        calc j * parts cx + c < (j + 1) * parts cx := by rw [add_mul, one_mul]; omega
          _ ≤ g.n_cols * parts cx := Nat.mul_le_mul_right _ hj
      exact_mod_cast h
    obtain ⟨p0, p1⟩ := inside (tj0 + tv') tc' treq.2.1 tc
    obtain ⟨q0, q1⟩ := inside j c req.2.1 hc
    have ld : (0 : ℤ) < g.ld_o := lt_of_le_of_lt p0 p1
    have rows : (ti : ℤ) = (i : ℤ) := by
      have h := congrArg (fun z : ℤ => z / g.ld_o) at_eq
      simp only [add_comm ((_ : ℤ) * g.ld_o)] at h
      rwa [Int.add_mul_ediv_right _ _ ld.ne', Int.add_mul_ediv_right _ _ ld.ne', Int.ediv_eq_zero_of_lt p0 p1,
        Int.ediv_eq_zero_of_lt q0 q1, zero_add, zero_add] at h
    have rows' : ti = i := by exact_mod_cast rows
    subst rows'
    have col : (tj0 + tv') * parts cx + tc' = j * parts cx + c := by
      have h := add_left_cancel at_eq
      exact_mod_cast h
    have pp : 0 < parts cx := lt_of_le_of_lt (Nat.zero_le _) hc
    have cols : tj0 + tv' = j := by
      have h := congrArg (fun z : ℕ => z / parts cx) col
      simp only [Nat.add_comm (_ * parts cx)] at h
      rwa [Nat.add_mul_div_right _ _ pp, Nat.add_mul_div_right _ _ pp, Nat.div_eq_of_lt tc,
        Nat.div_eq_of_lt hc, Nat.zero_add, Nat.zero_add] at h
    have cc : tc' = c := by
      rw [cols] at col
      exact Nat.add_left_cancel col
    have vv : tv' = j % per cx := by
      rw [← cols, Nat.add_mod, Nat.mod_eq_zero_of_dvd tdvd, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt tv]
    have jj : tj0 = j / per cx * per cx := by
      have := Nat.div_add_mod' j (per cx)
      omega
    subst cc vv jj
    rfl
  -- what stands at a written place
  have written : ∀ (f : CrtOut → Float64Val) (b a : ℤ → Float64Val),
      Written (entries.map fun t => (out_at cx g t, f (res t))) b a →
      ∀ i j, g.requested i j → ∀ c < parts cx,
        a (i * g.ld_o + (j * parts cx + c : ℕ)) = f (res (i, j / per cx * per cx, j % per cx, c)) := by
    intro f b a w i j req c hc
    have place : out_at cx g (i, j / per cx * per cx, j % per cx, c) = i * g.ld_o + (j * parts cx + c : ℕ) := by
      unfold out_at
      dsimp only
      rw [Nat.div_add_mod' j (per cx)]
    refine w.eq (List.mem_map.2 ⟨_, covered i j req c hc, by rw [place]⟩) fun y hy => ?_
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hy
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e2, only i j req c hc t ht e1]
  -- the other places
  have other : ∀ (f : CrtOut → Float64Val) (b a : ℤ → Float64Val) (l : List (ℤ × Float64Val)), Written l b a →
      (∀ y ∈ l, ∃ t ∈ entries, y = (out_at cx g t, f (res t))) →
      ∀ x : ℤ, (∀ i j, g.requested i j → ∀ c < parts cx, x ≠ i * g.ld_o + (j * parts cx + c : ℕ)) → a x = b x := by
    intro f b a l w sub x no
    refine w.unchanged fun y hy => ?_
    obtain ⟨t, ht, e⟩ := sub _ hy
    obtain ⟨treq, -, tc, -⟩ := shape t ht
    exact no _ _ treq _ tc (Prod.mk.inj e).1
  have all_of : ∀ (f : CrtOut → Float64Val), ∀ y ∈ entries.map (fun t => (out_at cx g t, f (res t))),
      ∃ t ∈ entries, y = (out_at cx g t, f (res t)) := by
    intro f y hy
    obtain ⟨t, ht, e⟩ := List.mem_map.1 hy
    exact ⟨t, ht, e.symm⟩
  have maybe : ∀ (p : Bool) (f : CrtOut → Float64Val),
      ∀ y ∈ (if p = true then entries.map (fun t => (out_at cx g t, f (res t))) else []),
      ∃ t ∈ entries, y = (out_at cx g t, f (res t)) := by
    intro p f y hy
    split_ifs at hy
    · exact all_of f y hy
    · simp at hy
  refine ⟨fun i j req c hc => ?_, fun x no => ?_, fun h => ?_, fun h => ?_⟩
  · intro at_ in_at c_hi c_lo Z
    refine ⟨res (i, j / per cx * per cx, j % per cx, c), written (·.out_hi) _ _ whi i j req c hc, fun h => ?_,
      fun h => ?_, fun quiet => ?_⟩
    · rw [if_pos h] at wlo
      exact written (·.out_lo) _ _ wlo i j req c hc
    · rw [if_pos h] at w3
      exact written (·.out_3) _ _ w3 i j req c hc
    · have good : ¬(res (i, j / per cx * per cx, j % per cx, c)).fail := fun h =>
        quiet (wf.2 ⟨_, covered i j req c hc, h⟩)
      have split : j / per cx * per cx + j % per cx = j := Nat.div_add_mod' j (per cx)
      have h := crt_entries_value M call (i := i) (j0 := j / per cx * per cx) (v := j % per cx) (c := c)
        (by rw [split]; exact req) (Nat.mod_lt _ per_pos) hc
      dsimp only at h
      rw [split] at h
      exact h good
  · exact ⟨other (·.out_hi) _ _ _ whi (all_of _) x no, other (·.out_lo) _ _ _ wlo (maybe _ _) x no,
      other (·.out_3) _ _ _ w3 (maybe _ _) x no⟩
  · rw [if_neg (by simp [h])] at wlo
    exact funext fun x => wlo.unchanged (fun _ => by simp)
  · rw [if_neg (by simp [h])] at w3
    exact funext fun x => w3.unchanged (fun _ => by simp)

/-! ## The assumptions can hold together -/

/-- A plan without moduli, with the digits of `P = 1024`, for the examples. -/
noncomputable def examplePlan : ModPlan :=
  { n_mod := 0, n_chan := 0, n_digits := 2, n_words := 2, modulus := fun _ => 1, magic := fun _ => 0,
    kind := fun _ => 0, chan0 := fun _ => 0, byte_w := fun _ _ => 0, byte_w_j := fun _ _ => 0, off_re := fun _ => 0,
    off_plus := fun _ => 0, off_minus := fun _ => 0, crt_re := fun _ _ => float64Zero,
    crt_im := fun _ _ => float64Zero, prod_digits := fun l => exactly (digit38 1024 l), quot1 := float64Zero,
    quot2 := float64Zero, quot3 := float64Zero }

/-- `nearest_int128.contract`: `x = 0`, `f = 1`. -/
example (M : ArithModel) := nearest_int128.contract M (x := float64Zero) (f := float64One) (t := 0)
  (by norm_num) (by norm_num) trivial (by simp [float64One, Float64Val.val]) rfl

/-- `crt_finish.contract`: all digits 0, `N = 0`, `P = 1024`, both scales 1. -/
example (M : ArithModel) := crt_finish.contract M (L := 2) (P := 1024) (B := 0) (a := fun _ => float64Zero)
  (basis := examplePlan) (bound := float64One) (sc1 := float64One) (sc2 := float64One) (c_hi := float64Zero)
  (c_lo := float64Zero) (N := 0) (g1 := 0) (g2 := 0) (aZ := fun _ => 0) (by norm_num) (by norm_num)
  (fun _ _ => ⟨trivial, by simp [val_float64Zero], by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)
  (fun _ _ => rfl) (by simp [examplePlan, isFin_float64Zero, val_float64Zero])
  ⟨by simp [float64One], fun _ => by simp [float64One, Float64Val.val]⟩
  ⟨trivial, by simp [float64One, Float64Val.val]⟩ ⟨trivial, by simp [float64One, Float64Val.val]⟩
  (by norm_num) (by norm_num) rfl

/-- The moduli 256 and 3 for a real matrix, with their weights 513 and 256 modulo `P = 768`. -/
noncomputable def examplePlan2 : ModPlan :=
  { examplePlan with
    n_mod := 2, n_chan := 2
    modulus := fun m => if m = 0 then 256 else 3
    chan0 := fun m => m
    crt_re := fun m l => exactly (digit38 (if m = 0 then 513 else 256) l)
    prod_digits := fun l => exactly (digit38 768 l) }

lemma examplePlan2_product : plan_product examplePlan2 = 768 := by
  simp [plan_product, examplePlan2, Finset.prod_range_succ]

lemma examplePlan2_tables : CrtTables false 2 examplePlan2 (fun _ => 0) := by
  have two : ∀ m < examplePlan2.n_mod, m = 0 ∨ m = 1 := fun m hm => by
    change m < 2 at hm; omega
  refine ⟨fun m hm => ?_, fun m hm m' hm' ne => ?_, fun m _ => rfl, ?_, by norm_num, ?_, fun m hm c hc => ?_⟩
  · rcases two m hm with rfl | rfl <;> simp [examplePlan2]
  · rcases two m hm with rfl | rfl <;> rcases two m' hm' with rfl | rfl <;>
      first
      | exact absurd rfl ne
      | (simp only [examplePlan2]; norm_num [Nat.coprime_iff_gcd_eq_one])
  · simp [examplePlan2, examplePlan, Finset.sum_range_succ]
  · rw [examplePlan2_product]; norm_num
  · obtain rfl : c = 0 := by simpa [parts] using hc
    rw [examplePlan2_product]
    rcases two m hm with rfl | rfl
    · refine ⟨513, by norm_num, fun l _ => rfl, fun m' hm' ne => ?_, by simp [weight_unit, examplePlan2]⟩
      rcases two m' hm' with rfl | rfl
      · exact absurd rfl ne
      · simp [examplePlan2]
    · refine ⟨256, by norm_num, fun l _ => rfl, fun m' hm' ne => ?_, by simp [weight_unit, examplePlan2]⟩
      rcases two m' hm' with rfl | rfl
      · simp [examplePlan2]
      · exact absurd rfl ne

/-- `accumulate_digits.contract`: the two moduli, digits 0. -/
example (M : ArithModel) := accumulate_digits.contract M (V := 4) (res := fun _ => 0) (p := 0) (chan_stride := 4)
  examplePlan2_tables (by decide) (digits := fun _ _ _ => float64Zero) (fun _ _ _ => rfl) rfl

/-- `row_rests.contract`: one row with one number 0. -/
example (M : ArithModel) := row_rests.contract M
  (D := { hi := fun _ => float64Zero, lo := none, ld := 1, n_vals := 1, shift := 0, inner_exp := none,
          inner_sign := 1 })
  (partial_ := fun _ => float64Zero) (n_part := 1) (n_rows := 1) (blocks := 1) (norm := fun _ => float64Zero)
  (row_exp := fun _ => 0) (bits := 24) (before := ⟨fun _ => .nan, fun _ => .nan, False⟩)
  (by intro a ha; interval_cases a; decide) (fun _ _ => by simp [Rows.e, inner_e]) (by norm_num) (by norm_num)
  (by norm_num)
  (fun _ _ => ⟨nonNegOrInf_zero, fun _ => ⟨fun _ _ => ⟨trivial, fun _ h => by simp [Rows.low] at h⟩, by
    simp [Rows.weighted, weighted_sq, Rows.high, Rows.low, low_val, val_float64Zero]⟩⟩)
  (fun _ _ _ _ => ⟨nonNegOrInf_zero, fun _ => by
    have zero : rintZ 0 = 0 := by norm_num [rintZ]
    refine ⟨trivial, ?_, fun _ _ _ => ?_⟩ <;>
      simp [Rows.distance, Rows.h, Rows.l, Rows.high, Rows.low, low_val, val_float64Zero, zero]⟩) rfl

/-- `row_norms_by_warp.contract`: one row with one number 0, one block. -/
example (M : ArithModel) := row_norms_by_warp.contract M
  (D := { hi := fun _ => float64Zero, lo := none, ld := 1, n_vals := 1, shift := 0, inner_exp := none,
          inner_sign := 1 })
  (n_rows := 1) (blocks := 1) (bits := 24) (before := ⟨fun _ => .nan, some fun _ => 0, False⟩)
  (fun _ _ => by simp [Rows.e, inner_e]) (by norm_num) rfl

/-- The call of the examples for `row_integers`: one row with one number, `quantise`, with channels. -/
def exampleRowArgs : RowIntegerArgs :=
  { ld := 1, n_rows := 1, n_inner := 1, inner_padded := 128, row_exp := fun _ => 0, inner_exp := none,
    inner_sign := 1, conj := false, quantise := true, chan_stride := 128, no_channels := false, has_lo := false }

/-- The arrays of these examples: the number is 0. -/
def exampleArrays : RowArrays := ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => 0, fun _ => .nan⟩

/-- `row_integers.contract`: `W = 2`, no modulus. -/
lemma exampleRowCall : RowCall false 2 exampleRowArgs examplePlan (fun _ => 0) 24 1 1 exampleArrays where
  padded := by norm_num [exampleRowArgs]
  length := by norm_num [exampleRowArgs]
  rows_covered := by norm_num [exampleRowArgs]
  entries_covered := by norm_num [exampleRowArgs]
  layout := by simp [exampleRowArgs, parts]
  exps := fun _ _ => by simp [exampleRowArgs, RowIntegerArgs.rows, Rows.e, inner_e]
  bits_range := by norm_num
  words := by norm_num
  tables := fun _ =>
    { words := Or.inl rfl
      count := by simp [examplePlan]
      range := fun m hm => by simp [examplePlan] at hm
      magic := fun m hm => by simp [examplePlan] at hm
      kinds := fun m hm => by simp [examplePlan] at hm
      weight := fun m hm => by simp [examplePlan] at hm
      off_re := fun m hm => by simp [examplePlan] at hm
      split := fun m hm => by simp [examplePlan] at hm
      inert := fun m hm => by simp [examplePlan] at hm }
  channel_stride := by norm_num [exampleRowArgs]
  channels_apart := fun m hm => by simp [examplePlan] at hm

/-- `row_integers.second_call`: two calls on these arrays. -/
example (M : ArithModel) : True := by
  obtain ⟨after, run⟩ := row_integers.exists_result M false 2 exampleRowArgs examplePlan 1 1 exampleArrays
  obtain ⟨again, run'⟩ := row_integers.exists_result M false 2 exampleRowArgs examplePlan 1 1 after
  have := row_integers.second_call M exampleRowCall rfl run run' (i := 0) (by decide) (by decide) (fun p _ => by
    have zero : ∀ a, (exampleRowArgs.rows false exampleArrays).h 0 a = 0 ∧
        (exampleRowArgs.rows false exampleArrays).l 0 a = 0 := fun a => by
      simp [Rows.h, Rows.l, Rows.high, Rows.low, low_val, RowIntegerArgs.rows, exampleRowArgs, exampleArrays,
        val_float64Zero]
    refine ⟨⟨trivial, fun _ h => by simp [Rows.low, RowIntegerArgs.rows, exampleRowArgs] at h⟩, ?_⟩
    rw [(zero p).1, (zero p).2]
    simp only [abs_zero, zero_mul, and_self]
    positivity)
  trivial

/-- The tables of `emit_residues` can be right: a complex matrix, the split modulus 5 with `j = 2`, the inert
modulus 3, two words. -/
example : EmitTables true 2
    { examplePlan with
      n_mod := 2
      modulus := fun m => if m = 0 then 5 else 3
      magic := fun m => if m = 0 then 858993460 else 1431655766
      kind := fun m => if m = 0 then 1 else 2
      byte_w := fun m t => BitVec.ofNat 32 (byte_weights (if m = 0 then 5 else 3) 1 t)
      byte_w_j := fun _ t => BitVec.ofNat 32 (byte_weights 5 2 t)
      off_re := fun _ => BitVec.ofNat 32 (nonneg_mod (-(2 ^ 63)) 3 + 1)
      off_plus := fun m => if m = 0 then BitVec.ofNat 32 (nonneg_mod (-3 * 2 ^ 63) 5 + 2)
        else BitVec.ofNat 32 (nonneg_mod (-2 * 2 ^ 63) 3 + 1)
      off_minus := fun _ => BitVec.ofNat 32 (nonneg_mod (2 ^ 63) 5 + 2 + 5 * ((2 ^ 20 + 4) / 5)) }
    (fun _ => 2) := by
  have two : ∀ m < 2, m = 0 ∨ m = 1 := fun m hm => by omega
  refine ⟨Or.inl rfl, by norm_num, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_, fun m hm t ht => ?_,
    fun m hm k => ?_, fun m hm k => ?_, fun m hm k => ?_⟩ <;> rcases two m hm with rfl | rfl
  all_goals first
    | (simp at k; done)
    | skip
  all_goals first
    | (norm_num; done)
    | rfl
    | (rcases two t ht with rfl | rfl <;> decide +kernel)
    | (refine ⟨by decide, fun t ht => ?_, by decide +kernel, by decide +kernel⟩
       rcases two t ht with rfl | rfl <;> decide +kernel)

/-- `crt_entries.contract`: a tile of one entry `0`, the moduli 256 and 3, all bytes 0. -/
example : CrtCall false 2
    { res := fun _ => 0, chan_stride := 4, cols_padded := 4, n_rows := 1, n_cols := 1, row_exp := fun _ => 0,
      col_exp := fun _ => 0, int_norm_a := fun _ => float64Zero, int_norm_b := fun _ => float64Zero,
      alpha := float64One, c_hi := none, c_lo := none, ld_c := 0, has_o_lo := true, has_o_3 := false, ld_o := 1,
      lower := false, row_off := 0, col_off := 0 }
    examplePlan2 (fun _ => 0) 0 0 0 (fun _ _ _ => 0) 1 where
  L_range := by norm_num
  tables := examplePlan2_tables
  prod := fun l _ => by rw [examplePlan2_product]; rfl
  quot := by simp [examplePlan2, examplePlan, isFin_float64Zero, val_float64Zero]
  size_P := by rw [examplePlan2_product]; norm_num
  bytes := fun i j _ m hm => by
    have two : m = 0 ∨ m = 1 := by change m < 2 at hm; omega
    refine ⟨fun c' _ => ?_, fun _ => ?_, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
    · rcases two with rfl | rfl <;> simp [entry_byte, examplePlan2]
    · simp [entry_byte]
  norm_a := fun _ _ _ => by simp [isFin_float64Zero, val_float64Zero]
  norm_b := fun _ _ _ => by simp [isFin_float64Zero, val_float64Zero]
  bits_sum := le_rfl
  G_bound := fun _ _ _ _ _ => by simp [val_float64Zero]
  exps := fun _ _ _ => by norm_num
  alpha := ⟨trivial, 0, by norm_num, by norm_num, by simp [float64One, Float64Val.val]⟩
  threads := by decide
  layout := by simp [parts]

end arith.kernels.residue_product

#print axioms arith.kernels.residue_product.nearest_int128.contract
#print axioms arith.kernels.residue_product.emit_residues.contract
#print axioms arith.kernels.residue_product.accumulate_digits.contract
#print axioms arith.kernels.residue_product.modEq_prod
#print axioms arith.kernels.residue_product.pow2i_val
#print axioms arith.kernels.residue_product.etaMin_le_abs
#print axioms arith.kernels.residue_product.dsqrt_ru_spec
#print axioms arith.kernels.residue_product.rn_intCast
#print axioms arith.kernels.residue_product.centred_mod_byte
#print axioms arith.kernels.residue_product.pack_bytes_byte
#print axioms arith.kernels.residue_product.dot_bytes_toNat
#print axioms arith.kernels.residue_product.crt_partial_sums
#print axioms arith.kernels.residue_product.push_triple_int
#print axioms arith.kernels.residue_product.sum_row_positions
#print axioms arith.kernels.residue_product.row_norm_of_sum
#print axioms arith.kernels.residue_product.crt_finish.contract
#print axioms arith.kernels.residue_product.row_square_sum.contract
#print axioms arith.kernels.residue_product.store_row_norm.contract
#print axioms arith.kernels.residue_product.row_norms_by_warp.contract
#print axioms arith.kernels.residue_product.row_norms_by_block.exists_result
#print axioms arith.kernels.residue_product.row_norms_by_block.contract
#print axioms arith.kernels.residue_product.row_rests.contract
#print axioms arith.kernels.residue_product.row_integers.exists_result
#print axioms arith.kernels.residue_product.row_integers.contract
#print axioms arith.kernels.residue_product.row_integers.second_call
#print axioms arith.kernels.residue_product.crt_entries.exists_result
#print axioms arith.kernels.residue_product.crt_entries.contract
