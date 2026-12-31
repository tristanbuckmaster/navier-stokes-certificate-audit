import Audit.Common.Float
import NSOrbit.Statements.Rnd2aDefsA
import NSOrbit.Proofs.LapRnd106Main
import Audit.arith.kernels.residue_product
import Audit.Common.Prog
import NSOrbit.Statements.Part2Links
import NSOrbit.Statements.Rnd2bDefsA

/-!
# `arith/residue_product.py`: exact matrix products through remainders, and the bound of their error

Page: `residue_product.md`. For each function: a definition with its name that follows its steps, and one theorem
`name.contract`.

Here: `residue_products`, `modular_tile` (only the step of lines 434-439), `error_bound`, `to_integers` (line 401,
line 410, and what the three kernels conclude, from the theorems of `kernels/residue_product.lean`), `crt_tile`,
`product_of_integers` (from `crt_entries.contract` and `modular_tile`; the supplier of their factors and the forms
that `arith/balls.lean` uses are in `ProductOfIntegers.lean`).
In the section at the end of the file: `choose_moduli`, `square_root_of_minus_one`, `ModuliPlan.digits`, `exact_pow2`.

One lemma of the supporting files carries all sums of remainders: `LapRnd106Main.residueLaunch_spec` (one start of a
kernel, one entry) with `rnd_106` (several starts). It is used here and in `elimination/stored_forms.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (residueLaunch residueSum modularLaunches launchStep ceilDiv errorBound RowInts)
open NSOrbit.JoinSec5B (float64OneAddPow2Neg48 float64Pow2Neg145)
open scoped BigOperators Int

namespace arith.residue_product

/-! ## `residue_products`, lines 286-318 -/

/-- Lines 289-294: the tile `(tm, tn)` of the program with number `tile`, for `n_m x n_n` tiles. The tiles are numbered
in groups of `GROUP = 8` rows of tiles (the value of all calls). -/
def tile_pos (n_m n_n tile : ℕ) : ℕ × ℕ :=
  let per_group := 8 * n_n
  let group_first := tile / per_group * 8
  let group_rows := min (n_m - group_first) 8
  (group_first + tile % per_group % group_rows, tile % per_group / group_rows)

private lemma tile_pos_range {n_m n_n tile : ℕ} (h : tile < n_m * n_n) :
    (tile_pos n_m n_n tile).1 < n_m ∧ (tile_pos n_m n_n tile).2 < n_n ∧
      (tile_pos n_m n_n tile).1 / 8 = tile / (8 * n_n) ∧
      tile % (8 * n_n) = (tile_pos n_m n_n tile).2 * min (n_m - tile / (8 * n_n) * 8) 8 +
        (tile_pos n_m n_n tile).1 % 8 := by
  have hn : 0 < n_n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have hper : 0 < 8 * n_n := by omega
  have split := Nat.div_add_mod tile (8 * n_n)
  have low := Nat.mod_lt tile hper
  obtain ⟨q, hq⟩ : ∃ q, q = tile / (8 * n_n) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = tile % (8 * n_n) := ⟨_, rfl⟩
  unfold tile_pos
  dsimp only
  rw [← hq, ← hr]
  rw [← hq, ← hr] at split
  rw [← hr] at low
  have qm : q * 8 < n_m := by
    have : q * 8 * n_n < n_m * n_n := by
      have e : q * 8 * n_n = 8 * n_n * q := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨G, hG⟩ : ∃ G, G = min (n_m - q * 8) 8 := ⟨_, rfl⟩
  rw [← hG]
  have G0 : 0 < G := by omega
  have G8 : G ≤ 8 := by omega
  have rG : r < G * n_n := by
    by_cases c : 8 ≤ n_m - q * 8
    · rw [show G = 8 by omega]; exact low
    · have eG : G = n_m - q * 8 := by omega
      have e1 : n_m * n_n = G * n_n + 8 * n_n * q := by
        rw [show n_m = G + q * 8 by omega]; ring
      omega
  have rm := Nat.mod_lt r G0
  have rd : r / G < n_n := Nat.div_lt_of_lt_mul rG
  have first : (q * 8 + r % G) / 8 = q := by omega
  have second : (q * 8 + r % G) % 8 = r % G := by omega
  refine ⟨by omega, rd, first, ?_⟩
  rw [second]
  exact (Nat.div_add_mod' r G).symm

/-- Every program number gives a tile of the matrix, and every tile of the matrix has exactly one program number. -/
theorem tile_pos.once (n_m n_n : ℕ) :
    (∀ tile < n_m * n_n, (tile_pos n_m n_n tile).1 < n_m ∧ (tile_pos n_m n_n tile).2 < n_n) ∧
    ∀ tm < n_m, ∀ tn < n_n, ∃! tile, tile < n_m * n_n ∧ tile_pos n_m n_n tile = (tm, tn) := by
  refine ⟨fun t h => ⟨(tile_pos_range h).1, (tile_pos_range h).2.1⟩, fun tm htm tn htn => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = tm / 8 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = min (n_m - q * 8) 8 := ⟨_, rfl⟩
  have G0 : 0 < G := by omega
  have G8 : G ≤ 8 := by omega
  have mG : tm % 8 < G := by omega
  have low : tn * G + tm % 8 < G * n_n := by
    have : (tn + 1) * G ≤ n_n * G := Nat.mul_le_mul_right G htn
    rw [Nat.add_mul, one_mul, Nat.mul_comm n_n] at this
    omega
  have low8 : tn * G + tm % 8 < 8 * n_n := lt_of_lt_of_le low (Nat.mul_le_mul_right _ G8)
  have per : 0 < 8 * n_n := by omega
  have dv : (8 * n_n * q + (tn * G + tm % 8)) / (8 * n_n) = q := by
    rw [Nat.mul_add_div per, Nat.div_eq_of_lt low8, add_zero]
  have md : (8 * n_n * q + (tn * G + tm % 8)) % (8 * n_n) = tn * G + tm % 8 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt low8]
  have inside : 8 * n_n * q + (tn * G + tm % 8) < n_m * n_n := by
    have e1 : 8 * n_n * q + G * n_n = (q * 8 + G) * n_n := by ring
    have e2 : (q * 8 + G) * n_n ≤ n_m * n_n := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨8 * n_n * q + (tn * G + tm % 8), ⟨inside, ?_⟩, ?_⟩
  · have gd : (tn * G + tm % 8) / G = tn := by
      rw [Nat.mul_comm tn, Nat.mul_add_div G0, Nat.div_eq_of_lt mG, add_zero]
    have gm : (tn * G + tm % 8) % G = tm % 8 := by
      rw [Nat.mul_comm tn, Nat.mul_add_mod, Nat.mod_eq_of_lt mG]
    unfold tile_pos
    dsimp only
    rw [dv, md, ← hG, gd, gm]
    exact Prod.ext (by dsimp only; omega) rfl
  · rintro t ⟨ht, hp⟩
    obtain ⟨-, -, d, m⟩ := tile_pos_range ht
    rw [hp] at d m
    dsimp only at d m
    rw [← d, ← hq, ← hG] at m
    have := Nat.div_add_mod t (8 * n_n)
    rw [← d, ← hq, m] at this
    exact this.symm

/-- Line 296: with `LOWER` the tile `(tm, tn)` is left out, because all its entries `(i, j)` have `j > i + diag`. -/
def skipped (LOWER : Bool) (diag : ℤ) (tm tn : ℕ) : Prop := LOWER = true ∧ (tm : ℤ) * 128 + 128 - 1 + diag < tn * 256

instance (LOWER : Bool) (diag : ℤ) (tm tn : ℕ) : Decidable (skipped LOWER diag tm tn) := by
  unfold skipped; infer_instance

/-- A tile is left out exactly if `LOWER` is set and every entry of it has `j > i + diag`. -/
theorem skipped_iff (LOWER : Bool) (diag : ℤ) (tm tn : ℕ) :
    skipped LOWER diag tm tn ↔
      LOWER = true ∧ ∀ i j : ℕ, i / 128 = tm → j / 256 = tn → (i : ℤ) + diag < j := by
  unfold skipped
  refine and_congr_right fun _ => ⟨fun h i j hi hj => by omega, fun h => ?_⟩
  have := h (tm * 128 + 127) (tn * 256) (by omega) (by omega)
  push_cast at this
  omega

/-- `residue_products`, lines 286-318, for one channel (`program_id(1)` chooses the channel; the channels do not meet).
`a`, `b` are the remainders of the two factors in this channel (row, position), `c` the result matrix before the start.
`p` is the modulus; its table row is `[p, 2^32 // p, lift]` (`channel_table`), and `residueLaunch` of the supporting files
does with it exactly the steps of lines 299-317: the 32-bit sum, `x = s + lift`, the quotient by the upper half of a
product, one subtraction of `p`, and with `ADD` the old byte and one more subtraction. `BM = 128`, `BN = 256`,
`BK = 128`, `GROUP = 8`. The loop over `k` takes whole blocks of 128. -/
noncomputable def residue_products (p : ℕ) (a b : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℕ)
    (row_a0 row_b0 k_start inner_n n_m n_n : ℕ) (diag : ℤ) (LOWER ADD : Bool) : ℕ → ℕ → ℕ :=
  fun I J =>
    open Classical in
    if (∃ tile < n_m * n_n, tile_pos n_m n_n tile = (I / 128, J / 256)) ∧ ¬skipped LOWER diag (I / 128) (J / 256) then
      residueLaunch p (if ADD then some (c I J) else none)
        ((List.range ((inner_n + 127) / 128 * 128)).map fun k =>
          (a (row_a0 + I) (k_start + k), b (row_b0 + J) (k_start + k)))
    else c I J

private lemma tile_exists_iff {n_m n_n tm tn : ℕ} :
    (∃ tile < n_m * n_n, tile_pos n_m n_n tile = (tm, tn)) ↔ tm < n_m ∧ tn < n_n := by
  constructor
  · rintro ⟨t, ht, h⟩
    have := (tile_pos.once n_m n_n).1 t ht
    rw [h] at this; exact this
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ⟨ht, h⟩, -⟩ := (tile_pos.once n_m n_n).2 tm h1 tn h2
    exact ⟨t, ht, h⟩

/-- Page, `residue_products`. Assumes: `2 ≤ p ≤ 256` (table row); the number of terms is a multiple of 128 and at most
131056 (caller, lines 434-439); the remainders are signed bytes; with `ADD` the result holds numbers in `0 .. p-1` in
the tiles that are not left out (a tile left out is never written, so nothing is known about its bytes).
Concludes: each tile is handled by exactly one run; in a tile that is not left out every entry becomes a byte in
`0 .. p-1` congruent to the sum of the products (plus the old entry with `ADD`); every other entry stays. -/
theorem residue_products.contract {p : ℕ} (p_range : 2 ≤ p ∧ p ≤ 256) {a b : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℕ}
    {row_a0 row_b0 k_start inner_n n_m n_n : ℕ} {diag : ℤ} {LOWER ADD : Bool}
    (inner : 128 ∣ inner_n ∧ inner_n ≤ 131056) (bytes_a : ∀ i k, -128 ≤ a i k ∧ a i k ≤ 127)
    (bytes_b : ∀ j k, -128 ≤ b j k ∧ b j k ≤ 127)
    (old : ADD = true → ∀ I J, I < n_m * 128 → J < n_n * 256 → ¬skipped LOWER diag (I / 128) (J / 256) → c I J < p) :
    let out := residue_products p a b c row_a0 row_b0 k_start inner_n n_m n_n diag LOWER ADD
    ((∀ tile < n_m * n_n, (tile_pos n_m n_n tile).1 < n_m ∧ (tile_pos n_m n_n tile).2 < n_n) ∧
      ∀ tm < n_m, ∀ tn < n_n, ∃! tile, tile < n_m * n_n ∧ tile_pos n_m n_n tile = (tm, tn)) ∧
    (∀ I J, I < n_m * 128 → J < n_n * 256 → ¬skipped LOWER diag (I / 128) (J / 256) →
      out I J < p ∧ (out I J : ℤ) ≡ (∑ k ∈ Finset.range inner_n, a (row_a0 + I) (k_start + k) * b (row_b0 + J) (k_start + k))
        + (if ADD then (c I J : ℤ) else 0) [ZMOD p]) ∧
    (∀ I J, n_m * 128 ≤ I ∨ n_n * 256 ≤ J ∨ skipped LOWER diag (I / 128) (J / 256) → out I J = c I J) := by
  intro out
  have len : (inner_n + 127) / 128 * 128 = inner_n := by
    obtain ⟨d, rfl⟩ := inner.1; omega
  refine ⟨tile_pos.once n_m n_n, fun I J hI hJ ns => ?_, fun I J h => ?_⟩
  · have ex : ∃ tile < n_m * n_n, tile_pos n_m n_n tile = (I / 128, J / 256) :=
      tile_exists_iff.2 ⟨by omega, by omega⟩
    have eo : out I J = residueLaunch p (if ADD then some (c I J) else none)
        ((List.range inner_n).map fun k => (a (row_a0 + I) (k_start + k), b (row_b0 + J) (k_start + k))) := by
      simp only [out, residue_products]
      rw [if_pos ⟨ex, ns⟩, len]
    have prev : ∀ x, (if ADD then some (c I J) else none) = some x → x < p := by
      intro x hx
      cases hA : ADD with
      | false => simp [hA] at hx
      | true => simp [hA] at hx; exact hx ▸ old hA I J hI hJ ns
    have short : inner_n ≤ 130944 := by
      obtain ⟨d, hd⟩ := inner.1
      have := inner.2; omega
    have spec := LapRnd106Main.residueLaunch_spec p_range.1 p_range.2 _ prev
      ((List.range inner_n).map fun k => (a (row_a0 + I) (k_start + k), b (row_b0 + J) (k_start + k)))
      (by simpa using short) (fun t ht => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
        have h1 := bytes_a (row_a0 + I) (k_start + k)
        have h2 := bytes_b (row_b0 + J) (k_start + k)
        exact ⟨abs_le.2 ⟨h1.1, by omega⟩, abs_le.2 ⟨h2.1, by omega⟩⟩)
    dsimp only at spec
    rw [eo]
    have sum : (((List.range inner_n).map fun k => (a (row_a0 + I) (k_start + k), b (row_b0 + J) (k_start + k))).map
        fun t => t.1 * t.2).sum =
        ∑ k ∈ Finset.range inner_n, a (row_a0 + I) (k_start + k) * b (row_b0 + J) (k_start + k) := by
      rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      rfl
    refine ⟨spec.1, ?_⟩
    convert spec.2 using 1
    rw [sum, add_comm]
    cases ADD <;> simp
  · simp only [out, residue_products]
    refine if_neg fun ⟨ex, ns⟩ => ?_
    have := tile_exists_iff.1 ex
    rcases h with h | h | h
    · omega
    · omega
    · exact ns h

/-- The assumptions of `residue_products.contract` can hold together. -/
example := residue_products.contract (p := 7) ⟨by norm_num, by norm_num⟩ (a := fun _ _ => 1) (b := fun _ _ => -1)
  (c := fun _ _ => 3) (row_a0 := 0) (row_b0 := 0) (k_start := 0) (inner_n := 128) (n_m := 1) (n_n := 1) (diag := 0)
  (LOWER := true) (ADD := true) ⟨by norm_num, by norm_num⟩ (fun _ _ => ⟨by norm_num, by norm_num⟩)
  (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ _ _ _ _ => by norm_num)

/-! ## `modular_tile`, the step of lines 434-439 -/

/-- `modular_tile`, ONE STEP: lines 434-439, one channel. In every call `k0 = 0`, `k1 = inner_padded = K` and
`add = False`. The inner length is cut into pieces of `(131056 // 128) * 128 = 130944`; the first start writes, the
later ones add (`ADD = add or k > k0`). `buf` is the buffer before, `i0`, `j0` the first row and column. -/
noncomputable def modular_tile (p : ℕ) (a b : ℕ → ℕ → ℤ) (buf : ℕ → ℕ → ℕ) (i0 j0 K n_m n_n : ℕ) (diag : ℤ)
    (LOWER : Bool) : ℕ → ℕ → ℕ :=
  let step := 131056 / 128 * 128
  (List.range ((K + step - 1) / step)).foldl (fun buf i =>
    residue_products p a b buf i0 j0 (i * step) (min step (K - i * step)) n_m n_n diag LOWER (decide (0 < i))) buf

/-- Page, `modular_tile`, the step. Assumes: `2 ≤ p ≤ 256`; signed bytes; the padded inner length `K` is a positive
multiple of 128 (`to_integers` tests at least one column). Concludes: every wanted entry is a byte in `0 .. p-1`
congruent to the sum of the products of the STORED remainders over the whole padded length, whatever the buffer held
before. With `diag` (`LOWER`) this is claimed for the entries with `j ≤ i + diag`.
That both factors have the same true inner length is not used here; the page has it as OPEN for the callers. -/
theorem modular_tile.contract {p : ℕ} (p_range : 2 ≤ p ∧ p ≤ 256) {a b : ℕ → ℕ → ℤ} {buf : ℕ → ℕ → ℕ}
    {i0 j0 K n_m n_n : ℕ} {diag : ℤ} {LOWER : Bool} (length : 128 ∣ K ∧ 0 < K)
    (bytes_a : ∀ i k, -128 ≤ a i k ∧ a i k ≤ 127) (bytes_b : ∀ j k, -128 ≤ b j k ∧ b j k ≤ 127) :
    ∀ I J, I < n_m * 128 → J < n_n * 256 → (LOWER = true → (J : ℤ) ≤ I + diag) →
      let out := modular_tile p a b buf i0 j0 K n_m n_n diag LOWER I J
      out < p ∧ (out : ℤ) ≡ (∑ k ∈ Finset.range K, a (i0 + I) k * b (j0 + J) k) [ZMOD p] := by
  intro I J hI hJ low
  have ns : ¬skipped LOWER diag (I / 128) (J / 256) := by
    rintro ⟨hl, h⟩
    have := low hl
    omega
  have ex : ∃ tile < n_m * n_n, tile_pos n_m n_n tile = (I / 128, J / 256) :=
    tile_exists_iff.2 ⟨by omega, by omega⟩
  set x : ℕ → ℤ := fun k => a (i0 + I) k with hx
  set y : ℕ → ℤ := fun k => b (j0 + J) k with hy
  set piece : ℕ → List (ℤ × ℤ) := fun i => (List.range (min launchStep (K - i * launchStep))).map fun k =>
    (x (i * launchStep + k), y (i * launchStep + k)) with hpiece
  set G : ℕ → (ℕ → ℕ → ℕ) := fun n => (List.range n).foldl (fun buf i =>
    residue_products p a b buf i0 j0 (i * 130944) (min 130944 (K - i * 130944)) n_m n_n diag LOWER (decide (0 < i))) buf
    with hG
  have st : launchStep = 130944 := by decide
  have run : ∀ n, ((List.range n).map piece).foldl (fun (s : Option ℕ) t => some (residueLaunch p s t)) none =
      if n = 0 then none else some (G n I J) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have len : (min 130944 (K - n * 130944) + 127) / 128 * 128 = min 130944 (K - n * 130944) := by
        obtain ⟨d, hd⟩ := length.1
        omega
      have eG : G (n + 1) = residue_products p a b (G n) i0 j0 (n * 130944) (min 130944 (K - n * 130944))
          n_m n_n diag LOWER (decide (0 < n)) := by
        simp only [hG, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have acc : (if n = 0 then none else some (G n I J)) =
          (if decide (0 < n) then some (G n I J) else none) := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · simp [h, h.ne']
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, Nat.add_one_ne_zero, if_false]
      rw [acc, eG]
      simp only [residue_products]
      have cond : (∃ tile < n_m * n_n, tile_pos n_m n_n tile = (I / 128, J / 256)) ∧
          ¬skipped LOWER diag (I / 128) (J / 256) := ⟨ex, ns⟩
      rw [if_pos cond, len]
      simp only [hpiece, hx, hy, st]
  have pos : (K + launchStep - 1) / launchStep ≠ 0 := by
    have := length.2
    rw [st]; omega
  have value : modular_tile p a b buf i0 j0 K n_m n_n diag LOWER I J =
      residueSum p (modularLaunches K x y) := by
    have e1 : modularLaunches K x y = (List.range ((K + launchStep - 1) / launchStep)).map piece := rfl
    have e2 : modular_tile p a b buf i0 j0 K n_m n_n diag LOWER = G ((K + launchStep - 1) / launchStep) := by
      rw [st]; rfl
    unfold residueSum
    rw [e1, run, if_neg pos, e2]
    rfl
  have spec := rnd_106.2 p K x y p_range.1 p_range.2 (fun k _ => by
    have h1 := bytes_a (i0 + I) k
    have h2 := bytes_b (j0 + J) k
    exact ⟨abs_le.2 ⟨h1.1, by simp only [hx]; omega⟩, abs_le.2 ⟨h2.1, by simp only [hy]; omega⟩⟩)
  intro out
  have eo : out = residueSum p (modularLaunches K x y) := value
  rw [eo]
  exact spec

/-- The assumptions of `modular_tile.contract` can hold together. -/
example := modular_tile.contract (p := 7) ⟨by norm_num, by norm_num⟩ (a := fun _ _ => 1) (b := fun _ _ => -1)
  (buf := fun _ _ => 99) (i0 := 0) (j0 := 0) (K := 256) (n_m := 1) (n_n := 1) (diag := 0) (LOWER := false)
  ⟨by norm_num, by norm_num⟩ (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ _ => ⟨by norm_num, by norm_num⟩)

/-! ## `error_bound`, lines 536-545 -/

/-- The object `ErrorBound` of the program: two vectors over the rows of `A`, two over the rows of `B`. -/
structure ErrorBound (m n : ℕ) where
  row1 : Fin m → Float64Val
  row2 : Fin m → Float64Val
  col1 : Fin n → Float64Val
  col2 : Fin n → Float64Val

/-- `error_bound`, lines 536-545. `norm_a`, `rest_a` and `norm_b`, `rest_b` are the fields `norm`, `rest` of the two
factors. `up = 1 + 2^-48` and `2^-145` are exact 64-bit numbers. -/
noncomputable def error_bound (M : ArithModel) {m n : ℕ} (norm_a rest_a : Fin m → Float64Val)
    (norm_b rest_b : Fin n → Float64Val) (alpha : Float64Val) : ErrorBound m n :=
  let up := float64OneAddPow2Neg48
  let a := alpha.abs
  let na := fun i => M.mul_rn (M.add_rn (norm_a i) (rest_a i)) up
  { row1 := fun i => M.mul_rn (M.add_rn (rest_a i) (M.mul_rn (na i) float64Pow2Neg145)) (M.mul_rn a up)
    col1 := fun j => M.mul_rn (M.add_rn (norm_b j) (rest_b j)) up
    row2 := fun i => M.mul_rn (na i) a
    col2 := rest_b }

/-- Row by row this is `errorBound` of the supporting definitions, on which the supporting bounds of the whole product
(`rnd_110`, `rnd_110_padded`) are stated. -/
theorem error_bound_eq_old (M : ArithModel) {m n : ℕ} (A : Fin m → RowInts) (B : Fin n → RowInts)
    (alpha : Float64Val) (i : Fin m) (j : Fin n) :
    let E := error_bound M (fun i => (A i).norm) (fun i => (A i).rest) (fun j => (B j).norm) (fun j => (B j).rest) alpha
    errorBound M (A i) (B j) alpha = (E.row1 i, E.col1 j, E.row2 i, E.col2 j) := rfl

/-- Page, `error_bound`, Assumes, for one row: `norm` and `rest` as `to_integers` leaves them without a report. -/
structure RowSize (norm rest : Float64Val) : Prop where
  finite : norm.IsFin ∧ rest.IsFin
  norm_range : 0 ≤ norm.val ∧ norm.val ≤ 2 ^ (605 : ℤ) ∧ (norm.val = 0 ∨ (2 : ℝ) ^ (-537 : ℤ) ≤ norm.val)
  rest_range : 0 ≤ rest.val ∧ rest.val ≤ 2 ^ (604 : ℤ) ∧ (rest.val = 0 ∨ (2 : ℝ) ^ (-980 : ℤ) ≤ rest.val)

/-- A row that is not 0 has `norm + rest ≥ 2^-980`. -/
private lemma RowSize.big {norm rest : Float64Val} (s : RowSize norm rest) (z : norm.val + rest.val ≠ 0) :
    (2 : ℝ) ^ (-980 : ℤ) ≤ norm.val + rest.val := by
  have n0 := s.norm_range.1
  have r0 := s.rest_range.1
  rcases s.rest_range.2.2 with h | h
  · rcases s.norm_range.2.2 with h' | h'
    · exact absurd (by rw [h, h', add_zero]) z
    · have : (2 : ℝ) ^ (-980 : ℤ) ≤ 2 ^ (-537 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith
  · linarith

private lemma mul_step (M : ArithModel) {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (x0 : 0 ≤ x.val)
    (y0 : 0 ≤ y.val) (top : x.val * y.val ≤ 2 ^ (900 : ℤ)) :
    (M.mul_rn x y).IsFin ∧ 0 ≤ (M.mul_rn x y).val ∧ (M.mul_rn x y).val ≤ 2 ^ (900 : ℤ) ∧
      (x.val * y.val = 0 → (M.mul_rn x y).val = 0) ∧
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ x.val * y.val →
        (1 - u) * (x.val * y.val) ≤ (M.mul_rn x y).val ∧ (M.mul_rn x y).val ≤ (1 + u) * (x.val * y.val)) := by
  have p0 : 0 ≤ x.val * y.val := mul_nonneg x0 y0
  have r0 : 0 ≤ M.rn (x.val * y.val) := rn_nonneg M p0
  have r1 : M.rn (x.val * y.val) ≤ 2 ^ (900 : ℤ) :=
    rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) top
  have fin : (M.mul_rn x y).IsFin := (mul_rn_isFin_iff M).2
    ⟨hx, hy, by rw [abs_of_nonneg r0]; exact r1.trans (two_zpow_le_omegaMax (by norm_num))⟩
  rw [mul_rn_val M fin]
  exact ⟨fin, r0, r1, fun z => by rw [z, rn_zero], fun n => ⟨rn_ge_of_normal M n, rn_le_of_normal M n⟩⟩

private lemma add_step (M : ArithModel) {x y : Float64Val} (hx : x.IsFin) (hy : y.IsFin) (x0 : 0 ≤ x.val)
    (y0 : 0 ≤ y.val) (top : x.val + y.val ≤ 2 ^ (900 : ℤ)) :
    (M.add_rn x y).IsFin ∧ 0 ≤ (M.add_rn x y).val ∧ (M.add_rn x y).val ≤ 2 ^ (900 : ℤ) ∧
      (1 - u) * (x.val + y.val) ≤ (M.add_rn x y).val ∧ (M.add_rn x y).val ≤ (1 + u) * (x.val + y.val) := by
  have p0 : 0 ≤ x.val + y.val := add_nonneg x0 y0
  have r0 : 0 ≤ M.rn (x.val + y.val) := rn_nonneg M p0
  have r1 : M.rn (x.val + y.val) ≤ 2 ^ (900 : ℤ) :=
    rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) top
  have fin : (M.add_rn x y).IsFin := (add_rn_isFin_iff M).2
    ⟨hx, hy, by rw [abs_of_nonneg r0]; exact r1.trans (two_zpow_le_omegaMax (by norm_num))⟩
  rw [add_rn_val M fin]
  exact ⟨fin, r0, r1, rn_add_ge M (isFloat64Unbounded_val hx) (isFloat64Unbounded_val hy) p0,
    rn_add_le M (isFloat64Unbounded_val hx) (isFloat64Unbounded_val hy) p0⟩

/-- `RN(RN(norm + rest) (1 + 2^-48))`, as it is formed for both factors. -/
private lemma sum_up (M : ArithModel) {norm rest : Float64Val} (s : RowSize norm rest) :
    let v := M.mul_rn (M.add_rn norm rest) float64OneAddPow2Neg48
    v.IsFin ∧ 0 ≤ v.val ∧ (1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) * (norm.val + rest.val) ≤ v.val ∧
      v.val ≤ (1 + u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) * (norm.val + rest.val) ∧ v.val ≤ 2 ^ (610 : ℤ) ∧
      (norm.val ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ v.val) := by
  intro v
  have n0 := s.norm_range.1
  have r0 := s.rest_range.1
  have top : norm.val + rest.val ≤ 2 ^ (606 : ℤ) := by
    have h1 := s.norm_range.2.1
    have h2 : rest.val ≤ 2 ^ (605 : ℤ) := s.rest_range.2.1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    calc norm.val + rest.val ≤ 2 ^ (605 : ℤ) + 2 ^ (605 : ℤ) := add_le_add h1 h2
      _ = 2 ^ (606 : ℤ) := by
        rw [show (606 : ℤ) = 605 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
  obtain ⟨sf, s0, -, slo, shi⟩ := add_step M s.finite.1 s.finite.2 n0 r0
    (top.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have s606 : (M.add_rn norm rest).val ≤ 2 ^ (606 : ℤ) := by
    rw [add_rn_val M sf]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) top
  set t := M.add_rn norm rest with ht
  have c : float64OneAddPow2Neg48.val = 1 + 2 ^ (-48 : ℤ) := rfl
  have c0 : (0 : ℝ) ≤ 1 + 2 ^ (-48 : ℤ) := by positivity
  have c2 : (1 : ℝ) + 2 ^ (-48 : ℤ) ≤ 2 := by norm_num
  have p610 : t.val * float64OneAddPow2Neg48.val ≤ 2 ^ (610 : ℤ) := by
    rw [c]
    calc t.val * (1 + 2 ^ (-48 : ℤ)) ≤ 2 ^ (606 : ℤ) * 2 := mul_le_mul s606 c2 c0 (by positivity)
      _ = 2 ^ (607 : ℤ) := by rw [show (607 : ℤ) = 606 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
      _ ≤ 2 ^ (610 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨vf, v0, -, vz, vn⟩ := mul_step M (y := float64OneAddPow2Neg48) sf trivial s0 (by rw [c]; exact c0)
    (p610.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have v610 : v.val ≤ 2 ^ (610 : ℤ) := by
    change (M.mul_rn t _).val ≤ _
    rw [mul_rn_val M vf]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) p610
  by_cases z : norm.val + rest.val = 0
  · have tz : t.val = 0 := le_antisymm (le_trans shi (by rw [z, mul_zero])) s0
    have vz0 : v.val = 0 := vz (by rw [tz, zero_mul])
    refine ⟨vf, v0, by rw [z, vz0, mul_zero], by rw [z, vz0, mul_zero], v610, fun h => absurd (by linarith) h⟩
  · have big := s.big z
    have tbig : (2 : ℝ) ^ (-980 : ℤ) ≤ t.val := by
      rw [ht, add_rn_val M sf]
      exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) big
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val * float64OneAddPow2Neg48.val := by
      rw [c]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-980 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ t.val := tbig
        _ ≤ t.val * (1 + 2 ^ (-48 : ℤ)) :=
          le_mul_of_one_le_right s0 (le_add_of_nonneg_right (by positivity))
    obtain ⟨lo, hi⟩ := vn normal
    rw [c] at lo hi
    have k : (1 : ℝ) ≤ (1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) := by rw [u_eq]; norm_num
    have low : (1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) * (norm.val + rest.val) ≤ v.val := by
      refine le_trans ?_ lo
      have u0 := one_sub_u_nonneg
      calc (1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) * (norm.val + rest.val)
          = (1 - u) * ((1 - u) * (norm.val + rest.val) * (1 + 2 ^ (-48 : ℤ))) := by ring
        _ ≤ (1 - u) * (t.val * (1 + 2 ^ (-48 : ℤ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right slo c0) u0
    refine ⟨vf, v0, low, ?_, v610, fun h => ?_⟩
    · refine le_trans hi ?_
      have u0 : (0 : ℝ) ≤ 1 + u := one_add_u_pos.le
      calc (1 + u) * (t.val * (1 + 2 ^ (-48 : ℤ)))
          ≤ (1 + u) * ((1 + u) * (norm.val + rest.val) * (1 + 2 ^ (-48 : ℤ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right shi c0) u0
        _ = (1 + u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) * (norm.val + rest.val) := by ring
    · have nb : (2 : ℝ) ^ (-537 : ℤ) ≤ norm.val := s.norm_range.2.2.resolve_left h
      exact le_trans (le_trans (by linarith) (le_mul_of_one_le_left (add_nonneg n0 r0) k)) low

/-- What `error_bound` gives for one row of `A` (page: "Also one by one"). -/
private lemma row_bounds (M : ArithModel) {norm rest alpha : Float64Val} (s : RowSize norm rest) {g : ℤ}
    (g_range : -21 ≤ g ∧ g ≤ 19) (alpha_pow : alpha.IsFin ∧ |alpha.val| = 2 ^ g) :
    let na := M.mul_rn (M.add_rn norm rest) float64OneAddPow2Neg48
    let row1 := M.mul_rn (M.add_rn rest (M.mul_rn na float64Pow2Neg145)) (M.mul_rn alpha.abs float64OneAddPow2Neg48)
    let row2 := M.mul_rn na alpha.abs
    (row1.IsFin ∧ row2.IsFin) ∧
    |alpha.val| * (rest.val + 2 ^ (-145 : ℤ) * (norm.val + rest.val)) ≤ row1.val ∧
    |alpha.val| * (norm.val + rest.val) ≤ row2.val ∧
    row1.val ≤ 101 / 100 * (|alpha.val| * (norm.val + rest.val)) ∧
    row2.val ≤ 101 / 100 * (|alpha.val| * (norm.val + rest.val)) := by
  intro na row1 row2
  obtain ⟨naf, na0, nalo, nahi, na610, nabig⟩ := sum_up M s
  have nalo' : norm.val + rest.val ≤ na.val := by
    have k1 : (1 : ℝ) ≤ (1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) := by rw [u_eq]; norm_num
    exact le_trans (le_mul_of_one_le_left (add_nonneg s.norm_range.1 s.rest_range.1) k1) nalo
  have n0 := s.norm_range.1
  have r0 := s.rest_range.1
  have c : float64OneAddPow2Neg48.val = 1 + 2 ^ (-48 : ℤ) := rfl
  have tau : float64Pow2Neg145.val = 2 ^ (-145 : ℤ) := rfl
  have af : alpha.abs.IsFin := isFin_abs_iff.2 alpha_pow.1
  have av : alpha.abs.val = 2 ^ g := by rw [val_abs]; exact alpha_pow.2
  have g0 : (0 : ℝ) < 2 ^ g := zpow_pos two_pos _
  have g_top : (2 : ℝ) ^ g ≤ 2 ^ (19 : ℤ) := zpow_le_zpow_right₀ (by norm_num) g_range.2
  have g_bot : (2 : ℝ) ^ (-21 : ℤ) ≤ 2 ^ g := zpow_le_zpow_right₀ (by norm_num) g_range.1
  -- `|alpha| up` is exact
  have acx : IsFloat64 (2 ^ g * (1 + 2 ^ (-48 : ℤ))) := by
    have e : (2 : ℝ) ^ g * (1 + 2 ^ (-48 : ℤ)) = ((2 ^ 48 + 1 : ℤ) : ℝ) * 2 ^ (g - 48) := by
      rw [show g - 48 = g + (-48) by ring, zpow_add₀ two_ne_zero]
      push_cast
      rw [show (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 by norm_num]
      ring
    rw [e]
    exact isFloat64_dyadic (by norm_num) (by omega) (by omega)
  have acv : M.rn (alpha.abs.val * float64OneAddPow2Neg48.val) = 2 ^ g * (1 + 2 ^ (-48 : ℤ)) := by
    rw [av, c]; exact rn_of_isFloat64 M acx
  have acf : (M.mul_rn alpha.abs float64OneAddPow2Neg48).IsFin := (mul_rn_isFin_iff M).2
    ⟨af, trivial, by rw [acv, abs_of_nonneg (by positivity)]; exact acx.2 |>.trans' (le_abs_self _)⟩
  have acval : (M.mul_rn alpha.abs float64OneAddPow2Neg48).val = 2 ^ g * (1 + 2 ^ (-48 : ℤ)) := by
    rw [mul_rn_val M acf, acv]
  have ac0 : (0 : ℝ) ≤ (M.mul_rn alpha.abs float64OneAddPow2Neg48).val := by rw [acval]; positivity
  -- `na 2^-145`
  have tau0 : (0 : ℝ) ≤ float64Pow2Neg145.val := by rw [tau]; positivity
  have tau1 : float64Pow2Neg145.val ≤ 1 := by rw [tau]; norm_num
  have p1 : na.val * float64Pow2Neg145.val ≤ 2 ^ (610 : ℤ) :=
    (mul_le_of_le_one_right na0 tau1).trans na610
  obtain ⟨tf, t0, -, tz, tn⟩ := mul_step M (y := float64Pow2Neg145) naf trivial na0 tau0
    (p1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have t610 : (M.mul_rn na float64Pow2Neg145).val ≤ 2 ^ (610 : ℤ) := by
    rw [mul_rn_val M tf]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) p1
  have wtop : rest.val + (M.mul_rn na float64Pow2Neg145).val ≤ 2 ^ (611 : ℤ) := by
    have h1 : rest.val ≤ 2 ^ (610 : ℤ) := s.rest_range.2.1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    calc _ ≤ (2 : ℝ) ^ (610 : ℤ) + 2 ^ (610 : ℤ) := add_le_add h1 t610
      _ = 2 ^ (611 : ℤ) := by
        rw [show (611 : ℤ) = 610 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
  obtain ⟨wf, w0, -, wlo, whi⟩ := add_step M s.finite.2 tf r0 t0
    (wtop.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have w611 : (M.add_rn rest (M.mul_rn na float64Pow2Neg145)).val ≤ 2 ^ (611 : ℤ) := by
    rw [add_rn_val M wf]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) wtop
  have small : ∀ x : ℝ, 0 ≤ x → x ≤ 2 ^ (611 : ℤ) → ∀ y : ℝ, 0 ≤ y → y ≤ 2 ^ (20 : ℤ) → x * y ≤ 2 ^ (900 : ℤ) := by
    intro x _ h1 y y0 h2
    calc x * y ≤ 2 ^ (611 : ℤ) * 2 ^ (20 : ℤ) := mul_le_mul h1 h2 y0 (by positivity)
      _ = 2 ^ (631 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num
      _ ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have ac20 : (M.mul_rn alpha.abs float64OneAddPow2Neg48).val ≤ 2 ^ (20 : ℤ) := by
    rw [acval, show (20 : ℤ) = 19 + 1 by norm_num, zpow_add₀ two_ne_zero]
    exact mul_le_mul g_top (by norm_num) (by positivity) (by positivity)
  have g20 : alpha.abs.val ≤ 2 ^ (20 : ℤ) := by
    rw [av]; exact g_top.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have a0 : 0 ≤ alpha.abs.val := by rw [av]; exact g0.le
  have na611 : na.val ≤ 2 ^ (611 : ℤ) := na610.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨r1f, r10, -, r1z, r1n⟩ := mul_step M wf acf w0 ac0 (small _ w0 w611 _ ac0 ac20)
  obtain ⟨r2f, r20, -, r2z, r2n⟩ := mul_step M naf af na0 a0 (small _ na0 na611 _ a0 g20)
  refine ⟨⟨r1f, r2f⟩, ?_⟩
  rw [alpha_pow.2]
  have two2 : (1 + u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) ≤ 2 := by rw [u_eq]; norm_num
  by_cases z : norm.val + rest.val = 0
  · have naz0 : na.val = 0 := le_antisymm (le_trans nahi (by rw [z, mul_zero])) na0
    have rz : rest.val = 0 := by linarith
    have t00 : (M.mul_rn na float64Pow2Neg145).val = 0 := tz (by rw [naz0, zero_mul])
    have w00 : (M.add_rn rest (M.mul_rn na float64Pow2Neg145)).val = 0 :=
      le_antisymm (le_trans whi (by rw [rz, t00]; simp)) w0
    have e1 : row1.val = 0 := r1z (by rw [w00, zero_mul])
    have e2 : row2.val = 0 := r2z (by rw [naz0, zero_mul])
    rw [e1, e2, z, rz]
    simp
  · have big := s.big z
    have nbig : (2 : ℝ) ^ (-980 : ℤ) ≤ na.val := by
      have k1 : (1 : ℝ) ≤ (1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) := by rw [u_eq]; norm_num
      exact le_trans big (le_trans (le_mul_of_one_le_left (add_nonneg n0 r0) k1) nalo)
    set t := (M.mul_rn na float64Pow2Neg145).val with ht
    set w := (M.add_rn rest (M.mul_rn na float64Pow2Neg145)).val with hw
    have wsum : w = M.rn (rest.val + t) := by rw [hw, add_rn_val M wf]
    have rest_le : rest.val ≤ w := by
      rw [wsum]
      exact le_rn_of_le M (isFloat64Unbounded_val s.finite.2) (le_add_of_nonneg_right t0)
    have tau00 : (0 : ℝ) ≤ 2 ^ (-145 : ℤ) := by positivity
    have u0 := one_sub_u_nonneg
    have u1 : (0 : ℝ) ≤ 1 + u := one_add_u_pos.le
    -- the two roundings of row1, also if `na 2^-145` underflows (then `norm = 0`)
    have facts : (1 - u) * (1 - u) * (rest.val + na.val * 2 ^ (-145 : ℤ)) ≤ w ∧
        w ≤ (1 + u) * (1 + u) * (rest.val + na.val * 2 ^ (-145 : ℤ)) ∧ (2 : ℝ) ^ (-980 : ℤ) ≤ w := by
      by_cases tnormal : (2 : ℝ) ^ (-1022 : ℤ) ≤ na.val * float64Pow2Neg145.val
      · obtain ⟨tlo, thi⟩ := tn tnormal
        rw [tau] at tlo thi
        refine ⟨?_, ?_, ?_⟩
        · refine le_trans ?_ wlo
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ u0
          have h1 : (1 - u) * rest.val ≤ rest.val := mul_le_of_le_one_left r0 one_sub_u_le_one
          linarith
        · refine le_trans whi ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ u1
          have h1 : rest.val ≤ (1 + u) * rest.val := le_mul_of_one_le_left r0 one_le_one_add_u
          linarith
        · rcases s.rest_range.2.2 with h | h
          · have nz : norm.val ≠ 0 := fun e => z (by rw [e, h, add_zero])
            have nab := nabig nz
            have tbig : (2 : ℝ) ^ (-683 : ℤ) ≤ t := by
              rw [ht, mul_rn_val M tf, tau]
              refine le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) ?_
              calc (2 : ℝ) ^ (-683 : ℤ) ≤ 2 ^ (-537 : ℤ) * 2 ^ (-145 : ℤ) := by
                    rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
                _ ≤ na.val * 2 ^ (-145 : ℤ) := mul_le_mul_of_nonneg_right nab tau00
            have : (2 : ℝ) ^ (-683 : ℤ) ≤ w := by
              rw [wsum]
              exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (by linarith)
            exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) this
          · exact le_trans h rest_le
      · rw [tau] at tnormal
        push Not at tnormal
        have nz : norm.val = 0 := by
          by_contra nz
          refine absurd tnormal (not_lt.2 ?_)
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-537 : ℤ) * 2 ^ (-145 : ℤ) := by
                rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ ≤ na.val * 2 ^ (-145 : ℤ) := mul_le_mul_of_nonneg_right (nabig nz) tau00
        have rbig : (2 : ℝ) ^ (-980 : ℤ) ≤ rest.val := by rw [nz, zero_add] at big; exact big
        have na2 : na.val ≤ 2 * rest.val := by
          refine le_trans nahi ?_
          rw [nz, zero_add]
          exact mul_le_mul_of_nonneg_right two2 r0
        have prod : na.val * 2 ^ (-145 : ℤ) ≤ 2 ^ (-144 : ℤ) * rest.val := by
          refine le_trans (mul_le_mul_of_nonneg_right na2 tau00) (le_of_eq ?_)
          rw [show (-144 : ℤ) = -145 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
        have prod0 : 0 ≤ na.val * 2 ^ (-145 : ℤ) := mul_nonneg na0 tau00
        have prodU : na.val * 2 ^ (-145 : ℤ) ≤ u * rest.val := by
          refine prod.trans (mul_le_mul_of_nonneg_right ?_ r0)
          rw [u_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have tsmall : t ≤ u * rest.val := by
          have err := mul_rn_abs_err M tf
          rw [tau, ← ht, abs_of_nonneg prod0] at err
          have h1 := (le_abs_self _).trans err
          have h2 : etaMin / 2 ≤ 2 ^ (-94 : ℤ) * rest.val := by
            refine le_trans ?_ (mul_le_mul_of_nonneg_left rbig (by positivity))
            rw [show etaMin = (2 : ℝ) ^ (-1074 : ℤ) from rfl, ← zpow_add₀ two_ne_zero]
            exact le_trans (div_le_self (by positivity) one_le_two)
              (zpow_le_zpow_right₀ one_le_two (by norm_num))
          have h3 : u * (na.val * 2 ^ (-145 : ℤ)) ≤ u * (2 ^ (-144 : ℤ) * rest.val) :=
            mul_le_mul_of_nonneg_left prod u_pos.le
          have h4 : 2 ^ (-144 : ℤ) + u * 2 ^ (-144 : ℤ) + 2 ^ (-94 : ℤ) ≤ u := by rw [u_eq]; norm_num
          have h5 := mul_le_mul_of_nonneg_right h4 r0
          have h1' : t - na.val * 2 ^ (-145 : ℤ) ≤ u * (na.val * 2 ^ (-145 : ℤ)) + etaMin / 2 := h1
          calc t ≤ na.val * 2 ^ (-145 : ℤ) + (u * (na.val * 2 ^ (-145 : ℤ)) + etaMin / 2) := by
                exact sub_le_iff_le_add'.1 h1'
            _ ≤ 2 ^ (-144 : ℤ) * rest.val + (u * (2 ^ (-144 : ℤ) * rest.val) + 2 ^ (-94 : ℤ) * rest.val) :=
              add_le_add prod (add_le_add h3 h2)
            _ = (2 ^ (-144 : ℤ) + u * 2 ^ (-144 : ℤ) + 2 ^ (-94 : ℤ)) * rest.val := by ring
            _ ≤ u * rest.val := h5
        refine ⟨?_, ?_, le_trans rbig rest_le⟩
        · refine le_trans ?_ rest_le
          have h1 : (1 - u) * (1 - u) * (1 + u) ≤ 1 := by rw [u_eq]; norm_num
          calc (1 - u) * (1 - u) * (rest.val + na.val * 2 ^ (-145 : ℤ))
              ≤ (1 - u) * (1 - u) * ((1 + u) * rest.val) :=
                mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg u0 u0)
            _ = ((1 - u) * (1 - u) * (1 + u)) * rest.val := by ring
            _ ≤ rest.val := mul_le_of_le_one_left r0 h1
        · refine le_trans whi ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ u1
          have h1 : (1 + u) * rest.val ≤ (1 + u) * (rest.val + na.val * 2 ^ (-145 : ℤ)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right prod0) u1
          linarith
    obtain ⟨mix, mix', wbig⟩ := facts
    have r1normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ w * (M.mul_rn alpha.abs float64OneAddPow2Neg48).val := by
      rw [acval]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-980 : ℤ) * 2 ^ (-21 : ℤ) := by
            rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ w * 2 ^ g := mul_le_mul wbig g_bot (by positivity) w0
        _ ≤ w * (2 ^ g * (1 + 2 ^ (-48 : ℤ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right g0.le (le_add_of_nonneg_right (by positivity))) w0
    have r2normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ na.val * alpha.abs.val := by
      rw [av]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-980 : ℤ) * 2 ^ (-21 : ℤ) := by
            rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ na.val * 2 ^ g := mul_le_mul nbig g_bot (by positivity) na0
    obtain ⟨lo1, hi1⟩ := r1n r1normal
    obtain ⟨lo2, hi2⟩ := r2n r2normal
    rw [acval] at lo1 hi1
    rw [av] at lo2 hi2
    have u0 := one_sub_u_nonneg
    have u1 : (0 : ℝ) ≤ 1 + u := one_add_u_pos.le
    have c0 : (0 : ℝ) ≤ 1 + 2 ^ (-48 : ℤ) := by positivity
    have S0 : 0 ≤ norm.val + rest.val := add_nonneg n0 r0
    have k3 : (1 : ℝ) ≤ (1 - u) ^ 3 * (1 + 2 ^ (-48 : ℤ)) := by rw [u_eq]; norm_num
    have k4 : (1 + u) ^ 3 * (1 + 2 ^ (-48 : ℤ)) * (501 / 500) ≤ 101 / 100 := by rw [u_eq]; norm_num
    have tau501 : (2 : ℝ) ^ (-145 : ℤ) ≤ 1 / 1000 := by norm_num
    set S := norm.val + rest.val with hS
    have low1 : 2 ^ g * (rest.val + 2 ^ (-145 : ℤ) * S) ≤ row1.val := by
      refine le_trans ?_ lo1
      have h1 : rest.val + 2 ^ (-145 : ℤ) * S ≤ rest.val + na.val * 2 ^ (-145 : ℤ) := by
        rw [mul_comm na.val]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left nalo' tau00)
      have h2 : (0 : ℝ) ≤ rest.val + 2 ^ (-145 : ℤ) * S := add_nonneg r0 (mul_nonneg tau00 S0)
      calc 2 ^ g * (rest.val + 2 ^ (-145 : ℤ) * S)
          ≤ ((1 - u) ^ 3 * (1 + 2 ^ (-48 : ℤ))) * (2 ^ g * (rest.val + 2 ^ (-145 : ℤ) * S)) :=
            le_mul_of_one_le_left (mul_nonneg g0.le h2) k3
        _ = (1 - u) * (((1 - u) * (1 - u) * (rest.val + 2 ^ (-145 : ℤ) * S)) * (2 ^ g * (1 + 2 ^ (-48 : ℤ)))) := by ring
        _ ≤ (1 - u) * (w * (2 ^ g * (1 + 2 ^ (-48 : ℤ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (mul_nonneg g0.le c0)) u0
          exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg u0 u0)) mix
    have low2 : 2 ^ g * S ≤ row2.val := by
      refine le_trans ?_ lo2
      calc 2 ^ g * S ≤ ((1 - u) ^ 3 * (1 + 2 ^ (-48 : ℤ))) * (2 ^ g * S) :=
            le_mul_of_one_le_left (mul_nonneg g0.le S0) k3
        _ = (1 - u) * (((1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) * S) * 2 ^ g) := by ring
        _ ≤ (1 - u) * (na.val * 2 ^ g) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nalo g0.le) u0
    have na2 : na.val ≤ 2 * S := le_trans nahi (mul_le_mul_of_nonneg_right two2 S0)
    have high1 : row1.val ≤ 101 / 100 * (2 ^ g * S) := by
      refine le_trans hi1 ?_
      have h1 : rest.val + na.val * 2 ^ (-145 : ℤ) ≤ 501 / 500 * S := by
        have h2 : na.val * 2 ^ (-145 : ℤ) ≤ 2 * S * (1 / 1000) :=
          mul_le_mul na2 tau501 tau00 (by linarith)
        have h3 : rest.val ≤ S := by rw [hS]; linarith
        linarith
      calc (1 + u) * (w * (2 ^ g * (1 + 2 ^ (-48 : ℤ))))
          ≤ (1 + u) * (((1 + u) * (1 + u) * (501 / 500 * S)) * (2 ^ g * (1 + 2 ^ (-48 : ℤ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (mul_nonneg g0.le c0)) u1
            exact le_trans mix' (mul_le_mul_of_nonneg_left h1 (mul_nonneg u1 u1))
        _ = ((1 + u) ^ 3 * (1 + 2 ^ (-48 : ℤ)) * (501 / 500)) * (2 ^ g * S) := by ring
        _ ≤ 101 / 100 * (2 ^ g * S) := mul_le_mul_of_nonneg_right k4 (mul_nonneg g0.le S0)
    have high2 : row2.val ≤ 101 / 100 * (2 ^ g * S) := by
      refine le_trans hi2 ?_
      have k5 : (1 + u) ^ 3 * (1 + 2 ^ (-48 : ℤ)) ≤ 101 / 100 := by rw [u_eq]; norm_num
      calc (1 + u) * (na.val * 2 ^ g)
          ≤ (1 + u) * (((1 + u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) * S) * 2 ^ g) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right nahi g0.le) u1
        _ = ((1 + u) ^ 3 * (1 + 2 ^ (-48 : ℤ))) * (2 ^ g * S) := by ring
        _ ≤ 101 / 100 * (2 ^ g * S) := mul_le_mul_of_nonneg_right k5 (mul_nonneg g0.le S0)
    exact ⟨low1, low2, high1, high2⟩

/-- Page, `error_bound`. Assumes: `alpha = ±2^g` with `-21 ≤ g ≤ 19` (test line 448; 1 in all calls but `product`);
for a row, `norm` and `rest` as `to_integers` leaves them without a report (`RowSize`, concluded by
`to_integers.contract`). The page's "`norm = 0` forces `rest = 0`" is not needed here (`to_integers.contract`
concludes it). The page's sentence on the whole product is `error_bound.product` below.
Concludes: every number of the result is `≥ 0`, `+∞` or not a number if `norm` and `rest` are (also with a report);
for rows without report all are finite, the four single bounds from below, from above (`1.01`), and the joint bound. -/
theorem error_bound.contract (M : ArithModel) {m n : ℕ} {norm_a rest_a : Fin m → Float64Val}
    {norm_b rest_b : Fin n → Float64Val} {alpha : Float64Val} {g : ℤ} (g_range : -21 ≤ g ∧ g ≤ 19)
    (alpha_pow : alpha.IsFin ∧ |alpha.val| = 2 ^ g)
    (a_nonneg : ∀ i, NonNegOrInf (norm_a i) ∧ NonNegOrInf (rest_a i))
    (b_nonneg : ∀ j, NonNegOrInf (norm_b j) ∧ NonNegOrInf (rest_b j)) :
    let E := error_bound M norm_a rest_a norm_b rest_b alpha
    (∀ i, NonNegOrInf (E.row1 i) ∧ NonNegOrInf (E.row2 i)) ∧
    (∀ j, NonNegOrInf (E.col1 j) ∧ NonNegOrInf (E.col2 j)) ∧
    (∀ i, RowSize (norm_a i) (rest_a i) →
      (E.row1 i).IsFin ∧ (E.row2 i).IsFin ∧
      |alpha.val| * ((rest_a i).val + 2 ^ (-145 : ℤ) * ((norm_a i).val + (rest_a i).val)) ≤ (E.row1 i).val ∧
      |alpha.val| * ((norm_a i).val + (rest_a i).val) ≤ (E.row2 i).val ∧
      (E.row1 i).val ≤ 101 / 100 * (|alpha.val| * ((norm_a i).val + (rest_a i).val)) ∧
      (E.row2 i).val ≤ 101 / 100 * (|alpha.val| * ((norm_a i).val + (rest_a i).val))) ∧
    (∀ j, RowSize (norm_b j) (rest_b j) →
      (E.col1 j).IsFin ∧ (E.col2 j).IsFin ∧
      (norm_b j).val + (rest_b j).val ≤ (E.col1 j).val ∧ (E.col2 j).val = (rest_b j).val ∧
      (E.col1 j).val ≤ 101 / 100 * ((norm_b j).val + (rest_b j).val) ∧
      (E.col2 j).val ≤ 101 / 100 * ((norm_b j).val + (rest_b j).val)) ∧
    ∀ i j, RowSize (norm_a i) (rest_a i) → RowSize (norm_b j) (rest_b j) →
      |alpha.val| * ((rest_a i).val * (norm_b j).val + ((norm_a i).val + (rest_a i).val) * (rest_b j).val +
        2 ^ (-145 : ℤ) * ((norm_a i).val + (rest_a i).val) * ((norm_b j).val + (rest_b j).val))
      ≤ (E.row1 i).val * (E.col1 j).val + (E.row2 i).val * (E.col2 j).val := by
  intro E
  have c0 : NonNegOrInf float64OneAddPow2Neg48 :=
    nonNegOrInf_of_fin trivial (show (0 : ℝ) ≤ 1 + 2 ^ (-48 : ℤ) by positivity)
  have t0 : NonNegOrInf float64Pow2Neg145 :=
    nonNegOrInf_of_fin trivial (show (0 : ℝ) ≤ 2 ^ (-145 : ℤ) by positivity)
  have a0 : NonNegOrInf alpha.abs :=
    nonNegOrInf_of_fin (isFin_abs_iff.2 alpha_pow.1) (by rw [val_abs]; exact abs_nonneg _)
  have na0 : ∀ i, NonNegOrInf (M.mul_rn (M.add_rn (norm_a i) (rest_a i)) float64OneAddPow2Neg48) := fun i =>
    nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (a_nonneg i).1 (a_nonneg i).2) c0
  have rows : ∀ i, RowSize (norm_a i) (rest_a i) →
      (E.row1 i).IsFin ∧ (E.row2 i).IsFin ∧
      |alpha.val| * ((rest_a i).val + 2 ^ (-145 : ℤ) * ((norm_a i).val + (rest_a i).val)) ≤ (E.row1 i).val ∧
      |alpha.val| * ((norm_a i).val + (rest_a i).val) ≤ (E.row2 i).val ∧
      (E.row1 i).val ≤ 101 / 100 * (|alpha.val| * ((norm_a i).val + (rest_a i).val)) ∧
      (E.row2 i).val ≤ 101 / 100 * (|alpha.val| * ((norm_a i).val + (rest_a i).val)) := by
    intro i s
    obtain ⟨⟨f1, f2⟩, h⟩ := row_bounds M s g_range alpha_pow
    exact ⟨f1, f2, h⟩
  have cols : ∀ j, RowSize (norm_b j) (rest_b j) →
      (E.col1 j).IsFin ∧ (E.col2 j).IsFin ∧
      (norm_b j).val + (rest_b j).val ≤ (E.col1 j).val ∧ (E.col2 j).val = (rest_b j).val ∧
      (E.col1 j).val ≤ 101 / 100 * ((norm_b j).val + (rest_b j).val) ∧
      (E.col2 j).val ≤ 101 / 100 * ((norm_b j).val + (rest_b j).val) := by
    intro j s
    obtain ⟨f, -, lo, hi, -, -⟩ := sum_up M s
    have k : (1 + u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) ≤ 101 / 100 := by rw [u_eq]; norm_num
    have k1 : (1 : ℝ) ≤ (1 - u) ^ 2 * (1 + 2 ^ (-48 : ℤ)) := by rw [u_eq]; norm_num
    have S0 : 0 ≤ (norm_b j).val + (rest_b j).val := add_nonneg s.norm_range.1 s.rest_range.1
    refine ⟨f, s.finite.2, le_trans (le_mul_of_one_le_left S0 k1) lo, rfl,
      le_trans hi (mul_le_mul_of_nonneg_right k S0), ?_⟩
    change (rest_b j).val ≤ _
    have := s.norm_range.1
    have := s.rest_range.1
    linarith
  refine ⟨fun i => ⟨?_, ?_⟩, fun j => ⟨?_, (b_nonneg j).2⟩, rows, cols, fun i j si sj => ?_⟩
  · exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (a_nonneg i).2 (nonNegOrInf_mul_rn M (na0 i) t0))
      (nonNegOrInf_mul_rn M a0 c0)
  · exact nonNegOrInf_mul_rn M (na0 i) a0
  · exact nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (b_nonneg j).1 (b_nonneg j).2) c0
  obtain ⟨-, -, r1, r2, -, -⟩ := rows i si
  obtain ⟨-, -, c1, c2, -, -⟩ := cols j sj
  rw [c2]
  have n0 := si.norm_range.1
  have r0 := si.rest_range.1
  have n0' := sj.norm_range.1
  have r0' := sj.rest_range.1
  have g0 := abs_nonneg alpha.val
  have tau00 : (0 : ℝ) ≤ 2 ^ (-145 : ℤ) := by positivity
  set a := |alpha.val|
  set n := (norm_a i).val
  set r := (rest_a i).val
  set n' := (norm_b j).val
  set r' := (rest_b j).val
  set τ : ℝ := 2 ^ (-145 : ℤ)
  have S0 : 0 ≤ n + r := add_nonneg n0 r0
  have first : a * (r + τ * (n + r)) * (n' + r') ≤ (E.row1 i).val * (E.col1 j).val := by
    have h0 : 0 ≤ a * (r + τ * (n + r)) := mul_nonneg g0 (add_nonneg r0 (mul_nonneg tau00 S0))
    exact mul_le_mul r1 c1 (add_nonneg n0' r0') (le_trans h0 r1)
  have second : a * (n + r) * r' ≤ (E.row2 i).val * r' := mul_le_mul_of_nonneg_right r2 r0'
  have drop : 0 ≤ a * r * r' := mul_nonneg (mul_nonneg g0 r0) r0'
  calc a * (r * n' + (n + r) * r' + τ * (n + r) * (n' + r'))
      ≤ a * (r + τ * (n + r)) * (n' + r') + a * (n + r) * r' := by nlinarith [drop]
    _ ≤ (E.row1 i).val * (E.col1 j).val + (E.row2 i).val * r' := add_le_add first second

/-- The assumptions of `error_bound.contract` can hold together, with rows without report (the zero row). -/
example (M : ArithModel) :
    RowSize float64Zero float64Zero ∧
    ∀ i : Fin 1, NonNegOrInf ((error_bound M (fun _ : Fin 1 => float64Zero) (fun _ => float64Zero)
      (fun _ : Fin 1 => float64Zero) (fun _ => float64Zero) float64One).row1 i) := by
  have z : RowSize float64Zero float64Zero :=
    ⟨⟨trivial, trivial⟩, ⟨le_of_eq val_float64Zero.symm,
      by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩,
      ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩⟩
  have nz : NonNegOrInf float64Zero := nonNegOrInf_of_fin trivial (le_of_eq val_float64Zero.symm)
  refine ⟨z, fun i => ?_⟩
  exact ((error_bound.contract M (m := 1) (n := 1) (alpha := float64One) (g := 0) ⟨by norm_num, by norm_num⟩
    ⟨trivial, by simp [float64One, Float64Val.val]⟩ (fun _ => ⟨nz, nz⟩) (fun _ => ⟨nz, nz⟩)).1 i).1

/-! ### `error_bound`: together with the product -/

/-- Cauchy and Schwarz for two sums of squares with known bounds. -/
private lemma sum_cross {κ : Type*} (S : Finset κ) (f g : κ → ℝ) {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hf : ∑ k ∈ S, f k ^ 2 ≤ A ^ 2) (hg : ∑ k ∈ S, g k ^ 2 ≤ B ^ 2) : ∑ k ∈ S, f k * g k ≤ A * B := by
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg A0 B0))
  refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans ?_
  rw [mul_pow]
  exact mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- The triangle inequality for the same. -/
private lemma sum_triangle {κ : Type*} (S : Finset κ) (f g h : κ → ℝ) {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (h0 : ∀ k ∈ S, 0 ≤ h k) (le : ∀ k ∈ S, h k ≤ f k + g k)
    (hf : ∑ k ∈ S, f k ^ 2 ≤ A ^ 2) (hg : ∑ k ∈ S, g k ^ 2 ≤ B ^ 2) : ∑ k ∈ S, h k ^ 2 ≤ (A + B) ^ 2 := by
  have cross := sum_cross S f g A0 B0 hf hg
  calc ∑ k ∈ S, h k ^ 2 ≤ ∑ k ∈ S, (f k + g k) ^ 2 :=
        Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (h0 k hk) (le k hk) 2
    _ = (∑ k ∈ S, f k ^ 2) + 2 * (∑ k ∈ S, f k * g k) + ∑ k ∈ S, g k ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (A + B) ^ 2 := by nlinarith [hf, hg, cross]

/-- Page, `error_bound`, "Together with `product_of_integers` the joint inequality gives what the callers use", for one
entry `(i, j)` without report. `k` runs over the inner index, `w_k = 2^(p_k)` (the second factor has the opposite inner
exponents); `x`, `x'` are the true entries of row `i` and row `j`, `ã`, `b̃` the numbers on the grid.

Visible hypotheses, each with its supplier:
* `x_norm`, `x_rest`, `y_norm`, `y_rest`: points 1 and 2 of `to_integers` (`to_integers.contract`; `|x| ≤ |h| + |l|`);
  with `quantise` `x = ã`, `rest = 0`, and point 6;
* `c_small`: `|C_lo| ≤ |C_hi|` in each part (page);
* `crt`: point 1 of `crt_tile` with moduli, `Z = α Σ ã b̃` (`product_of_integers`), for an entry without report with
  `out` finite. -/
theorem error_bound.product (M : ArithModel) {m n : ℕ} {norm_a rest_a : Fin m → Float64Val}
    {norm_b rest_b : Fin n → Float64Val} {alpha : Float64Val} {g : ℤ} (g_range : -21 ≤ g ∧ g ≤ 19)
    (alpha_pow : alpha.IsFin ∧ |alpha.val| = 2 ^ g)
    (a_nonneg : ∀ i, NonNegOrInf (norm_a i) ∧ NonNegOrInf (rest_a i))
    (b_nonneg : ∀ j, NonNegOrInf (norm_b j) ∧ NonNegOrInf (rest_b j)) (i : Fin m) (j : Fin n)
    (si : RowSize (norm_a i) (rest_a i)) (sj : RowSize (norm_b j) (rest_b j))
    {κ : Type*} (S : Finset κ) (w : κ → ℝ) (w_pos : ∀ k ∈ S, 0 < w k) (x x' at_ bt : κ → ℂ)
    (x_norm : ∑ k ∈ S, (‖x k‖ * w k) ^ 2 ≤ (norm_a i).val ^ 2)
    (x_rest : ∑ k ∈ S, (‖x k - at_ k‖ * w k) ^ 2 ≤ (rest_a i).val ^ 2)
    (y_norm : ∑ k ∈ S, (‖x' k‖ / w k) ^ 2 ≤ (norm_b j).val ^ 2)
    (y_rest : ∑ k ∈ S, (‖x' k - bt k‖ / w k) ^ 2 ≤ (rest_b j).val ^ 2)
    {out lo c_hi c_lo : ℂ} (c_small : |c_lo.re| ≤ |c_hi.re| ∧ |c_lo.im| ≤ |c_hi.im|)
    (crt : ‖out + lo - ((alpha.val : ℂ) * ∑ k ∈ S, at_ k * bt k + (c_hi + c_lo))‖ ≤
      6 / 5 * u ^ 2 * ‖out‖ +
        2 ^ (-151 : ℤ) * (201 / 100 * ‖(alpha.val : ℂ) * ∑ k ∈ S, at_ k * bt k‖ + ‖c_hi‖ + ‖c_lo‖)) :
    let E := error_bound M norm_a rest_a norm_b rest_b alpha
    ‖out + lo - (c_hi + c_lo + (alpha.val : ℂ) * ∑ k ∈ S, x k * x' k)‖ ≤
      (E.row1 i).val * (E.col1 j).val + (E.row2 i).val * (E.col2 j).val
        + 2 ^ (-105 : ℤ) * ‖out‖ + 2 ^ (-149 : ℤ) * ‖c_hi‖ := by
  intro E
  have joint := (error_bound.contract M g_range alpha_pow a_nonneg b_nonneg).2.2.2.2 i j si sj
  have n0 := si.norm_range.1
  have r0 := si.rest_range.1
  have n0' := sj.norm_range.1
  have r0' := sj.rest_range.1
  set n := (norm_a i).val with hn
  set r := (rest_a i).val with hr
  set n' := (norm_b j).val with hn'
  set r' := (rest_b j).val with hr'
  have at_norm : ∑ k ∈ S, (‖at_ k‖ * w k) ^ 2 ≤ (n + r) ^ 2 :=
    sum_triangle S _ _ _ n0 r0 (fun k hk => mul_nonneg (norm_nonneg _) (w_pos k hk).le)
      (fun k hk => by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_le_norm_add_norm_sub _ _) (w_pos k hk).le) x_norm x_rest
  have bt_norm : ∑ k ∈ S, (‖bt k‖ / w k) ^ 2 ≤ (n' + r') ^ 2 :=
    sum_triangle S _ _ _ n0' r0' (fun k hk => div_nonneg (norm_nonneg _) (w_pos k hk).le)
      (fun k hk => by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (norm_le_norm_add_norm_sub _ _) (w_pos k hk).le) y_norm y_rest
  have pair : ∀ (p q : κ → ℂ), ‖∑ k ∈ S, p k * q k‖ ≤ ∑ k ∈ S, (‖p k‖ * w k) * (‖q k‖ / w k) := by
    intro p q
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
    have := (w_pos k hk).ne'
    rw [norm_mul]
    field_simp
  have S0 : 0 ≤ n + r := add_nonneg n0 r0
  have S0' : 0 ≤ n' + r' := add_nonneg n0' r0'
  have first : ‖∑ k ∈ S, (x k - at_ k) * x' k‖ ≤ r * n' := (pair _ _).trans (sum_cross S _ _ r0 n0' x_rest y_norm)
  have second : ‖∑ k ∈ S, at_ k * (x' k - bt k)‖ ≤ (n + r) * r' :=
    (pair _ _).trans (sum_cross S _ _ S0 r0' at_norm y_rest)
  have grid : ‖∑ k ∈ S, at_ k * bt k‖ ≤ (n + r) * (n' + r') := (pair _ _).trans (sum_cross S _ _ S0 S0' at_norm bt_norm)
  have diff : ‖(∑ k ∈ S, x k * x' k) - ∑ k ∈ S, at_ k * bt k‖ ≤ r * n' + (n + r) * r' := by
    have e : (∑ k ∈ S, x k * x' k) - ∑ k ∈ S, at_ k * bt k =
        (∑ k ∈ S, (x k - at_ k) * x' k) + ∑ k ∈ S, at_ k * (x' k - bt k) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add first second)
  have lo_le : ‖c_lo‖ ≤ ‖c_hi‖ := by
    have h : ‖c_lo‖ ^ 2 ≤ ‖c_hi‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have h1 := sq_le_sq.2 c_small.1
      have h2 := sq_le_sq.2 c_small.2
      nlinarith
    exact (abs_le_of_sq_le_sq' h (norm_nonneg _)).2
  have a0 := abs_nonneg alpha.val
  have na : ‖(alpha.val : ℂ)‖ = |alpha.val| := Complex.norm_real _
  set sumab := ∑ k ∈ S, at_ k * bt k with hab
  set sumxx := ∑ k ∈ S, x k * x' k with hxx
  have Z : ‖(alpha.val : ℂ) * sumab‖ ≤ |alpha.val| * ((n + r) * (n' + r')) := by
    rw [norm_mul, na]
    exact mul_le_mul_of_nonneg_left grid a0
  have split : out + lo - (c_hi + c_lo + (alpha.val : ℂ) * sumxx) =
      (out + lo - ((alpha.val : ℂ) * sumab + (c_hi + c_lo))) + (alpha.val : ℂ) * (sumab - sumxx) := by ring
  have err : ‖(alpha.val : ℂ) * (sumab - sumxx)‖ ≤ |alpha.val| * (r * n' + (n + r) * r') := by
    rw [norm_mul, na, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left diff a0
  have k1 : 6 / 5 * u ^ 2 * ‖out‖ ≤ 2 ^ (-105 : ℤ) * ‖out‖ :=
    mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (norm_nonneg _)
  have k2 : 2 ^ (-151 : ℤ) * (201 / 100 * ‖(alpha.val : ℂ) * sumab‖) ≤
      |alpha.val| * (2 ^ (-145 : ℤ) * (n + r) * (n' + r')) := by
    have c : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100) ≤ 2 ^ (-145 : ℤ) := by norm_num
    rw [← mul_assoc]
    refine (mul_le_mul c Z (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring
  have k3 : 2 ^ (-151 : ℤ) * (‖c_hi‖ + ‖c_lo‖) ≤ 2 ^ (-149 : ℤ) * ‖c_hi‖ := by
    have c : (2 : ℝ) ^ (-151 : ℤ) * 2 ≤ 2 ^ (-149 : ℤ) := by norm_num
    calc 2 ^ (-151 : ℤ) * (‖c_hi‖ + ‖c_lo‖) ≤ 2 ^ (-151 : ℤ) * (2 * ‖c_hi‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 ^ (-151 : ℤ) * 2) * ‖c_hi‖ := by ring
      _ ≤ 2 ^ (-149 : ℤ) * ‖c_hi‖ := mul_le_mul_of_nonneg_right c (norm_nonneg _)
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have all : 2 ^ (-151 : ℤ) * (201 / 100 * ‖(alpha.val : ℂ) * sumab‖ + ‖c_hi‖ + ‖c_lo‖) =
      2 ^ (-151 : ℤ) * (201 / 100 * ‖(alpha.val : ℂ) * sumab‖) + 2 ^ (-151 : ℤ) * (‖c_hi‖ + ‖c_lo‖) := by ring
  rw [all] at crt
  have jf : |alpha.val| * (r * n' + (n + r) * r') + |alpha.val| * (2 ^ (-145 : ℤ) * (n + r) * (n' + r')) ≤
      (E.row1 i).val * (E.col1 j).val + (E.row2 i).val * (E.col2 j).val := by
    refine le_trans (le_of_eq ?_) joint
    ring
  refine (add_le_add (crt.trans (add_le_add k1 (add_le_add k2 k3))) err).trans ?_
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add jf (le_refl (2 ^ (-105 : ℤ) * ‖out‖)))
    (le_refl (2 ^ (-149 : ℤ) * ‖c_hi‖)))
  ring

/-- The assumptions of `error_bound.product` can hold together: rows of zeros. -/
example (M : ArithModel) := error_bound.product M (m := 1) (n := 1) (norm_a := fun _ => float64Zero)
  (rest_a := fun _ => float64Zero) (norm_b := fun _ => float64Zero) (rest_b := fun _ => float64Zero)
  (alpha := float64One) (g := 0) ⟨by norm_num, by norm_num⟩ ⟨trivial, by simp [float64One, Float64Val.val]⟩
  (fun _ => ⟨nonNegOrInf_zero, nonNegOrInf_zero⟩) (fun _ => ⟨nonNegOrInf_zero, nonNegOrInf_zero⟩) 0 0
  ⟨⟨trivial, trivial⟩, ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩,
    ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩⟩
  ⟨⟨trivial, trivial⟩, ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩,
    ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩⟩
  (κ := Fin 1) Finset.univ (fun _ => 1) (fun _ _ => one_pos) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  (by simp [val_float64Zero]) (by simp [val_float64Zero]) (by simp [val_float64Zero]) (by simp [val_float64Zero])
  (out := 0) (lo := 0) (c_hi := 0) (c_lo := 0) (by simp) (by simp)

/-! ## `to_integers`, lines 401 and 409-412 -/

/-- Line 401: the number of words for the integers, `ceil_div(bits + 2, 32)` if `bits > 62`, else 2. -/
def to_integers.n_words (bits : ℕ) : ℕ := if 62 < bits then (bits + 2 + 31) / 32 else 2

/-- The number `1 + 2^-50` of line 410. -/
noncomputable def to_integers.up : Float64Val :=
  .finite (1 + (2 : ℝ) ^ (-50 : ℤ)) (by
    have e : (1 : ℝ) + 2 ^ (-50 : ℤ) = ((2 ^ 50 + 1 : ℤ) : ℝ) * 2 ^ (-50 : ℤ) := by push_cast; norm_num
    rw [e]; exact isFloat64_dyadic (by norm_num) (by norm_num) (by norm_num))

/-- `to_integers`, ONE STEP (line 410, only with `quantise`): the new `norm` of a row. -/
noncomputable def to_integers (M : ArithModel) (norm rest : Float64Val) : Float64Val :=
  M.mul_rn (M.add_rn norm rest) to_integers.up

private lemma quantised_norm (M : ArithModel) {norm rest : Float64Val} (s : RowSize norm rest) :
    (to_integers M norm rest).IsFin ∧ norm.val + rest.val ≤ (to_integers M norm rest).val := by
  have n0 := s.norm_range.1
  have r0 := s.rest_range.1
  have top : norm.val + rest.val ≤ 2 ^ (606 : ℤ) := by
    have h1 := s.norm_range.2.1
    have h2 : rest.val ≤ 2 ^ (605 : ℤ) := s.rest_range.2.1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    calc norm.val + rest.val ≤ 2 ^ (605 : ℤ) + 2 ^ (605 : ℤ) := add_le_add h1 h2
      _ = 2 ^ (606 : ℤ) := by rw [show (606 : ℤ) = 605 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
  obtain ⟨sf, s0, -, slo, -⟩ := add_step M s.finite.1 s.finite.2 n0 r0
    (top.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have s606 : (M.add_rn norm rest).val ≤ 2 ^ (606 : ℤ) := by
    rw [add_rn_val M sf]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) top
  set t := M.add_rn norm rest with ht
  have c : to_integers.up.val = 1 + 2 ^ (-50 : ℤ) := rfl
  have c0 : (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ) := by positivity
  have p900 : t.val * to_integers.up.val ≤ 2 ^ (900 : ℤ) := by
    rw [c]
    calc t.val * (1 + 2 ^ (-50 : ℤ)) ≤ 2 ^ (606 : ℤ) * 2 := mul_le_mul s606 (by norm_num) c0 (by positivity)
      _ = 2 ^ (607 : ℤ) := by rw [show (607 : ℤ) = 606 + 1 by norm_num, zpow_add₀ two_ne_zero]; ring
      _ ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨vf, v0, -, -, vn⟩ := mul_step M (y := to_integers.up) sf trivial s0 (by rw [c]; exact c0) p900
  refine ⟨vf, ?_⟩
  by_cases z : norm.val + rest.val = 0
  · rw [z]
    exact v0
  · have tbig : (2 : ℝ) ^ (-980 : ℤ) ≤ t.val := by
      rw [ht, add_rn_val M sf]
      exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (s.big z)
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ t.val * to_integers.up.val := by
      rw [c]
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-980 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ ≤ t.val := tbig
        _ ≤ t.val * (1 + 2 ^ (-50 : ℤ)) := le_mul_of_one_le_right s0 (le_add_of_nonneg_right (by positivity))
    have lo := (vn normal).1
    rw [c] at lo
    have k : (1 : ℝ) ≤ (1 - u) ^ 2 * (1 + 2 ^ (-50 : ℤ)) := by rw [u_eq]; norm_num
    have u0 := one_sub_u_nonneg
    calc norm.val + rest.val ≤ (1 - u) ^ 2 * (1 + 2 ^ (-50 : ℤ)) * (norm.val + rest.val) :=
          le_mul_of_one_le_left (add_nonneg n0 r0) k
      _ = (1 - u) * ((1 - u) * (norm.val + rest.val) * (1 + 2 ^ (-50 : ℤ))) := by ring
      _ ≤ (1 - u) * (t.val * (1 + 2 ^ (-50 : ℤ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right slo c0) u0
      _ ≤ _ := lo

/-- Page, `to_integers`, point 6 on the norm (line 410).

For one row: `norm`, `rest` as the three kernels leave them without a report; `k` runs over the numbers of the row
(both parts of a complex entry); `w_k = 2^(σ p_k)` the weight; `old_k = |h_k| + |l_k|` before the call, `new_k` the same
after it, `δ_k` what quantising adds.

Assumes `size`, `norm_old`, `rest_add` as `to_integers.contract` below concludes them (`RowSize`, the sum of
`weighted`, the second sum of `RestOk`), and `new_le`: the new words are the old ones rounded
(`row_integers`, conclusion 3), so `|h'| + |l'| ≤ |h| + |l| + δ`.

Concludes: the new `norm` is finite, not below `norm + rest`, and bounds the norm of the new row. -/
theorem to_integers.quantised (M : ArithModel)
    {norm rest : Float64Val} (size : RowSize norm rest) {ι : Type*} (S : Finset ι) (w old new δ : ι → ℝ)
    (norm_old : ∑ k ∈ S, (old k * w k) ^ 2 ≤ norm.val ^ 2) (rest_add : ∑ k ∈ S, (δ k * w k) ^ 2 ≤ rest.val ^ 2)
    (new_le : ∀ k ∈ S, |new k * w k| ≤ |old k * w k + δ k * w k|) :
    (to_integers M norm rest).IsFin ∧ norm.val + rest.val ≤ (to_integers M norm rest).val ∧
    ∑ k ∈ S, (new k * w k) ^ 2 ≤ (to_integers M norm rest).val ^ 2 := by
  obtain ⟨fin, ge⟩ := quantised_norm M size
  have n0 := size.norm_range.1
  have r0 := size.rest_range.1
  refine ⟨fin, ge, ?_⟩
  have cross : ∑ k ∈ S, (old k * w k) * (δ k * w k) ≤ norm.val * rest.val := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (mul_nonneg n0 r0))
    refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans ?_
    rw [mul_pow]
    exact mul_le_mul norm_old rest_add (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  calc ∑ k ∈ S, (new k * w k) ^ 2 ≤ ∑ k ∈ S, (old k * w k + δ k * w k) ^ 2 :=
        Finset.sum_le_sum fun k hk => sq_le_sq.2 (new_le k hk)
    _ = (∑ k ∈ S, (old k * w k) ^ 2) + 2 * (∑ k ∈ S, (old k * w k) * (δ k * w k)) + ∑ k ∈ S, (δ k * w k) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (norm.val + rest.val) ^ 2 := by nlinarith [norm_old, rest_add, cross]
    _ ≤ (to_integers M norm rest).val ^ 2 := pow_le_pow_left₀ (add_nonneg n0 r0) ge 2

private lemma val_lt_of_lt {a b : Float64Val} (h : Float64Val.lt a b) (ha : a.IsFin) (hb : b.IsFin) : a.val < b.val := by
  cases a <;> cases b <;> first | exact h | exact absurd ha id | exact absurd hb id

/-- Page, `error_bound`, Assumes, for a factor made with `quantise` (lines 410-411: the new `norm`, and `rest` is 0):
its sizes are those `error_bound.contract` asks for.

`size`, `below` and `zero` ("`norm_i = 0` means a zero row, with `rest_i = 0`", page, `to_integers`, Why, point 6) are
what `to_integers.contract` below concludes for the norms and rests of the kernels. -/
theorem to_integers.quantised_size (M : ArithModel) {norm rest : Float64Val} (size : RowSize norm rest)
    (below : Float64Val.lt norm (lit M (10 ^ 105))) (zero : norm.val = 0 → rest.val = 0) :
    RowSize (to_integers M norm rest) float64Zero := by
  have n0 := size.norm_range.1
  have r0 := size.rest_range.1
  have big : (10 : ℝ) ^ 105 ≤ 2 ^ (350 : ℤ) :=
    calc (10 : ℝ) ^ 105 = (10 ^ 3) ^ 35 := by rw [← pow_mul]
      _ ≤ (2 ^ 10) ^ 35 := pow_le_pow_left₀ (by positivity) (by norm_num) 35
      _ = 2 ^ (350 : ℤ) := by rw [← pow_mul]; exact (zpow_natCast (2 : ℝ) 350).symm
  have l := lit_val M (x := 10 ^ 105) (by
    rw [abs_of_nonneg (by positivity)]
    exact big.trans (two_zpow_le_omegaMax (by norm_num)))
  have ntop : norm.val ≤ 2 ^ (350 : ℤ) := by
    refine (val_lt_of_lt below size.finite.1 l.1).le.trans ?_
    rw [l.2]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) big
  have sum604 : norm.val + rest.val ≤ 2 ^ (604 : ℤ) + 2 ^ (350 : ℤ) := by
    rw [add_comm]; exact add_le_add size.rest_range.2.1 ntop
  have num : (1 + u) * (1 + 2 ^ (-50 : ℤ)) * (2 ^ (604 : ℤ) + 2 ^ (350 : ℤ)) ≤ 2 ^ (605 : ℤ) := by
    have h1 : (2 : ℝ) ^ (350 : ℤ) ≤ 2 ^ (-1 : ℤ) * 2 ^ (604 : ℤ) := by
      rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (1 + u) * (1 + 2 ^ (-50 : ℤ)) * (1 + 2 ^ (-1 : ℤ)) ≤ 2 := by rw [u_eq]; norm_num
    have c0 : (0 : ℝ) ≤ (1 + u) * (1 + 2 ^ (-50 : ℤ)) := mul_nonneg one_add_u_pos.le (by positivity)
    calc _ ≤ (1 + u) * (1 + 2 ^ (-50 : ℤ)) * ((1 + 2 ^ (-1 : ℤ)) * 2 ^ (604 : ℤ)) :=
          mul_le_mul_of_nonneg_left (by rw [add_mul, one_mul]; exact add_le_add le_rfl h1) c0
      _ = (1 + u) * (1 + 2 ^ (-50 : ℤ)) * (1 + 2 ^ (-1 : ℤ)) * 2 ^ (604 : ℤ) := by ring
      _ ≤ 2 * 2 ^ (604 : ℤ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 ^ (605 : ℤ) := by rw [show (605 : ℤ) = 604 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  have top : norm.val + rest.val ≤ 2 ^ (900 : ℤ) := by
    have h1 : norm.val ≤ 2 ^ (899 : ℤ) := ntop.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have h2 : rest.val ≤ 2 ^ (899 : ℤ) := size.rest_range.2.1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    calc norm.val + rest.val ≤ 2 ^ (899 : ℤ) + 2 ^ (899 : ℤ) := add_le_add h1 h2
      _ = 2 ^ (900 : ℤ) := by rw [show (900 : ℤ) = 899 + 1 by norm_num, zpow_add_one₀ two_ne_zero]; ring
  obtain ⟨sf, s0, -, -, shi⟩ := add_step M size.finite.1 size.finite.2 n0 r0 top
  set t := M.add_rn norm rest with ht
  have c : to_integers.up.val = 1 + 2 ^ (-50 : ℤ) := rfl
  have c0 : (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ) := by positivity
  have p605 : t.val * to_integers.up.val ≤ 2 ^ (605 : ℤ) := by
    rw [c]
    refine le_trans (mul_le_mul_of_nonneg_right (shi.trans (mul_le_mul_of_nonneg_left sum604 one_add_u_pos.le)) c0) ?_
    refine le_trans (le_of_eq ?_) num
    ring
  obtain ⟨vf, v0, -, vz, -⟩ := mul_step M (y := to_integers.up) sf trivial s0 (by rw [c]; exact c0)
    (p605.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vdef : to_integers M norm rest = M.mul_rn t to_integers.up := rfl
  have zr : float64Zero.val = 0 := val_float64Zero
  refine ⟨⟨vf, trivial⟩, ⟨v0, ?_, ?_⟩, by rw [zr], by rw [zr]; positivity, Or.inl zr⟩
  · rw [vdef, mul_rn_val M vf]
    exact rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) p605
  · rcases size.norm_range.2.2 with z | nbig
    · left
      have tz : t.val = 0 := le_antisymm (le_trans shi (by rw [zero z, z]; simp)) s0
      exact vz (by rw [tz, zero_mul])
    · right
      have tbig : (2 : ℝ) ^ (-537 : ℤ) ≤ t.val := by
        rw [ht, add_rn_val M sf]
        exact le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (by linarith)
      rw [vdef, mul_rn_val M vf]
      refine le_rn_of_le M (isFloat64Unbounded_zpow (by norm_num)) (le_trans tbig ?_)
      rw [c]
      exact le_mul_of_one_le_right s0 (le_add_of_nonneg_right (by positivity))

/-- The assumptions of `to_integers.quantised` can hold together (a zero row). -/
example (M : ArithModel) := to_integers.quantised M (norm := float64Zero) (rest := float64Zero)
  ⟨⟨trivial, trivial⟩, ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩,
    ⟨le_of_eq val_float64Zero.symm, by rw [val_float64Zero]; positivity, Or.inl val_float64Zero⟩⟩
  (ι := Fin 1) Finset.univ (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (by simp [val_float64Zero])
  (by simp [val_float64Zero]) (by simp)

/-! ### The three kernels together -/

open arith.kernels.residue_product

/-- Line 401 gives enough words, as `row_integers` asks. -/
theorem to_integers.n_words_enough {bits : ℕ} (bits_range : 24 ≤ bits ∧ bits ≤ 124) :
    bits ≤ 32 * to_integers.n_words bits - 2 ∧ 2 ≤ to_integers.n_words bits ∧ to_integers.n_words bits ≤ 4 := by
  unfold to_integers.n_words
  split <;> omega

/-- `rest ≤ 2^604` in a row without report: `rest = RU(ρ 2^-s)` and `ρ ≤ int_norm ≤ 2^bits`. -/
private lemma rest_le (M : ArithModel) {partial_ : ℤ → Float64Val} {n_part n_rows blocks : ℕ} {norm : ℕ → Float64Val}
    {row_exp : ℕ → ℤ} {bits : ℤ} {before : Rests} {i : ℕ} (hi : i < n_rows) (hb : i < blocks * 128)
    (small : |row_exp i| ≤ 480) (bits_high : bits ≤ 124)
    (nf : ((row_rests M partial_ n_part n_rows blocks norm row_exp bits before).int_norm i).IsFin)
    (nb : ((row_rests M partial_ n_part n_rows blocks norm row_exp bits before).int_norm i).val ≤ 2 ^ bits)
    (n0 : 0 ≤ (norm i).val)
    (rf : ((row_rests M partial_ n_part n_rows blocks norm row_exp bits before).rest i).IsFin) :
    ((row_rests M partial_ n_part n_rows blocks norm row_exp bits before).rest i).val ≤ 2 ^ (604 : ℤ) := by
  have s1 := (abs_le.1 small).1
  have s2 := (abs_le.1 small).2
  have run : (i < n_rows ∧ i < blocks * 128) ∧ ¬(480 < row_exp i ∨ row_exp i < -480) :=
    ⟨⟨hi, hb⟩, by omega⟩
  rw [row_rests_def] at nf nb rf ⊢
  dsimp only at nf nb rf ⊢
  rw [if_pos run] at nf nb rf ⊢
  set rho := row_rho M partial_ n_part (norm i) i with hrho
  have parts := add_ru_isFin_args M nf
  have le := le_add_ru_val M nf
  have p1 := arith.kernels.residue_product.pow2i_val (e := row_exp i) (by omega) (by omega)
  have p2 := arith.kernels.residue_product.pow2i_val (e := -row_exp i) (by omega) (by omega)
  have x0 : 0 ≤ (M.mul_ru (norm i) (arith.kernels.residue_product.pow2i (row_exp i))).val := by
    refine le_trans ?_ (le_mul_ru_val M parts.1)
    rw [p1.2]; exact mul_nonneg n0 (by positivity)
  have rho_le : rho.val ≤ 2 ^ (124 : ℤ) :=
    le_trans (by linarith) (nb.trans (zpow_le_zpow_right₀ (by norm_num) bits_high))
  have prod : rho.val * 2 ^ (-row_exp i) ≤ 2 ^ (604 : ℤ) := by
    refine le_trans (mul_le_mul_of_nonneg_right rho_le (by positivity)) ?_
    rw [← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have finite := rf
  rw [mul_ru_finite M parts.2 p2.1, p2.2] at finite ⊢
  unfold roundRUVal at finite ⊢
  have om : (0 : ℝ) ≤ omegaMax := le_trans (by positivity) (two_zpow_le_omegaMax (show (0 : ℤ) ≤ 1023 by norm_num))
  have p604 : (0 : ℝ) ≤ 2 ^ (604 : ℤ) := by positivity
  split_ifs at finite ⊢
  all_goals first
    | exact ru_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) prod
    | exact False.elim finite
    | (change (-omegaMax : ℝ) ≤ _; exact le_trans (neg_nonpos.2 om) p604)

/-! ### Rows of zeros, point 4 for them, and point 6 -/

/-- A row of zeros gives partial sums 0: every entry is read without a rest. -/
private lemma partial_zero (M : ArithModel) {cx : Bool} {W : ℕ} {g : RowIntegerArgs} {basis : ModPlan} {root : ℕ → ℕ}
    {bits : ℤ} {grid_x grid_y : ℕ} {before after : RowArrays}
    (call : RowCall cx W g basis root bits grid_x grid_y before)
    (run : after ∈ row_integers M cx W g basis grid_x grid_y before) {i : ℕ} (hi_ : i < g.n_rows)
    (small : |g.row_exp i| ≤ 480)
    (zero : ∀ p < (g.rows cx before).n_vals,
      (g.rows cx before).finite i p ∧ (g.rows cx before).h i p = 0 ∧ (g.rows cx before).l i p = 0)
    {k : ℕ} (hk : k < grid_y) : after.partial_ (i * grid_y + k) = float64Zero := by
  have sizes : ∀ a < g.n_inner, ∀ c < parts cx, (entry_number M cx g before i a c).size = float64Zero := by
    intro a ha c hc
    have hp : a * parts cx + c < (g.rows cx before).n_vals := by
      change a * parts cx + c < g.n_inner * parts cx
      calc a * parts cx + c < a * parts cx + parts cx := by omega
        _ = (a + 1) * parts cx := by ring
        _ ≤ g.n_inner * parts cx := Nat.mul_le_mul_right _ ha
    set p := a * parts cx + c with hp_def
    have shift : (g.rows cx before).e p = inner_e 0 g.inner_exp g.inner_sign a := by
      have h1 : p >>> (if cx then 1 else 0) = a >>> 0 := by
        rw [hp_def]
        cases cx
        · have : c = 0 := by simp [parts] at hc; omega
          simp [parts, this]
        · have : c < 2 := by simpa [parts] using hc
          simp [parts, Nat.shiftRight_eq_div_pow]; omega
      unfold Rows.e RowIntegerArgs.rows inner_e
      cases g.inner_exp with
      | none => rfl
      | some q => simp only; rw [h1]
    have er := abs_le.1 (call.exps p hp)
    rw [shift] at er
    have sr := abs_le.1 small
    set t := g.row_exp i + inner_e 0 g.inner_exp g.inner_sign a with ht
    have t_low : -1022 ≤ t := by omega
    have t_high : t ≤ 1023 := by omega
    have z0 : IsFloat64 ((0 : ℤ) : ℝ) := by rw [Int.cast_zero]; exact isFloat64_zero
    obtain ⟨fin, h0, l0⟩ := zero p hp
    have rest0 : ∀ x : Float64Val, x.IsFin → x.val = 0 → (nearest_int128 M x (pow2i t)).2.1 = float64Zero :=
      fun x f v => reread M f t_low t_high z0 (by rw [v, zero_mul, Int.cast_zero])
    have rh : (nearest_int128 M (before.hi (i * g.ld + p)) (pow2i t)).2.1 = float64Zero := rest0 _ fin.1 h0
    have rl : (if g.has_lo then nearest_int128 M (before.lo (i * g.ld + p)) (pow2i t)
        else (0, float64Zero, float64Zero)).2.1 = float64Zero := by
      split_ifs with has
      · have low : (g.rows cx before).low i = some (fun a : ℕ => before.lo ((i : ℤ) * g.ld + a)) := by
          unfold Rows.low RowIntegerArgs.rows; simp [has]
        have lv : (g.rows cx before).l i p = (before.lo (i * g.ld + p)).val := by
          unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
        exact rest0 _ (fin.2 _ low) (lv ▸ l0)
      · rfl
    have size : (entry_number M cx g before i a c).size = M.add_ru
        (nearest_int128 M (before.hi (i * g.ld + p)) (pow2i t)).2.1.abs
        (if g.has_lo then nearest_int128 M (before.lo (i * g.ld + p)) (pow2i t)
          else (0, float64Zero, float64Zero)).2.1.abs := rfl
    rw [size, rh, rl, abs_zero64, add_ru_zeros]
  have threads : (fun lane : Fin 32 => thread_rest_sq M cx g before i k lane.val) = fun _ => float64Zero := by
    funext lane
    unfold thread_rest_sq
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq seg h => ?_) _ rfl
    refine fold_keep (fun sq => sq = float64Zero) _ _ (fun sq e h => ?_) _ h
    have : ∀ (L : List ℕ), (∀ c ∈ L, c < parts cx) → ∀ sq, sq = float64Zero → L.foldl (fun sq c =>
        let a := first_entry k lane.val seg + e
        if a < g.n_inner then
          let r := (entry_number M cx g before i a c).size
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
        · rw [sizes _ q y (sub y List.mem_cons_self), h, fma_ru_zeros]
        · exact h
    exact this _ (fun c hc => List.mem_range.1 hc) _ h
  have warp : arith.kernels.exact_arith.warp_sum_ru M (fun _ : Fin 32 => float64Zero) = fun _ => float64Zero := by
    rw [arith.kernels.exact_arith.warp_sum_ru_def]
    simp only [List.foldl_cons, List.foldl_nil, Assume.cuda.shfl_xor, add_ru_zeros]
  rw [row_integers_def] at run
  rw [written_partial M run.2.2.2 call.rows_covered hi_ hk, threads, warp]

/-- Partial sums 0 give `rest = 0`, whatever the norm is. -/
private lemma rest_zero (M : ArithModel) {partial_ : ℤ → Float64Val} {n_part n_rows blocks : ℕ} {norm : ℕ → Float64Val}
    {row_exp : ℕ → ℤ} {bits : ℤ} {before : Rests} {i : ℕ} (hi_ : i < n_rows) (hb : i < blocks * 128)
    (small : |row_exp i| ≤ 480) (zero : ∀ k < n_part, partial_ (i * n_part + k) = float64Zero) :
    (row_rests M partial_ n_part n_rows blocks norm row_exp bits before).rest i = float64Zero := by
  have s1 := (abs_le.1 small).1
  have s2 := (abs_le.1 small).2
  have run : (i < n_rows ∧ i < blocks * 128) ∧ ¬(480 < row_exp i ∨ row_exp i < -480) := ⟨⟨hi_, hb⟩, by omega⟩
  -- `row_rho` runs over the numbers `0 .. n_part - 1` cast to whole numbers
  have sum : ∀ L : List ℤ, (∀ k ∈ L, ∃ a < n_part, k = (a : ℤ)) →
      L.foldl (fun rho k => M.add_ru rho (partial_ (i * n_part + k))) float64Zero = float64Zero := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons y L ih =>
      intro sub
      obtain ⟨a, ha, rfl⟩ := sub y List.mem_cons_self
      rw [List.foldl_cons, zero a ha, add_ru_zeros]
      exact ih fun k hk => sub k (List.mem_cons_of_mem _ hk)
  have root : dsqrt_ru M float64Zero = float64Zero := by
    change (if (0 : ℝ) ≤ 0 then roundRUVal M.ru M.ru_mem (Real.sqrt 0) else .nan) = _
    rw [if_pos le_rfl, Real.sqrt_zero, roundRUVal_eq_self M isFloat64_zero]
    rfl
  have rho : row_rho M partial_ n_part (norm i) i = float64Zero := by
    have no : ¬Float64Val.lt float64Zero float64Zero := fun h => lt_irrefl (0 : ℝ) h
    unfold row_rho
    dsimp only
    rw [sum _ fun k hk => by
      simp at hk
      obtain ⟨a, ha, h⟩ := hk
      exact ⟨a, ha, h⟩]
    split_ifs
    · rw [root, add_ru_zeros]
    · rfl
  rw [row_rests_def]
  dsimp only
  rw [if_pos run, rho]
  have p := arith.kernels.residue_product.pow2i_val (e := -row_exp i) (by omega) (by omega)
  rw [mul_ru_finite M isFin_float64Zero p.1, val_float64Zero, zero_mul, roundRUVal_eq_self M isFloat64_zero]
  rfl

/-- The norm kernels write what `store_row_norm` makes from one number of each row. -/
private lemma row_made (M : ArithModel) {D : Rows} {n_rows : ℕ} {bits : ℤ} {beforeN aN : Norms}
    (normsRun : (∃ blocks, n_rows ≤ blocks * 4 ∧ row_norms_by_warp M D n_rows blocks bits beforeN = aN) ∨
      aN ∈ row_norms_by_block M D n_rows bits beforeN) {i : ℕ} (hi_ : i < n_rows) :
    ∃ sq, aN.norm i = (store_row_norm M sq bits).norm ∧
      ∀ e, aN.row_exp = some e → e i = (store_row_norm M sq bits).row_exp := by
  rcases normsRun with ⟨blocks, enough, run⟩ | run
  · have w : i < n_rows ∧ i < blocks * 4 := ⟨hi_, by omega⟩
    subst run
    rw [row_norms_by_warp_def]
    refine ⟨arith.kernels.exact_arith.warp_sum_ru M (fun lane => D.square_sum M i lane.val 32) 0,
      by simp only [if_pos w], fun e he => ?_⟩
    simp only [Option.map_eq_some_iff] at he
    obtain ⟨e0, -, rfl⟩ := he
    simp only [if_pos w]
  · rw [row_norms_by_block_def] at run
    simp only [Prog.mem_bind, Prog.mem_pure] at run
    obtain ⟨sq, -, rfl⟩ := run
    refine ⟨sq ⟨i, hi_⟩, by simp only [dif_pos hi_], fun e he => ?_⟩
    simp only [Option.map_eq_some_iff] at he
    obtain ⟨e0, -, rfl⟩ := he
    simp only [dif_pos hi_]

/-- A norm 0 gives the exponent `bits`. -/
private lemma exp_of_zero_norm (M : ArithModel) (sq : Float64Val) (bits : ℤ)
    (fin : (store_row_norm M sq bits).norm.IsFin) (zero : (store_row_norm M sq bits).norm.val = 0) :
    (store_row_norm M sq bits).row_exp = bits := by
  rw [store_row_norm_def] at fin zero ⊢
  dsimp only at fin zero ⊢
  rw [if_neg]
  rintro ⟨h, -⟩
  have := val_lt_of_lt h isFin_float64Zero fin
  rw [val_float64Zero, zero] at this
  exact lt_irrefl 0 this

/-- Page, `to_integers`, point 6, one row: the new words are `N_a 2^(-s - e_a)`, and `norm` of line 410 bounds the
weighted norm of the new row. -/
private lemma quantised_row (M : ArithModel) {cx : Bool} {W : ℕ} {g : RowIntegerArgs} {basis : ModPlan}
    {root : ℕ → ℕ} {bits : ℤ} {grid_x grid_y : ℕ} {before after : RowArrays}
    (call : RowCall cx W g basis root bits grid_x grid_y before) (quantise : g.quantise = true)
    (run : after ∈ row_integers M cx W g basis grid_x grid_y before) {i : ℕ} (hi_ : i < g.n_rows)
    (small : |g.row_exp i| ≤ 480) (low : bits - 349 ≤ g.row_exp i)
    {norm rest int_norm : Float64Val} (size : RowSize norm rest)
    (norm_old : ∑ p ∈ Finset.range (g.rows cx before).n_vals, (g.rows cx before).weighted i p ≤ norm.val ^ 2)
    (restOk : RestOk (g.rows cx before) (g.row_exp i) bits i rest int_norm) :
    (∀ p < (g.rows cx before).n_vals, (g.rows cx after).finite i p ∧
      (g.rows cx after).x i p =
        (g.rows cx before).integer (g.row_exp i) i p * (2 : ℝ) ^ (-g.row_exp i - (g.rows cx before).e p)) ∧
    ∑ p ∈ Finset.range (g.rows cx before).n_vals, (g.rows cx after).weighted i p ≤ (to_integers M norm rest).val ^ 2 := by
  obtain ⟨-, fits, -, distances, -, -, -, -⟩ := restOk
  have first := ((row_integers.contract M call run).2.1 i hi_ small fits).2 quantise low
  set D := g.rows cx before with hD
  set s := g.row_exp i with hs
  have words : ∀ p < D.n_vals, (g.rows cx after).finite i p ∧
      (g.rows cx after).h i p = rintZ (D.h i p * (2 : ℝ) ^ (s + D.e p)) * (2 : ℝ) ^ (-(s + D.e p)) ∧
      (g.rows cx after).l i p = rintZ (D.l i p * (2 : ℝ) ^ (s + D.e p)) * (2 : ℝ) ^ (-(s + D.e p)) := by
    intro p hp
    obtain ⟨hif, hiv, lov, -, -⟩ := first p hp
    refine ⟨⟨hif, fun l hl => ?_⟩, hiv, ?_⟩
    · by_cases has : g.has_lo = true
      · have eq : (g.rows cx after).low i = some (fun a : ℕ => after.lo ((i : ℤ) * g.ld + a)) := by
          unfold Rows.low RowIntegerArgs.rows; simp [has]
        rw [show (g.rows cx after).low i = some l from hl, Option.some.injEq] at eq
        subst eq
        exact (lov has).1
      · have eq : (g.rows cx after).low i = none := by
          unfold Rows.low RowIntegerArgs.rows; simp [has]
        rw [show (g.rows cx after).low i = some l from hl] at eq
        cases eq
    · by_cases has : g.has_lo = true
      · have eq : (g.rows cx after).l i p = (after.lo (i * g.ld + p)).val := by
          unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
        rw [eq]
        exact (lov has).2
      · have eq : ∀ m : RowArrays, (g.rows cx m).l i p = 0 := by
          intro m
          unfold Rows.l low_val Rows.low RowIntegerArgs.rows; simp [has]
        rw [eq after, hD, eq before, zero_mul, show rintZ (0 : ℝ) = 0 by simpa using rintZ_intCast 0,
          Int.cast_zero, zero_mul]
  refine ⟨fun p hp => ⟨(words p hp).1, ?_⟩, ?_⟩
  · change (g.rows cx after).h i p + (g.rows cx after).l i p = _
    rw [(words p hp).2.1, (words p hp).2.2, show -s - D.e p = -(s + D.e p) by ring]
    unfold Rows.integer
    push_cast
    ring
  have shrink : ∀ (z : ℝ) (t : ℤ),
      |(rintZ (z * 2 ^ t) : ℝ) * 2 ^ (-t)| ≤ |z| + |z * 2 ^ t - rintZ (z * 2 ^ t)| * 2 ^ (-t) := by
    intro z t
    have pos : (0 : ℝ) < 2 ^ (-t) := zpow_pos two_pos _
    have back : z * 2 ^ t * 2 ^ (-t) = z := by
      rw [mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, mul_one]
    have e : (rintZ (z * 2 ^ t) : ℝ) * 2 ^ (-t) = z - (z * 2 ^ t - rintZ (z * 2 ^ t)) * 2 ^ (-t) := by
      rw [sub_mul, back]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos pos]
  have weight : ∀ p, (2 : ℝ) ^ (-(s + D.e p)) * 2 ^ D.e p = 2 ^ (-s) := by
    intro p
    rw [← zpow_add₀ two_ne_zero, show -(s + D.e p) + D.e p = -s by ring]
  have new := (to_integers.quantised M size (Finset.range D.n_vals) (fun p => (2 : ℝ) ^ D.e p)
    (fun p => |D.h i p| + |D.l i p|) (fun p => |(g.rows cx after).h i p| + |(g.rows cx after).l i p|)
    (fun p => D.distance s i p * (2 : ℝ) ^ (-(s + D.e p))) norm_old
    (by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) distances
      rw [mul_assoc, weight])
    (fun p hp => by
      have hp := Finset.mem_range.1 hp
      have w0 : (0 : ℝ) ≤ 2 ^ D.e p := by positivity
      have d0 : 0 ≤ D.distance s i p * (2 : ℝ) ^ (-(s + D.e p)) :=
        mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      rw [abs_of_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) w0),
        abs_of_nonneg (add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) w0) (mul_nonneg d0 w0)),
        ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ w0
      rw [(words p hp).2.1, (words p hp).2.2]
      refine (add_le_add (shrink _ _) (shrink _ _)).trans (le_of_eq ?_)
      unfold Rows.distance
      ring)).2.2
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ => rfl)) new

/-- Page, `to_integers`, point 6, "a second call with the same exponents finds the same integers and rest 0, or it gives
a report": if the second call gives no report, its row has the same words and bytes, and `rest = 0`. `fits` is concluded
by the first `row_rests` (`RestOk`), `exp_range` by point 4 or by the caller. -/
theorem to_integers.second_call (M : ArithModel) {cx : Bool} {W : ℕ} {g : RowIntegerArgs} {basis : ModPlan}
    {root : ℕ → ℕ} {bits : ℤ} {grid_x grid_y : ℕ} {before after again : RowArrays}
    (call : RowCall cx W g basis root bits grid_x grid_y before) (quantise : g.quantise = true)
    (run : after ∈ row_integers M cx W g basis grid_x grid_y before)
    (run' : again ∈ row_integers M cx W g basis grid_x grid_y after) {i : ℕ} (hi_ : i < g.n_rows)
    (exp_range : |g.row_exp i| ≤ 480 ∧ bits - 349 ≤ g.row_exp i)
    (fits : ∀ p < (g.rows cx before).n_vals, (g.rows cx before).Fits (g.row_exp i) bits i p)
    {blocks : ℕ} (enough : i < blocks * 128) (norm : ℕ → Float64Val) (beforeQ : Rests) :
    (row_rests M again.partial_ grid_y g.n_rows blocks norm g.row_exp bits beforeQ).rest i = float64Zero ∧
    (∀ p < (g.rows cx before).n_vals,
      again.hi (i * g.ld + p) = after.hi (i * g.ld + p) ∧ again.lo (i * g.ld + p) = after.lo (i * g.ld + p)) ∧
    ∀ a < g.inner_padded, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
      again.out (((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a) =
        after.out (((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a) := by
  obtain ⟨partials, words, bytes⟩ :=
    row_integers.second_call M call quantise run run' hi_ exp_range fits
  refine ⟨rest_zero M hi_ enough exp_range.1 fun k hk => ?_, words, bytes⟩
  obtain ⟨f, v⟩ := partials k hk
  exact eq_of_isFin_val f isFin_float64Zero (by rw [v, val_float64Zero])

/-- Page, `to_integers`, points 1 to 6 for every row, from the three kernels (lines 392-408) and line 410, and the
sizes of `norm` and `rest` that `error_bound` asks for. The second sentence of point 6 on a second call is
`to_integers.second_call`.

The runs are those of the kernels; the C functions that start them only choose the grid. `N_a` of the page is
`D.integer (g.row_exp i) i a`, the positions `a` run over both parts of a complex entry, `D = g.rows cx beforeR` are
the input rows, `D.weighted i a` is `(|h_a| + |l_a|)² 4^(σ p)`.

Visible hypotheses, each with its supplier (page, Assumes):
* `padded`, `length`, `layout`, `channel_stride`: the shapes of lines 377-398 (glue, `Assumptions.md` N27);
* `words`: the plan is handed over with `n_words` of line 401 (`device_struct`);
* `tables`, `channels_apart`: the plan (`ModuliPlan`);
* `exps`: `|σ p_k| ≤ 500` (line 390, no report);
* `normsRun`, `integersRun`, `restsRun`: the three launches return (else `ensure_ok` stops);
* `same_exp`: the kernels read the array `row_exp` that the norm kernel wrote, or the given one (lines 394, 402, 406);
* `no_report`: the bits 1 and 4 of the fault word are not set.

Concludes: enough words; for every row the sizes of `norm` and `rest`, and `rest = 0` if `norm = 0`; point 1; points 2
and 3 (`RestOk`); point 4; the bytes (point 5); with `quantise` the new words, the new norm (line 410) and its size
(point 6). There the lower limit `bits - 349 ≤ s` is point 4 if the function makes the exponents, and the caller's if
they are given (the callers give `bits`: `arith/front.py:132`, `elimination/factor.py:148`). -/
theorem to_integers.contract (M : ArithModel) {cx : Bool} {g : RowIntegerArgs} {basis : ModPlan} {root : ℕ → ℕ}
    {bits : ℕ} (bits_range : 24 ≤ bits ∧ bits ≤ 124) (words : basis.n_words = to_integers.n_words bits)
    {beforeR : RowArrays} {beforeN : Norms} {beforeQ : Rests}
    (padded : 128 ∣ g.inner_padded) (length : g.n_inner ≤ g.inner_padded)
    (layout : ((g.n_inner * arith.kernels.residue_product.parts cx : ℕ) : ℤ) ≤ g.ld)
    (exps : ∀ a < (g.rows cx beforeR).n_vals, |(g.rows cx beforeR).e a| ≤ 500)
    (tables : g.no_channels = false → EmitTables cx basis.n_words basis root)
    (channel_stride : (4 : ℤ) ∣ g.chan_stride ∧ (g.n_rows : ℤ) * g.inner_padded ≤ g.chan_stride)
    (channels_apart : ∀ m < basis.n_mod, ∀ m' < basis.n_mod, m ≠ m' →
      basis.chan0 m + n_channels cx (basis.kind m) ≤ basis.chan0 m' ∨
      basis.chan0 m' + n_channels cx (basis.kind m') ≤ basis.chan0 m)
    {aN : Norms}
    (normsRun : (∃ blocks, g.n_rows ≤ blocks * 4 ∧
        row_norms_by_warp M (g.rows cx beforeR) g.n_rows blocks bits beforeN = aN) ∨
      aN ∈ row_norms_by_block M (g.rows cx beforeR) g.n_rows bits beforeN)
    {aR : RowArrays} (integersRun : aR ∈ row_integers M cx basis.n_words g basis ((g.n_rows + 3) / 4)
      ((g.inner_padded + 511) / 512) beforeR)
    {aQ : Rests} (restsRun : row_rests M aR.partial_ ((g.inner_padded + 511) / 512) g.n_rows
      ((g.n_rows + 127) / 128) aN.norm g.row_exp bits beforeQ = aQ)
    (same_exp : ∀ e, aN.row_exp = some e → ∀ i < g.n_rows, g.row_exp i = e i)
    (no_report : ¬aN.fault ∧ ¬aQ.fault) :
    let D := g.rows cx beforeR
    (bits ≤ 32 * basis.n_words - 2 ∧ 2 ≤ basis.n_words ∧ basis.n_words ≤ 4) ∧
    ∀ i < g.n_rows,
      RowSize (aN.norm i) (aQ.rest i) ∧
      ((aN.norm i).val = 0 → (aQ.rest i).val = 0) ∧
      (∑ a ∈ Finset.range D.n_vals, D.weighted i a ≤ (aN.norm i).val ^ 2 ∧
        Float64Val.lt (aN.norm i) (lit M (10 ^ 105))) ∧
      RestOk D (g.row_exp i) bits i (aQ.rest i) (aQ.int_norm i) ∧
      (|g.row_exp i| ≤ 480 ∧
        (aN.row_exp.isSome → (bits : ℤ) - 349 ≤ g.row_exp i ∧ g.row_exp i ≤ bits + 340 ∧
          ((aN.norm i).val = 0 → g.row_exp i = bits))) ∧
      (g.quantise = true → (aN.row_exp.isSome = true ∨ (bits : ℤ) - 349 ≤ g.row_exp i) →
        (∀ p < D.n_vals, (g.rows cx aR).finite i p ∧
          (g.rows cx aR).x i p = D.integer (g.row_exp i) i p * (2 : ℝ) ^ (-g.row_exp i - D.e p)) ∧
        ∑ p ∈ Finset.range D.n_vals, (g.rows cx aR).weighted i p ≤ (to_integers M (aN.norm i) (aQ.rest i)).val ^ 2 ∧
        RowSize (to_integers M (aN.norm i) (aQ.rest i)) float64Zero) ∧
      (g.no_channels = false → ∀ a < g.inner_padded, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
        ResidueByte (basis.modulus m)
          (residue_target cx (basis.kind m) (root m) c
            (stored_integer cx g D (g.row_exp i) i a 0) (stored_integer cx g D (g.row_exp i) i a 1))
          (aR.out (((basis.chan0 m + c : ℕ) : ℤ) * g.chan_stride + i * g.inner_padded + a))) := by
  intro D
  have W := to_integers.n_words_enough bits_range
  rw [← words] at W
  refine ⟨W, ?_⟩
  have exps' : ∀ a < (g.rows cx beforeR).n_vals, |(g.rows cx beforeR).e a| ≤ 1022 :=
    fun a ha => (exps a ha).trans (by norm_num)
  have ok : NormsOk M (g.rows cx beforeR) g.n_rows bits beforeN aN := by
    rcases normsRun with ⟨blocks, enough, run⟩ | run
    · exact row_norms_by_warp.contract M exps' enough run
    · exact row_norms_by_block.contract M exps' run
  have enough : g.n_rows ≤ (g.n_rows + 127) / 128 * 128 := by omega
  have call : RowCall cx basis.n_words g basis root bits ((g.n_rows + 3) / 4) ((g.inner_padded + 511) / 512)
      beforeR :=
    ⟨padded, length, by omega, by omega, layout, exps, ⟨by positivity, by exact_mod_cast bits_range.2⟩,
      by have := W.1; have := W.2.1; omega, tables, channel_stride, channels_apart⟩
  obtain ⟨partials, bytes, -⟩ := row_integers.contract M call integersRun
  have from_norms : ∀ i < g.n_rows, NonNegOrInf (aN.norm i) ∧ ((aN.norm i).IsFin →
      (∀ a < D.n_vals, D.finite i a) ∧ ∑ a ∈ Finset.range D.n_vals, D.weighted i a ≤ (aN.norm i).val ^ 2) := by
    intro i hi
    obtain ⟨s, rn, -⟩ := ok.1 i hi
    exact ⟨rn.1, fun h => ⟨(rn.2.1 h).1, (rn.2.1 h).2.1⟩⟩
  have parts_enough : ∀ a < D.n_vals, (a >>> D.shift) / 512 < (g.inner_padded + 511) / 512 := by
    intro a ha
    have h : a >>> D.shift < g.n_inner := by
      cases cx <;>
        simp [D, RowIntegerArgs.rows, arith.kernels.residue_product.parts, Nat.shiftRight_eq_div_pow] at ha ⊢ <;> omega
    omega
  obtain ⟨fault, -, per⟩ := row_rests.contract M (D := D) (bits := bits) parts_enough exps
    (by exact_mod_cast bits_range.1) (by exact_mod_cast bits_range.2) enough from_norms
    (fun i hi k hk => partials i hi k hk) restsRun
  intro i hi
  have normal : Float64Val.lt (aN.norm i) (lit M (10 ^ 105)) := by
    by_contra h
    exact no_report.1 (ok.2.2.2.2.2 ⟨i, hi, h⟩ |> fun x => x)
  have clean : |g.row_exp i| ≤ 480 ∧ Float64Val.le (aQ.int_norm i) (arith.kernels.residue_product.pow2i bits) := by
    by_contra h
    refine no_report.2 (fault.2 ⟨i, hi, ?_⟩)
    rcases not_and_or.1 h with h | h
    · exact Or.inl (not_le.1 h)
    · exact Or.inr h
  have restOk := (per i hi).2 clean.1 clean.2
  obtain ⟨s, rn, made⟩ := ok.1 i hi
  have store := rn.2.2 (by exact_mod_cast bits_range.1) (by exact_mod_cast bits_range.2)
  have nfin := (store.1 normal).1
  have nfacts := rn.2.1 nfin
  have n0 : 0 ≤ (aN.norm i).val := rn.1.2 nfin
  have ntop : (aN.norm i).val ≤ 2 ^ (605 : ℤ) := by
    have big : (10 : ℝ) ^ 105 ≤ 2 ^ (350 : ℤ) :=
      calc (10 : ℝ) ^ 105 = (10 ^ 3) ^ 35 := by rw [← pow_mul]
        _ ≤ (2 ^ 10) ^ 35 := pow_le_pow_left₀ (by positivity) (by norm_num) 35
        _ = 2 ^ (350 : ℤ) := by rw [← pow_mul]; exact (zpow_natCast (2 : ℝ) 350).symm
    have l := lit_val M (x := 10 ^ 105) (by
      rw [abs_of_nonneg (by positivity)]
      exact big.trans (two_zpow_le_omegaMax (by norm_num)))
    refine (val_lt_of_lt normal nfin l.1).le.trans ?_
    rw [l.2]
    exact (rn_le_of_le M (isFloat64Unbounded_zpow (by norm_num)) big).trans
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  obtain ⟨⟨rf, r0, nf, i0⟩, fits, -, -, squares, top, -, low⟩ := id restOk
  have int_le : (aQ.int_norm i).val ≤ 2 ^ (bits : ℤ) :=
    (abs_le_of_sq_le_sq' top (by positivity)).2
  have rtop : (aQ.rest i).val ≤ 2 ^ (604 : ℤ) := by
    have h := rest_le M (partial_ := aR.partial_) (n_part := (g.inner_padded + 511) / 512) (n_rows := g.n_rows)
      (blocks := (g.n_rows + 127) / 128) (norm := aN.norm) (row_exp := g.row_exp) (bits := bits) (before := beforeQ)
      hi (lt_of_lt_of_le hi enough) clean.1 (by exact_mod_cast bits_range.2)
    rw [restsRun] at h
    exact h nf int_le n0 rf
  have size : RowSize (aN.norm i) (aQ.rest i) :=
    ⟨⟨nfin, rf⟩,
      ⟨n0, ntop, (em ((aN.norm i).val = 0)).imp id nfacts.2.2.2⟩,
      ⟨r0, rtop, (em ((aQ.rest i).val = 0)).imp id low⟩⟩
  have zero : (aN.norm i).val = 0 → (aQ.rest i).val = 0 := by
    intro z
    have parts0 : ∀ k < (g.inner_padded + 511) / 512,
        aR.partial_ (i * ((g.inner_padded + 511) / 512 : ℕ) + k) = float64Zero := fun k hk =>
      partial_zero M call integersRun hi clean.1
        (fun p hp => ⟨nfacts.1 p hp, (nfacts.2.2.1 z p hp).1, (nfacts.2.2.1 z p hp).2⟩) hk
    rw [← restsRun, rest_zero M hi (lt_of_lt_of_le hi enough) clean.1 parts0, val_float64Zero]
  have made4 : aN.row_exp.isSome → (bits : ℤ) - 349 ≤ g.row_exp i ∧ g.row_exp i ≤ bits + 340 ∧
      ((aN.norm i).val = 0 → g.row_exp i = bits) := by
    intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
    have es : g.row_exp i = s := (same_exp e he i hi).trans (made e he)
    have r := (store.1 normal).2.2
    refine ⟨es ▸ r.1, es ▸ r.2.1, fun z => ?_⟩
    obtain ⟨sq, hn, hs⟩ := row_made M normsRun hi
    rw [same_exp e he i hi, hs e he]
    exact exp_of_zero_norm M sq bits (hn ▸ nfin) (hn ▸ z)
  refine ⟨size, zero, ⟨nfacts.2.1, normal⟩, restOk, ⟨clean.1, made4⟩, fun quantise lower => ?_, ?_⟩
  · have low' : (bits : ℤ) - 349 ≤ g.row_exp i := lower.elim (fun h => (made4 h).1) id
    obtain ⟨new, bound⟩ := quantised_row M call quantise integersRun hi clean.1 low' size nfacts.2.1 restOk
    exact ⟨new, bound, to_integers.quantised_size M size normal zero⟩
  · intro channels a ha m hm c hc
    refine (bytes i hi clean.1 fits).1 channels (fun q hq => ?_) a ha m hm c hc
    have one : (D.integer (g.row_exp i) i q : ℝ) ^ 2 ≤ (2 ^ (bits : ℤ)) ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun a => ((D.integer (g.row_exp i) i a : ℤ) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.2 hq)) (squares.trans top)
    exact abs_le.2 (abs_le_of_sq_le_sq' one (by positivity))

/-- The assumptions of `to_integers.contract` can hold together: the call of the examples of
`kernels/residue_product.lean` (one column, no modulus) with no row. This shows only that the assumptions on the call do
not contradict each other; the ones on single rows are met by the examples of the kernel contracts. -/
example (M : ArithModel) : True := by
  obtain ⟨aR, run⟩ := row_integers.exists_result M false 2 { exampleRowArgs with n_rows := 0 } examplePlan 0 1
    exampleArrays
  have := to_integers.contract M (cx := false) (g := { exampleRowArgs with n_rows := 0 }) (basis := examplePlan)
    (root := fun _ => 0) (bits := 24) (by norm_num) (by rfl) (beforeR := exampleArrays)
    (beforeN := ⟨fun _ => .nan, none, False⟩) (beforeQ := ⟨fun _ => .nan, fun _ => .nan, False⟩)
    exampleRowCall.padded exampleRowCall.length exampleRowCall.layout
    (fun _ _ => by simp [exampleRowArgs, RowIntegerArgs.rows, Rows.e, inner_e]) exampleRowCall.tables
    (by norm_num [exampleRowArgs]) exampleRowCall.channels_apart
    (Or.inl ⟨0, Nat.le_refl 0, rfl⟩) run rfl
    (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
    ⟨by rw [row_norms_by_warp_def]; rintro ⟨i, w, -⟩; exact Nat.not_lt_zero i w.1,
      by rw [row_rests_def]; rintro ⟨i, w, -⟩; exact Nat.not_lt_zero i w.1⟩
  trivial

/-! ## `crt_tile` and `product_of_integers`: what they read of a factor and of the plan -/

open arith.kernels.residue_product

/-- What `modular_tile` and `crt_tile` read of a factor made by `to_integers`: the stored remainder of channel, row and
position (`A.residues`), the row exponents and the bounds `int_norm`. -/
structure Factor where
  byte : ℕ → ℕ → ℕ → BitVec 8
  row_exp : ℕ → ℤ
  int_norm : ℕ → Float64Val

/-- Page, `crt_tile`, Assumes, "both factors have no report", for one factor of `n_rows` rows and `K` entries in a row
(the padded length). `N i p` is the integer of row `i` whose remainders are stored (after `conj`, or after a change of
sign by the caller), position by position as in `row_rests`: entry `k` at `k` (real), or its two parts at `2 k` and
`2 k + 1`. Supplier: `to_integers.factor` (`ProductOfIntegers.lean`). -/
structure FactorOk (cx : Bool) (basis : ModPlan) (root : ℕ → ℕ) (K n_rows bits : ℕ) (F : Factor) (N : ℕ → ℕ → ℤ) :
    Prop where
  residues : ∀ i < n_rows, ∀ k < K, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
    (F.byte (basis.chan0 m + c) i k).toInt ≡
      residue_target cx (basis.kind m) (root m) c (N i (k * parts cx)) (N i (k * parts cx + 1))
      [ZMOD basis.modulus m]
  norm : ∀ i < n_rows, ∑ p ∈ Finset.range (K * parts cx), (N i p : ℝ) ^ 2 ≤ (F.int_norm i).val ^ 2
  int_norm : ∀ i < n_rows, (F.int_norm i).IsFin ∧ 0 ≤ (F.int_norm i).val ∧ (F.int_norm i).val ≤ (2 : ℝ) ^ bits
  exps : ∀ i < n_rows, |F.row_exp i| ≤ 480

/-- The plan, for a number `B` of bits. `chan_mod c` is the modulus in row `c` of `channel_table` (lines 201-206).
Supplier: `ModuliPlan.__init__` (tests of lines 135-143), `device_struct` and `channel_table`; `choose_moduli.contract`
below shows the tests of the plan. -/
structure PlanOk (cx : Bool) (basis : ModPlan) (root : ℕ → ℕ) (B : ℕ) (chan_mod : ℕ → ℕ) : Prop where
  L_range : 2 ≤ basis.n_digits ∧ basis.n_digits ≤ 7
  tables : CrtTables cx basis.n_digits basis root
  prod : ∀ l < basis.n_digits, basis.prod_digits l = exactly (digit38 (plan_product basis) l)
  quot : (basis.quot1.IsFin ∧ 0 ≤ basis.quot1.val) ∧ (basis.quot2.IsFin ∧ 0 ≤ basis.quot2.val) ∧
    (basis.quot3.IsFin ∧ 0 ≤ basis.quot3.val)
  size_P : (2 : ℝ) ^ (B + 9) * (1 + (2 : ℝ) ^ (-20 : ℤ)) ≤ plan_product basis
  range : ∀ m < basis.n_mod, 2 ≤ basis.modulus m ∧ basis.modulus m ≤ 256
  split : cx = true → ∀ m < basis.n_mod, basis.kind m = 1 → root m ^ 2 % basis.modulus m = basis.modulus m - 1
  channels : ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m), chan_mod (basis.chan0 m + c) = basis.modulus m

/-! ### The buffer of one tile -/

/-- The entries of a tile that are asked for: rows `i0 .. i1-1`, columns `j0 .. j1-1`, and with `diag = d` only those
with `j - j0 ≤ i - i0 + d`. -/
def Wanted (i0 i1 j0 j1 : ℕ) (diag : Option ℤ) (i j : ℕ) : Prop :=
  i0 ≤ i ∧ i < i1 ∧ j0 ≤ j ∧ j < j1 ∧ ∀ d, diag = some d → (j : ℤ) - j0 ≤ i - i0 + d

/-- The buffer that `modular_tile` returns (lines 416-440), as one array of bytes: channel after channel, in each
channel `n_m * 128` rows of `n_n * 256` bytes. `junk` is what the memory held before (line 427: not set). -/
noncomputable def tile_buffer (chan_mod : ℕ → ℕ) (A B : Factor) (junk : ℕ → ℕ → ℕ → ℕ) (i0 j0 K n_m n_n : ℕ)
    (diag : Option ℤ) : ℤ → BitVec 8 := fun x =>
  let rows := n_m * 128
  let cols := n_n * 256
  let ch := x.toNat / (rows * cols)
  BitVec.ofNat 8 (modular_tile (chan_mod ch) (fun i k => (A.byte ch i k).toInt) (fun j k => (B.byte ch j k).toInt)
    (junk ch) i0 j0 K n_m n_n (diag.getD 0) diag.isSome (x.toNat % (rows * cols) / cols) (x.toNat % cols))

/-- Page, `crt_tile`, Assumes, first point: the buffer is what `modular_tile` returned for the same factors, the same
rows and columns and the same `diag`. Only the wanted entries are spoken of. -/
def BufferOf (cx : Bool) (basis : ModPlan) (buf : ℤ → BitVec 8) (A B : Factor) (junk : ℕ → ℕ → ℕ → ℕ)
    (i0 j0 K n_m n_n : ℕ) (diag : Option ℤ) : Prop :=
  ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m), ∀ I < n_m * 128, ∀ J < n_n * 256,
    (∀ d, diag = some d → (J : ℤ) ≤ I + d) →
    let ch := basis.chan0 m + c
    (buf ((ch * (n_m * 128 * (n_n * 256)) + I * (n_n * 256) + J : ℕ) : ℤ)).toNat =
      modular_tile (basis.modulus m) (fun i k => (A.byte ch i k).toInt) (fun j k => (B.byte ch j k).toInt)
        (junk ch) i0 j0 K n_m n_n (diag.getD 0) diag.isSome I J

private lemma byte_range (b : BitVec 8) : -128 ≤ b.toInt ∧ b.toInt ≤ 127 := by
  have low := BitVec.le_toInt b
  have high := BitVec.toInt_lt (x := b)
  norm_num at low high
  omega

/-- `tile_buffer` is such a buffer: the entries are bytes. -/
theorem tile_buffer.spec {cx : Bool} {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ} {chan_mod : ℕ → ℕ}
    (plan : PlanOk cx basis root B chan_mod) (Fa Fb : Factor) (junk : ℕ → ℕ → ℕ → ℕ) (i0 j0 K n_m n_n : ℕ)
    (diag : Option ℤ) (length : 128 ∣ K ∧ 0 < K) :
    BufferOf cx basis (tile_buffer chan_mod Fa Fb junk i0 j0 K n_m n_n diag) Fa Fb junk i0 j0 K n_m n_n diag := by
  intro m hm c hc I hI J hJ low ch
  have mod : chan_mod ch = basis.modulus m := plan.channels m hm c hc
  have inner : I * (n_n * 256) + J < n_m * 128 * (n_n * 256) := by
    have : (I + 1) * (n_n * 256) ≤ n_m * 128 * (n_n * 256) := Nat.mul_le_mul_right _ hI
    rw [Nat.add_mul, one_mul] at this
    omega
  have e1 : (ch * (n_m * 128 * (n_n * 256)) + I * (n_n * 256) + J) / (n_m * 128 * (n_n * 256)) = ch := by
    rw [add_assoc, Nat.mul_comm ch, Nat.mul_add_div (by omega), Nat.div_eq_of_lt inner, add_zero]
  have e2 : (ch * (n_m * 128 * (n_n * 256)) + I * (n_n * 256) + J) % (n_m * 128 * (n_n * 256))
      = I * (n_n * 256) + J := by
    rw [add_assoc, Nat.mul_comm ch, Nat.mul_add_mod, Nat.mod_eq_of_lt inner]
  have e3 : (I * (n_n * 256) + J) / (n_n * 256) = I := by
    rw [Nat.mul_comm I, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hJ, add_zero]
  have e4 : (ch * (n_m * 128 * (n_n * 256)) + I * (n_n * 256) + J) % (n_n * 256) = J := by
    rw [show ch * (n_m * 128 * (n_n * 256)) + I * (n_n * 256) + J = J + (ch * (n_m * 128) + I) * (n_n * 256) by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hJ]
  have small := (modular_tile.contract (p := basis.modulus m) (plan.range m hm)
    (a := fun i k => (Fa.byte ch i k).toInt) (b := fun j k => (Fb.byte ch j k).toInt) (buf := junk ch) (i0 := i0)
    (j0 := j0) (K := K) (n_m := n_m) (n_n := n_n) (diag := diag.getD 0) (LOWER := diag.isSome) length
    (fun _ _ => byte_range _) (fun _ _ => byte_range _)
    I J hI hJ (fun h => by
      obtain ⟨d, rfl⟩ := Option.isSome_iff_exists.1 h
      exact low d rfl)).1
  unfold tile_buffer
  dsimp only
  rw [Int.toNat_natCast, e1, e2, e3, e4, mod, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le small (plan.range m hm).2)

/-! ## `crt_tile`, lines 443-464 -/

/-- The place of part `c` of entry `(i, j)` in a matrix whose rows are `ld` words apart. -/
def place (cx : Bool) (ld : ℤ) (i j c : ℕ) : ℤ := (i : ℤ) * ld + ((j * parts cx + c : ℕ) : ℤ)

/-- A word of `C`; 0 if the array is not given. -/
noncomputable def word (C : Option (ℤ → Float64Val)) (x : ℤ) : Float64Val := C.elim float64Zero fun f => f x

/-- What lines 459-464 and `rp_crt` hand to the kernel: the pointers of the tile are the pointers of the whole arrays,
moved to the first entry of the tile. -/
def crt_tile.args (cx : Bool) (buf : ℤ → BitVec 8) (rows_pad cols_pad : ℕ) (A B : Factor) (i0 i1 j0 j1 : ℕ)
    (alpha : Float64Val) (C_hi C_lo : Option (ℤ → Float64Val)) (ld_c : ℤ) (has_o_lo has_o_3 : Bool) (ld_o : ℤ)
    (diag : Option ℤ) : CrtArgs :=
  { res := buf
    chan_stride := (rows_pad * cols_pad : ℕ)
    cols_padded := cols_pad
    n_rows := i1 - i0
    n_cols := j1 - j0
    row_exp := fun i => A.row_exp (i0 + i)
    col_exp := fun j => B.row_exp (j0 + j)
    int_norm_a := fun i => A.int_norm (i0 + i)
    int_norm_b := fun j => B.int_norm (j0 + j)
    alpha := alpha
    c_hi := C_hi.map fun f x => f (place cx ld_c i0 j0 0 + x)
    c_lo := C_lo.map fun f x => f (place cx ld_c i0 j0 0 + x)
    ld_c := ld_c
    has_o_lo := has_o_lo
    has_o_3 := has_o_3
    ld_o := ld_o
    lower := diag.isSome
    row_off := diag.getD 0
    col_off := 0 }

/-- `crt_tile`, lines 443-464: the test of line 448 on `alpha`, then `rp_crt`, which starts `crt_entries` with
`n_digits` digits, its threads in blocks of 128. `before` holds the whole output arrays and the fault word; the
result holds them after the call. `C_hi`, `C_lo` are what the kernel reads of `C`: in all calls of
`product_of_integers` it is another storage than the output; where a caller passes the same storage, they are its
content before the call (page of the kernels). The tests of lines 451-457 on shapes are glue (`Assumptions.md`
N27). -/
noncomputable def crt_tile (M : ArithModel) (cx : Bool) (basis : ModPlan) (buf : ℤ → BitVec 8) (rows_pad cols_pad : ℕ)
    (A B : Factor) (i0 i1 j0 j1 : ℕ) (alpha : Float64Val) (C_hi C_lo : Option (ℤ → Float64Val)) (ld_c : ℤ)
    (has_o_lo has_o_3 : Bool) (ld_o : ℤ) (diag : Option ℤ) (before : CrtArrays) : Prog CrtArrays := do
  Prog.require (alpha.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |alpha.val| = (2 : ℝ) ^ e)
  let g := crt_tile.args cx buf rows_pad cols_pad A B i0 i1 j0 j1 alpha C_hi C_lo ld_c has_o_lo has_o_3 ld_o diag
  let off := place cx ld_o i0 j0 0
  let after ← crt_entries M basis.n_digits cx g basis ((g.n_rows * groups cx g.n_cols + 127) / 128)
    ⟨fun x => before.o_hi (off + x), fun x => before.o_lo (off + x), fun x => before.o_3 (off + x), False⟩
  pure ⟨fun x => after.o_hi (x - off), fun x => after.o_lo (x - off), fun x => after.o_3 (x - off),
    before.fault ∨ after.fault⟩

theorem crt_tile.exists_result (M : ArithModel) (cx : Bool) (basis : ModPlan) (buf : ℤ → BitVec 8)
    (rows_pad cols_pad : ℕ) (A B : Factor) (i0 i1 j0 j1 : ℕ) {alpha : Float64Val}
    (test : alpha.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |alpha.val| = (2 : ℝ) ^ e)
    (C_hi C_lo : Option (ℤ → Float64Val)) (ld_c : ℤ) (has_o_lo has_o_3 : Bool) (ld_o : ℤ) (diag : Option ℤ)
    (before : CrtArrays) : ∃ after, after ∈ crt_tile M cx basis buf rows_pad cols_pad A B i0 i1 j0 j1 alpha C_hi C_lo
      ld_c has_o_lo has_o_3 ld_o diag before := by
  unfold crt_tile
  refine Prog.exists_bind (Prog.exists_require test) fun _ _ => ?_
  exact Prog.exists_bind (crt_entries.exists_result ..) fun _ _ => Prog.exists_pure _

/-- Page, `crt_tile`, Concludes, points 1 to 3, for the entry `(i, j)`: for each part `c` there are the numbers `out`
that one run of `crt_finish` made. `out.out_hi` is written to `Oh`, `out.out_lo` to `Ol` if it is given (point 2: the
statement holds for the number that would have been stored). `Z c` is the exact term, `c_hi c`, `c_lo c` the words of
`C`. `EntryOk` is point 1 and the normal form of the pair; then: the high word is finite under the limits of the kernel
(`sure`: the row exponents are not below `bits - 349`), and point 3. -/
def EntryDone (M : ArithModel) (cx : Bool) (has_o_lo has_o_3 : Bool) (ld_o : ℤ) (after : CrtArrays) (i j : ℕ)
    (Z : ℕ → ℝ) (c_hi c_lo : ℕ → Float64Val) (sure : Prop) : Prop :=
  ∀ c < parts cx, ∃ out : CrtOut,
    after.o_hi (place cx ld_o i j c) = out.out_hi ∧
    (has_o_lo = true → after.o_lo (place cx ld_o i j c) = out.out_lo) ∧
    (has_o_3 = true → after.o_3 (place cx ld_o i j c) = out.out_3) ∧
    EntryOk M (Z c) (c_hi c) (c_lo c) out ∧
    (sure → (c_hi c).IsFin → (c_lo c).IsFin → |(c_hi c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) →
      |(c_lo c).val| ≤ (2 : ℝ) ^ (1000 : ℤ) → out.out_hi.IsFin) ∧
    (out.out_hi.IsFin → Z c = 0 → (c_hi c).val = 0 → (c_lo c).val = 0 → out.out_hi.val = 0 ∧ out.out_lo.val = 0)

/-- A real number (part 0), or a complex one (parts 0 and 1), from its parts. -/
def cval (cx : Bool) (f : ℕ → ℝ) : ℂ := ⟨f 0, if cx then f 1 else 0⟩

/-- The triangle inequality in the plane, for bounds that hold part by part. -/
private lemma norm_le_parts {e h z p q : ℂ} {a b g : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (g0 : 0 ≤ g)
    (re : |e.re| ≤ a * |h.re| + b * (g * |z.re| + |p.re| + |q.re|))
    (im : |e.im| ≤ a * |h.im| + b * (g * |z.im| + |p.im| + |q.im|)) :
    ‖e‖ ≤ a * ‖h‖ + b * (g * ‖z‖ + ‖p‖ + ‖q‖) := by
  set abs2 : ℂ → ℂ := fun w => ⟨|w.re|, |w.im|⟩ with habs
  have same : ∀ w, ‖abs2 w‖ = ‖w‖ := fun w => by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    simp only [habs, abs_mul_abs_self]
  set f : ℂ := (a : ℂ) * abs2 h + (b : ℂ) * ((g : ℂ) * abs2 z + abs2 p + abs2 q) with hf
  have fre : f.re = a * |h.re| + b * (g * |z.re| + |p.re| + |q.re|) := by
    simp [hf, habs, Complex.mul_re]
  have fim : f.im = a * |h.im| + b * (g * |z.im| + |p.im| + |q.im|) := by
    simp [hf, habs, Complex.mul_im]
  have le : ‖e‖ ≤ ‖f‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · rw [← abs_mul_abs_self e.re]
      exact mul_self_le_mul_self (abs_nonneg _) (fre ▸ re)
    · rw [← abs_mul_abs_self e.im]
      exact mul_self_le_mul_self (abs_nonneg _) (fim ▸ im)
  refine le.trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg a0, Complex.norm_of_nonneg b0, same]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ b0)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ (same p).le)) (same q).le)
  rw [norm_mul, Complex.norm_of_nonneg g0, same]

/-- Page, `crt_tile`, "for complex entries point 1 holds with moduli as well": `hi`, `lo` are the pair of the entry as
numbers of the plane (`lo` is the stored one if `Ol` is given), if the high words are finite. -/
theorem EntryDone.moduli {M : ArithModel} {cx has_o_lo has_o_3 : Bool} {ld_o : ℤ} {after : CrtArrays} {i j : ℕ}
    {Z : ℕ → ℝ} {c_hi c_lo : ℕ → Float64Val} {sure : Prop}
    (done : EntryDone M cx has_o_lo has_o_3 ld_o after i j Z c_hi c_lo sure)
    (fin : ∀ c < parts cx, (after.o_hi (place cx ld_o i j c)).IsFin) :
    let hi := cval cx fun c => (after.o_hi (place cx ld_o i j c)).val
    let C_hi := cval cx fun c => (c_hi c).val
    let C_lo := cval cx fun c => (c_lo c).val
    ∃ lo : ℂ, (has_o_lo = true → lo = cval cx fun c => (after.o_lo (place cx ld_o i j c)).val) ∧
      (|lo.re| ≤ u * |hi.re| ∧ |lo.im| ≤ u * |hi.im| ∧ ‖lo‖ ≤ u * ‖hi‖) ∧
      (∀ c < parts cx, (c_hi c).IsFin ∧ (c_lo c).IsFin) ∧
      ‖hi + lo - (C_hi + C_lo + cval cx Z)‖ ≤
        6 / 5 * u ^ 2 * ‖hi‖ + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * ‖cval cx Z‖ + ‖C_hi‖ + ‖C_lo‖) := by
  intro hi C_hi C_lo
  have k0 : (0 : ℝ) ≤ 6 / 5 * u ^ 2 := by positivity
  have k1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-151 : ℤ) := by positivity
  have one : ∀ c < parts cx, ∃ l : Float64Val, (has_o_lo = true → after.o_lo (place cx ld_o i j c) = l) ∧
      |l.val| ≤ u * |(after.o_hi (place cx ld_o i j c)).val| ∧ (c_hi c).IsFin ∧ (c_lo c).IsFin ∧
      |(after.o_hi (place cx ld_o i j c)).val + l.val - ((c_hi c).val + (c_lo c).val + Z c)| ≤
        6 / 5 * u ^ 2 * |(after.o_hi (place cx ld_o i j c)).val| +
        (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * |Z c| + |(c_hi c).val| + |(c_lo c).val|) := by
    intro c hc
    obtain ⟨out, eh, el, -, ok, -, -⟩ := done c hc
    have f := fin c hc
    rw [eh] at f ⊢
    obtain ⟨f1, f2, -, -, err, low, -⟩ := ok f
    exact ⟨out.out_lo, el, low, f1, f2, err⟩
  have P0 : 0 < parts cx := by cases cx <;> simp [parts]
  obtain ⟨l0, el0, low0, a0, b0, err0⟩ := one 0 P0
  have whole : ∀ lo hi : ℂ, |lo.re| ≤ u * |hi.re| → |lo.im| ≤ u * |hi.im| → ‖lo‖ ≤ u * ‖hi‖ := by
    intro lo hi re im
    have h := norm_le_parts (e := lo) (h := hi) (z := 0) (p := 0) (q := 0) (a := u) (b := 0) (g := 0)
      (by unfold u; positivity) le_rfl le_rfl (by simpa using re) (by simpa using im)
    simpa using h
  cases cx with
  | false =>
    have fins : ∀ c < parts false, (c_hi c).IsFin ∧ (c_lo c).IsFin := fun c hc => by
      obtain rfl : c = 0 := by simpa [parts] using hc
      exact ⟨a0, b0⟩
    have re : |(⟨l0.val, 0⟩ : ℂ).re| ≤ u * |hi.re| := low0
    have im : |(⟨l0.val, 0⟩ : ℂ).im| ≤ u * |hi.im| := by simp [hi, cval]
    refine ⟨⟨l0.val, 0⟩, fun h => ?_, ⟨re, im, whole _ _ re im⟩, fins, ?_⟩
    · simp [cval, el0 h]
    refine norm_le_parts k0 k1 (by norm_num) ?_ ?_
    · simpa [hi, C_hi, C_lo, cval] using err0
    · simp [hi, C_hi, C_lo, cval]
  | true =>
    obtain ⟨l1, el1, low1, a1, b1, err1⟩ := one 1 (by simp [parts])
    have fins : ∀ c < parts true, (c_hi c).IsFin ∧ (c_lo c).IsFin := fun c hc => by
      have : c = 0 ∨ c = 1 := by simp [parts] at hc; omega
      rcases this with rfl | rfl
      · exact ⟨a0, b0⟩
      · exact ⟨a1, b1⟩
    have re : |(⟨l0.val, l1.val⟩ : ℂ).re| ≤ u * |hi.re| := low0
    have im : |(⟨l0.val, l1.val⟩ : ℂ).im| ≤ u * |hi.im| := by simpa [hi, cval] using low1
    refine ⟨⟨l0.val, l1.val⟩, fun h => ?_, ⟨re, im, whole _ _ re im⟩, fins, ?_⟩
    · simp [cval, el0 h, el1 h]
    refine norm_le_parts k0 k1 (by norm_num) ?_ ?_
    · simpa [hi, C_hi, C_lo, cval] using err0
    · simpa [hi, C_hi, C_lo, cval] using err1

/-- The exact term of part `c` of the entry `(i, j)`: `α N 2^(-s_i - t_j)`, `N = Σ_k N_ik N'_jk`. -/
noncomputable def term (cx : Bool) (K : ℕ) (alpha : Float64Val) (A B : Factor) (Na Nb : ℕ → ℕ → ℤ) (i j c : ℕ) : ℝ :=
  alpha.val * (2 : ℝ) ^ (-A.row_exp i - B.row_exp j) * (product_part cx K (Na i) (Nb j) c : ℝ)

/-- Page, `crt_tile`, Concludes, points 1 to 3 (moduli: `EntryDone.moduli`). Assumes: the plan; the two factors have no
report; `bits_a + bits_b ≤ B` (test, line 420); the buffer is that of `modular_tile`; the tile lies in the factors and
in the padded buffer; `n_cols` parts fit in a row of the output. The test of line 448 is part of the definition, and
the no report of this call is used only for the entries.
Concludes: every place that is not a wanted entry keeps its content; without report, every wanted entry is done. -/
theorem crt_tile.contract (M : ArithModel) {cx : Bool} {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ} {chan_mod : ℕ → ℕ}
    (plan : PlanOk cx basis root B chan_mod) {K n_a n_b bits_a bits_b : ℕ} {Fa Fb : Factor} {Na Nb : ℕ → ℕ → ℤ}
    (fa : FactorOk cx basis root K n_a bits_a Fa Na) (fb : FactorOk cx basis root K n_b bits_b Fb Nb)
    (bits : bits_a + bits_b ≤ B) (length : 128 ∣ K ∧ 0 < K)
    {i0 i1 j0 j1 n_m n_n : ℕ} {diag : Option ℤ} (rows : i1 ≤ n_a) (cols : j1 ≤ n_b)
    (pad_m : i1 - i0 ≤ n_m * 128) (pad_n : j1 - j0 ≤ n_n * 256)
    {buf : ℤ → BitVec 8} {junk : ℕ → ℕ → ℕ → ℕ} (buffer : BufferOf cx basis buf Fa Fb junk i0 j0 K n_m n_n diag)
    {alpha : Float64Val} {C_hi C_lo : Option (ℤ → Float64Val)} {ld_c : ℤ} {has_o_lo has_o_3 : Bool} {ld_o : ℤ}
    (layout : (((j1 - j0) * parts cx : ℕ) : ℤ) ≤ ld_o) {before after : CrtArrays}
    (run : after ∈ crt_tile M cx basis buf (n_m * 128) (n_n * 256) Fa Fb i0 i1 j0 j1 alpha C_hi C_lo ld_c has_o_lo
      has_o_3 ld_o diag before) :
    (∀ x, (∀ i j, Wanted i0 i1 j0 j1 diag i j → ∀ c < parts cx, x ≠ place cx ld_o i j c) →
      after.o_hi x = before.o_hi x ∧ after.o_lo x = before.o_lo x ∧ after.o_3 x = before.o_3 x) ∧
    (has_o_lo = false → after.o_lo = before.o_lo) ∧ (has_o_3 = false → after.o_3 = before.o_3) ∧
    (¬after.fault → ¬before.fault ∧ ∀ i j, Wanted i0 i1 j0 j1 diag i j →
      EntryDone M cx has_o_lo has_o_3 ld_o after i j (term cx K alpha Fa Fb Na Nb i j)
        (fun c => word C_hi (place cx ld_c i j c)) (fun c => word C_lo (place cx ld_c i j c))
        ((bits_a : ℤ) - 349 ≤ Fa.row_exp i ∧ (bits_b : ℤ) - 349 ≤ Fb.row_exp j)) := by
  unfold crt_tile at run
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at run
  obtain ⟨-, test, tile, kernel, rfl⟩ := run
  set g := crt_tile.args cx buf (n_m * 128) (n_n * 256) Fa Fb i0 i1 j0 j1 alpha C_hi C_lo ld_c has_o_lo has_o_3 ld_o
    diag with hg
  set off := place cx ld_o i0 j0 0 with hoff
  -- places of the tile and places of the whole matrix
  have move : ∀ (ld : ℤ) (i j c : ℕ), i0 ≤ i → j0 ≤ j →
      place cx ld i j c = place cx ld i0 j0 0 + (((i - i0 : ℕ) : ℤ) * ld + (((j - j0) * parts cx + c : ℕ) : ℤ)) := by
    intro ld i j c hi_ hj
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi_
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
    unfold place
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    push_cast
    ring
  have req : ∀ i j, g.requested i j → Wanted i0 i1 j0 j1 diag (i0 + i) (j0 + j) := by
    intro i j ⟨hi_, hj, low⟩
    change i < i1 - i0 at hi_
    change j < j1 - j0 at hj
    refine ⟨by omega, by omega, by omega, by omega, fun d hd => ?_⟩
    have h := low (by change diag.isSome = true; rw [hd]; rfl)
    change (j : ℤ) + 0 ≤ (i : ℤ) + diag.getD 0 at h
    rw [hd] at h
    change (j : ℤ) + 0 ≤ (i : ℤ) + d at h
    push_cast; omega
  have want : ∀ i j, Wanted i0 i1 j0 j1 diag i j → g.requested (i - i0) (j - j0) := by
    intro i j ⟨h1, h2, h3, h4, h5⟩
    refine ⟨show i - i0 < i1 - i0 by omega, show j - j0 < j1 - j0 by omega, fun low => ?_⟩
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (show diag.isSome = true from low)
    have h := h5 d hd
    change ((j - j0 : ℕ) : ℤ) + 0 ≤ ((i - i0 : ℕ) : ℤ) + diag.getD 0
    rw [hd, Option.getD_some]
    omega
  have inner : ∀ i j, g.requested i j → i0 + i < n_a ∧ j0 + j < n_b := by
    intro i j h
    have w := req i j h
    exact ⟨lt_of_lt_of_le w.2.1 rows, lt_of_lt_of_le w.2.2.2.1 cols⟩
  have call : CrtCall cx basis.n_digits g basis root B bits_a bits_b
      (fun c i j => product_part cx K (Na (i0 + i)) (Nb (j0 + j)) c)
      ((g.n_rows * groups cx g.n_cols + 127) / 128) := by
    refine
      { L_range := plan.L_range, tables := plan.tables, prod := plan.prod, quot := plan.quot, size_P := plan.size_P
        bytes := ?_
        norm_a := fun i j h => fa.int_norm _ (inner i j h).1
        norm_b := fun i j h => fb.int_norm _ (inner i j h).2
        bits_sum := bits
        G_bound := fun i j h c _ => abs_product_part_le (fa.int_norm _ (inner i j h).1).2.1
          (fb.int_norm _ (inner i j h).2).2.1 (fa.norm _ (inner i j h).1) (fb.norm _ (inner i j h).2) c
        exps := fun i j h => ⟨fa.exps _ (inner i j h).1, fb.exps _ (inner i j h).2⟩
        alpha := test
        threads := by omega
        layout := layout }
    intro i j h m hm
    have ha := (inner i j h).1
    have hb := (inner i j h).2
    obtain ⟨hi_, hj, low⟩ := h
    change i < i1 - i0 at hi_
    change j < j1 - j0 at hj
    have hI : i < n_m * 128 := by omega
    have hJ : j < n_n * 256 := by omega
    have dlow : ∀ d, diag = some d → (j : ℤ) ≤ i + d := by
      intro d hd
      have h := low (by change diag.isSome = true; rw [hd]; rfl)
      change (j : ℤ) + 0 ≤ (i : ℤ) + diag.getD 0 at h
      rw [hd, Option.getD_some] at h
      omega
    -- one byte: it is below the modulus and congruent to the sum of the products of the stored remainders
    have byte : ∀ c < n_channels cx (basis.kind m),
        entry_byte g.res (i * g.cols_padded + j) g.chan_stride basis m c 0 < basis.modulus m ∧
        (entry_byte g.res (i * g.cols_padded + j) g.chan_stride basis m c 0 : ℤ) ≡
          ∑ k ∈ Finset.range K,
            residue_target cx (basis.kind m) (root m) c (Na (i0 + i) (k * parts cx)) (Na (i0 + i) (k * parts cx + 1)) *
            residue_target cx (basis.kind m) (root m) c (Nb (j0 + j) (k * parts cx)) (Nb (j0 + j) (k * parts cx + 1))
          [ZMOD basis.modulus m] := by
      intro c hc
      have eb : entry_byte g.res (i * g.cols_padded + j) g.chan_stride basis m c 0 =
          modular_tile (basis.modulus m) (fun i k => (Fa.byte (basis.chan0 m + c) i k).toInt)
            (fun j k => (Fb.byte (basis.chan0 m + c) j k).toInt) (junk (basis.chan0 m + c)) i0 j0 K n_m n_n
            (diag.getD 0) diag.isSome i j := by
        have h := buffer m hm c hc i hI j hJ dlow
        dsimp only at h
        rw [← h]
        have at0 : (i : ℤ) * ((n_n * 256 : ℕ) : ℤ) + j +
            ((basis.chan0 m + c : ℕ) : ℤ) * ((n_m * 128 * (n_n * 256) : ℕ) : ℤ) + ((0 : ℕ) : ℤ) =
            (((basis.chan0 m + c) * (n_m * 128 * (n_n * 256)) + i * (n_n * 256) + j : ℕ) : ℤ) := by
          push_cast; ring
        exact congrArg (fun x => (buf x).toNat) at0
      have spec := modular_tile.contract (p := basis.modulus m) (plan.range m hm)
        (a := fun i k => (Fa.byte (basis.chan0 m + c) i k).toInt)
        (b := fun j k => (Fb.byte (basis.chan0 m + c) j k).toInt) (buf := junk (basis.chan0 m + c)) (i0 := i0)
        (j0 := j0) (K := K) (n_m := n_m) (n_n := n_n) (diag := diag.getD 0) (LOWER := diag.isSome) length
        (fun _ _ => byte_range _) (fun _ _ => byte_range _)
        i j hI hJ (fun h => by
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h
          rw [hd]
          exact dlow d hd)
      dsimp only at spec
      rw [eb]
      refine ⟨spec.1, spec.2.trans ?_⟩
      refine Int.ModEq.sum fun k hk => ?_
      have hk := Finset.mem_range.1 hk
      exact (fa.residues _ ha k hk m hm c hc).mul (fb.residues _ hb k hk m hm c hc)
    have kinds := plan.tables.kinds m hm
    refine ⟨fun c hc => (byte c hc).1, fun hcx => ?_, fun hcx k1 => ?_, fun hcx k2 => ?_⟩
    · have h := (byte 0 (by simp [n_channels, hcx])).2
      subst hcx
      refine h.trans (int_modEq_of_eq ?_)
      simp [residue_target, product_part, parts]
    · have h0 := (byte 0 (by simp [n_channels, hcx, k1])).2
      have h1 := (byte 1 (by simp [n_channels, hcx, k1])).2
      have P0 := (plan.range m hm).1
      have sq : (root m : ℤ) ^ 2 ≡ -1 [ZMOD basis.modulus m] := by
        have h := plan.split hcx m hm k1
        have h' : ((root m : ℤ) ^ 2) % (basis.modulus m : ℤ) = (basis.modulus m : ℤ) - 1 := by
          have := congrArg (fun n : ℕ => (n : ℤ)) h
          push_cast [Nat.cast_sub (show 1 ≤ basis.modulus m by omega)] at this
          exact this
        unfold Int.ModEq
        rw [h', show (-1 : ℤ) = ((basis.modulus m : ℤ) - 1) + (basis.modulus m : ℤ) * (-1) by ring,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      subst hcx
      obtain ⟨j', hj'⟩ : ∃ j' : ℤ, (root m : ℤ) = j' := ⟨_, rfl⟩
      have cross : ∀ (s : ℤ), s ^ 2 = 1 →
          ∑ k ∈ Finset.range K, (Na (i0 + i) (k * 2) + s * (root m : ℤ) * Na (i0 + i) (k * 2 + 1)) *
            (Nb (j0 + j) (k * 2) + s * (root m : ℤ) * Nb (j0 + j) (k * 2 + 1)) ≡
          product_part true K (Na (i0 + i)) (Nb (j0 + j)) 0 +
            s * (root m : ℤ) * product_part true K (Na (i0 + i)) (Nb (j0 + j)) 1 [ZMOD basis.modulus m] := by
        intro s s2
        simp only [product_part, if_true, one_ne_zero, if_false, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Int.ModEq.sum fun k _ => ?_
        rw [Nat.mul_comm 2 k]
        set a := Na (i0 + i) (k * 2)
        set b := Na (i0 + i) (k * 2 + 1)
        set c := Nb (j0 + j) (k * 2)
        set d := Nb (j0 + j) (k * 2 + 1)
        have e : (a + s * (root m : ℤ) * b) * (c + s * (root m : ℤ) * d) =
            a * c + s ^ 2 * (root m : ℤ) ^ 2 * (b * d) + s * (root m : ℤ) * (a * d + b * c) := by ring
        rw [e, s2, one_mul]
        refine Int.ModEq.add_right _ ?_
        rw [sub_eq_add_neg, ← neg_one_mul (b * d)]
        exact Int.ModEq.add_left _ (sq.mul_right _)
      constructor
      · refine h0.trans ((int_modEq_of_eq ?_).trans ((cross 1 (by norm_num)).trans (int_modEq_of_eq (by ring))))
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [residue_target, k1, parts]
      · refine h1.trans ((int_modEq_of_eq ?_).trans ((cross (-1) (by norm_num)).trans (int_modEq_of_eq (by ring))))
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [residue_target, k1, parts]
        ring
    · have h0 := (byte 0 (by simp [n_channels, hcx, k2])).2
      have h1 := (byte 1 (by simp [n_channels, hcx, k2])).2
      have h2 := (byte 2 (by simp [n_channels, hcx, k2])).2
      subst hcx
      constructor
      · refine Int.ModEq.symm ((h0.sub h1).trans (int_modEq_of_eq ?_))
        rw [← Finset.sum_sub_distrib]
        simp only [product_part, if_true]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [residue_target, k2, parts, Nat.mul_comm 2 k]
      · refine Int.ModEq.symm (((h2.sub h0).sub h1).trans (int_modEq_of_eq ?_))
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        simp only [product_part, if_true, one_ne_zero, if_false]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [residue_target, k2, parts, Nat.mul_comm 2 k]
        ring
  obtain ⟨done, keep, keep_lo, keep_3⟩ := crt_entries.contract M call kernel
  refine ⟨fun x other => ?_, fun h => ?_, fun h => ?_, fun quiet => ?_⟩
  · have k := keep (x - off) (fun i j h c hc e => by
      refine other (i0 + i) (j0 + j) (req i j h) c hc ?_
      rw [move ld_o _ _ c (by omega) (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      change x = off + ((i : ℤ) * ld_o + ((j * parts cx + c : ℕ) : ℤ))
      change x - off = (i : ℤ) * ld_o + ((j * parts cx + c : ℕ) : ℤ) at e
      omega)
    simp only [add_sub_cancel] at k
    exact k
  · have k := keep_lo h
    funext x
    change tile.o_lo (x - off) = before.o_lo x
    rw [k]
    change before.o_lo (off + (x - off)) = before.o_lo x
    rw [add_sub_cancel]
  · have k := keep_3 h
    funext x
    change tile.o_3 (x - off) = before.o_3 x
    rw [k]
    change before.o_3 (off + (x - off)) = before.o_3 x
    rw [add_sub_cancel]
  · have q1 : ¬before.fault := fun h => quiet (Or.inl h)
    have q2 : ¬tile.fault := fun h => quiet (Or.inr h)
    refine ⟨q1, fun i j w c hc => ?_⟩
    have hi_ := w.1
    have hj := w.2.2.1
    have ei : i0 + (i - i0) = i := by omega
    have ej : j0 + (j - j0) = j := by omega
    obtain ⟨out, eh, el, e3, sound⟩ := done (i - i0) (j - j0) (want i j w) c hc
    have at_out : place cx ld_o i j c - off = ((i - i0 : ℕ) : ℤ) * g.ld_o + (((j - j0) * parts cx + c : ℕ) : ℤ) := by
      rw [move ld_o i j c hi_ hj]
      change off + (((i - i0 : ℕ) : ℤ) * ld_o + (((j - j0) * parts cx + c : ℕ) : ℤ)) - off
        = ((i - i0 : ℕ) : ℤ) * ld_o + (((j - j0) * parts cx + c : ℕ) : ℤ)
      omega
    have at_c : ∀ C : Option (ℤ → Float64Val),
        (C.map fun f x => f (place cx ld_c i0 j0 0 + x)).elim float64Zero
          (fun h => h (((i - i0 : ℕ) : ℤ) * ld_c + (((j - j0) * parts cx + c : ℕ) : ℤ))) =
        word C (place cx ld_c i j c) := by
      intro C
      cases C with
      | none => rfl
      | some f =>
        change f (place cx ld_c i0 j0 0 + _) = f _
        rw [move ld_c i j c hi_ hj]
    obtain ⟨ok, finite⟩ := sound q2
    have ch : g.c_hi.elim float64Zero (fun h => h (((i - i0 : ℕ) : ℤ) * g.ld_c + (((j - j0) * parts cx + c : ℕ) : ℤ)))
        = word C_hi (place cx ld_c i j c) := at_c C_hi
    have cl : g.c_lo.elim float64Zero (fun h => h (((i - i0 : ℕ) : ℤ) * g.ld_c + (((j - j0) * parts cx + c : ℕ) : ℤ)))
        = word C_lo (place cx ld_c i j c) := at_c C_lo
    have ez : g.alpha.val * (2 : ℝ) ^ (-g.row_exp (i - i0) - g.col_exp (j - j0)) *
        (product_part cx K (Na (i0 + (i - i0))) (Nb (j0 + (j - j0))) c : ℝ) = term cx K alpha Fa Fb Na Nb i j c := by
      change alpha.val * (2 : ℝ) ^ (-Fa.row_exp (i0 + (i - i0)) - Fb.row_exp (j0 + (j - j0))) * _ = _
      rw [ei, ej]
      rfl
    rw [ch, cl, ez] at ok
    rw [ch, cl] at finite
    refine ⟨out, ?_, fun h => ?_, fun h => ?_, ok, fun sure f1 f2 s1 s2 => ?_, fun fin z zh zl => ?_⟩
    · change tile.o_hi (place cx ld_o i j c - off) = _
      rw [at_out]; exact eh
    · change tile.o_lo (place cx ld_o i j c - off) = _
      rw [at_out]; exact el h
    · change tile.o_3 (place cx ld_o i j c - off) = _
      rw [at_out]; exact e3 h
    · refine finite ?_ ?_ f1 f2 s1 s2
      · change (bits_a : ℤ) - 349 ≤ Fa.row_exp (i0 + (i - i0))
        rw [ei]; exact sure.1
      · change (bits_b : ℤ) - 349 ≤ Fb.row_exp (j0 + (j - j0))
        rw [ej]; exact sure.2
    · obtain ⟨-, -, -, -, err, low, -⟩ := ok fin
      rw [z, zh, zl] at err
      simp only [add_zero, sub_zero, abs_zero, mul_zero] at err
      have h0 := abs_nonneg out.out_hi.val
      have t := abs_sub_abs_le_abs_sub out.out_hi.val (-out.out_lo.val)
      rw [abs_neg, sub_neg_eq_add] at t
      have k : u + 6 / 5 * u ^ 2 ≤ 1 / 2 := by unfold u; norm_num
      have k' := mul_le_mul_of_nonneg_right k h0
      have hz : |out.out_hi.val| = 0 := by
        refine le_antisymm ?_ h0
        nlinarith [t, err, low, k']
      refine ⟨abs_eq_zero.1 hz, abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _))⟩
      rw [hz, mul_zero] at low
      exact low

/-! ## `product_of_integers`, lines 467-496 -/

/-- One super tile of the loop of lines 481-495. -/
structure Tile where
  top : ℕ
  bottom : ℕ
  left : ℕ
  right : ℕ
  diag : Option ℤ

/-- Lines 478-480: a super tile has 4096 rows and 8192 columns, half as many columns for complex matrices. -/
def product_of_integers.width (cx : Bool) : ℕ := if cx then 4096 else 8192

/-- Line 483. -/
def product_of_integers.col_end (n_b bottom : ℕ) (lower : Bool) : ℕ := if lower then min n_b bottom else n_b

/-- Lines 482-486: the tile with the number `a` of rows and `b` of columns. -/
def product_of_integers.tile (cx : Bool) (n_a n_b : ℕ) (lower : Bool) (a b : ℕ) : Tile :=
  let top := a * 4096
  let bottom := min n_a (top + 4096)
  let left := b * product_of_integers.width cx
  let right := min (product_of_integers.col_end n_b bottom lower) (left + product_of_integers.width cx)
  ⟨top, bottom, left, right, if lower = true ∧ top < right - 1 then some ((top : ℤ) - left) else none⟩

/-- Lines 481-484: all tiles, in the order of the two loops. -/
def product_of_integers.tiles (cx : Bool) (n_a n_b : ℕ) (lower : Bool) : List Tile :=
  (List.range ((n_a + 4095) / 4096)).flatMap fun a =>
    (List.range ((product_of_integers.col_end n_b (min n_a (a * 4096 + 4096)) lower + product_of_integers.width cx - 1)
      / product_of_integers.width cx)).map fun b => product_of_integers.tile cx n_a n_b lower a b

/-- The wanted entries of a tile. -/
def Tile.wants (t : Tile) (i j : ℕ) : Prop := Wanted t.top t.bottom t.left t.right t.diag i j

private lemma mem_tiles {cx : Bool} {n_a n_b : ℕ} {lower : Bool} {t : Tile} :
    t ∈ product_of_integers.tiles cx n_a n_b lower ↔ ∃ a < (n_a + 4095) / 4096,
      ∃ b < (product_of_integers.col_end n_b (min n_a (a * 4096 + 4096)) lower + product_of_integers.width cx - 1)
        / product_of_integers.width cx, product_of_integers.tile cx n_a n_b lower a b = t := by
  simp [product_of_integers.tiles, List.mem_flatMap, List.mem_map, List.mem_range]

/-- The tile of an entry is that of the numbers `i / 4096` and `j / width`. -/
private lemma tile_of_wanted {cx : Bool} {n_a n_b : ℕ} {lower : Bool} {a b i j : ℕ}
    (h : (product_of_integers.tile cx n_a n_b lower a b).wants i j) :
    a = i / 4096 ∧ b = j / product_of_integers.width cx := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  simp only [product_of_integers.tile] at h1 h2 h3 h4
  have w : product_of_integers.width cx = 4096 ∨ product_of_integers.width cx = 8192 := by
    cases cx <;> simp [product_of_integers.width]
  rcases w with w | w <;> rw [w] at h3 h4 ⊢ <;> omega

/-- Every entry belongs to exactly one tile, for all sizes: no tile is listed twice; every tile lies in the matrix; an
entry `(i, j)` is wanted by some tile exactly if it lies in the matrix and, with `lower`, `j ≤ i`; and it is wanted by
one tile only. -/
theorem product_of_integers.once (cx : Bool) (n_a n_b : ℕ) (lower : Bool) :
    (product_of_integers.tiles cx n_a n_b lower).Nodup ∧
    (∀ t ∈ product_of_integers.tiles cx n_a n_b lower,
      t.top < t.bottom ∧ t.bottom ≤ n_a ∧ t.left < t.right ∧ t.right ≤ n_b) ∧
    (∀ i j, (∃ t ∈ product_of_integers.tiles cx n_a n_b lower, t.wants i j) ↔
      i < n_a ∧ j < n_b ∧ (lower = true → j ≤ i)) ∧
    (∀ t ∈ product_of_integers.tiles cx n_a n_b lower, ∀ t' ∈ product_of_integers.tiles cx n_a n_b lower,
      ∀ i j, t.wants i j → t'.wants i j → t = t') := by
  have w : product_of_integers.width cx = 4096 ∨ product_of_integers.width cx = 8192 := by
    cases cx <;> simp [product_of_integers.width]
  have W0 : 0 < product_of_integers.width cx := by omega
  refine ⟨?_, fun t ht => ?_, fun i j => ⟨?_, ?_⟩, fun t ht t' ht' i j h h' => ?_⟩
  · unfold product_of_integers.tiles
    refine List.nodup_flatMap.2 ⟨fun a _ => ?_, ?_⟩
    · refine List.Nodup.map (fun b b' h => ?_) List.nodup_range
      have := congrArg Tile.left h
      exact Nat.eq_of_mul_eq_mul_right W0 this
    · refine List.Pairwise.imp (fun {a a'} ne => ?_) List.nodup_range
      intro t ht ht'
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
      obtain ⟨b', -, h⟩ := List.mem_map.1 ht'
      have := congrArg Tile.top h
      simp only [product_of_integers.tile] at this
      omega
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_tiles.1 ht
    simp only [product_of_integers.tile, product_of_integers.col_end] at hb ⊢
    rcases w with w | w <;> rw [w] at hb ⊢ <;> cases lower <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hb ⊢ <;> omega
  · rintro ⟨t, ht, h⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_tiles.1 ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [product_of_integers.tile, product_of_integers.col_end] at h1 h2 h3 h4 h5
    refine ⟨by omega, by cases lower <;> simp at h4 <;> omega, fun hl => ?_⟩
    subst hl
    simp only [if_true, true_and] at h4 h5
    split_ifs at h5 with c
    · have := h5 _ rfl
      omega
    · omega
  · rintro ⟨hi_, hj, low⟩
    have hj' : j < product_of_integers.col_end n_b (min n_a (i / 4096 * 4096 + 4096)) lower := by
      unfold product_of_integers.col_end
      cases lower
      · exact hj
      · have := low rfl
        simp only [if_true]; omega
    refine ⟨product_of_integers.tile cx n_a n_b lower (i / 4096) (j / product_of_integers.width cx),
      mem_tiles.2 ⟨i / 4096, by omega, j / product_of_integers.width cx, ?_, rfl⟩, ?_⟩
    · rcases w with w | w <;> rw [w] <;> omega
    · have left : j / product_of_integers.width cx * product_of_integers.width cx ≤ j := Nat.div_mul_le_self _ _
      have right : j < j / product_of_integers.width cx * product_of_integers.width cx
          + product_of_integers.width cx := Nat.lt_div_mul_add W0
      refine ⟨show i / 4096 * 4096 ≤ i by omega, show i < min n_a (i / 4096 * 4096 + 4096) by omega, left,
        lt_min hj' right, fun d hd => ?_⟩
      simp only [product_of_integers.tile] at hd ⊢
      split_ifs at hd with c
      have := low c.1
      injection hd with hd
      omega
  · obtain ⟨a, -, b, -, rfl⟩ := mem_tiles.1 ht
    obtain ⟨a', -, b', -, rfl⟩ := mem_tiles.1 ht'
    obtain ⟨e1, e2⟩ := tile_of_wanted h
    obtain ⟨e3, e4⟩ := tile_of_wanted h'
    rw [e1, e2, e3, e4]

/-- `product_of_integers`, lines 467-496: for every tile `modular_tile` (a new buffer each time) and `crt_tile`. `K` is
`inner_padded`. `before` holds the output: the arrays given, or the new ones of lines 473-476 (zeros with `lower`, not
set otherwise), and the fault word. `junk` is what the buffers held. -/
noncomputable def product_of_integers (M : ArithModel) (cx : Bool) (basis : ModPlan) (chan_mod : ℕ → ℕ) (K : ℕ)
    (A B : Factor) (n_a n_b : ℕ) (alpha : Float64Val) (C_hi C_lo : Option (ℤ → Float64Val)) (ld_c : ℤ)
    (has_o_lo has_o_3 : Bool) (ld_o : ℤ) (lower : Bool) (junk : Tile → ℕ → ℕ → ℕ → ℕ) (before : CrtArrays) :
    Prog CrtArrays :=
  (product_of_integers.tiles cx n_a n_b lower).foldlM (fun state t =>
    let n_m := (t.bottom - t.top + 127) / 128
    let n_n := (t.right - t.left + 255) / 256
    crt_tile M cx basis (tile_buffer chan_mod A B (junk t) t.top t.left K n_m n_n t.diag) (n_m * 128) (n_n * 256)
      A B t.top t.bottom t.left t.right alpha C_hi C_lo ld_c has_o_lo has_o_3 ld_o t.diag state) before

theorem product_of_integers.exists_result (M : ArithModel) (cx : Bool) (basis : ModPlan) (chan_mod : ℕ → ℕ) (K : ℕ)
    (A B : Factor) (n_a n_b : ℕ) {alpha : Float64Val}
    (test : alpha.IsFin ∧ ∃ e : ℤ, -21 ≤ e ∧ e ≤ 19 ∧ |alpha.val| = (2 : ℝ) ^ e)
    (C_hi C_lo : Option (ℤ → Float64Val)) (ld_c : ℤ) (has_o_lo has_o_3 : Bool) (ld_o : ℤ) (lower : Bool)
    (junk : Tile → ℕ → ℕ → ℕ → ℕ) (before : CrtArrays) :
    ∃ after, after ∈ product_of_integers M cx basis chan_mod K A B n_a n_b alpha C_hi C_lo ld_c has_o_lo has_o_3 ld_o
      lower junk before := by
  unfold product_of_integers
  generalize product_of_integers.tiles cx n_a n_b lower = l
  induction l generalizing before with
  | nil => exact Prog.exists_pure _
  | cons t l ih =>
    rw [List.foldlM_cons]
    exact Prog.exists_bind (crt_tile.exists_result _ _ _ _ _ _ _ _ _ _ _ _ test ..) fun s _ => ih s

/-- Places of different entries are different, if a row of the matrix fits between two rows. -/
private lemma place_inj {cx : Bool} {ld : ℤ} {n_b i j c i' j' c' : ℕ} (layout : ((n_b * parts cx : ℕ) : ℤ) ≤ ld)
    (hj : j < n_b) (hc : c < parts cx) (hj' : j' < n_b) (hc' : c' < parts cx)
    (e : place cx ld i j c = place cx ld i' j' c') : i = i' ∧ j = j' ∧ c = c' := by
  have inside : ∀ j c, j < n_b → c < parts cx → ((j * parts cx + c : ℕ) : ℤ) < ld := by
    intro j c hj hc
    refine lt_of_lt_of_le ?_ layout
    have : (j + 1) * parts cx ≤ n_b * parts cx := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at this
    exact_mod_cast (show j * parts cx + c < n_b * parts cx by omega)
  have r := inside j c hj hc
  have r' := inside j' c' hj' hc'
  have ld0 : 0 < ld := lt_of_le_of_lt (Int.natCast_nonneg _) r
  have split : ∀ (i : ℕ) (x : ℕ), (x : ℤ) < ld → ((i : ℤ) * ld + x) / ld = i ∧ ((i : ℤ) * ld + x) % ld = x := by
    intro i x hx
    refine ⟨?_, ?_⟩
    · rw [add_comm, Int.add_mul_ediv_right _ _ ld0.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hx, zero_add]
    · rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hx]
  have q : (i : ℤ) = i' := by
    rw [← (split i _ r).1, ← (split i' _ r').1]
    exact congrArg (· / ld) e
  have m : ((j * parts cx + c : ℕ) : ℤ) = ((j' * parts cx + c' : ℕ) : ℤ) := by
    rw [← (split i _ r).2, ← (split i' _ r').2]
    exact congrArg (· % ld) e
  have m' : j * parts cx + c = j' * parts cx + c' := by exact_mod_cast m
  refine ⟨by exact_mod_cast q, ?_⟩
  cases cx <;> simp only [parts, Bool.false_eq_true, if_false, if_true] at m' hc hc' <;> omega

/-- The numbers on the grid that stand for the entries of a factor (page, `product_of_integers`):
`ã_ik = N_ik 2^(-s_i - p_k)`, `p` the inner exponents. -/
noncomputable def grid (cx : Bool) (N : ℕ → ℕ → ℤ) (s : ℕ → ℤ) (p : ℕ → ℤ) (i k : ℕ) : ℂ :=
  cval cx (fun c => (N i (k * parts cx + c) : ℝ)) * (((2 : ℝ) ^ (-s i - p k) : ℝ) : ℂ)

/-- Page, `product_of_integers`, Why: the powers `2^(±p_k)` cancel in each term, so `α N 2^(-s_i - t_j)` is
`α Σ_k ã_ik b̃_jk`, when the second factor has the inner exponents of the first with the opposite sign. -/
theorem product_of_integers.grid_sum (cx : Bool) (K : ℕ) (alpha : Float64Val) (A B : Factor) (Na Nb : ℕ → ℕ → ℤ)
    (p : ℕ → ℤ) (i j : ℕ) :
    cval cx (term cx K alpha A B Na Nb i j) = (alpha.val : ℂ) *
      ∑ k ∈ Finset.range K, grid cx Na A.row_exp p i k * grid cx Nb B.row_exp (fun k => -p k) j k := by
  have two : (2 : ℝ) ≠ 0 := by norm_num
  have split : cval cx (term cx K alpha A B Na Nb i j) = (alpha.val : ℂ) *
      ((((2 : ℝ) ^ (-A.row_exp i - B.row_exp j) : ℝ) : ℂ) *
        cval cx fun c => (product_part cx K (Na i) (Nb j) c : ℝ)) := by
    cases cx <;> apply Complex.ext <;>
      simp only [cval, term, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Bool.false_eq_true, if_false, if_true] <;> ring
  have sum : (cval cx fun c => (product_part cx K (Na i) (Nb j) c : ℝ)) =
      ∑ k ∈ Finset.range K, cval cx (fun c => (Na i (k * parts cx + c) : ℝ)) *
        cval cx (fun c => (Nb j (k * parts cx + c) : ℝ)) := by
    cases cx
    · apply Complex.ext <;>
        simp [cval, product_part, parts, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
    · apply Complex.ext <;>
        simp [cval, product_part, parts, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
          Nat.mul_comm 2]
  rw [split, sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (2 : ℝ) ^ (-A.row_exp i - p k) * 2 ^ (-B.row_exp j - -p k) = 2 ^ (-A.row_exp i - B.row_exp j) := by
    rw [← zpow_add₀ two]; congr 1; ring
  unfold grid
  rw [← e, Complex.ofReal_mul]
  ring

/-- Page, `product_of_integers`, Concludes. Assumes: the plan; the two factors have no report and the same padded length
`K`; `bits_a + bits_b ≤ B` (test, line 420); a row of the output holds `n_b` entries (glue, N27); no report of the
call. That both factors have the same true length, and the inner exponents opposite, is a matter of the callers
(`grid_sum`: for every `p`).

Concludes, with `Z = α Σ_k ã_ik b̃_jk`: every entry of the matrix (with `lower`: every entry `j ≤ i`) is done as
`crt_tile` says (moduli: `EntryDone.moduli`); with `lower` the entries `j > i` keep what `before` held, which is 0 in a
new result; so does every place that is not an entry; the fault word had no bit before. -/
theorem product_of_integers.contract (M : ArithModel) {cx : Bool} {basis : ModPlan} {root : ℕ → ℕ} {B : ℕ}
    {chan_mod : ℕ → ℕ} (plan : PlanOk cx basis root B chan_mod) {K n_a n_b bits_a bits_b : ℕ} {Fa Fb : Factor}
    {Na Nb : ℕ → ℕ → ℤ} (fa : FactorOk cx basis root K n_a bits_a Fa Na)
    (fb : FactorOk cx basis root K n_b bits_b Fb Nb) (bits : bits_a + bits_b ≤ B) (length : 128 ∣ K ∧ 0 < K)
    {alpha : Float64Val} {C_hi C_lo : Option (ℤ → Float64Val)} {ld_c : ℤ} {has_o_lo has_o_3 : Bool} {ld_o : ℤ}
    {lower : Bool} {junk : Tile → ℕ → ℕ → ℕ → ℕ} (layout : ((n_b * parts cx : ℕ) : ℤ) ≤ ld_o)
    {before after : CrtArrays}
    (run : after ∈ product_of_integers M cx basis chan_mod K Fa Fb n_a n_b alpha C_hi C_lo ld_c has_o_lo has_o_3 ld_o
      lower junk before)
    (no_report : ¬after.fault) :
    (∀ i < n_a, ∀ j < n_b, (lower = true → j ≤ i) →
      EntryDone M cx has_o_lo has_o_3 ld_o after i j (term cx K alpha Fa Fb Na Nb i j)
        (fun c => word C_hi (place cx ld_c i j c)) (fun c => word C_lo (place cx ld_c i j c))
        ((bits_a : ℤ) - 349 ≤ Fa.row_exp i ∧ (bits_b : ℤ) - 349 ≤ Fb.row_exp j) ∧
      ∀ p : ℕ → ℤ, cval cx (term cx K alpha Fa Fb Na Nb i j) = (alpha.val : ℂ) *
        ∑ k ∈ Finset.range K, grid cx Na Fa.row_exp p i k * grid cx Nb Fb.row_exp (fun k => -p k) j k) ∧
    (lower = true → ∀ i j, j < n_b → i < j → ∀ c < parts cx,
      after.o_hi (place cx ld_o i j c) = before.o_hi (place cx ld_o i j c) ∧
      after.o_lo (place cx ld_o i j c) = before.o_lo (place cx ld_o i j c) ∧
      after.o_3 (place cx ld_o i j c) = before.o_3 (place cx ld_o i j c)) ∧
    (∀ x, (∀ i < n_a, ∀ j < n_b, (lower = true → j ≤ i) → ∀ c < parts cx, x ≠ place cx ld_o i j c) →
      after.o_hi x = before.o_hi x ∧ after.o_lo x = before.o_lo x ∧ after.o_3 x = before.o_3 x) ∧
    (has_o_lo = false → after.o_lo = before.o_lo) ∧ (has_o_3 = false → after.o_3 = before.o_3) ∧ ¬before.fault := by
  obtain ⟨nodup, shape, cover, unique⟩ := product_of_integers.once cx n_a n_b lower
  set tiles := product_of_integers.tiles cx n_a n_b lower with htiles
  set sure : ℕ → ℕ → Prop := fun i j =>
    (bits_a : ℤ) - 349 ≤ Fa.row_exp i ∧ (bits_b : ℤ) - 349 ≤ Fb.row_exp j with hsure
  set Done : CrtArrays → ℕ → ℕ → Prop := fun s i j =>
    EntryDone M cx has_o_lo has_o_3 ld_o s i j (term cx K alpha Fa Fb Na Nb i j)
      (fun c => word C_hi (place cx ld_c i j c)) (fun c => word C_lo (place cx ld_c i j c)) (sure i j) with hDone
  set Same : CrtArrays → ℤ → Prop := fun s x =>
    s.o_hi x = before.o_hi x ∧ s.o_lo x = before.o_lo x ∧ s.o_3 x = before.o_3 x with hSame
  have inv := Prog.foldlM_inv (fun l s =>
    (∀ x, (∀ t ∈ l, ∀ i j, t.wants i j → ∀ c < parts cx, x ≠ place cx ld_o i j c) → Same s x) ∧
    (has_o_lo = false → s.o_lo = before.o_lo) ∧ (has_o_3 = false → s.o_3 = before.o_3) ∧
    (¬s.fault → ¬before.fault ∧ ∀ t ∈ l, ∀ i j, t.wants i j → Done s i j)) tiles before after ?step ?start run
  case start =>
    exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun h => ⟨h, fun t ht => by simp at ht⟩⟩
  case step =>
    intro l₁ t l₂ s s' split ⟨keep, klo, k3, done⟩ call
    have mem : t ∈ tiles := by rw [split]; simp
    have sub : ∀ t' ∈ l₁, t' ∈ tiles := fun t' h => by rw [split]; exact List.mem_append_left _ h
    have fresh : t ∉ l₁ := fun h => by
      rw [split] at nodup
      exact (List.nodup_append.1 nodup).2.2 t h t List.mem_cons_self rfl
    obtain ⟨s1, s2, s3, s4⟩ := shape t mem
    have inside : ∀ i j, t.wants i j → j < n_b := fun i j w => lt_of_lt_of_le w.2.2.2.1 s4
    have contract := crt_tile.contract M plan fa fb bits length (i0 := t.top) (i1 := t.bottom) (j0 := t.left)
      (j1 := t.right) (n_m := (t.bottom - t.top + 127) / 128) (n_n := (t.right - t.left + 255) / 256)
      (diag := t.diag) s2 s4 (by omega) (by omega)
      (tile_buffer.spec plan Fa Fb (junk t) t.top t.left K _ _ t.diag length)
      (le_trans (by exact_mod_cast Nat.mul_le_mul_right (parts cx) (show t.right - t.left ≤ n_b by omega)) layout) call
    obtain ⟨other, lo, o3, entries⟩ := contract
    refine ⟨fun x h => ?_, fun h => (lo h).trans (klo h), fun h => (o3 h).trans (k3 h), fun quiet => ?_⟩
    · have a := other x (fun i j w c hc => h t (by simp) i j w c hc)
      have b := keep x (fun t' ht' => h t' (List.mem_append_left _ ht'))
      exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
    obtain ⟨q, new⟩ := entries quiet
    obtain ⟨q0, old⟩ := done q
    refine ⟨q0, fun t' ht' i j w => ?_⟩
    rcases List.mem_append.1 ht' with h | h
    · have hj : j < n_b := lt_of_lt_of_le w.2.2.2.1 (shape t' (sub t' h)).2.2.2
      have same : ∀ c < parts cx, s'.o_hi (place cx ld_o i j c) = s.o_hi (place cx ld_o i j c) ∧
          s'.o_lo (place cx ld_o i j c) = s.o_lo (place cx ld_o i j c) ∧
          s'.o_3 (place cx ld_o i j c) = s.o_3 (place cx ld_o i j c) := by
        intro c hc
        refine other _ fun i' j' w' c' hc' e => ?_
        obtain ⟨rfl, rfl, rfl⟩ := place_inj layout hj hc (inside i' j' w') hc' e
        exact fresh (unique t' (sub t' h) t mem i j w w' ▸ h)
      intro c hc
      obtain ⟨out, eh, el, e3, rest⟩ := old t' h i j w c hc
      obtain ⟨a, b, d⟩ := same c hc
      exact ⟨out, a.trans eh, fun x => b.trans (el x), fun x => d.trans (e3 x), rest⟩
    · rw [List.mem_singleton] at h
      subst h
      exact new i j w
  obtain ⟨keep, klo, k3, done⟩ := inv
  obtain ⟨q, entries⟩ := done no_report
  have other : ∀ x, (∀ i < n_a, ∀ j < n_b, (lower = true → j ≤ i) → ∀ c < parts cx, x ≠ place cx ld_o i j c) →
      Same after x := by
    intro x h
    refine keep x fun t ht i j w c hc => ?_
    obtain ⟨a, b, d⟩ := (cover i j).1 ⟨t, ht, w⟩
    exact h i a j b d c hc
  refine ⟨fun i hi_ j hj low => ⟨?_, fun p => product_of_integers.grid_sum cx K alpha Fa Fb Na Nb p i j⟩,
    fun hl i j hj above c hc => ?_, other, klo, k3, q⟩
  · obtain ⟨t, ht, w⟩ := (cover i j).2 ⟨hi_, hj, low⟩
    exact entries t ht i j w
  · refine other _ fun i' _ j' hj' low c' hc' e => ?_
    obtain ⟨rfl, rfl, rfl⟩ := place_inj layout hj hc hj' hc' e
    exact absurd (low hl) (by omega)

/-! ### The assumptions of `crt_tile.contract` and `product_of_integers.contract` on the plan and the factors can hold -/

/-- The plan of the moduli 256 and 3 of the examples of `kernels/residue_product.lean`, for `B = 0`. -/
theorem examplePlanOk : PlanOk false examplePlan2 (fun _ => 0) 0 (fun ch => if ch = 0 then 256 else 3) := by
  have two : ∀ m < examplePlan2.n_mod, m = 0 ∨ m = 1 := fun m hm => by change m < 2 at hm; omega
  refine
    { L_range := by change 2 ≤ 2 ∧ 2 ≤ 7; norm_num
      tables := examplePlan2_tables
      prod := fun l _ => by rw [examplePlan2_product]; rfl
      quot := by simp [examplePlan2, examplePlan, isFin_float64Zero, val_float64Zero]
      size_P := by rw [examplePlan2_product]; norm_num
      range := fun m hm => ?_
      split := fun h => Bool.noConfusion h
      channels := fun m hm c hc => ?_ }
  · rcases two m hm with rfl | rfl <;> simp [examplePlan2]
  · obtain rfl : c = 0 := by simpa [n_channels] using hc
    rcases two m hm with rfl | rfl <;> simp [examplePlan2]

/-- A factor of zeros. -/
def zeroFactor : Factor := ⟨fun _ _ _ => 0, fun _ => 0, fun _ => float64Zero⟩

theorem zeroFactorOk : FactorOk false examplePlan2 (fun _ => 0) 128 1 0 zeroFactor (fun _ _ => 0) :=
  ⟨fun _ _ _ _ _ _ _ _ => by simp [zeroFactor, residue_target],
    fun _ _ => by simp [zeroFactor, val_float64Zero],
    fun _ _ => by simp [zeroFactor, isFin_float64Zero, val_float64Zero],
    fun _ _ => by simp [zeroFactor]⟩

/-- Also with a product that is not 0 the assumptions on a factor hold: one entry 1 in the first position. -/
example : FactorOk false examplePlan2 (fun _ => 0) 128 1 0
    ⟨fun _ _ k => if k = 0 then 1 else 0, fun _ => 0, fun _ => float64One⟩ (fun _ p => if p = 0 then 1 else 0) := by
  have one : float64One.IsFin ∧ float64One.val = 1 := ⟨trivial, by simp [float64One, Float64Val.val]⟩
  refine ⟨fun _ _ k _ _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => by simp⟩
  · by_cases h : k = 0 <;> simp [h, residue_target, parts]
  · simp [one.2, parts, ite_pow]
  · simp [one.1, one.2]

/-- A run exists on the factors of zeros (that it gives no report is `product_of_integers.example_run`,
`ProductOfIntegers.lean`). -/
example (M : ArithModel) : ∃ after, after ∈ product_of_integers M false examplePlan2
    (fun ch => if ch = 0 then 256 else 3) 128 zeroFactor zeroFactor 1 1 float64One none none 0 true false 1 false
    (fun _ _ _ _ => 0) ⟨fun _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, False⟩ :=
  product_of_integers.exists_result (alpha := float64One) _ _ _ _ _ _ _ _ _
    ⟨trivial, 0, by norm_num, by norm_num, by simp [float64One, Float64Val.val]⟩ ..

end arith.residue_product

#print axioms arith.residue_product.tile_pos.once
#print axioms arith.residue_product.residue_products.contract
#print axioms arith.residue_product.modular_tile.contract
#print axioms arith.residue_product.error_bound.contract
#print axioms arith.residue_product.to_integers.quantised
#print axioms arith.residue_product.to_integers.contract
#print axioms arith.residue_product.to_integers.quantised_size
#print axioms arith.residue_product.to_integers.second_call
#print axioms arith.residue_product.error_bound.product
#print axioms arith.residue_product.crt_tile.contract
#print axioms arith.residue_product.product_of_integers.once
#print axioms arith.residue_product.product_of_integers.contract

section

/-! # Exact steps of `arith/residue_product.py`: the plan, the digits, the powers of two

`ModuliPlan.digits` (lines 149-152), `choose_moduli` (63-82), `square_root_of_minus_one` (121-122), `exact_pow2`
(321-329). All four are exact: whole numbers and powers of two. No theorem of the supporting files has their name; for
`choose_moduli` the supporting lemma `Part2Links.moduliPlan_kindsOK_tests` gives the tests of the plan.
The tables `REAL_MODULI`, `SPLIT_MODULI`, `INERT_MODULI` (lines 51-53, made at import) are `realModuli`, `splitModuli`,
`inertModuli` of `NSOrbit.Rnd2aDefs`; `prefix_product` is `prefixProduct`. -/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.Rnd2aDefs (realModuli splitModuli inertModuli prefixProduct tripleLt chooseModuli moduliPlan
  squareRootOfMinusOne)
open arith.kernels.residue_product (exactly digit38 sum_digit38)

namespace arith.residue_product

/-! ## `square_root_of_minus_one`, lines 121-122 -/

/-- Lines 121-122: the first `x` in `0 .. p - 1` such that `p` divides `x² + 1`. There is no result if there is no
such `x` (the program raises an error). Whole numbers, no rounding. -/
def square_root_of_minus_one (p : ℕ) : Prog ℕ :=
  Prog.any fun x => (List.range p).find? (fun x => (x * x + 1) % p == 0) = some x

/-- Page, `square_root_of_minus_one`: the result is the smallest `x` in `0 .. p - 1` with `x² ≡ -1 mod p`.
`x ^ 2 % p = p - 1` is the form that the tables of the kernels ask for (`EmitTables.split`); `x` has an inverse
modulo `p`, which `device_struct` uses. No assumption. -/
theorem square_root_of_minus_one.contract {p x : ℕ} (out : x ∈ square_root_of_minus_one p) :
    x < p ∧ (x * x + 1) % p = 0 ∧ (∀ y < x, (y * y + 1) % p ≠ 0) ∧ x ^ 2 % p = p - 1 ∧ Nat.Coprime x p ∧
      x = squareRootOfMinusOne p := by
  have h : (List.range p).find? (fun x => (x * x + 1) % p == 0) = some x := out
  have old : x = squareRootOfMinusOne p := by unfold squareRootOfMinusOne; rw [h]; rfl
  obtain ⟨root, mem, first⟩ := List.find?_range_eq_some.1 h
  have lt : x < p := List.mem_range.1 mem
  have sq : (x * x + 1) % p = 0 := by simpa using root
  refine ⟨lt, sq, fun y hy => by simpa using first y hy, ?_, ?_, old⟩
  · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero sq
    have k0 : k ≠ 0 := by rintro rfl; simp at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
    have e : x ^ 2 = (p - 1) + p * j := by
      rw [Nat.mul_succ] at hk
      rw [pow_two]; omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have h1 : Nat.gcd x p ∣ x * x := (Nat.gcd_dvd_left x p).mul_right x
    have h2 : Nat.gcd x p ∣ x * x + 1 := (Nat.gcd_dvd_right x p).trans (Nat.dvd_of_mod_eq_zero sq)
    exact Nat.dvd_one.1 ((Nat.dvd_add_iff_right h1).2 h2)

/-- A result exists exactly if some `y` in `0 .. p - 1` has `y² ≡ -1 mod p`. -/
theorem square_root_of_minus_one.exists_iff (p : ℕ) :
    (∃ x, x ∈ square_root_of_minus_one p) ↔ ∃ y < p, (y * y + 1) % p = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have c := square_root_of_minus_one.contract hx
    exact ⟨x, c.1, c.2.1⟩
  · rintro ⟨y, hy, sq⟩
    have some : ((List.range p).find? (fun x => (x * x + 1) % p == 0)).isSome :=
      List.find?_isSome.2 ⟨y, List.mem_range.2 hy, by simpa using sq⟩
    exact Option.isSome_iff_exists.1 some

/-! ## `choose_moduli`, lines 63-82 -/

/-- Lines 68-82. `need = 2^(bits+9) + 2^(bits+9-20)`. Real: the shortest beginning of the table of real moduli whose
product is at least `need`, all of kind 0. Complex: of all pairs of beginnings `(a, b)` of the split and the inert
table with a product of at least `need`, the least `(2a + 3b, a, b)`; kinds 1 and 2. There is no result if the tables
are too short (the line raises an error). Whole numbers, no rounding. -/
def choose_moduli (bits : ℕ) (complex : Bool) : Prog (List (ℕ × ℕ)) :=
  let need := 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20)
  let chosen : Option (List (ℕ × ℕ)) :=
    if complex = false then
      ((List.range (realModuli.length + 1)).find? fun count => decide (need ≤ prefixProduct realModuli count)).map
        fun count => (realModuli.take count).map fun p => (p, 0)
    else
      let admissible := ((List.range (splitModuli.length + 1)).flatMap fun a =>
        (List.range (inertModuli.length + 1)).map fun b => (2 * a + 3 * b, a, b)).filter
          fun t => decide (need ≤ prefixProduct splitModuli t.2.1 * prefixProduct inertModuli t.2.2)
      (admissible.foldl (fun (best : Option (ℕ × ℕ × ℕ)) t => match best with
          | none => some t
          | some s => if tripleLt t s then some t else some s) none).map
        fun t => ((splitModuli.take t.2.1).map fun p => (p, 1)) ++ ((inertModuli.take t.2.2).map fun p => (p, 2))
  Prog.any fun r => chosen = some r

/-- The steps are those of the supporting definition. -/
theorem choose_moduli_eq_old {bits : ℕ} {complex : Bool} {r : List (ℕ × ℕ)} :
    r ∈ choose_moduli bits complex ↔ chooseModuli bits complex = some r := Iff.rfl

/-- A loop that keeps the smaller of two ends at an element of the list with the least key. -/
private lemma choose_moduli.least {α : Type} (key : α → ℕ) (step : Option α → α → Option α)
    (good : ∀ best t, ∃ v, step best t = some v ∧ (v = t ∨ best = some v) ∧ key v ≤ key t ∧
      ∀ s, best = some s → key v ≤ key s) :
    ∀ (l : List α) (init : Option α) (r : α), l.foldl step init = some r →
      (r ∈ l ∨ init = some r) ∧ (∀ t ∈ l, key r ≤ key t) ∧ ∀ s, init = some s → key r ≤ key s := by
  intro l
  induction l with
  | nil =>
    intro init r h
    simp only [List.foldl_nil] at h
    exact ⟨Or.inr h, by simp, fun s hs => by rw [hs] at h; injection h with h; rw [h]⟩
  | cons t l ih =>
    intro init r h
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2, h3⟩ := ih _ r h
    obtain ⟨v, hv, v1, v2, v3⟩ := good init t
    have rv : key r ≤ key v := h3 v hv
    refine ⟨?_, fun t' ht' => ?_, fun s hs => rv.trans (v3 s hs)⟩
    · rcases h1 with h1 | h1
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · rw [hv] at h1; injection h1 with h1
        rcases v1 with v1 | v1
        · exact Or.inl (by rw [← h1, v1]; exact List.mem_cons_self)
        · exact Or.inr (by rw [← h1]; exact v1)
    · rcases List.mem_cons.1 ht' with rfl | ht'
      · exact rv.trans v2
      · exact h2 t' ht'

/-- The shape of the result: the two branches of lines 70-81, with the choice made. -/
private lemma choose_moduli.shape {bits : ℕ} {complex : Bool} {r : List (ℕ × ℕ)}
    (out : r ∈ choose_moduli bits complex) :
    let need := 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20)
    (complex = false → ∃ count ≤ realModuli.length, r = (realModuli.take count).map (fun p => (p, 0)) ∧
      need ≤ (realModuli.take count).prod ∧ ∀ c < count, (realModuli.take c).prod < need) ∧
    (complex = true → ∃ a ≤ splitModuli.length, ∃ b ≤ inertModuli.length,
      r = (splitModuli.take a).map (fun p => (p, 1)) ++ (inertModuli.take b).map (fun p => (p, 2)) ∧
      need ≤ (splitModuli.take a).prod * (inertModuli.take b).prod ∧
      ∀ a' ≤ splitModuli.length, ∀ b' ≤ inertModuli.length,
        need ≤ (splitModuli.take a').prod * (inertModuli.take b').prod → 2 * a + 3 * b ≤ 2 * a' + 3 * b') := by
  intro need
  have old := choose_moduli_eq_old.1 out
  unfold chooseModuli at old
  constructor
  · rintro rfl
    simp only [if_true] at old
    obtain ⟨count, hf, rfl⟩ := Option.map_eq_some_iff.1 old
    obtain ⟨enough, mem, first⟩ := List.find?_range_eq_some.1 hf
    have le := List.mem_range.1 mem
    refine ⟨count, by omega, rfl, of_decide_eq_true enough, fun c hc => ?_⟩
    have h := first c hc
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact not_le.1 h
  · rintro rfl
    simp only [Bool.true_eq_false, if_false] at old
    obtain ⟨t, hf, rfl⟩ := Option.map_eq_some_iff.1 old
    have least := choose_moduli.least (fun t : ℕ × ℕ × ℕ => t.1) _ (fun best t => by
      cases best with
      | none => exact ⟨t, rfl, Or.inl rfl, le_rfl, by simp⟩
      | some s =>
        by_cases h : tripleLt t s = true
        · refine ⟨t, by simp [h], Or.inl rfl, le_rfl, fun s' hs' => ?_⟩
          injection hs' with hs'; subst hs'
          simp only [tripleLt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
          omega
        · refine ⟨s, by simp [h], Or.inr rfl, ?_, fun s' hs' => by injection hs' with hs'; rw [hs']⟩
          simp only [tripleLt, Bool.or_eq_true, decide_eq_true_eq, not_or] at h
          omega) _ _ _ hf
    obtain ⟨mem, le, -⟩ := least
    obtain ⟨mem1, enough⟩ := List.mem_filter.1 (mem.resolve_right (by simp))
    obtain ⟨a, ha, mem2⟩ := List.mem_flatMap.1 mem1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 mem2
    rw [List.mem_range] at ha hb
    refine ⟨a, by omega, b, by omega, rfl, of_decide_eq_true enough, fun a' ha' b' hb' enough' => ?_⟩
    exact le (2 * a' + 3 * b', a', b') (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨a', List.mem_range.2 (by omega),
      List.mem_map.2 ⟨b', List.mem_range.2 (by omega), rfl⟩⟩, decide_eq_true enough'⟩)

/-- Page, `choose_moduli` (63-82). Assumption `11 ≤ bits` (so that all numbers are whole; the callers give `bits ≥ 48`:
`arith/balls.py:872`, `cells/elimination.py:482`, `to_integers` demands 24 for each factor).

1. The product of the moduli is at least `m = 2^(bits+9) + 2^(bits-11)`.
2. Real: the shortest beginning of the real table with this, all of kind 0.
3. Complex: beginnings of the split table (kind 1) and the inert table (kind 2), with the fewest channels `2a + 3b`.
4. Every modulus is at least 2; a modulus of kind 1 is odd and has a root of -1.
5. For `bits ≤ 248` the list passes the tests of `ModuliPlan.__init__`, lines 135-143 (`ModuliPlan.Tests` of the supporting files: pairwise
coprime, at most 48 moduli, each at most 256, product at least `m`, sum of the channel moduli below `2^15`, at most 7
digits). More than the page says for this function; the pages of the kernels cite these tests. -/
theorem choose_moduli.contract {bits : ℕ} {complex : Bool} (bits_low : 11 ≤ bits) {r : List (ℕ × ℕ)}
    (out : r ∈ choose_moduli bits complex) :
    2 ^ (bits + 9) + 2 ^ (bits - 11) ≤ (r.map Prod.fst).prod ∧
    (complex = false → ∃ count ≤ realModuli.length, r = (realModuli.take count).map (fun p => (p, 0)) ∧
      ∀ c < count, (realModuli.take c).prod < 2 ^ (bits + 9) + 2 ^ (bits - 11)) ∧
    (complex = true → ∃ a ≤ splitModuli.length, ∃ b ≤ inertModuli.length,
      r = (splitModuli.take a).map (fun p => (p, 1)) ++ (inertModuli.take b).map (fun p => (p, 2)) ∧
      ∀ a' ≤ splitModuli.length, ∀ b' ≤ inertModuli.length,
        2 ^ (bits + 9) + 2 ^ (bits - 11) ≤ (splitModuli.take a').prod * (inertModuli.take b').prod →
          2 * a + 3 * b ≤ 2 * a' + 3 * b') ∧
    (∀ x ∈ r, 2 ≤ x.1 ∧ (complex = false → x.2 = 0) ∧ (complex = true → x.2 = 1 ∨ x.2 = 2) ∧
      (x.2 = 1 → x.1 % 2 = 1 ∧ ∃ j, j ∈ square_root_of_minus_one x.1)) ∧
    (bits ≤ 248 → (⟨bits, complex, r⟩ : NSOrbit.Rnd2aDefs.ModuliPlan).Tests) := by
  have shape := choose_moduli.shape out
  rw [show bits + 9 - 20 = bits - 11 by omega] at shape
  have plan : moduliPlan bits complex = some ⟨bits, complex, r⟩ := by
    unfold moduliPlan; rw [choose_moduli_eq_old.1 out]; rfl
  obtain ⟨kinds, tests⟩ := NSOrbit.Part2Links.moduliPlan_kindsOK_tests bits complex _ plan
  refine ⟨?_, fun h => ?_, fun h => ?_, fun x hx => ?_, tests⟩
  · cases complex
    · obtain ⟨count, -, rfl, enough, -⟩ := shape.1 rfl
      simpa [List.map_map, Function.comp_def] using enough
    · obtain ⟨a, -, b, -, rfl, enough, -⟩ := shape.2 rfl
      simpa [List.map_map, Function.comp_def, List.prod_append] using enough
  · obtain ⟨count, le, e, -, first⟩ := shape.1 h
    exact ⟨count, le, e, first⟩
  · obtain ⟨a, ha, b, hb, e, -, few⟩ := shape.2 h
    exact ⟨a, ha, b, hb, e, few⟩
  · obtain ⟨two, real, cplx, split⟩ := kinds x hx
    refine ⟨two, real, cplx, fun h => ⟨(split h).1, (square_root_of_minus_one.exists_iff x.1).2
      ⟨squareRootOfMinusOne x.1, ?_, (split h).2⟩⟩⟩
    unfold squareRootOfMinusOne
    cases hf : (List.range x.1).find? (fun y => (y * y + 1) % x.1 == 0) with
    | none => rw [Option.getD_none]; omega
    | some y => exact List.mem_range.1 (List.mem_of_find?_eq_some hf)

/-- A real plan exists as soon as some beginning of the real table is long enough. -/
theorem choose_moduli.exists_real {bits count : ℕ} (le : count ≤ realModuli.length)
    (enough : 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) ≤ prefixProduct realModuli count) :
    ∃ r, r ∈ choose_moduli bits false := by
  have some : ((List.range (realModuli.length + 1)).find? fun count =>
      decide (2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) ≤ prefixProduct realModuli count)).isSome :=
    List.find?_isSome.2 ⟨count, List.mem_range.2 (by omega), decide_eq_true enough⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 some
  refine ⟨(realModuli.take c).map fun p => (p, 0), choose_moduli_eq_old.2 ?_⟩
  unfold chooseModuli
  simp only [if_true, hc, Option.map_some]

/-- A complex plan exists as soon as some pair of beginnings is long enough. -/
theorem choose_moduli.exists_complex {bits a b : ℕ} (ha : a ≤ splitModuli.length) (hb : b ≤ inertModuli.length)
    (enough : 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) ≤ prefixProduct splitModuli a * prefixProduct inertModuli b) :
    ∃ r, r ∈ choose_moduli bits true := by
  have keeps : ∀ (l : List (ℕ × ℕ × ℕ)) (best : Option (ℕ × ℕ × ℕ)), best.isSome ∨ l ≠ [] →
      (l.foldl (fun (best : Option (ℕ × ℕ × ℕ)) t => match best with
        | none => some t
        | some s => if tripleLt t s then some t else some s) best).isSome := by
    intro l
    induction l with
    | nil => intro best h; simpa using h
    | cons t l ih =>
      intro best _
      rw [List.foldl_cons]
      refine ih _ (Or.inl ?_)
      cases best with
      | none => rfl
      | some s => dsimp only; split <;> rfl
  have mem : (2 * a + 3 * b, a, b) ∈ ((List.range (splitModuli.length + 1)).flatMap fun a =>
      (List.range (inertModuli.length + 1)).map fun b => (2 * a + 3 * b, a, b)).filter
        fun t => decide (2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) ≤
          prefixProduct splitModuli t.2.1 * prefixProduct inertModuli t.2.2) :=
    List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨a, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨b, List.mem_range.2 (by omega), rfl⟩⟩, decide_eq_true enough⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (keeps _ none (Or.inr (List.ne_nil_of_mem mem)))
  refine ⟨(splitModuli.take t.2.1).map (fun p => (p, 1)) ++ (inertModuli.take t.2.2).map (fun p => (p, 2)),
    choose_moduli_eq_old.2 ?_⟩
  unfold chooseModuli
  simp only [Bool.true_eq_false, if_false]
  exact congrArg (Option.map _) ht

/-- The whole tables are long enough for `bits = 220`. Page, `ModuliPlan.__init__`: the callers name `bits` from 80
to 220. So for all of them `choose_moduli` has a result. -/
theorem choose_moduli.exists_result {bits : ℕ} (le : bits ≤ 220) (complex : Bool) :
    ∃ r, r ∈ choose_moduli bits complex := by
  have need : 2 ^ (bits + 9) + 2 ^ (bits + 9 - 20) ≤ 2 ^ (220 + 9) + 2 ^ (220 + 9 - 20) :=
    Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  cases complex
  · have h : 2 ^ (220 + 9) + 2 ^ (220 + 9 - 20) ≤ prefixProduct realModuli realModuli.length := by decide +kernel
    exact choose_moduli.exists_real le_rfl (need.trans h)
  · have h : 2 ^ (220 + 9) + 2 ^ (220 + 9 - 20) ≤
        prefixProduct splitModuli splitModuli.length * prefixProduct inertModuli inertModuli.length := by
      decide +kernel
    exact choose_moduli.exists_complex le_rfl le_rfl (need.trans h)

/-! ## `ModuliPlan.digits`, lines 149-152 -/

/-- Lines 151-152: for `l` below `n_digits`, the digit `⌊w / 2^(38 l)⌋ mod 2^38`, taken by a shift and a mask, and then
made a 64-bit number. That conversion rounds to nearest (`lit`). `n_digits` is the field of the plan. -/
noncomputable def ModuliPlan.digits (M : ArithModel) (n_digits w : ℕ) : List Float64Val :=
  (List.range n_digits).map fun l => lit M (((w >>> (38 * l)) &&& (2 ^ 38 - 1) : ℕ) : ℝ)

/-- Page, `ModuliPlan.digits` (149-152). Assumption `w < 2^(38 n_digits)`; `0 ≤ w` holds by the type. Supplier: the
callers give CRT weights below `P` (lines 190, 192) and `P` itself (194), and `n_digits` is chosen at line 142 so that
`P < 2^(38 n_digits)` (`ModuliPlan.digits.plan_range`).
The list has the `n_digits` digits of `w` to the base `2^38`, lowest first; each is below `2^38` and stored without
rounding (`exactly` is the form that the tables of the kernels ask for), and they give `w` back. -/
theorem ModuliPlan.digits.contract (M : ArithModel) {n_digits w : ℕ} (range : w < 2 ^ (38 * n_digits)) :
    (ModuliPlan.digits M n_digits w).length = n_digits ∧
    (∀ l < n_digits, (ModuliPlan.digits M n_digits w)[l]? = some (exactly (digit38 w l)) ∧ digit38 w l < 2 ^ 38 ∧
      (exactly (digit38 w l)).IsFin ∧ (exactly (digit38 w l)).val = digit38 w l) ∧
    ∑ l ∈ Finset.range n_digits, digit38 w l * 2 ^ (38 * l) = w := by
  refine ⟨by simp [ModuliPlan.digits], fun l hl => ?_, by rw [sum_digit38, Nat.mod_eq_of_lt range]⟩
  have small : digit38 w l < 2 ^ 38 := Nat.mod_lt _ (by positivity)
  have mask : (w >>> (38 * l)) &&& (2 ^ 38 - 1) = digit38 w l := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; rfl
  have f : IsFloat64 (digit38 w l : ℝ) := isFloat64_natCast (by omega)
  have e : exactly (digit38 w l) = .finite _ f := by unfold exactly; rw [dif_pos f]
  have rounded : lit M (digit38 w l : ℝ) = exactly (digit38 w l) := by
    have l1 := lit_val M (x := (digit38 w l : ℝ)) f.2
    obtain ⟨v, hv, eq⟩ := exists_finite_of_isFin l1.1
    have : v = (digit38 w l : ℝ) := by
      have h := l1.2
      rw [eq, rn_of_isFloat64 M f] at h
      exact h
    subst this
    rw [eq, e]
  refine ⟨?_, small, by rw [e]; trivial, by rw [e]; rfl⟩
  simp only [ModuliPlan.digits, List.getElem?_map, List.getElem?_range hl, Option.map_some, mask, rounded]

/-- Line 142: with `n_digits = max(2, ⌈bit length of P / 38⌉)` the product and every weight below it fit. -/
theorem ModuliPlan.digits.plan_range (plan : NSOrbit.Rnd2aDefs.ModuliPlan) {w : ℕ} (le : w ≤ plan.product) :
    w < 2 ^ (38 * plan.nDigits) := by
  refine lt_of_le_of_lt le (lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) ?_))
  unfold NSOrbit.Rnd2aDefs.ModuliPlan.nDigits NSOrbit.Rnd2aDefs.ceilDiv
  omega

/-! ## `exact_pow2`, lines 321-329 -/

/-- The 64 bits `b` read as a binary64 number (IEEE 754): sign in bit 63, exponent field in bits 52-62, fraction in
bits 0-51. `b` is the pattern of a 64-bit integer, read without sign (lines 324-325 read an integer as a double). -/
noncomputable def view_float64 (b : ℕ) : Float64Val :=
  let E : ℕ := b / 2 ^ 52 % 2 ^ 11
  let f : ℕ := b % 2 ^ 52
  let negative : ℕ := b / 2 ^ 63 % 2
  let magnitude : ℝ :=
    if E = 0 then (f : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) else (((2 ^ 52 + f : ℕ)) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075)
  if E = 2047 then (if f = 0 then (if negative = 0 then .posInf else .negInf) else .nan)
  else exactly (if negative = 0 then magnitude else -magnitude)

/-- Lines 323-329, for one entry (all steps are entry by entry). `e` is the entry as a 64-bit integer (line 323).
`normal`: the exponent field `e + 1023`, with `e` clamped to -1022..1023; `subnormal`: one bit of the fraction, at the
place `e + 1074` clamped to 0..51; then the choice by the size of `e`. No step rounds. In 64 bits the sum `e + 1074`
can wrap only for `e > 1023`, where that branch is not chosen; so whole numbers without bound give the same result. -/
noncomputable def exact_pow2 (e : ℤ) : Float64Val :=
  let normal := view_float64 ((max (-1022) (min e 1023) + 1023).toNat <<< 52)
  let subnormal := view_float64 (1 <<< (max 0 (min (e + 1074) 51)).toNat)
  let zero := float64Zero
  let infinity := Float64Val.posInf
  let v := if -1022 ≤ e then normal else if -1074 ≤ e then subnormal else zero
  if 1023 < e then infinity else v

private lemma exact_pow2.stored {e : ℤ} (lo : -1074 ≤ e) (hi : e ≤ 1023) :
    (exactly (2 ^ e)).IsFin ∧ (exactly (2 ^ e)).val = 2 ^ e := by
  have f : IsFloat64 ((2 : ℝ) ^ e) := isFloat64_zpow lo hi
  have h : exactly (2 ^ e) = .finite _ f := by unfold exactly; rw [dif_pos f]
  rw [h]; exact ⟨trivial, rfl⟩

private lemma exact_pow2.normal {k : ℕ} (lo : 1 ≤ k) (hi : k ≤ 2046) :
    view_float64 (k <<< 52) = exactly (2 ^ ((k : ℤ) - 1023)) := by
  have E : k * 2 ^ 52 / 2 ^ 52 % 2 ^ 11 = k := by
    rw [Nat.mul_div_cancel _ (by positivity)]; exact Nat.mod_eq_of_lt (by norm_num; omega)
  have f : k * 2 ^ 52 % 2 ^ 52 = 0 := Nat.mul_mod_left _ _
  have s : k * 2 ^ 52 / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by norm_num; omega)
  rw [Nat.shiftLeft_eq]
  unfold view_float64
  dsimp only
  rw [E, f, s, Nat.zero_mod, if_neg (by omega : k ≠ 2047), if_pos rfl, if_neg (by omega : k ≠ 0), Nat.add_zero,
    Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) 52, ← zpow_add₀ two_ne_zero]
  congr 2
  push_cast; ring

private lemma exact_pow2.subnormal {s : ℕ} (hi : s ≤ 51) :
    view_float64 (1 <<< s) = exactly (2 ^ ((s : ℤ) - 1074)) := by
  have lt : 2 ^ s < 2 ^ 52 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have E : 2 ^ s / 2 ^ 52 % 2 ^ 11 = 0 := by rw [Nat.div_eq_of_lt lt]; rfl
  have f : 2 ^ s % 2 ^ 52 = 2 ^ s := Nat.mod_eq_of_lt lt
  have sg : 2 ^ s / 2 ^ 63 = 0 := Nat.div_eq_of_lt (lt.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  rw [Nat.shiftLeft_eq, one_mul]
  unfold view_float64
  dsimp only
  rw [E, f, sg, Nat.zero_mod, if_neg (by omega : (0 : ℕ) ≠ 2047), if_pos rfl, if_pos rfl, Nat.cast_pow,
    Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) s, ← zpow_add₀ two_ne_zero]
  rfl

/-- The three cases of the result. -/
private lemma exact_pow2.cases (e : ℤ) :
    (-1074 ≤ e → e ≤ 1023 → exact_pow2 e = exactly (2 ^ e)) ∧
    (e < -1074 → exact_pow2 e = float64Zero) ∧ (1023 < e → exact_pow2 e = .posInf) := by
  refine ⟨fun lo hi => ?_, fun h => ?_, fun h => ?_⟩
  · unfold exact_pow2
    dsimp only
    rw [if_neg (by omega)]
    split_ifs with h1
    · rw [show max (-1022) (min e 1023) = e by omega, exact_pow2.normal (by omega) (by omega)]
      congr 2; omega
    · rw [show max 0 (min (e + 1074) 51) = e + 1074 by omega, exact_pow2.subnormal (by omega)]
      congr 2; omega
  · unfold exact_pow2
    dsimp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · unfold exact_pow2
    dsimp only
    rw [if_pos h]

/-- Page, `exact_pow2` (321-329), for whole exponents `e` (that the call at `elimination/numeric.py:208` does not wrap
when it doubles an exponent in 32 bits is a matter of the argument, page of `elimination/numeric.py`):
`2^e` exactly for `-1074 ≤ e ≤ 1023`; 0 below, so there the result is smaller than `2^e`; `+∞` above. It is never
negative and never "not a number". -/
theorem exact_pow2.contract (e : ℤ) :
    (-1074 ≤ e → e ≤ 1023 → (exact_pow2 e).IsFin ∧ (exact_pow2 e).val = 2 ^ e) ∧
    (e < -1074 → exact_pow2 e = float64Zero) ∧ (1023 < e → exact_pow2 e = .posInf) ∧
    NonNegOrInf (exact_pow2 e) ∧ exact_pow2 e ≠ .nan := by
  obtain ⟨mid, low, high⟩ := exact_pow2.cases e
  have value : -1074 ≤ e → e ≤ 1023 → (exact_pow2 e).IsFin ∧ (exact_pow2 e).val = 2 ^ e := fun lo hi => by
    rw [mid lo hi]; exact exact_pow2.stored lo hi
  refine ⟨value, low, high, ?_⟩
  by_cases h1 : e < -1074
  · rw [low h1]
    exact ⟨nonNegOrInf_of_fin trivial (le_of_eq val_float64Zero.symm), by simp [float64Zero]⟩
  by_cases h2 : 1023 < e
  · rw [high h2]
    exact ⟨⟨by simp, fun h => h.elim⟩, by simp⟩
  have v := value (by omega) (by omega)
  refine ⟨nonNegOrInf_of_fin v.1 (by rw [v.2]; positivity), fun h => ?_⟩
  rw [h] at v
  exact v.1

/-- The same numbers as the supporting definition `Rnd2bDefs.exactPow2`, which `arith/front.lean` uses.
(`elimination/stored_forms.lean` uses neither: it has the value `2^(-2 d)` as a hypothesis, which the first part of
`exact_pow2.contract` gives for `-1074 ≤ -2 d ≤ 1023`.) -/
theorem exact_pow2_eq_old (e : ℤ) : exact_pow2 e = NSOrbit.Rnd2bDefs.exactPow2 e := by
  obtain ⟨mid, low, high⟩ := exact_pow2.cases e
  unfold NSOrbit.Rnd2bDefs.exactPow2
  split_ifs with h1 h2
  · exact high h1
  · rw [mid h2 (by omega)]; rfl
  · exact low (by omega)

end arith.residue_product

end

#print axioms arith.residue_product.square_root_of_minus_one.contract
#print axioms arith.residue_product.square_root_of_minus_one.exists_iff
#print axioms arith.residue_product.choose_moduli.contract
#print axioms arith.residue_product.choose_moduli.exists_result
#print axioms arith.residue_product.ModuliPlan.digits.contract
#print axioms arith.residue_product.ModuliPlan.digits.plan_range
#print axioms arith.residue_product.exact_pow2.contract
#print axioms arith.residue_product.exact_pow2_eq_old
