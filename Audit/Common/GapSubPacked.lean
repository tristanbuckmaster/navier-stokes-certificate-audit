import Audit.Common.GapSubPlan
import Audit.Common.PackedFront
import Audit.elimination.stored_forms

/-!
# The subtraction of the packed path: `packed_residues`, `ResidueSum.accumulate`, `reconstruct`

`factor.py`, lines 809-814 (`pivot_tiles`) and line 943 (`rows_of_x`). One entry of the output block and the chunks
`q < J` before it. Proved here, for the plan of the program (`choose_moduli(180, cx)`, 90 bits, `alpha = -1`):
1. `products_good`: bytes of the two factors that are residues of integer rows, added up by
   `ResidueSum.accumulate`, are the bytes of the number `X + i Y = sum (A0 + i A1)(B0 + i B1)` (`BytesGood`).
2. `PackedEntry.reconstructCall`: such an entry after `reconstruct` without report is a `ReconstructCall`, what
   `elimination.packed_front.callees_sub` asks for, with `z = (X + i Y) 2^-180`.
3. `packed_sub`: for a chunk `C` whose `sub` is this computation, the field `sub` of `Callees`, for the rows of the
   tile and for the rows below alike (`C.tile` plays no part).
4. `negated_byte`, `packed_byte`: the bytes that `negate_columns` and `packed_residues` leave are such residues.
5. `packed_schur_sub`: the same for `schur_complement`, where one subtraction takes all chunks, of different widths
   (the hypothesis `subtracts` of its theorem).

Not proved here, and hypotheses of `PackedEntry` (read off the program): that the rows `q` of `ResidueSum.res` are
where `reconstruct` reads them; that the factors handed to `accumulate` are the stored rows of the two rows of the
matrix (`A q`, `B q` with the grid statements of `packed_sub`); that the limits `tile_lim` are the same in all calls
and the entry is below them; that there is no report (`Assumptions.md`, section 8, N27 (e)).
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate Int

namespace Common.GapSub

open arith.residue_product arith.kernels.residue_product arith.MatrixCalls arith.MatrixCallsLong arith.MatrixCallsLow
open elimination.kernels.factor (reconstruct)
open elimination.factor (DPair Sub1 RowChunk update_Z)
open elimination.packed_front (ReconstructCall callees_sub)

/-! ## The bytes -/

/-- The byte of one channel of one entry after `ResidueSum.accumulate` for the chunks `0 .. J-1`. -/
noncomputable def accByte (p : ℕ) (a b : ℕ → ℕ → ℤ) (K : ℕ → ℕ) (J before : ℕ) : ℕ :=
  (List.range J).foldl
    (fun x q => elimination.stored_forms.ResidueSum.accumulate p (a q) (b q) (K q) (decide (q = 0)) x) before

private lemma byte_range (b : BitVec 8) : -128 ≤ b.toInt ∧ b.toInt ≤ 127 := by
  have h1 := BitVec.le_toInt b
  have h2 := BitVec.toInt_lt (x := b)
  norm_num at h1 h2
  omega

private lemma neg_byte (b : BitVec 8) : b.toInt = -128 ∨ (-b).toInt = -b.toInt := by
  have h : b.toNat < 256 := b.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, show (2 : ℕ) ^ 8 = 256 from rfl]
  split_ifs <;> omega

private lemma neg_least (b : BitVec 8) (e : b.toInt = -128) : (-b).toInt = -128 := by
  have h : b.toNat < 256 := b.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, show (2 : ℕ) ^ 8 = 256 from rfl] at e ⊢
  split_ifs at e ⊢ <;> omega

private lemma target_neg (cx : Bool) (kind j c : ℕ) (N N' : ℤ) :
    residue_target cx kind j c (-N) (-N') = -residue_target cx kind j c N N' := by
  unfold residue_target; split_ifs <;> ring

/-- `negate_columns`: the negated byte of a residue of `(N, N')` is a residue of `(-N, -N')`, also for `-128`. -/
lemma negated_byte {cx : Bool} {p kind j c : ℕ} {N N' : ℤ} {b : BitVec 8} (p_top : p ≤ 256)
    (h : ResidueByte p (residue_target cx kind j c N N') b) :
    (-b).toInt ≡ residue_target cx kind j c (-N) (-N') [ZMOD p] := by
  rw [target_neg]
  obtain ⟨low, -, cong⟩ := h
  rcases neg_byte b with e | e
  · have half : 128 ≤ p / 2 := by omega
    have p256 : p = 256 := by omega
    subst p256
    rw [neg_least b e]
    rw [e] at cong
    exact (show (-128 : ℤ) ≡ -(-128) [ZMOD (256 : ℕ)] by decide).trans cong.neg
  · rw [e]; exact cong.neg

/-- The number `packed_residues` reads at position `k` of part `c` (0 behind the `K` entries of the row; the
imaginary part negated if `conjugate`). -/
def packedInt (conjugate : Bool) (K : ℕ) (row : ℕ → ℕ → ℕ → BitVec 32) (c k : ℕ) : ℤ :=
  if K ≤ k then 0 else
    if c = 1 ∧ conjugate = true then -word_int 3 (row c k)
    else word_int 3 (row c k)

/-- **The bytes that `packed_residues` writes** are residues of the integer words of the stored row, with the plan of
the program (struct with 3 words). `not_lowest`: the range test of `pack_rows`. -/
theorem packed_byte (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx)
    (conjugate : Bool) (K a0 : ℕ) (row : ℕ → ℕ → ℕ → BitVec 32) (chan_stride : ℤ)
    (not_lowest : conjugate = true → ∀ a < K, word_int 3 (row 1 a) ≠ -(2 : ℤ) ^ 95) :
    ∃ word : ℕ → ℕ → BitVec 32,
      elimination.kernels.factor.packed_residues cx conjugate K row a0 (basisOf M 180 cx r 3) chan_stride =
        (List.range (basisOf M 180 cx r 3).n_mod).flatMap (fun m =>
          (List.range (n_channels cx ((basisOf M 180 cx r 3).kind m))).map fun c =>
            ((((basisOf M 180 cx r 3).chan0 m + c : ℕ) : ℤ) * (chan_stride / 4), word m c)) ∧
      ∀ m < (basisOf M 180 cx r 2).n_mod, ∀ c < n_channels cx ((basisOf M 180 cx r 2).kind m), ∀ e < 4,
        ResidueByte ((basisOf M 180 cx r 2).modulus m)
          (residue_target cx ((basisOf M 180 cx r 2).kind m) (root90 cx r m) c
            (packedInt conjugate K row 0 (a0 + e)) (packedInt conjugate K row 1 (a0 + e)))
          (byte (word m c) e) :=
  elimination.kernels.factor.packed_residues.contract (chan_stride := chan_stride) (plan_fits3 M run).tables
    not_lowest

/-! ## The sum of the products -/

private lemma modEq_of_eq {n a b : ℤ} (h : a = b) : a ≡ b [ZMOD n] := h ▸ Int.ModEq.rfl

/-- **The accumulated bytes belong to the sum of the complex products.** `S`: the positions (chunk, place). `A`, `B`:
the integer parts of the two factors there (`B` with the conjugation and the signs already put in). -/
theorem products_good {cx : Bool} {res : ℤ → BitVec 8} {p chan_stride : ℤ} {basis : ModPlan} {root : ℕ → ℕ}
    {m v : ℕ} (p_range : 2 ≤ basis.modulus m ∧ basis.modulus m ≤ 256)
    (split : cx = true → basis.kind m = 1 → root m ^ 2 % basis.modulus m = basis.modulus m - 1)
    {J : ℕ} (J0 : 0 < J) {K : ℕ → ℕ} (length : ∀ q < J, 128 ∣ K q ∧ K q ≤ 131056)
    (A B : ℕ → ℕ → ℕ → ℤ) (ra rb : ℕ → ℕ → ℕ → BitVec 8) (before : ℕ → ℕ)
    (ha : ∀ q < J, ∀ k < K q, ∀ c < n_channels cx (basis.kind m), (ra q (basis.chan0 m + c) k).toInt ≡
      residue_target cx (basis.kind m) (root m) c (A q k 0) (A q k 1) [ZMOD basis.modulus m])
    (hb : ∀ q < J, ∀ k < K q, ∀ c < n_channels cx (basis.kind m), (rb q (basis.chan0 m + c) k).toInt ≡
      residue_target cx (basis.kind m) (root m) c (B q k 0) (B q k 1) [ZMOD basis.modulus m])
    (hres : ∀ c < n_channels cx (basis.kind m), (res (p + (basis.chan0 m + c : ℕ) * chan_stride + v)).toNat =
      accByte (basis.modulus m) (fun q k => (ra q (basis.chan0 m + c) k).toInt)
        (fun q k => (rb q (basis.chan0 m + c) k).toInt) K J (before c)) :
    BytesGood cx res p chan_stride basis root m v
      (∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q),
        (A q k 0 * B q k 0 - if cx then A q k 1 * B q k 1 else 0))
      (∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q),
        if cx then A q k 0 * B q k 1 + A q k 1 * B q k 0 else 0) := by
  set S : Finset (Σ _ : ℕ, ℕ) := (Finset.range J).sigma fun q => Finset.range (K q) with hS
  have sum : ∀ f : ℕ → ℕ → ℤ, ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q), f q k =
      ∑ t ∈ S, f t.1 t.2 := fun f => by rw [hS, Finset.sum_sigma]
  -- what one channel holds
  have chan : ∀ c < n_channels cx (basis.kind m),
      entry_byte res p chan_stride basis m c v < basis.modulus m ∧
      (entry_byte res p chan_stride basis m c v : ℤ) ≡
        ∑ t ∈ S, residue_target cx (basis.kind m) (root m) c (A t.1 t.2 0) (A t.1 t.2 1) *
          residue_target cx (basis.kind m) (root m) c (B t.1 t.2 0) (B t.1 t.2 1) [ZMOD basis.modulus m] := by
    intro c hc
    have acc := elimination.stored_forms.ResidueSum.accumulate.contract p_range
      (a := fun q k => (ra q (basis.chan0 m + c) k).toInt) (b := fun q k => (rb q (basis.chan0 m + c) k).toInt)
      (K := K) (J := J) J0 length (fun q k => byte_range _) (fun q k => byte_range _) (before c)
    obtain ⟨small, cong⟩ := acc
    have e : entry_byte res p chan_stride basis m c v =
        accByte (basis.modulus m) (fun q k => (ra q (basis.chan0 m + c) k).toInt)
          (fun q k => (rb q (basis.chan0 m + c) k).toInt) K J (before c) := hres c hc
    rw [e]
    refine ⟨small, cong.trans ?_⟩
    rw [sum fun q k => (ra q (basis.chan0 m + c) k).toInt * (rb q (basis.chan0 m + c) k).toInt]
    refine Int.ModEq.sum fun t ht => ?_
    rw [hS, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at ht
    exact (ha _ ht.1 _ ht.2 c hc).mul (hb _ ht.1 _ ht.2 c hc)
  refine ⟨fun c hc => (chan c hc).1, ?_, ?_, ?_⟩
  · intro hcx
    have h0 := (chan 0 (by simp [n_channels, hcx])).2
    rw [sum]
    refine h0.trans (modEq_of_eq (Finset.sum_congr rfl fun t _ => ?_))
    simp [residue_target, hcx]
  · intro hcx hk
    have n2 : n_channels cx (basis.kind m) = 2 := by simp [n_channels, hcx, hk]
    have h0 := (chan 0 (by omega)).2
    have h1 := (chan 1 (by omega)).2
    have root2 : (root m : ℤ) ^ 2 ≡ -1 [ZMOD basis.modulus m] := by
      have s := split hcx hk
      have t : (((root m ^ 2 : ℕ)) : ℤ) ≡ ((basis.modulus m - 1 : ℕ) : ℤ) [ZMOD basis.modulus m] := by
        unfold Int.ModEq
        rw [← Int.natCast_mod, ← Int.natCast_mod, s,
          Nat.mod_eq_of_lt (show basis.modulus m - 1 < basis.modulus m by omega)]
      rw [Nat.cast_pow, Nat.cast_sub (show 1 ≤ basis.modulus m by omega), Nat.cast_one] at t
      refine t.trans ?_
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    have kk := (elimination.stored_forms.ResidueSum.accumulate.kinds S (fun t => A t.1 t.2 0)
      (fun t => A t.1 t.2 1) (fun t => B t.1 t.2 0) (fun t => -B t.1 t.2 1)).1 (basis.modulus m) (root m) root2
    have t0 : ∀ a b : ℤ, residue_target cx (basis.kind m) (root m) 0 a b = a + root m * b := fun a b => by
      simp [residue_target, hcx, hk]
    have t1 : ∀ a b : ℤ, residue_target cx (basis.kind m) (root m) 1 a b = a - root m * b := fun a b => by
      simp [residue_target, hcx, hk]
    have X : ∑ t ∈ S, (A t.1 t.2 0 * B t.1 t.2 0 + A t.1 t.2 1 * -B t.1 t.2 1) =
        ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q),
          (A q k 0 * B q k 0 - if cx then A q k 1 * B q k 1 else 0) := by
      rw [sum]
      exact Finset.sum_congr rfl fun t _ => by rw [if_pos hcx]; ring
    have Y : ∑ t ∈ S, (A t.1 t.2 1 * B t.1 t.2 0 - A t.1 t.2 0 * -B t.1 t.2 1) =
        ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q),
          if cx then A q k 0 * B q k 1 + A q k 1 * B q k 0 else 0 := by
      rw [sum]
      exact Finset.sum_congr rfl fun t _ => by rw [if_pos hcx]; ring
    refine ⟨?_, ?_⟩
    · rw [← X, ← Y]
      refine h0.trans (Int.ModEq.trans (modEq_of_eq (Finset.sum_congr rfl fun t _ => ?_)) kk.1)
      rw [t0, t0]; ring
    · rw [← X, ← Y]
      refine h1.trans (Int.ModEq.trans (modEq_of_eq (Finset.sum_congr rfl fun t _ => ?_)) kk.2)
      rw [t1, t1]; ring
  · intro hcx hk
    have n3 : n_channels cx (basis.kind m) = 3 := by simp [n_channels, hcx, hk]
    have h0 := (chan 0 (by omega)).2
    have h1 := (chan 1 (by omega)).2
    have h2 := (chan 2 (by omega)).2
    have t0 : ∀ a b : ℤ, residue_target cx (basis.kind m) (root m) 0 a b = a := fun a b => by
      simp [residue_target, hcx, hk]
    have t1 : ∀ a b : ℤ, residue_target cx (basis.kind m) (root m) 1 a b = b := fun a b => by
      simp [residue_target, hcx, hk]
    have t2 : ∀ a b : ℤ, residue_target cx (basis.kind m) (root m) 2 a b = a + b := fun a b => by
      simp [residue_target, hcx, hk]
    simp only [t0] at h0
    simp only [t1] at h1
    simp only [t2] at h2
    have kk := elimination.stored_forms.ResidueSum.accumulate.kinds S (fun t => A t.1 t.2 0)
      (fun t => A t.1 t.2 1) (fun t => B t.1 t.2 0) (fun t => B t.1 t.2 1)
    refine ⟨?_, ?_⟩
    · refine Int.ModEq.symm ((h0.sub h1).trans (modEq_of_eq ?_))
      rw [kk.2.1, sum]
      exact Finset.sum_congr rfl fun t _ => by rw [if_pos hcx]
    · refine Int.ModEq.symm (((h2.sub h0).sub h1).trans (modEq_of_eq ?_))
      rw [kk.2.2, sum]
      exact Finset.sum_congr rfl fun t _ => by rw [if_pos hcx]

/-! ## One entry of the output block -/

/-- One entry of lines 809-814: the chunks `q < J` accumulated and `reconstruct`ed onto the old pair `V`, without
report. `ra q`, `rb q`: the bytes of the two factors of chunk `q` (channel, position), `K q` their padded length.
`A q k c`, `B q k c`: the integers of which they are residues (`packed_byte`, or `residues_of`; for `B` after
`negated_byte`). `res`, `p`, `chan_stride`, `n`, `v`: the block `ResidueSum.res` and the place of the entry in its
group of `reconstruct`. -/
def PackedEntry (M : ArithModel) (cx : Bool) (r : List (ℕ × ℕ)) (J : ℕ) (K : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → ℤ)
    (V W : DPair (parts cx)) : Prop :=
  let basis := basisOf M 180 cx r 2
  ∃ (n v : ℕ) (res : ℤ → BitVec 8) (p chan_stride : ℤ) (ra rb : ℕ → ℕ → ℕ → BitVec 8) (before : ℕ → ℕ → ℕ),
    n * parts cx ≤ 4 ∧ v < n ∧
    (∀ q < J, 128 ∣ K q ∧ K q ≤ 131056) ∧
    (∀ q < J, ∀ k < K q, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m), (ra q (basis.chan0 m + c) k).toInt ≡
      residue_target cx (basis.kind m) (root90 cx r m) c (A q k 0) (A q k 1) [ZMOD basis.modulus m]) ∧
    (∀ q < J, ∀ k < K q, ∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m), (rb q (basis.chan0 m + c) k).toInt ≡
      residue_target cx (basis.kind m) (root90 cx r m) c (B q k 0) (B q k 1) [ZMOD basis.modulus m]) ∧
    (∀ m < basis.n_mod, ∀ c < n_channels cx (basis.kind m),
      (res (p + (basis.chan0 m + c : ℕ) * chan_stride + v)).toNat =
        accByte (basis.modulus m) (fun q k => (ra q (basis.chan0 m + c) k).toInt)
          (fun q k => (rb q (basis.chan0 m + c) k).toInt) K J (before m c)) ∧
    ¬ (reconstruct M basis.n_digits cx n res p chan_stride basis 90 float64One.neg v
      (fun c => (V c).1) (fun c => (V c).2)).bad ∧
    W = fun c =>
      ((reconstruct M basis.n_digits cx n res p chan_stride basis 90 float64One.neg v (fun c => (V c).1)
          (fun c => (V c).2)).hi c,
       (reconstruct M basis.n_digits cx n res p chan_stride basis 90 float64One.neg v (fun c => (V c).1)
          (fun c => (V c).2)).lo c)

/-- The sum of the products of the integer rows. -/
def productSum (cx : Bool) (J : ℕ) (K : ℕ → ℕ) (A B : ℕ → ℕ → ℕ → ℤ) : ℂ :=
  ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q),
    (cval cx fun c => (A q k c : ℝ)) * cval cx fun c => (B q k c : ℝ)

/-- **The packed subtraction of one entry is a `ReconstructCall`** for `z = 2^-180` times the sum of the products. -/
theorem PackedEntry.reconstructCall {M : ArithModel} {cx : Bool} {r : List (ℕ × ℕ)}
    (run : r ∈ choose_moduli 180 cx) {J : ℕ} (J0 : 0 < J) {K : ℕ → ℕ} {A B : ℕ → ℕ → ℕ → ℤ}
    {V W : DPair (parts cx)} (h : PackedEntry M cx r J K A B V W) {z : ℂ}
    (hz : z * (2 : ℂ) ^ 180 = productSum cx J K A B) : ReconstructCall M cx z V W := by
  obtain ⟨n, v, res, p, chan_stride, ra, rb, before, size, vlt, length, ha, hb, hres, good, out⟩ := h
  have plan := plan_ok2 M run
  set X : ℤ := ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q),
    (A q k 0 * B q k 0 - if cx then A q k 1 * B q k 1 else 0) with hX
  set Y : ℤ := ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (K q),
    (if cx then A q k 0 * B q k 1 + A q k 1 * B q k 0 else 0) with hY
  have re : (productSum cx J K A B).re = (X : ℝ) := by
    unfold productSum
    rw [hX, Int.cast_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Int.cast_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases cx <;> simp [cval, Complex.mul_re]
  have im : (productSum cx J K A B).im = (Y : ℝ) := by
    unfold productSum
    rw [hY, Int.cast_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Int.cast_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases cx <;> simp [cval, Complex.mul_im]
  have two : (2 : ℂ) ^ 180 = (((2 : ℝ) ^ 180 : ℝ) : ℂ) := by norm_num
  rw [two] at hz
  refine ⟨(basisOf M 180 cx r 2).n_digits, 180, n, v, res, p, chan_stride, basisOf M 180 cx r 2, root90 cx r, X, Y,
    plan.tables, size, vlt, fun m hm => ?_, plan.L_range.1, plan.size_P, plan.prod, plan.quot, le_rfl, ?_, ?_,
    good, out⟩
  · exact products_good (plan.range m hm) (fun hc hk => plan.split hc m hm hk) J0 length
      A B ra rb (before m) (fun q hq k hk c hc => ha q hq k hk m hm c hc)
      (fun q hq k hk c hc => hb q hq k hk m hm c hc) (hres m hm)
  · rw [← re, ← hz, Complex.re_mul_ofReal]
  · rw [← im, ← hz, Complex.im_mul_ofReal]

/-! ## The field `sub` of a chunk -/

lemma sum_blocks {β : Type*} [AddCommMonoid β] (f : ℕ → β) (w J : ℕ) :
    ∑ c ∈ Finset.range (J * w), f c = ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range w, f (q * w + k) := by
  induction J with
  | zero => simp
  | succ J ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- **The field `sub` of `Callees`** for a chunk whose `sub` is the packed computation.

`F`: the factor of the front, `σ` the signs of the pivots, `i` the row, `w` the width of a chunk, `C.j0 = J w`.
`gridA`: the integers of chunk `q` of row `i` are `F` on the grid `2^-90`. `gridB`: those of the row of place `j`,
with the signs and the conjugation put in. `behindA`: behind the width the padded rows are 0.
Suppliers: `FactorStore` and `RowFeed` (which rows are handed over, read off the program), `negate_columns`,
`residues_of` or `pack_rows` (the grid). `rowi`, `rowj`: the invariant of the factor rows (`callees_sub`), from the
test of `q` (`factor.py:847`) in a run that passes it. -/
theorem packed_sub (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx)
    (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i Kt J w : ℕ) (C : RowChunk (parts cx)) (start : C.j0 = J * w)
    (signs : ∀ c, ‖σ c‖ ≤ 1) (inK : C.j0 ≤ Kt) (rowi : ∑ c ∈ Finset.range Kt, ‖F i c‖ ^ 2 ≤ 1)
    (rowj : ∀ j, ∑ c ∈ Finset.range Kt, ‖F (C.col j) c‖ ^ 2 ≤ 1)
    (K : ℕ → ℕ) (wide : ∀ q < J, w ≤ K q) (A : ℕ → ℕ → ℕ → ℤ) (B : Fin C.nj → ℕ → ℕ → ℕ → ℤ)
    (gridA : ∀ q < J, ∀ k < w, F i (q * w + k) = (cval cx fun c => (A q k c : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (gridB : ∀ j, ∀ q < J, ∀ k < w, σ (q * w + k) * conj (F (C.col j) (q * w + k)) =
      (cval cx fun c => (B j q k c : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (behindA : ∀ q < J, ∀ k, w ≤ k → k < K q → ∀ c, A q k c = 0)
    (sub : ∀ j V W, W ∈ C.sub j V → PackedEntry M cx r J K A (B j) V W) :
    0 < C.j0 → ∀ j V W, W ∈ C.sub j V → ∀ c,
      Sub1 (elimination.factor.part c (update_Z F F σ 0 C.j0 (i, C.col j))) (V c) (W c) := by
  refine callees_sub M cx F σ i Kt C signs inK rowi rowj fun pos j V W out => ?_
  have J0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [start, h, zero_mul] at pos; exact absurd pos (lt_irrefl 0)
    · exact h
  refine (sub j V W out).reconstructCall run J0 ?_
  unfold update_Z productSum
  dsimp only
  rw [← Finset.range_eq_Ico, start, sum_blocks, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq := Finset.mem_range.1 hq
  rw [Finset.sum_mul]
  have short : ∑ k ∈ Finset.range (K q), (cval cx fun c => (A q k c : ℝ)) * (cval cx fun c => (B j q k c : ℝ)) =
      ∑ k ∈ Finset.range w, (cval cx fun c => (A q k c : ℝ)) * (cval cx fun c => (B j q k c : ℝ)) := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 (wide q hq)) fun k hk hk' => ?_).symm
    have z : (cval cx fun c => (A q k c : ℝ)) = 0 := by
      have a := behindA q hq k (by simpa using hk') (Finset.mem_range.1 hk)
      apply Complex.ext <;> simp [cval, a]
    rw [z, zero_mul]
  rw [short]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have e : (2 : ℂ) ^ 180 = (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ)⁻¹ := by
    norm_num
  have ne : (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; positivity
  rw [gridA q hq k hk, mul_assoc (((cval cx fun c => (A q k c : ℝ))) * _), gridB j q hq k hk]
  generalize (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) = t at ne e ⊢
  generalize (cval cx fun c => (A q k c : ℝ)) = a
  generalize (cval cx fun c => (B j q k c : ℝ)) = b
  rw [e]
  calc a * t * (b * t) * (t⁻¹ * t⁻¹) = a * b * ((t * t⁻¹) * (t * t⁻¹)) := by ring
    _ = a * b := by rw [mul_inv_cancel₀ ne]; ring

/-! ## `schur_complement`: all chunks in one subtraction, the chunks of different widths -/

/-- The columns of the chunk `q`, if chunk `t` has the width `w t`, start here. -/
def chunkStart (w : ℕ → ℕ) (q : ℕ) : ℕ := ∑ t ∈ Finset.range q, w t

lemma sum_chunks {β : Type*} [AddCommMonoid β] (f : ℕ → β) (w : ℕ → ℕ) (J : ℕ) :
    ∑ c ∈ Finset.range (chunkStart w J), f c =
      ∑ q ∈ Finset.range J, ∑ k ∈ Finset.range (w q), f (chunkStart w q + k) := by
  induction J with
  | zero => simp [chunkStart]
  | succ J ih =>
    have e : chunkStart w (J + 1) = chunkStart w J + w J := Finset.sum_range_succ _ _
    rw [e, Finset.sum_range_add, Finset.sum_range_succ, ih]

/-- **The hypothesis `subtracts` of `PackedFront.schur_complement.contract`** (`Audit/elimination/factor.lean`) for
the packed computation: the entry `(i, j)`, all `J` chunks of pivots, chunk `q` of width `w q` (the last one may be
narrower), `K` pivots in all. `gridA`, `gridB`, `behindA` as in `packed_sub`, chunk by chunk. `rowi`, `rowj`: the
norms of the rows of the factor (conclusion 1 of `pivot_tiles` and `rows_of_x`). Which rows are handed to
`accumulate` (`factor.py` 1030-1057, with the column offset `x0 - q0`) is read off the program. -/
theorem packed_schur_sub (M : ArithModel) {cx : Bool} {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 cx)
    (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i j K J : ℕ) (J0 : 0 < J) (w Kq : ℕ → ℕ) (cover : K = chunkStart w J)
    (signs : ∀ c, ‖σ c‖ ≤ 1) (rowi : ∑ c ∈ Finset.range K, ‖F i c‖ ^ 2 ≤ 1)
    (rowj : ∑ c ∈ Finset.range K, ‖F j c‖ ^ 2 ≤ 1) (wide : ∀ q < J, w q ≤ Kq q) (A B : ℕ → ℕ → ℕ → ℤ)
    (gridA : ∀ q < J, ∀ k < w q,
      F i (chunkStart w q + k) = (cval cx fun c => (A q k c : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (gridB : ∀ q < J, ∀ k < w q, σ (chunkStart w q + k) * conj (F j (chunkStart w q + k)) =
      (cval cx fun c => (B q k c : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (behindA : ∀ q < J, ∀ k, w q ≤ k → k < Kq q → ∀ c, A q k c = 0)
    (sub : DPair (parts cx) → Prog (DPair (parts cx)))
    (packed : ∀ V W, W ∈ sub V → PackedEntry M cx r J Kq A B V W) :
    ∀ V W, W ∈ sub V → ∀ c, Sub1 (elimination.factor.part c (update_Z F F σ 0 K (i, j))) (V c) (W c) := by
  intro V W out c
  have z : update_Z F F σ 0 K (i, j) * (2 : ℂ) ^ 180 = productSum cx J Kq A B := by
    unfold update_Z productSum
    dsimp only
    rw [← Finset.range_eq_Ico, cover, sum_chunks, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq := Finset.mem_range.1 hq
    rw [Finset.sum_mul]
    have short : ∑ k ∈ Finset.range (Kq q), (cval cx fun c => (A q k c : ℝ)) * (cval cx fun c => (B q k c : ℝ)) =
        ∑ k ∈ Finset.range (w q), (cval cx fun c => (A q k c : ℝ)) * (cval cx fun c => (B q k c : ℝ)) := by
      refine (Finset.sum_subset (Finset.range_subset_range.2 (wide q hq)) fun k hk hk' => ?_).symm
      have z : (cval cx fun c => (A q k c : ℝ)) = 0 := by
        have a := behindA q hq k (by simpa using hk') (Finset.mem_range.1 hk)
        apply Complex.ext <;> simp [cval, a]
      rw [z, zero_mul]
    rw [short]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    have e : (2 : ℂ) ^ 180 = (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ)⁻¹ := by
      norm_num
    have ne : (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; positivity
    rw [gridA q hq k hk, mul_assoc (((cval cx fun c => (A q k c : ℝ))) * _), gridB q hq k hk]
    generalize (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) = t at ne e ⊢
    generalize (cval cx fun c => (A q k c : ℝ)) = a
    generalize (cval cx fun c => (B q k c : ℝ)) = b
    rw [e]
    calc a * t * (b * t) * (t⁻¹ * t⁻¹) = a * b * ((t * t⁻¹) * (t * t⁻¹)) := by ring
      _ = a * b := by rw [mul_inv_cancel₀ ne]; ring
  obtain ⟨L, B', n, v, res, p, chan_stride, basis, root, X, Y, tables, size, vlt, bytes, two, sizeP, prod, quot,
    bplan, hX, hY, good, rfl⟩ := (packed V W out).reconstructCall run J0 z
  exact elimination.factor.reconstruct_sub M (fun c => (V c).1) (fun c => (V c).2) tables size vlt bytes two sizeP
    prod quot bplan _ (elimination.factor.update_norm signs rowi rowj 0 K le_rfl) hX hY good c

end Common.GapSub

#print axioms Common.GapSub.packed_schur_sub
#print axioms Common.GapSub.packed_byte
#print axioms Common.GapSub.negated_byte
#print axioms Common.GapSub.products_good
#print axioms Common.GapSub.PackedEntry.reconstructCall
#print axioms Common.GapSub.packed_sub
