import Audit.Common.GapSubPacked
import Audit.Common.GapSubEntry
import Audit.Common.GapQuantGrid
import Audit.Common.SweepLinkCols

/-!
# The chunk theorems with `sub`, `SubParts` and `Quantised` supplied

`restChunk_callees_abs` and `tileChunk_callees_abs` (`SweepLinkRest.lean`, `SweepLinkCols.lean`, in the form with the
field `inT` of `RowChunk`) assume `SubParts sub`, `Quantised quant` and, for the first subtraction of a chunk behind
the first, `hsub0`. Here all three are supplied: `sub := crtSub` (`crt_tile`, `GapSubEntry.lean`), `quant := quantRun`
(`to_integers` with `residues_of`, `GapQuantGrid.lean`), `sub0 := packedSub` (the packed computation,
`GapSubPacked.lean`). `rest_chunk`, `tile_chunk`: all fields of `Callees` follow.

Not proved here: that the program calls these (the layouts, and which rows are handed to `accumulate`: `gridA`,
`gridB`, `behindA` are read off the program); that one factor `F` and one `σ` serve all rows and chunks of a front;
the sums over several cards.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators Matrix ComplexConjugate

namespace Common.GapSub

open Common.SweepLink
open arith.residue_product
open NSOrbit.Rnd2aDefs (ceilDiv)
open elimination.factor (DPair Sub1 update_Z Callees)

/-- The first subtraction of a chunk: the packed computation of the entry, place `c` of the row, with the integers
`A` of the row and `B c` of the row of place `c`. -/
def packedSub (M : ArithModel) (k : Kind) (r : List (ℕ × ℕ)) (J : ℕ) (Kq : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) {K : ℕ}
    (B : Fin K → ℕ → ℕ → ℕ → ℤ) : Fin K → DPair (dim k) → Prog (DPair (dim k)) := fun c V =>
  Prog.any fun W => PackedEntry M (complexKind k) r J Kq A (B c)
    (fun p => V (Fin.cast (parts_complexKind k) p)) (fun p => W (Fin.cast (parts_complexKind k) p))

/-- `packedSub` is the field `hsub0` of the chunk theorems. `rowi`, `rowj`: the norms of the rows of the factor in the
columns left of the chunk. `cover`: the chunks left of this one have the widths `w q`. -/
lemma packedSub_sub1 (M : ArithModel) (k : Kind) {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 (complexKind k))
    (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i j0 J : ℕ) (w Kq : ℕ → ℕ) (cover : j0 = chunkStart w J) (signs : ∀ c, ‖σ c‖ ≤ 1)
    (rowi : ∑ c ∈ Finset.range j0, ‖F i c‖ ^ 2 ≤ 1) {K : ℕ} (row : Fin K → ℕ)
    (rowj : ∀ c, ∑ d ∈ Finset.range j0, ‖F (row c) d‖ ^ 2 ≤ 1) (wide : ∀ q < J, w q ≤ Kq q)
    (A : ℕ → ℕ → ℕ → ℤ) (B : Fin K → ℕ → ℕ → ℕ → ℤ)
    (gridA : ∀ q < J, ∀ d < w q,
      F i (chunkStart w q + d) = (cval (complexKind k) fun p => (A q d p : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (gridB : ∀ c, ∀ q < J, ∀ d < w q, σ (chunkStart w q + d) * conj (F (row c) (chunkStart w q + d)) =
      (cval (complexKind k) fun p => (B c q d p : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (behindA : ∀ q < J, ∀ d, w q ≤ d → d < Kq q → ∀ p, A q d p = 0) (pos : 0 < j0) (c : Fin K) (V W : DPair (dim k))
    (out : W ∈ packedSub M k r J Kq A B c V) (n : Fin (dim k)) :
    Sub1 (elimination.factor.part n (update_Z F F σ 0 j0 (i, row c))) (V n) (W n) := by
  have J0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [cover, h] at pos; exact absurd pos (lt_irrefl 0)
    · exact h
  have h := packed_schur_sub M run F σ i (row c) j0 J J0 w Kq cover signs rowi (rowj c) wide A (B c) gridA
    (gridB c) behindA
    (fun V => Prog.any fun W => PackedEntry M (complexKind k) r J Kq A (B c) V W)
    (fun _ _ h => h) _ _ out (Fin.cast (parts_complexKind k).symm n)
  exact h

/-- **All fields of `Callees` for a chunk below the tile, with every called function given.** The remaining
hypotheses are those of `restChunk_callees_abs` about the call, and those of the packed computation. -/
theorem rest_chunk (M : ArithModel) (k : Kind) {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 (complexKind k))
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K x : ℕ) (K0 : 0 < K) (tile : K ≤ 8192) (rows : TileRows G0 K)
    (U0 : ℕ × ℕ → PairOf k) (R0 Rb0 : ℕ → Float64Val) (R0nn : ∀ y, NonNegOrInf (R0 y))
    (Rb0nn : ∀ y, NonNegOrInf (Rb0 y)) (xm : x < m) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i j0 : ℕ)
    (L : Fin K → DPair (dim k)) (J : ℕ) (w Kq : ℕ → ℕ) (cover : j0 = chunkStart w J) (signs : ∀ c, ‖σ c‖ ≤ 1)
    (rowi : ∑ c ∈ Finset.range j0, ‖F i c‖ ^ 2 ≤ 1)
    (rowj : ∀ c < K, ∑ d ∈ Finset.range j0, ‖F (j0 + c) d‖ ^ 2 ≤ 1) (wide : ∀ q < J, w q ≤ Kq q)
    (A : ℕ → ℕ → ℕ → ℤ) (B : Fin K → ℕ → ℕ → ℕ → ℤ)
    (gridA : ∀ q < J, ∀ d < w q,
      F i (chunkStart w q + d) = (cval (complexKind k) fun p => (A q d p : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (gridB : ∀ c : Fin K, ∀ q < J, ∀ d < w q,
      σ (chunkStart w q + d) * conj (F (j0 + c.val) (chunkStart w q + d)) =
        (cval (complexKind k) fun p => (B c q d p : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (behindA : ∀ q < J, ∀ d, w q ≤ d → d < Kq q → ∀ p, A q d p = 0) :
    Callees F σ i (restChunk M (crtSub M k) (absRect M) (quantRun M (complexKind k) r) cx G0 neg0 m K x U0 R0 Rb0 F σ
      i j0 (packedSub M k r J Kq A B) L) :=
  restChunk_callees_abs M (crtSub_parts M k) (quantRun_quantised_true M run) cx G0 neg0 m K x K0 tile rows U0 R0 Rb0
    R0nn Rb0nn xm F σ i j0 (packedSub M k r J Kq A B) L
    fun pos c V W out n => packedSub_sub1 M k run F σ i j0 J w Kq cover signs rowi (fun c => j0 + c.val)
      (fun c => rowj c.val c.isLt) wide A B gridA gridB behindA pos c V W out n

/-- **All fields of `Callees` for a row of the tile, with every called function given.** -/
theorem tile_chunk (M : ArithModel) (k : Kind) {r : List (ℕ × ℕ)} (run : r ∈ choose_moduli 180 (complexKind k))
    (cx : Bool) (K x : ℕ) (xK : x < K) (tile : K ≤ 8192) (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val)
    (R0nn : ∀ y, NonNegOrInf (R0 y)) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (j0 : ℕ) (inT : ℝ)
    (L : Fin (x + 1) → DPair (dim k)) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (rows : TileRows G0 K)
    (Ps : List (Pass k)) (few : (Ps.map fun P => ceilDiv P.m 16384).sum ≤ 2 ^ 22)
    (J : ℕ) (w Kq : ℕ → ℕ) (cover : j0 = chunkStart w J) (signs : ∀ c, ‖σ c‖ ≤ 1)
    (rowj : ∀ c ≤ x, ∑ d ∈ Finset.range j0, ‖F (j0 + c) d‖ ^ 2 ≤ 1) (wide : ∀ q < J, w q ≤ Kq q)
    (A : ℕ → ℕ → ℕ → ℤ) (B : Fin (x + 1) → ℕ → ℕ → ℕ → ℤ)
    (gridA : ∀ q < J, ∀ d < w q, F (j0 + x) (chunkStart w q + d) =
      (cval (complexKind k) fun p => (A q d p : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (gridB : ∀ c : Fin (x + 1), ∀ q < J, ∀ d < w q,
      σ (chunkStart w q + d) * conj (F (j0 + c.val) (chunkStart w q + d)) =
        (cval (complexKind k) fun p => (B c q d p : ℝ)) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ))
    (behindA : ∀ q < J, ∀ d, w q ≤ d → d < Kq q → ∀ p, A q d p = 0) :
    Callees F σ (j0 + x) (tileChunk M (crtSub M k) (absSame M) (absRect M) (quantRun M (complexKind k) r) cx K x U0 R0
      F σ j0 inT (packedSub M k r J Kq A B) L
      (colsRun (crtSub M k) (absRect M) (quantRun M (complexKind k) r) cx G0 neg0 K x R0 Ps)
      (Ps.map Pass.amount).sum) :=
  tileChunk_callees_abs M (crtSub_parts M k) (quantRun_quantised_true M run) cx K x xK tile U0 R0 R0nn F σ j0 inT
    (packedSub M k r J Kq A B) L
    (fun pos c V W out n => packedSub_sub1 M k run F σ (j0 + x) j0 J w Kq cover signs (rowj x le_rfl)
      (fun c => j0 + c.val) (fun c => rowj c.val (Nat.lt_succ_iff.1 c.isLt)) wide A B gridA gridB behindA pos c V W
      out n)
    G0 neg0 rows Ps few

end Common.GapSub

#print axioms Common.GapSub.rest_chunk
#print axioms Common.GapSub.tile_chunk
