import Audit.Common.SweepLinkTile

/-!
# The column sums of a tile row, `Callees` for every row of the tile, and examples

See `Audit/Common/SweepLinkTile.lean`. `cols_callees`: the field `columns` for the passes below the tile. `cols` is the
sum over the passes on the rows below the tile on one card; the sum over several cards is not modelled.
`tileChunk_callees`, `tileChunk_callees_abs`: all fields of `Callees` for every row of the tile. `tileElim_mem`: every
run on the tile is kept. `eliminate_first_exists`: a run exists.
The examples at the end: the hypotheses of `restChunk_callees` and of `tileChunk_callees` hold together, for the wrapper
of `abs_sums`, and `elim` has a result; `pivot_tiles.contract` applies to a `2 × 2` tile with an entry below the
diagonal; `rows_of_x.contract` applies to a row of `R` with two chunks.
Not here: the field `sub`, which stays a hypothesis (`elimination.packed_front.callees_sub` in `PackedFront.lean` gives
it from the calls of `reconstruct` and the row norms; not linked), and a theorem that every run of the passes of
`colsRun` is kept for some list of amounts.
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open arith.kernels.front_kernels
open Common.AbsSumsUpper
open arith.front (places mem_places Subtracted)
open elimination.stored_forms (SUM_FACTOR)
open scoped BigOperators ComplexConjugate

namespace Common.SweepLink

/-! ## The column sums `cols` of a tile row -/

/-- One pass on rows below the tile: the number of rows, their pairs, and the exact amount of the column of the row. -/
structure Pass (k : Kind) where
  m : ℕ
  V : ℕ × ℕ → PairOf k
  amount : ℝ

/-- `r_i` of the tile row `x` through the passes below the tile (`factor.py:839`: `rC = self.r[j0:j1]`), each kept if
its column `x` sums to the amount of the pass. -/
noncomputable def colsRun {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (K x : ℕ) (R0 : ℕ → Float64Val) :
    List (Pass k) → Float64Val → Prog Float64Val
  | [], r => pure r
  | P :: Ps, r => do
    Prog.require (NonNegOrInf r)
    let t ← eliminate_rest sub absR quant cx G0 neg0 P.m K
      { dense_zero P.V with rC := fun y => if y = x then r else R0 y }
    Prog.require (gain (places 0 K 0 P.m false) (fun p => p.2 = x) t.1.work = P.amount)
    colsRun sub absR quant cx G0 neg0 K x R0 Ps (t.1.rC x)

/-- `Callees.columns` for `colsRun`. -/
theorem cols_spec {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : OneSub sub) (habr : AbsRect NumOf.size NumOf.IsFin absR) (hup : AbsRectUp NumOf.size 18 323 absR)
    (hq : Quantised (fun _ => True) quant) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (K x : ℕ) (K0 : 0 < K)
    (rows : TileRows G0 K) (R0 : ℕ → Float64Val) (R0nn : ∀ y, NonNegOrInf (R0 y)) :
    ∀ (Ps : List (Pass k)) (r r' : Float64Val), r' ∈ colsRun sub absR quant cx G0 neg0 K x R0 Ps r →
      (r'.IsFin → r.IsFin) ∧ ∀ n a S, Low n 0 S r → Up a S r →
        Low n 0 (S + (Ps.map Pass.amount).sum) r' ∧
        Up (a + (Ps.map fun P => ceilDiv P.m 16384).sum * 323) (S + (Ps.map Pass.amount).sum) r'
  | [], r, r', h => by
      have e : r' = r := Prog.mem_pure.1 h
      subst e
      refine ⟨fun f => f, fun n a S low up => ?_⟩
      simpa using And.intro low up
  | P :: Ps, r, r', h => by
      unfold colsRun at h
      obtain ⟨_, rnn, t, ht, _, am, rest⟩ := h
      set s : DenseState k := { dense_zero P.V with rC := fun y => if y = x then r else R0 y } with hs
      have start : SumsStart s := by
        refine ⟨fun _ => nonNegOrInf_zero, fun _ => nonNegOrInf_zero, fun y => ?_⟩
        change NonNegOrInf (if y = x then r else R0 y)
        split
        · exact rnn
        · exact R0nn y
      have rC : s.rC x = r := by
        change (if x = x then r else R0 x) = r
        rw [if_pos rfl]
      have run := rest_run hsub habr hq cx G0 neg0 P.m K K0 rows s t ht
      obtain ⟨-, S'⟩ := run.1.sums start
      have g := S'.gC rfl x
      rw [rC, am] at g
      have am0 : 0 ≤ P.amount := am ▸ gain_nonneg _ _ _
      obtain ⟨f', h'⟩ := cols_spec hsub habr hup hq cx G0 neg0 K x K0 rows R0 R0nn Ps _ _ rest
      refine ⟨fun f => (g.2 (f' f)).1, fun n a S low up => ?_⟩
      have l1 := low_gain low am0 g
      have u1 : Up (a + ceilDiv P.m 16384 * 323) (S + P.amount) (t.1.rC x) := by
        have c := col_sums_up sub absR quant hup cx G0 neg0 P.m K K0 s start t ht x a S low.2.1
          (by rw [rC]; exact up)
        rwa [am] at c
      obtain ⟨l2, u2⟩ := h' n _ _ l1 u1
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← add_assoc S]
      exact ⟨l2, u2.mono (by rw [add_mul]; omega) l2.2.1⟩

/-- The hypothesis `hcols` of `tile_fields` for `colsRun`. `few`: the number of strips of at most 16384 rows below the
tile (a front has far fewer than `2^22` rows). -/
theorem cols_callees {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : OneSub sub) (habr : AbsRect NumOf.size NumOf.IsFin absR) (hup : AbsRectUp NumOf.size 18 323 absR)
    (hq : Quantised (fun _ => True) quant) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (K x : ℕ) (K0 : 0 < K)
    (rows : TileRows G0 K) (R0 : ℕ → Float64Val) (R0nn : ∀ y, NonNegOrInf (R0 y)) (Ps : List (Pass k))
    (few : (Ps.map fun P => ceilDiv P.m 16384).sum ≤ 2 ^ 22) (r r' : Float64Val)
    (h : r' ∈ colsRun sub absR quant cx G0 neg0 K x R0 Ps r) :
    (r'.IsFin → r.IsFin) ∧ ∀ n a S, Low n 0 S r → Up a S r →
      Low n 0 (S + (Ps.map Pass.amount).sum) r' ∧ Up (a + 2 ^ 31) (S + (Ps.map Pass.amount).sum) r' := by
  obtain ⟨f, g⟩ := cols_spec hsub habr hup hq cx G0 neg0 K x K0 rows R0 R0nn Ps r r' h
  refine ⟨f, fun n a S low up => ?_⟩
  obtain ⟨l, p⟩ := g n a S low up
  exact ⟨l, p.mono (by omega) l.2.1⟩

/-- **All fields of `Callees` for every row `x` of the tile** (`sub` by the hypothesis `hsub0`), with `cols` the passes
below the tile. Suppliers: as in `tile_fields`; `G0`, `neg0`: the factor of the tile and its signs, `rows`
(`tile_rows_norm`); `Ps`, `few`: the passes below the tile. -/
theorem tileChunk_callees (M : ArithModel) {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : SubParts sub) (habs : AbsSame NumOf.size NumOf.IsFin absS) (habr : AbsRect NumOf.size NumOf.IsFin absR)
    (hsame : AbsSameUp NumOf.size 75 absS) (hrect : AbsRectUp NumOf.size 18 323 absR)
    (hq : Quantised (fun _ => True) quant) (cx : Bool) (K x : ℕ) (xK : x < K) (tile : K ≤ 8192)
    (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (R0nn : ∀ y, NonNegOrInf (R0 y)) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ)
    (j0 : ℕ) (inT : ℝ) (sub0 : Fin (x + 1) → DPair (dim k) → Prog (DPair (dim k)))
    (L : Fin (x + 1) → DPair (dim k))
    (hsub0 : 0 < j0 → ∀ c : Fin (x + 1), ∀ V, ∀ W ∈ sub0 c V, ∀ n : Fin (dim k),
      Sub1 (part n (update_Z F F σ 0 j0 (j0 + x, j0 + c.val))) (V n) (W n))
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (rows : TileRows G0 K) (Ps : List (Pass k))
    (few : (Ps.map fun P => ceilDiv P.m 16384).sum ≤ 2 ^ 22) :
    Callees F σ (j0 + x) (tileChunk M sub absS absR quant cx K x U0 R0 F σ j0 inT sub0 L
      (colsRun sub absR quant cx G0 neg0 K x R0 Ps) (Ps.map Pass.amount).sum) :=
  tile_fields M hsub habs habr hsame hrect hq cx K x xK tile U0 R0 R0nn F σ j0 inT sub0 L _ _ hsub0
    fun r r' h => cols_callees hsub.1 habr hrect hq cx G0 neg0 K x (by omega) rows R0 R0nn Ps few r r' h

/-- The same with the wrapper of `abs_sums` in place of the four contracts of `abs_sums`. -/
theorem tileChunk_callees_abs (M : ArithModel) {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : SubParts sub) (hq : Quantised (fun _ => True) quant) (cx : Bool) (K x : ℕ) (xK : x < K) (tile : K ≤ 8192)
    (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (R0nn : ∀ y, NonNegOrInf (R0 y)) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ)
    (j0 : ℕ) (inT : ℝ) (sub0 : Fin (x + 1) → DPair (dim k) → Prog (DPair (dim k)))
    (L : Fin (x + 1) → DPair (dim k))
    (hsub0 : 0 < j0 → ∀ c : Fin (x + 1), ∀ V, ∀ W ∈ sub0 c V, ∀ n : Fin (dim k),
      Sub1 (part n (update_Z F F σ 0 j0 (j0 + x, j0 + c.val))) (V n) (W n))
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (rows : TileRows G0 K) (Ps : List (Pass k))
    (few : (Ps.map fun P => ceilDiv P.m 16384).sum ≤ 2 ^ 22) :
    Callees F σ (j0 + x) (tileChunk M sub (absSame M) (absRect M) quant cx K x U0 R0 F σ j0 inT sub0 L
      (colsRun sub (absRect M) quant cx G0 neg0 K x R0 Ps) (Ps.map Pass.amount).sum) :=
  tileChunk_callees M hsub (absSame_spec M k) (absRect_spec M k) (kernelSame_up M (absSame_kernel M k))
    (kernelRect_up M (absRect_kernel M k)) hq cx K x xK tile U0 R0 R0nn F σ j0 inT sub0 L hsub0 G0 neg0 rows Ps few

/-- **Every run is kept**: for any factor `F0` and signs `σ0` of the earlier columns there are `F` and `σ` that agree
with them there, and `inT`, with which `tileElim` returns what the run left in the row. -/
theorem tileElim_mem (M : ArithModel) {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (cx : Bool) (K x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (j0 : ℕ) (F0 : ℕ → ℕ → ℂ) (σ0 : ℕ → ℂ)
    (V : Fin (x + 1) → DPair (dim k)) (r q : Float64Val) (rnn : NonNegOrInf r) (t : DenseState k × ℕ)
    (ht : t ∈ eliminate_first sub absS absR quant cx K (tileState x U0 R0 r V)) :
    ∃ (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (inT : ℝ), (∀ a b, b < j0 → F a b = F0 a b) ∧ (∀ a < j0, σ a = σ0 a) ∧
      (⟨fun c => toD (t.1.work (x, c.val)), t.1.rD x,
        (t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero, t.2⟩ : Elim (dim k) (x + 1))
        ∈ tileElim M sub absS absR quant cx K x U0 R0 F σ j0 inT V r q := by
  refine ⟨fun a b => if b < j0 then F0 a b else t.1.F (a - j0) (b - j0),
    fun a => if a < j0 then σ0 a else signOf t.1.neg (a - j0), colIn K x t.1.work, fun a b h => if_pos h,
    fun a h => if_pos h, (), rnn, t, ht, (), ⟨fun c _ n _ => ?_, fun n _ => ?_, rfl⟩, rfl⟩
  · dsimp only
    rw [if_neg (by omega : ¬ j0 + n < j0), Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  · dsimp only
    rw [if_neg (by omega : ¬ j0 + n < j0), Nat.add_sub_cancel_left]

/-- A run of one block on the tile exists, with the wrapper of `abs_sums`, the candidate 0 and any subtraction `sub`
that answers for `Z = 0` on the pairs of the state: at most 512 columns. -/
theorem first_block_exists (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (cx : Bool) (K : ℕ)
    (K0 : 0 < K) (K1 : K ≤ 512) (s : DenseState k) (hs : ∀ p, ∃ W, W ∈ sub 0 (s.work p)) :
    ∃ t, t ∈ eliminate_first sub (absSame M) (absRect M) zeroQuant cx K s := by
  have leaf : ∃ t, t ∈ dense_leaf sub (absSame M) (absRect M) zeroQuant K 0 K s := by
    unfold dense_leaf
    refine Prog.exists_bind ?_ fun d _ => Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
    · unfold _Sweep.diagonal
      refine Prog.exists_bind ⟨0, Nat.zero_le _⟩ fun n _ => Prog.exists_bind (Prog.exists_pure _) fun q hq => ?_
      obtain rfl := Prog.mem_pure.1 hq
      refine Prog.exists_bind (Prog.exists_each fun p => ?_) fun W _ => ?_
      · dsimp only
        split
        · have z : update_Z (fun i c => if c ∈ Finset.Ico 0 K then (if i ∈ Finset.Ico 0 K then (0 : ℂ) else 0)
                else s.F i c)
              (fun i c => if c ∈ Finset.Ico 0 K then (if i ∈ Finset.Ico 0 K then (0 : ℂ) else 0) else s.F i c)
              (signOf fun c => if c ∈ Finset.Ico 0 K then decide (K - n ≤ c) else s.neg c) 0 K p = 0 := by
            unfold update_Z
            refine Finset.sum_eq_zero fun c hc => ?_
            have h0 : ∀ i, (if c ∈ Finset.Ico 0 K then (if i ∈ Finset.Ico 0 K then (0 : ℂ) else 0)
                else s.F i c) = 0 := fun i => by
              rw [if_pos (Finset.mem_Ico.2 (Finset.mem_Ico.1 hc))]
              split <;> rfl
            dsimp only
            rw [h0, zero_mul, zero_mul]
          exact (congrArg (fun Z => ∃ W, W ∈ sub Z (s.work p)) z).mpr (hs p)
        · exact Prog.exists_pure _
      · refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
        unfold absSame
        refine Prog.exists_bind (wrapper_exists M true true _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (fun _ => ⟨rfl, rfl⟩)) fun _ _ => Prog.exists_pure _
    · rw [if_neg (lt_irrefl K)]
      exact Prog.exists_pure _
  obtain ⟨t, ht⟩ := leaf
  refine ⟨(t, 1), ?_⟩
  unfold eliminate_first _Sweep.recurse
  rw [dif_pos (show K - 0 ≤ 512 by omega)]
  exact ⟨t, ht, rfl⟩

/-- **A run on the tile exists**, with the wrapper of `abs_sums`: one block. -/
theorem eliminate_first_exists (M : ArithModel) (k : Kind) (cx : Bool) (K x : ℕ) (K0 : 0 < K) (K1 : K ≤ 512) :
    ∃ t, t ∈ eliminate_first (zeroSub k) (absSame M) (absRect M) zeroQuant cx K
      (tileState x (fun _ => zeroPair k) (fun _ => float64Zero) float64Zero
        (fun _ _ => (float64Zero, float64Zero))) := by
  refine first_block_exists M (zeroSub k) cx K K0 K1 _ fun p => ⟨zeroPair k, rfl, ?_, rfl⟩
  change (if h : p.1 = x ∧ p.2 < x + 1 then fromD (fun _ => (float64Zero, float64Zero)) else zeroPair k) = _
  split <;> rfl

/-- What a run of one block on the tile does, with the candidate 0 and a subtraction that changes nothing: the pairs
stay, the one norm added to `q` is 0 and the returned number is 1. -/
theorem first_keeps {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)} (keep : ∀ Z V, ∀ W ∈ sub Z V, W = V)
    {absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    (cx : Bool) (K : ℕ) (K1 : K ≤ 512) (s : DenseState k) (t : DenseState k × ℕ)
    (ht : t ∈ eliminate_first sub absS absR zeroQuant cx K s) :
    t.1.work = s.work ∧ (∀ x < K, t.1.sq x = s.sq x ++ [float64Zero]) ∧ t.2 = 1 := by
  unfold eliminate_first _Sweep.recurse at ht
  rw [dif_pos (show K - 0 ≤ 512 by omega)] at ht
  obtain ⟨t', ht', e⟩ := ht
  obtain rfl : t = (t', 1) := e
  unfold dense_leaf at ht'
  obtain ⟨d, hd, v, hv, e⟩ := ht'
  obtain rfl := Prog.mem_pure.1 e
  rw [if_neg (lt_irrefl K)] at hv
  obtain rfl := Prog.mem_pure.1 hv
  unfold _Sweep.diagonal at hd
  obtain ⟨n, -, q, hq, W, hW, a, -, e⟩ := hd
  obtain rfl := Prog.mem_pure.1 hq
  obtain rfl := Prog.mem_pure.1 e
  refine ⟨funext fun p => ?_, fun x hx => ?_, rfl⟩
  · have h := hW p
    dsimp only at h
    split at h
    · exact keep _ _ _ h
    · exact Prog.mem_pure.1 h
  · have i : x ∈ Finset.Ico 0 K := Finset.mem_Ico.2 ⟨Nat.zero_le _, hx⟩
    change (if x ∈ Finset.Ico 0 K then s.sq x ++ [float64Zero] else s.sq x) = _
    rw [if_pos i]

/-! ## Data for the examples: the number `1/2`, a subtraction of 0, the zeros -/

/-- The number `1/2`. -/
noncomputable def half : Float64Val :=
  .finite ((2 : ℝ) ^ (-1 : ℤ)) (isFloat64_zpow (by norm_num) (by norm_num))

lemma abs_half : |half.val| = (2 : ℝ) ^ (-1 : ℤ) :=
  abs_of_nonneg (by change (0 : ℝ) ≤ 2 ^ (-1 : ℤ); positivity)

/-- The tile: 0 but `1/2` at the place `(1, 0)`. -/
noncomputable def ceU : ℕ × ℕ → PairOf .real :=
  fun p => ⟨if p = (1, 0) then half else float64Zero, float64Zero⟩

/-- A subtraction of 0, which changes nothing. -/
def ceSub (Z : ℂ) (V : PairOf .real) : Prog (PairOf .real) :=
  Prog.any fun W => Z = 0 ∧ W = V ∧ (V.lo : Float64Val) = float64Zero

lemma ceSub_keeps : ∀ Z V, ∀ W ∈ ceSub Z V, W = V := fun _ _ _ h => h.2.1

/-- A pair with the low word 0 stays when 0 is subtracted. -/
lemma sub1_stays (v : Float64Val × Float64Val) (lo : v.2 = float64Zero) : Sub1 0 v v := by
  obtain ⟨h, l⟩ := v
  change l = float64Zero at lo
  subst lo
  refine ⟨fun f => ⟨f, trivial, trivial, ?_, ?_⟩, fun _ e => e⟩
  · change |h.val + float64Zero.val - (h.val + float64Zero.val - 0)| ≤
      6 / 5 * u ^ 2 * |h.val| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 * |(0 : ℝ)| + |h.val| + |float64Zero.val|)
    rw [sub_zero, sub_self, abs_zero]
    positivity
  · change |float64Zero.val| ≤ u * |h.val|
    rw [val_float64Zero, abs_zero]
    exact mul_nonneg u_nonneg (abs_nonneg _)

lemma ceSub_parts : SubParts ceSub := by
  refine ⟨fun Z V _ W hW => ?_, fun Z V _ W hW c => ?_⟩
  · obtain ⟨rfl, rfl, lo⟩ := hW
    obtain ⟨h, l⟩ := W
    change Float64Val at h l
    change l = float64Zero at lo
    subst lo
    have small : |float64Zero.val| ≤ u * |h.val| := by
      rw [val_float64Zero, abs_zero]
      exact mul_nonneg u_nonneg (abs_nonneg _)
    refine ⟨fun _ => ⟨trivial, small⟩, fun f => ⟨⟨f, ?_⟩, ?_⟩⟩
    · exact (trivial : float64Zero.IsFin)
    · rw [sub_zero, sub_self]
      have z : abs1 (0 : ℂ) = 0 := by simp [abs1]
      rw [z]
      have := NumOf.size_nonneg (k := .real) h
      have := NumOf.size_nonneg (k := .real) float64Zero
      positivity
  · obtain ⟨rfl, rfl, lo⟩ := hW
    obtain ⟨h, l⟩ := W
    change Float64Val at h l
    change l = float64Zero at lo
    subst lo
    have p : part c (0 : ℂ) = 0 := by unfold part; split <;> simp
    rw [p]
    exact sub1_stays (h, float64Zero) rfl

lemma zero_add_rn (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero :=
  dense_ex_add M _ _ _ isFin_float64Zero isFin_float64Zero isFin_float64Zero (by rw [val_float64Zero, zero_add])

lemma zero_mul_rn (M : ArithModel) (y : Float64Val) (f : y.IsFin) : M.mul_rn float64Zero y = float64Zero :=
  dense_ex_mul M _ _ _ isFin_float64Zero f isFin_float64Zero (by rw [val_float64Zero, zero_mul])

/-- The norm test on `q = 0` passes. -/
lemma zero_q_test (M : ArithModel) : Float64Val.le (M.mul_rn float64Zero SUM_FACTOR) (lit M (4 ^ 90)) := by
  rw [zero_mul_rn M SUM_FACTOR trivial]
  have four : IsFloat64 ((4 : ℝ) ^ 90) := by
    have e : (4 : ℝ) ^ 90 = (2 : ℝ) ^ (180 : ℤ) := by norm_num
    rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have l4 : lit M (4 ^ 90) = .finite (4 ^ 90) four := roundRNVal_eq_self M four
  rw [l4]
  change (0 : ℝ) ≤ 4 ^ 90
  positivity

/-- `0 + 0` has the sum 0 and the error 0. -/
lemma two_sum_zero (M : ArithModel) :
    arith.kernels.exact_arith.sum_exact M float64Zero float64Zero = (float64Zero, float64Zero) := by
  obtain ⟨s, e, h⟩ : ∃ s e, arith.kernels.exact_arith.sum_exact M float64Zero float64Zero = (s, e) := ⟨_, _, rfl⟩
  obtain rfl : s = float64Zero := by rw [(arith.kernels.exact_arith.sum_exact.contract M h).1, zero_add_rn]
  obtain ⟨-, -, c2, -, c3⟩ := arith.kernels.exact_arith.sum_exact.contract M h
  have fe : e.IsFin := c3 trivial (by rw [val_float64Zero, abs_zero]; exact omegaMax_pos)
  have e0 := (c2 fe).2.1
  rw [val_float64Zero, zero_add, zero_add] at e0
  obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin fe
  obtain rfl : v = 0 := e0
  rw [h]; rfl

/-- Line 796 on the pair 0 with the shift 0: the pair 0 is a result. -/
lemma shiftEntry_zero (M : ArithModel) (d : ℕ) :
    (fun _ => (float64Zero, float64Zero) : DPair d) ∈
      shiftEntry M float64Zero (fun _ => (float64Zero, float64Zero)) := by
  have down : add_rd M float64Zero float64Zero = float64Zero := by
    have c := (add_rd.contract M (x := float64Zero) (y := float64Zero) rfl).2.2.2.2 trivial trivial
      (by rw [val_float64Zero, add_zero]; exact neg_nonpos.2 omegaMax_nonneg)
    obtain ⟨f, le, ge⟩ := c
    have g := ge 0 isFloat64_zero (by rw [val_float64Zero, add_zero])
    rw [val_float64Zero, add_zero] at le
    obtain ⟨v, hv, e⟩ := exists_finite_of_isFin f
    rw [e] at le g ⊢
    obtain rfl : v = 0 := le_antisymm le g
    rfl
  have minus : M.mul_rn float64One.neg float64Zero = float64Zero :=
    dense_ex_mul M _ _ _ trivial isFin_float64Zero isFin_float64Zero (by rw [val_float64Zero, mul_zero])
  have run : ∀ (hi lo ld p : ℤ) (n blocks : ℕ), (fun _ => float64Zero) ∈
      diag_add_kernel M hi lo ld n (some p) float64Zero float64One.neg blocks (fun _ => float64Zero) := by
    intro hi lo ld p n blocks
    have zeros : ∀ (i : ℕ), ∀ w ∈ diag_add_thread M hi lo ld n (some p) float64Zero float64One.neg
        (fun _ => float64Zero) i, w.2 = float64Zero := by
      intro i w hw
      unfold diag_add_thread at hw
      split_ifs at hw with h
      · simp only [Option.elim, minus, two_sum_zero, down, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> rfl
      · exact absurd hw List.not_mem_nil
    rw [diag_add_kernel_def]
    refine ⟨fun _ _ => float64Zero, fun _ _ => Or.inl rfl, fun a => ?_⟩
    by_cases h : ∃ t : Fin blocks × Fin 128, ∃ v, (a, v) ∈ diag_add_thread M hi lo ld n (some p) float64Zero
        float64One.neg (fun _ => float64Zero) (t.1.val * 128 + t.2.val)
    · obtain ⟨t, v, hv⟩ := h
      have e : v = float64Zero := zeros _ _ hv
      subst e
      exact Or.inl ⟨t, hv⟩
    · exact Or.inr ⟨rfl, fun t v hv => h ⟨t, v, hv⟩⟩
  have gathered : ∀ (c : ℕ),
      (if h : c < d then ((fun _ => (float64Zero, float64Zero) : DPair d) ⟨c, h⟩).1 else float64Zero)
        = float64Zero := fun c => by
    split <;> rfl
  unfold shiftEntry PackedFront.diag_shift
  simp only [gathered, ite_self]
  refine Prog.mem_bind.2 ⟨(fun _ _ _ => float64Zero, fun _ _ _ => float64Zero),
    Prog.mem_bind.2 ⟨fun _ => float64Zero, run _ _ _ _ _ _, ?_⟩, rfl⟩
  simp only [ite_self]
  rfl

/-! ## The hypotheses hold together -/

/-- A chunk below the tile with `Callees` and with a result of `elim`. -/
theorem rest_example (M : ArithModel) :
    ∃ (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ),
      let C := restChunk M (zeroSub .real) (absRect M) zeroQuant false (fun _ _ => 0) (fun _ => false) 1 1 0
        (fun _ => zeroPair .real) (fun _ => float64Zero) (fun _ => float64Zero) F σ 1 0 (fun _ V => pure V)
        (fun _ _ => (float64Zero, float64Zero))
      Callees F σ 1 C ∧ ∃ o, o ∈ C.elim (fun _ _ => (float64Zero, float64Zero)) float64Zero float64Zero := by
  obtain ⟨t, ht⟩ := eliminate_rest_exists M .real false (fun _ _ => 0) (fun _ => false) 1 1 0 Nat.one_pos
    (by norm_num) Nat.one_pos (by norm_num)
  obtain ⟨F, σ, -, -, ho⟩ := restElim_mem M false (fun _ _ => 0) (fun _ => false) 1 1 0 (fun _ => zeroPair .real)
    (fun _ => float64Zero) (fun _ => float64Zero) 1 0 (by norm_num) (fun _ _ => 0) (fun _ => 1)
    (fun _ _ => (float64Zero, float64Zero)) float64Zero float64Zero nonNegOrInf_zero t ht
  exact ⟨F, σ, restChunk_callees_abs M (zeroSub_parts .real) zeroQuant_spec false (fun _ _ => 0) (fun _ => false) 1 1 0
    Nat.one_pos (by norm_num) (fun a b _ _ _ _ j => by simp) _ _ _ (fun _ => nonNegOrInf_zero)
    (fun _ => nonNegOrInf_zero) Nat.one_pos F σ 1 0 _ _ (fun h => absurd h (lt_irrefl 0)), _, ho⟩

/-- A tile chunk with `Callees` and with a result of `elim`. -/
theorem tile_example (M : ArithModel) :
    ∃ (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (inT : ℝ),
      let C := tileChunk M (zeroSub .real) (absSame M) (absRect M) zeroQuant false 1 0 (fun _ => zeroPair .real)
        (fun _ => float64Zero) F σ 0 inT (fun _ V => pure V) (fun _ _ => (float64Zero, float64Zero))
        (fun r => pure r) 0
      Callees F σ 0 C ∧ ∃ o, o ∈ C.elim (fun _ _ => (float64Zero, float64Zero)) float64Zero float64Zero := by
  obtain ⟨t, ht⟩ := eliminate_first_exists M .real false 1 0 Nat.one_pos (by norm_num)
  obtain ⟨F, σ, inT, -, -, ho⟩ := tileElim_mem M false 1 0 (fun _ => zeroPair .real) (fun _ => float64Zero) 0
    (fun _ _ => 0) (fun _ => 1) (fun _ _ => (float64Zero, float64Zero)) float64Zero float64Zero nonNegOrInf_zero t ht
  refine ⟨F, σ, inT, tile_fields M (zeroSub_parts .real) (absSame_spec M .real) (absRect_spec M .real)
    (kernelSame_up M (absSame_kernel M .real)) (kernelRect_up M (absRect_kernel M .real)) zeroQuant_spec false 1 0
    Nat.one_pos (by norm_num) _ _ (fun _ => nonNegOrInf_zero) F σ 0 inT _ _ _ 0 (fun h => absurd h (lt_irrefl 0))
    (fun r r' h => ?_), _, ho⟩
  have e : r' = r := Prog.mem_pure.1 h
  subst e
  refine ⟨fun f => f, fun n a S l p => ?_⟩
  rw [add_zero]
  exact ⟨l, p.mono (by omega) l.2.1⟩

/-! ## `pivot_tiles.contract` applies to a tile row with an entry below the diagonal -/

/-- A `2 × 2` real tile with the entry `1/2` below the diagonal, row 0: `inT = 1/2 ≠ 0`. There is a run of
`pivot_tiles`, `Callees` holds, and `pivot_tiles.contract` applies: the sum `r` of the row stands for `1/2`, the modulus
of the entry below the diagonal. -/
example (M : ArithModel) : ∃ (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (C : RowChunk (dim .real)) (t : RowSums)
    (res : List ((C : RowChunk (dim .real)) × (Fin C.nj → DPair (dim .real)))),
    C.inT = (2 : ℝ) ^ (-1 : ℤ) ∧ C.inT ≠ 0 ∧ Callees F σ 0 C ∧
    (t, res) ∈ PackedFront.pivot_tiles M float64Zero float64Zero [C] float64Zero float64Zero 0 ∧
    rowSum res = (2 : ℝ) ^ (-1 : ℤ) ∧ ∑ c ∈ Finset.range 2, ‖F 0 c‖ ^ 2 ≤ 1 ∧
    Low 1 0 ((2 : ℝ) ^ (-1 : ℤ)) t.r ∧ Up (2 ^ 32) ((2 : ℝ) ^ (-1 : ℤ)) t.r := by
  set V : Fin 1 → DPair (dim .real) := fun _ _ => (float64Zero, float64Zero) with hV
  set s : DenseState .real := tileState 0 ceU (fun _ => float64Zero) float64Zero V with hs
  have lo : ∀ p, ((s.work p).lo : Float64Val) = float64Zero := fun p => by
    change (((if h : p.1 = 0 ∧ p.2 < 0 + 1 then fromD (V ⟨p.2, h.2⟩) else ceU p) : PairOf .real).lo : Float64Val) = _
    split <;> rfl
  have work0 : s.work (0, 0) = fromD (V 0) := by
    change (if h : (0 : ℕ) = 0 ∧ (0 : ℕ) < 0 + 1 then fromD (V ⟨0, h.2⟩) else ceU (0, 0)) = _
    rw [dif_pos ⟨rfl, Nat.one_pos⟩]
  have work1 : s.work (1, 0) = ceU (1, 0) := by
    change (if h : (1 : ℕ) = 0 ∧ (0 : ℕ) < 0 + 1 then fromD (V ⟨0, h.2⟩) else ceU (1, 0)) = _
    rw [dif_neg (fun h => absurd h.1 one_ne_zero)]
  obtain ⟨t, ht⟩ := first_block_exists M ceSub false 2 (by norm_num) (by norm_num) s
    fun p => ⟨s.work p, rfl, rfl, lo p⟩
  obtain ⟨tw, tsq, -⟩ := first_keeps ceSub_keeps false 2 (by norm_num) s t ht
  set C : RowChunk (dim .real) := tileChunk M ceSub (absSame M) (absRect M) zeroQuant false 2 0 ceU
    (fun _ => float64Zero) t.1.F (signOf t.1.neg) 0 ((2 : ℝ) ^ (-1 : ℤ)) (fun _ W => pure W) V
    (colsRun ceSub (absRect M) zeroQuant false (fun _ _ => 0) (fun _ => false) 2 0 (fun _ => float64Zero) [])
    (([] : List (Pass .real)).map Pass.amount).sum with hC
  have callees : Callees t.1.F (signOf t.1.neg) 0 C :=
    tileChunk_callees_abs M ceSub_parts zeroQuant_spec false 2 0 (by norm_num) (by norm_num) ceU
      (fun _ => float64Zero) (fun _ => nonNegOrInf_zero) t.1.F (signOf t.1.neg) 0 ((2 : ℝ) ^ (-1 : ℤ))
      (fun _ W => pure W) V (fun h => absurd h (lt_irrefl 0)) (fun _ _ => 0) (fun _ => false)
      (fun a b _ _ _ _ j => by simp) [] (by simp)
  have col : colIn 2 0 t.1.work = (2 : ℝ) ^ (-1 : ℤ) := by
    unfold colIn
    rw [show Finset.Ico (0 + 1) 2 = {1} by decide, Finset.sum_singleton, tw, work1]
    change |(if ((1, 0) : ℕ × ℕ) = (1, 0) then half else float64Zero).val| = _
    rw [if_pos rfl, abs_half]
  set o : Elim (dim .real) (0 + 1) := ⟨fun c => toD (t.1.work (0, c.val)), t.1.rD 0,
    (t.1.sq 0).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero, t.2⟩ with ho_def
  have ho : o ∈ tileElim M ceSub (absSame M) (absRect M) zeroQuant false 2 0 ceU (fun _ => float64Zero) t.1.F
      (signOf t.1.neg) 0 ((2 : ℝ) ^ (-1 : ℤ)) V float64Zero float64Zero :=
    ⟨(), nonNegOrInf_zero, t, ht, (),
      ⟨fun c _ n _ => by rw [zero_add, zero_add], fun n _ => by rw [zero_add], col⟩, rfl⟩
  have oq : o.q = float64Zero := by
    change (t.1.sq 0).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero = _
    rw [tsq 0 (by norm_num)]
    change M.add_rn float64Zero (M.mul_rn float64Zero float64Zero) = _
    rw [zero_mul_rn M _ isFin_float64Zero, zero_add_rn]
  have shifted : ∀ j : Fin C.nj, V j ∈ (if C.diag = some j then
      shiftEntry M (M.add_rn float64Zero float64Zero) (C.loaded j) else pure (C.loaded j) :
        Prog (DPair (dim .real))) := fun j => by
    have d : C.diag = some j := congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    rw [if_pos d, zero_add_rn]
    exact shiftEntry_zero M _
  set t1 : RowSums := ⟨o.r, M.add_rn float64Zero o.q, max 0 (1 + o.rho)⟩ with ht1
  have chunk : (t1, o.W) ∈ PackedFront.pivot_tiles.chunk M (M.add_rn float64Zero float64Zero) C
      ⟨float64Zero, float64Zero, 0⟩ := by
    unfold PackedFront.pivot_tiles.chunk
    refine Prog.mem_bind.2 ⟨V, shifted, Prog.mem_bind.2 ⟨V, fun j => ?_,
      Prog.mem_bind.2 ⟨o, ho, Prog.mem_bind.2 ⟨o.r, rfl, rfl⟩⟩⟩⟩
    beta_reduce
    rw [if_neg (show ¬ 0 < C.j0 from lt_irrefl 0)]
    exact rfl
  have q0 : t1.q = float64Zero := by
    change M.add_rn float64Zero o.q = _
    rw [oq, zero_add_rn]
  have run : (t1, [⟨C, o.W⟩]) ∈
      PackedFront.pivot_tiles M float64Zero float64Zero [C] float64Zero float64Zero 0 := by
    unfold PackedFront.pivot_tiles
    refine Prog.mem_bind.2 ⟨(t1, [⟨C, o.W⟩]), ?_, Prog.mem_bind.2 ⟨(), Prog.mem_require.2 ?_, rfl⟩⟩
    · simp only [PackedFront.pivot_tiles.loop]
      exact Prog.mem_bind.2 ⟨(t1, o.W), chunk, Prog.mem_bind.2 ⟨(t1, []), rfl, rfl⟩⟩
    · change Float64Val.le (M.mul_rn t1.q SUM_FACTOR) (lit M (4 ^ 90))
      rw [q0]
      exact zero_q_test M
  have con := PackedFront.pivot_tiles.contract M (d := dim .real) (dim_pos .real) (dim_le .real) t.1.F
    (signOf t.1.neg) 0 2 (fun c => ⟨norm_signOf _ c, by unfold signOf; split <;> simp⟩)
    float64Zero float64Zero float64Zero float64Zero 0 [C]
    (fun C' h => by
      obtain rfl := List.mem_singleton.1 h
      exact callees) ⟨rfl, Nat.zero_le _, rfl⟩ (Nat.zero_le _) Low.zero
    (by
      change 0 + (leaves 512 2 + 1 + 1 + 0) ≤ 2 ^ 20
      unfold leaves
      norm_num)
    (by
      change 0 + (leaves 512 2 + 1 + 0) ≤ 2 ^ 20
      unfold leaves
      norm_num) t1 _ run
  obtain ⟨norm, -, -, -, sums, -⟩ := con
  have sum : rowSum [⟨C, o.W⟩] = (2 : ℝ) ^ (-1 : ℤ) := by
    have W0 : ∑ c : Fin (0 + 1), absHi (o.W c) = 0 := by
      refine Finset.sum_eq_zero fun c _ => ?_
      have c0 : c.val = 0 := by omega
      change absHi (toD (t.1.work (0, c.val))) = 0
      rw [c0, tw, work0, absHi_toD]
      change |float64Zero.val| = 0
      rw [val_float64Zero, abs_zero]
    change (∑ c : Fin (0 + 1), absHi (o.W c)) + (2 : ℝ) ^ (-1 : ℤ) + 0 + 0 = _
    rw [W0, zero_add, add_zero, add_zero]
  obtain ⟨l, p⟩ := sums 0 0 0 Low.zero Up.zero
  have l' : Low (0 + 1) 0 (0 + rowSum [⟨C, o.W⟩]) t1.r := l
  have p' : Up (0 + 1 * 2 ^ 32) (0 + rowSum [⟨C, o.W⟩]) t1.r := p
  rw [sum, zero_add ((2 : ℝ) ^ (-1 : ℤ))] at l' p'
  rw [Nat.zero_add, Nat.one_mul] at p'
  refine ⟨t.1.F, signOf t.1.neg, C, t1, [⟨C, o.W⟩], rfl, ?_, callees, run, sum, norm, l', p'⟩
  change (2 : ℝ) ^ (-1 : ℤ) ≠ 0
  positivity

/-! ## `rows_of_x.contract` applies to a row of `R` with two chunks -/

/-- One row of `R` with one place in a chunk: the pair `(1/2, 0)`. -/
noncomputable def halfRow : Fin 1 → DPair (dim .real) := fun _ _ => (half, float64Zero)

/-- The chunk of the column `j0` for the own row 2, a row of `R`: the factor of the tile is 0, the candidate 0, and both
subtractions (lines 943 and 947) take off 0. -/
noncomputable def rowChunk (M : ArithModel) (j0 : ℕ) : RowChunk (dim .real) :=
  restChunk M ceSub (absRect M) zeroQuant false (fun _ _ => 0) (fun _ => false) 1 1 0 (fun _ => zeroPair .real)
    (fun _ => float64Zero) (fun _ => float64Zero) (fun _ _ => 0) (fun _ => 1) 2 j0
    (fun _ V => Prog.any fun W => W = V ∧ ∀ n, (V n).2 = float64Zero) halfRow

lemma rowChunk_callees (M : ArithModel) (j0 : ℕ) : Callees (fun _ _ => 0) (fun _ => 1) 2 (rowChunk M j0) :=
  restChunk_callees_abs M ceSub_parts zeroQuant_spec false (fun _ _ => 0) (fun _ => false) 1 1 0 Nat.one_pos
    (by norm_num) (fun a b _ _ _ _ j => by simp) _ _ _ (fun _ => nonNegOrInf_zero) (fun _ => nonNegOrInf_zero)
    Nat.one_pos _ _ 2 j0 _ _ fun _ c V W hW n => by
      obtain ⟨rfl, lo⟩ := hW
      have z : update_Z (fun _ _ => (0 : ℂ)) (fun _ _ => 0) (fun _ => 1) 0 j0 (2, j0 + c.val) = 0 := by
        simp [update_Z]
      have p : part n (0 : ℂ) = 0 := by unfold part; split <;> simp
      rw [z, p]
      exact sub1_stays _ (lo n)

/-- A call of `eliminate` for this row exists for every running sum `r` that is not negative. -/
lemma rowChunk_run (M : ArithModel) (j0 : ℕ) (r : Float64Val) (rnn : NonNegOrInf r) :
    ∃ o : Elim (dim .real) 1, o ∈ (rowChunk M j0).elim halfRow r float64Zero ∧ o.W = halfRow ∧ o.q = float64Zero ∧
      NonNegOrInf o.r := by
  set s : DenseState .real := restState 1 0 (fun _ => zeroPair .real) (fun _ => float64Zero) (fun _ => float64Zero) r
    halfRow with hs
  have lo : ∀ p, ((s.work p).lo : Float64Val) = float64Zero := fun p => by
    change (((if h : p.1 = 0 ∧ p.2 < 1 then fromD (halfRow ⟨p.2, h.2⟩) else zeroPair .real) :
      PairOf .real).lo : Float64Val) = _
    split <;> rfl
  have rows : TileRows (fun _ _ => (0 : ℂ)) 1 := fun a b _ _ _ _ j => by simp
  obtain ⟨t, ht⟩ := rest_block_exists M ceSub false (fun _ _ => 0) (fun _ => false) 1 1 Nat.one_pos (by norm_num)
    Nat.one_pos (by norm_num) s fun p => ⟨s.work p, rfl, rfl, lo p⟩
  obtain ⟨tw, tsq, tF, -⟩ := rest_keeps ceSub_keeps false (fun _ _ => 0) (fun _ => false) 1 1 Nat.one_pos
    (by norm_num) (by norm_num) s t ht
  have run := rest_run ceSub_parts.1 (absRect_spec M .real) zeroQuant_spec false (fun _ _ => 0) (fun _ => false) 1 1
    Nat.one_pos rows s t ht
  have nn : NonNegOrInf (t.1.rB 0) := (run.1.sums (restState_start 1 0 _ _ _ r halfRow (fun _ => nonNegOrInf_zero)
    (fun _ => nonNegOrInf_zero) rnn)).1.2.1 0
  refine ⟨⟨fun c => toD (t.1.work (0, c.val)), t.1.rB 0,
      (t.1.sq 0).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero, t.2⟩,
    ⟨(), rnn, t, ht, (), ⟨fun n hn => (tF 0 Nat.one_pos n hn).symm, fun _ _ _ _ => rfl, fun _ _ => rfl⟩, rfl⟩,
    funext fun c => ?_, ?_, nn⟩
  · change toD (t.1.work (0, c.val)) = halfRow c
    rw [tw]
    change toD (if h : (0 : ℕ) = 0 ∧ c.val < 1 then fromD (halfRow ⟨c.val, h.2⟩) else zeroPair .real) = _
    rw [dif_pos ⟨rfl, c.isLt⟩, toD_fromD]
  · change (t.1.sq 0).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero = _
    rw [tsq 0 Nat.one_pos]
    change M.add_rn float64Zero (M.mul_rn float64Zero float64Zero) = _
    rw [zero_mul_rn M _ isFin_float64Zero, zero_add_rn]

/-- `scale_pow2` with `2^0` on a finite number. -/
lemma scaled_self (M : ArithModel) (x : Float64Val) (f : x.IsFin) : Scaled M false 0 x x := by
  have p := NSOrbit.Rnd2aDefs.pow2i_eq 0 (by norm_num) (by norm_num)
  have pf : (NSOrbit.Rnd2aDefs.pow2i 0).IsFin := by rw [p]; trivial
  have pv : (NSOrbit.Rnd2aDefs.pow2i 0).val = (2 : ℝ) ^ (0 : ℤ) := by rw [p]; rfl
  have one : x.val * (2 : ℝ) ^ (0 : ℤ) = x.val := by rw [zpow_zero, mul_one]
  have fl : IsFloat64 x.val := by
    obtain ⟨v, hv, rfl⟩ := exists_finite_of_isFin f
    exact hv
  refine ⟨(dense_ex_mul M _ _ _ f pf f (by rw [pv, one])).symm, fun _ => ⟨f, ?_, Or.inl one.symm⟩⟩
  rw [one, rn_of_isFloat64 M fl]

/-- A row of `R` with two chunks. There is a run of `rows_of_x`: the second chunk starts from the running sum `o1.r`
that the first leaves, and `r` gets the last running sum once. `Callees` holds for both chunks, and
`rows_of_x.contract` applies: the sum `r` of the row stands for `1/2 + 1/2`. -/
example (M : ArithModel) : ∃ (scale : DPair (dim .real) → Prog (DPair (dim .real)))
    (o1 o2 : Elim (dim .real) 1) (o : XOut (dim .real)),
    Callees (fun _ _ => 0) (fun _ => 1) 2 (rowChunk M 0) ∧ Callees (fun _ _ => 0) (fun _ => 1) 2 (rowChunk M 1) ∧
    o1 ∈ (rowChunk M 0).elim halfRow float64Zero float64Zero ∧ o2 ∈ (rowChunk M 1).elim halfRow o1.r o1.q ∧
    o ∈ PackedFront.rows_of_x M [] (fun _ => 0) 2 0 float64Zero scale [] [rowChunk M 0, rowChunk M 1]
      float64Zero float64Zero 0 ∧
    o.sums.r = M.add_rn float64Zero o2.r ∧ rowSum o.res = 1 ∧ Low 1 0 1 o.sums.r ∧
    Up (2 * 2 ^ 24 + 1) 1 o.sums.r := by
  set scale : DPair (dim .real) → Prog (DPair (dim .real)) := fun V => Prog.any fun V' =>
    V' = V ∧ ∀ c, Scaled M false 0 (V c).1 (V c).1 ∧ Scaled M false 0 (V c).2 (V c).2 with hscale
  obtain ⟨o1, h1, w1, q1, nn1⟩ := rowChunk_run M 0 float64Zero nonNegOrInf_zero
  obtain ⟨o2, h2, w2, q2, -⟩ := rowChunk_run M 1 o1.r nn1
  have h2' : o2 ∈ (rowChunk M 1).elim halfRow o1.r o1.q := by
    rw [q1]
    exact h2
  have sc : ∀ j : Fin 1, halfRow j ∈ scale (halfRow j) := fun j =>
    ⟨rfl, fun _ => ⟨scaled_self M half trivial, scaled_self M _ isFin_float64Zero⟩⟩
  have hsc : [rowChunk M 0, rowChunk M 1] ∈
      PackedFront.rows_of_x.scaled scale [rowChunk M 0, rowChunk M 1] := by
    simp only [PackedFront.rows_of_x.scaled]
    exact Prog.mem_bind.2 ⟨halfRow, sc, Prog.mem_bind.2 ⟨[rowChunk M 1],
      Prog.mem_bind.2 ⟨halfRow, sc, Prog.mem_bind.2 ⟨[], rfl, rfl⟩⟩, rfl⟩⟩
  set t2 : RowSums := ⟨o2.r, o2.q, max (max 0 (1 + o1.rho)) (1 + o2.rho)⟩ with ht2
  have loop : (t2, [⟨rowChunk M 0, o1.W⟩, ⟨rowChunk M 1, o2.W⟩]) ∈
      PackedFront.rows_of_x.loop M [rowChunk M 0, rowChunk M 1] ⟨float64Zero, float64Zero, 0⟩ := by
    simp only [PackedFront.rows_of_x.loop]
    refine Prog.mem_bind.2 ⟨halfRow, fun j => ?_, Prog.mem_bind.2 ⟨o1, h1,
      Prog.mem_bind.2 ⟨(t2, [⟨rowChunk M 1, o2.W⟩]), Prog.mem_bind.2 ⟨halfRow, fun j => ?_,
        Prog.mem_bind.2 ⟨o2, h2', Prog.mem_bind.2 ⟨(t2, []), rfl, rfl⟩⟩⟩, rfl⟩⟩⟩
    · beta_reduce
      rw [if_neg (show ¬ 0 < (rowChunk M 0).j0 from lt_irrefl 0)]
      exact rfl
    · beta_reduce
      rw [if_pos (show 0 < (rowChunk M 1).j0 from Nat.one_pos)]
      exact ⟨rfl, fun _ => rfl⟩
  have test : Float64Val.le (M.mul_rn t2.q SUM_FACTOR) (lit M (4 ^ 90)) := by
    change Float64Val.le (M.mul_rn o2.q SUM_FACTOR) (lit M (4 ^ 90))
    rw [q2]
    exact zero_q_test M
  have run : ∃ o : XOut (dim .real), o ∈ PackedFront.rows_of_x M [] (fun _ => 0) 2 0 float64Zero scale []
        [rowChunk M 0, rowChunk M 1] float64Zero float64Zero 0 ∧
      o.sums.r = M.add_rn float64Zero o2.r ∧ o.res = [⟨rowChunk M 0, o1.W⟩, ⟨rowChunk M 1, o2.W⟩] := by
    unfold PackedFront.rows_of_x
    exact ⟨_, Prog.mem_bind.2 ⟨_, hsc, Prog.mem_bind.2 ⟨_, loop,
      Prog.mem_bind.2 ⟨(), Prog.mem_require.2 test, rfl⟩⟩⟩, rfl, rfl⟩
  obtain ⟨o, out, orr, ores⟩ := run
  have both : ∀ C ∈ [rowChunk M 0, rowChunk M 1], C = rowChunk M 0 ∨ C = rowChunk M 1 := fun C h => by
    simpa using h
  have m : -(max (0 : ℤ) 0) = 0 := by norm_num
  have con := PackedFront.rows_of_x.contract M (d := dim .real) (dim_pos .real) (dim_le .real) (fun _ _ => 0)
    (fun _ => 1) 2 2 (fun _ => by simp) [] (fun _ => 0) 0 float64Zero scale []
    [rowChunk M 0, rowChunk M 1] float64Zero float64Zero 0
    (fun C h => by rcases both C h with rfl | rfl <;> exact rowChunk_callees M _)
    (fun C h => by rcases both C h with rfl | rfl <;> rfl)
    (fun C h => by rcases both C h with rfl | rfl <;> rfl)
    (fun C h => by rcases both C h with rfl | rfl <;> rfl)
    (fun V V' h => by
      obtain ⟨rfl, s⟩ := h
      rw [m]
      exact ⟨by norm_num, s⟩)
    ⟨rfl, Nat.zero_le _, rfl, Nat.le_succ _, rfl⟩ (Nat.zero_le _) Low.zero
    (by
      change 0 + (leaves 512 1 + 1 + 1 + (leaves 512 1 + 1 + 1 + 0)) ≤ 2 ^ 20
      unfold leaves
      norm_num)
    (by
      change 0 + (leaves 512 1 + 1 + (leaves 512 1 + 1 + 0)) ≤ 2 ^ 20
      unfold leaves
      norm_num) o out
  obtain ⟨-, -, -, -, sums, -⟩ := con
  have one : ∑ j : Fin 1, absHi (halfRow j) = (2 : ℝ) ^ (-1 : ℤ) := by
    rw [Fin.sum_univ_one]
    change ∑ _c : Fin 1, |half.val| = _
    rw [Fin.sum_univ_one, abs_half]
  have sum : rowSum o.res = 1 := by
    rw [ores, w1, w2]
    change (∑ j : Fin 1, absHi (halfRow j)) + 0 + 0 + ((∑ j : Fin 1, absHi (halfRow j)) + 0 + 0 + 0) = 1
    rw [one]
    norm_num
  obtain ⟨l, p⟩ := sums 0 0 0 Low.zero Up.zero
  have l' : Low (0 + 1) 0 (0 + rowSum o.res) o.sums.r := l
  have p' : Up (0 + 2 * 2 ^ 24 + 1) (0 + rowSum o.res) o.sums.r := p
  rw [sum, zero_add (1 : ℝ)] at l' p'
  rw [Nat.zero_add (2 * 2 ^ 24)] at p'
  exact ⟨scale, o1, o2, o, rowChunk_callees M 0, rowChunk_callees M 1, h1, h2', out, orr, sum, l', p'⟩

end Common.SweepLink

#print axioms Common.SweepLink.absSame_kernel
#print axioms Common.SweepLink.absRect_kernel
#print axioms Common.SweepLink.absSame_spec
#print axioms Common.SweepLink.absRect_spec
#print axioms Common.SweepLink.wrapper_exists
#print axioms Common.SweepLink.rest_run
#print axioms Common.SweepLink.restChunk_callees
#print axioms Common.SweepLink.restChunk_callees_abs
#print axioms Common.SweepLink.restElim_mem
#print axioms Common.SweepLink.eliminate_rest_exists
#print axioms Common.SweepLink.rest_keeps
#print axioms Common.SweepLink.tile_run
#print axioms Common.SweepLink.tile_rows_norm
#print axioms Common.SweepLink.tile_fields
#print axioms Common.SweepLink.cols_spec
#print axioms Common.SweepLink.cols_callees
#print axioms Common.SweepLink.tileChunk_callees
#print axioms Common.SweepLink.tileChunk_callees_abs
#print axioms Common.SweepLink.tileElim_mem
#print axioms Common.SweepLink.eliminate_first_exists
#print axioms Common.SweepLink.first_keeps
#print axioms Common.SweepLink.shiftEntry_zero
#print axioms Common.SweepLink.rowChunk_run
#print axioms Common.SweepLink.rest_example
#print axioms Common.SweepLink.tile_example
