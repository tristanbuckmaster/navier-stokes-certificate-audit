import Audit.Common.SweepLink

/-!
# `Callees` for a chunk whose row is not a row of the tile

See `Audit/Common/SweepLink.lean`. `restChunk_callees`: all fields, for rows of `R` and for own rows below the tile; the
field `sub` is the hypothesis `hsub0`. `restElim_mem`: every run of the sweep is kept. `eliminate_rest_exists`: a run
exists (one block). `rest_keeps`: what a run of one block does with a subtraction that changes nothing.
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open NSOrbit.LapRnd121Sums (Chain chain_le)
open arith.kernels.front_kernels
open arith.kernels.balls (Memory)
open arith.front (places mem_places Subtracted)
open Common.AbsSumsUpper
open scoped BigOperators ComplexConjugate

namespace Common.SweepLink

/-! ## From the places of the sweep to the numbers of the front -/

lemma chain_shift (j : ℕ) : ∀ {l : List (ℕ × ℕ)} {lo hi : ℕ}, Chain l lo hi →
    Chain (l.map fun q => (j + q.1, j + q.2)) (j + lo) (j + hi)
  | [], lo, hi, h => by
      have e : lo = hi := h
      change j + lo = j + hi
      rw [e]
  | b :: l, lo, hi, ⟨h1, h2, h3⟩ => ⟨by change j + b.1 = j + lo; rw [h1], by change j + lo ≤ j + b.2; omega,
      chain_shift j h3⟩

lemma chain_snd_le : ∀ {l : List (ℕ × ℕ)} {lo hi : ℕ}, Chain l lo hi → ∀ q ∈ l, q.2 ≤ hi
  | [], _, _, _, q, hq => absurd hq List.not_mem_nil
  | b :: l, _, _, ⟨_, _, h3⟩, q, hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact chain_le h3
      · exact chain_snd_le h3 q hq

/-- The number that the sweep takes off, in the numbering of the front: the row `x` of the pass is the own row `i`, and
column `c` of the tile is column `j + c`. -/
lemma update_Z_shift (F F' G' : ℕ → ℕ → ℂ) (σ σ' : ℕ → ℂ) (j i x c K x1 x2 : ℕ) (le : x2 ≤ K)
    (hF : ∀ n < K, F i (j + n) = F' x n) (hG : ∀ n < K, F (j + c) (j + n) = G' c n)
    (hs : ∀ n < K, σ (j + n) = σ' n) :
    update_Z F F σ (j + x1) (j + x2) (i, j + c) = update_Z F' G' σ' x1 x2 (x, c) := by
  unfold update_Z
  dsimp only
  rw [add_comm j x1, add_comm j x2, ← Finset.sum_Ico_add (fun n => F i n * σ n * conj (F (j + c) n)) x1 x2 j]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : n < K := by
    rw [Finset.mem_Ico] at hn
    omega
  rw [hF n h, hG n h, hs n h]

/-! ## The squares `q` -/

lemma low_le {n l : ℕ} {S T : ℝ} {v : Float64Val} (h : Low n l S v) (T0 : 0 ≤ T) (TS : T ≤ S) : Low n l T v := by
  refine ⟨h.1, T0, fun f => le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left TS (pow_nonneg ?_ _)) _) (h.2.2 f)⟩
  have u1 : u ≤ 1 := by unfold u; norm_num
  linarith

/-- One `q += nu * nu` (`factor.py:262, 290`). -/
lemma low_square (M : ArithModel) {n l : ℕ} {S : ℝ} {q ν : Float64Val} (h : Low n l S q) (νf : ν.IsFin)
    (ν0 : 0 ≤ ν.val) : Low (max n 1 + 1) (l + 1) (S + ν.val ^ 2) (M.add_rn q (M.mul_rn ν ν)) := by
  have nn : NonNegOrInf ν := nonNegOrInf_of_fin νf ν0
  have pn := nonNegOrInf_mul_rn M nn nn
  refine ⟨nonNegOrInf_add_rn M h.1 pn, add_nonneg h.2.1 (sq_nonneg _), fun f => ?_⟩
  obtain ⟨qf, pf⟩ := add_rn_isFin_args M f
  rw [add_rn_val M f]
  have u1 : u ≤ 1 := by unfold u; norm_num
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have g0 : (0 : ℝ) ≤ 1 - u := by linarith
  have g1 : (1 : ℝ) - u ≤ 1 := by linarith
  have e0 : (0 : ℝ) ≤ etaMin := by unfold etaMin; positivity
  have p := rn_ge M (mul_self_nonneg ν.val)
  rw [← mul_rn_val M pf] at p
  refine le_trans ?_ (rn_add_ge M (isFloat64Unbounded_val qf) (isFloat64Unbounded_val pf)
    (add_nonneg (h.1.2 qf) (pn.2 pf)))
  have c := mul_le_mul_of_nonneg_left (add_le_add (h.2.2 qf) p) g0
  have A : (1 - u) ^ (max n 1 + 1) * S ≤ (1 - u) * ((1 - u) ^ n * S) := by
    rw [← mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one g0 g1 (by omega)) h.2.1
  have B : (1 - u) ^ (max n 1 + 1) * ν.val ^ 2 ≤ (1 - u) * ((1 - u) * (ν.val * ν.val)) := by
    rw [← mul_assoc, ← pow_two, ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one g0 g1 (by omega)) (sq_nonneg _)
  have D : (1 - u) * ((l : ℝ) * etaMin + etaMin / 2) ≤ ((l : ℝ) + 1) * etaMin := by
    have l0 : (0 : ℝ) ≤ (l : ℝ) * etaMin := mul_nonneg (Nat.cast_nonneg _) e0
    have := mul_le_of_le_one_left (show (0 : ℝ) ≤ (l : ℝ) * etaMin + etaMin / 2 by linarith) g1
    linarith
  rw [mul_add]
  push_cast
  linarith

/-- The squares of a list of norms added one after the other. -/
lemma low_fold (M : ArithModel) : ∀ (N : List Float64Val) (q : Float64Val) (n l : ℕ) (S : ℝ), Low n l S q →
    (∀ ν ∈ N, ν.IsFin ∧ 0 ≤ ν.val) →
    Low (max n 1 + N.length) (l + N.length) (S + (N.map fun ν => ν.val ^ 2).sum)
      (N.foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) q)
  | [], q, n, l, S, h, _ => by simpa using h.mono (le_max_left n 1) le_rfl
  | ν :: N, q, n, l, S, h, pos => by
      have s := low_square M h (pos ν List.mem_cons_self).1 (pos ν List.mem_cons_self).2
      have r := low_fold M N _ _ _ _ s fun x hx => pos x (List.mem_cons_of_mem _ hx)
      rw [List.map_cons, List.sum_cons, List.foldl_cons, ← add_assoc, List.length_cons]
      exact r.mono (by omega) (by omega)

/-- The squares of a chunk are at most the squares of the norms of its blocks: the norms of the sweep are those of
`2^-90 F`. -/
lemma chunk_le (F : ℕ → ℕ → ℂ) (i j0 K : ℕ) (G : ℕ → ℂ) (N' : List Float64Val) (N : List ℝ)
    (hF : ∀ n < K, F i (j0 + n) = G n) (e : N = N'.map fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ))
    (sqs : ∑ c ∈ Finset.Ico 0 K, ‖G c‖ ^ 2 ≤ (N.map (· ^ 2)).sum) :
    chunkSq F i j0 (j0 + K) ≤ (N'.map fun ν => ν.val ^ 2).sum := by
  have shift : chunkSq F i j0 (j0 + K) = ((2 : ℝ) ^ 90) ^ 2 * ∑ c ∈ Finset.Ico 0 K, ‖G c‖ ^ 2 := by
    unfold chunkSq
    have h := Finset.sum_Ico_add (fun c => ((2 : ℝ) ^ 90 * ‖F i c‖) ^ 2) 0 K j0
    rw [zero_add, add_comm K] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [hF c (Finset.mem_Ico.1 hc).2, mul_pow]
  have scale : (N.map (· ^ 2)).sum = ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 * (N'.map fun ν => ν.val ^ 2).sum := by
    rw [e, List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun ν _ => ?_)
    change (ν.val * (2 : ℝ) ^ (-90 : ℤ)) ^ 2 = _
    ring
  have one : ((2 : ℝ) ^ 90) ^ 2 * ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 = 1 := by
    rw [← mul_pow]
    norm_num
  rw [shift]
  refine le_trans (mul_le_mul_of_nonneg_left sqs (sq_nonneg _)) (le_of_eq ?_)
  rw [scale, ← mul_assoc, one, one_mul]

/-- A sum that grows by at least `G` stands for `S + G`. -/
lemma low_gain {n : ℕ} {S G : ℝ} {r v : Float64Val} (h : Low n 0 S r) (G0 : 0 ≤ G) (g : DenseGain r v G) :
    Low n 0 (S + G) v := by
  refine ⟨g.1, add_nonneg h.2.1 G0, fun f => ?_⟩
  obtain ⟨rf, le⟩ := g.2 f
  have a := h.2.2 rf
  rw [Nat.cast_zero, zero_mul, sub_zero] at a ⊢
  have u1 : u ≤ 1 := by unfold u; norm_num
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  have p : (1 - u) ^ n * G ≤ G := mul_le_of_le_one_left G0 (pow_le_one₀ (by linarith) (by linarith))
  rw [mul_add]
  linarith

/-! ## A chunk whose row is not in the tile -/

/-- The state at the start of the call: the pairs `V` of the row `x` of the pass in the `K` columns, the other rows `U0`
(they do not matter), `rl` = `r` for the row `x` and `Rb0` for the other rows, and `rC` = the old column sums `R0`
(`factor.py:837-840`, `:947-949`). -/
def restState {k : Kind} (K x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 Rb0 : ℕ → Float64Val) (r : Float64Val)
    (V : Fin K → DPair (dim k)) : DenseState k :=
  { dense_zero (fun p => if h : p.1 = x ∧ p.2 < K then fromD (V ⟨p.2, h.2⟩) else U0 p) with
    rB := fun y => if y = x then r else Rb0 y
    rC := R0 }

lemma restState_rB {k : Kind} (K x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 Rb0 : ℕ → Float64Val) (r : Float64Val)
    (V : Fin K → DPair (dim k)) : (restState K x U0 R0 Rb0 r V).rB x = r := by
  change (if x = x then r else Rb0 x) = r
  rw [if_pos rfl]

lemma restState_start {k : Kind} (K x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 Rb0 : ℕ → Float64Val) (r : Float64Val)
    (V : Fin K → DPair (dim k)) (R0nn : ∀ y, NonNegOrInf (R0 y)) (Rb0nn : ∀ y, NonNegOrInf (Rb0 y))
    (rnn : NonNegOrInf r) : SumsStart (restState K x U0 R0 Rb0 r V) := by
  refine ⟨fun _ => nonNegOrInf_zero, fun y => ?_, R0nn⟩
  change NonNegOrInf (if y = x then r else Rb0 y)
  split
  · exact rnn
  · exact Rb0nn y

/-- What the field `elim` is for the row `x` of a pass of `m` rows, the own row number `i`, with the tile in the columns
`[j0, j0 + K)`: the sweep from the running sum `r` of the row, kept if its factor and signs are `F` and `σ`; then the
pairs, the new `rl`, `q` and `rho` of the row. -/
noncomputable def restElim (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K x : ℕ) (U0 : ℕ × ℕ → PairOf k)
    (R0 Rb0 : ℕ → Float64Val) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i j0 : ℕ) (V : Fin K → DPair (dim k))
    (r q : Float64Val) : Prog (Elim (dim k) K) := do
  Prog.require (NonNegOrInf r)
  let t ← eliminate_rest sub absR quant cx G0 neg0 m K (restState K x U0 R0 Rb0 r V)
  Prog.require ((∀ n < K, F i (j0 + n) = t.1.F x n) ∧ (∀ c < K, ∀ n < K, F (j0 + c) (j0 + n) = G0 c n) ∧
    ∀ n < K, σ (j0 + n) = signOf neg0 n)
  pure ⟨fun c => toD (t.1.work (x, c.val)), t.1.rB x,
    (t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) q, t.2⟩

/-- The chunk of the columns `[j0, j0 + K)` of `P`, as the own row `i` below the tile sees it. `nb`: one more than the
number of blocks (the first square may lose one rounding more). `inT = 0`: the row is not in the tile. `colT = 0`: no
row further down adds into `r_i` in this chunk. `sub0`: lines 809-814 at one place. -/
noncomputable def restChunk (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K x : ℕ) (U0 : ℕ × ℕ → PairOf k)
    (R0 Rb0 : ℕ → Float64Val) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i j0 : ℕ)
    (sub0 : Fin K → DPair (dim k) → Prog (DPair (dim k))) (L : Fin K → DPair (dim k)) : RowChunk (dim k) where
  j0 := j0
  j1 := j0 + K
  nb := leaves 512 K + 1
  nj := K
  col := fun c => j0 + c.val
  eb := fun c => j0 + blockEnd 512 K c.val
  diag := none
  tile := false
  loaded := L
  sub := sub0
  elim := restElim M sub absR quant cx G0 neg0 m K x U0 R0 Rb0 F σ i j0
  inT := 0
  cols := fun r => pure r
  colT := 0

lemma restElim_run {M : ArithModel} {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    {cx : Bool} {G0 : ℕ → ℕ → ℂ} {neg0 : ℕ → Bool} {m K x : ℕ} {U0 : ℕ × ℕ → PairOf k}
    {R0 Rb0 : ℕ → Float64Val} {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {i j0 : ℕ} {V : Fin K → DPair (dim k)}
    {r q : Float64Val} {o : Elim (dim k) K}
    (out : o ∈ restElim M sub absR quant cx G0 neg0 m K x U0 R0 Rb0 F σ i j0 V r q) :
    NonNegOrInf r ∧ ∃ t, t ∈ eliminate_rest sub absR quant cx G0 neg0 m K (restState K x U0 R0 Rb0 r V) ∧
      ((∀ n < K, F i (j0 + n) = t.1.F x n) ∧ (∀ c < K, ∀ n < K, F (j0 + c) (j0 + n) = G0 c n) ∧
        ∀ n < K, σ (j0 + n) = signOf neg0 n) ∧
      o = ⟨fun c => toD (t.1.work (x, c.val)), t.1.rB x,
        (t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) q, t.2⟩ := by
  unfold restElim at out
  obtain ⟨_, rnn, t, ht, _, hm, e⟩ := out
  exact ⟨rnn, t, ht, hm, e⟩

/-- **All fields of `Callees` for a chunk below the tile**, for the rows of `R` and for own rows below the tile.
Suppliers: `hsub`: `crt_tile`. `habr`, `hup`: `abs_sums` (`absRect_spec`, `absRect_kernel`). `hq`: `to_integers` with
`residues_of`. `tile`: `K ≤ 8192`, the width of a chunk. `rows`: the test of `residues_of` / the first pass. `R0nn`,
`Rb0nn`: `r` and `rl` are made of sums of moduli. `xm`: the row is in the pass. `hsub0`: `reconstruct_sub`. -/
theorem restChunk_callees (M : ArithModel) {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : SubParts sub) (habr : AbsRect NumOf.size NumOf.IsFin absR) (hup : AbsRectUp NumOf.size 18 323 absR)
    (hq : Quantised (fun _ => True) quant) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K x : ℕ) (K0 : 0 < K)
    (tile : K ≤ 8192) (rows : TileRows G0 K) (U0 : ℕ × ℕ → PairOf k) (R0 Rb0 : ℕ → Float64Val)
    (R0nn : ∀ y, NonNegOrInf (R0 y)) (Rb0nn : ∀ y, NonNegOrInf (Rb0 y)) (xm : x < m) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ)
    (i j0 : ℕ) (sub0 : Fin K → DPair (dim k) → Prog (DPair (dim k))) (L : Fin K → DPair (dim k))
    (hsub0 : 0 < j0 → ∀ c : Fin K, ∀ V, ∀ W ∈ sub0 c V, ∀ n : Fin (dim k),
      Sub1 (part n (update_Z F F σ 0 j0 (i, j0 + c.val))) (V n) (W n)) :
    Callees F σ i (restChunk M sub absR quant cx G0 neg0 m K x U0 R0 Rb0 F σ i j0 sub0 L) := by
  have mem : ∀ c < K, (x, c) ∈ places 0 K 0 m false := fun c hc =>
    mem_rect.2 ⟨⟨Nat.zero_le _, xm⟩, Nat.zero_le _, hc⟩
  have run := fun (r : Float64Val) (V : Fin K → DPair (dim k)) t ht =>
    rest_run hsub.1 habr hq cx G0 neg0 m K K0 rows (restState K x U0 R0 Rb0 r V) t ht
  refine ⟨fun h c V W hW n => hsub0 h c V W hW n, fun V r q o ho => ?_, fun V r q o ho j => ?_,
    fun V r q o ho f => ?_, fun _ => rfl, fun V r q o ho n a S low up => ?_, fun h => Bool.noConfusion h,
    fun _ V r q o ho => ?_, fun r r' hr => ?_, fun j => Nat.add_le_add_left (min_le_left _ _) _⟩
  · obtain ⟨-, t, ht, -, rfl⟩ := restElim_run (q := q) ho
    have := (run r V t ht).2.2.2
    change t.2 ≤ 2 ^ 20
    omega
  · change Fin K at j
    change Fin K → DPair (dim k) at V
    obtain ⟨-, t, ht, hm, rfl⟩ := restElim_run (q := q) ho
    obtain ⟨A, T, -, -⟩ := run r V t ht
    obtain ⟨cuts, ch, eq, l1, l2, nz⟩ := T.subtracted _ (mem j.val j.isLt)
    change t.1.hist (x, j.val) =
      [] ++ cuts.map (fun q => update_Z t.1.F G0 (signOf neg0) q.1 q.2 (x, j.val)) at eq
    obtain ⟨zs, hz, sb⟩ := A.subs (x, j.val)
    change t.1.hist (x, j.val) = [] ++ zs at hz
    have zse : zs = cuts.map (fun q => update_Z t.1.F G0 (signOf neg0) q.1 q.2 (x, j.val)) := by
      rw [List.nil_append] at hz eq
      exact hz.symm.trans eq
    have start : (restState K x U0 R0 Rb0 r V).work (x, j.val) = fromD (V j) := by
      change (if h : x = x ∧ j.val < K then fromD (V ⟨j.val, h.2⟩) else U0 (x, j.val)) = _
      rw [dif_pos ⟨rfl, j.isLt⟩]
    have subs := subs_of_subtracted hsub zs _ _ sb (fun z hz => by
      rw [zse] at hz
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hz
      exact nz q hq')
    rw [start, toD_fromD, zse] at subs
    have numbers : (cuts.map fun q => (j0 + q.1, j0 + q.2)).map
          (fun q => update_Z F F σ q.1 q.2 (i, j0 + j.val)) =
        cuts.map (fun q => update_Z t.1.F G0 (signOf neg0) q.1 q.2 (x, j.val)) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq' => ?_
      exact update_Z_shift F t.1.F G0 σ (signOf neg0) j0 i x j.val K q.1 q.2
        ((chain_snd_le ch q hq').trans (min_le_left _ _)) hm.1 (hm.2.1 j.val j.isLt) hm.2.2
    refine ⟨cuts.map fun q => (j0 + q.1, j0 + q.2), ?_, by rwa [List.length_map], by rwa [List.length_map], ?_⟩
    · have c := chain_shift j0 ch
      rwa [add_zero] at c
    · change Subs ((cuts.map fun q => (j0 + q.1, j0 + q.2)).map
        (fun q => update_Z F F σ q.1 q.2 (i, j0 + j.val))) (V j) (toD (t.1.work (x, j.val)))
      rw [numbers]
      exact subs
  · change Fin K → DPair (dim k) at V
    obtain ⟨rnn, t, ht, -, rfl⟩ := restElim_run (q := q) ho
    obtain ⟨A, -, -, -⟩ := run r V t ht
    obtain ⟨-, Sm⟩ := A.sums (restState_start K x U0 R0 Rb0 r V R0nn Rb0nn rnn)
    refine ⟨fun c n => ?_, ?_⟩
    · change Fin K at c
      exact toD_fin _ (Sm.fin (x, c.val) (mem c.val c.isLt) (Or.inl f)) n
    · have g := ((Sm.gB rfl x).2 f).1
      rwa [restState_rB] at g
  · change Fin K → DPair (dim k) at V
    obtain ⟨rnn, t, ht, -, rfl⟩ := restElim_run (q := q) ho
    obtain ⟨A, -, -, -⟩ := run r V t ht
    have start := restState_start K x U0 R0 Rb0 r V R0nn Rb0nn rnn
    obtain ⟨-, Sm⟩ := A.sums start
    have sum : ∑ c : Fin K, absHi (toD (t.1.work (x, c.val))) =
        gain (places 0 K 0 m false) (fun p => p.1 = x) t.1.work := by
      rw [gain_rows, if_pos (Finset.mem_Ico.2 ⟨Nat.zero_le _, xm⟩), ← Finset.range_eq_Ico,
        ← Fin.sum_univ_eq_sum_range (fun c => NumOf.size (t.1.work (x, c)).hi)]
      exact Finset.sum_congr rfl fun c _ => absHi_toD _
    change Low n 0 (S + ((∑ c : Fin K, absHi (toD (t.1.work (x, c.val)))) + 0)) (t.1.rB x) ∧
      Up (a + 2 ^ 24) (S + ((∑ c : Fin K, absHi (toD (t.1.work (x, c.val)))) + 0)) (t.1.rB x)
    rw [add_zero, sum]
    have g := Sm.gB rfl x
    rw [restState_rB] at g
    refine ⟨low_gain low (gain_nonneg _ _ _) g, ?_⟩
    exact rest_rows_up sub absR quant hup cx G0 neg0 m K K0 tile _ start t ht x a S low.2.1
      (by rw [restState_rB]; exact up)
  · change Fin K → DPair (dim k) at V
    obtain ⟨-, t, ht, hm, rfl⟩ := restElim_run (q := q) ho
    obtain ⟨A, T, -, -⟩ := run r V t ht
    intro n l S low
    change Low (n + (leaves 512 K + 1)) (l + (leaves 512 K + 1)) (S + chunkSq F i j0 (j0 + K))
      ((t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) q)
    obtain ⟨N, e, sqs⟩ := T.squares x xm
    change (t.1.sq x).map (fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ)) = [] ++ N at e
    change ∑ c ∈ Finset.Ico 0 K, ‖t.1.F x c‖ ^ 2 ≤ (N.map (· ^ 2)).sum at sqs
    obtain ⟨N', e', len, pos⟩ := A.sq x
    change t.1.sq x = [] ++ N' at e'
    rw [List.nil_append] at e e'
    rw [e']
    have fold := low_fold M N' q n l S low pos
    have Q0 : (0 : ℝ) ≤ chunkSq F i j0 (j0 + K) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have le : chunkSq F i j0 (j0 + K) ≤ (N'.map fun ν => ν.val ^ 2).sum :=
      chunk_le F i j0 K (t.1.F x) N' N hm.1 (by rw [← e, e']) sqs
    have len' : N'.length ≤ leaves 512 K := len
    exact low_le (fold.mono (by omega) (by omega)) (add_nonneg low.2.1 Q0) (add_le_add le_rfl le)
  · have e : r' = r := Prog.mem_pure.1 hr
    subst e
    refine ⟨fun f => f, fun n a S l p => ?_⟩
    change Low n 0 (S + 0) r' ∧ Up (a + 2 ^ 31) (S + 0) r'
    rw [add_zero]
    exact ⟨l, p.mono (by omega) l.2.1⟩

/-- The same with the wrapper of `abs_sums` in place of the two contracts of `abs_sums`. -/
theorem restChunk_callees_abs (M : ArithModel) {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : SubParts sub) (hq : Quantised (fun _ => True) quant) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool)
    (m K x : ℕ) (K0 : 0 < K) (tile : K ≤ 8192) (rows : TileRows G0 K) (U0 : ℕ × ℕ → PairOf k)
    (R0 Rb0 : ℕ → Float64Val) (R0nn : ∀ y, NonNegOrInf (R0 y)) (Rb0nn : ∀ y, NonNegOrInf (Rb0 y)) (xm : x < m)
    (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (i j0 : ℕ)
    (sub0 : Fin K → DPair (dim k) → Prog (DPair (dim k))) (L : Fin K → DPair (dim k))
    (hsub0 : 0 < j0 → ∀ c : Fin K, ∀ V, ∀ W ∈ sub0 c V, ∀ n : Fin (dim k),
      Sub1 (part n (update_Z F F σ 0 j0 (i, j0 + c.val))) (V n) (W n)) :
    Callees F σ i (restChunk M sub (absRect M) quant cx G0 neg0 m K x U0 R0 Rb0 F σ i j0 sub0 L) :=
  restChunk_callees M hsub (absRect_spec M k) (kernelRect_up M (absRect_kernel M k)) hq cx G0 neg0 m K x K0 tile rows
    U0 R0 Rb0 R0nn Rb0nn xm F σ i j0 sub0 L hsub0

/-- **Every run is kept**: for a row below the tile (`j0 + K ≤ i`), any running sum `r` that is not negative, and any
factor `F0` and signs `σ0` of the earlier columns, there are `F` and `σ` that agree with them there and with which
`restElim` returns what the run left in the row. -/
theorem restElim_mem (M : ArithModel) {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K x : ℕ) (U0 : ℕ × ℕ → PairOf k)
    (R0 Rb0 : ℕ → Float64Val) (i j0 : ℕ) (below : j0 + K ≤ i) (F0 : ℕ → ℕ → ℂ) (σ0 : ℕ → ℂ)
    (V : Fin K → DPair (dim k)) (r q : Float64Val) (rnn : NonNegOrInf r) (t : DenseState k × ℕ)
    (ht : t ∈ eliminate_rest sub absR quant cx G0 neg0 m K (restState K x U0 R0 Rb0 r V)) :
    ∃ (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ), (∀ a b, b < j0 → F a b = F0 a b) ∧ (∀ a < j0, σ a = σ0 a) ∧
      (⟨fun c => toD (t.1.work (x, c.val)), t.1.rB x,
        (t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) q, t.2⟩ : Elim (dim k) K)
        ∈ restElim M sub absR quant cx G0 neg0 m K x U0 R0 Rb0 F σ i j0 V r q := by
  refine ⟨fun a b => if b < j0 then F0 a b else if a = i then t.1.F x (b - j0) else G0 (a - j0) (b - j0),
    fun a => if a < j0 then σ0 a else signOf neg0 (a - j0), fun a b h => if_pos h, fun a h => if_pos h,
    (), rnn, t, ht, (), ⟨fun n _ => ?_, fun c hc n _ => ?_, fun n _ => ?_⟩, rfl⟩
  · dsimp only
    rw [if_neg (by omega : ¬ j0 + n < j0), if_pos rfl, Nat.add_sub_cancel_left]
  · dsimp only
    rw [if_neg (by omega : ¬ j0 + n < j0), if_neg (by omega : j0 + c ≠ i), Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
  · dsimp only
    rw [if_neg (by omega : ¬ j0 + n < j0), Nat.add_sub_cancel_left]

/-! ## The hypotheses can be met -/

/-- The pair of zeros. -/
def zeroPair (k : Kind) : PairOf k := fromD fun _ => (float64Zero, float64Zero)

/-- A subtraction that answers only for `Z = 0` and zeros. -/
def zeroSub (k : Kind) (Z : ℂ) (V : PairOf k) : Prog (PairOf k) :=
  Prog.any fun W => Z = 0 ∧ V = zeroPair k ∧ W = zeroPair k

lemma zero_sub1 : Sub1 0 (float64Zero, float64Zero) (float64Zero, float64Zero) := by
  refine ⟨fun _ => ⟨trivial, trivial, trivial, ?_, ?_⟩, fun _ _ => rfl⟩ <;> simp [val_float64Zero]

lemma zeroSub_parts (k : Kind) : SubParts (zeroSub k) := by
  have low : (zeroPair k).Low u := by
    cases k with
    | real => exact fun _ => ⟨trivial, by simp [zeroPair, fromD, val_float64Zero]⟩
    | complex => exact ⟨fun _ => ⟨trivial, by simp [zeroPair, fromD, val_float64Zero]⟩,
        fun _ => ⟨trivial, by simp [zeroPair, fromD, val_float64Zero]⟩⟩
  have fin : (zeroPair k).IsFin := by
    cases k with
    | real => exact ⟨trivial, trivial⟩
    | complex => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  refine ⟨fun Z V _ W hW => ?_, fun Z V _ W hW c => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hW
    refine ⟨low, fun _ => ⟨fin, ?_⟩⟩
    have z : abs1 ((zeroPair k).val - ((zeroPair k).val - 0)) = 0 := by
      rw [sub_zero, sub_self]
      simp [abs1]
    rw [z]
    have := NumOf.size_nonneg (zeroPair k).hi
    have := NumOf.size_nonneg (zeroPair k).lo
    have : 0 ≤ abs1 (0 : ℂ) := by simp [abs1]
    positivity
  · obtain ⟨rfl, rfl, rfl⟩ := hW
    have e : toD (zeroPair k) c = (float64Zero, float64Zero) := by
      unfold zeroPair
      rw [toD_fromD]
    have p : part c (0 : ℂ) = 0 := by unfold part; split <;> simp
    rw [e, p]
    exact zero_sub1

/-- A candidate 0. -/
def zeroQuant (_ _ _ _ : ℕ) : Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)) := pure (fun _ _ => 0, fun _ => float64Zero)

lemma zeroQuant_spec : Quantised (fun _ => True) zeroQuant := by
  intro i0 i1 a b q hq i _
  obtain rfl := Prog.mem_pure.1 hq
  refine ⟨fun _ _ => trivial, ?_, trivial, ?_, ?_⟩ <;> simp [val_float64Zero]

/-- At most 16384 rows are one strip. -/
lemma one_strip (m : ℕ) (m0 : 0 < m) (m1 : m ≤ 16384) : cutRange 0 m ROW_CHUNK = [(0, m)] := by
  have c : ceilDiv (m - 0) ROW_CHUNK = 1 := by
    unfold ceilDiv ROW_CHUNK
    omega
  unfold cutRange
  rw [c]
  have h : min m ROW_CHUNK = m := by
    unfold ROW_CHUNK
    omega
  simp [List.range_one, h]

/-- A run of one block exists, with the wrapper of `abs_sums`, the candidate 0 and any subtraction `sub` that answers
for `Z = 0` on the pairs of the state: at most 16384 rows, at most 512 columns. -/
theorem rest_block_exists (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (cx : Bool)
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K : ℕ) (m0 : 0 < m) (m1 : m ≤ 16384) (K0 : 0 < K) (K1 : K ≤ 512)
    (s : DenseState k) (hs : ∀ p, ∃ W, W ∈ sub 0 (s.work p)) :
    ∃ t, t ∈ eliminate_rest sub (absRect M) zeroQuant cx G0 neg0 m K s := by
  have leaf : ∃ t, t ∈ dense_leaf_rest sub (absRect M) zeroQuant G0 neg0 m 0 K s := by
    unfold dense_leaf_rest
    refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
    unfold _Sweep.panel
    rw [one_strip m m0 m1, List.foldlM_cons]
    refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
    unfold dense_strip
    refine Prog.exists_bind (Prog.exists_pure _) fun q hq => ?_
    obtain rfl := Prog.mem_pure.1 hq
    refine Prog.exists_bind (Prog.exists_each fun p => ?_) fun W _ => ?_
    · dsimp only
      split
      · rename_i hp
        have z : update_Z (fun i c => if i ∈ Finset.Ico 0 m ∧ c ∈ Finset.Ico 0 K then (0 : ℂ)
            else if c ∈ Finset.Ico 0 K then 0 else s.F i c) G0 (signOf neg0) 0 K p = 0 := by
          unfold update_Z
          refine Finset.sum_eq_zero fun c hc => ?_
          have h0 : ∀ i, (if i ∈ Finset.Ico 0 m ∧ c ∈ Finset.Ico 0 K then (0 : ℂ)
              else if c ∈ Finset.Ico 0 K then 0 else s.F i c) = 0 := fun i => by
            rw [if_pos hc]
            split <;> rfl
          dsimp only
          rw [h0, zero_mul, zero_mul]
        exact z.symm ▸ hs p
      · exact Prog.exists_pure _
    · refine Prog.exists_bind ?_ fun _ _ => Prog.exists_pure _
      unfold absRect
      refine Prog.exists_bind (wrapper_exists M false false _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (fun h => Bool.noConfusion h)) fun _ _ => Prog.exists_pure _
  obtain ⟨t, ht⟩ := leaf
  refine ⟨(t, 1), ?_⟩
  unfold eliminate_rest _Sweep.recurse
  rw [dif_pos (show K - 0 ≤ 512 by omega)]
  exact ⟨t, ht, rfl⟩

/-- **A run exists**, with the wrapper of `abs_sums`: one block, at most 16384 rows. So `restElim_mem` gives an `F` and
a `σ` for which the field `elim` has a result. -/
theorem eliminate_rest_exists (M : ArithModel) (k : Kind) (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool)
    (m K x : ℕ) (m0 : 0 < m) (m1 : m ≤ 16384) (K0 : 0 < K) (K1 : K ≤ 512) :
    ∃ t, t ∈ eliminate_rest (zeroSub k) (absRect M) zeroQuant cx G0 neg0 m K
      (restState K x (fun _ => zeroPair k) (fun _ => float64Zero) (fun _ => float64Zero) float64Zero
        (fun _ _ => (float64Zero, float64Zero))) := by
  refine rest_block_exists M (zeroSub k) cx G0 neg0 m K m0 m1 K0 K1 _ fun p => ⟨zeroPair k, rfl, ?_, rfl⟩
  change (if h : p.1 = x ∧ p.2 < K then fromD (fun _ => (float64Zero, float64Zero)) else zeroPair k) = _
  split <;> rfl

/-- What a run of one block does, with the candidate 0 and a subtraction that changes nothing: the pairs stay, the one
norm added to `q` is 0, the factor of the rows is 0 and the returned number is 1. -/
theorem rest_keeps {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)} (keep : ∀ Z V, ∀ W ∈ sub Z V, W = V)
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K : ℕ) (m0 : 0 < m) (m1 : m ≤ 16384) (K1 : K ≤ 512)
    (s : DenseState k) (t : DenseState k × ℕ) (ht : t ∈ eliminate_rest sub absR zeroQuant cx G0 neg0 m K s) :
    t.1.work = s.work ∧ (∀ x < m, t.1.sq x = s.sq x ++ [float64Zero]) ∧ (∀ x < m, ∀ n < K, t.1.F x n = 0) ∧
      t.2 = 1 := by
  unfold eliminate_rest _Sweep.recurse at ht
  rw [dif_pos (show K - 0 ≤ 512 by omega)] at ht
  obtain ⟨t', ht', e⟩ := ht
  obtain rfl : t = (t', 1) := e
  unfold dense_leaf_rest at ht'
  obtain ⟨v, hv, e⟩ := ht'
  obtain rfl := Prog.mem_pure.1 e
  unfold _Sweep.panel at hv
  rw [one_strip m m0 m1, List.foldlM_cons] at hv
  obtain ⟨w, hw, e⟩ := hv
  obtain rfl : v = w := e
  unfold dense_strip at hw
  obtain ⟨q, hq, W, hW, a, -, e⟩ := hw
  obtain rfl := Prog.mem_pure.1 hq
  obtain rfl := Prog.mem_pure.1 e
  refine ⟨funext fun p => ?_, fun x hx => ?_, fun x hx n hn => ?_, rfl⟩
  · have h := hW p
    dsimp only at h
    split at h
    · exact keep _ _ _ h
    · exact Prog.mem_pure.1 h
  · have i : x ∈ Finset.Ico 0 m := Finset.mem_Ico.2 ⟨Nat.zero_le _, hx⟩
    change (if x ∈ Finset.Ico 0 m then s.sq x ++ [float64Zero] else s.sq x) = _
    rw [if_pos i]
  · have i : x ∈ Finset.Ico 0 m ∧ n ∈ Finset.Ico 0 K :=
      ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, hx⟩, Finset.mem_Ico.2 ⟨Nat.zero_le _, hn⟩⟩
    change (if x ∈ Finset.Ico 0 m ∧ n ∈ Finset.Ico 0 K then (0 : ℂ) else _) = 0
    rw [if_pos i]

end Common.SweepLink
