import Audit.elimination.numeric

/-!
# One packed front from its calls

`elimination/factor.py`, `PackedFront.run` (lines 737-754). The theorems of `Audit/elimination/factor.lean` speak of one
own row (`pivot_tiles.contract`, `rows_of_x.contract`) or of one place of `R × R` (`schur_complement.contract`). Here
all rows and all places of one front are put together, with ONE factor `F` and ONE list of signs `sg`:

* `FrontCalls`: the numbers of one front; `FrontRun`: what the calls and the program around them give for them;
* `packed_facts`: `eliminate_fronts.PackedFacts`, if the tests of `conclude` pass;
* `packed_turn`: `eliminate_fronts.PackedTurn`, what `eliminate_fronts.contract` asks of a packed front.

So a packed front no longer needs the model `PackedInput`. What is left is the list of fields of `FrontRun`. They say
which rows and columns the program hands to the calls, and that the parts are loaded; no field is an inequality about
the elimination of the front as a whole. Page: `Audit/elimination/factor.md`, `PackedFront.run`.
-/

open NSOrbit NSOrbit.KitFloat Common
open scoped BigOperators ComplexConjugate Matrix

namespace elimination.packed_calls

open elimination.factor elimination.numeric
open arith.kernels.front_kernels (Scaled)
open NSOrbit.LapRnd121Sums (Chain)

/-! ## The last pairs of one row -/

variable {d : ℕ}

/-- The columns of the places of a row, chunk after chunk. -/
def columnsOf (Cs : List (RowChunk d)) : List ℕ := Cs.flatMap fun C => List.ofFn C.col

/-- The last pairs of a row with their columns. -/
def lastPairs (res : List ((C : RowChunk d) × (Fin C.nj → DPair d))) : List (ℕ × DPair d) :=
  res.flatMap fun e => List.ofFn fun j => (e.1.col j, e.2 j)

/-- The last pair in column `j`. -/
noncomputable def lastAt (res : List ((C : RowChunk d) × (Fin C.nj → DPair d))) (j : ℕ) : DPair d :=
  ((lastPairs res).getD j (0, fun _ => (float64Zero, float64Zero))).2

private lemma lastPairs_cols (res : List ((C : RowChunk d) × (Fin C.nj → DPair d))) :
    (lastPairs res).map Prod.fst = columnsOf (res.map Sigma.fst) := by
  induction res with
  | nil => rfl
  | cons e res ih =>
    unfold lastPairs columnsOf at ih ⊢
    rw [List.flatMap_cons, List.map_append, ih, List.map_cons, List.flatMap_cons, List.map_ofFn]
    rfl

private lemma lastAt_mem {res : List ((C : RowChunk d) × (Fin C.nj → DPair d))} {n : ℕ}
    (cols : columnsOf (res.map Sigma.fst) = List.range n) {j : ℕ} (hj : j < n) :
    ∃ e ∈ res, ∃ a : Fin e.1.nj, e.1.col a = j ∧ lastAt res j = e.2 a := by
  have h := (lastPairs_cols res).trans cols
  have len : (lastPairs res).length = n := by simpa using congrArg List.length h
  have hl : j < (lastPairs res).length := by omega
  have fst : ((lastPairs res)[j]).1 = j := by
    have g : ((lastPairs res).map Prod.fst)[j]'(by simpa using hl) = (List.range n)[j]'(by simpa using hj) := by
      simp only [h]
    simpa using g
  have at' : lastAt res j = ((lastPairs res)[j]).2 := by
    unfold lastAt; rw [List.getD_eq_getElem _ _ hl]
  have mem : (lastPairs res)[j] ∈ lastPairs res := List.getElem_mem hl
  obtain ⟨e, he, m⟩ := List.mem_flatMap.1 mem
  obtain ⟨a, ha⟩ := (List.mem_ofFn' _ _).1 m
  refine ⟨e, he, a, ?_, ?_⟩
  · rw [← fst, ← ha]
  · rw [at', ← ha]

private lemma sum_lastAt {res : List ((C : RowChunk d) × (Fin C.nj → DPair d))} {n : ℕ}
    (cols : columnsOf (res.map Sigma.fst) = List.range n) :
    (res.map fun e => ∑ j, absHi (e.2 j)).sum = ∑ j ∈ Finset.range n, absHi (lastAt res j) := by
  have len : (lastPairs res).length = n := by
    simpa using congrArg List.length ((lastPairs_cols res).trans cols)
  have a : ∀ l : List ((C : RowChunk d) × (Fin C.nj → DPair d)),
      (l.map fun e => ∑ j, absHi (e.2 j)).sum = ((lastPairs l).map fun q => absHi q.2).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      unfold lastPairs at ih ⊢
      rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append, List.map_ofFn,
        List.sum_ofFn]
      rfl
  rw [a, ← len, Finset.sum_range, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lastAt
  rw [List.getD_eq_getElem _ _ j.2]

private lemma absHi_nn (V : DPair d) : 0 ≤ absHi V := by
  unfold absHi
  exact Finset.sum_nonneg fun c _ => abs_nonneg _

private lemma rowSum_eq {res : List ((C : RowChunk d) × (Fin C.nj → DPair d))} {n : ℕ}
    (cols : columnsOf (res.map Sigma.fst) = List.range n) :
    rowSum res = ∑ j ∈ Finset.range n, absHi (lastAt res j)
      + ((res.map Sigma.fst).map fun C => C.inT + C.colT).sum := by
  rw [← sum_lastAt cols, List.map_map, ← List.sum_map_add]
  unfold rowSum
  congr 1
  refine List.map_congr_left fun e _ => ?_
  exact add_assoc _ _ _

private lemma loop_cols (M : ArithModel) : ∀ (Cs : List (RowChunk d)) (s t : RowSums)
    (res : List ((C : RowChunk d) × (Fin C.nj → DPair d))),
    (t, res) ∈ PackedFront.rows_of_x.loop M Cs s → res.map Sigma.fst = Cs := by
  intro Cs
  induction Cs with
  | nil =>
    intro s t res out
    obtain ⟨-, er⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    subst er; rfl
  | cons C Cs ih =>
    intro s t res out
    unfold PackedFront.rows_of_x.loop at out
    obtain ⟨V, -, out⟩ := Prog.mem_bind.1 out
    obtain ⟨o, -, out⟩ := Prog.mem_bind.1 out
    obtain ⟨⟨t', rest⟩, hr, out⟩ := Prog.mem_bind.1 out
    obtain ⟨-, er⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
    subst er
    rw [List.map_cons, ih _ _ _ hr]

private lemma scaled_cols (scale : DPair d → Prog (DPair d)) : ∀ Cs Cs' : List (RowChunk d),
    Cs' ∈ PackedFront.rows_of_x.scaled scale Cs → columnsOf Cs' = columnsOf Cs := by
  intro Cs
  induction Cs with
  | nil =>
    intro Cs' h
    obtain rfl := Prog.mem_pure.1 h
    rfl
  | cons C Cs ih =>
    intro Cs' h
    unfold PackedFront.rows_of_x.scaled at h
    obtain ⟨V, -, h⟩ := Prog.mem_bind.1 h
    obtain ⟨rest, hr, h⟩ := Prog.mem_bind.1 h
    obtain rfl := Prog.mem_pure.1 h
    have e := ih rest hr
    unfold columnsOf at e ⊢
    rw [List.flatMap_cons, List.flatMap_cons, e]

/-- What `rows_of_x.contract` does not say: the places are those of the chunks, in order, and line 926. -/
private lemma rest_cols (M : ArithModel) {forms : List (ℕ → Option (Float64Val × ℤ))} {e : ℕ → ℤ} {i : ℕ} {p : ℤ}
    {amax : Float64Val} {scale : DPair d → Prog (DPair d)} {addends : List ((ℕ → ℤ) × (ℕ → ℕ))}
    {Cs : List (RowChunk d)} {r q : Float64Val} {rounds : ℕ} {o : XOut d}
    (out : o ∈ PackedFront.rows_of_x M forms e i p amax scale addends Cs r q rounds) :
    columnsOf (o.res.map Sigma.fst) = columnsOf Cs ∧
      o.amax = M.mul_rn amax (arith.residue_product.exact_pow2 (-(max p 0))) := by
  unfold PackedFront.rows_of_x at out
  obtain ⟨Cs', hs, out⟩ := Prog.mem_bind.1 out
  obtain ⟨⟨t, res⟩, hl, out⟩ := Prog.mem_bind.1 out
  obtain ⟨_, -, out⟩ := Prog.mem_bind.1 out
  obtain rfl := Prog.mem_pure.1 out
  refine ⟨?_, rfl⟩
  change columnsOf (res.map Sigma.fst) = _
  rw [loop_cols M _ _ _ _ hl, scaled_cols scale _ _ hs]

/-! ## The front -/

/-- The numbers of one front. `i`, `j` are places, `0 ≤ i < k + m`; the first `k` are the pivots. -/
structure FrontCalls (d k m : ℕ) where
  /-- The factor and the signs, the same for all rows and chunks. -/
  F : ℕ → ℕ → ℂ
  sg : ℕ → ℝ
  /-- The end of the block of columns of a row, `min(k, col_limit)`; `k` for a row of `R`. -/
  endb : ℕ → ℕ
  /-- The end of the chunk of a pivot. -/
  endc : ℕ → ℕ
  /-- The losses and exponents of the parts at a place, as `pending_surplus` reads them. -/
  forms : List (ℕ → Option (Float64Val × ℤ))
  /-- `provisional_exponents`, line 679, and the proposals of line 922. -/
  e1 : ℕ → ℤ
  prop : ℕ → ℤ
  /-- The exact entry of the sum of the parts, without their losses, in the final scale. -/
  x : ℕ → ℕ → ℂ
  chunks : ℕ → List (RowChunk d)
  rounds0 : ℕ → ℕ
  /-- What `pivot_tiles` gives for a pivot row, and `rows_of_x` for a row of `R`. -/
  T : ℕ → RowSums
  res : ℕ → List ((C : RowChunk d) × (Fin C.nj → DPair d))
  X : ℕ → XOut d
  scale : ℕ → DPair d → Prog (DPair d)
  addends : ℕ → List ((ℕ → ℤ) × (ℕ → ℕ))
  /-- `amax` after the load of the pivot columns, of `R × R`, and at the end (1103). -/
  amax1 : ℕ → Float64Val
  amax2 : ℕ → Float64Val
  amax : ℕ → Float64Val
  /-- `schur_complement`: the loaded pairs, line 1064, the last pairs and the whole numbers. -/
  loaded2 : ℕ → ℕ → DPair d
  sub2 : ℕ → ℕ → DPair d → Prog (DPair d)
  W2 : ℕ → ℕ → DPair d
  N2 : ℕ → ℕ → Fin d → ℤ
  /-- What line 948 adds into `r` of a pivot row, as an exact amount; `r_all` of line 1136; `q`; `rounds`. -/
  colX : ℕ → ℝ
  r : ℕ → Float64Val
  q : ℕ → Float64Val
  rounds : ℕ
  /-- Roundings to nearest, and all additions, between `r` of one row and `r_all`. -/
  late : ℕ
  lateUp : ℕ

namespace FrontCalls

variable {k m : ℕ} (B : FrontCalls d k m)

/-- What line 963 adds to the exponent: nothing for a pivot. -/
def e2 (i : ℕ) : ℤ := if i < k then 0 else max (B.prop i) 0

/-- The last pair at `(i, j)`, `j ≤ i`. -/
noncomputable def pair (i j : ℕ) : DPair d :=
  if j < k then lastAt (if i < k then B.res i else (B.X i).res) j else B.W2 i j

/-- The exact loss of the parts at a place, in the final scale. -/
noncomputable def loss (i : ℕ) : ℝ :=
  ((B.forms.filterMap fun S => S i).map fun t => t.1.val * (4 : ℝ) ^ (t.2 - (B.e1 i + B.e2 i))).sum

/-- The number of a pair. -/
noncomputable def num (W : DPair d) : ℂ :=
  ⟨if h : 0 < d then val2 (W ⟨0, h⟩) else 0, if h : 1 < d then val2 (W ⟨1, h⟩) else 0⟩

/-- The residual at `(i, j)`; on the diagonal the real part only. -/
noncomputable def last (i j : ℕ) : ℂ := if i = j then ((num (B.pair i j)).re : ℂ) else num (B.pair i j)

/-- The data of `turn_packed` that these numbers are; `v`: what was taken off the diagonal. -/
noncomputable def data (v : Fin (k + m) → ℝ) : eliminate_fronts.PackedData k m where
  T := B.rounds + B.forms.length + 1
  N := B.forms.length
  rounds := B.rounds
  r i := B.r i
  q i := B.q i
  amax i := B.amax i
  F i c := B.F i c
  σ c := B.sg c
  e i := B.e1 i + B.e2 i
  Ns a b := (if h : 0 < d then B.N2 (k + a) (k + b) ⟨0, h⟩ else 0, if h : 1 < d then B.N2 (k + a) (k + b) ⟨1, h⟩ else 0)
  x i j := B.x i j
  w i j := B.last i j
  wh i j := absHi (B.pair i j)
  v := v
  p i := B.loss i

end FrontCalls

/-- **What the calls of one packed front give.** The lines are those of `elimination/factor.py`; `d = cx + 1`. -/
structure FrontRun (M : ArithModel) (cx : Bool) (k m : ℕ) (δ : Float64Val)
    (B : FrontCalls (cx.toNat + 1) k m) : Prop where
  /-- Line 670; `numeric.py:108` and the repetition 346-354; the memory. -/
  kpos : 0 < k
  small : k + m < 2 ^ 30
  deltafin : δ.IsFin
  dsmall : δ.val ≤ 1
  /-- At most `2^20` parts: no line tests it, on the certified data it is so (`LIMITS.md`, row 24). -/
  parts : B.forms.length ≤ 2 ^ 20
  /-- Line 690 (it starts at 1), and at most 16 blocks in a chunk. -/
  rounds1 : 1 ≤ B.rounds
  rounds_few : B.rounds ≤ 2 ^ 21
  /-- Lines 742-743. -/
  signs : ∀ c, B.sg c = 1 ∨ B.sg c = -1
  /-- A real run has real arrays (654, 663). -/
  real : cx = false → (∀ i j, (B.x i j).im = 0) ∧ ∀ i c, (B.F i c).im = 0
  /-- `FactorStore.store`, conclusion: 0 behind the block of the row. `F` has `k` columns. -/
  behind : ∀ i c, B.endb i ≤ c → B.F i c = 0
  ends : ∀ i, B.endb i ≤ k ∧ (i < k → B.endb i ≤ B.endc i ∧ B.endc i ≤ k)
  /-- Lines 783-844 for each pivot row, 913-958 for each row of `R`. The passes treat each own row once
  (`_pass_range`, `_passes_of_chunk`), each row is an own row of one card. `r` and `q` start at 0 (685, 688). -/
  pivot : ∀ i < k, (B.T i, B.res i) ∈ PackedFront.pivot_tiles M (pending_surplus M B.forms B.e1 i) δ (B.chunks i)
    float64Zero float64Zero (B.rounds0 i)
  rest : ∀ i, k ≤ i → i < k + m → B.X i ∈ PackedFront.rows_of_x M B.forms B.e1 i (B.prop i) (B.amax1 i) (B.scale i)
    (B.addends i) (B.chunks i) float64Zero float64Zero (B.rounds0 i)
  /-- The same `F` and `sg` for all rows and chunks: `sub` from `callees_sub` or `packed_sub`, the other fields from
  the sweep (`SweepLinkTile`, `SweepLinkRest`). The stored rows are read again unchanged (`RowFeed._issue`). -/
  callees : ∀ i < k + m, ∀ C ∈ B.chunks i, Callees B.F (fun c => (B.sg c : ℂ)) i C
  /-- The chunks of a row (783-785, 929-930), and their places: `j ≤ i` for a pivot row, all pivots for a row of `R`. -/
  cover : ∀ i < k + m, Chain ((B.chunks i).map fun C => (C.j0, C.j1)) 0 (if i < k then B.endc i else k)
  columns : ∀ i < k + m, columnsOf (B.chunks i) = List.range (if i < k then i + 1 else k)
  blocks : ∀ i < k + m, ∀ C ∈ B.chunks i, ∀ a, C.eb a = B.endb (C.col a)
  diag : ∀ i < k, ∀ C ∈ B.chunks i, ∀ a, C.diag = some a ↔ C.col a = i
  below : ∀ i, k ≤ i → i < k + m → ∀ C ∈ B.chunks i, C.diag = none ∧ C.tile = false ∧ C.colT = 0
  /-- Counts: `k / 512` blocks and `k / w` chunks. -/
  few : ∀ i < k + m, B.rounds0 i ≤ 2 ^ 21 ∧ ((B.chunks i).map fun C => C.nb + 1).sum ≤ 2 ^ 20 ∧
    ((B.chunks i).map fun C => C.nb).sum ≤ 2 ^ 20 ∧ (B.chunks i).length + 1 + B.late ≤ 2 ^ 19
  /-- `scale_pow2` without a report (925). -/
  scaled : ∀ i, k ≤ i → i < k + m → ∀ V V', V' ∈ B.scale i V → max (B.prop i) 0 ≤ 900 ∧ ∀ c,
    Scaled M false (-(max (B.prop i) 0)) (V c).1 (V' c).1 ∧ Scaled M false (-(max (B.prop i) 0)) (V c).2 (V' c).2
  /-- `_Prefetch._load`: at most one rounded addition for each part; `amax` starts at 0 and is only raised. -/
  amax_nn : ∀ i, NonNegOrInf (B.amax1 i) ∧ NonNegOrInf (B.amax2 i)
  load : ∀ i < k + m, ∀ C ∈ B.chunks i, ∀ a, (B.amax1 i).IsFin →
    ∑ c, |part c (B.x i (C.col a)) * (2 : ℝ) ^ B.e2 i - val2 (C.loaded a c)|
        ≤ B.forms.length * (3 * u ^ 2 * (1 + 4 * u)) * (B.amax1 i).val ∧
      ∑ c, (|(C.loaded a c).1.val| + |(C.loaded a c).2.val|) ≤ (1 + 2 ^ (-51 : ℤ)) * (B.amax1 i).val
  /-- The parts have real diagonals. -/
  real_diag : ∀ i, (B.x i i).im = 0
  imag : ∀ i < k, ∀ C ∈ B.chunks i, ∀ a, C.col a = i → ∀ c, c.val ≠ 0 → C.loaded a c = (float64Zero, float64Zero)
  /-- Lines 1022-1100 for each place of `R × R` on and below the diagonal: the passes contain it once. -/
  schur : ∀ i j, k ≤ j → j ≤ i → i < k + m → (B.W2 i j, B.N2 i j) ∈
    PackedFront.schur_complement M (B.X i).pending (decide (i = j)) (B.loaded2 i j) (B.sub2 i j)
  /-- Line 1064: `packed_schur_sub` (`Audit/Common/GapSubPacked.lean`). -/
  schur_sub : ∀ i j, k ≤ j → j ≤ i → i < k + m → ∀ V W, W ∈ B.sub2 i j V → ∀ c,
    Sub1 (part c (update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 k (i, j))) (V c) (W c)
  load2 : ∀ i j, k ≤ j → j ≤ i → i < k + m → (B.amax2 i).IsFin →
    ∑ c, |part c (B.x i j) - val2 (B.loaded2 i j c)| ≤ B.forms.length * (3 * u ^ 2 * (1 + 4 * u)) * (B.amax2 i).val ∧
      ∑ c, (|(B.loaded2 i j c).1.val| + |(B.loaded2 i j c).2.val|) ≤ (1 + 2 ^ (-51 : ℤ)) * (B.amax2 i).val
  imag2 : ∀ i, k ≤ i → i < k + m → ∀ c, c.val ≠ 0 → B.loaded2 i i c = (float64Zero, float64Zero)
  /-- Line 1103: `amax` at the end is at least each of the three. -/
  amax_max : ∀ i < k + m, ∀ L, Float64Val.le (B.amax i) L → (i < k → Float64Val.le (B.amax1 i) L) ∧
    (k ≤ i → Float64Val.le (B.X i).amax L ∧ Float64Val.le (B.amax2 i) L)
  /-- The parts: losses `≥ 0`; no underflow, by the test of every diagonal entry (`kernels/factor.cu:202-205`). -/
  losses : ∀ S ∈ B.forms, ∀ i t, S i = some t → NonNegOrInf t.1
  no_underflow : ∀ i < k + m, ∀ S ∈ B.forms, ∀ t, S i = some t →
    -304 ≤ t.2 - (B.e1 i + B.e2 i) ∨ t.1.val ≤ 2 ^ (150 : ℤ)
  /-- Lines 828, 838, 947: the largest of all rounds. -/
  rounds_max : (∀ i < k, (B.T i).rounds ≤ B.rounds) ∧ ∀ i, k ≤ i → i < k + m → (B.X i).sums.rounds ≤ B.rounds
  /-- From `r` of a row to `r_all`: the column sums of line 948 for a pivot row (upwards), then the sum over the cards
  (1136, to nearest). Asked only for the exact sum of the row, not for every `S`: with several cards the summands of a
  pivot row stand on several cards, `(B.T i).r` is the sum that one card would hold, and only the exact sums agree. By
  hand on the page. `r0` is finite for a pivot by the test of line 1148 (its loss is below `δ`). -/
  gather : ∀ i < k + m, ∀ r0 S, r0 = (if i < k then (B.T i).r else (B.X i).sums.r) →
    S = rowSum (if i < k then B.res i else (B.X i).res) →
    ((B.r i).IsFin → (i < k → Float64Val.lt
      (PackedFront.conclude.loss M cx (B.r i) (B.rounds + B.forms.length + 1) (k + m)) δ) → r0.IsFin) ∧
    ∀ n a, Low n 0 S r0 → Up a S r0 → Low (n + B.late) 0 (S + if i < k then B.colX i else 0) (B.r i) ∧
      Up (a + B.lateUp) (S + if i < k then B.colX i else 0) (B.r i)
  late_few : B.lateUp ≤ 2 ^ 51
  /-- **The column sums**: for a pivot `i`, the rows further down of its tile (`inT`), the passes below the tile
  (`colT`) and the rows of `R` (`colX`) are all rows `j > i`, each once: `|W.hi|_1` at the places `(j, i)`. -/
  column_sum : ∀ i < k, ((B.chunks i).map fun C => C.inT + C.colT).sum + B.colX i
    = ∑ j ∈ Finset.Ico (i + 1) (k + m), absHi (B.pair j i)

/-! ## Small lemmas -/

private lemma part_num (d2 : d ≤ 2) (W : DPair d) (c : Fin d) : part c (FrontCalls.num W) = val2 (W c) := by
  obtain ⟨c, hc⟩ := c
  have : c = 0 ∨ c = 1 := by omega
  rcases this with rfl | rfl
  · simp [part, FrontCalls.num, hc]
  · simp [part, FrontCalls.num, hc]

private lemma part_sub (c : Fin d) (a b : ℂ) : part c (a - b) = part c a - part c b := by
  unfold part; split_ifs <;> simp

/-- A tested `amax` is finite and at most `8 d`. -/
private lemma test_val (M : ArithModel) (d1 : 1 ≤ d) (d2 : d ≤ 2) {a : Float64Val} (nn : NonNegOrInf a)
    (h : Float64Val.le a (lit M (8 * (d : ℝ)))) : a.IsFin ∧ a.val ≤ 8 * d := by
  have big : IsFloat64 (8 * (d : ℝ)) := by
    have : d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl
    · have e : (8 * ((1 : ℕ) : ℝ)) = 2 ^ (3 : ℤ) := by norm_num
      rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
    · have e : (8 * ((2 : ℕ) : ℝ)) = 2 ^ (4 : ℤ) := by norm_num
      rw [e]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have lv : lit M (8 * (d : ℝ)) = .finite _ big := roundRNVal_eq_self M big
  rw [lv] at h
  exact le_fin h trivial nn

private lemma load_num (N : ℕ) {a : ℝ} (a8 : a ≤ 8 * d) :
    N * (3 * u ^ 2 * (1 + 4 * u)) * a ≤ d * u ^ 2 * (25 * N) ∧
      (1 + 2 ^ (-51 : ℤ)) * a ≤ 8 * d * (1 + 2 ^ (-50 : ℤ)) := by
  have u0 : (0 : ℝ) ≤ u := u_nonneg
  constructor
  · refine (mul_le_mul_of_nonneg_left a8 (by positivity)).trans ?_
    have h : 24 * (1 + 4 * u) ≤ 25 := by norm_num [u]
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ N * u ^ 2 * d by positivity)
    linarith
  · refine (mul_le_mul_of_nonneg_left a8 (by positivity)).trans ?_
    have h : 1 + (2 : ℝ) ^ (-51 : ℤ) ≤ 1 + 2 ^ (-50 : ℤ) := by norm_num
    have := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 8 * d by positivity)
    linarith

/-! ## The places of one front -/

section Places

variable {M : ArithModel} {cx : Bool} {k m : ℕ} {δ : Float64Val} {B : FrontCalls (cx.toNat + 1) k m}

/-- The product of the rows `i` and `j` of the factor, over all pivot columns. -/
noncomputable def FrontCalls.prodAt {d k m : ℕ} (B : FrontCalls d k m) (i j : ℕ) : ℂ :=
  update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 k (i, j)

private lemma dims (cx : Bool) : 1 ≤ cx.toNat + 1 ∧ cx.toNat + 1 ≤ 2 := by cases cx <;> simp

/-- The columns behind the block of the row `j` give nothing. -/
private lemma prod_short (R : FrontRun M cx k m δ B) (i j : ℕ) :
    update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 (B.endb j) (i, j) = B.prodAt i j := by
  unfold FrontCalls.prodAt update_Z
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right (R.ends j).1) fun c _ h => ?_
  have : B.endb j ≤ c := by
    by_contra hc
    exact h (Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩)
  simp [R.behind j c this]

private lemma sg_props (R : FrontRun M cx k m δ B) (c : ℕ) : ‖(B.sg c : ℂ)‖ ≤ 1 ∧ ((B.sg c : ℂ)).im = 0 := by
  rcases R.signs c with h | h <;> simp [h]

/-- The row `i` as `pivot_tiles.contract` gives it. -/
private lemma pivot_row (R : FrontRun M cx k m δ B) {i : ℕ} (hi : i < k) :
    ∑ c ∈ Finset.range (B.endc i), ‖B.F i c‖ ^ 2 ≤ 1 ∧
    (B.res i).map Sigma.fst = B.chunks i ∧ B.rounds0 i ≤ (B.T i).rounds ∧ (B.T i).rounds ≤ 2 ^ 21 ∧
    (∀ n a S, Low n 0 S float64Zero → Up a S float64Zero →
      Low (n + (B.chunks i).length) 0 (S + rowSum (B.res i)) (B.T i).r ∧
      Up (a + (B.chunks i).length * 2 ^ 32) (S + rowSum (B.res i)) (B.T i).r) ∧
    (∀ e ∈ B.res i, ∀ j : Fin e.1.nj, ∀ (x : Fin (cx.toNat + 1) → ℝ) (N : ℕ),
      ∑ c ∈ Finset.range (B.endc i), ‖B.F (e.1.col j) c‖ ^ 2 ≤ 1 →
      ∑ c, |x c - val2 (e.1.loaded j c)| ≤ (cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N) →
      ∑ c, (|(e.1.loaded j c).1.val| + |(e.1.loaded j c).2.val|) ≤
        8 * (cx.toNat + 1 : ℕ) * (1 + 2 ^ (-50 : ℤ)) →
      (B.T i).r.IsFin →
      (e.1.diag ≠ some j → OffPlace x (update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 (e.1.eb j) (i, e.1.col j)) (e.2 j)
        ((cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * (B.T i).rounds))) ∧
      (e.1.diag = some j → e.1.col j = i →
        (∀ c : Fin (cx.toNat + 1), c.val ≠ 0 → e.1.loaded j c = (float64Zero, float64Zero) ∧ x c = 0) →
        DiagPlace x (update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 (e.1.eb j) (i, e.1.col j))
          (M.add_rn (pending_surplus M B.forms B.e1 i) δ) (e.2 j)
          ((cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * (B.T i).rounds)))) :=
  PackedFront.pivot_tiles.contract M (dims cx).1 (dims cx).2 B.F (fun c => (B.sg c : ℂ)) i (B.endc i)
    (sg_props R) (pending_surplus M B.forms B.e1 i) δ float64Zero float64Zero (B.rounds0 i) (B.chunks i)
    (R.callees i (by omega)) (by have h := R.cover i (by omega); rwa [if_pos hi] at h) (R.few i (by omega)).1
    Low.zero (by rw [zero_add]; exact (R.few i (by omega)).2.1) (by rw [zero_add]; exact (R.few i (by omega)).2.2.1)
    (B.T i) (B.res i) (R.pivot i hi)

/-- The row `i` of `R` as `rows_of_x.contract` gives it. -/
private lemma rest_row (R : FrontRun M cx k m δ B) {i : ℕ} (ki : k ≤ i) (hi : i < k + m) :
    ((B.X i).e = B.e1 i + max (B.prop i) 0 ∧ B.e1 i ≤ (B.X i).e ∧
      (B.X i).units = (B.addends i).map fun S x =>
        S.1 x - (if S.2 x = i then B.e1 (S.2 x) + max (B.prop i) 0 else B.e1 (S.2 x))) ∧
    ∑ c ∈ Finset.range k, ‖B.F i c‖ ^ 2 ≤ 1 ∧
    ((B.X i).pending = pending_surplus M B.forms (fun l => if l = i then B.e1 l + max (B.prop i) 0 else B.e1 l) i ∧
      ((∀ S ∈ B.forms, ∀ t, S i = some t → NonNegOrInf t.1) →
        (∀ S ∈ B.forms, ∀ t, S i = some t →
          -304 ≤ t.2 - (B.e1 i + max (B.prop i) 0) ∨ t.1.val ≤ 2 ^ (150 : ℤ)) →
        B.forms.length ≤ 2 ^ 20 → (B.X i).pending.IsFin →
        (1 + 2 ^ (-31 : ℤ)) * ((B.forms.filterMap fun S => S i).map
          fun t => t.1.val * (4 : ℝ) ^ (t.2 - (B.e1 i + max (B.prop i) 0))).sum ≤ (B.X i).pending.val)) ∧
    (B.rounds0 i ≤ (B.X i).sums.rounds ∧ (B.X i).sums.rounds ≤ 2 ^ 21) ∧
    (∀ n a S, Low n 0 S float64Zero → Up a S float64Zero →
      Low (n + 1) 0 (S + rowSum (B.X i).res) (B.X i).sums.r ∧
      Up (a + (B.chunks i).length * 2 ^ 24 + 1) (S + rowSum (B.X i).res) (B.X i).sums.r) ∧
    (∀ entry ∈ (B.X i).res, ∃ C ∈ B.chunks i, ∃ (V W : Fin C.nj → DPair (cx.toNat + 1)),
      entry = ⟨{ C with loaded := V }, W⟩ ∧
      ∀ j : Fin C.nj, ∀ (x : Fin (cx.toNat + 1) → ℝ) (N : ℕ),
        ∑ c ∈ Finset.range k, ‖B.F (C.col j) c‖ ^ 2 ≤ 1 →
        (B.amax1 i).IsFin → 0 ≤ (B.amax1 i).val →
        ∑ c, |x c - val2 (C.loaded j c)| ≤ N * (3 * u ^ 2 * (1 + 4 * u)) * (B.amax1 i).val →
        ∑ c, (|(C.loaded j c).1.val| + |(C.loaded j c).2.val|) ≤ (1 + 2 ^ (-51 : ℤ)) * (B.amax1 i).val →
        Float64Val.le (B.X i).amax (lit M (8 * ((cx.toNat + 1 : ℕ) : ℝ))) → (B.X i).sums.r.IsFin →
        OffPlace (fun c => x c * (2 : ℝ) ^ (-(max (B.prop i) 0)))
          (update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 (C.eb j) (i, C.col j)) (W j)
          ((cx.toNat + 1 : ℕ) * u ^ 2 * (25 * N + 11 * (B.X i).sums.rounds) + 2 ^ (-1073 : ℤ))) :=
  PackedFront.rows_of_x.contract M (dims cx).1 (dims cx).2 B.F (fun c => (B.sg c : ℂ)) i k
    (fun c => (sg_props R c).1) B.forms B.e1 (B.prop i) (B.amax1 i) (B.scale i) (B.addends i) (B.chunks i)
    float64Zero float64Zero (B.rounds0 i) (R.callees i hi) (fun C h => (R.below i ki hi C h).1)
    (fun C h => (R.below i ki hi C h).2.1) (fun C h => (R.below i ki hi C h).2.2) (R.scaled i ki hi)
    (by have h := R.cover i hi; rwa [if_neg (by omega)] at h) (R.few i hi).1
    Low.zero (by rw [zero_add]; exact (R.few i hi).2.1) (by rw [zero_add]; exact (R.few i hi).2.2.1)
    (B.X i) (R.rest i ki hi)

/-- Every row of the factor has norm at most 1 (conclusion 1 of `pivot_tiles`, 2 of `rows_of_x`). -/
private lemma norms (R : FrontRun M cx k m δ B) {i : ℕ} (hi : i < k + m) :
    ∑ c ∈ Finset.range k, ‖B.F i c‖ ^ 2 ≤ 1 := by
  by_cases ik : i < k
  · obtain ⟨e1, e2⟩ := (R.ends i).2 ik
    have h := (pivot_row R ik).1
    have s : ∑ c ∈ Finset.range (B.endc i), ‖B.F i c‖ ^ 2 = ∑ c ∈ Finset.range k, ‖B.F i c‖ ^ 2 := by
      refine Finset.sum_subset (Finset.range_mono e2) fun c _ hc => ?_
      rw [Finset.mem_range, not_lt] at hc
      rw [R.behind i c (e1.trans hc), norm_zero]; norm_num
    rwa [s] at h
  · exact (rest_row R (not_lt.1 ik) hi).2.1

/-- The chunks and columns of the last pairs of a pivot row. -/
private lemma pivot_cols (R : FrontRun M cx k m δ B) {i : ℕ} (hi : i < k) :
    (B.res i).map Sigma.fst = B.chunks i ∧ columnsOf ((B.res i).map Sigma.fst) = List.range (i + 1) := by
  have a := (pivot_row R hi).2.1
  have b := R.columns i (by omega)
  rw [if_pos hi] at b
  exact ⟨a, by rw [a, b]⟩

private lemma rest_columns (R : FrontRun M cx k m δ B) {i : ℕ} (ki : k ≤ i) (hi : i < k + m) :
    columnsOf ((B.X i).res.map Sigma.fst) = List.range k := by
  have b := R.columns i hi
  rw [if_neg (by omega)] at b
  rw [(rest_cols M (R.rest i ki hi)).1, b]

/-- The tests of `conclude`: line 1135 and what line 1148 gives for `r_all`. -/
structure Tested (M : ArithModel) (cx : Bool) {k m : ℕ} (δ : Float64Val) (B : FrontCalls (cx.toNat + 1) k m) :
    Prop where
  amax : ∀ i < k + m, Float64Val.le (B.amax i) (lit M (8 * ((cx.toNat + 1 : ℕ) : ℝ)))
  r : ∀ i < k + m, (B.r i).IsFin
  loss : ∀ i < k, Float64Val.lt
    (PackedFront.conclude.loss M cx (B.r i) (B.rounds + B.forms.length + 1) (k + m)) δ

/-- The bound for the lost rounding at one place. -/
noncomputable def FrontCalls.lost {d k m : ℕ} (B : FrontCalls d k m) : ℝ :=
  d * u ^ 2 * (25 * B.forms.length + 11 * B.rounds) + 2 ^ (-1073 : ℤ)

private lemma lost_mono (B : FrontCalls (cx.toNat + 1) k m) {r : ℕ} (h : r ≤ B.rounds) :
    ((cx.toNat + 1 : ℕ) : ℝ) * u ^ 2 * (25 * B.forms.length + 11 * r) ≤ B.lost := by
  unfold FrontCalls.lost
  have hr : (r : ℝ) ≤ B.rounds := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_left (show 25 * (B.forms.length : ℝ) + 11 * r ≤ 25 * B.forms.length + 11 * B.rounds
    by linarith) (show (0 : ℝ) ≤ ((cx.toNat + 1 : ℕ) : ℝ) * u ^ 2 by positivity)
  have h2 : (0 : ℝ) ≤ 2 ^ (-1073 : ℤ) := by positivity
  linarith

/-- What stands at a place of a pivot row: conclusion 4 of `pivot_tiles`, for the whole product. -/
private lemma pivot_place (R : FrontRun M cx k m δ B) (t : Tested M cx δ B) {i j : ℕ} (hi : i < k) (ji : j ≤ i) :
    (j ≠ i → OffPlace (fun c => part c (B.x i j)) (B.prodAt i j) (B.pair i j) B.lost) ∧
    (j = i → DiagPlace (fun c => part c (B.x i j)) (B.prodAt i j) (M.add_rn (pending_surplus M B.forms B.e1 i) δ)
      (B.pair i j) B.lost) := by
  have him : i < k + m := by omega
  obtain ⟨cols, range⟩ := pivot_cols R hi
  obtain ⟨e, he, a, ca, la⟩ := lastAt_mem range (show j < i + 1 by omega)
  have eC : e.1 ∈ B.chunks i := by rw [← cols]; exact List.mem_map_of_mem he
  have pr : B.pair i j = e.2 a := by
    unfold FrontCalls.pair; rw [if_pos (by omega), if_pos hi, la]
  obtain ⟨-, -, -, -, -, place⟩ := pivot_row R hi
  have am := test_val M (dims cx).1 (dims cx).2 (R.amax_nn i).1 (((R.amax_max i him _ (t.amax i him)).1) hi)
  obtain ⟨l1, l2⟩ := R.load i him e.1 eC a am.1
  obtain ⟨n1, n2⟩ := load_num B.forms.length am.2
  have tr : (B.T i).r.IsFin := (R.gather i him _ _ (by rw [if_pos hi]) rfl).1 (t.r i him) (t.loss i)
  have partner : ∑ c ∈ Finset.range (B.endc i), ‖B.F (e.1.col a) c‖ ^ 2 ≤ 1 := by
    refine le_trans ?_ (norms R (show e.1.col a < k + m by omega))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ((R.ends i).2 hi).2) fun _ _ _ => sq_nonneg _
  have one : B.e2 i = 0 := by unfold FrontCalls.e2; rw [if_pos hi]
  simp only [one, zpow_zero, mul_one, ca] at l1
  have p := place e he a (fun c => part c (B.x i j)) B.forms.length partner (l1.trans n1) (l2.trans n2) tr
  have z : update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 (e.1.eb a) (i, e.1.col a) = B.prodAt i j := by
    rw [R.blocks i him e.1 eC a, ca]; exact prod_short R i j
  rw [z] at p
  have mono := lost_mono B (R.rounds_max.1 i hi)
  rw [pr]
  refine ⟨fun ne => ?_, fun eq => ?_⟩
  · obtain ⟨h1, h2⟩ := p.1 fun c => ne (ca.symm.trans ((R.diag i hi e.1 eC a).1 c))
    exact ⟨h1.trans mono, h2⟩
  · have ci : e.1.col a = i := ca.trans eq
    obtain ⟨v, s1, s2, s3, s4⟩ := p.2 ((R.diag i hi e.1 eC a).2 ci) ci fun c c1 =>
      ⟨R.imag i hi e.1 eC a ci c c1, by
        have := R.real_diag i
        simp [part, c1, eq, this]⟩
    exact ⟨v, s1, s2, s3, fun b => (s4 b).trans mono⟩

/-- What stands at a place of a row of `R` in a pivot column: conclusion 5 of `rows_of_x`. -/
private lemma rest_place (R : FrontRun M cx k m δ B) (t : Tested M cx δ B) {i j : ℕ} (ki : k ≤ i) (hi : i < k + m)
    (hj : j < k) : OffPlace (fun c => part c (B.x i j)) (B.prodAt i j) (B.pair i j) B.lost := by
  have ik : ¬ i < k := by omega
  obtain ⟨e, he, a, ca, la⟩ := lastAt_mem (rest_columns R ki hi) hj
  have pr : B.pair i j = e.2 a := by
    unfold FrontCalls.pair; rw [if_pos hj, if_neg ik, la]
  obtain ⟨-, -, -, -, -, place⟩ := rest_row R ki hi
  obtain ⟨C, hC, V, W, rfl, p⟩ := place e he
  have big := ((R.amax_max i hi _ (t.amax i hi)).2 ki).1
  have ea := (rest_cols M (R.rest i ki hi)).2
  have pn := (arith.residue_product.exact_pow2.contract (-(max (B.prop i) 0))).2.2.2.1
  have nn : NonNegOrInf (B.X i).amax := by rw [ea]; exact nonNegOrInf_mul_rn M (R.amax_nn i).1 pn
  have xf := (test_val M (dims cx).1 (dims cx).2 nn big).1
  have af : (B.amax1 i).IsFin := by rw [ea] at xf; exact (mul_rn_isFin_args M xf).1
  obtain ⟨l1, l2⟩ := R.load i hi C hC a af
  have tr : (B.X i).sums.r.IsFin := (R.gather i hi _ _ (by rw [if_neg ik]) rfl).1 (t.r i hi) (t.loss i)
  have e2 : B.e2 i = max (B.prop i) 0 := by unfold FrontCalls.e2; rw [if_neg ik]
  have ca' : C.col a = j := ca
  have h := p a (fun c => part c (B.x i (C.col a)) * (2 : ℝ) ^ B.e2 i) B.forms.length
    (norms R (show C.col a < k + m by omega)) af ((R.amax_nn i).1.2 af) l1 l2 big tr
  have back : (fun c : Fin (cx.toNat + 1) => part c (B.x i (C.col a)) * (2 : ℝ) ^ B.e2 i * (2 : ℝ) ^ (-(max (B.prop i) 0)))
      = fun c => part c (B.x i j) := by
    funext c
    rw [e2, mul_assoc, ← zpow_add₀ (two_ne_zero), add_neg_cancel, zpow_zero, mul_one, ca']
  have z : update_Z B.F B.F (fun c => (B.sg c : ℂ)) 0 (C.eb a) (i, C.col a) = B.prodAt i j := by
    rw [R.blocks i hi C hC a, ca']; exact prod_short R i j
  rw [z, back] at h
  have hr : ((B.X i).sums.rounds : ℝ) ≤ B.rounds := by exact_mod_cast R.rounds_max.2 i ki hi
  have mono : ((cx.toNat + 1 : ℕ) : ℝ) * u ^ 2 * (25 * B.forms.length + 11 * (B.X i).sums.rounds)
      + 2 ^ (-1073 : ℤ) ≤ B.lost := by
    unfold FrontCalls.lost
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
  rw [pr]
  exact ⟨h.1.trans mono, h.2⟩

/-- What stands at a place of `R × R`: the conclusions of `schur_complement`. -/
private lemma schur_place (R : FrontRun M cx k m δ B) (t : Tested M cx δ B) {i j : ℕ} (kj : k ≤ j) (ji : j ≤ i)
    (hi : i < k + m) :
    (∀ c, |val2 (B.pair i j c) - B.N2 i j c * (2 : ℝ) ^ (-92 : ℤ)| ≤ (2 : ℝ) ^ (-92 : ℤ)) ∧
    (j ≠ i → ∑ c, |part c (B.x i j) - part c (B.prodAt i j) - val2 (B.pair i j c)| ≤ B.lost) ∧
    (j = i → (∀ c : Fin (cx.toNat + 1), c.val ≠ 0 → B.N2 i j c = 0) ∧ ∃ v' : ℝ, (B.X i).pending.IsFin ∧
      (B.X i).pending.val ≤ v' ∧ ∑ c, |part c (B.x i j) - part c (B.prodAt i j) - (if c.val = 0 then v' else 0)
        - val2 (B.pair i j c)| ≤ B.lost) := by
  have pr : B.pair i j = B.W2 i j := by unfold FrontCalls.pair; rw [if_neg (by omega)]
  have am := test_val M (dims cx).1 (dims cx).2 (R.amax_nn i).2 ((R.amax_max i hi _ (t.amax i hi)).2 (by omega)).2
  obtain ⟨l1, l2⟩ := R.load2 i j kj ji hi am.1
  obtain ⟨n1, n2⟩ := load_num B.forms.length am.2
  obtain ⟨-, c2, -, c4, c5⟩ := PackedFront.schur_complement.contract M (dims cx).1 (dims cx).2 B.F
    (fun c => (B.sg c : ℂ)) i j k (sg_props R) (norms R hi) (norms R (by omega)) (B.X i).pending (decide (i = j))
    (B.loaded2 i j) (B.sub2 i j) (R.schur_sub i j kj ji hi) (fun c => part c (B.x i j)) B.forms.length (l1.trans n1)
    (l2.trans n2) (fun h => by
      obtain rfl := of_decide_eq_true h
      exact ⟨rfl, fun c c1 => ⟨R.imag2 i kj hi c c1, by simp [part, c1, R.real_diag i]⟩⟩)
    (B.W2 i j) (B.N2 i j) (R.schur i j kj ji hi)
  have mono := lost_mono B R.rounds1
  rw [Nat.cast_one, mul_one] at mono
  rw [pr]
  refine ⟨c2, fun ne => (c4 (decide_eq_false (Ne.symm ne))).trans mono, fun eq => ?_⟩
  obtain ⟨h1, v', h2, h3, h4⟩ := c5 (decide_eq_true eq.symm)
  exact ⟨fun c c1 => (h1 c c1).2, v', h2, h3, h4.trans mono⟩

/-- The product as an entry of the matrix product. -/
private lemma prod_matrix (B : FrontCalls (cx.toNat + 1) k m) (v : Fin (k + m) → ℝ) (i j : Fin (k + m)) :
    ((B.data v).F * Matrix.diagonal (fun c => ((B.data v).σ c : ℂ)) * (B.data v).Fᴴ) i j = B.prodAt i j := by
  rw [Matrix.mul_apply]
  unfold FrontCalls.prodAt update_Z
  rw [← Finset.range_eq_Ico, Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  rfl

/-- In a real run every number is real. -/
private lemma prod_real (R : FrontRun M cx k m δ B) (h : cx = false) (i j : ℕ) : (B.prodAt i j).im = 0 := by
  unfold FrontCalls.prodAt update_Z
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp [Complex.mul_im, (R.real h).2, (sg_props R c).2]

private lemma num_real (h : cx = false) (W : DPair (cx.toNat + 1)) : (FrontCalls.num W).im = 0 := by
  subst h; simp [FrontCalls.num]

/-- Off the diagonal: from the parts to `|·|_1`. -/
private lemma off_abs (R : FrontRun M cx k m δ B) (i j : ℕ) {L : ℝ}
    (h : ∑ c, |part c (B.x i j) - part c (B.prodAt i j) - val2 (B.pair i j c)| ≤ L) :
    abs1 (B.x i j - B.prodAt i j - FrontCalls.num (B.pair i j)) ≤ L := by
  rw [abs1_parts (dims cx).1 (dims cx).2 _ fun d1 => ?_]
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_)) h
    rw [part_sub, part_sub, part_num (dims cx).2]
  · have c0 : cx = false := by cases cx <;> simp_all
    simp [(R.real c0).1, prod_real R c0, num_real c0]

/-- On the diagonal only the real part counts. -/
private lemma diag_abs (R : FrontRun M cx k m δ B) (i : ℕ) {v L : ℝ}
    (h : ∑ c, |part c (B.x i i) - part c (B.prodAt i i) - (if c.val = 0 then v else 0) - val2 (B.pair i i c)| ≤ L) :
    abs1 (B.x i i - B.prodAt i i - (v : ℂ) - ((FrontCalls.num (B.pair i i)).re : ℂ)) ≤ L := by
  have pim : (B.prodAt i i).im = 0 := update_im (fun c => (sg_props R c).2) _ _
  have im0 : (B.x i i - B.prodAt i i - (v : ℂ) - ((FrontCalls.num (B.pair i i)).re : ℂ)).im = 0 := by
    simp [R.real_diag i, pim]
  unfold abs1
  rw [im0, abs_zero, add_zero]
  refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (fun c _ => abs_nonneg _)
    (Finset.mem_univ (⟨0, (dims cx).1⟩ : Fin (cx.toNat + 1)))).trans h)
  simp [part, FrontCalls.num]

private lemma num_re_le (W : DPair (cx.toNat + 1)) :
    abs1 ((FrontCalls.num W).re : ℂ) ≤ ∑ c, |val2 (W c)| := by
  have e : abs1 ((FrontCalls.num W).re : ℂ) = |val2 (W ⟨0, (dims cx).1⟩)| := by simp [abs1, FrontCalls.num]
  rw [e]
  exact Finset.single_le_sum (f := fun c => |val2 (W c)|) (fun c _ => abs_nonneg _) (Finset.mem_univ _)

private lemma num_abs (W : DPair (cx.toNat + 1)) : abs1 (FrontCalls.num W) = ∑ c, |val2 (W c)| := by
  rw [abs1_parts (dims cx).1 (dims cx).2 _ fun d1 => num_real (by cases cx <;> simp_all) W]
  exact Finset.sum_congr rfl fun c _ => by rw [part_num (dims cx).2]

/-- The sums `r`: the whole row of the Hermitian residual, without `R × R`. -/
private lemma row_sums (R : FrontRun M cx k m δ B) {i : ℕ} (hi : i < k + m) :
    ∃ n a : ℕ, n ≤ 2 ^ 20 ∧ a ≤ 2 ^ 52 ∧
      Low n 0 (∑ j ∈ Finset.range (k + m), if k ≤ i ∧ k ≤ j then 0 else absHi (B.pair (max i j) (min i j))) (B.r i) ∧
      Up a (∑ j ∈ Finset.range (k + m), if k ≤ i ∧ k ≤ j then 0 else absHi (B.pair (max i j) (min i j))) (B.r i) := by
  have few := (R.few i hi).2.2.2
  have lf := R.late_few
  by_cases ik : i < k
  · obtain ⟨cols, range⟩ := pivot_cols R ik
    obtain ⟨-, -, -, -, sums, -⟩ := pivot_row R ik
    obtain ⟨l1, u1⟩ := sums 0 0 0 Low.zero Up.zero
    obtain ⟨l2, u2⟩ := (R.gather i hi (B.T i).r (0 + rowSum (B.res i)) (by rw [if_pos ik]) (by rw [if_pos ik, zero_add])).2
      _ _ l1 u1
    rw [if_pos ik] at l2 u2
    have e : 0 + rowSum (B.res i) + B.colX i
        = ∑ j ∈ Finset.range (k + m), if k ≤ i ∧ k ≤ j then 0 else absHi (B.pair (max i j) (min i j)) := by
      rw [rowSum_eq range, cols, zero_add, add_assoc, R.column_sum i ik,
        ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ k + m by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [if_neg (by omega), max_eq_left (by omega), min_eq_right (by omega)]
        unfold FrontCalls.pair
        rw [if_pos (by omega), if_pos ik]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Ico.1 hj
        rw [if_neg (by omega), max_eq_right (by omega), min_eq_left (by omega)]
    rw [e] at l2 u2
    exact ⟨_, _, by omega, by omega, l2, u2⟩
  · have ki := not_lt.1 ik
    have range := rest_columns R ki hi
    obtain ⟨-, -, -, -, sums, place⟩ := rest_row R ki hi
    obtain ⟨l1, u1⟩ := sums 0 0 0 Low.zero Up.zero
    obtain ⟨l2, u2⟩ := (R.gather i hi (B.X i).sums.r (0 + rowSum (B.X i).res) (by rw [if_neg ik])
      (by rw [if_neg ik, zero_add])).2 _ _ l1 u1
    rw [if_neg ik] at l2 u2
    have none : (((B.X i).res.map Sigma.fst).map fun C => C.inT + C.colT).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hC
      obtain ⟨C, hB, V, W, rfl, -⟩ := place e he
      obtain ⟨-, b2, b3⟩ := R.below i ki hi C hB
      have b4 := (R.callees i hi C hB).inRest b2
      change C.inT + C.colT = 0
      rw [b3, b4, add_zero]
    have e : 0 + rowSum (B.X i).res + 0
        = ∑ j ∈ Finset.range (k + m), if k ≤ i ∧ k ≤ j then 0 else absHi (B.pair (max i j) (min i j)) := by
      rw [rowSum_eq range, none, zero_add, add_zero, add_zero,
        ← Finset.sum_range_add_sum_Ico _ (show k ≤ k + m by omega)]
      rw [Finset.sum_eq_zero (s := Finset.Ico k (k + m)) fun j hj => if_pos ⟨ki, (Finset.mem_Ico.1 hj).1⟩, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [if_neg (by omega), max_eq_left (by omega), min_eq_right (by omega)]
      unfold FrontCalls.pair
      rw [if_pos hj', if_neg ik]
    rw [e] at l2 u2
    exact ⟨_, _, by omega, by omega, l2, u2⟩

/-- What is known of the diagonal of one row: the amount `v'` taken off. -/
private lemma diag_row (R : FrontRun M cx k m δ B) (t : Tested M cx δ B) {i : ℕ} (hi : i < k + m) : ∃ v' : ℝ,
    (i < k → (M.add_rn (pending_surplus M B.forms B.e1 i) δ).IsFin ∧
      (M.add_rn (pending_surplus M B.forms B.e1 i) δ).val ≤ v') ∧
    (k ≤ i → B.loss i ≤ v') ∧
    ((i < k → abs1 (B.last i i) ≤ 401 / 100) →
      abs1 (B.x i i - B.prodAt i i - (v' : ℂ) - B.last i i) ≤ B.lost) := by
  have la : B.last i i = ((FrontCalls.num (B.pair i i)).re : ℂ) := by unfold FrontCalls.last; rw [if_pos rfl]
  by_cases ik : i < k
  · obtain ⟨v, s1, s2, -, s4⟩ := (pivot_place R t ik le_rfl).2 rfl
    refine ⟨v, fun _ => ⟨s1, s2⟩, fun h => absurd ik (by omega), fun b => ?_⟩
    rw [la] at b ⊢
    refine diag_abs R i (s4 fun c c0 => le_trans (le_of_eq ?_) (b ik))
    have : c = ⟨0, (dims cx).1⟩ := Fin.ext c0
    subst this
    simp [abs1, FrontCalls.num]
  · have ki := not_lt.1 ik
    obtain ⟨-, v, s1, s2, s4⟩ := (schur_place R t ki le_rfl hi).2.2 rfl
    refine ⟨v, fun h => absurd h ik, fun _ => ?_, fun _ => by rw [la]; exact diag_abs R i s4⟩
    obtain ⟨-, -, ⟨pe, -⟩, -⟩ := rest_row R ki hi
    have e2 : B.e2 i = max (B.prop i) 0 := by unfold FrontCalls.e2; rw [if_neg ik]
    rw [pe] at s1 s2
    obtain ⟨f, h, -⟩ := pending_surplus.contract M B.forms _ i (fun S hS t ht => R.losses S hS i t ht)
      (by have := R.no_underflow i hi; rw [e2] at this; simpa using this) R.parts s1
    simp only [if_true] at h
    have L : B.loss i = ((B.forms.filterMap fun S => S i).map
        fun t => t.1.val * (4 : ℝ) ^ (t.2 - (B.e1 i + max (B.prop i) 0))).sum := by unfold FrontCalls.loss; rw [e2]
    rw [← L] at h
    have p0 : 0 ≤ B.loss i := by
      rw [L]
      refine List.sum_nonneg fun y hy => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      obtain ⟨S, hS, st⟩ := List.mem_filterMap.1 ht
      exact mul_nonneg ((R.losses S hS i t st).2 (f S hS t st)) (by positivity)
    have : B.loss i ≤ (1 + 2 ^ (-31 : ℤ)) * B.loss i :=
      le_mul_of_one_le_left p0 (by have : (0 : ℝ) ≤ 2 ^ (-31 : ℤ) := by positivity
                                   linarith)
    linarith

end Places

/-! ## The result -/

/-- **`PackedFacts` from the calls.** If the tests of `conclude` pass, the numbers of one front satisfy what
`conclude_packed` asks of it, for amounts `v` taken off the diagonal. -/
theorem packed_facts (M : ArithModel) (cx : Bool) (k m : ℕ) (δ : Float64Val) (B : FrontCalls (cx.toNat + 1) k m)
    (R : FrontRun M cx k m δ B) (t : Tested M cx δ B) :
    ∃ v, eliminate_fronts.PackedFacts M cx k m δ (B.data v) := by
  choose v v1 v2 v3 using fun i : Fin (k + m) => diag_row R t i.2
  refine ⟨v, ?_⟩
  have offp : ∀ i j : ℕ, i < k + m → j < i → abs1 (B.x i j - B.prodAt i j - FrontCalls.num (B.pair i j)) ≤ B.lost := by
    intro i j hi ji
    refine off_abs R i j ?_
    by_cases jk : j < k
    · by_cases ik : i < k
      · exact ((pivot_place R t ik ji.le).1 ji.ne).1
      · exact (rest_place R t (not_lt.1 ik) hi jk).1
    · exact (schur_place R t (not_lt.1 jk) ji.le hi).2.1 ji.ne
  have lastoff : ∀ i j : ℕ, j ≠ i → B.last i j = FrontCalls.num (B.pair i j) := fun i j h => by
    unfold FrontCalls.last; rw [if_neg (Ne.symm h)]
  refine
    { count := rfl
      few := ?_
      small := R.small
      signs := fun c => R.signs c
      wh0 := fun i j => absHi_nn _
      real_diag := fun i => R.real_diag i
      places := fun i j ji w => ?_
      wdiag := fun i => ?_
      small_loss := fun i j ji jk => ?_
      sums := fun i => ?_
      kpos := R.kpos
      deltafin := R.deltafin
      dsmall := R.dsmall
      shifted := fun i ik => ?_
      kept := fun i => v2 _ (by simp)
      pack := fun i j ji => ?_ }
  · have := R.rounds_few
    have := R.parts
    change B.rounds + B.forms.length + 1 ≤ 2 ^ 22
    omega
  · rw [prod_matrix]
    change abs1 (B.x i j - B.prodAt i j - (if i = j then (v i : ℂ) else 0) - B.last i j) ≤ B.lost
    by_cases ij : i = j
    · subst ij
      rw [if_pos rfl]
      exact v3 i fun ik => w rfl ik
    · have ne : (j : ℕ) ≠ i := fun h => ij (Fin.ext h.symm)
      have lt : (j : ℕ) < i := lt_of_le_of_ne ji ne
      rw [if_neg ij, sub_zero, lastoff _ _ ne]
      exact offp i j i.2 lt
  · change (B.last i i).im = 0
    unfold FrontCalls.last; rw [if_pos rfl]; exact Complex.ofReal_im _
  · change abs1 (B.last i j) ≤ (1 + u) * absHi (B.pair i j) ∧ (k ≤ (i : ℕ) → absHi (B.pair i j) ≤ 19)
    by_cases ij : (j : ℕ) = i
    · have ik : (i : ℕ) < k := by omega
      obtain ⟨-, -, -, s3, -⟩ := (pivot_place R t ik ji).2 ij
      refine ⟨?_, fun h => absurd ik (by omega)⟩
      unfold FrontCalls.last
      rw [if_pos ij.symm]
      exact (num_re_le _).trans s3
    · have o : OffPlace (fun c => part c (B.x i j)) (B.prodAt i j) (B.pair i j) B.lost := by
        by_cases ik : (i : ℕ) < k
        · exact (pivot_place R t ik ji).1 ij
        · exact rest_place R t (not_lt.1 ik) i.2 jk
      rw [lastoff _ _ ij, num_abs]
      exact ⟨o.2.1, fun _ => o.2.2⟩
  · obtain ⟨n, a, h1, h2, h3, h4⟩ := row_sums R i.2
    rw [Finset.sum_range] at h3 h4
    exact ⟨n, a, h1, h2, h3, h4⟩
  · obtain ⟨f, le⟩ := v1 i ik
    have pf := (add_rn_isFin_args M f).1
    have e2 : B.e2 i = 0 := by unfold FrontCalls.e2; rw [if_pos ik]
    obtain ⟨fin, h, -⟩ := pending_surplus.contract M B.forms B.e1 i (fun S hS t ht => R.losses S hS i t ht)
      (by have := R.no_underflow i i.2; rw [e2, add_zero] at this; exact this) R.parts pf
    have L : B.loss i = ((B.forms.filterMap fun S => S i).map
        fun t => t.1.val * (4 : ℝ) ^ (t.2 - B.e1 i)).sum := by unfold FrontCalls.loss; rw [e2, add_zero]
    refine ⟨_, pf, f, ?_, by change _ * B.loss i ≤ _; rw [L]; exact h, le⟩
    change 0 ≤ B.loss i
    rw [L]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    obtain ⟨S, hS, st⟩ := List.mem_filterMap.1 ht
    exact mul_nonneg ((R.losses S hS i t st).2 (fin S hS t st)) (by positivity)
  · have ji' : k + (j : ℕ) ≤ k + i := by have : (j : ℕ) ≤ i := ji; omega
    obtain ⟨p1, -, p3⟩ := schur_place R t (Nat.le_add_right k j) ji' (by omega : k + (i : ℕ) < k + m)
    change abs1 (B.last (k + i) (k + j) - (2 : ℂ) ^ (-92 : ℤ)
      * ⟨((if h : 0 < cx.toNat + 1 then B.N2 (k + i) (k + j) ⟨0, h⟩ else 0 : ℤ) : ℝ),
        ((if h : 1 < cx.toNat + 1 then B.N2 (k + i) (k + j) ⟨1, h⟩ else 0 : ℤ) : ℝ)⟩) ≤ _
    set z : ℂ := ⟨((if h : 0 < cx.toNat + 1 then B.N2 (k + i) (k + j) ⟨0, h⟩ else 0 : ℤ) : ℝ),
        ((if h : 1 < cx.toNat + 1 then B.N2 (k + i) (k + j) ⟨1, h⟩ else 0 : ℤ) : ℝ)⟩ with hz
    have two : (2 : ℂ) ^ (-92 : ℤ) = (((2 : ℝ) ^ (-92 : ℤ) : ℝ) : ℂ) := by push_cast; rfl
    have pz : ∀ c : Fin (cx.toNat + 1), part c ((2 : ℂ) ^ (-92 : ℤ) * z)
        = B.N2 (k + i) (k + j) c * (2 : ℝ) ^ (-92 : ℤ) := by
      intro c
      obtain ⟨c, hc⟩ := c
      have d2 := (dims cx).2
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl
      · rw [two]; simp only [part, if_pos, Complex.re_ofReal_mul, hz]
        rw [dif_pos (Nat.succ_pos _), mul_comm]
      · rw [two]; simp only [part, one_ne_zero, if_false, Complex.im_ofReal_mul, hz]
        rw [dif_pos hc, mul_comm]
    have bound : abs1 (FrontCalls.num (B.pair (k + i) (k + j)) - (2 : ℂ) ^ (-92 : ℤ) * z)
        ≤ ((cx.toNat + 1 : ℕ) : ℝ) * 2 ^ (-92 : ℤ) := by
      rw [abs1_parts (dims cx).1 (dims cx).2 _ fun d1 => ?_]
      · refine (Finset.sum_le_sum fun c _ => ?_).trans (le_of_eq ?_) (b := ∑ _c : Fin (cx.toNat + 1), (2 : ℝ) ^ (-92 : ℤ))
        · rw [part_sub, part_num (dims cx).2, pz]; exact p1 c
        · simp
      · have c0 : cx = false := by cases cx <;> simp_all
        subst c0
        rw [Complex.sub_im, num_real rfl, two, Complex.im_ofReal_mul, hz]
        simp
    by_cases ij : k + (j : ℕ) = k + i
    · have la : B.last (k + i) (k + j) = ((FrontCalls.num (B.pair (k + i) (k + j))).re : ℂ) := by
        unfold FrontCalls.last; rw [if_pos ij.symm]
      rw [la]
      refine le_trans ?_ bound
      have zim : ((2 : ℂ) ^ (-92 : ℤ) * z).im = 0 := by
        by_cases h : 1 < cx.toNat + 1
        · have n0 := (p3 ij).1 ⟨1, h⟩ (by simp)
          rw [two, Complex.im_ofReal_mul, hz]
          simp only [dif_pos h, n0, Int.cast_zero, mul_zero]
        · rw [two, Complex.im_ofReal_mul, hz]
          simp only [dif_neg h, Int.cast_zero, mul_zero]
      unfold abs1
      rw [Complex.sub_im, zim, Complex.ofReal_im, sub_zero, abs_zero, add_zero, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_re]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [lastoff _ _ ij]; exact bound

/-- **`PackedTurn` from the calls**: the inequality of the turn of a packed front, for every result of `conclude`. If
`conclude` stops the run, there is nothing to show (then `v` is 0). -/
theorem packed_turn (M : ArithModel) (cx : Bool) (k m : ℕ) (δ : Float64Val) (B : FrontCalls (cx.toNat + 1) k m)
    (R : FrontRun M cx k m δ B) (ids : Fin (k + m) → ℕ) :
    ∃ v, eliminate_fronts.PackedTurn M cx k m ids δ (B.data v) := by
  by_cases t : Tested M cx δ B
  · obtain ⟨v, facts⟩ := packed_facts M cx k m δ B R t
    exact ⟨v, fun s out => eliminate_fronts.turn_packed.spec M cx k m ids δ _ facts s out⟩
  · refine ⟨0, fun s out => absurd ?_ t⟩
    obtain ⟨⟨sur, st⟩, ho, -⟩ := Prog.mem_bind.1 out
    unfold PackedFront.conclude at ho
    obtain ⟨_, t1, ho⟩ := Prog.mem_bind.1 ho
    obtain ⟨_, t2, -⟩ := Prog.mem_bind.1 ho
    have t1' := Prog.mem_require.1 t1
    have t2' := Prog.mem_require.1 t2
    refine ⟨fun i hi => (t1' ⟨i, hi⟩).2, fun i hi => ?_, fun i hi => t2'.1 ⟨i, by omega⟩ hi⟩
    have f := t2'.2 ⟨i, hi⟩
    unfold PackedFront.conclude.loss at f
    exact (mul_rn_isFin_args M (add_rn_isFin_args M (mul_rn_isFin_args M f).1).1).1

end elimination.packed_calls

#print axioms elimination.packed_calls.packed_facts
#print axioms elimination.packed_calls.packed_turn
