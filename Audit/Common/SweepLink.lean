import Audit.Common.SweepLinkAbs

/-!
# The abstract calls of the packed elimination, from the models of the functions

`elimination/factor.lean` sees `TileElimination.eliminate` through the field `RowChunk.elim` and asks `Callees` of it.
Here and in the other files `SweepLink*` the field is filled with the model of `eliminate` that the dense way already
has (`_Sweep.recurse` with `dense_leaf` / `dense_leaf_rest` and `dense_upd`), and `abs_sums` is filled with a model of
its wrapper.

* `SweepLinkAbs`: the wrapper, and `KernelSame`, `KernelRect`, `AbsSame`, `AbsRect` for it.
* this file: `SubParts` (what `crt_tile` says of one subtraction, for the sum of the parts, `OneSub`, and for each part,
  `Sub1`), induction over `recurse`, and `rest_run`: one call of `eliminate` on rows of `R` or on own rows below the
  tile.
* `SweepLinkRest`: `Callees` for a chunk whose row is not a row of the tile: every field from theorems, but the field
  `sub` (lines 809-814), which is a hypothesis. `callees_sub` (`PackedFront.lean`) gives it from the calls of
  `reconstruct` and the row norms; it is not yet put together with the models of the sweep.
* `SweepLinkTile`: the chunk of a tile row: every field, `sub` again a hypothesis, with the column sums `cols` as a
  callee. `inT` is the sum of the column of the row in the tile below the diagonal.
* `SweepLinkCols`: the column sums `cols` of a tile row from the passes below the tile, so `Callees` for every row of
  the tile; and examples in which the contracts of `pivot_tiles` and `rows_of_x` apply.

How `elim` is made. `Callees F σ i C` speaks of one fixed factor `F` and fixed signs `σ`, but they are the output of
`eliminate`. So `elim` runs the sweep and keeps the runs whose factor and signs are `F` and `σ`. `restElim_mem`: every
run is kept for some `F` and `σ` that agree with any given ones on the earlier columns. But a `Callees` made in this way
speaks of one row and one chunk; one `F` for all rows and chunks of a front is not built here.

The running sum `rl`. `restElim` starts from its argument `r`. In `pivot_tiles` `rl` is new for every chunk
(`factor.py:837`). In `rows_of_x` one `rl` runs through all chunks of a pass (`:928, 947-949`) and is added to `r` once
(`:951`).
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

/-! ## Pairs: `PairOf k` of the sweep and `DPair d` of the packed model -/

/-- The number of parts. -/
def dim : Kind → ℕ
  | .real => 1
  | .complex => 2

lemma dim_pos (k : Kind) : 1 ≤ dim k := by cases k <;> decide

lemma dim_le (k : Kind) : dim k ≤ 2 := by cases k <;> decide

def toD : {k : Kind} → PairOf k → DPair (dim k)
  | .real, ⟨h, l⟩ => fun _ => (h, l)
  | .complex, ⟨h, l⟩ => fun c => if c.val = 0 then (h.1, l.1) else (h.2, l.2)

def fromD : {k : Kind} → DPair (dim k) → PairOf k
  | .real, V => ⟨(V ⟨0, Nat.one_pos⟩).1, (V ⟨0, Nat.one_pos⟩).2⟩
  | .complex, V => ⟨((V ⟨0, by decide⟩).1, (V ⟨1, by decide⟩).1), ((V ⟨0, by decide⟩).2, (V ⟨1, by decide⟩).2)⟩

lemma toD_fromD : {k : Kind} → (V : DPair (dim k)) → toD (fromD V) = V
  | .real, V => funext fun c => by
      obtain ⟨n, hn⟩ := c
      have h1 : n < 1 := hn
      obtain rfl : n = 0 := by omega
      rfl
  | .complex, V => funext fun c => by
      obtain ⟨n, hn⟩ := c
      have h2 : n < 2 := hn
      rcases n with _ | _ | n
      · rfl
      · rfl
      · omega

lemma absHi_toD : {k : Kind} → (w : PairOf k) → absHi (toD w) = NumOf.size w.hi
  | .real, ⟨h, _⟩ => by
      change ∑ _c : Fin 1, |Float64Val.val h| = |Float64Val.val h|
      simp
  | .complex, ⟨h, l⟩ => by
      change ∑ c : Fin 2, |(if c.val = 0 then (h.1, l.1) else (h.2, l.2)).1.val| = |h.1.val| + |h.2.val|
      rw [Fin.sum_univ_two]
      rfl

lemma toD_fin : {k : Kind} → (w : PairOf k) → w.hi.IsFin → ∀ c, (toD w c).1.IsFin
  | .real, ⟨_, _⟩, f, _ => f
  | .complex, ⟨h, l⟩, f, c => by
      change (if c.val = 0 then (h.1, l.1) else (h.2, l.2)).1.IsFin
      split
      · exact f.1
      · exact f.2

/-- What `crt_tile` says of one subtraction (`arith/residue_product.py:443-464`, conclusions 1 and 2), for the sum of the
parts, which the sweep uses, and for each part, which `Callees` and the packed model use. -/
def SubParts {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) : Prop :=
  OneSub sub ∧ ∀ Z V, ‖Z‖ ≤ 1 → ∀ W ∈ sub Z V, ∀ c : Fin (dim k), Sub1 (part c Z) (toD V c) (toD W c)

lemma subs_of_subtracted {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)} (h : SubParts sub) :
    ∀ (zs : List ℂ) (V W : PairOf k), Subtracted sub zs V W → (∀ z ∈ zs, ‖z‖ ≤ 1) → Subs zs (toD V) (toD W)
  | [], V, W, e, _ => by
      have e' : W = V := e
      rw [e']
      exact rfl
  | z :: zs, V, W, ⟨V', h1, h2⟩, n =>
      ⟨toD V', h.2 z V (n z List.mem_cons_self) V' h1,
        subs_of_subtracted h zs V' W h2 fun y hy => n y (List.mem_cons_of_mem _ hy)⟩

lemma subtracted_add {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) :
    ∀ (a b : List ℂ) (V W X : PairOf k), Subtracted sub a V W → Subtracted sub b W X → Subtracted sub (a ++ b) V X
  | [], _, _, _, _, h, h' => by
      obtain rfl := h
      exact h'
  | _ :: a, b, _, W, X, ⟨V', s, r⟩, h' => ⟨V', s, subtracted_add sub a b V' W X r h'⟩

/-! ## `recurse` -/

/-- Induction over `_Sweep.recurse` with blocks of 512. Also: the returned number is at most the number of columns. -/
lemma recurse_glue {σ : Type} (leaf : ℕ → ℕ → σ → Prog σ) (upd : ℕ → ℕ → ℕ → σ → Prog σ) (R : ℕ → ℕ → σ → σ → Prop)
    (K : ℕ) (hl : ∀ a b, 512 ∣ a → a < b → b - a ≤ 512 → b ≤ K → ∀ s, ∀ t ∈ leaf a b s, R a b s t)
    (glue : ∀ a b c x y z w, a < b → b < c → 512 ∣ b - a → R a b x y → z ∈ upd a b c y → R b c z w → R a c x w)
    (j0 j1 : ℕ) (start : 512 ∣ j0) (lt : j0 < j1) (le : j1 ≤ K) (s : σ) (r : σ × ℕ)
    (out : r ∈ _Sweep.recurse leaf upd 512 j0 j1 s) : R j0 j1 s r.1 ∧ r.2 ≤ j1 - j0 := by
  induction hd : j1 - j0 using Nat.strong_induction_on generalizing j0 j1 s r with
  | _ d ih =>
    unfold _Sweep.recurse at out
    by_cases small : j1 - j0 ≤ 512
    · rw [dif_pos small] at out
      obtain ⟨t, ht, e⟩ := out
      obtain rfl : r = (t, 1) := e
      exact ⟨hl j0 j1 start lt small le s t ht, by change 1 ≤ d; omega⟩
    · rw [dif_neg small, dif_pos (by norm_num : 0 < 512)] at out
      have m := NSOrbit.LapRnd121Sums.mid_spec (block := 512) (c0 := j0) (c1 := j1) (by norm_num) (by omega)
      have dm : 512 ∣ middleOf 512 j0 j1 := by
        unfold middleOf
        exact Nat.dvd_add start (Nat.dvd_mul_left _ _)
      obtain ⟨x, hx, t, ht, y, hy, e⟩ := out
      obtain rfl : r = (y.1, max x.2 (1 + y.2)) := e
      have h1 := ih _ (by omega) _ _ start m.1 (by omega) s x hx rfl
      have h3 := ih _ (by omega) _ _ dm m.2 le t y hy rfl
      refine ⟨glue _ _ _ _ _ _ _ m.1 m.2 (Nat.dvd_sub dm start) h1.1 ht h3.1, ?_⟩
      have a1 := h1.2
      have a2 := h3.2
      change max x.2 (1 + y.2) ≤ d
      omega

/-- The sum that a row, and a column, is added to: `rD` in the first pass, else `rB` and `rC`. -/
def rowv {k : Kind} (first : Bool) (t : DenseState k) : ℕ → Float64Val := if first then t.rD else t.rB

def colv {k : Kind} (first : Bool) (t : DenseState k) : ℕ → Float64Val := if first then t.rD else t.rC

/-- What a run of columns does to the sums, with the exact amounts read from the last pairs. -/
structure Sums {k : Kind} (first : Bool) (m a b : ℕ) (s t : DenseState k) : Prop where
  gD : first = true → ∀ x, DenseGain (s.rD x) (t.rD x)
    (gain (places a b 0 m first) (fun p => p.1 = x ∨ p.2 = x) t.work)
  gB : first = false → ∀ x, DenseGain (s.rB x) (t.rB x) (gain (places a b 0 m first) (fun p => p.1 = x) t.work)
  gC : first = false → ∀ y, DenseGain (s.rC y) (t.rC y) (gain (places a b 0 m first) (fun p => p.2 = y) t.work)
  fin : ∀ p ∈ places a b 0 m first, (rowv first t p.1).IsFin ∨ (colv first t p.2).IsFin → (t.work p).hi.IsFin

/-- What a run of columns `[a, b)` of one pass does. -/
structure Step {k : Kind} (first : Bool) (sub : ℂ → PairOf k → Prog (PairOf k)) (m a b : ℕ) (s t : DenseState k) :
    Prop where
  subs : ∀ p, ∃ zs, t.hist p = s.hist p ++ zs ∧ Subtracted sub zs (s.work p) (t.work p)
  sq : ∀ i, ∃ N, t.sq i = s.sq i ++ N ∧ N.length ≤ leaves 512 (b - a) ∧ ∀ ν ∈ N, ν.IsFin ∧ 0 ≤ ν.val
  keep : ∀ p, p.2 ∉ Finset.Ico a b → t.work p = s.work p
  sums : SumsStart s → SumsStart t ∧ Sums first m a b s t

/-- What `update` leaves alone. -/
structure Upd {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (b c : ℕ) (s t : DenseState k) : Prop where
  subs : ∀ p, ∃ zs, t.hist p = s.hist p ++ zs ∧ Subtracted sub zs (s.work p) (t.work p)
  sq : t.sq = s.sq
  keep : ∀ p, p.2 ∉ Finset.Ico b c → t.work p = s.work p
  rD : t.rD = s.rD
  rB : t.rB = s.rB
  rC : t.rC = s.rC

lemma upd_step {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k)) (cx first : Bool) (G0 : ℕ → ℕ → ℂ)
    (neg0 : ℕ → Bool) (m a b c : ℕ) (s t : DenseState k) (out : t ∈ dense_upd sub cx first G0 neg0 m a b c s) :
    Upd sub b c s t ∧ Updated (dense_seen first G0 neg0) first m a b c s t := by
  unfold dense_upd at out
  simp only [Prog.mem_bind, Prog.mem_pure, Prog.mem_require] at out
  obtain ⟨_, ⟨rF, rG⟩, W, hW, e⟩ := out
  subst e
  have U := _Sweep.update.contract sub s.F (if first then s.F else G0) (signOf (if first then s.neg else neg0)) cx
    first a b c m s.work W (norm_signOf _) rF rG hW
  refine ⟨⟨fun p => ?_, rfl, fun p hp => ?_, rfl, rfl, rfl⟩,
    ⟨fun p hp => ?_, fun p hp => ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩⟩
  · by_cases hp : p ∈ places b c 0 m first
    · exact ⟨_, if_pos hp, W p, (U.1 p hp).2, rfl⟩
    · exact ⟨[], (if_neg hp).trans (List.append_nil _).symm, U.2 p hp⟩
  · refine U.2 p fun h => hp ?_
    rw [mem_places] at h
    exact Finset.mem_Ico.2 ⟨h.1.2.1, h.1.2.2⟩
  · refine ⟨_, if_pos hp, (U.1 p hp).1, ?_⟩
    cases first <;> rfl
  · exact ⟨if_neg hp, congrArg lastOf (U.2 p hp)⟩
  · cases first <;> exact ⟨rfl, rfl, rfl⟩

lemma leaves_add (a b c : ℕ) (ab : a < b) (bc : b < c) (d : 512 ∣ b - a) :
    leaves 512 (b - a) + leaves 512 (c - b) ≤ leaves 512 (c - a) := by
  obtain ⟨h, e⟩ := d
  unfold leaves
  omega

lemma step_glue {k : Kind} {first : Bool} {sub : ℂ → PairOf k → Prog (PairOf k)} {m a b c : ℕ}
    {x y z w : DenseState k} (ab : a < b) (bc : b < c) (d : 512 ∣ b - a) (h1 : Step first sub m a b x y)
    (U : Upd sub b c y z) (h2 : Step first sub m b c z w) : Step first sub m a c x w := by
  refine ⟨fun p => ?_, fun i => ?_, fun p hp => ?_, fun start => ?_⟩
  · obtain ⟨z1, e1, s1⟩ := h1.subs p
    obtain ⟨z2, e2, s2⟩ := U.subs p
    obtain ⟨z3, e3, s3⟩ := h2.subs p
    exact ⟨z1 ++ z2 ++ z3, by rw [e3, e2, e1]; simp only [List.append_assoc],
      subtracted_add sub _ _ _ _ _ (subtracted_add sub _ _ _ _ _ s1 s2) s3⟩
  · obtain ⟨N1, e1, l1, p1⟩ := h1.sq i
    obtain ⟨N2, e2, l2, p2⟩ := h2.sq i
    refine ⟨N1 ++ N2, by rw [e2, U.sq, e1, List.append_assoc], ?_, fun ν hν => ?_⟩
    · have := leaves_add a b c ab bc d
      rw [List.length_append]
      omega
    · rcases List.mem_append.1 hν with h | h
      · exact p1 ν h
      · exact p2 ν h
  · rw [Finset.mem_Ico] at hp
    have o1 : p.2 ∉ Finset.Ico a b := by rw [Finset.mem_Ico]; omega
    have o2 : p.2 ∉ Finset.Ico b c := by rw [Finset.mem_Ico]; omega
    rw [h2.keep p o2, U.keep p o2, h1.keep p o1]
  · obtain ⟨sy, S1⟩ := h1.sums start
    have sz : SumsStart z := by
      unfold SumsStart
      rw [U.rD, U.rB, U.rC]
      exact sy
    obtain ⟨sw, S2⟩ := h2.sums sz
    have later : ∀ p ∈ places a b 0 m first, w.work p = y.work p := by
      intro p hp
      have o : p.2 ∉ Finset.Ico b c := by
        rw [mem_places] at hp
        rw [Finset.mem_Ico]; omega
      rw [h2.keep p o, U.keep p o]
    have union : places a c 0 m first = places a b 0 m first ∪ places b c 0 m first := by
      ext p
      rw [Finset.mem_union, mem_places, mem_places, mem_places]
      cases first <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
    have disj : Disjoint (places a b 0 m first) (places b c 0 m first) := by
      rw [Finset.disjoint_left]
      intro p hp hq
      rw [mem_places] at hp hq
      omega
    have glue : ∀ (sel : ℕ × ℕ → Prop) [DecidablePred sel] (u0 u1 u2 : Float64Val),
        DenseGain u0 u1 (gain (places a b 0 m first) sel y.work) →
        DenseGain u1 u2 (gain (places b c 0 m first) sel w.work) →
        DenseGain u0 u2 (gain (places a c 0 m first) sel w.work) := by
      intro sel _ u0 u1 u2 g1 g2
      have e : gain (places a b 0 m first) sel w.work = gain (places a b 0 m first) sel y.work :=
        gain_congr _ _ later
      rw [union, gain_union _ _ disj, e]
      exact g1.trans g2
    have back : (∀ i, (rowv first w i).IsFin → (rowv first y i).IsFin) ∧
        (∀ j, (colv first w j).IsFin → (colv first y j).IsFin) := by
      cases hf : first with
      | true =>
        have g := S2.gD hf
        rw [U.rD] at g
        exact ⟨fun i f => ((g i).2 f).1, fun j f => ((g j).2 f).1⟩
      | false =>
        have gB := S2.gB hf
        have gC := S2.gC hf
        rw [U.rB] at gB
        rw [U.rC] at gC
        exact ⟨fun i f => ((gB i).2 f).1, fun j f => ((gC j).2 f).1⟩
    refine ⟨sw, fun hf i => ?_, fun hf i => ?_, fun hf j => ?_, fun p hp f => ?_⟩
    · have g := S2.gD hf i
      rw [U.rD] at g
      exact glue _ _ _ _ (S1.gD hf i) g
    · have g := S2.gB hf i
      rw [U.rB] at g
      exact glue _ _ _ _ (S1.gB hf i) g
    · have g := S2.gC hf j
      rw [U.rC] at g
      exact glue _ _ _ _ (S1.gC hf j) g
    · rw [union, Finset.mem_union] at hp
      rcases hp with hp | hp
      · rw [later p hp]
        exact S1.fin p hp (f.imp (back.1 _) (back.2 _))
      · exact S2.fin p hp f

/-! ## `eliminate` on rows of `R`, or on own rows below the tile -/

/-- `TileElimination.eliminate` with `first = False` (`factor.py:191-196`): `recurse` over the `K` columns of the tile,
for `m` rows. -/
noncomputable def eliminate_rest {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K : ℕ) (s : DenseState k) : Prog (DenseState k × ℕ) :=
  _Sweep.recurse (dense_leaf_rest sub absR quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m) 512 0 K s

/-- The rows of the factor of the tile have norm at most 1 in each block: what `residues_of` tests, and what the first
pass gives (`tile_rows_norm` in `SweepLinkTile.lean`). -/
def TileRows (G0 : ℕ → ℕ → ℂ) (K : ℕ) : Prop :=
  ∀ a b, 512 ∣ a → a < b → b - a ≤ 512 → b ≤ K → ∀ j, ∑ c ∈ Finset.Ico a b, ‖G0 j c‖ ^ 2 ≤ 1

lemma rest_leaf {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : OneSub sub) (habr : AbsRect NumOf.size NumOf.IsFin absR) (hq : Quantised (fun _ => True) quant)
    (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m a b : ℕ) (ab : a < b) (short : b - a ≤ 512)
    (rows : ∀ j, ∑ c ∈ Finset.Ico a b, ‖G0 j c‖ ^ 2 ≤ 1) (s t : DenseState k)
    (out : t ∈ dense_leaf_rest sub absR quant G0 neg0 m a b s) : Step false sub m a b s t := by
  unfold dense_leaf_rest at out
  obtain ⟨v, hv, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  set s' : DenseState k := { s with neg := neg0, F := fun i c => if c ∈ Finset.Ico a b then 0 else s.F i c } with hs'
  have con := _Sweep.panel.contract sub absR quant (fun _ => True) hsub hq false G0 neg0 0 m a b (Nat.zero_le _)
    (fun h => absurd h (by simp)) (fun j _ => rows j) s' v rfl hv
  have P := con.1
  have l1 : leaves 512 (b - a) = 1 := by
    unfold leaves
    omega
  refine ⟨fun p => ?_, fun i => ?_, fun p hp => ?_, fun start => ?_⟩
  · by_cases hp : p ∈ places a b 0 m false
    · exact ⟨_, if_pos hp, v.work p, (P.one p hp).2.1, rfl⟩
    · exact ⟨[], (if_neg hp).trans (List.append_nil _).symm, P.same p hp⟩
  · obtain ⟨N, e, len, pos, -⟩ := P.squares i
    refine ⟨N, e, ?_, pos⟩
    rw [l1]
    refine len.trans ?_
    split <;> omega
  · refine P.same p fun h => hp ?_
    rw [mem_rect] at h
    exact Finset.mem_Ico.2 h.2
  · obtain ⟨sv, ps⟩ := con.2 habr start
    obtain ⟨gB, gC, fin, -⟩ := ps.r rfl
    refine ⟨sv, fun h => absurd h (by simp), fun _ x => ?_, fun _ y => ?_, fun p hp f => fin p hp f⟩
    · rw [gain_rows]
      exact gB x
    · rw [gain_cols]
      exact gC y

/-- **One call of `eliminate` on rows that are not in the tile.** `Treated`: conclusions 1 to 4 of the page. -/
theorem rest_run {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : OneSub sub) (habr : AbsRect NumOf.size NumOf.IsFin absR) (hq : Quantised (fun _ => True) quant)
    (cx : Bool) (G0 : ℕ → ℕ → ℂ) (neg0 : ℕ → Bool) (m K : ℕ) (K0 : 0 < K) (rows : TileRows G0 K)
    (s : DenseState k) (r : DenseState k × ℕ) (out : r ∈ eliminate_rest sub absR quant cx G0 neg0 m K s) :
    Step false sub m 0 K s r.1 ∧
      Treated (dense_seen false G0 neg0) false m (blockEnd 512 K) (fun _ => True) 0 K r.2 s r.1 ∧
      1 ≤ r.2 ∧ r.2 ≤ K := by
  unfold eliminate_rest at out
  have A := recurse_glue _ _ (Step false sub m) K
    (fun a b da ab short bK s t ht => rest_leaf hsub habr hq G0 neg0 m a b ab short (rows a b da ab short bK) s t ht)
    (fun a b c x y z w ab bc d h1 hu h2 => step_glue ab bc d h1 (upd_step sub cx false G0 neg0 m a b c y z hu).1 h2)
    0 K (dvd_zero _) K0 le_rfl s r out
  have T := _Sweep.recurse.contract (dense_leaf_rest sub absR quant G0 neg0 m) (dense_upd sub cx false G0 neg0 m)
    (dense_seen false G0 neg0) false m K 512 (fun _ => True) (by norm_num)
    (fun a b da ab short bK _ s t ht => dense_leaf_rest.leaf_spec sub absR quant (fun _ => True) trivial hsub hq
      G0 neg0 m a b ab (fun _ _ _ => trivial) (rows a b da ab short bK) s t ht)
    (fun a b c s t ht _ _ _ => (upd_step sub cx false G0 neg0 m a b c s t ht).2)
    0 K (dvd_zero _) K0 le_rfl (Or.inr rfl) s r out
  exact ⟨A.1, T.1, T.2, A.2⟩

end Common.SweepLink
