import Audit.Common.SweepLinkRest

/-!
# The call of `eliminate` on the tile, and `Callees` for the chunk of a tile row

`factor.py:828` calls `eliminate` on the tile with the vector `r` of its rows as `rD` (`kept`, `:827`). In the first
pass `_Sweep.diagonal` and `_Sweep.panel` add into `rD` **both** the row sums and the column sums of the tile
(`:266`, `:279-280, 293`). So `r_i` of a tile row `i` gets the sum of the whole Hermitian row inside the tile: the row
up to the diagonal (`o.W`), and the column `i` below the diagonal. `inT` is the exact sum of this column (`colIn`).

`tile_fields`: every field of `Callees` for the chunk of a tile row; `sub` is a hypothesis, and so is what the column
sums `cols` do (`SweepLinkCols.lean` gives them from the passes below the tile).
-/

open NSOrbit NSOrbit.KitFloat Common
open elimination.factor
open NSOrbit.Rnd2aDefs (cutRange middleOf ceilDiv)
open arith.kernels.front_kernels
open Common.AbsSumsUpper
open arith.front (places mem_places Subtracted)
open scoped BigOperators ComplexConjugate

namespace Common.SweepLink

/-- `TileElimination.eliminate` with `first = True` (`factor.py:191-196`): `recurse` over the `K` columns of the tile;
the rows are those of the tile. -/
noncomputable def eliminate_first {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (cx : Bool) (K : ℕ) (s : DenseState k) : Prog (DenseState k × ℕ) :=
  _Sweep.recurse (dense_leaf sub absS absR quant K)
    (dense_upd sub cx true (fun _ _ => 0) (fun _ => false) K) 512 0 K s

lemma first_leaf {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : OneSub sub) (habs : AbsSame NumOf.size NumOf.IsFin absS) (habr : AbsRect NumOf.size NumOf.IsFin absR)
    (hq : Quantised (fun _ => True) quant) (m a b : ℕ) (ab : a < b) (short : b - a ≤ 512) (bm : b ≤ m)
    (s t : DenseState k) (out : t ∈ dense_leaf sub absS absR quant m a b s) : Step true sub m a b s t := by
  unfold dense_leaf at out
  obtain ⟨d, hd, v, hv, e⟩ := out
  obtain rfl := Prog.mem_pure.1 e
  obtain ⟨⟨-, drB, drC, -⟩, ⟨-, -, dnorm, -⟩, ⟨done, dsame⟩, dsum, dsq⟩ :=
    _Sweep.diagonal.contract sub absS quant (fun _ => True) trivial hsub hq a b s d hd
  have panel : (∀ i c, i < b → v.F i c = d.F i c) ∧ v.neg = d.neg ∧
      (∀ p, p ∉ places a b b m false → v.work p = d.work p) ∧
      (∀ p ∈ places a b b m false, v.work p ∈ sub (update_Z v.F d.F (signOf d.neg) a b p) (d.work p)) ∧
      (∀ i, ∃ N, v.sq i = d.sq i ++ N ∧ N.length ≤ (if i ∈ Finset.Ico b m then 1 else 0) ∧
        ∀ ν ∈ N, ν.IsFin ∧ 0 ≤ ν.val) ∧
      (SumsStart d → SumsStart v ∧ PanelSums true a b b m d v) := by
    by_cases h : b < m
    · rw [if_pos h] at hv
      have con := _Sweep.panel.contract sub absR quant (fun _ => True) hsub hq true d.F d.neg b m a b h.le
        (fun _ => le_rfl) (fun j _ => dnorm j) d v rfl hv
      have P := con.1
      refine ⟨fun i c hi => P.keep i c (fun hh => ?_), P.signs, P.same, fun p hp => (P.one p hp).2.1,
        fun i => ?_, con.2 habr⟩
      · have := (Finset.mem_Ico.1 hh.1).1
        omega
      · obtain ⟨N, e1, l1, p1, -⟩ := P.squares i
        exact ⟨N, e1, l1, p1⟩
    · rw [if_neg h] at hv
      have ev : v = d := Prog.mem_pure.1 hv
      rw [ev]
      have none : ∀ p, p ∉ places a b b m false := fun p hp => by
        rw [mem_rect] at hp
        omega
      refine ⟨fun _ _ _ => rfl, rfl, fun _ _ => rfl, fun p hp => absurd hp (none p),
        fun i => ⟨[], (List.append_nil _).symm, Nat.zero_le _, fun ν hν => absurd hν List.not_mem_nil⟩,
        fun start => ⟨start, fun _ => ?_, fun h' => absurd h' (by simp)⟩⟩
      refine ⟨fun i => ?_, fun p hp => absurd hp (none p), rfl, rfl⟩
      have n1 : i ∉ Finset.Ico b m := by rw [Finset.mem_Ico]; omega
      rw [if_neg n1, Finset.Ico_eq_empty h, Finset.sum_empty, ite_self, add_zero]
      exact DenseGain.refl (start.1 i)
  obtain ⟨keepF, vneg, vsame, vone, vsq, vsums⟩ := panel
  have split : ∀ p, p ∈ places a b 0 m true ↔ p ∈ places a b a b true ∨ p ∈ places a b b m false :=
    fun p => first_places ab.le bm
  have apart : ∀ p, p ∈ places a b a b true → p ∉ places a b b m false := fun p h1 h2 => by
    rw [mem_places] at h1
    rw [mem_rect] at h2
    omega
  have dwork : ∀ p ∈ places a b b m false, d.work p = s.work p := fun p hp =>
    dsame p fun h => apart p h hp
  have Zdiag : ∀ p ∈ places a b a b true,
      update_Z v.F v.F (signOf v.neg) a b p = update_Z d.F d.F (signOf d.neg) a b p := by
    intro p hp
    rw [mem_places] at hp
    simp only [if_true] at hp
    unfold update_Z
    rw [vneg]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [keepF p.1 c (by omega), keepF p.2 c (by omega)]
  have Zpanel : ∀ p ∈ places a b b m false,
      update_Z v.F v.F (signOf v.neg) a b p = update_Z v.F d.F (signOf d.neg) a b p := by
    intro p hp
    rw [mem_rect] at hp
    unfold update_Z
    rw [vneg]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [keepF p.2 c (by omega)]
  have l1 : leaves 512 (b - a) = 1 := by
    unfold leaves
    omega
  refine ⟨fun p => ?_, fun i => ?_, fun p hp => ?_, fun start => ?_⟩
  · by_cases hp : p ∈ places a b 0 m true
    · refine ⟨_, if_pos hp, v.work p, ?_, rfl⟩
      rcases (split p).1 hp with h | h
      · rw [Zdiag p h, vsame p (apart p h)]
        exact (done p h).2.1
      · rw [Zpanel p h, ← dwork p h]
        exact vone p h
    · refine ⟨[], (if_neg hp).trans (List.append_nil _).symm, ?_⟩
      have n1 : p ∉ places a b a b true := fun h => hp ((split p).2 (Or.inl h))
      have n2 : p ∉ places a b b m false := fun h => hp ((split p).2 (Or.inr h))
      exact (vsame p n2).trans (dsame p n1)
  · obtain ⟨N1, e1, len1, pos1, -⟩ := dsq i
    obtain ⟨N2, e2, len2, pos2⟩ := vsq i
    refine ⟨N1 ++ N2, ?_, ?_, fun ν hν => ?_⟩
    · change v.sq i = s.sq i ++ (N1 ++ N2)
      rw [e2, e1, List.append_assoc]
    · have one : (if i ∈ Finset.Ico a b then 1 else 0) + (if i ∈ Finset.Ico b m then 1 else 0) ≤ 1 := by
        simp only [Finset.mem_Ico]
        split_ifs <;> omega
      rw [l1, List.length_append]
      omega
    · rcases List.mem_append.1 hν with h | h
      · exact pos1 ν h
      · exact pos2 ν h
  · have n1 : p ∉ places a b a b true := fun h => hp (by
      rw [mem_places] at h
      exact Finset.mem_Ico.2 ⟨h.1.2.1, h.1.2.2⟩)
    have n2 : p ∉ places a b b m false := fun h => hp (by
      rw [mem_rect] at h
      exact Finset.mem_Ico.2 h.2)
    exact (vsame p n2).trans (dsame p n1)
  · have sd : SumsStart d := by
      refine ⟨(dsum habs start.1).1, ?_, ?_⟩
      · rw [drB]; exact start.2.1
      · rw [drC]; exact start.2.2
    obtain ⟨-, out_, inn⟩ := dsum habs start.1
    obtain ⟨sv, ps⟩ := vsums sd
    obtain ⟨gD, fin, -, -⟩ := ps.d rfl
    refine ⟨sv, fun _ x => ?_, fun h => absurd h (by simp), fun h => absurd h (by simp), fun p hp f => ?_⟩
    · change DenseGain (s.rD x) (v.rD x) (gain (places a b 0 m true) (fun p => p.1 = x ∨ p.2 = x) v.work)
      have g1 : DenseGain (s.rD x) (d.rD x) (gain (places a b a b true) (fun p => p.1 = x ∨ p.2 = x) d.work) := by
        rw [gain_tri]
        split_ifs with hx
        · exact ⟨sd.1 x, fun f => ⟨(inn x hx f).1, (inn x hx f).2.2⟩⟩
        · rw [out_ x hx]
          exact DenseGain.refl (start.1 x)
      have g2 : DenseGain (d.rD x) (v.rD x)
          (gain (places a b b m false) (fun p => p.1 = x ∨ p.2 = x) v.work) := by
        rw [gain_both a b b m x le_rfl, gain_rows, gain_cols]
        exact gD x
      have union : places a b 0 m true = places a b a b true ∪ places a b b m false := by
        ext p
        rw [Finset.mem_union]
        exact split p
      have disj : Disjoint (places a b a b true) (places a b b m false) := by
        rw [Finset.disjoint_left]
        exact fun p h => apart p h
      have same : gain (places a b a b true) (fun p => p.1 = x ∨ p.2 = x) v.work =
          gain (places a b a b true) (fun p => p.1 = x ∨ p.2 = x) d.work :=
        gain_congr _ _ fun p hp => vsame p (apart p hp)
      rw [union, gain_union _ _ disj, same]
      exact g1.trans g2
    · change (v.rD p.1).IsFin ∨ (v.rD p.2).IsFin at f
      change (v.work p).hi.IsFin
      rcases (split p).1 hp with h | h
      · have h' := h
        rw [mem_places] at h'
        simp only [if_true] at h'
        have i1 : p.1 ∈ Finset.Ico a b := Finset.mem_Ico.2 (by omega)
        have i2 : p.2 ∈ Finset.Ico a b := Finset.mem_Ico.2 (by omega)
        rw [vsame p (apart p h)]
        rcases f with f | f
        · have r := (inn p.1 i1 ((gD p.1).2 f).1).2.1 p.2 i2
          rwa [max_eq_left h'.2, min_eq_right h'.2] at r
        · have r := (inn p.2 i2 ((gD p.2).2 f).1).2.1 p.1 i1
          rwa [max_eq_right h'.2, min_eq_left h'.2] at r
      · exact fin p h f

/-- **One call of `eliminate` on the tile.** -/
theorem tile_run {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : OneSub sub) (habs : AbsSame NumOf.size NumOf.IsFin absS) (habr : AbsRect NumOf.size NumOf.IsFin absR)
    (hq : Quantised (fun _ => True) quant) (cx : Bool) (K : ℕ) (K0 : 0 < K) (s : DenseState k)
    (r : DenseState k × ℕ) (out : r ∈ eliminate_first sub absS absR quant cx K s) :
    Step true sub K 0 K s r.1 ∧
      Treated (dense_seen true (fun _ _ => 0) (fun _ => false)) true K (blockEnd 512 K) (fun _ => True) 0 K r.2 s r.1 ∧
      1 ≤ r.2 ∧ r.2 ≤ K := by
  unfold eliminate_first at out
  have A := recurse_glue _ _ (Step true sub K) K
    (fun a b _ ab short bK s t ht => first_leaf hsub habs habr hq K a b ab short bK s t ht)
    (fun a b c x y z w ab bc d h1 hu h2 =>
      step_glue ab bc d h1 (upd_step sub cx true _ _ K a b c y z hu).1 h2)
    0 K (dvd_zero _) K0 le_rfl s r out
  have T := _Sweep.recurse.contract (dense_leaf sub absS absR quant K)
    (dense_upd sub cx true (fun _ _ => 0) (fun _ => false) K)
    (dense_seen true (fun _ _ => 0) (fun _ => false)) true K K 512 (fun _ => True) (by norm_num)
    (fun a b _ ab _ bK _ s t ht => dense_leaf.leaf_spec sub absS absR quant (fun _ => True) trivial hsub hq
      _ _ K a b ab bK s t ht)
    (fun a b c s t ht _ _ _ => (upd_step sub cx true _ _ K a b c s t ht).2)
    0 K (dvd_zero _) K0 le_rfl (Or.inr rfl) s r out
  exact ⟨A.1, T.1, T.2, A.2⟩

/-- The factor of the tile gives `TileRows`, which `rest_run` needs for the calls below the tile. -/
theorem tile_rows_norm {σ : Type} {O : Seen σ} {first : Bool} {m K ρ : ℕ} {good : ℂ → Prop} {s t : σ}
    (h : Treated O first m (blockEnd 512 K) good 0 K ρ s t) : TileRows (O.F t) K := by
  intro a b da ab short bK j
  have n := (h.norms j a (Finset.mem_Ico.2 ⟨Nat.zero_le _, lt_of_lt_of_le ab bK⟩)).1
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => sq_nonneg _) n
  rw [Finset.mem_Ico] at hc
  refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, lt_of_lt_of_le hc.2 bK⟩, ?_⟩
  unfold blockEnd
  omega

/-- The column `x` of the tile below the diagonal. -/
noncomputable def colIn {k : Kind} (K x : ℕ) (W : ℕ × ℕ → PairOf k) : ℝ :=
  ∑ j ∈ Finset.Ico (x + 1) K, NumOf.size (W (j, x)).hi

lemma tile_gain {k : Kind} (K x : ℕ) (xK : x < K) (W : ℕ × ℕ → PairOf k) :
    gain (places 0 K 0 K true) (fun p => p.1 = x ∨ p.2 = x) W =
      (∑ c : Fin (x + 1), NumOf.size (W (x, c.val)).hi) + colIn K x W := by
  rw [gain_tri, if_pos (Finset.mem_Ico.2 ⟨Nat.zero_le _, xK⟩), ← Finset.range_eq_Ico,
    ← Finset.sum_range_add_sum_Ico _ (show x + 1 ≤ K by omega),
    Fin.sum_univ_eq_sum_range (fun c => NumOf.size (W (x, c)).hi)]
  unfold colIn
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [max_eq_left (by omega : j ≤ x), min_eq_right (by omega : j ≤ x)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [max_eq_right (by omega : x ≤ j), min_eq_left (by omega : x ≤ j)]

/-! ## The chunk of a tile row -/

/-- The state at the start of the call on the tile: the pairs `V` of row `x` up to the diagonal, the other entries `U0`
(the other rows of the gathered tile), `rD` = the sums `r` of the rows: `r` for row `x`, `R0` for the others. -/
def tileState {k : Kind} (x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (r : Float64Val)
    (V : Fin (x + 1) → DPair (dim k)) : DenseState k :=
  { dense_zero (fun p => if h : p.1 = x ∧ p.2 < x + 1 then fromD (V ⟨p.2, h.2⟩) else U0 p) with
    rD := fun y => if y = x then r else R0 y }

lemma tileState_start {k : Kind} (x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (r : Float64Val)
    (V : Fin (x + 1) → DPair (dim k)) (rnn : NonNegOrInf r) (R0nn : ∀ y, NonNegOrInf (R0 y)) :
    SumsStart (tileState x U0 R0 r V) := by
  refine ⟨fun y => ?_, fun _ => nonNegOrInf_zero, fun _ => nonNegOrInf_zero⟩
  change NonNegOrInf (if y = x then r else R0 y)
  split
  · exact rnn
  · exact R0nn y

/-- The field `elim` for the row `x` of the tile in the columns `[j0, j0 + K)`: the sweep, kept if its factor and signs
are `F` and `σ` and its column `x` sums to `inT`. -/
noncomputable def tileElim (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (cx : Bool) (K x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (j0 : ℕ)
    (inT : ℝ) (V : Fin (x + 1) → DPair (dim k)) (r _q : Float64Val) : Prog (Elim (dim k) (x + 1)) := do
  Prog.require (NonNegOrInf r)
  let t ← eliminate_first sub absS absR quant cx K (tileState x U0 R0 r V)
  Prog.require ((∀ c ≤ x, ∀ n < K, F (j0 + c) (j0 + n) = t.1.F c n) ∧ (∀ n < K, σ (j0 + n) = signOf t.1.neg n) ∧
    colIn K x t.1.work = inT)
  pure ⟨fun c => toD (t.1.work (x, c.val)), t.1.rD x,
    (t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero, t.2⟩

/-- The chunk of the columns `[j0, j0 + K)`, as the own row `j0 + x` of the tile sees it. -/
noncomputable def tileChunk (M : ArithModel) {k : Kind} (sub : ℂ → PairOf k → Prog (PairOf k))
    (absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val))
    (absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val)))
    (quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val)))
    (cx : Bool) (K x : ℕ) (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ) (j0 : ℕ)
    (inT : ℝ) (sub0 : Fin (x + 1) → DPair (dim k) → Prog (DPair (dim k))) (L : Fin (x + 1) → DPair (dim k))
    (cols : Float64Val → Prog Float64Val) (colT : ℝ) : RowChunk (dim k) where
  j0 := j0
  j1 := j0 + K
  nb := leaves 512 K + 1
  nj := x + 1
  col := fun c => j0 + c.val
  eb := fun c => j0 + blockEnd 512 K c.val
  diag := some ⟨x, Nat.lt_succ_self x⟩
  tile := true
  loaded := L
  sub := sub0
  elim := tileElim M sub absS absR quant cx K x U0 R0 F σ j0 inT
  inT := inT
  cols := cols
  colT := colT

lemma tileElim_run {M : ArithModel} {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    {cx : Bool} {K x : ℕ} {U0 : ℕ × ℕ → PairOf k} {R0 : ℕ → Float64Val} {F : ℕ → ℕ → ℂ} {σ : ℕ → ℂ} {j0 : ℕ}
    {inT : ℝ} {V : Fin (x + 1) → DPair (dim k)} {r q : Float64Val} {o : Elim (dim k) (x + 1)}
    (out : o ∈ tileElim M sub absS absR quant cx K x U0 R0 F σ j0 inT V r q) :
    NonNegOrInf r ∧ ∃ t, t ∈ eliminate_first sub absS absR quant cx K (tileState x U0 R0 r V) ∧
      ((∀ c ≤ x, ∀ n < K, F (j0 + c) (j0 + n) = t.1.F c n) ∧ (∀ n < K, σ (j0 + n) = signOf t.1.neg n) ∧
        colIn K x t.1.work = inT) ∧
      o = ⟨fun c => toD (t.1.work (x, c.val)), t.1.rD x,
        (t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero, t.2⟩ := by
  unfold tileElim at out
  obtain ⟨_, rnn, t, ht, _, hm, e⟩ := out
  exact ⟨rnn, t, ht, hm, e⟩

/-- **The tile**: all fields of `Callees` for the chunk of a tile row. Suppliers: `hsub`: `crt_tile`. `habs`, `habr`,
`hsame`, `hrect`: `abs_sums` (the wrapper, `SweepLinkAbs.lean`). `hq`: `to_integers` with `residues_of`. `tile`:
`K ≤ 8192`. `xK`: the row is in the tile. `R0nn`: sums of moduli. `hsub0`: `reconstruct_sub`. `hcols`: `cols_spec`. -/
theorem tile_fields (M : ArithModel) {k : Kind} {sub : ℂ → PairOf k → Prog (PairOf k)}
    {absS : ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → Prog (ℕ → Float64Val)}
    {absR : ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → NumOf k) → (ℕ → Float64Val) → (ℕ → Float64Val) →
      Prog ((ℕ → Float64Val) × (ℕ → Float64Val))}
    {quant : ℕ → ℕ → ℕ → ℕ → Prog ((ℕ → ℕ → ℂ) × (ℕ → Float64Val))}
    (hsub : SubParts sub) (habs : AbsSame NumOf.size NumOf.IsFin absS) (habr : AbsRect NumOf.size NumOf.IsFin absR)
    (hsame : AbsSameUp NumOf.size 75 absS) (hrect : AbsRectUp NumOf.size 18 323 absR)
    (hq : Quantised (fun _ => True) quant) (cx : Bool) (K x : ℕ) (xK : x < K) (tile : K ≤ 8192)
    (U0 : ℕ × ℕ → PairOf k) (R0 : ℕ → Float64Val) (R0nn : ∀ y, NonNegOrInf (R0 y)) (F : ℕ → ℕ → ℂ) (σ : ℕ → ℂ)
    (j0 : ℕ) (inT : ℝ) (sub0 : Fin (x + 1) → DPair (dim k) → Prog (DPair (dim k)))
    (L : Fin (x + 1) → DPair (dim k)) (cols : Float64Val → Prog Float64Val) (colT : ℝ)
    (hsub0 : 0 < j0 → ∀ c : Fin (x + 1), ∀ V, ∀ W ∈ sub0 c V, ∀ n : Fin (dim k),
      Sub1 (part n (update_Z F F σ 0 j0 (j0 + x, j0 + c.val))) (V n) (W n))
    (hcols : ∀ r r', r' ∈ cols r → (r'.IsFin → r.IsFin) ∧ ∀ n a S, Low n 0 S r → Up a S r →
      Low n 0 (S + colT) r' ∧ Up (a + 2 ^ 31) (S + colT) r') :
    Callees F σ (j0 + x) (tileChunk M sub absS absR quant cx K x U0 R0 F σ j0 inT sub0 L cols colT) := by
  have K0 : 0 < K := by omega
  have mem : ∀ c ≤ x, (x, c) ∈ places 0 K 0 K true := fun c hc => by
    rw [mem_places]
    simp only [if_true]
    omega
  have run := fun (r : Float64Val) (V : Fin (x + 1) → DPair (dim k)) t ht =>
    tile_run hsub.1 habs habr hq cx K K0 (tileState x U0 R0 r V) t ht
  refine ⟨fun h c V W hW n => hsub0 h c V W hW n, fun V r q o ho => ?_, fun V r q o ho j => ?_,
    fun V r q o ho f => ?_, fun h => Bool.noConfusion h, fun V r q o ho n a S low up => ?_,
    fun _ V r q o ho => ?_, fun h => Bool.noConfusion h, hcols,
    fun j => Nat.add_le_add_left (min_le_left _ _) _⟩
  · obtain ⟨-, t, ht, -, rfl⟩ := tileElim_run (q := q) ho
    have := (run r V t ht).2.2.2
    change t.2 ≤ 2 ^ 20
    omega
  · change Fin (x + 1) at j
    change Fin (x + 1) → DPair (dim k) at V
    obtain ⟨-, t, ht, hm, rfl⟩ := tileElim_run (q := q) ho
    obtain ⟨A, T, -, -⟩ := run r V t ht
    have jx : j.val ≤ x := Nat.le_of_lt_succ j.isLt
    obtain ⟨cuts, ch, eq, l1, l2, nz⟩ := T.subtracted _ (mem j.val jx)
    change t.1.hist (x, j.val) =
      [] ++ cuts.map (fun q => update_Z t.1.F t.1.F (signOf t.1.neg) q.1 q.2 (x, j.val)) at eq
    obtain ⟨zs, hz, sb⟩ := A.subs (x, j.val)
    change t.1.hist (x, j.val) = [] ++ zs at hz
    have zse : zs = cuts.map (fun q => update_Z t.1.F t.1.F (signOf t.1.neg) q.1 q.2 (x, j.val)) := by
      rw [List.nil_append] at hz eq
      exact hz.symm.trans eq
    have start : (tileState x U0 R0 r V).work (x, j.val) = fromD (V j) := by
      change (if h : x = x ∧ j.val < x + 1 then fromD (V ⟨j.val, h.2⟩) else U0 (x, j.val)) = _
      rw [dif_pos ⟨rfl, j.isLt⟩]
    have subs := subs_of_subtracted hsub zs _ _ sb (fun z hz => by
      rw [zse] at hz
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hz
      exact nz q hq')
    rw [start, toD_fromD, zse] at subs
    have numbers : (cuts.map fun q => (j0 + q.1, j0 + q.2)).map
          (fun q => update_Z F F σ q.1 q.2 (j0 + x, j0 + j.val)) =
        cuts.map (fun q => update_Z t.1.F t.1.F (signOf t.1.neg) q.1 q.2 (x, j.val)) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq' => ?_
      exact update_Z_shift F t.1.F t.1.F σ (signOf t.1.neg) j0 (j0 + x) x j.val K q.1 q.2
        ((chain_snd_le ch q hq').trans (min_le_left _ _)) (hm.1 x le_rfl) (hm.1 j.val jx) hm.2.1
    refine ⟨cuts.map fun q => (j0 + q.1, j0 + q.2), ?_, by rwa [List.length_map], by rwa [List.length_map], ?_⟩
    · have c := chain_shift j0 ch
      rwa [add_zero] at c
    · change Subs ((cuts.map fun q => (j0 + q.1, j0 + q.2)).map
        (fun q => update_Z F F σ q.1 q.2 (j0 + x, j0 + j.val))) (V j) (toD (t.1.work (x, j.val)))
      rw [numbers]
      exact subs
  · change Fin (x + 1) → DPair (dim k) at V
    obtain ⟨rnn, t, ht, -, rfl⟩ := tileElim_run (q := q) ho
    obtain ⟨A, -, -, -⟩ := run r V t ht
    obtain ⟨-, S⟩ := A.sums (tileState_start x U0 R0 r V rnn R0nn)
    refine ⟨fun c n => ?_, ?_⟩
    · change Fin (x + 1) at c
      exact toD_fin _ (S.fin (x, c.val) (mem c.val (Nat.le_of_lt_succ c.isLt)) (Or.inl f)) n
    · have g := (S.gD rfl x).2 f
      change (if x = x then r else R0 x).IsFin ∧ _ at g
      rw [if_pos rfl] at g
      exact g.1
  · change Fin (x + 1) → DPair (dim k) at V
    obtain ⟨rnn, t, ht, hm, rfl⟩ := tileElim_run (q := q) ho
    obtain ⟨A, -, -, -⟩ := run r V t ht
    have start := tileState_start x U0 R0 r V rnn R0nn
    obtain ⟨-, Sm⟩ := A.sums start
    have sum : (∑ c : Fin (x + 1), absHi (toD (t.1.work (x, c.val)))) + inT =
        gain (places 0 K 0 K true) (fun p => p.1 = x ∨ p.2 = x) t.1.work := by
      rw [tile_gain K x xK, hm.2.2]
      exact congrArg (· + inT) (Finset.sum_congr rfl fun c _ => absHi_toD _)
    have rD : (tileState x U0 R0 r V).rD x = r := by
      change (if x = x then r else R0 x) = r
      rw [if_pos rfl]
    change Low n 0 (S + ((∑ c : Fin (x + 1), absHi (toD (t.1.work (x, c.val)))) + inT)) (t.1.rD x) ∧
      Up (a + 2 ^ 24) (S + ((∑ c : Fin (x + 1), absHi (toD (t.1.work (x, c.val)))) + inT)) (t.1.rD x)
    rw [sum]
    refine ⟨?_, ?_⟩
    · have g := Sm.gD rfl x
      rw [rD] at g
      exact low_gain low (gain_nonneg _ _ _) g
    · exact tile_sums_up sub absS absR quant hsame hrect cx _ _ K K0 tile _ start t ht x a S low.2.1
        (by rw [rD]; exact up)
  · change Fin (x + 1) → DPair (dim k) at V
    obtain ⟨-, t, ht, hm, rfl⟩ := tileElim_run (q := q) ho
    obtain ⟨A, T, -, -⟩ := run r V t ht
    change Low (leaves 512 K + 1) (leaves 512 K + 1) (chunkSq F (j0 + x) j0 (j0 + K))
      ((t.1.sq x).foldl (fun q ν => M.add_rn q (M.mul_rn ν ν)) float64Zero)
    obtain ⟨N, e, sqs⟩ := T.squares x xK
    change (t.1.sq x).map (fun ν => ν.val * (2 : ℝ) ^ (-90 : ℤ)) = [] ++ N at e
    change ∑ c ∈ Finset.Ico 0 K, ‖t.1.F x c‖ ^ 2 ≤ (N.map (· ^ 2)).sum at sqs
    obtain ⟨N', e', len, pos⟩ := A.sq x
    change t.1.sq x = [] ++ N' at e'
    rw [List.nil_append] at e e'
    rw [e']
    have fold := low_fold M N' float64Zero 0 0 0 Low.zero pos
    have le : chunkSq F (j0 + x) j0 (j0 + K) ≤ (N'.map fun ν => ν.val ^ 2).sum :=
      chunk_le F (j0 + x) j0 K (t.1.F x) N' N (hm.1 x le_rfl) (by rw [← e, e']) sqs
    have len' : N'.length ≤ leaves 512 K := len
    refine low_le (fold.mono (by omega) (by omega)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    rw [zero_add]
    exact le

end Common.SweepLink
