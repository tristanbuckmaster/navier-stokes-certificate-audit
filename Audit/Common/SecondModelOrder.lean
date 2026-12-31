import Audit.adjoint.second_model
import Audit.Common.KernelOrder

/-!
# `adjoint/second_model.py`, `_cell`: the kernel of `_square_program` for the operands in either order

`_cell.contract` (`second_model.lean`) takes for the ball of a slot the tree `square_program` evaluated in the order in
which it is written. `FusedKernel.__init__` sorts the two operands of each addition and multiplication by their names
(`arith/balls.py:561-562`; `Common/KernelOrder.lean`); with the factor `R⁻²` the kernel takes `(1/r)(1/r)` first and
the energy second. Here:

* `_cell.contract_with`: the conclusion of `_cell.contract` for any balls of the terms that enclose the exact terms;
* `_cell.contract_any_order`: the conclusion for every ball that the kernel can compute, that is for every tree with
  `BallExpr.Reordered`, and for the product `q W` of the weight in either order.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls

namespace adjoint.second_model

/-- The balls that the kernel computes for the pieces: for each block, piece, node and column one ball. -/
abbrev Term (κ : Type) : Type := (B : Block κ) → (P : Piece κ B.nodes) → Fin B.nodes × Fin P.width → RealBall

/-- `_cell.step` with the balls `term`. -/
noncomputable def _cell.stepWith {κ γ : Type} [DecidableEq γ] (M : ArithModel) (term : Term κ) (cell : γ)
    (table : γ → Fin 2 → κ → Float64Val) (x : Σ B : Block κ, Piece κ B.nodes) :
    Prog (γ → Fin 2 → κ → Float64Val) :=
  if x.2.slot < 3 then pure table
  else do
    let s ← Prog.each fun col : Fin x.2.width =>
      Assume.torch.sum M fun n => orbit.box.upper_end M (term x.1 x.2 (n, col))
    pure (Function.update table cell (Function.update (table cell) (group x.2.slot)
      (Function.extend x.2.key (fun col => M.add_rn (table cell (group x.2.slot) (x.2.key col)) (s col))
        (table cell (group x.2.slot)))))

/-- `_cell` with the balls `term`. -/
noncomputable def _cellWith {κ γ : Type} [DecidableEq γ] (M : ArithModel) (term : Term κ) (dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table : γ → Fin 2 → κ → Float64Val) : Prog (γ → Fin 2 → κ → Float64Val) :=
  if dry then pure table else (pieces_of blocks).foldlM (_cell.stepWith M term cell) table

/-- `_cell` is the case of the balls in the written order. -/
theorem _cellWith_term_ball {κ γ : Type} [DecidableEq γ] (M : ArithModel) (keepLow dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table : γ → Fin 2 → κ → Float64Val) :
    _cellWith M (term_ball M keepLow) dry cell blocks table = _cell M keepLow dry cell blocks table := rfl

theorem _cellWith.exists_result {κ γ : Type} [DecidableEq γ] (M : ArithModel) (term : Term κ) (dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table : γ → Fin 2 → κ → Float64Val) :
    ∃ r, r ∈ _cellWith M term dry cell blocks table := by
  unfold _cellWith
  split_ifs
  · exact Prog.exists_pure _
  generalize pieces_of blocks = L
  induction L generalizing table with
  | nil => exact Prog.exists_pure _
  | cons x L ih =>
    rw [List.foldlM_cons]
    refine Prog.exists_bind ?_ fun t _ => ih t
    unfold _cell.stepWith
    split_ifs
    · exact Prog.exists_pure _
    exact Prog.exists_bind (Prog.exists_each fun _ => Assume.torch.exists_sum M _) fun _ _ => Prog.exists_pure _

private lemma term_nonneg' (slot : ℕ) {W q R : ℝ} (hW : 0 ≤ W) (hq : 0 ≤ q) (c : ℂ) : 0 ≤ term_exact slot W q R c := by
  unfold term_exact
  refine mul_nonneg (mul_nonneg (sq_nonneg _) ?_) ?_
  · split_ifs
    exacts [mul_nonneg hW hq, hW]
  · split_ifs
    exacts [mul_self_nonneg _, zero_le_one]

/-! ### The loop -/

/-- The facts about one piece that the loop needs: keys of the piece are different, the block is not too large, and
the upper ends are upper ends of the exact terms. -/
private structure Good (M : ArithModel) {κ : Type} (term : Term κ) (N : ℕ)
    (t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ)
    (x : Σ B : Block κ, Piece κ B.nodes) : Prop where
  inj : Function.Injective x.2.key
  size : x.1.nodes ≤ N
  t0 : ∀ n col, 0 ≤ t x n col
  up : 3 ≤ x.2.slot → ∀ n col, NonNegOrInf (orbit.box.upper_end M (term x.1 x.2 (n, col))) ∧
    ((orbit.box.upper_end M (term x.1 x.2 (n, col))).IsFin →
      t x n col ≤ (orbit.box.upper_end M (term x.1 x.2 (n, col))).val)

private lemma share_nonneg {M : ArithModel} {κ : Type} {term : Term κ} {N : ℕ}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    {x : Σ B : Block κ, Piece κ B.nodes} (good : Good M term N t x) (g : Fin 2) (k : κ) : 0 ≤ share t g k x := by
  unfold share
  split_ifs
  swap
  · exact le_rfl
  by_cases h : ∃ col, x.2.key col = k
  · obtain ⟨col, rfl⟩ := h
    rw [good.inj.extend_apply]
    exact Finset.sum_nonneg fun n _ => good.t0 n col
  · rw [Function.extend_apply' _ _ _ h]

private lemma share_of_not_hit {κ : Type}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    {x : Σ B : Block κ, Piece κ B.nodes} {g : Fin 2} {k : κ} (h : ¬ hit g k x) : share t g k x = 0 := by
  unfold share
  split_ifs with c
  swap
  · rfl
  exact Function.extend_apply' _ _ _ fun e => h ⟨c.1, c.2, e⟩

/-- One turn: an entry that the piece does not enter is unchanged; one that it enters gets the sum added and loses at
most the factor `(1 - u)` for the addition and `(1 - u)^N` for the sum over the nodes. -/
private lemma step_spec {M : ArithModel} {κ γ : Type} [DecidableEq γ] {term : Term κ} {N : ℕ} {cell : γ}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    {x : Σ B : Block κ, Piece κ B.nodes} (good : Good M term N t x) {T T' : γ → Fin 2 → κ → Float64Val}
    (out : T' ∈ _cell.stepWith M term cell T x) (nn : ∀ g k, NonNegOrInf (T cell g k)) :
    (∀ c, c ≠ cell → T' c = T c) ∧ (∀ g k, ¬ hit g k x → T' cell g k = T cell g k) ∧
    (∀ g k, NonNegOrInf (T' cell g k)) ∧
    (∀ g k, hit g k x → (T' cell g k).IsFin → (T cell g k).IsFin ∧
      (1 - u) * (T cell g k).val + (1 - u) ^ (N + 1) * share t g k x ≤ (T' cell g k).val) := by
  unfold _cell.stepWith at out
  split_ifs at out with skip
  · rw [Prog.mem_pure.1 out]
    have no : ∀ g k, ¬ hit g k x := fun g k h => absurd h.1 (not_le.2 skip)
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, nn, fun g k h => absurd h (no g k)⟩
  obtain ⟨s, hs, out⟩ := Prog.mem_bind.1 out
  rw [Prog.mem_pure.1 out]
  have three : 3 ≤ x.2.slot := not_lt.1 skip
  have sums : ∀ col, NonNegOrInf (s col) ∧ ((s col).IsFin → (1 - u) ^ N * ∑ n, t x n col ≤ (s col).val) := by
    intro col
    have h := Assume.torch.sum_lower M (hs col) fun n => (good.up three n col).1
    refine ⟨h.1, fun f => ?_⟩
    obtain ⟨terms, low⟩ := h.2 f
    have a : ∑ n, t x n col ≤ ∑ n, (orbit.box.upper_end M (term x.1 x.2 (n, col))).val :=
      Finset.sum_le_sum fun n _ => (good.up three n col).2 (terms n)
    have b := one_sub_u_pow_anti (show x.1.nodes - 1 ≤ N by have := good.size; omega)
    exact (mul_le_mul b a (Finset.sum_nonneg fun n _ => good.t0 n col)
      (pow_nonneg one_sub_u_nonneg _)).trans low
  set g₀ := group x.2.slot with hg₀
  set new := Function.extend x.2.key (fun col => M.add_rn (T cell g₀ (x.2.key col)) (s col)) (T cell g₀) with hnew
  have val : ∀ g k, Function.update T cell (Function.update (T cell) g₀ new) cell g k =
      if g = g₀ then new k else T cell g k := by
    intro g k
    rw [Function.update_self]
    by_cases h : g = g₀
    · subst h; rw [Function.update_self, if_pos rfl]
    · rw [Function.update_of_ne h, if_neg h]
  have at_key : ∀ col, new (x.2.key col) = M.add_rn (T cell g₀ (x.2.key col)) (s col) := fun col =>
    good.inj.extend_apply _ _ _
  have off : ∀ k, (¬ ∃ col, x.2.key col = k) → new k = T cell g₀ k := fun k h => Function.extend_apply' _ _ _ h
  refine ⟨fun c h => Function.update_of_ne h _ _, fun g k no => ?_, fun g k => ?_, fun g k yes fin => ?_⟩
  · rw [val]
    split_ifs with h
    swap
    · rfl
    subst h
    exact off k fun e => no ⟨three, hg₀.symm, e⟩
  · rw [val]
    split_ifs with h
    swap
    · exact nn g k
    by_cases e : ∃ col, x.2.key col = k
    · obtain ⟨col, rfl⟩ := e
      rw [at_key]
      exact nonNegOrInf_add_rn M (nn _ _) (sums col).1
    · rw [off k e]; exact nn _ _
  · obtain ⟨-, hg, col, rfl⟩ := yes
    have hg' : g = g₀ := hg.symm
    subst hg'
    rw [val, if_pos rfl, at_key] at fin ⊢
    obtain ⟨afin, sfin⟩ := add_rn_isFin_args M fin
    refine ⟨afin, ?_⟩
    have a0 := (nn g₀ (x.2.key col)).2 afin
    have s0 := (sums col).1.2 sfin
    have low := one_sub_mul_le_add_rn M fin (add_nonneg a0 s0)
    have sh : share t g₀ (x.2.key col) x = ∑ n, t x n col := by
      unfold share
      rw [if_pos ⟨three, hg₀.symm⟩, good.inj.extend_apply]
    rw [sh, pow_succ']
    have := mul_le_mul_of_nonneg_left ((sums col).2 sfin) one_sub_u_nonneg
    linarith

/-- The loop over a list of pieces. -/
private lemma loop_spec {M : ArithModel} {κ γ : Type} [DecidableEq γ] {term : Term κ} {N : ℕ} {cell : γ}
    {t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ}
    (L : List (Σ B : Block κ, Piece κ B.nodes)) (good : ∀ x ∈ L, Good M term N t x)
    (T T' : γ → Fin 2 → κ → Float64Val) (out : T' ∈ L.foldlM (_cell.stepWith M term cell) T)
    (nn : ∀ g k, NonNegOrInf (T cell g k)) :
    (∀ c, c ≠ cell → T' c = T c) ∧ (∀ g k, (∀ x ∈ L, ¬ hit g k x) → T' cell g k = T cell g k) ∧
    (∀ g k, NonNegOrInf (T' cell g k) ∧ ((T' cell g k).IsFin → (T cell g k).IsFin ∧
      (1 - u) ^ hits g k L * (T cell g k).val + (1 - u) ^ (hits g k L + N) * (L.map (share t g k)).sum
        ≤ (T' cell g k).val)) := by
  induction L generalizing T with
  | nil =>
    rw [Prog.mem_pure.1 out]
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun g k => ⟨nn g k, fun f => ⟨f, by simp [hits]⟩⟩⟩
  | cons x L ih =>
    rw [List.foldlM_cons] at out
    obtain ⟨T1, h1, out⟩ := Prog.mem_bind.1 out
    have gx := good x List.mem_cons_self
    have gL : ∀ y ∈ L, Good M term N t y := fun y hy => good y (List.mem_cons_of_mem _ hy)
    obtain ⟨s1, s2, s3, s4⟩ := step_spec gx h1 nn
    obtain ⟨i1, i2, i3⟩ := ih gL T1 out s3
    refine ⟨fun c h => (i1 c h).trans (s1 c h), fun g k no => ?_, fun g k => ⟨(i3 g k).1, fun f => ?_⟩⟩
    · exact (i2 g k fun y hy => no y (List.mem_cons_of_mem _ hy)).trans (s2 g k (no x List.mem_cons_self))
    obtain ⟨f1, low⟩ := (i3 g k).2 f
    have rest : 0 ≤ (L.map (share t g k)).sum := List.sum_nonneg fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact share_nonneg (gL y hy) g k
    simp only [List.map_cons, List.sum_cons]
    by_cases h : hit g k x
    · have count : hits g k (x :: L) = hits g k L + 1 := by simp [hits, h]
      obtain ⟨f0, step⟩ := s4 g k h f1
      refine ⟨f0, ?_⟩
      rw [count]
      set m := hits g k L with hm
      have here := share_nonneg gx g k
      have a := mul_le_mul_of_nonneg_left step (pow_nonneg one_sub_u_nonneg m)
      have b := mul_le_mul_of_nonneg_right
        (one_sub_u_pow_anti (show m + N ≤ m + 1 + N by omega)) rest
      have e1 : (1 - u) ^ m * ((1 - u) * (T cell g k).val + (1 - u) ^ (N + 1) * share t g k x) =
          (1 - u) ^ (m + 1) * (T cell g k).val + (1 - u) ^ (m + 1 + N) * share t g k x := by
        rw [show m + 1 + N = m + (N + 1) by omega, pow_add (1 - u) m (N + 1), pow_succ (1 - u) m]
        ring
      rw [mul_add]
      linarith
    · have count : hits g k (x :: L) = hits g k L := by simp [hits, h]
      have same := s2 g k h
      rw [same] at f1 low
      refine ⟨f1, ?_⟩
      rw [count, share_of_not_hit h, zero_add]
      exact low

/-! ### The number of pieces that enter one entry -/

open scoped Classical in
/-- In one block at most three pieces enter an entry: one for each slot of the group. -/
private lemma block_hits {κ : Type} (B : Block κ) (g : Fin 2) (k : κ)
    (slots : ∀ P ∈ B.pieces, P.slot ∈ ([0, 1, 2, 3, 4, 5, 15, 16, 17] : List ℕ))
    (once : B.pieces.Pairwise fun P Q => P.slot = Q.slot → ∀ i j, P.key i ≠ Q.key j) :
    hits g k (B.pieces.map fun P => (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) ≤ 3 := by
  unfold hits
  rw [List.countP_map, List.countP_eq_length_filter]
  suffices count : ∀ F : List (Piece κ B.nodes), F.Sublist B.pieces →
      (∀ P ∈ F, 3 ≤ P.slot ∧ group P.slot = g ∧ ∃ col, P.key col = k) → F.length ≤ 3 by
    refine count _ List.filter_sublist fun P hP => ?_
    have kept := (List.mem_filter.1 hP).2
    exact @of_decide_eq_true (hit g k (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) _ kept
  intro F part mem
  have nodup : (F.map Piece.slot).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (once.sublist part)
    intro P Q hP hQ h e
    obtain ⟨-, -, i, hi⟩ := mem P hP
    obtain ⟨-, -, j, hj⟩ := mem Q hQ
    exact h e i j (hi.trans hj.symm)
  have sub : F.map Piece.slot ⊆ if g = 0 then [3, 4, 5] else [15, 16, 17] := by
    intro s hs
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs
    obtain ⟨h3, hg, -⟩ := mem P hP
    have h := slots P (part.subset hP)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] at h3 hg ⊢ <;> first
      | omega
      | (rw [← hg]; simp [group])
  have := (nodup.subperm sub).length_le
  rw [List.length_map] at this
  refine this.trans ?_
  split_ifs <;> simp

private lemma hits_flat {κ : Type} (g : Fin 2) (k : κ) (blocks : List (Block κ))
    (h : ∀ B ∈ blocks, hits g k (B.pieces.map fun P => (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) ≤ 3) :
    hits g k (pieces_of blocks) ≤ 3 * blocks.length := by
  induction blocks with
  | nil => simp [hits, pieces_of]
  | cons B l ih =>
    have e : hits g k (pieces_of (B :: l)) =
        hits g k (B.pieces.map fun P => (⟨B, P⟩ : Σ B : Block κ, Piece κ B.nodes)) + hits g k (pieces_of l) := by
      simp [hits, pieces_of, List.flatMap_cons, List.countP_append]
    have h1 := h B List.mem_cons_self
    have h2 := ih fun C hC => h C (List.mem_cons_of_mem _ hC)
    rw [e, List.length_cons]
    omega

/-- `10^6` rounded additions lose less than the factor `1 + 2e-10`. -/
private lemma many : (1 : ℝ) ≤ (1 + 2 / 10 ^ 10) * (1 - u) ^ (1000000 : ℕ) := by
  have b := bernoulli_one_sub_u 1000000
  have k : (1 : ℝ) ≤ (1 + 2 / 10 ^ 10) * (1 - ((1000000 : ℕ) : ℝ) * u) := by
    rw [u_eq]; push_cast; norm_num
  exact k.trans (mul_le_mul_of_nonneg_left b (by positivity))

/-! ### The contract -/

/-- `_cell.contract` for any balls `term` that enclose the exact terms: the only property of the kernel balls that the
loop over the pieces uses. `term_encl` takes the place of `keepLow`, `hW`, `hq`, `hR` and `hc`; the other data, hypotheses
and the conclusion are those of `_cell.contract`. -/
theorem _cell.contract_with {κ γ : Type} [DecidableEq γ] (M : ArithModel) (term : Term κ) (dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table table' : γ → Fin 2 → κ → Float64Val)
    (W q R : (B : Block κ) → Fin B.nodes → ℝ)
    (c : (B : Block κ) → (P : Piece κ B.nodes) → Fin B.nodes → Fin P.width → ℂ)
    (I : Fin 2 → κ → ℝ)
    -- `grid.weights`: the weight balls, `W > 0` (`orbit/cell_grid.py`).
    (W_nonneg : ∀ B ∈ blocks, ∀ n, 0 ≤ W B n)
    -- `node_ball` (`orbit/cell_grid.py:208-249`): `q = 1 - x^2 ≥ 0`.
    (q_nonneg : ∀ B ∈ blocks, ∀ n, 0 ≤ q B n)
    -- the balls of the kernels, at every node and column of the pieces that are summed
    (term_encl : ∀ B ∈ blocks, ∀ P ∈ B.pieces, 3 ≤ P.slot → ∀ n col,
      Encloses (term B P (n, col)) (term_exact P.slot (W B n) (q B n) (R B n) (c B P n col)))
    -- `plan_families` with the kind 'RA' (`adjoint/second_model.py:98`): the slots of that kind are 0 to 5 and 15 to 17
    -- (`orbit/defect_program.py:176-180, 207-208`).
    (slots : ∀ B ∈ blocks, ∀ P ∈ B.pieces, P.slot ∈ ([0, 1, 2, 3, 4, 5, 15, 16, 17] : List ℕ))
    -- `slot_values` (`orbit/box.py:80-89`), one batch for each type (`orbit/defect_program.py:318-347`): the keys of a
    -- piece are different, no key in two pieces of one slot.
    (inj : ∀ B ∈ blocks, ∀ P ∈ B.pieces, Function.Injective P.key)
    (once : ∀ B ∈ blocks, B.pieces.Pairwise fun P Q => P.slot = Q.slot → ∀ i j, P.key i ≠ Q.key j)
    -- `defect/ranges.py:51, :86` (page `second_model.md`): at most 504 blocks, at most 504 nodes in each direction.
    (few : blocks.length ≤ 504) (small : ∀ B ∈ blocks, B.nodes ≤ 504 * 504)
    -- Line 169: `cell_sums` is empty before the sweep, and each cell is visited once (`orbit/box.py:903-923`; the
    -- recheck of :930-953 is off, since `chk` is 0).
    (empty : ∀ g k, table cell g k = float64Zero)
    -- The quadrature on the cell (page `second_model.md`, `_cell`, Assumes).
    (quadrature : ∀ g k, I g k ≤ ((pieces_of blocks).map
      (share (fun x n col => term_exact x.2.slot (W x.1 n) (q x.1 n) (R x.1 n) (c x.1 x.2 n col)) g k)).sum)
    (out : table' ∈ _cellWith M term dry cell blocks table) :
    (dry = true → table' = table) ∧
    (∀ d, d ≠ cell → table' d = table d) ∧
    (dry = false → ∀ g k, NonNegOrInf (table' cell g k) ∧
      ((table' cell g k).IsFin → 0 ≤ (table' cell g k).val ∧ I g k ≤ (1 + 2 / 10 ^ 10) * (table' cell g k).val) ∧
      ((∀ x ∈ pieces_of blocks, ¬ hit g k x) → table' cell g k = float64Zero ∧ I g k ≤ 0)) := by
  unfold _cellWith at out
  cases dry with
  | true =>
    rw [if_pos rfl] at out
    have e := Prog.mem_pure.1 out
    exact ⟨fun _ => e, fun _ _ => by rw [e], fun h => Bool.noConfusion h⟩
  | false =>
    rw [if_neg Bool.false_ne_true] at out
    set t : (x : Σ B : Block κ, Piece κ B.nodes) → Fin x.1.nodes → Fin x.2.width → ℝ :=
      fun x n col => term_exact x.2.slot (W x.1 n) (q x.1 n) (R x.1 n) (c x.1 x.2 n col) with ht
    have good : ∀ x ∈ pieces_of blocks, Good M term (504 * 504) t x := by
      intro x hx
      obtain ⟨B, hB, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
      refine ⟨inj B hB P hP, small B hB, fun n col => term_nonneg' _ (W_nonneg B hB n) (q_nonneg B hB n) _,
        fun three n col => ?_⟩
      have enc := term_encl B hB P hP three n col
      have h := orbit.box.upper_end.contract M _ _ enc
      exact ⟨h.1, fun f => (le_max_left _ _).trans (h.2.1 f).1⟩
    have zero : ∀ g k, NonNegOrInf (table cell g k) := fun g k => by rw [empty]; exact nonNegOrInf_zero
    obtain ⟨other, keep, entries⟩ := loop_spec (pieces_of blocks) good table table' out zero
    refine ⟨fun h => Bool.noConfusion h, other, fun _ g k => ⟨(entries g k).1, fun fin => ?_, fun none => ?_⟩⟩
    · have e0 := (entries g k).1.2 fin
      refine ⟨e0, ?_⟩
      obtain ⟨-, low⟩ := (entries g k).2 fin
      have z : (table cell g k).val = 0 := by rw [empty]; simp [float64Zero, Float64Val.val]
      rw [z, mul_zero, zero_add] at low
      have count : hits g k (pieces_of blocks) ≤ 3 * 504 :=
        (hits_flat g k blocks fun B hB => block_hits B g k (slots B hB) (once B hB)).trans (by omega)
      have S0 : 0 ≤ ((pieces_of blocks).map (share t g k)).sum := List.sum_nonneg fun a ha => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
        exact share_nonneg (good y hy) g k
      have big : (1 - u) ^ (1000000 : ℕ) ≤ (1 - u) ^ (hits g k (pieces_of blocks) + 504 * 504) :=
        one_sub_u_pow_anti (by omega)
      have le := (mul_le_mul_of_nonneg_right big S0).trans low
      refine (quadrature g k).trans ?_
      have m := many
      generalize (1 - u) ^ (1000000 : ℕ) = K at le m
      calc ((pieces_of blocks).map (share t g k)).sum
          ≤ (1 + 2 / 10 ^ 10) * K * ((pieces_of blocks).map (share t g k)).sum := le_mul_of_one_le_left S0 m
        _ = (1 + 2 / 10 ^ 10) * (K * ((pieces_of blocks).map (share t g k)).sum) := by ring
        _ ≤ (1 + 2 / 10 ^ 10) * (table' cell g k).val := mul_le_mul_of_nonneg_left le (by positivity)
    · refine ⟨(keep g k none).trans (empty g k), (quadrature g k).trans (le_of_eq ?_)⟩
      refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact share_of_not_hit (none y hy)

/-! ### Every order of the operands -/

/-- The formula of `_square_program` has the exact value `|c|² w R⁻²` (without `R⁻²` for the group 15), for any balls
of the weight that enclose `w`. -/
private lemma square_program_denotes {ι : Type} (with_r : Bool) (a : BallArr .complex ι) (w r : BallArr .real ι)
    (c : ι → ℂ) (w₀ R : ι → ℝ) (a_encl : ∀ i, EnclosesC (a i) (c i)) (w_encl : ∀ i, Encloses (w i) (w₀ i))
    (r_encl : ∀ i, Encloses (r i) (R i)) :
    (square_program with_r a w r).Proper ∧ (square_program with_r a w r).Denotes
      (fun i => ((‖c i‖ ^ 2 * w₀ i * (if with_r then (R i)⁻¹ * (R i)⁻¹ else 1) : ℝ) : ℂ)) := by
  have aenc : BallArr.Encloses (k := .complex) a c := a_encl
  have wL : BallArr.Encloses (k := .real) w (fun i => (w₀ i : ℂ)) := fun i => ⟨by simpa using w_encl i, by simp⟩
  have rL : BallArr.Encloses (k := .real) r (fun i => (R i : ℂ)) := fun i => ⟨by simpa using r_encl i, by simp⟩
  have re : (BallExpr.re (.leaf a)).Denotes fun i => ((c i).re : ℂ) := ⟨_, aenc, fun _ => rfl⟩
  have im : (BallExpr.im (.leaf a)).Denotes fun i => ((c i).im : ℂ) := ⟨_, aenc, fun _ => rfl⟩
  have eden : (BallExpr.mul (.add (.mul (.re (.leaf a)) (.re (.leaf a))) (.mul (.im (.leaf a)) (.im (.leaf a))))
      (.leaf (k := .real) w)).Denotes fun i => ((‖c i‖ ^ 2 * w₀ i : ℝ) : ℂ) := by
    refine ⟨fun i => ((c i).re : ℂ) * (c i).re + ((c i).im : ℂ) * (c i).im, fun i => (w₀ i : ℂ),
      ⟨_, _, ⟨_, _, re, re, fun _ => rfl⟩, ⟨_, _, im, im, fun _ => rfl⟩, fun _ => rfl⟩, wL, fun i => ?_⟩
    dsimp only
    rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
  unfold square_program
  cases with_r
  · refine ⟨by simp [BallExpr.Proper], ?_⟩
    simp only [Bool.false_eq_true, if_false, mul_one]
    exact eden
  · have inv : (BallExpr.inv (.leaf r)).Denotes fun i => (R i : ℂ)⁻¹ := ⟨_, rL, fun _ => rfl⟩
    refine ⟨by simp [BallExpr.Proper], ?_⟩
    simp only [if_true]
    refine ⟨_, fun i => (R i : ℂ)⁻¹ * (R i : ℂ)⁻¹, eden, ⟨_, _, inv, inv, fun _ => rfl⟩, fun i => ?_⟩
    push_cast; ring

/-- **`_cell`, for every ball that the kernel can compute.** `w B P` are the balls of the weight that the kernel of the
piece gets: `weight_of`, or the product `q W` in the other order. `E B P` is any tree with the operations of
`square_program` in another order of the operands; its balls are `term`. The kernel applies `ball_re` to the result
(`adjoint/second_model.py:77`); on a real ball this is the identity (`ball_re_R.contract`), so no node for it stands here.
The other data, hypotheses and the conclusion are those of `_cell.contract`. -/
theorem _cell.contract_any_order {κ γ : Type} [DecidableEq γ] (M : ArithModel) (keepLow dry : Bool) (cell : γ)
    (blocks : List (Block κ)) (table table' : γ → Fin 2 → κ → Float64Val)
    (W q R : (B : Block κ) → Fin B.nodes → ℝ)
    (c : (B : Block κ) → (P : Piece κ B.nodes) → Fin B.nodes → Fin P.width → ℂ)
    (I : Fin 2 → κ → ℝ)
    -- `grid.weights`: the weight balls, `W > 0` (`orbit/cell_grid.py`).
    (W_nonneg : ∀ B ∈ blocks, ∀ n, 0 ≤ W B n) (hW : ∀ B ∈ blocks, ∀ n, Encloses (B.weight n) (W B n))
    -- `node_ball` (`orbit/cell_grid.py:208-249`): the balls of `q = 1 - x^2` and of `R`.
    (q_nonneg : ∀ B ∈ blocks, ∀ n, 0 ≤ q B n) (hq : ∀ B ∈ blocks, ∀ n, Encloses (B.q n) (q B n))
    (hR : ∀ B ∈ blocks, ∀ n, Encloses (B.r n) (R B n))
    -- `FusedKernel.run`, `slot_values`: the slot balls enclose `c_s`.
    (hc : ∀ B ∈ blocks, ∀ P ∈ B.pieces, 3 ≤ P.slot → ∀ n col, EnclosesC (P.ball n col) (c B P n col))
    -- the balls of the weight that the kernel gets, and the tree that the kernel computes
    (w : (B : Block κ) → (P : Piece κ B.nodes) → Fin B.nodes → RealBall)
    (hw : ∀ B ∈ blocks, ∀ P ∈ B.pieces, 3 ≤ P.slot → ∀ n, w B P n = weight_of M B P.slot n ∨
      (first P.slot < P.slot ∧ w B P n = ball_mul_RR M (B.q n) (B.weight n)))
    (E : (B : Block κ) → (P : Piece κ B.nodes) → BallExpr (Fin B.nodes × Fin P.width) .real)
    (order : ∀ B ∈ blocks, ∀ P ∈ B.pieces, 3 ≤ P.slot →
      BallExpr.Reordered (square_program (decide (P.slot < 6)) (fun p => P.ball p.1 p.2) (fun p => w B P p.1)
        (fun p => B.r p.1)) (E B P))
    -- `plan_families` with the kind 'RA' (`adjoint/second_model.py:98`): the slots of that kind are 0 to 5 and 15 to 17
    -- (`orbit/defect_program.py:176-180, 207-208`).
    (slots : ∀ B ∈ blocks, ∀ P ∈ B.pieces, P.slot ∈ ([0, 1, 2, 3, 4, 5, 15, 16, 17] : List ℕ))
    -- `slot_values` (`orbit/box.py:80-89`), one batch for each type (`orbit/defect_program.py:318-347`): the keys of a
    -- piece are different, no key in two pieces of one slot.
    (inj : ∀ B ∈ blocks, ∀ P ∈ B.pieces, Function.Injective P.key)
    (once : ∀ B ∈ blocks, B.pieces.Pairwise fun P Q => P.slot = Q.slot → ∀ i j, P.key i ≠ Q.key j)
    -- `defect/ranges.py:51, :86` (page `second_model.md`): at most 504 blocks, at most 504 nodes in each direction.
    (few : blocks.length ≤ 504) (small : ∀ B ∈ blocks, B.nodes ≤ 504 * 504)
    -- Line 169: `cell_sums` is empty before the sweep, and each cell is visited once (`orbit/box.py:903-923`; the
    -- recheck of :930-953 is off, since `chk` is 0).
    (empty : ∀ g k, table cell g k = float64Zero)
    -- The quadrature on the cell (page `second_model.md`, `_cell`, Assumes).
    (quadrature : ∀ g k, I g k ≤ ((pieces_of blocks).map
      (share (fun x n col => term_exact x.2.slot (W x.1 n) (q x.1 n) (R x.1 n) (c x.1 x.2 n col)) g k)).sum)
    (out : table' ∈ _cellWith M (fun B P => (E B P).eval M keepLow) dry cell blocks table) :
    (dry = true → table' = table) ∧
    (∀ d, d ≠ cell → table' d = table d) ∧
    (dry = false → ∀ g k, NonNegOrInf (table' cell g k) ∧
      ((table' cell g k).IsFin → 0 ≤ (table' cell g k).val ∧ I g k ≤ (1 + 2 / 10 ^ 10) * (table' cell g k).val) ∧
      ((∀ x ∈ pieces_of blocks, ¬ hit g k x) → table' cell g k = float64Zero ∧ I g k ≤ 0)) := by
  refine _cell.contract_with M (fun B P => (E B P).eval M keepLow) dry cell blocks table table' W q R c I W_nonneg q_nonneg
    (fun B hB P hP three n col => ?_) slots inj once few small empty quadrature out
  have wenc : ∀ n, Encloses (w B P n) (if first P.slot < P.slot then W B n * q B n else W B n) := by
    intro n
    rcases hw B hB P hP three n with h | ⟨f, h⟩
    · rw [h]
      simp only [weight_of]
      split_ifs
      · exact (ball_mul_RR.contract M (B.weight n) (B.q n)).1 _ _ (hW B hB n) (hq B hB n)
      · exact hW B hB n
    · rw [h, if_pos f, mul_comm]
      exact (ball_mul_RR.contract M (B.q n) (B.weight n)).1 _ _ (hq B hB n) (hW B hB n)
  have d := square_program_denotes (decide (P.slot < 6)) (fun p : Fin B.nodes × Fin P.width => P.ball p.1 p.2)
    (fun p => w B P p.1) (fun p => B.r p.1) (fun p => c B P p.1 p.2)
    (fun p => if first P.slot < P.slot then W B p.1 * q B p.1 else W B p.1) (fun p => R B p.1)
    (fun p => hc B hB P hP three p.1 p.2) (fun p => wenc p.1) (fun p => hR B hB p.1)
  have h := (order B hB P hP three).encloses M keepLow d.1 d.2
  have h' := (h (n, col)).1
  simpa [term_exact] using h'

end adjoint.second_model

#print axioms adjoint.second_model._cell.contract_with
#print axioms adjoint.second_model._cell.contract_any_order
