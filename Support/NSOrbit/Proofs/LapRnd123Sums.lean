import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd141Aux
import NSOrbit.Proofs.LapRnd118F
import NSOrbit.Proofs.LapRnd118G
import NSOrbit.Proofs.LapRnd121Float
import NSOrbit.Proofs.LapRnd123Chain

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.Rnd141Aux
open NSOrbit.LapRnd121Float (u_pos u_le add_lo mul_lo)
open NSOrbit.LapRnd118F (Good good_comp good_foldl w1 w1_nonneg addRow_good addCol_good
  toChunks_flatten le_sum_chunks sum_flatten_map panelG panelQ panelG_nonneg panel_good squareG
  squareQ squareG_nonneg square_good mem_rowRange rowRange_length list_sum_nonneg')
open NSOrbit.LapRnd118G (Chain chain_le chain_mem chain_blocksOf block_gain sum_rowRange)
open NSOrbit.Rnd2aDefs.PackedInput (addAtRows)
open NSOrbit.LapRnd123Chain (LGood one_sub_nn one_sub_le of_good lg_comp lg_foldl lg_mono cardSum_nz)

namespace NSOrbit.LapRnd123Sums

lemma tree_fin (M : ArithModel) : ∀ T : SumTree, (T.evalRN M).IsFin → ∀ v ∈ T.leafVals, v.IsFin
  | .leaf a, h, v, hv => by
    simp only [SumTree.leafVals, List.mem_singleton] at hv
    exact hv ▸ h
  | .add t1 t2, h, v, hv => by
    have h' : (M.add_rn (t1.evalRN M) (t2.evalRN M)).IsFin := h
    obtain ⟨f1, f2⟩ := isFin_add_rn_args h'
    simp only [SumTree.leafVals, List.mem_append] at hv
    rcases hv with hv | hv
    · exact tree_fin M t1 f1 v hv
    · exact tree_fin M t2 f2 v hv

lemma cardSum_fin (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (site n : ℕ)
    (x : ℕ → Float64Val) (h : (cardSum Lb site n x).IsFin) : ∀ j < n, (x j).IsFin := by
  intro j hj
  unfold Rnd2aDefs.cardSum at h
  have hn : 0 < n := by omega
  rw [dif_pos hn] at h
  obtain ⟨T, hperm, hT⟩ := hO.out6_torch_numpy.2.2.2.1 site n hn (fun i : Fin n => x i)
  rw [hT] at h
  refine tree_fin M T h (x j) ?_
  apply hperm.mem_iff.mpr
  rw [List.mem_ofFn]
  exact ⟨⟨j, hj⟩, rfl⟩

lemma chain_split (f : ℕ → ℝ) : ∀ (l : List (ℕ × ℕ)) (a b : ℕ), Chain a b l →
    (l.map fun p => ∑ j ∈ Finset.Ico p.1 p.2, f j).sum = ∑ j ∈ Finset.Ico a b, f j
  | [], a, b, h => by
    have h' : a = b := h
    subst h'
    simp
  | p :: l, a, b, h => by
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.map_cons, List.sum_cons, chain_split f l _ _ h3, h1]
    exact Finset.sum_Ico_consecutive _ h2 (chain_le h3)

lemma chain_ind (x : ℕ) (S : ℝ) : ∀ (l : List (ℕ × ℕ)) (a b : ℕ), Chain a b l →
    (l.map fun p => if p.1 ≤ x ∧ x < p.2 then S else 0).sum = if a ≤ x ∧ x < b then S else 0
  | [], a, b, h => by
    have h' : a = b := h
    subst h'
    rw [if_neg (by omega)]
    simp
  | p :: l, a, b, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := chain_le h3
    rw [List.map_cons, List.sum_cons, chain_ind x S l _ _ h3, h1]
    by_cases c1 : a ≤ x ∧ x < p.2
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [if_neg c1, zero_add]
      by_cases c2 : p.2 ≤ x ∧ x < b
      · rw [if_pos c2, if_pos (by omega)]
      · rw [if_neg c2, if_neg (by omega)]

lemma rows_part (M : ArithModel) (cx : Bool) (W : Words) (step : ℕ) (hstep : 0 < step)
    (rows : List ℕ) (c0 c1 : ℕ) (hlen : rows.length ≤ 2 ^ 24) (hc : c1 - c0 < 2 ^ 24) :
    Good (fun r => (rows.toChunks step).foldl (fun r part => addRowSums M cx W part c0 c1 none r) r)
      (fun x => if x ∈ rows then ∑ j ∈ Finset.Ico c0 c1, w1 cx W x j else 0) (fun _ => True) := by
  have hfl := toChunks_flatten rows step hstep
  have hpart : ∀ p ∈ rows.toChunks step, p.length ≤ 2 ^ 24 := by
    intro p hp
    have h : p.Sublist (rows.toChunks step).flatten := List.sublist_flatten_of_mem hp
    rw [hfl] at h
    exact le_trans h.length_le hlen
  have e : ∀ x, ∑ j ∈ Finset.range (c1 - c0), w1 cx W x (c0 + j) =
      ∑ j ∈ Finset.Ico c0 c1, w1 cx W x j := fun x => (Finset.sum_Ico_eq_sum_range _ _ _).symm
  have hall := good_foldl (fun p r => addRowSums M cx W p c0 c1 none r)
    (fun p x => if x ∈ p then ∑ j ∈ Finset.range (c1 - c0), w1 cx W x (c0 + j) else 0)
    (fun p x => x ∈ p → ∀ j < c1 - c0, LapRnd118F.FinE cx W none x (c0 + j))
    (rows.toChunks step) (fun p hp => addRow_good M cx W p c0 c1 (hpart p hp) hc)
    (fun p _ x => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
      · exact le_refl _)
  intro r x hf h0
  obtain ⟨a, b, -⟩ := hall r x hf h0
  refine ⟨a, le_trans (add_le_add (le_refl (r x).val) ?_) b, trivial⟩
  dsimp only
  by_cases hx : x ∈ rows
  · rw [if_pos hx]
    simp only [e]
    exact le_sum_chunks _ _ _ (Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _) (by rwa [hfl])
  · rw [if_neg hx]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
    · exact le_refl _

lemma cols_part (M : ArithModel) (cx : Bool) (W : Words) (step : ℕ) (hstep : 0 < step)
    (rows : List ℕ) (c0 c1 : ℕ) (hlen : rows.length ≤ 2 ^ 24) (hc : c1 - c0 < 2 ^ 24) :
    Good (fun r => (rows.toChunks step).foldl (fun r part => addColSums M cx W part c0 c1 none r) r)
      (fun x => if c0 ≤ x ∧ x < c1 then (rows.map fun i => w1 cx W i x).sum else 0)
      (fun _ => True) := by
  have hfl := toChunks_flatten rows step hstep
  have hpart : ∀ p ∈ rows.toChunks step, p.length ≤ 2 ^ 24 := by
    intro p hp
    have h : p.Sublist (rows.toChunks step).flatten := List.sublist_flatten_of_mem hp
    rw [hfl] at h
    exact le_trans h.length_le hlen
  have hall := good_foldl (fun p r => addColSums M cx W p c0 c1 none r)
    (fun p x => if c0 ≤ x ∧ x < c1 then (p.map fun i => w1 cx W i x).sum else 0)
    (fun _ _ => True)
    (rows.toChunks step) (fun p hp => addCol_good M cx W p c0 c1 (hpart p hp) hc)
    (fun p _ x => by
      split_ifs
      · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
      · exact le_refl _)
  intro r x hf h0
  obtain ⟨a, b, -⟩ := hall r x hf h0
  refine ⟨a, le_trans (add_le_add (le_refl (r x).val) ?_) b, trivial⟩
  dsimp only
  by_cases hx : c0 ≤ x ∧ x < c1
  · simp only [if_pos hx]
    rw [← sum_flatten_map, hfl]
  · simp only [if_neg hx]
    simp

noncomputable def rowOp (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ)
    (rows : List ℕ) (r : ℕ → Float64Val) : ℕ → Float64Val :=
  (blocksOf block (hi - lo) lo hi).foldl (fun r b =>
    (rows.toChunks step).foldl (fun r part => addRowSums M cx W part b.1 b.2 none r) r) r

noncomputable def colOp (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ)
    (rows : List ℕ) (r : ℕ → Float64Val) : ℕ → Float64Val :=
  (blocksOf block (hi - lo) lo hi).foldl (fun r b =>
    (rows.toChunks step).foldl (fun r part => addColSums M cx W part b.1 b.2 none r) r) r

lemma sumsRows_eq (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ) (rows : List ℕ)
    (rs : (ℕ → Float64Val) × (ℕ → Float64Val)) :
    sumsRows M cx W block step lo hi rows rs =
      (rowOp M cx W block step lo hi rows rs.1, colOp M cx W block step lo hi rows rs.2) := by
  have e : ∀ (b0 b1 : ℕ) (rs : (ℕ → Float64Val) × (ℕ → Float64Val)),
      addPanel M cx W step rows b0 b1 rs =
        ((rows.toChunks step).foldl (fun r part => addRowSums M cx W part b0 b1 none r) rs.1,
         (rows.toChunks step).foldl (fun r part => addColSums M cx W part b0 b1 none r) rs.2) := by
    intro b0 b1 rs
    unfold addPanel
    generalize rows.toChunks step = l
    induction l generalizing rs with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
      exact ih _
  have gen : ∀ (l : List (ℕ × ℕ)) (rs : (ℕ → Float64Val) × (ℕ → Float64Val)),
      l.foldl (fun rs b => addPanel M cx W step rows b.1 b.2 rs) rs =
        (l.foldl (fun r b => (rows.toChunks step).foldl
            (fun r part => addRowSums M cx W part b.1 b.2 none r) r) rs.1,
         l.foldl (fun r b => (rows.toChunks step).foldl
            (fun r part => addColSums M cx W part b.1 b.2 none r) r) rs.2) := by
    intro l
    induction l with
    | nil => intro rs; rfl
    | cons a l ih =>
      intro rs
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ih, e a.1 a.2 rs]
  exact gen _ rs

lemma rowOp_good (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ) (rows : List ℕ)
    (hb : 0 < block) (hstep : 0 < step) (hlen : rows.length ≤ 2 ^ 24) (hlo : lo ≤ hi)
    (hhi : hi - lo < 2 ^ 24) :
    Good (rowOp M cx W block step lo hi rows)
      (fun x => if x ∈ rows then ∑ j ∈ Finset.Ico lo hi, w1 cx W x j else 0) (fun _ => True) := by
  have hch := chain_blocksOf block hb (hi - lo) lo hi hlo
  have hm := chain_mem hch
  have h := good_foldl (fun (b : ℕ × ℕ) r =>
      (rows.toChunks step).foldl (fun r part => addRowSums M cx W part b.1 b.2 none r) r)
    (fun b x => if x ∈ rows then ∑ j ∈ Finset.Ico b.1 b.2, w1 cx W x j else 0) (fun _ _ => True)
    (blocksOf block (hi - lo) lo hi)
    (fun b h => by
      have := hm b h
      exact rows_part M cx W step hstep rows b.1 b.2 hlen (by omega))
    (fun b _ x => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
      · exact le_refl _)
  intro r x hf h0
  obtain ⟨a, b, -⟩ := h r x hf h0
  refine ⟨a, le_trans (le_of_eq ?_) b, trivial⟩
  dsimp only
  by_cases hx : x ∈ rows
  · simp only [if_pos hx]
    rw [chain_split (fun j => w1 cx W x j) _ _ _ hch]
  · simp only [if_neg hx]
    simp

lemma colOp_good (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ) (rows : List ℕ)
    (hb : 0 < block) (hstep : 0 < step) (hlen : rows.length ≤ 2 ^ 24) (hlo : lo ≤ hi)
    (hhi : hi - lo < 2 ^ 24) :
    Good (colOp M cx W block step lo hi rows)
      (fun x => if lo ≤ x ∧ x < hi then (rows.map fun i => w1 cx W i x).sum else 0)
      (fun _ => True) := by
  have hch := chain_blocksOf block hb (hi - lo) lo hi hlo
  have hm := chain_mem hch
  have h := good_foldl (fun (b : ℕ × ℕ) r =>
      (rows.toChunks step).foldl (fun r part => addColSums M cx W part b.1 b.2 none r) r)
    (fun b x => if b.1 ≤ x ∧ x < b.2 then (rows.map fun i => w1 cx W i x).sum else 0)
    (fun _ _ => True) (blocksOf block (hi - lo) lo hi)
    (fun b h => by
      have := hm b h
      exact cols_part M cx W step hstep rows b.1 b.2 hlen (by omega))
    (fun b _ x => by
      split_ifs
      · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
      · exact le_refl _)
  intro r x hf h0
  obtain ⟨a, b, -⟩ := h r x hf h0
  refine ⟨a, le_trans (le_of_eq ?_) b, trivial⟩
  dsimp only
  rw [chain_ind x _ _ _ _ hch]

lemma first_good (M : ArithModel) (cx : Bool) (W : Words) (block step lo hi : ℕ)
    (hb : 0 < block) (hstep : 0 < step) (hlo : lo ≤ hi) (hhi : hi < 2 ^ 24) :
    Good (sumsFirst M cx W block step lo hi)
      (fun x => if lo ≤ x ∧ x < hi then ∑ j ∈ Finset.Ico lo hi, w1 cx W (max x j) (min x j) else 0)
      (fun _ => True) := by
  have hch := chain_blocksOf block hb (hi - lo) lo hi hlo
  have hm := chain_mem hch
  set l := blocksOf block (hi - lo) lo hi with hl
  have hlen : ∀ b : ℕ × ℕ, (rowRange b.2 hi).length ≤ 2 ^ 24 := by
    intro b; rw [rowRange_length]; omega
  have hg : ∀ b ∈ l, Good (fun r => addPanelSame M cx W step (rowRange b.2 hi) b.1 b.2
        (addSquare M cx W b.1 b.2 r))
      (fun x => squareG cx W b.1 b.2 x + panelG cx W (rowRange b.2 hi) b.1 b.2 x)
      (fun x => squareQ cx W b.1 b.2 x ∧ panelQ cx W (rowRange b.2 hi) b.1 b.2 x) := by
    intro b hbl
    have h := hm b hbl
    exact good_comp (square_good M cx W b.1 b.2 (by omega))
      (panel_good M cx W step hstep (rowRange b.2 hi) b.1 b.2 (hlen b) (by omega))
      (fun x => squareG_nonneg _ _ _ _ _)
  have h := good_foldl _ _ _ l hg (fun b _ x =>
    add_nonneg (squareG_nonneg _ _ _ _ _) (panelG_nonneg _ _ _ _ _ _))
  intro r x hf h0
  have eop : sumsFirst M cx W block step lo hi r = l.foldl (fun r b =>
      addPanelSame M cx W step (rowRange b.2 hi) b.1 b.2 (addSquare M cx W b.1 b.2 r)) r := rfl
  rw [eop] at hf ⊢
  obtain ⟨a, b, -⟩ := h r x hf h0
  refine ⟨a, le_trans (add_le_add (le_refl (r x).val) ?_) b, trivial⟩
  dsimp only
  by_cases hx : lo ≤ x ∧ x < hi
  swap
  · rw [if_neg hx]
    exact List.sum_nonneg fun y hy => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
      exact add_nonneg (squareG_nonneg _ _ _ _ _) (panelG_nonneg _ _ _ _ _ _)
  rw [if_pos hx]
  refine le_of_eq ?_
  set f : ℕ → ℝ := fun j => w1 cx W (max x j) (min x j) with hf'
  have e : (l.map fun b => squareG cx W b.1 b.2 x + panelG cx W (rowRange b.2 hi) b.1 b.2 x) =
      l.map fun b => if x < b.1 then (0 : ℝ) else if x < b.2 then ∑ j ∈ Finset.Ico b.1 hi, f j
        else ∑ j ∈ Finset.Ico b.1 b.2, f j := by
    refine List.map_congr_left fun b hbl => ?_
    have h := hm b hbl
    have k := block_gain cx W hi hi x b h.2.1 h.2.2 le_rfl hx.2
    have z : panelG cx W (rowRange hi hi) b.1 b.2 x = 0 := by
      have : rowRange hi hi = [] := by simp [rowRange]
      rw [this]; unfold panelG; simp
    rw [z, add_zero] at k
    exact k
  rw [e, LapRnd118G.chain_sum f hi hi x le_rfl l lo hch, if_neg (by omega), if_pos hx.2]

lemma pass_lg (M : ArithModel) (rows : List ℕ) (Js : List ℕ)
    (rowJ colJ : ℕ → (ℕ → Float64Val) → (ℕ → Float64Val)) (G1 G2 : ℕ → ℕ → ℝ)
    (h1 : ∀ J ∈ Js, Good (rowJ J) (G1 J) (fun _ => True))
    (h2 : ∀ J ∈ Js, Good (colJ J) (G2 J) (fun _ => True))
    (n1 : ∀ J ∈ Js, ∀ x, 0 ≤ G1 J x) (n2 : ∀ J ∈ Js, ∀ x, 0 ≤ G2 J x)
    (z1 : ∀ J ∈ Js, ∀ x ∉ rows, G1 J x = 0) :
    LGood (fun x => if x ∈ rows then 1 else 0)
      (fun r => addAtRows M rows (Js.foldl (fun r J => colJ J r) r)
        (Js.foldl (fun r J => rowJ J r) zeroVec))
      (fun x => (Js.map fun J => G1 J x).sum + (Js.map fun J => G2 J x).sum) (fun _ => True) := by
  intro r x hfin h0
  have hR := good_foldl rowJ G1 (fun _ _ => True) Js h1 n1
  have hC := good_foldl colJ G2 (fun _ _ => True) Js h2 n2
  have s1 : 0 ≤ (Js.map fun J => G1 J x).sum := List.sum_nonneg fun y hy => by
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hy; exact n1 J hJ x
  have s2 : 0 ≤ (Js.map fun J => G2 J x).sum := List.sum_nonneg fun y hy => by
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hy; exact n2 J hJ x
  unfold addAtRows at hfin ⊢
  by_cases hx : x ∈ rows
  · simp only [if_pos hx] at hfin ⊢
    obtain ⟨f2, f1⟩ := isFin_add_rn_args hfin
    have z : (zeroVec x).val = 0 := rfl
    obtain ⟨-, b1, -⟩ := hR zeroVec x f1 (fun _ => le_of_eq z.symm)
    obtain ⟨a2, b2, -⟩ := hC r x f2 h0
    rw [z, zero_add] at b1
    have hr := h0 a2
    have p1 : 0 ≤ (Js.foldl (fun r J => rowJ J r) zeroVec x).val := le_trans s1 b1
    have p2 : 0 ≤ (Js.foldl (fun r J => colJ J r) r x).val := le_trans (add_nonneg hr s2) b2
    obtain ⟨-, -, -, -, k⟩ := add_lo M (nonNegOrInf_of_fin_nonneg f2 p2)
      (nonNegOrInf_of_fin_nonneg f1 p1) hfin
    refine ⟨a2, le_trans ?_ k, trivial⟩
    rw [pow_one]
    refine mul_le_mul_of_nonneg_left ?_ one_sub_nn
    linarith
  · simp only [if_neg hx] at hfin ⊢
    obtain ⟨a2, b2, -⟩ := hC r x hfin h0
    have e : (Js.map fun J => G1 J x).sum = 0 := by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨J, hJ, rfl⟩ := List.mem_map.mp hy
      exact z1 J hJ x hx
    refine ⟨a2, ?_, trivial⟩
    rw [pow_zero, one_mul, e, zero_add]
    exact b2

lemma ind_sum_le (parts : List (List ℕ)) (x : ℕ) (h : parts.flatten.Nodup) :
    (parts.map fun p => if x ∈ p then 1 else 0).sum ≤ 1 := by
  induction parts with
  | nil => simp
  | cons p l ih =>
    rw [List.flatten_cons, List.nodup_append] at h
    obtain ⟨-, h2, h3⟩ := h
    rw [List.map_cons, List.sum_cons]
    by_cases hx : x ∈ p
    · have : (l.map fun p => if x ∈ p then 1 else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        rw [if_neg]
        intro hxq
        exact h3 x hx x (List.mem_flatten.mpr ⟨q, hq, hxq⟩) rfl
      rw [if_pos hx, this]
    · rw [if_neg hx, zero_add]
      exact ih h2

end NSOrbit.LapRnd123Sums
