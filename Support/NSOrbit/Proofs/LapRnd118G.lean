import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd117Main
import NSOrbit.Proofs.LapRnd118F

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA
open NSOrbit.LapRnd118F

namespace NSOrbit.LapRnd118G

def Chain : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | a, b, [] => a = b
  | a, b, p :: l => p.1 = a ∧ a ≤ p.2 ∧ Chain p.2 b l

lemma chain_le : ∀ {l : List (ℕ × ℕ)} {a b : ℕ}, Chain a b l → a ≤ b
  | [], _, _, h => le_of_eq h
  | _ :: _, _, _, h => le_trans h.2.1 (chain_le h.2.2)

lemma chain_append : ∀ {l1 l2 : List (ℕ × ℕ)} {a m b : ℕ},
    Chain a m l1 → Chain m b l2 → Chain a b (l1 ++ l2)
  | [], _, _, _, _, h1, h2 => by
    have h : _ = _ := h1
    subst h; exact h2
  | _ :: _, _, _, _, _, h1, h2 => ⟨h1.1, h1.2.1, chain_append h1.2.2 h2⟩

lemma chain_mem : ∀ {l : List (ℕ × ℕ)} {a b : ℕ}, Chain a b l →
    ∀ p ∈ l, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b
  | [], _, _, _, p, hp => by simp at hp
  | q :: l, a, b, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨le_of_eq h.1.symm, h.1 ▸ h.2.1, chain_le h.2.2⟩
    · have h' := chain_mem h.2.2 p hp
      exact ⟨le_trans h.2.1 h'.1, h'.2⟩

lemma chain_blocksOf (block : ℕ) (hb : 0 < block) :
    ∀ (fuel c0 c1 : ℕ), c0 ≤ c1 → Chain c0 c1 (blocksOf block fuel c0 c1)
  | 0, c0, c1, h => ⟨rfl, h, rfl⟩
  | fuel + 1, c0, c1, h => by
    unfold blocksOf
    split_ifs with hle
    · exact ⟨rfl, h, rfl⟩
    · have hm := NSOrbit.Rnd117Main.middleOf_bounds block c0 c1 hb (Nat.lt_of_not_ge hle)
      exact chain_append (chain_blocksOf block hb fuel _ _ hm.1.le)
        (chain_blocksOf block hb fuel _ _ hm.2.le)

lemma chain_cutRange (a b w : ℕ) (hw : 0 < w) (hab : a ≤ b) : Chain a b (cutRange a b w) := by
  set f : ℕ → ℕ × ℕ := fun t => (a + t * w, min b (a + t * w + w)) with hf
  have key : ∀ m, (∀ t < m, a + t * w ≤ b) → Chain a (min b (a + m * w)) ((List.range m).map f) := by
    intro m
    induction m with
    | zero =>
      intro _
      show a = min b (a + 0 * w)
      rw [Nat.zero_mul, Nat.add_zero, Nat.min_eq_right hab]
    | succ m ih =>
      intro h
      have h1 := ih (fun t ht => h t (by omega))
      have h2 : a + m * w ≤ b := h m (by omega)
      rw [Nat.min_eq_right h2] at h1
      rw [List.range_succ, List.map_append]
      refine chain_append h1 ⟨rfl, ?_, ?_⟩
      · show a + m * w ≤ min b (a + m * w + w)
        exact le_min h2 (Nat.le_add_right _ _)
      · show min b (a + m * w + w) = min b (a + (m + 1) * w)
        rw [Nat.succ_mul, Nat.add_assoc]
  have hdm := Nat.div_add_mod (b - a + w - 1) w
  have hml := Nat.mod_lt (b - a + w - 1) hw
  have hcom : w * ((b - a + w - 1) / w) = (b - a + w - 1) / w * w := Nat.mul_comm _ _
  have hlt : ∀ t < ceilDiv (b - a) w, a + t * w ≤ b := by
    intro t ht
    have h1 : (t + 1) * w ≤ (b - a + w - 1) / w * w := Nat.mul_le_mul_right w ht
    rw [Nat.succ_mul] at h1
    omega
  have h := key _ hlt
  have hge : b ≤ a + ceilDiv (b - a) w * w := by
    unfold ceilDiv
    omega
  rw [Nat.min_eq_left hge] at h
  exact h

lemma chain_sum (S : ℕ → ℝ) (k n x : ℕ) (hkn : k ≤ n) :
    ∀ (l : List (ℕ × ℕ)) (a : ℕ), Chain a k l →
      (l.map fun b => if x < b.1 then (0 : ℝ) else if x < b.2 then ∑ j ∈ Finset.Ico b.1 n, S j
        else ∑ j ∈ Finset.Ico b.1 b.2, S j).sum =
      if x < a then 0 else if x < k then ∑ j ∈ Finset.Ico a n, S j else ∑ j ∈ Finset.Ico a k, S j := by
  intro l
  induction l with
  | nil =>
    intro a h
    have h' : a = k := h
    subst h'
    by_cases hx : x < a
    · simp [hx]
    · simp [hx]
  | cons p l ih =>
    intro a h
    obtain ⟨hp1, hp2, h3⟩ := h
    have hpk := chain_le h3
    rw [List.map_cons, List.sum_cons, ih _ h3, hp1]
    by_cases h1 : x < a
    · have h2 : x < p.2 := by omega
      rw [if_pos h1, if_pos h1, if_pos h2, add_zero]
    · by_cases h2 : x < p.2
      · have h4 : x < k := by omega
        rw [if_neg h1, if_pos h2, if_pos h2, add_zero, if_neg h1, if_pos h4]
      · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]
        by_cases h4 : x < k
        · rw [if_pos h4, if_pos h4,
            Finset.sum_Ico_consecutive _ hp2 (le_trans hpk hkn)]
        · rw [if_neg h4, if_neg h4, Finset.sum_Ico_consecutive _ hp2 hpk]

lemma sum_rowRange (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ((rowRange a b).map f).sum = ∑ i ∈ Finset.Ico a b, f i := by
  rw [← sum_getD, rowRange_length, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [rowRange_getD ht]

lemma block_gain (cx : Bool) (W : Words) (k n x : ℕ) (b : ℕ × ℕ) (h1 : b.1 ≤ b.2) (h2 : b.2 ≤ k)
    (hkn : k ≤ n) (hx : x < n) :
    squareG cx W b.1 b.2 x + panelG cx W (rowRange b.2 k) b.1 b.2 x +
        panelG cx W (rowRange k n) b.1 b.2 x =
      if x < b.1 then 0 else if x < b.2 then
        ∑ j ∈ Finset.Ico b.1 n, w1 cx W (max x j) (min x j)
      else ∑ j ∈ Finset.Ico b.1 b.2, w1 cx W (max x j) (min x j) := by
  have hsum : ∀ (f : ℕ → ℝ), ∑ j ∈ Finset.range (b.2 - b.1), f (b.1 + j) =
      ∑ j ∈ Finset.Ico b.1 b.2, f j := fun f => (Finset.sum_Ico_eq_sum_range _ _ _).symm
  unfold squareG panelG
  simp only [mem_rowRange, sum_rowRange b.2 k h2, sum_rowRange k n hkn, hsum (fun j => w1 cx W x j)]
  by_cases hx1 : x < b.1
  · have n1 : ¬ (b.1 ≤ x ∧ x < b.2) := by omega
    have n2 : ¬ (b.2 ≤ x ∧ x < k) := by omega
    have n3 : ¬ (k ≤ x ∧ x < n) := by omega
    rw [if_pos hx1]
    simp only [if_neg n1, if_neg n2, if_neg n3, add_zero]
  · rw [if_neg hx1]
    by_cases hx2 : x < b.2
    · have hin : b.1 ≤ x ∧ x < b.2 := ⟨by omega, hx2⟩
      rw [if_pos hx2, if_pos hin, if_neg (by omega), if_pos hin, if_neg (by omega), if_pos hin,
        zero_add, zero_add]
      set S : ℕ → ℝ := fun j => w1 cx W (max x j) (min x j) with hS
      have e1 : ∑ j ∈ Finset.Ico b.1 (x + 1), w1 cx W x j = ∑ j ∈ Finset.Ico b.1 (x + 1), S j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        simp only [hS, max_eq_left (show j ≤ x by omega), min_eq_right (show j ≤ x by omega)]
      have e2 : ∀ c d : ℕ, x ≤ c → ∑ j ∈ Finset.Ico c d, w1 cx W j x = ∑ j ∈ Finset.Ico c d, S j := by
        intro c d hc
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        simp only [hS, max_eq_right (show x ≤ j by omega), min_eq_left (show x ≤ j by omega)]
      rw [e1, e2 (x + 1) b.2 (by omega), e2 b.2 k (by omega), e2 k n (by omega),
        Finset.sum_Ico_consecutive _ (show b.1 ≤ x + 1 by omega) (show x + 1 ≤ b.2 by omega),
        Finset.sum_Ico_consecutive _ h1 h2,
        Finset.sum_Ico_consecutive _ (le_trans h1 h2) hkn]
    · have hout : ¬ (b.1 ≤ x ∧ x < b.2) := fun h => hx2 h.2
      rw [if_neg hx2, if_neg hout, if_neg hout, if_neg hout]
      have e : ∑ j ∈ Finset.Ico b.1 b.2, w1 cx W x j =
          ∑ j ∈ Finset.Ico b.1 b.2, w1 cx W (max x j) (min x j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [max_eq_left (show j ≤ x by omega), min_eq_right (show j ≤ x by omega)]
      by_cases hxk : x < k
      · rw [if_pos (show b.2 ≤ x ∧ x < k by omega), if_neg (show ¬ (k ≤ x ∧ x < n) by omega), e]
        ring
      · rw [if_neg (show ¬ (b.2 ≤ x ∧ x < k) by omega), if_pos (show k ≤ x ∧ x < n by omega), e]
        ring

theorem resid_bound (M : ArithModel) (cx : Bool) (W : Words) (block step k n : ℕ)
    (hblock : 0 < block) (hstep : 0 < step) (hkn : k ≤ n) (hn : n < 2 ^ 24) (x : ℕ) (hx : x < n)
    (hfin : (((blocksOf block k 0 k).foldl
      (fun r b => addPanelSame M cx W step (rowRange k n) b.1 b.2 r)
      (sumsFirst M cx W block step 0 k zeroVec)) x).IsFin) :
    ∑ j ∈ Finset.range n, (if min x j < k then w1 cx W (max x j) (min x j) else 0) ≤
      (((blocksOf block k 0 k).foldl
      (fun r b => addPanelSame M cx W step (rowRange k n) b.1 b.2 r)
      (sumsFirst M cx W block step 0 k zeroVec)) x).val := by
  set l := blocksOf block k 0 k with hl
  have hchain : Chain 0 k l := chain_blocksOf block hblock k 0 k (Nat.zero_le _)
  have hmem := chain_mem hchain
  have hlen1 : ∀ b : ℕ × ℕ, (rowRange b.2 k).length ≤ 2 ^ 24 := by
    intro b; rw [rowRange_length]; omega
  have hlen2 : (rowRange k n).length ≤ 2 ^ 24 := by rw [rowRange_length]; omega

  have hg1 : ∀ b ∈ l, Good (fun r => addPanelSame M cx W step (rowRange b.2 k) b.1 b.2
        (addSquare M cx W b.1 b.2 r))
      (fun x => squareG cx W b.1 b.2 x + panelG cx W (rowRange b.2 k) b.1 b.2 x)
      (fun x => squareQ cx W b.1 b.2 x ∧ panelQ cx W (rowRange b.2 k) b.1 b.2 x) := by
    intro b hb
    have h := hmem b hb
    exact good_comp (square_good M cx W b.1 b.2 (by omega))
      (panel_good M cx W step hstep (rowRange b.2 k) b.1 b.2 (hlen1 b) (by omega))
      (fun x => squareG_nonneg _ _ _ _ _)
  have hg2 : ∀ b ∈ l, Good (addPanelSame M cx W step (rowRange k n) b.1 b.2)
      (panelG cx W (rowRange k n) b.1 b.2) (panelQ cx W (rowRange k n) b.1 b.2) := by
    intro b hb
    have h := hmem b hb
    exact panel_good M cx W step hstep (rowRange k n) b.1 b.2 hlen2 (by omega)
  have hn1 : ∀ b ∈ l, ∀ x, 0 ≤ squareG cx W b.1 b.2 x + panelG cx W (rowRange b.2 k) b.1 b.2 x :=
    fun b _ x => add_nonneg (squareG_nonneg _ _ _ _ _) (panelG_nonneg _ _ _ _ _ _)
  have h1 := good_foldl _ _ _ l hg1 hn1
  have h2 := good_foldl _ _ _ l hg2 (fun b _ x => panelG_nonneg _ _ _ _ _ _)
  have h12 := good_comp h1 h2 (fun x => List.sum_nonneg fun y hy => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact hn1 b hb x)
  have heq : (l.foldl (fun r b => addPanelSame M cx W step (rowRange k n) b.1 b.2 r)
        (sumsFirst M cx W block step 0 k zeroVec)) =
      l.foldl (fun r b => addPanelSame M cx W step (rowRange k n) b.1 b.2 r)
        (l.foldl (fun r b => addPanelSame M cx W step (rowRange b.2 k) b.1 b.2
          (addSquare M cx W b.1 b.2 r)) zeroVec) := by
    unfold sumsFirst
    rw [Nat.sub_zero, ← hl]
  rw [heq] at hfin ⊢
  have h0 : (zeroVec x).IsFin → 0 ≤ (zeroVec x).val := fun _ => le_refl (0 : ℝ)
  obtain ⟨-, hbound, -⟩ := h12 zeroVec x hfin h0
  have hz : (zeroVec x).val = 0 := rfl
  rw [hz, zero_add] at hbound
  refine le_trans (le_of_eq ?_) hbound
  have hsplit : (l.map fun b => squareG cx W b.1 b.2 x + panelG cx W (rowRange b.2 k) b.1 b.2 x).sum +
      (l.map fun b => panelG cx W (rowRange k n) b.1 b.2 x).sum =
      (l.map fun b => if x < b.1 then (0 : ℝ) else if x < b.2 then
        ∑ j ∈ Finset.Ico b.1 n, w1 cx W (max x j) (min x j)
        else ∑ j ∈ Finset.Ico b.1 b.2, w1 cx W (max x j) (min x j)).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
    have h := hmem b hb
    exact block_gain cx W k n x b h.2.1 h.2.2 hkn hx
  dsimp only
  rw [hsplit, chain_sum (fun j => w1 cx W (max x j) (min x j)) k n x hkn l 0 hchain,
    if_neg (Nat.not_lt_zero x)]
  rw [← Finset.sum_filter]
  by_cases hxk : x < k
  · rw [if_pos hxk, ← Finset.range_eq_Ico]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    exact Finset.filter_true_of_mem fun j _ => lt_of_le_of_lt (min_le_left _ _) hxk
  · rw [if_neg hxk, ← Finset.range_eq_Ico]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, min_lt_iff]
    omega

lemma sym_split (f : ℕ → ℕ → ℝ) (x n : ℕ) (hx : x < n) :
    ∑ j ∈ Finset.range n, f (max x j) (min x j) =
      ∑ j ∈ Finset.range (x + 1), f x j + ∑ j ∈ Finset.Ico (x + 1) n, f j x := by
  rw [← Finset.sum_range_add_sum_Ico _ (show x + 1 ≤ n by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [max_eq_left (show j ≤ x by omega), min_eq_right (show j ≤ x by omega)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [max_eq_right (show x ≤ j by omega), min_eq_left (show x ≤ j by omega)]

lemma same_block (M : ArithModel) (cx : Bool) (hi : Words) (lo : Option Words) (m : ℕ)
    (r : ℕ → Float64Val) (hm : m < 2 ^ 24) (i : ℕ) (him : i < m)
    (hfin : (absSumsSame M cx hi lo m none (some 0) r i).IsFin)
    (h0 : (r i).IsFin → 0 ≤ (r i).val) :
    (r i).IsFin ∧ (∀ j ≤ i, FinE cx hi lo i j) ∧
      (r i).val + (∑ j ∈ Finset.range (i + 1), entryWordSum cx hi lo i j) +
          (∑ j ∈ Finset.Ico (i + 1) m, entryWordSum cx hi lo j i) ≤
        (absSumsSame M cx hi lo m none (some 0) r i).val := by
  have hsame : absSumsSame M cx hi lo m none (some 0) r i =
      absSumsSame M cx hi lo m none (some 0) (fun _ => r i) i := rfl
  have hfr : (absSumsRow M cx hi lo m none (some 0) (r i) i).IsFin := col_back M hfin
  have hback := row_back M hfr
  refine ⟨hback.1, fun j hj => ?_, ?_⟩
  · exact hback.2 j (by omega) (not_skip_tri hj (by omega)) (stored_tri hj (by omega))
  · have hg := same_gain M cx hi lo m (fun _ => r i) hm.le (fun _ _ => ⟨hback.1, h0 hback.1⟩) i him
      (hsame ▸ hfin)
    rw [filter_le_range him, filter_lt_range] at hg
    rw [hsame]; exact hg

theorem magnitude_bound (M : ArithModel) (Lb : ArithLibsV5) (I : FrontInput) (hkn : I.k ≤ I.n)
    (hn : I.n < 2 ^ 22) (x : ℕ) (hx : x < I.n) (hfin : (I.magnitude M Lb x).IsFin) :
    (∑ j ∈ Finset.range I.n,
        entryWordSum I.cx (I.V0 M Lb).hi (some (I.V0 M Lb).lo) (max x j) (min x j)) ≤
      (I.magnitude M Lb x).val ∧
    ∀ j ≤ x, FinE I.cx (I.V0 M Lb).hi (some (I.V0 M Lb).lo) x j := by
  set V := I.V0 M Lb with hV
  set sh := I.shifted M Lb with hsh
  set b : ℕ → ℕ → ℝ := fun i j => entryWordSum I.cx V.hi (some V.lo) i j with hb
  have hVsh : ∀ i j c, i < I.k → V.hi i j c = sh.hi i j c ∧ V.lo i j c = sh.lo i j c := by
    intro i j c hi
    have hno : ¬ (j ≤ i ∧ I.k ≤ i ∧ i < I.n) := by omega
    rw [hV, hsh]
    unfold FrontInput.V0 scaleMat
    exact ⟨if_neg hno, if_neg hno⟩
  have hbsh : ∀ i j, i < I.k → entryWordSum I.cx sh.hi (some sh.lo) i j = b i j := by
    intro i j hi
    simp only [hb, entryWordSum, (hVsh i j 0 hi).1, (hVsh i j 0 hi).2, (hVsh i j 1 hi).1,
      (hVsh i j 1 hi).2]
  have hk24 : I.k < 2 ^ 24 := by omega

  have hP : x < I.k → (I.magnitudeP M Lb x).IsFin →
      (∑ j ∈ Finset.range I.k, b (max x j) (min x j)) ≤ (I.magnitudeP M Lb x).val ∧
        ∀ j ≤ x, FinE I.cx V.hi (some V.lo) x j := by
    intro hxk hf
    have hdef : I.magnitudeP M Lb x =
        absSumsSame M I.cx sh.hi (some sh.lo) I.k none (some 0) zeroVec x := by
      unfold FrontInput.magnitudeP
      rw [if_pos hxk, ← hsh]
    rw [hdef] at hf ⊢
    obtain ⟨-, hfe, hle⟩ := same_block M I.cx sh.hi (some sh.lo) I.k zeroVec hk24 x hxk hf
      (fun _ => le_refl (0 : ℝ))
    refine ⟨?_, fun j hj c hc => ?_⟩
    · have hz : (zeroVec x).val = 0 := rfl
      rw [hz, zero_add] at hle
      refine le_trans (le_of_eq ?_) hle
      rw [sym_split b x I.k hxk]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => (hbsh x j hxk).symm
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        exact (hbsh j x hj.2).symm
    · have h := hfe j hj c hc
      refine ⟨(hVsh x j c hxk).1 ▸ h.1, fun l hl => ?_⟩
      cases hl
      rw [(hVsh x j c hxk).2]
      exact h.2 _ rfl
  by_cases hnk : I.n = I.k
  · have hdef : I.magnitude M Lb x = I.magnitudeP M Lb x := by
      unfold FrontInput.magnitude
      simp only [if_pos hnk]
    rw [hdef] at hfin ⊢
    have h := hP (hnk ▸ hx) hfin
    exact ⟨hnk ▸ h.1, h.2⟩
  have hnk' : I.n - I.k < 2 ^ 24 := by omega
  set Wr : Words := fun i j c => V.hi (I.k + i) j c with hWr
  set Lr : Words := fun i j c => V.lo (I.k + i) j c with hLr
  set m1 := I.magnitudeP M Lb with hm1
  set m2 : ℕ → Float64Val := fun y =>
    if y < I.k then absSumsCol M I.cx Wr (some Lr) (I.n - I.k) I.k none none (m1 y) y
    else absSumsRow M I.cx Wr (some Lr) I.k none none (m1 y) (y - I.k) with hm2
  have hdef : I.magnitude M Lb x =
      if x < I.k then m2 x
      else absSumsSame M I.cx (fun i j c => V.hi (I.k + i) (I.k + j) c)
        (some fun i j c => V.lo (I.k + i) (I.k + j) c) (I.n - I.k) none (some 0)
        (fun i => m2 (I.k + i)) (x - I.k) := by
    unfold FrontInput.magnitude
    simp only [if_neg hnk, ← hV, ← hm1]
    rfl
  rw [hdef] at hfin ⊢
  by_cases hxk : x < I.k
  · rw [if_pos hxk] at hfin ⊢
    have hm2x : m2 x = absSumsCol M I.cx Wr (some Lr) (I.n - I.k) I.k none none (m1 x) x := by
      simp only [hm2, if_pos hxk]
    rw [hm2x] at hfin ⊢
    have hm1f : (m1 x).IsFin := col_back M hfin
    have h1 := hP hxk hm1f
    have hm10 : 0 ≤ (m1 x).val :=
      le_trans (Finset.sum_nonneg fun _ _ => ews_nonneg _ _ _ _ _) h1.1
    have hg := col_gain M I.cx Wr (some Lr) (I.n - I.k) I.k (m1 x) x hxk hnk'.le hk24 hfin
      (fun _ => hm10)
    refine ⟨?_, h1.2⟩
    have e : ∑ i ∈ Finset.range (I.n - I.k), entryWordSum I.cx Wr (some Lr) i x =
        ∑ j ∈ Finset.Ico I.k I.n, b (max x j) (min x j) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [max_eq_right (show x ≤ I.k + t by omega), min_eq_left (show x ≤ I.k + t by omega)]
      rfl
    rw [← Finset.sum_range_add_sum_Ico _ hkn, ← e]
    exact le_trans (add_le_add h1.1 (le_refl _)) hg.2
  · rw [if_neg hxk] at hfin ⊢
    have hxk' : I.k ≤ x := Nat.le_of_not_lt hxk
    have ht : x - I.k < I.n - I.k := by omega
    have hkx : I.k + (x - I.k) = x := by omega
    have hfr : (absSumsRow M I.cx (fun i j c => V.hi (I.k + i) (I.k + j) c)
        (some fun i j c => V.lo (I.k + i) (I.k + j) c) (I.n - I.k) none (some 0)
        (m2 (I.k + (x - I.k))) (x - I.k)).IsFin := col_back M hfin
    have hm2f : (m2 x).IsFin := hkx ▸ (row_back M hfr).1
    have hm1z : m1 x = float64Zero := by
      rw [hm1]; unfold FrontInput.magnitudeP; rw [if_neg hxk]
    have hm2x : m2 x =
        absSumsRow M I.cx Wr (some Lr) I.k none none float64Zero (x - I.k) := by
      simp only [hm2, if_neg hxk, hm1z]
    have hback := row_back M (hm2x ▸ hm2f)
    have hg := row_gain M I.cx Wr (some Lr) I.k float64Zero (x - I.k) (by omega) hk24
      (hm2x ▸ hm2f) (fun _ => le_refl (0 : ℝ))
    rw [← hm2x] at hg
    have hz : (float64Zero : Float64Val).val = 0 := rfl
    have e1 : ∑ j ∈ Finset.range I.k, entryWordSum I.cx Wr (some Lr) (x - I.k) j =
        ∑ j ∈ Finset.range I.k, b x j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb, entryWordSum, hWr, hLr, hkx]
    rw [hz, zero_add, e1] at hg
    have hm20 : 0 ≤ (m2 x).val :=
      le_trans (Finset.sum_nonneg fun _ _ => ews_nonneg _ _ _ _ _) hg.2
    obtain ⟨-, hfe, hle⟩ := same_block M I.cx (fun i j c => V.hi (I.k + i) (I.k + j) c)
      (some fun i j c => V.lo (I.k + i) (I.k + j) c) (I.n - I.k) (fun i => m2 (I.k + i)) hnk'
      (x - I.k) ht hfin (fun _ => by rw [hkx]; exact hm20)
    simp only [hkx] at hle
    refine ⟨?_, fun j hj => ?_⟩
    · have e2 : ∑ j ∈ Finset.range (x - I.k + 1),
          entryWordSum I.cx (fun i j c => V.hi (I.k + i) (I.k + j) c)
            (some fun i j c => V.lo (I.k + i) (I.k + j) c) (x - I.k) j =
          ∑ j ∈ Finset.Ico I.k (x + 1), b x j := by
        rw [Finset.sum_Ico_eq_sum_range, show x + 1 - I.k = x - I.k + 1 by omega]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hb, entryWordSum, hkx]
      have e3 : ∑ j ∈ Finset.Ico (x - I.k + 1) (I.n - I.k),
          entryWordSum I.cx (fun i j c => V.hi (I.k + i) (I.k + j) c)
            (some fun i j c => V.lo (I.k + i) (I.k + j) c) j (x - I.k) =
          ∑ j ∈ Finset.Ico (x + 1) I.n, b j x := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show I.n - I.k - (x - I.k + 1) = I.n - (x + 1) by omega]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h : I.k + (x - I.k + 1 + j) = x + 1 + j := by omega
        simp only [hb, entryWordSum, hkx, h]
      rw [e2, e3] at hle
      rw [sym_split b x I.n hx,
        ← Finset.sum_range_add_sum_Ico (fun j => b x j) (show I.k ≤ x + 1 by omega)]
      refine le_trans ?_ hle
      exact add_le_add (add_le_add hg.2 (le_refl _)) (le_refl _)
    · by_cases hjk : j < I.k
      · have h := hback.2 j hjk (not_skip_none _ _) (stored_none hjk)
        intro c hc
        have h' := h c hc
        simp only [hWr, hLr, hkx] at h'
        refine ⟨h'.1, fun l hl => ?_⟩
        cases hl
        have h2 := h'.2 _ rfl
        simpa only [hkx] using h2
      · have hj' : j - I.k ≤ x - I.k := by omega
        have h := hfe (j - I.k) hj'
        have hkj : I.k + (j - I.k) = j := by omega
        intro c hc
        have h' := h c hc
        simp only [hkx, hkj] at h'
        refine ⟨h'.1, fun l hl => ?_⟩
        cases hl
        have h2 := h'.2 _ rfl
        simpa only [hkx, hkj] using h2

end NSOrbit.LapRnd118G
