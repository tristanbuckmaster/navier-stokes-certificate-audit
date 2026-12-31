import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.LapRnd121Rows

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA
open NSOrbit.LapRnd121Rows

namespace NSOrbit.LapRnd121Sums

def Chain : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], lo, hi => lo = hi
  | b :: l, lo, hi => b.1 = lo ∧ lo ≤ b.2 ∧ Chain l b.2 hi

lemma chain_le : ∀ {l lo hi}, Chain l lo hi → lo ≤ hi
  | [], _, _, h => le_of_eq h
  | _ :: _, _, _, h => le_trans h.2.1 (chain_le h.2.2)

lemma chain_append : ∀ {l1 l2 a b c}, Chain l1 a b → Chain l2 b c → Chain (l1 ++ l2) a c
  | [], _, _, _, _, h1, h2 => by
    simp only [Chain] at h1; subst h1; exact h2
  | _ :: _, _, _, _, _, h1, h2 => ⟨h1.1, h1.2.1, chain_append h1.2.2 h2⟩

lemma chain_mem : ∀ {l lo hi}, Chain l lo hi → ∀ b ∈ l, lo ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ hi
  | [], _, _, _, b, hb => by simp at hb
  | a :: l, lo, hi, h, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨le_of_eq h.1.symm, h.1 ▸ h.2.1, chain_le h.2.2⟩
    · have := chain_mem h.2.2 b hb
      exact ⟨le_trans h.2.1 this.1, this.2⟩

lemma chain_cover : ∀ {l lo hi}, Chain l lo hi → ∀ x, lo ≤ x → x < hi →
    ∃ b ∈ l, b.1 ≤ x ∧ x < b.2
  | [], lo, hi, h, x, h1, h2 => by
    simp only [Chain] at h; omega
  | a :: l, lo, hi, h, x, h1, h2 => by
    by_cases hx : x < a.2
    · exact ⟨a, by simp, h.1 ▸ h1, hx⟩
    · obtain ⟨b, hb, h3⟩ := chain_cover h.2.2 x (not_lt.mp hx) h2
      exact ⟨b, List.mem_cons_of_mem _ hb, h3⟩

lemma chain_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ {l lo hi}, Chain l lo hi →
    (l.map fun b => ∑ j ∈ Finset.Ico b.1 b.2, f j).sum = ∑ j ∈ Finset.Ico lo hi, f j
  | [], lo, hi, h => by
    simp only [Chain] at h; subst h; simp
  | a :: l, lo, hi, h => by
    rw [List.map_cons, List.sum_cons, chain_sum f h.2.2, h.1]
    exact Finset.sum_Ico_consecutive f h.2.1 (chain_le h.2.2)

lemma mid_spec {block c0 c1 : ℕ} (hb : 0 < block) (h : block < c1 - c0) :
    c0 < middleOf block c0 c1 ∧ middleOf block c0 c1 < c1 := by
  unfold middleOf ceilDiv
  set d := c1 - c0 with hd
  set m := (d + block - 1) / block with hm
  have hm2 : 2 ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le hb]; omega
  have h1 : m * block ≤ d + block - 1 := Nat.div_mul_le_self _ _
  have h2 : (m + 1) / 2 ≤ m - 1 := by omega
  have h3 : (m + 1) / 2 * block ≤ (m - 1) * block := Nat.mul_le_mul_right _ h2
  have h4 : (m - 1) * block = m * block - block := by
    rw [Nat.sub_mul, one_mul]
  have h5 : 1 * block ≤ (m + 1) / 2 * block := Nat.mul_le_mul_right _ (by omega)
  have h6 : 2 * block ≤ m * block := Nat.mul_le_mul_right _ hm2
  omega

lemma blocksOf_chain (block : ℕ) (hb : 0 < block) : ∀ fuel c0 c1 : ℕ, c0 ≤ c1 →
    Chain (blocksOf block fuel c0 c1) c0 c1
  | 0, c0, c1, h => ⟨rfl, h, rfl⟩
  | fuel + 1, c0, c1, h => by
    unfold blocksOf
    split_ifs with hs
    · exact ⟨rfl, h, rfl⟩
    · have hm := mid_spec (c0 := c0) (c1 := c1) hb (by omega)
      exact chain_append (blocksOf_chain block hb fuel _ _ hm.1.le)
        (blocksOf_chain block hb fuel _ _ hm.2.le)

lemma pieces_spec (block : ℕ) (hb : 0 < block) : ∀ fuel c0 c1 c : ℕ, c0 ≤ c → c < c1 →
    c1 - c0 ≤ fuel → ∃ pre b, piecesOf cutFC block fuel c0 c1 c = pre ++ [b] ∧
      Chain (pre ++ [b]) c0 b.2 ∧ b.1 ≤ c ∧ c < b.2 ∧ b.2 ≤ c1 ∧
      b ∈ blocksOf block fuel c0 c1
  | 0, c0, c1, c, h1, h2, h3 => by omega
  | fuel + 1, c0, c1, c, h1, h2, h3 => by
    unfold piecesOf blocksOf
    by_cases hs : c1 - c0 ≤ block
    · rw [if_pos hs, if_pos hs]
      exact ⟨[], (c0, c1), rfl, ⟨rfl, le_trans h1 h2.le, rfl⟩, h1, h2, le_refl _, by simp⟩
    · rw [if_neg hs, if_neg hs]
      have hm := mid_spec (c0 := c0) (c1 := c1) hb (by omega)
      set mid := middleOf block c0 c1 with hmid
      dsimp only
      by_cases hc : c < mid
      · rw [if_pos hc]
        obtain ⟨pre, b, e, ch, a1, a2, a3, a4⟩ :=
          pieces_spec block hb fuel c0 mid c h1 hc (by omega)
        exact ⟨pre, b, e, ch, a1, a2, le_trans a3 hm.2.le, List.mem_append_left _ a4⟩
      · rw [if_neg hc]
        obtain ⟨pre, b, e, ch, a1, a2, a3, a4⟩ :=
          pieces_spec block hb fuel mid c1 c (not_lt.mp hc) h2 (by omega)
        refine ⟨(c0, mid) :: pre, b, ?_, ⟨rfl, hm.1.le, ch⟩, a1, a2, a3,
          List.mem_append_right _ a4⟩
        rw [e]; rfl

lemma cutRange_chain (a b w : ℕ) (hw : 0 < w) (hab : a ≤ b) : Chain (cutRange a b w) a b := by
  have hN : ∀ T ≤ ceilDiv (b - a) w, Chain ((List.range T).map fun t =>
      (a + t * w, min b (a + t * w + w))) a (min b (a + T * w)) := by
    intro T
    induction T with
    | zero => intro _; simp [Chain, hab]
    | succ T ih =>
      intro hT
      rw [List.range_succ, List.map_append]
      refine chain_append (ih (by omega)) ?_
      have hlt : a + T * w < b := by
        unfold ceilDiv at hT
        rw [Nat.le_div_iff_mul_le hw, Nat.add_mul, one_mul] at hT
        omega
      have e : a + (T + 1) * w = a + T * w + w := by ring
      rw [e]
      exact ⟨by simp [min_eq_right hlt.le], by simp [min_eq_right hlt.le]; omega, rfl⟩
  have h := hN _ le_rfl
  have e : min b (a + ceilDiv (b - a) w * w) = b := by
    apply min_eq_left
    have h1 : b - a ≤ ceilDiv (b - a) w * w := by
      unfold ceilDiv
      have h2 := Nat.div_add_mod (b - a + w - 1) w
      have h3 := Nat.mod_lt (b - a + w - 1) hw
      rw [Nat.mul_comm] at h2
      omega
    omega
  rw [e] at h
  exact h

lemma cutRange_len (a b w : ℕ) : ∀ ac ∈ cutRange a b w, ac.2 - ac.1 ≤ w ∧ ac.2 ≤ b := by
  intro ac h
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp h
  simp only
  omega

lemma sum_rowRange (a b : ℕ) (f : ℕ → ℝ) :
    ((rowRange a b).map f).sum = ∑ i ∈ Finset.Ico a b, f i := by
  rw [← sum_getD, rowRange_length, Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun t ht => by rw [rowRange_getD (Finset.mem_range.mp ht)]

section
variable (cx : Bool) (W : Words) (k : ℕ)

noncomputable def g1 (b : ℕ × ℕ) (x : ℕ) : ℝ :=
  squareG cx W b.1 b.2 x + panelG cx W (rowRange b.2 k) b.1 b.2 x

lemma g1_nonneg (b : ℕ × ℕ) (x : ℕ) : 0 ≤ g1 cx W k b x :=
  add_nonneg (squareG_nonneg _ _ _ _ _) (panelG_nonneg _ _ _ _ _ _)

lemma first_pass_sum (x : ℕ) (hx : x < k) : ∀ (l : List (ℕ × ℕ)) (lo : ℕ), Chain l lo k →
    lo ≤ x →
    (∑ j ∈ Finset.Ico lo (x + 1), w1 cx W x j) + (∑ j ∈ Finset.Ico (x + 1) k, w1 cx W j x) ≤
      (l.map fun b => g1 cx W k b x).sum
  | [], lo, h, hl => by simp only [Chain] at h; omega
  | b :: l, lo, h, hl => by
    obtain ⟨e, hle, ht⟩ := h
    subst e
    have hrest : 0 ≤ (l.map fun b => g1 cx W k b x).sum :=
      list_sum_nonneg' _ _ fun _ => g1_nonneg _ _ _ _ _
    have hb2 : b.2 ≤ k := chain_le ht
    rw [List.map_cons, List.sum_cons]
    unfold g1 squareG panelG
    by_cases hxb : x < b.2
    · have h1 : b.1 ≤ x ∧ x < b.2 := ⟨hl, hxb⟩
      have h2 : x ∉ rowRange b.2 k := fun h => by
        have := (mem_rowRange.mp h).1; omega
      rw [if_pos h1, if_neg h2, if_pos h1, sum_rowRange, zero_add]
      have h3 := Finset.sum_Ico_consecutive (fun j => w1 cx W j x) (show x + 1 ≤ b.2 by omega) hb2
      unfold g1 squareG panelG at hrest
      linarith only [h3, hrest]
    · have h1 : ¬ (b.1 ≤ x ∧ x < b.2) := fun h => hxb h.2
      have h2 : x ∈ rowRange b.2 k := mem_rowRange.mpr ⟨not_lt.mp hxb, hx⟩
      rw [if_neg h1, if_pos h2, if_neg h1, zero_add, add_zero]
      have ih := first_pass_sum x hx l b.2 ht (not_lt.mp hxb)
      have h3 := Finset.sum_Ico_consecutive (fun j => w1 cx W x j) hle
        (show b.2 ≤ x + 1 by omega)
      have h4 : ∑ j ∈ Finset.range (b.2 - b.1), w1 cx W x (b.1 + j) =
          ∑ j ∈ Finset.Ico b.1 b.2, w1 cx W x j := (Finset.sum_Ico_eq_sum_range _ _ _).symm
      unfold g1 squareG panelG at ih
      rw [h4]
      linarith only [ih, h3]

end

noncomputable def o1 (M : ArithModel) (cx : Bool) (W : Words) (k : ℕ) (b : ℕ × ℕ)
    (r : ℕ → Float64Val) : ℕ → Float64Val :=
  addPanelSame M cx W 16384 (rowRange b.2 k) b.1 b.2 (addSquare M cx W b.1 b.2 r)

noncomputable def o2 (M : ArithModel) (cx : Bool) (W : Words) (blocks : List (ℕ × ℕ))
    (ac : ℕ × ℕ) (r : ℕ → Float64Val) : ℕ → Float64Val :=
  blocks.foldl (fun r b => addPanelSame M cx W 16384 (rowRange ac.1 ac.2) b.1 b.2 r) r

def q1 (cx : Bool) (W : Words) (k : ℕ) (b : ℕ × ℕ) (x : ℕ) : Prop :=
  squareQ cx W b.1 b.2 x ∧ panelQ cx W (rowRange b.2 k) b.1 b.2 x

lemma o1_good (M : ArithModel) (cx : Bool) (W : Words) (k : ℕ) (hk : k ≤ 2 ^ 16) (b : ℕ × ℕ)
    (h2 : b.2 ≤ 2 ^ 16) (h3 : b.2 - b.1 < 2 ^ 20) :
    Good (o1 M cx W k b) (g1 cx W k b) (q1 cx W k b) := by
  have h := good_comp (square_good M cx W b.1 b.2 h2)
    (panel_good M cx W 16384 (by norm_num) (rowRange b.2 k) b.1 b.2
      (by rw [rowRange_length]; omega) h3)
    (fun x => squareG_nonneg _ _ _ _ _)
  exact h

noncomputable def g2 (cx : Bool) (W : Words) (blocks : List (ℕ × ℕ)) (ac : ℕ × ℕ) (x : ℕ) : ℝ :=
  (blocks.map fun b => panelG cx W (rowRange ac.1 ac.2) b.1 b.2 x).sum

def q2 (cx : Bool) (W : Words) (blocks : List (ℕ × ℕ)) (ac : ℕ × ℕ) (x : ℕ) : Prop :=
  ∀ b ∈ blocks, panelQ cx W (rowRange ac.1 ac.2) b.1 b.2 x

lemma g2_nonneg (cx : Bool) (W : Words) (blocks : List (ℕ × ℕ)) (ac : ℕ × ℕ) (x : ℕ) :
    0 ≤ g2 cx W blocks ac x :=
  list_sum_nonneg' _ _ fun _ => panelG_nonneg _ _ _ _ _ _

noncomputable def o3 (M : ArithModel) (cx : Bool) (W : Words) (ac : ℕ × ℕ) (b : ℕ × ℕ)
    (r : ℕ → Float64Val) : ℕ → Float64Val :=
  addPanelSame M cx W 16384 (rowRange ac.1 ac.2) b.1 b.2 r

noncomputable def g3 (cx : Bool) (W : Words) (ac : ℕ × ℕ) (b : ℕ × ℕ) (x : ℕ) : ℝ :=
  panelG cx W (rowRange ac.1 ac.2) b.1 b.2 x

def q3 (cx : Bool) (W : Words) (ac : ℕ × ℕ) (b : ℕ × ℕ) (x : ℕ) : Prop :=
  panelQ cx W (rowRange ac.1 ac.2) b.1 b.2 x

lemma o3_good (M : ArithModel) (cx : Bool) (W : Words) (ac b : ℕ × ℕ)
    (hrows : (rowRange ac.1 ac.2).length ≤ 2 ^ 16) (h : b.2 - b.1 < 2 ^ 20) :
    Good (o3 M cx W ac b) (g3 cx W ac b) (q3 cx W ac b) :=
  panel_good M cx W 16384 (by norm_num) _ _ _ hrows h

lemma o2_good (M : ArithModel) (cx : Bool) (W : Words) (blocks : List (ℕ × ℕ)) (ac : ℕ × ℕ)
    (hrows : (rowRange ac.1 ac.2).length ≤ 2 ^ 16) (hbm : ∀ b ∈ blocks, b.2 - b.1 < 2 ^ 20) :
    Good (o2 M cx W blocks ac) (g2 cx W blocks ac) (q2 cx W blocks ac) := by
  have h := good_foldl (o3 M cx W ac) (g3 cx W ac) (q3 cx W ac) blocks
    (fun b h' => o3_good M cx W ac b hrows (hbm b h'))
    (fun b _ x => panelG_nonneg _ _ _ _ _ _)
  exact h

noncomputable def gAll (cx : Bool) (W : Words) (k : ℕ) (blocks cuts : List (ℕ × ℕ)) (x : ℕ) : ℝ :=
  (blocks.map fun b => g1 cx W k b x).sum + (cuts.map fun ac => g2 cx W blocks ac x).sum

def qAll (cx : Bool) (W : Words) (k : ℕ) (blocks cuts : List (ℕ × ℕ)) (x : ℕ) : Prop :=
  (∀ b ∈ blocks, q1 cx W k b x) ∧ ∀ ac ∈ cuts, q2 cx W blocks ac x

lemma r_good (M : ArithModel) (cx : Bool) (W : Words) (k : ℕ) (hk : k ≤ 2 ^ 16)
    (blocks cuts : List (ℕ × ℕ)) (hbm : ∀ b ∈ blocks, b.2 ≤ 2 ^ 16 ∧ b.2 - b.1 < 2 ^ 20)
    (hcm : ∀ ac ∈ cuts, (rowRange ac.1 ac.2).length ≤ 2 ^ 16)
    (r : ℕ → Float64Val) (x : ℕ)
    (hfin : (cuts.foldl (fun r ac => o2 M cx W blocks ac r)
        (blocks.foldl (fun r b => o1 M cx W k b r) r) x).IsFin)
    (h0 : (r x).IsFin → 0 ≤ (r x).val) :
    (r x).val + gAll cx W k blocks cuts x ≤
        (cuts.foldl (fun r ac => o2 M cx W blocks ac r)
          (blocks.foldl (fun r b => o1 M cx W k b r) r) x).val ∧
      qAll cx W k blocks cuts x := by
  have hG1 := good_foldl (o1 M cx W k) (g1 cx W k) (q1 cx W k) blocks
    (fun b h => o1_good M cx W k hk b (hbm b h).1 (hbm b h).2)
    (fun b _ x => g1_nonneg _ _ _ _ _)
  have hG2 := good_foldl (o2 M cx W blocks) (g2 cx W blocks) (q2 cx W blocks) cuts
    (fun ac h => o2_good M cx W blocks ac (hcm ac h) (fun b h' => (hbm b h').2))
    (fun ac _ x => g2_nonneg _ _ _ _ _)
  have key : (blocks.foldl (fun r b => o1 M cx W k b r) r x).IsFin →
      0 ≤ (blocks.foldl (fun r b => o1 M cx W k b r) r x).val := by
    intro hf
    obtain ⟨a, b, -⟩ := hG1 r x hf h0
    have : 0 ≤ (blocks.map fun b => g1 cx W k b x).sum :=
      list_sum_nonneg' _ _ fun _ => g1_nonneg _ _ _ _ _
    linarith only [h0 a, b, this]
  obtain ⟨a, b, c⟩ := hG2 (blocks.foldl (fun r b => o1 M cx W k b r) r) x hfin key
  obtain ⟨d, e, f⟩ := hG1 r x a h0
  refine ⟨?_, f, c⟩
  unfold gAll
  linarith only [b, e]

lemma r_lower (cx : Bool) (W : Words) (k n : ℕ) (hkn : k ≤ n) (blocks cuts : List (ℕ × ℕ))
    (hchain : Chain blocks 0 k) (hcut : Chain cuts k n) (x : ℕ) (hx : x < n) :
    (∑ j ∈ Finset.range n, if min x j < k then w1 cx W (max x j) (min x j) else 0) ≤
      gAll cx W k blocks cuts x := by
  unfold gAll g2
  by_cases hxk : x < k
  · have hsplit : (∑ j ∈ Finset.range n, if min x j < k then
          w1 cx W (max x j) (min x j) else 0) =
        ((∑ j ∈ Finset.Ico 0 (x + 1), w1 cx W x j) +
          ∑ j ∈ Finset.Ico (x + 1) k, w1 cx W j x) +
        ∑ j ∈ Finset.Ico k n, w1 cx W j x := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkn,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le (x + 1)) (show x + 1 ≤ k by omega)]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [if_pos (by omega), max_eq_left (by omega), min_eq_right (by omega)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [if_pos (by omega), max_eq_right (by omega), min_eq_left (by omega)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [if_pos (by omega), max_eq_right (by omega), min_eq_left (by omega)]
    rw [hsplit]
    refine add_le_add (first_pass_sum cx W k x hxk blocks 0 hchain (Nat.zero_le _)) ?_
    rw [← chain_sum (fun j => w1 cx W j x) hcut]
    refine List.sum_le_sum fun ac _ => ?_
    obtain ⟨b, hbmem, hb1, hb2⟩ := chain_cover hchain x (Nat.zero_le _) hxk
    have hs : ∑ j ∈ Finset.Ico ac.1 ac.2, w1 cx W j x ≤
        panelG cx W (rowRange ac.1 ac.2) b.1 b.2 x := by
      unfold panelG
      rw [if_pos (show b.1 ≤ x ∧ x < b.2 from ⟨hb1, hb2⟩), sum_rowRange]
      refine le_add_of_nonneg_left ?_
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => w1_nonneg _ _ _ _
      · exact le_refl _
    refine le_trans hs (List.single_le_sum (fun y hy => ?_) _
      (List.mem_map.mpr ⟨b, hbmem, rfl⟩))
    obtain ⟨b', -, rfl⟩ := List.mem_map.mp hy
    exact panelG_nonneg _ _ _ _ _ _
  · have hsplit : (∑ j ∈ Finset.range n, if min x j < k then
          w1 cx W (max x j) (min x j) else 0) = ∑ j ∈ Finset.Ico 0 k, w1 cx W x j := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkn]
      have h0 : (∑ j ∈ Finset.Ico k n, if min x j < k then
          w1 cx W (max x j) (min x j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        rw [if_neg (by omega)]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [if_pos (by omega), max_eq_left (by omega), min_eq_right (by omega)]
    rw [hsplit]
    refine le_add_of_nonneg_of_le (list_sum_nonneg' _ _ fun _ => g1_nonneg _ _ _ _ _) ?_
    obtain ⟨ac, hac, ha1, ha2⟩ := chain_cover hcut x (not_lt.mp hxk) hx
    have hs : ∑ j ∈ Finset.Ico 0 k, w1 cx W x j ≤
        (blocks.map fun b => panelG cx W (rowRange ac.1 ac.2) b.1 b.2 x).sum := by
      rw [← chain_sum (fun j => w1 cx W x j) hchain]
      refine List.sum_le_sum fun b _ => ?_
      unfold panelG
      rw [if_pos (mem_rowRange.mpr ⟨ha1, ha2⟩), Finset.sum_Ico_eq_sum_range]
      refine le_add_of_nonneg_right ?_
      split_ifs
      · exact list_sum_nonneg' _ _ fun _ => w1_nonneg _ _ _ _
      · exact le_refl _
    refine le_trans hs (List.single_le_sum (fun y hy => ?_) _
      (List.mem_map.mpr ⟨ac, hac, rfl⟩))
    obtain ⟨ac', -, rfl⟩ := List.mem_map.mp hy
    exact list_sum_nonneg' _ _ fun _ => panelG_nonneg _ _ _ _ _ _

lemma r_fin (cx : Bool) (W : Words) (k n : ℕ) (blocks cuts : List (ℕ × ℕ))
    (hchain : Chain blocks 0 k) (hcut : Chain cuts k n) (x : ℕ) (hx : x < n)
    (hQ : qAll cx W k blocks cuts x) (j : ℕ) (hj : j < k) (hjx : j ≤ x) :
    FinE cx W none x j := by
  obtain ⟨hQ1, hQ2⟩ := hQ
  unfold q1 at hQ1
  unfold q2 at hQ2
  obtain ⟨b, hbmem, hb1, hb2⟩ := chain_cover hchain j (Nat.zero_le _) hj
  by_cases hxk : x < k
  · by_cases hxb : x < b.2
    · exact (hQ1 b hbmem).1 (le_trans hb1 hjx) hxb j hb1 hjx
    · have h := (hQ1 b hbmem).2 (mem_rowRange.mpr ⟨not_lt.mp hxb, hxk⟩) (j - b.1) (by omega)
      rwa [show b.1 + (j - b.1) = j by omega] at h
  · obtain ⟨ac, hac, ha1, ha2⟩ := chain_cover hcut x (not_lt.mp hxk) hx
    have h := hQ2 ac hac b hbmem (mem_rowRange.mpr ⟨ha1, ha2⟩) (j - b.1) (by omega)
    rwa [show b.1 + (j - b.1) = j by omega] at h

lemma r_gen (M : ArithModel) (cx : Bool) (W : Words) (k n block : ℕ) (hkn : k ≤ n)
    (hn : n ≤ 2 ^ 16) (hb : 0 < block) (x : ℕ) (hx : x < n)
    (hfin : ((cutRange k n 32768).foldl (fun r ac => o2 M cx W (blocksOf block k 0 k) ac r)
      ((blocksOf block k 0 k).foldl (fun r b => o1 M cx W k b r) zeroVec) x).IsFin) :
    (∑ j ∈ Finset.range n, if min x j < k then w1 cx W (max x j) (min x j) else 0) ≤
        ((cutRange k n 32768).foldl (fun r ac => o2 M cx W (blocksOf block k 0 k) ac r)
          ((blocksOf block k 0 k).foldl (fun r b => o1 M cx W k b r) zeroVec) x).val ∧
      ∀ j < k, j ≤ x → FinE cx W none x j := by
  have hchain : Chain (blocksOf block k 0 k) 0 k :=
    blocksOf_chain block hb _ _ _ (Nat.zero_le _)
  have hcut : Chain (cutRange k n 32768) k n := cutRange_chain _ _ _ (by norm_num) hkn
  have hcl : ∀ ac ∈ cutRange k n 32768, ac.2 - ac.1 ≤ 32768 ∧ ac.2 ≤ n := cutRange_len _ _ _
  generalize blocksOf block k 0 k = blocks at hchain hfin ⊢
  generalize cutRange k n 32768 = cuts at hcut hcl hfin ⊢
  have hk16 : k ≤ 2 ^ 16 := le_trans hkn hn
  have hbm : ∀ b ∈ blocks, b.2 ≤ 2 ^ 16 ∧ b.2 - b.1 < 2 ^ 20 := by
    intro b h
    have := chain_mem hchain b h
    omega
  have hcm : ∀ ac ∈ cuts, (rowRange ac.1 ac.2).length ≤ 2 ^ 16 := by
    intro ac h
    rw [rowRange_length]
    exact le_trans (hcl ac h).1 (by norm_num)
  obtain ⟨hle, hQ⟩ := r_good M cx W k hk16 blocks cuts hbm hcm zeroVec x hfin
    (fun _ => le_refl (0 : ℝ))
  have hz : (zeroVec x).val = 0 := rfl
  rw [hz, zero_add] at hle
  exact ⟨le_trans (r_lower cx W k n hkn blocks cuts hchain hcut x hx) hle,
    fun j hj hjx => r_fin cx W k n blocks cuts hchain hcut x hx hQ j hj hjx⟩

section
variable (M : ArithModel) (Lb : ArithLibsV5) (I : DenseInput)

lemma r_spec (hkn : I.k ≤ I.n) (hn : I.n ≤ 2 ^ 16) (hb : 0 < I.block) (x : ℕ) (hx : x < I.n)
    (hfin : (I.r M Lb x).IsFin) :
    (∑ j ∈ Finset.range I.n, if min x j < I.k then
        w1 I.cx (I.residual M Lb) (max x j) (min x j) else 0) ≤ (I.r M Lb x).val ∧
      ∀ j < I.k, j ≤ x → FinE I.cx (I.residual M Lb) none x j := by
  have e : I.r M Lb = (cutRange I.k I.n 32768).foldl
      (fun r ac => o2 M I.cx (I.residual M Lb) (blocksOf I.block I.k 0 I.k) ac r)
      ((blocksOf I.block I.k 0 I.k).foldl
        (fun r b => o1 M I.cx (I.residual M Lb) I.k b r) zeroVec) := by
    unfold DenseInput.r
    rfl
  rw [e] at hfin ⊢
  exact r_gen M I.cx (I.residual M Lb) I.k I.n I.block hkn hn hb x hx hfin

end

end NSOrbit.LapRnd121Sums
