import NSOrbit.Proofs.LapRnd123Sums

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA
open NSOrbit.LapRnd118F (toChunks_flatten mem_rowRange rowRange_length list_sum_nonneg')
open NSOrbit.LapRnd118G (sum_rowRange)

namespace NSOrbit.LapRnd123Total

variable (I : PackedInput)

structure Sizes : Prop where
  block : 0 < I.block
  w0 : 0 < I.w
  w1' : I.w ≤ 131056
  cards : 0 < I.cards
  kn : I.k ≤ I.n
  n : I.n ≤ 2 ^ 21

lemma lo_hi (hS : Sizes I) {J : ℕ} (hJ : J < I.nChunks) :
    I.lo J < I.hi J ∧ I.hi J ≤ I.k ∧ I.hi J - I.lo J ≤ I.w := by
  have h1 : J * I.w < I.k := by
    unfold PackedInput.nChunks ceilDiv at hJ
    have hw := hS.w0
    have h2 : J + 1 ≤ (I.k + I.w - 1) / I.w := hJ
    rw [Nat.le_div_iff_mul_le hw, Nat.add_mul, Nat.one_mul] at h2
    omega
  have hw := hS.w0
  unfold PackedInput.lo PackedInput.hi
  omega

lemma nChunks_mul (hS : Sizes I) : I.k ≤ I.nChunks * I.w := by
  unfold PackedInput.nChunks ceilDiv
  have h := Nat.div_add_mod (I.k + I.w - 1) I.w
  have h2 := Nat.mod_lt (I.k + I.w - 1) hS.w0
  rw [Nat.mul_comm] at h
  omega

lemma nChunks_le (hS : Sizes I) : I.nChunks ≤ I.k := by
  unfold PackedInput.nChunks ceilDiv
  rcases Nat.eq_zero_or_pos I.k with h | h
  · rw [h, Nat.zero_add]
    have := hS.w0
    rw [Nat.div_eq_of_lt (by omega)]
  · have hw := hS.w0
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hw).mpr ?_)
    have : I.k ≤ I.k * I.w := Nat.le_mul_of_pos_right _ hw
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    omega

noncomputable def own (g a b : ℕ) : List ℕ := (rowRange a b).filter fun i => I.owner i = g

lemma mem_own {g a b x : ℕ} : x ∈ own I g a b ↔ (a ≤ x ∧ x < b) ∧ I.owner x = g := by
  unfold own
  rw [List.mem_filter, mem_rowRange]
  simp

lemma own_nodup (g a b : ℕ) : (own I g a b).Nodup := by
  unfold own rowRange
  exact ((List.nodup_range).map (fun _ _ h => Nat.add_left_cancel h)).filter _

lemma own_length (g a b : ℕ) : (own I g a b).length ≤ b - a := by
  unfold own
  exact le_trans (List.length_filter_le _ _) (le_of_eq (rowRange_length _ _))

lemma own_sum (g a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ((own I g a b).map f).sum = ∑ i ∈ Finset.Ico a b, if I.owner i = g then f i else 0 := by
  have h : ∀ l : List ℕ, ((l.filter fun i => I.owner i = g).map f).sum =
      (l.map fun i => if I.owner i = g then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases h : I.owner a = g
      · simp [h, ih]
      · simp [h, ih]
  unfold own
  rw [h, sum_rowRange a b hab]

noncomputable def pivG (v : ℕ → ℕ → ℕ → ℝ) (g J x : ℕ) : ℝ :=
  (if x ∈ own I g (I.hi J) I.k then
      ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), v J x j else 0) +
  (if I.lo J ≤ x ∧ x < I.hi J then
      ((own I g (I.hi J) I.k).map fun i => v J i x).sum else 0)

noncomputable def sqG (v : ℕ → ℕ → ℕ → ℝ) (J x : ℕ) : ℝ :=
  if I.lo J ≤ x ∧ x < I.hi J then
    ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), v J (max x j) (min x j) else 0

noncomputable def restG (v : ℕ → ℕ → ℕ → ℝ) (g x : ℕ) : ℝ :=
  (if x ∈ own I g I.k I.n then ((List.range I.nChunks).map fun J =>
      ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), v J x j).sum else 0) +
  ((List.range I.nChunks).map fun J => if I.lo J ≤ x ∧ x < I.hi J then
      ((own I g I.k I.n).map fun i => v J i x).sum else 0).sum

lemma pivG_nonneg (v : ℕ → ℕ → ℕ → ℝ) (hv : ∀ J a c, 0 ≤ v J a c) (g J x : ℕ) :
    0 ≤ pivG I v g J x := by
  unfold pivG
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact Finset.sum_nonneg fun _ _ => hv _ _ _
    · exact le_refl _
  · split_ifs
    · exact list_sum_nonneg' _ _ fun _ => hv _ _ _
    · exact le_refl _

lemma sqG_nonneg (v : ℕ → ℕ → ℕ → ℝ) (hv : ∀ J a c, 0 ≤ v J a c) (J x : ℕ) : 0 ≤ sqG I v J x := by
  unfold sqG
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => hv _ _ _
  · exact le_refl _

lemma restG_nonneg (v : ℕ → ℕ → ℕ → ℝ) (hv : ∀ J a c, 0 ≤ v J a c) (g x : ℕ) :
    0 ≤ restG I v g x := by
  unfold restG
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact list_sum_nonneg' _ _ fun _ => Finset.sum_nonneg fun _ _ => hv _ _ _
    · exact le_refl _
  · refine list_sum_nonneg' _ _ fun _ => ?_
    split_ifs
    · exact list_sum_nonneg' _ _ fun _ => hv _ _ _
    · exact le_refl _

noncomputable def ww (v : ℕ → ℕ → ℕ → ℝ) (a c : ℕ) : ℝ := v (c / I.w) a c

lemma ww_chunk (hS : Sizes I) {J : ℕ} (hJ : J < I.nChunks) (a c : ℕ)
    (h1 : I.lo J ≤ c) (h2 : c < I.hi J) (v : ℕ → ℕ → ℕ → ℝ) : v J a c = ww I v a c := by
  have h3 : c / I.w = J := by
    have h4 := (lo_hi I hS hJ).2.2
    unfold PackedInput.lo at h1 h4
    refine Nat.div_eq_of_lt_le h1 ?_
    rw [Nat.add_mul, Nat.one_mul]
    unfold PackedInput.hi at h2
    omega
  unfold ww
  rw [h3]

lemma chunks_sum (hS : Sizes I) (f : ℕ → ℝ) (J : ℕ) (hJ : J ≤ I.nChunks) :
    ∑ J' ∈ Finset.range J, ∑ c ∈ Finset.Ico (I.lo J') (I.hi J'), f c =
      ∑ c ∈ Finset.range (min I.k (J * I.w)), f c := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih (by omega), add_mul, one_mul]
    have h := (lo_hi I hS (show J < I.nChunks by omega))
    have e1 : I.lo J = min I.k (J * I.w) := by
      have h1 := h.1
      have h2 := h.2.1
      unfold PackedInput.lo at h1 ⊢
      omega
    have e2 : I.hi J = min I.k (J * I.w + I.w) := rfl
    rw [← e1, ← e2, Finset.sum_range_add_sum_Ico _ h.1.le]

lemma owner_sum (hS : Sizes I) (i : ℕ) (a : ℝ) :
    ∑ g ∈ Finset.range I.cards, (if I.owner i = g then a else 0) = a := by
  have h : I.owner i < I.cards := Nat.mod_lt _ hS.cards
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr h)]

lemma own_total (hS : Sizes I) (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ g ∈ Finset.range I.cards, ((own I g a b).map f).sum = ∑ i ∈ Finset.Ico a b, f i := by
  rw [Finset.sum_congr rfl fun g _ => own_sum I g a b hab f, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => owner_sum I hS i (f i)

lemma own_mem_total (hS : Sizes I) (a b x : ℕ) (A : ℝ) :
    ∑ g ∈ Finset.range I.cards, (if x ∈ own I g a b then A else 0) =
      if a ≤ x ∧ x < b then A else 0 := by
  by_cases h : a ≤ x ∧ x < b
  · rw [if_pos h]
    rw [Finset.sum_congr rfl fun g _ => show (if x ∈ own I g a b then A else 0) =
      if I.owner x = g then A else 0 by
        simp only [mem_own, h, true_and, and_self]]
    exact owner_sum I hS x A
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun g _ => if_neg fun hm => h ((mem_own I).mp hm).1

lemma total (hS : Sizes I) (v : ℕ → ℕ → ℕ → ℝ) (x : ℕ) (hx : x < I.n) :
    ∑ g ∈ Finset.range I.cards,
      ((∑ J ∈ Finset.range I.nChunks, ((if g = 0 then sqG I v J x else 0) + pivG I v g J x)) +
        restG I v g x) =
    ∑ j ∈ Finset.range I.n, (if min x j < I.k then ww I v (max x j) (min x j) else 0) := by
  have hk := hS.kn

  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun J =>
    sqG I v J x + ((if I.hi J ≤ x ∧ x < I.k then
        ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), v J x j else 0) +
      (if I.lo J ≤ x ∧ x < I.hi J then
        ∑ i ∈ Finset.Ico (I.hi J) I.k, v J i x else 0)) := ⟨_, rfl⟩
  have hJsum : ∀ J < I.nChunks, ∑ g ∈ Finset.range I.cards,
      ((if g = 0 then sqG I v J x else 0) + pivG I v g J x) = T J := by
    intro J hJ
    have hlh := lo_hi I hS hJ
    rw [Finset.sum_add_distrib]
    have e0 : ∑ g ∈ Finset.range I.cards, (if g = 0 then sqG I v J x else 0) = sqG I v J x := by
      rw [Finset.sum_ite_eq' (Finset.range I.cards) 0 (fun _ => sqG I v J x),
        if_pos (Finset.mem_range.mpr hS.cards)]
    rw [e0]
    simp only [hT]
    congr 1
    unfold pivG
    rw [Finset.sum_add_distrib, own_mem_total I hS]
    congr 1
    split_ifs
    · exact own_total I hS _ _ hlh.2.1 _
    · exact Finset.sum_const_zero

  have hRsum : ∑ g ∈ Finset.range I.cards, restG I v g x =
      (if I.k ≤ x then ∑ c ∈ Finset.range I.k, ww I v x c else 0) +
      (if x < I.k then ∑ i ∈ Finset.Ico I.k I.n, ww I v i x else 0) := by
    have lsum : ∀ (n : ℕ) (f : ℕ → ℝ), ((List.range n).map f).sum = ∑ J ∈ Finset.range n, f J := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    unfold restG
    rw [Finset.sum_add_distrib, own_mem_total I hS]
    congr 1
    · have e : ((List.range I.nChunks).map fun J =>
          ∑ j ∈ Finset.Ico (I.lo J) (I.hi J), v J x j).sum =
          ∑ c ∈ Finset.range I.k, ww I v x c := by
        rw [lsum, Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun c hc =>
          ww_chunk I hS (Finset.mem_range.mp hJ) x c (Finset.mem_Ico.mp hc).1
            (Finset.mem_Ico.mp hc).2 v, chunks_sum I hS _ _ le_rfl,
          Nat.min_eq_left (nChunks_mul I hS)]
      rw [e]
      by_cases h : I.k ≤ x
      · rw [if_pos ⟨h, hx⟩, if_pos h]
      · rw [if_neg (fun c => h c.1), if_neg h]
    · rw [Finset.sum_congr rfl fun g _ => lsum _ _, Finset.sum_comm]
      by_cases h : x < I.k
      swap
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun J hJ => Finset.sum_eq_zero fun g _ => if_neg fun c => ?_
        have := (lo_hi I hS (Finset.mem_range.mp hJ)).2.1
        omega
      rw [if_pos h]
      set J0 := x / I.w with hJ0
      have hlo : I.lo J0 ≤ x := by unfold PackedInput.lo; exact Nat.div_mul_le_self _ _
      have hhi : x < I.hi J0 := by
        unfold PackedInput.hi
        have h1 := Nat.div_add_mod x I.w
        have h2 := Nat.mod_lt x hS.w0
        rw [Nat.mul_comm] at h1
        rw [hJ0]; omega
      have hJ0n : J0 < I.nChunks := by
        by_contra c
        have h1 := Nat.mul_le_mul_right I.w (Nat.le_of_not_lt c)
        have h2 := nChunks_mul I hS
        unfold PackedInput.lo at hlo
        omega
      rw [Finset.sum_eq_single J0]
      · rw [Finset.sum_congr rfl fun g _ => if_pos ⟨hlo, hhi⟩]
        rw [own_total I hS _ _ hS.kn]
        exact Finset.sum_congr rfl fun i _ => ww_chunk I hS hJ0n i x hlo hhi v
      · intro J hJ hne
        refine Finset.sum_eq_zero fun g _ => if_neg fun c => hne ?_
        have h4 := (lo_hi I hS (Finset.mem_range.mp hJ)).2.2
        rw [hJ0]; symm
        unfold PackedInput.lo PackedInput.hi at c h4
        refine Nat.div_eq_of_lt_le c.1 ?_
        rw [Nat.add_mul, Nat.one_mul]; omega
      · exact fun h => absurd (Finset.mem_range.mpr hJ0n) h

  have hTsum : ∑ J ∈ Finset.range I.nChunks, T J =
      if x < I.k then ∑ c ∈ Finset.range I.k, ww I v (max x c) (min x c) else 0 := by
    by_cases h : x < I.k
    swap
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun J hJ => ?_
      have := (lo_hi I hS (Finset.mem_range.mp hJ)).2.1
      simp only [hT, sqG]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    rw [if_pos h]
    set J0 := x / I.w with hJ0
    have hlo : I.lo J0 ≤ x := by unfold PackedInput.lo; exact Nat.div_mul_le_self _ _
    have hhi : x < I.hi J0 := by
      unfold PackedInput.hi
      have h1 := Nat.div_add_mod x I.w
      have h2 := Nat.mod_lt x hS.w0
      rw [Nat.mul_comm] at h1
      rw [hJ0]; omega
    have hJ0n : J0 < I.nChunks := by
      by_contra c
      have h1 := Nat.mul_le_mul_right I.w (Nat.le_of_not_lt c)
      have h2 := nChunks_mul I hS
      unfold PackedInput.lo at hlo
      omega
    have hlh0 := lo_hi I hS hJ0n
    obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun c => ww I v (max x c) (min x c) := ⟨_, rfl⟩

    have before : ∀ J < J0, T J = ∑ c ∈ Finset.Ico (I.lo J) (I.hi J), F c := by
      intro J hJ
      have hJn : J < I.nChunks := by omega
      have hhx : I.hi J ≤ x := by
        have h1 := Nat.mul_le_mul_right I.w (Nat.succ_le_of_lt hJ)
        rw [Nat.succ_mul] at h1
        unfold PackedInput.lo at hlo
        unfold PackedInput.hi
        omega
      have hlx : I.lo J ≤ x := le_trans (lo_hi I hS hJn).1.le hhx
      simp only [hT, sqG]
      rw [if_neg (by omega), if_pos ⟨hhx, h⟩, if_neg (by omega), zero_add, add_zero]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_Ico] at hc
      rw [ww_chunk I hS hJn x c hc.1 hc.2 v]
      simp only [hF]
      rw [max_eq_left (by omega), min_eq_right (by omega)]
    have after : ∀ J < I.nChunks, J0 < J → T J = 0 := by
      intro J hJn hJ
      have hxl : x < I.lo J := by
        have h1 := Nat.mul_le_mul_right I.w (Nat.succ_le_of_lt hJ)
        rw [Nat.succ_mul] at h1
        unfold PackedInput.hi at hhi
        unfold PackedInput.lo
        omega
      have := (lo_hi I hS hJn).1
      simp only [hT, sqG]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    have at0 : T J0 = ∑ c ∈ Finset.Ico (I.lo J0) (I.hi J0), F c +
        ∑ c ∈ Finset.Ico (I.hi J0) I.k, F c := by
      simp only [hT, sqG]
      rw [if_pos ⟨hlo, hhi⟩, if_neg (by omega), if_pos ⟨hlo, hhi⟩, zero_add]
      congr 1
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_Ico] at hc
        simp only [hF]
        rw [ww_chunk I hS hJ0n (max x c) (min x c) (le_min hlo hc.1)
          (lt_of_le_of_lt (min_le_left _ _) hhi) v]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_Ico] at hc
        rw [ww_chunk I hS hJ0n c x hlo hhi v]
        simp only [hF]
        rw [max_eq_right (by omega), min_eq_left (by omega)]
    have split : ∑ J ∈ Finset.range I.nChunks, T J = ∑ J ∈ Finset.range J0, T J + T J0 := by
      have z : ∑ J ∈ Finset.Ico (J0 + 1) I.nChunks, T J = 0 := by
        refine Finset.sum_eq_zero fun J hJ => ?_
        rw [Finset.mem_Ico] at hJ
        exact after J hJ.2 (by omega)
      rw [← Finset.sum_range_add_sum_Ico _ (show J0 + 1 ≤ I.nChunks by omega),
        Finset.sum_range_succ, z, add_zero]
    have e1 : I.lo J0 = min I.k (J0 * I.w) := by
      have h1 := hlh0.1
      have h2 := hlh0.2.1
      unfold PackedInput.lo at h1 ⊢
      omega
    rw [split, Finset.sum_congr rfl fun J hJ => before J (Finset.mem_range.mp hJ),
      chunks_sum I hS _ _ hJ0n.le, ← e1, at0, ← add_assoc,
      Finset.sum_range_add_sum_Ico _ hlh0.1.le, Finset.sum_range_add_sum_Ico _ hlh0.2.1, hF]

  rw [Finset.sum_add_distrib, Finset.sum_comm, hRsum,
    Finset.sum_congr rfl fun J hJ => hJsum J (Finset.mem_range.mp hJ), hTsum]
  by_cases h : x < I.k
  · rw [if_pos h, if_neg (by omega), if_pos h, zero_add,
      ← Finset.sum_range_add_sum_Ico _ hS.kn]
    congr 1
    · exact Finset.sum_congr rfl fun c hc => by
        rw [if_pos (lt_of_le_of_lt (min_le_left _ _) h)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_Ico] at hc
      rw [if_pos (lt_of_le_of_lt (min_le_left _ _) h), max_eq_right (by omega),
        min_eq_left (by omega)]
  · rw [if_neg h, if_pos (by omega), if_neg h, zero_add, add_zero,
      ← Finset.sum_range_add_sum_Ico _ hS.kn]
    have z : ∑ c ∈ Finset.Ico I.k I.n,
        (if min x c < I.k then ww I v (max x c) (min x c) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c hc => if_neg ?_
      rw [Finset.mem_Ico] at hc
      omega
    rw [z, add_zero]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [if_pos (lt_of_le_of_lt (min_le_right _ _) hc), max_eq_left (by omega),
      min_eq_right (by omega)]

end NSOrbit.LapRnd123Total
