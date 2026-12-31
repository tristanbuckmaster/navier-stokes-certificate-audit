import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.LapRnd123V0
import NSOrbit.Proofs.LapRnd123Hist

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le mul_lo add_lo)
open NSOrbit.LapRnd123V0 (Ctx)
open NSOrbit.LapRnd123Total (Sizes lo_hi)
open NSOrbit.LapRnd121Sums (Chain chain_mem blocksOf_chain mid_spec)
open NSOrbit.LapRnd121Entry (cz chain_unique)
open NSOrbit.Rnd141Aux

namespace NSOrbit.LapRnd123Norm

variable {M : ArithModel} {Lb : ArithLibsV5} {I : PackedInput} {site : ℕ}

lemma blocks_ne (block : ℕ) (hb : 0 < block) : ∀ fuel c0 c1 : ℕ, c0 < c1 →
    ∀ b ∈ blocksOf block fuel c0 c1, b.1 < b.2
  | 0, c0, c1, h, b, hm => by
    simp only [blocksOf, List.mem_singleton] at hm
    subst hm; exact h
  | fuel + 1, c0, c1, h, b, hm => by
    unfold blocksOf at hm
    split_ifs at hm with hs
    · simp only [List.mem_singleton] at hm
      subst hm; exact h
    · have hmid := mid_spec (c0 := c0) (c1 := c1) hb (by omega)
      rcases List.mem_append.mp hm with hm | hm
      · exact blocks_ne block hb fuel _ _ hmid.1 b hm
      · exact blocks_ne block hb fuel _ _ hmid.2 b hm

def bs (I : PackedInput) (J : ℕ) : List (ℕ × ℕ) :=
  blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)

lemma blockOf_block (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) (b : ℕ × ℕ)
    (hb : b ∈ bs I J) (x : ℕ) (h1 : b.1 ≤ x) (h2 : x < b.2) :
    I.lo J ≤ x ∧ x < I.hi J ∧ I.elim.blockOf (I.lo J) (I.hi J) x = b := by
  have S := C.sizes
  have hlh := lo_hi I S hJ
  have hch := blocksOf_chain I.block S.block (I.hi J - I.lo J) (I.lo J) (I.hi J) hlh.1.le
  have hm := chain_mem hch b hb
  have hx1 : I.lo J ≤ x := le_trans hm.1 h1
  have hx2 : x < I.hi J := lt_of_lt_of_le h2 hm.2.2
  have hcut : I.elim.cut = cutFC := rfl
  obtain ⟨_, -, -, a1, a2, -, a3⟩ :=
    LapRnd123Hist.blockOf_spec I.elim hcut S.block (I.lo J) (I.hi J) x hx1 hx2
  exact ⟨hx1, hx2, chain_unique hch _ a3 b hb x a1 a2 h1 h2⟩

lemma chunk_of (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) {x : ℕ} (h1 : I.lo J ≤ x)
    (h2 : x < I.hi J) : x / I.w = J := by
  have S := C.sizes
  unfold PackedInput.lo at h1
  unfold PackedInput.hi at h2
  apply Nat.div_eq_of_lt_le h1
  rw [Nat.add_mul, one_mul]
  omega

lemma F_chunk (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) (i x : ℕ) (h1 : I.lo J ≤ x)
    (h2 : x < I.hi J) :
    (I.F M Lb).entry i x = (I.elim.factorWords M Lb (I.lo J) (I.hi J)).entry i x := by
  have e := chunk_of C hJ h1 h2
  funext c
  unfold PackedInput.F PairMat.entry
  dsimp only
  rw [e]

lemma chain_sum_Ico (f : ℕ → ℝ) : ∀ (l : List (ℕ × ℕ)) (lo hi : ℕ), Chain l lo hi →
    ∑ x ∈ Finset.Ico lo hi, f x = (l.map fun b => ∑ x ∈ Finset.Ico b.1 b.2, f x).sum
  | [], lo, hi, h => by
    have h' : lo = hi := h
    subst h'; simp
  | a :: l, lo, hi, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := LapRnd121Sums.chain_le h3
    rw [List.map_cons, List.sum_cons, ← chain_sum_Ico f l a.2 hi h3, h1,
      Finset.sum_Ico_consecutive f h2 h4]

lemma chain_length : ∀ (l : List (ℕ × ℕ)) (lo hi : ℕ), Chain l lo hi → (∀ b ∈ l, b.1 < b.2) →
    l.length ≤ hi - lo
  | [], lo, hi, _, _ => Nat.zero_le _
  | a :: l, lo, hi, h, ne => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := LapRnd121Sums.chain_le h3
    have ih := chain_length l a.2 hi h3 (fun b hb => ne b (List.mem_cons_of_mem _ hb))
    have ha := ne a List.mem_cons_self
    rw [List.length_cons]
    omega

lemma bs_length (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) : (bs I J).length ≤ I.w := by
  have S := C.sizes
  have hlh := lo_hi I S hJ
  have hch := blocksOf_chain I.block S.block (I.hi J - I.lo J) (I.lo J) (I.hi J) hlh.1.le
  refine le_trans (chain_length _ _ _ hch ?_) hlh.2.2
  exact blocks_ne I.block S.block _ _ _ hlh.1

lemma add_chain {β : Type*} (v : β → Float64Val) : ∀ (l : List β), (∀ b ∈ l, NonNegOrInf (v b)) →
    ∀ q0, NonNegOrInf q0 →
    NonNegOrInf (l.foldl (fun q b => M.add_rn q (v b)) q0) ∧
      ((l.foldl (fun q b => M.add_rn q (v b)) q0).IsFin → q0.IsFin ∧
        (1 - u) ^ l.length * (q0.val + (l.map fun b => (v b).val).sum) ≤
          (l.foldl (fun q b => M.add_rn q (v b)) q0).val)
  | [], _, q0, h0 => ⟨h0, fun h => ⟨h, by simp⟩⟩
  | a :: l, hv, q0, h0 => by
    have ha := hv a List.mem_cons_self
    have h1 : NonNegOrInf (M.add_rn q0 (v a)) := nonNegOrInf_add_rn M h0 ha
    have ih := add_chain v l (fun b hb => hv b (List.mem_cons_of_mem _ hb)) _ h1
    refine ⟨ih.1, fun hf => ?_⟩
    rw [List.foldl_cons] at hf ⊢
    obtain ⟨f1, le1⟩ := ih.2 hf
    obtain ⟨g1, g2, -, -, le2⟩ := add_lo M h0 ha f1
    refine ⟨g1, le_trans ?_ le1⟩
    have hu1 : 0 ≤ 1 - u := by have := u_le; linarith
    have hu2 : 1 - u ≤ 1 := by have := u_pos; linarith
    have S0 : 0 ≤ (l.map fun b => (v b).val).sum := List.sum_nonneg fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have hb' := hv b (List.mem_cons_of_mem _ hb)
      by_cases hfb : (v b).IsFin
      · exact hb'.2 hfb
      · have : (v b).val = 0 := by
          revert hfb
          cases v b <;> simp [Float64Val.IsFin, Float64Val.val]
        rw [this]
    have key : (1 - u) * (q0.val + (v a).val + (l.map fun b => (v b).val).sum) ≤
        (M.add_rn q0 (v a)).val + (l.map fun b => (v b).val).sum := by
      rw [mul_add]
      exact add_le_add le2 (mul_le_of_le_one_left S0 hu2)
    rw [List.map_cons, List.sum_cons, List.length_cons, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu1 _)
    rwa [← add_assoc]

lemma scalar_fold {α : Type*} (f : Float64Val → α → Float64Val) (g : α → ℝ) (κ : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ∀ q, NonNegOrInf q → NonNegOrInf (f q a) ∧
      ((f q a).IsFin → q.IsFin ∧ (1 - u) ^ (κ a) * (q.val + g a) ≤ (f q a).val)) →
    (∀ a ∈ l, 0 ≤ g a) → ∀ q0, NonNegOrInf q0 →
    NonNegOrInf (l.foldl f q0) ∧ ((l.foldl f q0).IsFin → q0.IsFin ∧
      (1 - u) ^ (l.map κ).sum * (q0.val + (l.map g).sum) ≤ (l.foldl f q0).val)
  | [], _, _, q0, h0 => ⟨h0, fun h => ⟨h, by simp⟩⟩
  | a :: l, h, hg, q0, h0 => by
    obtain ⟨h1, h1'⟩ := h a List.mem_cons_self q0 h0
    have ih := scalar_fold f g κ l (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => hg b (List.mem_cons_of_mem _ hb)) _ h1
    refine ⟨ih.1, fun hf => ?_⟩
    rw [List.foldl_cons] at hf ⊢
    obtain ⟨f1, le1⟩ := ih.2 hf
    obtain ⟨g1, le2⟩ := h1' f1
    refine ⟨g1, le_trans ?_ le1⟩
    have hu1 : 0 ≤ 1 - u := by have := u_le; linarith
    have hu2 : 1 - u ≤ 1 := by have := u_pos; linarith
    have S0 : 0 ≤ (l.map g).sum := List.sum_nonneg fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact hg b (List.mem_cons_of_mem _ hb)
    have key : (1 - u) ^ (κ a) * (q0.val + g a + (l.map g).sum) ≤ (f q0 a).val + (l.map g).sum := by
      rw [mul_add]
      exact add_le_add le2 (mul_le_of_le_one_left S0 (pow_le_one₀ hu1 hu2))
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.add_comm, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu1 _)
    rwa [← add_assoc]

noncomputable def xn (M : ArithModel) (Lb : ArithLibsV5) (I : PackedInput) (i : ℕ) (b : ℕ × ℕ) :
    Float64Val := (I.elim.candInts M Lb i b.1 b.2).intNorm

lemma cand_noReport (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) (b : ℕ × ℕ) (hb : b ∈ bs I J)
    (i : ℕ) (hi : i < I.n) (hbi : b.1 ≤ i) :
    ToIntegersNoReport M Lb (pieceRow I.cx I.cand i b.1 b.2) I.bits (some I.bits) := by
  have S := C.sizes
  have hlh := lo_hi I S hJ
  have hne : b.1 < b.2 := blocks_ne I.block S.block _ _ _ hlh.1 b hb
  obtain ⟨x1, x2, e⟩ := blockOf_block C hJ b hb b.1 (le_refl _) hne
  have ew := chunk_of C hJ x1 x2
  have h := (C.hNR.2.1 i b.1 (lt_of_lt_of_le x2 hlh.2.1) (by rw [ew, e]; exact hbi) hi).1 hbi
  rw [ew] at h
  have h2 := h.2.2.1
  rw [e] at h2
  exact h2

lemma cand_spec (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) (b : ℕ × ℕ) (hb : b ∈ bs I J)
    (i : ℕ) (hi : i < I.n) (hbi : b.1 ≤ i) :
    (xn M Lb I i b).IsFin ∧ 0 ≤ (xn M Lb I i b).val ∧ (xn M Lb I i b).val ≤ (2 : ℝ) ^ 90 ∧
      (∑ a ∈ Finset.range ((b.2 - b.1) * nParts I.cx),
        (((I.elim.candInts M Lb i b.1 b.2).n a : ℝ)) ^ 2) ≤ (xn M Lb I i b).val ^ 2 := by
  have hNR := cand_noReport C hJ b hb i hi hbi
  have h := rnd_102 M Lb (pieceRow I.cx I.cand i b.1 b.2) I.bits (some I.bits) true false C.hO
    (Or.inl rfl) hNR
  dsimp only at h
  obtain ⟨-, -, -, -, a, b', c, -, -, d, -⟩ := h
  have e : (I.elim.candInts M Lb i b.1 b.2) =
      toIntegers M Lb (pieceRow I.cx I.cand i b.1 b.2) I.bits (some I.bits) true false := rfl
  have c' : (toIntegers M Lb (pieceRow I.cx I.cand i b.1 b.2) I.bits (some I.bits) true
      false).intNorm.val ≤ (2 : ℝ) ^ 90 := by
    refine le_trans c (le_of_eq ?_)
    rw [C.hbits]
  unfold xn
  rw [e]
  exact ⟨a, b', c', d⟩

lemma block_norm (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) (b : ℕ × ℕ) (hb : b ∈ bs I J)
    (i : ℕ) (hi : i < I.n) :
    ∑ x ∈ Finset.Ico b.1 b.2, ‖entryValue I.cx ((I.F M Lb).entry i x)‖ ^ 2 ≤
      if b.1 ≤ i then ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 * (xn M Lb I i b).val ^ 2 else 0 := by
  have S := C.sizes
  have hlh := lo_hi I S hJ
  have hne : b.1 < b.2 := blocks_ne I.block S.block _ _ _ hlh.1 b hb
  have hcut : I.elim.cut = cutFC := rfl
  have ec : I.elim.cx = I.cx := rfl
  by_cases hbi : b.1 ≤ i
  swap
  · rw [if_neg hbi]
    refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_)
    rw [Finset.mem_Ico] at hx
    obtain ⟨x1, x2, e⟩ := blockOf_block C hJ b hb x hx.1 hx.2
    have z := LapRnd123Hist.factor_zero M Lb I.elim (I.lo J) (I.hi J) i x (by rw [e]; omega)
    rw [ec, ← F_chunk C hJ i x x1 x2] at z
    rw [z, norm_zero]
    norm_num
  rw [if_pos hbi]
  obtain ⟨x1, x2, e⟩ := blockOf_block C hJ b hb b.1 (le_refl _) hne
  have hsum := (cand_spec C hJ b hb i hi hbi).2.2.2
  have hNR := cand_noReport C hJ b hb i hi hbi
  rw [Finset.sum_Ico_eq_sum_range]
  have term : ∀ t ∈ Finset.range (b.2 - b.1),
      ‖entryValue I.cx ((I.F M Lb).entry i (b.1 + t))‖ ^ 2 =
        ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 *
          ‖cz (intEntry I.cx (I.elim.candInts M Lb i b.1 b.2).n t)‖ ^ 2 := by
    intro t ht
    rw [Finset.mem_range] at ht
    obtain ⟨y1, y2, -⟩ := blockOf_block C hJ b hb (b.1 + t) (Nat.le_add_right _ _) (by omega)
    have h := LapRnd123Hist.factor_block M Lb I.elim C.hO C.hbits hcut S.block (I.lo J) (I.hi J) i
      b.1 x1 x2 (by rw [e]; exact hbi) (by rw [e]; exact hNR) t (by rw [e]; exact ht)
    rw [e, ec, ← F_chunk C hJ i _ y1 y2] at h
    rw [← h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _),
      mul_pow, mul_comm]
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hsum) (sq_nonneg _)
  set n := (I.elim.candInts M Lb i b.1 b.2).n with hn
  set K := b.2 - b.1
  have sqn : ∀ p : ℤ × ℤ, ‖cz p‖ ^ 2 = (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    intro p
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [cz]
    ring
  cases I.cx with
  | false =>
    simp only [nParts, Bool.false_eq_true, if_false, mul_one]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sqn]
    simp [intEntry]
  | true =>
    simp only [nParts, if_true]
    have pairs : ∀ m : ℕ, ∑ t ∈ Finset.range m, ‖cz (intEntry true n t)‖ ^ 2 =
        ∑ a ∈ Finset.range (m * 2), ((n a : ℝ)) ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show (m + 1) * 2 = m * 2 + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, sqn, add_assoc]
        have e1 : 2 * m = m * 2 := Nat.mul_comm _ _
        simp [intEntry, e1]
    exact pairs K

lemma normSq_spec (C : Ctx M Lb I site) {J : ℕ} (hJ : J < I.nChunks) (b : ℕ × ℕ) (hb : b ∈ bs I J)
    (i : ℕ) (hi : i < I.n) (hbi : b.1 ≤ i) :
    NonNegOrInf (I.normSq M Lb i b) ∧ ((I.normSq M Lb i b).IsFin →
      (1 - u) * (xn M Lb I i b).val ^ 2 - (2 : ℝ) ^ (-1075 : ℤ) ≤ (I.normSq M Lb i b).val) := by
  obtain ⟨a, b', -⟩ := cand_spec C hJ b hb i hi hbi
  have nn : NonNegOrInf (xn M Lb I i b) := nonNegOrInf_of_fin_nonneg a b'
  have e : I.normSq M Lb i b = M.mul_rn (xn M Lb I i b) (xn M Lb I i b) := rfl
  rw [e]
  refine ⟨nonNegOrInf_mul_rn M nn nn, fun h => ?_⟩
  have h2 := (mul_lo M nn nn h).2.2.2.2
  rwa [pow_two]

noncomputable def held (I : PackedInput) (i J : ℕ) : List (ℕ × ℕ) :=
  (bs I J).filter fun b => b.1 ≤ i

lemma mem_held {i J : ℕ} {b : ℕ × ℕ} (h : b ∈ held I i J) : b ∈ bs I J ∧ b.1 ≤ i := by
  obtain ⟨a, c⟩ := List.mem_filter.mp h
  exact ⟨a, by simpa using c⟩

lemma q_lower (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) :
    NonNegOrInf (I.q M Lb i) ∧ ((I.q M Lb i).IsFin →
      (1 - u) ^ ((List.range I.nChunks).map fun J => (bs I J).length + 1).sum *
        ((List.range I.nChunks).map fun J =>
          ((held I i J).map fun b => (I.normSq M Lb i b).val).sum).sum ≤ (I.q M Lb i).val) := by
  have S := C.sizes
  have hu1 : 0 ≤ 1 - u := by have := u_le; linarith
  have hu2 : 1 - u ≤ 1 := by have := u_pos; linarith
  have nn : ∀ J < I.nChunks, ∀ b ∈ held I i J, NonNegOrInf (I.normSq M Lb i b) := by
    intro J hJ b hb
    obtain ⟨a, c⟩ := mem_held hb
    exact (normSq_spec C hJ b a i hi c).1
  have vnn : ∀ J < I.nChunks, 0 ≤ ((held I i J).map fun b => (I.normSq M Lb i b).val).sum := by
    intro J hJ
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    have h := nn J hJ b hb
    by_cases hf : (I.normSq M Lb i b).IsFin
    · exact h.2 hf
    · have : (I.normSq M Lb i b).val = 0 := by
        revert hf
        cases I.normSq M Lb i b <;> simp [Float64Val.IsFin, Float64Val.val]
      rw [this]
  have h := scalar_fold (fun q J =>
      let bs' := blocksOf I.block (I.hi J - I.lo J) (I.lo J) (I.hi J)
      if i < I.lo J then q
      else if i < I.hi J then
        M.add_rn q ((bs'.filter fun b => b.1 ≤ i).foldl (fun qd b => M.add_rn qd (I.normSq M Lb i b))
          float64Zero)
      else bs'.foldl (fun q b => M.add_rn q (I.normSq M Lb i b)) q)
    (fun J => ((held I i J).map fun b => (I.normSq M Lb i b).val).sum)
    (fun J => (bs I J).length + 1) (List.range I.nChunks) ?_
    (fun J hJ => vnn J (List.mem_range.mp hJ)) float64Zero nonNegOrInf_zero
  · have z : float64Zero.val = 0 := rfl
    unfold PackedInput.q
    refine ⟨h.1, fun hf => ?_⟩
    have h2 := (h.2 hf).2
    rw [z, zero_add] at h2
    exact h2
  intro J hJ q hq
  rw [List.mem_range] at hJ
  have hlh := lo_hi I S hJ
  have hch := blocksOf_chain I.block S.block (I.hi J - I.lo J) (I.lo J) (I.hi J) hlh.1.le
  have hne := blocks_ne I.block S.block (I.hi J - I.lo J) _ _ hlh.1
  have len : (held I i J).length ≤ (bs I J).length := List.length_filter_le _ _
  dsimp only
  change NonNegOrInf (if i < I.lo J then q else if i < I.hi J then
      M.add_rn q ((held I i J).foldl (fun qd b => M.add_rn qd (I.normSq M Lb i b)) float64Zero)
    else (bs I J).foldl (fun q b => M.add_rn q (I.normSq M Lb i b)) q) ∧ _
  change _ ∧ ((if i < I.lo J then q else if i < I.hi J then
      M.add_rn q ((held I i J).foldl (fun qd b => M.add_rn qd (I.normSq M Lb i b)) float64Zero)
    else (bs I J).foldl (fun q b => M.add_rn q (I.normSq M Lb i b)) q).IsFin → q.IsFin ∧
      (1 - u) ^ ((bs I J).length + 1) *
        (q.val + ((held I i J).map fun b => (I.normSq M Lb i b).val).sum) ≤
      (if i < I.lo J then q else if i < I.hi J then
        M.add_rn q ((held I i J).foldl (fun qd b => M.add_rn qd (I.normSq M Lb i b)) float64Zero)
      else (bs I J).foldl (fun q b => M.add_rn q (I.normSq M Lb i b)) q).val)
  have z : float64Zero.val = 0 := rfl
  have qnn : q.IsFin → 0 ≤ q.val := hq.2
  split_ifs with c1 c2
  · have e : held I i J = [] := by
      unfold held
      rw [List.filter_eq_nil_iff]
      intro b hb
      have := (chain_mem hch b hb).1
      simp only [decide_eq_true_eq]
      omega
    refine ⟨hq, fun hf => ⟨hf, ?_⟩⟩
    rw [e, List.map_nil, List.sum_nil, add_zero]
    exact mul_le_of_le_one_left (qnn hf) (pow_le_one₀ hu1 hu2)
  · have inner := add_chain (M := M) (fun b => I.normSq M Lb i b) (held I i J) (nn J hJ) float64Zero
      nonNegOrInf_zero
    refine ⟨nonNegOrInf_add_rn M hq inner.1, fun hf => ?_⟩
    obtain ⟨g1, g2, -, -, le2⟩ := add_lo M hq inner.1 hf
    have le1 := (inner.2 g2).2
    rw [z, zero_add] at le1
    refine ⟨g1, le_trans ?_ le2⟩
    have p1 : (1 - u) ^ ((bs I J).length + 1) ≤ (1 - u) * (1 - u) ^ (held I i J).length := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hu1 hu2 (by omega)
    have p2 : (1 - u) ^ ((bs I J).length + 1) ≤ 1 - u := by
      rw [pow_succ']
      exact mul_le_of_le_one_right hu1 (pow_le_one₀ hu1 hu2)
    rw [mul_add, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right p2 (qnn g1)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right p1 (vnn J hJ)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left le1 hu1
  · have e : held I i J = bs I J := by
      unfold held
      rw [List.filter_eq_self]
      intro b hb
      have h1 := (chain_mem hch b hb).2.2
      have h2 := hne b hb
      simp only [decide_eq_true_eq]
      omega
    have nn' : ∀ b ∈ bs I J, NonNegOrInf (I.normSq M Lb i b) := fun b hb =>
      nn J hJ b (e.symm ▸ hb)
    have all := add_chain (M := M) (fun b => I.normSq M Lb i b) (bs I J) nn' q hq
    refine ⟨all.1, fun hf => ?_⟩
    obtain ⟨g1, le1⟩ := all.2 hf
    refine ⟨g1, le_trans ?_ le1⟩
    rw [e]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hu1 hu2 (by omega)) ?_
    exact add_nonneg (qnn g1) (e ▸ vnn J hJ)

lemma f64_val {x : ℝ} (h : IsFloat64 x) : f64 x = .finite x h := dif_pos h

lemma isF_sumFactor : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  have e : (1 + (2 : ℝ) ^ (-30 : ℤ)) = ((2 ^ 30 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-30 : ℤ) := by
    push_cast; norm_num
  rw [e]
  exact isFloat64_dyadic _ _ (by norm_num) (by norm_num) (by norm_num)

lemma q_upper (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) :
    (I.q M Lb i).IsFin ∧ (1 - u) * ((I.q M Lb i).val * (1 + (2 : ℝ) ^ (-30 : ℤ))) ≤
      (4 : ℝ) ^ 90 + (2 : ℝ) ^ (-1075 : ℤ) := by
  have h := (C.hNR.2.2.2.2 i hi).1
  have SFv : sumFactor = .finite _ isF_sumFactor := f64_val isF_sumFactor
  have h4 : IsFloat64 ((4 : ℝ) ^ I.bits) := by
    have e : (4 : ℝ) ^ I.bits = ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (180 : ℤ) := by
      rw [C.hbits, show (180 : ℤ) = ((180 : ℕ) : ℤ) by rfl, zpow_natCast]
      norm_num
    rw [e]
    exact isFloat64_dyadic _ _ (by norm_num) (by norm_num) (by norm_num)
  have qnn := (q_lower C i hi).1
  have SFnn : NonNegOrInf sumFactor := by
    rw [SFv]
    refine nonNegOrInf_of_fin_nonneg trivial ?_
    change (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-30 : ℤ)
    positivity
  have pnn := nonNegOrInf_mul_rn M qnn SFnn
  rw [f64_val h4] at h
  have pf : (M.mul_rn (I.q M Lb i) sumFactor).IsFin ∧
      (M.mul_rn (I.q M Lb i) sumFactor).val ≤ (4 : ℝ) ^ I.bits := by
    have hn := pnn.1
    revert h hn
    cases M.mul_rn (I.q M Lb i) sumFactor with
    | finite v hv => exact fun h _ => ⟨trivial, h⟩
    | posInf => exact fun h _ => h.elim
    | negInf => exact fun _ hn => absurd rfl hn
    | nan => exact fun h _ => h.elim
  obtain ⟨g1, -, -, -, le1⟩ := mul_lo M qnn SFnn pf.1
  refine ⟨g1, ?_⟩
  have ev : sumFactor.val = 1 + (2 : ℝ) ^ (-30 : ℤ) := by rw [SFv]; rfl
  rw [ev] at le1
  have e4 : (4 : ℝ) ^ I.bits = (4 : ℝ) ^ 90 := by rw [C.hbits]
  have := pf.2
  rw [e4] at this
  linarith

lemma num_bound {X G q t T : ℝ} {L : ℕ} (ht : t = (2 : ℝ) ^ (-1075 : ℤ)) (hX : 0 ≤ X)
    (hT : T ≤ 2 ^ 23) (hL : L ≤ 2 ^ 22 + 2 ^ 18)
    (h1 : (1 - u) * X - T * t ≤ G) (h2 : (1 - u) ^ L * G ≤ q)
    (h3 : (1 - u) * (q * (1 + (2 : ℝ) ^ (-30 : ℤ))) ≤ (4 : ℝ) ^ 90 + t) : X ≤ (4 : ℝ) ^ 90 := by
  have hu1 : 0 ≤ 1 - u := by have := u_le; linarith
  have hu2 : 1 - u ≤ 1 := by have := u_pos; linarith
  set SF : ℝ := 1 + (2 : ℝ) ^ (-30 : ℤ) with hSF
  have SF0 : 0 ≤ SF := by positivity
  have SF2 : SF ≤ 2 := by
    have : (2 : ℝ) ^ (-30 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    linarith
  have t0 : 0 ≤ t := by rw [ht]; positivity
  set P := (1 - u) ^ (L + 1) with hP
  have P0 : 0 ≤ P := pow_nonneg hu1 _
  have P1 : P ≤ 1 := pow_le_one₀ hu1 hu2
  have a : P * ((1 - u) * X - T * t) ≤ (1 - u) * q := by
    have h := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu1 L)
    have h' := mul_le_mul_of_nonneg_left (le_trans h h2) hu1
    rw [hP, pow_succ', mul_assoc]
    exact h'
  have b : P * ((1 - u) * X - T * t) * SF ≤ (4 : ℝ) ^ 90 + t := by
    refine le_trans (mul_le_mul_of_nonneg_right a SF0) ?_
    rwa [mul_assoc]
  have c : (P * (1 - u) * SF) * X ≤ (4 : ℝ) ^ 90 + t + P * (T * t) * SF := by
    have e : (P * (1 - u) * SF) * X = P * ((1 - u) * X - T * t) * SF + P * (T * t) * SF := by ring
    rw [e]; linarith
  have d : P * (T * t) * SF ≤ 2 ^ 24 * t := by
    have h1' : P * (T * t) ≤ 2 ^ 23 * t := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT t0) P0) ?_
      exact mul_le_of_le_one_left (mul_nonneg (by positivity) t0) P1
    refine le_trans (mul_le_mul_of_nonneg_right h1' SF0) ?_
    refine le_trans (mul_le_mul_of_nonneg_left SF2 (mul_nonneg (by positivity) t0)) (le_of_eq ?_)
    ring
  have key : 1 + (2 : ℝ) ^ (-32 : ℤ) ≤ P * (1 - u) * SF := by
    have e : P * (1 - u) = (1 - u) ^ (L + 2) := by rw [hP, ← pow_succ]
    rw [e]
    have bern : 1 - ((L + 2 : ℕ) : ℝ) * u ≤ (1 - u) ^ (L + 2) := by
      have hu : u ≤ 1 := by linarith
      have h := one_add_mul_le_pow (a := -u) (by linarith) (L + 2)
      have e1 : (1 : ℝ) + ((L + 2 : ℕ) : ℝ) * -u = 1 - ((L + 2 : ℕ) : ℝ) * u := by ring
      have e2 : (1 : ℝ) + -u = 1 - u := by ring
      rwa [e1, e2] at h
    have hn : ((L + 2 : ℕ) : ℝ) ≤ 2 ^ 22 + 2 ^ 18 + 2 := by
      have : (L + 2 : ℕ) ≤ 2 ^ 22 + 2 ^ 18 + 2 := by omega
      exact_mod_cast this
    have h1 : 1 - (2 ^ 22 + 2 ^ 18 + 2) * u ≤ (1 - u) ^ (L + 2) := by
      refine le_trans ?_ bern
      have := mul_le_mul_of_nonneg_right hn u_pos.le
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 SF0)
    rw [hSF]
    unfold u
    norm_num
  have f : (1 + (2 : ℝ) ^ (-32 : ℤ)) * X ≤ (4 : ℝ) ^ 90 + 2 ^ 25 * t := by
    refine le_trans (mul_le_mul_of_nonneg_right key hX) (le_trans c ?_)
    have : (1 : ℝ) * t + 2 ^ 24 * t ≤ 2 ^ 25 * t := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) t0
    linarith
  have g : 2 ^ 25 * t ≤ (2 : ℝ) ^ (-32 : ℤ) * (4 : ℝ) ^ 90 := by
    have h1 : 2 ^ 25 * t ≤ 1 := by
      rw [ht, show ((2 : ℝ) ^ 25) = (2 : ℝ) ^ (25 : ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    refine le_trans h1 ?_
    norm_num
  have k0 : (0 : ℝ) < 1 + (2 : ℝ) ^ (-32 : ℤ) := by positivity
  have fin : (1 + (2 : ℝ) ^ (-32 : ℤ)) * X ≤ (1 + (2 : ℝ) ^ (-32 : ℤ)) * (4 : ℝ) ^ 90 := by
    rw [add_mul (1 : ℝ) ((2 : ℝ) ^ (-32 : ℤ)) ((4 : ℝ) ^ 90), one_mul]
    linarith
  exact le_of_mul_le_mul_left fin k0

lemma list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma chunks_split (C : Ctx M Lb I site) (f : ℕ → ℝ) : ∀ J ≤ I.nChunks,
    ∑ x ∈ Finset.range (min I.k (J * I.w)), f x =
      ∑ cq ∈ Finset.range J, ∑ x ∈ Finset.Ico (I.lo cq) (I.hi cq), f x
  | 0, _ => by simp
  | J + 1, hJ => by
    have S := C.sizes
    have hlh := lo_hi I S (show J < I.nChunks by omega)
    rw [Finset.sum_range_succ, ← chunks_split C f J (by omega)]
    have e1 : min I.k (J * I.w) = I.lo J := by
      have h1 := hlh.1
      have h2 := hlh.2.1
      unfold PackedInput.lo at h1 ⊢
      omega
    have e2 : min I.k ((J + 1) * I.w) = I.hi J := by
      unfold PackedInput.hi
      rw [Nat.add_mul, one_mul]
    rw [e1, e2, Finset.sum_range_add_sum_Ico _ hlh.1.le]

theorem row_norm (C : Ctx M Lb I site) (i : ℕ) (hi : i < I.n) :
    ∑ x ∈ Finset.range I.k, ‖entryValue I.cx ((I.F M Lb).entry i x)‖ ^ 2 ≤ 1 := by
  have S := C.sizes
  set f : ℕ → ℝ := fun x => ‖entryValue I.cx ((I.F M Lb).entry i x)‖ ^ 2 with hf
  set t : ℝ := (2 : ℝ) ^ (-1075 : ℤ) with ht
  have t0 : 0 ≤ t := by positivity
  have hu1 : 0 ≤ 1 - u := by have := u_le; linarith
  set X : ℝ := ∑ J ∈ Finset.range I.nChunks,
    ((held I i J).map fun b => (xn M Lb I i b).val ^ 2).sum with hX

  have row : ∑ x ∈ Finset.range I.k, f x ≤ ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 * X := by
    have hk : min I.k (I.nChunks * I.w) = I.k := min_eq_left (LapRnd123Total.nChunks_mul I S)
    have h := chunks_split C f I.nChunks (le_refl _)
    rw [hk] at h
    rw [h, hX, Finset.mul_sum]
    refine Finset.sum_le_sum fun J hJ => ?_
    rw [Finset.mem_range] at hJ
    have hlh := lo_hi I S hJ
    have hch := blocksOf_chain I.block S.block (I.hi J - I.lo J) (I.lo J) (I.hi J) hlh.1.le
    rw [chain_sum_Ico f _ _ _ hch]
    change ((bs I J).map fun b => ∑ x ∈ Finset.Ico b.1 b.2, f x).sum ≤ _
    have gen : ∀ l : List (ℕ × ℕ), (∀ b ∈ l, b ∈ bs I J) →
        (l.map fun b => ∑ x ∈ Finset.Ico b.1 b.2, f x).sum ≤
          ((2 : ℝ) ^ (-90 : ℤ)) ^ 2 *
            ((l.filter fun b => b.1 ≤ i).map fun b => (xn M Lb I i b).val ^ 2).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro h
        have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        have ha := block_norm C hJ a (h a List.mem_cons_self) i hi
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases c : a.1 ≤ i
        · rw [if_pos c] at ha
          rw [if_pos (by simpa using c), List.map_cons, List.sum_cons, mul_add]
          exact add_le_add ha ih'
        · rw [if_neg c] at ha
          rw [if_neg (by simpa using c)]
          calc (∑ x ∈ Finset.Ico a.1 a.2, f x) +
                (l.map fun b => ∑ x ∈ Finset.Ico b.1 b.2, f x).sum
              ≤ 0 + _ := add_le_add ha ih'
            _ = _ := zero_add _
    exact gen (bs I J) fun b hb => hb

  set T : ℝ := ∑ J ∈ Finset.range I.nChunks, ((held I i J).length : ℝ) with hT
  set G : ℝ := ∑ J ∈ Finset.range I.nChunks,
    ((held I i J).map fun b => (I.normSq M Lb i b).val).sum with hG
  obtain ⟨qf, qu⟩ := q_upper C i hi
  have ql := (q_lower C i hi).2 qf
  rw [list_range_sum, ← hG] at ql
  set L := ∑ J ∈ Finset.range I.nChunks, ((bs I J).length + 1) with hL
  change (1 - u) ^ L * G ≤ (I.q M Lb i).val at ql
  have hnc : I.nChunks * I.w ≤ I.k + I.w := by
    have h : I.nChunks * I.w ≤ I.k + I.w - 1 := Nat.div_mul_le_self _ _
    omega
  have Lb' : L ≤ 2 ^ 22 + 2 ^ 18 := by
    have h1 : L ≤ ∑ _J ∈ Finset.range I.nChunks, (I.w + 1) :=
      Finset.sum_le_sum fun J hJ => by
        have := bs_length C (Finset.mem_range.mp hJ)
        omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_add, mul_one] at h1
    have h2 := LapRnd123Total.nChunks_le I S
    have h3 := S.w1'
    have h4 := S.kn
    have h5 := S.n
    omega
  have Tb : T ≤ 2 ^ 23 := by
    have h1 : ∑ J ∈ Finset.range I.nChunks, (held I i J).length ≤ L := by
      refine Finset.sum_le_sum fun J _ => ?_
      have : (held I i J).length ≤ (bs I J).length := List.length_filter_le _ _
      omega
    have h2 : ∑ J ∈ Finset.range I.nChunks, (held I i J).length ≤ 2 ^ 23 := by omega
    rw [hT]
    exact_mod_cast h2
  have qf' : ∀ J < I.nChunks, ∀ b ∈ held I i J, (I.normSq M Lb i b).IsFin := by

    intro J hJ b hb
    obtain ⟨a, c⟩ := mem_held hb
    obtain ⟨xf, x0, x90, -⟩ := cand_spec C hJ b a i hi c
    have e : I.normSq M Lb i b = M.mul_rn (xn M Lb I i b) (xn M Lb I i b) := rfl
    rw [e]
    obtain ⟨xv, hxv, ex⟩ : ∃ v hv, xn M Lb I i b = .finite v hv := by
      revert xf
      cases xn M Lb I i b with
      | finite v hv => exact fun _ => ⟨v, hv, rfl⟩
      | posInf => exact fun h => h.elim
      | negInf => exact fun h => h.elim
      | nan => exact fun h => h.elim
    rw [ex] at x0 x90 ⊢
    change 0 ≤ xv at x0
    change xv ≤ 2 ^ 90 at x90
    have em : M.mul_rn (.finite xv hxv) (.finite xv hxv) =
        roundRNVal M.rn M.rn_mem (xv * xv) := by rw [M.mul_rn_eq]; rfl
    have hlt : |xv * xv| < omegaMax + LapRnd118A.tw 970 := by
      rw [abs_of_nonneg (mul_nonneg x0 x0)]
      have h1 : xv * xv ≤ 2 ^ 90 * 2 ^ 90 := mul_le_mul x90 x90 x0 (by positivity)
      have h2 : (2 : ℝ) ^ 90 * 2 ^ 90 = LapRnd118A.tw 180 := by
        unfold LapRnd118A.tw
        rw [show (180 : ℤ) = ((180 : ℕ) : ℤ) by rfl, zpow_natCast, ← pow_add]
      have h3 : LapRnd118A.tw 180 ≤ omegaMax := LapRnd123Asm.tw_le_omega (by norm_num)
      have h4 := LapRnd118A.tw_pos 970
      linarith
    obtain ⟨h, hr⟩ := LapRnd118A.round_fin M hlt
    rw [em, hr]
    trivial
  have low : (1 - u) * X - T * t ≤ G := by
    have each : ∀ J < I.nChunks,
        (1 - u) * ((held I i J).map fun b => (xn M Lb I i b).val ^ 2).sum -
          ((held I i J).length : ℝ) * t ≤
        ((held I i J).map fun b => (I.normSq M Lb i b).val).sum := by
      intro J hJ
      have gen : ∀ l : List (ℕ × ℕ), (∀ b ∈ l, b ∈ held I i J) →
          (1 - u) * (l.map fun b => (xn M Lb I i b).val ^ 2).sum - (l.length : ℝ) * t ≤
            (l.map fun b => (I.normSq M Lb i b).val).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
          intro h
          have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
          have ha := h a List.mem_cons_self
          obtain ⟨m1, m2⟩ := mem_held ha
          have h1 := (normSq_spec C hJ a m1 i hi m2).2 (qf' J hJ a ha)
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons]
          push_cast
          rw [mul_add, add_mul, one_mul]
          linarith
      exact gen _ fun b hb => hb
    rw [hX, hT, hG, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun J hJ => each J (Finset.mem_range.mp hJ)
  have X0 : 0 ≤ X := by
    refine Finset.sum_nonneg fun J _ => List.sum_nonneg fun y hy => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp hy
    exact sq_nonneg _
  have Xb : X ≤ (4 : ℝ) ^ 90 := num_bound ht X0 Tb Lb' low ql qu
  refine le_trans row (le_trans (mul_le_mul_of_nonneg_left Xb (sq_nonneg _)) (le_of_eq ?_))
  norm_num

end NSOrbit.LapRnd123Norm
