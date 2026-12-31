import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd103Main
import NSOrbit.Proofs.LapRnd121Hist
import NSOrbit.Proofs.LapRnd121Sums

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd2aB
open NSOrbit.LapRnd121Sums NSOrbit.LapRnd121Hist

namespace NSOrbit.LapRnd121Entry

def cz (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

lemma chain_unique : ∀ {l lo hi}, Chain l lo hi → ∀ b ∈ l, ∀ b' ∈ l, ∀ x : ℕ,
    b.1 ≤ x → x < b.2 → b'.1 ≤ x → x < b'.2 → b = b'
  | [], _, _, _, b, hb, _, _, _, _, _, _, _ => by simp at hb
  | a :: l, lo, hi, h, b, hb, b', hb', x, h1, h2, h3, h4 => by
    rcases List.mem_cons.mp hb with e | hb <;> rcases List.mem_cons.mp hb' with e' | hb'
    · rw [e, e']
    · have := (chain_mem h.2.2 b' hb').1
      rw [e] at h2; omega
    · have := (chain_mem h.2.2 b hb).1
      rw [e'] at h4; omega
    · exact chain_unique h.2.2 b hb b' hb' x h1 h2 h3 h4

lemma cz_val (cx : Bool) (X : PairMat) (a p q : ℕ) (n : ℕ → ℤ)
    (h : ∀ s < (q - p) * nParts cx, (n s : ℝ) * (2 : ℝ) ^ (-90 : ℤ) =
      (X.hi a (p + s / nParts cx) (s % nParts cx)).val +
        (X.lo a (p + s / nParts cx) (s % nParts cx)).val)
    (t : ℕ) (ht : t < q - p) :
    cz (intEntry cx n t) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) = entryValue cx (X.entry a (p + t)) := by
  cases cx
  · have h0 := h t (by simpa [nParts] using ht)
    have e1 : t / nParts false = t := by simp [nParts]
    have e2 : t % nParts false = 0 := by simp [nParts, Nat.mod_one]
    rw [e1, e2] at h0
    apply Complex.ext
    · rw [Complex.re_mul_ofReal]
      exact h0
    · rw [Complex.im_mul_ofReal]
      simp [cz, intEntry, entryValue]
  · have h0 := h (2 * t) (by simp [nParts]; omega)
    have h1 := h (2 * t + 1) (by simp [nParts]; omega)
    have e1 : (2 * t) / nParts true = t := by simp [nParts]
    have e2 : (2 * t) % nParts true = 0 := by simp [nParts]
    have e3 : (2 * t + 1) / nParts true = t := by simp [nParts]; omega
    have e4 : (2 * t + 1) % nParts true = 1 := by simp [nParts]
    rw [e1, e2] at h0
    rw [e3, e4] at h1
    apply Complex.ext
    · rw [Complex.re_mul_ofReal]
      exact h0
    · rw [Complex.im_mul_ofReal]
      exact h1

section
variable (M : ArithModel) (Lb : ArithLibsV5) (E : Elim)

lemma read_val (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (F : PairMat) (a p q : ℕ)
    (cj : Bool)
    (hNR : ToIntegersNoReport M Lb (pieceRow E.cx F a p q) E.bits (some E.bits))
    (hrest : fEq (E.readInts M Lb F a p q cj).rest float64Zero) (t : ℕ) (ht : t < q - p) :
    cz (intEntry E.cx (E.readInts M Lb F a p q cj).n t) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
      entryValue E.cx (F.entry a (p + t)) := by
  have h := rnd_102 M Lb (pieceRow E.cx F a p q) 90 (some 90) false cj hO (Or.inl rfl)
    (by rw [hbits] at hNR; exact hNR)
  dsimp only at h
  have e : E.readInts M Lb F a p q cj =
      toIntegers M Lb (pieceRow E.cx F a p q) 90 (some 90) false cj := by
    unfold Elim.readInts
    rw [hbits]; rfl
  rw [← e] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hex, -, -, -⟩ := h
  have hr : (E.readInts M Lb F a p q cj).restBefore.val = 0 := by
    have h1 : (E.readInts M Lb F a p q cj).rest =
        (E.readInts M Lb F a p q cj).restBefore := by rw [e]; rfl
    rw [h1] at hrest
    revert hrest
    cases (E.readInts M Lb F a p q cj).restBefore <;> intro hrest
    · exact hrest
    · rfl
    · rfl
    · rfl
  refine cz_val E.cx F a p q _ (fun s hs => ?_) t ht
  have h2 := hex hr s hs
  have h3 : (pieceRow E.cx F a p q).ex (rowExpOf M 90 (rowNorm M Lb (pieceRow E.cx F a p q))
      (some 90)) s = 90 := by
    show (90 : ℤ) + (pieceRow E.cx F a p q).shift s = 90
    simp [Row.shift, pieceRow]
  rw [h3] at h2
  rw [h2, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num
  rfl

lemma cand_val (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (i p q : ℕ)
    (hNR : ToIntegersNoReport M Lb (pieceRow E.cx E.cand i p q) E.bits (some E.bits))
    (s : ℕ) (hs : s < (q - p) * nParts E.cx) :
    ((E.candInts M Lb i p q).n s : ℝ) * (2 : ℝ) ^ (-90 : ℤ) =
      ((E.candInts M Lb i p q).outHi s).val + ((E.candInts M Lb i p q).outLo s).val := by
  have h := rnd_103 M Lb (pieceRow E.cx E.cand i p q) 90 (some 90) false hO (Or.inl rfl)
    (by rw [hbits] at hNR; exact hNR)
  dsimp only at h
  have e : E.candInts M Lb i p q =
      toIntegers M Lb (pieceRow E.cx E.cand i p q) 90 (some 90) true false := by
    unfold Elim.candInts
    rw [hbits]; rfl
  rw [← e] at h
  obtain ⟨h1, -⟩ := h
  have h2 := (h1 s hs).2.2
  have h3 : (pieceRow E.cx E.cand i p q).ex (E.candInts M Lb i p q).rowExp s = 90 := by
    have : (E.candInts M Lb i p q).rowExp = 90 := by rw [e]; rfl
    rw [this]
    show (90 : ℤ) + (pieceRow E.cx E.cand i p q).shift s = 90
    simp [Row.shift, pieceRow]
  rw [h3] at h2
  exact h2.symm

lemma chain_split : ∀ {l1 l2 : List (ℕ × ℕ)} {a c : ℕ}, Chain (l1 ++ l2) a c →
    ∃ m, Chain l1 a m ∧ Chain l2 m c
  | [], _, a, _, h => ⟨a, rfl, h⟩
  | _ :: _, _, _, _, h => by
    obtain ⟨m, h1, h2⟩ := chain_split h.2.2
    exact ⟨m, ⟨h.1, h.2.1, h1⟩, h2⟩

lemma blockOf_spec (hcut : E.cut = cutFC) (hb : 0 < E.block) (k j : ℕ) (hj : j < k) :
    ∃ pre, piecesOf E.cut E.block (k - 0) 0 k j = pre ++ [E.blockOf 0 k j] ∧
      Chain (pre ++ [E.blockOf 0 k j]) 0 (E.blockOf 0 k j).2 ∧
      (E.blockOf 0 k j).1 ≤ j ∧ j < (E.blockOf 0 k j).2 ∧ (E.blockOf 0 k j).2 ≤ k ∧
      E.blockOf 0 k j ∈ blocksOf E.block (k - 0) 0 k := by
  obtain ⟨pre, b, e, ch, h1, h2, h3, h4⟩ :=
    pieces_spec E.block hb (k - 0) 0 k j (Nat.zero_le _) hj (le_refl _)
  have eb : E.blockOf 0 k j = b := by
    unfold Elim.blockOf
    rw [hcut, e, List.getLast?_concat]
    rfl
  rw [eb, hcut]
  exact ⟨pre, e, ch, h1, h2, h3, h4⟩

lemma blockOf_same (hcut : E.cut = cutFC) (hb : 0 < E.block) (k j c : ℕ) (hj : j < k) (hc : c < k)
    (h1 : (E.blockOf 0 k j).1 ≤ c) (h2 : c < (E.blockOf 0 k j).2) :
    E.blockOf 0 k c = E.blockOf 0 k j := by
  obtain ⟨_, -, -, -, -, -, hm⟩ := blockOf_spec E hcut hb k j hj
  obtain ⟨_, -, -, a1, a2, -, hm'⟩ := blockOf_spec E hcut hb k c hc
  exact chain_unique (blocksOf_chain E.block hb (k - 0) 0 k (Nat.zero_le _)) _ hm' _ hm c a1 a2 h1 h2

lemma blockOf_after (hcut : E.cut = cutFC) (hb : 0 < E.block) (k j c : ℕ) (hj : j < k) (hc : c < k)
    (h : (E.blockOf 0 k j).2 ≤ c) : (E.blockOf 0 k j).2 ≤ (E.blockOf 0 k c).1 := by
  obtain ⟨_, -, -, b1, b2, -, hm⟩ := blockOf_spec E hcut hb k j hj
  obtain ⟨_, -, -, a1, a2, -, hm'⟩ := blockOf_spec E hcut hb k c hc
  by_contra hlt
  have e := chain_unique (blocksOf_chain E.block hb (k - 0) 0 k (Nat.zero_le _)) _ hm' _ hm
    (max (E.blockOf 0 k j).1 (E.blockOf 0 k c).1) (le_max_right _ _) (by omega) (le_max_left _ _)
    (by omega)
  rw [e] at a2
  omega

lemma factor_zero (k i c : ℕ) (h : i < (E.blockOf 0 k c).1) :
    entryValue E.cx ((E.factorWords M Lb 0 k).entry i c) = 0 := by
  have e : (E.factorWords M Lb 0 k).entry i c = fun _ => (float64Zero, float64Zero) := by
    funext part
    unfold Elim.factorWords PairMat.entry
    simp only [if_pos h]
  rw [e]
  have h0 : (float64Zero : Float64Val).val = 0 := rfl
  apply Complex.ext
  · simp [entryValue, h0]
  · simp [entryValue, h0]

lemma factor_block (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hcut : E.cut = cutFC)
    (hb : 0 < E.block) (k i j : ℕ) (hj : j < k) (hi : (E.blockOf 0 k j).1 ≤ i)
    (hNR : ToIntegersNoReport M Lb
      (pieceRow E.cx E.cand i (E.blockOf 0 k j).1 (E.blockOf 0 k j).2) E.bits (some E.bits))
    (t : ℕ) (ht : t < (E.blockOf 0 k j).2 - (E.blockOf 0 k j).1) :
    cz (intEntry E.cx (E.candInts M Lb i (E.blockOf 0 k j).1 (E.blockOf 0 k j).2).n t) *
        (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
      entryValue E.cx ((E.factorWords M Lb 0 k).entry i ((E.blockOf 0 k j).1 + t)) := by
  obtain ⟨_, -, -, -, -, hk, -⟩ := blockOf_spec E hcut hb k j hj
  refine cz_val E.cx (E.factorWords M Lb 0 k) i (E.blockOf 0 k j).1 (E.blockOf 0 k j).2 _
    (fun s hs => ?_) t ht
  have hn : 0 < nParts E.cx := by unfold nParts; split_ifs <;> omega
  have hsd : s / nParts E.cx < (E.blockOf 0 k j).2 - (E.blockOf 0 k j).1 :=
    (Nat.div_lt_iff_lt_mul hn).mpr hs
  set col := (E.blockOf 0 k j).1 + s / nParts E.cx with hcol
  have hc2 : col < (E.blockOf 0 k j).2 := Nat.lt_sub_iff_add_lt'.mp hsd
  have hsame : E.blockOf 0 k col = E.blockOf 0 k j :=
    blockOf_same E hcut hb k j col hj (lt_of_lt_of_le hc2 hk) (Nat.le_add_right _ _) hc2
  have hidx : (col - (E.blockOf 0 k j).1) * nParts E.cx + s % nParts E.cx = s := by
    rw [hcol, Nat.add_sub_cancel_left, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have ehi : (E.factorWords M Lb 0 k).hi i col (s % nParts E.cx) =
      (E.candInts M Lb i (E.blockOf 0 k j).1 (E.blockOf 0 k j).2).outHi s := by
    unfold Elim.factorWords
    simp only [hsame, if_neg (not_lt.mpr hi), hidx]
  have elo : (E.factorWords M Lb 0 k).lo i col (s % nParts E.cx) =
      (E.candInts M Lb i (E.blockOf 0 k j).1 (E.blockOf 0 k j).2).outLo s := by
    unfold Elim.factorWords
    simp only [hsame, if_neg (not_lt.mpr hi), hidx]
  rw [ehi, elo]
  exact cand_val M Lb E hO hbits i _ _ hNR s hs

noncomputable def sg (neg : List ℕ) (c : ℕ) : ℝ := if c ∈ neg then -1 else 1

noncomputable def zp (E : Elim) (F : PairMat) (i j : ℕ) (pq : ℕ × ℕ) : ℂ :=
  ∑ c ∈ Finset.Ico pq.1 pq.2, ((sg E.neg c : ℝ) : ℂ) * entryValue E.cx (F.entry i c) *
    conj (entryValue E.cx (F.entry j c))

lemma zDot_eq (F : PairMat) (i j p q : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ t < q - p, cz (intEntry E.cx a t) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
      entryValue E.cx (F.entry i (p + t)))
    (hb : ∀ t < q - p, cz (intEntry E.cx b t) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
      entryValue E.cx (F.entry j (p + t))) :
    zDot E.cx E.neg p (q - p) a b = zp E F i j (p, q) := by
  unfold zDot zp
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [← ha t ht, ← hb t ht, map_mul, Complex.conj_ofReal]
  have e : (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have h1 : (⟨((intEntry E.cx a t).1 : ℝ), ((intEntry E.cx a t).2 : ℝ)⟩ : ℂ) =
      cz (intEntry E.cx a t) := rfl
  have h2 : (⟨((intEntryConj E.cx E.cx b t).1 : ℝ), ((intEntryConj E.cx E.cx b t).2 : ℝ)⟩ : ℂ) =
      conj (cz (intEntry E.cx b t)) := by
    cases E.cx
    · apply Complex.ext <;> simp [cz, intEntry, intEntryConj]
    · apply Complex.ext <;> simp [cz, intEntry, intEntryConj]
  rw [h1, h2, ← e]
  unfold sg
  ring

structure PlanOK (P : ModuliPlan) (cx : Bool) : Prop where
  tests : P.Tests
  kinds : P.KindsOK
  cplx : P.cplx = cx
  bits : P.bits = 180

lemma sub_piece (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (F : PairMat) (i j : ℕ) (V : PairEntry) (pq : ℕ × ℕ) (t : ℕ) (ht : t ≤ 2 ^ 24)
    (hV : StateOK E.cx t V) (hNR : E.SubtractNoReport M Lb F i j V pq) :
    Step E.cx V (E.subtractPiece M Lb F i j V pq) (zp E F i j pq) := by
  unfold Elim.SubtractNoReport at hNR
  dsimp only at hNR
  obtain ⟨n1, r1, n2, r2, hf⟩ := hNR
  have hA := read_val M Lb E hO hbits F i pq.1 pq.2 false n1 r1
  have hB := read_val M Lb E hO hbits F j pq.1 pq.2 E.cx n2 r2
  have eA : E.readInts M Lb F i pq.1 pq.2 false =
      toIntegers M Lb (pieceRow E.cx F i pq.1 pq.2) 90 (some 90) false false := by
    unfold Elim.readInts; rw [hbits]; rfl
  have eB : E.readInts M Lb F j pq.1 pq.2 E.cx =
      toIntegers M Lb (pieceRow E.cx F j pq.1 pq.2) 90 (some 90) false E.cx := by
    unfold Elim.readInts; rw [hbits]; rfl
  have h := sub_step M Lb E.plan E.cx false (pieceRow E.cx F i pq.1 pq.2)
    (pieceRow E.cx F j pq.1 pq.2) (pq.2 - pq.1) pq.1 E.neg V t hO hP.tests hP.kinds hP.cplx hP.bits
    rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) (by rw [hbits] at n1; exact n1)
    (by rw [hbits] at n2; exact n2) hV ht _ _ eA eB hf
  rw [zDot_eq E F i j pq.1 pq.2 _ _ hA hB] at h
  exact h

lemma res_step (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (hcut : E.cut = cutFC) (hb : 0 < E.block) (hla : E.leftAgain = false)
    (V : ℕ → ℕ → PairEntry) (k i j : ℕ) (hj : j < k) (hji : j ≤ i) (t : ℕ) (ht : t ≤ 2 ^ 24)
    (hV : StateOK E.cx t (V i j))
    (n1 : ToIntegersNoReport M Lb
      (pieceRow E.cx E.cand i (E.blockOf 0 k j).1 (E.blockOf 0 k j).2) E.bits (some E.bits))
    (n2 : ToIntegersNoReport M Lb
      (pieceRow E.cx (E.factorWords M Lb 0 k) j (E.blockOf 0 k j).1 (E.blockOf 0 k j).2)
      E.bits (some E.bits))
    (r2 : fEq (E.readInts M Lb (E.factorWords M Lb 0 k) j (E.blockOf 0 k j).1
      (E.blockOf 0 k j).2 E.cx).rest float64Zero)
    (hf : ∀ c < nParts E.cx, ¬ (E.residualEntry M Lb V 0 k i j c).fail) :
    Step E.cx (V i j)
      (fun c => ((E.residualEntry M Lb V 0 k i j c).outHi, (E.residualEntry M Lb V 0 k i j c).outLo))
      (zp E (E.factorWords M Lb 0 k) i j (E.blockOf 0 k j)) := by
  obtain ⟨_, -, -, hb1, -, -, -⟩ := blockOf_spec E hcut hb k j hj
  have hA := factor_block M Lb E hO hbits hcut hb k i j hj (le_trans hb1 hji) n1
  have hB := read_val M Lb E hO hbits (E.factorWords M Lb 0 k) j (E.blockOf 0 k j).1
    (E.blockOf 0 k j).2 E.cx n2 r2
  set F := E.factorWords M Lb 0 k with hF
  set b := E.blockOf 0 k j with hbl
  have eA : E.candInts M Lb i b.1 b.2 =
      toIntegers M Lb (pieceRow E.cx E.cand i b.1 b.2) 90 (some 90) true false := by
    unfold Elim.candInts; rw [hbits]; rfl
  have eB : E.readInts M Lb F j b.1 b.2 E.cx =
      toIntegers M Lb (pieceRow E.cx F j b.1 b.2) 90 (some 90) false E.cx := by
    unfold Elim.readInts; rw [hbits]; rfl
  have er : ∀ c, E.residualEntry M Lb V 0 k i j c =
      productOfIntegers M Lb E.plan (E.candInts M Lb i b.1 b.2) (E.readInts M Lb F j b.1 b.2 E.cx)
        ((E.candInts M Lb i b.1 b.2).residues E.plan)
        (negateColumns E.neg b.1 (E.readInts M Lb F j b.1 b.2 E.cx).inner
          ((E.readInts M Lb F j b.1 b.2 E.cx).residues E.plan)) float64One.neg (V i j) c := by
    intro c
    unfold Elim.residualEntry
    dsimp only
    rw [if_neg (by rw [hla]; simp)]
    rfl
  have hf' : ∀ c < nParts E.cx, ¬ (productOfIntegers M Lb E.plan (E.candInts M Lb i b.1 b.2)
      (E.readInts M Lb F j b.1 b.2 E.cx) ((E.candInts M Lb i b.1 b.2).residues E.plan)
      (negateColumns E.neg b.1 (E.readInts M Lb F j b.1 b.2 E.cx).inner
        ((E.readInts M Lb F j b.1 b.2 E.cx).residues E.plan)) float64One.neg (V i j) c).fail :=
    fun c hc => by rw [← er]; exact hf c hc
  have h := sub_step M Lb E.plan E.cx true (pieceRow E.cx E.cand i b.1 b.2)
    (pieceRow E.cx F j b.1 b.2) (b.2 - b.1) b.1 E.neg (V i j) t hO hP.tests hP.kinds hP.cplx hP.bits
    rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) (by rw [hbits] at n1; exact n1)
    (by rw [hbits] at n2; exact n2) hV ht _ _ eA eB hf'
  rw [zDot_eq E F i j b.1 b.2 _ _ hA hB] at h
  have e : (fun c => ((E.residualEntry M Lb V 0 k i j c).outHi,
      (E.residualEntry M Lb V 0 k i j c).outLo)) =
      fun c =>
        let o := productOfIntegers M Lb E.plan (E.candInts M Lb i b.1 b.2)
          (E.readInts M Lb F j b.1 b.2 E.cx) ((E.candInts M Lb i b.1 b.2).residues E.plan)
          (negateColumns E.neg b.1 (E.readInts M Lb F j b.1 b.2 E.cx).inner
            ((E.readInts M Lb F j b.1 b.2 E.cx).residues E.plan)) float64One.neg (V i j) c
        (o.outHi, o.outLo) := by
    funext c
    rw [er c]
  rw [e]
  exact h

noncomputable def hb (R : ℕ) (b0 : ℝ) : ℝ :=
  (5 / 4 : ℝ) * u ^ 2 * ((R : ℝ) * b0 + (R : ℝ) * ((R : ℝ) + 1) / 2)

noncomputable def b0 (cx : Bool) (V : PairEntry) : ℝ :=
  ∑ c ∈ Finset.range (nParts cx), (|(V c).1.val| + |(V c).2.val|)

lemma pnr_split (F : PairMat) (i j : ℕ) : ∀ (l1 : List (ℕ × ℕ)) (pq : ℕ × ℕ)
    (l2 : List (ℕ × ℕ)) (V : PairEntry), E.PiecesNoReport M Lb F i j V (l1 ++ pq :: l2) →
    E.SubtractNoReport M Lb F i j (l1.foldl (fun V pq => E.subtractPiece M Lb F i j V pq) V) pq
  | [], _, _, _, h => h.1
  | _ :: l1, pq, l2, _, h => pnr_split F i j l1 pq l2 _ h.2

lemma entry_R (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (F : PairMat) (i j k : ℕ) (V : PairEntry) (l : List (ℕ × ℕ)) (hch : Chain l 0 k)
    (hl1 : 1 ≤ l.length) (hl : l.length ≤ 2 ^ 24)
    (h0 : ∀ c < nParts E.cx, (V c).1.IsFin ∧ (V c).2.IsFin ∧
      |(V c).1.val| + |(V c).2.val| ≤ omegaMax)
    (hNR : E.PiecesNoReport M Lb F i j V l) :
    ‖entryValue E.cx (E.afterPieces M Lb F i j V l) -
        (entryValue E.cx V - ∑ c ∈ Finset.range k, ((sg E.neg c : ℝ) : ℂ) *
          entryValue E.cx (F.entry i c) * conj (entryValue E.cx (F.entry j c)))‖ ≤
      hb l.length (b0 E.cx V) := by
  have h := history_list E.cx l (fun V pq => E.subtractPiece M Lb F i j V pq) (zp E F i j) V hl1 hl
    h0 (fun pre pq post e hs => by
      refine sub_piece M Lb E hO hbits hP F i j _ pq pre.length ?_ hs ?_
      · have : pre.length ≤ l.length := by rw [e, List.length_append]; omega
        omega
      · rw [e] at hNR
        exact pnr_split M Lb E F i j pre pq post V hNR)
  have hs : (l.map (zp E F i j)).sum = ∑ c ∈ Finset.range k, ((sg E.neg c : ℝ) : ℂ) *
      entryValue E.cx (F.entry i c) * conj (entryValue E.cx (F.entry j c)) := by
    rw [Finset.range_eq_Ico]
    exact chain_sum _ hch
  rw [hs] at h
  exact h.1

lemma residualEntry_const (V : ℕ → ℕ → PairEntry) (k i j c : ℕ) :
    E.residualEntry M Lb V 0 k i j c = E.residualEntry M Lb (fun _ _ => V i j) 0 k i j c := by
  unfold Elim.residualEntry
  rfl

noncomputable def resPair (i j k : ℕ) (W : PairEntry) : PairEntry := fun c =>
  ((E.residualEntry M Lb (fun _ _ => W) 0 k i j c).outHi,
    (E.residualEntry M Lb (fun _ _ => W) 0 k i j c).outLo)

noncomputable def fstep (i j k : ℕ) (bl : ℕ × ℕ) (W : PairEntry) (pq : ℕ × ℕ) : PairEntry :=
  if pq = bl then resPair M Lb E i j k W
  else E.subtractPiece M Lb (E.factorWords M Lb 0 k) i j W pq

lemma fstep_ne (i j k : ℕ) (bl pq : ℕ × ℕ) (W : PairEntry) (h : pq ≠ bl) :
    fstep M Lb E i j k bl W pq = E.subtractPiece M Lb (E.factorWords M Lb 0 k) i j W pq := by
  unfold fstep; rw [if_neg h]

lemma fstep_eq (i j k : ℕ) (bl : ℕ × ℕ) (W : PairEntry) :
    fstep M Lb E i j k bl W bl = resPair M Lb E i j k W := by
  unfold fstep; rw [if_pos rfl]

lemma fstep_fold (i j k : ℕ) (bl : ℕ × ℕ) : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p ≠ bl) →
    ∀ W, l.foldl (fstep M Lb E i j k bl) W =
      l.foldl (fun V pq => E.subtractPiece M Lb (E.factorWords M Lb 0 k) i j V pq) W := by
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons a l ih =>
    intro h W
    rw [List.foldl_cons, List.foldl_cons, fstep_ne M Lb E i j k bl a W (h a (by simp))]
    exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) _

lemma norm_le_words (cx : Bool) (P : PairEntry) (w : ℕ → Float64Val)
    (h : ∀ c < nParts cx, |(P c).2.val| ≤ u * |(P c).1.val|) (hw : ∀ c, w c = (P c).1) :
    ‖entryValue cx P‖ ≤ (1 + u) * ∑ c ∈ Finset.range (nParts cx), |(w c).val| := by
  have hc : ∀ c < nParts cx, |(P c).1.val + (P c).2.val| ≤ (1 + u) * |(w c).val| := by
    intro c hc
    rw [hw]
    linarith only [h c hc, abs_add_le (P c).1.val (P c).2.val]
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  cases cx
  · have e1 : nParts false = 1 := rfl
    rw [e1, Finset.sum_range_one]
    simpa [entryValue] using hc 0 (by decide)
  · have e1 : nParts true = 2 := rfl
    rw [e1, Finset.sum_range_succ, Finset.sum_range_one, mul_add]
    simpa [entryValue] using add_le_add (hc 0 (by decide)) (hc 1 (by decide))

lemma entry_hstep (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (hcut : E.cut = cutFC) (hbl : 0 < E.block) (hla : E.leftAgain = false)
    (V0 : PairMat) (k i j : ℕ) (hj : j < k) (hji : j ≤ i) (pre : List (ℕ × ℕ))
    (hne : ∀ p ∈ pre, p ≠ E.blockOf 0 k j)
    (hlen : (pre ++ [E.blockOf 0 k j]).length ≤ 2 ^ 24)
    (hbefore : E.beforeEntry M Lb V0 0 k i j =
      pre.foldl (fun V pq => E.subtractPiece M Lb (E.factorWords M Lb 0 k) i j V pq)
        (V0.entry i j))
    (hpnr : E.PiecesNoReport M Lb (E.factorWords M Lb 0 k) i j (V0.entry i j) pre)
    (n1 : ToIntegersNoReport M Lb
      (pieceRow E.cx E.cand i (E.blockOf 0 k j).1 (E.blockOf 0 k j).2) E.bits (some E.bits))
    (n2 : ToIntegersNoReport M Lb
      (pieceRow E.cx (E.factorWords M Lb 0 k) j (E.blockOf 0 k j).1 (E.blockOf 0 k j).2)
      E.bits (some E.bits))
    (r2 : fEq (E.readInts M Lb (E.factorWords M Lb 0 k) j (E.blockOf 0 k j).1
      (E.blockOf 0 k j).2 E.cx).rest float64Zero)
    (hf : ∀ c < nParts E.cx, ¬ (E.residualEntry M Lb
      (fun _ _ => E.beforeEntry M Lb V0 0 k i j) 0 k i j c).fail)
    (pre' : List (ℕ × ℕ)) (pq : ℕ × ℕ) (post : List (ℕ × ℕ))
    (e : pre ++ [E.blockOf 0 k j] = pre' ++ pq :: post)
    (hs : StateOK E.cx pre'.length
      (pre'.foldl (fstep M Lb E i j k (E.blockOf 0 k j)) (V0.entry i j))) :
    Step E.cx (pre'.foldl (fstep M Lb E i j k (E.blockOf 0 k j)) (V0.entry i j))
      (fstep M Lb E i j k (E.blockOf 0 k j)
        (pre'.foldl (fstep M Lb E i j k (E.blockOf 0 k j)) (V0.entry i j)) pq)
      (zp E (E.factorWords M Lb 0 k) i j pq) := by
  have hlen' : pre'.length ≤ 2 ^ 24 := by
    have : pre'.length ≤ (pre ++ [E.blockOf 0 k j]).length := by
      rw [e, List.length_append]; omega
    omega
  rcases List.eq_nil_or_concat post with hpost | ⟨post', last, hpost⟩
  · subst hpost
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    have epq : pq = E.blockOf 0 k j := (List.singleton_inj.mp e2).symm
    subst e1
    rw [fstep_fold M Lb E i j k _ pre hne, ← hbefore] at hs ⊢
    rw [epq, fstep_eq]
    exact res_step M Lb E hO hbits hP hcut hbl hla (fun _ _ => E.beforeEntry M Lb V0 0 k i j)
      k i j hj hji _ hlen' hs n1 n2 r2 hf
  · rw [List.concat_eq_append] at hpost
    have e' : pre ++ [E.blockOf 0 k j] = (pre' ++ pq :: post') ++ [last] := by
      rw [e, hpost]; simp
    obtain ⟨e1, -⟩ := List.append_inj' e' rfl
    have hpq : pq ∈ pre := by rw [e1]; simp
    have hsub : ∀ p ∈ pre', p ∈ pre := fun p hp => by
      rw [e1]; exact List.mem_append_left _ hp
    have hne' : ∀ p ∈ pre', p ≠ E.blockOf 0 k j := fun p hp => hne p (hsub p hp)
    rw [fstep_fold M Lb E i j k _ pre' hne'] at hs ⊢
    rw [fstep_ne M Lb E i j k _ pq _ (hne pq hpq)]
    refine sub_piece M Lb E hO hbits hP _ i j _ pq pre'.length hlen' hs ?_
    rw [e1] at hpnr
    exact pnr_split M Lb E _ i j pre' pq post' (V0.entry i j) hpnr

lemma entry_sum (hcut : E.cut = cutFC) (hbl : 0 < E.block) (k i j : ℕ) (hj : j < k)
    (pre : List (ℕ × ℕ))
    (ch : Chain (pre ++ [E.blockOf 0 k j]) 0 (E.blockOf 0 k j).2)
    (hbk : (E.blockOf 0 k j).2 ≤ k) (hb2 : j < (E.blockOf 0 k j).2) :
    ((pre ++ [E.blockOf 0 k j]).map (zp E (E.factorWords M Lb 0 k) i j)).sum =
      ∑ c ∈ Finset.range k, ((sg E.neg c : ℝ) : ℂ) *
        entryValue E.cx ((E.factorWords M Lb 0 k).entry i c) *
        conj (entryValue E.cx ((E.factorWords M Lb 0 k).entry j c)) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (E.blockOf 0 k j).2) hbk]
  have h2 : ∑ c ∈ Finset.Ico (E.blockOf 0 k j).2 k, ((sg E.neg c : ℝ) : ℂ) *
      entryValue E.cx ((E.factorWords M Lb 0 k).entry i c) *
      conj (entryValue E.cx ((E.factorWords M Lb 0 k).entry j c)) = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_Ico] at hc
    have h3 := blockOf_after E hcut hbl k j c hj hc.2 hc.1
    have h4 : entryValue E.cx ((E.factorWords M Lb 0 k).entry j c) = 0 :=
      factor_zero M Lb E k j c (by omega)
    rw [h4, map_zero, mul_zero]
  rw [h2, add_zero]
  exact chain_sum _ ch

lemma entry_P (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (hcut : E.cut = cutFC) (hbl : 0 < E.block) (hla : E.leftAgain = false)
    (V0 : PairMat) (k i j : ℕ) (hj : j < k) (hji : j ≤ i)
    (hl : (piecesOf E.cut E.block (k - 0) 0 k j).length ≤ 2 ^ 24)
    (h0 : ∀ c < nParts E.cx, ((V0.entry i j) c).1.IsFin ∧ ((V0.entry i j) c).2.IsFin ∧
      |((V0.entry i j) c).1.val| + |((V0.entry i j) c).2.val| ≤ omegaMax)
    (hNR : E.EntryNoReport M Lb V0 0 k i j) :
    ‖entryValue E.cx (V0.entry i j) - ∑ c ∈ Finset.range k, ((sg E.neg c : ℝ) : ℂ) *
        entryValue E.cx ((E.factorWords M Lb 0 k).entry i c) *
        conj (entryValue E.cx ((E.factorWords M Lb 0 k).entry j c))‖ ≤
      (1 + u) * (∑ c ∈ Finset.range (nParts E.cx),
        |(E.residualWord M Lb (fun i j => E.beforeEntry M Lb V0 0 k i j) 0 k i j c).val|) +
      hb (piecesOf E.cut E.block (k - 0) 0 k j).length (b0 E.cx (V0.entry i j)) := by
  unfold Elim.EntryNoReport Elim.EntryNoReportAt at hNR
  dsimp only at hNR
  obtain ⟨hpnr, n1, n2, r2, hf⟩ := hNR
  obtain ⟨pre, epre, ch, hb1, hb2, hbk, -⟩ := blockOf_spec E hcut hbl k j hj
  have hbefore : E.beforeEntry M Lb V0 0 k i j =
      pre.foldl (fun V pq => E.subtractPiece M Lb (E.factorWords M Lb 0 k) i j V pq)
        (V0.entry i j) := by
    unfold Elim.beforeEntry Elim.afterPieces
    rw [epre, List.dropLast_concat]
  have hf' : ∀ c < nParts E.cx, ¬ (E.residualEntry M Lb
      (fun _ _ => E.beforeEntry M Lb V0 0 k i j) 0 k i j c).fail := fun c hc => by
    rw [← residualEntry_const M Lb E (fun i j => E.beforeEntry M Lb V0 0 k i j) k i j c]
    exact hf c hc
  rw [epre, List.dropLast_concat] at hpnr
  rw [epre] at hl
  have hne : ∀ p ∈ pre, p ≠ E.blockOf 0 k j := by
    obtain ⟨m, c1, c2⟩ := chain_split ch
    have hm : (E.blockOf 0 k j).1 = m := c2.1
    intro p hp e
    have := (chain_mem c1 p hp).2.2
    rw [e] at this
    omega
  have h := history_list E.cx (pre ++ [E.blockOf 0 k j]) (fstep M Lb E i j k (E.blockOf 0 k j))
    (zp E (E.factorWords M Lb 0 k) i j) (V0.entry i j) (by simp) hl h0
    (fun pre' pq post e hs => entry_hstep M Lb E hO hbits hP hcut hbl hla V0 k i j hj hji pre hne
      hl hbefore hpnr n1 n2 r2 hf' pre' pq post e hs)
  have hlast : (pre ++ [E.blockOf 0 k j]).foldl (fstep M Lb E i j k (E.blockOf 0 k j))
      (V0.entry i j) = resPair M Lb E i j k (E.beforeEntry M Lb V0 0 k i j) := by
    rw [List.foldl_append, fstep_fold M Lb E i j k _ pre hne, ← hbefore, List.foldl_cons,
      List.foldl_nil, fstep_eq]
  rw [hlast, entry_sum M Lb E hcut hbl k i j hj pre ch hbk hb2] at h
  obtain ⟨hbound, hfin⟩ := h
  have hsize := norm_le_words E.cx (resPair M Lb E i j k (E.beforeEntry M Lb V0 0 k i j))
    (fun c => E.residualWord M Lb (fun i j => E.beforeEntry M Lb V0 0 k i j) 0 k i j c)
    (fun c hc => (hfin c hc).2.2) (fun c => by
      show (E.residualEntry M Lb (fun i j => E.beforeEntry M Lb V0 0 k i j) 0 k i j c).outHi = _
      rw [residualEntry_const]
      rfl)
  rw [epre]
  have key : ∀ X R : ℂ, ‖X‖ ≤ ‖R‖ + ‖R - X‖ := fun X R => by
    have h := norm_add_le R (X - R)
    rwa [add_sub_cancel, norm_sub_rev X R] at h
  exact le_trans (key _ (entryValue E.cx (resPair M Lb E i j k (E.beforeEntry M Lb V0 0 k i j))))
    (add_le_add hsize hbound)

end

end NSOrbit.LapRnd121Entry
