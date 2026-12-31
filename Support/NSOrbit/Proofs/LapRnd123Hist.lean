import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.LapRnd121Entry
import NSOrbit.Proofs.LapRnd123Chain

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le)
open NSOrbit.LapRnd121Hist
open NSOrbit.LapRnd121Sums (Chain chain_mem pieces_spec blocksOf_chain)
open NSOrbit.LapRnd121Entry

namespace NSOrbit.LapRnd123Hist

def Hist (cx : Bool) : PairEntry → List ℂ → PairEntry → Prop
  | V, [], W => W = V
  | V, z :: zs, W => ∃ V', Step cx V V' z ∧ Hist cx V' zs W

lemma hist_seq (cx : Bool) : ∀ (zs : List ℂ) (V W : PairEntry), Hist cx V zs W →
    ∃ P : ℕ → PairEntry, P 0 = V ∧ P zs.length = W ∧
      ∀ t < zs.length, Step cx (P t) (P (t + 1)) (zs.getD t 0)
  | [], V, W, h => ⟨fun _ => V, rfl, h.symm, fun t ht => by simp at ht⟩
  | z :: zs, V, W, h => by
    obtain ⟨V', hs, hh⟩ := h
    obtain ⟨P, p0, pn, ps⟩ := hist_seq cx zs V' W hh
    refine ⟨fun t => match t with | 0 => V | n + 1 => P n, rfl, pn, fun t ht => ?_⟩
    match t with
    | 0 => simp only [List.getD_cons_zero]; rw [p0]; exact hs
    | n + 1 =>
      simp only [List.getD_cons_succ]
      exact ps n (by simpa using ht)

lemma getD_norm_sum (zs : List ℂ) :
    ∑ s ∈ Finset.range zs.length, ‖zs.getD s 0‖ = (zs.map fun z => ‖z‖).sum := by
  induction zs with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

lemma getD_sum (zs : List ℂ) : ∑ s ∈ Finset.range zs.length, zs.getD s 0 = zs.sum := by
  induction zs with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih, add_comm]

lemma abs_part_le (c : ℕ) (z : ℂ) : |part c z| ≤ ‖z‖ := by
  unfold part
  split_ifs
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

lemma part_sum (c : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ∑ x ∈ s, part c (f x) = part c (∑ x ∈ s, f x) := by
  unfold part
  split_ifs
  · rw [Complex.re_sum]
  · rw [Complex.im_sum]

lemma hist_bound (cx : Bool) (V W : PairEntry) (zs : List ℂ) (h : Hist cx V zs W)
    (hlen : zs.length ≤ 2 ^ 24) (hz : (zs.map fun z => ‖z‖).sum ≤ 1) (B : ℕ → ℝ)
    (hB : ∀ c < nParts cx, 0 ≤ B c ∧ B c ≤ 100 ∧
      (|(V c).1.val| + |(V c).2.val| ≤ 2 * |(V c).1.val + (V c).2.val| + B c) ∧
      (|(V c).1.val + (V c).2.val| ≤ B c ∨ |(W c).1.val + (W c).2.val| ≤ B c)) :
    ‖entryValue cx W - (entryValue cx V - zs.sum)‖ ≤
      (zs.length : ℝ) * (2 * u ^ 2 * ∑ c ∈ Finset.range (nParts cx), (B c + 5)) := by
  obtain ⟨P, p0, pn, ps⟩ := hist_seq cx zs V W h
  have hu := u_le
  have hu0 := u_pos
  set R := zs.length with hR
  have key : ∀ c < nParts cx, |((W c).1.val + (W c).2.val) -
      (((V c).1.val + (V c).2.val) - part c zs.sum)| ≤ (R : ℝ) * (2 * u ^ 2 * (B c + 5)) := by
    intro c hc
    obtain ⟨b0, b1, bw, bend⟩ := hB c hc
    have hnorm : ∀ t < R, |(P (t + 1) c).1.val| ≤ (1 + 2 * u) * |(P (t + 1) c).1.val +
        (P (t + 1) c).2.val| ∧ |(P (t + 1) c).1.val| + |(P (t + 1) c).2.val| ≤
          2 * |(P (t + 1) c).1.val + (P (t + 1) c).2.val| := by
      intro t ht
      have hs := ((ps t ht).2.2 c hc).2.2.2
      set a := (P (t + 1) c).1.val
      set b := (P (t + 1) c).2.val
      have h1 : |a| ≤ |a + b| + |b| := by
        have := abs_add_le (a + b) (-b)
        rwa [add_neg_cancel_right, abs_neg] at this
      have h2 : u * |a| ≤ (1 / 1000000) * |a| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
      have h3 : |a| * (1 - u) ≤ |a + b| := by nlinarith
      have h4 : (1 : ℝ) ≤ (1 + 2 * u) * (1 - u) := by nlinarith
      have h5 : |a| ≤ (1 + 2 * u) * |a + b| := by
        have h6 : |a| * 1 ≤ |a| * ((1 + 2 * u) * (1 - u)) :=
          mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        have h7 : |a| * ((1 + 2 * u) * (1 - u)) = (1 + 2 * u) * (|a| * (1 - u)) := by ring
        have h8 : (1 + 2 * u) * (|a| * (1 - u)) ≤ (1 + 2 * u) * |a + b| :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        linarith
      refine ⟨h5, ?_⟩
      have h9 : |b| ≤ (1 / 1000000) * |a| := le_trans hs h2
      have h10 : (1 + 2 * u) * |a + b| ≤ (1 + 2 / 1000000) * |a + b| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have := abs_nonneg (a + b)
      linarith
    have hchain := LapRnd123Chain.chain_lin R hlen
      (fun t => (P t c).1.val + (P t c).2.val) (fun t => (P t c).1.val)
      (fun t => |(P t c).1.val| + |(P t c).2.val|) (fun t => part c (zs.getD t 0)) (B c) b0 b1
      (fun t ht => le_trans (abs_part_le c _) (ps t ht).1)
      (fun a b hab hbR => by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun s _ => abs_part_le c _) ?_
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range R) ?_
          (fun _ _ _ => norm_nonneg _)) ?_
        · intro x hx
          rw [Finset.mem_Ico] at hx
          exact Finset.mem_range.mpr (by omega)
        · rw [hR, getD_norm_sum]; exact hz)
      (fun t ht => by
        have h1 := ((ps t ht).2.2 c hc).2.2.1
        have e : (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |part c (zs.getD t 0)| +
            (|(P t c).1.val| + |(P t c).2.val|)) =
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |part c (zs.getD t 0)| +
              |(P t c).1.val| + |(P t c).2.val|) := by ring
        rw [e]; exact h1)
      (fun t ht => (hnorm t ht).1)
      (fun t ht => by
        show |(P t c).1.val| + |(P t c).2.val| ≤ 2 * |(P t c).1.val + (P t c).2.val| + B c
        match t, ht with
        | 0, _ => rw [p0]; exact bw
        | n + 1, ht =>
          have := (hnorm n (by omega)).2
          linarith)
      (by
        show |(P 0 c).1.val + (P 0 c).2.val| ≤ B c ∨ |(P R c).1.val + (P R c).2.val| ≤ B c
        rw [p0, pn]; exact bend)
    simp only [p0, pn] at hchain
    rw [part_sum, hR, getD_sum] at hchain
    exact hchain
  have hX : cx = false → (zs.sum).im = 0 := by
    intro hc
    rw [← getD_sum, Complex.im_sum]
    exact Finset.sum_eq_zero fun t ht => (ps t (Finset.mem_range.mp ht)).2.1 hc
  have hn : ‖entryValue cx W - (entryValue cx V - zs.sum)‖ ≤
      ∑ c ∈ Finset.range (nParts cx), |((W c).1.val + (W c).2.val) -
        (((V c).1.val + (V c).2.val) - part c zs.sum)| := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    cases cx with
    | false =>
      have e : nParts false = 1 := rfl
      rw [e, Finset.sum_range_one]
      simp [entryValue, part, hX rfl]
    | true =>
      have e : nParts true = 2 := rfl
      rw [e, Finset.sum_range_succ, Finset.sum_range_one]
      simp [entryValue, part]
  refine le_trans hn (le_trans (Finset.sum_le_sum fun c hc => key c (Finset.mem_range.mp hc))
    (le_of_eq ?_))
  rw [Finset.mul_sum, Finset.mul_sum]

section
variable (M : ArithModel) (Lb : ArithLibsV5) (E : Elim)

lemma blockOf_spec (hcut : E.cut = cutFC) (hb : 0 < E.block) (lo hi j : ℕ) (h1 : lo ≤ j)
    (h2 : j < hi) :
    ∃ pre, piecesOf E.cut E.block (hi - lo) lo hi j = pre ++ [E.blockOf lo hi j] ∧
      Chain (pre ++ [E.blockOf lo hi j]) lo (E.blockOf lo hi j).2 ∧
      (E.blockOf lo hi j).1 ≤ j ∧ j < (E.blockOf lo hi j).2 ∧ (E.blockOf lo hi j).2 ≤ hi ∧
      E.blockOf lo hi j ∈ blocksOf E.block (hi - lo) lo hi := by
  obtain ⟨pre, b, e, ch, a1, a2, a3, a4⟩ :=
    pieces_spec E.block hb (hi - lo) lo hi j h1 h2 (le_refl _)
  have eb : E.blockOf lo hi j = b := by
    unfold Elim.blockOf
    rw [hcut, e, List.getLast?_concat]
    rfl
  rw [eb, hcut]
  exact ⟨pre, e, ch, a1, a2, a3, a4⟩

lemma blockOf_lo (hcut : E.cut = cutFC) (hb : 0 < E.block) (lo hi j : ℕ) (h1 : lo ≤ j)
    (h2 : j < hi) : lo ≤ (E.blockOf lo hi j).1 := by
  obtain ⟨_, -, -, -, -, -, hm⟩ := blockOf_spec E hcut hb lo hi j h1 h2
  exact (LapRnd121Sums.chain_mem (blocksOf_chain E.block hb (hi - lo) lo hi (by omega)) _ hm).1

lemma blockOf_same (hcut : E.cut = cutFC) (hb : 0 < E.block) (lo hi j c : ℕ) (h1 : lo ≤ j)
    (h2 : j < hi) (h3 : (E.blockOf lo hi j).1 ≤ c) (h4 : c < (E.blockOf lo hi j).2) :
    E.blockOf lo hi c = E.blockOf lo hi j := by
  obtain ⟨_, -, -, -, -, a5, hm⟩ := blockOf_spec E hcut hb lo hi j h1 h2
  have hlo := blockOf_lo E hcut hb lo hi j h1 h2
  obtain ⟨_, -, -, a1, a2, -, hm'⟩ := blockOf_spec E hcut hb lo hi c (by omega) (by omega)
  exact chain_unique (blocksOf_chain E.block hb (hi - lo) lo hi (by omega)) _ hm' _ hm c a1 a2 h3 h4

lemma blockOf_after (hcut : E.cut = cutFC) (hb : 0 < E.block) (lo hi j c : ℕ) (h1 : lo ≤ j)
    (h2 : j < hi) (h3 : c < hi) (h : (E.blockOf lo hi j).2 ≤ c) :
    (E.blockOf lo hi j).2 ≤ (E.blockOf lo hi c).1 := by
  obtain ⟨_, -, -, b1, b2, -, hm⟩ := blockOf_spec E hcut hb lo hi j h1 h2
  obtain ⟨_, -, -, a1, a2, -, hm'⟩ := blockOf_spec E hcut hb lo hi c (by omega) h3
  by_contra hlt
  have e := chain_unique (blocksOf_chain E.block hb (hi - lo) lo hi (by omega)) _ hm' _ hm
    (max (E.blockOf lo hi j).1 (E.blockOf lo hi c).1) (le_max_right _ _) (by omega)
    (le_max_left _ _) (by omega)
  rw [e] at a2
  omega

lemma factor_zero (lo hi i c : ℕ) (h : i < (E.blockOf lo hi c).1) :
    entryValue E.cx ((E.factorWords M Lb lo hi).entry i c) = 0 := by
  have e : (E.factorWords M Lb lo hi).entry i c = fun _ => (float64Zero, float64Zero) := by
    funext part
    unfold Elim.factorWords PairMat.entry
    simp only [if_pos h]
  rw [e]
  have h0 : (float64Zero : Float64Val).val = 0 := rfl
  apply Complex.ext
  · simp [entryValue, h0]
  · simp [entryValue, h0]

lemma factor_words (hcut : E.cut = cutFC) (hb : 0 < E.block) (lo hi j : ℕ) (h1 : lo ≤ j)
    (h2 : j < hi) (i s : ℕ) (hi' : (E.blockOf lo hi j).1 ≤ i)
    (hs : s < ((E.blockOf lo hi j).2 - (E.blockOf lo hi j).1) * nParts E.cx) :
    (E.factorWords M Lb lo hi).hi i ((E.blockOf lo hi j).1 + s / nParts E.cx) (s % nParts E.cx) =
        (E.candInts M Lb i (E.blockOf lo hi j).1 (E.blockOf lo hi j).2).outHi s ∧
      (E.factorWords M Lb lo hi).lo i ((E.blockOf lo hi j).1 + s / nParts E.cx) (s % nParts E.cx) =
        (E.candInts M Lb i (E.blockOf lo hi j).1 (E.blockOf lo hi j).2).outLo s := by
  have hn : 0 < nParts E.cx := by unfold nParts; split_ifs <;> omega
  have hsd : s / nParts E.cx < (E.blockOf lo hi j).2 - (E.blockOf lo hi j).1 :=
    (Nat.div_lt_iff_lt_mul hn).mpr hs
  have hc2 : (E.blockOf lo hi j).1 + s / nParts E.cx < (E.blockOf lo hi j).2 :=
    Nat.lt_sub_iff_add_lt'.mp hsd
  have hsame : E.blockOf lo hi ((E.blockOf lo hi j).1 + s / nParts E.cx) = E.blockOf lo hi j :=
    blockOf_same E hcut hb lo hi j _ h1 h2 (Nat.le_add_right _ _) hc2
  have hidx : ((E.blockOf lo hi j).1 + s / nParts E.cx - (E.blockOf lo hi j).1) * nParts E.cx +
      s % nParts E.cx = s := by
    rw [Nat.add_sub_cancel_left, Nat.mul_comm]
    exact Nat.div_add_mod _ _
  constructor
  · unfold Elim.factorWords
    simp only [hsame, if_neg (not_lt.mpr hi'), hidx]
  · unfold Elim.factorWords
    simp only [hsame, if_neg (not_lt.mpr hi'), hidx]

lemma factor_block (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hcut : E.cut = cutFC)
    (hb : 0 < E.block) (lo hi i j : ℕ) (h1 : lo ≤ j) (h2 : j < hi)
    (hi' : (E.blockOf lo hi j).1 ≤ i)
    (hNR : ToIntegersNoReport M Lb
      (pieceRow E.cx E.cand i (E.blockOf lo hi j).1 (E.blockOf lo hi j).2) E.bits (some E.bits))
    (t : ℕ) (ht : t < (E.blockOf lo hi j).2 - (E.blockOf lo hi j).1) :
    cz (intEntry E.cx (E.candInts M Lb i (E.blockOf lo hi j).1 (E.blockOf lo hi j).2).n t) *
        (((2 : ℝ) ^ (-90 : ℤ) : ℝ) : ℂ) =
      entryValue E.cx ((E.factorWords M Lb lo hi).entry i ((E.blockOf lo hi j).1 + t)) := by
  refine cz_val E.cx (E.factorWords M Lb lo hi) i (E.blockOf lo hi j).1 (E.blockOf lo hi j).2 _
    (fun s hs => ?_) t ht
  obtain ⟨ehi, elo⟩ := factor_words M Lb E hcut hb lo hi j h1 h2 i s hi' hs
  rw [ehi, elo]
  exact cand_val M Lb E hO hbits i _ _ hNR s hs

lemma res_step (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (hcut : E.cut = cutFC) (hb : 0 < E.block) (hla : E.leftAgain = false)
    (V : ℕ → ℕ → PairEntry) (lo hi i j : ℕ) (h1 : lo ≤ j) (h2 : j < hi) (hji : j ≤ i)
    (t : ℕ) (ht : t ≤ 2 ^ 24) (hV : StateOK E.cx t (V i j))
    (n1 : ToIntegersNoReport M Lb
      (pieceRow E.cx E.cand i (E.blockOf lo hi j).1 (E.blockOf lo hi j).2) E.bits (some E.bits))
    (n2 : ToIntegersNoReport M Lb
      (pieceRow E.cx (E.factorWords M Lb lo hi) j (E.blockOf lo hi j).1 (E.blockOf lo hi j).2)
      E.bits (some E.bits))
    (r2 : fEq (E.readInts M Lb (E.factorWords M Lb lo hi) j (E.blockOf lo hi j).1
      (E.blockOf lo hi j).2 E.cx).rest float64Zero)
    (hf : ∀ c < nParts E.cx, ¬ (E.residualEntry M Lb V lo hi i j c).fail) :
    Step E.cx (V i j)
      (fun c => ((E.residualEntry M Lb V lo hi i j c).outHi,
        (E.residualEntry M Lb V lo hi i j c).outLo))
      (zp E (E.factorWords M Lb lo hi) i j (E.blockOf lo hi j)) := by
  obtain ⟨_, -, -, hb1, -, -, -⟩ := blockOf_spec E hcut hb lo hi j h1 h2
  have hA := factor_block M Lb E hO hbits hcut hb lo hi i j h1 h2 (le_trans hb1 hji) n1
  have hB := read_val M Lb E hO hbits (E.factorWords M Lb lo hi) j (E.blockOf lo hi j).1
    (E.blockOf lo hi j).2 E.cx n2 r2
  set F := E.factorWords M Lb lo hi with hF
  set b := E.blockOf lo hi j with hbl
  have eA : E.candInts M Lb i b.1 b.2 =
      toIntegers M Lb (pieceRow E.cx E.cand i b.1 b.2) 90 (some 90) true false := by
    unfold Elim.candInts; rw [hbits]; rfl
  have eB : E.readInts M Lb F j b.1 b.2 E.cx =
      toIntegers M Lb (pieceRow E.cx F j b.1 b.2) 90 (some 90) false E.cx := by
    unfold Elim.readInts; rw [hbits]; rfl
  have er : ∀ c, E.residualEntry M Lb V lo hi i j c =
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
  have e : (fun c => ((E.residualEntry M Lb V lo hi i j c).outHi,
      (E.residualEntry M Lb V lo hi i j c).outLo)) =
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

lemma pieces_hist (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (F : PairMat) (i j : ℕ) : ∀ (l : List (ℕ × ℕ)) (V : PairEntry) (t : ℕ), t + l.length ≤ 2 ^ 24 →
    StateOK E.cx t V → E.PiecesNoReport M Lb F i j V l →
    StateOK E.cx (t + l.length) (E.afterPieces M Lb F i j V l) ∧
      ∀ zs W, Hist E.cx (E.afterPieces M Lb F i j V l) zs W →
        Hist E.cx V (l.map (zp E F i j) ++ zs) W := by
  intro l
  induction l with
  | nil => intro V t _ hV _; exact ⟨hV, fun zs W h => h⟩
  | cons pq l ih =>
    intro V t ht hV hN
    rw [List.length_cons] at ht
    obtain ⟨n1, n2⟩ := hN
    have hs := sub_piece M Lb E hO hbits hP F i j V pq t (by omega) hV n1
    have hV' := state_step hV hs
    obtain ⟨a, b⟩ := ih (E.subtractPiece M Lb F i j V pq) (t + 1) (by omega) hV' n2
    have e : t + (pq :: l).length = t + 1 + l.length := by rw [List.length_cons]; omega
    rw [e]
    exact ⟨a, fun zs W h => ⟨_, hs, b zs W h⟩⟩

lemma chunk_hist (hO : OutsideFactsV5 M Lb) (hbits : E.bits = 90) (hP : PlanOK E.plan E.cx)
    (hcut : E.cut = cutFC) (hbl : 0 < E.block) (hla : E.leftAgain = false)
    (V0 : PairMat) (lo hi i j : ℕ) (h1 : lo ≤ j) (h2 : j < hi) (hji : j ≤ i) (t : ℕ)
    (hl : t + (piecesOf E.cut E.block (hi - lo) lo hi j).length ≤ 2 ^ 24)
    (hV : StateOK E.cx t (V0.entry i j))
    (hNR : E.EntryNoReport M Lb V0 lo hi i j) :
    ∃ pre : List (ℕ × ℕ),
      piecesOf E.cut E.block (hi - lo) lo hi j = pre ++ [E.blockOf lo hi j] ∧
      Chain (pre ++ [E.blockOf lo hi j]) lo (E.blockOf lo hi j).2 ∧
      ∃ W : PairEntry,
        Hist E.cx (V0.entry i j)
          ((pre ++ [E.blockOf lo hi j]).map (zp E (E.factorWords M Lb lo hi) i j)) W ∧
        (∀ c < nParts E.cx, (W c).1.IsFin ∧ (W c).2.IsFin ∧ |(W c).2.val| ≤ u * |(W c).1.val|) ∧
        ∀ c, (W c).1 = E.residualWord M Lb
          (fun i j => E.beforeEntry M Lb V0 lo hi i j) lo hi i j c := by
  unfold Elim.EntryNoReport Elim.EntryNoReportAt at hNR
  dsimp only at hNR
  obtain ⟨hpnr, n1, n2, r2, hf⟩ := hNR
  obtain ⟨pre, epre, ch, hb1, hb2, hbk, -⟩ := blockOf_spec E hcut hbl lo hi j h1 h2
  refine ⟨pre, epre, ch, ?_⟩
  rw [epre, List.dropLast_concat] at hpnr
  rw [epre, List.length_append, List.length_singleton] at hl
  have hbefore : E.beforeEntry M Lb V0 lo hi i j =
      E.afterPieces M Lb (E.factorWords M Lb lo hi) i j (V0.entry i j) pre := by
    unfold Elim.beforeEntry
    rw [epre, List.dropLast_concat]
  obtain ⟨hst, hh⟩ := pieces_hist M Lb E hO hbits hP (E.factorWords M Lb lo hi) i j pre
    (V0.entry i j) t (by omega) hV hpnr
  have hst' : StateOK E.cx (t + pre.length) (E.beforeEntry M Lb V0 lo hi i j) := by
    rw [hbefore]; exact hst
  have hs := res_step M Lb E hO hbits hP hcut hbl hla (fun i j => E.beforeEntry M Lb V0 lo hi i j)
    lo hi i j h1 h2 hji (t + pre.length) (by omega) hst' n1 n2 r2 hf
  refine ⟨_, ?_, fun c hc => ?_, fun c => rfl⟩
  · rw [List.map_append]
    refine hh _ _ ?_
    rw [← hbefore]
    exact ⟨_, hs, rfl⟩
  · exact ⟨(hs.2.2 c hc).1, (hs.2.2 c hc).2.1, (hs.2.2 c hc).2.2.2⟩

end

end NSOrbit.LapRnd123Hist
