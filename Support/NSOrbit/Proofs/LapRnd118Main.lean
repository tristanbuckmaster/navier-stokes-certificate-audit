import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd117Main
import NSOrbit.Proofs.Rnd103Main
import NSOrbit.Proofs.LapRnd118A
import NSOrbit.Proofs.LapRnd118E
import NSOrbit.Proofs.LapRnd118G
import NSOrbit.Proofs.LapRnd118H
import NSOrbit.Proofs.LapRnd118I
import NSOrbit.Proofs.LapRnd118J

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd2aB
open NSOrbit.LapRnd118F (FinE)
open NSOrbit.LapRnd118G (Chain)
open NSOrbit.LapRnd118I (cz)
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd118Main

lemma val_le (x : Float64Val) : |x.val| ≤ omegaMax := by
  have h0 : (0 : ℝ) ≤ omegaMax := by
    have h := LapRnd118A.tw_le_omega (k := 0) (by norm_num)
    exact le_trans (LapRnd118A.tw_nn 0) h
  cases x with
  | finite v hv => exact hv.2
  | posInf => simpa [Float64Val.val] using h0
  | negInf => simpa [Float64Val.val] using h0
  | nan => simpa [Float64Val.val] using h0

lemma sum_chain (g : ℕ → ℂ) : ∀ (l : List (ℕ × ℕ)) (a b : ℕ), Chain a b l →
    (l.map fun p => ∑ j ∈ Finset.Ico p.1 p.2, g j).sum = ∑ j ∈ Finset.Ico a b, g j
  | [], a, b, h => by
    have h' : a = b := h
    subst h'; simp
  | p :: l, a, b, h => by
    rw [List.map_cons, List.sum_cons, sum_chain g l p.2 b h.2.2, h.1,
      Finset.sum_Ico_consecutive _ h.2.1 (NSOrbit.LapRnd118G.chain_le h.2.2)]

lemma sum_getD_map (d : ℕ × ℕ) (f : ℕ × ℕ → ℂ) (l : List (ℕ × ℕ)) :
    ∑ r ∈ Finset.range l.length, f (l.getD r d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih, add_comm]

lemma no_report_steps (M : ArithModel) (Lb : ArithLibsV5) (E : Elim) (F : PairMat) (i j : ℕ)
    (d : ℕ × ℕ) : ∀ (l : List (ℕ × ℕ)) (V : PairEntry), E.PiecesNoReport M Lb F i j V l →
    ∀ r < l.length, E.SubtractNoReport M Lb F i j
      ((l.take r).foldl (fun V pq => E.subtractPiece M Lb F i j V pq) V) (l.getD r d)
  | [], _, _, r, hr => by simp at hr
  | pq :: l, V, h, 0, _ => by
    simp only [List.take_zero, List.foldl_nil, List.getD_cons_zero]
    exact h.1
  | pq :: l, V, h, r + 1, hr => by
    simp only [List.take_succ_cons, List.foldl_cons, List.getD_cons_succ]
    exact no_report_steps M Lb E F i j d l _ h.2 r (by simpa using hr)

lemma foldl_take_succ {α β : Type*} (f : β → α → β) (b : β) (d : α) (l : List α) (r : ℕ)
    (hr : r < l.length) :
    (l.take (r + 1)).foldl f b = f ((l.take r).foldl f b) (l.getD r d) := by
  have h : l.take (r + 1) = l.take r ++ [l[r]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr]; rfl
  have h' : l.getD r d = l[r] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  rw [h, h', List.foldl_append]
  rfl

end NSOrbit.LapRnd118Main

namespace NSOrbit

open NSOrbit.LapRnd118Main

theorem rnd_118 : RND_118 := by
  intro M Lb I hO hReq hNo hbits hnAdd hfin i hi
  obtain ⟨hk1, hkn, -, hblock, hplan, hTests, -, -⟩ := hReq
  obtain ⟨-, -, hEnt, hRR, hn22, -, hR24⟩ := hNo
  rw [hbits, show 2 * 90 = 180 from rfl] at hplan
  obtain ⟨hKinds, hPb, hPc⟩ := LapRnd118I.plan_ok 180 I.cx I.plan hplan
  set E := I.elim M with hE
  set E' : Elim := { E with leftAgain := false } with hE'
  set np := nParts I.cx with hnp
  have hnp0 : 0 < np := by rw [hnp]; unfold nParts; split_ifs <;> norm_num
  have hnp2 : np ≤ 2 := by rw [hnp]; unfold nParts; split_ifs <;> norm_num
  set F := I.F M Lb with hF
  set q := I.rounds M with hq
  set pcs : ℕ → List (ℕ × ℕ) := fun j => piecesOf E.cut E.block (I.k - 0) 0 I.k j with hpcs
  set blk : ℕ → ℕ × ℕ := fun j => E.blockOf 0 I.k j with hblk

  have hP0 : ∀ j < I.k, pcs j = (pcs j).dropLast ++ [blk j] ∧
      Chain 0 (blk j).1 (pcs j).dropLast ∧ (blk j).1 ≤ j ∧ j < (blk j).2 ∧ (blk j).2 ≤ I.k ∧
      (∀ j', (blk j).1 ≤ j' → j' < (blk j).2 → pcs j' = pcs j) ∧
      (∀ j', (blk j).2 ≤ j' → j' < I.k → ∀ b', (pcs j').getLast? = some b' → (blk j).2 ≤ b'.1) := by
    intro j hj
    obtain ⟨init, b, he, hch, h1, h2, h3, hsame, hdis⟩ :=
      LapRnd118I.pieces_spec E.cut E.block hblock
        (LapRnd118I.cutFR_chain M I.plan.nChan I.block I.mem hblock)
        (I.k - 0) 0 I.k j (Nat.zero_le _) hj le_rfl
    have hbj : blk j = b := by
      show (piecesOf E.cut E.block (I.k - 0) 0 I.k j).getLast?.getD (0, I.k) = b
      rw [he, List.getLast?_concat]; rfl
    have hpj : pcs j = init ++ [b] := he
    have hd : (pcs j).dropLast = init := by rw [hpj, List.dropLast_concat]
    rw [hbj, hd]
    exact ⟨hpj, hch, h1, h2, h3, fun j' a c => (hsame j' a c).trans he.symm, hdis⟩
  have hlast : ∀ j < I.k, (pcs j).getLast? = some (blk j) := by
    intro j hj
    have h := (hP0 j hj).1
    exact (congrArg List.getLast? h).trans (List.getLast?_concat ..)
  have hsame : ∀ j < I.k, ∀ j', (blk j).1 ≤ j' → j' < (blk j).2 → blk j' = blk j := by
    intro j hj j' h1 h2
    have h := (hP0 j hj).2.2.2.2.2.1 j' h1 h2
    show (piecesOf E.cut E.block (I.k - 0) 0 I.k j').getLast?.getD (0, I.k) =
      (piecesOf E.cut E.block (I.k - 0) 0 I.k j).getLast?.getD (0, I.k)
    exact congrArg (fun l : List (ℕ × ℕ) => l.getLast?.getD (0, I.k)) h
  have hdisj : ∀ j < I.k, ∀ j', (blk j).2 ≤ j' → j' < I.k → (blk j).2 ≤ (blk j').1 :=
    fun j hj j' h1 h2 => (hP0 j hj).2.2.2.2.2.2 j' h1 h2 _ (hlast j' h2)

  have hcand : ∀ c < I.k, ∀ a < I.n, (blk c).1 ≤ a →
      ToIntegersNoReport M Lb (pieceRow I.cx I.cand a (blk c).1 (blk c).2) 90 (some 90) := by
    intro c hc a ha hab
    have hPc' := hP0 c hc
    have hj0k : (blk c).1 < I.k := lt_of_le_of_lt hPc'.2.2.1 hc
    have hblk0 : blk (blk c).1 = blk c :=
      hsame c hc _ le_rfl (lt_of_le_of_lt hPc'.2.2.1 hPc'.2.2.2.1)
    have h := hEnt a (blk c).1 hj0k hab ha
    have h2 : ToIntegersNoReport M Lb (pieceRow I.cx I.cand a (blk (blk c).1).1 (blk (blk c).1).2)
        I.bits (some (I.bits : ℤ)) := by
      split_ifs at h <;> exact h.2.1
    rw [hblk0, hbits] at h2
    exact h2
  have hcandI : ∀ a b1 b2, E.candInts M Lb a b1 b2 =
      toIntegers M Lb (pieceRow I.cx I.cand a b1 b2) 90 (some 90) true false := by
    intro a b1 b2
    show toIntegers M Lb (pieceRow I.cx I.cand a b1 b2) I.bits (some (I.bits : ℤ)) true false = _
    rw [hbits]; rfl
  have hreadI : ∀ a p0 q0 cj, E.readInts M Lb F a p0 q0 cj =
      toIntegers M Lb (pieceRow I.cx F a p0 q0) 90 (some 90) false cj := by
    intro a p0 q0 cj
    show toIntegers M Lb (pieceRow I.cx F a p0 q0) I.bits (some (I.bits : ℤ)) false cj = _
    rw [hbits]; rfl

  set Nn : ℕ → ℕ → ℕ → ℤ := fun a c p =>
    (E.candInts M Lb a (blk c).1 (blk c).2).n ((c - (blk c).1) * np + p) with hNn
  have hidx : ∀ c < I.k, ∀ a, ∀ p < np,
      (c - (blk c).1) * np + p < (pieceRow I.cx I.cand a (blk c).1 (blk c).2).nVals := by
    intro c hc a p hp
    have hPc' := hP0 c hc
    show _ < ((blk c).2 - (blk c).1) * np
    have h1 : c - (blk c).1 + 1 ≤ (blk c).2 - (blk c).1 := by
      have := hPc'.2.2.1
      have := hPc'.2.2.2.1
      omega
    calc (c - (blk c).1) * np + p < (c - (blk c).1) * np + np := by omega
      _ = (c - (blk c).1 + 1) * np := by ring
      _ ≤ ((blk c).2 - (blk c).1) * np := Nat.mul_le_mul_right _ h1
  have hFw : ∀ c, ∀ a, (blk c).1 ≤ a → ∀ p,
      F.hi a c p = (E.candInts M Lb a (blk c).1 (blk c).2).outHi ((c - (blk c).1) * np + p) ∧
      F.lo a c p = (E.candInts M Lb a (blk c).1 (blk c).2).outLo ((c - (blk c).1) * np + p) := by
    intro c a ha p
    have hno : ¬ a < (blk c).1 := not_lt.mpr ha
    constructor
    · show (if a < (blk c).1 then float64Zero else
        (E.candInts M Lb a (blk c).1 (blk c).2).outHi ((c - (blk c).1) * np + p)) = _
      rw [if_neg hno]
    · show (if a < (blk c).1 then float64Zero else
        (E.candInts M Lb a (blk c).1 (blk c).2).outLo ((c - (blk c).1) * np + p)) = _
      rw [if_neg hno]
  have h103 : ∀ c < I.k, ∀ a < I.n, (blk c).1 ≤ a → ∀ p < np,
      ((F.hi a c p).IsFin ∧ (F.lo a c p).IsFin ∧
        (F.hi a c p).val + (F.lo a c p).val = (Nn a c p : ℝ) * (2 : ℝ) ^ (-90 : ℤ)) := by
    intro c hc a ha hab p hp
    have h := (rnd_103 M Lb (pieceRow I.cx I.cand a (blk c).1 (blk c).2) 90 (some 90) false hO
      (Or.inl rfl) (hcand c hc a ha hab)).1 _ (hidx c hc a p hp)
    rw [← hcandI] at h
    have hw := hFw c a hab p
    rw [hw.1, hw.2]
    refine ⟨h.1, h.2.1 rfl, ?_⟩
    rw [h.2.2]
    have hex : (pieceRow I.cx I.cand a (blk c).1 (blk c).2).ex
        (E.candInts M Lb a (blk c).1 (blk c).2).rowExp ((c - (blk c).1) * np + p) = 90 := by
      rw [hcandI]; show (90 : ℤ) + 0 = 90; norm_num
    rw [hex]
  set Fv : ℕ → ℕ → ℂ := fun a c => factorEntry I.cx F I.k a c with hFv
  set cN : ℕ → ℕ → ℤ × ℤ := fun a c => (Nn a c 0, if I.cx then Nn a c 1 else 0) with hcN
  have hFv1 : ∀ c < I.k, ∀ a < I.n, (blk c).1 ≤ a →
      Fv a c = cz (cN a c) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ) := by
    intro c hc a ha hab
    have h0 := (h103 c hc a ha hab 0 hnp0).2.2
    show factorEntry I.cx F I.k a c = _
    unfold factorEntry
    rw [if_pos hc]
    apply Complex.ext
    · rw [Complex.re_mul_ofReal]
      exact h0
    · rw [Complex.im_mul_ofReal]
      show (if I.cx then (F.hi a c 1).val + (F.lo a c 1).val else 0) =
        ((if I.cx then Nn a c 1 else 0 : ℤ) : ℝ) * (2 : ℝ) ^ (-90 : ℤ)
      cases hcx : I.cx
      · simp
      · have h1 : 1 < np := by rw [hnp, hcx]; decide
        simp only [if_true]
        exact (h103 c hc a ha hab 1 h1).2.2
  have hFv0 : ∀ c < I.k, ∀ a, a < (blk c).1 → Fv a c = 0 := by
    intro c hc a ha
    have hw : ∀ p, F.hi a c p = float64Zero ∧ F.lo a c p = float64Zero := by
      intro p
      constructor
      · show (if a < (blk c).1 then float64Zero else
          (E.candInts M Lb a (blk c).1 (blk c).2).outHi ((c - (blk c).1) * np + p)) = _
        rw [if_pos ha]
      · show (if a < (blk c).1 then float64Zero else
          (E.candInts M Lb a (blk c).1 (blk c).2).outLo ((c - (blk c).1) * np + p)) = _
        rw [if_pos ha]
    have hz : (float64Zero : Float64Val).val = 0 := rfl
    show factorEntry I.cx F I.k a c = 0
    unfold factorEntry entryValue PairMat.entry
    rw [if_pos hc]
    apply Complex.ext
    · show (F.hi a c 0).val + (F.lo a c 0).val = 0
      rw [(hw 0).1, (hw 0).2, hz, add_zero]
    · show (if I.cx then (F.hi a c 1).val + (F.lo a c 1).val else 0) = 0
      rw [(hw 1).1, (hw 1).2, hz, add_zero, ite_self]
  have hFreal : I.cx = false → ∀ a c, (Fv a c).im = 0 := by
    intro hcx a c
    show (factorEntry I.cx F I.k a c).im = 0
    unfold factorEntry entryValue
    split_ifs with h1 h2
    · exact absurd h2 (by rw [hcx]; decide)
    · rfl
    · rfl

  have hslot : ∀ t p, p < np → (t * np + p) / np = t ∧ (t * np + p) % np = p := by
    intro t p hp
    constructor
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnp0, Nat.div_eq_of_lt hp, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]
  have hcandE : ∀ a p0 t p, p < np → ∀ c, c = p0 + t → blk c = blk p0 → (blk p0).1 = p0 →
      (E.candInts M Lb a (blk p0).1 (blk p0).2).n (t * np + p) = Nn a c p := by
    intro a p0 t p _ c hc hb hp0
    have e : t = c - (blk c).1 := by rw [hb, hp0]; omega
    show _ = (E.candInts M Lb a (blk c).1 (blk c).2).n ((c - (blk c).1) * np + p)
    rw [← e, hb]
  have hread : ∀ a < I.n, ∀ p0 q0 cj, (∀ c, p0 ≤ c → c < q0 → c < I.k ∧ (blk c).1 ≤ a) →
      ∀ t < q0 - p0, ∀ p < np, (E.readInts M Lb F a p0 q0 cj).n (t * np + p) = Nn a (p0 + t) p := by
    intro a ha p0 q0 cj hcols t ht p hp
    have hc := hcols (p0 + t) (by omega) (by omega)
    set c := p0 + t with hcdef
    have hre := (rnd_103 M Lb (pieceRow I.cx I.cand a (blk c).1 (blk c).2) 90 (some 90) false hO
      (Or.inl rfl) (hcand c hc.1 a ha hc.2)).2.1 _ (hidx c hc.1 a p hp)
    have erow : ∀ (R : Row), (toIntegers M Lb R 90 (some 90) true false).rowExp = 90 :=
      fun _ => rfl
    rw [erow, ← hcandI] at hre
    rw [hreadI]
    refine Eq.trans ?_ hre
    refine LapRnd118I.n_congr M Lb _ _ 90 90 90 false cj false false (t * np + p)
      ((c - (blk c).1) * np + p) (fun x => F.lo a (p0 + x / np) (x % np))
      (E.candInts M Lb a (blk c).1 (blk c).2).outLo rfl rfl ?_ rfl rfl ?_
    · show F.hi a (p0 + (t * np + p) / np) ((t * np + p) % np) = _
      rw [(hslot t p hp).1, (hslot t p hp).2, ← hcdef]
      exact (hFw c a hc.2 p).1
    · show F.lo a (p0 + (t * np + p) / np) ((t * np + p) % np) = _
      rw [(hslot t p hp).1, (hslot t p hp).2, ← hcdef]
      exact (hFw c a hc.2 p).2
  have hentry : ∀ (n : ℕ → ℤ) (a p0 t : ℕ), (∀ p < np, n (t * np + p) = Nn a (p0 + t) p) →
      intEntry I.cx n t = cN a (p0 + t) := by
    intro n a p0 t h
    show intEntry I.cx n t = (Nn a (p0 + t) 0, if I.cx then Nn a (p0 + t) 1 else 0)
    unfold intEntry
    cases hcx : I.cx
    · have h1 : np = 1 := by rw [hnp, hcx]; rfl
      have h0 := h 0 hnp0
      rw [h1, Nat.mul_one, Nat.add_zero] at h0
      simp [h0]
    · have h1 : np = 2 := by rw [hnp, hcx]; rfl
      have h0 := h 0 hnp0
      have h2 := h 1 (by omega)
      rw [h1, Nat.mul_comm, Nat.add_zero] at h0
      rw [h1, Nat.mul_comm] at h2
      simp [h0, h2]

  have hq1 : 1 ≤ q := by
    have h := ((rnd_117.2.1 M I hk1 hkn hblock).1 0 (by omega))
    exact le_trans h.1 h.2
  have hstep0 : 0 < I.panelStep M := by
    unfold FrontInput.panelStep
    exact lt_min (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by norm_num)
  have hn24 : I.n < 2 ^ 24 := lt_of_lt_of_le hn22 (by norm_num)
  set W : Words := I.residual M Lb with hW
  set V0 := I.V0 M Lb with hV0
  set w : ℕ → ℕ → ℝ := fun a b => LapRnd118F.w1 I.cx W a b with hw
  set B : ℕ → ℕ → ℝ := fun a b => entryWordSum I.cx V0.hi (some V0.lo) a b with hB
  have hB0 : ∀ a b, 0 ≤ B a b := fun a b => LapRnd118F.ews_nonneg _ _ _ _ _
  have hw0 : ∀ a b, 0 ≤ w a b := fun a b => LapRnd118F.w1_nonneg _ _ _ _
  have hres : ∀ a < I.n, (I.resid M Lb a).IsFin →
      (∑ j ∈ Finset.range I.n, (if min a j < I.k then w (max a j) (min a j) else 0)) ≤
        (I.resid M Lb a).val := by
    intro a ha hf
    exact NSOrbit.LapRnd118G.resid_bound M I.cx W I.block (I.panelStep M) I.k I.n hblock hstep0
      hkn hn24 a ha hf
  have hmag : ∀ a < I.n, (I.magnitude M Lb a).IsFin →
      (∑ j ∈ Finset.range I.n, B (max a j) (min a j)) ≤ (I.magnitude M Lb a).val ∧
        ∀ j ≤ a, FinE I.cx V0.hi (some V0.lo) a j := by
    intro a ha hf
    exact NSOrbit.LapRnd118G.magnitude_bound M Lb I hkn hn22 a ha hf
  have hfb : ∀ a < I.n, (I.resid M Lb a).IsFin ∧ (I.magnitude M Lb a).IsFin ∧ ∃ P : ℝ,
      (I.resid M Lb a).val ≤ P ∧
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ (I.resid M Lb a).val → (I.resid M Lb a).val * (1 + u) ≤ P) ∧
      P + 4 * u ^ 2 * (q : ℝ) * ((I.magnitude M Lb a).val + ((q : ℝ) + 1) * (I.n : ℝ)) ≤
        (I.rowBound M Lb a).val := by
    intro a ha
    refine LapRnd118E.factor_bound M (I.resid M Lb a) (I.magnitude M Lb a) q I.n hq1 hR24
      (by omega) hn22
      (fun hf => le_trans (Finset.sum_nonneg fun j _ => ?_) (hres a ha hf))
      (fun hf => le_trans (Finset.sum_nonneg fun j _ => hB0 _ _) (hmag a ha hf).1)
      (I.rowBound M Lb a) ?_ (hfin a ha)
    · split_ifs
      · exact hw0 _ _
      · exact le_refl _
    · unfold FrontInput.rowBound FrontInput.eta
      rw [hnAdd, Nat.mul_zero, Nat.add_zero]
  have hV0fin : ∀ a b, b ≤ a → a < I.n → ∀ c < np, (V0.hi a b c).IsFin ∧ (V0.lo a b c).IsFin := by
    intro a b hba ha c hc
    have h := (hmag a ha (hfb a ha).2.1).2 b hba c hc
    exact ⟨h.1, h.2 _ rfl⟩
  have hBom : ∀ a b, b ≤ a → a < I.n → B a b ≤ omegaMax := by
    intro a b hba ha
    have h := (hmag a ha (hfb a ha).2.1).1
    have h1 : B a b ≤ ∑ j ∈ Finset.range I.n, B (max a j) (min a j) := by
      have h2 := Finset.single_le_sum (f := fun j => B (max a j) (min a j))
        (fun j _ => hB0 _ _) (Finset.mem_range.mpr (lt_of_le_of_lt hba ha))
      simpa only [max_eq_left hba, min_eq_right hba] using h2
    exact (h1.trans h).trans ((le_abs_self _).trans (val_le _))
  have hB2 : ∀ a b c, c < 2 → c < np → |(V0.hi a b c).val| + |(V0.lo a b c).val| ≤ B a b := by
    intro a b c hc hcn
    show _ ≤ |(V0.hi a b 0).val| + (if I.cx then |(V0.hi a b 1).val| else 0) +
      (|(V0.lo a b 0).val| + (if I.cx then |(V0.lo a b 1).val| else 0))
    have h0 := abs_nonneg (V0.hi a b 0).val
    have h1 := abs_nonneg (V0.lo a b 0).val
    have h2 := abs_nonneg (V0.hi a b 1).val
    have h3 := abs_nonneg (V0.lo a b 1).val
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · split_ifs <;> linarith only [h0, h1, h2, h3]
    · have hcx : I.cx = true := by
        cases h : I.cx
        · rw [hnp, h] at hcn; simp [nParts] at hcn
        · rfl
      rw [if_pos hcx, if_pos hcx]
      linarith only [h0, h1]

  have hchain : ∀ a b, b ≤ a → a < I.n → ∀ (R : ℕ) (V : ℕ → PairEntry) (pr : ℕ → ℕ × ℕ),
      1 ≤ R → R ≤ q → V 0 = V0.entry a b →
      (∀ r < R, ∀ c < np, (V r c).1.IsFin → (V r c).2.IsFin →
        |(V r c).1.val + (V r c).2.val| ≤ omegaMax + tw 970 - tw 940 →
        (|(V r c).2.val| ≤ tw 1000 ∨
          |(V r c).1.val| + |(V r c).2.val| ≤ omegaMax + tw 970 - tw 940) →
        ∀ z : ℂ, z = ∑ j ∈ Finset.Ico (pr r).1 (pr r).2, Fv a j * conj (Fv b j) →
        ∀ zc : ℝ, zc = (if c = 0 then z.re else z.im) →
        ‖z‖ ≤ 1 ∧ (V (r + 1) c).1.IsFin ∧ (V (r + 1) c).2.IsFin ∧
          |(V (r + 1) c).1.val + (V (r + 1) c).2.val - (((V r c).1.val + (V r c).2.val) - zc)| ≤
            (6 / 5 : ℝ) * u ^ 2 * |(V (r + 1) c).1.val| +
              (2 : ℝ) ^ (-151 : ℤ) *
                ((201 / 100 : ℝ) * |zc| + |(V r c).1.val| + |(V r c).2.val|) ∧
          |(V (r + 1) c).2.val| ≤ u * |(V (r + 1) c).1.val|) →
      (∀ c < np, (V R c).2.IsFin ∧ |(V R c).2.val| ≤ u * |(V R c).1.val|) ∧
      ‖entryValue I.cx (V R) - (entryValue I.cx (V0.entry a b) -
          ∑ r ∈ Finset.range R, ∑ j ∈ Finset.Ico (pr r).1 (pr r).2, Fv a j * conj (Fv b j))‖ ≤
        (5 / 4 : ℝ) * u ^ 2 * ((q : ℝ) * B a b + (q : ℝ) * ((q : ℝ) + 1) / 2) := by
    intro a b hba ha R V pr hR1 hRq hV hst
    set H : ℕ → ℕ → ℝ := fun r c => if c < np then (V r c).1.val else 0 with hH
    set L : ℕ → ℕ → ℝ := fun r c => if c < np then (V r c).2.val else 0 with hL
    set Z : ℕ → ℂ := fun r => ∑ j ∈ Finset.Ico (pr r).1 (pr r).2, Fv a j * conj (Fv b j) with hZ
    set Q : ℕ → ℕ → Prop := fun r c => c < np → (V r c).1.IsFin ∧ (V r c).2.IsFin with hQ
    have hR24' : R ≤ 2 ^ 24 := le_of_lt (lt_of_le_of_lt hRq hR24)
    have hHb : ∀ r ≤ R, ∀ c < 2, |H r c| ≤ omegaMax := by
      intro r _ c _
      simp only [hH]
      split_ifs
      · exact val_le _
      · rw [abs_zero]; exact (abs_nonneg _).trans (val_le float64Zero)
    have hLb : ∀ r ≤ R, ∀ c < 2, |L r c| ≤ omegaMax := by
      intro r _ c _
      simp only [hL]
      split_ifs
      · exact val_le _
      · rw [abs_zero]; exact (abs_nonneg _).trans (val_le float64Zero)
    have hHL0 : ∀ c < 2, |H 0 c| + |L 0 c| ≤ omegaMax := by
      intro c hc
      simp only [hH, hL]
      split_ifs with h
      · rw [hV]
        exact (hB2 a b c hc h).trans (hBom a b hba ha)
      · rw [abs_zero, add_zero]; exact (abs_nonneg _).trans (val_le float64Zero)
    have hQ0 : ∀ c < 2, Q 0 c := by
      intro c _ hc
      rw [hV]
      exact hV0fin a b hba ha c hc
    have hrun := LapRnd118J.chain_run R hR24' H L Z Q hHb hLb hHL0 hQ0
      (by
        intro r hr c hc hQr hbd hside
        dsimp only
        by_cases hcn : c < np
        · have hf := hQr hcn
          have eH : H r c = (V r c).1.val := by simp only [hH, if_pos hcn]
          have eL : L r c = (V r c).2.val := by simp only [hL, if_pos hcn]
          have eH' : H (r + 1) c = (V (r + 1) c).1.val := by simp only [hH, if_pos hcn]
          have eL' : L (r + 1) c = (V (r + 1) c).2.val := by simp only [hL, if_pos hcn]
          rw [eH, eL] at hbd hside
          have h := hst r hr c hcn hf.1 hf.2 hbd hside (Z r) rfl _ rfl
          obtain ⟨hz1, hf1, hf2, hbound, hlo⟩ := h
          rw [eH, eL, eH', eL']
          refine ⟨fun _ => ⟨hf1, hf2⟩, ?_, fun _ => hz1, hbound, hlo⟩
          split_ifs
          · exact (Complex.abs_re_le_norm _).trans hz1
          · exact (Complex.abs_im_le_norm _).trans hz1
        · have hc1 : c = 1 := by omega
          have hcx : I.cx = false := by
            cases h : I.cx
            · rfl
            · rw [hnp, h] at hcn; simp [nParts] at hcn; omega
          have hzim : (Z r).im = 0 := by
            simp only [hZ, Complex.im_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [Complex.mul_im, Complex.conj_im, hFreal hcx a j, hFreal hcx b j]
            ring
          have e : ∀ r, H r c = 0 ∧ L r c = 0 := by
            intro r
            simp only [hH, hL, if_neg hcn, and_self]
          subst hc1
          rw [if_neg (by omega), hzim, (e r).1, (e r).2, (e (r + 1)).1, (e (r + 1)).2]
          refine ⟨fun h => absurd h hcn, by simp, fun h => by omega, ?_, by simp⟩
          norm_num)
    have hz : ∀ r < R, ‖Z r‖ ≤ 1 := fun r hr => ((hrun r hr 0 (by omega)).2.2.1) rfl
    have herr := LapRnd118H.chain_error R hR1 hR24' H L Z hz hHb hLb hHL0
      (fun r hr c hc _ _ => (hrun r hr c hc).2.2.2)
    have hval : ∀ r, entryValue I.cx (V r) = (⟨H r 0 + L r 0, H r 1 + L r 1⟩ : ℂ) := by
      intro r
      apply Complex.ext
      · show (V r 0).1.val + (V r 0).2.val = H r 0 + L r 0
        simp only [hH, hL, if_pos hnp0]
      · show (if I.cx then (V r 1).1.val + (V r 1).2.val else 0) = H r 1 + L r 1
        cases hcx : I.cx
        · have h1 : ¬ 1 < np := by rw [hnp, hcx]; decide
          simp only [hH, hL, if_neg h1, Bool.false_eq_true, if_false, add_zero]
        · have h1 : 1 < np := by rw [hnp, hcx]; decide
          simp only [hH, hL, if_pos h1, if_true]
    refine ⟨fun c hc => ?_, ?_⟩
    · have h := herr.1 (R - 1) (by omega) c (by omega)
      have hQR := (hrun (R - 1) (by omega) c (by omega)).1
      rw [show R - 1 + 1 = R by omega] at h hQR
      exact ⟨(hQR hc).2, by simpa only [hH, hL, if_pos hc] using h⟩
    · rw [← hV, hval R, hval 0]
      refine herr.2.trans ?_
      have hb0 : |H 0 0| + |L 0 0| + |H 0 1| + |L 0 1| = B a b := by
        show _ = |(V0.hi a b 0).val| + (if I.cx then |(V0.hi a b 1).val| else 0) +
          (|(V0.lo a b 0).val| + (if I.cx then |(V0.lo a b 1).val| else 0))
        have e0 : H 0 0 = (V0.hi a b 0).val ∧ L 0 0 = (V0.lo a b 0).val := by
          simp only [hH, hL, if_pos hnp0, hV]
          exact ⟨rfl, rfl⟩
        rw [e0.1, e0.2]
        cases hcx : I.cx
        · have h1 : ¬ 1 < np := by rw [hnp, hcx]; decide
          simp only [hH, hL, if_neg h1, abs_zero, Bool.false_eq_true, if_false, add_zero]
        · have h1 : 1 < np := by rw [hnp, hcx]; decide
          have e1 : H 0 1 = (V0.hi a b 1).val ∧ L 0 1 = (V0.lo a b 1).val := by
            simp only [hH, hL, if_pos h1, hV]
            exact ⟨rfl, rfl⟩
          rw [e1.1, e1.2]
          simp only [if_true]
          ring
      rw [hb0]
      have hRq' : (R : ℝ) ≤ (q : ℝ) := by exact_mod_cast hRq
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 := mul_le_mul_of_nonneg_right hRq' (hB0 a b)
      have h2 : (R : ℝ) * ((R : ℝ) + 1) ≤ (q : ℝ) * ((q : ℝ) + 1) :=
        mul_le_mul hRq' (by linarith only [hRq']) (by linarith only [hR0]) (Nat.cast_nonneg q)
      linarith only [h1, h2]

  set Δ : ℕ → ℕ → ℝ := fun a b =>
    (5 / 4 : ℝ) * u ^ 2 * ((q : ℝ) * B a b + (q : ℝ) * ((q : ℝ) + 1) / 2) with hΔ
  have hsumF : ∀ a b, b < I.k → b ≤ a → ∑ c ∈ Finset.range I.k, Fv a c * conj (Fv b c) =
      ∑ c ∈ Finset.Ico 0 (blk b).2, Fv a c * conj (Fv b c) := by
    intro a b hb _
    have hPb' := hP0 b hb
    rw [← Finset.range_eq_Ico]
    refine (Finset.sum_subset (Finset.range_mono hPb'.2.2.2.2.1) fun c hc hc' => ?_).symm
    rw [Finset.mem_range] at hc hc'
    have h1 := hdisj b hb c (by omega) hc
    rw [hFv0 c hc b (lt_of_lt_of_le hPb'.2.2.2.1 h1), map_zero, mul_zero]
  have hposE : ∀ a b, b ≤ a → posFrontE M Lb I a b =
      entryValue I.cx (V0.entry a b) - (∑ c ∈ Finset.range I.k, Fv a c * conj (Fv b c)) -
        (if I.k ≤ b then entryValue I.cx ((I.S0 M Lb).entry a b) else 0) := by
    intro a b hba
    unfold posFrontE PairMat.herm
    rw [if_pos hba, if_pos hba]
    have h : (I.k ≤ a ∧ I.k ≤ b) ↔ I.k ≤ b := ⟨fun h => h.2, fun h => ⟨le_trans h hba, h⟩⟩
    simp only [h]
    rfl
  have hRRb : ∀ a b, b ≤ a → a < I.n → I.k ≤ b → ‖posFrontE M Lb I a b‖ ≤ Δ a b := by
    intro a b hba ha hkb
    have hkn' : I.k < I.n := lt_of_le_of_lt (le_trans hkb hba) ha
    set l := I.piecesRR M with hl
    have hlen := (rnd_117.2.1 M I hk1 hkn hblock).2 hkn'
    have hch : Chain 0 I.k l :=
      LapRnd118I.cutFR_chain M I.plan.nChan I.block I.mem hblock I.k I.n 0 I.k (Nat.zero_le _)
    have hcols : ∀ pq ∈ l, ∀ c, pq.1 ≤ c → c < pq.2 → c < I.k ∧ (blk c).1 ≤ b := by
      intro pq hpq c _ h2
      have h := NSOrbit.LapRnd118G.chain_mem hch pq hpq
      have hck : c < I.k := lt_of_lt_of_le h2 h.2.2
      exact ⟨hck, le_trans (hP0 c hck).2.2.1 (le_trans hck.le hkb)⟩
    set V : ℕ → PairEntry := fun r =>
      (l.take r).foldl (fun V pq => E.subtractPiece M Lb F a b V pq) (V0.entry a b) with hVd
    set pr : ℕ → ℕ × ℕ := fun r => l.getD r (0, 0) with hpr
    have hsteps := no_report_steps M Lb E F a b (0, 0) l (V0.entry a b) (hRR a b hkb hba ha)
    have h := hchain a b hba ha l.length V pr hlen.1 hlen.2 rfl (by
      intro r hr c hc hC1 hC2 hC12 hCs z hz zc hzc
      have hmem : pr r ∈ l := by
        simp only [hpr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        exact List.getElem_mem hr
      have hs := hsteps r hr
      have hnext : V (r + 1) = E.subtractPiece M Lb F a b (V r) (pr r) :=
        foldl_take_succ _ _ (0, 0) l r hr
      set pq := pr r with hpq
      obtain ⟨hNa, -, hNb, -, hnf⟩ := hs
      have hcb := hcols pq hmem
      have hca : ∀ c, pq.1 ≤ c → c < pq.2 → c < I.k ∧ (blk c).1 ≤ a := fun c h1 h2 =>
        ⟨(hcb c h1 h2).1, le_trans (hcb c h1 h2).2 hba⟩
      have hNa' : ToIntegersNoReport M Lb (pieceRow I.cx F a pq.1 pq.2) 90 (some 90) := by
        have h : ToIntegersNoReport M Lb (pieceRow I.cx F a pq.1 pq.2) I.bits
          (some (I.bits : ℤ)) := hNa
        rwa [hbits] at h
      have hNb' : ToIntegersNoReport M Lb (pieceRow I.cx F b pq.1 pq.2) 90 (some 90) := by
        have h : ToIntegersNoReport M Lb (pieceRow I.cx F b pq.1 pq.2) I.bits
          (some (I.bits : ℤ)) := hNb
        rwa [hbits] at h
      have hFA : ∀ (x : ℕ), x < I.n → (∀ c, pq.1 ≤ c → c < pq.2 → c < I.k ∧ (blk c).1 ≤ x) →
          ∀ cj, ∀ t < pq.2 - pq.1, Fv x (pq.1 + t) =
            cz (intEntry I.cx (E.readInts M Lb F x pq.1 pq.2 cj).n t) *
              ((2 : ℝ) ^ (-90 : ℤ) : ℝ) := by
        intro x hx hcols' cj t ht
        have hc := hcols' (pq.1 + t) (by omega) (by omega)
        rw [hentry _ x pq.1 t (fun p hp => hread x hx pq.1 pq.2 cj hcols' t ht p hp)]
        exact hFv1 _ hc.1 x hx hc.2
      have hbn : b < I.n := lt_of_le_of_lt hba ha
      have ho := LapRnd118I.step_pair M Lb I.plan I.cx hO hTests hKinds hPc hPb F F a b pq.1 pq.2
        hNa' hNb' false false (E.readInts M Lb F a pq.1 pq.2 false)
        (E.readInts M Lb F b pq.1 pq.2 I.cx) (hreadI _ _ _ _) (hreadI _ _ _ _) (Fv a) (Fv b)
        (hFA a ha hca false) (hFA b hbn hcb I.cx) (V r) c hc hC1 hC2 hC12 hCs
        (productOfIntegers M Lb I.plan (E.readInts M Lb F a pq.1 pq.2 false)
          (E.readInts M Lb F b pq.1 pq.2 I.cx)
          ((E.readInts M Lb F a pq.1 pq.2 false).residues I.plan)
          ((E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan) minusOne (V r) c)
        rfl (by
          have h := hnf c hc
          have e : E.rightResidues (E.readInts M Lb F b pq.1 pq.2 I.cx) pq.1 =
              (E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan := LapRnd118I.negate_nil _ _ _
          rw [show E.rightResidues (E.readInts M Lb F b pq.1 pq.2 E.cx) pq.1 =
            (E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan from e] at h
          exact h)
        z hz zc hzc
      have hVn : V (r + 1) c =
          ((productOfIntegers M Lb I.plan (E.readInts M Lb F a pq.1 pq.2 false)
            (E.readInts M Lb F b pq.1 pq.2 I.cx)
            ((E.readInts M Lb F a pq.1 pq.2 false).residues I.plan)
            ((E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan) minusOne (V r) c).outHi,
          (productOfIntegers M Lb I.plan (E.readInts M Lb F a pq.1 pq.2 false)
            (E.readInts M Lb F b pq.1 pq.2 I.cx)
            ((E.readInts M Lb F a pq.1 pq.2 false).residues I.plan)
            ((E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan) minusOne (V r) c).outLo) := by
        rw [hnext]
        have e : E.rightResidues (E.readInts M Lb F b pq.1 pq.2 I.cx) pq.1 =
            (E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan := LapRnd118I.negate_nil _ _ _
        show (_, _) = (_, _)
        rw [← e]
        rfl
      rw [hVn]
      exact ho)
    have hsum : ∑ r ∈ Finset.range l.length, ∑ j ∈ Finset.Ico (pr r).1 (pr r).2,
        Fv a j * conj (Fv b j) = ∑ c ∈ Finset.range I.k, Fv a c * conj (Fv b c) := by
      rw [sum_getD_map (0, 0) (fun p => ∑ j ∈ Finset.Ico p.1 p.2, Fv a j * conj (Fv b j)) l,
        sum_chain _ l 0 I.k hch, Finset.range_eq_Ico]
    have hS : entryValue I.cx ((I.S0 M Lb).entry a b) = entryValue I.cx (V l.length) := by
      have h : (I.S0 M Lb).entry a b = V l.length := by
        simp only [hVd, List.take_length]
        rfl
      rw [h]
    have h2 := h.2
    rw [hsum] at h2
    rw [hposE a b hba, if_pos hkb, hS, ← norm_neg]
    refine le_trans (le_of_eq ?_) h2
    congr 1
    ring
  have hresb : ∀ a b, b ≤ a → a < I.n → b < I.k → ∃ lo : ℕ → Float64Val,
      (∀ c < np, (lo c).IsFin ∧ |(lo c).val| ≤ u * |(W a b c).val|) ∧
      ‖posFrontE M Lb I a b‖ ≤
        (∑ c ∈ Finset.range np, |(W a b c).val + (lo c).val|) + Δ a b := by
    intro a b hba ha hbk
    have hbn : b < I.n := lt_of_le_of_lt hba ha
    have hPb' := hP0 b hbk
    set bb := blk b with hbb
    set init := (pcs b).dropLast with hinit
    set Ea : Elim := if a < I.k then E else E' with hEa
    have hEnt' := hEnt a b hbk hba ha
    rw [← hEa] at hEnt'
    have hEa1 : Ea = E ∨ Ea = E' := by
      rw [hEa]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hPiece : E.PiecesNoReport M Lb F a b (V0.entry a b) init := by
      have key : ∀ (l : List (ℕ × ℕ)) (V : PairEntry),
          E'.PiecesNoReport M Lb F a b V l → E.PiecesNoReport M Lb F a b V l := by
        intro l
        induction l with
        | nil => intro V h; exact h
        | cons pq l ih => intro V h; exact ⟨h.1, ih _ h.2⟩
      have h := hEnt'.1
      rcases hEa1 with he | he
      · rw [he] at h; exact h
      · rw [he] at h; exact key _ _ h
    have hParts : ToIntegersNoReport M Lb (pieceRow I.cx I.cand a bb.1 bb.2) 90 (some 90) ∧
        ToIntegersNoReport M Lb (pieceRow I.cx F b bb.1 bb.2) 90 (some 90) := by
      have h1 : ToIntegersNoReport M Lb (pieceRow I.cx I.cand a bb.1 bb.2) I.bits
            (some (I.bits : ℤ)) ∧
          ToIntegersNoReport M Lb (pieceRow I.cx F b bb.1 bb.2) I.bits (some (I.bits : ℤ)) := by
        rcases hEa1 with he | he <;> rw [he] at hEnt' <;> exact ⟨hEnt'.2.1, hEnt'.2.2.1⟩
      rwa [hbits] at h1
    have hfail : ∀ c < np, ¬ (Ea.residualEntry M Lb (I.before M Lb) 0 I.k a b c).fail := by
      intro c hc
      rcases hEa1 with he | he
      · have h := hEnt'.2.2.2.2 c (by rw [he]; exact hc)
        exact h
      · have h := hEnt'.2.2.2.2 c (by rw [he]; exact hc)
        exact h
    have hbb2 : bb.2 ≤ I.k := hPb'.2.2.2.2.1
    have hbb1 : bb.1 ≤ b := hPb'.2.2.1
    have hbbk : b < bb.2 := hPb'.2.2.2.1
    have hch : Chain 0 bb.1 init := hPb'.2.1
    set V1 : ℕ → PairEntry := fun r =>
      (init.take r).foldl (fun V pq => E.subtractPiece M Lb F a b V pq) (V0.entry a b) with hV1
    set oc : ℕ → CrtOut := fun c => Ea.residualEntry M Lb (I.before M Lb) 0 I.k a b c with hoc
    set V : ℕ → PairEntry := fun r =>
      if r ≤ init.length then V1 r else fun c => ((oc c).outHi, (oc c).outLo) with hVd
    set pr : ℕ → ℕ × ℕ := fun r => if r < init.length then init.getD r (0, 0) else bb with hpr
    have hRlen : init.length + 1 = (pcs b).length := by
      have h := congrArg List.length hPb'.1
      rw [List.length_append] at h
      exact h.symm
    have hlen := (rnd_117.2.1 M I hk1 hkn hblock).1 b hbk
    have hRq : init.length + 1 ≤ q := hRlen ▸ hlen.2
    have hsteps := no_report_steps M Lb E F a b (0, 0) init (V0.entry a b) hPiece
    have hbefore : ∀ c < np, (V1 init.length c).1.IsFin → (V1 init.length c).2.IsFin →
        |(V1 init.length c).1.val + (V1 init.length c).2.val| ≤ omegaMax + tw 970 - tw 940 →
        (I.before M Lb a b c).1.IsFin ∧ (I.before M Lb a b c).2.IsFin ∧
          (I.before M Lb a b c).1.val = (V1 init.length c).1.val ∧
          (I.before M Lb a b c).2.val = (V1 init.length c).2.val := by
      intro c hc hf1 hf2 hbd
      have hbe : E.beforeEntry M Lb V0 0 I.k a b = V1 init.length := by
        simp only [hV1, List.take_length]
        rfl
      by_cases hraise : a = b ∧ c = 0 ∧ a < I.k
      · have hb4 : I.before M Lb a b c =
            diagAdd M Lb (V1 init.length c) float64Zero float64One := by
          unfold FrontInput.before
          rw [if_pos hraise.1]
          unfold FrontInput.raisedZero diagAddMat PairMat.entry
          dsimp only
          rw [← hE, ← hV0, hbe, if_pos hraise, if_pos hraise]
          try rfl
        have hn : (V1 init.length c).1.val =
            M.rn ((V1 init.length c).1.val + (V1 init.length c).2.val) := by
          rcases Nat.eq_zero_or_pos init.length with h0 | hpos
          · have e : V1 init.length c = (V0.hi a b c, V0.lo a b c) := by
              rw [h0]; rfl
            have eV : V0.hi a b c = (I.shifted M Lb).hi a b c ∧
                V0.lo a b c = (I.shifted M Lb).lo a b c := by
              have hno : ¬ (b ≤ a ∧ I.k ≤ a ∧ a < I.n) := by omega
              rw [hV0]
              unfold FrontInput.V0 scaleMat
              exact ⟨if_neg hno, if_neg hno⟩
            have hsh : (I.shifted M Lb).hi a b c =
                (diagAdd M Lb ((I.scaled1 M).hi a b c, (I.scaled1 M).lo a b c) I.delta
                  minusOne).1 ∧
                (I.shifted M Lb).lo a b c =
                (diagAdd M Lb ((I.scaled1 M).hi a b c, (I.scaled1 M).lo a b c) I.delta
                  minusOne).2 := by
              unfold FrontInput.shifted diagAddMat
              exact ⟨if_pos hraise, if_pos hraise⟩
            rw [e] at hf2 ⊢
            simp only at hf2 ⊢
            rw [eV.2, hsh.2] at hf2
            rw [eV.1, eV.2, hsh.1, hsh.2]
            exact LapRnd118H.diag_normal M Lb _ _ _ hf2
          · have e : V1 init.length = E.subtractPiece M Lb F a b (V1 (init.length - 1))
                (init.getD (init.length - 1) (0, 0)) := by
              have h := foldl_take_succ (fun V pq => E.subtractPiece M Lb F a b V pq)
                (V0.entry a b) (0, 0) init (init.length - 1) (by omega)
              rw [show init.length - 1 + 1 = init.length by omega] at h
              exact h
            have h2 : ∃ x y, V1 init.length c = sumExact M x y := by
              rw [e]; exact ⟨_, _, rfl⟩
            obtain ⟨x, y, hxy⟩ := h2
            rw [hxy] at hf2 ⊢
            exact (LapRnd118H.sumExact_facts M x y hf2).2.2.2.2.2
        have hsum : |(V1 init.length c).1.val + (V1 init.length c).2.val| <
            omegaMax + tw 970 := lt_of_le_of_lt hbd (by
          have := LapRnd118A.tw_pos 940
          linarith only [this])
        have h := LapRnd118H.raised_zero M Lb hO _ _ hf1 hf2 hn hsum
        rw [hb4]
        exact h
      · have hb4 : I.before M Lb a b c = V1 init.length c := by
          unfold FrontInput.before
          split_ifs with hab
          · unfold FrontInput.raisedZero diagAddMat PairMat.entry
            dsimp only
            rw [← hE, ← hV0, hbe, if_neg hraise, if_neg hraise]
            try rfl
          · rw [← hE, ← hV0, hbe]
            try rfl
        rw [hb4]
        exact ⟨hf1, hf2, rfl, rfl⟩
    have h := hchain a b hba ha (init.length + 1) V pr (by omega) hRq (by
      simp only [hVd, if_pos (Nat.zero_le _), hV1, List.take_zero, List.foldl_nil]) (by
      intro r hr c hc hC1 hC2 hC12 hCs z hz zc hzc
      have hrl : r ≤ init.length := by omega
      have eVr : V r = V1 r := by simp only [hVd, if_pos hrl]
      rw [eVr] at hC1 hC2 hC12 hCs
      rw [eVr]
      rcases lt_or_eq_of_le hrl with hr' | hr'
      ·
        have eVn : V (r + 1) = V1 (r + 1) := by
          simp only [hVd, if_pos (Nat.succ_le_of_lt hr')]
        have epr : pr r = init.getD r (0, 0) := by simp only [hpr, if_pos hr']
        rw [epr] at hz
        have hmem : init.getD r (0, 0) ∈ init := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
          exact List.getElem_mem hr'
        have hs := hsteps r hr'
        have hnext : V1 (r + 1) =
            E.subtractPiece M Lb F a b (V1 r) (init.getD r (0, 0)) :=
          foldl_take_succ _ _ (0, 0) init r hr'
        set pq := init.getD r (0, 0) with hpq
        obtain ⟨hNa, -, hNb, -, hnf⟩ := hs
        have hcb : ∀ c, pq.1 ≤ c → c < pq.2 → c < I.k ∧ (blk c).1 ≤ b := by
          intro c _ h2
          have h := NSOrbit.LapRnd118G.chain_mem hch pq hmem
          have hcb' : c < b := by omega
          have hck : c < I.k := by omega
          exact ⟨hck, le_trans (hP0 c hck).2.2.1 hcb'.le⟩
        have hca : ∀ c, pq.1 ≤ c → c < pq.2 → c < I.k ∧ (blk c).1 ≤ a := fun c h1 h2 =>
          ⟨(hcb c h1 h2).1, le_trans (hcb c h1 h2).2 hba⟩
        have hNa' : ToIntegersNoReport M Lb (pieceRow I.cx F a pq.1 pq.2) 90 (some 90) := by
          have h : ToIntegersNoReport M Lb (pieceRow I.cx F a pq.1 pq.2) I.bits
            (some (I.bits : ℤ)) := hNa
          rwa [hbits] at h
        have hNb' : ToIntegersNoReport M Lb (pieceRow I.cx F b pq.1 pq.2) 90 (some 90) := by
          have h : ToIntegersNoReport M Lb (pieceRow I.cx F b pq.1 pq.2) I.bits
            (some (I.bits : ℤ)) := hNb
          rwa [hbits] at h
        have hFA : ∀ (x : ℕ), x < I.n → (∀ c, pq.1 ≤ c → c < pq.2 → c < I.k ∧ (blk c).1 ≤ x) →
            ∀ cj, ∀ t < pq.2 - pq.1, Fv x (pq.1 + t) =
              cz (intEntry I.cx (E.readInts M Lb F x pq.1 pq.2 cj).n t) *
                ((2 : ℝ) ^ (-90 : ℤ) : ℝ) := by
          intro x hx hcols' cj t ht
          have hc := hcols' (pq.1 + t) (by omega) (by omega)
          rw [hentry _ x pq.1 t (fun p hp => hread x hx pq.1 pq.2 cj hcols' t ht p hp)]
          exact hFv1 _ hc.1 x hx hc.2
        have ho := LapRnd118I.step_pair M Lb I.plan I.cx hO hTests hKinds hPc hPb F F a b pq.1 pq.2
          hNa' hNb' false false (E.readInts M Lb F a pq.1 pq.2 false)
          (E.readInts M Lb F b pq.1 pq.2 I.cx) (hreadI _ _ _ _) (hreadI _ _ _ _) (Fv a) (Fv b)
          (hFA a ha hca false) (hFA b hbn hcb I.cx) (V1 r) c hc hC1 hC2 hC12 hCs
          (productOfIntegers M Lb I.plan (E.readInts M Lb F a pq.1 pq.2 false)
            (E.readInts M Lb F b pq.1 pq.2 I.cx)
            ((E.readInts M Lb F a pq.1 pq.2 false).residues I.plan)
            ((E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan) minusOne (V1 r) c)
          rfl (by
            have h := hnf c hc
            have e : E.rightResidues (E.readInts M Lb F b pq.1 pq.2 I.cx) pq.1 =
                (E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan := LapRnd118I.negate_nil _ _ _
            rw [show E.rightResidues (E.readInts M Lb F b pq.1 pq.2 E.cx) pq.1 =
              (E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan from e] at h
            exact h)
          z hz zc hzc
        have hVn : V (r + 1) c =
            ((productOfIntegers M Lb I.plan (E.readInts M Lb F a pq.1 pq.2 false)
              (E.readInts M Lb F b pq.1 pq.2 I.cx)
              ((E.readInts M Lb F a pq.1 pq.2 false).residues I.plan)
              ((E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan) minusOne (V1 r) c).outHi,
            (productOfIntegers M Lb I.plan (E.readInts M Lb F a pq.1 pq.2 false)
              (E.readInts M Lb F b pq.1 pq.2 I.cx)
              ((E.readInts M Lb F a pq.1 pq.2 false).residues I.plan)
              ((E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan) minusOne (V1 r) c).outLo) := by
          rw [eVn, hnext]
          have e : E.rightResidues (E.readInts M Lb F b pq.1 pq.2 I.cx) pq.1 =
              (E.readInts M Lb F b pq.1 pq.2 I.cx).residues I.plan := LapRnd118I.negate_nil _ _ _
          show (_, _) = (_, _)
          rw [← e]
          rfl
        rw [hVn]
        exact ho
      ·
        subst hr'
        have eVn : V (init.length + 1) = fun c => ((oc c).outHi, (oc c).outLo) := by
          simp only [hVd, if_neg (Nat.not_succ_le_self _)]
        have epr : pr init.length = bb := by simp only [hpr, if_neg (lt_irrefl _)]
        rw [epr] at hz
        rw [eVn]
        obtain ⟨hb1, hb2, hb3, hb4⟩ := hbefore c hc hC1 hC2 hC12
        rw [← hb3, ← hb4] at hC12 hCs
        rw [← hb3, ← hb4]
        set A := E.candInts M Lb a bb.1 bb.2 with hA
        set Bx : RowInts := if Ea.leftAgain ∧ I.cx = false then E.candInts M Lb b bb.1 bb.2
          else E.readInts M Lb F b bb.1 bb.2 I.cx with hBx
        have hocc : oc c = productOfIntegers M Lb I.plan A Bx (A.residues I.plan)
            (Bx.residues I.plan) minusOne (I.before M Lb a b) c := by
          have e : ∀ X : RowInts, E.rightResidues X bb.1 = X.residues I.plan :=
            fun X => LapRnd118I.negate_nil _ _ _
          show Ea.residualEntry M Lb (I.before M Lb) 0 I.k a b c = _
          rw [← e Bx, hBx]
          rcases hEa1 with he | he
          · rw [he]; rfl
          · rw [he]; rfl
        have hcols : ∀ t < bb.2 - bb.1, bb.1 + t < I.k ∧ blk (bb.1 + t) = bb := by
          intro t ht
          refine ⟨by omega, hsame b hbk _ (show bb.1 ≤ bb.1 + t by omega)
            (show bb.1 + t < bb.2 by omega)⟩
        have hbb0 : blk bb.1 = bb := hsame b hbk _ le_rfl (lt_of_le_of_lt hbb1 hbbk)
        have hFc : ∀ x < I.n, bb.1 ≤ x → ∀ t < bb.2 - bb.1,
            Fv x (bb.1 + t) = cz (intEntry I.cx (E.candInts M Lb x bb.1 bb.2).n t) *
              ((2 : ℝ) ^ (-90 : ℤ) : ℝ) := by
          intro x hx hbx t ht
          have hc' := hcols t ht
          have h1 : intEntry I.cx (E.candInts M Lb x bb.1 bb.2).n t = cN x (bb.1 + t) := by
            refine hentry _ x bb.1 t fun p hp => ?_
            have h := hcandE x bb.1 t p hp (bb.1 + t) rfl (hc'.2.trans hbb0.symm)
              (by rw [hbb0])
            rwa [hbb0] at h
          rw [h1]
          exact hFv1 _ hc'.1 x hx (by rw [hc'.2]; exact hbx)
        have hFA : ∀ t < bb.2 - bb.1, Fv a (bb.1 + t) =
            cz (intEntry I.cx A.n t) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ) :=
          hFc a ha (le_trans hbb1 hba)
        have hstep : ∀ (Xb : PairMat) (qb : Bool),
            ToIntegersNoReport M Lb (pieceRow I.cx Xb b bb.1 bb.2) 90 (some 90) →
            Bx = toIntegers M Lb (pieceRow I.cx Xb b bb.1 bb.2) 90 (some 90) qb I.cx →
            (∀ t < bb.2 - bb.1, Fv b (bb.1 + t) =
              cz (intEntry I.cx Bx.n t) * ((2 : ℝ) ^ (-90 : ℤ) : ℝ)) →
            ‖z‖ ≤ 1 ∧ (oc c).outHi.IsFin ∧ (oc c).outLo.IsFin ∧
              |(oc c).outHi.val + (oc c).outLo.val -
                  (((I.before M Lb a b c).1.val + (I.before M Lb a b c).2.val) - zc)| ≤
                (6 / 5 : ℝ) * u ^ 2 * |(oc c).outHi.val| +
                  (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |zc| +
                    |(I.before M Lb a b c).1.val| + |(I.before M Lb a b c).2.val|) ∧
              |(oc c).outLo.val| ≤ u * |(oc c).outHi.val| := by
          intro Xb qb hNb hBq hFB
          exact LapRnd118I.step_pair M Lb I.plan I.cx hO hTests hKinds hPc hPb I.cand Xb a b
            bb.1 bb.2 hParts.1 hNb true qb A Bx (hcandI _ _ _) hBq (Fv a) (Fv b) hFA hFB
            (I.before M Lb a b) c hc hb1 hb2 hC12 hCs (oc c) hocc (hfail c hc) z hz zc hzc
        by_cases hcase : Ea.leftAgain ∧ I.cx = false
        · have hBe : Bx = E.candInts M Lb b bb.1 bb.2 := by rw [hBx, if_pos hcase]
          refine hstep I.cand true (hcand b hbk b hbn hbb1) ?_ ?_
          · rw [hBe, hcandI, hcase.2]
          · rw [hBe]
            exact hFc b hbn hbb1
        · have hBe : Bx = E.readInts M Lb F b bb.1 bb.2 I.cx := by rw [hBx, if_neg hcase]
          have hcb : ∀ c, bb.1 ≤ c → c < bb.2 → c < I.k ∧ (blk c).1 ≤ b := by
            intro c h1 h2
            have hck : c < I.k := by omega
            exact ⟨hck, by rw [hsame b hbk c h1 h2]; exact hbb1⟩
          refine hstep F false hParts.2 ?_ ?_
          · rw [hBe, hreadI]
          · intro t ht
            have hc' := hcb (bb.1 + t) (by omega) (by omega)
            rw [hBe, hentry _ b bb.1 t
              (fun p hp => hread b hbn bb.1 bb.2 I.cx hcb t ht p hp)]
            exact hFv1 _ hc'.1 b hbn hc'.2)
    have hVR : V (init.length + 1) = fun c => ((oc c).outHi, (oc c).outLo) := by
      simp only [hVd, if_neg (Nat.not_succ_le_self _)]
    have hWc : ∀ c, W a b c = (oc c).outHi := by
      intro c
      show (if a < I.k then ((I.elim M).residualEntry M Lb (I.before M Lb) 0 I.k a b c).outHi
        else (Elim.residualEntry M Lb { I.elim M with leftAgain := false } (I.before M Lb)
          0 I.k a b c).outHi) = (Ea.residualEntry M Lb (I.before M Lb) 0 I.k a b c).outHi
      rw [hEa]
      split_ifs <;> rfl
    have hsum : ∑ r ∈ Finset.range (init.length + 1), ∑ j ∈ Finset.Ico (pr r).1 (pr r).2,
        Fv a j * conj (Fv b j) = ∑ c ∈ Finset.range I.k, Fv a c * conj (Fv b c) := by
      rw [hsumF a b hbk hba, Finset.sum_range_succ, ← hbb]
      have e1 : ∑ r ∈ Finset.range init.length, ∑ j ∈ Finset.Ico (pr r).1 (pr r).2,
          Fv a j * conj (Fv b j) = ∑ j ∈ Finset.Ico 0 bb.1, Fv a j * conj (Fv b j) := by
        rw [← sum_chain (fun j => Fv a j * conj (Fv b j)) init 0 bb.1 hch,
          ← sum_getD_map (0, 0)]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        simp only [hpr, if_pos hr]
      have e2 : pr init.length = bb := by simp only [hpr, if_neg (lt_irrefl _)]
      rw [e1, e2, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (le_trans hbb1 hbbk.le)]
    refine ⟨fun c => (oc c).outLo, fun c hc => ?_, ?_⟩
    · have h1 := h.1 c hc
      rw [hVR] at h1
      rw [hWc]
      exact h1
    · have h2 := h.2
      rw [hsum, hVR] at h2
      have hE' : posFrontE M Lb I a b = entryValue I.cx (V0.entry a b) -
          ∑ c ∈ Finset.range I.k, Fv a c * conj (Fv b c) := by
        rw [hposE a b hba, if_neg (by omega), sub_zero]
      rw [hE']
      set X := entryValue I.cx (fun c => ((oc c).outHi, (oc c).outLo)) with hX
      set Y := entryValue I.cx (V0.entry a b) -
        ∑ c ∈ Finset.range I.k, Fv a c * conj (Fv b c) with hY
      have htri : ‖Y‖ ≤ ‖X‖ + ‖X - Y‖ := by
        have h := norm_sub_le X (X - Y)
        rwa [sub_sub_cancel] at h
      refine htri.trans (add_le_add ?_ h2)
      have hre : X.re = (W a b 0).val + (oc 0).outLo.val := by rw [hWc]; rfl
      have him : X.im = if I.cx then (W a b 1).val + (oc 1).outLo.val else 0 := by rw [hWc]; rfl
      refine (Complex.norm_le_abs_re_add_abs_im X).trans ?_
      rw [hre, him]
      cases hcx : I.cx
      · have h1 : np = 1 := by rw [hnp, hcx]; rfl
        rw [h1, Finset.sum_range_one]
        simp
      · have h1 : np = 2 := by rw [hnp, hcx]; rfl
        rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
        simp

  have hchoose : ∀ a b, ∃ lo : ℕ → Float64Val, b ≤ a → a < I.n → b < I.k →
      (∀ c < np, (lo c).IsFin ∧ |(lo c).val| ≤ u * |(W a b c).val|) ∧
      ‖posFrontE M Lb I a b‖ ≤
        (∑ c ∈ Finset.range np, |(W a b c).val + (lo c).val|) + Δ a b := by
    intro a b
    by_cases h : b ≤ a ∧ a < I.n ∧ b < I.k
    · obtain ⟨lo, hlo⟩ := hresb a b h.1 h.2.1 h.2.2
      exact ⟨lo, fun _ _ _ => hlo⟩
    · exact ⟨fun _ => float64Zero, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose lo hlo using hchoose
  have hsymm : ∀ a b, ‖posFrontE M Lb I a b‖ = ‖posFrontE M Lb I (max a b) (min a b)‖ := by
    have key : ∀ a b, a < b → posFrontE M Lb I a b = conj (posFrontE M Lb I b a) := by
      intro a b hab
      unfold posFrontE PairMat.herm
      have h1 : ¬ b ≤ a := by omega
      simp only [if_neg h1, if_pos hab.le, map_sub, map_sum, map_mul, Complex.conj_conj]
      have h2 : (I.k ≤ a ∧ I.k ≤ b) ↔ (I.k ≤ b ∧ I.k ≤ a) := and_comm
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      · simp only [h2]
        split_ifs
        · rfl
        · rw [map_zero]
    intro a b
    rcases lt_or_ge a b with h | h
    · rw [max_eq_right h.le, min_eq_left h.le, key a b h, Complex.norm_conj]
    · rw [max_eq_left h, min_eq_right h]
  have hΔ0 : ∀ a b, 0 ≤ Δ a b := by
    intro a b
    have := hB0 a b
    positivity
  set S := (Finset.range I.n).filter (fun j => min i j < I.k) with hS
  have hentry_le : ∀ j ∈ Finset.range I.n, ‖posFrontE M Lb I i j‖ ≤
      (if min i j < I.k then ∑ c ∈ Finset.range np,
        |(W (max i j) (min i j) c).val + (lo (max i j) (min i j) c).val| else 0) +
      Δ (max i j) (min i j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [hsymm]
    have hmm : min i j ≤ max i j := min_le_max
    have hmn : max i j < I.n := max_lt hi hj
    split_ifs with h
    · exact (hlo _ _ hmm hmn h).2
    · rw [zero_add]
      exact hRRb _ _ hmm hmn (Nat.le_of_not_lt h)
  obtain ⟨hrf, hmf, P, hrP, hnormal, hbound⟩ := hfb i hi
  have hkept : ∑ x ∈ S ×ˢ Finset.range np,
      |(W (max i x.1) (min i x.1) x.2).val + (lo (max i x.1) (min i x.1) x.2).val| ≤ P := by
    have hmemS : ∀ x ∈ S ×ˢ Finset.range np,
        min i x.1 ≤ max i x.1 ∧ max i x.1 < I.n ∧ min i x.1 < I.k ∧ x.2 < np := by
      intro x hx
      rw [Finset.mem_product, hS, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hx
      exact ⟨min_le_max, max_lt hi hx.1.1, hx.1.2, hx.2⟩
    refine LapRnd118E.kept_words (S ×ˢ Finset.range np)
      (fun x => W (max i x.1) (min i x.1) x.2) (fun x => lo (max i x.1) (min i x.1) x.2)
      (I.resid M Lb i).val P
      (fun x hx => ?_) (fun x hx => ?_) ?_ hrP hnormal
    · have h := hmemS x hx
      exact ((hlo _ _ h.1 h.2.1 h.2.2.1).1 x.2 h.2.2.2).1
    · have h := hmemS x hx
      exact ((hlo _ _ h.1 h.2.1 h.2.2.1).1 x.2 h.2.2.2).2
    · rw [Finset.sum_product]
      refine le_trans (le_of_eq ?_) (hres i hi hrf)
      rw [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · show _ = LapRnd118F.w1 I.cx W (max i j) (min i j)
        unfold LapRnd118F.w1 entryWordSum
        cases hcx : I.cx
        · have h1 : np = 1 := by rw [hnp, hcx]; rfl
          rw [h1, Finset.sum_range_one]
          simp
        · have h1 : np = 2 := by rw [hnp, hcx]; rfl
          rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
          simp
      · rfl
  have hrow : (∑ j ∈ Finset.range I.n, ‖posFrontE M Lb I i j‖) ≤
      P + (5 / 4 : ℝ) * u ^ 2 * ((q : ℝ) * (I.magnitude M Lb i).val +
        (I.n : ℝ) * ((q : ℝ) * ((q : ℝ) + 1) / 2)) := by
    refine (Finset.sum_le_sum hentry_le).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter, ← hS, ← Finset.sum_product (s := S) (t := Finset.range np)
        (f := fun x => |(W (max i x.1) (min i x.1) x.2).val +
          (lo (max i x.1) (min i x.1) x.2).val|)]
      exact hkept
    · have e : ∑ j ∈ Finset.range I.n, Δ (max i j) (min i j) =
          (5 / 4 : ℝ) * u ^ 2 * ((q : ℝ) * (∑ j ∈ Finset.range I.n, B (max i j) (min i j)) +
            (I.n : ℝ) * ((q : ℝ) * ((q : ℝ) + 1) / 2)) := by
        simp only [hΔ]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left (hmag i hi hmf).1 (Nat.cast_nonneg q))
        (le_refl _)
  have hm0 : 0 ≤ (I.magnitude M Lb i).val :=
    le_trans (Finset.sum_nonneg fun j _ => hB0 _ _) (hmag i hi hmf).1
  have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hn0 : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _
  have hfinal : (5 / 4 : ℝ) * ((q : ℝ) * (I.magnitude M Lb i).val +
        (I.n : ℝ) * ((q : ℝ) * ((q : ℝ) + 1) / 2)) + 4 * (I.n : ℝ) ≤
      4 * (q : ℝ) * ((I.magnitude M Lb i).val + ((q : ℝ) + 1) * (I.n : ℝ)) := by
    have h1 : 0 ≤ (q : ℝ) * (I.magnitude M Lb i).val :=
      mul_nonneg (by linarith only [hq1']) hm0
    have h2 : (2 : ℝ) ≤ (q : ℝ) * ((q : ℝ) + 1) := by nlinarith only [hq1']
    have h3 := mul_le_mul_of_nonneg_left h2 hn0
    nlinarith only [h1, h2, h3, hn0]
  have hmul := mul_le_mul_of_nonneg_left hfinal (sq_nonneg u)
  refine le_trans ?_ hbound
  linarith only [hrow, hmul]

end NSOrbit
