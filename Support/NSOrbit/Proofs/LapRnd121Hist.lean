import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd103Main
import NSOrbit.Proofs.Rnd116Main
import NSOrbit.Proofs.LapRnd121Neg

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd121Hist

def part (c : ℕ) (z : ℂ) : ℝ := if c = 0 then z.re else z.im

def Step (cx : Bool) (C C' : PairEntry) (z : ℂ) : Prop :=
  ‖z‖ ≤ 1 ∧ (cx = false → z.im = 0) ∧
  ∀ c < nParts cx, (C' c).1.IsFin ∧ (C' c).2.IsFin ∧
    |(C' c).1.val + (C' c).2.val - ((C c).1.val + (C c).2.val - part c z)| ≤
      (6 / 5 : ℝ) * u ^ 2 * |(C' c).1.val| +
        (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |part c z| + |(C c).1.val| + |(C c).2.val|) ∧
    |(C' c).2.val| ≤ u * |(C' c).1.val|

def StateOK (cx : Bool) (t : ℕ) (C : PairEntry) : Prop :=
  ∀ c < nParts cx, (C c).1.IsFin ∧ (C c).2.IsFin ∧
    (|(C c).1.val| + |(C c).2.val| ≤ omegaMax ∨
      (|(C c).1.val + (C c).2.val| ≤ omegaMax + (t : ℝ) * tw 920 ∧
        |(C c).2.val| ≤ u * |(C c).1.val|))

lemma val_le_omega {x : Float64Val} (hx : x.IsFin) : |x.val| ≤ omegaMax :=
  LapRnd118A.abs_val_le_omega hx

lemma u_nn : (0 : ℝ) ≤ u := by unfold u; positivity

lemma omega_lt : omegaMax ≤ tw 1024 := by
  have h := LapRnd118A.omega_split
  have := LapRnd118A.tw_nn 970
  linarith only [h, this]

lemma omega_nn : (0 : ℝ) ≤ omegaMax :=
  le_trans (LapRnd118A.tw_nn 0) (LapRnd118A.tw_le_omega (by norm_num))

lemma state_pre {cx : Bool} {t : ℕ} {C : PairEntry} (h : StateOK cx t C) (ht : t ≤ 2 ^ 24)
    (c : ℕ) (hc : c < nParts cx) :
    (C c).1.IsFin ∧ (C c).2.IsFin ∧
      |(C c).1.val + (C c).2.val| ≤ omegaMax + tw 970 - tw 940 ∧
      (|(C c).2.val| ≤ tw 1000 ∨
        |(C c).1.val| + |(C c).2.val| ≤ omegaMax + tw 970 - tw 940) := by
  obtain ⟨h1, h2, h3⟩ := h c hc
  have ht940 : tw 944 + tw 940 ≤ tw 970 := by
    have h := LapRnd118A.tw_double 944
    have h' := LapRnd118A.tw_le (show (940 : ℤ) ≤ 944 by norm_num)
    have h'' := LapRnd118A.tw_le (show (944 + 1 : ℤ) ≤ 970 by norm_num)
    linarith only [h, h', h'']
  have htR : (t : ℝ) * tw 920 ≤ tw 944 := by
    have h : (t : ℝ) ≤ tw 24 := by
      have e : tw 24 = ((2 ^ 24 : ℕ) : ℝ) := by unfold tw; norm_num
      rw [e]
      exact_mod_cast ht
    refine le_trans (mul_le_mul_of_nonneg_right h (LapRnd118A.tw_nn 920)) (le_of_eq ?_)
    rw [← LapRnd118A.tw_add]; norm_num
  have h940 : tw 940 ≤ tw 970 := LapRnd118A.tw_le (by norm_num)
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨h3, h4⟩
  · have h5 := abs_add_le (C c).1.val (C c).2.val
    have h6 := LapRnd118A.tw_nn 940
    have h7 : |(C c).1.val| + |(C c).2.val| ≤ omegaMax + tw 970 - tw 940 := by
      linarith only [h3, h940]
    exact ⟨le_trans h5 h7, Or.inr h7⟩
  · refine ⟨by linarith only [h3, htR, ht940], Or.inl ?_⟩
    have h5 := val_le_omega h1
    have h6 : u * |(C c).1.val| ≤ u * tw 1024 :=
      mul_le_mul_of_nonneg_left (le_trans h5 omega_lt) u_nn
    have h7 : u * tw 1024 = tw 971 := by rw [LapRnd118A.u_mul_tw]; norm_num
    have h8 := LapRnd118A.tw_le (show (971 : ℤ) ≤ 1000 by norm_num)
    linarith only [h4, h6, h7, h8]

lemma state_step {cx : Bool} {t : ℕ} {C C' : PairEntry} {z : ℂ} (h : StateOK cx t C)
    (hs : Step cx C C' z) : StateOK cx (t + 1) C' := by
  intro c hc
  obtain ⟨h1, h2, h3⟩ := h c hc
  obtain ⟨f1, f2, e, l⟩ := hs.2.2 c hc
  refine ⟨f1, f2, Or.inr ⟨?_, l⟩⟩
  have hz : |part c z| ≤ 1 := by
    unfold part
    split_ifs
    · exact le_trans (Complex.abs_re_le_norm z) hs.1
    · exact le_trans (Complex.abs_im_le_norm z) hs.1
  have hC : |(C c).1.val + (C c).2.val| ≤ omegaMax + (t : ℝ) * tw 920 := by
    rcases h3 with h3 | h3
    · have : (0 : ℝ) ≤ (t : ℝ) * tw 920 := mul_nonneg (Nat.cast_nonneg _) (LapRnd118A.tw_nn _)
      linarith only [h3, abs_add_le (C c).1.val (C c).2.val, this]
    · exact h3.1
  have hm : (2 : ℝ) ^ (-151 : ℤ) = tw (-151) := rfl
  rw [hm] at e
  have hb : (6 / 5 : ℝ) * u ^ 2 * |(C' c).1.val| +
      tw (-151) * ((201 / 100 : ℝ) * |part c z| + |(C c).1.val| + |(C c).2.val|) + 1 ≤
      tw 920 := by
    have a1 : (6 / 5 : ℝ) * u ^ 2 * |(C' c).1.val| ≤ (6 / 5 : ℝ) * tw 918 := by
      have h5 := le_trans (val_le_omega f1) omega_lt
      have h6 : u ^ 2 * |(C' c).1.val| ≤ u ^ 2 * tw 1024 :=
        mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      have h7 : u ^ 2 * tw 1024 = tw 918 := by
        rw [sq, mul_assoc, LapRnd118A.u_mul_tw, LapRnd118A.u_mul_tw]; norm_num
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7 ▸ h6) (by norm_num)
    have a2 : tw (-151) * ((201 / 100 : ℝ) * |part c z| + |(C c).1.val| + |(C c).2.val|) ≤
        tw 876 := by
      have h5 := le_trans (val_le_omega h1) omega_lt
      have h6 := le_trans (val_le_omega h2) omega_lt
      have h8 : (4 : ℝ) ≤ tw 1024 := by
        have h := LapRnd118A.tw_le (show (2 : ℤ) ≤ 1024 by norm_num)
        have h' : tw 2 = 4 := by unfold tw; norm_num
        linarith only [h, h']
      have h9 : tw (-151) * (4 * tw 1024) = tw 875 := by
        rw [show (4 : ℝ) = tw 2 by unfold tw; norm_num, ← LapRnd118A.tw_add,
          ← LapRnd118A.tw_add]; norm_num
      have h10 := LapRnd118A.tw_le (show (875 : ℤ) ≤ 876 by norm_num)
      have h11 : (201 / 100 : ℝ) * |part c z| + |(C c).1.val| + |(C c).2.val| ≤
          4 * tw 1024 := by
        linarith only [hz, h5, h6, h8]
      refine le_trans (mul_le_mul_of_nonneg_left h11 (LapRnd118A.tw_nn _)) ?_
      linarith only [h9, h10]
    have a3 : (6 / 5 : ℝ) * tw 918 + tw 876 + 1 ≤ tw 920 := by
      have d1 := LapRnd118A.tw_double 918
      have d2 := LapRnd118A.tw_double 919
      have d3 := LapRnd118A.tw_le (show (876 : ℤ) ≤ 918 by norm_num)
      have d4 := LapRnd118A.tw_le (show (0 : ℤ) ≤ 918 by norm_num)
      have d6 : tw 0 = 1 := by unfold tw; norm_num
      rw [show (918 : ℤ) + 1 = 919 by norm_num] at d1
      rw [show (919 : ℤ) + 1 = 920 by norm_num] at d2
      have d5 := LapRnd118A.tw_nn 918
      linarith only [d1, d2, d3, d4, d5, d6]
    linarith only [a1, a2, a3]
  have key : |(C' c).1.val + (C' c).2.val| ≤ |(C c).1.val + (C c).2.val| + tw 920 := by
    have h5 := abs_sub_abs_le_abs_sub ((C' c).1.val + (C' c).2.val)
      ((C c).1.val + (C c).2.val - part c z)
    have h6 := abs_sub ((C c).1.val + (C c).2.val) (part c z)
    linarith only [h5, h6, e, hz, hb]
  push_cast
  linarith only [key, hC]

lemma history_seq (cx : Bool) (R : ℕ) (P : ℕ → PairEntry) (Z : ℕ → ℂ) (hR1 : 1 ≤ R)
    (hR : R ≤ 2 ^ 24)
    (h0 : ∀ c < nParts cx, (P 0 c).1.IsFin ∧ (P 0 c).2.IsFin ∧
      |(P 0 c).1.val| + |(P 0 c).2.val| ≤ omegaMax)
    (hstep : ∀ t < R, StateOK cx t (P t) → Step cx (P t) (P (t + 1)) (Z t)) :
    ‖entryValue cx (P R) - (entryValue cx (P 0) - ∑ t ∈ Finset.range R, Z t)‖ ≤
        (5 / 4 : ℝ) * u ^ 2 * ((R : ℝ) * (∑ c ∈ Finset.range (nParts cx),
          (|(P 0 c).1.val| + |(P 0 c).2.val|)) + (R : ℝ) * ((R : ℝ) + 1) / 2) ∧
      (∀ c < nParts cx, (P R c).1.IsFin ∧ (P R c).2.IsFin ∧
        |(P R c).2.val| ≤ u * |(P R c).1.val|) := by
  have hstate : ∀ t ≤ R, StateOK cx t (P t) := by
    intro t
    induction t with
    | zero => intro _ c hc; exact ⟨(h0 c hc).1, (h0 c hc).2.1, Or.inl (h0 c hc).2.2⟩
    | succ t ih =>
      intro ht
      have h := ih (by omega)
      exact state_step h (hstep t (by omega) h)
  have hsteps : ∀ t < R, Step cx (P t) (P (t + 1)) (Z t) := fun t ht =>
    hstep t ht (hstate t ht.le)
  have hlast : ∀ c < nParts cx, (P R c).1.IsFin ∧ (P R c).2.IsFin ∧
      |(P R c).2.val| ≤ u * |(P R c).1.val| := by
    intro c hc
    have h := (hsteps (R - 1) (by omega)).2.2 c hc
    rw [show R - 1 + 1 = R by omega] at h
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  refine ⟨?_, hlast⟩
  set h : Fin (R + 1) → Fin 2 → ℝ := fun k c =>
    if c.val < nParts cx then (P k.val c.val).1.val else 0 with hh
  set l : Fin (R + 1) → Fin 2 → ℝ := fun k c =>
    if c.val < nParts cx then (P k.val c.val).2.val else 0 with hl
  have hn1 : 1 ≤ nParts cx := by unfold nParts; split_ifs <;> omega
  have hval : ∀ k : Fin (R + 1),
      (⟨h k 0 + l k 0, h k 1 + l k 1⟩ : ℂ) = entryValue cx (P k.val) := by
    intro k
    unfold entryValue
    cases cx
    · apply Complex.ext <;> simp [hh, hl, nParts]
    · apply Complex.ext <;> simp [hh, hl, nParts]
  have h116 := rnd_116 R h l (fun r => Z r.val) hR1 hR
  dsimp only at h116
  have hb0 : |h 0 0| + |l 0 0| + |h 0 1| + |l 0 1| =
      ∑ c ∈ Finset.range (nParts cx), (|(P 0 c).1.val| + |(P 0 c).2.val|) := by
    cases cx
    · simp [hh, hl, nParts]
    · simp [hh, hl, nParts, Finset.sum_range_succ]; ring
  rw [hb0] at h116
  have hsum := h116 (fun r => (hsteps r.val r.isLt).1) (fun r c => by
    have hs := hsteps r.val r.isLt
    by_cases hc : c.val < nParts cx
    · have h2 := hs.2.2 c.val hc
      have hz : (if c = 0 then (Z r.val).re else (Z r.val).im) = part c.val (Z r.val) := by
        unfold part
        by_cases h0 : c = 0
        · rw [if_pos h0, if_pos (by rw [h0]; rfl)]
        · rw [if_neg h0, if_neg (fun h => h0 (Fin.ext (by simpa using h)))]
      rw [hz]
      simp only [hh, hl, Fin.val_succ, Fin.val_castSucc, if_pos hc]
      exact ⟨h2.2.2.1, h2.2.2.2⟩
    · have hcx : cx = false := by
        cases hcx : cx
        · rfl
        · rw [hcx] at hc; simp [nParts] at hc; have := c.isLt; omega
      have hc1 : c = 1 := by
        have h2 := c.isLt
        rw [hcx] at hc
        simp [nParts] at hc
        exact Fin.ext (by simp; omega)
      have hz : (if c = 0 then (Z r.val).re else (Z r.val).im) = 0 := by
        rw [if_neg (by rw [hc1]; decide)]
        exact hs.2.1 hcx
      rw [hz]
      simp only [hh, hl, if_neg hc, abs_zero, mul_zero, add_zero, sub_zero, le_refl, and_self])
  have htel : entryValue cx (P R) - (entryValue cx (P 0) - ∑ t ∈ Finset.range R, Z t) =
      ∑ r : Fin R, (entryValue cx (P (r.val + 1)) - (entryValue cx (P r.val) - Z r.val)) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun r => entryValue cx (P (r + 1)) - (entryValue cx (P r) - Z r)) R]
    have h1 : ∀ r, entryValue cx (P (r + 1)) - (entryValue cx (P r) - Z r) =
        (entryValue cx (P (r + 1)) - entryValue cx (P r)) + Z r := fun r => by ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun r => entryValue cx (P r))]
    ring
  rw [htel]
  refine le_trans (norm_sum_le _ _) (le_trans (le_of_eq ?_) hsum)
  refine Finset.sum_congr rfl fun r _ => ?_
  have e1 := hval r.succ
  have e2 := hval r.castSucc
  rw [Fin.val_succ] at e1
  rw [Fin.val_castSucc] at e2
  rw [e1, e2]

lemma history_list (cx : Bool) (l : List (ℕ × ℕ)) (f : PairEntry → ℕ × ℕ → PairEntry)
    (z : ℕ × ℕ → ℂ) (V : PairEntry) (hR1 : 1 ≤ l.length) (hR : l.length ≤ 2 ^ 24)
    (h0 : ∀ c < nParts cx, (V c).1.IsFin ∧ (V c).2.IsFin ∧
      |(V c).1.val| + |(V c).2.val| ≤ omegaMax)
    (hstep : ∀ pre pq post, l = pre ++ pq :: post → StateOK cx pre.length (pre.foldl f V) →
      Step cx (pre.foldl f V) (f (pre.foldl f V) pq) (z pq)) :
    ‖entryValue cx (l.foldl f V) - (entryValue cx V - (l.map z).sum)‖ ≤
        (5 / 4 : ℝ) * u ^ 2 * ((l.length : ℝ) * (∑ c ∈ Finset.range (nParts cx),
          (|(V c).1.val| + |(V c).2.val|)) + (l.length : ℝ) * ((l.length : ℝ) + 1) / 2) ∧
      (∀ c < nParts cx, (l.foldl f V c).1.IsFin ∧ (l.foldl f V c).2.IsFin ∧
        |(l.foldl f V c).2.val| ≤ u * |(l.foldl f V c).1.val|) := by
  set Z : ℕ → ℂ := fun t => z (l.getD t (0, 0)) with hZ
  have hsum : ∑ t ∈ Finset.range l.length, Z t = (l.map z).sum := by
    have : ∀ m : List (ℕ × ℕ),
        ∑ t ∈ Finset.range m.length, z (m.getD t (0, 0)) = (m.map z).sum := by
      intro m
      induction m with
      | nil => simp
      | cons a m ih =>
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
        rw [ih, add_comm]
    exact this l
  have h := history_seq cx l.length (fun t => (l.take t).foldl f V) Z hR1 hR
    (by simpa using h0) (fun t ht hs => by
      have hsplit : l = l.take t ++ l[t] :: l.drop (t + 1) := by
        rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
      have hlen : (l.take t).length = t := by rw [List.length_take]; omega
      have h := hstep (l.take t) l[t] (l.drop (t + 1)) hsplit (by rw [hlen]; exact hs)
      have h1 : (l.take (t + 1)).foldl f V = f ((l.take t).foldl f V) l[t] := by
        rw [List.take_succ_eq_append_getElem ht, List.foldl_append]; rfl
      have h2 : Z t = z l[t] := by
        simp only [hZ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
          Option.getD_some]
      rw [h1, h2]
      exact h)
  simp only [List.take_length, List.take_zero, List.foldl_nil, hsum] at h
  exact h

noncomputable def zDot (cx : Bool) (neg : List ℕ) (c0 K : ℕ) (a b : ℕ → ℤ) : ℂ :=
  ∑ k ∈ Finset.range K,
    ((if c0 + k ∈ neg then -1 else 1 : ℝ) : ℂ) *
      (⟨((Rnd2aA.intEntry cx a k).1 : ℝ), ((Rnd2aA.intEntry cx a k).2 : ℝ)⟩ : ℂ) *
      (⟨((Rnd2aA.intEntryConj cx cx b k).1 : ℝ), ((Rnd2aA.intEntryConj cx cx b k).2 : ℝ)⟩ : ℂ) *
      (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ)

lemma sub_step (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (cx quant : Bool)
    (Ra Rb : Row) (K c0 : ℕ) (neg : List ℕ) (C : PairEntry) (t : ℕ)
    (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hKinds : P.KindsOK) (hPc : P.cplx = cx)
    (hPb : P.bits = 180)
    (hRacx : Ra.cx = cx) (hRbcx : Rb.cx = cx) (hKa : Ra.inner = K) (hKb : Rb.inner = K)
    (hsA : Ra.innerSign = 1 ∨ Ra.innerSign = -1) (hsB : Rb.innerSign = 1 ∨ Rb.innerSign = -1)
    (hNRa : ToIntegersNoReport M Lb Ra 90 (some 90))
    (hNRb : ToIntegersNoReport M Lb Rb 90 (some 90))
    (hC : StateOK cx t C) (ht : t ≤ 2 ^ 24)
    (A B : RowInts) (hA : A = toIntegers M Lb Ra 90 (some 90) quant false)
    (hB : B = toIntegers M Lb Rb 90 (some 90) false cx)
    (hfail : ∀ c < nParts cx, ¬ (productOfIntegers M Lb P A B (A.residues P)
      (negateColumns neg c0 B.inner (B.residues P)) float64One.neg C c).fail) :
    Step cx C (fun c =>
      let o := productOfIntegers M Lb P A B (A.residues P)
        (negateColumns neg c0 B.inner (B.residues P)) float64One.neg C c
      (o.outHi, o.outLo)) (zDot cx neg c0 K A.n B.n) := by
  set Na := Rnd2aA.intEntry cx A.n with hNa
  set Ns := LapRnd121Neg.sgnEntry neg c0 (Rnd2aA.intEntryConj cx cx B.n) with hNs
  set z := zDot cx neg c0 K A.n B.n with hz
  have hzD : z = (⟨(Rnd2aA.dotIntPart K Na Ns false : ℝ), (Rnd2aA.dotIntPart K Na Ns true : ℝ)⟩ : ℂ) *
      (((2 : ℝ) ^ (-180 : ℤ) : ℝ) : ℂ) := by
    have hsum_eq : (⟨(Rnd2aA.dotIntPart K Na Ns false : ℝ),
        (Rnd2aA.dotIntPart K Na Ns true : ℝ)⟩ : ℂ) =
        ∑ k ∈ Finset.range K, (⟨((Na k).1 : ℝ), ((Na k).2 : ℝ)⟩ : ℂ) *
          (⟨((Ns k).1 : ℝ), ((Ns k).2 : ℝ)⟩ : ℂ) := by
      apply Complex.ext <;> simp [Rnd2aA.dotIntPart, Complex.re_sum, Complex.im_sum]
    rw [hsum_eq, Finset.sum_mul, hz]
    unfold zDot
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hNa]
    congr 1
    have hs : (⟨((Ns k).1 : ℝ), ((Ns k).2 : ℝ)⟩ : ℂ) =
        ((if c0 + k ∈ neg then -1 else 1 : ℝ) : ℂ) *
          (⟨((Rnd2aA.intEntryConj cx cx B.n k).1 : ℝ),
            ((Rnd2aA.intEntryConj cx cx B.n k).2 : ℝ)⟩ : ℂ) := by
      simp only [hNs, LapRnd121Neg.sgnEntry]
      split_ifs
      · apply Complex.ext <;> simp
      · apply Complex.ext <;> simp
    rw [hs]
    ring
  have hzpart : ∀ c < 2, part c z =
      (Rnd2aA.dotIntPart K Na Ns (decide (c = 1)) : ℝ) * (2 : ℝ) ^ (-180 : ℤ) := by
    intro c hc
    rw [hzD]
    unfold part
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · rw [if_pos rfl, Complex.re_mul_ofReal]; rfl
    · rw [if_neg (by norm_num), Complex.im_mul_ofReal]; rfl
  have h2 : nParts cx ≤ 2 := by unfold nParts; split_ifs <;> omega
  have hrow : ∀ c < nParts cx,
      let o := productOfIntegers M Lb P A B (A.residues P)
        (negateColumns neg c0 B.inner (B.residues P)) float64One.neg C c
      o.outHi.IsFin ∧ o.outLo.IsFin ∧
        |o.outHi.val + o.outLo.val - ((C c).1.val + (C c).2.val - part c z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |o.outHi.val| +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |part c z| + |(C c).1.val| + |(C c).2.val|) ∧
        |o.outLo.val| ≤ u * |o.outHi.val| := by
    intro c hc
    obtain ⟨s1, s2, s3, s4⟩ := state_pre hC ht c hc
    have h := LapRnd121Neg.row_pair_neg M Lb P cx cx quant neg c0 Ra Rb K C c hO hT hKinds hPc
      hPb hRacx hRbcx hKa hKb hsA hsB hNRa hNRb hc s1 s2 s3 s4 A B hA hB _ rfl (hfail c hc) _ rfl
    obtain ⟨-, a, b, d, e⟩ := h
    have hp : part c z = (Rnd2aA.dotIntPart K Na Ns (decide (c = 1)) : ℝ) * (2 : ℝ) ^ (-180 : ℤ) :=
      hzpart c (lt_of_lt_of_le hc h2)
    have e1 : -((Rnd2aA.dotIntPart K Na Ns (decide (c = 1)) : ℤ) : ℝ) * (2 : ℝ) ^ (-180 : ℤ) =
        -part c z := by rw [hp]; ring
    rw [e1] at d
    rw [abs_neg, ← sub_eq_add_neg] at d
    exact ⟨a, b, d, e⟩
  refine ⟨?_, ?_, hrow⟩
  · have h102A := rnd_102 M Lb Ra 90 (some 90) quant false hO hsA hNRa
    have h102B := rnd_102 M Lb Rb 90 (some 90) false cx hO hsB hNRb
    dsimp only at h102A h102B
    rw [← hA] at h102A
    rw [← hB] at h102B
    obtain ⟨-, -, -, -, -, ha0, ha1, -, -, haSq, -, -, -, -, -⟩ := h102A
    obtain ⟨-, -, -, -, -, hb0, hb1, -, -, hbSq, -, -, -, -, -⟩ := h102B
    have hsum : ∀ (N : ℕ → ℤ × ℤ) (n : ℕ → ℤ), cx = true →
        (∀ k, (N k).1 ^ 2 + (N k).2 ^ 2 = n (2 * k) ^ 2 + n (2 * k + 1) ^ 2) →
        ∀ m : ℕ, ∑ k ∈ Finset.range m, (((N k).1 : ℝ) ^ 2 + ((N k).2 : ℝ) ^ 2) =
          ∑ a ∈ Finset.range (m * 2), ((n a : ℝ)) ^ 2 := by
      intro N n _ hpair m
      induction m with
      | zero => simp
      | succ k ih =>
        have h : ((N k).1 : ℝ) ^ 2 + ((N k).2 : ℝ) ^ 2 =
            (n (2 * k) : ℝ) ^ 2 + (n (2 * k + 1) : ℝ) ^ 2 := by
          exact_mod_cast hpair k
        rw [Finset.sum_range_succ, show (k + 1) * 2 = k * 2 + 2 by ring,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, h, show k * 2 = 2 * k by ring]
        ring
    have hAsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) ≤
        A.intNorm.val ^ 2 := by
      refine le_trans (le_of_eq ?_) haSq
      cases hcx : cx
      · simp [hNa, Rnd2aA.intEntry, Row.nVals, hRacx, hcx, nParts, hKa]
      · have h2 : Ra.nVals = K * 2 := by unfold Row.nVals; rw [hRacx, hcx, hKa]; rfl
        rw [h2]
        exact hsum Na A.n hcx (fun k => by simp [hNa, Rnd2aA.intEntry, hcx]) K
    have hBsq : ∑ k ∈ Finset.range K, (((Ns k).1 : ℝ) ^ 2 + ((Ns k).2 : ℝ) ^ 2) ≤
        B.intNorm.val ^ 2 := by
      have hsame : ∀ k, (((Ns k).1 : ℝ) ^ 2 + ((Ns k).2 : ℝ) ^ 2) =
          (((Rnd2aA.intEntryConj cx cx B.n k).1 : ℝ) ^ 2 +
            ((Rnd2aA.intEntryConj cx cx B.n k).2 : ℝ) ^ 2) := by
        intro k
        simp only [hNs, LapRnd121Neg.sgnEntry]
        split_ifs
        · simp
        · rfl
      rw [Finset.sum_congr rfl fun k _ => hsame k]
      refine le_trans (le_of_eq ?_) hbSq
      cases hcx : cx
      · simp [Rnd2aA.intEntryConj, Row.nVals, hRbcx, hcx, nParts, hKb]
      · have h2 : Rb.nVals = K * 2 := by unfold Row.nVals; rw [hRbcx, hcx, hKb]; rfl
        rw [h2]
        exact hsum _ B.n hcx (fun k => by simp [Rnd2aA.intEntryConj, hcx]) K
    have hd := LapRnd118D.dot_norm K Na Ns A.intNorm.val B.intNorm.val ha0 hb0 hAsq hBsq
    rw [hzD, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : A.intNorm.val * B.intNorm.val ≤ (2 : ℝ) ^ (90 : ℕ) * (2 : ℝ) ^ (90 : ℕ) :=
      mul_le_mul ha1 hb1 hb0 (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right (le_trans hd h1) (by positivity)) (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  · intro hcx
    rw [hzD, Complex.im_mul_ofReal]
    have h0 : Rnd2aA.dotIntPart K Na Ns true = 0 := by
      unfold Rnd2aA.dotIntPart
      rw [if_pos rfl]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : (Na k).2 = 0 := by simp [hNa, Rnd2aA.intEntry, hcx]
      have h2 : (Ns k).2 = 0 := by
        simp only [hNs, LapRnd121Neg.sgnEntry]
        split_ifs <;> simp [Rnd2aA.intEntryConj, hcx]
      rw [h1, h2]; ring
    show (Rnd2aA.dotIntPart K Na Ns true : ℝ) * _ = 0
    rw [h0]; simp

end NSOrbit.LapRnd121Hist
