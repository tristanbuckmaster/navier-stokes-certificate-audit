import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.Rnd107Main
import NSOrbit.Proofs.LapRnd118B
import NSOrbit.Proofs.LapRnd118C

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd118D

lemma f64_neg_one : f64 ((-1 : ℝ) * (2 : ℝ) ^ (0 : ℤ)) = float64One.neg := by
  have h : (-1 : ℝ) * (2 : ℝ) ^ (0 : ℤ) = -1 := by norm_num
  have h1 : IsFloat64 (-1 : ℝ) :=
    ⟨⟨-1, 0, by norm_num, by norm_num, by norm_num⟩, by
      have := RoundingBallsAux.isFloat64_one.2
      rwa [abs_neg]⟩
  rw [h, f64, dif_pos h1]; rfl

theorem dot_to_pair (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (cx : Bool) (K : ℕ)
    (res : ℕ → ℕ → ℕ) (Na Nb : ℕ → ℤ × ℤ) (aN bN : Float64Val) (C : PairEntry) (c : ℕ)
    (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hKinds : P.KindsOK) (hPc : P.cplx = cx)
    (hPb : P.bits = 180)
    (hreal : cx = false → ∀ k, (Na k).2 = 0 ∧ (Nb k).2 = 0)
    (hres : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let reN := Rnd2aA.dotIntPart K Na Nb false
      let imN := Rnd2aA.dotIntPart K Na Nb true
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ reN [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ reN + j * imN [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ reN - j * imN [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).1 * (Nb k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).2 * (Nb k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡
            (∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Nb k).1 + (Nb k).2)) [ZMOD (p : ℤ)])
    (haF : aN.IsFin) (ha0 : 0 ≤ aN.val) (ha1 : aN.val ≤ (2 : ℝ) ^ (90 : ℕ))
    (hbF : bN.IsFin) (hb0 : 0 ≤ bN.val) (hb1 : bN.val ≤ (2 : ℝ) ^ (90 : ℕ))
    (hAsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) ≤ aN.val ^ 2)
    (hBsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) ≤ bN.val ^ 2)
    (hc : c < nParts cx)
    (hC1 : (C c).1.IsFin) (hC2 : (C c).2.IsFin)
    (hC12 : |(C c).1.val + (C c).2.val| ≤ omegaMax + tw 970 - tw 940)
    (hCs : |(C c).2.val| ≤ tw 1000 ∨ |(C c).1.val| + |(C c).2.val| ≤ omegaMax + tw 970 - tw 940)
    (o : CrtOut)
    (ho : o = crtFinish M Lb P (accumulateDigits M P res (decide (c = 1)))
      (M.mul_ru (M.mul_ru aN bN) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
      (M.mul_rn float64One.neg (pow2i (-90))) (pow2i (-90)) (C c).1 (C c).2)
    (hfail : ¬ o.fail) (Z : ℝ)
    (hZ : Z = -((Rnd2aA.dotIntPart K Na Nb (decide (c = 1)) : ℤ) : ℝ) * (2 : ℝ) ^ (-180 : ℤ)) :
    |Z| ≤ 1 ∧ o.outHi.IsFin ∧ o.outLo.IsFin ∧
      |o.outHi.val + o.outLo.val - ((C c).1.val + (C c).2.val + Z)| ≤
        (6 / 5 : ℝ) * u ^ 2 * |o.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z| + |(C c).1.val| + |(C c).2.val|) ∧
      |o.outLo.val| ≤ u * |o.outHi.val| := by

  have hN := LapRnd118C.rnd110_N_le_pow K 90 90 180 (by norm_num) Na Nb aN.val bN.val
    ha0 hb0 ha1 hb1 hAsq hBsq
  have hNc : |Rnd2aA.dotIntPart K Na Nb (decide (c = 1))| ≤ (2 : ℤ) ^ (180 : ℕ) := by
    cases decide (c = 1)
    · exact hN.1
    · exact hN.2
  have hNcR : |((Rnd2aA.dotIntPart K Na Nb (decide (c = 1)) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (180 : ℕ) := by
    exact_mod_cast hNc
  have hbound := LapRnd118C.rnd110_bound_ok M aN bN 90 90 180 (by norm_num) (by norm_num)
    (by norm_num) haF hbF ha0 hb0 ha1 hb1
  have h107 := rnd_107 M P K Na Nb res hT hKinds
    (fun hcxF k _ => hreal (by rw [← hPc]; exact hcxF) k) hres
  have hdig : (∀ l < P.nDigits,
        (accumulateDigits M P res (decide (c = 1)) l).IsFin ∧
          (accumulateDigits M P res (decide (c = 1)) l).val =
            (⌊(accumulateDigits M P res (decide (c = 1)) l).val⌋ : ℝ) ∧
          0 ≤ ⌊(accumulateDigits M P res (decide (c = 1)) l).val⌋ ∧
          ⌊(accumulateDigits M P res (decide (c = 1)) l).val⌋ ≤
            ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) ∧
      (∑ l ∈ Finset.range P.nDigits,
          ⌊(accumulateDigits M P res (decide (c = 1)) l).val⌋ * (2 : ℤ) ^ (38 * l)) ≡
        Rnd2aA.dotIntPart K Na Nb (decide (c = 1)) [ZMOD (P.product : ℤ)] := by
    by_cases h1 : c = 1
    · have hcx : cx = true := by
        cases h : cx
        · rw [h] at hc; simp [nParts] at hc; omega
        · rfl
      simp only [h1, decide_true]
      exact h107.2 (by rw [hPc, hcx])
    · simp only [h1, decide_false]
      exact h107.1
  have hZ' : (-1 : ℝ) * (2 : ℝ) ^ (0 : ℤ) *
      ((Rnd2aA.dotIntPart K Na Nb (decide (c = 1)) : ℤ) : ℝ) * (2 : ℝ) ^ (-((90 : ℤ) + 90)) = Z := by
    rw [hZ, zpow_zero, show (-((90 : ℤ) + 90)) = -180 by norm_num]; ring
  have hZ1 : |Z| ≤ 1 := by
    rw [hZ, abs_mul, abs_neg, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    refine (mul_le_mul_of_nonneg_right hNcR (zpow_nonneg (by norm_num) _)).trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have h900 : |((Rnd2aA.dotIntPart K Na Nb (decide (c = 1)) : ℤ) : ℝ)| * (2 : ℝ) ^ (-(90 : ℤ)) ≤
        (2 : ℝ) ^ (900 : ℤ) ∧
      |((Rnd2aA.dotIntPart K Na Nb (decide (c = 1)) : ℤ) : ℝ)| * (2 : ℝ) ^ (-((90 : ℤ) + 90)) ≤
        (2 : ℝ) ^ (900 : ℤ) := by
    have key : ∀ e : ℤ, 180 + e ≤ 900 →
        |((Rnd2aA.dotIntPart K Na Nb (decide (c = 1)) : ℤ) : ℝ)| * (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (900 : ℤ) := by
      intro e he
      refine (mul_le_mul_of_nonneg_right hNcR (zpow_nonneg (by norm_num) _)).trans ?_
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact zpow_le_zpow_right₀ (by norm_num) (by simpa using he)
    exact ⟨key _ (by norm_num), key _ (by norm_num)⟩
  have hsc1 : M.mul_rn float64One.neg (pow2i (-90)) =
      M.mul_rn (f64 ((-1 : ℝ) * (2 : ℝ) ^ (0 : ℤ))) (pow2i (-(90 : ℤ))) := by
    rw [f64_neg_one]
  have h109 := LapRnd118B.crt_pair_big M Lb P (accumulateDigits M P res (decide (c = 1)))
    (fun l => ⌊(accumulateDigits M P res (decide (c = 1)) l).val⌋)
    (Rnd2aA.dotIntPart K Na Nb (decide (c = 1)))
    (M.mul_ru (M.mul_ru aN bN) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (C c).1 (C c).2 (-1) 0 90 90 hO hT (by rw [hPb]; norm_num)
    (by rw [hPb]; exact hNc) hdig.1 hdig.2 hbound.1 (by rw [hPb]; exact hbound.2)
    (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h900.1 h900.2 hC1 hC2 (by rw [hZ']; exact hZ1.trans (by norm_num)) hC12 hCs
    _ _ hsc1 rfl o ho hfail Z _ hZ'.symm rfl
  exact ⟨hZ1, h109.1, h109.2.1, by rw [add_comm (_ + _) Z, ← add_assoc]; exact h109.2.2.2.2.1,
    h109.2.2.2.2.2⟩

theorem row_pair (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (cx conjB : Bool)
    (Ra Rb : Row) (K : ℕ) (C : PairEntry) (c : ℕ)
    (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hKinds : P.KindsOK) (hPc : P.cplx = cx)
    (hPb : P.bits = 180)
    (hRacx : Ra.cx = cx) (hRbcx : Rb.cx = cx) (hKa : Ra.inner = K) (hKb : Rb.inner = K)
    (hsA : Ra.innerSign = 1 ∨ Ra.innerSign = -1) (hsB : Rb.innerSign = 1 ∨ Rb.innerSign = -1)
    (hNRa : ToIntegersNoReport M Lb Ra 90 (some 90))
    (hNRb : ToIntegersNoReport M Lb Rb 90 (some 90))
    (hc : c < nParts cx)
    (hC1 : (C c).1.IsFin) (hC2 : (C c).2.IsFin)
    (hC12 : |(C c).1.val + (C c).2.val| ≤ omegaMax + tw 970 - tw 940)
    (hCs : |(C c).2.val| ≤ tw 1000 ∨ |(C c).1.val| + |(C c).2.val| ≤ omegaMax + tw 970 - tw 940)
    (A B : RowInts) (hA : A = toIntegers M Lb Ra 90 (some 90) false false)
    (hB : B = toIntegers M Lb Rb 90 (some 90) false conjB)
    (o : CrtOut)
    (ho : o = productOfIntegers M Lb P A B (A.residues P) (B.residues P) float64One.neg C c)
    (hfail : ¬ o.fail) (Z : ℝ)
    (hZ : Z = -((Rnd2aA.dotIntPart K (Rnd2aA.intEntry cx A.n) (Rnd2aA.intEntryConj cx conjB B.n)
      (decide (c = 1)) : ℤ) : ℝ) * (2 : ℝ) ^ (-180 : ℤ)) :
    |Z| ≤ 1 ∧ o.outHi.IsFin ∧ o.outLo.IsFin ∧
      |o.outHi.val + o.outLo.val - ((C c).1.val + (C c).2.val + Z)| ≤
        (6 / 5 : ℝ) * u ^ 2 * |o.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z| + |(C c).1.val| + |(C c).2.val|) ∧
      |o.outLo.val| ≤ u * |o.outHi.val| := by
  have h102A := rnd_102 M Lb Ra 90 (some 90) false false hO hsA hNRa
  have h102B := rnd_102 M Lb Rb 90 (some 90) false conjB hO hsB hNRb
  dsimp only at h102A h102B
  rw [← hA] at h102A
  rw [← hB] at h102B
  obtain ⟨-, -, -, -, haF, ha0, ha1, -, -, haSq, -, -, -, hW4, hwdA⟩ := h102A
  obtain ⟨-, -, -, -, hbF, hb0, hb1, -, -, hbSq, -, -, -, -, hwdB⟩ := h102B
  have hAcx : A.cx = cx := by rw [hA]; exact hRacx
  have hBcx : B.cx = cx := by rw [hB]; exact hRbcx
  have hAin : A.inner = K := by rw [hA]; exact hKa
  have hAbits : A.bits = 90 := by rw [hA]; rfl
  have hBbits : B.bits = 90 := by rw [hB]; rfl
  have hArow : A.rowExp = 90 := by rw [hA]; rfl
  have hBrow : B.rowExp = 90 := by rw [hB]; rfl
  set Na := Rnd2aA.intEntry cx A.n with hNa
  set Nb := Rnd2aA.intEntryConj cx conjB B.n with hNb
  have hreal : cx = false → ∀ k, (Na k).2 = 0 ∧ (Nb k).2 = 0 := by
    intro h k
    simp [hNa, hNb, Rnd2aA.intEntry, Rnd2aA.intEntryConj, h]
  have hW1 : 0 < nWords 90 := by
    unfold nWords ceilDiv; norm_num
  have hres : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let res := modularTile P (padded128 A.inner) (A.residues P) (B.residues P)
      let N0 := Rnd2aA.dotIntPart K Na Nb false
      let N1 := Rnd2aA.dotIntPart K Na Nb true
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ N0 [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ N0 + j * N1 [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ N0 - j * N1 [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).1 * (Nb k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).2 * (Nb k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡ (∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Nb k).1 + (Nb k).2)) [ZMOD (p : ℤ)] := by
    intro m hm
    have hslotA : ∀ k < padded128 A.inner,
        let n1 := if k < K then (Na k).1 else 0
        let n2 := if k < K then (Na k).2 else 0
        (∀ r ∈ A.residues P m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
        (if P.cplx = false then ∃ r, A.residues P m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
         else if P.kind m = 1 then
           ∃ r0 r1, A.residues P m k = [r0, r1] ∧
             r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
             r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
         else
           ∃ r0 r1 r2, A.residues P m k = [r0, r1, r2] ∧
             r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
             r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]) := by
      intro k _
      have hbd_re := hwdA (k * nParts cx) 0 hW1
      have hbd_im := hwdA (k * nParts cx + 1) 0 hW1
      have hz_re : (if k * nParts cx < Ra.nVals then
            (if Ra.cx ∧ k * nParts cx % 2 = 1 ∧ false then -A.n (k * nParts cx) else A.n (k * nParts cx))
            else 0) = (if k < K then (Na k).1 else 0) := by
        cases hcx : cx
        · simp [hNa, Row.nVals, hRacx, hcx, nParts, Rnd2aA.intEntry, hKa]
        · simp [hNa, Row.nVals, hRacx, hcx, nParts, Rnd2aA.intEntry, hKa, mul_comm 2 k]
      have hz_im : P.cplx = true →
          (if k * nParts cx + 1 < Ra.nVals then
            (if Ra.cx ∧ (k * nParts cx + 1) % 2 = 1 ∧ false then -A.n (k * nParts cx + 1)
              else A.n (k * nParts cx + 1)) else 0) = (if k < K then (Na k).2 else 0) := by
        intro hpc
        have hcx : cx = true := hPc.symm.trans hpc
        have : k * 2 + 1 < K * 2 ↔ k < K := by omega
        simp [hNa, Row.nVals, hRacx, hcx, nParts, Rnd2aA.intEntry, hKa, mul_comm 2 k, this]
      have hp2w : (2 : ℤ) ^ (32 * nWords 90) = 2 * (2 : ℤ) ^ (32 * nWords 90 - 1) := by
        conv_lhs => rw [show 32 * nWords 90 = (32 * nWords 90 - 1) + 1 by omega, pow_succ]
        ring
      have hNre : |if k < K then (Na k).1 else 0| < (2 : ℤ) ^ (32 * nWords 90 - 1) := by
        rw [← hz_re]
        exact abs_lt.mpr ⟨by linarith [hbd_re.1], by linarith [hbd_re.2.1, hp2w]⟩
      have hNim : P.cplx = true → |if k < K then (Na k).2 else 0| < (2 : ℤ) ^ (32 * nWords 90 - 1) := by
        intro hpc; rw [← hz_im hpc]
        exact abs_lt.mpr ⟨by linarith [hbd_im.1], by linarith [hbd_im.2.1, hp2w]⟩
      have hr : A.residues P m k =
          emitResidues P (nWords 90) m (A.word (k * nParts cx)) (A.word (k * nParts cx + 1)) := by
        unfold RowInts.residues; rw [hAbits, hAcx]
      rw [hr]
      refine LapRnd118C.emitResidues_spec P (nWords 90) m _ _ _ _ hKinds hT.2.1 hm hW1 hW4 hNre hNim ?_ ?_
      · intro t ht; rw [← hz_re]; exact (hwdA (k * nParts cx) t ht).2.2
      · intro hpc t ht; rw [← hz_im hpc]; exact (hwdA (k * nParts cx + 1) t ht).2.2
    have hslotB : ∀ k < padded128 A.inner,
        let n1 := if k < K then (Nb k).1 else 0
        let n2 := if k < K then (Nb k).2 else 0
        (∀ r ∈ B.residues P m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
        (if P.cplx = false then ∃ r, B.residues P m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
         else if P.kind m = 1 then
           ∃ r0 r1, B.residues P m k = [r0, r1] ∧
             r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
             r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
         else
           ∃ r0 r1 r2, B.residues P m k = [r0, r1, r2] ∧
             r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
             r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]) := by
      intro k _
      have hbd_re := hwdB (k * nParts cx) 0 hW1
      have hbd_im := hwdB (k * nParts cx + 1) 0 hW1
      have hz_re : (if k * nParts cx < Rb.nVals then
            (if Rb.cx ∧ k * nParts cx % 2 = 1 ∧ conjB then -B.n (k * nParts cx) else B.n (k * nParts cx))
            else 0) = (if k < K then (Nb k).1 else 0) := by
        cases hcx : cx
        · simp [hNb, Row.nVals, hRbcx, hcx, nParts, Rnd2aA.intEntryConj, hKb]
        · simp [hNb, Row.nVals, hRbcx, hcx, nParts, Rnd2aA.intEntryConj, hKb, mul_comm 2 k]
      have hz_im : P.cplx = true →
          (if k * nParts cx + 1 < Rb.nVals then
            (if Rb.cx ∧ (k * nParts cx + 1) % 2 = 1 ∧ conjB then -B.n (k * nParts cx + 1)
              else B.n (k * nParts cx + 1)) else 0) = (if k < K then (Nb k).2 else 0) := by
        intro hpc
        have hcx : cx = true := hPc.symm.trans hpc
        have hodd : (k * 2 + 1) % 2 = 1 := by omega
        have hlt : k * 2 + 1 < K * 2 ↔ k < K := by omega
        cases conjB <;> simp [hNb, Row.nVals, hRbcx, hcx, nParts, Rnd2aA.intEntryConj, hKb, mul_comm 2 k, hodd, hlt]
      have hp2w : (2 : ℤ) ^ (32 * nWords 90) = 2 * (2 : ℤ) ^ (32 * nWords 90 - 1) := by
        conv_lhs => rw [show 32 * nWords 90 = (32 * nWords 90 - 1) + 1 by omega, pow_succ]
        ring
      have hNre : |if k < K then (Nb k).1 else 0| < (2 : ℤ) ^ (32 * nWords 90 - 1) := by
        rw [← hz_re]
        exact abs_lt.mpr ⟨by linarith [hbd_re.1], by linarith [hbd_re.2.1, hp2w]⟩
      have hNim : P.cplx = true → |if k < K then (Nb k).2 else 0| < (2 : ℤ) ^ (32 * nWords 90 - 1) := by
        intro hpc; rw [← hz_im hpc]
        exact abs_lt.mpr ⟨by linarith [hbd_im.1], by linarith [hbd_im.2.1, hp2w]⟩
      have hr : B.residues P m k =
          emitResidues P (nWords 90) m (B.word (k * nParts cx)) (B.word (k * nParts cx + 1)) := by
        unfold RowInts.residues; rw [hBbits, hBcx]
      rw [hr]
      refine LapRnd118C.emitResidues_spec P (nWords 90) m _ _ _ _ hKinds hT.2.1 hm hW1 hW4 hNre hNim ?_ ?_
      · intro t ht; rw [← hz_re]; exact (hwdB (k * nParts cx) t ht).2.2
      · intro hpc t ht; rw [← hz_im hpc]; exact (hwdB (k * nParts cx + 1) t ht).2.2
    have hle : K ≤ padded128 A.inner := by rw [hAin]; exact LapRnd118C.le_padded128 K
    exact LapRnd118C.rnd110_res_ok P K (padded128 A.inner) hle (A.residues P) (B.residues P) Na Nb cx
      hT.2.1 hKinds hPc hreal m hm hslotA hslotB
  have hsum : ∀ (N : ℕ → ℤ × ℤ) (n : ℕ → ℤ), cx = true →
      (∀ k, (N k).1 ^ 2 + (N k).2 ^ 2 = n (2 * k) ^ 2 + n (2 * k + 1) ^ 2) →
      ∀ m : ℕ, ∑ k ∈ Finset.range m, (((N k).1 : ℝ) ^ 2 + ((N k).2 : ℝ) ^ 2) =
        ∑ a ∈ Finset.range (m * 2), ((n a : ℝ)) ^ 2 := by
    intro N n _ hpair m
    induction m with
    | zero => simp
    | succ k ih =>
      have h : ((N k).1 : ℝ) ^ 2 + ((N k).2 : ℝ) ^ 2 = (n (2 * k) : ℝ) ^ 2 + (n (2 * k + 1) : ℝ) ^ 2 := by
        exact_mod_cast hpair k
      rw [Finset.sum_range_succ, show (k + 1) * 2 = k * 2 + 2 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, h, show k * 2 = 2 * k by ring]
      ring
  have hAsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) ≤ A.intNorm.val ^ 2 := by
    refine le_trans (le_of_eq ?_) haSq
    cases hcx : cx
    · simp [hNa, Rnd2aA.intEntry, Row.nVals, hRacx, hcx, nParts, hKa]
    · have h2 : Ra.nVals = K * 2 := by unfold Row.nVals; rw [hRacx, hcx, hKa]; rfl
      rw [h2]
      exact hsum Na A.n hcx (fun k => by simp [hNa, Rnd2aA.intEntry, hcx]) K
  have hBsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) ≤ B.intNorm.val ^ 2 := by
    refine le_trans (le_of_eq ?_) hbSq
    cases hcx : cx
    · simp [hNb, Rnd2aA.intEntryConj, Row.nVals, hRbcx, hcx, nParts, hKb]
    · have h2 : Rb.nVals = K * 2 := by unfold Row.nVals; rw [hRbcx, hcx, hKb]; rfl
      rw [h2]
      exact hsum Nb B.n hcx (fun k => by cases conjB <;> simp [hNb, Rnd2aA.intEntryConj, hcx]) K
  refine dot_to_pair M Lb P cx K (modularTile P (padded128 A.inner) (A.residues P) (B.residues P))
    Na Nb A.intNorm B.intNorm C c hO hT hKinds hPc hPb hreal hres haF ha0 ha1 hbF hb0 hb1 hAsq hBsq
    hc hC1 hC2 hC12 hCs o ?_ hfail Z hZ
  rw [ho]; unfold productOfIntegers; rw [hArow, hBrow]

theorem dot_norm (K : ℕ) (Na Nb : ℕ → ℤ × ℤ) (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hAsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) ≤ a ^ 2)
    (hBsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) ≤ b ^ 2) :
    ‖(⟨(Rnd2aA.dotIntPart K Na Nb false : ℝ), (Rnd2aA.dotIntPart K Na Nb true : ℝ)⟩ : ℂ)‖ ≤ a * b := by
  have hsum_eq : (⟨(Rnd2aA.dotIntPart K Na Nb false : ℝ), (Rnd2aA.dotIntPart K Na Nb true : ℝ)⟩ : ℂ) =
      ∑ k ∈ Finset.range K, (⟨((Na k).1 : ℝ), ((Na k).2 : ℝ)⟩ : ℂ) *
        (⟨((Nb k).1 : ℝ), ((Nb k).2 : ℝ)⟩ : ℂ) := by
    apply Complex.ext <;> simp [Rnd2aA.dotIntPart, Complex.re_sum, Complex.im_sum]
  have hA : Real.sqrt (∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2)) ≤ a :=
    (Real.sqrt_le_sqrt hAsq).trans_eq (Real.sqrt_sq ha0)
  have hB : Real.sqrt (∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2)) ≤ b :=
    (Real.sqrt_le_sqrt hBsq).trans_eq (Real.sqrt_sq hb0)
  rw [hsum_eq]
  refine (LapRnd118C.complex_dot_cs _ _ _ (fun _ => 1) (fun _ _ => by norm_num)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul hA hB (Real.sqrt_nonneg _) ha0)
  congr 2 <;> refine Finset.sum_congr rfl fun k _ => by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

end NSOrbit.LapRnd118D
