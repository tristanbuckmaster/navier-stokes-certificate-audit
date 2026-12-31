import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.LapRnd118C
import NSOrbit.Proofs.LapRnd118D

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd121Neg

def sgnEntry (neg : List ℕ) (c0 : ℕ) (N : ℕ → ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  if c0 + k ∈ neg then -(N k) else N k

lemma modulus_range (P : ModuliPlan) (hKinds : P.KindsOK) (hT : P.Tests) (m : ℕ)
    (hm : m < P.nMod) : 2 ≤ P.modulus m ∧ P.modulus m ≤ 256 := by
  have hmem : P.moduli.getD m (1, 0) ∈ P.moduli := by
    rw [List.getD_eq_getElem _ _ hm]
    exact List.getElem_mem hm
  exact ⟨(hKinds _ hmem).1, hT.2.1 _ hmem⟩

lemma negInt8_mod {p : ℕ} (hp : p ≤ 256) {r : ℤ} (h1 : -((p / 2 : ℕ) : ℤ) ≤ r)
    (h2 : (-128 : ℤ) ≤ r) (h3 : r ≤ 127) :
    negInt8 r ≡ -r [ZMOD (p : ℤ)] ∧ (-128 : ℤ) ≤ negInt8 r ∧ negInt8 r ≤ 127 := by
  unfold negInt8
  split_ifs with h
  · subst h
    have hp256 : p = 256 := by omega
    subst hp256
    exact ⟨by decide, by norm_num, by norm_num⟩
  · exact ⟨Int.ModEq.refl _, by omega, by omega⟩

lemma dotBytes_le (W : ℕ) (x w : ℕ → ℕ) (acc : ℕ) : dotBytes W x w acc ≤ acc + W * 260100 := by
  have h4 : ∀ a b c : ℕ, dp4a a b c ≤ c + 260100 := by
    intro a b c
    unfold dp4a
    refine le_trans (Nat.mod_le _ _) (Nat.add_le_add_left ?_ c)
    have hb : ∀ v y : ℕ, byteOf v y ≤ 255 := by
      intro v y
      unfold byteOf
      have := Nat.mod_lt (v / 2 ^ (8 * y)) (show 0 < 2 ^ 8 by norm_num)
      omega
    refine le_trans (Finset.sum_le_sum fun y _ => Nat.mul_le_mul (hb a y) (hb b y)) ?_
    simp
  unfold dotBytes
  induction W with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine le_trans (h4 _ _ _) ?_
    rw [Nat.add_mul, one_mul, ← add_assoc]
    exact Nat.add_le_add_right ih _

lemma emit_ge (P : ModuliPlan) (W m : ℕ) (re im : ℕ → ℕ) (hp2 : 2 ≤ P.modulus m)
    (hp256 : P.modulus m ≤ 256) (hW : W ≤ 4) :
    ∀ r ∈ emitResidues P W m re im, -((P.modulus m / 2 : ℕ) : ℤ) ≤ r := by
  have key : ∀ y : ℕ, y < 2 ^ 24 →
      -((P.modulus m / 2 : ℕ) : ℤ) ≤ int8 (centredMod y (P.modulus m) (P.magic m)) :=
    fun y hy => (LapRnd118C.int8_centredMod_spec hp2 hp256 hy).2.1
  have hoff_lt : ∀ x : ℤ, (x % (P.modulus m : ℤ)).toNat < P.modulus m := by
    intro x
    have hge : 0 ≤ x % (P.modulus m : ℤ) := Int.emod_nonneg x (by omega)
    have hlt : x % (P.modulus m : ℤ) < (P.modulus m : ℤ) := Int.emod_lt_of_pos x (by omega)
    omega
  have hoffRe : P.offRe W m < 384 := by
    unfold ModuliPlan.offRe
    have := hoff_lt (-((2 : ℤ) ^ (32 * W - 1)))
    omega
  have hoffPlus : P.offPlus W m < 384 := by
    unfold ModuliPlan.offPlus
    split_ifs
    · have := hoff_lt (-(1 + (P.rootJ m : ℤ)) * (2 : ℤ) ^ (32 * W - 1)); omega
    · have := hoff_lt (-2 * (2 : ℤ) ^ (32 * W - 1)); omega
  have hoffMlo : 2 ^ 20 ≤ P.offMinus W m := by
    unfold ModuliPlan.offMinus
    have hc := (LapRnd118C.mul_ceilDiv_bounds (a := 2 ^ 20) (by omega : 0 < P.modulus m)).1
    omega
  have hoffMhi : P.offMinus W m < 2 ^ 20 + 640 := by
    unfold ModuliPlan.offMinus
    have h1 := hoff_lt (((P.rootJ m : ℤ) - 1) * (2 : ℤ) ^ (32 * W - 1))
    have hc := (LapRnd118C.mul_ceilDiv_bounds (a := 2 ^ 20) (by omega : 0 < P.modulus m)).2
    omega
  have hdb : ∀ (x w : ℕ → ℕ) (acc : ℕ), dotBytes W x w acc ≤ acc + 1040400 := by
    intro x w acc
    exact le_trans (dotBytes_le W x w acc) (by omega)
  intro r hr
  unfold emitResidues at hr
  dsimp only at hr
  split_ifs at hr
  · rw [List.mem_singleton] at hr
    subst hr
    apply key
    have := hdb re (P.byteW m) (P.offRe W m)
    omega
  · have h1 := hdb re (P.byteW m) 0
    have h2 := hdb im (P.byteWJ m) 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · apply key; unfold Rnd2aDefs.u32; omega
    · apply key; unfold Rnd2aDefs.u32; omega
  · have h1 := hdb re (P.byteW m) 0
    have h2 := hdb im (P.byteW m) 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · apply key; unfold Rnd2aDefs.u32; omega
    · apply key; unfold Rnd2aDefs.u32; omega
    · apply key; unfold Rnd2aDefs.u32; omega

theorem row_pair_neg (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (cx conjB quant : Bool)
    (neg : List ℕ) (c0 : ℕ)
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
    (A B : RowInts) (hA : A = toIntegers M Lb Ra 90 (some 90) quant false)
    (hB : B = toIntegers M Lb Rb 90 (some 90) false conjB)
    (o : CrtOut)
    (ho : o = productOfIntegers M Lb P A B (A.residues P)
      (negateColumns neg c0 B.inner (B.residues P)) float64One.neg C c)
    (hfail : ¬ o.fail) (Z : ℝ)
    (hZ : Z = -((Rnd2aA.dotIntPart K (Rnd2aA.intEntry cx A.n)
      (sgnEntry neg c0 (Rnd2aA.intEntryConj cx conjB B.n))
      (decide (c = 1)) : ℤ) : ℝ) * (2 : ℝ) ^ (-180 : ℤ)) :
    |Z| ≤ 1 ∧ o.outHi.IsFin ∧ o.outLo.IsFin ∧
      |o.outHi.val + o.outLo.val - ((C c).1.val + (C c).2.val + Z)| ≤
        (6 / 5 : ℝ) * u ^ 2 * |o.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z| + |(C c).1.val| + |(C c).2.val|) ∧
      |o.outLo.val| ≤ u * |o.outHi.val| := by
  have h102A := rnd_102 M Lb Ra 90 (some 90) quant false hO hsA hNRa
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
  have hBin : B.inner = K := by rw [hB]; exact hKb
  have hBrow : B.rowExp = 90 := by rw [hB]; rfl
  set Na := Rnd2aA.intEntry cx A.n with hNa
  set Nb := Rnd2aA.intEntryConj cx conjB B.n with hNb
  set Ns := sgnEntry neg c0 Nb with hNs
  have hreal0 : cx = false → ∀ k, (Na k).2 = 0 ∧ (Nb k).2 = 0 := by
    intro h k
    simp [hNa, hNb, Rnd2aA.intEntry, Rnd2aA.intEntryConj, h]
  have hreal : cx = false → ∀ k, (Na k).2 = 0 ∧ (Ns k).2 = 0 := by
    intro h k
    refine ⟨(hreal0 h k).1, ?_⟩
    simp only [hNs, sgnEntry]
    split_ifs
    · simp [(hreal0 h k).2]
    · exact (hreal0 h k).2
  have hW1 : 0 < nWords 90 := by
    unfold nWords ceilDiv; norm_num
  have hres : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let res := modularTile P (padded128 A.inner) (A.residues P)
        (negateColumns neg c0 B.inner (B.residues P))
      let N0 := Rnd2aA.dotIntPart K Na Ns false
      let N1 := Rnd2aA.dotIntPart K Na Ns true
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ N0 [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ N0 + j * N1 [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ N0 - j * N1 [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).1 * (Ns k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).2 * (Ns k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡ (∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Ns k).1 + (Ns k).2)) [ZMOD (p : ℤ)] := by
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
    have hslot0 : ∀ k < padded128 A.inner,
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
    have hslotB : ∀ k < padded128 A.inner,
        let n1 := if k < K then (Ns k).1 else 0
        let n2 := if k < K then (Ns k).2 else 0
        (∀ r ∈ negateColumns neg c0 B.inner (B.residues P) m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
        (if P.cplx = false then ∃ r, negateColumns neg c0 B.inner (B.residues P) m k = [r] ∧
            r ≡ n1 [ZMOD (P.modulus m : ℤ)]
         else if P.kind m = 1 then
           ∃ r0 r1, negateColumns neg c0 B.inner (B.residues P) m k = [r0, r1] ∧
             r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
             r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
         else
           ∃ r0 r1 r2, negateColumns neg c0 B.inner (B.residues P) m k = [r0, r1, r2] ∧
             r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
             r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]) := by
      intro k hk
      have h0 := hslot0 k hk
      dsimp only at h0 ⊢
      by_cases hn : k < K ∧ c0 + k ∈ neg
      swap
      · have e1 : negateColumns neg c0 B.inner (B.residues P) m k = B.residues P m k := by
          unfold negateColumns; rw [hBin, if_neg hn]
        have e2 : (if k < K then (Ns k).1 else 0) = (if k < K then (Nb k).1 else 0) := by
          split_ifs with hk'
          · simp only [hNs, sgnEntry]; rw [if_neg (fun h => hn ⟨hk', h⟩)]
          · rfl
        have e3 : (if k < K then (Ns k).2 else 0) = (if k < K then (Nb k).2 else 0) := by
          split_ifs with hk'
          · simp only [hNs, sgnEntry]; rw [if_neg (fun h => hn ⟨hk', h⟩)]
          · rfl
        rw [e1, e2, e3]; exact h0
      · have e1 : negateColumns neg c0 B.inner (B.residues P) m k =
            (B.residues P m k).map negInt8 := by
          unfold negateColumns; rw [hBin, if_pos hn]
        have e2 : (if k < K then (Ns k).1 else 0) = -(Nb k).1 := by
          rw [if_pos hn.1]; simp only [hNs, sgnEntry]; rw [if_pos hn.2]; rfl
        have e3 : (if k < K then (Ns k).2 else 0) = -(Nb k).2 := by
          rw [if_pos hn.1]; simp only [hNs, sgnEntry]; rw [if_pos hn.2]; rfl
        rw [if_pos hn.1, if_pos hn.1] at h0
        rw [e1, e2, e3]
        have hrange : ∀ r ∈ B.residues P m k, -((P.modulus m / 2 : ℕ) : ℤ) ≤ r := by
          have hr : B.residues P m k = emitResidues P (nWords B.bits) m
              (B.word (k * nParts B.cx)) (B.word (k * nParts B.cx + 1)) := rfl
          rw [hr, hBbits, hBcx]
          exact emit_ge P (nWords 90) m _ _ (modulus_range P hKinds hT m hm).1
            (modulus_range P hKinds hT m hm).2 hW4
        have hp256 := (modulus_range P hKinds hT m hm).2
        have hneg : ∀ r ∈ B.residues P m k,
            negInt8 r ≡ -r [ZMOD (P.modulus m : ℤ)] ∧ (-128 : ℤ) ≤ negInt8 r ∧ negInt8 r ≤ 127 :=
          fun r hr => negInt8_mod hp256 (hrange r hr) (h0.1 r hr).1 (h0.1 r hr).2
        refine ⟨?_, ?_⟩
        · intro r hr
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
          exact (hneg s hs).2
        · have h2 := h0.2
          split_ifs at h2 ⊢ with hc1 hc2
          · obtain ⟨r, hr, h⟩ := h2
            refine ⟨negInt8 r, by rw [hr]; rfl, ?_⟩
            exact (hneg r (by rw [hr]; simp)).1.trans h.neg
          · obtain ⟨r0, r1, hr, ha, hb⟩ := h2
            refine ⟨negInt8 r0, negInt8 r1, by rw [hr]; rfl, ?_, ?_⟩
            · refine (hneg r0 (by rw [hr]; simp)).1.trans (ha.neg.trans (by ring_nf; exact Int.ModEq.refl _))
            · refine (hneg r1 (by rw [hr]; simp)).1.trans (hb.neg.trans (by ring_nf; exact Int.ModEq.refl _))
          · obtain ⟨r0, r1, r2, hr, ha, hb, hc'⟩ := h2
            refine ⟨negInt8 r0, negInt8 r1, negInt8 r2, by rw [hr]; rfl, ?_, ?_, ?_⟩
            · exact (hneg r0 (by rw [hr]; simp)).1.trans ha.neg
            · exact (hneg r1 (by rw [hr]; simp)).1.trans hb.neg
            · refine (hneg r2 (by rw [hr]; simp)).1.trans (hc'.neg.trans (by ring_nf; exact Int.ModEq.refl _))
    have hle : K ≤ padded128 A.inner := by rw [hAin]; exact LapRnd118C.le_padded128 K
    exact LapRnd118C.rnd110_res_ok P K (padded128 A.inner) hle (A.residues P)
      (negateColumns neg c0 B.inner (B.residues P)) Na Ns cx hT.2.1 hKinds hPc hreal m hm hslotA
      hslotB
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
  have hNsq : ∑ k ∈ Finset.range K, (((Ns k).1 : ℝ) ^ 2 + ((Ns k).2 : ℝ) ^ 2) ≤
      B.intNorm.val ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) hBsq
    simp only [hNs, sgnEntry]
    split_ifs
    · simp
    · rfl
  refine LapRnd118D.dot_to_pair M Lb P cx K (modularTile P (padded128 A.inner) (A.residues P)
    (negateColumns neg c0 B.inner (B.residues P)))
    Na Ns A.intNorm B.intNorm C c hO hT hKinds hPc hPb hreal hres haF ha0 ha1 hbF hb0 hb1 hAsq hNsq
    hc hC1 hC2 hC12 hCs o ?_ hfail Z hZ
  rw [ho]; unfold productOfIntegers; rw [hArow, hBrow]

end NSOrbit.LapRnd121Neg
