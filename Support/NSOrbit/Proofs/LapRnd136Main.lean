import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.Rnd107Main
import NSOrbit.Proofs.Rnd109Main
import NSOrbit.Proofs.Rnd132Main
import NSOrbit.Proofs.LapRnd118C
import NSOrbit.Proofs.Rnd141Aux

open scoped BigOperators Classical ComplexOrder Matrix
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit.LapRnd136Main

open NSOrbit.LapRnd118C

lemma emit_range (P : ModuliPlan) (W m : ℕ) (N N' : ℤ) (re im : ℕ → ℕ)
    (hKinds : P.KindsOK) (h256 : ∀ x ∈ P.moduli, x.1 ≤ 256)
    (hm : m < P.nMod) (hW1 : 1 ≤ W) (hW : W ≤ 4)
    (hN : |N| < (2 : ℤ) ^ (32 * W - 1))
    (hN' : P.cplx = true → |N'| < (2 : ℤ) ^ (32 * W - 1))
    (hre : ∀ t < W, (re t : ℤ) = (N + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32)
    (him : P.cplx = true →
      ∀ t < W, (im t : ℤ) = (N' + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32) :
    let p := P.modulus m
    let j : ℤ := P.rootJ m
    let out := emitResidues P W m re im
    (∀ r ∈ out, -((p / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ (p : ℤ) - 1 - ((p / 2 : ℕ) : ℤ) ∧
      (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
    (if P.cplx = false then
      ∃ r, out = [r] ∧ r ≡ N [ZMOD (p : ℤ)]
     else if P.kind m = 1 then
      ∃ r0 r1, out = [r0, r1] ∧ r0 ≡ N + j * N' [ZMOD (p : ℤ)] ∧ r1 ≡ N - j * N' [ZMOD (p : ℤ)]
     else
      ∃ r0 r1 r2, out = [r0, r1, r2] ∧
        r0 ≡ N [ZMOD (p : ℤ)] ∧ r1 ≡ N' [ZMOD (p : ℤ)] ∧ r2 ≡ N + N' [ZMOD (p : ℤ)]) := by
  have hmem : P.moduli.getD m (1, 0) ∈ P.moduli := by
    rw [List.getD_eq_getElem _ _ hm]
    exact List.getElem_mem hm
  have hp2 : 2 ≤ P.modulus m := (hKinds _ hmem).1
  have hp256 : P.modulus m ≤ 256 := h256 _ hmem
  have hre_lt : ∀ t < W, re t < 2 ^ 32 := by
    intro t ht
    have h1 := hre t ht
    have h2 : (N + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32 < (2 : ℤ) ^ 32 :=
      Int.emod_lt_of_pos _ (by norm_num)
    omega
  have him_lt : P.cplx = true → ∀ t < W, im t < 2 ^ 32 := by
    intro hcx t ht
    have h1 := him hcx t ht
    have h2 : (N' + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32 < (2 : ℤ) ^ 32 :=
      Int.emod_lt_of_pos _ (by norm_num)
    omega
  have hre_sum := words_mod_eq hW1 hN hre
  have hw_byte : ∀ t < W, ∀ y < 4,
      (byteOf (P.byteW m t) y : ℤ) ≡ 1 * (256 : ℤ) ^ (4 * t + y) [ZMOD (P.modulus m : ℤ)] := by
    intro t _ y hy
    rw [byteOf_byteW P m t y hy hp256 hp2, one_mul]
    exact_mod_cast (int_emod_modEq ((256 : ℤ) ^ (4 * t + y)) (P.modulus m : ℤ))
  have hwj_byte : ∀ t < W, ∀ y < 4,
      (byteOf (P.byteWJ m t) y : ℤ) ≡ (P.rootJ m : ℤ) * (256 : ℤ) ^ (4 * t + y) [ZMOD (P.modulus m : ℤ)] := by
    intro t _ y hy
    rw [byteOf_byteWJ P m t y hy hp256 hp2]
    show (((P.rootJ m * (256 ^ (4 * t + y) % P.modulus m) % P.modulus m : ℕ) : ℤ)) ≡ _ [ZMOD _]
    have h1 := int_emod_modEq ((P.rootJ m : ℤ) * ((256 : ℤ) ^ (4 * t + y) % (P.modulus m : ℤ))) (P.modulus m : ℤ)
    have h2 : (P.rootJ m : ℤ) * ((256 : ℤ) ^ (4 * t + y) % (P.modulus m : ℤ)) ≡
        (P.rootJ m : ℤ) * (256 : ℤ) ^ (4 * t + y) [ZMOD (P.modulus m : ℤ)] :=
      Int.ModEq.mul_left _ (int_emod_modEq _ _)
    exact_mod_cast h1.trans h2
  have hoff_lt : ∀ x : ℤ, (x % (P.modulus m : ℤ)).toNat < P.modulus m := by
    intro x
    have hge : 0 ≤ x % (P.modulus m : ℤ) := Int.emod_nonneg x (by omega)
    have hlt : x % (P.modulus m : ℤ) < (P.modulus m : ℤ) := Int.emod_lt_of_pos x (by omega)
    omega
  have hoffRe_bd : P.offRe W m < 384 := by
    unfold ModuliPlan.offRe
    have := hoff_lt (-((2 : ℤ) ^ (32 * W - 1)))
    omega
  have hoffPlus_bd : P.offPlus W m < 384 := by
    unfold ModuliPlan.offPlus
    split_ifs
    · have := hoff_lt (-(1 + (P.rootJ m : ℤ)) * (2 : ℤ) ^ (32 * W - 1)); omega
    · have := hoff_lt (-2 * (2 : ℤ) ^ (32 * W - 1)); omega
  have hoffMinus_lo : 2 ^ 20 ≤ P.offMinus W m := by
    unfold ModuliPlan.offMinus
    have hc := (mul_ceilDiv_bounds (a := 2 ^ 20) (by omega : 0 < P.modulus m)).1
    omega
  have hoffMinus_hi : P.offMinus W m < 2 ^ 20 + 640 := by
    unfold ModuliPlan.offMinus
    have h1 := hoff_lt (((P.rootJ m : ℤ) - 1) * (2 : ℤ) ^ (32 * W - 1))
    have hc := (mul_ceilDiv_bounds (a := 2 ^ 20) (by omega : 0 < P.modulus m)).2
    omega
  have hoffRe_mod : (P.offRe W m : ℤ) ≡
      -((2 : ℤ) ^ (32 * W - 1)) + ((P.modulus m / 2 : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
    unfold ModuliPlan.offRe
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.ModEq.add_right _ (int_emod_modEq _ _)
  have hoffPlus_mod1 : P.kind m = 1 → (P.offPlus W m : ℤ) ≡
      -(1 + (P.rootJ m : ℤ)) * (2 : ℤ) ^ (32 * W - 1) + ((P.modulus m / 2 : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
    intro hk1
    unfold ModuliPlan.offPlus
    rw [if_pos hk1]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.ModEq.add_right _ (int_emod_modEq _ _)
  have hoffPlus_mod2 : P.kind m ≠ 1 → (P.offPlus W m : ℤ) ≡
      -2 * (2 : ℤ) ^ (32 * W - 1) + ((P.modulus m / 2 : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
    intro hk2
    unfold ModuliPlan.offPlus
    rw [if_neg hk2]
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact Int.ModEq.add_right _ (int_emod_modEq _ _)
  have hoffMinus_mod : (P.offMinus W m : ℤ) ≡
      ((P.rootJ m : ℤ) - 1) * (2 : ℤ) ^ (32 * W - 1) + ((P.modulus m / 2 : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
    unfold ModuliPlan.offMinus
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have hmul0 : (P.modulus m : ℤ) * (ceilDiv (2 ^ 20) (P.modulus m) : ℤ) ≡ 0 [ZMOD (P.modulus m : ℤ)] := by
      unfold Int.ModEq; simp
    have h1 := (int_emod_modEq (((P.rootJ m : ℤ) - 1) * (2 : ℤ) ^ (32 * W - 1)) (P.modulus m : ℤ)).add_right
      ((P.modulus m / 2 : ℕ) : ℤ)
    simpa using h1.add hmul0
  dsimp only
  by_cases hcx : P.cplx = false
  · simp only [emitResidues, hcx, ↓reduceIte, List.mem_singleton]
    obtain ⟨hbd, hmod⟩ := dotBytes_bound_and_mod P W m re (P.offRe W m) (P.byteW m) 1 hW (by omega) hre_lt hw_byte
    have hlt24 : dotBytes W re (P.byteW m) (P.offRe W m) < 2 ^ 24 := by omega
    obtain ⟨hcm_mod, ha, hb, hl, hr⟩ := int8_centredMod_spec hp2 hp256 hlt24
    refine ⟨by rintro _ rfl; exact ⟨ha, hb, hl, hr⟩, _, rfl, ?_⟩
    rw [one_mul, hre_sum] at hmod
    have h1 := hcm_mod.trans (hmod.sub_right ((P.modulus m / 2 : ℕ) : ℤ))
    have h2 := (hoffRe_mod.add_right (N + (2 : ℤ) ^ (32 * W - 1))).sub_right ((P.modulus m / 2 : ℕ) : ℤ)
    have h3 : h1.trans h2 = h1.trans h2 := rfl
    refine h1.trans (h2.trans ?_)
    ring_nf
    exact Int.ModEq.refl _
  · have hcxT : P.cplx = true := Bool.eq_true_of_not_eq_false hcx
    have him_sum := words_mod_eq hW1 (hN' hcxT) (him hcxT)
    obtain ⟨hbdR, hmodR⟩ := dotBytes_bound_and_mod P W m re 0 (P.byteW m) 1 hW (by omega) hre_lt hw_byte
    rw [Nat.cast_zero, zero_add, one_mul, hre_sum] at hmodR
    by_cases hk1 : P.kind m = 1
    · simp only [emitResidues, hcxT, hk1, Bool.true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      obtain ⟨hbdI, hmodI⟩ := dotBytes_bound_and_mod P W m im 0 (P.byteWJ m) (P.rootJ m) hW (by omega) (him_lt hcxT) hwj_byte
      rw [Nat.cast_zero, zero_add, him_sum] at hmodI
      set r := dotBytes W re (P.byteW m) 0
      set i := dotBytes W im (P.byteWJ m) 0
      have hx0_eq : Rnd2aDefs.u32 ((r : ℤ) + (i : ℤ) + (P.offPlus W m : ℤ)) = r + i + P.offPlus W m := by
        unfold Rnd2aDefs.u32; omega
      have hx1_eq : Rnd2aDefs.u32 ((r : ℤ) - (i : ℤ) + (P.offMinus W m : ℤ)) = (r + P.offMinus W m) - i := by
        unfold Rnd2aDefs.u32; omega
      have hlt0 : r + i + P.offPlus W m < 2 ^ 24 := by omega
      have hlt1 : r + P.offMinus W m - i < 2 ^ 24 := by omega
      obtain ⟨hcm0, ha0, hb0, hl0, hr0⟩ := int8_centredMod_spec hp2 hp256 hlt0
      obtain ⟨hcm1, ha1, hb1, hl1, hr1⟩ := int8_centredMod_spec hp2 hp256 hlt1
      rw [hx0_eq, hx1_eq]
      refine ⟨by rintro _ (rfl | rfl) <;> [exact ⟨ha0, hb0, hl0, hr0⟩; exact ⟨ha1, hb1, hl1, hr1⟩], _, _, rfl, ?_, ?_⟩
      · have h0 := hcm0.trans (by
          push_cast
          exact (((hmodR.add hmodI).add (hoffPlus_mod1 hk1)).sub_right ((P.modulus m / 2 : ℕ) : ℤ)))
        refine h0.trans ?_
        ring_nf
        exact Int.ModEq.refl _
      · have hcast1 : (((r + P.offMinus W m - i : ℕ) : ℤ)) = (r : ℤ) - (i : ℤ) + (P.offMinus W m : ℤ) := by omega
        have h1 : int8 (centredMod (r + P.offMinus W m - i) (P.modulus m) (P.magic m)) ≡
            (r : ℤ) - (i : ℤ) + (P.offMinus W m : ℤ) - ((P.modulus m / 2 : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
          rw [← hcast1]; exact hcm1
        have h2 : (r : ℤ) - (i : ℤ) + (P.offMinus W m : ℤ) - ((P.modulus m / 2 : ℕ) : ℤ) ≡
            (N + (2 : ℤ) ^ (32 * W - 1)) - (P.rootJ m : ℤ) * (N' + (2 : ℤ) ^ (32 * W - 1)) +
            (((P.rootJ m : ℤ) - 1) * (2 : ℤ) ^ (32 * W - 1) + ((P.modulus m / 2 : ℕ) : ℤ)) -
            ((P.modulus m / 2 : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] :=
          ((hmodR.sub hmodI).add hoffMinus_mod).sub_right ((P.modulus m / 2 : ℕ) : ℤ)
        refine (h1.trans h2).trans ?_
        ring_nf
        exact Int.ModEq.refl _
    · simp only [emitResidues, hcxT, hk1, Bool.true_eq_false, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      obtain ⟨hbdI, hmodI⟩ := dotBytes_bound_and_mod P W m im 0 (P.byteW m) 1 hW (by omega) (him_lt hcxT) hw_byte
      rw [Nat.cast_zero, zero_add, one_mul, him_sum] at hmodI
      set r := dotBytes W re (P.byteW m) 0
      set i := dotBytes W im (P.byteW m) 0
      have hx0_eq : Rnd2aDefs.u32 ((r : ℤ) + (P.offRe W m : ℤ)) = r + P.offRe W m := by unfold Rnd2aDefs.u32; omega
      have hx1_eq : Rnd2aDefs.u32 ((i : ℤ) + (P.offRe W m : ℤ)) = i + P.offRe W m := by unfold Rnd2aDefs.u32; omega
      have hx2_eq : Rnd2aDefs.u32 ((r : ℤ) + (i : ℤ) + (P.offPlus W m : ℤ)) = r + i + P.offPlus W m := by unfold Rnd2aDefs.u32; omega
      have hlt0 : r + P.offRe W m < 2 ^ 24 := by omega
      have hlt1 : i + P.offRe W m < 2 ^ 24 := by omega
      have hlt2 : r + i + P.offPlus W m < 2 ^ 24 := by omega
      obtain ⟨hcm0, ha0, hb0, hl0, hr0⟩ := int8_centredMod_spec hp2 hp256 hlt0
      obtain ⟨hcm1, ha1, hb1, hl1, hr1⟩ := int8_centredMod_spec hp2 hp256 hlt1
      obtain ⟨hcm2, ha2, hb2, hl2, hr2⟩ := int8_centredMod_spec hp2 hp256 hlt2
      rw [hx0_eq, hx1_eq, hx2_eq]
      refine ⟨by rintro _ (rfl | rfl | rfl) <;> [exact ⟨ha0, hb0, hl0, hr0⟩; exact ⟨ha1, hb1, hl1, hr1⟩; exact ⟨ha2, hb2, hl2, hr2⟩],
        _, _, _, rfl, ?_, ?_, ?_⟩
      · have h0 := hcm0.trans (by
          push_cast; exact ((hmodR.add hoffRe_mod).sub_right ((P.modulus m / 2 : ℕ) : ℤ)))
        refine h0.trans ?_; ring_nf; exact Int.ModEq.refl _
      · have h1 := hcm1.trans (by
          push_cast; exact ((hmodI.add hoffRe_mod).sub_right ((P.modulus m / 2 : ℕ) : ℤ)))
        refine h1.trans ?_; ring_nf; exact Int.ModEq.refl _
      · have h2 := hcm2.trans (by
          push_cast; exact (((hmodR.add hmodI).add (hoffPlus_mod2 hk1)).sub_right ((P.modulus m / 2 : ℕ) : ℤ)))
        refine h2.trans ?_; ring_nf; exact Int.ModEq.refl _

lemma fEq_zero {h : Float64Val} (hh : fEq h float64Zero) : h = float64Zero := by
  cases h with
  | finite x hx =>
    have : x = 0 := hh
    subst this; rfl
  | posInf => exact hh.elim
  | negInf => exact hh.elim
  | nan => exact hh.elim

lemma fEq_zero_self : fEq float64Zero float64Zero := rfl

lemma round0 (M : ArithModel) : roundRNVal M.rn M.rn_mem 0 = float64Zero := by
  have h0 : M.rn 0 = 0 := Rnd141Aux.rn_exact M RoundingBallsAux.isFloat64_zero.1
  unfold roundRNVal
  rw [dif_pos (by rw [h0]; exact RoundingBallsAux.isFloat64_zero.2)]
  unfold float64Zero
  congr 1

lemma neg0 : float64Zero.neg = float64Zero := by
  simp [float64Zero, Float64Val.neg]

lemma add00 (M : ArithModel) : M.add_rn float64Zero float64Zero = float64Zero := by
  rw [M.add_rn_eq]
  show roundRNVal M.rn M.rn_mem (0 + 0) = float64Zero
  rw [add_zero, round0]

lemma sub00 (M : ArithModel) : M.sub_rn float64Zero float64Zero = float64Zero := by
  rw [M.sub_rn_eq, neg0]
  show roundRNVal M.rn M.rn_mem (0 + 0) = float64Zero
  rw [add_zero, round0]

lemma mul0 (M : ArithModel) {y : ℝ} (hy : IsFloat64 y) :
    M.mul_rn float64Zero (.finite y hy) = float64Zero := by
  rw [M.mul_rn_eq]
  show roundRNVal M.rn M.rn_mem (0 * y) = float64Zero
  rw [zero_mul, round0]

lemma sumExact00 (M : ArithModel) :
    sumExact M float64Zero float64Zero = (float64Zero, float64Zero) := by
  simp only [sumExact, add00, sub00]

lemma extendAdd0 (M : ArithModel) :
    extendAdd M float64Zero float64Zero float64Zero float64Zero = (float64Zero, float64Zero) := by
  simp only [extendAdd, sumExact00, add00]

lemma pow2i_fin (t : ℤ) (h1 : -1022 ≤ t) (h2 : t ≤ 1023) :
    ∃ y, ∃ hy : IsFloat64 y, pow2i t = .finite y hy :=
  ⟨_, _, pow2i_eq t h1 h2⟩

lemma part1 (M : ArithModel) (h l x y : Float64Val)
    (h1 : fEq h float64Zero) (h2 : fEq l float64Zero) (h3 : fEq x float64Zero)
    (h4 : fEq y float64Zero) :
    fEq (extendAdd M h l x y).1 float64Zero ∧ fEq (extendAdd M h l x y).2 float64Zero := by
  rw [fEq_zero h1, fEq_zero h2, fEq_zero h3, fEq_zero h4, extendAdd0]
  exact ⟨fEq_zero_self, fEq_zero_self⟩

lemma unpack0 (M : ArithModel) (e : ℤ) :
    (unpackReadPair M e zeroWords).1 = float64Zero ∧
      (unpackReadPair M e zeroWords).2 = float64Zero := by
  have key : ∀ e' : ℤ, -700 ≤ e' → e' ≤ 600 →
      (unpackReadPair M e' zeroWords).1 = float64Zero ∧
        (unpackReadPair M e' zeroWords).2 = float64Zero := by
    intro e' h1 h2
    have h := rnd_132 M zeroWords e' h1 h2
    simp only at h
    obtain ⟨f1, f2, hs, hl⟩ := h
    have hN : wordsToInt zeroWords = 0 := by decide
    rw [hN, Int.cast_zero, zero_mul] at hs
    set p := unpackReadPair M e' zeroWords
    have hu : u ≤ 1 / 2 := by unfold u; norm_num
    have e1 : p.1.val = -p.2.val := by linarith only [hs]
    rw [e1, abs_neg] at hl
    have h2a : |p.2.val| ≤ 1 / 2 * |p.2.val| :=
      le_trans hl (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    have h2v : p.2.val = 0 := by
      have : |p.2.val| ≤ 0 := by linarith only [h2a]
      exact abs_nonpos_iff.mp this
    have h1v : p.1.val = 0 := by rw [e1, h2v, neg_zero]
    exact ⟨fEq_zero (by
      revert f1 h1v
      cases p.1 <;> simp [Float64Val.IsFin, Float64Val.val, fEq, float64Zero]), fEq_zero (by
      revert f2 h2v
      cases p.2 <;> simp [Float64Val.IsFin, Float64Val.val, fEq, float64Zero])⟩
  have hred : unpackReadPair M e zeroWords =
      unpackReadPair M (if -700 ≤ e ∧ e ≤ 600 then e else 0) zeroWords := by
    unfold unpackReadPair
    by_cases h : -700 ≤ e ∧ e ≤ 600
    · simp only [if_pos h]
    · simp only [if_neg h]
      norm_num
  rw [hred]
  split_ifs with h
  · exact key e h.1 h.2
  · exact key 0 (by norm_num) (by norm_num)

lemma part3 (M : ArithModel) (E : ℤ) (x : Float64Val) (hx : fEq x float64Zero) :
    fEq (scalePow2 M E x) float64Zero := by
  rw [fEq_zero hx]
  unfold scalePow2
  split_ifs with h
  · exact fEq_zero_self
  · obtain ⟨y, hy, e⟩ := pow2i_fin E (by omega) (by omega)
    rw [e, mul0]
    exact fEq_zero_self

lemma near0 (M : ArithModel) (s : ℤ) (h1 : -1022 ≤ s) (h2 : s ≤ 1023) :
    (nearestInt128 M float64Zero (pow2i s)).v = 0 := by
  obtain ⟨y, hy, e⟩ := pow2i_fin s h1 h2
  have hf : ∀ (z : ℝ) (hz : IsFloat64 z), f64 z = .finite z hz := fun z hz => by
    unfold f64; rw [dif_pos hz]
  have r0 : rintZ 0 = 0 := by
    unfold rintZ
    rw [if_pos (by rw [Int.fract_zero]; norm_num), Int.floor_zero]
  have rf0 : rintF float64Zero = float64Zero := by
    show f64 (rintZ (0:ℝ) : ℝ) = float64Zero
    rw [r0, Int.cast_zero, hf 0 RoundingBallsAux.isFloat64_zero]
    rfl
  have h63 : IsFloat64 ((2 : ℝ) ^ (-63 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow _ (by norm_num) (by norm_num)
  have h63' : IsFloat64 ((2 : ℝ) ^ (63 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow _ (by norm_num) (by norm_num)
  have fm : M.fma_rn float64Zero (.finite _ h63') float64Zero = float64Zero := by
    rw [M.fma_rn_eq]
    show roundRNVal M.rn M.rn_mem (0 * (2 : ℝ) ^ (63 : ℤ) + 0) = float64Zero
    rw [zero_mul, add_zero, round0]
  have d0 : double2ll float64Zero = 0 := by
    show max (-(2 : ℤ) ^ 63) (min ((2 : ℤ) ^ 63 - 1) (rintZ (0:ℝ))) = 0
    rw [r0]; decide
  unfold nearestInt128
  simp only [e, mul0, rf0, hf _ h63, hf _ h63', neg0, fm, d0]
  decide

lemma toWords0 : toWords 0 = zeroWords := by
  unfold toWords zeroWords u128 Rnd2aDefs.u32
  norm_num
  rfl

lemma part5 (M : ArithModel) (n : ℕ) (s : ℤ) (A : Rnd2bDefs.PairMat)
    (h1 : (-1022 : ℤ) ≤ s) (h2 : s ≤ 1023) (hd : Rnd2bDefs.DiagImagZero A n) (i : ℕ) (hi : i < n) :
    packRowsWord M s A i i 1 = zeroWords := by
  obtain ⟨a, b⟩ := hd i hi
  unfold packRowsWord packPairV
  rw [if_pos le_rfl, fEq_zero a, fEq_zero b, near0 M s h1 h2]
  have : u128 (0 + 0) = 0 := by decide
  rw [this, toWords0]

lemma sum_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ r ∈ Finset.range (n * 2), f r = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => f (2 * i) + f (2 * i + 1)), ← ih,
      show (n + 1) * 2 = n * 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * n = n * 2 by ring, add_assoc]

def Slot (P : ModuliPlan) (m : ℕ) (l : List ℤ) (n1 n2 : ℤ) : Prop :=
  (∀ r ∈ l, -((P.modulus m / 2 : ℕ) : ℤ) ≤ r ∧
      r ≤ (P.modulus m : ℤ) - 1 - ((P.modulus m / 2 : ℕ) : ℤ) ∧ (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
  (if P.cplx = false then ∃ r, l = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
   else if P.kind m = 1 then
     ∃ r0 r1, l = [r0, r1] ∧
       r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
       r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
   else
     ∃ r0 r1 r2, l = [r0, r1, r2] ∧
       r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
       r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)])

lemma negInt8_spec {p : ℕ} (hp : p ≤ 256) (hp2 : 2 ≤ p) {r : ℤ}
    (h1 : -((p / 2 : ℕ) : ℤ) ≤ r) (h2 : r ≤ (p : ℤ) - 1 - ((p / 2 : ℕ) : ℤ)) :
    negInt8 r ≡ -r [ZMOD (p : ℤ)] ∧ (-128 : ℤ) ≤ negInt8 r ∧ negInt8 r ≤ 127 := by
  unfold negInt8
  split_ifs with h
  · subst h
    have hp' : p = 256 := by omega
    subst hp'
    refine ⟨by decide, by norm_num, by norm_num⟩
  · exact ⟨Int.ModEq.refl _, by omega, by omega⟩

lemma slot_neg (P : ModuliPlan) (m : ℕ) (hp : P.modulus m ≤ 256) (hp2 : 2 ≤ P.modulus m)
    (l : List ℤ) (n1 n2 : ℤ) (h : Slot P m l n1 n2) :
    (∀ r ∈ l.map negInt8, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
    (if P.cplx = false then ∃ r, l.map negInt8 = [r] ∧ r ≡ -n1 [ZMOD (P.modulus m : ℤ)]
     else if P.kind m = 1 then
       ∃ r0 r1, l.map negInt8 = [r0, r1] ∧
         r0 ≡ -n1 + (P.rootJ m : ℤ) * -n2 [ZMOD (P.modulus m : ℤ)] ∧
         r1 ≡ -n1 - (P.rootJ m : ℤ) * -n2 [ZMOD (P.modulus m : ℤ)]
     else
       ∃ r0 r1 r2, l.map negInt8 = [r0, r1, r2] ∧
         r0 ≡ -n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ -n2 [ZMOD (P.modulus m : ℤ)] ∧
         r2 ≡ -n1 + -n2 [ZMOD (P.modulus m : ℤ)]) := by
  obtain ⟨hr, hc⟩ := h
  have hneg : ∀ r ∈ l, negInt8 r ≡ -r [ZMOD (P.modulus m : ℤ)] ∧ (-128 : ℤ) ≤ negInt8 r ∧
      negInt8 r ≤ 127 := fun r hr' => negInt8_spec hp hp2 (hr r hr').1 (hr r hr').2.1
  have key : ∀ r ∈ l, ∀ z, r ≡ z [ZMOD (P.modulus m : ℤ)] →
      negInt8 r ≡ -z [ZMOD (P.modulus m : ℤ)] := fun r hr' z hz => (hneg r hr').1.trans hz.neg
  refine ⟨?_, ?_⟩
  · intro r hr'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr'
    exact (hneg a ha).2
  · split_ifs at hc ⊢
    · obtain ⟨r, e, h⟩ := hc
      subst e
      exact ⟨negInt8 r, rfl, key r (by simp) _ h⟩
    · obtain ⟨r0, r1, e, a, b⟩ := hc
      subst e
      refine ⟨negInt8 r0, negInt8 r1, rfl, ?_, ?_⟩
      · have h := key r0 (by simp) _ a
        rwa [show -(n1 + (P.rootJ m : ℤ) * n2) = -n1 + (P.rootJ m : ℤ) * -n2 by ring] at h
      · have h := key r1 (by simp) _ b
        rwa [show -(n1 - (P.rootJ m : ℤ) * n2) = -n1 - (P.rootJ m : ℤ) * -n2 by ring] at h
    · obtain ⟨r0, r1, r2, e, a, b, c⟩ := hc
      subst e
      refine ⟨negInt8 r0, negInt8 r1, negInt8 r2, rfl, key r0 (by simp) _ a,
        key r1 (by simp) _ b, ?_⟩
      have h := key r2 (by simp) _ c
      rwa [show -(n1 + n2) = -n1 + -n2 by ring] at h

lemma slot_toInt (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (bits : ℕ) (s : ℤ)
    (q conj : Bool) (hO : OutsideFactsV5 M Lb) (hsign : R.innerSign = 1 ∨ R.innerSign = -1)
    (hNR : ToIntegersNoReport M Lb R bits (some s)) (hcx : R.cx = true)
    (P : ModuliPlan) (hKinds : P.KindsOK) (h256 : ∀ x ∈ P.moduli, x.1 ≤ 256)
    (hPc : P.cplx = true) (m : ℕ) (hm : m < P.nMod) (k : ℕ) :
    Slot P m ((toIntegers M Lb R bits (some s) q conj).residues P m k)
      (if k < R.inner then (toIntegers M Lb R bits (some s) q conj).n (2 * k) else 0)
      (if k < R.inner then
        (if conj then -(toIntegers M Lb R bits (some s) q conj).n (2 * k + 1)
          else (toIntegers M Lb R bits (some s) q conj).n (2 * k + 1)) else 0) := by
  have h := rnd_102 M Lb R bits (some s) q conj hO hsign hNR
  simp only at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hW, hW4, hwd⟩ := h
  set X := toIntegers M Lb R bits (some s) q conj with hX
  have hXbits : X.bits = bits := rfl
  have hXcx : X.cx = true := hcx
  have hW1 : 0 < nWords bits := by
    unfold nWords
    by_cases hb : 62 < bits
    · rw [if_pos hb]; unfold ceilDiv; omega
    · rw [if_neg hb]; norm_num
  have hnV : R.nVals = R.inner * 2 := by unfold Row.nVals; rw [hcx]; rfl
  have hz_re : (if k * 2 < R.nVals then
        (if R.cx = true ∧ (k * 2) % 2 = 1 ∧ conj = true then -X.n (k * 2) else X.n (k * 2)) else 0) =
      (if k < R.inner then X.n (2 * k) else 0) := by
    have h0 : ¬ (R.cx = true ∧ (k * 2) % 2 = 1 ∧ conj = true) := fun h => by
      have := h.2.1; omega
    rw [if_neg h0, hnV]
    by_cases hk : k < R.inner
    · rw [if_pos (show k * 2 < R.inner * 2 by omega), if_pos hk, mul_comm]
    · rw [if_neg (show ¬ k * 2 < R.inner * 2 by omega), if_neg hk]
  have hz_im : (if k * 2 + 1 < R.nVals then
        (if R.cx = true ∧ (k * 2 + 1) % 2 = 1 ∧ conj = true then -X.n (k * 2 + 1)
          else X.n (k * 2 + 1)) else 0) =
      (if k < R.inner then (if conj then -X.n (2 * k + 1) else X.n (2 * k + 1)) else 0) := by
    have h0 : (R.cx = true ∧ (k * 2 + 1) % 2 = 1 ∧ conj = true) ↔ conj = true :=
      ⟨fun h => h.2.2, fun h => ⟨hcx, by omega, h⟩⟩
    rw [hnV]
    simp only [h0]
    by_cases hk : k < R.inner
    · rw [if_pos (show k * 2 + 1 < R.inner * 2 by omega), if_pos hk, mul_comm]
    · rw [if_neg (show ¬ k * 2 + 1 < R.inner * 2 by omega), if_neg hk]
  have hwd0 := hwd (k * 2)
  have hwd1 := hwd (k * 2 + 1)
  rw [hz_re] at hwd0
  rw [hz_im] at hwd1
  have hbnd : ∀ z : ℤ, 0 < z + (2 : ℤ) ^ (32 * nWords bits - 1) →
      z + (2 : ℤ) ^ (32 * nWords bits - 1) < (2 : ℤ) ^ (32 * nWords bits) →
      |z| < (2 : ℤ) ^ (32 * nWords bits - 1) := by
    intro z h1 h2
    have hp2w : (2 : ℤ) ^ (32 * nWords bits) = 2 * (2 : ℤ) ^ (32 * nWords bits - 1) := by
      conv_lhs => rw [show 32 * nWords bits = (32 * nWords bits - 1) + 1 by omega, pow_succ]
      ring
    rw [abs_lt]
    constructor <;> omega
  have e : X.residues P m k =
      emitResidues P (nWords bits) m (X.word (k * 2)) (X.word (k * 2 + 1)) := by
    unfold RowInts.residues
    rw [hXbits, hXcx]
    rfl
  rw [e]
  have h := emit_range P (nWords bits) m _ _ (X.word (k * 2)) (X.word (k * 2 + 1)) hKinds h256 hm
    hW1 hW4 (hbnd _ (hwd0 0 hW1).1 (hwd0 0 hW1).2.1)
    (fun _ => hbnd _ (hwd1 0 hW1).1 (hwd1 0 hW1).2.1)
    (fun t ht => (hwd0 t ht).2.2) (fun _ t ht => (hwd1 t ht).2.2)
  exact h

lemma flip_eq (M : ArithModel) (Lb : ArithLibsV5) (R : Row) (bits : ℕ) (s : ℤ) (q q' c c' : Bool)
    (h : R.innerExp = none) (hNR : ToIntegersNoReport M Lb R bits (some s)) :
    ToIntegersNoReport M Lb { R with innerSign := -1 } bits (some s) ∧
    (toIntegers M Lb { R with innerSign := -1 } bits (some s) q' c').n =
      (toIntegers M Lb R bits (some s) q c).n ∧
    (toIntegers M Lb { R with innerSign := -1 } bits (some s) q' c').intNorm =
      (toIntegers M Lb R bits (some s) q c).intNorm := by
  obtain ⟨cx, inner, hi, lo, innerExp, innerSign⟩ := R
  simp only at h
  subst h
  exact ⟨hNR, rfl, rfl⟩

lemma Pbits_le (P : ModuliPlan) (hT : P.Tests) : P.bits ≤ 375 := by
  have hprod_le : P.product ≤ 256 ^ P.nMod := by
    unfold ModuliPlan.product ModuliPlan.nMod
    have hlist : ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1 ≤ 256) → (L.map Prod.fst).prod ≤ 256 ^ L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons x rs ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
        calc x.1 * (rs.map Prod.fst).prod ≤ 256 * 256 ^ rs.length :=
              Nat.mul_le_mul (hL x (by simp)) (ih fun y hy => hL y (by simp [hy]))
          _ = 256 ^ rs.length * 256 := by ring
    exact hlist P.moduli hT.2.1
  have hpow_le : 2 ^ (P.bits + 9) ≤ 2 ^ 384 := by
    calc 2 ^ (P.bits + 9) ≤ P.product := Nat.le_trans (Nat.le_add_right _ _) hT.2.2.2.1
      _ ≤ 256 ^ P.nMod := hprod_le
      _ ≤ 256 ^ 48 := Nat.pow_le_pow_right (by norm_num) hT.2.2.1
      _ = 2 ^ 384 := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
  omega

lemma core (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (A B : RowInts) (K bits c0 : ℕ)
    (s : ℤ) (neg : List ℕ) (C : PairEntry)
    (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hKinds : P.KindsOK) (hPc : P.cplx = true)
    (hAi : A.inner = K) (hAr : A.rowExp = s) (hBr : B.rowExp = s)
    (hIfin : A.intNorm.IsFin) (hI0 : 0 ≤ A.intNorm.val) (hIle : A.intNorm.val ≤ (2 : ℝ) ^ bits)
    (hBint : B.intNorm = A.intNorm) (hba : bits + bits ≤ P.bits) (hPlo : 48 ≤ P.bits)
    (hs : -480 ≤ s ∧ s ≤ 480)
    (hslotA : ∀ m < P.nMod, ∀ k, Slot P m (A.residues P m k)
      (if k < K then A.n (2 * k) else 0) (if k < K then A.n (2 * k + 1) else 0))
    (hslotB : ∀ m < P.nMod, ∀ k, Slot P m (B.residues P m k)
      (if k < K then A.n (2 * k) else 0) (if k < K then -A.n (2 * k + 1) else 0))
    (hC1 : fEq (C 1).1 float64Zero) (hC2 : fEq (C 1).2 float64Zero) :
    let xb := negateColumns neg c0 K (B.residues P)
    ¬ (productOfIntegers M Lb P A B (A.residues P) xb (f64 (-1)) C 1).fail →
    fEq (productOfIntegers M Lb P A B (A.residues P) xb (f64 (-1)) C 1).outHi float64Zero ∧
      fEq (productOfIntegers M Lb P A B (A.residues P) xb (f64 (-1)) C 1).outLo float64Zero := by
  intro xb hfail
  have h256 := hT.2.1
  let Na : ℕ → ℤ × ℤ := fun k => (A.n (2 * k), A.n (2 * k + 1))
  let Nc : ℕ → ℤ × ℤ := fun k =>
    if c0 + k ∈ neg then (-A.n (2 * k), A.n (2 * k + 1)) else (A.n (2 * k), -A.n (2 * k + 1))
  have hPhi := Pbits_le P hT
  have hres : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let res := modularTile P (padded128 K) (A.residues P) xb
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ Rnd2aA.dotIntPart K Na Nc false [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ Rnd2aA.dotIntPart K Na Nc false +
            j * Rnd2aA.dotIntPart K Na Nc true [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ Rnd2aA.dotIntPart K Na Nc false -
            j * Rnd2aA.dotIntPart K Na Nc true [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).1 * (Nc k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (Na k).2 * (Nc k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡ (∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Nc k).1 + (Nc k).2))
            [ZMOD (p : ℤ)] := by
    intro m hm
    have hmem : P.moduli.getD m (1, 0) ∈ P.moduli := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem hm
    have hp2 : 2 ≤ P.modulus m := (hKinds _ hmem).1
    have hp256 : P.modulus m ≤ 256 := h256 _ hmem
    refine rnd110_res_ok P K (padded128 K) (le_padded128 K) (A.residues P) xb Na Nc true
      h256 hKinds hPc (fun h => absurd h (by decide)) m hm ?_ ?_
    · intro k _
      have h := hslotA m hm k
      exact ⟨fun r hr => ⟨(h.1 r hr).2.2.1, (h.1 r hr).2.2.2⟩, h.2⟩
    · intro k _
      have h := hslotB m hm k
      by_cases hmemk : k < K ∧ c0 + k ∈ neg
      · have e : xb m k = (B.residues P m k).map negInt8 := if_pos hmemk
        have h' := slot_neg P m hp256 hp2 _ _ _ h
        rw [if_pos hmemk.1, if_pos hmemk.1, neg_neg] at h'
        have e1 : (if k < K then (Nc k).1 else 0) = -A.n (2 * k) := by
          simp only [Nc, if_pos hmemk.1, if_pos hmemk.2]
        have e2 : (if k < K then (Nc k).2 else 0) = A.n (2 * k + 1) := by
          simp only [Nc, if_pos hmemk.1, if_pos hmemk.2]
        rw [e, e1, e2]
        exact h'
      · have e : xb m k = B.residues P m k := if_neg hmemk
        have e1 : (if k < K then (Nc k).1 else 0) = (if k < K then A.n (2 * k) else 0) := by
          by_cases hk : k < K
          · have : c0 + k ∉ neg := fun h => hmemk ⟨hk, h⟩
            simp only [Nc, if_pos hk, if_neg this]
          · simp only [if_neg hk]
        have e2 : (if k < K then (Nc k).2 else 0) = (if k < K then -A.n (2 * k + 1) else 0) := by
          by_cases hk : k < K
          · have : c0 + k ∉ neg := fun h => hmemk ⟨hk, h⟩
            simp only [Nc, if_pos hk, if_neg this]
          · simp only [if_neg hk]
        rw [e, e1, e2]
        exact ⟨fun r hr => ⟨(h.1 r hr).2.2.1, (h.1 r hr).2.2.2⟩, h.2⟩
  have hdot0 : Rnd2aA.dotIntPart K Na Nc true = 0 := by
    unfold Rnd2aA.dotIntPart
    rw [if_pos rfl]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : c0 + k ∈ neg
    · simp only [Na, Nc, if_pos h]; ring
    · simp only [Na, Nc, if_neg h]; ring
  have h107 := rnd_107 M P K Na Nc (modularTile P (padded128 K) (A.residues P) xb) hT hKinds
    (fun h => by rw [hPc] at h; exact absurd h (by decide)) hres
  simp only at h107
  obtain ⟨_, h107t⟩ := h107
  obtain ⟨hdig, hsum⟩ := h107t hPc
  rw [hdot0] at hsum

  have hbound := rnd110_bound_ok M A.intNorm B.intNorm bits bits P.bits hba hPlo hPhi
    hIfin (by rw [hBint]; exact hIfin) hI0 (by rw [hBint]; exact hI0) hIle
    (by rw [hBint]; exact hIle)
  simp only at hbound
  have hc1 : (C 1).1 = float64Zero := fEq_zero hC1
  have hc2 : (C 1).2 = float64Zero := fEq_zero hC2
  have hz : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨trivial, rfl⟩
  have h109 := rnd_109 M Lb P
    (accumulateDigits M P (modularTile P (padded128 K) (A.residues P) xb) true)
    (fun l => ⌊(accumulateDigits M P (modularTile P (padded128 K) (A.residues P) xb) true l).val⌋)
    0 (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (C 1).1 (C 1).2 (-1) 0 s s hO hT hPlo (by rw [abs_zero]; positivity) hdig hsum
    hbound.1 hbound.2 (Or.inr rfl) (by norm_num) (by norm_num) hs.1 hs.2 hs.1 hs.2
    (by rw [Int.cast_zero, abs_zero, zero_mul]; exact zpow_nonneg (by norm_num) _)
    (by rw [Int.cast_zero, abs_zero, zero_mul]; exact zpow_nonneg (by norm_num) _)
    (by rw [hc1]; exact hz.1) (by rw [hc2]; exact hz.1)
    (by rw [hc1, hz.2, abs_zero]; exact zpow_nonneg (by norm_num) _)
    (by rw [hc2, hz.2, abs_zero]; exact zpow_nonneg (by norm_num) _)
  simp only at h109
  have hm1 : (-1 : ℝ) * (2 : ℝ) ^ (0 : ℤ) = -1 := by rw [zpow_zero, mul_one]
  rw [hm1] at h109
  have hout : productOfIntegers M Lb P A B (A.residues P) xb (f64 (-1)) C 1 = crtFinish M Lb P
      (accumulateDigits M P (modularTile P (padded128 K) (A.residues P) xb) true)
      (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
      (M.mul_rn (f64 (-1)) (pow2i (-s))) (pow2i (-s)) (C 1).1 (C 1).2 := by
    unfold productOfIntegers
    rw [hAi, hAr, hBr]
    rfl
  rw [← hout] at h109
  obtain ⟨hfh, hfl, _, _, herr, hlow⟩ := h109 hfail
  rw [hc1, hc2, hz.2] at herr
  simp only [Int.cast_zero, mul_zero, zero_mul, abs_zero, add_zero, sub_zero] at herr
  generalize (productOfIntegers M Lb P A B (A.residues P) xb (f64 (-1)) C 1).outHi = hi
    at hfh herr hlow ⊢
  generalize (productOfIntegers M Lb P A B (A.residues P) xb (f64 (-1)) C 1).outLo = lo
    at hfl herr hlow ⊢
  have hu : u ≤ 1 / 10 := by unfold u; norm_num
  have hu0 : (0 : ℝ) ≤ u := by unfold u; positivity
  have hhv : hi.val = 0 := by
    have h1 : |hi.val| ≤ |hi.val + lo.val| + |lo.val| := by
      have := abs_sub (hi.val + lo.val) lo.val
      rwa [add_sub_cancel_right] at this
    have hu2 : u ^ 2 ≤ 1 / 100 := by
      have := mul_le_mul hu hu hu0 (by norm_num)
      rw [sq]; linarith only [this]
    have h2 : (6 / 5 : ℝ) * u ^ 2 * |hi.val| ≤ 1 / 5 * |hi.val| :=
      mul_le_mul_of_nonneg_right (by linarith only [hu2]) (abs_nonneg _)
    have h3 : u * |hi.val| ≤ 1 / 10 * |hi.val| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    have h4 : |hi.val| ≤ 0 := by
      linarith only [h1, h2, h3, herr, hlow, abs_nonneg hi.val]
    exact abs_nonpos_iff.mp h4
  have hlv : lo.val = 0 := by
    rw [hhv, abs_zero, mul_zero] at hlow
    exact abs_nonpos_iff.mp hlow
  have fin0 : ∀ x : Float64Val, x.IsFin → x.val = 0 → fEq x float64Zero := by
    intro x h1 h2
    cases x with
    | finite v hv => exact h2
    | posInf => exact absurd h1 (by simp [Float64Val.IsFin])
    | negInf => exact absurd h1 (by simp [Float64Val.IsFin])
    | nan => exact absurd h1 (by simp [Float64Val.IsFin])
  exact ⟨fin0 _ hfh hhv, fin0 _ hfl hlv⟩

lemma part6 (M : ArithModel) (Lb : ArithLibsV5) (P : ModuliPlan) (Ra : Row) (bits c0 : ℕ)
    (s : ℤ) (qA : Bool) (neg : List ℕ) (C : PairEntry)
    (hO : OutsideFactsV5 M Lb) (hT : P.Tests) (hKinds : P.KindsOK) (hPc : P.cplx = true)
    (hcx : Ra.cx = true) (hexp : Ra.innerExp = none) (hsgn : Ra.innerSign = 1)
    (hNR : ToIntegersNoReport M Lb Ra bits (some s))
    (hC1 : fEq (C 1).1 float64Zero) (hC2 : fEq (C 1).2 float64Zero) :
    let Rb : Row := { Ra with innerSign := -1 }
    let A := toIntegers M Lb Ra bits (some s) qA false
    let B := toIntegers M Lb Rb bits (some s) false true
    let xb := negateColumns neg c0 Ra.inner (B.residues P)
    let alpha := f64 (-1)
    ProductRequire P A B alpha →
    let out := productOfIntegers M Lb P A B (A.residues P) xb alpha C 1
    ¬ out.fail →
    fEq out.outHi float64Zero ∧ fEq out.outLo float64Zero := by
  intro Rb A B xb alpha hReq out hfail
  have hflip := flip_eq M Lb Ra bits s qA false false true hexp hNR
  have hNRb : ToIntegersNoReport M Lb Rb bits (some s) := hflip.1
  have hBn : B.n = A.n := hflip.2.1
  have hBint : B.intNorm = A.intNorm := hflip.2.2
  have h102 := rnd_102 M Lb Ra bits (some s) qA false hO (Or.inl hsgn) hNR
  have hI : A.intNorm.IsFin ∧ 0 ≤ A.intNorm.val ∧ A.intNorm.val ≤ (2 : ℝ) ^ bits :=
    ⟨h102.2.2.2.2.1, h102.2.2.2.2.2.1, h102.2.2.2.2.2.2.1⟩
  have hba : bits + bits ≤ P.bits := hReq.1
  have hPlo : 48 ≤ P.bits := by
    have := hNR.1
    omega
  have hs : -480 ≤ s ∧ s ≤ 480 := ⟨hNR.2.2.2.2.2.1, hNR.2.2.2.2.1⟩
  have hslotA : ∀ m < P.nMod, ∀ k, Slot P m (A.residues P m k)
      (if k < Ra.inner then A.n (2 * k) else 0) (if k < Ra.inner then A.n (2 * k + 1) else 0) := by
    intro m hm k
    exact slot_toInt M Lb Ra bits s qA false hO (Or.inl hsgn) hNR hcx P hKinds hT.2.1 hPc m hm k
  have hslotB : ∀ m < P.nMod, ∀ k, Slot P m (B.residues P m k)
      (if k < Ra.inner then A.n (2 * k) else 0) (if k < Ra.inner then -A.n (2 * k + 1) else 0) := by
    intro m hm k
    rw [← hBn]
    exact slot_toInt M Lb Rb bits s false true hO (Or.inr rfl) hNRb hcx P hKinds hT.2.1 hPc m hm k
  exact core M Lb P A B Ra.inner bits c0 s neg C hO hT hKinds hPc rfl rfl rfl hI.1 hI.2.1 hI.2.2
    hBint hba hPlo hs hslotA hslotB hC1 hC2 hfail

end NSOrbit.LapRnd136Main

namespace NSOrbit

open NSOrbit.LapRnd136Main

theorem rnd_136 : RND_136 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M h l x y h1 h2 h3 h4
    exact part1 M h l x y h1 h2 h3 h4
  · intro M S n e h l i hd hi _ h1 h2
    have hu := unpack0 M e
    unfold unpackAddPair
    rw [hd i hi]
    exact part1 M h l _ _ h1 h2 (by rw [hu.1]; exact fEq_zero_self) (by rw [hu.2]; exact fEq_zero_self)
  · intro M n stored E A hd i hi
    have h := hd i hi
    constructor
    · show fEq (if stored i i then scalePow2 M (E i i) (A.hi i i 1) else A.hi i i 1) float64Zero
      split
      · exact part3 M _ _ h.1
      · exact h.1
    · show fEq (if stored i i then scalePow2 M (E i i) (A.lo i i 1) else A.lo i i 1) float64Zero
      split
      · exact part3 M _ _ h.2
      · exact h.2
  · intro M Lb n on v sgn A hd i hi
    have h := hd i hi
    have h10 : ¬ (i = i ∧ (1 : ℕ) = 0 ∧ on i) := fun h => absurd h.2.1 one_ne_zero
    constructor
    · show fEq (if i = i ∧ (1 : ℕ) = 0 ∧ on i then
          (diagAdd M Lb (A.hi i i 1, A.lo i i 1) (v i) sgn).1 else A.hi i i 1) float64Zero
      rw [if_neg h10]; exact h.1
    · show fEq (if i = i ∧ (1 : ℕ) = 0 ∧ on i then
          (diagAdd M Lb (A.hi i i 1, A.lo i i 1) (v i) sgn).2 else A.lo i i 1) float64Zero
      rw [if_neg h10]; exact h.2
  · intro M n s A h1 h2 hd i hi
    exact part5 M n s A h1 h2 hd i hi
  · intro M Lb P Ra bits c0 s qA neg C hO hT hK hPc hcx hexp hsgn hNR hC1 hC2
    exact part6 M Lb P Ra bits c0 s qA neg C hO hT hK hPc hcx hexp hsgn hNR hC1 hC2

end NSOrbit
