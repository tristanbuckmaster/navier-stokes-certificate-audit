import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.Rnd107Main
import NSOrbit.Proofs.Rnd109Main
import NSOrbit.Proofs.Rnd132Main
import NSOrbit.Proofs.LapRnd118C
import NSOrbit.Proofs.Rnd141Aux

open scoped BigOperators Classical ComplexOrder Matrix
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit.LapRnd123Emit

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

end NSOrbit.LapRnd123Emit
