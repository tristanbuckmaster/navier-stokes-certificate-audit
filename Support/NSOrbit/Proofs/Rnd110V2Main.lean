import Mathlib
import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd101Main
import NSOrbit.Proofs.Rnd102Main
import NSOrbit.Proofs.Rnd107Main
import NSOrbit.Proofs.Rnd108Main
import NSOrbit.Proofs.Rnd109Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd101Main NSOrbit.Rnd102Main

namespace NSOrbit

section Rnd110Helpers

private lemma int_emod_modEq (a b : ℤ) : a % b ≡ a [ZMOD b] := by
  unfold Int.ModEq; simp

private lemma mul_ceilDiv_bounds {a p : ℕ} (hp : 0 < p) :
    a ≤ p * ceilDiv a p ∧ p * ceilDiv a p ≤ a + p - 1 := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + p - 1) p
  have hrem := Nat.mod_lt (a + p - 1) hp
  exact ⟨by omega, by omega⟩

private lemma umulhi_ceilDiv_eq_div {x p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (hx : x < 2 ^ 24) :
    umulhi x (ceilDiv (2 ^ 32) p) = x / p := by
  unfold umulhi
  obtain ⟨hlo_m, hhi_m⟩ := mul_ceilDiv_bounds (a := 2 ^ 32) (by omega : 0 < p)
  set magic := ceilDiv (2 ^ 32) p
  have hdiv_le : x / p ≤ x * magic / 2 ^ 32 := by
    refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 2 ^ 32)).mpr ?_
    have h1 : x / p * p ≤ x := Nat.div_mul_le_self x p
    calc x / p * 2 ^ 32 ≤ x / p * (p * magic) := Nat.mul_le_mul_left _ hlo_m
      _ = x / p * p * magic := by ring
      _ ≤ x * magic := Nat.mul_le_mul_right _ h1
  have hlt_succ : x * magic / 2 ^ 32 < x / p + 1 := by
    refine (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2 ^ 32)).mpr ?_
    have hmod : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
    have hrem : x % p ≤ p - 1 := by
      have := Nat.mod_lt x (by omega : 0 < p)
      omega
    have hsmall : x * (p - 1) < 2 ^ 32 := by
      calc x * (p - 1) ≤ (2 ^ 24 - 1) * 255 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 32 := by norm_num
    have hmul : p * (x * magic) < p * ((x / p + 1) * 2 ^ 32) := by
      calc p * (x * magic) = x * (p * magic) := by ring
        _ ≤ x * (2 ^ 32 + p - 1) := Nat.mul_le_mul_left _ hhi_m
        _ = x * 2 ^ 32 + x * (p - 1) := by
            have : 2 ^ 32 + p - 1 = 2 ^ 32 + (p - 1) := by omega
            rw [this, mul_add]
        _ < x * 2 ^ 32 + 2 ^ 32 := by omega
        _ = (p * (x / p) + x % p + 1) * 2 ^ 32 := by
            rw [← hmod]; ring
        _ ≤ (p * (x / p) + (p - 1) + 1) * 2 ^ 32 := by gcongr
        _ = p * ((x / p + 1) * 2 ^ 32) := by
            have : p * (x / p) + (p - 1) + 1 = p * (x / p + 1) := by
              rw [mul_add, mul_one]; omega
            rw [this]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  omega

private lemma int8_centredMod_spec {x p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (hx : x < 2 ^ 24) :
    let r := int8 (centredMod x p (ceilDiv (2 ^ 32) p))
    r ≡ (x : ℤ) - ((p / 2 : ℕ) : ℤ) [ZMOD (p : ℤ)] ∧
      -((p / 2 : ℕ) : ℤ) ≤ r ∧ r ≤ (p : ℤ) - 1 - ((p / 2 : ℕ) : ℤ) ∧
      (-128 : ℤ) ≤ r ∧ r ≤ 127 := by
  dsimp only
  have hum : umulhi x (ceilDiv (2 ^ 32) p) = x / p := umulhi_ceilDiv_eq_div hp2 hp256 hx
  have hcm_eq : centredMod x p (ceilDiv (2 ^ 32) p) =
      Rnd2aDefs.u32 ((x % p : ℤ) - ((p / 2 : ℕ) : ℤ)) := by
    unfold centredMod
    rw [hum]
    have hdiv : (x : ℤ) - ((x / p : ℕ) : ℤ) * (p : ℤ) = (x % p : ℤ) := by
      have h := Nat.div_add_mod x p
      rw [mul_comm] at h
      omega
    rw [hdiv]
  rw [hcm_eq]
  set s : ℤ := (x % p : ℤ) - ((p / 2 : ℕ) : ℤ)
  have hrem_lt : x % p < p := Nat.mod_lt x (by omega)
  have hs_lo : -((p / 2 : ℕ) : ℤ) ≤ s := by omega
  have hs_hi : s ≤ (p : ℤ) - 1 - ((p / 2 : ℕ) : ℤ) := by omega
  have h128_lo : (-128 : ℤ) ≤ s := by omega
  have h128_hi : s ≤ 127 := by omega
  have hint8 : int8 (Rnd2aDefs.u32 s) = s := by
    unfold int8 Rnd2aDefs.u32
    by_cases hs0 : 0 ≤ s
    · have hmod : s % (2 : ℤ) ^ 32 = s := Int.emod_eq_of_lt hs0 (by omega)
      rw [hmod]
      have hto : s.toNat % 256 = s.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hto]
      have hlt128 : s.toNat < 128 := by omega
      simp [hlt128]
      omega
    · have hmod : s % (2 : ℤ) ^ 32 = s + (2 : ℤ) ^ 32 := by
        have hlt : s + (2 : ℤ) ^ 32 < (2 : ℤ) ^ 32 := by omega
        have hge : 0 ≤ s + (2 : ℤ) ^ 32 := by omega
        have hadd : s % (2 : ℤ) ^ 32 = (s + (2 : ℤ) ^ 32) % (2 : ℤ) ^ 32 := by simp
        rw [hadd]
        exact Int.emod_eq_of_lt hge hlt
      rw [hmod]
      have hto : (s + (2 : ℤ) ^ 32).toNat % 256 = (s + 256).toNat := by omega
      rw [hto]
      have hge128 : ¬ (s + 256).toNat < 128 := by omega
      simp [hge128]
      omega
  rw [hint8]
  refine ⟨?_, hs_lo, hs_hi, h128_lo, h128_hi⟩
  show s ≡ (x : ℤ) - ((p / 2 : ℕ) : ℤ) [ZMOD (p : ℤ)]
  unfold Int.ModEq
  dsimp only [s]
  rw [Int.sub_emod, Int.emod_emod]
  conv_rhs => rw [Int.sub_emod]

private lemma byteOf_sum_eq {x : ℕ} (hx : x < 2 ^ 32) :
    ∑ y ∈ Finset.range 4, byteOf x y * 2 ^ (8 * y) = x := by
  have h : ∀ y, byteOf x y = x / 2 ^ (8 * y) % 256 := fun _ => rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h]
  omega

private lemma byteOf_byteW (P : ModuliPlan) (m t y : ℕ) (hy : y < 4) (hp256 : P.modulus m ≤ 256)
    (hp2 : 2 ≤ P.modulus m) :
    byteOf (P.byteW m t) y = 256 ^ (4 * t + y) % P.modulus m := by
  have hterm : ∀ j < 4, 256 ^ (4 * t + j) % P.modulus m < 256 := by
    intro j _
    have := Nat.mod_lt (256 ^ (4 * t + j)) (by omega : 0 < P.modulus m)
    omega
  unfold byteOf ModuliPlan.byteW
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 := hterm 0 (by omega)
  have h1 := hterm 1 (by omega)
  have h2 := hterm 2 (by omega)
  have h3 := hterm 3 (by omega)
  interval_cases y <;> omega

private lemma byteOf_byteWJ (P : ModuliPlan) (m t y : ℕ) (hy : y < 4) (hp256 : P.modulus m ≤ 256)
    (hp2 : 2 ≤ P.modulus m) :
    byteOf (P.byteWJ m t) y = P.rootJ m * (256 ^ (4 * t + y) % P.modulus m) % P.modulus m := by
  have hterm : ∀ j < 4, P.rootJ m * (256 ^ (4 * t + j) % P.modulus m) % P.modulus m < 256 := by
    intro j _
    have := Nat.mod_lt (P.rootJ m * (256 ^ (4 * t + j) % P.modulus m)) (by omega : 0 < P.modulus m)
    omega
  unfold byteOf ModuliPlan.byteWJ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 := hterm 0 (by omega)
  have h1 := hterm 1 (by omega)
  have h2 := hterm 2 (by omega)
  have h3 := hterm 3 (by omega)
  interval_cases y <;> omega

private lemma modEq_finset_sum {ι : Type*} {d : ℤ} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD d]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD d] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s')).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma dotBytes_bound_and_mod (P : ModuliPlan) (W m : ℕ) (x : ℕ → ℕ)
    (acc : ℕ) (w : ℕ → ℕ) (fac : ℤ)
    (hW : W ≤ 4) (hacc : acc < 2 ^ 16) (hx_lt : ∀ t < W, x t < 2 ^ 32)
    (hw_byte : ∀ t < W, ∀ y < 4,
      (byteOf (w t) y : ℤ) ≡ fac * (256 : ℤ) ^ (4 * t + y) [ZMOD (P.modulus m : ℤ)]) :
    dotBytes W x w acc ≤ acc + 4 * W * 255 * 255 ∧
    (dotBytes W x w acc : ℤ) ≡ (acc : ℤ) + fac * ∑ t ∈ Finset.range W, (x t : ℤ) * (256 : ℤ) ^ (4 * t)
      [ZMOD (P.modulus m : ℤ)] := by
  have hstep_gen : ∀ k ≤ W,
      let cur := (List.range k).foldl (fun a t => dp4a (x t) (w t) a) acc
      cur ≤ acc + 4 * k * 255 * 255 ∧
      (cur : ℤ) ≡ (acc : ℤ) + fac * ∑ t ∈ Finset.range k, (x t : ℤ) * (256 : ℤ) ^ (4 * t)
        [ZMOD (P.modulus m : ℤ)] := by
    intro k hk
    induction k with
    | zero => simp [Int.ModEq.refl]
    | succ k ih =>
      have hkW : k < W := Nat.lt_of_succ_le hk
      obtain ⟨hbd, hmod⟩ := ih (Nat.le_of_lt hkW)
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set cur := (List.range k).foldl (fun a t => dp4a (x t) (w t) a) acc
      have hsum_bd : ∑ y ∈ Finset.range 4, byteOf (x k) y * byteOf (w k) y ≤ 4 * 255 * 255 := by
        calc ∑ y ∈ Finset.range 4, byteOf (x k) y * byteOf (w k) y
            ≤ ∑ _y ∈ Finset.range 4, 255 * 255 := by
              refine Finset.sum_le_sum fun y _ => Nat.mul_le_mul ?_ ?_ <;>
                exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
          _ = 4 * 255 * 255 := by norm_num
      have hno_wrap : cur + ∑ y ∈ Finset.range 4, byteOf (x k) y * byteOf (w k) y < 2 ^ 32 := by
        omega
      have hdp : dp4a (x k) (w k) cur = cur + ∑ y ∈ Finset.range 4, byteOf (x k) y * byteOf (w k) y := by
        unfold dp4a
        exact Nat.mod_eq_of_lt hno_wrap
      rw [hdp]
      refine ⟨by omega, ?_⟩
      rw [Finset.sum_range_succ (fun t => (x t : ℤ) * (256 : ℤ) ^ (4 * t)) k, mul_add, ← add_assoc]
      push_cast
      refine Int.ModEq.add hmod ?_
      have hinner_mod : (∑ y ∈ Finset.range 4, (byteOf (x k) y : ℤ) * (byteOf (w k) y : ℤ)) ≡
          ∑ y ∈ Finset.range 4, (byteOf (x k) y : ℤ) * (fac * (256 : ℤ) ^ (4 * k + y))
            [ZMOD (P.modulus m : ℤ)] :=
        modEq_finset_sum (Finset.range 4) _ _ fun y hy =>
          Int.ModEq.mul_left _ (hw_byte k hkW y (Finset.mem_range.mp hy))
      refine hinner_mod.trans ?_
      have hxeq : (∑ y ∈ Finset.range 4, (byteOf (x k) y : ℤ) * (fac * (256 : ℤ) ^ (4 * k + y))) =
          fac * ((∑ y ∈ Finset.range 4, (byteOf (x k) y : ℤ) * (2 ^ (8 * y) : ℤ)) * (256 : ℤ) ^ (4 * k)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hpow : (256 : ℤ) ^ (4 * k + y) = (2 ^ (8 * y) : ℤ) * (256 : ℤ) ^ (4 * k) := by
          rw [pow_add, mul_comm ((256 : ℤ) ^ (4 * k)), show (256 : ℤ) = 2 ^ 8 by norm_num, ← pow_mul]
        rw [hpow]; ring
      rw [hxeq]
      have hbx : (∑ y ∈ Finset.range 4, (byteOf (x k) y : ℤ) * (2 ^ (8 * y) : ℤ)) = (x k : ℤ) := by
        exact_mod_cast byteOf_sum_eq (hx_lt k hkW)
      rw [hbx]
  exact hstep_gen W le_rfl

private lemma words_mod_eq {W : ℕ} {N : ℤ} {re : ℕ → ℕ}
    (hW : 1 ≤ W)
    (hN : |N| < (2 : ℤ) ^ (32 * W - 1))
    (hre : ∀ t < W, (re t : ℤ) = (N + (2 : ℤ) ^ (32 * W - 1)) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32) :
    (∑ t ∈ Finset.range W, (re t : ℤ) * (256 : ℤ) ^ (4 * t)) = N + (2 : ℤ) ^ (32 * W - 1) := by
  have hge0 : 0 ≤ N + (2 : ℤ) ^ (32 * W - 1) := by linarith [neg_abs_le N]
  have hlt : N + (2 : ℤ) ^ (32 * W - 1) < (2 : ℤ) ^ (32 * W) := by
    cases W with
    | zero => omega
    | succ k =>
      have hpow : (2 : ℤ) ^ (32 * (k + 1)) = 2 * (2 : ℤ) ^ (32 * (k + 1) - 1) := by
        have h1 : 32 * (k + 1) = (32 * (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      linarith [le_abs_self N]
  set M := (N + (2 : ℤ) ^ (32 * W - 1)).toNat
  have hM_cast : (M : ℤ) = N + (2 : ℤ) ^ (32 * W - 1) := Int.toNat_of_nonneg hge0
  have hM_lt : M < 2 ^ (32 * W) := by
    have : (M : ℤ) < ((2 ^ (32 * W) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hre_nat : ∀ t < W, re t = M / 2 ^ (32 * t) % 2 ^ 32 := by
    intro t ht
    have h1 := hre t ht
    rw [← hM_cast] at h1
    have hcast : ((M / 2 ^ (32 * t) % 2 ^ 32 : ℕ) : ℤ) =
        (M : ℤ) / (2 : ℤ) ^ (32 * t) % (2 : ℤ) ^ 32 := by push_cast; rfl
    exact_mod_cast h1.trans hcast.symm
  rw [← hM_cast]
  suffices h : ∑ t ∈ Finset.range W, re t * 256 ^ (4 * t) = M by exact_mod_cast h
  have hstep : ∀ k ≤ W, ∑ t ∈ Finset.range k, (M / 2 ^ (32 * t) % 2 ^ 32) * 2 ^ (32 * t) =
      M % 2 ^ (32 * k) := by
    intro k _
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 : M % 2 ^ (32 * (k + 1)) = M / 2 ^ (32 * k) % 2 ^ 32 * 2 ^ (32 * k) + M % 2 ^ (32 * k) := by
        rw [show 32 * (k + 1) = 32 * k + 32 by ring, pow_add, Nat.mod_mul]
        ring
      omega
  have hpow256 : ∀ t, 256 ^ (4 * t) = 2 ^ (32 * t) := by
    intro t
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    congr 1; ring
  calc ∑ t ∈ Finset.range W, re t * 256 ^ (4 * t)
      = ∑ t ∈ Finset.range W, (M / 2 ^ (32 * t) % 2 ^ 32) * 2 ^ (32 * t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hre_nat t (Finset.mem_range.mp ht), hpow256 t]
    _ = M % 2 ^ (32 * W) := hstep W le_rfl
    _ = M := Nat.mod_eq_of_lt hM_lt

private lemma emitResidues_spec (P : ModuliPlan) (W m : ℕ) (N N' : ℤ) (re im : ℕ → ℕ)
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
    (∀ r ∈ out, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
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
    obtain ⟨hcm_mod, _, _, hl, hr⟩ := int8_centredMod_spec hp2 hp256 hlt24
    refine ⟨by rintro _ rfl; exact ⟨hl, hr⟩, _, rfl, ?_⟩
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
      obtain ⟨hcm0, _, _, hl0, hr0⟩ := int8_centredMod_spec hp2 hp256 hlt0
      obtain ⟨hcm1, _, _, hl1, hr1⟩ := int8_centredMod_spec hp2 hp256 hlt1
      rw [hx0_eq, hx1_eq]
      refine ⟨by rintro _ (rfl | rfl) <;> [exact ⟨hl0, hr0⟩; exact ⟨hl1, hr1⟩], _, _, rfl, ?_, ?_⟩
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
      obtain ⟨hcm0, _, _, hl0, hr0⟩ := int8_centredMod_spec hp2 hp256 hlt0
      obtain ⟨hcm1, _, _, hl1, hr1⟩ := int8_centredMod_spec hp2 hp256 hlt1
      obtain ⟨hcm2, _, _, hl2, hr2⟩ := int8_centredMod_spec hp2 hp256 hlt2
      rw [hx0_eq, hx1_eq, hx2_eq]
      refine ⟨by rintro _ (rfl | rfl | rfl) <;> [exact ⟨hl0, hr0⟩; exact ⟨hl1, hr1⟩; exact ⟨hl2, hr2⟩],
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

private lemma min_sub_u32_eq_mod {r p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (hr : r < 2 * p) :
    min r (Rnd2aDefs.u32 ((r : ℤ) - (p : ℤ))) = r % p := by
  unfold Rnd2aDefs.u32
  by_cases hlt : r < p
  · have hmod : ((r : ℤ) - (p : ℤ)) % (2 : ℤ) ^ 32 = (r : ℤ) - (p : ℤ) + (2 : ℤ) ^ 32 := by
      have hadd : ((r : ℤ) - (p : ℤ)) % (2 : ℤ) ^ 32 = ((r : ℤ) - (p : ℤ) + (2 : ℤ) ^ 32) % (2 : ℤ) ^ 32 := by
        simp
      rw [hadd]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, Nat.mod_eq_of_lt hlt]
    omega
  · have hmod : ((r : ℤ) - (p : ℤ)) % (2 : ℤ) ^ 32 = (r : ℤ) - (p : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    have hrm : r % p = r - p := by
      have h1 : r - p < p := by omega
      have h2 := Nat.mod_eq_sub_mod (by omega : p ≤ r)
      rw [h2, Nat.mod_eq_of_lt h1]
    rw [hrm]
    omega

private lemma residueLaunch_spec {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
    (prev : Option ℕ) (hprev : ∀ c, prev = some c → c < p)
    (terms : List (ℤ × ℤ)) (hlen : terms.length ≤ 130944)
    (hb : ∀ t ∈ terms, |t.1| ≤ 128 ∧ |t.2| ≤ 128) :
    let res := residueLaunch p prev terms
    res < p ∧
    (res : ℤ) ≡ (prev.getD 0 : ℤ) + (terms.map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)] := by
  unfold residueLaunch
  dsimp only
  set s : ℤ := (terms.map fun t => t.1 * t.2).sum
  have hs_abs : |s| ≤ 130944 * 128 * 128 := by
    have hsum : ∀ L : List (ℤ × ℤ), (∀ t ∈ L, |t.1| ≤ 128 ∧ |t.2| ≤ 128) →
        |(L.map fun t => t.1 * t.2).sum| ≤ (L.length : ℤ) * (128 * 128) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hL a (by simp)
        have hmul : |a.1 * a.2| ≤ 128 * 128 := by
          rw [abs_mul]; nlinarith [abs_nonneg a.1, abs_nonneg a.2]
        have hrest := ih fun t ht => hL t (by simp [ht])
        calc |a.1 * a.2 + (rest.map fun t => t.1 * t.2).sum|
            ≤ |a.1 * a.2| + |(rest.map fun t => t.1 * t.2).sum| := abs_add_le _ _
          _ ≤ 128 * 128 + (rest.length : ℤ) * (128 * 128) := by linarith
          _ = ((rest.length + 1 : ℕ) : ℤ) * (128 * 128) := by push_cast; ring
    have := hsum terms hb
    have hlen' : (terms.length : ℤ) ≤ 130944 := by exact_mod_cast hlen
    nlinarith
  have hlift_lo : 2 ^ 31 - 256 ≤ lift p := by
    unfold lift; rw [mul_comm]
    exact (mul_ceilDiv_bounds (a := 2 ^ 31 - 256) (by omega : 0 < p)).1
  have hlift_hi : lift p ≤ 2 ^ 31 - 1 := by
    unfold lift; rw [mul_comm]
    have h := (mul_ceilDiv_bounds (a := 2 ^ 31 - 256) (by omega : 0 < p)).2
    omega
  have hx_ge : 0 ≤ s + (lift p : ℤ) := by
    have : (2 : ℤ) ^ 31 - 256 ≤ (lift p : ℤ) := by omega
    norm_num at hs_abs this ⊢
    linarith [neg_abs_le s]
  have hx_lt_z : s + (lift p : ℤ) < (2 : ℤ) ^ 32 := by
    have : (lift p : ℤ) ≤ 2 ^ 31 - 1 := by omega
    norm_num at hs_abs this ⊢
    linarith [le_abs_self s]
  set x : ℕ := Rnd2aDefs.u32 (s + (lift p : ℤ))
  have hx_eq : (x : ℤ) = s + (lift p : ℤ) := by
    unfold x Rnd2aDefs.u32
    rw [Int.emod_eq_of_lt hx_ge hx_lt_z, Int.toNat_of_nonneg hx_ge]
  have hx_lt : x < 2 ^ 32 := by omega

  set m := 2 ^ 32 / p
  set q := umulhi x m
  have hm_hi : p * m ≤ 2 ^ 32 := Nat.mul_div_le (2 ^ 32) p
  have hm_lo : 2 ^ 32 ≤ p * m + p - 1 := by
    have hmod := Nat.div_add_mod (2 ^ 32) p
    have hrem : 2 ^ 32 % p ≤ p - 1 := by have := Nat.mod_lt (2 ^ 32) (by omega : 0 < p); omega
    calc 2 ^ 32 = p * m + 2 ^ 32 % p := hmod.symm
      _ ≤ p * m + (p - 1) := Nat.add_le_add_left hrem _
      _ = p * m + p - 1 := by omega
  have hqp_le : q * p ≤ x := by
    have h1 : q * 2 ^ 32 ≤ x * m := Nat.div_mul_le_self (x * m) (2 ^ 32)
    have h2 : p * (q * 2 ^ 32) ≤ x * 2 ^ 32 := by
      calc p * (q * 2 ^ 32) ≤ p * (x * m) := Nat.mul_le_mul_left _ h1
        _ = x * (p * m) := by ring
        _ ≤ x * 2 ^ 32 := Nat.mul_le_mul_left _ hm_hi
    have h3 : q * p * 2 ^ 32 ≤ x * 2 ^ 32 := by linarith
    exact Nat.le_of_mul_le_mul_right h3 (by norm_num)
  have hrem_lt_2p : x - q * p < 2 * p := by
    have h1 : x * m < (q + 1) * 2 ^ 32 := by
      have hdiv := Nat.div_add_mod (x * m) (2 ^ 32)
      have hrem : x * m % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
      dsimp only [q, umulhi]
      omega
    have hm_lo_z : (2 : ℤ) ^ 32 - (p : ℤ) + 1 ≤ (p : ℤ) * (m : ℤ) := by
      have hm_lo' : 2 ^ 32 + 1 ≤ p * m + p := by omega
      have : (2 : ℤ) ^ 32 + 1 ≤ (p : ℤ) * (m : ℤ) + (p : ℤ) := by exact_mod_cast hm_lo'
      linarith
    have hx_lt_z' : (x : ℤ) < (2 : ℤ) ^ 32 := by exact_mod_cast hx_lt
    have h1_z : (x : ℤ) * (m : ℤ) < ((q : ℤ) + 1) * (2 : ℤ) ^ 32 := by exact_mod_cast h1
    have h2_z : (x : ℤ) * ((2 : ℤ) ^ 32 - (p : ℤ) + 1) < (p : ℤ) * (((q : ℤ) + 1) * (2 : ℤ) ^ 32) := by
      have hp_pos : (0 : ℤ) < p := by omega
      have hx_nn : (0 : ℤ) ≤ x := by omega
      nlinarith
    have h3_z : (x : ℤ) * ((p : ℤ) - 1) < (p : ℤ) * (2 : ℤ) ^ 32 := by
      have hp1_nn : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
      nlinarith
    have h4_z : ((x : ℤ) - (p : ℤ)) * (2 : ℤ) ^ 32 < ((q : ℤ) + 1) * (p : ℤ) * (2 : ℤ) ^ 32 := by
      nlinarith
    have h5_z : (x : ℤ) < ((q : ℤ) + 2) * (p : ℤ) := by nlinarith
    have h5 : x < (q + 2) * p := by exact_mod_cast h5_z
    have hmul : (q + 2) * p = q * p + 2 * p := by ring
    omega
  set r0 : ℕ := Rnd2aDefs.u32 ((x : ℤ) - (q : ℤ) * (p : ℤ))
  have hr0_eq : r0 = x - q * p := by
    unfold r0 Rnd2aDefs.u32
    have hge : 0 ≤ (x : ℤ) - (q : ℤ) * (p : ℤ) := by omega
    have hlt : (x : ℤ) - (q : ℤ) * (p : ℤ) < (2 : ℤ) ^ 32 := by omega
    rw [Int.emod_eq_of_lt hge hlt]
    omega
  set r1 : ℕ := min r0 (Rnd2aDefs.u32 ((r0 : ℤ) - (p : ℤ)))
  have hr1_eq : r1 = x % p := by
    rw [show r1 = min r0 (Rnd2aDefs.u32 ((r0 : ℤ) - (p : ℤ))) from rfl, hr0_eq]
    rw [min_sub_u32_eq_mod hp2 hp256 hrem_lt_2p]
    have hx_sub : x = (x - q * p) + q * p := by omega
    conv_rhs => rw [hx_sub]
    rw [Nat.add_mul_mod_self_right]
  have hr1_lt : r1 < p := by rw [hr1_eq]; exact Nat.mod_lt x (by omega)
  have hlift_mod : (lift p : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
    unfold lift Int.ModEq; simp
  have hr1_mod : (r1 : ℤ) ≡ s [ZMOD (p : ℤ)] := by
    rw [hr1_eq]
    have h1 : ((x % p : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast int_emod_modEq (x : ℤ) (p : ℤ)
    rw [hx_eq] at h1
    simpa using h1.trans (hlift_mod.add_left s)
  cases prev with
  | none =>
    simp only [Option.getD_none, Nat.cast_zero, zero_add]
    have hmod256 : r1 % 256 = r1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod256]
    exact ⟨hr1_lt, hr1_mod⟩
  | some c =>
    have hc : c < p := hprev c rfl
    simp only [Option.getD_some]
    have hadd_eq : min (Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ))) (Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ) - (p : ℤ))) = (r1 + c) % p := by
      have hrc_eq : Rnd2aDefs.u32 ((r1 : ℤ) + (c : ℤ)) = r1 + c := by
        unfold Rnd2aDefs.u32
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [hrc_eq, show (r1 : ℤ) + (c : ℤ) - (p : ℤ) = ((r1 + c : ℕ) : ℤ) - (p : ℤ) by push_cast; rfl]
      exact min_sub_u32_eq_mod hp2 hp256 (by omega)
    have hmod_lt_p : (r1 + c) % p < p := Nat.mod_lt _ (by omega)
    rw [hadd_eq, Nat.mod_eq_of_lt (by omega : (r1 + c) % p < 256)]
    refine ⟨hmod_lt_p, ?_⟩
    have h1 : (((r1 + c) % p : ℕ) : ℤ) ≡ (r1 : ℤ) + (c : ℤ) [ZMOD (p : ℤ)] := by
      exact_mod_cast int_emod_modEq ((r1 + c : ℕ) : ℤ) (p : ℤ)
    exact h1.trans (by rw [add_comm (c : ℤ) s]; exact hr1_mod.add_right (c : ℤ))

private lemma residueSum_modularLaunches_spec {p K : ℕ} (x y : ℕ → ℤ)
    (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
    (hxy : ∀ k < K, |x k| ≤ 128 ∧ |y k| ≤ 128) :
    let res := residueSum p (modularLaunches K x y)
    res < p ∧ (res : ℤ) ≡ (∑ k ∈ Finset.range K, x k * y k) [ZMOD (p : ℤ)] := by
  have hgen : ∀ (launches : List (List (ℤ × ℤ))),
      (∀ l ∈ launches, l.length ≤ 130944 ∧ ∀ t ∈ l, |t.1| ≤ 128 ∧ |t.2| ≤ 128) →
      let res := residueSum p launches
      res < p ∧ (res : ℤ) ≡ ((launches.flatMap id).map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)] := by
    intro launches hlaunches
    unfold residueSum
    have hfold : ∀ (ls : List (List (ℤ × ℤ))) (init : Option ℕ),
        (∀ c, init = some c → c < p) →
        (∀ l ∈ ls, l.length ≤ 130944 ∧ ∀ t ∈ l, |t.1| ≤ 128 ∧ |t.2| ≤ 128) →
        let r := (ls.foldl (fun (b : Option ℕ) t => some (residueLaunch p b t)) init).getD 0
        r < p ∧ (r : ℤ) ≡ (init.getD 0 : ℤ) + ((ls.flatMap id).map fun t => t.1 * t.2).sum [ZMOD (p : ℤ)] := by
      intro ls
      induction ls with
      | nil =>
        intro init hinit _
        simp only [List.foldl_nil, List.flatMap_nil, List.map_nil, List.sum_nil, add_zero]
        cases init with
        | none => exact ⟨by dsimp; omega, Int.ModEq.refl _⟩
        | some c => exact ⟨hinit c rfl, Int.ModEq.refl _⟩
      | cons l rest ih =>
        intro init hinit hls
        simp only [List.foldl_cons, List.flatMap_cons, id_eq, List.map_append, List.sum_append]
        have ⟨hl_len, hl_bd⟩ := hls l (by simp)
        obtain ⟨hr_lt, hr_mod⟩ := residueLaunch_spec hp2 hp256 init hinit l hl_len hl_bd
        have hprev' : ∀ c, some (residueLaunch p init l) = some c → c < p := by
          intro c hc; injection hc with heq; subst heq; exact hr_lt
        obtain ⟨hf_lt, hf_mod⟩ := ih (some (residueLaunch p init l)) hprev'
          (fun l' hl' => hls l' (by simp [hl']))
        refine ⟨hf_lt, hf_mod.trans ?_⟩
        simp only [Option.getD_some, ← add_assoc]
        exact hr_mod.add_right _
    simpa using hfold launches none (by simp) hlaunches
  have hstep_eq : launchStep = 130944 := by decide
  have hlaunch_ok : ∀ l ∈ modularLaunches K x y, l.length ≤ 130944 ∧ ∀ t ∈ l, |t.1| ≤ 128 ∧ |t.2| ≤ 128 := by
    intro l hl
    unfold modularLaunches at hl
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    refine ⟨by simp [hstep_eq], ?_⟩
    intro t ht
    simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    have hlt : i * launchStep + k < K := by omega
    exact hxy _ hlt
  obtain ⟨hres_lt, hres_mod⟩ := hgen (modularLaunches K x y) hlaunch_ok
  have hflat : ((modularLaunches K x y).flatMap id) = (List.range K).map fun k => (x k, y k) := by
    unfold modularLaunches
    have hchunk : ∀ m : ℕ,
        ((List.range m).map fun i =>
          (List.range (min launchStep (K - i * launchStep))).map fun k =>
            (x (i * launchStep + k), y (i * launchStep + k))).flatMap id =
        (List.range (min K (m * launchStep))).map fun k => (x k, y k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.flatMap_append, List.map_singleton,
            List.flatMap_singleton, id_eq, ih]
        by_cases hle : K ≤ m * launchStep
        · have hsub : K - m * launchStep = 0 := by omega
          have hm1 : min K (m * launchStep) = K := Nat.min_eq_left hle
          have hm2 : min K ((m + 1) * launchStep) = K := Nat.min_eq_left (by nlinarith)
          simp [hsub, hm1, hm2]
        · push Not at hle
          have hadd : min K ((m + 1) * launchStep) =
              m * launchStep + min launchStep (K - m * launchStep) := by
            rw [Nat.add_mul, one_mul]; omega
          rw [Nat.min_eq_right (Nat.le_of_lt hle), hadd, List.range_add, List.map_append]
          congr 1
          rw [List.map_map]
          rfl
    have hge : K ≤ ceilDiv K launchStep * launchStep := by
      rw [mul_comm]
      exact (mul_ceilDiv_bounds (a := K) (by decide : 0 < launchStep)).1
    rw [hchunk, Nat.min_eq_left hge]
  rw [hflat, List.map_map] at hres_mod
  have hsum_list : ((List.range K).map (fun k => x k * y k)).sum = ∑ k ∈ Finset.range K, x k * y k := by
    rw [← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext k
    simp
  rw [show (fun t : ℤ × ℤ => t.1 * t.2) ∘ (fun k => (x k, y k)) = fun k => x k * y k from rfl, hsum_list] at hres_mod
  exact ⟨hres_lt, hres_mod⟩

private lemma isFloat64_pos_ge {x : ℝ} (hx : IsFloat64 x) (hpos : 0 < x) :
    (2 : ℝ) ^ (-1074 : ℤ) ≤ x := by
  obtain ⟨⟨m, e, _, he, rfl⟩, _⟩ := hx
  have hm_pos : 0 < m := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
    have : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left hpos h2.le
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  calc (2 : ℝ) ^ (-1074 : ℤ) = 1 * (2 : ℝ) ^ (-1074 : ℤ) := by ring
    _ ≤ (m : ℝ) * (2 : ℝ) ^ e := mul_le_mul hm1 (zpow_le_zpow_right₀ (by norm_num) he) (by positivity) (by positivity)

private lemma pow2_neg537_le_sqrt_neg1074 :
    (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt ((2 : ℝ) ^ (-1074 : ℤ)) := by
  rw [show (-1074 : ℤ) = (-537 : ℤ) + (-537 : ℤ) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← pow_two, Real.sqrt_sq (by positivity)]

private lemma rn_rel_err_of_ge (M : ArithModel) {x : ℝ}
    (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) : |M.rn x - x| ≤ u * |x| := by
  set a : ℝ := |x|
  have ha_pos : 0 < a := lt_of_lt_of_le (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hx
  set k : ℤ := ⌊Real.logb 2 a⌋
  have hk_lo : (k : ℝ) ≤ Real.logb 2 a := Int.floor_le _
  have hk_hi : Real.logb 2 a < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2_lo : (2 : ℝ) ^ k ≤ a := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_intCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 a) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk_lo
      _ = a := Real.rpow_logb (by norm_num) (by norm_num) ha_pos
  have h2_hi : a < (2 : ℝ) ^ (k + 1) := by
    calc a = (2 : ℝ) ^ (Real.logb 2 a) := (Real.rpow_logb (by norm_num) (by norm_num) ha_pos).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hk_hi
      _ = (2 : ℝ) ^ (k + 1) := by rw [← Real.rpow_intCast 2 (k + 1)]; push_cast; rfl
  have hk_ge : (-1022 : ℤ) ≤ k := by
    have hlt : (2 : ℝ) ^ (-1022 : ℤ) < (2 : ℝ) ^ (k + 1) := lt_of_le_of_lt hx h2_hi
    have : (-1022 : ℤ) < k + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
    omega
  set e : ℤ := k - 52
  have he_ge : (-1074 : ℤ) ≤ e := by omega
  have hpe_pos : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) _
  set t : ℝ := a / (2 : ℝ) ^ e
  have ht_lo : (2 : ℝ) ^ (52 : ℤ) ≤ t := by
    rw [le_div_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simpa [e] using h2_lo
  have ht_hi : t < (2 : ℝ) ^ (53 : ℤ) := by
    rw [div_lt_iff₀ hpe_pos, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have heq : (53 : ℤ) + e = k + 1 := by omega
    rwa [heq]
  have hf_exists : ∃ f : ℝ, IsFloat64Unbounded f ∧ |f - a| ≤ u * a := by
    set m : ℤ := ⌊t + 1 / 2⌋
    have hm_le : (m : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hm_gt : t - 1 / 2 < (m : ℝ) := by linarith [Int.lt_floor_add_one (t + 1 / 2)]
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ e ≤ u * a := by
      have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ e = u * (2 : ℝ) ^ k := by
        unfold u
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [h1]; exact mul_le_mul_of_nonneg_left h2_lo (by unfold u; positivity)
    by_cases htop : m ≤ (2 : ℤ) ^ 53 - 1
    · have hm_nn : 0 ≤ m := by
        have : (0 : ℝ) < (m : ℝ) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (52 : ℤ) := by norm_num
          linarith
        exact_mod_cast le_of_lt this
      have hm_abs : |m| ≤ (2 : ℤ) ^ 53 - 1 := by rwa [abs_of_nonneg hm_nn]
      refine ⟨(m : ℝ) * (2 : ℝ) ^ e, ⟨m, e, hm_abs, he_ge, rfl⟩, ?_⟩
      have hsub : (m : ℝ) * (2 : ℝ) ^ e - a = ((m : ℝ) - t) * (2 : ℝ) ^ e := by
        simp only [t]; field_simp [ne_of_gt hpe_pos]
      rw [hsub, abs_mul, abs_of_pos hpe_pos]
      exact le_trans (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (le_of_lt hpe_pos)) hhalf
    · have hm_eq : m = (2 : ℤ) ^ 53 := by
        have : (m : ℝ) < (2 : ℝ) ^ (53 : ℤ) + 1 := by linarith
        have : m < (2 : ℤ) ^ 53 + 1 := by exact_mod_cast this
        omega
      refine ⟨(2 : ℝ) ^ (k + 1), ⟨1, k + 1, by norm_num, by omega, by simp⟩, ?_⟩
      rw [abs_of_pos (sub_pos.mpr h2_hi)]
      have hdiff : (2 : ℝ) ^ (k + 1) - a = ((2 : ℝ) ^ (53 : ℤ) - t) * (2 : ℝ) ^ e := by
        have h1 : (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ e = (2 : ℝ) ^ (k + 1) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
        rw [sub_mul, h1]; simp only [t]; field_simp [ne_of_gt hpe_pos]
      rw [hdiff]
      have hle : (2 : ℝ) ^ (53 : ℤ) - t ≤ 1 / 2 := by
        have hm_r : (m : ℝ) = (2 : ℝ) ^ (53 : ℤ) := by rw [hm_eq]; norm_num
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hle (le_of_lt hpe_pos)) hhalf
  rcases hf_exists with ⟨f, hf_mem, hf_err⟩
  by_cases hxn : 0 ≤ x
  · calc |M.rn x - x| ≤ |f - x| := M.rn_nearest x f hf_mem
      _ = |f - a| := by rw [show a = x from abs_of_nonneg hxn]
      _ ≤ u * a := hf_err
  · have hnf_mem : IsFloat64Unbounded (-f) := by
      rcases hf_mem with ⟨m, e', hm, he', rfl⟩
      exact ⟨-m, e', by simpa using hm, he', by push_cast; ring⟩
    calc |M.rn x - x| ≤ |-f - x| := M.rn_nearest x (-f) hnf_mem
      _ = |f - a| := by
        rw [show a = -x from abs_of_neg (lt_of_not_ge hxn)]
        rw [show -f - x = -(f - (-x)) by ring, abs_neg]
      _ ≤ u * a := hf_err

private lemma float64_normal_mul_rn_bounds (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64 a) (hb : IsFloat64 b)
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ a * b) (hhi : a * b ≤ (2 : ℝ) ^ (1023 : ℤ)) :
    (M.mul_rn (.finite a ha) (.finite b hb)).IsFin ∧
    a * b * (1 - u) ≤ (M.mul_rn (.finite a ha) (.finite b hb)).val ∧
    (M.mul_rn (.finite a ha) (.finite b hb)).val ≤ a * b * (1 + u) := by
  have hab_nn : 0 ≤ a * b := (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022)).le.trans hlo
  have hrel : |M.rn (a * b) - a * b| ≤ u * (a * b) := by
    have h := rn_rel_err_of_ge M (by rwa [abs_of_nonneg hab_nn])
    rwa [abs_of_nonneg hab_nn] at h
  have hle : M.rn (a * b) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
    have hnear := M.rn_nearest (a * b) ((2 : ℝ) ^ (1023 : ℤ)) (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).1
    by_contra hgt; push Not at hgt
    have hlt : |(2 : ℝ) ^ (1023 : ℤ) - a * b| < |M.rn (a * b) - a * b| := by
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; linarith
    linarith
  have hge : 0 ≤ M.rn (a * b) := by
    have := abs_le.mp hrel
    have hu1 : u ≤ 1 := by unfold u; norm_num
    nlinarith
  have hfin_rn : IsFloat64 (M.rn (a * b)) := by
    refine ⟨M.rn_mem (a * b), ?_⟩
    rw [abs_of_nonneg hge]
    exact hle.trans ((abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ))) ▸ (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2)
  have heq : M.mul_rn (.finite a ha) (.finite b hb) = .finite (M.rn (a * b)) hfin_rn := by
    rw [M.mul_rn_eq]; dsimp only [ieeeMul]; unfold roundRNVal; exact dif_pos hfin_rn.2
  rw [heq]
  have hrel' := abs_le.mp hrel
  refine ⟨trivial, by dsimp [Float64Val.val]; linarith, by dsimp [Float64Val.val]; linarith⟩

private lemma float64_normal_add_rn_bounds (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64 a) (hb : IsFloat64 b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hlo : a + b = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ a + b) (hhi : a + b ≤ (2 : ℝ) ^ (1023 : ℤ)) :
    (M.add_rn (.finite a ha) (.finite b hb)).IsFin ∧
    (a + b) * (1 - u) ≤ (M.add_rn (.finite a ha) (.finite b hb)).val ∧
    (M.add_rn (.finite a ha) (.finite b hb)).val ≤ (a + b) * (1 + u) := by
  rcases hlo with hz | hpos
  · have hmem : IsFloat64 0 := RoundingBallsAux.isFloat64_zero
    have hnear := M.rn_nearest 0 0 hmem.1
    have hrn0 : M.rn 0 = 0 := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hnear))
    have heq : M.add_rn (.finite a ha) (.finite b hb) = .finite 0 hmem := by
      rw [M.add_rn_eq]; dsimp only [ieeeAdd]; unfold roundRNVal; rw [hz, dif_pos (by rw [hrn0]; exact hmem.2)]; congr 1
    rw [heq, hz]
    exact ⟨trivial, by simp [Float64Val.val], by simp [Float64Val.val]⟩
  · have hsum_nn : 0 ≤ a + b := add_nonneg ha0 hb0
    have hrel : |M.rn (a + b) - (a + b)| ≤ u * (a + b) := by
      have h := rn_rel_err_of_ge M (by rwa [abs_of_nonneg hsum_nn])
      rwa [abs_of_nonneg hsum_nn] at h
    have hle : M.rn (a + b) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
      have hnear := M.rn_nearest (a + b) ((2 : ℝ) ^ (1023 : ℤ)) (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).1
      by_contra hgt; push Not at hgt
      have hlt : |(2 : ℝ) ^ (1023 : ℤ) - (a + b)| < |M.rn (a + b) - (a + b)| := by
        rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]; linarith
      linarith
    have hge : 0 ≤ M.rn (a + b) := by
      have := abs_le.mp hrel
      have hu1 : u ≤ 1 := by unfold u; norm_num
      nlinarith
    have hfin_rn : IsFloat64 (M.rn (a + b)) := by
      refine ⟨M.rn_mem (a + b), ?_⟩
      rw [abs_of_nonneg hge]
      exact hle.trans ((abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ))) ▸ (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2)
    have heq : M.add_rn (.finite a ha) (.finite b hb) = .finite (M.rn (a + b)) hfin_rn := by
      rw [M.add_rn_eq]; dsimp only [ieeeAdd]; unfold roundRNVal; exact dif_pos hfin_rn.2
    rw [heq]
    have hrel' := abs_le.mp hrel
    refine ⟨trivial, by dsimp [Float64Val.val]; linarith, by dsimp [Float64Val.val]; linarith⟩

private lemma float64_mul_pow2_exact (M : ArithModel) {a : ℝ} (ha : IsFloat64 a) (e : ℤ)
    (he : IsFloat64 ((2 : ℝ) ^ e))
    (hlo : a = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |a * (2 : ℝ) ^ e|)
    (hhi : |a * (2 : ℝ) ^ e| ≤ (2 : ℝ) ^ (1023 : ℤ)) :
    M.mul_rn (.finite a ha) (.finite ((2 : ℝ) ^ e) he) =
      .finite (a * (2 : ℝ) ^ e) (by
        obtain ⟨⟨m, e0, hm, _he0, rfl⟩, _⟩ := ha
        refine ⟨?_, hhi.trans ((abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ))) ▸
          (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2)⟩
        by_cases hzero : m = 0
        · subst hzero; exact ⟨0, -1074, by norm_num, le_rfl, by simp⟩
        · have hm_lt : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
            have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by exact_mod_cast (by omega : |m| < 2 ^ 53)
            rw [Int.cast_abs] at this; exact this.trans_eq (by norm_num)
          have hlo' := hlo.resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr hzero) (ne_of_gt (zpow_pos (by norm_num) e0)))
          rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), abs_mul,
              abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (e0 + e))] at hlo'
          have he_ge : (-1074 : ℤ) ≤ e0 + e := by
            by_contra hlt; push Not at hlt
            have h1 : (2 : ℝ) ^ (e0 + e) ≤ (2 : ℝ) ^ (-1075 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            have h2 : |(m : ℝ)| * (2 : ℝ) ^ (e0 + e) < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_lt_mul_of_pos_right hm_lt (zpow_pos (by norm_num) _))
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (53 : ℤ) + (-1075) = -1022 by norm_num] at h2
            linarith
          exact ⟨m, e0 + e, hm, he_ge, by rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩) := by
  have hfin : IsFloat64 (a * (2 : ℝ) ^ e) := by
    obtain ⟨⟨m, e0, hm, he0, rfl⟩, _⟩ := ha
    refine ⟨?_, hhi.trans ((abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1023 : ℤ))) ▸
      (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2)⟩
    by_cases hzero : m = 0
    · subst hzero; exact ⟨0, -1074, by norm_num, le_rfl, by simp⟩
    · have hm_lt : |(m : ℝ)| < (2 : ℝ) ^ (53 : ℤ) := by
        have : ((|m| : ℤ) : ℝ) < (((2 : ℤ) ^ 53 : ℤ) : ℝ) := by exact_mod_cast (by omega : |m| < 2 ^ 53)
        rw [Int.cast_abs] at this; exact this.trans_eq (by norm_num)
      have hlo' := hlo.resolve_left (mul_ne_zero (Int.cast_ne_zero.mpr hzero) (ne_of_gt (zpow_pos (by norm_num) e0)))
      rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), abs_mul,
          abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (e0 + e))] at hlo'
      have he_ge : (-1074 : ℤ) ≤ e0 + e := by
        by_contra hlt; push Not at hlt
        have h1 : (2 : ℝ) ^ (e0 + e) ≤ (2 : ℝ) ^ (-1075 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : |(m : ℝ)| * (2 : ℝ) ^ (e0 + e) < (2 : ℝ) ^ (53 : ℤ) * (2 : ℝ) ^ (-1075 : ℤ) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (mul_lt_mul_of_pos_right hm_lt (zpow_pos (by norm_num) _))
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (53 : ℤ) + (-1075) = -1022 by norm_num] at h2
        linarith
      exact ⟨m, e0 + e, hm, he_ge, by rw [mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]⟩
  have hrn : M.rn (a * (2 : ℝ) ^ e) = a * (2 : ℝ) ^ e :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using M.rn_nearest (a * (2 : ℝ) ^ e) (a * (2 : ℝ) ^ e) hfin.1))
  rw [M.mul_rn_eq]; dsimp only [ieeeMul]; unfold roundRNVal
  rw [dif_pos (by rw [hrn]; exact hfin.2)]
  congr 1

private lemma one_le_one_sub_u_sq_mul_up :
    (1 : ℝ) ≤ (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-48 : ℤ)) := by
  unfold u; norm_num

private lemma mul_ru_le_of_isFloat64 (M : ArithModel) {a b z : ℝ}
    (ha : IsFloat64 a) (hb : IsFloat64 b) (hz : IsFloat64 z) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hle : a * b ≤ z) :
    (M.mul_ru (.finite a ha) (.finite b hb)).IsFin ∧
    (M.mul_ru (.finite a ha) (.finite b hb)).val ≤ z := by
  have hru_le : M.ru (a * b) ≤ z := M.ru_least (a * b) z hz.1 hle
  have hru_ge : a * b ≤ M.ru (a * b) := M.ru_ge (a * b)
  have hz_nn : 0 ≤ z := (mul_nonneg ha0 hb0).trans hle
  have hfin : IsFloat64 (M.ru (a * b)) := by
    refine ⟨M.ru_mem (a * b), ?_⟩
    rw [abs_of_nonneg ((mul_nonneg ha0 hb0).trans hru_ge)]
    exact hru_le.trans ((abs_of_nonneg hz_nn) ▸ hz.2)
  have heq : M.mul_ru (.finite a ha) (.finite b hb) = .finite (M.ru (a * b)) hfin := by
    rw [M.mul_ru_eq]; dsimp only [ieeeMul]; unfold roundRUVal; exact dif_pos hfin.2
  rw [heq]
  exact ⟨trivial, hru_le⟩

private lemma rowNorm_zero_or_ge (M : ArithModel) (Lb : ArithLibsV5) (R : Row)
    (hOF : OutsideFactsV5 M Lb)
    (hsg : R.innerSign = 1 ∨ R.innerSign = -1)
    (hexp : ∀ p, R.innerExp = some p → ∀ k < R.inner, |p k| ≤ 1022)
    (hfin : (rowNorm M Lb R).IsFin) :
    (rowNorm M Lb R).val = 0 ∨ (2 : ℝ) ^ (-537 : ℤ) ≤ (rowNorm M Lb R).val := by
  unfold rowNorm at hfin ⊢
  set S := if R.nVals ≤ 2048 then warpSumRU M (fun lane => rowSquareSum M R lane 32) 0
           else blockSumRU M (fun t => rowSquareSum M R t 256)
  have hS_nn : NonnegD S := by
    dsimp only [S]
    split_ifs
    · exact warpSumRU_nonneg M (fun lane => rowSquareSum_nonneg M R hsg hexp lane 32) 0
    · exact blockSumRU_nonneg M (fun t => rowSquareSum_nonneg M R hsg hexp t 256)
  have hnorm_eq : (if R.nVals ≤ 2048 then Lb.sqrt_ru (warpSumRU M (fun lane => rowSquareSum M R lane 32) 0)
      else Lb.sqrt_ru (blockSumRU M fun t => rowSquareSum M R t 256)) = Lb.sqrt_ru S := by
    dsimp only [S]; split_ifs <;> rfl
  rw [hnorm_eq] at hfin ⊢
  cases eS : S with
  | finite v hv =>
    rw [eS] at hS_nn
    have hsq_eq : Lb.sqrt_ru (.finite v hv) = roundRUVal M.ru M.ru_mem (Real.sqrt v) := by
      rw [hOF.out1_card.1]; dsimp only [Float64Val.val]; rw [if_pos (show 0 ≤ v from hS_nn)]
    have hfin' : (roundRUVal M.ru M.ru_mem (Real.sqrt v)).IsFin := by
      rw [← hsq_eq]; rwa [eS] at hfin
    rw [hsq_eq]
    cases er : roundRUVal M.ru M.ru_mem (Real.sqrt v) with
    | finite rv hrv =>
      have hge := (roundRUVal_nonneg_ge M (Real.sqrt_nonneg v)).2 rv hrv er
      by_cases hv0 : v = 0
      · left
        have hsqrt0 : Real.sqrt v = 0 := by rw [hv0, Real.sqrt_zero]
        have hru0 : M.ru 0 = 0 := le_antisymm (M.ru_least 0 0 RoundingBallsAux.isFloat64_zero.1 le_rfl) (M.ru_ge 0)
        unfold roundRUVal at er
        rw [hsqrt0, dif_pos (by rw [hru0]; exact RoundingBallsAux.isFloat64_zero.2)] at er
        injection er with heq
        simpa [Float64Val.val, hru0] using heq.symm
      · right
        have hv_pos : 0 < v := lt_of_le_of_ne hS_nn (Ne.symm hv0)
        have hv_ge : (2 : ℝ) ^ (-1074 : ℤ) ≤ v := isFloat64_pos_ge hv hv_pos
        calc (2 : ℝ) ^ (-537 : ℤ) ≤ Real.sqrt ((2 : ℝ) ^ (-1074 : ℤ)) := pow2_neg537_le_sqrt_neg1074
          _ ≤ Real.sqrt v := Real.sqrt_le_sqrt hv_ge
          _ ≤ rv := hge
    | posInf => rw [er] at hfin'; simp [Float64Val.IsFin] at hfin'
    | negInf => rw [er] at hfin'; simp [Float64Val.IsFin] at hfin'
    | nan => rw [er] at hfin'; simp [Float64Val.IsFin] at hfin'
  | posInf => rw [hOF.out1_card.1, eS] at hfin; simp [Float64Val.IsFin] at hfin
  | negInf => rw [eS] at hS_nn; exact hS_nn.elim
  | nan => rw [hOF.out1_card.1, eS] at hfin; simp [Float64Val.IsFin] at hfin

private lemma rowRest_zero_of_norm (M : ArithModel) (Lb : ArithLibsV5)
    (R : Row) (b : ℕ) (gv : Option ℤ)
    (hOF : OutsideFactsV5 M Lb)
    (hs : R.innerSign = 1 ∨ R.innerSign = -1)
    (hNR : ToIntegersNoReport M Lb R b gv)
    (hn0 : (toIntegers M Lb R b gv false false).norm.val = 0) :
    (toIntegers M Lb R b gv false false).restBefore.val = 0 := by
  have h101 := rnd_101 M Lb R hOF hs (fun p hp k hk => by
    have h := hNR.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNR.2.2.2.1
  set s := rowExpOf M b (rowNorm M Lb R) gv
  have hnorm_v0 : (rowNorm M Lb R).val = 0 := by simpa [toIntegers] using hn0
  have hsum0 : ∑ a ∈ Finset.range R.nVals,
      (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
        (4 : ℝ) ^ (R.shift a) = 0 :=
    le_antisymm (by
      have h := h101.2.2.2
      rw [hnorm_v0, zero_pow (by norm_num : 2 ≠ 0)] at h
      exact le_trans h (le_refl 0))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity))
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)).mp hsum0
  have h0 := RoundingBallsAux.isFloat64_zero
  have hru0 : M.ru 0 = 0 := le_antisymm (M.ru_least 0 0 h0.1 le_rfl) (M.ru_ge 0)
  have hrn0 : M.rn 0 = 0 := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using M.rn_nearest 0 0 h0.1))
  have hrest_eq0 : ∀ a < R.nVals, rowRestEntry M R s a = float64Zero := by
    intro a ha
    have ha0 := hall0 a (Finset.mem_range.mpr ha)
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (R.shift a) := zpow_pos (by norm_num) _
    have hsq0 : (|(R.hi a).val| + (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|)) = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp ha0).resolve_right (ne_of_gt h4pos))
    have hhi_v0 : (R.hi a).val = 0 := by
      have hlo_nn : 0 ≤ (match R.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
        cases R.lo <;> simp [abs_nonneg]
      exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    have hhi_eq0 : R.hi a = float64Zero := by
      have hf := (h101.2.2.1 a ha).1
      cases eh : R.hi a with
      | finite v _ => rw [eh] at hhi_v0; simp [float64Zero, show v = 0 from hhi_v0]
      | posInf => simp [Float64Val.IsFin, eh] at hf
      | negInf => simp [Float64Val.IsFin, eh] at hf
      | nan => simp [Float64Val.IsFin, eh] at hf
    have hzero_ni : ∀ (w : Float64Val), w = float64Zero →
        (nearestInt128 M w (pow2i (R.ex s a))).rest = float64Zero := by
      intro w hw; subst hw
      unfold nearestInt128
      have hsh := shift_bound_500 R hs hNR.2.2.1 ha
      have he_ex := pow2i_eq (R.ex s a)
        (by have := hNR.2.2.2.2.1; have := hNR.2.2.2.2.2.1; unfold Row.ex; omega)
        (by have := hNR.2.2.2.2.1; have := hNR.2.2.2.2.2.1; unfold Row.ex; omega)
      have h0_le_om : (0 : ℝ) ≤ omegaMax := by
        have := h0.2; simpa [abs_zero] using this
      have hmul0 : M.mul_rn float64Zero (pow2i (R.ex s a)) = float64Zero := by
        rw [he_ex, M.mul_rn_eq]; simp [ieeeMul, float64Zero, roundRNVal, hrn0, h0_le_om]
      have hrint0 : rintF float64Zero = float64Zero := by
        simp [rintF, float64Zero, rintZ, f64, h0]
      have hsub0 : M.sub_rn float64Zero float64Zero = float64Zero := by
        rw [M.sub_rn_eq]; simp [ieeeAdd, float64Zero, Float64Val.neg, roundRNVal, hrn0, h0_le_om]
      have hfEq0 : fEq float64Zero float64Zero := by simp [fEq, float64Zero]
      dsimp only
      rw [hmul0, hrint0, hsub0, if_neg (by rintro ⟨_, hne⟩; exact hne hfEq0)]
    have hnear_hi : (rowNearHi M R s a).rest = float64Zero := hzero_ni (R.hi a) hhi_eq0
    have hnear_lo : (rowNearLo M R s a).rest = float64Zero := by
      unfold rowNearLo
      cases el : R.lo with
      | none => rfl
      | some l =>
        have hlo_v0 : (l a).val = 0 := by
          rw [el] at hsq0; dsimp at hsq0
          exact abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (R.hi a).val]) (abs_nonneg _))
        have hlo_f := (h101.2.2.1 a ha).2 l el
        have hlo_eq0 : l a = float64Zero := by
          cases eh : l a with
          | finite v _ => rw [eh] at hlo_v0; simp [float64Zero, show v = 0 from hlo_v0]
          | posInf => simp [Float64Val.IsFin, eh] at hlo_f
          | negInf => simp [Float64Val.IsFin, eh] at hlo_f
          | nan => simp [Float64Val.IsFin, eh] at hlo_f
        exact hzero_ni (l a) hlo_eq0
    have h0_le_om : (0 : ℝ) ≤ omegaMax := by have := h0.2; simpa [abs_zero] using this
    unfold rowRestEntry
    rw [hnear_hi, hnear_lo, M.add_ru_eq]
    simp [Float64Val.abs, ieeeAdd, float64Zero, roundRUVal, hru0, h0_le_om]
  have h0_le_om : (0 : ℝ) ≤ omegaMax := by have := h0.2; simpa [abs_zero] using this
  have hadd0 : M.add_ru float64Zero float64Zero = float64Zero := by
    rw [M.add_ru_eq]; simp [ieeeAdd, float64Zero, roundRUVal, hru0, h0_le_om]
  have hfma0 : M.fma_ru float64Zero float64Zero float64Zero = float64Zero := by
    rw [M.fma_ru_eq]; simp [ieeeFma, float64Zero, roundRUVal, hru0, h0_le_om]
  have hfold_sq0 : ∀ (L : List ℕ), (∀ a ∈ L, a < R.nVals) →
      L.foldl (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero =
        float64Zero := by
    intro L hL
    induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.foldl_cons, hrest_eq0 a (hL a (by simp)), hfma0]
      exact ih fun b hb => hL b (by simp [hb])
  have hwarp0 : warpSumRU M (fun _ => float64Zero) 0 = float64Zero := by
    simp [warpSumRU, warpStep, hadd0]
  have hpart0 : ∀ blk, rowPartial M R s blk = float64Zero := by
    intro blk; unfold rowPartial
    have hfun : (fun lane =>
        (((List.range 4).flatMap fun seg => (List.range 4).flatMap fun e => (List.range (nParts R.cx)).map fun c =>
            (((blk * 4 + seg) * 32 + lane) * 4 + e) * nParts R.cx + c).filter fun a => a < R.nVals).foldl
          (fun sq a => M.fma_ru (rowRestEntry M R s a) (rowRestEntry M R s a) sq) float64Zero) =
        fun _ => float64Zero := by
      ext lane
      exact hfold_sq0 _ fun a ha => by simpa using (List.mem_filter.mp ha).2
    rw [hfun, hwarp0]
  have hS0 : (List.range (ceilDiv (padded128 R.inner) 512)).foldl
      (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero = float64Zero := by
    have : ∀ L : List ℕ, L.foldl (fun acc k => M.add_ru acc (rowPartial M R s k)) float64Zero = float64Zero := by
      intro L; induction L with
      | nil => rfl
      | cons k rs ih => simp only [List.foldl_cons, hpart0 k, hadd0]; exact ih
    exact this _
  have hrho0 : rowRho M Lb R s (rowNorm M Lb R) = float64Zero := by
    unfold rowRho; dsimp only; rw [hS0]
    by_cases hnpos : fLt float64Zero (rowNorm M Lb R)
    · rw [if_pos (Or.inr hnpos)]
      have hsq0 : Lb.sqrt_ru float64Zero = float64Zero := by
        rw [hOF.out1_card.1]; simp [float64Zero, roundRUVal, hru0, h0_le_om]
      rw [if_neg (by simp [fLt, float64Zero]), hsq0, hadd0]
    · rw [if_neg (by simpa [fLt, float64Zero] using hnpos)]
  have hpow_eq := pow2i_eq (-s)
    (by have := hNR.2.2.2.2.1; omega) (by have := hNR.2.2.2.2.2.1; omega)
  change (M.mul_ru (rowRho M Lb R s (rowNorm M Lb R)) (pow2i (-s))).val = 0
  rw [hrho0, hpow_eq, M.mul_ru_eq]
  simp [ieeeMul, float64Zero, roundRUVal, hru0, h0_le_om, Float64Val.val]

private lemma norm_le_pow350 (M : ArithModel) {x : Float64Val}
    (hx : x.IsFin) (hmod : fLt x (lit M ((10 : ℝ) ^ (105 : ℕ)))) :
    x.val ≤ (2 : ℝ) ^ (350 : ℤ) := by
  have h10 : (10 : ℝ) ^ (105 : ℕ) ≤ (2 : ℝ) ^ (349 : ℤ) := by
    have ha : (10 : ℝ) ^ (15 : ℕ) ≤ (9 / 10 : ℝ) * (2 : ℝ) ^ (50 : ℕ) := by norm_num
    have hb : ((9 / 10 : ℝ)) ^ (7 : ℕ) ≤ 1 / 2 := by norm_num
    calc (10 : ℝ) ^ (105 : ℕ)
        = ((10 : ℝ) ^ (15 : ℕ)) ^ (7 : ℕ) := by norm_num
      _ ≤ ((9 / 10 : ℝ) * (2 : ℝ) ^ (50 : ℕ)) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) ha 7
      _ = (9 / 10 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ (350 : ℕ) := by rw [mul_pow, ← pow_mul]
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (350 : ℕ) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (2 : ℝ) ^ (349 : ℤ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
              ← zpow_natCast (2 : ℝ) 350, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
  have hge_min : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(10 : ℝ) ^ (105 : ℕ)| := by
    rw [abs_of_nonneg (by positivity)]
    exact (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)).trans (one_le_pow₀ (by norm_num))
  have hrel : |M.rn ((10 : ℝ) ^ (105 : ℕ)) - (10 : ℝ) ^ (105 : ℕ)| ≤ u * (10 : ℝ) ^ (105 : ℕ) := by
    have := rn_rel_err_of_ge M hge_min
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (105 : ℕ))] at this
  have hbd := (abs_le.mp hrel).2
  have hmax : (10 : ℝ) ^ (105 : ℕ) * (1 + u) ≤ (2 : ℝ) ^ (350 : ℤ) := by
    calc (10 : ℝ) ^ (105 : ℕ) * (1 + u)
        ≤ (2 : ℝ) ^ (349 : ℤ) * 2 := mul_le_mul h10 (by unfold u; norm_num) (by unfold u; norm_num) (by positivity)
      _ = (2 : ℝ) ^ (350 : ℤ) := by
          rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
  have h350_om : (2 : ℝ) ^ (350 : ℤ) ≤ omegaMax := by
    unfold omegaMax
    have h1 : (2 : ℝ) ^ (350 : ℤ) ≤ (2 : ℝ) ^ (971 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (972 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (972 : ℤ) = (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) := by
      have : (2 : ℝ) ^ (972 : ℤ) = 2 * (2 : ℝ) ^ (971 : ℤ) := by
        rw [← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      rwa [two_mul] at this
    calc (2 : ℝ) ^ (350 : ℤ)
        ≤ (2 : ℝ) ^ (971 : ℤ) := h1
      _ = (2 : ℝ) ^ (972 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := eq_sub_of_add_eq h3.symm
      _ ≤ (2 : ℝ) ^ (1024 : ℤ) - (2 : ℝ) ^ (971 : ℤ) := sub_le_sub_right h2 _
  have hnn : 0 ≤ M.rn ((10 : ℝ) ^ (105 : ℕ)) := by
    have h1 := (abs_le.mp hrel).1
    have hu1 : u ≤ 1 := by unfold u; norm_num
    nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (105 : ℕ) by positivity]
  have hf : IsFloat64 (M.rn ((10 : ℝ) ^ (105 : ℕ))) := by
    refine ⟨M.rn_mem _, ?_⟩
    rw [abs_of_nonneg hnn]
    linarith
  have hlit_eq : lit M ((10 : ℝ) ^ (105 : ℕ)) = .finite (M.rn ((10 : ℝ) ^ (105 : ℕ))) hf := by
    unfold lit roundRNVal; exact dif_pos hf.2
  rw [hlit_eq] at hmod
  cases hx' : x with
  | finite v hv =>
    rw [hx'] at hmod; dsimp [fLt] at hmod; dsimp [Float64Val.val]; linarith
  | posInf => simp [Float64Val.IsFin, hx'] at hx
  | negInf => simp [Float64Val.IsFin, hx'] at hx
  | nan => simp [Float64Val.IsFin, hx'] at hx

private lemma errorBound_spec (M : ArithModel) (Lb : ArithLibsV5)
    (Ra Rb : Row) (ba bb : ℕ) (ga gb : Option ℤ) (conjB : Bool)
    (alpha : Float64Val) (sg : ℝ) (g : ℤ)
    (hOF : OutsideFactsV5 M Lb)
    (hsA : Ra.innerSign = 1 ∨ Ra.innerSign = -1)
    (hsB : Rb.innerSign = 1 ∨ Rb.innerSign = -1)
    (hNRa : ToIntegersNoReport M Lb Ra ba ga)
    (hNRb : ToIntegersNoReport M Lb Rb bb gb)
    (hsg : sg = 1 ∨ sg = -1) (hg1 : (-21 : ℤ) ≤ g) (hg2 : g ≤ 19)
    (halpha : alpha = f64 (sg * (2 : ℝ) ^ g)) :
    let A := toIntegers M Lb Ra ba ga false false
    let B := toIntegers M Lb Rb bb gb false conjB
    let (row1, col1, row2, col2) := errorBound M A B alpha
    row1.IsFin ∧ col1.IsFin ∧ row2.IsFin ∧ col2.IsFin ∧
    0 ≤ row1.val ∧ 0 ≤ col1.val ∧ 0 ≤ row2.val ∧ 0 ≤ col2.val ∧
    |alpha.val| * (A.rest.val * B.norm.val +
      (2 : ℝ) ^ (-145 : ℤ) * (A.norm.val + A.rest.val) * (B.norm.val + B.rest.val) +
      (A.norm.val + A.rest.val) * B.rest.val) ≤
    row1.val * col1.val + row2.val * col2.val := by
  intro A B
  have h101A := rnd_101 M Lb Ra hOF hsA (fun p hp k hk => by
    have h := hNRa.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNRa.2.2.2.1
  have h101B := rnd_101 M Lb Rb hOF hsB (fun p hp k hk => by
    have h := hNRb.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNRb.2.2.2.1
  have h102A := rnd_102 M Lb Ra ba ga false false hOF hsA hNRa
  have h102B := rnd_102 M Lb Rb bb gb false conjB hOF hsB hNRb

  have hnormA_fin : A.norm.IsFin := h101A.1
  have hnormA_nn : 0 ≤ A.norm.val := h101A.2.1
  have hrestA_fin : A.rest.IsFin := h102A.2.2.1
  have hrestA_nn : 0 ≤ A.rest.val := h102A.2.2.2.1
  have hnormB_fin : B.norm.IsFin := h101B.1
  have hnormB_nn : 0 ≤ B.norm.val := h101B.2.1
  have hrestB_fin : B.rest.IsFin := h102B.2.2.1
  have hrestB_nn : 0 ≤ B.rest.val := h102B.2.2.2.1
  have hnormA_0_or : A.norm.val = 0 ∨ (2 : ℝ) ^ (-537 : ℤ) ≤ A.norm.val :=
    rowNorm_zero_or_ge M Lb Ra hOF hsA (fun p hp k hk => by
      have h := hNRa.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) h101A.1
  have hnormB_0_or : B.norm.val = 0 ∨ (2 : ℝ) ^ (-537 : ℤ) ≤ B.norm.val :=
    rowNorm_zero_or_ge M Lb Rb hOF hsB (fun p hp k hk => by
      have h := hNRb.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) h101B.1
  have hnormA_hi : A.norm.val ≤ (2 : ℝ) ^ (350 : ℤ) :=
    norm_le_pow350 M hnormA_fin hNRa.2.2.2.1
  have hnormB_hi : B.norm.val ≤ (2 : ℝ) ^ (350 : ℤ) :=
    norm_le_pow350 M hnormB_fin hNRb.2.2.2.1
  have hrest_hi_gen : ∀ (R : Row) (b : ℕ) (gv : Option ℤ) (cnj : Bool),
      (R.innerSign = 1 ∨ R.innerSign = -1) → ToIntegersNoReport M Lb R b gv →
      (toIntegers M Lb R b gv cnj false).restBefore.val ≤ (2 : ℝ) ^ (605 : ℤ) := by
    intro R b gv cnj hs hNR
    have h102 := rnd_102 M Lb R b gv cnj false hOF hs hNR
    have hrho_le : (rowRho M Lb R (rowExpOf M b (rowNorm M Lb R) gv) (rowNorm M Lb R)).val ≤ (2 : ℝ) ^ (124 : ℤ) := by
      have hle := hNR.2.2.2.2.2.2
      have h101 := rnd_101 M Lb R hOF hs (fun p hp k hk => by
        have h := hNR.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNR.2.2.2.1
      have hnorm_nd : NonnegD (rowNorm M Lb R) := by
        have hnf := h101.1; have hnn := h101.2.1
        cases hne : rowNorm M Lb R <;> simp [hne, NonnegD, Float64Val.IsFin, Float64Val.val] at hnf hnn ⊢
        exact hnn
      have hrho_nd : NonnegD (rowRho M Lb R (rowExpOf M b (rowNorm M Lb R) gv) (rowNorm M Lb R)) := by
        have hrf := h102.1; have hrn := h102.2.1
        cases hre : rowRho M Lb R (rowExpOf M b (rowNorm M Lb R) gv) (rowNorm M Lb R) <;>
          simp [hre, NonnegD, Float64Val.IsFin, Float64Val.val] at hrf hrn ⊢
        exact hrn
      have hslo : (-480 : ℤ) ≤ rowExpOf M b (rowNorm M Lb R) gv := hNR.2.2.2.2.2.1
      have hshi : rowExpOf M b (rowNorm M Lb R) gv ≤ 480 := hNR.2.2.2.2.1
      have hp_s_eq := pow2i_eq (rowExpOf M b (rowNorm M Lb R) gv) (by omega) (by omega)
      have hmul_nn : NonnegD (M.mul_ru (rowNorm M Lb R) (pow2i (rowExpOf M b (rowNorm M Lb R) gv))) := by
        rw [hp_s_eq]; exact mul_ru_nonneg M hnorm_nd (zpow_pos (by norm_num) _)
      have hmul_val_nn : 0 ≤ (M.mul_ru (rowNorm M Lb R) (pow2i (rowExpOf M b (rowNorm M Lb R) gv))).val := by
        cases hme : M.mul_ru (rowNorm M Lb R) (pow2i (rowExpOf M b (rowNorm M Lb R) gv)) <;>
          simp [hme, NonnegD, Float64Val.val] at hmul_nn ⊢
        exact hmul_nn
      have hadd := add_ru_fin M hmul_nn hrho_nd (by
        cases ha : M.add_ru (M.mul_ru (rowNorm M Lb R) (pow2i (rowExpOf M b (rowNorm M Lb R) gv)))
            (rowRho M Lb R (rowExpOf M b (rowNorm M Lb R) gv) (rowNorm M Lb R)) with
        | finite v _ => trivial
        | posInf =>
          rw [ha, pow2i_eq (b : ℤ) (by omega) (by have := hNR.2.1; omega)] at hle
          exact hle.elim
        | negInf =>
          have hnn := add_ru_nonneg M hmul_nn hrho_nd
          rw [ha] at hnn; exact hnn.elim
        | nan =>
          rw [ha, pow2i_eq (b : ℤ) (by omega) (by have := hNR.2.1; omega)] at hle
          exact hle.elim)
      have hadd_le : (M.add_ru (M.mul_ru (rowNorm M Lb R) (pow2i (rowExpOf M b (rowNorm M Lb R) gv)))
          (rowRho M Lb R (rowExpOf M b (rowNorm M Lb R) gv) (rowNorm M Lb R))).val ≤ (2 : ℝ) ^ b := by
        cases ha : M.add_ru _ _ with
        | finite v _ =>
          rw [ha, pow2i_eq (b : ℤ) (by omega) (by have := hNR.2.1; omega)] at hle
          simpa [fLe, Float64Val.val] using hle
        | posInf =>
          rw [ha, pow2i_eq (b : ℤ) (by omega) (by have := hNR.2.1; omega)] at hle
          exact hle.elim
        | negInf =>
          have hnn := add_ru_nonneg M hmul_nn hrho_nd
          rw [ha] at hnn; exact hnn.elim
        | nan =>
          rw [ha, pow2i_eq (b : ℤ) (by omega) (by have := hNR.2.1; omega)] at hle
          exact hle.elim
      have hb_le : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (124 : ℤ) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (by have := hNR.2.1; omega)
      linarith [hadd.2.2, hadd_le, hmul_val_nn, hb_le]
    set s := rowExpOf M b (rowNorm M Lb R) gv
    set rho := rowRho M Lb R s (rowNorm M Lb R)
    have hpow_le : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (480 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := hNR.2.2.2.2.2.1; omega)
    have hprod_le : rho.val * (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (605 : ℤ) := by
      calc rho.val * (2 : ℝ) ^ (-s)
          ≤ (2 : ℝ) ^ (124 : ℤ) * (2 : ℝ) ^ (480 : ℤ) :=
            mul_le_mul hrho_le hpow_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (604 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ (2 : ℝ) ^ (605 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h605_fin : IsFloat64 ((2 : ℝ) ^ (605 : ℤ)) :=
      RoundingBallsAux.isFloat64_zpow 605 (by norm_num) (by norm_num)
    cases hr : rho with
    | finite rv hrv =>
      have hp_eq : pow2i (-s) = .finite ((2 : ℝ) ^ (-s))
          (RoundingBallsAux.isFloat64_zpow (-s) (by have := hNR.2.2.2.2.1; omega) (by have := hNR.2.2.2.2.2.1; omega)) :=
        pow2i_eq (-s) (by have := hNR.2.2.2.2.1; omega) (by have := hNR.2.2.2.2.2.1; omega)
      change (M.mul_ru rho (pow2i (-s))).val ≤ (2 : ℝ) ^ (605 : ℤ)
      rw [hr, hp_eq]
      exact (mul_ru_le_of_isFloat64 M hrv _ h605_fin
        (by have hnn : 0 ≤ rho.val := h102.2.1; rw [hr] at hnn; exact hnn) (by positivity)
        (by simpa [hr, Float64Val.val] using hprod_le)).2
    | posInf => exact absurd (show rho.IsFin from h102.1) (by simp [hr, Float64Val.IsFin])
    | negInf => exact absurd (show rho.IsFin from h102.1) (by simp [hr, Float64Val.IsFin])
    | nan => exact absurd (show rho.IsFin from h102.1) (by simp [hr, Float64Val.IsFin])
  have hrestA_hi : A.rest.val ≤ (2 : ℝ) ^ (605 : ℤ) := hrest_hi_gen Ra ba ga false hsA hNRa
  have hrestB_hi : B.rest.val ≤ (2 : ℝ) ^ (605 : ℤ) := hrest_hi_gen Rb bb gb false hsB hNRb
  have hrestA_zero_of_norm : A.norm.val = 0 → A.rest.val = 0 := by
    intro hn0
    exact rowRest_zero_of_norm M Lb Ra ba ga hOF hsA hNRa hn0
  have hrestB_zero_of_norm : B.norm.val = 0 → B.rest.val = 0 := by
    intro hn0
    have h := rowRest_zero_of_norm M Lb Rb bb gb hOF hsB hNRb (by simpa [B, toIntegers] using hn0)
    simpa [B, toIntegers] using h

  cases hAn : A.norm with
  | posInf => simp [Float64Val.IsFin, hAn] at hnormA_fin
  | negInf => simp [Float64Val.IsFin, hAn] at hnormA_fin
  | nan => simp [Float64Val.IsFin, hAn] at hnormA_fin
  | finite naV hnaF =>
  cases hAr : A.rest with
  | posInf => simp [Float64Val.IsFin, hAr] at hrestA_fin
  | negInf => simp [Float64Val.IsFin, hAr] at hrestA_fin
  | nan => simp [Float64Val.IsFin, hAr] at hrestA_fin
  | finite raV hraF =>
  cases hBn : B.norm with
  | posInf => simp [Float64Val.IsFin, hBn] at hnormB_fin
  | negInf => simp [Float64Val.IsFin, hBn] at hnormB_fin
  | nan => simp [Float64Val.IsFin, hBn] at hnormB_fin
  | finite nbV hnbF =>
  cases hBr : B.rest with
  | posInf => simp [Float64Val.IsFin, hBr] at hrestB_fin
  | negInf => simp [Float64Val.IsFin, hBr] at hrestB_fin
  | nan => simp [Float64Val.IsFin, hBr] at hrestB_fin
  | finite rbV hrbF =>
  rw [hAn] at hnormA_nn hnormA_0_or hnormA_hi hrestA_zero_of_norm
  rw [hAr] at hrestA_nn hrestA_hi hrestA_zero_of_norm
  rw [hBn] at hnormB_nn hnormB_0_or hnormB_hi hrestB_zero_of_norm
  rw [hBr] at hrestB_nn hrestB_hi hrestB_zero_of_norm
  dsimp [Float64Val.val] at hnormA_nn hnormA_0_or hnormA_hi hrestA_zero_of_norm hrestA_nn hrestA_hi hnormB_nn hnormB_0_or hnormB_hi hrestB_zero_of_norm hrestB_nn hrestB_hi

  have h2g_fin : IsFloat64 ((2 : ℝ) ^ g) := RoundingBallsAux.isFloat64_zpow g (by omega) (by omega)
  have halpha_abs_eq : alpha.abs = .finite ((2 : ℝ) ^ g) h2g_fin := by
    have hsg_fin : IsFloat64 (sg * (2 : ℝ) ^ g) := by
      rcases hsg with rfl | rfl
      · simpa using h2g_fin
      · refine ⟨?_, ?_⟩
        · obtain ⟨m, e, hm, he, heq⟩ := h2g_fin.1
          exact ⟨-m, e, by simpa using hm, he, by push_cast; rw [neg_mul, heq]; ring⟩
        · simpa using h2g_fin.2
    have habs_val : |sg * (2 : ℝ) ^ g| = (2 : ℝ) ^ g := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) g)]
      rcases hsg with rfl | rfl <;> norm_num
    rw [halpha, f64, dif_pos hsg_fin]
    simp [Float64Val.abs, habs_val]
  have halpha_abs_val : |alpha.val| = (2 : ℝ) ^ g := by
    rw [halpha, f64]
    have hsg_fin : IsFloat64 (sg * (2 : ℝ) ^ g) := by
      rcases hsg with rfl | rfl
      · simpa using h2g_fin
      · refine ⟨?_, ?_⟩
        · obtain ⟨m, e, hm, he, heq⟩ := h2g_fin.1
          exact ⟨-m, e, by simpa using hm, he, by push_cast; rw [neg_mul, heq]; ring⟩
        · simpa using h2g_fin.2
    rw [dif_pos hsg_fin]; dsimp [Float64Val.val]
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) g)]
    rcases hsg with rfl | rfl <;> norm_num

  have hna_bounds : ∀ {nV rV : ℝ} (hnF : IsFloat64 nV) (hrF : IsFloat64 rV),
      0 ≤ nV → 0 ≤ rV → nV ≤ (2 : ℝ) ^ (350 : ℤ) → rV ≤ (2 : ℝ) ^ (605 : ℤ) →
      (nV = 0 ∨ (2 : ℝ) ^ (-537 : ℤ) ≤ nV) → (nV = 0 → rV = 0) →
      let s := M.add_rn (.finite nV hnF) (.finite rV hrF)
      let na := M.mul_rn s JoinSec5B.float64OneAddPow2Neg48
      na.IsFin ∧ nV + rV ≤ na.val ∧ na.val ≤ (2 : ℝ) ^ (607 : ℤ) ∧ (nV = 0 → na.val = 0) ∧
      (nV ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ na.val) := by
    intro nV rV hnF hrF hn0 hr0 hnhi hrhi hnor hzr
    have hs_lo : nV + rV = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ nV + rV := by
      rcases hnor with rfl | hge
      · left; linarith [hzr rfl]
      · right
        have : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-537 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith
    have hsum_606 : nV + rV ≤ (2 : ℝ) ^ (606 : ℤ) := by
      have h1 : (2 : ℝ) ^ (350 : ℤ) ≤ (2 : ℝ) ^ (605 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (605 : ℤ) + (2 : ℝ) ^ (605 : ℤ) = (2 : ℝ) ^ (606 : ℤ) := by
        rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      exact (add_le_add (hnhi.trans h1) hrhi).trans_eq h2
    have hs_hi : nV + rV ≤ (2 : ℝ) ^ (1023 : ℤ) :=
      hsum_606.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    obtain ⟨hsF, hs_ge, hs_le⟩ := float64_normal_add_rn_bounds M hnF hrF hn0 hr0 hs_lo hs_hi
    have hup_val : JoinSec5B.float64OneAddPow2Neg48.val = 1 + (2 : ℝ) ^ (-48 : ℤ) := rfl
    cases hs_eq : M.add_rn (.finite nV hnF) (.finite rV hrF) with
    | posInf => simp [Float64Val.IsFin, hs_eq] at hsF
    | negInf => simp [Float64Val.IsFin, hs_eq] at hsF
    | nan => simp [Float64Val.IsFin, hs_eq] at hsF
    | finite sv hsvF =>
      rw [hs_eq] at hs_ge hs_le; dsimp [Float64Val.val] at hs_ge hs_le
      by_cases hn_z : nV = 0
      · have hr_z : rV = 0 := hzr hn_z
        have hsv0 : sv = 0 := by simp only [hn_z, hr_z, add_zero, zero_mul] at hs_ge hs_le; linarith
        have hrn0 : M.rn 0 = 0 := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using M.rn_nearest 0 0 RoundingBallsAux.isFloat64_zero.1))
        dsimp only
        rw [M.mul_rn_eq]
        have h0_le_om : (0 : ℝ) ≤ omegaMax := by have := RoundingBallsAux.isFloat64_zero.2; simpa [abs_zero] using this
        simp [JoinSec5B.float64OneAddPow2Neg48, ieeeMul, hsv0, roundRNVal, hrn0, h0_le_om,
          Float64Val.IsFin, Float64Val.val, hn_z, hr_z]
      · have hge537 : (2 : ℝ) ^ (-537 : ℤ) ≤ nV := hnor.resolve_left hn_z
        have hsv_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ sv * (1 + (2 : ℝ) ^ (-48 : ℤ)) := by
          have hu1 : (1 / 2 : ℝ) ≤ 1 - u := by unfold u; norm_num
          have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-538 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2 : (2 : ℝ) ^ (-538 : ℤ) = (2 : ℝ) ^ (-537 : ℤ) * (1 / 2) := by
            rw [show (-538 : ℤ) = -537 + (-1) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          have h3 : (2 : ℝ) ^ (-538 : ℤ) ≤ sv :=
            calc (2 : ℝ) ^ (-538 : ℤ)
                = (2 : ℝ) ^ (-537 : ℤ) * (1 / 2) := h2
              _ ≤ (nV + rV) * (1 - u) := mul_le_mul (by linarith) hu1 (by norm_num) (by linarith)
              _ ≤ sv := hs_ge
          have hup1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-48 : ℤ) := by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-48 : ℤ)]
          exact (h1.trans h3).trans (le_mul_of_one_le_right (le_trans (zpow_nonneg (by norm_num) (-538)) h3) hup1)
        have hup_prod_le : (1 + u) * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 + u) ≤ 2 := by
          unfold u; norm_num
        have hsv_prod_le : sv * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 + u) ≤ (2 : ℝ) ^ (607 : ℤ) := by
          have hsv_bd : sv ≤ (2 : ℝ) ^ (606 : ℤ) * (1 + u) :=
            hs_le.trans (mul_le_mul_of_nonneg_right hsum_606 (by unfold u; norm_num))
          calc sv * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 + u)
              ≤ ((2 : ℝ) ^ (606 : ℤ) * (1 + u)) * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 + u) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsv_bd (by positivity)) (by unfold u; norm_num)
            _ = (2 : ℝ) ^ (606 : ℤ) * ((1 + u) * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 + u)) := by ring
            _ ≤ (2 : ℝ) ^ (606 : ℤ) * 2 := mul_le_mul_of_nonneg_left hup_prod_le (by positivity)
            _ = (2 : ℝ) ^ (607 : ℤ) := by
                rw [mul_comm, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have hsv_hi : sv * (1 + (2 : ℝ) ^ (-48 : ℤ)) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
          have hle1 : sv * (1 + (2 : ℝ) ^ (-48 : ℤ)) ≤ sv * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 + u) :=
            le_mul_of_one_le_right (mul_nonneg (hs_ge.trans' (mul_nonneg (by linarith) (by unfold u; norm_num))) (by positivity))
              (by unfold u; norm_num)
          exact (hle1.trans hsv_prod_le).trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
        obtain ⟨hnaF, hna_ge, hna_le⟩ := float64_normal_mul_rn_bounds M hsvF JoinSec5B.isFloat64_one_add_pow2_neg48 hsv_lo hsv_hi
        dsimp only
        have hsum_le : nV + rV ≤ (M.mul_rn (.finite sv hsvF) JoinSec5B.float64OneAddPow2Neg48).val := by
          calc nV + rV ≤ (nV + rV) * ((1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-48 : ℤ))) :=
                le_mul_of_one_le_right (by linarith) one_le_one_sub_u_sq_mul_up
            _ = (nV + rV) * (1 - u) * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 - u) := by ring
            _ ≤ sv * (1 + (2 : ℝ) ^ (-48 : ℤ)) * (1 - u) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_ge (by positivity)) (by unfold u; norm_num)
            _ ≤ _ := hna_ge
        refine ⟨hnaF, hsum_le, hna_le.trans hsv_prod_le, fun h => absurd h hn_z, fun _ => by linarith⟩
  have hnaA := hna_bounds hnaF hraF hnormA_nn hrestA_nn hnormA_hi hrestA_hi hnormA_0_or hrestA_zero_of_norm
  have hcol1 := hna_bounds hnbF hrbF hnormB_nn hrestB_nn hnormB_hi hrestB_hi hnormB_0_or hrestB_zero_of_norm
  unfold errorBound
  rw [hAn, hAr, hBn, hBr, halpha_abs_eq]
  dsimp only
  set na := M.mul_rn (M.add_rn (.finite naV hnaF) (.finite raV hraF)) JoinSec5B.float64OneAddPow2Neg48
  set col1 := M.mul_rn (M.add_rn (.finite nbV hnbF) (.finite rbV hrbF)) JoinSec5B.float64OneAddPow2Neg48
  have hnaF' : na.IsFin := hnaA.1
  have hcol1F' : col1.IsFin := hcol1.1
  cases hna_eq : na with
  | posInf => exact absurd hnaF' (by simp [hna_eq, Float64Val.IsFin])
  | negInf => exact absurd hnaF' (by simp [hna_eq, Float64Val.IsFin])
  | nan => exact absurd hnaF' (by simp [hna_eq, Float64Val.IsFin])
  | finite naW hnaWF =>
  cases hcol1_eq : col1 with
  | posInf => exact absurd hcol1F' (by simp [hcol1_eq, Float64Val.IsFin])
  | negInf => exact absurd hcol1F' (by simp [hcol1_eq, Float64Val.IsFin])
  | nan => exact absurd hcol1F' (by simp [hcol1_eq, Float64Val.IsFin])
  | finite col1W hcol1WF =>
  change na.IsFin ∧ naV + raV ≤ na.val ∧ na.val ≤ (2 : ℝ) ^ (607 : ℤ) ∧
      (naV = 0 → na.val = 0) ∧ (naV ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ na.val) at hnaA
  change col1.IsFin ∧ nbV + rbV ≤ col1.val ∧ col1.val ≤ (2 : ℝ) ^ (607 : ℤ) ∧
      (nbV = 0 → col1.val = 0) ∧ (nbV ≠ 0 → (2 : ℝ) ^ (-537 : ℤ) ≤ col1.val) at hcol1
  rw [hna_eq] at hnaA; rw [hcol1_eq] at hcol1
  dsimp [Float64Val.val] at hnaA hcol1

  have hal_up_fin : IsFloat64 ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) := by
    have heq : (2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ)) = (((2 : ℤ) ^ 48 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (g - 48) := by
      push_cast
      rw [show (2 : ℝ) ^ g = (2 : ℝ) ^ (48 : ℤ) * (2 : ℝ) ^ (g - 48) by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega]
      rw [show (2 : ℝ) ^ (48 : ℤ) * (2 : ℝ) ^ (g - 48) * (1 + (2 : ℝ) ^ (-48 : ℤ)) =
          ((2 : ℝ) ^ (48 : ℤ) + (2 : ℝ) ^ (48 : ℤ) * (2 : ℝ) ^ (-48 : ℤ)) * (2 : ℝ) ^ (g - 48) by ring,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [heq]
    exact isFloat64_dyadic ((2 : ℤ) ^ 48 + 1) (g - 48) (by norm_num) (by omega) (by omega)
  have hal_up_eq : M.mul_rn (.finite ((2 : ℝ) ^ g) h2g_fin) JoinSec5B.float64OneAddPow2Neg48 =
      .finite ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) hal_up_fin := by
    have hrn : M.rn ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) = (2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ)) :=
      sub_eq_zero.mp (by simpa using M.rn_nearest ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) _ hal_up_fin.1)
    rw [M.mul_rn_eq]
    dsimp only [ieeeMul, JoinSec5B.float64OneAddPow2Neg48, roundRNVal]
    rw [dif_pos (by rw [hrn]; exact hal_up_fin.2)]
    congr 1

  by_cases hnaZ : naV = 0
  · have hraZ : raV = 0 := hrestA_zero_of_norm hnaZ
    have hnaWZ : naW = 0 := hnaA.2.2.2.1 hnaZ
    have h0 := RoundingBallsAux.isFloat64_zero
    have hrn0 : M.rn 0 = 0 := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using M.rn_nearest 0 0 h0.1))
    have h0_le_om : (0 : ℝ) ≤ omegaMax := by have := h0.2; simpa [abs_zero] using this
    rw [hal_up_eq, M.mul_rn_eq, M.mul_rn_eq, M.mul_rn_eq, M.add_rn_eq]
    simp [hnaZ, hraZ, hnaWZ, JoinSec5B.float64Pow2Neg145, ieeeMul, ieeeAdd,
      roundRNVal, hrn0, h0_le_om, Float64Val.IsFin, Float64Val.val]
    exact ⟨by linarith [hcol1.2.1], hrestB_nn⟩
  · have hnaW_ge : (2 : ℝ) ^ (-537 : ℤ) ≤ naW := hnaA.2.2.2.2 hnaZ
    have hnaW_le : naW ≤ (2 : ℝ) ^ (607 : ℤ) := hnaA.2.2.1
    have hnaW_nn : 0 ≤ naW := le_trans (zpow_nonneg (by norm_num) (-537)) hnaW_ge

    have hrow2_eq : M.mul_rn (.finite naW hnaWF) (.finite ((2 : ℝ) ^ g) h2g_fin) =
        .finite (naW * (2 : ℝ) ^ g) _ :=
      float64_mul_pow2_exact M hnaWF g h2g_fin
        (Or.inr (by
          rw [abs_of_pos (mul_pos (lt_of_lt_of_le (by positivity) hnaW_ge) (zpow_pos (by norm_num) g))]
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-558 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = (2 : ℝ) ^ (-537 : ℤ) * (2 : ℝ) ^ (-21 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ naW * (2 : ℝ) ^ g := mul_le_mul hnaW_ge (zpow_le_zpow_right₀ (by norm_num) hg1) (by positivity) hnaW_nn))
        (by
          rw [abs_of_pos (mul_pos (lt_of_lt_of_le (by positivity) hnaW_ge) (zpow_pos (by norm_num) g))]
          calc naW * (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (607 : ℤ) * (2 : ℝ) ^ (19 : ℤ) :=
                mul_le_mul hnaW_le (zpow_le_zpow_right₀ (by norm_num) hg2) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (626 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega))

    have ht1_eq : M.mul_rn (.finite naW hnaWF) JoinSec5B.float64Pow2Neg145 =
        .finite (naW * (2 : ℝ) ^ (-145 : ℤ)) _ :=
      float64_mul_pow2_exact M hnaWF (-145) JoinSec5B.isFloat64_pow2_neg145
        (Or.inr (by
          rw [abs_of_pos (mul_pos (lt_of_lt_of_le (by positivity) hnaW_ge) (by positivity))]
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-682 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            _ = (2 : ℝ) ^ (-537 : ℤ) * (2 : ℝ) ^ (-145 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ naW * (2 : ℝ) ^ (-145 : ℤ) := mul_le_mul_of_nonneg_right hnaW_ge (by positivity)))
        (by
          rw [abs_of_pos (mul_pos (lt_of_lt_of_le (by positivity) hnaW_ge) (by positivity))]
          calc naW * (2 : ℝ) ^ (-145 : ℤ) ≤ (2 : ℝ) ^ (607 : ℤ) * (2 : ℝ) ^ (-145 : ℤ) :=
                mul_le_mul_of_nonneg_right hnaW_le (by positivity)
            _ = (2 : ℝ) ^ (462 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
            _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega))
    rw [hal_up_eq, hrow2_eq, ht1_eq]
    have ht1_lo : (2 : ℝ) ^ (-682 : ℤ) ≤ naW * (2 : ℝ) ^ (-145 : ℤ) := by
      calc (2 : ℝ) ^ (-682 : ℤ) = (2 : ℝ) ^ (-537 : ℤ) * (2 : ℝ) ^ (-145 : ℤ) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        _ ≤ naW * (2 : ℝ) ^ (-145 : ℤ) := mul_le_mul_of_nonneg_right hnaW_ge (by positivity)
    have hsum1_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ raV + naW * (2 : ℝ) ^ (-145 : ℤ) := by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-682 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    have hsum1_hi : raV + naW * (2 : ℝ) ^ (-145 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
      have h1 : naW * (2 : ℝ) ^ (-145 : ℤ) ≤ (2 : ℝ) ^ (462 : ℤ) := by
        calc naW * (2 : ℝ) ^ (-145 : ℤ) ≤ (2 : ℝ) ^ (607 : ℤ) * (2 : ℝ) ^ (-145 : ℤ) :=
              mul_le_mul_of_nonneg_right hnaW_le (by positivity)
          _ = (2 : ℝ) ^ (462 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have h2 : (2 : ℝ) ^ (462 : ℤ) ≤ (2 : ℝ) ^ (605 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h3 : (2 : ℝ) ^ (605 : ℤ) + (2 : ℝ) ^ (605 : ℤ) = (2 : ℝ) ^ (606 : ℤ) := by
        rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
      have h4 : (2 : ℝ) ^ (606 : ℤ) ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      exact ((add_le_add hrestA_hi (h1.trans h2)).trans_eq h3).trans h4
    obtain ⟨hs1F, hs1_ge, hs1_le⟩ := float64_normal_add_rn_bounds M hraF _ hrestA_nn (mul_nonneg hnaW_nn (by positivity)) (Or.inr hsum1_lo) hsum1_hi
    set s1 := M.add_rn (.finite raV hraF) (.finite (naW * (2 : ℝ) ^ (-145 : ℤ)) _)
    change s1.IsFin at hs1F
    cases hs1_eq : s1 with
    | posInf => exact absurd hs1F (by simp [hs1_eq, Float64Val.IsFin])
    | negInf => exact absurd hs1F (by simp [hs1_eq, Float64Val.IsFin])
    | nan => exact absurd hs1F (by simp [hs1_eq, Float64Val.IsFin])
    | finite s1V hs1VF =>
      change (raV + naW * (2 : ℝ) ^ (-145 : ℤ)) * (1 - u) ≤ s1.val at hs1_ge
      change s1.val ≤ (raV + naW * (2 : ℝ) ^ (-145 : ℤ)) * (1 + u) at hs1_le
      rw [hs1_eq] at hs1_ge hs1_le; dsimp [Float64Val.val] at hs1_ge hs1_le
      have hr1_lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ s1V * ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) := by
        have h1 : (2 : ℝ) ^ (-683 : ℤ) ≤ s1V := by
          have hu1 : (1 / 2 : ℝ) ≤ 1 - u := by unfold u; norm_num
          have h683 : (2 : ℝ) ^ (-683 : ℤ) = (2 : ℝ) ^ (-682 : ℤ) * (1 / 2) := by
            rw [show (-683 : ℤ) = -682 + (-1) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          calc (2 : ℝ) ^ (-683 : ℤ)
              = (2 : ℝ) ^ (-682 : ℤ) * (1 / 2) := h683
            _ ≤ (raV + naW * (2 : ℝ) ^ (-145 : ℤ)) * (1 - u) :=
                mul_le_mul (by linarith) hu1 (by norm_num) (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-682 : ℤ)])
            _ ≤ s1V := hs1_ge
        have h2 : (2 : ℝ) ^ (-21 : ℤ) ≤ (2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ)) :=
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hg1).trans
            (le_mul_of_one_le_right (zpow_nonneg (by norm_num) g) (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-48 : ℤ)]))
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-704 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = (2 : ℝ) ^ (-683 : ℤ) * (2 : ℝ) ^ (-21 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ _ := mul_le_mul h1 h2 (by positivity) (le_trans (zpow_nonneg (by norm_num) (-683)) h1)
      have hr1_hi : s1V * ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) ≤ (2 : ℝ) ^ (1023 : ℤ) := by
        have h1 : naW * (2 : ℝ) ^ (-145 : ℤ) ≤ (2 : ℝ) ^ (462 : ℤ) := by
          calc naW * (2 : ℝ) ^ (-145 : ℤ) ≤ (2 : ℝ) ^ (607 : ℤ) * (2 : ℝ) ^ (-145 : ℤ) :=
                mul_le_mul_of_nonneg_right hnaW_le (by positivity)
            _ = (2 : ℝ) ^ (462 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have h2 : (2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ)) ≤ (2 : ℝ) ^ (20 : ℤ) :=
          calc (2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))
              ≤ (2 : ℝ) ^ (19 : ℤ) * 2 := mul_le_mul (zpow_le_zpow_right₀ (by norm_num) hg2) (by norm_num) (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (20 : ℤ) := by rw [mul_comm, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        have hsum_606 : raV + naW * (2 : ℝ) ^ (-145 : ℤ) ≤ (2 : ℝ) ^ (606 : ℤ) := by
          have ha : (2 : ℝ) ^ (462 : ℤ) ≤ (2 : ℝ) ^ (605 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          have hb : (2 : ℝ) ^ (605 : ℤ) + (2 : ℝ) ^ (605 : ℤ) = (2 : ℝ) ^ (606 : ℤ) := by
            rw [← two_mul, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          exact (add_le_add hrestA_hi (h1.trans ha)).trans_eq hb
        have hs1_bd : s1V ≤ (2 : ℝ) ^ (607 : ℤ) :=
          calc s1V ≤ (raV + naW * (2 : ℝ) ^ (-145 : ℤ)) * (1 + u) := hs1_le
            _ ≤ (2 : ℝ) ^ (606 : ℤ) * 2 := mul_le_mul hsum_606 (by unfold u; norm_num) (by unfold u; norm_num) (by positivity)
            _ = (2 : ℝ) ^ (607 : ℤ) := by rw [mul_comm, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        calc s1V * ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ)))
            ≤ (2 : ℝ) ^ (607 : ℤ) * (2 : ℝ) ^ (20 : ℤ) := mul_le_mul hs1_bd h2 (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (627 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          _ ≤ (2 : ℝ) ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      obtain ⟨hr1F, hr1_ge, hr1_le⟩ := float64_normal_mul_rn_bounds M hs1VF hal_up_fin hr1_lo hr1_hi
      have hrow1_ge : (2 : ℝ) ^ g * (raV + (naV + raV) * (2 : ℝ) ^ (-145 : ℤ)) ≤
          (M.mul_rn (.finite s1V hs1VF) (.finite ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) hal_up_fin)).val := by
        have hstep1 : raV + (naV + raV) * (2 : ℝ) ^ (-145 : ℤ) ≤ raV + naW * (2 : ℝ) ^ (-145 : ℤ) := by
          gcongr; exact hnaA.2.1
        calc (2 : ℝ) ^ g * (raV + (naV + raV) * (2 : ℝ) ^ (-145 : ℤ))
            ≤ (2 : ℝ) ^ g * (raV + naW * (2 : ℝ) ^ (-145 : ℤ)) := by gcongr
          _ ≤ (2 : ℝ) ^ g * (raV + naW * (2 : ℝ) ^ (-145 : ℤ)) * ((1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-48 : ℤ))) :=
              le_mul_of_one_le_right
                (mul_nonneg (zpow_nonneg (by norm_num) g) (add_nonneg hrestA_nn (mul_nonneg hnaW_nn (by positivity))))
                one_le_one_sub_u_sq_mul_up
          _ = ((raV + naW * (2 : ℝ) ^ (-145 : ℤ)) * (1 - u)) * ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) * (1 - u) := by ring
          _ ≤ s1V * ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) * (1 - u) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hs1_ge (mul_nonneg (zpow_nonneg (by norm_num) g) (by positivity)))
                (by unfold u; norm_num)
          _ ≤ _ := hr1_ge
      have hrow2_ge : (2 : ℝ) ^ g * (naV + raV) ≤ naW * (2 : ℝ) ^ g := by
        rw [mul_comm ((2 : ℝ) ^ g)]
        exact mul_le_mul_of_nonneg_right hnaA.2.1 (by positivity)
      have hcol1_ge : nbV + rbV ≤ col1W := hcol1.2.1
      refine ⟨hr1F, trivial, trivial, trivial, ?_, ?_, ?_, hrestB_nn, ?_⟩
      · have hnn : 0 ≤ (2 : ℝ) ^ g * (raV + (naV + raV) * (2 : ℝ) ^ (-145 : ℤ)) := by positivity
        exact hnn.trans hrow1_ge
      · dsimp [Float64Val.val]; linarith [hcol1_ge, hnormB_nn, hrestB_nn]
      · exact mul_nonneg hnaW_nn (zpow_nonneg (by norm_num) g)
      · rw [halpha_abs_val]
        dsimp [Float64Val.val]
        have hterm1 : (2 : ℝ) ^ g * (raV * nbV + (2 : ℝ) ^ (-145 : ℤ) * (naV + raV) * (nbV + rbV)) ≤
            (M.mul_rn (.finite s1V hs1VF) (.finite ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) hal_up_fin)).val * col1W := by
          calc (2 : ℝ) ^ g * (raV * nbV + (2 : ℝ) ^ (-145 : ℤ) * (naV + raV) * (nbV + rbV))
              ≤ (2 : ℝ) ^ g * (raV + (naV + raV) * (2 : ℝ) ^ (-145 : ℤ)) * (nbV + rbV) := by
                have hdiff : (2 : ℝ) ^ g * (raV + (naV + raV) * (2 : ℝ) ^ (-145 : ℤ)) * (nbV + rbV) -
                    (2 : ℝ) ^ g * (raV * nbV + (2 : ℝ) ^ (-145 : ℤ) * (naV + raV) * (nbV + rbV)) =
                    (2 : ℝ) ^ g * (raV * rbV) := by ring
                have hnn : 0 ≤ (2 : ℝ) ^ g * (raV * rbV) :=
                  mul_nonneg (zpow_nonneg (by norm_num) g) (mul_nonneg hrestA_nn hrestB_nn)
                linarith
            _ ≤ _ := mul_le_mul hrow1_ge hcol1_ge (by positivity) (by linarith [show 0 ≤ (2 : ℝ) ^ g * (raV + (naV + raV) * (2 : ℝ) ^ (-145 : ℤ)) by positivity])
        have hterm2 : (2 : ℝ) ^ g * ((naV + raV) * rbV) ≤ naW * (2 : ℝ) ^ g * rbV := by
          calc (2 : ℝ) ^ g * ((naV + raV) * rbV) = (2 : ℝ) ^ g * (naV + raV) * rbV := by ring
            _ ≤ naW * (2 : ℝ) ^ g * rbV := mul_le_mul_of_nonneg_right hrow2_ge hrestB_nn
        calc (2 : ℝ) ^ g * (raV * nbV + (2 : ℝ) ^ (-145 : ℤ) * (naV + raV) * (nbV + rbV) + (naV + raV) * rbV)
            = (2 : ℝ) ^ g * (raV * nbV + (2 : ℝ) ^ (-145 : ℤ) * (naV + raV) * (nbV + rbV)) +
              (2 : ℝ) ^ g * ((naV + raV) * rbV) := by ring
          _ ≤ (M.mul_rn (.finite s1V hs1VF) (.finite ((2 : ℝ) ^ g * (1 + (2 : ℝ) ^ (-48 : ℤ))) hal_up_fin)).val * col1W +
              naW * (2 : ℝ) ^ g * rbV := add_le_add hterm1 hterm2

private lemma complex_minkowski {a b c d : ℝ} :
    ‖(⟨a + b, c + d⟩ : ℂ)‖ ≤ ‖(⟨a, c⟩ : ℂ)‖ + ‖(⟨b, d⟩ : ℂ)‖ := by
  exact norm_add_le (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ)

private lemma sqrt_pair_cs {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    |∑ k ∈ s, x k * y k| ≤
      Real.sqrt (∑ k ∈ s, x k ^ 2) * Real.sqrt (∑ k ∈ s, y k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s x y
  have hsq := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  exact hsq

private lemma complex_dot_cs {ι : Type*} (s : Finset ι) (u v : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ k ∈ s, 0 < w k) :
    ‖∑ k ∈ s, u k * v k‖ ≤
      Real.sqrt (∑ k ∈ s, ‖u k‖ ^ 2 * w k ^ 2) *
      Real.sqrt (∑ k ∈ s, ‖v k‖ ^ 2 * (w k)⁻¹ ^ 2) := by
  calc ‖∑ k ∈ s, u k * v k‖
      ≤ ∑ k ∈ s, ‖u k * v k‖ := norm_sum_le s _
    _ = ∑ k ∈ s, (‖u k‖ * w k) * (‖v k‖ * (w k)⁻¹) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [norm_mul]
        have hne : w k ≠ 0 := ne_of_gt (hw k hk)
        field_simp [hne]
    _ ≤ |∑ k ∈ s, (‖u k‖ * w k) * (‖v k‖ * (w k)⁻¹)| := le_abs_self _
    _ ≤ Real.sqrt (∑ k ∈ s, (‖u k‖ * w k) ^ 2) *
        Real.sqrt (∑ k ∈ s, (‖v k‖ * (w k)⁻¹) ^ 2) := sqrt_pair_cs s _ _
    _ = Real.sqrt (∑ k ∈ s, ‖u k‖ ^ 2 * w k ^ 2) *
        Real.sqrt (∑ k ∈ s, ‖v k‖ ^ 2 * (w k)⁻¹ ^ 2) := by
        congr 2 <;> refine Finset.sum_congr rfl fun k _ => by ring

end Rnd110Helpers

private lemma le_padded128 (n : ℕ) : n ≤ padded128 n := by
  unfold padded128 ceilDiv
  have hmod := Nat.div_add_mod (n + 128 - 1) 128
  have hrem : (n + 128 - 1) % 128 < 128 := Nat.mod_lt _ (by norm_num)
  omega

private lemma rnd110_res_ok (P : ModuliPlan) (K padK : ℕ) (hK_le : K ≤ padK)
    (xa xb : ResidueRow) (Na Nb : ℕ → ℤ × ℤ) (cx : Bool)
    (hTests21 : ∀ x ∈ P.moduli, x.1 ≤ 256) (hKinds : P.KindsOK) (hPcx : P.cplx = cx)
    (hcxF_im : cx = false → ∀ k, (Na k).2 = 0 ∧ (Nb k).2 = 0)
    (m : ℕ) (hm : m < P.nMod)
    (hslotA : ∀ k < padK,
      let n1 := if k < K then (Na k).1 else 0
      let n2 := if k < K then (Na k).2 else 0
      (∀ r ∈ xa m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
      (if P.cplx = false then ∃ r, xa m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
       else if P.kind m = 1 then
         ∃ r0 r1, xa m k = [r0, r1] ∧
           r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
           r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
       else
         ∃ r0 r1 r2, xa m k = [r0, r1, r2] ∧
           r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
           r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]))
    (hslotB : ∀ k < padK,
      let n1 := if k < K then (Nb k).1 else 0
      let n2 := if k < K then (Nb k).2 else 0
      (∀ r ∈ xb m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
      (if P.cplx = false then ∃ r, xb m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
       else if P.kind m = 1 then
         ∃ r0 r1, xb m k = [r0, r1] ∧
           r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
           r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
       else
         ∃ r0 r1 r2, xb m k = [r0, r1, r2] ∧
           r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
           r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)])) :
    let p := P.modulus m
    let j : ℤ := P.rootJ m
    let res := modularTile P padK xa xb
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
  intro p j res N0 N1
  have hmem : P.moduli.getD m (1, 0) ∈ P.moduli := by
    rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem hm
  have hp2 : 2 ≤ P.modulus m := (hKinds _ hmem).1
  have hp256 : P.modulus m ≤ 256 := hTests21 _ hmem
  have hpad_sum : ∀ (f : ℕ → ℤ), (∀ k, K ≤ k → f k = 0) →
      ∑ k ∈ Finset.range padK, f k = ∑ k ∈ Finset.range K, f k := by
    intro f hf
    refine (Finset.sum_subset (Finset.range_mono hK_le) fun k _ hnk => ?_).symm
    simp only [Finset.mem_range, not_lt] at hnk
    exact hf k hnk
  have hle128 : ∀ {r : ℤ}, (-128 ≤ r ∧ r ≤ 127) → |r| ≤ 128 :=
    fun h => abs_le.mpr ⟨h.1, h.2.trans (by norm_num)⟩
  by_cases hcxF : P.cplx = false
  · simp only [hcxF, ↓reduceIte]
    have hxy : ∀ k < padK, |(xa m k).getD 0 0| ≤ 128 ∧ |(xb m k).getD 0 0| ≤ 128 := by
      intro k hk
      have hA := hslotA k hk; simp only [hcxF, ↓reduceIte] at hA
      have hB := hslotB k hk; simp only [hcxF, ↓reduceIte] at hB
      obtain ⟨hbA, rA, hrA, _⟩ := hA
      obtain ⟨hbB, rB, hrB, _⟩ := hB
      rw [hrA, hrB]; simp only [List.getD_cons_zero]
      exact ⟨hle128 (hbA rA (by simp [hrA])), hle128 (hbB rB (by simp [hrB]))⟩
    obtain ⟨hlt, hmod⟩ := residueSum_modularLaunches_spec _ _ hp2 hp256 hxy
    refine ⟨hlt, hmod.trans ?_⟩
    have hcongr : (∑ k ∈ Finset.range padK, (xa m k).getD 0 0 * (xb m k).getD 0 0) ≡
        ∑ k ∈ Finset.range padK, (if k < K then (Na k).1 else 0) * (if k < K then (Nb k).1 else 0)
          [ZMOD (P.modulus m : ℤ)] :=
      modEq_finset_sum _ _ _ fun k hk => by
        have hA := hslotA k (Finset.mem_range.mp hk); simp only [hcxF, ↓reduceIte] at hA
        have hB := hslotB k (Finset.mem_range.mp hk); simp only [hcxF, ↓reduceIte] at hB
        obtain ⟨_, rA, hrA, hmA⟩ := hA
        obtain ⟨_, rB, hrB, hmB⟩ := hB
        rw [hrA, hrB]; simp only [List.getD_cons_zero]; exact hmA.mul hmB
    refine hcongr.trans ?_
    rw [hpad_sum _ (fun k hk => by simp [not_lt.mpr hk])]
    have hcx_eq : cx = false := by rw [← hPcx, hcxF]
    have hN0_eq : ∑ k ∈ Finset.range K, (if k < K then (Na k).1 else 0) * (if k < K then (Nb k).1 else 0) = N0 := by
      simp only [N0, Rnd2aA.dotIntPart, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hltK : k < K := Finset.mem_range.mp hk
      obtain ⟨hA0, hB0⟩ := hcxF_im hcx_eq k
      simp [hltK, hA0, hB0]
    rw [hN0_eq]
  · have hcxT : P.cplx = true := Bool.eq_true_of_not_eq_false hcxF
    by_cases hk1 : P.kind m = 1
    · simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte]
      have hj2 : ((P.rootJ m : ℤ)) ^ 2 ≡ -1 [ZMOD (P.modulus m : ℤ)] := by
        have hj := (hKinds _ hmem).2.2.2 hk1
        have hmod_eq : (P.rootJ m * P.rootJ m + 1) % P.modulus m = 0 := by
          unfold ModuliPlan.rootJ; rw [if_pos hk1]; exact hj.2
        unfold Int.ModEq
        have hz0 : ((P.rootJ m : ℤ) * (P.rootJ m : ℤ) + 1) % (P.modulus m : ℤ) = 0 := by
          have : (((P.rootJ m * P.rootJ m + 1) % P.modulus m : ℕ) : ℤ) = 0 := by exact_mod_cast hmod_eq
          push_cast at this; exact this
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, sq,
            show (P.rootJ m : ℤ) * P.rootJ m - -1 = (P.rootJ m : ℤ) * P.rootJ m + 1 by ring]
        exact hz0
      have hch : ∀ c < 2,
          let sgn : ℤ := if c = 0 then 1 else -1
          res m c < P.modulus m ∧
          (res m c : ℤ) ≡ N0 + sgn * (P.rootJ m : ℤ) * N1 [ZMOD (P.modulus m : ℤ)] := by
        intro c hc
        have hxy : ∀ k < padK, |(xa m k).getD c 0| ≤ 128 ∧ |(xb m k).getD c 0| ≤ 128 := by
          intro k hk
          have hA := hslotA k hk; simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hA
          have hB := hslotB k hk; simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hB
          obtain ⟨hbA, r0A, r1A, hrA, _, _⟩ := hA
          obtain ⟨hbB, r0B, r1B, hrB, _, _⟩ := hB
          rw [hrA, hrB]
          interval_cases c <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
          · exact ⟨hle128 (hbA r0A (by simp [hrA])), hle128 (hbB r0B (by simp [hrB]))⟩
          · exact ⟨hle128 (hbA r1A (by simp [hrA])), hle128 (hbB r1B (by simp [hrB]))⟩
        obtain ⟨hlt, hmod⟩ := residueSum_modularLaunches_spec _ _ hp2 hp256 hxy
        refine ⟨hlt, hmod.trans ?_⟩
        set sgn : ℤ := if c = 0 then 1 else -1
        have hcongr : (∑ k ∈ Finset.range padK, (xa m k).getD c 0 * (xb m k).getD c 0) ≡
            ∑ k ∈ Finset.range padK,
              ((if k < K then (Na k).1 else 0) + sgn * (P.rootJ m : ℤ) * (if k < K then (Na k).2 else 0)) *
              ((if k < K then (Nb k).1 else 0) + sgn * (P.rootJ m : ℤ) * (if k < K then (Nb k).2 else 0))
                [ZMOD (P.modulus m : ℤ)] :=
          modEq_finset_sum _ _ _ fun k hk => by
            have hA := hslotA k (Finset.mem_range.mp hk); simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hA
            have hB := hslotB k (Finset.mem_range.mp hk); simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hB
            obtain ⟨_, r0A, r1A, hrA, hm0A, hm1A⟩ := hA
            obtain ⟨_, r0B, r1B, hrB, hm0B, hm1B⟩ := hB
            rw [hrA, hrB]
            rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
            · simp only [List.getD_cons_zero]
              have := hm0A.mul hm0B
              by_cases hkK : k < K <;> simpa [hkK, sgn] using this
            · simp only [List.getD_cons_succ, List.getD_cons_zero]
              have := hm1A.mul hm1B
              by_cases hkK : k < K <;> simpa [hkK, sgn, sub_eq_add_neg] using this
        refine hcongr.trans ?_
        rw [hpad_sum _ (fun k hk => by simp [not_lt.mpr hk])]
        have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
        simp only [N0, N1, Rnd2aA.dotIntPart, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine modEq_finset_sum _ _ _ fun k hk => ?_
        have hltK : k < K := Finset.mem_range.mp hk
        simp only [hltK, ↓reduceIte]
        have hexp : ((Na k).1 + sgn * (P.rootJ m : ℤ) * (Na k).2) *
              ((Nb k).1 + sgn * (P.rootJ m : ℤ) * (Nb k).2) =
            (Na k).1 * (Nb k).1 + sgn ^ 2 * (P.rootJ m : ℤ) ^ 2 * ((Na k).2 * (Nb k).2) +
            sgn * (P.rootJ m : ℤ) * ((Na k).1 * (Nb k).2 + (Na k).2 * (Nb k).1) := by ring
        rw [hexp, hsgn_sq, one_mul]
        refine (((Int.ModEq.refl _).add (hj2.mul_right _)).add (Int.ModEq.refl _)).trans ?_
        rw [show (Na k).1 * (Nb k).1 + (-1) * ((Na k).2 * (Nb k).2) +
            sgn * (P.rootJ m : ℤ) * ((Na k).1 * (Nb k).2 + (Na k).2 * (Nb k).1) =
            ((Na k).1 * (Nb k).1 - (Na k).2 * (Nb k).2) +
            sgn * (P.rootJ m : ℤ) * ((Na k).1 * (Nb k).2 + (Na k).2 * (Nb k).1) by ring]
      have h0 := hch 0 (by norm_num)
      have h1 := hch 1 (by norm_num)
      simp only [one_ne_zero, ↓reduceIte, one_mul, neg_mul] at h0 h1
      exact ⟨h0.1, h1.1, h0.2, by simpa [sub_eq_add_neg] using h1.2⟩
    · simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte]
      have hch : ∀ c < 3,
          res m c < P.modulus m ∧
          (res m c : ℤ) ≡
            (∑ k ∈ Finset.range K,
              (if c = 0 then (Na k).1 * (Nb k).1
               else if c = 1 then (Na k).2 * (Nb k).2
               else ((Na k).1 + (Na k).2) * ((Nb k).1 + (Nb k).2))) [ZMOD (P.modulus m : ℤ)] := by
        intro c hc
        have hxy : ∀ k < padK, |(xa m k).getD c 0| ≤ 128 ∧ |(xb m k).getD c 0| ≤ 128 := by
          intro k hk
          have hA := hslotA k hk; simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hA
          have hB := hslotB k hk; simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hB
          obtain ⟨hbA, r0A, r1A, r2A, hrA, _, _, _⟩ := hA
          obtain ⟨hbB, r0B, r1B, r2B, hrB, _, _, _⟩ := hB
          rw [hrA, hrB]
          interval_cases c <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
          · exact ⟨hle128 (hbA r0A (by simp [hrA])), hle128 (hbB r0B (by simp [hrB]))⟩
          · exact ⟨hle128 (hbA r1A (by simp [hrA])), hle128 (hbB r1B (by simp [hrB]))⟩
          · exact ⟨hle128 (hbA r2A (by simp [hrA])), hle128 (hbB r2B (by simp [hrB]))⟩
        obtain ⟨hlt, hmod⟩ := residueSum_modularLaunches_spec _ _ hp2 hp256 hxy
        refine ⟨hlt, hmod.trans ?_⟩
        have hcongr : (∑ k ∈ Finset.range padK, (xa m k).getD c 0 * (xb m k).getD c 0) ≡
            ∑ k ∈ Finset.range padK,
              (if c = 0 then (if k < K then (Na k).1 else 0) * (if k < K then (Nb k).1 else 0)
               else if c = 1 then (if k < K then (Na k).2 else 0) * (if k < K then (Nb k).2 else 0)
               else ((if k < K then (Na k).1 else 0) + (if k < K then (Na k).2 else 0)) *
                    ((if k < K then (Nb k).1 else 0) + (if k < K then (Nb k).2 else 0)))
              [ZMOD (P.modulus m : ℤ)] :=
          modEq_finset_sum _ _ _ fun k hk => by
            have hA := hslotA k (Finset.mem_range.mp hk); simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hA
            have hB := hslotB k (Finset.mem_range.mp hk); simp only [hcxT, hk1, Bool.true_eq_false, ↓reduceIte] at hB
            obtain ⟨_, r0A, r1A, r2A, hrA, hm0A, hm1A, hm2A⟩ := hA
            obtain ⟨_, r0B, r1B, r2B, hrB, hm0B, hm1B, hm2B⟩ := hB
            rw [hrA, hrB]
            interval_cases c <;> simp only [List.getD_cons_zero, List.getD_cons_succ, one_ne_zero,
              show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
            · exact hm0A.mul hm0B
            · exact hm1A.mul hm1B
            · exact hm2A.mul hm2B
        refine hcongr.trans ?_
        rw [hpad_sum _ (fun k hk => by simp [not_lt.mpr hk])]
        refine Finset.sum_congr rfl (fun k hk => ?_) |> fun h => h ▸ Int.ModEq.refl _
        have hltK : k < K := Finset.mem_range.mp hk
        simp [hltK]
      have h0 := hch 0 (by norm_num)
      have h1 := hch 1 (by norm_num)
      have h2 := hch 2 (by norm_num)
      exact ⟨h0.1, h1.1, h2.1, by simpa using h0.2, by simpa using h1.2, by simpa using h2.2⟩

private lemma rnd110_N_le_pow (K ba bb Pbits : ℕ) (hba_bb : ba + bb ≤ Pbits)
    (Na Nb : ℕ → ℤ × ℤ) (intNormA intNormB : ℝ)
    (hAnorm_nn : 0 ≤ intNormA) (hBnorm_nn : 0 ≤ intNormB)
    (hAnorm_le : intNormA ≤ (2 : ℝ) ^ ba) (hBnorm_le : intNormB ≤ (2 : ℝ) ^ bb)
    (hAsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) ≤ intNormA ^ 2)
    (hBsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) ≤ intNormB ^ 2) :
    let N0 := Rnd2aA.dotIntPart K Na Nb false
    let N1 := Rnd2aA.dotIntPart K Na Nb true
    |N0| ≤ (2 : ℤ) ^ Pbits ∧ |N1| ≤ (2 : ℤ) ^ Pbits := by
  intro N0 N1
  have hnormA_int : Real.sqrt (∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2)) ≤ intNormA :=
    (Real.sqrt_le_sqrt hAsq).trans_eq (Real.sqrt_sq hAnorm_nn)
  have hnormB_int : Real.sqrt (∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2)) ≤ intNormB :=
    (Real.sqrt_le_sqrt hBsq).trans_eq (Real.sqrt_sq hBnorm_nn)
  have hprod_le : intNormA * intNormB ≤ (2 : ℝ) ^ Pbits :=
    calc intNormA * intNormB ≤ (2 : ℝ) ^ ba * (2 : ℝ) ^ bb :=
          mul_le_mul hAnorm_le hBnorm_le hBnorm_nn (by positivity)
      _ = (2 : ℝ) ^ (ba + bb) := (pow_add (2 : ℝ) ba bb).symm
      _ ≤ (2 : ℝ) ^ Pbits := pow_le_pow_right₀ (by norm_num) hba_bb
  have hcomplex_norm : ‖(⟨(N0 : ℝ), (N1 : ℝ)⟩ : ℂ)‖ ≤ (2 : ℝ) ^ Pbits := by
    have hsum_eq : (⟨(N0 : ℝ), (N1 : ℝ)⟩ : ℂ) =
        ∑ k ∈ Finset.range K, (⟨((Na k).1 : ℝ), ((Na k).2 : ℝ)⟩ : ℂ) *
          (⟨((Nb k).1 : ℝ), ((Nb k).2 : ℝ)⟩ : ℂ) := by
      apply Complex.ext <;> simp [N0, N1, Rnd2aA.dotIntPart, Complex.re_sum, Complex.im_sum]
    rw [hsum_eq]
    calc ‖∑ k ∈ Finset.range K, _‖
        ≤ Real.sqrt (∑ k ∈ Finset.range K, ‖(⟨((Na k).1 : ℝ), ((Na k).2 : ℝ)⟩ : ℂ)‖ ^ 2 * (1 : ℝ) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range K, ‖(⟨((Nb k).1 : ℝ), ((Nb k).2 : ℝ)⟩ : ℂ)‖ ^ 2 * (1 : ℝ)⁻¹ ^ 2) :=
          complex_dot_cs _ _ _ (fun _ => 1) (fun _ _ => by norm_num)
      _ = Real.sqrt (∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2)) *
          Real.sqrt (∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2)) := by
          congr 2 <;> refine Finset.sum_congr rfl fun k _ => by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      _ ≤ intNormA * intNormB := mul_le_mul hnormA_int hnormB_int (Real.sqrt_nonneg _) hAnorm_nn
      _ ≤ (2 : ℝ) ^ Pbits := hprod_le
  refine ⟨?_, ?_⟩
  · have h1 : ((|N0| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ Pbits : ℤ) : ℝ) := by
      push_cast; exact (Complex.abs_re_le_norm _).trans hcomplex_norm
    exact_mod_cast h1
  · have h1 : ((|N1| : ℤ) : ℝ) ≤ (((2 : ℤ) ^ Pbits : ℤ) : ℝ) := by
      push_cast; exact (Complex.abs_im_le_norm _).trans hcomplex_norm
    exact_mod_cast h1

private lemma rnd110_bound_ok (M : ArithModel) (aN bN : Float64Val) (ba bb Pbits : ℕ)
    (hba_bb : ba + bb ≤ Pbits) (hPbits_lo : 48 ≤ Pbits) (hPbits_hi : Pbits ≤ 375)
    (haF : aN.IsFin) (hbF : bN.IsFin)
    (ha_nn : 0 ≤ aN.val) (hb_nn : 0 ≤ bN.val)
    (ha_le : aN.val ≤ (2 : ℝ) ^ ba) (hb_le : bN.val ≤ (2 : ℝ) ^ bb) :
    let bnd := M.mul_ru (M.mul_ru aN bN) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ)))
    bnd.IsFin ∧ bnd.val ≤ (2 : ℝ) ^ Pbits * (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
  have h2P_fin : IsFloat64 ((2 : ℝ) ^ Pbits) := by
    rw [← zpow_natCast]
    exact RoundingBallsAux.isFloat64_zpow (Pbits : ℤ) (by omega) (by omega)
  have h140_fin : IsFloat64 (1 + (2 : ℝ) ^ (-40 : ℤ)) := by
    have heq : 1 + (2 : ℝ) ^ (-40 : ℤ) = (((2 : ℤ) ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
      push_cast; norm_num
    rw [heq]; exact isFloat64_dyadic ((2 : ℤ) ^ 40 + 1) (-40) (by norm_num) (by norm_num) (by norm_num)
  have htop_fin : IsFloat64 ((2 : ℝ) ^ Pbits * (1 + (2 : ℝ) ^ (-40 : ℤ))) := by
    have heq : (2 : ℝ) ^ Pbits * (1 + (2 : ℝ) ^ (-40 : ℤ)) =
        (((2 : ℤ) ^ 40 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ ((Pbits : ℤ) - 40) := by
      push_cast
      rw [show (2 : ℝ) ^ Pbits = (2 : ℝ) ^ (40 : ℤ) * (2 : ℝ) ^ ((Pbits : ℤ) - 40) by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast]; congr 1; omega]
      rw [show (2 : ℝ) ^ (40 : ℤ) * (2 : ℝ) ^ ((Pbits : ℤ) - 40) * (1 + (2 : ℝ) ^ (-40 : ℤ)) =
          ((2 : ℝ) ^ (40 : ℤ) + (2 : ℝ) ^ (40 : ℤ) * (2 : ℝ) ^ (-40 : ℤ)) * (2 : ℝ) ^ ((Pbits : ℤ) - 40) by ring,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [heq]; exact isFloat64_dyadic ((2 : ℤ) ^ 40 + 1) ((Pbits : ℤ) - 40) (by norm_num) (by omega) (by omega)
  cases aN with
  | posInf => exact absurd haF (by simp [Float64Val.IsFin])
  | negInf => exact absurd haF (by simp [Float64Val.IsFin])
  | nan => exact absurd haF (by simp [Float64Val.IsFin])
  | finite aI haIF =>
  cases bN with
  | posInf => exact absurd hbF (by simp [Float64Val.IsFin])
  | negInf => exact absurd hbF (by simp [Float64Val.IsFin])
  | nan => exact absurd hbF (by simp [Float64Val.IsFin])
  | finite bI hbIF =>
    dsimp [Float64Val.val] at ha_nn hb_nn ha_le hb_le
    have hprod_le : aI * bI ≤ (2 : ℝ) ^ Pbits :=
      calc aI * bI ≤ (2 : ℝ) ^ ba * (2 : ℝ) ^ bb := mul_le_mul ha_le hb_le hb_nn (by positivity)
        _ = (2 : ℝ) ^ (ba + bb) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ Pbits := pow_le_pow_right₀ (by norm_num) hba_bb
    obtain ⟨h1F, h1le⟩ := mul_ru_le_of_isFloat64 M haIF hbIF h2P_fin ha_nn hb_nn hprod_le
    cases hm1 : M.mul_ru (.finite aI haIF) (.finite bI hbIF) with
    | posInf => simp [Float64Val.IsFin, hm1] at h1F
    | negInf => simp [Float64Val.IsFin, hm1] at h1F
    | nan => simp [Float64Val.IsFin, hm1] at h1F
    | finite mV hmVF =>
      rw [hm1] at h1le; dsimp [Float64Val.val] at h1le
      dsimp only
      rw [f64, dif_pos h140_fin]
      have hmV_nn : 0 ≤ mV := by
        rw [M.mul_ru_eq] at hm1
        dsimp only [ieeeMul, roundRUVal] at hm1
        split_ifs at hm1 with h1 h2
        · cases hm1; exact le_trans (mul_nonneg ha_nn hb_nn) (M.ru_ge _)
        · exfalso; have := M.ru_least (aI * bI) omegaMax RoundingBallsAux.isFloat64_omegaMax.1 (le_of_not_gt h2)
          rw [abs_of_nonneg (le_trans (mul_nonneg ha_nn hb_nn) (M.ru_ge _))] at h1; exact h1 this
      exact mul_ru_le_of_isFloat64 M hmVF h140_fin htop_fin hmV_nn (by positivity)
        (mul_le_mul_of_nonneg_right h1le (by positivity))

private lemma rnd110_real_bound
    (out0Hi out0Lo c01 c02 Z0 alphaVal nA rA nB rB r1 c1 r2 c2 : ℝ)
    (exactSum approxSum : ℂ)
    (hconst_u : (6 / 5 : ℝ) * u ^ 2 ≤ (2 : ℝ) ^ (-105 : ℤ))
    (hconst_c : (2 : ℝ) ^ (-151 : ℤ) * 2 ≤ (2 : ℝ) ^ (-149 : ℤ))
    (hconst_z : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) ≤ (2 : ℝ) ^ (-145 : ℤ))
    (hA_nn : 0 ≤ nA + rA) (hB_nn : 0 ≤ nB + rB)
    (hZ0_abs : |Z0| ≤ |alphaVal| * ((nA + rA) * (nB + rB)))
    (hZ0_eq : (alphaVal : ℂ) * approxSum = (Z0 : ℂ))
    (haim : exactSum.im = 0)
    (h0_bd : |(out0Hi + out0Lo) - (c01 + c02 + Z0)| ≤
      (6 / 5 : ℝ) * u ^ 2 * |out0Hi| + (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0| + |c01| + |c02|))
    (hdot_err : ‖exactSum - approxSum‖ ≤ rA * nB + (nA + rA) * rB)
    (hc2_le : |c02| ≤ |c01|)
    (hEB_le : |alphaVal| * (rA * nB + (2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB) + (nA + rA) * rB) ≤
      r1 * c1 + r2 * c2) :
    ‖((out0Hi + out0Lo : ℝ) : ℂ) - (((c01 + c02 : ℝ) : ℂ) + (alphaVal : ℂ) * exactSum)‖ ≤
      r1 * c1 + r2 * c2 + (2 : ℝ) ^ (-105 : ℤ) * ‖(out0Hi : ℂ)‖ + (2 : ℝ) ^ (-149 : ℤ) * ‖(c01 : ℂ)‖ := by
  have hZ0_re : Z0 = alphaVal * approxSum.re := by
    have := congr_arg Complex.re hZ0_eq; simpa using this.symm
  have hsub_eq : ((out0Hi + out0Lo : ℝ) : ℂ) - (((c01 + c02 : ℝ) : ℂ) + (alphaVal : ℂ) * exactSum) =
      (((out0Hi + out0Lo) - (c01 + c02 + Z0) - alphaVal * (exactSum - approxSum).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hZ0_re]; ring
    · simp [haim]
  rw [hsub_eq, Complex.norm_real, Real.norm_eq_abs]
  have herr0 : |(exactSum - approxSum).re| ≤ rA * nB + (nA + rA) * rB :=
    (Complex.abs_re_le_norm _).trans hdot_err
  calc |(out0Hi + out0Lo) - (c01 + c02 + Z0) - alphaVal * (exactSum - approxSum).re|
      ≤ |(out0Hi + out0Lo) - (c01 + c02 + Z0)| + |alphaVal| * |(exactSum - approxSum).re| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ (6 / 5 : ℝ) * u ^ 2 * |out0Hi| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0| + |c01| + |c02|) +
          |alphaVal| * (rA * nB + (nA + rA) * rB) := by gcongr
    _ ≤ (2 : ℝ) ^ (-105 : ℤ) * |out0Hi| + (2 : ℝ) ^ (-149 : ℤ) * |c01| +
          |alphaVal| * (rA * nB + (2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB) + (nA + rA) * rB) := by
        have ht_u := mul_le_mul_of_nonneg_right hconst_u (abs_nonneg out0Hi)
        have ht_c := mul_le_mul_of_nonneg_right hconst_c (abs_nonneg c01)
        have ht_z : (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0|) ≤
            |alphaVal| * ((2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB)) :=
          calc (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0|)
              = ((2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ)) * |Z0| := by ring
            _ ≤ ((2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ)) * (|alphaVal| * ((nA + rA) * (nB + rB))) :=
                mul_le_mul_of_nonneg_left hZ0_abs (by positivity)
            _ ≤ (2 : ℝ) ^ (-145 : ℤ) * (|alphaVal| * ((nA + rA) * (nB + rB))) :=
                mul_le_mul_of_nonneg_right hconst_z (mul_nonneg (abs_nonneg _) (mul_nonneg hA_nn hB_nn))
            _ = |alphaVal| * ((2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB)) := by ring
        have ht_c2 := mul_le_mul_of_nonneg_left hc2_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-151 : ℤ))
        have hc_comb : (2 : ℝ) ^ (-151 : ℤ) * |c01| + (2 : ℝ) ^ (-151 : ℤ) * |c02| ≤
            (2 : ℝ) ^ (-149 : ℤ) * |c01| :=
          calc (2 : ℝ) ^ (-151 : ℤ) * |c01| + (2 : ℝ) ^ (-151 : ℤ) * |c02|
              ≤ (2 : ℝ) ^ (-151 : ℤ) * |c01| + (2 : ℝ) ^ (-151 : ℤ) * |c01| := add_le_add le_rfl ht_c2
            _ = (2 : ℝ) ^ (-151 : ℤ) * 2 * |c01| := by ring
            _ ≤ (2 : ℝ) ^ (-149 : ℤ) * |c01| := ht_c
        calc (6 / 5 : ℝ) * u ^ 2 * |out0Hi| +
              (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0| + |c01| + |c02|) +
              |alphaVal| * (rA * nB + (nA + rA) * rB)
            = (6 / 5 : ℝ) * u ^ 2 * |out0Hi| +
              ((2 : ℝ) ^ (-151 : ℤ) * |c01| + (2 : ℝ) ^ (-151 : ℤ) * |c02|) +
              (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0|) +
              |alphaVal| * (rA * nB + (nA + rA) * rB) := by ring
          _ ≤ (2 : ℝ) ^ (-105 : ℤ) * |out0Hi| + (2 : ℝ) ^ (-149 : ℤ) * |c01| +
              |alphaVal| * ((2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB)) +
              |alphaVal| * (rA * nB + (nA + rA) * rB) :=
              add_le_add (add_le_add (add_le_add ht_u hc_comb) ht_z) le_rfl
          _ = (2 : ℝ) ^ (-105 : ℤ) * |out0Hi| + (2 : ℝ) ^ (-149 : ℤ) * |c01| +
              |alphaVal| * (rA * nB + (2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB) + (nA + rA) * rB) := by ring
    _ ≤ _ := by simp only [Complex.norm_real, Real.norm_eq_abs]; linarith

private lemma rnd110_cplx_bound
    (out0Hi out0Lo out1Hi out1Lo c01 c02 c11 c12 Z0 Z1 alphaVal nA rA nB rB r1 c1 r2 c2 : ℝ)
    (exactSum approxSum : ℂ)
    (hconst_u : (6 / 5 : ℝ) * u ^ 2 ≤ (2 : ℝ) ^ (-105 : ℤ))
    (hconst_c : (2 : ℝ) ^ (-151 : ℤ) * 2 ≤ (2 : ℝ) ^ (-149 : ℤ))
    (hconst_z : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) ≤ (2 : ℝ) ^ (-145 : ℤ))
    (hA_nn : 0 ≤ nA + rA) (hB_nn : 0 ≤ nB + rB)
    (hZ_eq : (alphaVal : ℂ) * approxSum = (⟨Z0, Z1⟩ : ℂ))
    (hZ_norm : ‖(⟨Z0, Z1⟩ : ℂ)‖ ≤ |alphaVal| * ((nA + rA) * (nB + rB)))
    (he0 : |(out0Hi + out0Lo) - (c01 + c02 + Z0)| ≤
      (6 / 5 : ℝ) * u ^ 2 * |out0Hi| + (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0| + |c01| + |c02|))
    (he1 : |(out1Hi + out1Lo) - (c11 + c12 + Z1)| ≤
      (6 / 5 : ℝ) * u ^ 2 * |out1Hi| + (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z1| + |c11| + |c12|))
    (hdot_err : ‖exactSum - approxSum‖ ≤ rA * nB + (nA + rA) * rB)
    (hc0_le : |c02| ≤ |c01|) (hc1_le : |c12| ≤ |c11|)
    (hEB_le : |alphaVal| * (rA * nB + (2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB) + (nA + rA) * rB) ≤
      r1 * c1 + r2 * c2) :
    ‖(⟨out0Hi + out0Lo, out1Hi + out1Lo⟩ : ℂ) -
        ((⟨c01 + c02, c11 + c12⟩ : ℂ) + (alphaVal : ℂ) * exactSum)‖ ≤
      r1 * c1 + r2 * c2 + (2 : ℝ) ^ (-105 : ℤ) * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
        (2 : ℝ) ^ (-149 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ := by
  set e0 : ℝ := (out0Hi + out0Lo) - (c01 + c02 + Z0)
  set e1 : ℝ := (out1Hi + out1Lo) - (c11 + c12 + Z1)
  have hmink4 : ∀ (x0 x1 y0 y1 z0 z1 w0 w1 : ℝ),
      ‖(⟨x0 + y0 + z0 + w0, x1 + y1 + z1 + w1⟩ : ℂ)‖ ≤
      ‖(⟨x0, x1⟩ : ℂ)‖ + ‖(⟨y0, y1⟩ : ℂ)‖ + ‖(⟨z0, z1⟩ : ℂ)‖ + ‖(⟨w0, w1⟩ : ℂ)‖ := by
    intro x0 x1 y0 y1 z0 z1 w0 w1
    calc ‖(⟨x0 + y0 + z0 + w0, x1 + y1 + z1 + w1⟩ : ℂ)‖
        = ‖(⟨x0, x1⟩ : ℂ) + (⟨y0, y1⟩ : ℂ) + (⟨z0, z1⟩ : ℂ) + (⟨w0, w1⟩ : ℂ)‖ := by rfl
      _ ≤ ‖(⟨x0, x1⟩ : ℂ) + (⟨y0, y1⟩ : ℂ) + (⟨z0, z1⟩ : ℂ)‖ + ‖(⟨w0, w1⟩ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(⟨x0, x1⟩ : ℂ) + (⟨y0, y1⟩ : ℂ)‖ + ‖(⟨z0, z1⟩ : ℂ)‖ + ‖(⟨w0, w1⟩ : ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hcnorm : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := fun a b => by
    rw [← Real.sqrt_sq (norm_nonneg (⟨a, b⟩ : ℂ)), Complex.sq_norm, Complex.normSq_apply]
    congr 1; ring
  have he_norm : ‖(⟨e0, e1⟩ : ℂ)‖ ≤
      (6 / 5 : ℝ) * u ^ 2 * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
      (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * ‖(⟨Z0, Z1⟩ : ℂ)‖ +
        ‖(⟨c01, c11⟩ : ℂ)‖ + ‖(⟨c02, c12⟩ : ℂ)‖) := by
    have hle1 : ‖(⟨e0, e1⟩ : ℂ)‖ ≤ ‖(⟨|e0|, |e1|⟩ : ℂ)‖ := by
      rw [hcnorm, hcnorm, sq_abs, sq_abs]
    have hmono : ‖(⟨|e0|, |e1|⟩ : ℂ)‖ ≤
        ‖(⟨(6 / 5 : ℝ) * u ^ 2 * |out0Hi| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z0| +
            (2 : ℝ) ^ (-151 : ℤ) * |c01| + (2 : ℝ) ^ (-151 : ℤ) * |c02|,
           (6 / 5 : ℝ) * u ^ 2 * |out1Hi| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z1| +
            (2 : ℝ) ^ (-151 : ℤ) * |c11| + (2 : ℝ) ^ (-151 : ℤ) * |c12|⟩ : ℂ)‖ := by
      have h0 : |e0| ≤ (6 / 5 : ℝ) * u ^ 2 * |out0Hi| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z0| +
          (2 : ℝ) ^ (-151 : ℤ) * |c01| + (2 : ℝ) ^ (-151 : ℤ) * |c02| := by linarith [he0]
      have h1 : |e1| ≤ (6 / 5 : ℝ) * u ^ 2 * |out1Hi| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z1| +
          (2 : ℝ) ^ (-151 : ℤ) * |c11| + (2 : ℝ) ^ (-151 : ℤ) * |c12| := by linarith [he1]
      have hsq : |e0| ^ 2 + |e1| ^ 2 ≤
          ((6 / 5 : ℝ) * u ^ 2 * |out0Hi| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z0| +
            (2 : ℝ) ^ (-151 : ℤ) * |c01| + (2 : ℝ) ^ (-151 : ℤ) * |c02|) ^ 2 +
          ((6 / 5 : ℝ) * u ^ 2 * |out1Hi| + (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z1| +
            (2 : ℝ) ^ (-151 : ℤ) * |c11| + (2 : ℝ) ^ (-151 : ℤ) * |c12|) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (abs_nonneg _) h0 2) (pow_le_pow_left₀ (abs_nonneg _) h1 2)
      rw [hcnorm, hcnorm]; exact Real.sqrt_le_sqrt hsq
    have hsmul_abs : ∀ (c r0 r1 : ℝ), 0 ≤ c →
        ‖(⟨c * |r0|, c * |r1|⟩ : ℂ)‖ = c * ‖(⟨r0, r1⟩ : ℂ)‖ := by
      intro c r0 r1 hc
      rw [show (⟨c * |r0|, c * |r1|⟩ : ℂ) = (c : ℝ) • (⟨|r0|, |r1|⟩ : ℂ) by
            apply Complex.ext <;> simp [Complex.real_smul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      congr 1; rw [hcnorm, hcnorm, sq_abs, sq_abs]
    calc ‖(⟨e0, e1⟩ : ℂ)‖ ≤ _ := hle1.trans hmono
      _ ≤ ‖(⟨(6 / 5 : ℝ) * u ^ 2 * |out0Hi|, (6 / 5 : ℝ) * u ^ 2 * |out1Hi|⟩ : ℂ)‖ +
          ‖(⟨(2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z0|, (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) * |Z1|⟩ : ℂ)‖ +
          ‖(⟨(2 : ℝ) ^ (-151 : ℤ) * |c01|, (2 : ℝ) ^ (-151 : ℤ) * |c11|⟩ : ℂ)‖ +
          ‖(⟨(2 : ℝ) ^ (-151 : ℤ) * |c02|, (2 : ℝ) ^ (-151 : ℤ) * |c12|⟩ : ℂ)‖ := hmink4 _ _ _ _ _ _ _ _
      _ = _ := by
        rw [hsmul_abs _ _ _ (by positivity), hsmul_abs _ _ _ (by positivity),
            hsmul_abs _ _ _ (by positivity), hsmul_abs _ _ _ (by positivity)]
        ring
  have hc2_norm : ‖(⟨c02, c12⟩ : ℂ)‖ ≤ ‖(⟨c01, c11⟩ : ℂ)‖ := by
    rw [hcnorm, hcnorm]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc0_le 2
    · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc1_le 2
  have hsub_eq : (⟨out0Hi + out0Lo, out1Hi + out1Lo⟩ : ℂ) -
        ((⟨c01 + c02, c11 + c12⟩ : ℂ) + (alphaVal : ℂ) * exactSum) =
      (⟨e0, e1⟩ : ℂ) - (alphaVal : ℂ) * (exactSum - approxSum) := by
    rw [mul_sub, hZ_eq]; apply Complex.ext <;> simp [e0, e1] <;> ring
  rw [hsub_eq]
  calc ‖(⟨e0, e1⟩ : ℂ) - (alphaVal : ℂ) * (exactSum - approxSum)‖
      ≤ ‖(⟨e0, e1⟩ : ℂ)‖ + |alphaVal| * ‖exactSum - approxSum‖ := by
        have := norm_sub_le (⟨e0, e1⟩ : ℂ) ((alphaVal : ℂ) * (exactSum - approxSum))
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using this
    _ ≤ (6 / 5 : ℝ) * u ^ 2 * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
        (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * ‖(⟨Z0, Z1⟩ : ℂ)‖ +
          ‖(⟨c01, c11⟩ : ℂ)‖ + ‖(⟨c02, c12⟩ : ℂ)‖) +
        |alphaVal| * (rA * nB + (nA + rA) * rB) :=
      add_le_add he_norm (mul_le_mul_of_nonneg_left hdot_err (abs_nonneg _))
    _ ≤ (2 : ℝ) ^ (-105 : ℤ) * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
        (2 : ℝ) ^ (-149 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ +
        |alphaVal| * (rA * nB + (2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB) + (nA + rA) * rB) := by
      have ht_u := mul_le_mul_of_nonneg_right hconst_u (norm_nonneg (⟨out0Hi, out1Hi⟩ : ℂ))
      have ht_c := mul_le_mul_of_nonneg_right hconst_c (norm_nonneg (⟨c01, c11⟩ : ℂ))
      have ht_z : (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * ‖(⟨Z0, Z1⟩ : ℂ)‖) ≤
          |alphaVal| * ((2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB)) :=
        calc (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * ‖(⟨Z0, Z1⟩ : ℂ)‖)
            = ((2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ)) * ‖(⟨Z0, Z1⟩ : ℂ)‖ := by ring
          _ ≤ ((2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ)) * (|alphaVal| * ((nA + rA) * (nB + rB))) :=
              mul_le_mul_of_nonneg_left hZ_norm (by positivity)
          _ ≤ (2 : ℝ) ^ (-145 : ℤ) * (|alphaVal| * ((nA + rA) * (nB + rB))) :=
              mul_le_mul_of_nonneg_right hconst_z (mul_nonneg (abs_nonneg _) (mul_nonneg hA_nn hB_nn))
          _ = |alphaVal| * ((2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB)) := by ring
      have ht_c2 := mul_le_mul_of_nonneg_left hc2_norm (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-151 : ℤ))
      have hc_comb : (2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ +
            (2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c02, c12⟩ : ℂ)‖ ≤
          (2 : ℝ) ^ (-149 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ :=
        calc (2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ + (2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c02, c12⟩ : ℂ)‖
            ≤ (2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ + (2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ :=
              add_le_add le_rfl ht_c2
          _ = (2 : ℝ) ^ (-151 : ℤ) * 2 * ‖(⟨c01, c11⟩ : ℂ)‖ := by ring
          _ ≤ (2 : ℝ) ^ (-149 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ := ht_c
      calc (6 / 5 : ℝ) * u ^ 2 * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * ‖(⟨Z0, Z1⟩ : ℂ)‖ +
              ‖(⟨c01, c11⟩ : ℂ)‖ + ‖(⟨c02, c12⟩ : ℂ)‖) +
            |alphaVal| * (rA * nB + (nA + rA) * rB)
          = (6 / 5 : ℝ) * u ^ 2 * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
            ((2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ + (2 : ℝ) ^ (-151 : ℤ) * ‖(⟨c02, c12⟩ : ℂ)‖) +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * ‖(⟨Z0, Z1⟩ : ℂ)‖) +
            |alphaVal| * (rA * nB + (nA + rA) * rB) := by ring
        _ ≤ (2 : ℝ) ^ (-105 : ℤ) * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
            (2 : ℝ) ^ (-149 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ +
            |alphaVal| * ((2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB)) +
            |alphaVal| * (rA * nB + (nA + rA) * rB) :=
            add_le_add (add_le_add (add_le_add ht_u hc_comb) ht_z) le_rfl
        _ = (2 : ℝ) ^ (-105 : ℤ) * ‖(⟨out0Hi, out1Hi⟩ : ℂ)‖ +
            (2 : ℝ) ^ (-149 : ℤ) * ‖(⟨c01, c11⟩ : ℂ)‖ +
            |alphaVal| * (rA * nB + (2 : ℝ) ^ (-145 : ℤ) * (nA + rA) * (nB + rB) + (nA + rA) * rB) := by ring
    _ ≤ _ := by linarith

private lemma rnd110_mink_w (K : ℕ) (u v : ℕ → ℂ) (wt : ℕ → ℝ) (hwt : ∀ k, 0 ≤ wt k) :
    Real.sqrt (∑ k ∈ Finset.range K, ‖u k - v k‖ ^ 2 * wt k ^ 2) ≤
    Real.sqrt (∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2) +
    Real.sqrt (∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2) := by
  have hsq : ∑ k ∈ Finset.range K, ‖u k - v k‖ ^ 2 * wt k ^ 2 ≤
      (Real.sqrt (∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2) +
       Real.sqrt (∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2)) ^ 2 := by
    have h1 : ∑ k ∈ Finset.range K, ‖u k - v k‖ ^ 2 * wt k ^ 2 ≤
        ∑ k ∈ Finset.range K, (‖u k‖ * wt k + ‖v k‖ * wt k) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      have htri : ‖u k - v k‖ * wt k ≤ ‖u k‖ * wt k + ‖v k‖ * wt k := by
        have := norm_sub_le (u k) (v k); nlinarith [hwt k]
      have := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hwt k)) htri 2
      linarith
    have hcs := sqrt_pair_cs (Finset.range K) (fun k => ‖u k‖ * wt k) (fun k => ‖v k‖ * wt k)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, (‖u k‖ * wt k) * (‖v k‖ * wt k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hwt k)) (mul_nonneg (norm_nonneg _) (hwt k))
    rw [abs_of_nonneg hsum_nn] at hcs
    have hexp : ∑ k ∈ Finset.range K, (‖u k‖ * wt k + ‖v k‖ * wt k) ^ 2 =
        ∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2 +
        2 * ∑ k ∈ Finset.range K, (‖u k‖ * wt k) * (‖v k‖ * wt k) +
        ∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2 := by
      simp_rw [show ∀ k, (‖u k‖ * wt k + ‖v k‖ * wt k) ^ 2 =
          ‖u k‖ ^ 2 * wt k ^ 2 + 2 * ((‖u k‖ * wt k) * (‖v k‖ * wt k)) + ‖v k‖ ^ 2 * wt k ^ 2 from fun _ => by ring]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hsu : (Real.sqrt (∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2)) ^ 2 =
        ∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
    have hsv : (Real.sqrt (∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2)) ^ 2 =
        ∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
    have hcs' : ∑ k ∈ Finset.range K, (‖u k‖ * wt k) * (‖v k‖ * wt k) ≤
        Real.sqrt (∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2) := by
      have hsq_eq : ∀ (f : ℕ → ℂ), ∑ k ∈ Finset.range K, (‖f k‖ * wt k) ^ 2 =
          ∑ k ∈ Finset.range K, ‖f k‖ ^ 2 * wt k ^ 2 :=
        fun f => Finset.sum_congr rfl fun _ _ => mul_pow _ _ 2
      rwa [hsq_eq, hsq_eq] at hcs
    nlinarith
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at this

theorem rnd_110 : RND_110 := by
  intro M Lb P Ra Rb ba bb ga gb conjB cx alpha sg g C
    hOF hTests hKinds hPcx hRacx hRbcx hinner hsignA hsignB hExpEq hNRa hNRb
    hsg hg1 hg2 halpha
  dsimp only
  set A := toIntegers M Lb Ra ba ga false false
  set B := toIntegers M Lb Rb bb gb false conjB
  set xa := A.residues P
  set xb := B.residues P
  intro hReq
  set Na := Rnd2aA.intEntry cx A.n
  set Nb := Rnd2aA.intEntryConj cx conjB B.n
  intro hParts

  have hsA : Ra.innerSign = 1 ∨ Ra.innerSign = -1 := Or.inl hsignA
  have hsB : Rb.innerSign = 1 ∨ Rb.innerSign = -1 := Or.inr hsignB
  have h101A := rnd_101 M Lb Ra hOF hsA (fun p hp k hk => by
    have h := hNRa.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNRa.2.2.2.1
  have h101B := rnd_101 M Lb Rb hOF hsB (fun p hp k hk => by
    have h := hNRb.2.2.1; rw [hp] at h; exact (h k hk).trans (by norm_num)) hNRb.2.2.2.1
  have h102A := rnd_102 M Lb Ra ba ga false false hOF hsA hNRa
  have h102B := rnd_102 M Lb Rb bb gb false conjB hOF hsB hNRb
  have hK_eq : padded128 A.inner = padded128 B.inner := hReq.2.1
  have hba_bb : ba + bb ≤ P.bits := hReq.1
  have hPbits_lo : 48 ≤ P.bits := by have := hNRa.1; have := hNRb.1; omega
  have hPbits_hi : P.bits ≤ 375 := by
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
      exact hlist P.moduli hTests.2.1
    have hpow_le : 2 ^ (P.bits + 9) ≤ 2 ^ 384 := by
      calc 2 ^ (P.bits + 9) ≤ P.product := Nat.le_trans (Nat.le_add_right _ _) hTests.2.2.2.1
        _ ≤ 256 ^ P.nMod := hprod_le
        _ ≤ 256 ^ 48 := Nat.pow_le_pow_right (by norm_num) hTests.2.2.1
        _ = 2 ^ 384 := by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
    omega

  have hEB := errorBound_spec M Lb Ra Rb ba bb ga gb conjB alpha sg g
    hOF hsA hsB hNRa hNRb hsg hg1 hg2 halpha

  let K := Ra.inner
  let w (k : ℕ) : ℝ := (2 : ℝ) ^ (Ra.shift (k * nParts cx))
  have hw_pos : ∀ k, 0 < w k := fun k => zpow_pos (by norm_num) _
  have hshift_eq_A : ∀ k, Ra.shift (k * nParts cx) = Ra.shift (k * nParts cx + (nParts cx - 1)) := by
    intro k
    unfold Row.shift
    rw [hRacx]
    cases Ra.innerExp with
    | none => rfl
    | some p =>
      cases cx
      · simp [nParts]
      · simp only [nParts, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl,
          show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
  have hshift_neg_B : ∀ k, Rb.shift (k * nParts cx) = -Ra.shift (k * nParts cx) := by
    intro k
    unfold Row.shift
    rw [hRacx, hRbcx, hExpEq, hsignA, hsignB]
    cases Ra.innerExp <;> simp
  have hshift_eq_B : ∀ k, Rb.shift (k * nParts cx) = Rb.shift (k * nParts cx + (nParts cx - 1)) := by
    intro k
    unfold Row.shift
    rw [hRbcx]
    cases Rb.innerExp with
    | none => rfl
    | some p =>
      cases cx
      · simp [nParts]
      · simp only [nParts, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl,
          show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
  let aE (k : ℕ) : ℂ := Rnd2aA.exactEntry Ra false k
  let bE (k : ℕ) : ℂ := Rnd2aA.exactEntry Rb conjB k
  let atE (k : ℕ) : ℂ :=
    ((2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) : ℝ) •
      (⟨((Na k).1 : ℝ), ((Na k).2 : ℝ)⟩ : ℂ)
  let btE (k : ℕ) : ℂ :=
    ((2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) : ℝ) •
      (⟨((Nb k).1 : ℝ), ((Nb k).2 : ℝ)⟩ : ℂ)

  have haE_sq : ∑ k ∈ Finset.range K, ‖aE k‖ ^ 2 * w k ^ 2 ≤ A.norm.val ^ 2 := by
    have h1 := h101A.2.2.2
    have hstep : ∀ k < K, ‖aE k‖ ^ 2 * w k ^ 2 ≤
        ∑ c ∈ Finset.range (nParts cx),
          (|(Ra.hi (k * nParts cx + c)).val| +
            (match Ra.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
          (4 : ℝ) ^ (Ra.shift (k * nParts cx + c)) := by
      intro k _
      have hw2 : ∀ c < nParts cx, w k ^ 2 = (4 : ℝ) ^ (Ra.shift (k * nParts cx + c)) := by
        intro c hc
        have hsh : Ra.shift (k * nParts cx + c) = Ra.shift (k * nParts cx) := by
          unfold Row.shift; rw [hRacx]
          cases Ra.innerExp with
          | none => rfl
          | some p =>
            cases cx
            · simp [nParts] at hc; subst hc; simp [nParts]
            · simp only [nParts, ↓reduceIte] at hc ⊢
              rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
                simp only [add_zero, show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
        rw [hsh]; dsimp only [w]
        rw [← zpow_natCast, ← zpow_mul, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        congr 1; ring
      have hterm_le : ∀ a, (Ra.exact a) ^ 2 ≤
          (|(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 := by
        intro a; unfold Row.exact
        have htri : |(Ra.hi a).val + (match Ra.lo with | none => (0 : ℝ) | some l => (l a).val)| ≤
            |(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
          cases Ra.lo with
          | none => simp
          | some l => exact abs_add_le _ _
        calc ((Ra.hi a).val + (match Ra.lo with | none => (0 : ℝ) | some l => (l a).val)) ^ 2
            = |(Ra.hi a).val + (match Ra.lo with | none => (0 : ℝ) | some l => (l a).val)| ^ 2 := (sq_abs _).symm
          _ ≤ (|(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) htri 2
      cases hcx : cx
      · simp only [aE, Rnd2aA.exactEntry, hRacx, hcx, Bool.false_eq_true, ↓reduceIte,
          nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have hwk := hw2 0 (by simp [nParts, hcx])
        simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one, add_zero] at hwk
        rw [hwk]
        exact mul_le_mul_of_nonneg_right (hterm_le k) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
      · simp only [aE, Rnd2aA.exactEntry, hRacx, hcx, Bool.false_eq_true, ↓reduceIte, nParts, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add]
        have hnorm : ‖(⟨Ra.exact (2 * k), Ra.exact (2 * k + 1)⟩ : ℂ)‖ ^ 2 =
            Ra.exact (2 * k) ^ 2 + Ra.exact (2 * k + 1) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hw0 := hw2 0 (by simp [nParts, hcx])
        have hw1 := hw2 1 (by simp [nParts, hcx])
        simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at hw0 hw1 ⊢
        rw [hnorm, add_mul]
        exact add_le_add
          (by rw [hw0]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
          (by rw [hw1]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k + 1)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
    calc ∑ k ∈ Finset.range K, ‖aE k‖ ^ 2 * w k ^ 2
        ≤ ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
            (|(Ra.hi (k * nParts cx + c)).val| +
              (match Ra.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
            (4 : ℝ) ^ (Ra.shift (k * nParts cx + c)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = ∑ a ∈ Finset.range Ra.nVals,
            (|(Ra.hi a).val| + (match Ra.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
            (4 : ℝ) ^ (Ra.shift a) := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨k, c⟩ hp
            simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
            unfold Row.nVals; rw [hRacx]; nlinarith
          · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
            simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
            cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
          · intro a ha
            simp only [Finset.mem_range] at ha
            unfold Row.nVals at ha; rw [hRacx] at ha
            refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
            simp only [Finset.mem_product, Finset.mem_range]
            cases cx <;> simp [nParts] at ha ⊢ <;> omega
      _ ≤ A.norm.val ^ 2 := h1
  have hbE_sq : ∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2 ≤ B.norm.val ^ 2 := by
    have h1 := h101B.2.2.2
    have hstep : ∀ k < K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2 ≤
        ∑ c ∈ Finset.range (nParts cx),
          (|(Rb.hi (k * nParts cx + c)).val| +
            (match Rb.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
          (4 : ℝ) ^ (Rb.shift (k * nParts cx + c)) := by
      intro k _
      have hw2 : ∀ c < nParts cx, (w k)⁻¹ ^ 2 = (4 : ℝ) ^ (Rb.shift (k * nParts cx + c)) := by
        intro c hc
        have hsh : Rb.shift (k * nParts cx + c) = Rb.shift (k * nParts cx) := by
          unfold Row.shift; rw [hRbcx]
          cases Rb.innerExp with
          | none => rfl
          | some p =>
            cases cx
            · simp [nParts] at hc; subst hc; simp [nParts]
            · simp only [nParts, ↓reduceIte] at hc ⊢
              rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
                simp only [add_zero, show (k * 2) / 2 = k by omega, show (k * 2 + 1) / 2 = k by omega]
        rw [hsh, hshift_neg_B]; dsimp only [w]
        rw [← zpow_neg, ← zpow_natCast, ← zpow_mul, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        congr 1; ring
      have hterm_le : ∀ a, (Rb.exact a) ^ 2 ≤
          (|(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 := by
        intro a; unfold Row.exact
        have htri : |(Rb.hi a).val + (match Rb.lo with | none => (0 : ℝ) | some l => (l a).val)| ≤
            |(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|) := by
          cases Rb.lo with
          | none => simp
          | some l => exact abs_add_le _ _
        calc ((Rb.hi a).val + (match Rb.lo with | none => (0 : ℝ) | some l => (l a).val)) ^ 2
            = |(Rb.hi a).val + (match Rb.lo with | none => (0 : ℝ) | some l => (l a).val)| ^ 2 := (sq_abs _).symm
          _ ≤ (|(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) htri 2
      cases hcx : cx
      · simp only [bE, Rnd2aA.exactEntry, hRbcx, hcx, Bool.false_eq_true, ↓reduceIte,
          nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero, Complex.norm_real,
          Real.norm_eq_abs, sq_abs]
        have hwk := hw2 0 (by simp [nParts, hcx])
        simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one, add_zero] at hwk
        rw [hwk]
        exact mul_le_mul_of_nonneg_right (hterm_le k) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
      · simp only [bE, Rnd2aA.exactEntry, hRbcx, hcx, ↓reduceIte, nParts, Finset.sum_range_succ,
          Finset.range_zero, Finset.sum_empty, zero_add]
        have hnorm : ‖(⟨Rb.exact (2 * k), if conjB then -Rb.exact (2 * k + 1) else Rb.exact (2 * k + 1)⟩ : ℂ)‖ ^ 2 =
            Rb.exact (2 * k) ^ 2 + Rb.exact (2 * k + 1) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; cases conjB <;> simp <;> ring
        have hw0 := hw2 0 (by simp [nParts, hcx])
        have hw1 := hw2 1 (by simp [nParts, hcx])
        simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at hw0 hw1 ⊢
        rw [hnorm, add_mul]
        exact add_le_add
          (by rw [hw0]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
          (by rw [hw1]; exact mul_le_mul_of_nonneg_right (hterm_le (2 * k + 1)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))
    calc ∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2
        ≤ ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
            (|(Rb.hi (k * nParts cx + c)).val| +
              (match Rb.lo with | none => (0 : ℝ) | some l => |(l (k * nParts cx + c)).val|)) ^ 2 *
            (4 : ℝ) ^ (Rb.shift (k * nParts cx + c)) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
      _ = ∑ a ∈ Finset.range Rb.nVals,
            (|(Rb.hi a).val| + (match Rb.lo with | none => (0 : ℝ) | some l => |(l a).val|)) ^ 2 *
            (4 : ℝ) ^ (Rb.shift a) := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ⟨k, c⟩ hp
            simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
            unfold Row.nVals; rw [hRbcx, ← hinner]; nlinarith
          · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
            simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
            cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
          · intro a ha
            simp only [Finset.mem_range] at ha
            unfold Row.nVals at ha; rw [hRbcx, ← hinner] at ha
            refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
            simp only [Finset.mem_product, Finset.mem_range]
            cases cx <;> simp [nParts] at ha ⊢ <;> omega
      _ ≤ B.norm.val ^ 2 := h1

  have hresA_sq : ∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2 ≤ A.rest.val ^ 2 := by
    have hrho_le := h102A.2.2.2.2.2.2.2.1
    have hres_le := h102A.2.2.2.2.2.2.2.2.1
    have hsum_eq : ∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2 =
        (2 : ℝ) ^ (-2 * A.rowExp) *
          ∑ a ∈ Finset.range Ra.nVals, (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k < K, ‖aE k - atE k‖ ^ 2 * w k ^ 2 =
          ∑ c ∈ Finset.range (nParts cx),
            (2 : ℝ) ^ (-2 * A.rowExp) *
              (Ra.exact (k * nParts cx + c) * (2 : ℝ) ^ (Ra.ex A.rowExp (k * nParts cx + c)) -
                (A.n (k * nParts cx + c) : ℝ)) ^ 2 := by
        intro k _
        have hcomp : ∀ a, a / nParts cx = k →
            (Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) ^ 2 * w k ^ 2 =
            (2 : ℝ) ^ (-2 * A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
          intro a ha
          have hsh : Ra.shift a = Ra.shift (k * nParts cx) := by
            unfold Row.shift; rw [hRacx]
            cases Ra.innerExp with
            | none => rfl
            | some p =>
              have hdiv : k * nParts cx / nParts cx = k := Nat.mul_div_cancel k (by cases cx <;> decide)
              simp [ha, hdiv]
          have heq : (Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) * w k =
              (2 : ℝ) ^ (-A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) := by
            dsimp only [w, Row.ex]; rw [hsh]
            have h1 : (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (2 : ℝ) ^ (Ra.shift (k * nParts cx)) =
                (2 : ℝ) ^ (-A.rowExp) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            have h2 : (2 : ℝ) ^ (-A.rowExp) * (2 : ℝ) ^ (A.rowExp + Ra.shift (k * nParts cx)) =
                (2 : ℝ) ^ (Ra.shift (k * nParts cx)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            calc (Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) *
                    (2 : ℝ) ^ (Ra.shift (k * nParts cx))
                = Ra.exact a * (2 : ℝ) ^ (Ra.shift (k * nParts cx)) -
                  (2 : ℝ) ^ (-A.rowExp) * (A.n a : ℝ) := by rw [← h1]; ring
              _ = (2 : ℝ) ^ (-A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (A.rowExp + Ra.shift (k * nParts cx)) - (A.n a : ℝ)) := by
                  rw [← h2]; ring
          calc _ = ((Ra.exact a - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) * (A.n a : ℝ)) * w k) ^ 2 := by ring
            _ = ((2 : ℝ) ^ (-A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ))) ^ 2 := by rw [heq]
            _ = (2 : ℝ) ^ (-2 * A.rowExp) * (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
                rw [mul_pow, ← zpow_natCast, ← zpow_mul]; congr 2; ring
        cases hcx : cx
        · simp only [aE, atE, Na, Rnd2aA.exactEntry, Rnd2aA.intEntry, hRacx, hcx, Bool.false_eq_true,
            ↓reduceIte, nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero,
            Complex.real_smul, Int.cast_zero]
          have hsub : (Ra.exact k : ℂ) - ((2 : ℝ) ^ (-(A.rowExp + Ra.shift k)) : ℝ) * (⟨(A.n k : ℝ), 0⟩ : ℂ) =
              ((Ra.exact k - (2 : ℝ) ^ (-(A.rowExp + Ra.shift k)) * (A.n k : ℝ) : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h := hcomp k (by simp [nParts, hcx])
          simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one] at h
          exact h
        · simp only [aE, atE, Na, Rnd2aA.exactEntry, Rnd2aA.intEntry, hRacx, hcx, Bool.false_eq_true, ↓reduceIte,
            nParts, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have hnorm : ‖(⟨Ra.exact (2 * k), Ra.exact (2 * k + 1)⟩ : ℂ) -
              ((2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * 2))) : ℝ) • (⟨(A.n (2 * k) : ℝ), (A.n (2 * k + 1) : ℝ)⟩ : ℂ)‖ ^ 2 =
              (Ra.exact (2 * k) - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * 2))) * (A.n (2 * k) : ℝ)) ^ 2 +
              (Ra.exact (2 * k + 1) - (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * 2))) * (A.n (2 * k + 1) : ℝ)) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
            ring
          have h0 := hcomp (2 * k) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          have h1 := hcomp (2 * k + 1) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at h0 h1 hnorm ⊢
          rw [hnorm, add_mul, h0, h1]
      calc ∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2
          = ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
              (2 : ℝ) ^ (-2 * A.rowExp) *
                (Ra.exact (k * nParts cx + c) * (2 : ℝ) ^ (Ra.ex A.rowExp (k * nParts cx + c)) -
                  (A.n (k * nParts cx + c) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
        _ = ∑ a ∈ Finset.range Ra.nVals,
              (2 : ℝ) ^ (-2 * A.rowExp) *
                (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2 := by
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨k, c⟩ hp
              simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
              unfold Row.nVals; rw [hRacx]; nlinarith
            · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
              simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
              cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
            · intro a ha
              simp only [Finset.mem_range] at ha
              unfold Row.nVals at ha; rw [hRacx] at ha
              refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
              simp only [Finset.mem_product, Finset.mem_range]
              cases cx <;> simp [nParts] at ha ⊢ <;> omega
    rw [hsum_eq]
    calc (2 : ℝ) ^ (-2 * A.rowExp) *
            ∑ a ∈ Finset.range Ra.nVals, (Ra.exact a * (2 : ℝ) ^ (Ra.ex A.rowExp a) - (A.n a : ℝ)) ^ 2
        ≤ (2 : ℝ) ^ (-2 * A.rowExp) * (rowRho M Lb Ra A.rowExp (rowNorm M Lb Ra)).val ^ 2 :=
          mul_le_mul_of_nonneg_left hrho_le (by positivity)
      _ = ((rowRho M Lb Ra A.rowExp (rowNorm M Lb Ra)).val * (2 : ℝ) ^ (-A.rowExp)) ^ 2 := by
          rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-A.rowExp)), ← zpow_mul]
          rw [show (-A.rowExp) * (2 : ℕ) = -2 * A.rowExp by push_cast; ring]; ring
      _ ≤ A.rest.val ^ 2 := pow_le_pow_left₀ (mul_nonneg h102A.2.1 (by positivity))
          (by simpa [A, toIntegers] using hres_le) 2
  have hresB_sq : ∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2 ≤ B.rest.val ^ 2 := by
    have hrho_le := h102B.2.2.2.2.2.2.2.1
    have hres_le := h102B.2.2.2.2.2.2.2.2.1
    have hsum_eq : ∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2 =
        (2 : ℝ) ^ (-2 * B.rowExp) *
          ∑ a ∈ Finset.range Rb.nVals, (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      have hterm : ∀ k < K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2 =
          ∑ c ∈ Finset.range (nParts cx),
            (2 : ℝ) ^ (-2 * B.rowExp) *
              (Rb.exact (k * nParts cx + c) * (2 : ℝ) ^ (Rb.ex B.rowExp (k * nParts cx + c)) -
                (B.n (k * nParts cx + c) : ℝ)) ^ 2 := by
        intro k _
        have hcomp : ∀ a, a / nParts cx = k →
            (Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) ^ 2 * (w k)⁻¹ ^ 2 =
            (2 : ℝ) ^ (-2 * B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
          intro a ha
          have hsh : Rb.shift a = Rb.shift (k * nParts cx) := by
            unfold Row.shift; rw [hRbcx]
            cases Rb.innerExp with
            | none => rfl
            | some p =>
              have hdiv : k * nParts cx / nParts cx = k := Nat.mul_div_cancel k (by cases cx <;> decide)
              simp [ha, hdiv]
          have hwinv : (w k)⁻¹ = (2 : ℝ) ^ (Rb.shift (k * nParts cx)) := by
            rw [hshift_neg_B]; dsimp only [w]; rw [← zpow_neg]
          have heq : (Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) * (w k)⁻¹ =
              (2 : ℝ) ^ (-B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) := by
            rw [hwinv]; dsimp only [Row.ex]; rw [hsh]
            have h1 : (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (2 : ℝ) ^ (Rb.shift (k * nParts cx)) =
                (2 : ℝ) ^ (-B.rowExp) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            have h2 : (2 : ℝ) ^ (-B.rowExp) * (2 : ℝ) ^ (B.rowExp + Rb.shift (k * nParts cx)) =
                (2 : ℝ) ^ (Rb.shift (k * nParts cx)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
            calc (Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) *
                    (2 : ℝ) ^ (Rb.shift (k * nParts cx))
                = Rb.exact a * (2 : ℝ) ^ (Rb.shift (k * nParts cx)) -
                  (2 : ℝ) ^ (-B.rowExp) * (B.n a : ℝ) := by rw [← h1]; ring
              _ = (2 : ℝ) ^ (-B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (B.rowExp + Rb.shift (k * nParts cx)) - (B.n a : ℝ)) := by
                  rw [← h2]; ring
          calc _ = ((Rb.exact a - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * nParts cx))) * (B.n a : ℝ)) * (w k)⁻¹) ^ 2 := by ring
            _ = ((2 : ℝ) ^ (-B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ))) ^ 2 := by rw [heq]
            _ = (2 : ℝ) ^ (-2 * B.rowExp) * (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
                rw [mul_pow, ← zpow_natCast, ← zpow_mul]; congr 2; ring
        cases hcx : cx
        · simp only [bE, btE, Nb, Rnd2aA.exactEntry, Rnd2aA.intEntryConj, hRbcx, hcx, Bool.false_eq_true,
            ↓reduceIte, nParts, Finset.range_one, Finset.sum_singleton, mul_one, add_zero,
            Complex.real_smul, Int.cast_zero]
          have hsub : (Rb.exact k : ℂ) - ((2 : ℝ) ^ (-(B.rowExp + Rb.shift k)) : ℝ) * (⟨(B.n k : ℝ), 0⟩ : ℂ) =
              ((Rb.exact k - (2 : ℝ) ^ (-(B.rowExp + Rb.shift k)) * (B.n k : ℝ) : ℝ) : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have h := hcomp k (by simp [nParts, hcx])
          simp only [nParts, hcx, Bool.false_eq_true, ↓reduceIte, mul_one] at h
          exact h
        · simp only [bE, btE, Nb, Rnd2aA.exactEntry, Rnd2aA.intEntryConj, hRbcx, hcx, ↓reduceIte,
            nParts, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          have hnorm : ‖(⟨Rb.exact (2 * k), if conjB then -Rb.exact (2 * k + 1) else Rb.exact (2 * k + 1)⟩ : ℂ) -
              ((2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * 2))) : ℝ) •
                (⟨(B.n (2 * k) : ℝ), ((if conjB then -B.n (2 * k + 1) else B.n (2 * k + 1) : ℤ) : ℝ)⟩ : ℂ)‖ ^ 2 =
              (Rb.exact (2 * k) - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * 2))) * (B.n (2 * k) : ℝ)) ^ 2 +
              (Rb.exact (2 * k + 1) - (2 : ℝ) ^ (-(B.rowExp + Rb.shift (k * 2))) * (B.n (2 * k + 1) : ℝ)) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            cases conjB <;> simp only [↓reduceIte, Bool.false_eq_true, Int.cast_neg, Complex.sub_re,
              Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
          have h0 := hcomp (2 * k) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          have h1 := hcomp (2 * k + 1) (by simp only [nParts, hcx, ↓reduceIte]; omega)
          simp only [nParts, hcx, ↓reduceIte, add_zero, show k * 2 = 2 * k by ring] at h0 h1 hnorm ⊢
          rw [hnorm, add_mul, h0, h1]
      calc ∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2
          = ∑ k ∈ Finset.range K, ∑ c ∈ Finset.range (nParts cx),
              (2 : ℝ) ^ (-2 * B.rowExp) *
                (Rb.exact (k * nParts cx + c) * (2 : ℝ) ^ (Rb.ex B.rowExp (k * nParts cx + c)) -
                  (B.n (k * nParts cx + c) : ℝ)) ^ 2 :=
            Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
        _ = ∑ a ∈ Finset.range Rb.nVals,
              (2 : ℝ) ^ (-2 * B.rowExp) *
                (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2 := by
            rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => p.1 * nParts cx + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro ⟨k, c⟩ hp
              simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
              unfold Row.nVals; rw [hRbcx, ← hinner]; nlinarith
            · intro ⟨k1, c1⟩ hp1 ⟨k2, c2⟩ hp2 heq
              simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
              cases cx <;> simp [nParts] at hp1 hp2 heq ⊢ <;> omega
            · intro a ha
              simp only [Finset.mem_range] at ha
              unfold Row.nVals at ha; rw [hRbcx, ← hinner] at ha
              refine ⟨(a / nParts cx, a % nParts cx), ?_, Nat.div_add_mod' a (nParts cx)⟩
              simp only [Finset.mem_product, Finset.mem_range]
              cases cx <;> simp [nParts] at ha ⊢ <;> omega
    rw [hsum_eq]
    calc (2 : ℝ) ^ (-2 * B.rowExp) *
            ∑ a ∈ Finset.range Rb.nVals, (Rb.exact a * (2 : ℝ) ^ (Rb.ex B.rowExp a) - (B.n a : ℝ)) ^ 2
        ≤ (2 : ℝ) ^ (-2 * B.rowExp) * (rowRho M Lb Rb B.rowExp (rowNorm M Lb Rb)).val ^ 2 :=
          mul_le_mul_of_nonneg_left hrho_le (by positivity)
      _ = ((rowRho M Lb Rb B.rowExp (rowNorm M Lb Rb)).val * (2 : ℝ) ^ (-B.rowExp)) ^ 2 := by
          rw [mul_pow, ← zpow_natCast ((2 : ℝ) ^ (-B.rowExp)), ← zpow_mul]
          rw [show (-B.rowExp) * (2 : ℕ) = -2 * B.rowExp by push_cast; ring]; ring
      _ ≤ B.rest.val ^ 2 := pow_le_pow_left₀ (mul_nonneg h102B.2.1 (by positivity))
          (by simpa [B, toIntegers] using hres_le) 2

  have hnorm_a_le : Real.sqrt (∑ k ∈ Finset.range K, ‖aE k‖ ^ 2 * w k ^ 2) ≤ A.norm.val := by
    calc _ ≤ Real.sqrt (A.norm.val ^ 2) := Real.sqrt_le_sqrt haE_sq
      _ = A.norm.val := Real.sqrt_sq h101A.2.1
  have hnorm_b_le : Real.sqrt (∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2) ≤ B.norm.val := by
    calc _ ≤ Real.sqrt (B.norm.val ^ 2) := Real.sqrt_le_sqrt hbE_sq
      _ = B.norm.val := Real.sqrt_sq h101B.2.1
  have hnorm_da_le : Real.sqrt (∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2) ≤ A.rest.val := by
    calc _ ≤ Real.sqrt (A.rest.val ^ 2) := Real.sqrt_le_sqrt hresA_sq
      _ = A.rest.val := Real.sqrt_sq h102A.2.2.2.1
  have hnorm_db_le : Real.sqrt (∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2) ≤ B.rest.val := by
    calc _ ≤ Real.sqrt (B.rest.val ^ 2) := Real.sqrt_le_sqrt hresB_sq
      _ = B.rest.val := Real.sqrt_sq h102B.2.2.2.1

  have hmink_w : ∀ (u v : ℕ → ℂ) (wt : ℕ → ℝ), (∀ k, 0 ≤ wt k) →
      Real.sqrt (∑ k ∈ Finset.range K, ‖u k - v k‖ ^ 2 * wt k ^ 2) ≤
      Real.sqrt (∑ k ∈ Finset.range K, ‖u k‖ ^ 2 * wt k ^ 2) +
      Real.sqrt (∑ k ∈ Finset.range K, ‖v k‖ ^ 2 * wt k ^ 2) :=
    rnd110_mink_w K
  have hnorm_at_le : Real.sqrt (∑ k ∈ Finset.range K, ‖atE k‖ ^ 2 * w k ^ 2) ≤ A.norm.val + A.rest.val := by
    have hrew : ∑ k ∈ Finset.range K, ‖atE k‖ ^ 2 * w k ^ 2 =
        ∑ k ∈ Finset.range K, ‖aE k - (aE k - atE k)‖ ^ 2 * w k ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [sub_sub_cancel]
    rw [hrew]
    exact (hmink_w aE (fun k => aE k - atE k) w (fun k => (hw_pos k).le)).trans (add_le_add hnorm_a_le hnorm_da_le)
  have hnorm_bt_le : Real.sqrt (∑ k ∈ Finset.range K, ‖btE k‖ ^ 2 * (w k)⁻¹ ^ 2) ≤ B.norm.val + B.rest.val := by
    have hrew : ∑ k ∈ Finset.range K, ‖btE k‖ ^ 2 * (w k)⁻¹ ^ 2 =
        ∑ k ∈ Finset.range K, ‖bE k - (bE k - btE k)‖ ^ 2 * (w k)⁻¹ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [sub_sub_cancel]
    rw [hrew]
    exact (hmink_w bE (fun k => bE k - btE k) (fun k => (w k)⁻¹) (fun k => inv_nonneg.mpr (hw_pos k).le)).trans
      (add_le_add hnorm_b_le hnorm_db_le)

  set N0 := Rnd2aA.dotIntPart K Na Nb false
  set N1 := Rnd2aA.dotIntPart K Na Nb true
  have hdot_eq : ∑ k ∈ Finset.range K, atE k * btE k =
      ((2 : ℝ) ^ (-(A.rowExp + B.rowExp)) : ℝ) • (⟨(N0 : ℝ), (N1 : ℝ)⟩ : ℂ) := by
    have hterm : ∀ k, atE k * btE k =
        ((2 : ℝ) ^ (-(A.rowExp + B.rowExp)) : ℝ) •
          (⟨(((Na k).1 * (Nb k).1 - (Na k).2 * (Nb k).2 : ℤ) : ℝ),
            (((Na k).1 * (Nb k).2 + (Na k).2 * (Nb k).1 : ℤ) : ℝ)⟩ : ℂ) := by
      intro k
      dsimp only [atE, btE]
      rw [hshift_neg_B]
      have hpow : (2 : ℝ) ^ (-(A.rowExp + Ra.shift (k * nParts cx))) *
          (2 : ℝ) ^ (-(B.rowExp + -Ra.shift (k * nParts cx))) =
          (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      rw [smul_mul_smul_comm, hpow]
      congr 1
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Int.cast_sub, Int.cast_add, Int.cast_mul]
    simp_rw [hterm, ← Finset.smul_sum]
    congr 1
    apply Complex.ext <;> simp [N0, N1, Rnd2aA.dotIntPart, Complex.re_sum, Complex.im_sum]

  have hdot_err : ‖(∑ k ∈ Finset.range K, aE k * bE k) - (∑ k ∈ Finset.range K, atE k * btE k)‖ ≤
      A.rest.val * B.norm.val + (A.norm.val + A.rest.val) * B.rest.val := by
    have hsplit : (∑ k ∈ Finset.range K, aE k * bE k) - (∑ k ∈ Finset.range K, atE k * btE k) =
        (∑ k ∈ Finset.range K, (aE k - atE k) * bE k) + (∑ k ∈ Finset.range K, atE k * (bE k - btE k)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    calc ‖(∑ k ∈ Finset.range K, (aE k - atE k) * bE k) + (∑ k ∈ Finset.range K, atE k * (bE k - btE k))‖
        ≤ ‖∑ k ∈ Finset.range K, (aE k - atE k) * bE k‖ + ‖∑ k ∈ Finset.range K, atE k * (bE k - btE k)‖ :=
          norm_add_le _ _
      _ ≤ Real.sqrt (∑ k ∈ Finset.range K, ‖aE k - atE k‖ ^ 2 * w k ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range K, ‖bE k‖ ^ 2 * (w k)⁻¹ ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range K, ‖atE k‖ ^ 2 * w k ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range K, ‖bE k - btE k‖ ^ 2 * (w k)⁻¹ ^ 2) :=
          add_le_add (complex_dot_cs _ _ _ w (fun k _ => hw_pos k))
            (complex_dot_cs _ _ _ w (fun k _ => hw_pos k))
      _ ≤ A.rest.val * B.norm.val + (A.norm.val + A.rest.val) * B.rest.val :=
          add_le_add (mul_le_mul hnorm_da_le hnorm_b_le (Real.sqrt_nonneg _) h102A.2.2.2.1)
            (mul_le_mul hnorm_at_le hnorm_db_le (Real.sqrt_nonneg _) (add_nonneg h101A.2.1 h102A.2.2.2.1))

  have hdot_norm : ‖∑ k ∈ Finset.range K, atE k * btE k‖ ≤
      (A.norm.val + A.rest.val) * (B.norm.val + B.rest.val) :=
    (complex_dot_cs (Finset.range K) atE btE w (fun k _ => hw_pos k)).trans
      (mul_le_mul hnorm_at_le hnorm_bt_le (Real.sqrt_nonneg _) (add_nonneg h101A.2.1 h102A.2.2.2.1))

  have hres_ok : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let res := modularTile P (padded128 A.inner) xa xb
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
        (∀ r ∈ xa m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
        (if P.cplx = false then ∃ r, xa m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
         else if P.kind m = 1 then
           ∃ r0 r1, xa m k = [r0, r1] ∧
             r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
             r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
         else
           ∃ r0 r1 r2, xa m k = [r0, r1, r2] ∧
             r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
             r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]) := by
      intro k _
      have hWA := h102A.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hWle := h102A.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hwd := h102A.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hW_eq : nWords A.bits = nWords ba := rfl
      have hW1 : 0 < nWords ba := by
        unfold nWords
        by_cases hba : 62 < ba
        · rw [if_pos hba]; unfold ceilDiv; omega
        · rw [if_neg hba]; norm_num
      have hbd_re := hwd (k * nParts A.cx) 0 hW1
      have hbd_im := hwd (k * nParts A.cx + 1) 0 hW1
      have hz_re : (if k * nParts A.cx < Ra.nVals then (if Ra.cx ∧ k * nParts A.cx % 2 = 1 ∧ false then -A.n (k * nParts A.cx) else A.n (k * nParts A.cx)) else 0) =
          (if k < K then (Na k).1 else 0) := by
        cases hcx : cx
        · simp [A, toIntegers, hRacx, hcx, nParts, Row.nVals, Na, Rnd2aA.intEntry, K]
        · simp [A, toIntegers, hRacx, hcx, nParts, Row.nVals, Na, Rnd2aA.intEntry, K, mul_comm 2 k]
      have hz_im : P.cplx = true →
          (if k * nParts A.cx + 1 < Ra.nVals then (if Ra.cx ∧ (k * nParts A.cx + 1) % 2 = 1 ∧ false then -A.n (k * nParts A.cx + 1) else A.n (k * nParts A.cx + 1)) else 0) =
          (if k < K then (Na k).2 else 0) := by
        intro hpc
        have hcx : cx = true := hPcx.symm.trans hpc
        have : k * 2 + 1 < K * 2 ↔ k < K := by omega
        simp [A, toIntegers, hRacx, hcx, nParts, Row.nVals, Na, Rnd2aA.intEntry, K, mul_comm 2 k, this]
      have hNre : |if k < K then (Na k).1 else 0| < (2 : ℤ) ^ (32 * nWords A.bits - 1) := by
        rw [← hz_re]
        have hp2w : (2 : ℤ) ^ (32 * nWords ba) = 2 * (2 : ℤ) ^ (32 * nWords ba - 1) := by
          conv_lhs => rw [show 32 * nWords ba = (32 * nWords ba - 1) + 1 by omega, pow_succ]
          ring
        rw [hW_eq]
        exact abs_lt.mpr ⟨by linarith [hbd_re.1], by linarith [hbd_re.2.1, hp2w]⟩
      have hNim : P.cplx = true → |if k < K then (Na k).2 else 0| < (2 : ℤ) ^ (32 * nWords A.bits - 1) := by
        intro hpc; rw [← hz_im hpc]
        have hp2w : (2 : ℤ) ^ (32 * nWords ba) = 2 * (2 : ℤ) ^ (32 * nWords ba - 1) := by
          conv_lhs => rw [show 32 * nWords ba = (32 * nWords ba - 1) + 1 by omega, pow_succ]
          ring
        rw [hW_eq]
        exact abs_lt.mpr ⟨by linarith [hbd_im.1], by linarith [hbd_im.2.1, hp2w]⟩
      refine emitResidues_spec P (nWords A.bits) m _ _ _ _ hKinds hTests.2.1 hm hW1 hWle hNre hNim ?_ ?_
      · intro t ht; rw [← hz_re]; exact (hwd (k * nParts A.cx) t ht).2.2
      · intro hpc t ht; rw [← hz_im hpc]; exact (hwd (k * nParts A.cx + 1) t ht).2.2
    have hslotB : ∀ k < padded128 A.inner,
        let n1 := if k < K then (Nb k).1 else 0
        let n2 := if k < K then (Nb k).2 else 0
        (∀ r ∈ xb m k, (-128 : ℤ) ≤ r ∧ r ≤ 127) ∧
        (if P.cplx = false then ∃ r, xb m k = [r] ∧ r ≡ n1 [ZMOD (P.modulus m : ℤ)]
         else if P.kind m = 1 then
           ∃ r0 r1, xb m k = [r0, r1] ∧
             r0 ≡ n1 + (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)] ∧
             r1 ≡ n1 - (P.rootJ m : ℤ) * n2 [ZMOD (P.modulus m : ℤ)]
         else
           ∃ r0 r1 r2, xb m k = [r0, r1, r2] ∧
             r0 ≡ n1 [ZMOD (P.modulus m : ℤ)] ∧ r1 ≡ n2 [ZMOD (P.modulus m : ℤ)] ∧
             r2 ≡ n1 + n2 [ZMOD (P.modulus m : ℤ)]) := by
      intro k _
      have hWB := h102B.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hWle := h102B.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hwd := h102B.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hW1 : 0 < nWords bb := by
        unfold nWords
        by_cases hbb : 62 < bb
        · rw [if_pos hbb]; unfold ceilDiv; omega
        · rw [if_neg hbb]; norm_num
      have hbd_re := hwd (k * nParts B.cx) 0 hW1
      have hbd_im := hwd (k * nParts B.cx + 1) 0 hW1
      have hz_re : (if k * nParts B.cx < Rb.nVals then (if Rb.cx ∧ k * nParts B.cx % 2 = 1 ∧ conjB then -B.n (k * nParts B.cx) else B.n (k * nParts B.cx)) else 0) =
          (if k < K then (Nb k).1 else 0) := by
        cases hcx : cx
        · simp [B, toIntegers, hRbcx, hcx, nParts, Row.nVals, Nb, Rnd2aA.intEntryConj, K, hinner]
        · simp [B, toIntegers, hRbcx, hcx, nParts, Row.nVals, Nb, Rnd2aA.intEntryConj, K, hinner, mul_comm 2 k]
      have hz_im : P.cplx = true →
          (if k * nParts B.cx + 1 < Rb.nVals then (if Rb.cx ∧ (k * nParts B.cx + 1) % 2 = 1 ∧ conjB then -B.n (k * nParts B.cx + 1) else B.n (k * nParts B.cx + 1)) else 0) =
          (if k < K then (Nb k).2 else 0) := by
        intro hpc
        have hcx : cx = true := hPcx.symm.trans hpc
        have hodd : (k * 2 + 1) % 2 = 1 := by omega
        have hlt : k * 2 + 1 < Rb.inner * 2 ↔ k < Rb.inner := by omega
        cases conjB <;> simp [B, toIntegers, hRbcx, hcx, nParts, Row.nVals, Nb, Rnd2aA.intEntryConj, K, hinner, mul_comm 2 k, hodd, hlt]
      have hNre : |if k < K then (Nb k).1 else 0| < (2 : ℤ) ^ (32 * nWords B.bits - 1) := by
        rw [← hz_re]
        have hp2w : (2 : ℤ) ^ (32 * nWords bb) = 2 * (2 : ℤ) ^ (32 * nWords bb - 1) := by
          conv_lhs => rw [show 32 * nWords bb = (32 * nWords bb - 1) + 1 by omega, pow_succ]
          ring
        rw [show nWords B.bits = nWords bb from rfl]
        exact abs_lt.mpr ⟨by linarith [hbd_re.1], by linarith [hbd_re.2.1, hp2w]⟩
      have hNim : P.cplx = true → |if k < K then (Nb k).2 else 0| < (2 : ℤ) ^ (32 * nWords B.bits - 1) := by
        intro hpc; rw [← hz_im hpc]
        have hp2w : (2 : ℤ) ^ (32 * nWords bb) = 2 * (2 : ℤ) ^ (32 * nWords bb - 1) := by
          conv_lhs => rw [show 32 * nWords bb = (32 * nWords bb - 1) + 1 by omega, pow_succ]
          ring
        rw [show nWords B.bits = nWords bb from rfl]
        exact abs_lt.mpr ⟨by linarith [hbd_im.1], by linarith [hbd_im.2.1, hp2w]⟩
      refine emitResidues_spec P (nWords B.bits) m _ _ _ _ hKinds hTests.2.1 hm hW1 hWle hNre hNim ?_ ?_
      · intro t ht; rw [← hz_re]; exact (hwd (k * nParts B.cx) t ht).2.2
      · intro hpc t ht; rw [← hz_im hpc]; exact (hwd (k * nParts B.cx + 1) t ht).2.2
    exact rnd110_res_ok P K (padded128 A.inner) (le_padded128 Ra.inner) xa xb Na Nb cx
      hTests.2.1 hKinds hPcx
      (fun hcxF k => by simp [Na, Nb, Rnd2aA.intEntry, Rnd2aA.intEntryConj, hcxF])
      m hm hslotA hslotB

  have hN_le_pow : |N0| ≤ (2 : ℤ) ^ P.bits ∧ (cx = true → |N1| ≤ (2 : ℤ) ^ P.bits) := by
    have hAsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) ≤ A.intNorm.val ^ 2 := by
      have hsq : ∑ k ∈ Finset.range K, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) =
          ∑ a ∈ Finset.range Ra.nVals, ((A.n a : ℝ)) ^ 2 := by
        cases hcx : cx
        · simp [Na, Rnd2aA.intEntry, Row.nVals, hRacx, hcx, nParts, K]
        · have : Ra.nVals = K * 2 := by unfold Row.nVals; rw [hRacx, hcx]; rfl
          rw [this]
          have hpair : ∀ k, ((A.n (2 * k) : ℝ)) ^ 2 + ((A.n (2 * k + 1) : ℝ)) ^ 2 =
              ((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2 := fun k => by simp [Na, Rnd2aA.intEntry, hcx]
          suffices ∀ m : ℕ, ∑ k ∈ Finset.range m, (((Na k).1 : ℝ) ^ 2 + ((Na k).2 : ℝ) ^ 2) =
              ∑ a ∈ Finset.range (m * 2), ((A.n a : ℝ)) ^ 2 from this K
          intro m; induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, show (k + 1) * 2 = k * 2 + 2 by ring,
                Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hpair k,
                show k * 2 = 2 * k by ring]
            ring
      rw [hsq]; exact h102A.2.2.2.2.2.2.2.2.2.1
    have hBsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) ≤ B.intNorm.val ^ 2 := by
      have hsq : ∑ k ∈ Finset.range K, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) =
          ∑ a ∈ Finset.range Rb.nVals, ((B.n a : ℝ)) ^ 2 := by
        cases hcx : cx
        · simp [Nb, Rnd2aA.intEntryConj, Row.nVals, hRbcx, hcx, nParts, K, hinner]
        · have : Rb.nVals = K * 2 := by unfold Row.nVals; rw [hRbcx, hcx, ← hinner]; rfl
          rw [this]
          have hpair : ∀ k, ((B.n (2 * k) : ℝ)) ^ 2 + ((B.n (2 * k + 1) : ℝ)) ^ 2 =
              ((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2 := fun k => by
            cases conjB <;> simp [Nb, Rnd2aA.intEntryConj, hcx]
          suffices ∀ m : ℕ, ∑ k ∈ Finset.range m, (((Nb k).1 : ℝ) ^ 2 + ((Nb k).2 : ℝ) ^ 2) =
              ∑ a ∈ Finset.range (m * 2), ((B.n a : ℝ)) ^ 2 from this K
          intro m; induction m with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, show (k + 1) * 2 = k * 2 + 2 by ring,
                Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hpair k,
                show k * 2 = 2 * k by ring]
            ring
      rw [hsq]; exact h102B.2.2.2.2.2.2.2.2.2.1
    have h := rnd110_N_le_pow K ba bb P.bits hba_bb Na Nb A.intNorm.val B.intNorm.val
      h102A.2.2.2.2.2.1 h102B.2.2.2.2.2.1 h102A.2.2.2.2.2.2.1 h102B.2.2.2.2.2.2.1 hAsq hBsq
    exact ⟨h.1, fun _ => h.2⟩

  have hbound_ok :
      let bnd := M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ)))
      bnd.IsFin ∧ bnd.val ≤ (2 : ℝ) ^ P.bits * (1 + (2 : ℝ) ^ (-40 : ℤ)) :=
    rnd110_bound_ok M A.intNorm B.intNorm ba bb P.bits hba_bb hPbits_lo hPbits_hi
      h102A.2.2.2.2.1 h102B.2.2.2.2.1 h102A.2.2.2.2.2.1 h102B.2.2.2.2.2.1
      h102A.2.2.2.2.2.2.1 h102B.2.2.2.2.2.2.1

  have h107 := rnd_107 M P (padded128 A.inner)
    (fun k => if k < K then Na k else (0, 0))
    (fun k => if k < K then Nb k else (0, 0))
    (modularTile P (padded128 A.inner) xa xb)
    hTests hKinds
    (fun hcxF k hk => by
      have hcx_f : cx = false := by rw [← hPcx, hcxF]
      split_ifs <;> simp [Na, Nb, Rnd2aA.intEntry, Rnd2aA.intEntryConj, hcx_f])
    (fun m hm => by
      have h := hres_ok m hm
      have hK_le_pad : K ≤ padded128 A.inner := le_padded128 Ra.inner
      have hpad_eq : ∀ (f : ℕ → ℤ), (∀ k, K ≤ k → f k = 0) →
          ∑ k ∈ Finset.range (padded128 A.inner), f k = ∑ k ∈ Finset.range K, f k := by
        intro f hf
        exact (Finset.sum_subset (Finset.range_mono hK_le_pad) fun k _ hnk =>
          hf k (not_lt.mp (by simpa [Finset.mem_range] using hnk))).symm
      have hdot_eq0 : Rnd2aA.dotIntPart (padded128 A.inner)
          (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) false = N0 := by
        simp only [Rnd2aA.dotIntPart, Bool.false_eq_true, ↓reduceIte, N0]
        rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      have hdot_eq1 : Rnd2aA.dotIntPart (padded128 A.inner)
          (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) true = N1 := by
        simp only [Rnd2aA.dotIntPart, ↓reduceIte, N1]
        rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
      dsimp only at h ⊢
      split_ifs at h ⊢
      · rw [hdot_eq0]; exact h
      · rw [hdot_eq0, hdot_eq1]; exact h
      · have hs0 : (∑ k ∈ Finset.range (padded128 A.inner),
            (if k < K then Na k else (0, 0)).1 * (if k < K then Nb k else (0, 0)).1) =
            ∑ k ∈ Finset.range K, (Na k).1 * (Nb k).1 := by
          rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        have hs1 : (∑ k ∈ Finset.range (padded128 A.inner),
            (if k < K then Na k else (0, 0)).2 * (if k < K then Nb k else (0, 0)).2) =
            ∑ k ∈ Finset.range K, (Na k).2 * (Nb k).2 := by
          rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        have hs2 : (∑ k ∈ Finset.range (padded128 A.inner),
            ((if k < K then Na k else (0, 0)).1 + (if k < K then Na k else (0, 0)).2) *
            ((if k < K then Nb k else (0, 0)).1 + (if k < K then Nb k else (0, 0)).2)) =
            ∑ k ∈ Finset.range K, ((Na k).1 + (Na k).2) * ((Nb k).1 + (Nb k).2) := by
          rw [hpad_eq _ (fun k hk => by simp [not_lt.mpr hk])]
          exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        rw [hs0, hs1, hs2]; exact h)

  set S := accumulateDigits M P (modularTile P (padded128 A.inner) xa xb)
  have hdot_pad0 : Rnd2aA.dotIntPart (padded128 A.inner)
      (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) false = N0 := by
    have hK_le_pad : K ≤ padded128 A.inner := le_padded128 Ra.inner
    simp only [Rnd2aA.dotIntPart, Bool.false_eq_true, ↓reduceIte, N0]
    rw [← Finset.sum_subset (Finset.range_mono hK_le_pad) fun k _ hnk => by
      simp only [Finset.mem_range] at hnk; simp [hnk]]
    exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
  have hdot_pad1 : Rnd2aA.dotIntPart (padded128 A.inner)
      (fun k => if k < K then Na k else (0, 0)) (fun k => if k < K then Nb k else (0, 0)) true = N1 := by
    have hK_le_pad : K ≤ padded128 A.inner := le_padded128 Ra.inner
    simp only [Rnd2aA.dotIntPart, ↓reduceIte, N1]
    rw [← Finset.sum_subset (Finset.range_mono hK_le_pad) fun k _ hnk => by
      simp only [Finset.mem_range] at hnk; simp [hnk]]
    exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
  have hp0 := hParts 0 (by cases cx <;> simp [nParts])
  have h109_0 := rnd_109 M Lb P (S false) (fun l => ⌊(S false l).val⌋) N0
    (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
    (C 0).1 (C 0).2 sg g A.rowExp B.rowExp
    hOF hTests hPbits_lo hN_le_pow.1 h107.1.1 (by rw [← hdot_pad0]; exact h107.1.2)
    hbound_ok.1 hbound_ok.2 hsg hg1 hg2
    hNRa.2.2.2.2.2.1 hNRa.2.2.2.2.1 hNRb.2.2.2.2.2.1 hNRb.2.2.2.2.1
    hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.1 hp0.2.2.2.2.1 hp0.2.2.2.2.2.1
  have h109_0' := h109_0 (by simpa [productOfIntegers, S, halpha] using hp0.2.2.2.2.2.2.2)
  set Z0 : ℝ := sg * (2 : ℝ) ^ g * (N0 : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp))
  set Z1 : ℝ := sg * (2 : ℝ) ^ g * (N1 : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp))
  have halpha_val : alpha.val = sg * (2 : ℝ) ^ g := by
    have hsg_fin : IsFloat64 (sg * (2 : ℝ) ^ g) := by
      have h2g := RoundingBallsAux.isFloat64_zpow g (by omega) (by omega)
      rcases hsg with rfl | rfl
      · simpa using h2g
      · refine ⟨?_, by simpa using h2g.2⟩
        obtain ⟨m, e, hm, he, heq⟩ := h2g.1
        exact ⟨-m, e, by simpa using hm, he, by push_cast; rw [neg_mul, heq]; ring⟩
    rw [halpha, f64, dif_pos hsg_fin]; rfl
  have hconst_u : (6 / 5 : ℝ) * u ^ 2 ≤ (2 : ℝ) ^ (-105 : ℤ) := by unfold u; norm_num
  have hconst_c : (2 : ℝ) ^ (-151 : ℤ) * 2 ≤ (2 : ℝ) ^ (-149 : ℤ) := by
    rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hconst_z : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ) ≤ (2 : ℝ) ^ (-145 : ℤ) := by
    calc (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 : ℝ)
        ≤ (2 : ℝ) ^ (-151 : ℤ) * (2 : ℝ) ^ (6 : ℤ) :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (-145 : ℤ) := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num

  obtain ⟨hr1F, hc1F, hr2F, hc2F, hr1_nn, hc1_nn, hr2_nn, hc2_nn, hEB_le⟩ := hEB
  set out0 := productOfIntegers M Lb P A B xa xb alpha C 0
  set out1 := productOfIntegers M Lb P A B xa xb alpha C 1
  have ho0_eq : out0 = crtFinish M Lb P (S false)
      (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
      (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-A.rowExp))) (pow2i (-B.rowExp)) (C 0).1 (C 0).2 := by
    simp [out0, productOfIntegers, S, halpha]
  refine ⟨hr1F, hc1F, hr2F, hc2F, by rw [ho0_eq]; exact h109_0'.1, by rw [ho0_eq]; exact h109_0'.2.1, ?_, ?_⟩
  · intro hcxT
    have hp1 := hParts 1 (by simp [nParts, hcxT])
    have h107_1 := h107.2 (by rw [hPcx, hcxT])
    have h109_1 := rnd_109 M Lb P (S true) (fun l => ⌊(S true l).val⌋) N1
      (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
      (C 1).1 (C 1).2 sg g A.rowExp B.rowExp
      hOF hTests hPbits_lo (hN_le_pow.2 hcxT) h107_1.1 (by rw [← hdot_pad1]; exact h107_1.2)
      hbound_ok.1 hbound_ok.2 hsg hg1 hg2
      hNRa.2.2.2.2.2.1 hNRa.2.2.2.2.1 hNRb.2.2.2.2.2.1 hNRb.2.2.2.2.1
      hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1
    have h109_1' := h109_1 (by simpa [productOfIntegers, S, halpha] using hp1.2.2.2.2.2.2.2)
    have ho1_eq : out1 = crtFinish M Lb P (S true)
        (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
        (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-A.rowExp))) (pow2i (-B.rowExp)) (C 1).1 (C 1).2 := by
      simp [out1, productOfIntegers, S, halpha]
    rw [ho1_eq]; exact ⟨h109_1'.1, h109_1'.2.1⟩
  ·
    have hZ_eq : (alpha.val : ℂ) * ∑ k ∈ Finset.range K, atE k * btE k = (⟨Z0, Z1⟩ : ℂ) := by
      rw [hdot_eq, halpha_val]
      apply Complex.ext <;> simp only [Z0, Z1, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
    have hZ_norm : ‖(⟨Z0, Z1⟩ : ℂ)‖ ≤ |alpha.val| * ((A.norm.val + A.rest.val) * (B.norm.val + B.rest.val)) := by
      rw [← hZ_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hdot_norm (abs_nonneg _)
    cases hcx : cx
    ·
      have hN1_0 : N1 = 0 := by
        simp [N1, Rnd2aA.dotIntPart, Nb, Na, Rnd2aA.intEntry, Rnd2aA.intEntryConj, hcx]
      have hZ1_0 : Z1 = 0 := by simp [Z1, hN1_0]
      have hZ0_abs : |Z0| ≤ |alpha.val| * ((A.norm.val + A.rest.val) * (B.norm.val + B.rest.val)) := by
        simpa [hZ1_0] using (Complex.abs_re_le_norm (⟨Z0, Z1⟩ : ℂ)).trans hZ_norm
      have h0_bd : |(out0.outHi.val + out0.outLo.val) - ((C 0).1.val + (C 0).2.val + Z0)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |out0.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0| + |(C 0).1.val| + |(C 0).2.val|) := by
        have h := h109_0'.2.2.2.2.1; rw [← ho0_eq] at h
        have heq_add : sg * (2 : ℝ) ^ g * (N0 : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) + (C 0).1.val + (C 0).2.val =
            (C 0).1.val + (C 0).2.val + Z0 := by dsimp only [Z0]; ring
        rwa [heq_add] at h
      exact rnd110_real_bound out0.outHi.val out0.outLo.val (C 0).1.val (C 0).2.val Z0 alpha.val
        A.norm.val A.rest.val B.norm.val B.rest.val _ _ _ _ _ _
        hconst_u hconst_c hconst_z
        (add_nonneg h101A.2.1 h102A.2.2.2.1) (add_nonneg h101B.2.1 h102B.2.2.2.1)
        hZ0_abs (by rw [hZ_eq, hZ1_0]; rfl)
        (by simp [aE, bE, Rnd2aA.exactEntry, hRacx, hRbcx, hcx, Complex.im_sum])
        h0_bd hdot_err hp0.2.2.2.2.2.2.1 hEB_le
    ·
      have hp1 := hParts 1 (by simp [nParts, hcx])
      have h107_1 := h107.2 (by rw [hPcx, hcx])
      have h109_1 := rnd_109 M Lb P (S true) (fun l => ⌊(S true l).val⌋) N1
        (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
        (C 1).1 (C 1).2 sg g A.rowExp B.rowExp
        hOF hTests hPbits_lo (hN_le_pow.2 hcx) h107_1.1 (by rw [← hdot_pad1]; exact h107_1.2)
        hbound_ok.1 hbound_ok.2 hsg hg1 hg2
        hNRa.2.2.2.2.2.1 hNRa.2.2.2.2.1 hNRb.2.2.2.2.2.1 hNRb.2.2.2.2.1
        hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2.1
      have h109_1' := h109_1 (by simpa [productOfIntegers, S, halpha] using hp1.2.2.2.2.2.2.2)
      have ho1_eq : out1 = crtFinish M Lb P (S true)
          (M.mul_ru (M.mul_ru A.intNorm B.intNorm) (f64 (1 + (2 : ℝ) ^ (-40 : ℤ))))
          (M.mul_rn (f64 (sg * (2 : ℝ) ^ g)) (pow2i (-A.rowExp))) (pow2i (-B.rowExp)) (C 1).1 (C 1).2 := by
        simp [out1, productOfIntegers, S, halpha]
      have he0 : |(out0.outHi.val + out0.outLo.val) - ((C 0).1.val + (C 0).2.val + Z0)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |out0.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z0| + |(C 0).1.val| + |(C 0).2.val|) := by
        have h := h109_0'.2.2.2.2.1; rw [← ho0_eq] at h
        have heq_add : sg * (2 : ℝ) ^ g * (N0 : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) + (C 0).1.val + (C 0).2.val =
            (C 0).1.val + (C 0).2.val + Z0 := by dsimp only [Z0]; ring
        rwa [heq_add] at h
      have he1 : |(out1.outHi.val + out1.outLo.val) - ((C 1).1.val + (C 1).2.val + Z1)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |out1.outHi.val| +
          (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |Z1| + |(C 1).1.val| + |(C 1).2.val|) := by
        have h := h109_1'.2.2.2.2.1; rw [← ho1_eq] at h
        have heq_add : sg * (2 : ℝ) ^ g * (N1 : ℝ) * (2 : ℝ) ^ (-(A.rowExp + B.rowExp)) + (C 1).1.val + (C 1).2.val =
            (C 1).1.val + (C 1).2.val + Z1 := by dsimp only [Z1]; ring
        rwa [heq_add] at h
      exact rnd110_cplx_bound out0.outHi.val out0.outLo.val out1.outHi.val out1.outLo.val
        (C 0).1.val (C 0).2.val (C 1).1.val (C 1).2.val Z0 Z1 alpha.val
        A.norm.val A.rest.val B.norm.val B.rest.val _ _ _ _ _ _
        hconst_u hconst_c hconst_z
        (add_nonneg h101A.2.1 h102A.2.2.2.1) (add_nonneg h101B.2.1 h102B.2.2.2.1)
        hZ_eq hZ_norm he0 he1 hdot_err hp0.2.2.2.2.2.2.1 hp1.2.2.2.2.2.2.1 hEB_le

end NSOrbit
