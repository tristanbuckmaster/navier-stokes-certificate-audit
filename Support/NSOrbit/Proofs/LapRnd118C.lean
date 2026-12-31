import Mathlib
import NSOrbit.Statements.Rnd2aA

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit.LapRnd118C

lemma int_emod_modEq (a b : ℤ) : a % b ≡ a [ZMOD b] := by
  unfold Int.ModEq; simp

lemma mul_ceilDiv_bounds {a p : ℕ} (hp : 0 < p) :
    a ≤ p * ceilDiv a p ∧ p * ceilDiv a p ≤ a + p - 1 := by
  unfold ceilDiv
  have hmod := Nat.div_add_mod (a + p - 1) p
  have hrem := Nat.mod_lt (a + p - 1) hp
  exact ⟨by omega, by omega⟩

lemma umulhi_ceilDiv_eq_div {x p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (hx : x < 2 ^ 24) :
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

lemma int8_centredMod_spec {x p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (hx : x < 2 ^ 24) :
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

lemma byteOf_sum_eq {x : ℕ} (hx : x < 2 ^ 32) :
    ∑ y ∈ Finset.range 4, byteOf x y * 2 ^ (8 * y) = x := by
  have h : ∀ y, byteOf x y = x / 2 ^ (8 * y) % 256 := fun _ => rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h]
  omega

lemma byteOf_byteW (P : ModuliPlan) (m t y : ℕ) (hy : y < 4) (hp256 : P.modulus m ≤ 256)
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

lemma byteOf_byteWJ (P : ModuliPlan) (m t y : ℕ) (hy : y < 4) (hp256 : P.modulus m ≤ 256)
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

lemma modEq_finset_sum {ι : Type*} {d : ℤ} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD d]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD d] := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s')).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma dotBytes_bound_and_mod (P : ModuliPlan) (W m : ℕ) (x : ℕ → ℕ)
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

lemma words_mod_eq {W : ℕ} {N : ℤ} {re : ℕ → ℕ}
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

lemma emitResidues_spec (P : ModuliPlan) (W m : ℕ) (N N' : ℤ) (re im : ℕ → ℕ)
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

lemma min_sub_u32_eq_mod {r p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256) (hr : r < 2 * p) :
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

lemma residueLaunch_spec {p : ℕ} (hp2 : 2 ≤ p) (hp256 : p ≤ 256)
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

lemma residueSum_modularLaunches_spec {p K : ℕ} (x y : ℕ → ℤ)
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

lemma mul_ru_le_of_isFloat64 (M : ArithModel) {a b z : ℝ}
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

lemma complex_minkowski {a b c d : ℝ} :
    ‖(⟨a + b, c + d⟩ : ℂ)‖ ≤ ‖(⟨a, c⟩ : ℂ)‖ + ‖(⟨b, d⟩ : ℂ)‖ := by
  exact norm_add_le (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ)

lemma sqrt_pair_cs {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    |∑ k ∈ s, x k * y k| ≤
      Real.sqrt (∑ k ∈ s, x k ^ 2) * Real.sqrt (∑ k ∈ s, y k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s x y
  have hsq := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  exact hsq

lemma complex_dot_cs {ι : Type*} (s : Finset ι) (u v : ι → ℂ) (w : ι → ℝ)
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

lemma le_padded128 (n : ℕ) : n ≤ padded128 n := by
  unfold padded128 ceilDiv
  have hmod := Nat.div_add_mod (n + 128 - 1) 128
  have hrem : (n + 128 - 1) % 128 < 128 := Nat.mod_lt _ (by norm_num)
  omega

lemma rnd110_res_ok (P : ModuliPlan) (K padK : ℕ) (hK_le : K ≤ padK)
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

lemma rnd110_N_le_pow (K ba bb Pbits : ℕ) (hba_bb : ba + bb ≤ Pbits)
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

lemma rnd110_bound_ok (M : ArithModel) (aN bN : Float64Val) (ba bb Pbits : ℕ)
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

end NSOrbit.LapRnd118C
