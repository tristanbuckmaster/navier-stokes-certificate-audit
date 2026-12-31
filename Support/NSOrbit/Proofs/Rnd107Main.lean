import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit.Rnd107Main

private lemma isFloat64_int {n : ℤ} (hn : |n| ≤ (2 : ℤ) ^ 53 - 1) : IsFloat64 (n : ℝ) := by
  simpa using isFloat64_dyadic n 0 hn (by norm_num) (by norm_num)

private lemma isFloat64_nat {n : ℕ} (hn : n ≤ 2 ^ 53 - 1) : IsFloat64 (n : ℝ) := by
  have := isFloat64_int (n := (n : ℤ)) (by rw [abs_of_nonneg (Int.natCast_nonneg n)]; omega)
  simpa using this

private lemma roundRNVal_eq_self (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) :
    roundRNVal M.rn M.rn_mem x = .finite x hx := by
  have hrn : M.rn x = x := (rnd_01 M).1.2.2.1 x hx.1
  simp only [roundRNVal, hrn, dif_pos hx.2]

private lemma f64_nat_eq {n : ℕ} (hn : n ≤ 2 ^ 53 - 1) :
    f64 (n : ℝ) = .finite (n : ℝ) (isFloat64_nat hn) := dif_pos _

private lemma u32ToDouble_eq (M : ArithModel) {c : ℕ} (hc : c ≤ 2 ^ 52 - 1) :
    u32ToDouble M c = .finite (c : ℝ) (isFloat64_nat (by omega)) := by
  have h1 : IsFloat64 ((2 : ℝ) ^ (52 : ℕ) + (c : ℝ)) := by
    have := isFloat64_nat (n := 2 ^ 52 + c) (by omega)
    simpa [Nat.cast_add, Nat.cast_pow] using this |> fun h => by norm_num at h ⊢; exact h
  have h2 : IsFloat64 ((2 : ℝ) ^ (52 : ℕ)) := by
    have := isFloat64_nat (n := 2 ^ 52) (by omega)
    norm_num at this ⊢; exact this
  have hf1 : f64 ((2 : ℝ) ^ (52 : ℕ) + (c : ℝ)) = .finite _ h1 := dif_pos h1
  have hf2 : f64 ((2 : ℝ) ^ (52 : ℕ)) = .finite _ h2 := dif_pos h2
  unfold u32ToDouble
  rw [hf1, hf2, M.sub_rn_eq]
  change roundRNVal M.rn M.rn_mem (((2 : ℝ) ^ (52 : ℕ) + (c : ℝ)) + -((2 : ℝ) ^ (52 : ℕ))) = _
  rw [show ((2 : ℝ) ^ (52 : ℕ) + (c : ℝ)) + -((2 : ℝ) ^ (52 : ℕ)) = (c : ℝ) by ring]
  exact roundRNVal_eq_self M (isFloat64_nat (by omega))

private lemma modEq_int_of_coprime_exists {a p : ℕ} (hp : 0 < p) (hc : Nat.Coprime a p) :
    ∃ x : ℕ, x < p ∧ a * x % p = 1 % p := by
  have hbez := Nat.gcd_eq_gcd_ab a p
  rw [hc.gcd_eq_one] at hbez
  let u : ℤ := Nat.gcdA a p
  let x : ℕ := (u % (p : ℤ)).toNat
  have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hx_lt : x < p := by
    have h1 := Int.emod_lt_of_pos u hpz
    have h2 := Int.emod_nonneg u (ne_of_gt hpz)
    omega
  have hx_cast : (x : ℤ) = u % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg u (ne_of_gt hpz))
  have hzmod : ((a * x : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (p : ℤ)] := by
    calc ((a * x : ℕ) : ℤ) = (a : ℤ) * (u % (p : ℤ)) := by push_cast; rw [hx_cast]
      _ ≡ (a : ℤ) * u [ZMOD (p : ℤ)] := (Int.mod_modEq u p).mul_left (a : ℤ)
      _ ≡ (a : ℤ) * u + (p : ℤ) * Nat.gcdB a p [ZMOD (p : ℤ)] := by
          rw [Int.ModEq]; simp [Int.add_mul_emod_self_left]
      _ = 1 := by simp only [Nat.cast_one] at hbez; linarith [hbez]
  exact ⟨x, hx_lt, by exact_mod_cast hzmod⟩

private lemma invMod_spec {a p : ℕ} (hp : 0 < p) (hc : Nat.Coprime a p) :
    a * invMod a p % p = 1 % p := by
  obtain ⟨x, hx_lt, hx_eq⟩ := modEq_int_of_coprime_exists hp hc
  unfold invMod
  have hpred : (a * x % p == 1 % p) = true := by simp [hx_eq]
  cases hf : (List.range p).find? (fun y => a * y % p == 1 % p) with
  | none =>
    have hnone := List.find?_eq_none.mp hf x (List.mem_range.mpr hx_lt)
    simp [hpred] at hnone
  | some y =>
    have hsome := List.find?_some hf
    simp only [Option.getD_some]
    simpa using hsome

private lemma coprime_of_sq_add_one {j p : ℕ} (hj : (j * j + 1) % p = 0) :
    Nat.Coprime j p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd j p ∣ j := Nat.gcd_dvd_left j p
  have hd2 : Nat.gcd j p ∣ p := Nat.gcd_dvd_right j p
  have hd3 : p ∣ j * j + 1 := Nat.dvd_of_mod_eq_zero hj
  have hd4 : Nat.gcd j p ∣ j * j + 1 := hd2.trans hd3
  have hd5 : Nat.gcd j p ∣ j * j := dvd_mul_of_dvd_left hd1 j
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd5).mp hd4)

private lemma mod_list_getElem (P : ModuliPlan) {m : ℕ} (hm : m < P.nMod) :
    P.moduli[m]'hm = (P.modulus m, P.kind m) := by
  have hm' : m < P.moduli.length := hm
  simp only [ModuliPlan.modulus, ModuliPlan.kind, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hm', Option.getD_some, Prod.mk.eta]
  rfl

private lemma mod_mem (P : ModuliPlan) {m : ℕ} (hm : m < P.nMod) :
    (P.modulus m, P.kind m) ∈ P.moduli := by
  rw [← mod_list_getElem P hm]
  exact List.getElem_mem hm

private lemma product_eq_finset_prod (P : ModuliPlan) :
    P.product = ∏ m ∈ Finset.range P.nMod, P.modulus m := by
  unfold ModuliPlan.product ModuliPlan.nMod
  rw [Finset.prod_range, ← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hi' : i < P.nMod := by simpa [ModuliPlan.nMod] using hi2
    have h := congrArg Prod.fst (mod_list_getElem P hi')
    exact h

private lemma pairwise_coprime_moduli (P : ModuliPlan) (hT : P.Tests)
    {m n : ℕ} (hm : m < P.nMod) (hn : n < P.nMod) (hmn : m ≠ n) :
    Nat.Coprime (P.modulus m) (P.modulus n) := by
  have hp := hT.1
  have hlen : (P.moduli.map Prod.fst).length = P.nMod := by simp [ModuliPlan.nMod]
  have hgm : (P.moduli.map Prod.fst)[m]'(by omega) = P.modulus m := by
    simp only [List.getElem_map]; exact congrArg Prod.fst (mod_list_getElem P hm)
  have hgn : (P.moduli.map Prod.fst)[n]'(by omega) = P.modulus n := by
    simp only [List.getElem_map]; exact congrArg Prod.fst (mod_list_getElem P hn)
  rw [List.pairwise_iff_getElem] at hp
  rcases lt_or_gt_of_ne hmn with h | h
  · simpa [hgm, hgn] using hp m n (by omega) (by omega) h
  · simpa [hgm, hgn] using (hp n m (by omega) (by omega) h).symm

private lemma product_pos (P : ModuliPlan) (hK : P.KindsOK) : 0 < P.product := by
  rw [product_eq_finset_prod]
  apply Finset.prod_pos
  intro m hm
  have h := (hK _ (mod_mem P (Finset.mem_range.mp hm))).1
  omega

private lemma modulus_dvd_product (P : ModuliPlan) {m : ℕ} (hm : m < P.nMod) :
    P.modulus m ∣ P.product := by
  rw [product_eq_finset_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hm)

private lemma cofactor_eq_prod_erase (P : ModuliPlan) (hK : P.KindsOK)
    {m : ℕ} (hm : m < P.nMod) :
    P.product / P.modulus m = ∏ n ∈ (Finset.range P.nMod).erase m, P.modulus n := by
  have hp_pos : 0 < P.modulus m := by have := (hK _ (mod_mem P hm)).1; omega
  have hprod : P.modulus m * ∏ n ∈ (Finset.range P.nMod).erase m, P.modulus n = P.product := by
    rw [product_eq_finset_prod]
    exact Finset.mul_prod_erase (Finset.range P.nMod) P.modulus (Finset.mem_range.mpr hm)
  rw [← hprod, Nat.mul_div_cancel_left _ hp_pos]

private lemma cofactor_coprime (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    {m : ℕ} (hm : m < P.nMod) :
    Nat.Coprime (P.product / P.modulus m) (P.modulus m) := by
  rw [cofactor_eq_prod_erase P hK hm]
  refine Nat.Coprime.prod_left fun n hn => ?_
  have ⟨hnm, hnr⟩ := Finset.mem_erase.mp hn
  exact pairwise_coprime_moduli P hT (Finset.mem_range.mp hnr) hm hnm

private lemma modulus_dvd_cofactor (P : ModuliPlan) (hK : P.KindsOK)
    {m n : ℕ} (hm : m < P.nMod) (hn : n < P.nMod) (hmn : m ≠ n) :
    P.modulus n ∣ P.product / P.modulus m := by
  rw [cofactor_eq_prod_erase P hK hm]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_range.mpr hn⟩)

private lemma crtWeight_lt_product (P : ModuliPlan) (hK : P.KindsOK) (m : ℕ) (im : Bool) :
    P.crtWeight m im < P.product := by
  have hpos := product_pos P hK
  unfold ModuliPlan.crtWeight
  split_ifs <;> exact Nat.mod_lt _ hpos

private lemma crtWeight_mod_other (P : ModuliPlan) (hK : P.KindsOK)
    {m n : ℕ} (hm : m < P.nMod) (hn : n < P.nMod) (hmn : m ≠ n) (im : Bool) :
    ((P.crtWeight m im : ℕ) : ℤ) ≡ 0 [ZMOD (P.modulus n : ℤ)] := by
  have hdvd : P.modulus n ∣ P.product := modulus_dvd_product P hn
  have hdcof : P.modulus n ∣ P.product / P.modulus m := modulus_dvd_cofactor P hK hm hn hmn
  have hw_dvd : P.modulus n ∣ (P.product / P.modulus m) * invMod (P.product / P.modulus m) (P.modulus m) % P.product := by
    have h1 : P.modulus n ∣ (P.product / P.modulus m) * invMod (P.product / P.modulus m) (P.modulus m) :=
      dvd_mul_of_dvd_left hdcof _
    exact (Nat.dvd_mod_iff hdvd).mpr h1
  have hres : P.modulus n ∣ P.crtWeight m im := by
    unfold ModuliPlan.crtWeight
    dsimp only
    split_ifs
    · exact (Nat.dvd_mod_iff hdvd).mpr (dvd_mul_of_dvd_left hw_dvd _)
    · exact (Nat.dvd_mod_iff hdvd).mpr (dvd_mul_of_dvd_left hw_dvd _)
    · exact hw_dvd
  rw [Int.modEq_zero_iff_dvd]
  exact_mod_cast hres

private lemma crtWeight_base_mod_self (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    {m : ℕ} (hm : m < P.nMod) :
    (((P.product / P.modulus m) * invMod (P.product / P.modulus m) (P.modulus m) % P.product : ℕ) : ℤ) ≡
      1 [ZMOD (P.modulus m : ℤ)] := by
  have hp_ge2 : 2 ≤ P.modulus m := (hK _ (mod_mem P hm)).1
  have hdvd : (P.modulus m : ℤ) ∣ (P.product : ℤ) := by exact_mod_cast modulus_dvd_product P hm
  have hmod1 : ((P.product / P.modulus m * invMod (P.product / P.modulus m) (P.modulus m) % P.product : ℕ) : ℤ) ≡
      ((P.product / P.modulus m * invMod (P.product / P.modulus m) (P.modulus m) : ℕ) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
    rw [Int.ModEq, Int.natCast_emod]
    exact Int.emod_emod_of_dvd _ hdvd
  have hinv := invMod_spec (by omega) (cofactor_coprime P hT hK hm)
  have hmod2 : ((P.product / P.modulus m * invMod (P.product / P.modulus m) (P.modulus m) : ℕ) : ℤ) ≡
      1 [ZMOD (P.modulus m : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast hinv
  exact hmod1.trans hmod2

private lemma crtWeight_mod_self_ne1 (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    {m : ℕ} (hm : m < P.nMod) (hk1 : P.kind m ≠ 1) (im : Bool) :
    ((P.crtWeight m im : ℕ) : ℤ) ≡ 1 [ZMOD (P.modulus m : ℤ)] := by
  have : P.crtWeight m im =
      (P.product / P.modulus m) * invMod (P.product / P.modulus m) (P.modulus m) % P.product := by
    simp [ModuliPlan.crtWeight, hk1]
  rw [this]
  exact crtWeight_base_mod_self P hT hK hm

private lemma crtWeight_mod_self_kind1_re (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    {m : ℕ} (hm : m < P.nMod) (hk1 : P.kind m = 1) :
    2 * ((P.crtWeight m false : ℕ) : ℤ) ≡ 1 [ZMOD (P.modulus m : ℤ)] := by
  have hm_k := hK _ (mod_mem P hm)
  have hp_ge2 : 2 ≤ P.modulus m := hm_k.1
  have hp_odd : P.modulus m % 2 = 1 := (hm_k.2.2.2 hk1).1
  have hc2 : Nat.Coprime 2 (P.modulus m) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.gcd_eq_one
  have hdvd : (P.modulus m : ℤ) ∣ (P.product : ℤ) := by exact_mod_cast modulus_dvd_product P hm
  set w := (P.product / P.modulus m) * invMod (P.product / P.modulus m) (P.modulus m) % P.product
  have hw_eq : P.crtWeight m false = w * invMod 2 (P.modulus m) % P.product := by
    simp [ModuliPlan.crtWeight, hk1, w]
  have hw1 : (w : ℤ) ≡ 1 [ZMOD (P.modulus m : ℤ)] := crtWeight_base_mod_self P hT hK hm
  have hinv2 : (2 * invMod 2 (P.modulus m) : ℤ) ≡ 1 [ZMOD (P.modulus m : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast invMod_spec (by omega) hc2
  have hmodp : ((P.crtWeight m false : ℕ) : ℤ) ≡ (w : ℤ) * (invMod 2 (P.modulus m) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
    rw [hw_eq, Int.ModEq, Int.natCast_emod, Int.natCast_mul]
    exact Int.emod_emod_of_dvd _ hdvd
  calc 2 * ((P.crtWeight m false : ℕ) : ℤ)
      ≡ 2 * ((w : ℤ) * (invMod 2 (P.modulus m) : ℤ)) [ZMOD (P.modulus m : ℤ)] := hmodp.mul_left 2
    _ = (w : ℤ) * (2 * (invMod 2 (P.modulus m) : ℤ)) := by ring
    _ ≡ 1 * 1 [ZMOD (P.modulus m : ℤ)] := hw1.mul hinv2
    _ = 1 := by ring

private lemma crtWeight_mod_self_kind1_im (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    {m : ℕ} (hm : m < P.nMod) (hk1 : P.kind m = 1) :
    2 * (P.rootJ m : ℤ) * ((P.crtWeight m true : ℕ) : ℤ) ≡ 1 [ZMOD (P.modulus m : ℤ)] := by
  have hm_k := hK _ (mod_mem P hm)
  have hp_ge2 : 2 ≤ P.modulus m := hm_k.1
  have ⟨hp_odd, hj_sq⟩ := hm_k.2.2.2 hk1
  have hj_eq : P.rootJ m = squareRootOfMinusOne (P.modulus m) := by simp [ModuliPlan.rootJ, hk1]
  have hc2 : Nat.Coprime 2 (P.modulus m) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm.gcd_eq_one
  have hcj : Nat.Coprime (P.rootJ m) (P.modulus m) := by
    rw [hj_eq]; exact coprime_of_sq_add_one hj_sq
  have hc2j : Nat.Coprime (2 * P.rootJ m) (P.modulus m) := hc2.mul_left hcj
  have hdvd : (P.modulus m : ℤ) ∣ (P.product : ℤ) := by exact_mod_cast modulus_dvd_product P hm
  set w := (P.product / P.modulus m) * invMod (P.product / P.modulus m) (P.modulus m) % P.product
  have hw_eq : P.crtWeight m true = w * invMod (2 * P.rootJ m) (P.modulus m) % P.product := by
    simp [ModuliPlan.crtWeight, hk1, w]
  have hw1 : (w : ℤ) ≡ 1 [ZMOD (P.modulus m : ℤ)] := crtWeight_base_mod_self P hT hK hm
  have hinv2j : ((2 * (P.rootJ m : ℤ)) * (invMod (2 * P.rootJ m) (P.modulus m) : ℤ)) ≡ 1 [ZMOD (P.modulus m : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast invMod_spec (by omega) hc2j
  have hmodp : ((P.crtWeight m true : ℕ) : ℤ) ≡ (w : ℤ) * (invMod (2 * P.rootJ m) (P.modulus m) : ℤ) [ZMOD (P.modulus m : ℤ)] := by
    rw [hw_eq, Int.ModEq, Int.natCast_emod, Int.natCast_mul]
    exact Int.emod_emod_of_dvd _ hdvd
  calc 2 * (P.rootJ m : ℤ) * ((P.crtWeight m true : ℕ) : ℤ)
      ≡ 2 * (P.rootJ m : ℤ) * ((w : ℤ) * (invMod (2 * P.rootJ m) (P.modulus m) : ℤ)) [ZMOD (P.modulus m : ℤ)] :=
        hmodp.mul_left _
    _ = (w : ℤ) * ((2 * (P.rootJ m : ℤ)) * (invMod (2 * P.rootJ m) (P.modulus m) : ℤ)) := by ring
    _ ≡ 1 * 1 [ZMOD (P.modulus m : ℤ)] := hw1.mul hinv2j
    _ = 1 := by ring

private lemma sum_digit38_eq : ∀ (L w : ℕ), w < 2 ^ (38 * L) →
    ∑ l ∈ Finset.range L, digit38 w l * 2 ^ (38 * l) = w
  | 0, w, hw => by
    simp only [Nat.mul_zero, pow_zero, Finset.range_zero, Finset.sum_empty] at hw ⊢
    omega
  | L + 1, w, hw => by
    rw [Finset.sum_range_succ']
    have hd0 : digit38 w 0 * 2 ^ (38 * 0) = w % 2 ^ 38 := by
      simp [digit38]
    have hshift : ∀ l, digit38 w (l + 1) = digit38 (w / 2 ^ 38) l := by
      intro l
      simp only [digit38, show 38 * (l + 1) = 38 + 38 * l by omega, pow_add, Nat.div_div_eq_div_mul]
    have hsum : ∑ l ∈ Finset.range L, digit38 w (l + 1) * 2 ^ (38 * (l + 1)) =
        2 ^ 38 * ∑ l ∈ Finset.range L, digit38 (w / 2 ^ 38) l * 2 ^ (38 * l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [hshift l, show 38 * (l + 1) = 38 + 38 * l by omega, pow_add]
      ring
    have hw' : w / 2 ^ 38 < 2 ^ (38 * L) := by
      have : w < 2 ^ 38 * 2 ^ (38 * L) := by
        simpa [show 38 * (L + 1) = 38 + 38 * L by omega, pow_add] using hw
      exact Nat.div_lt_of_lt_mul this
    rw [hd0, hsum, sum_digit38_eq L (w / 2 ^ 38) hw']
    omega

private lemma product_lt_pow_digits (P : ModuliPlan) :
    P.product < 2 ^ (38 * P.nDigits) := by
  have h1 : P.product < 2 ^ Nat.size P.product := Nat.lt_size_self P.product
  have h2 : Nat.size P.product ≤ 38 * P.nDigits := by
    have hc : ceilDiv (Nat.size P.product) 38 ≤ P.nDigits := le_max_right _ _
    have hmul : Nat.size P.product ≤ 38 * ceilDiv (Nat.size P.product) 38 := by
      unfold ceilDiv; omega
    exact hmul.trans (Nat.mul_le_mul_left 38 hc)
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)

private lemma sum_moduli_bound_eq (P : ModuliPlan) :
    (P.moduli.map fun x => x.1 * (x.2 + 1)).sum =
      ∑ m ∈ Finset.range P.nMod, P.modulus m * (P.kind m + 1) := by
  rw [Finset.sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [ModuliPlan.nMod]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    have hi' : i < P.nMod := by simpa [ModuliPlan.nMod] using hi2
    have h := mod_list_getElem P hi'
    exact congrArg (fun x => x.1 * (x.2 + 1)) h

private lemma int_modEq_list_prod {a b : ℤ} : ∀ (ps : List ℕ),
    ps.Pairwise Nat.Coprime →
    (∀ p ∈ ps, a ≡ b [ZMOD (p : ℤ)]) →
    a ≡ b [ZMOD (ps.prod : ℤ)]
  | [], _, _ => by simp [Int.ModEq]
  | p :: ps, hpw, hall => by
    have ⟨hp_all, hps_pw⟩ := List.pairwise_cons.mp hpw
    have ha : a ≡ b [ZMOD (p : ℤ)] := hall p (List.mem_cons_self ..)
    have hb : a ≡ b [ZMOD (ps.prod : ℤ)] :=
      int_modEq_list_prod ps hps_pw (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    have hcop : Nat.Coprime p ps.prod := Nat.coprime_list_prod_right_iff.mpr hp_all
    rw [List.prod_cons, Nat.cast_mul]
    exact (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hcop)).mp ⟨ha, hb⟩

private lemma channelFactor_le (P : ModuliPlan) (hK : P.KindsOK)
    (res : ℕ → ℕ → ℕ)
    (hres : ∀ m < P.nMod,
      let p := P.modulus m
      if P.cplx = false then res m 0 < p
      else if P.kind m = 1 then res m 0 < p ∧ res m 1 < p
      else res m 0 < p ∧ res m 1 < p ∧ res m 2 < p)
    {m : ℕ} (hm : m < P.nMod) (im : Bool) :
    channelFactor P res m im ≤ P.modulus m * (P.kind m + 1) - 1 := by
  have hm_k := hK _ (mod_mem P hm)
  dsimp only at hm_k
  have hp_ge2 : 2 ≤ P.modulus m := hm_k.1
  have hr := hres m hm
  unfold channelFactor
  dsimp only at hr ⊢
  cases hcx : P.cplx
  · have hk0 : P.kind m = 0 := hm_k.2.1 hcx
    simp only [hcx, if_true] at hr ⊢
    rw [hk0]; omega
  · have hkc := hm_k.2.2.1 hcx
    simp only [hcx, Bool.true_eq_false, if_false] at hr ⊢
    rcases hkc with hk1 | hk2
    · simp only [hk1, show (1 : ℕ) ≠ 2 by norm_num, if_true, if_false] at hr ⊢
      cases im <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega
    · simp only [hk2, show (2 : ℕ) ≠ 1 by norm_num, if_true, if_false] at hr ⊢
      cases im <;> simp only [Bool.false_eq_true, if_true, if_false] <;> omega

private lemma accumulateDigits_foldl (M : ArithModel) (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    (res : ℕ → ℕ → ℕ)
    (hres_lt : ∀ m < P.nMod,
      let p := P.modulus m
      if P.cplx = false then res m 0 < p
      else if P.kind m = 1 then res m 0 < p ∧ res m 1 < p
      else res m 0 < p ∧ res m 1 < p ∧ res m 2 < p)
    (im : Bool) (l : ℕ) :
    ∀ k ≤ P.nMod,
      let Sk := ∑ m ∈ Finset.range k, channelFactor P res m im * digit38 (P.crtWeight m im) l
      Sk ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) ∧
      ∃ hfin : IsFloat64 (Sk : ℝ),
        (List.range k).foldl
          (fun S m => M.fma_rn (u32ToDouble M (channelFactor P res m im)) (P.crtDigit m im l) S)
          float64Zero = .finite (Sk : ℝ) hfin
  | 0, _ => by
    refine ⟨by simp, ?_⟩
    exact ⟨isFloat64_nat (by norm_num), by simp [float64Zero]⟩
  | k + 1, hk => by
    have hk' : k < P.nMod := by omega
    obtain ⟨hSk_le, hSk_fin, hfold⟩ :=
      accumulateDigits_foldl M P hT hK res hres_lt im l k (by omega)
    have hsum_le : ∑ m ∈ Finset.range (k + 1), P.modulus m * (P.kind m + 1) ≤ 2 ^ 15 - 1 := by
      have h1 : ∑ m ∈ Finset.range (k + 1), P.modulus m * (P.kind m + 1) ≤
          ∑ m ∈ Finset.range P.nMod, P.modulus m * (P.kind m + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hk)
      have h2 := hT.2.2.2.2.1
      rw [sum_moduli_bound_eq] at h2
      omega
    have hSk1_le : (∑ m ∈ Finset.range (k + 1), channelFactor P res m im * digit38 (P.crtWeight m im) l) ≤
        (2 ^ 15 - 1) * (2 ^ 38 - 1) := by
      calc ∑ m ∈ Finset.range (k + 1), channelFactor P res m im * digit38 (P.crtWeight m im) l
          ≤ ∑ m ∈ Finset.range (k + 1), (P.modulus m * (P.kind m + 1)) * (2 ^ 38 - 1) := by
            apply Finset.sum_le_sum
            intro m hm
            have hcf := channelFactor_le P hK res hres_lt (m := m) (by have := Finset.mem_range.mp hm; omega) im
            have hd_lt : digit38 (P.crtWeight m im) l < 2 ^ 38 := Nat.mod_lt _ (by norm_num)
            have hcf' : channelFactor P res m im ≤ P.modulus m * (P.kind m + 1) :=
              hcf.trans (Nat.sub_le _ _)
            exact Nat.mul_le_mul hcf' (by omega)
        _ = (∑ m ∈ Finset.range (k + 1), P.modulus m * (P.kind m + 1)) * (2 ^ 38 - 1) := by
            rw [← Finset.sum_mul]
        _ ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) := Nat.mul_le_mul_right _ hsum_le
    have hcf_le : channelFactor P res k im ≤ 2 ^ 52 - 1 := by
      have h1 := channelFactor_le P hK res hres_lt hk' im
      have h2 : P.modulus k * (P.kind k + 1) ≤ ∑ m ∈ Finset.range (k + 1), P.modulus m * (P.kind m + 1) :=
        Finset.single_le_sum (f := fun m => P.modulus m * (P.kind m + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      omega
    have hd_le : digit38 (P.crtWeight k im) l ≤ 2 ^ 53 - 1 := by
      have := Nat.mod_lt (P.crtWeight k im / 2 ^ (38 * l)) (by norm_num : 0 < 2 ^ 38)
      unfold digit38; omega
    have hSk1_f64 : IsFloat64 ((∑ m ∈ Finset.range (k + 1), channelFactor P res m im * digit38 (P.crtWeight m im) l : ℕ) : ℝ) :=
      isFloat64_nat (by omega)
    refine ⟨hSk1_le, hSk1_f64, ?_⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hfold]
    rw [u32ToDouble_eq M hcf_le]
    unfold ModuliPlan.crtDigit
    rw [f64_nat_eq hd_le, M.fma_rn_eq]
    change roundRNVal M.rn M.rn_mem
      ((channelFactor P res k im : ℝ) * (digit38 (P.crtWeight k im) l : ℝ) +
       ((∑ m ∈ Finset.range k, channelFactor P res m im * digit38 (P.crtWeight m im) l : ℕ) : ℝ)) = _
    have hcast :
        (channelFactor P res k im : ℝ) * (digit38 (P.crtWeight k im) l : ℝ) +
          ((∑ m ∈ Finset.range k, channelFactor P res m im * digit38 (P.crtWeight m im) l : ℕ) : ℝ) =
        ((∑ m ∈ Finset.range (k + 1), channelFactor P res m im * digit38 (P.crtWeight m im) l : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ]; push_cast; ring
    rw [hcast]
    exact roundRNVal_eq_self M hSk1_f64

private lemma term_mod_self (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    (K : ℕ) (N N' : ℕ → ℤ × ℤ) (res : ℕ → ℕ → ℕ)
    (hreal : P.cplx = false → ∀ k < K, (N k).2 = 0 ∧ (N' k).2 = 0)
    (hres : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let reN := Rnd2aA.dotIntPart K N N' false
      let imN := Rnd2aA.dotIntPart K N N' true
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ reN [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ reN + j * imN [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ reN - j * imN [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (N k).1 * (N' k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (N k).2 * (N' k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡
            (∑ k ∈ Finset.range K, ((N k).1 + (N k).2) * ((N' k).1 + (N' k).2)) [ZMOD (p : ℤ)])
    {m : ℕ} (hm : m < P.nMod) (im : Bool) (him : P.cplx = false → im = false) :
    (channelFactor P res m im : ℤ) * (P.crtWeight m im : ℤ) ≡
      Rnd2aA.dotIntPart K N N' im [ZMOD (P.modulus m : ℤ)] := by
  have hm_k := hK _ (mod_mem P hm)
  dsimp only at hm_k
  have hr := hres m hm
  cases hcx : P.cplx
  · have himf : im = false := him hcx
    subst himf
    have hk0 : P.kind m = 0 := hm_k.2.1 hcx
    simp only [hcx, if_true] at hr
    have hcf : channelFactor P res m false = res m 0 := by simp [channelFactor, hcx]
    have hw := crtWeight_mod_self_ne1 P hT hK hm (by omega) false
    rw [hcf]
    calc (res m 0 : ℤ) * (P.crtWeight m false : ℤ)
        ≡ Rnd2aA.dotIntPart K N N' false * 1 [ZMOD (P.modulus m : ℤ)] := hr.2.mul hw
      _ = Rnd2aA.dotIntPart K N N' false := mul_one _
  · have hkc := hm_k.2.2.1 hcx
    simp only [hcx, Bool.true_eq_false, if_false] at hr
    rcases hkc with hk1 | hk2
    · simp only [hk1, if_true] at hr
      obtain ⟨hr0_lt, hr1_lt, hr0, hr1⟩ := hr
      cases im
      · have hcf : (channelFactor P res m false : ℤ) = (res m 0 : ℤ) + (res m 1 : ℤ) := by
          simp [channelFactor, hcx, hk1]
        have hw := crtWeight_mod_self_kind1_re P hT hK hm hk1
        rw [hcf]
        have hsum : (res m 0 : ℤ) + (res m 1 : ℤ) ≡ 2 * Rnd2aA.dotIntPart K N N' false [ZMOD (P.modulus m : ℤ)] := by
          calc (res m 0 : ℤ) + (res m 1 : ℤ)
              ≡ (Rnd2aA.dotIntPart K N N' false + (P.rootJ m : ℤ) * Rnd2aA.dotIntPart K N N' true) +
                (Rnd2aA.dotIntPart K N N' false - (P.rootJ m : ℤ) * Rnd2aA.dotIntPart K N N' true) [ZMOD (P.modulus m : ℤ)] :=
                hr0.add hr1
            _ = 2 * Rnd2aA.dotIntPart K N N' false := by ring
        calc ((res m 0 : ℤ) + (res m 1 : ℤ)) * (P.crtWeight m false : ℤ)
            ≡ (2 * Rnd2aA.dotIntPart K N N' false) * (P.crtWeight m false : ℤ) [ZMOD (P.modulus m : ℤ)] :=
              hsum.mul_right _
          _ = Rnd2aA.dotIntPart K N N' false * (2 * (P.crtWeight m false : ℤ)) := by ring
          _ ≡ Rnd2aA.dotIntPart K N N' false * 1 [ZMOD (P.modulus m : ℤ)] := hw.mul_left _
          _ = Rnd2aA.dotIntPart K N N' false := mul_one _
      · have hcf : (channelFactor P res m true : ℤ) = (res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ) := by
          have : channelFactor P res m true = res m 0 + P.modulus m - res m 1 := by
            simp [channelFactor, hcx, hk1]
          rw [this]; omega
        have hw := crtWeight_mod_self_kind1_im P hT hK hm hk1
        rw [hcf]
        have hdiff : (res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ) ≡
            2 * (P.rootJ m : ℤ) * Rnd2aA.dotIntPart K N N' true [ZMOD (P.modulus m : ℤ)] := by
          have h1 : (res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ) ≡
              (res m 0 : ℤ) - (res m 1 : ℤ) [ZMOD (P.modulus m : ℤ)] := by
            rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
          have h2 : (res m 0 : ℤ) - (res m 1 : ℤ) ≡
              (Rnd2aA.dotIntPart K N N' false + (P.rootJ m : ℤ) * Rnd2aA.dotIntPart K N N' true) -
              (Rnd2aA.dotIntPart K N N' false - (P.rootJ m : ℤ) * Rnd2aA.dotIntPart K N N' true) [ZMOD (P.modulus m : ℤ)] :=
            hr0.sub hr1
          calc (res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ)
              ≡ (res m 0 : ℤ) - (res m 1 : ℤ) [ZMOD (P.modulus m : ℤ)] := h1
            _ ≡ _ [ZMOD (P.modulus m : ℤ)] := h2
            _ = 2 * (P.rootJ m : ℤ) * Rnd2aA.dotIntPart K N N' true := by ring
        calc ((res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ)) * (P.crtWeight m true : ℤ)
            ≡ (2 * (P.rootJ m : ℤ) * Rnd2aA.dotIntPart K N N' true) * (P.crtWeight m true : ℤ) [ZMOD (P.modulus m : ℤ)] :=
              hdiff.mul_right _
          _ = Rnd2aA.dotIntPart K N N' true * (2 * (P.rootJ m : ℤ) * (P.crtWeight m true : ℤ)) := by ring
          _ ≡ Rnd2aA.dotIntPart K N N' true * 1 [ZMOD (P.modulus m : ℤ)] := hw.mul_left _
          _ = Rnd2aA.dotIntPart K N N' true := mul_one _
    · simp only [hk2, show (2 : ℕ) ≠ 1 by norm_num, if_false] at hr
      obtain ⟨hr0_lt, hr1_lt, hr2_lt, hr0, hr1, hr2⟩ := hr
      have hw := crtWeight_mod_self_ne1 P hT hK hm (by omega)
      cases im
      · have hcf : (channelFactor P res m false : ℤ) = (res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ) := by
          have : channelFactor P res m false = res m 0 + P.modulus m - res m 1 := by
            simp [channelFactor, hcx, hk2]
          rw [this]; omega
        rw [hcf]
        have h1 : (res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ) ≡
            (res m 0 : ℤ) - (res m 1 : ℤ) [ZMOD (P.modulus m : ℤ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
        have hre : (∑ k ∈ Finset.range K, (N k).1 * (N' k).1) - (∑ k ∈ Finset.range K, (N k).2 * (N' k).2) =
            Rnd2aA.dotIntPart K N N' false := by
          simp [Rnd2aA.dotIntPart, ← Finset.sum_sub_distrib]
        calc ((res m 0 : ℤ) + (P.modulus m : ℤ) - (res m 1 : ℤ)) * (P.crtWeight m false : ℤ)
            ≡ ((res m 0 : ℤ) - (res m 1 : ℤ)) * (P.crtWeight m false : ℤ) [ZMOD (P.modulus m : ℤ)] := h1.mul_right _
          _ ≡ Rnd2aA.dotIntPart K N N' false * 1 [ZMOD (P.modulus m : ℤ)] := by
              rw [← hre]; exact (hr0.sub hr1).mul (hw false)
          _ = Rnd2aA.dotIntPart K N N' false := mul_one _
      · have hcf : (channelFactor P res m true : ℤ) =
            (res m 2 : ℤ) + 2 * (P.modulus m : ℤ) - (res m 0 : ℤ) - (res m 1 : ℤ) := by
          have : channelFactor P res m true = res m 2 + 2 * P.modulus m - res m 0 - res m 1 := by
            simp [channelFactor, hcx, hk2]
          rw [this]; omega
        rw [hcf]
        have h1 : (res m 2 : ℤ) + 2 * (P.modulus m : ℤ) - (res m 0 : ℤ) - (res m 1 : ℤ) ≡
            (res m 2 : ℤ) - (res m 0 : ℤ) - (res m 1 : ℤ) [ZMOD (P.modulus m : ℤ)] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-2, by ring⟩
        have him_eq : (∑ k ∈ Finset.range K, ((N k).1 + (N k).2) * ((N' k).1 + (N' k).2)) -
            (∑ k ∈ Finset.range K, (N k).1 * (N' k).1) -
            (∑ k ∈ Finset.range K, (N k).2 * (N' k).2) = Rnd2aA.dotIntPart K N N' true := by
          simp only [Rnd2aA.dotIntPart, if_true, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        calc ((res m 2 : ℤ) + 2 * (P.modulus m : ℤ) - (res m 0 : ℤ) - (res m 1 : ℤ)) * (P.crtWeight m true : ℤ)
            ≡ ((res m 2 : ℤ) - (res m 0 : ℤ) - (res m 1 : ℤ)) * (P.crtWeight m true : ℤ) [ZMOD (P.modulus m : ℤ)] :=
              h1.mul_right _
          _ ≡ Rnd2aA.dotIntPart K N N' true * 1 [ZMOD (P.modulus m : ℤ)] := by
              rw [← him_eq]; exact ((hr2.sub hr0).sub hr1).mul (hw true)
          _ = Rnd2aA.dotIntPart K N N' true := mul_one _

private lemma prove_part (M : ArithModel) (P : ModuliPlan) (hT : P.Tests) (hK : P.KindsOK)
    (K : ℕ) (N N' : ℕ → ℤ × ℤ) (res : ℕ → ℕ → ℕ)
    (hreal : P.cplx = false → ∀ k < K, (N k).2 = 0 ∧ (N' k).2 = 0)
    (hres : ∀ m < P.nMod,
      let p := P.modulus m
      let j : ℤ := P.rootJ m
      let reN := Rnd2aA.dotIntPart K N N' false
      let imN := Rnd2aA.dotIntPart K N N' true
      if P.cplx = false then
        res m 0 < p ∧ (res m 0 : ℤ) ≡ reN [ZMOD (p : ℤ)]
      else if P.kind m = 1 then
        res m 0 < p ∧ res m 1 < p ∧
          (res m 0 : ℤ) ≡ reN + j * imN [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ reN - j * imN [ZMOD (p : ℤ)]
      else
        res m 0 < p ∧ res m 1 < p ∧ res m 2 < p ∧
          (res m 0 : ℤ) ≡ (∑ k ∈ Finset.range K, (N k).1 * (N' k).1) [ZMOD (p : ℤ)] ∧
          (res m 1 : ℤ) ≡ (∑ k ∈ Finset.range K, (N k).2 * (N' k).2) [ZMOD (p : ℤ)] ∧
          (res m 2 : ℤ) ≡
            (∑ k ∈ Finset.range K, ((N k).1 + (N k).2) * ((N' k).1 + (N' k).2)) [ZMOD (p : ℤ)])
    (im : Bool) (him : P.cplx = false → im = false) :
    let S := accumulateDigits M P res
    (∀ l < P.nDigits,
      (S im l).IsFin ∧ (S im l).val = (⌊(S im l).val⌋ : ℝ) ∧
        0 ≤ ⌊(S im l).val⌋ ∧
        ⌊(S im l).val⌋ ≤ ((2 : ℤ) ^ 15 - 1) * ((2 : ℤ) ^ 38 - 1)) ∧
    (∑ l ∈ Finset.range P.nDigits, ⌊(S im l).val⌋ * (2 : ℤ) ^ (38 * l)) ≡
      Rnd2aA.dotIntPart K N N' im [ZMOD (P.product : ℤ)] := by
  have hres_lt : ∀ m < P.nMod,
      let p := P.modulus m
      if P.cplx = false then res m 0 < p
      else if P.kind m = 1 then res m 0 < p ∧ res m 1 < p
      else res m 0 < p ∧ res m 1 < p ∧ res m 2 < p := by
    intro m hm
    have h := hres m hm
    cases hcx : P.cplx
    · simp only [hcx, if_true] at h ⊢; exact h.1
    · simp only [hcx, Bool.true_eq_false, if_false] at h ⊢
      split_ifs at h ⊢
      · exact ⟨h.1, h.2.1⟩
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
  let Snat : ℕ → ℕ := fun l =>
    ∑ m ∈ Finset.range P.nMod, channelFactor P res m im * digit38 (P.crtWeight m im) l
  have hdigit : ∀ l,
      Snat l ≤ (2 ^ 15 - 1) * (2 ^ 38 - 1) ∧
      (accumulateDigits M P res im l).IsFin ∧
      ⌊(accumulateDigits M P res im l).val⌋ = (Snat l : ℤ) ∧
      (accumulateDigits M P res im l).val = ((Snat l : ℤ) : ℝ) := by
    intro l
    obtain ⟨hSle, hSfin, hfold⟩ := accumulateDigits_foldl M P hT hK res hres_lt im l P.nMod le_rfl
    have heq : accumulateDigits M P res im l = .finite (Snat l : ℝ) hSfin := hfold
    refine ⟨hSle, ?_, ?_, ?_⟩
    · rw [heq]; trivial
    · rw [heq]; simp [Float64Val.val]
    · rw [heq]; simp [Float64Val.val]
  refine ⟨?_, ?_⟩
  · intro l _
    obtain ⟨hSle, hfin, hfl, hval⟩ := hdigit l
    refine ⟨hfin, ?_, by rw [hfl]; omega, ?_⟩
    · rw [hfl, hval]
    · rw [hfl]
      exact (Int.ofNat_le.mpr hSle).trans (by norm_num)
  · have hsum_eq :
        ∑ l ∈ Finset.range P.nDigits, ⌊(accumulateDigits M P res im l).val⌋ * (2 : ℤ) ^ (38 * l) =
        ∑ m ∈ Finset.range P.nMod, (channelFactor P res m im : ℤ) * (P.crtWeight m im : ℤ) := by
      calc ∑ l ∈ Finset.range P.nDigits, ⌊(accumulateDigits M P res im l).val⌋ * (2 : ℤ) ^ (38 * l)
          = ∑ l ∈ Finset.range P.nDigits, (Snat l : ℤ) * (2 : ℤ) ^ (38 * l) := by
            apply Finset.sum_congr rfl; intro l _; rw [(hdigit l).2.2.1]
        _ = ∑ l ∈ Finset.range P.nDigits, ∑ m ∈ Finset.range P.nMod,
              ((channelFactor P res m im : ℤ) * ((digit38 (P.crtWeight m im) l : ℤ) * (2 : ℤ) ^ (38 * l))) := by
            apply Finset.sum_congr rfl; intro l _
            dsimp only [Snat]; push_cast; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m _; ring
        _ = ∑ m ∈ Finset.range P.nMod, ∑ l ∈ Finset.range P.nDigits,
              ((channelFactor P res m im : ℤ) * ((digit38 (P.crtWeight m im) l : ℤ) * (2 : ℤ) ^ (38 * l))) :=
            Finset.sum_comm
        _ = ∑ m ∈ Finset.range P.nMod, (channelFactor P res m im : ℤ) * (P.crtWeight m im : ℤ) := by
            apply Finset.sum_congr rfl; intro m _
            rw [← Finset.mul_sum]
            have hw_lt : P.crtWeight m im < 2 ^ (38 * P.nDigits) :=
              (crtWeight_lt_product P hK m im).trans (product_lt_pow_digits P)
            have hrec := sum_digit38_eq P.nDigits (P.crtWeight m im) hw_lt
            congr 1
            exact_mod_cast hrec
    rw [hsum_eq]
    unfold ModuliPlan.product
    apply int_modEq_list_prod (P.moduli.map Prod.fst) hT.1
    intro p hp
    obtain ⟨pair, hpair, hp_eq⟩ := List.mem_map.mp hp
    obtain ⟨n, hn, hgn⟩ := List.getElem_of_mem hpair
    have hpn : p = P.modulus n := by
      rw [← hp_eq, ← hgn, mod_list_getElem P hn]
    rw [hpn]
    have hmem : n ∈ Finset.range P.nMod := Finset.mem_range.mpr hn
    have hsingle :
        ∑ m ∈ Finset.range P.nMod, (channelFactor P res m im : ℤ) * (P.crtWeight m im : ℤ) ≡
        (channelFactor P res n im : ℤ) * (P.crtWeight n im : ℤ) [ZMOD (P.modulus n : ℤ)] := by
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ m ∈ (Finset.range P.nMod).erase n,
          (channelFactor P res m im : ℤ) * (P.crtWeight m im : ℤ) ≡
          ∑ _m ∈ (Finset.range P.nMod).erase n, (0 : ℤ) [ZMOD (P.modulus n : ℤ)] := by
        apply Int.ModEq.sum
        intro m hm
        have ⟨hmn, hmr⟩ := Finset.mem_erase.mp hm
        have hw0 := crtWeight_mod_other P hK (Finset.mem_range.mp hmr) hn hmn im
        simpa using hw0.mul_left (channelFactor P res m im : ℤ)
      rw [Finset.sum_const_zero] at hrest
      simpa using (Int.ModEq.refl (a := (channelFactor P res n im : ℤ) * (P.crtWeight n im : ℤ))).add hrest
    exact hsingle.trans (term_mod_self P hT hK K N N' res hreal hres hn im him)

end NSOrbit.Rnd107Main

namespace NSOrbit

theorem rnd_107 : RND_107 := by
  intro M P K N N' res hT hK hreal hres
  exact ⟨Rnd107Main.prove_part M P hT hK K N N' res hreal hres false (fun _ => rfl),
    fun hcx => Rnd107Main.prove_part M P hT hK K N N' res hreal hres true (fun hf => by rw [hcx] at hf; cases hf)⟩

end NSOrbit
