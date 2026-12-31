import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd141Aux
import NSOrbit.Proofs.Rnd205Main

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs

namespace NSOrbit.LapRnd121Float

open NSOrbit.Rnd141Aux

lemma u_pos : (0 : ℝ) < u := by unfold u; positivity

lemma u_le : u ≤ 1 / 1000000 := by unfold u; norm_num

lemma add_lo (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (h : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ NonNegOrInf (M.add_rn a b) ∧ 0 ≤ (M.add_rn a b).val ∧
      (1 - u) * (a.val + b.val) ≤ (M.add_rn a b).val := by
  have hab := isFin_add_rn_args h
  have han : 0 ≤ a.val := ha.2 hab.1
  have hbn : 0 ≤ b.val := hb.2 hab.2
  have h1 := Rnd141Aux.add_rn_lo M hab.1 hab.2 h han hbn
  exact ⟨hab.1, hab.2, nonNegOrInf_add_rn M ha hb, h1.1, h1.2⟩

lemma mul_lo (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (h : (M.mul_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ NonNegOrInf (M.mul_rn a b) ∧ 0 ≤ (M.mul_rn a b).val ∧
      (1 - u) * (a.val * b.val) - (2 : ℝ) ^ (-1075 : ℤ) ≤ (M.mul_rn a b).val := by
  have hab := isFin_mul_rn_args h
  have han : 0 ≤ a.val := ha.2 hab.1
  have hbn : 0 ≤ b.val := hb.2 hab.2
  have hv := Rnd205Main.mul_rn_val M hab.1 hab.2 h
  have hN := nonNegOrInf_mul_rn M ha hb
  refine ⟨hab.1, hab.2, hN, hN.2 h, ?_⟩
  rw [hv]
  exact rn_lo_any M (mul_nonneg han hbn)

lemma mul_lo_normal (M : ArithModel) {a b : Float64Val} (ha : NonNegOrInf a) (hb : NonNegOrInf b)
    (h : (M.mul_rn a b).IsFin)
    (hn : a.val * b.val = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ a.val * b.val) :
    (1 - u) * (a.val * b.val) ≤ (M.mul_rn a b).val := by
  have hab := isFin_mul_rn_args h
  have hv := Rnd205Main.mul_rn_val M hab.1 hab.2 h
  rw [hv]
  rcases hn with h0 | h1
  · rw [h0, mul_zero, Rnd205Main.rn_zero]
  · have hpos : 0 ≤ a.val * b.val := le_trans (by positivity) h1
    have herr := Rnd205Main.rn_rel_err_of_ge M (x := a.val * b.val) (by rwa [abs_of_nonneg hpos])
    rw [abs_of_nonneg hpos] at herr
    linarith [(abs_le.mp herr).1]

lemma mul_exact (M : ArithModel) {x y : ℝ} (hx : IsFloat64 x) (hy : IsFloat64 y)
    (hxy : IsFloat64 (x * y)) :
    M.mul_rn (.finite x hx) (.finite y hy) = .finite (x * y) hxy := by
  rw [M.mul_rn_eq]
  have h : M.rn (x * y) = x * y := Rnd141Aux.rn_exact M hxy.1
  have h2 : |M.rn (x * y)| ≤ omegaMax := by rw [h]; exact hxy.2
  show roundRNVal M.rn M.rn_mem (x * y) = _
  unfold roundRNVal
  rw [dif_pos h2]
  congr 1

lemma isFloat64_nat {n : ℕ} (hn : n ≤ 2 ^ 52) : IsFloat64 (n : ℝ) := by
  have h := isFloat64_dyadic (n : ℤ) 0 (by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) ≤ (2 : ℤ) ^ 52 := by exact_mod_cast hn
    omega) (by norm_num) (by norm_num)
  simpa using h

lemma lit_nat (M : ArithModel) {n : ℕ} (hn : n ≤ 2 ^ 52) :
    lit M (n : ℝ) = .finite (n : ℝ) (isFloat64_nat hn) := by
  unfold lit roundRNVal
  have h : M.rn (n : ℝ) = n := Rnd141Aux.rn_exact M (isFloat64_nat hn).1
  have h2 : |M.rn (n : ℝ)| ≤ omegaMax := by rw [h]; exact (isFloat64_nat hn).2
  rw [dif_pos h2]
  congr 1

lemma isFloat64_nat_mul_zpow {n : ℕ} (hn : n ≤ 2 ^ 52) {e : ℤ} (h1 : -1074 ≤ e) (h2 : e ≤ 970) :
    IsFloat64 ((2 : ℝ) ^ e * (n : ℝ)) := by
  have h := isFloat64_dyadic (n : ℤ) e (by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) ≤ (2 : ℤ) ^ 52 := by exact_mod_cast hn
    omega) h1 h2
  rw [mul_comm]
  simpa using h

lemma mul_pow_lit (M : ArithModel) {n : ℕ} (hn : n ≤ 2 ^ 52) :
    M.mul_rn (f64 ((2 : ℝ) ^ (-104 : ℤ))) (lit M (n : ℝ)) =
      .finite ((2 : ℝ) ^ (-104 : ℤ) * (n : ℝ))
        (isFloat64_nat_mul_zpow hn (by norm_num) (by norm_num)) := by
  have h104 : IsFloat64 ((2 : ℝ) ^ (-104 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow (-104) (by norm_num) (by norm_num)
  have e1 : f64 ((2 : ℝ) ^ (-104 : ℤ)) = .finite _ h104 := dif_pos h104
  rw [e1, lit_nat M hn]
  exact mul_exact M h104 (isFloat64_nat hn) _

lemma exactPow2_val {e : ℤ} (hlo : -1074 ≤ e) (hhi : e ≤ 1023) :
    (Rnd2aDefs.exactPow2 e).IsFin ∧ (Rnd2aDefs.exactPow2 e).val = (2 : ℝ) ^ e := by
  have hmem : IsFloat64 ((2 : ℝ) ^ e) := RoundingBallsAux.isFloat64_zpow e hlo hhi
  unfold Rnd2aDefs.exactPow2
  rw [if_neg (by omega : ¬ (1023 < e)), if_pos hlo]
  unfold f64
  rw [dif_pos hmem]
  exact ⟨trivial, rfl⟩

lemma cardSum_lo (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (site n : ℕ)
    (x : ℕ → Float64Val) (hx : ∀ j < n, NonNegOrInf (x j)) (h : (cardSum Lb site n x).IsFin) :
    (∀ j < n, (x j).IsFin ∧ 0 ≤ (x j).val) ∧ NonNegOrInf (cardSum Lb site n x) ∧
      (1 - u) ^ n * ∑ j ∈ Finset.range n, (x j).val ≤ (cardSum Lb site n x).val := by
  unfold Rnd2aDefs.cardSum at h ⊢
  by_cases hn : 0 < n
  · rw [dif_pos hn] at h ⊢
    have ht := hO.out6_torch_numpy.2.2.2.1 site n hn (fun i : Fin n => x i)
    obtain ⟨T, hperm, hT⟩ := ht
    rw [hT] at h ⊢
    have hl : ∀ v ∈ T.leafVals, NonNegOrInf v := by
      intro v hv
      have hv' := hperm.mem_iff.mp hv
      rw [List.mem_ofFn] at hv'
      obtain ⟨j, rfl⟩ := hv'
      exact hx j j.2
    obtain ⟨hfin, hlb⟩ := sumTree_fin_and_lb M T hl h
    have hmem : ∀ j < n, x j ∈ T.leafVals := by
      intro j hj
      apply hperm.mem_iff.mpr
      rw [List.mem_ofFn]
      exact ⟨⟨j, hj⟩, rfl⟩
    refine ⟨fun j hj => hfin _ (hmem j hj), sumTree_nonNegOrInf M T hl, ?_⟩
    have hsum : (T.leafVals.map Float64Val.val).sum = ∑ j ∈ Finset.range n, (x j).val := by
      rw [(hperm.map Float64Val.val).sum_eq, List.map_ofFn, List.sum_ofFn,
        Finset.sum_range (fun j => (x j).val)]
      rfl
    have hlen : T.leafVals.length = n := by rw [hperm.length_eq]; simp
    rw [hsum, hlen] at hlb
    refine le_trans ?_ hlb
    apply mul_le_mul_of_nonneg_right
    · exact pow_le_pow_of_le_one (by linarith [u_le]) (by linarith [u_pos]) (Nat.sub_le n 1)
    · exact Finset.sum_nonneg (fun j hj => (hfin _ (hmem j (Finset.mem_range.mp hj))).2)
  · have h0 : n = 0 := by omega
    subst h0
    rw [dif_neg hn]
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), nonNegOrInf_zero, ?_⟩
    simp [float64Zero, Float64Val.val]

end NSOrbit.LapRnd121Float
