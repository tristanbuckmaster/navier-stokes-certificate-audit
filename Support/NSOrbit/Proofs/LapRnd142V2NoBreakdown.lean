import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.LapRnd121Float
import NSOrbit.Proofs.CntNoBreakdown
import NSOrbit.Proofs.Rnd39Aux1

open scoped BigOperators Classical ComplexOrder Matrix
open NSOrbit.Rnd2bDefs
open NSOrbit.Rnd2aDefs (f64 fLe nParts)
open NSOrbit.Rnd141Aux
open NSOrbit.LapRnd121Float (add_lo mul_lo mul_lo_normal cardSum_lo)

namespace NSOrbit.LapRnd142V2NB

def Goal : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5) (siteR siteC : ℕ) (cx : Bool) (n nCols : ℕ)
    (B : BallMat) (X : ℕ → ℕ → ℂ) (x : ℕ → ℂ),
    OutsideFactsV5 M Lb →
    B.Contains cx n X →
    B.LowOK cx n →
    (∀ i < n, ∀ j < n, X j i = starRingEnd ℂ (X i j)) →
    BatchFromBallNoReport M Lb siteR siteC cx n nCols B →
    let res := batchFromBall M Lb siteR siteC cx n nCols B
    (∀ i < n, (res.1.hi i i 0).IsFin ∧ (res.1.lo i i 0).IsFin ∧ (res.2.2.1 i).IsFin) →
    formVal n (res.1.herm cx) x ≤ formVal n X x

lemma weight_facts (M : ArithModel) (d : ℕ → Float64Val) (first stop i : ℕ) (hd : (d i).IsFin) :
    pow2Exponent (columnWeights M d first stop i) ≤ 513 ∧
      (1 ≤ pow2Exponent (columnWeights M d first stop i) →
        ((2 : ℝ) ^ pow2Exponent (columnWeights M d first stop i)) ^ 2 / 5 ≤ (d i).abs.val) := by
  have habs : ((d i).abs).IsFin ∧ 0 ≤ (d i).abs.val ∧ (d i).abs.val ≤ omegaMax := by
    cases h : d i with
    | finite v hv => exact ⟨trivial, abs_nonneg v, by
        change |v| ≤ omegaMax
        exact hv.2⟩
    | _ => rw [h] at hd; exact hd.elim
  obtain ⟨hsf, hsv⟩ := sqrt_rn_isFin_and_val M habs.1 habs.2.1
  set z : ℝ := Real.sqrt (d i).abs.val with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz512 : z ≤ (2 : ℝ) ^ (512 : ℤ) := by
    rw [hz, Real.sqrt_le_left (by positivity)]
    have h1 : ((2 : ℝ) ^ (512 : ℤ)) ^ 2 = (2 : ℝ) ^ (1024 : ℤ) := by
      rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h1]
    exact le_trans habs.2.2 (le_of_lt omegaMax_lt_pow2_1024)
  have hs512 : (M.sqrt_rn (d i).abs).val ≤ (2 : ℝ) ^ (512 : ℤ) := by
    rw [hsv]
    have h512 : IsFloat64 ((2 : ℝ) ^ (512 : ℤ)) :=
      RoundingBallsAux.isFloat64_zpow 512 (by norm_num) (by norm_num)
    exact le_trans (rn_mono M hz512) (le_of_eq (rn_exact M h512.1))
  have hcw : (columnWeights M d first stop i).IsFin ∧
      (M.sqrt_rn (d i).abs).val ≤ (columnWeights M d first stop i).val ∧
      (columnWeights M d first stop i).val ≤ max ((2 : ℝ) ^ (-8 : ℤ)) (M.sqrt_rn (d i).abs).val ∧
      (columnWeights M d first stop i).val ≤ (2 : ℝ) ^ (512 : ℤ) := by
    unfold columnWeights
    dsimp only
    split_ifs
    · have h8 := f64_spec_of_isFloat64 (RoundingBallsAux.isFloat64_zpow (-8) (by norm_num) (by norm_num))
      have hm := fMax_isFin_and_val h8.1 hsf
      rw [h8.2] at hm
      refine ⟨hm.1, ?_, ?_, ?_⟩
      · rw [fClampMin, hm.2]; exact le_max_right _ _
      · rw [fClampMin, hm.2]
      · rw [fClampMin, hm.2]
        exact max_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hs512
    · exact ⟨hsf, le_rfl, le_max_right _ _, hs512⟩
  obtain ⟨hcf, hlo, hhi, h512⟩ := hcw
  refine ⟨pow2Exponent_le_513 hcf h512, fun h1 => ?_⟩
  set E : ℤ := pow2Exponent (columnWeights M d first stop i) with hE
  have h150 : (2 : ℝ) ^ (-150 : ℤ) < (columnWeights M d first stop i).val := by
    by_contra hc
    have := pow2Exponent_le_spec hcf (not_lt.mp hc)
    omega
  have hge := (pow2Exponent_gt_spec hcf h150).1
  rw [← hE] at hge
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (E - 1) := one_le_zpow₀ (by norm_num) (by omega)
  have h8lt : (2 : ℝ) ^ (-8 : ℤ) < 1 := by norm_num
  have hs : (2 : ℝ) ^ (E - 1) ≤ M.rn z := by
    rw [← hsv]
    rcases le_max_iff.mp (le_trans hge hhi) with h | h
    · exact absurd (lt_of_le_of_lt (le_trans hone h) h8lt) (lt_irrefl _)
    · exact h
  have hzu : M.rn z ≤ (1 + u) * z := by
    by_cases hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ z
    · have herr := Rnd205Main.rn_rel_err_of_ge M (x := z) (by rwa [abs_of_nonneg hz0])
      rw [abs_of_nonneg hz0] at herr
      linarith [(abs_le.mp herr).2]
    · have h1022 : IsFloat64 ((2 : ℝ) ^ (-1022 : ℤ)) :=
        RoundingBallsAux.isFloat64_zpow (-1022) (by norm_num) (by norm_num)
      have hle := le_trans (rn_mono M (le_of_lt (not_le.mp hn))) (le_of_eq (rn_exact M h1022.1))
      have hlt : (2 : ℝ) ^ (-1022 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by norm_num)
      exact absurd (lt_of_le_of_lt (le_trans hone (le_trans hs hle)) hlt) (lt_irrefl _)
  have hhalf : (2 : ℝ) ^ (E - 1) = (2 : ℝ) ^ E / 2 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hW : (2 : ℝ) ^ E / 2 ≤ (1 + u) * z := hhalf ▸ le_trans hs hzu
  have hzsq : z ^ 2 = (d i).abs.val := Real.sq_sqrt habs.2.1
  have hW0 : (0 : ℝ) ≤ (2 : ℝ) ^ E / 2 := by positivity
  have hsq := pow_le_pow_left₀ hW0 hW 2
  rw [mul_pow, hzsq] at hsq
  have hu2 : (1 + u) ^ 2 ≤ 5 / 4 := by unfold u; norm_num
  have h2 := le_trans hsq (mul_le_mul_of_nonneg_right hu2 habs.2.1)
  rw [div_pow] at h2
  linarith

lemma q_lo (M : ArithModel) {r wi wj : Float64Val} (hr : r.IsFin) (hr0 : 0 ≤ r.val) {ei ej : ℤ}
    (hej : -149 ≤ ej) (hwi : wi.IsFin) (hwiv : wi.val = (2 : ℝ) ^ ei)
    (hwj : wj.IsFin) (hwjv : wj.val = (2 : ℝ) ^ ej) :
    NonNegOrInf (M.div_rn (M.div_rn r wi) wj) ∧
      ((M.div_rn (M.div_rn r wi) wj).IsFin →
        (1 - u) ^ 2 * (r.val / ((2 : ℝ) ^ ei * (2 : ℝ) ^ ej)) - (2 : ℝ) ^ (-925 : ℤ) ≤
          (M.div_rn (M.div_rn r wi) wj).val) := by
  have step : ∀ (a w : Float64Val) (f : ℤ), NonNegOrInf a → w.IsFin → w.val = (2 : ℝ) ^ f →
      NonNegOrInf (M.div_rn a w) ∧ ((M.div_rn a w).IsFin →
        a.IsFin ∧ (1 - u) * (a.val / (2 : ℝ) ^ f) - (2 : ℝ) ^ (-1075 : ℤ) ≤ (M.div_rn a w).val) := by
    intro a w f ha hw hwv
    cases w with
    | finite wv hwv' =>
      change wv = (2 : ℝ) ^ f at hwv
      have hwpos : 0 < wv := by rw [hwv]; positivity
      cases a with
      | finite av hav =>
        have hav0 : 0 ≤ av := ha.2 trivial
        have hx : 0 ≤ av / wv := div_nonneg hav0 hwpos.le
        rw [M.div_rn_fin _ _ _ _ hwpos.ne']
        unfold roundRNVal
        split_ifs with h1 h2
        · refine ⟨nonNegOrInf_of_fin_nonneg trivial (Rnd205Main.rn_nonneg M hx), fun _ => ⟨trivial, ?_⟩⟩
          rw [← hwv]
          exact rn_lo_any M hx
        · exact ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
        · exfalso
          have h0 : av / wv = 0 := le_antisymm (not_lt.mp h2) hx
          rw [h0, Rnd205Main.rn_zero, abs_zero] at h1
          exact h1 (le_trans zero_le_one one_le_omegaMax)
      | posInf =>
        rw [M.div_rn_posInf_fin_ne _ hwv' hwpos.ne', if_pos hwpos]
        exact ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
      | negInf => exact absurd rfl ha.1
      | nan =>
        rw [M.div_rn_nan_left]
        exact ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
    | _ => exact hw.elim
  have h1 := step r wi ei (nonNegOrInf_of_fin_nonneg hr hr0) hwi hwiv
  have h2 := step (M.div_rn r wi) wj ej h1.1 hwj hwjv
  refine ⟨h2.1, fun hf => ?_⟩
  obtain ⟨f1, b2⟩ := h2.2 hf
  obtain ⟨_, b1⟩ := h1.2 f1
  have hu0 : (0 : ℝ) ≤ 1 - u := by unfold u; norm_num
  have hu1 : 1 - u ≤ 1 := by unfold u; norm_num
  have hi0 : (0 : ℝ) < (2 : ℝ) ^ ei := by positivity
  have hj0 : (0 : ℝ) < (2 : ℝ) ^ ej := by positivity
  have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b1 hj0.le) hu0
  have hexp : (1 - u) * (((1 - u) * (r.val / (2 : ℝ) ^ ei) - (2 : ℝ) ^ (-1075 : ℤ)) / (2 : ℝ) ^ ej) =
      (1 - u) ^ 2 * (r.val / ((2 : ℝ) ^ ei * (2 : ℝ) ^ ej)) -
        (1 - u) * ((2 : ℝ) ^ (-1075 : ℤ) / (2 : ℝ) ^ ej) := by
    field_simp
  have hinv : (2 : ℝ) ^ (-1075 : ℤ) / (2 : ℝ) ^ ej ≤ (2 : ℝ) ^ (-926 : ℤ) := by
    rw [div_le_iff₀ hj0]
    have h : (2 : ℝ) ^ (-149 : ℤ) ≤ (2 : ℝ) ^ ej := zpow_le_zpow_right₀ (by norm_num) hej
    have h' : (2 : ℝ) ^ (-1075 : ℤ) = (2 : ℝ) ^ (-926 : ℤ) * (2 : ℝ) ^ (-149 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h']
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hinv' : (1 - u) * ((2 : ℝ) ^ (-1075 : ℤ) / (2 : ℝ) ^ ej) ≤ (2 : ℝ) ^ (-926 : ℤ) :=
    le_trans (mul_le_of_le_one_left (by positivity) hu1) hinv
  have hnum : (2 : ℝ) ^ (-926 : ℤ) + (2 : ℝ) ^ (-1075 : ℤ) ≤ (2 : ℝ) ^ (-925 : ℤ) := by
    have h : (2 : ℝ) ^ (-925 : ℤ) = (2 : ℝ) ^ (-926 : ℤ) + (2 : ℝ) ^ (-926 : ℤ) := by
      rw [← two_mul, show (-925 : ℤ) = 1 + -926 by norm_num,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [h]
    exact add_le_add le_rfl (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [hexp] at hb
  linarith

lemma cardSum_nn (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (site n : ℕ)
    (x : ℕ → Float64Val) (hx : ∀ j < n, NonNegOrInf (x j)) : NonNegOrInf (cardSum Lb site n x) := by
  unfold cardSum
  split_ifs with hn
  · obtain ⟨T, hperm, hT⟩ := hO.out6_torch_numpy.2.2.2.1 site n hn (fun i : Fin n => x i)
    rw [hT]
    refine sumTree_nonNegOrInf M T (fun v hv => ?_)
    have hv' := hperm.mem_iff.mp hv
    rw [List.mem_ofFn] at hv'
    obtain ⟨j, rfl⟩ := hv'
    exact hx j j.2
  · exact nonNegOrInf_zero

lemma lowered_lo (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (s1 s2 n : ℕ)
    (hn : n < 2 ^ 22) (e : ℤ) (he : -149 ≤ e) (a b : ℕ → Float64Val)
    (ha : ∀ j < n, NonNegOrInf (a j)) (hb : ∀ j < n, NonNegOrInf (b j))
    (c : ℕ → ℝ) (hc : ∀ j < n, 0 ≤ c j)
    (hab : ∀ j < n, (a j).IsFin → (b j).IsFin →
      (1 - u) ^ 2 * (c j / (2 : ℝ) ^ e) - (2 : ℝ) ^ (-925 : ℤ) ≤ (a j).val + (b j).val)
    {L : Float64Val}
    (hL : L = fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ)))
      (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 e) (exactPow2 e))
        (M.add_rn (cardSum Lb s1 n a) (cardSum Lb s2 n b))) (f64 (1 + (2 : ℝ) ^ (-29 : ℤ)))))
    (hfin : L.IsFin) :
    (2 : ℝ) ^ (-600 : ℤ) ≤ L.val ∧
      (1 + (2 : ℝ) ^ (-30 : ℤ)) * ((2 : ℝ) ^ e * ∑ j ∈ Finset.range n, c j) -
        ((n : ℝ) * (2 : ℝ) ^ (-924 : ℤ) * ((2 : ℝ) ^ e) ^ 2 + (2 : ℝ) ^ (-1073 : ℤ)) ≤ L.val := by
  have hE : NonNegOrInf (exactPow2 e) := nonNegOrInf_exactPow2 e
  have hS1 := cardSum_nn M Lb hO s1 n a ha
  have hS2 := cardSum_nn M Lb hO s2 n b hb
  have hP1 := nonNegOrInf_mul_rn M hE hE
  have hA := nonNegOrInf_add_rn M hS1 hS2
  have hP2 := nonNegOrInf_mul_rn M hP1 hA
  have hf : NonNegOrInf (f64 (1 + (2 : ℝ) ^ (-29 : ℤ))) := nonNegOrInf_f64_nonneg (by positivity)
  have hP3 := nonNegOrInf_mul_rn M hP2 hf
  have h29 : IsFloat64 (1 + (2 : ℝ) ^ (-29 : ℤ)) := by
    convert NSOrbit.Rnd2aDefs.isFloat64_dyadic (2 ^ 29 + 1) (-29) (by norm_num) (by norm_num) (by norm_num) using 1
    push_cast; norm_num
  have hfv := (f64_spec_of_isFloat64 h29).2
  have h600 := f64_spec_of_isFloat64
    (RoundingBallsAux.isFloat64_zpow (-600) (by norm_num) (by norm_num))
  rw [hL] at hfin ⊢
  have p3fin := isFin_fClampMin_right_of_ne_negInf h600.1 hP3.1 hfin
  have hge600 := fClampMin_val_ge_left h600.1 p3fin
  have hgep3 := fClampMin_val_ge_right h600.1 p3fin
  rw [h600.2] at hge600
  obtain ⟨p2fin, _, _, _, hp3⟩ := mul_lo M hP2 hf p3fin
  obtain ⟨p1fin, Afin, _, _, hp2⟩ := mul_lo M hP1 hA p2fin
  obtain ⟨S1fin, S2fin, _, _, hAlo⟩ := add_lo M hS1 hS2 Afin
  obtain ⟨afin, _, hS1lo⟩ := cardSum_lo M Lb hO s1 n a ha S1fin
  obtain ⟨bfin, _, hS2lo⟩ := cardSum_lo M Lb hO s2 n b hb S2fin
  have hS1lo' : (1 - u) ^ n * ∑ j ∈ Finset.range n, (a j).val ≤ (cardSum Lb s1 n a).val := hS1lo
  have hS2lo' : (1 - u) ^ n * ∑ j ∈ Finset.range n, (b j).val ≤ (cardSum Lb s2 n b).val := hS2lo
  have wfin := (isFin_mul_rn_args p1fin).1
  have he' : e ≤ 1023 := by
    by_contra hc'
    unfold exactPow2 at wfin
    rw [if_pos (by omega : 1023 < e)] at wfin
    exact wfin
  have wval := (exactPow2_isFin_of_bounds (by omega : -1074 ≤ e) he').2
  have hP1v : (M.mul_rn (exactPow2 e) (exactPow2 e)).val = (2 : ℝ) ^ e * (2 : ℝ) ^ e := by
    rw [Rnd205Main.mul_rn_val M wfin wfin p1fin, wval]
    exact rn_exact M ⟨1, e + e, by norm_num, by omega, by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp⟩
  rw [hP1v] at hp2
  rw [hfv] at hp3
  refine ⟨le_trans hge600 (le_refl _), le_trans ?_ hgep3⟩
  generalize (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 e) (exactPow2 e))
    (M.add_rn (cardSum Lb s1 n a) (cardSum Lb s2 n b))) (f64 (1 + (2 : ℝ) ^ (-29 : ℤ)))).val = p3 at hp3 ⊢
  generalize (M.mul_rn (M.mul_rn (exactPow2 e) (exactPow2 e))
    (M.add_rn (cardSum Lb s1 n a) (cardSum Lb s2 n b))).val = p2 at hp2 hp3
  generalize (M.add_rn (cardSum Lb s1 n a) (cardSum Lb s2 n b)).val = A at hAlo hp2
  generalize (cardSum Lb s1 n a).val = S1 at hS1lo' hAlo
  generalize (cardSum Lb s2 n b).val = S2 at hS2lo' hAlo
  set W : ℝ := (2 : ℝ) ^ e with hW
  have hW0 : 0 < W := by positivity
  set T : ℝ := ∑ j ∈ Finset.range n, c j with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j hj => hc j (Finset.mem_range.mp hj)
  set d : ℝ := (2 : ℝ) ^ (-925 : ℤ) with hd
  have hd0 : 0 < d := by positivity
  set g : ℝ := (2 : ℝ) ^ (-1075 : ℤ) with hg
  have hg0 : 0 < g := by positivity
  have hu0 : (0 : ℝ) ≤ 1 - u := by unfold u; norm_num
  have hu1 : 1 - u ≤ 1 := by unfold u; norm_num
  have hpow1 : ∀ k : ℕ, (1 - u) ^ k ≤ 1 := fun k => pow_le_one₀ hu0 hu1
  have hsum : (1 - u) ^ 2 * (T / W) - (n : ℝ) * d ≤
      (∑ j ∈ Finset.range n, (a j).val) + ∑ j ∈ Finset.range n, (b j).val := by
    rw [← Finset.sum_add_distrib]
    have h : ∑ j ∈ Finset.range n, ((1 - u) ^ 2 * (c j / W) - d) ≤
        ∑ j ∈ Finset.range n, ((a j).val + (b j).val) :=
      Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_range.mp hj
        exact hab j hj' (afin j hj').1 (bfin j hj').1
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hT, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h
  have hS : (1 - u) ^ (n + 2) * (T / W) - (n : ℝ) * d ≤ S1 + S2 := by
    have h1 := mul_le_mul_of_nonneg_left hsum (pow_nonneg hu0 n)
    have h2 : (1 - u) ^ n * ((n : ℝ) * d) ≤ (n : ℝ) * d :=
      mul_le_of_le_one_left (by positivity) (hpow1 n)
    have h3 : (1 - u) ^ n * ((1 - u) ^ 2 * (T / W) - (n : ℝ) * d) =
        (1 - u) ^ (n + 2) * (T / W) - (1 - u) ^ n * ((n : ℝ) * d) := by
      rw [pow_add]; ring
    rw [h3, mul_add] at h1
    linarith
  have hWS : (1 - u) ^ (n + 2) * (W * T) - (n : ℝ) * d * W ^ 2 ≤ W * W * (S1 + S2) := by
    have h := mul_le_mul_of_nonneg_left hS (mul_nonneg hW0.le hW0.le)
    have e1 : W * W * ((1 - u) ^ (n + 2) * (T / W) - (n : ℝ) * d) =
        (1 - u) ^ (n + 2) * (W * T) - (n : ℝ) * d * W ^ 2 := by
      field_simp
    rwa [e1] at h
  have h2 : (1 - u) ^ (n + 4) * (W * T) - (n : ℝ) * d * W ^ 2 - g ≤ p2 := by
    have h1 : (1 - u) * (W * W * ((1 - u) * (S1 + S2))) ≤ (1 - u) * (W * W * A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAlo (mul_nonneg hW0.le hW0.le)) hu0
    have h3 := mul_le_mul_of_nonneg_left hWS (pow_nonneg hu0 2)
    have e1 : (1 - u) ^ 2 * ((1 - u) ^ (n + 2) * (W * T) - (n : ℝ) * d * W ^ 2) =
        (1 - u) ^ (n + 4) * (W * T) - (1 - u) ^ 2 * ((n : ℝ) * d * W ^ 2) := by
      rw [show n + 4 = 2 + (n + 2) by omega, pow_add (1 - u) 2 (n + 2)]; ring
    have e2 : (1 - u) * (W * W * ((1 - u) * (S1 + S2))) = (1 - u) ^ 2 * (W * W * (S1 + S2)) := by ring
    have h4 : (1 - u) ^ 2 * ((n : ℝ) * d * W ^ 2) ≤ (n : ℝ) * d * W ^ 2 :=
      mul_le_of_le_one_left (by positivity) (hpow1 2)
    rw [e1] at h3
    rw [e2] at h1
    linarith
  set f : ℝ := 1 + (2 : ℝ) ^ (-29 : ℤ) with hfdef
  have hf0 : 0 ≤ f := by positivity
  have hf2 : f ≤ 2 := by rw [hfdef]; norm_num
  have h3 : f * ((1 - u) ^ (n + 5) * (W * T)) - f * ((n : ℝ) * d * W ^ 2) - f * g - g ≤ p3 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hf0) hu0
    have e1 : (1 - u) * (((1 - u) ^ (n + 4) * (W * T) - (n : ℝ) * d * W ^ 2 - g) * f) =
        f * ((1 - u) ^ (n + 5) * (W * T)) - (1 - u) * (f * ((n : ℝ) * d * W ^ 2) + f * g) := by
      rw [show n + 5 = (n + 4) + 1 by omega, pow_succ (1 - u) (n + 4)]; ring
    have h4 : (1 - u) * (f * ((n : ℝ) * d * W ^ 2) + f * g) ≤ f * ((n : ℝ) * d * W ^ 2) + f * g :=
      mul_le_of_le_one_left (by positivity) hu1
    rw [e1] at h1
    linarith
  have hk : 1 + (2 : ℝ) ^ (-30 : ℤ) ≤ f * (1 - u) ^ (n + 5) := by
    have h1 := one_sub_u_pow_ge (n + 5)
    have h2 : ((n + 5 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 22 + 4 := by
      have : n + 5 ≤ 2 ^ 22 + 4 := by omega
      exact_mod_cast this
    have h3 : 1 - ((2 : ℝ) ^ 22 + 4) * u ≤ (1 - u) ^ (n + 5) := by
      refine le_trans ?_ h1
      have hu : (0 : ℝ) ≤ u := by unfold u; positivity
      linarith [mul_le_mul_of_nonneg_right h2 hu]
    have h4 : 1 + (2 : ℝ) ^ (-30 : ℤ) ≤ f * (1 - ((2 : ℝ) ^ 22 + 4) * u) := by
      rw [hfdef]; unfold u; norm_num
    exact le_trans h4 (mul_le_mul_of_nonneg_left h3 hf0)
  have h4 : (1 + (2 : ℝ) ^ (-30 : ℤ)) * (W * T) ≤ f * ((1 - u) ^ (n + 5) * (W * T)) := by
    rw [← mul_assoc f]
    exact mul_le_mul_of_nonneg_right hk (mul_nonneg hW0.le hT0)
  have h5 : f * ((n : ℝ) * d * W ^ 2) ≤ (n : ℝ) * (2 : ℝ) ^ (-924 : ℤ) * W ^ 2 := by
    have h : (2 : ℝ) ^ (-924 : ℤ) = 2 * d := by
      rw [hd, show (-924 : ℤ) = 1 + -925 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [h]
    have := mul_le_mul_of_nonneg_right hf2 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d * W ^ 2)
    linarith
  have h6 : f * g + g ≤ (2 : ℝ) ^ (-1073 : ℤ) := by
    have h : (2 : ℝ) ^ (-1073 : ℤ) = 4 * g := by
      rw [hg, show (-1073 : ℤ) = 2 + -1075 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
    rw [h]
    have := mul_le_mul_of_nonneg_right hf2 hg0.le
    linarith
  linarith

lemma sum_le (M : ArithModel) {h l L rho : Float64Val} (hh : h.IsFin) (hl : l.IsFin)
    (hlh : |l.val| ≤ 2 * u * |h.val|) (hL : L.IsFin) (hL0 : (2 : ℝ) ^ (-600 : ℤ) ≤ L.val)
    (hrho : rho.IsFin) (hrho0 : 0 ≤ rho.val) {y : RealBall}
    (hy : y = ballAddRR M ⟨h, l, float64Zero⟩
      (ballNegReal ⟨M.mul_rn (M.add_rn L rho) roundUp, float64Zero, float64Zero⟩))
    (hyhi : y.hi.IsFin) (hylo : y.lo.IsFin) (hrad : fLe y.rad rho) :
    y.hi.val + y.lo.val ≤ h.val + l.val - (L.val + 5 * u * rho.val) := by
  set t := M.mul_rn (M.add_rn L rho) roundUp with ht
  have hyhi' : (M.add_rn (M.add_rn h t.neg)
      (M.add_rn (sumExact M h t.neg).2 (M.add_rn l float64Zero.neg))).IsFin := by
    rw [hy] at hyhi
    exact hyhi
  have htf : t.IsFin := by
    have h1 := (isFin_add_rn_args (isFin_add_rn_args hyhi').1).2
    revert h1
    cases t <;> simp [Float64Val.neg, Float64Val.IsFin]
  have hLnn : NonNegOrInf L := nonNegOrInf_of_fin_nonneg hL (le_trans (by positivity) hL0)
  have hrhonn : NonNegOrInf rho := nonNegOrInf_of_fin_nonneg hrho hrho0

  have h50 : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
    convert NSOrbit.Rnd2aDefs.isFloat64_dyadic (2 ^ 50 + 1) (-50) (by norm_num) (by norm_num) (by norm_num) using 1
    push_cast; norm_num
  have hru : roundUp.IsFin ∧ roundUp.val = 1 + (2 : ℝ) ^ (-50 : ℤ) := f64_spec_of_isFloat64 h50
  have hrunn : NonNegOrInf roundUp := nonNegOrInf_of_fin_nonneg hru.1 (by rw [hru.2]; positivity)
  have htlo : (1 + 5 * u) * (L.val + rho.val) ≤ t.val := by
    have hafin := (isFin_mul_rn_args htf).1
    obtain ⟨_, _, hann, ha0, halo⟩ := add_lo M hLnn hrhonn hafin
    have hu0 : (0 : ℝ) ≤ 1 - u := by unfold u; norm_num
    have hbig : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn L rho).val * roundUp.val := by
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (2 : ℝ) ^ (-600 : ℤ) := by
        have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (-601 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h3 : (2 : ℝ) ^ (-601 : ℤ) = 1 / 2 * (2 : ℝ) ^ (-600 : ℤ) := by
          rw [show (-601 : ℤ) = -1 + -600 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          norm_num
        have h4 : (1 / 2 : ℝ) ≤ 1 - u := by unfold u; norm_num
        refine le_trans h2 ?_
        rw [h3]
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      have h5 : (1 - u) * (2 : ℝ) ^ (-600 : ℤ) ≤ (M.add_rn L rho).val :=
        le_trans (mul_le_mul_of_nonneg_left (le_trans hL0 (le_add_of_nonneg_right hrho0)) hu0) halo
      have h6 : (1 : ℝ) ≤ roundUp.val := by
        rw [hru.2]; exact le_add_of_nonneg_right (by positivity)
      exact le_trans h1 (le_trans h5 (le_mul_of_one_le_right ha0 h6))
    have hm := mul_lo_normal M hann hrunn htf (Or.inr hbig)
    rw [hru.2] at hm
    have hk : 1 + 5 * u ≤ (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by unfold u; norm_num
    have hsum0 : (0 : ℝ) ≤ L.val + rho.val :=
      add_nonneg (le_trans (by positivity) hL0) hrho0
    have h1 := mul_le_mul_of_nonneg_right hk hsum0
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right halo (by positivity : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-50 : ℤ))) hu0
    have e1 : (1 - u) ^ 2 * (1 + (2 : ℝ) ^ (-50 : ℤ)) * (L.val + rho.val) =
        (1 - u) * ((1 - u) * (L.val + rho.val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by ring
    linarith

  obtain ⟨tv, htv, hte⟩ : ∃ v hv, t = .finite v hv := by
    cases hc : t with
    | finite v hv => exact ⟨v, hv, rfl⟩
    | _ => rw [hc] at htf; exact htf.elim
  have htval : t.val = tv := by rw [hte]; rfl
  have hradnn : NonNegOrInf y.rad := by
    have h104 : NonNegOrInf float64Pow2Neg104 :=
      nonNegOrInf_of_fin_nonneg pow2Neg104_spec.1 (by rw [pow2Neg104_spec.2]; positivity)
    rw [hy]
    exact nonNegOrInf_fma_ru M (nonNegOrInf_add_ru M (nonNegOrInf_abs h) (nonNegOrInf_abs t.neg)) h104
      (nonNegOrInf_add_ru M nonNegOrInf_zero nonNegOrInf_zero)
  obtain ⟨r, hr, hre, hrle⟩ : ∃ r hr, y.rad = .finite r hr ∧ r ≤ rho.val := by
    cases hc : y.rad with
    | finite r hr =>
      refine ⟨r, hr, rfl, ?_⟩
      rw [hc] at hrad
      cases hrc : rho with
      | finite rv hrv => rw [hrc] at hrad; exact hrad
      | _ => rw [hrc] at hrho; exact hrho.elim
    | posInf =>
      rw [hc] at hrad
      cases hrc : rho with
      | finite rv hrv => rw [hrc] at hrad; exact hrad.elim
      | _ => rw [hrc] at hrho; exact hrho.elim
    | negInf => exact absurd hc hradnn.1
    | nan =>
      rw [hc] at hrad
      cases rho <;> exact hrad.elim
  obtain ⟨hv, hhv, hhe⟩ : ∃ v hv, h = .finite v hv := by
    cases hc : h with
    | finite v hv => exact ⟨v, hv, rfl⟩
    | _ => rw [hc] at hh; exact hh.elim
  obtain ⟨lv, hlv, hle⟩ : ∃ v hv, l = .finite v hv := by
    cases hc : l with
    | finite v hv => exact ⟨v, hv, rfl⟩
    | _ => rw [hc] at hl; exact hl.elim
  have hhval : h.val = hv := by rw [hhe]; rfl
  have hlval : l.val = lv := by rw [hle]; rfl
  have h0F : IsFloat64 (0 : ℝ) := RoundingBallsAux.isFloat64_zero
  have hzero : float64Zero = .finite 0 h0F := rfl
  have hva : WeakValidReal ⟨h, l, float64Zero⟩ (hv + lv) := by
    rw [hhe, hle, hzero]
    refine ⟨le_rfl, ⟨lv, hlv, rfl, ?_⟩, ?_⟩
    · rw [← hlval, ← hhval]; exact hlh
    · simp
  have hvb : WeakValidReal (ballNegReal ⟨t, float64Zero, float64Zero⟩) (-tv) := by
    rw [hte, hzero]
    refine ⟨le_rfl, ⟨-0, _, rfl, ?_⟩, ?_⟩
    · rw [neg_zero, abs_zero]
      exact mul_nonneg (by unfold u; positivity) (abs_nonneg _)
    · change |(-tv) - ((-tv) + (-0))| ≤ 0
      simp
  have hvalid := (NSOrbit.Rnd39Aux1.rnd39_part_c M).1 _ _ _ _ hva hvb
    (fun _ _ _ => by
      refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> (change h = _ at hc; rw [hhe] at hc; cases hc))
    (fun _ _ _ => by
      refine ⟨fun hc => ?_, fun hc => ?_⟩ <;> (change t.neg = _ at hc; rw [hte] at hc; cases hc))
  rw [← hy] at hvalid
  unfold ValidRealBall at hvalid
  rw [hre] at hvalid
  obtain ⟨_, hvalid⟩ := hvalid
  have hsum : y.hi.val + y.lo.val ≤ hv + lv + -tv + r := by
    cases hc1 : y.hi with
    | finite a ha =>
      cases hc2 : y.lo with
      | finite b hb =>
        rw [hc1, hc2] at hvalid
        have := (abs_le.mp hvalid.2).1
        change a + b ≤ _
        linarith
      | _ => rw [hc2] at hylo; exact hylo.elim
    | _ => rw [hc1] at hyhi; exact hyhi.elim
  rw [htval] at htlo
  rw [hhval, hlval]
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have h5 : (0 : ℝ) ≤ 5 * u * L.val :=
    mul_nonneg (mul_nonneg (by norm_num) hu) (le_trans (by positivity) hL0)
  have e1 : (1 + 5 * u) * (L.val + rho.val) = L.val + rho.val + 5 * u * L.val + 5 * u * rho.val := by ring
  linarith

lemma rounding_lo (M : ArithModel) {h L : Float64Val} (hh : h.IsFin) (hbig : 4 / 5 ≤ h.abs.val)
    (hL : L.IsFin) (hL0 : 0 ≤ L.val)
    (hfin : (M.mul_rn (M.add_rn h.abs L) float64Pow2Neg102).IsFin) :
    (1 - u) ^ 2 * h.abs.val * (2 : ℝ) ^ (-102 : ℤ) ≤
      (M.mul_rn (M.add_rn h.abs L) float64Pow2Neg102).val := by
  have hhabs : h.abs.IsFin := by
    revert hh; cases h <;> simp [Float64Val.abs, Float64Val.IsFin]
  have hLnn : NonNegOrInf L := nonNegOrInf_of_fin_nonneg hL hL0
  have hafin := (isFin_mul_rn_args hfin).1
  obtain ⟨_, _, hann, ha0, halo⟩ := add_lo M (nonNegOrInf_abs h) hLnn hafin
  have h102 : float64Pow2Neg102.IsFin ∧ float64Pow2Neg102.val = (2 : ℝ) ^ (-102 : ℤ) := by
    unfold float64Pow2Neg102
    exact ⟨trivial, rfl⟩
  have h102nn : NonNegOrInf float64Pow2Neg102 :=
    nonNegOrInf_of_fin_nonneg h102.1 (by rw [h102.2]; positivity)
  have hu0 : (0 : ℝ) ≤ 1 - u := by unfold u; norm_num
  have h1 : (1 - u) * h.abs.val ≤ (M.add_rn h.abs L).val :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hu0) halo
  have h2 : (1 / 2 : ℝ) ≤ (M.add_rn h.abs L).val := by
    have h3 : (1 / 2 : ℝ) ≤ (1 - u) * (4 / 5) := by unfold u; norm_num
    exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left hbig hu0) h1)
  have hbig' : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn h.abs L).val * float64Pow2Neg102.val := by
    rw [h102.2]
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 * (2 : ℝ) ^ (-102 : ℤ) := by
      have e3 : 1 / 2 * (2 : ℝ) ^ (-102 : ℤ) = (2 : ℝ) ^ (-103 : ℤ) := by
        rw [show (-103 : ℤ) = -1 + -102 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num
      rw [e3]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact le_trans h3 (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hm := mul_lo_normal M hann h102nn hfin (Or.inr hbig')
  rw [h102.2] at hm
  refine le_trans ?_ hm
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-102 : ℤ))) hu0
  have e1 : (1 - u) ^ 2 * h.abs.val * (2 : ℝ) ^ (-102 : ℤ) =
      (1 - u) * ((1 - u) * h.abs.val * (2 : ℝ) ^ (-102 : ℤ)) := by ring
  linarith

lemma rounding_nonneg (M : ArithModel) {h L : Float64Val} (hL : NonNegOrInf L)
    (hfin : (M.mul_rn (M.add_rn h.abs L) float64Pow2Neg102).IsFin) :
    0 ≤ (M.mul_rn (M.add_rn h.abs L) float64Pow2Neg102).val := by
  have h102nn : NonNegOrInf float64Pow2Neg102 := by
    refine nonNegOrInf_of_fin_nonneg (by unfold float64Pow2Neg102; trivial) ?_
    unfold float64Pow2Neg102
    change (0 : ℝ) ≤ (2 : ℝ) ^ (-102 : ℤ)
    positivity
  exact (nonNegOrInf_mul_rn M (nonNegOrInf_add_rn M (nonNegOrInf_abs h) hL) h102nn).2 hfin

lemma absorb {n : ℕ} (hn : n < 2 ^ 22) {e : ℤ} {Q L rho H : ℝ} (hQ : 0 ≤ Q)
    (hL600 : (2 : ℝ) ^ (-600 : ℤ) ≤ L)
    (hL : (1 + (2 : ℝ) ^ (-30 : ℤ)) * Q -
      ((n : ℝ) * (2 : ℝ) ^ (-924 : ℤ) * ((2 : ℝ) ^ e) ^ 2 + (2 : ℝ) ^ (-1073 : ℤ)) ≤ L)
    (hrho0 : 0 ≤ rho)
    (hbig : 1 ≤ e → ((2 : ℝ) ^ e) ^ 2 / 5 ≤ H ∧ (4 / 5 ≤ H → (1 - u) ^ 2 * H * (2 : ℝ) ^ (-102 : ℤ) ≤ rho)) :
    Q ≤ L + 5 * u * rho := by
  have hW0 : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have h5rho : 0 ≤ 5 * u * rho := mul_nonneg (mul_nonneg (by norm_num) hu) hrho0
  have hnr : (n : ℝ) ≤ (2 : ℝ) ^ 22 := by exact_mod_cast hn.le
  have hn924 : (n : ℝ) * (2 : ℝ) ^ (-924 : ℤ) ≤ (2 : ℝ) ^ (-902 : ℤ) := by
    have h : (2 : ℝ) ^ (-902 : ℤ) = (2 : ℝ) ^ 22 * (2 : ℝ) ^ (-924 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 22, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    rw [h]
    exact mul_le_mul_of_nonneg_right hnr (by positivity)
  have hE : (n : ℝ) * (2 : ℝ) ^ (-924 : ℤ) * ((2 : ℝ) ^ e) ^ 2 ≤
      (2 : ℝ) ^ (-902 : ℤ) * ((2 : ℝ) ^ e) ^ 2 :=
    mul_le_mul_of_nonneg_right hn924 (by positivity)
  have h30 : (0 : ℝ) ≤ (2 : ℝ) ^ (-30 : ℤ) * Q := mul_nonneg (by positivity) hQ
  by_cases h1 : 1 ≤ e
  · obtain ⟨hH, hrho⟩ := hbig h1
    have hW2 : (2 : ℝ) ≤ (2 : ℝ) ^ e := by
      have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
      rwa [zpow_one] at h
    have hH45 : 4 / 5 ≤ H := by
      refine le_trans ?_ hH
      have := pow_le_pow_left₀ (by norm_num) hW2 2
      linarith
    have hH0 : 0 ≤ H := le_trans (by norm_num) hH45
    have hrho' := hrho hH45
    have h153 : (2 : ℝ) ^ (-153 : ℤ) * H ≤ 5 * u * rho := by
      have hk : (2 : ℝ) ^ (-153 : ℤ) ≤ 5 * u * ((1 - u) ^ 2 * (2 : ℝ) ^ (-102 : ℤ)) := by
        unfold u; norm_num
      have h2 := mul_le_mul_of_nonneg_right hk hH0
      have h3 := mul_le_mul_of_nonneg_left hrho' (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hu)
      have e1 : 5 * u * ((1 - u) ^ 2 * (2 : ℝ) ^ (-102 : ℤ)) * H =
          5 * u * ((1 - u) ^ 2 * H * (2 : ℝ) ^ (-102 : ℤ)) := by ring
      linarith
    have hE2 : (2 : ℝ) ^ (-902 : ℤ) * ((2 : ℝ) ^ e) ^ 2 + (2 : ℝ) ^ (-1073 : ℤ) ≤
        (2 : ℝ) ^ (-153 : ℤ) * H := by
      have h2 : (2 : ℝ) ^ (-902 : ℤ) * ((2 : ℝ) ^ e) ^ 2 ≤ (2 : ℝ) ^ (-902 : ℤ) * (5 * H) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : (2 : ℝ) ^ (-1073 : ℤ) ≤ (2 : ℝ) ^ (-1072 : ℤ) * H := by
        have h4 : (2 : ℝ) ^ (-1073 : ℤ) ≤ (2 : ℝ) ^ (-1072 : ℤ) * (4 / 5) := by
          rw [show (-1072 : ℤ) = 1 + -1073 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (-1073 : ℤ) := by positivity
          linarith
        exact le_trans h4 (mul_le_mul_of_nonneg_left hH45 (by positivity))
      have hk : (2 : ℝ) ^ (-902 : ℤ) * 5 + (2 : ℝ) ^ (-1072 : ℤ) ≤ (2 : ℝ) ^ (-153 : ℤ) := by
        have a1 : (2 : ℝ) ^ (-902 : ℤ) * 5 ≤ (2 : ℝ) ^ (-899 : ℤ) := by
          rw [show (-899 : ℤ) = 3 + -902 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (-902 : ℤ) := by positivity
          have e3 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
          rw [e3]; linarith
        have a2 : (2 : ℝ) ^ (-899 : ℤ) ≤ (2 : ℝ) ^ (-154 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have a3 : (2 : ℝ) ^ (-1072 : ℤ) ≤ (2 : ℝ) ^ (-154 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have a4 : (2 : ℝ) ^ (-153 : ℤ) = (2 : ℝ) ^ (-154 : ℤ) + (2 : ℝ) ^ (-154 : ℤ) := by
          rw [← two_mul, show (-153 : ℤ) = 1 + -154 by norm_num,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        rw [a4]
        exact add_le_add (le_trans a1 a2) a3
      have h5 := mul_le_mul_of_nonneg_right hk hH0
      linarith
    linarith
  · have hW1 : (2 : ℝ) ^ e ≤ 1 := by
      have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show e ≤ 0 by omega)
      rwa [zpow_zero] at h
    have hE1 : (2 : ℝ) ^ (-902 : ℤ) * ((2 : ℝ) ^ e) ^ 2 ≤ (2 : ℝ) ^ (-902 : ℤ) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hW0.le hW1)
    by_cases hsmall : Q ≤ (2 : ℝ) ^ (-600 : ℤ)
    · linarith
    · have h2 : (2 : ℝ) ^ (-30 : ℤ) * (2 : ℝ) ^ (-600 : ℤ) ≤ (2 : ℝ) ^ (-30 : ℤ) * Q :=
        mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hsmall)) (by positivity)
      have h3 : (2 : ℝ) ^ (-902 : ℤ) + (2 : ℝ) ^ (-1073 : ℤ) ≤
          (2 : ℝ) ^ (-30 : ℤ) * (2 : ℝ) ^ (-600 : ℤ) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have a1 : (2 : ℝ) ^ (-902 : ℤ) ≤ (2 : ℝ) ^ (-631 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have a2 : (2 : ℝ) ^ (-1073 : ℤ) ≤ (2 : ℝ) ^ (-631 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have a3 : (2 : ℝ) ^ (-30 + -600 : ℤ) = (2 : ℝ) ^ (-631 : ℤ) + (2 : ℝ) ^ (-631 : ℤ) := by
          rw [← two_mul, show (-30 + -600 : ℤ) = 1 + -631 by norm_num,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        rw [a3]
        exact add_le_add a1 a2
      linarith

lemma schur (n : ℕ) (X H : ℕ → ℕ → ℂ) (x : ℕ → ℂ)
    (hX : ∀ i < n, ∀ j < n, X j i = starRingEnd ℂ (X i j))
    (hH : ∀ i < n, ∀ j < n, H j i = starRingEnd ℂ (H i j))
    (w : ℕ → ℝ) (hw : ∀ i < n, 0 < w i) (R : ℕ → ℕ → ℝ)
    (hR : ∀ i < n, ∀ j < n, i ≠ j → ‖X i j - H i j‖ ≤ R i j)
    (hdiag : ∀ i < n, w i * (∑ j ∈ Finset.range n, R i j / w j) - R i i ≤ (X i i).re - (H i i).re) :
    formVal n H x ≤ formVal n X x := by
  set E : Matrix (Fin n) (Fin n) ℂ := fun i j => if i = j then 0 else X i.val j.val - H i.val j.val
    with hEdef
  have hE : E.IsHermitian := by
    funext i j
    change star (E j i) = E i j
    by_cases h : i = j
    · subst h; simp [hEdef]
    · have h' : j ≠ i := Ne.symm h
      simp only [hEdef, if_neg h, if_neg h', star_sub, RCLike.star_def]
      rw [hX j j.isLt i i.isLt, hH j j.isLt i i.isLt]
  have hrow : ∀ i : Fin n,
      w i.val * ∑ j : Fin n, (‖E i j‖ + (0 : Matrix (Fin n) (Fin n) ℝ) i j) / w j.val ≤
        (X i.val i.val).re - (H i.val i.val).re := by
    intro i
    refine le_trans ?_ (hdiag i.val i.isLt)
    have h1 : ∀ j : Fin n, (‖E i j‖ + (0 : Matrix (Fin n) (Fin n) ℝ) i j) / w j.val ≤
        R i.val j.val / w j.val - (if i = j then R i.val i.val / w i.val else 0) := by
      intro j
      rw [Matrix.zero_apply, add_zero]
      by_cases h : i = j
      · subst h
        simp [hEdef]
      · rw [if_neg h, sub_zero]
        have : E i j = X i.val j.val - H i.val j.val := by simp only [hEdef, if_neg h]
        rw [this]
        exact div_le_div_of_nonneg_right (hR i.val i.isLt j.val j.isLt (fun hc => h (Fin.ext hc)))
          (hw j.val j.isLt).le
    have h2 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h1 j)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ i),
      Fin.sum_univ_eq_sum_range (fun j => R i.val j / w j)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (hw i.val i.isLt).le
    refine le_trans h3 (le_of_eq ?_)
    rw [mul_sub, mul_div_cancel₀ _ (hw i.val i.isLt).ne']
  have hcnt := cnt_01_nb (Fin n) E (0 : Matrix (Fin n) (Fin n) ℝ) (fun i => w i.val)
    (fun i => (X i.val i.val).re - (H i.val i.val).re)
    ⟨hE, by ext i j; simp, fun _ _ => le_refl 0⟩ (fun i => hw i.val i.isLt) hrow (fun i => x i.val)
  have hf : ∀ A : ℕ → ℕ → ℂ, formVal n A x =
      ∑ i : Fin n, ∑ j : Fin n, ((starRingEnd ℂ) (x i.val) * A i.val j.val * x j.val).re := by
    intro A
    unfold formVal
    rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range
      (fun i => (∑ j ∈ Finset.range n, (starRingEnd ℂ) (x i) * A i j * x j).re)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, ← Fin.sum_univ_eq_sum_range
      (fun j => ((starRingEnd ℂ) (x i.val) * A i.val j * x j).re)]
  have hq : quadFormNB E (fun i => x i.val) =
      ∑ i : Fin n, ∑ j : Fin n, ((starRingEnd ℂ) (x i.val) * E i j * x j.val).re := by
    unfold quadFormNB
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
      Complex.re_sum, mul_assoc]
  have key : formVal n X x - formVal n H x =
      quadFormNB E (fun i => x i.val) +
        ∑ i : Fin n, ((X i.val i.val).re - (H i.val i.val).re) * ‖x i.val‖ ^ 2 := by
    rw [hf X, hf H, hq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : ((X i.val i.val).re - (H i.val i.val).re) * ‖x i.val‖ ^ 2 =
        ∑ j : Fin n, (if i = j then ((X i.val i.val).re - (H i.val i.val).re) * ‖x i.val‖ ^ 2 else 0) := by
      simp
    rw [hd, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h
      have hXi : (X i.val i.val).im = 0 := by
        have := congrArg Complex.im (hX i.val i.isLt i.val i.isLt)
        rw [Complex.conj_im] at this
        linarith
      have hHi : (H i.val i.val).im = 0 := by
        have := congrArg Complex.im (hH i.val i.isLt i.val i.isLt)
        rw [Complex.conj_im] at this
        linarith
      have h0 : E i i = 0 := by simp [hEdef]
      rw [h0, if_pos rfl, mul_zero, zero_mul, Complex.zero_re, zero_add, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hXi, hHi]
      ring
    · have h0 : E i j = X i.val j.val - H i.val j.val := by simp only [hEdef, if_neg h]
      rw [h0, if_neg h, add_zero, ← Complex.sub_re]
      congr 1
      ring
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hcnt
  linarith

theorem goal : Goal := by
  intro M Lb siteR siteC cx n nCols B X x hO hcont hlow hXh hrep res hfin
  obtain ⟨hn, hrep⟩ := hrep
  set h0 := zeroDiagImag cx B.hi with hh0
  set l0 := zeroDiagImag cx B.lo with hl0
  set e : ℕ → ℤ := fun i => pow2Exponent (columnWeights M (fun j => h0 j j 0) (n - nCols) n i) with he
  set W : ℕ → Float64Val := fun i => exactPow2 (e i) with hW
  set q : ℕ → ℕ → Float64Val := fun i j =>
    if j ≤ i then M.div_rn (M.div_rn (B.rad i j 0) (W i)) (W j) else float64Zero with hq
  set low : ℕ → Float64Val := res.2.1 with hlowdef
  set rho : ℕ → Float64Val := res.2.2.1 with hrhodef
  set y : ℕ → RealBall := res.2.2.2 with hydef
  have elow : ∀ i, low i = fClampMin (f64 ((2 : ℝ) ^ (-600 : ℤ)))
      (M.mul_rn (M.mul_rn (M.mul_rn (exactPow2 (e i)) (exactPow2 (e i)))
        (M.add_rn (cardSum Lb siteR n fun j => q i j) (cardSum Lb siteC n fun j => q j i)))
        (f64 (1 + (2 : ℝ) ^ (-29 : ℤ)))) := fun i => rfl
  have erho : ∀ i, rho i = M.mul_rn (M.add_rn (h0 i i 0).abs (low i)) float64Pow2Neg102 := fun i => rfl
  have ey : ∀ i, y i = ballAddRR M ⟨h0 i i 0, l0 i i 0, float64Zero⟩
      (ballNegReal ⟨M.mul_rn (M.add_rn (low i) (rho i)) roundUp, float64Zero, float64Zero⟩) := fun i => rfl
  have ehi : ∀ i j c, res.1.hi i j c = if i = j ∧ c = 0 then (y i).hi else h0 i j c := fun i j c => rfl
  have elo : ∀ i j c, res.1.lo i j c = if i = j ∧ c = 0 then (y i).lo else l0 i j c := fun i j c => rfl
  clear_value res low rho y
  have hh00 : ∀ i, h0 i i 0 = B.hi i i 0 := fun i => by simp [hh0, zeroDiagImag]
  have hl00 : ∀ i, l0 i i 0 = B.lo i i 0 := fun i => by simp [hl0, zeroDiagImag]
  have h0c : 0 < nParts cx := by cases cx <;> simp [nParts]
  have he149 : ∀ i, -149 ≤ e i := fun i => pow2Exponent_ge _
  have hwf : ∀ i < n, pow2Exponent (columnWeights M (fun j => h0 j j 0) (n - nCols) n i) ≤ 513 ∧
      (1 ≤ pow2Exponent (columnWeights M (fun j => h0 j j 0) (n - nCols) n i) →
        ((2 : ℝ) ^ pow2Exponent (columnWeights M (fun j => h0 j j 0) (n - nCols) n i)) ^ 2 / 5 ≤
          (h0 i i 0).abs.val) := by
    intro i hi
    exact weight_facts M (fun j => h0 j j 0) (n - nCols) n i (by
      show (h0 i i 0).IsFin
      rw [hh00]; exact (hcont i hi i hi).1)
  have hWf : ∀ i < n, (W i).IsFin ∧ (W i).val = (2 : ℝ) ^ (e i) := by
    intro i hi
    have h1 := (hwf i hi).1
    change e i ≤ 513 at h1
    have h2 := he149 i
    exact exactPow2_isFin_of_bounds (by omega) (by omega)
  set R : ℕ → ℕ → ℝ := fun i j => if j ≤ i then (B.rad i j 0).val else (B.rad j i 0).val with hRdef
  have hR0 : ∀ i < n, ∀ j < n, 0 ≤ R i j := by
    intro i hi j hj
    simp only [hRdef]
    split_ifs
    · exact (hcont i hi j hj).2.2.2.2.1
    · exact (hcont j hj i hi).2.2.2.2.1
  have hqlo : ∀ i < n, ∀ j < n, j ≤ i → NonNegOrInf (q i j) ∧ ((q i j).IsFin →
      (1 - u) ^ 2 * ((B.rad i j 0).val / ((2 : ℝ) ^ (e i) * (2 : ℝ) ^ (e j))) - (2 : ℝ) ^ (-925 : ℤ)
        ≤ (q i j).val) := by
    intro i hi j hj hji
    have h := q_lo M (hcont i hi j hj).2.2.2.1 (hcont i hi j hj).2.2.2.2.1 (ei := e i) (ej := e j)
      (he149 j) (hWf i hi).1 (hWf i hi).2 (hWf j hj).1 (hWf j hj).2
    have hqe : q i j = M.div_rn (M.div_rn (B.rad i j 0) (W i)) (W j) := by simp only [hq, if_pos hji]
    rw [hqe]; exact h
  have hqnn : ∀ i < n, ∀ j < n, NonNegOrInf (q i j) := by
    intro i hi j hj
    by_cases hji : j ≤ i
    · exact (hqlo i hi j hj hji).1
    · have : q i j = float64Zero := by simp only [hq, if_neg hji]
      rw [this]; exact nonNegOrInf_zero
  have hpair : ∀ i < n, ∀ j < n, (q i j).IsFin → (q j i).IsFin →
      (1 - u) ^ 2 * (R i j / (2 : ℝ) ^ (e j) / (2 : ℝ) ^ (e i)) - (2 : ℝ) ^ (-925 : ℤ)
        ≤ (q i j).val + (q j i).val := by
    intro i hi j hj f1 f2
    have n1 := (hqnn i hi j hj).2 f1
    have n2 := (hqnn j hj i hi).2 f2
    by_cases hji : j ≤ i
    · have h := (hqlo i hi j hj hji).2 f1
      have hr : R i j = (B.rad i j 0).val := by simp only [hRdef, if_pos hji]
      rw [hr, div_div, mul_comm ((2 : ℝ) ^ (e j))]
      linarith
    · have hij : i ≤ j := le_of_not_ge hji
      have h := (hqlo j hj i hi hij).2 f2
      have hr : R i j = (B.rad j i 0).val := by simp only [hRdef, if_neg hji]
      rw [hr, div_div]
      linarith
  have hdiagE : ∀ i, entryValue cx (res.1.entry i i) = ⟨(y i).hi.val + (y i).lo.val, 0⟩ := by
    intro i
    apply Complex.ext
    · simp [entryValue, PairMat.entry, ehi, elo]
    · cases cx <;> simp [entryValue, PairMat.entry, ehi, elo, hh0, hl0, zeroDiagImag, float64Zero,
        Float64Val.val]
  have hH : ∀ i < n, ∀ j < n, res.1.herm cx j i = starRingEnd ℂ (res.1.herm cx i j) := by
    intro i _ j _
    unfold PairMat.herm
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h.le, if_neg (not_le.mpr h), Complex.conj_conj]
    · subst h
      rw [if_pos le_rfl, hdiagE]
      apply Complex.ext
      · rw [Complex.conj_re]
      · rw [Complex.conj_im]; exact neg_zero.symm
    · rw [if_neg (not_le.mpr h), if_pos h.le]
  have hdiagH : ∀ i < n, (res.1.herm cx i i).re = (y i).hi.val + (y i).lo.val := by
    intro i _
    unfold PairMat.herm
    rw [if_pos le_rfl, hdiagE]
  have hent : ∀ a b, a ≠ b → res.1.entry a b = fun c => (B.hi a b c, B.lo a b c) := by
    intro a b hab
    funext c
    simp [PairMat.entry, ehi, elo, hh0, hl0, zeroDiagImag, hab]
  have hoff : ∀ i < n, ∀ j < n, i ≠ j → ‖X i j - res.1.herm cx i j‖ ≤ R i j := by
    intro i hi j hj hij
    unfold PairMat.herm
    by_cases hji : j ≤ i
    · rw [if_pos hji, hent i j hij]
      have hr : R i j = (B.rad i j 0).val := by simp only [hRdef, if_pos hji]
      rw [hr]
      exact (hcont i hi j hj).2.2.2.2.2
    · rw [if_neg hji, hent j i (Ne.symm hij), hXh j hj i hi, ← map_sub, Complex.norm_conj]
      have hr : R i j = (B.rad j i 0).val := by simp only [hRdef, if_neg hji]
      rw [hr]
      exact (hcont j hj i hi).2.2.2.2.2
  have hXre : ∀ i < n, (h0 i i 0).val + (l0 i i 0).val - R i i ≤ (X i i).re := by
    intro i hi
    have h1 := le_trans (Complex.abs_re_le_norm _) (hcont i hi i hi).2.2.2.2.2
    rw [Complex.sub_re] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : (entryValue cx (fun c => (B.hi i i c, B.lo i i c))).re =
        (h0 i i 0).val + (l0 i i 0).val := by
      rw [hh00, hl00]; rfl
    have hr : R i i = (B.rad i i 0).val := by simp only [hRdef, if_pos (le_refl i)]
    rw [hr, ← h3]
    linarith
  refine schur n X (res.1.herm cx) x hXh hH (fun i => (2 : ℝ) ^ (e i)) (fun i _ => by positivity)
    R hoff ?_
  intro i hi
  have hlowfin : (low i).IsFin := (hrep i hi).2
  have hrhofin : (rho i).IsFin := (hfin i hi).2.2
  have hyhi : (y i).hi.IsFin := by
    have := (hfin i hi).1
    rwa [ehi, if_pos ⟨rfl, rfl⟩] at this
  have hylo : (y i).lo.IsFin := by
    have := (hfin i hi).2.1
    rwa [elo, if_pos ⟨rfl, rfl⟩] at this
  have hc : ∀ j < n, 0 ≤ R i j / (2 : ℝ) ^ (e j) := fun j hj => div_nonneg (hR0 i hi j hj) (by positivity)
  obtain ⟨hL600, hLlo⟩ := lowered_lo M Lb hO siteR siteC n hn (e i) (he149 i) (fun j => q i j)
    (fun j => q j i) (fun j hj => hqnn i hi j hj) (fun j hj => hqnn j hj i hi)
    (fun j => R i j / (2 : ℝ) ^ (e j)) hc (fun j hj => hpair i hi j hj) (elow i) hlowfin
  have hL0 : (0 : ℝ) ≤ (low i).val := le_trans (by positivity) hL600
  have hLnn : NonNegOrInf (low i) := nonNegOrInf_of_fin_nonneg hlowfin hL0
  have hrho0 : 0 ≤ (rho i).val := by
    rw [erho]; exact rounding_nonneg M hLnn (by rw [← erho]; exact hrhofin)
  have hh : (h0 i i 0).IsFin := by rw [hh00]; exact (hcont i hi i hi).1
  have hl : (l0 i i 0).IsFin := by rw [hl00]; exact (hcont i hi i hi).2.1
  have hlh : |(l0 i i 0).val| ≤ 2 * u * |(h0 i i 0).val| := by
    rw [hh00, hl00]; exact hlow i hi i hi 0 h0c
  have hsum := sum_le M hh hl hlh hlowfin hL600 hrhofin hrho0 (ey i) hyhi hylo (hrep i hi).1
  have hQ0 : 0 ≤ (2 : ℝ) ^ (e i) * ∑ j ∈ Finset.range n, R i j / (2 : ℝ) ^ (e j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => hc j (Finset.mem_range.mp hj))
  have habs := absorb hn hQ0 hL600 hLlo hrho0 (H := (h0 i i 0).abs.val) (fun h1 =>
    ⟨(hwf i hi).2 h1, fun hbig => by
      rw [erho]; exact rounding_lo M hh hbig hlowfin hL0 (by rw [← erho]; exact hrhofin)⟩)
  rw [hdiagH i hi]
  have h1 := hXre i hi
  linarith

end NSOrbit.LapRnd142V2NB
