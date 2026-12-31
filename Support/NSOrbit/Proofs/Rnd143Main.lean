import Mathlib
import NSOrbit.Statements.Rnd2bA
import NSOrbit.Proofs.Rnd01Main

open scoped BigOperators Classical ComplexOrder Matrix
open NSOrbit NSOrbit.Rnd2aDefs NSOrbit.Rnd2bDefs

namespace NSOrbit.Rnd143Main

private lemma u_pos : (0 : ℝ) < u := by unfold u; positivity
private lemma u_lt_one : u < 1 := by unfold u; norm_num
private lemma one_sub_u_pos : (0 : ℝ) < 1 - u := by linarith [u_lt_one]
private lemma one_sub_u_le_one : 1 - u ≤ 1 := by linarith [u_pos]

private lemma isFloat64_pow2Neg1022 : IsFloat64 ((2 : ℝ) ^ (-1022 : ℤ)) :=
  RoundingBallsAux.isFloat64_zpow (-1022) (by norm_num) (by norm_num)

private lemma pow2Neg1022_le_omegaMax : (2 : ℝ) ^ (-1022 : ℤ) ≤ omegaMax := by
  have := isFloat64_pow2Neg1022.2
  rwa [abs_of_pos (zpow_pos (by norm_num) _)] at this

private lemma isFloat64_roundUp : IsFloat64 (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
  convert isFloat64_dyadic (2 ^ 50 + 1) (-50) (by norm_num) (by norm_num) (by norm_num) using 1
  push_cast; norm_num

private lemma isFloat64_sumFactor : IsFloat64 (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
  convert isFloat64_dyadic (2 ^ 30 + 1) (-30) (by norm_num) (by norm_num) (by norm_num) using 1
  push_cast; norm_num

private lemma roundUp_eq : roundUp = .finite (1 + (2 : ℝ) ^ (-50 : ℤ)) isFloat64_roundUp :=
  dif_pos isFloat64_roundUp

private lemma sumFactor_eq : sumFactor = .finite (1 + (2 : ℝ) ^ (-30 : ℤ)) isFloat64_sumFactor :=
  dif_pos isFloat64_sumFactor

private lemma rn_exact (M : ArithModel) {x : ℝ} (hx : IsFloat64Unbounded x) : M.rn x = x := by
  have h := M.rn_nearest x x hx
  simp only [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

private lemma rn_mono (M : ArithModel) : Monotone M.rn := (rnd_01 M).1.1

private lemma rn_ge_of_eq_or_ge (M : ArithModel) {x : ℝ} (hx : 0 ≤ x)
    (h : IsFloat64Unbounded x ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    (1 - u) * x ≤ M.rn x := by
  rcases h with hfl | hge
  · rw [rn_exact M hfl]
    nlinarith [u_pos]
  · have herr := ((rnd_01 M).2.2.2.1 x).1 (Or.inl (by rwa [abs_of_nonneg hx]))
    rw [abs_of_nonneg hx] at herr
    linarith [(abs_le.mp herr).1]

private lemma rn_ge_pow2Neg1022 (M : ArithModel) {x : ℝ} (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ x) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn x := by
  rw [← rn_exact M isFloat64_pow2Neg1022.1]
  exact rn_mono M hx

private lemma exists_int_mul_eta {x : ℝ} (hx : IsFloat64Unbounded x) :
    ∃ n : ℤ, x = (n : ℝ) * (2 : ℝ) ^ (-1074 : ℤ) := by
  rcases hx with ⟨m, e, _, he, rfl⟩
  refine ⟨m * (2 : ℤ) ^ (e + 1074).toNat, ?_⟩
  have hnat : ((e + 1074).toNat : ℤ) = e + 1074 := Int.toNat_of_nonneg (by omega)
  push_cast
  rw [mul_assoc, ← zpow_natCast, hnat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2; omega

private lemma eq_zero_of_abs_lt_eta {x : ℝ} (hx : IsFloat64Unbounded x)
    (hlt : |x| < (2 : ℝ) ^ (-1074 : ℤ)) : x = 0 := by
  obtain ⟨n, rfl⟩ := exists_int_mul_eta hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  rw [abs_mul, abs_of_pos hpos] at hlt
  have h1 : |(n : ℝ)| < 1 := by nlinarith
  have hn : |n| < 1 := by exact_mod_cast h1
  have : n = 0 := abs_lt.mp hn |>.elim fun h1 h2 => by omega
  simp [this]

private lemma isFloat64Unbounded_add_subnormal {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hsm : a + b < (2 : ℝ) ^ (-1022 : ℤ)) :
    IsFloat64Unbounded (a + b) := by
  obtain ⟨na, rfl⟩ := exists_int_mul_eta ha
  obtain ⟨nb, rfl⟩ := exists_int_mul_eta hb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := zpow_pos (by norm_num) _
  have hna0 : 0 ≤ na := by
    have : (0 : ℝ) ≤ (na : ℝ) := by nlinarith
    exact_mod_cast this
  have hnb0 : 0 ≤ nb := by
    have : (0 : ℝ) ≤ (nb : ℝ) := by nlinarith
    exact_mod_cast this
  have hsum_lt : ((na + nb : ℤ) : ℝ) < (2 : ℝ) ^ (52 : ℤ) := by
    have heq : (2 : ℝ) ^ (-1022 : ℤ) = (2 : ℝ) ^ (52 : ℤ) * (2 : ℝ) ^ (-1074 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    push_cast
    nlinarith
  have hsum_le : na + nb ≤ (2 : ℤ) ^ 53 - 1 := by
    have : na + nb < (2 : ℤ) ^ 52 := by exact_mod_cast hsum_lt
    omega
  refine ⟨na + nb, -1074, ?_, le_rfl, ?_⟩
  · rw [abs_of_nonneg (by omega)]; exact hsum_le
  · push_cast; ring

private lemma rn_add_nonneg_ge (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    (1 - u) * (a + b) ≤ M.rn (a + b) := by
  by_cases hsm : a + b < (2 : ℝ) ^ (-1022 : ℤ)
  · exact rn_ge_of_eq_or_ge M (add_nonneg ha0 hb0)
      (Or.inl (isFloat64Unbounded_add_subnormal ha hb ha0 hb0 hsm))
  · push Not at hsm
    exact rn_ge_of_eq_or_ge M (add_nonneg ha0 hb0) (Or.inr hsm)

private abbrev NonnegOrBad (x : Float64Val) : Prop :=
  match x with
  | .finite v _ => 0 ≤ v
  | .posInf => True
  | .negInf => False
  | .nan => True

private lemma roundRNVal_nonneg_or_bad (M : ArithModel) {x : ℝ} (hx : 0 ≤ x) :
    NonnegOrBad (roundRNVal M.rn M.rn_mem x) := by
  have hzero_rn : M.rn 0 = 0 := rn_exact M ⟨0, -1074, by norm_num, le_rfl, by simp⟩
  have hrn : 0 ≤ M.rn x := by
    rw [← hzero_rn]
    exact rn_mono M hx
  unfold roundRNVal
  split_ifs with h hpos
  · exact hrn
  · trivial
  · exfalso
    have hgt : omegaMax < M.rn x := by
      rw [abs_of_nonneg hrn] at h; linarith
    have hle : M.rn x ≤ 0 := by
      rw [← hzero_rn]; exact rn_mono M (le_of_not_gt hpos)
    linarith [pow2Neg1022_le_omegaMax, zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)]

private lemma add_rn_nonneg_or_bad (M : ArithModel) {a b : Float64Val}
    (ha : NonnegOrBad a) (hb : NonnegOrBad b) : NonnegOrBad (M.add_rn a b) := by
  rw [M.add_rn_eq]
  cases a <;> cases b <;> simp [NonnegOrBad, ieeeAdd] at ha hb ⊢
  · exact roundRNVal_nonneg_or_bad M (add_nonneg ha hb)

private lemma mul_rn_nonneg_or_bad (M : ArithModel) {a b : Float64Val}
    (ha : NonnegOrBad a) (hb : NonnegOrBad b) : NonnegOrBad (M.mul_rn a b) := by
  rw [M.mul_rn_eq]
  cases a with
  | finite va hva =>
    cases b with
    | finite vb hvb => exact roundRNVal_nonneg_or_bad M (mul_nonneg ha hb)
    | posInf =>
      simp only [NonnegOrBad] at ha
      simp only [ieeeMul]
      by_cases h0 : va = 0
      · simp [h0, NonnegOrBad]
      · have hpos : 0 < va := lt_of_le_of_ne ha (Ne.symm h0)
        simp [h0, hpos, NonnegOrBad]
    | negInf => simp [NonnegOrBad] at hb
    | nan => simp [ieeeMul, NonnegOrBad]
  | posInf =>
    cases b with
    | finite vb hvb =>
      simp only [NonnegOrBad] at hb
      simp only [ieeeMul]
      by_cases h0 : vb = 0
      · simp [h0, NonnegOrBad]
      · have hpos : 0 < vb := lt_of_le_of_ne hb (Ne.symm h0)
        simp [h0, hpos, NonnegOrBad]
    | posInf => simp [ieeeMul, NonnegOrBad]
    | negInf => simp [NonnegOrBad] at hb
    | nan => simp [ieeeMul, NonnegOrBad]
  | negInf => simp [NonnegOrBad] at ha
  | nan => simp [ieeeMul, NonnegOrBad]

private lemma isFin_add_rn_nonneg_or_bad (M : ArithModel) {a b : Float64Val}
    (ha : NonnegOrBad a) (hb : NonnegOrBad b) (hf : (M.add_rn a b).IsFin) :
    a.IsFin ∧ b.IsFin ∧ 0 ≤ a.val ∧ 0 ≤ b.val ∧ (M.add_rn a b).val = M.rn (a.val + b.val) ∧
      0 ≤ (M.add_rn a b).val := by
  rw [M.add_rn_eq] at hf ⊢
  cases a with
  | finite va hva =>
    cases b with
    | finite vb hvb =>
      simp only [NonnegOrBad] at ha hb
      simp only [ieeeAdd, Float64Val.val] at hf ⊢
      have hval : (roundRNVal M.rn M.rn_mem (va + vb)).val = M.rn (va + vb) := by
        unfold roundRNVal at hf ⊢; split_ifs at hf ⊢ <;> simp_all [Float64Val.IsFin, Float64Val.val]
      have hnn := roundRNVal_nonneg_or_bad M (add_nonneg ha hb)
      refine ⟨trivial, trivial, ha, hb, hval, ?_⟩
      cases hr : roundRNVal M.rn M.rn_mem (va + vb) <;> simp [hr, Float64Val.IsFin, NonnegOrBad] at hf hnn ⊢
      exact hnn
    | posInf => simp [ieeeAdd, Float64Val.IsFin] at hf
    | negInf => simp [NonnegOrBad] at hb
    | nan => simp [ieeeAdd, Float64Val.IsFin] at hf
  | posInf => cases b <;> simp [NonnegOrBad, ieeeAdd, Float64Val.IsFin] at hb hf
  | negInf => simp [NonnegOrBad] at ha
  | nan => cases b <;> simp [ieeeAdd, Float64Val.IsFin] at hf

private lemma isFin_mul_rn_pos_right (M : ArithModel) {a : Float64Val} {c : ℝ}
    (hc : IsFloat64 c) (hc_pos : 0 < c)
    (ha : NonnegOrBad a) (hf : (M.mul_rn a (.finite c hc)).IsFin) :
    a.IsFin ∧ 0 ≤ a.val ∧ (M.mul_rn a (.finite c hc)).val = M.rn (a.val * c) ∧
      0 ≤ (M.mul_rn a (.finite c hc)).val := by
  rw [M.mul_rn_eq] at hf ⊢
  cases a with
  | finite va hva =>
    simp only [NonnegOrBad] at ha
    simp only [ieeeMul, Float64Val.val] at hf ⊢
    have hval : (roundRNVal M.rn M.rn_mem (va * c)).val = M.rn (va * c) := by
      unfold roundRNVal at hf ⊢; split_ifs at hf ⊢ <;> simp_all [Float64Val.IsFin, Float64Val.val]
    have hnn := roundRNVal_nonneg_or_bad M (mul_nonneg ha hc_pos.le)
    refine ⟨trivial, ha, hval, ?_⟩
    cases hr : roundRNVal M.rn M.rn_mem (va * c) <;> simp [hr, Float64Val.IsFin, NonnegOrBad] at hf hnn ⊢
    exact hnn
  | posInf => simp [ieeeMul, ne_of_gt hc_pos, hc_pos, Float64Val.IsFin] at hf
  | negInf => simp [NonnegOrBad] at ha
  | nan => simp [ieeeMul, Float64Val.IsFin] at hf

private lemma fMax_nonneg_or_bad {a b : Float64Val} (ha : NonnegOrBad a) (hb : NonnegOrBad b) :
    NonnegOrBad (fMax a b) := by
  cases a <;> cases b <;> simp [NonnegOrBad, fMax] at ha hb ⊢
  split_ifs <;> assumption

private lemma isFin_fMax_args {a b : Float64Val} (ha : NonnegOrBad a) (hb : NonnegOrBad b)
    (hf : (fMax a b).IsFin) : a.IsFin ∧ b.IsFin ∧ a.val ≤ (fMax a b).val ∧ b.val ≤ (fMax a b).val := by
  cases a with
  | finite va hva =>
    cases b with
    | finite vb hvb =>
      simp only [fMax, Float64Val.val] at hf ⊢
      split_ifs with h <;> exact ⟨trivial, trivial, by linarith, by linarith⟩
    | posInf => simp [fMax, Float64Val.IsFin] at hf
    | negInf => simp [NonnegOrBad] at hb
    | nan => simp [fMax, Float64Val.IsFin] at hf
  | posInf => cases b <;> simp [NonnegOrBad, fMax, Float64Val.IsFin] at hb hf
  | negInf => simp [NonnegOrBad] at ha
  | nan => cases b <;> simp [fMax, Float64Val.IsFin] at hf

private lemma foldl_fMax_nonneg_or_bad {n : ℕ} {f : ℕ → Float64Val}
    (hf : ∀ i ∈ List.range n, NonnegOrBad (f i)) :
    ∀ (l : List ℕ) (init : Float64Val),
      (∀ i ∈ l, i ∈ List.range n) → NonnegOrBad init →
      NonnegOrBad (l.foldl (fun acc i => fMax acc (f i)) init) := by
  intro l
  induction l with
  | nil => intro init _ hinit; exact hinit
  | cons a t ih =>
    intro init hl hinit
    exact ih (fMax init (f a)) (fun i hi => hl i (by simp [hi]))
      (fMax_nonneg_or_bad hinit (hf a (hl a (by simp))))

private lemma foldl_fMax_isFin_ge {l : List ℕ} {f : ℕ → Float64Val} {init : Float64Val}
    (hinit : NonnegOrBad init) (hf : ∀ i ∈ l, NonnegOrBad (f i))
    (hfin : (l.foldl (fun acc i => fMax acc (f i)) init).IsFin) :
    init.IsFin ∧ init.val ≤ (l.foldl (fun acc i => fMax acc (f i)) init).val ∧
      ∀ i ∈ l, (f i).IsFin ∧ (f i).val ≤ (l.foldl (fun acc i => fMax acc (f i)) init).val := by
  induction l generalizing init with
  | nil =>
    cases init <;> simp [NonnegOrBad, Float64Val.IsFin] at hinit hfin ⊢
  | cons a t ih =>
    simp only [List.foldl_cons] at hfin ⊢
    have hfa := hf a (by simp)
    have hft : ∀ i ∈ t, NonnegOrBad (f i) := fun i hi => hf i (by simp [hi])
    have ⟨hacc_fin, hacc_le, htail⟩ := ih (fMax_nonneg_or_bad hinit hfa) hft hfin
    have ⟨hi_fin, ha_fin, hi_le, ha_le⟩ := isFin_fMax_args hinit hfa hacc_fin
    refine ⟨hi_fin, hi_le.trans hacc_le, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | ht
    · exact ⟨ha_fin, ha_le.trans hacc_le⟩
    · exact htail i ht

private lemma sumTree_nonneg_or_bad (M : ArithModel) (T : OutsideFactsV2.SumTree)
    (hl : ∀ x ∈ T.leafVals, NonnegOrBad x) : NonnegOrBad (T.evalRN M) := by
  induction T with
  | leaf a => exact hl a (by simp [OutsideFactsV2.SumTree.leafVals])
  | add t₁ t₂ ih₁ ih₂ =>
    exact add_rn_nonneg_or_bad M
      (ih₁ fun x hx => hl x (by simp [OutsideFactsV2.SumTree.leafVals, hx]))
      (ih₂ fun x hx => hl x (by simp [OutsideFactsV2.SumTree.leafVals, hx]))

private noncomputable def sumTreeExact : OutsideFactsV2.SumTree → ℝ
  | .leaf a => a.val
  | .add t₁ t₂ => sumTreeExact t₁ + sumTreeExact t₂

private lemma sumTreeExact_eq_list_sum (T : OutsideFactsV2.SumTree) :
    sumTreeExact T = (T.leafVals.map Float64Val.val).sum := by
  induction T with
  | leaf a => simp [sumTreeExact, OutsideFactsV2.SumTree.leafVals]
  | add t₁ t₂ ih₁ ih₂ =>
    simp [sumTreeExact, OutsideFactsV2.SumTree.leafVals, ih₁, ih₂]

private lemma sumTree_eval_isFin_and_bounds (M : ArithModel) (T : OutsideFactsV2.SumTree)
    (hl : ∀ x ∈ T.leafVals, NonnegOrBad x) (hfin : (T.evalRN M).IsFin) :
    (∀ x ∈ T.leafVals, x.IsFin) ∧
    0 ≤ (T.evalRN M).val ∧
    (1 - u) ^ (T.leafVals.length - 1) * sumTreeExact T ≤ (T.evalRN M).val ∧
    ((T.evalRN M).val < (2 : ℝ) ^ (-1022 : ℤ) → (T.evalRN M).val = sumTreeExact T) := by
  induction T with
  | leaf a =>
    simp only [OutsideFactsV2.SumTree.evalRN, OutsideFactsV2.SumTree.leafVals,
      sumTreeExact, List.length_singleton, Nat.sub_self, pow_zero, one_mul] at hfin ⊢
    have ha := hl a (by simp [OutsideFactsV2.SumTree.leafVals])
    have hann : 0 ≤ a.val := by cases a <;> simp [NonnegOrBad, Float64Val.val, Float64Val.IsFin] at ha hfin ⊢; exact ha
    exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hfin, hann, le_rfl, fun _ => trivial⟩
  | add t₁ t₂ ih₁ ih₂ =>
    have hl₁ : ∀ x ∈ t₁.leafVals, NonnegOrBad x :=
      fun x hx => hl x (by simp [OutsideFactsV2.SumTree.leafVals, hx])
    have hl₂ : ∀ x ∈ t₂.leafVals, NonnegOrBad x :=
      fun x hx => hl x (by simp [OutsideFactsV2.SumTree.leafVals, hx])
    have hn₁ := sumTree_nonneg_or_bad M t₁ hl₁
    have hn₂ := sumTree_nonneg_or_bad M t₂ hl₂
    have ⟨hf₁, hf₂, hv₁, hv₂, heval, hnn⟩ :=
      isFin_add_rn_nonneg_or_bad M hn₁ hn₂ hfin
    have ⟨hla₁, _, hbd₁, heq₁⟩ := ih₁ hl₁ hf₁
    have ⟨hla₂, _, hbd₂, heq₂⟩ := ih₂ hl₂ hf₂
    have hlen_pos₁ : 1 ≤ t₁.leafVals.length := by
      clear * -; induction t₁ with | leaf _ => simp [OutsideFactsV2.SumTree.leafVals] | add a b ia ib => simp [OutsideFactsV2.SumTree.leafVals]; omega
    have hlen_pos₂ : 1 ≤ t₂.leafVals.length := by
      clear * -; induction t₂ with | leaf _ => simp [OutsideFactsV2.SumTree.leafVals] | add a b ia ib => simp [OutsideFactsV2.SumTree.leafVals]; omega
    have hsum_nn₁ : 0 ≤ sumTreeExact t₁ := by
      rw [sumTreeExact_eq_list_sum]
      exact List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        have hnx := hl₁ x hx; cases x <;> simp [NonnegOrBad, Float64Val.val] at hnx ⊢; exact hnx
    have hsum_nn₂ : 0 ≤ sumTreeExact t₂ := by
      rw [sumTreeExact_eq_list_sum]
      exact List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        have hnx := hl₂ x hx; cases x <;> simp [NonnegOrBad, Float64Val.val] at hnx ⊢; exact hnx
    have hfval₁ : IsFloat64Unbounded (t₁.evalRN M).val := by
      cases he : t₁.evalRN M <;> simp [he, Float64Val.IsFin, Float64Val.val] at hf₁ ⊢; exact ‹IsFloat64 _›.1
    have hfval₂ : IsFloat64Unbounded (t₂.evalRN M).val := by
      cases he : t₂.evalRN M <;> simp [he, Float64Val.IsFin, Float64Val.val] at hf₂ ⊢; exact ‹IsFloat64 _›.1
    refine ⟨?_, hnn, ?_, ?_⟩
    · intro x hx
      simp only [OutsideFactsV2.SumTree.leafVals, List.mem_append] at hx
      exact hx.elim (hla₁ x) (hla₂ x)
    · change (1 - u) ^ ((t₁.leafVals ++ t₂.leafVals).length - 1) *
        (sumTreeExact t₁ + sumTreeExact t₂) ≤ (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).val
      rw [heval]
      have hround := rn_add_nonneg_ge M hfval₁ hfval₂ hv₁ hv₂
      have hpow_le : max (t₁.leafVals.length - 1) (t₂.leafVals.length - 1) + 1 ≤
          (t₁.leafVals ++ t₂.leafVals).length - 1 := by
        simp only [List.length_append]; omega
      have h1 : (1 - u) ^ max (t₁.leafVals.length - 1) (t₂.leafVals.length - 1) * sumTreeExact t₁ ≤ (t₁.evalRN M).val :=
        le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one (le_max_left _ _)) hsum_nn₁) hbd₁
      have h2 : (1 - u) ^ max (t₁.leafVals.length - 1) (t₂.leafVals.length - 1) * sumTreeExact t₂ ≤ (t₂.evalRN M).val :=
        le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one (le_max_right _ _)) hsum_nn₂) hbd₂
      calc (1 - u) ^ ((t₁.leafVals ++ t₂.leafVals).length - 1) * (sumTreeExact t₁ + sumTreeExact t₂)
          ≤ (1 - u) ^ (max (t₁.leafVals.length - 1) (t₂.leafVals.length - 1) + 1) * (sumTreeExact t₁ + sumTreeExact t₂) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one one_sub_u_pos.le one_sub_u_le_one hpow_le)
              (add_nonneg hsum_nn₁ hsum_nn₂)
        _ = (1 - u) * ((1 - u) ^ max (t₁.leafVals.length - 1) (t₂.leafVals.length - 1) * sumTreeExact t₁ +
                       (1 - u) ^ max (t₁.leafVals.length - 1) (t₂.leafVals.length - 1) * sumTreeExact t₂) := by
            rw [pow_succ]; ring
        _ ≤ (1 - u) * ((t₁.evalRN M).val + (t₂.evalRN M).val) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) one_sub_u_pos.le
        _ ≤ M.rn ((t₁.evalRN M).val + (t₂.evalRN M).val) := hround
    · change (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).val < (2 : ℝ) ^ (-1022 : ℤ) →
        (M.add_rn (t₁.evalRN M) (t₂.evalRN M)).val = sumTreeExact t₁ + sumTreeExact t₂
      rw [heval]
      intro hlt
      have hsum_lt : (t₁.evalRN M).val + (t₂.evalRN M).val < (2 : ℝ) ^ (-1022 : ℤ) := by
        by_contra hge; push Not at hge
        linarith [rn_ge_pow2Neg1022 M hge]
      have hfl := isFloat64Unbounded_add_subnormal hfval₁ hfval₂ hv₁ hv₂ hsum_lt
      rw [rn_exact M hfl, heq₁ (by linarith), heq₂ (by linarith)]

private lemma bernoulli_one_sub_u (k : ℕ) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast; rw [pow_succ]
    have hmul : (1 - (n : ℝ) * u) * (1 - u) ≤ (1 - u) ^ n * (1 - u) :=
      mul_le_mul_of_nonneg_right ih one_sub_u_pos.le
    have hsq : 0 ≤ (n : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)
    linarith

private lemma entryBound_nonneg_or_bad (M : ArithModel) (cx : Bool) (E : BallMat) (i j : ℕ)
    (hh0 : (E.hi i j 0).IsFin) (hh1 : cx = true → (E.hi i j 1).IsFin)
    (hr_nn : NonnegOrBad (E.rad i j 0)) : NonnegOrBad (entryBound M cx E i j) := by
  unfold entryBound
  rw [roundUp_eq]
  have hru : NonnegOrBad (.finite (1 + (2 : ℝ) ^ (-50 : ℤ)) isFloat64_roundUp) := by
    simp only [NonnegOrBad]; positivity
  have habs_nn : ∀ x : Float64Val, x.IsFin → NonnegOrBad x.abs := by
    intro x hx; cases x <;> simp [Float64Val.IsFin, Float64Val.abs, NonnegOrBad, abs_nonneg] at hx ⊢
  have h0 : NonnegOrBad (E.hi i j 0).abs := habs_nn _ hh0
  have h1 : NonnegOrBad (if cx then (E.hi i j 1).abs else float64Zero) := by
    cases cx
    · simp [NonnegOrBad, float64Zero]
    · simp only [ite_true]; exact habs_nn _ (hh1 rfl)
  exact mul_rn_nonneg_or_bad M
    (add_rn_nonneg_or_bad M (mul_rn_nonneg_or_bad M (add_rn_nonneg_or_bad M h0 h1) hru) hr_nn) hru

private lemma entryBound_ge_norm (M : ArithModel) (cx : Bool) (E : BallMat) (i j : ℕ)
    (z : ℂ)
    (hh0 : (E.hi i j 0).IsFin) (hl0 : (E.lo i j 0).IsFin)
    (hc1 : cx = true → (E.hi i j 1).IsFin ∧ (E.lo i j 1).IsFin)
    (hr : (E.rad i j 0).IsFin) (hr0 : 0 ≤ (E.rad i j 0).val)
    (hdist : ‖z - entryValue cx (fun c => (E.hi i j c, E.lo i j c))‖ ≤ (E.rad i j 0).val)
    (hlow : ∀ c < nParts cx, |(E.lo i j c).val| ≤ 2 * u * |(E.hi i j c).val|)
    (hb_fin : (entryBound M cx E i j).IsFin) :
    ‖z‖ ≤ (entryBound M cx E i j).val := by
  have isF_of_isFin : ∀ x : Float64Val, x.IsFin → IsFloat64Unbounded x.val := by
    intro x hx; cases x <;> simp [Float64Val.IsFin, Float64Val.val] at hx ⊢; exact ‹IsFloat64 _›.1
  have habs_spec : ∀ x : Float64Val, x.IsFin →
      x.abs.IsFin ∧ x.abs.val = |x.val| ∧ NonnegOrBad x.abs ∧ IsFloat64Unbounded x.abs.val := by
    intro x hx
    cases x with
    | finite v hv =>
      have habsF : IsFloat64 |v| := ⟨by
        rcases hv.1 with ⟨m, e, hm, he, rfl⟩
        refine ⟨|m|, e, by simpa using hm, he, ?_⟩
        rw [Int.cast_abs, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)],
        by simpa using hv.2⟩
      exact ⟨trivial, rfl, abs_nonneg v, habsF.1⟩
    | _ => simp [Float64Val.IsFin] at hx
  have hru_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-50 : ℤ) := by positivity
  have hru_nb : NonnegOrBad (.finite (1 + (2 : ℝ) ^ (-50 : ℤ)) isFloat64_roundUp) := hru_pos.le
  have hA0 := habs_spec (E.hi i j 0) hh0
  have hA1 : (if cx then (E.hi i j 1).abs else float64Zero).IsFin ∧
      0 ≤ (if cx then (E.hi i j 1).abs else float64Zero).val ∧
      NonnegOrBad (if cx then (E.hi i j 1).abs else float64Zero) ∧
      IsFloat64Unbounded (if cx then (E.hi i j 1).abs else float64Zero).val := by
    cases cx
    · exact ⟨trivial, by simp [float64Zero, Float64Val.val], by simp [NonnegOrBad, float64Zero],
        ⟨0, -1074, by norm_num, le_rfl, by simp [float64Zero, Float64Val.val]⟩⟩
    · have hh1 := (hc1 rfl).1
      have hs := habs_spec (E.hi i j 1) hh1
      simp only [ite_true]
      exact ⟨hs.1, by rw [hs.2.1]; exact abs_nonneg _, hs.2.2.1, hs.2.2.2⟩
  set A0 := (E.hi i j 0).abs
  set A1 := if cx then (E.hi i j 1).abs else float64Zero
  set S0 := M.add_rn A0 A1
  set S1 := M.mul_rn S0 (.finite (1 + (2 : ℝ) ^ (-50 : ℤ)) isFloat64_roundUp)
  set S2 := M.add_rn S1 (E.rad i j 0)
  have hS0_nb := add_rn_nonneg_or_bad M hA0.2.2.1 hA1.2.2.1
  have hS1_nb := mul_rn_nonneg_or_bad M hS0_nb hru_nb
  have hr_nb : NonnegOrBad (E.rad i j 0) := by
    cases he : E.rad i j 0 <;> simp [he, Float64Val.IsFin, NonnegOrBad, Float64Val.val] at hr hr0 ⊢; exact hr0
  have hS2_nb := add_rn_nonneg_or_bad M hS1_nb hr_nb
  unfold entryBound at hb_fin ⊢
  rw [roundUp_eq] at hb_fin ⊢
  have ⟨hS2_fin, hS2_nn, hb_val, _⟩ := isFin_mul_rn_pos_right M isFloat64_roundUp hru_pos hS2_nb hb_fin
  have ⟨hS1_fin, _, hS1_nn, _, hS2_val, _⟩ := isFin_add_rn_nonneg_or_bad M hS1_nb hr_nb hS2_fin
  have ⟨hS0_fin, hS0_nn, hS1_val, _⟩ := isFin_mul_rn_pos_right M isFloat64_roundUp hru_pos hS0_nb hS1_fin
  have ⟨_, _, _, _, hS0_val, _⟩ := isFin_add_rn_nonneg_or_bad M hA0.2.2.1 hA1.2.2.1 hS0_fin
  have ha0_nn : 0 ≤ A0.val := by rw [hA0.2.1]; exact abs_nonneg _
  have ha1_nn : 0 ≤ A1.val := hA1.2.1
  have hlo0_bd : |(E.lo i j 0).val| ≤ 2 * u * A0.val := by
    rw [hA0.2.1]; exact hlow 0 (by cases cx <;> simp [nParts])
  have hlo1_bd : (if cx then |(E.lo i j 1).val| else 0) ≤ 2 * u * A1.val := by
    cases cx
    · simp [A1, float64Zero, Float64Val.val]
    · simp only [ite_true, A1]
      rw [(habs_spec (E.hi i j 1) (hc1 rfl).1).2.1]
      exact hlow 1 (by simp [nParts])
  have h_coeff : (1 + 2 * u) ≤ (1 - u) * ((1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
    unfold u; norm_num
  have h_coeff1 : (1 : ℝ) ≤ (1 - u) * ((1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
    unfold u; norm_num
  have hS1_ge : A0.val + |(E.lo i j 0).val| + A1.val + (if cx then |(E.lo i j 1).val| else 0) ≤ S1.val := by
    rw [hS1_val, hS0_val]
    by_cases hsm : A0.val + A1.val < (2 : ℝ) ^ (-1022 : ℤ)
    · have hfl := isFloat64Unbounded_add_subnormal hA0.2.2.2 hA1.2.2.2 ha0_nn ha1_nn hsm
      have hS0_eq : M.rn (A0.val + A1.val) = A0.val + A1.val := rn_exact M hfl
      have hlo0_zero : (E.lo i j 0).val = 0 := by
        apply eq_zero_of_abs_lt_eta (isF_of_isFin _ hl0)
        have hlt0 : A0.val < (2 : ℝ) ^ (-1022 : ℤ) := by linarith
        have : 2 * u * A0.val < (2 : ℝ) ^ (-1074 : ℤ) := by
          unfold u
          calc 2 * (2 : ℝ) ^ (-53 : ℤ) * A0.val
              < 2 * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) :=
                mul_lt_mul_of_pos_left hlt0 (by positivity)
            _ = (2 : ℝ) ^ (-1074 : ℤ) := by
                rw [show (2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) by simp,
                  ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                norm_num
        linarith
      have hlo1_zero : (if cx then |(E.lo i j 1).val| else 0) = 0 := by
        cases cx
        · simp
        · simp only [ite_true]
          have hzero : (E.lo i j 1).val = 0 := by
            apply eq_zero_of_abs_lt_eta (isF_of_isFin _ (hc1 rfl).2)
            have hlt1 : A1.val < (2 : ℝ) ^ (-1022 : ℤ) := by linarith
            have : 2 * u * A1.val < (2 : ℝ) ^ (-1074 : ℤ) := by
              unfold u
              calc 2 * (2 : ℝ) ^ (-53 : ℤ) * A1.val
                  < 2 * (2 : ℝ) ^ (-53 : ℤ) * (2 : ℝ) ^ (-1022 : ℤ) :=
                    mul_lt_mul_of_pos_left hlt1 (by positivity)
                _ = (2 : ℝ) ^ (-1074 : ℤ) := by
                    rw [show (2 : ℝ) * (2 : ℝ) ^ (-53 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-53 : ℤ) by simp,
                      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                    norm_num
            simp only [ite_true] at hlo1_bd
            linarith
          simp [hzero]
      rw [hS0_eq, hlo0_zero, hlo1_zero, abs_zero]
      calc A0.val + 0 + A1.val + 0 = A0.val + A1.val := by ring
        _ = M.rn (A0.val + A1.val) := hS0_eq.symm
        _ ≤ M.rn ((A0.val + A1.val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) :=
          rn_mono M (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) by positivity])
    · push Not at hsm
      have hS0_ge_p : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (A0.val + A1.val) := rn_ge_pow2Neg1022 M hsm
      have hS0_ge : (1 - u) * (A0.val + A1.val) ≤ M.rn (A0.val + A1.val) :=
        rn_ge_of_eq_or_ge M (add_nonneg ha0_nn ha1_nn) (Or.inr hsm)
      have hprod_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (A0.val + A1.val) * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) by positivity]
      have hS1_ge_p : (1 - u) * (M.rn (A0.val + A1.val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) ≤
          M.rn (M.rn (A0.val + A1.val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) :=
        rn_ge_of_eq_or_ge M (le_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)).le hprod_ge) (Or.inr hprod_ge)
      have hlin : A0.val + |(E.lo i j 0).val| + A1.val + (if cx then |(E.lo i j 1).val| else 0) ≤
          (1 + 2 * u) * (A0.val + A1.val) := by linarith
      calc A0.val + |(E.lo i j 0).val| + A1.val + (if cx then |(E.lo i j 1).val| else 0)
          ≤ (1 + 2 * u) * (A0.val + A1.val) := hlin
        _ ≤ (1 - u) * ((1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ))) * (A0.val + A1.val) :=
            mul_le_mul_of_nonneg_right h_coeff (add_nonneg ha0_nn ha1_nn)
        _ = (1 - u) * (((1 - u) * (A0.val + A1.val)) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by ring
        _ ≤ (1 - u) * (M.rn (A0.val + A1.val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
            apply mul_le_mul_of_nonneg_left _ one_sub_u_pos.le
            exact mul_le_mul_of_nonneg_right hS0_ge hru_pos.le
        _ ≤ M.rn (M.rn (A0.val + A1.val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := hS1_ge_p
  have hb_ge : S1.val + (E.rad i j 0).val ≤ (M.mul_rn S2 (.finite (1 + (2 : ℝ) ^ (-50 : ℤ)) isFloat64_roundUp)).val := by
    rw [hb_val, hS2_val]
    by_cases hsm : S1.val + (E.rad i j 0).val < (2 : ℝ) ^ (-1022 : ℤ)
    · have hfl := isFloat64Unbounded_add_subnormal (isF_of_isFin _ hS1_fin) (isF_of_isFin _ hr) hS1_nn hr0 hsm
      have hS2_eq : M.rn (S1.val + (E.rad i j 0).val) = S1.val + (E.rad i j 0).val := rn_exact M hfl
      rw [hS2_eq]
      calc S1.val + (E.rad i j 0).val
          = M.rn (S1.val + (E.rad i j 0).val) := hS2_eq.symm
        _ ≤ M.rn ((S1.val + (E.rad i j 0).val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) :=
          rn_mono M (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) by positivity])
    · push Not at hsm
      have hS2_ge_p : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (S1.val + (E.rad i j 0).val) := rn_ge_pow2Neg1022 M hsm
      have hS2_ge : (1 - u) * (S1.val + (E.rad i j 0).val) ≤ M.rn (S1.val + (E.rad i j 0).val) :=
        rn_ge_of_eq_or_ge M (add_nonneg hS1_nn hr0) (Or.inr hsm)
      have hprod_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ M.rn (S1.val + (E.rad i j 0).val) * (1 + (2 : ℝ) ^ (-50 : ℤ)) := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-50 : ℤ) by positivity]
      have hb_ge_p : (1 - u) * (M.rn (S1.val + (E.rad i j 0).val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) ≤
          M.rn (M.rn (S1.val + (E.rad i j 0).val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) :=
        rn_ge_of_eq_or_ge M (le_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)).le hprod_ge) (Or.inr hprod_ge)
      calc S1.val + (E.rad i j 0).val
          ≤ (1 - u) * ((1 - u) * (1 + (2 : ℝ) ^ (-50 : ℤ))) * (S1.val + (E.rad i j 0).val) := by
            nlinarith [add_nonneg hS1_nn hr0]
        _ = (1 - u) * (((1 - u) * (S1.val + (E.rad i j 0).val)) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by ring
        _ ≤ (1 - u) * (M.rn (S1.val + (E.rad i j 0).val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := by
            apply mul_le_mul_of_nonneg_left _ one_sub_u_pos.le
            exact mul_le_mul_of_nonneg_right hS2_ge hru_pos.le
        _ ≤ M.rn (M.rn (S1.val + (E.rad i j 0).val) * (1 + (2 : ℝ) ^ (-50 : ℤ))) := hb_ge_p
  set ev := entryValue cx (fun c => (E.hi i j c, E.lo i j c))
  have hnorm_ev : ‖ev‖ ≤ A0.val + |(E.lo i j 0).val| + A1.val + (if cx then |(E.lo i j 1).val| else 0) := by
    have hre_im : ‖ev‖ ≤ |ev.re| + |ev.im| := Complex.norm_le_abs_re_add_abs_im ev
    have hre : |ev.re| ≤ A0.val + |(E.lo i j 0).val| := by
      simp only [ev, entryValue]
      rw [hA0.2.1]
      exact abs_add_le _ _
    have him : |ev.im| ≤ A1.val + (if cx then |(E.lo i j 1).val| else 0) := by
      cases cx
      · simp [ev, entryValue, A1, float64Zero, Float64Val.val]
      · simp only [ev, entryValue, ite_true, A1]
        rw [(habs_spec (E.hi i j 1) (hc1 rfl).1).2.1]
        exact abs_add_le _ _
    linarith
  have htri : ‖z‖ ≤ ‖ev‖ + ‖z - ev‖ := by
    have := norm_add_le ev (z - ev)
    simpa using this
  linarith

private lemma schur_test {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (eps : ℝ)
    (heps : 0 ≤ eps)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, ‖A i j‖ ≤ eps)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, ‖A i j‖ ≤ eps)
    (x : Fin m → ℂ) :
    Real.sqrt (∑ i : Fin m, ‖(A.mulVec x) i‖ ^ 2) ≤ eps * Real.sqrt (∑ i : Fin m, ‖x i‖ ^ 2) := by
  have hsq : ∑ i : Fin m, ‖(A.mulVec x) i‖ ^ 2 ≤ eps ^ 2 * ∑ j : Fin m, ‖x j‖ ^ 2 := by
    have hstep1 : ∀ i : Fin m, ‖(A.mulVec x) i‖ ^ 2 ≤
        (∑ j : Fin m, ‖A i j‖) * (∑ j : Fin m, ‖A i j‖ * ‖x j‖ ^ 2) := by
      intro i
      have htri : ‖(A.mulVec x) i‖ ≤ ∑ j : Fin m, ‖A i j‖ * ‖x j‖ := by
        calc ‖(A.mulVec x) i‖
            = ‖∑ j : Fin m, A i j * x j‖ := by simp [Matrix.mulVec, dotProduct]
          _ ≤ ∑ j : Fin m, ‖A i j * x j‖ := norm_sum_le _ _
          _ = ∑ j : Fin m, ‖A i j‖ * ‖x j‖ := by simp
      have hcs : (∑ j : Fin m, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x j‖)) ^ 2 ≤
          (∑ j : Fin m, (Real.sqrt ‖A i j‖) ^ 2) *
          (∑ j : Fin m, (Real.sqrt ‖A i j‖ * ‖x j‖) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have heq1 : (∑ j : Fin m, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x j‖)) =
          ∑ j : Fin m, ‖A i j‖ * ‖x j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have heq2 : (∑ j : Fin m, (Real.sqrt ‖A i j‖) ^ 2) = ∑ j : Fin m, ‖A i j‖ := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (norm_nonneg _)
      have heq3 : (∑ j : Fin m, (Real.sqrt ‖A i j‖ * ‖x j‖) ^ 2) =
          ∑ j : Fin m, ‖A i j‖ * ‖x j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      rw [heq1, heq2, heq3] at hcs
      calc ‖(A.mulVec x) i‖ ^ 2
          ≤ (∑ j : Fin m, ‖A i j‖ * ‖x j‖) ^ 2 := by nlinarith [norm_nonneg ((A.mulVec x) i)]
        _ ≤ (∑ j : Fin m, ‖A i j‖) * (∑ j : Fin m, ‖A i j‖ * ‖x j‖ ^ 2) := hcs
    calc ∑ i : Fin m, ‖(A.mulVec x) i‖ ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin m, ‖A i j‖) * (∑ j : Fin m, ‖A i j‖ * ‖x j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hstep1 i
      _ ≤ ∑ i : Fin m, eps * (∑ j : Fin m, ‖A i j‖ * ‖x j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hrow i)
              (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      _ = eps * ∑ j : Fin m, (∑ i : Fin m, ‖A i j‖) * ‖x j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ ≤ eps * ∑ j : Fin m, eps * ‖x j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) heps
      _ = eps ^ 2 * ∑ j : Fin m, ‖x j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  calc Real.sqrt (∑ i : Fin m, ‖(A.mulVec x) i‖ ^ 2)
      ≤ Real.sqrt (eps ^ 2 * ∑ j : Fin m, ‖x j‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = eps * Real.sqrt (∑ j : Fin m, ‖x j‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps]

private lemma dot_self_re {m : ℕ} (x : Fin m → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i : Fin m, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

private lemma abs_quad_re_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (eps : ℝ)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, ‖A i j‖ ≤ eps)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, ‖A i j‖ ≤ eps)
    (x : Fin m → ℂ) :
    |(star x ⬝ᵥ A.mulVec x).re| ≤ eps * ∑ i : Fin m, ‖x i‖ ^ 2 := by
  refine le_trans (Complex.abs_re_le_norm _) ?_
  calc ‖star x ⬝ᵥ A.mulVec x‖
      = ‖∑ i : Fin m, ∑ j : Fin m, star (x i) * (A i j * x j)‖ := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Fin m, ‖∑ j : Fin m, star (x i) * (A i j * x j)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖star (x i) * (A i j * x j)‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ * (‖x i‖ * ‖x j‖) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [norm_mul, norm_star]; ring
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
    _ = (∑ i : Fin m, ‖x i‖ ^ 2 * ∑ j : Fin m, ‖A i j‖) / 2 +
        (∑ j : Fin m, ‖x j‖ ^ 2 * ∑ i : Fin m, ‖A i j‖) / 2 := by
          have h1 : ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) =
              (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ * ‖x i‖ ^ 2) / 2 +
              (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ * ‖x j‖ ^ 2) / 2 := by
            rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (∑ i : Fin m, ‖x i‖ ^ 2 * eps) / 2 + (∑ j : Fin m, ‖x j‖ ^ 2 * eps) / 2 := by
          gcongr with i _ j _
          · exact hrow i
          · exact hcol j
    _ = eps * ∑ i : Fin m, ‖x i‖ ^ 2 := by rw [← Finset.sum_mul]; ring

end NSOrbit.Rnd143Main

namespace NSOrbit

theorem rnd_143 : RND_143 := by
  intro M Lb siteR siteC cx m E bound H L hO hpass hcont hlow hH
  obtain ⟨hm_le, hbound_le, heps_lt⟩ := hpass
  set b := entryBound M cx E
  set rowVec : ℕ → Float64Val := fun i => cardSum Lb siteR m fun j => b i j
  set colVec : ℕ → Float64Val := fun j => cardSum Lb siteC m fun i => b i j
  set lsb := lineSumsBound M Lb siteR siteC cx m E
  set epsF := factorEps M Lb siteR siteC cx m E
  set eps := epsF.val
  have hb_nb : ∀ i < m, ∀ j < m, Rnd143Main.NonnegOrBad (b i j) := by
    intro i hi j hj
    have hc := hcont i hi j hj
    apply Rnd143Main.entryBound_nonneg_or_bad M cx E i j hc.1 (fun hcx => (hc.2.2.1 hcx).1)
    have hr := hc.2.2.2.1
    have hr0 := hc.2.2.2.2.1
    cases he : E.rad i j 0 <;> simp [he, Float64Val.IsFin, Rnd143Main.NonnegOrBad, Float64Val.val] at hr hr0 ⊢
    exact hr0
  have hrow_nb : ∀ i < m, Rnd143Main.NonnegOrBad (rowVec i) := by
    intro i hi
    simp only [rowVec, cardSum]
    split_ifs with hm0
    · obtain ⟨T, hperm, heval⟩ := hO.out6_torch_numpy.2.2.2.1 siteR m hm0 (fun j : Fin m => b i j)
      rw [heval]
      apply Rnd143Main.sumTree_nonneg_or_bad
      intro x hx
      have := hperm.mem_iff.mp hx
      rcases List.mem_ofFn.mp this with ⟨j, rfl⟩
      exact hb_nb i hi j.1 j.2
    · simp [Rnd143Main.NonnegOrBad, float64Zero]
  have hcol_nb : ∀ j < m, Rnd143Main.NonnegOrBad (colVec j) := by
    intro j hj
    simp only [colVec, cardSum]
    split_ifs with hm0
    · obtain ⟨T, hperm, heval⟩ := hO.out6_torch_numpy.2.2.2.1 siteC m hm0 (fun i : Fin m => b i j)
      rw [heval]
      apply Rnd143Main.sumTree_nonneg_or_bad
      intro x hx
      have := hperm.mem_iff.mp hx
      rcases List.mem_ofFn.mp this with ⟨i, rfl⟩
      exact hb_nb i.1 i.2 j hj
    · simp [Rnd143Main.NonnegOrBad, float64Zero]
  have hmaxC_nb : Rnd143Main.NonnegOrBad (maxVec m colVec) :=
    Rnd143Main.foldl_fMax_nonneg_or_bad (fun j hj => hcol_nb j (List.mem_range.mp hj))
      (List.range m) float64Zero (fun _ h => h) (by simp [Rnd143Main.NonnegOrBad, float64Zero])
  have hmaxR_nb : Rnd143Main.NonnegOrBad (maxVec m rowVec) :=
    Rnd143Main.foldl_fMax_nonneg_or_bad (fun i hi => hrow_nb i (List.mem_range.mp hi))
      (List.range m) float64Zero (fun _ h => h) (by simp [Rnd143Main.NonnegOrBad, float64Zero])
  have hlsb_nb : Rnd143Main.NonnegOrBad lsb := Rnd143Main.fMax_nonneg_or_bad hmaxC_nb hmaxR_nb
  have hsf_pos : (0 : ℝ) < 1 + (2 : ℝ) ^ (-30 : ℤ) := by positivity
  have hsf_nb : Rnd143Main.NonnegOrBad (.finite (1 + (2 : ℝ) ^ (-30 : ℤ)) Rnd143Main.isFloat64_sumFactor) :=
    hsf_pos.le
  have heps_nb : Rnd143Main.NonnegOrBad epsF := by
    change Rnd143Main.NonnegOrBad (M.mul_rn lsb sumFactor)
    rw [Rnd143Main.sumFactor_eq]
    exact Rnd143Main.mul_rn_nonneg_or_bad M hlsb_nb hsf_nb
  have hbound_fin : bound.IsFin ∧ bound.val ≤ 1 := by
    cases bound with
    | finite v hv => exact ⟨trivial, hbound_le⟩
    | negInf => cases epsF <;> simp [fLt] at heps_lt
    | posInf => simp [fLe, float64One] at hbound_le
    | nan => simp [fLe] at hbound_le
  have heps_fin : epsF.IsFin ∧ 0 ≤ eps ∧ eps < bound.val := by
    cases he : epsF with
    | finite v hv =>
      cases hb : bound with
      | finite bv hbv =>
        simp only [he, hb, fLt] at heps_lt
        simp only [he, Rnd143Main.NonnegOrBad] at heps_nb
        exact ⟨trivial, by simpa [eps, he, Float64Val.val] using heps_nb, by simpa [eps, he, hb, Float64Val.val] using heps_lt⟩
      | _ => simp [hb, Float64Val.IsFin] at hbound_fin
    | posInf =>
      cases hb : bound <;> simp [he, hb, fLt] at heps_lt hbound_fin
    | negInf => simp [he, Rnd143Main.NonnegOrBad] at heps_nb
    | nan => cases hb : bound <;> simp [he, hb, fLt] at heps_lt
  have heps_lt_one : eps < 1 := lt_of_lt_of_le heps_fin.2.2 hbound_fin.2
  have hpos_sub : 0 < 1 - eps := by linarith
  have hpos_add : 0 < 1 + eps := by linarith [heps_fin.2.1]
  have hlsb_fin_all : lsb.IsFin ∧ 0 ≤ lsb.val ∧ eps = M.rn (lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
    have heps_eq : (M.mul_rn lsb (.finite (1 + (2 : ℝ) ^ (-30 : ℤ)) Rnd143Main.isFloat64_sumFactor)).IsFin := by
      rw [← Rnd143Main.sumFactor_eq]; exact heps_fin.1
    have h := Rnd143Main.isFin_mul_rn_pos_right M Rnd143Main.isFloat64_sumFactor hsf_pos hlsb_nb heps_eq
    refine ⟨h.1, h.2.1, ?_⟩
    simpa [eps, epsF, factorEps, lsb, Rnd143Main.sumFactor_eq] using h.2.2.1
  have ⟨hmaxC_fin, hmaxR_fin, hmaxC_le, hmaxR_le⟩ :=
    Rnd143Main.isFin_fMax_args hmaxC_nb hmaxR_nb hlsb_fin_all.1
  have hrow_bd_all : ∀ i : Fin m, ∑ j : Fin m, ‖(L * H * Lᴴ - 1) i j‖ ≤ eps := by
    intro i
    have ⟨_, _, hrows⟩ := Rnd143Main.foldl_fMax_isFin_ge
      (by simp [Rnd143Main.NonnegOrBad, float64Zero])
      (fun k hk => hrow_nb k (List.mem_range.mp hk)) hmaxR_fin
    have ⟨hri_fin, hri_le⟩ := hrows i.1 (List.mem_range.mpr i.2)
    have hri_le_lsb : (rowVec i.1).val ≤ lsb.val := hri_le.trans hmaxR_le
    have hm0 : 0 < m := Nat.zero_lt_of_lt i.2
    have hcard : rowVec i.1 = Lb.reduceSumCard siteR hm0 (fun j : Fin m => b i.1 j) := by
      simp [rowVec, cardSum, hm0]
    obtain ⟨T, hperm, heval⟩ := hO.out6_torch_numpy.2.2.2.1 siteR m hm0 (fun j : Fin m => b i.1 j)
    rw [← hcard] at heval
    rw [heval] at hri_fin hri_le_lsb
    have hlT : ∀ x ∈ T.leafVals, Rnd143Main.NonnegOrBad x := by
      intro x hx
      rcases List.mem_ofFn.mp (hperm.mem_iff.mp hx) with ⟨j, rfl⟩
      exact hb_nb i.1 i.2 j.1 j.2
    have ⟨hleaf_fin, _, htree_bd, htree_eq⟩ := Rnd143Main.sumTree_eval_isFin_and_bounds M T hlT hri_fin
    have hsum_eq : Rnd143Main.sumTreeExact T = ∑ j : Fin m, (b i.1 j.1).val := by
      rw [Rnd143Main.sumTreeExact_eq_list_sum, (hperm.map Float64Val.val).sum_eq]
      simp [List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hnorm_le_b : ∑ j : Fin m, ‖(L * H * Lᴴ - 1) i j‖ ≤ ∑ j : Fin m, (b i.1 j.1).val := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hc := hcont i.1 i.2 j.1 j.2
      have hbj_fin : (b i.1 j.1).IsFin :=
        hleaf_fin (b i.1 j.1) (hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
      have heq_mat : Rnd2bA.approxFactorErrMat H L i.1 j.1 = (L * H * Lᴴ - 1) i j := by
        simp [Rnd2bA.approxFactorErrMat, i.2, j.2]
      apply Rnd143Main.entryBound_ge_norm M cx E i.1 j.1 _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      · rw [← heq_mat]; exact hc.2.2.2.2.2
      · exact hlow i.1 i.2 j.1 j.2
      · exact hbj_fin
    rw [hsum_eq] at htree_bd htree_eq
    have hlen_eq : T.leafVals.length = m := by simpa using hperm.length_eq
    rw [hlen_eq] at htree_bd
    have hnorm_nn : 0 ≤ ∑ j : Fin m, ‖(L * H * Lᴴ - 1) i j‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    rw [hlsb_fin_all.2.2]
    by_cases hsm : lsb.val < (2 : ℝ) ^ (-1022 : ℤ)
    · have hlsb_fl : IsFloat64Unbounded lsb.val := by
        cases hle : lsb <;> simp [hle, Float64Val.IsFin, Float64Val.val] at hlsb_fin_all ⊢
        exact ‹IsFloat64 _›.1
      have hri_eq := htree_eq (lt_of_le_of_lt hri_le_lsb hsm)
      calc ∑ j : Fin m, ‖(L * H * Lᴴ - 1) i j‖
          ≤ ∑ j : Fin m, (b i.1 j.1).val := hnorm_le_b
        _ = (T.evalRN M).val := hri_eq.symm
        _ ≤ lsb.val := hri_le_lsb
        _ = M.rn lsb.val := (Rnd143Main.rn_exact M hlsb_fl).symm
        _ ≤ M.rn (lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) :=
          Rnd143Main.rn_mono M (by nlinarith [hlsb_fin_all.2.1, show (0 : ℝ) ≤ (2 : ℝ) ^ (-30 : ℤ) by positivity])
    · push Not at hsm
      have hprod_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-30 : ℤ) by positivity]
      have heps_ge := Rnd143Main.rn_ge_of_eq_or_ge M
        (le_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)).le hprod_ge) (Or.inr hprod_ge)
      have hbern := Rnd143Main.bernoulli_one_sub_u (m - 1)
      have hm_cast : ((m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by exact_mod_cast (by omega : m - 1 ≤ 2 ^ 21)
      have hpow_ge : 1 - (2 : ℝ) ^ (21 : ℕ) * u ≤ (1 - u) ^ (m - 1) := by
        nlinarith [Rnd143Main.u_pos]
      have hcoeff : (1 : ℝ) ≤ (1 - u) * ((1 - (2 : ℝ) ^ (21 : ℕ) * u) * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
        unfold u; norm_num
      have hsum_b_nn : 0 ≤ ∑ j : Fin m, (b i.1 j.1).val := le_trans hnorm_nn hnorm_le_b
      calc ∑ j : Fin m, ‖(L * H * Lᴴ - 1) i j‖
          ≤ ∑ j : Fin m, (b i.1 j.1).val := hnorm_le_b
        _ ≤ (1 - u) * ((1 - (2 : ℝ) ^ (21 : ℕ) * u) * (1 + (2 : ℝ) ^ (-30 : ℤ))) *
            ∑ j : Fin m, (b i.1 j.1).val := by nlinarith
        _ = (1 - u) * (((1 - (2 : ℝ) ^ (21 : ℕ) * u) * ∑ j : Fin m, (b i.1 j.1).val) *
            (1 + (2 : ℝ) ^ (-30 : ℤ))) := by ring
        _ ≤ (1 - u) * (lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
            apply mul_le_mul_of_nonneg_left _ Rnd143Main.one_sub_u_pos.le
            apply mul_le_mul_of_nonneg_right _ hsf_pos.le
            exact le_trans (mul_le_mul_of_nonneg_right hpow_ge hsum_b_nn) (htree_bd.trans hri_le_lsb)
        _ ≤ M.rn (lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := heps_ge
  have hcol_bd_all : ∀ j : Fin m, ∑ i : Fin m, ‖(L * H * Lᴴ - 1) i j‖ ≤ eps := by
    intro j
    have ⟨_, _, hcols⟩ := Rnd143Main.foldl_fMax_isFin_ge
      (by simp [Rnd143Main.NonnegOrBad, float64Zero])
      (fun k hk => hcol_nb k (List.mem_range.mp hk)) hmaxC_fin
    have ⟨hcj_fin, hcj_le⟩ := hcols j.1 (List.mem_range.mpr j.2)
    have hcj_le_lsb : (colVec j.1).val ≤ lsb.val := hcj_le.trans hmaxC_le
    have hm0 : 0 < m := Nat.zero_lt_of_lt j.2
    have hcard : colVec j.1 = Lb.reduceSumCard siteC hm0 (fun i : Fin m => b i j.1) := by
      simp [colVec, cardSum, hm0]
    obtain ⟨T, hperm, heval⟩ := hO.out6_torch_numpy.2.2.2.1 siteC m hm0 (fun i : Fin m => b i j.1)
    rw [← hcard] at heval
    rw [heval] at hcj_fin hcj_le_lsb
    have hlT : ∀ x ∈ T.leafVals, Rnd143Main.NonnegOrBad x := by
      intro x hx
      rcases List.mem_ofFn.mp (hperm.mem_iff.mp hx) with ⟨i, rfl⟩
      exact hb_nb i.1 i.2 j.1 j.2
    have ⟨hleaf_fin, _, htree_bd, htree_eq⟩ := Rnd143Main.sumTree_eval_isFin_and_bounds M T hlT hcj_fin
    have hsum_eq : Rnd143Main.sumTreeExact T = ∑ i : Fin m, (b i.1 j.1).val := by
      rw [Rnd143Main.sumTreeExact_eq_list_sum, (hperm.map Float64Val.val).sum_eq]
      simp [List.map_ofFn, Function.comp_def, List.sum_ofFn]
    have hnorm_le_b : ∑ i : Fin m, ‖(L * H * Lᴴ - 1) i j‖ ≤ ∑ i : Fin m, (b i.1 j.1).val := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hc := hcont i.1 i.2 j.1 j.2
      have hbi_fin : (b i.1 j.1).IsFin :=
        hleaf_fin (b i.1 j.1) (hperm.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
      have heq_mat : Rnd2bA.approxFactorErrMat H L i.1 j.1 = (L * H * Lᴴ - 1) i j := by
        simp [Rnd2bA.approxFactorErrMat, i.2, j.2]
      apply Rnd143Main.entryBound_ge_norm M cx E i.1 j.1 _ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
      · rw [← heq_mat]; exact hc.2.2.2.2.2
      · exact hlow i.1 i.2 j.1 j.2
      · exact hbi_fin
    rw [hsum_eq] at htree_bd htree_eq
    have hlen_eq : T.leafVals.length = m := by simpa using hperm.length_eq
    rw [hlen_eq] at htree_bd
    have hnorm_nn : 0 ≤ ∑ i : Fin m, ‖(L * H * Lᴴ - 1) i j‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    rw [hlsb_fin_all.2.2]
    by_cases hsm : lsb.val < (2 : ℝ) ^ (-1022 : ℤ)
    · have hlsb_fl : IsFloat64Unbounded lsb.val := by
        cases hle : lsb <;> simp [hle, Float64Val.IsFin, Float64Val.val] at hlsb_fin_all ⊢
        exact ‹IsFloat64 _›.1
      have hcj_eq := htree_eq (lt_of_le_of_lt hcj_le_lsb hsm)
      calc ∑ i : Fin m, ‖(L * H * Lᴴ - 1) i j‖
          ≤ ∑ i : Fin m, (b i.1 j.1).val := hnorm_le_b
        _ = (T.evalRN M).val := hcj_eq.symm
        _ ≤ lsb.val := hcj_le_lsb
        _ = M.rn lsb.val := (Rnd143Main.rn_exact M hlsb_fl).symm
        _ ≤ M.rn (lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) :=
          Rnd143Main.rn_mono M (by nlinarith [hlsb_fin_all.2.1, show (0 : ℝ) ≤ (2 : ℝ) ^ (-30 : ℤ) by positivity])
    · push Not at hsm
      have hprod_ge : (2 : ℝ) ^ (-1022 : ℤ) ≤ lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ)) := by
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-30 : ℤ) by positivity]
      have heps_ge := Rnd143Main.rn_ge_of_eq_or_ge M
        (le_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1022 : ℤ)).le hprod_ge) (Or.inr hprod_ge)
      have hbern := Rnd143Main.bernoulli_one_sub_u (m - 1)
      have hm_cast : ((m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by exact_mod_cast (by omega : m - 1 ≤ 2 ^ 21)
      have hpow_ge : 1 - (2 : ℝ) ^ (21 : ℕ) * u ≤ (1 - u) ^ (m - 1) := by
        nlinarith [Rnd143Main.u_pos]
      have hcoeff : (1 : ℝ) ≤ (1 - u) * ((1 - (2 : ℝ) ^ (21 : ℕ) * u) * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
        unfold u; norm_num
      have hsum_b_nn : 0 ≤ ∑ i : Fin m, (b i.1 j.1).val := le_trans hnorm_nn hnorm_le_b
      calc ∑ i : Fin m, ‖(L * H * Lᴴ - 1) i j‖
          ≤ ∑ i : Fin m, (b i.1 j.1).val := hnorm_le_b
        _ ≤ (1 - u) * ((1 - (2 : ℝ) ^ (21 : ℕ) * u) * (1 + (2 : ℝ) ^ (-30 : ℤ))) *
            ∑ i : Fin m, (b i.1 j.1).val := by nlinarith
        _ = (1 - u) * (((1 - (2 : ℝ) ^ (21 : ℕ) * u) * ∑ i : Fin m, (b i.1 j.1).val) *
            (1 + (2 : ℝ) ^ (-30 : ℤ))) := by ring
        _ ≤ (1 - u) * (lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := by
            apply mul_le_mul_of_nonneg_left _ Rnd143Main.one_sub_u_pos.le
            apply mul_le_mul_of_nonneg_right _ hsf_pos.le
            exact le_trans (mul_le_mul_of_nonneg_right hpow_ge hsum_b_nn) (htree_bd.trans hcj_le_lsb)
        _ ≤ M.rn (lsb.val * (1 + (2 : ℝ) ^ (-30 : ℤ))) := heps_ge

  set A : Matrix (Fin m) (Fin m) ℂ := L * H * Lᴴ
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [A, Matrix.conjTranspose_mul, hH.eq, Matrix.mul_assoc]
  have hA_bounds : ∀ y : Fin m → ℂ,
      (1 - eps) * ∑ i : Fin m, ‖y i‖ ^ 2 ≤ (star y ⬝ᵥ A.mulVec y).re ∧
      (star y ⬝ᵥ A.mulVec y).re ≤ (1 + eps) * ∑ i : Fin m, ‖y i‖ ^ 2 := by
    intro y
    have hsplit : A = (A - 1) + 1 := by simp
    have hq := Rnd143Main.abs_quad_re_le (A - 1) eps hrow_bd_all hcol_bd_all y
    have heq : (star y ⬝ᵥ A.mulVec y).re =
        (star y ⬝ᵥ (A - 1).mulVec y).re + ∑ i : Fin m, ‖y i‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re, Rnd143Main.dot_self_re]
    have habs := abs_le.mp hq
    exact ⟨by linarith, by linarith⟩
  have hA_quad : ∀ y : Fin m → ℂ,
      star y ⬝ᵥ A.mulVec y = star (Lᴴ.mulVec y) ⬝ᵥ H.mulVec (Lᴴ.mulVec y) := by
    intro y
    simp only [A, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose L,
      ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hLct_inj : Function.Injective Lᴴ.mulVec := by
    intro x y hxy
    have hzero : Lᴴ.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hlb := (hA_bounds (x - y)).1
    have hval : (star (x - y) ⬝ᵥ A.mulVec (x - y)).re = 0 := by
      rw [hA_quad, hzero]; simp
    rw [hval] at hlb
    have hsum0 : ∑ i : Fin m, ‖(x - y) i‖ ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ i : Fin m, ‖(x - y) i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith
    have hsub0 : x - y = 0 := by
      funext i
      have hi : ‖(x - y) i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖(x - y) j‖)).mp hsum0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact sub_eq_zero.mp hsub0
  have hLct_unit : IsUnit Lᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hLct_inj (by simpa using hv0))
  have hL_unit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det] at hLct_unit ⊢
    rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero] at hLct_unit
    rw [isUnit_iff_ne_zero]
    exact fun h => hLct_unit (by simp [h])
  have hLct_mul_inv : Lᴴ * (Lᴴ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Lᴴ ((Matrix.isUnit_iff_isUnit_det _).mp hLct_unit)
  have hH_posDef : H.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH, ?_⟩
    intro u hu
    set y : Fin m → ℂ := (Lᴴ)⁻¹.mulVec u
    have hy : Lᴴ.mulVec y = u := by
      change Lᴴ.mulVec ((Lᴴ)⁻¹.mulVec u) = u
      rw [Matrix.mulVec_mulVec, hLct_mul_inv, Matrix.one_mulVec]
    have hy_ne : y ≠ 0 := fun h0 => hu (by rw [← hy, h0, Matrix.mulVec_zero])
    have hsum_pos : 0 < ∑ i : Fin m, ‖y i‖ ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by by_contra h; push Not at h; exact hy_ne (funext h)
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
    have hre_pos : 0 < (star u ⬝ᵥ H.mulVec u).re := by
      have hlb := (hA_bounds y).1
      rw [hA_quad, hy] at hlb
      nlinarith
    have him_zero : (star u ⬝ᵥ H.mulVec u).im = 0 := by
      have hreal : star u ⬝ᵥ H.mulVec u = star (star u ⬝ᵥ H.mulVec u) := by
        calc star u ⬝ᵥ H.mulVec u
            = Matrix.vecMul (star u) H ⬝ᵥ u := Matrix.dotProduct_mulVec (star u) H u
          _ = star (Hᴴ.mulVec u) ⬝ᵥ u := by rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = star (H.mulVec u) ⬝ᵥ u := by rw [hH.eq]
          _ = star (star u ⬝ᵥ H.mulVec u) := by simp [dotProduct, mul_comm]
      have := congr_arg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    exact Complex.pos_iff.mpr ⟨hre_pos, him_zero.symm⟩
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH_posDef.isUnit
  have hH_mul_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  refine ⟨heps_fin.1, heps_fin.2.1, heps_fin.2.2, hbound_fin.2,
    fun x => Rnd143Main.schur_test (A - 1) eps heps_fin.2.1 hrow_bd_all hcol_bd_all x,
    hL_unit, hH_posDef, ?_⟩
  intro x
  set u : Fin m → ℂ := H⁻¹.mulVec x
  set y : Fin m → ℂ := (Lᴴ)⁻¹.mulVec u
  set w : Fin m → ℂ := L.mulVec x
  have hu : H.mulVec u = x := by
    change H.mulVec (H⁻¹.mulVec x) = x
    rw [Matrix.mulVec_mulVec, hH_mul_inv, Matrix.one_mulVec]
  have hy : Lᴴ.mulVec y = u := by
    change Lᴴ.mulVec ((Lᴴ)⁻¹.mulVec u) = u
    rw [Matrix.mulVec_mulVec, hLct_mul_inv, Matrix.one_mulVec]
  have hAw : A.mulVec y = w := by
    simp only [A, w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hy, hu]
  have hquad_eq : star x ⬝ᵥ H⁻¹.mulVec x = star y ⬝ᵥ A.mulVec y := by
    calc star x ⬝ᵥ H⁻¹.mulVec x
        = star (H.mulVec u) ⬝ᵥ u := by change star x ⬝ᵥ u = _; rw [hu]
      _ = star u ⬝ᵥ H.mulVec u := by
          rw [Matrix.star_mulVec, hH.eq]
          exact (Matrix.dotProduct_mulVec (star u) H u).symm
      _ = star y ⬝ᵥ A.mulVec y := by rw [hA_quad, hy]
  have hquad_yw : star y ⬝ᵥ A.mulVec y = star y ⬝ᵥ w := by rw [hAw]
  have hquad_re_eq : (star x ⬝ᵥ H⁻¹.mulVec x).re = (star y ⬝ᵥ A.mulVec y).re :=
    congr_arg Complex.re hquad_eq
  rw [hquad_re_eq]
  constructor
  ·
    set c : ℝ := 1 + eps
    set v : Fin m → ℂ := w - (c : ℂ) • y
    have hnonneg : 0 ≤ (star v ⬝ᵥ A.mulVec v).re :=
      le_trans (mul_nonneg hpos_sub.le (Finset.sum_nonneg fun i _ => sq_nonneg _)) (hA_bounds v).1
    have hexpand : (star v ⬝ᵥ A.mulVec v).re =
        (star w ⬝ᵥ A.mulVec w).re - 2 * c * (∑ i : Fin m, ‖w i‖ ^ 2) + c ^ 2 * (star y ⬝ᵥ A.mulVec y).re := by
      have hwy : (star w ⬝ᵥ A.mulVec y).re = ∑ i : Fin m, ‖w i‖ ^ 2 := by
        rw [hAw]; exact Rnd143Main.dot_self_re w
      have hyw : (star y ⬝ᵥ A.mulVec w).re = ∑ i : Fin m, ‖w i‖ ^ 2 := by
        have hsym : star y ⬝ᵥ A.mulVec w = star (star w ⬝ᵥ A.mulVec y) := by
          calc star y ⬝ᵥ A.mulVec w
              = Matrix.vecMul (star y) A ⬝ᵥ w := Matrix.dotProduct_mulVec (star y) A w
            _ = Matrix.vecMul (star y) Aᴴ ⬝ᵥ w := by rw [hA_herm.eq]
            _ = star (A.mulVec y) ⬝ᵥ w := by rw [← Matrix.star_mulVec]
            _ = star (star w ⬝ᵥ A.mulVec y) := by simp [dotProduct, mul_comm]
        rw [hsym, Complex.star_def, Complex.conj_re, hwy]
      have hmul : A.mulVec v = A.mulVec w - (c : ℂ) • A.mulVec y := by
        simp [v, Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [hmul]
      have hstar : star v = star w - (c : ℂ) • star y := by
        funext i; simp [v, Complex.conj_ofReal]
      rw [hstar, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
      rw [hwy, hyw]
      ring
    have hupper := (hA_bounds w).2
    have hkey : c * (c * (star y ⬝ᵥ A.mulVec y).re - ∑ i : Fin m, ‖w i‖ ^ 2) ≥ 0 := by
      linarith
    have hkey2 : ∑ i : Fin m, ‖w i‖ ^ 2 ≤ (star y ⬝ᵥ A.mulVec y).re * c := by nlinarith
    exact (div_le_iff₀ hpos_add).mpr hkey2
  ·
    set d : ℝ := 1 - eps
    have hd_ne : d ≠ 0 := ne_of_gt hpos_sub
    have hsum_nn : 0 ≤ ∑ i : Fin m, d * ‖y i - (d⁻¹ : ℝ) • w i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg hpos_sub.le (sq_nonneg _)
    have hterm : ∀ i : Fin m,
        d * ‖y i - (d⁻¹ : ℝ) • w i‖ ^ 2 =
          d * ‖y i‖ ^ 2 - 2 * (star (y i) * w i).re + ‖w i‖ ^ 2 / d := by
      intro i
      have hnorm : ‖y i - (d⁻¹ : ℝ) • w i‖ ^ 2 =
          ‖y i‖ ^ 2 - 2 * d⁻¹ * (star (y i) * w i).re + (d⁻¹) ^ 2 * ‖w i‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.real_smul, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hnorm]; field_simp [hd_ne]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div] at hsum_nn
    have hcross : ∑ i : Fin m, (star (y i) * w i).re = (star y ⬝ᵥ A.mulVec y).re := by
      rw [hquad_yw]; simp [dotProduct, Complex.re_sum]
    rw [hcross] at hsum_nn
    have hlb := (hA_bounds y).1
    linarith
