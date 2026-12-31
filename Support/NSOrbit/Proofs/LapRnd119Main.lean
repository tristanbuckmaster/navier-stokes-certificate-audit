import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.LapRnd118Main
import NSOrbit.Proofs.LapRnd119Form
import NSOrbit.Proofs.LapRnd121Asm
import NSOrbit.Proofs.LapRnd147Aux1
import NSOrbit.Proofs.LapRnd147Aux3
import NSOrbit.Proofs.Rnd117Main
import NSOrbit.Proofs.Rnd04Main

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aB
open NSOrbit.LapRnd121Asm

namespace NSOrbit.LapRnd119Main

lemma val_nonfin {x : Float64Val} (h : ¬ x.IsFin) : x.val = 0 := by
  cases x
  · exact absurd trivial h
  all_goals rfl

lemma isFin_fin {x : Float64Val} (hx : x.IsFin) : ∃ v hv, x = .finite v hv := by
  cases x with
  | finite v hv => exact ⟨v, hv, rfl⟩
  | posInf => exact False.elim hx
  | negInf => exact False.elim hx
  | nan => exact False.elim hx

lemma abs_val_le {x : Float64Val} (hx : x.IsFin) : |x.val| ≤ omegaMax := by
  obtain ⟨v, hv, rfl⟩ := isFin_fin hx
  exact hv.2

lemma fLe_val {a b : Float64Val} (h : fLe a b) (ha : a.IsFin) (hb : b.IsFin) : a.val ≤ b.val := by
  obtain ⟨v, hv, rfl⟩ := isFin_fin ha
  obtain ⟨w, hw, rfl⟩ := isFin_fin hb
  exact h

lemma fLt_abs_fin {a b : Float64Val} (h : fLt a.abs b) : a.IsFin := by
  cases a
  · trivial
  all_goals
    exfalso
    cases b <;> exact h

lemma add_rd_small {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb)
    {a b : Float64Val} (h : (Lb.add_rd a b).IsFin) (hs : |a.val + b.val| ≤ (2 : ℝ) ^ (972 : ℤ)) :
    |(Lb.add_rd a b).val| ≤ (2 : ℝ) ^ (972 : ℤ) := by
  have hab := add_rd_fin hO h
  obtain ⟨av, ha, rfl⟩ := isFin_fin hab.1
  obtain ⟨bv, hb, rfl⟩ := isFin_fin hab.2
  have e : Lb.add_rd (.finite av ha) (.finite bv hb) =
      (M.add_ru (Float64Val.finite av ha).neg (Float64Val.finite bv hb).neg).neg := by
    rw [hO.out1_card.2.1]; rfl
  rw [e] at h ⊢
  rw [neg_isFin] at h
  rw [M.add_ru_eq] at h ⊢
  have h972 : IsFloat64 ((2 : ℝ) ^ (972 : ℤ)) :=
    RoundingBallsAux.isFloat64_zpow 972 (by norm_num) (by norm_num)
  have h' : (roundRUVal M.ru M.ru_mem (-av + -bv)).IsFin := h
  change |(roundRUVal M.ru M.ru_mem (-av + -bv)).neg.val| ≤ _
  have hs' : |-av + -bv| ≤ (2 : ℝ) ^ (972 : ℤ) := by
    have e2 : -av + -bv = -(av + bv) := by ring
    rw [e2, abs_neg]; exact hs
  have hru1 : M.ru (-av + -bv) ≤ (2 : ℝ) ^ (972 : ℤ) :=
    M.ru_least _ _ h972.1 (le_of_abs_le hs')
  have hru2 : -(2 : ℝ) ^ (972 : ℤ) ≤ M.ru (-av + -bv) :=
    le_trans (neg_le_of_abs_le hs') (M.ru_ge _)
  have hsm : |M.ru (-av + -bv)| ≤ (2 : ℝ) ^ (972 : ℤ) := abs_le.mpr ⟨hru2, hru1⟩
  have hc : |M.ru (-av + -bv)| ≤ omegaMax := by
    refine le_trans hsm (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (972 : ℤ) ≤ 1023 by norm_num)) ?_)
    have h := (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2
    rwa [abs_of_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)] at h
  unfold roundRUVal
  rw [dif_pos hc]
  change |-(M.ru (-av + -bv))| ≤ _
  rw [abs_neg]; exact hsm

lemma diag_lower {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb)
    (p : Float64Val × Float64Val) (v : Float64Val) (_hv : v.IsFin) (hv0 : 0 ≤ v.val)
    (h1 : (diagAdd M Lb p v minusOne).1.IsFin)
    (hnorm : p.1.IsFin → p.2.IsFin → |p.2.val| ≤ u * omegaMax) :
    (diagAdd M Lb p v minusOne).1.val + (diagAdd M Lb p v minusOne).2.val ≤
      p.1.val + p.2.val - v.val := by
  set x := M.mul_rn minusOne v with hx
  set se := sumExact M p.1 x with hse
  set t := Lb.add_rd p.2 se.2 with ht
  have e : diagAdd M Lb p v minusOne = sumExact M se.1 t := rfl
  have h1' : (M.add_rn se.1 t).IsFin := by
    rw [e] at h1; exact h1
  have a1 := LapRnd147Aux1.add_fin M _ _ h1'
  have hse1 : se.1.IsFin := a1.1
  have htf : t.IsFin := a1.2.1
  have rd := add_rd_fin hO htf
  have back := sumExact_back M rd.2
  have hp1 : p.1.IsFin := back.2.1
  have hp2 : p.2.IsFin := rd.1
  have hu : (0 : ℝ) ≤ u := by unfold u; positivity
  have hOm : u * omegaMax ≤ (2 : ℝ) ^ (971 : ℤ) := by
    have h : omegaMax ≤ (2 : ℝ) ^ (1024 : ℤ) := by
      unfold omegaMax
      exact sub_le_self _ (zpow_nonneg (by norm_num) _)
    refine le_trans (mul_le_mul_of_nonneg_left h hu) (le_of_eq ?_)
    unfold u
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num

  have hse2 : |se.2.val| ≤ (2 : ℝ) ^ (971 : ℤ) := by
    obtain ⟨s, hs, hseq⟩ := isFin_fin hse1
    obtain ⟨ev, hev, heeq⟩ := isFin_fin rd.2
    obtain ⟨-, -, -, -, -, -, -, -, herr⟩ :=
      (rnd_04 M p.1 x).1.2.1 s hs ev hev (Prod.ext hseq heeq)
    rw [heeq]
    show |ev| ≤ _
    refine le_trans herr (le_trans (mul_le_mul_of_nonneg_left ?_ hu) hOm)
    exact hs.2
  have htsmall : |t.val| < omegaMax := by
    have hsum : |p.2.val + se.2.val| ≤ (2 : ℝ) ^ (972 : ℤ) := by
      refine le_trans (abs_add_le _ _) ?_
      have h1 := le_trans (hnorm hp1 hp2) hOm
      have h2 : (2 : ℝ) ^ (972 : ℤ) = (2 : ℝ) ^ (971 : ℤ) + (2 : ℝ) ^ (971 : ℤ) := by
        rw [show (972 : ℤ) = 1 + 971 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
      rw [h2]; exact add_le_add h1 hse2
    refine lt_of_le_of_lt (add_rd_small hO htf hsum) ?_
    have h3 : (2 : ℝ) ^ (972 : ℤ) < (2 : ℝ) ^ (1023 : ℤ) :=
      zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (1023 : ℤ) ≤ omegaMax := by
      have := (RoundingBallsAux.isFloat64_zpow 1023 (by norm_num) (by norm_num)).2
      rwa [abs_of_nonneg (by positivity)] at this
    exact lt_of_lt_of_le h3 h4
  have h2 : (diagAdd M Lb p v minusOne).2.IsFin := by
    rw [e]
    obtain ⟨sv, hsv, hseq⟩ := isFin_fin hse1
    obtain ⟨tv, htv, hteq⟩ := isFin_fin htf
    have h11 : (sumExact M se.1 t).1.IsFin := by rw [e] at h1; exact h1
    obtain ⟨ov, hov, hoeq⟩ := isFin_fin h11
    exact (rnd_04 M se.1 t).1.2.2 sv hsv tv htv ov hov hseq hteq hoeq (by
      have := htsmall; rw [hteq] at this; exact this)
  exact (diagAdd_spec hO p v h1 h2).2.2.2 hv0

lemma sumExact_low (M : ArithModel) (a b : Float64Val) (h1 : (sumExact M a b).1.IsFin)
    (h2 : (sumExact M a b).2.IsFin) : |(sumExact M a b).2.val| ≤ u * omegaMax := by
  obtain ⟨s, hs, hseq⟩ := isFin_fin h1
  obtain ⟨ev, hev, heeq⟩ := isFin_fin h2
  obtain ⟨-, -, -, -, -, -, -, -, herr⟩ :=
    (rnd_04 M a b).1.2.1 s hs ev hev (Prod.ext hseq heeq)
  rw [heeq]
  show |ev| ≤ _
  exact le_trans herr (mul_le_mul_of_nonneg_left hs.2 (by unfold u; positivity))

lemma scale_any (M : ArithModel) {high : Bool} {E : ℤ} {x : Float64Val}
    (h : ScaleNoReport M false high E x) :
    |(scalePow2 M E x).val - x.val * (2 : ℝ) ^ E| ≤
      (if -400 ≤ E then (2 : ℝ) ^ (-1075 : ℤ) else 0) := by
  have h0 : (0 : ℝ) ≤ (if -400 ≤ E then (2 : ℝ) ^ (-1075 : ℤ) else 0) := by
    split_ifs <;> positivity
  by_cases hx : x.IsFin
  · obtain ⟨-, -, hv⟩ := rnd_113 M false high E x hx h
    rcases hv with hv | hv
    · rw [hv, sub_self, abs_zero]; exact h0
    · rw [if_pos hv.2.1]; exact hv.2.2.2
  · have hy : ¬ (scalePow2 M E x).IsFin := fun hc => hx (scale_back M hc)
    rw [val_nonfin hx, val_nonfin hy, zero_mul, sub_zero, abs_zero]; exact h0

variable (M : ArithModel) (Lb : ArithLibsV5) (I : FrontInput)

lemma magnitude_fin (i : ℕ) (h : (I.rowBound M Lb i).IsFin) : (I.magnitude M Lb i).IsFin := by
  unfold FrontInput.rowBound at h
  have h1 := (LapRnd147Aux3.mul_fin M _ _ h).1
  have h2 := (LapRnd147Aux1.add_fin M _ _ h1).2.1
  have h3 := (LapRnd147Aux3.mul_fin M _ _ h2).2.1
  exact (LapRnd147Aux1.add_fin M _ _ h3).1

lemma V0_fin (hkn : I.k ≤ I.n) (hn : I.n < 2 ^ 22) (i j c : ℕ) (hrb : (I.rowBound M Lb i).IsFin)
    (hji : j ≤ i) (hin : i < I.n) (hc : c < nParts I.cx) : FinW (I.V0 M Lb) i j c := by
  have h := (LapRnd118G.magnitude_bound M Lb I hkn hn i hin
    (magnitude_fin M Lb I i hrb)).2 j hji c hc
  exact ⟨h.1, h.2 _ rfl⟩

lemma e2_P {i : ℕ} (h : i < I.k) : I.e2 M Lb i = 0 := by
  unfold FrontInput.e2
  rw [if_pos h]

lemma v0_stage (hNR : I.NoReport M Lb) (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n)
    (hc : c < nParts I.cx) (hfin : FinW (I.V0 M Lb) i j c) :
    FinW (I.shifted M Lb) i j c ∧ -I.e2 M Lb i + -I.e2 M Lb j ≤ 900 ∧
      |val2 (I.V0 M Lb) i j c -
          val2 (I.shifted M Lb) i j c * (2 : ℝ) ^ (-I.e2 M Lb i + -I.e2 M Lb j)| ≤
        (2 : ℝ) ^ (-1074 : ℤ) := by
  by_cases hs : j ≤ i ∧ I.k ≤ i ∧ i < I.n
  · have h := scaleMat_spec M I.cx (fun i j => j ≤ i ∧ I.k ≤ i ∧ i < I.n)
      (fun i j => if j < I.k then -I.e2 M Lb i else -I.e2 M Lb i + -I.e2 M Lb j) (I.shifted M Lb)
      hNR.2.1 i j c hs hc hfin
    have hE : (if j < I.k then -I.e2 M Lb i else -I.e2 M Lb i + -I.e2 M Lb j) =
        -I.e2 M Lb i + -I.e2 M Lb j := by
      split_ifs with hj
      · rw [e2_P M Lb I hj]; ring
      · rfl
    rw [hE] at h
    exact ⟨h.1, (abs_le.mp h.2.1).2, h.2.2⟩
  · have hik : i < I.k := by
      by_contra h
      exact hs ⟨hji, not_lt.mp h, hin⟩
    have e1 : (I.V0 M Lb).hi i j c = (I.shifted M Lb).hi i j c := by
      simp only [FrontInput.V0, scaleMat]; rw [if_neg hs]
    have e2 : (I.V0 M Lb).lo i j c = (I.shifted M Lb).lo i j c := by
      simp only [FrontInput.V0, scaleMat]; rw [if_neg hs]
    unfold FinW at hfin ⊢
    rw [e1, e2] at hfin
    have h0 : -I.e2 M Lb i + -I.e2 M Lb j = 0 := by
      rw [e2_P M Lb I hik, e2_P M Lb I (lt_of_le_of_lt hji hik)]; rfl
    refine ⟨hfin, by omega, ?_⟩
    unfold val2
    rw [e1, e2, h0, zpow_zero, mul_one, sub_self, abs_zero]
    positivity

lemma shifted_stage (hO : OutsideFactsV5 M Lb) (i j c : ℕ) (hfin : FinW (I.shifted M Lb) i j c) :
    FinW (I.scaled1 M) i j c ∧
      (i = j ∧ c = 0 ∧ i < I.k → I.delta.IsFin ∧ (0 ≤ I.delta.val →
        val2 (I.shifted M Lb) i j c ≤ val2 (I.scaled1 M) i j c - I.delta.val)) ∧
      (¬ (i = j ∧ c = 0 ∧ i < I.k) → val2 (I.shifted M Lb) i j c = val2 (I.scaled1 M) i j c) := by
  by_cases hd : i = j ∧ c = 0 ∧ i < I.k
  · obtain ⟨rfl, rfl, hik⟩ := hd
    have e1 : (I.shifted M Lb).hi i i 0 =
        (diagAdd M Lb ((I.scaled1 M).hi i i 0, (I.scaled1 M).lo i i 0) I.delta minusOne).1 := by
      simp only [FrontInput.shifted, diagAddMat]; rw [if_pos ⟨trivial, trivial, hik⟩]
    have e2 : (I.shifted M Lb).lo i i 0 =
        (diagAdd M Lb ((I.scaled1 M).hi i i 0, (I.scaled1 M).lo i i 0) I.delta minusOne).2 := by
      simp only [FrontInput.shifted, diagAddMat]; rw [if_pos ⟨trivial, trivial, hik⟩]
    unfold FinW at hfin
    rw [e1, e2] at hfin
    have hsp := diagAdd_spec hO _ I.delta hfin.1 hfin.2
    refine ⟨⟨hsp.1, hsp.2.1⟩, fun _ => ⟨hsp.2.2.1, fun h0 => ?_⟩,
      fun h => absurd ⟨rfl, rfl, hik⟩ h⟩
    have hle := hsp.2.2.2 h0
    unfold val2
    rw [e1, e2]; exact hle
  · have e1 : (I.shifted M Lb).hi i j c = (I.scaled1 M).hi i j c := by
      simp only [FrontInput.shifted, diagAddMat]; rw [if_neg hd]
    have e2 : (I.shifted M Lb).lo i j c = (I.scaled1 M).lo i j c := by
      simp only [FrontInput.shifted, diagAddMat]; rw [if_neg hd]
    unfold FinW at hfin ⊢
    rw [e1, e2] at hfin
    refine ⟨hfin, fun h => absurd h hd, fun _ => ?_⟩
    unfold val2
    rw [e1, e2]

lemma scaled1_stage (hNR : I.NoReport M Lb) (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n)
    (hc : c < nParts I.cx) (hfin : FinW (I.scaled1 M) i j c) :
    |val2 (I.scaled1 M) i j c - val2 I.A i j c * (2 : ℝ) ^ (-I.e1 M i + -I.e1 M j)| ≤
      (2 : ℝ) ^ (-1074 : ℤ) :=
  (scaleMat_spec M I.cx (fun i j => j ≤ i ∧ i < I.n)
    (fun i j => -I.e1 M i + -I.e1 M j) I.A hNR.1 i j c ⟨hji, hin⟩ hc hfin).2.2

noncomputable def DD (i : ℕ) : ℝ :=
  val2 (I.scaled1 M) i i 0 - I.delta.val - val2 (I.shifted M Lb) i i 0

noncomputable def ddF (i : ℕ) : ℝ := (2 : ℝ) ^ (-(I.e M Lb i))

lemma word_spec (hO : OutsideFactsV5 M Lb) (hNR : I.NoReport M Lb) (hd0 : 0 ≤ I.delta.val)
    (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n) (hc : c < nParts I.cx)
    (hfin : FinW (I.V0 M Lb) i j c) :
    |val2 (I.V0 M Lb) i j c -
        (val2 I.A i j c * (ddF M Lb I i * ddF M Lb I j) -
          (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + DD M Lb I i else 0))| ≤
        (2 : ℝ) ^ (-173 : ℤ) ∧
      (i = j → c = 0 → i < I.k → 0 ≤ DD M Lb I i) := by
  obtain ⟨f2, hE2le, b2⟩ := v0_stage M Lb I hNR i j c hji hin hc hfin
  obtain ⟨f1, sP, sN⟩ := shifted_stage M Lb I hO i j c f2
  have b1 := scaled1_stage M Lb I hNR i j c hji hin hc f1
  have hDD : i = j → c = 0 → i < I.k → 0 ≤ DD M Lb I i := by
    intro h1 h2 h3
    have h := (sP ⟨h1, h2, h3⟩).2 hd0
    subst h1 h2
    unfold DD; linarith only [h]
  refine ⟨?_, hDD⟩
  set E1 : ℤ := -I.e1 M i + -I.e1 M j with hE1
  set E2 : ℤ := -I.e2 M Lb i + -I.e2 M Lb j with hE2
  have hdd : ddF M Lb I i * ddF M Lb I j = (2 : ℝ) ^ E1 * (2 : ℝ) ^ E2 := by
    unfold ddF FrontInput.e
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [hE1, hE2]; ring
  have hsh : val2 (I.shifted M Lb) i j c * (2 : ℝ) ^ E2 =
      val2 (I.scaled1 M) i j c * (2 : ℝ) ^ E2 -
        (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + DD M Lb I i else 0) := by
    split_ifs with h
    · have h0 : E2 = 0 := by
        rw [hE2, ← h.1, e2_P M Lb I h.2.2]; rfl
      rw [h0, zpow_zero, mul_one, mul_one]
      obtain ⟨h1, h2, -⟩ := h
      subst h1 h2
      unfold DD; ring
    · rw [sN h, sub_zero]
  have key : val2 (I.V0 M Lb) i j c -
        (val2 I.A i j c * (ddF M Lb I i * ddF M Lb I j) -
          (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + DD M Lb I i else 0)) =
      (val2 (I.V0 M Lb) i j c - val2 (I.shifted M Lb) i j c * (2 : ℝ) ^ E2) +
        (val2 (I.scaled1 M) i j c - val2 I.A i j c * (2 : ℝ) ^ E1) * (2 : ℝ) ^ E2 := by
    rw [hdd, hsh]; ring
  rw [key]
  have hE2pos : (0 : ℝ) < (2 : ℝ) ^ E2 := by positivity
  have h900 : (2 : ℝ) ^ E2 ≤ (2 : ℝ) ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hE2le
  have h2 : |(val2 (I.scaled1 M) i j c - val2 I.A i j c * (2 : ℝ) ^ E1) * (2 : ℝ) ^ E2| ≤
      (2 : ℝ) ^ (-174 : ℤ) := by
    rw [abs_mul, abs_of_pos hE2pos]
    refine le_trans (mul_le_mul b1 h900 hE2pos.le (by positivity)) (le_of_eq ?_)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  have h3 : |val2 (I.V0 M Lb) i j c - val2 (I.shifted M Lb) i j c * (2 : ℝ) ^ E2| ≤
      (2 : ℝ) ^ (-174 : ℤ) :=
    le_trans b2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add h3 h2) (le_of_eq ?_))
  rw [show (-173 : ℤ) = 1 + (-174) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

lemma herm_conj (cx : Bool) (A : PairMat) {i j : ℕ} (h : i ≠ j) :
    A.herm cx j i = conj (A.herm cx i j) := by
  unfold PairMat.herm
  rcases lt_or_gt_of_ne h with h1 | h1
  · have a : i ≤ j := by omega
    have b : ¬ j ≤ i := by omega
    rw [if_pos a, if_neg b, Complex.conj_conj]
  · have a : ¬ i ≤ j := by omega
    have b : j ≤ i := by omega
    rw [if_neg a, if_pos b]

lemma herm_low (cx : Bool) (A : PairMat) {i j : ℕ} (h : j ≤ i) :
    A.herm cx i j = ⟨val2 A i j 0, if cx then val2 A i j 1 else 0⟩ := by
  unfold PairMat.herm
  rw [if_pos h, entryValue_entry]

lemma posFrontE_symm (i j : ℕ) : ‖posFrontE M Lb I i j‖ = ‖posFrontE M Lb I j i‖ := by
  by_cases h : i = j
  · rw [h]
  · have e : posFrontE M Lb I j i = conj (posFrontE M Lb I i j) := by
      unfold posFrontE
      rw [herm_conj I.cx (I.V0 M Lb) h, herm_conj I.cx (I.S0 M Lb) h, map_sub, map_sub, map_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      · rw [apply_ite (starRingEnd ℂ), map_zero]; simp only [and_comm]
    rw [e, Complex.norm_conj]

lemma S0_last (i : ℕ) (hne : I.piecesRR M ≠ []) :
    ∃ a b : Float64Val, (I.S0 M Lb).hi i i 0 = (sumExact M a b).1 ∧
      (I.S0 M Lb).lo i i 0 = (sumExact M a b).2 := by
  obtain ⟨l, p, h⟩ : ∃ l p, I.piecesRR M = l ++ [p] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have e : (I.elim M).afterPieces M Lb (I.F M Lb) i i ((I.V0 M Lb).entry i i) (I.piecesRR M) =
      (I.elim M).subtractPiece M Lb (I.F M Lb) i i
        ((I.elim M).afterPieces M Lb (I.F M Lb) i i ((I.V0 M Lb).entry i i) l) p := by
    unfold Elim.afterPieces
    rw [h, List.foldl_append]
    rfl
  change ∃ a b : Float64Val,
    ((I.elim M).afterPieces M Lb (I.F M Lb) i i ((I.V0 M Lb).entry i i) (I.piecesRR M) 0).1 =
        (sumExact M a b).1 ∧
      ((I.elim M).afterPieces M Lb (I.F M Lb) i i ((I.V0 M Lb).entry i i) (I.piecesRR M) 0).2 =
        (sumExact M a b).2
  rw [e]
  exact ⟨_, _, rfl, rfl⟩

lemma S1_diag (hO : OutsideFactsV5 M Lb) (hAcc : I.Accepted M Lb) (hk1 : 1 ≤ I.k)
    (hblock : 0 < I.block) (i : ℕ) (hki : I.k ≤ i) (hin : i < I.n)
    (hrb0 : 0 ≤ (I.rowBound M Lb i).val) :
    val2 (I.S1 M Lb) i i 0 + (I.rowBound M Lb i).val ≤ val2 (I.S0 M Lb) i i 0 := by
  have hkn : I.k ≤ I.n := by omega
  have hne : I.piecesRR M ≠ [] := by
    have h := ((rnd_117.2.1 M I hk1 hkn hblock).2 (by omega)).1
    intro hc
    rw [hc] at h
    simp at h
  have e1 : (I.S1 M Lb).hi i i 0 = (diagAdd M Lb ((I.S0 M Lb).hi i i 0, (I.S0 M Lb).lo i i 0)
      (I.rowBound M Lb i) minusOne).1 := by
    simp only [FrontInput.S1, diagAddMat]; rw [if_pos ⟨trivial, trivial, hki, hin⟩]
  have e2 : (I.S1 M Lb).lo i i 0 = (diagAdd M Lb ((I.S0 M Lb).hi i i 0, (I.S0 M Lb).lo i i 0)
      (I.rowBound M Lb i) minusOne).2 := by
    simp only [FrontInput.S1, diagAddMat]; rw [if_pos ⟨trivial, trivial, hki, hin⟩]
  have hfin1 : ((I.S1 M Lb).hi i i 0).IsFin := by
    have h := (hAcc.2.2 i i ⟨hki, le_refl i, hin⟩ 0 (by unfold nParts; split_ifs <;> norm_num)).1
    exact (LapRnd147Aux3.mul_fin M _ _ (fLt_abs_fin (h.2.2.2 rfl))).1
  have hnorm : ((I.S0 M Lb).hi i i 0).IsFin → ((I.S0 M Lb).lo i i 0).IsFin →
      |((I.S0 M Lb).lo i i 0).val| ≤ u * omegaMax := by
    intro h1 h2
    obtain ⟨a, b, ha, hb⟩ := S0_last M Lb I i hne
    rw [ha] at h1
    rw [hb] at h2 ⊢
    exact sumExact_low M a b h1 h2
  rw [e1] at hfin1
  have h := diag_lower hO ((I.S0 M Lb).hi i i 0, (I.S0 M Lb).lo i i 0) (I.rowBound M Lb i)
    (hAcc.2.1 i hin) hrb0 hfin1 hnorm
  unfold val2
  rw [e1, e2]
  dsimp only at h
  linarith only [h]

lemma S1_same (i j c : ℕ) (h : ¬ (i = j ∧ c = 0 ∧ (I.k ≤ i ∧ i < I.n))) :
    val2 (I.S1 M Lb) i j c = val2 (I.S0 M Lb) i j c := by
  have e1 : (I.S1 M Lb).hi i j c = (I.S0 M Lb).hi i j c := by
    simp only [FrontInput.S1, diagAddMat]; rw [if_neg h]
  have e2 : (I.S1 M Lb).lo i j c = (I.S0 M Lb).lo i j c := by
    simp only [FrontInput.S1, diagAddMat]; rw [if_neg h]
  unfold val2
  rw [e1, e2]

lemma S0_split (a b : ℕ) :
    (I.S0 M Lb).herm I.cx (I.k + a) (I.k + b) =
      (I.S1 M Lb).herm I.cx (I.k + a) (I.k + b) +
        (if a = b then ((val2 (I.S0 M Lb) (I.k + a) (I.k + a) 0 -
          val2 (I.S1 M Lb) (I.k + a) (I.k + a) 0 : ℝ) : ℂ) else 0) := by
  have low : ∀ i j : ℕ, i ≠ j → (I.S0 M Lb).herm I.cx i j = (I.S1 M Lb).herm I.cx i j := by
    have l1 : ∀ i j : ℕ, j < i → (I.S0 M Lb).herm I.cx i j = (I.S1 M Lb).herm I.cx i j := by
      intro i j hji
      have h : ∀ c, val2 (I.S1 M Lb) i j c = val2 (I.S0 M Lb) i j c :=
        fun c => S1_same M Lb I i j c (fun h => by omega)
      rw [herm_low _ _ hji.le, herm_low _ _ hji.le, h, h]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [herm_conj I.cx (I.S0 M Lb) (Ne.symm hij), herm_conj I.cx (I.S1 M Lb) (Ne.symm hij),
        l1 j i h1]
    · exact l1 i j h1
  split_ifs with h
  · subst h
    have h1 : val2 (I.S1 M Lb) (I.k + a) (I.k + a) 1 = val2 (I.S0 M Lb) (I.k + a) (I.k + a) 1 :=
      S1_same M Lb I _ _ 1 (fun h => by omega)
    rw [herm_low _ _ (le_refl _), herm_low _ _ (le_refl _), h1]
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re]
      show val2 (I.S0 M Lb) (I.k + a) (I.k + a) 0 = val2 (I.S1 M Lb) (I.k + a) (I.k + a) 0 +
        (val2 (I.S0 M Lb) (I.k + a) (I.k + a) 0 - val2 (I.S1 M Lb) (I.k + a) (I.k + a) 0)
      ring
    · rw [Complex.add_im, Complex.ofReal_im, add_zero]
  · rw [add_zero]
    exact low _ _ (by omega)

lemma result_close (hAcc : I.Accepted M Lb) (a b : ℕ) (ha : a < I.n - I.k) (hb : b < I.n - I.k) :
    ‖(I.result M Lb).herm I.cx (I.k + a) (I.k + b) -
        (((2 : ℝ) ^ (I.e M Lb (I.k + a)) : ℝ) : ℂ) * (I.S1 M Lb).herm I.cx (I.k + a) (I.k + b) *
          (((2 : ℝ) ^ (I.e M Lb (I.k + b)) : ℝ) : ℂ)‖ ≤
      (if -400 ≤ I.e M Lb (I.k + a) + I.e M Lb (I.k + b) then (2 : ℝ) ^ (-1073 : ℤ) else 0) := by
  have main : ∀ a b : ℕ, a < I.n - I.k → b ≤ a →
      ‖(I.result M Lb).herm I.cx (I.k + a) (I.k + b) -
          (((2 : ℝ) ^ (I.e M Lb (I.k + a)) : ℝ) : ℂ) * (I.S1 M Lb).herm I.cx (I.k + a) (I.k + b) *
            (((2 : ℝ) ^ (I.e M Lb (I.k + b)) : ℝ) : ℂ)‖ ≤
        (if -400 ≤ I.e M Lb (I.k + a) + I.e M Lb (I.k + b) then (2 : ℝ) ^ (-1073 : ℤ) else 0) := by
    intro a b ha hba
    set i := I.k + a with hi
    set j := I.k + b with hj
    have hji : j ≤ i := by omega
    have hs : I.k ≤ j ∧ j ≤ i ∧ i < I.n := by omega
    set E := I.e M Lb i + I.e M Lb j with hE
    have hw : ∀ c < nParts I.cx, |val2 (I.result M Lb) i j c - val2 (I.S1 M Lb) i j c * (2 : ℝ) ^ E| ≤
        (if -400 ≤ E then (2 : ℝ) ^ (-1074 : ℤ) else 0) := by
      intro c hc
      have e1 : (I.result M Lb).hi i j c = scalePow2 M E ((I.S1 M Lb).hi i j c) := by
        simp only [FrontInput.result, scaleMat]; rw [if_pos hs]
      have e2 : (I.result M Lb).lo i j c = scalePow2 M E ((I.S1 M Lb).lo i j c) := by
        simp only [FrontInput.result, scaleMat]; rw [if_pos hs]
      have hN := hAcc.2.2 i j hs c hc
      have h1 := scale_any M hN.1
      have h2 := scale_any M hN.2
      unfold val2
      rw [e1, e2]
      have hsum : (if -400 ≤ E then (2 : ℝ) ^ (-1074 : ℤ) else 0) =
          (if -400 ≤ E then (2 : ℝ) ^ (-1075 : ℤ) else 0) +
            (if -400 ≤ E then (2 : ℝ) ^ (-1075 : ℤ) else 0) := by
        split_ifs
        · exact two_1075.symm
        · rw [add_zero]
      rw [hsum]
      have e : ∀ p q x y z : ℝ, p + q - (x + y) * z = (p - x * z) + (q - y * z) := by
        intros; ring
      rw [e]
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    have h0 : (0 : ℝ) ≤ (if -400 ≤ E then (2 : ℝ) ^ (-1074 : ℤ) else 0) := by
      split_ifs <;> positivity
    have h2 : (if -400 ≤ E then (2 : ℝ) ^ (-1073 : ℤ) else 0) =
        (if -400 ≤ E then (2 : ℝ) ^ (-1074 : ℤ) else 0) +
          (if -400 ≤ E then (2 : ℝ) ^ (-1074 : ℤ) else 0) := by
      split_ifs
      · rw [show (-1073 : ℤ) = 1 + (-1074) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          zpow_one]
        ring
      · rw [add_zero]
    have hE2 : (2 : ℝ) ^ E = (2 : ℝ) ^ (I.e M Lb i) * (2 : ℝ) ^ (I.e M Lb j) := by
      rw [hE, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [herm_low _ _ hji, herm_low _ _ hji, h2]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (add_le_add ?_ ?_)
    · have h := hw 0 (by unfold nParts; split_ifs <;> norm_num)
      refine le_trans (le_of_eq (congrArg abs ?_)) h
      rw [hE2]
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    · cases hcx : I.cx
      · refine le_trans (le_of_eq ?_) h0
        rw [abs_eq_zero]
        simp only [Bool.false_eq_true, if_false, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      · have h := hw 1 (by rw [hcx]; decide)
        refine le_trans (le_of_eq (congrArg abs ?_)) h
        rw [hE2]
        simp only [if_true, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
  rcases le_or_gt b a with h | h
  · exact main a b ha h
  · have hne : I.k + b ≠ I.k + a := by omega
    have e : (I.result M Lb).herm I.cx (I.k + a) (I.k + b) -
          (((2 : ℝ) ^ (I.e M Lb (I.k + a)) : ℝ) : ℂ) * (I.S1 M Lb).herm I.cx (I.k + a) (I.k + b) *
            (((2 : ℝ) ^ (I.e M Lb (I.k + b)) : ℝ) : ℂ) =
        conj ((I.result M Lb).herm I.cx (I.k + b) (I.k + a) -
          (((2 : ℝ) ^ (I.e M Lb (I.k + b)) : ℝ) : ℂ) * (I.S1 M Lb).herm I.cx (I.k + b) (I.k + a) *
            (((2 : ℝ) ^ (I.e M Lb (I.k + a)) : ℝ) : ℂ)) := by
      rw [herm_conj I.cx (I.result M Lb) hne, herm_conj I.cx (I.S1 M Lb) hne, map_sub, map_mul,
        map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
      ring
    rw [e, Complex.norm_conj, add_comm (I.e M Lb (I.k + a))]
    exact main b a hb h.le

end NSOrbit.LapRnd119Main

namespace NSOrbit

open NSOrbit.LapRnd119Main NSOrbit.LapRnd119Form

theorem rnd_119 : RND_119 := by
  intro M Lb I hO hReq hNo hAcc hbits hnAdd S'
  have hfin := hAcc.2.1
  have hbound := rnd_118 M Lb I hO hReq hNo hbits hnAdd hfin
  obtain ⟨hk1, hkn, -, hblock, -, -, -, -⟩ := hReq
  have hn22 : I.n < 2 ^ 22 := hNo.2.2.2.2.1
  have hn1 : 1 ≤ I.n := le_trans hk1 hkn
  have hnp0 : 0 < nParts I.cx := by unfold nParts; split_ifs <;> norm_num
  have hn0 : (0 : ℝ) ≤ (I.n : ℝ) := Nat.cast_nonneg _
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg _
  have hu2' : u ^ 2 = (2 : ℝ) ^ (-106 : ℤ) := by
    unfold u
    rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  set rb : ℕ → ℝ := fun i => (I.rowBound M Lb i).val with hrb
  set r : ℕ → ℝ := fun i => ∑ j ∈ Finset.range I.n, ‖posFrontE M Lb I i j‖ with hr
  have hrle : ∀ i < I.n, r i + 4 * (I.n : ℝ) * u ^ 2 ≤ rb i := fun i hi => hbound i hi
  have hr0 : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hrb0 : ∀ i < I.n, 0 ≤ rb i := by
    intro i hi
    have h1 : 0 ≤ 4 * (I.n : ℝ) * u ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hn0) hu2
    linarith only [hrle i hi, hr0 i, h1]

  have hV0 : ∀ i j c, j ≤ i → i < I.n → c < nParts I.cx → FinW (I.V0 M Lb) i j c :=
    fun i j c hji hin hc => V0_fin M Lb I hkn hn22 i j c (hfin i hin) hji hin hc
  have hdfin : I.delta.IsFin := by
    have h0n : 0 < I.n := by omega
    have h := hV0 0 0 0 (le_refl _) h0n hnp0
    have f2 := (v0_stage M Lb I hNo 0 0 0 (le_refl _) h0n hnp0 h).1
    exact ((shifted_stage M Lb I hO 0 0 0 f2).2.1 ⟨rfl, rfl, by omega⟩).1
  have hdelta : ∀ i < I.k, rb i ≤ I.delta.val := by
    intro i hi
    exact fLe_val (hAcc.1 i hi) (hfin i (lt_of_lt_of_le hi hkn)) hdfin
  have hd0 : 0 ≤ I.delta.val :=
    le_trans (hrb0 0 (by omega)) (hdelta 0 (by omega))
  set shift : ℕ → ℝ := fun i => if i < I.k then I.delta.val + DD M Lb I i else 0 with hshift
  have hDD : ∀ i < I.k, 0 ≤ DD M Lb I i := by
    intro i hi
    have hin : i < I.n := lt_of_lt_of_le hi hkn
    exact (word_spec M Lb I hO hNo hd0 i i 0 (le_refl _) hin hnp0
      (hV0 i i 0 (le_refl _) hin hnp0)).2 rfl rfl hi
  set V0h : ℕ → ℕ → ℂ := (I.V0 M Lb).herm I.cx with hV0h
  set Ah : ℕ → ℕ → ℂ := I.A.herm I.cx with hAh
  set La : ℕ → ℕ → ℂ := fun i j => V0h i j - (ddF M Lb I i : ℂ) * Ah i j * (ddF M Lb I j : ℂ) +
    (if i = j then (shift i : ℂ) else 0) with hLa
  have hLalow : ∀ i j, j ≤ i → i < I.n → ‖La i j‖ ≤ (2 : ℝ) ^ (-172 : ℤ) := by
    intro i j hji hin
    have hw : ∀ c < nParts I.cx, |val2 (I.V0 M Lb) i j c -
        (val2 I.A i j c * (ddF M Lb I i * ddF M Lb I j) -
          (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + DD M Lb I i else 0))| ≤
        (2 : ℝ) ^ (-173 : ℤ) :=
      fun c hc => (word_spec M Lb I hO hNo hd0 i j c hji hin hc (hV0 i j c hji hin hc)).1
    have h172 : (2 : ℝ) ^ (-172 : ℤ) = (2 : ℝ) ^ (-173 : ℤ) + (2 : ℝ) ^ (-173 : ℤ) := by
      rw [show (-172 : ℤ) = 1 + (-173) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_one]
      ring
    have hre : (if i = j then (shift i : ℂ) else 0).re =
        (if i = j ∧ (0 : ℕ) = 0 ∧ i < I.k then I.delta.val + DD M Lb I i else 0) := by
      by_cases h1 : i = j
      · rw [if_pos h1, Complex.ofReal_re]
        simp only [hshift]
        by_cases h2 : i < I.k
        · rw [if_pos h2, if_pos ⟨h1, trivial, h2⟩]
        · rw [if_neg h2, if_neg (fun h => h2 h.2.2)]
      · rw [if_neg h1, if_neg (fun h => h1 h.1), Complex.zero_re]
    have him : (if i = j then (shift i : ℂ) else 0).im = 0 := by
      split_ifs
      · exact Complex.ofReal_im _
      · exact Complex.zero_im
    have eV : V0h i j = ⟨val2 (I.V0 M Lb) i j 0,
        if I.cx then val2 (I.V0 M Lb) i j 1 else 0⟩ := herm_low _ _ hji
    have eA : Ah i j = ⟨val2 I.A i j 0, if I.cx then val2 I.A i j 1 else 0⟩ := herm_low _ _ hji
    rw [h172]
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) (add_le_add ?_ ?_)
    · refine le_trans (le_of_eq (congrArg abs ?_)) (hw 0 hnp0)
      simp only [hLa, Complex.add_re, Complex.sub_re, hre, eV, eA, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · cases hcx : I.cx
      · refine le_trans (le_of_eq ?_) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        rw [abs_eq_zero]
        simp only [hLa, Complex.add_im, Complex.sub_im, him, eV, eA, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcx, Bool.false_eq_true, if_false]
        ring
      · have h := hw 1 (by rw [hcx]; decide)
        rw [if_neg (fun h : i = j ∧ (1 : ℕ) = 0 ∧ i < I.k => absurd h.2.1 (by norm_num)),
          sub_zero] at h
        refine le_trans (le_of_eq (congrArg abs ?_)) h
        simp only [hLa, Complex.add_im, Complex.sub_im, him, eV, eA, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hcx, if_true]
        ring
  have hLab : ∀ i < I.n, ∀ j < I.n, ‖La i j‖ ≤ (2 : ℝ) ^ (-172 : ℤ) := by
    intro i hi j hj
    rcases le_or_gt j i with h | h
    · exact hLalow i j h hi
    · have hne : j ≠ i := by omega
      have e : La i j = conj (La j i) := by
        simp only [hLa, if_neg hne, if_neg (Ne.symm hne), add_zero, map_sub, map_mul,
          Complex.conj_ofReal]
        rw [hV0h, hAh, herm_conj I.cx (I.V0 M Lb) hne, herm_conj I.cx I.A hne]
        ring
      rw [e, Complex.norm_conj]
      exact hLalow j i h.le hj
  have h172 : (2 : ℝ) ^ (-172 : ℤ) ≤ u ^ 2 := by
    rw [hu2']; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h672 : (2 : ℝ) ^ (-672 : ℤ) ≤ u ^ 2 := by
    rw [hu2']; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

  set S0h : ℕ → ℕ → ℂ := (I.S0 M Lb).herm I.cx with hS0h
  set S1h : ℕ → ℕ → ℂ := (I.S1 M Lb).herm I.cx with hS1h
  set gap : ℕ → ℝ := fun a => val2 (I.S0 M Lb) (I.k + a) (I.k + a) 0 -
    val2 (I.S1 M Lb) (I.k + a) (I.k + a) 0 with hgap
  have hgaprb : ∀ a < I.n - I.k, rb (I.k + a) ≤ gap a := by
    intro a ha
    have hin : I.k + a < I.n := by omega
    have h := S1_diag M Lb I hO hAcc hk1 hblock (I.k + a) (Nat.le_add_right _ _) hin
      (hrb0 _ hin)
    simp only [hgap, hrb]
    linarith only [h]
  have main : ∀ x : ℕ → ℂ,
      2 * (I.n : ℝ) * u ^ 2 *
          (∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2) +
        hermForm S' (fun a => x (I.k + a)) (I.n - I.k) ≤
      hermForm Ah x I.n := by
    intro x
    set y : ℕ → ℂ := fun i => (((2 : ℝ) ^ (I.e M Lb i) : ℝ) : ℂ) * x i with hy
    set Y : ℕ → ℝ := fun i => ‖y i‖ ^ 2 with hY
    have hY0 : ∀ i, 0 ≤ Y i := fun i => sq_nonneg _
    have hdd1 : ∀ i, ddF M Lb I i * (2 : ℝ) ^ (I.e M Lb i) = 1 := by
      intro i
      unfold ddF
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
    have hxy : (fun i => (ddF M Lb I i : ℂ) * y i) = x := by
      funext i
      simp only [hy]
      rw [← mul_assoc, ← Complex.ofReal_mul, hdd1, Complex.ofReal_one, one_mul]

    have hA : hermForm Ah x I.n = hermForm V0h y I.n + (∑ i ∈ Finset.range I.n, shift i * Y i) +
        hermForm (fun i j => -La i j) y I.n := by
      have h1 := form_scale (ddF M Lb I) Ah y I.n
      rw [hxy] at h1
      rw [← h1]
      have h2 : hermForm (fun i j => (ddF M Lb I i : ℂ) * Ah i j * (ddF M Lb I j : ℂ)) y I.n =
          hermForm (fun i j => (V0h i j + (if i = j then (shift i : ℂ) else 0)) + -La i j)
            y I.n := by
        refine form_congr fun i _ j _ => ?_
        simp only [hLa]; ring
      rw [h2, form_add (fun i j => V0h i j + (if i = j then (shift i : ℂ) else 0))
        (fun i j => -La i j), form_add V0h (fun i j => if i = j then (shift i : ℂ) else 0),
        form_diag shift]
    have hLaf : |hermForm (fun i j => -La i j) y I.n| ≤
        ∑ i ∈ Finset.range I.n, ((I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i := by
      have h := form_abs_le (fun i j => -La i j) y y I.n (fun _ _ => (2 : ℝ) ^ (-172 : ℤ))
        (fun _ _ _ _ => rfl)
        (fun i hi j hj => by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hLab i hi j hj) (norm_nonneg _)) (norm_nonneg _))
        (fun _ _ _ _ => zpow_nonneg (by norm_num) _)
      simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

    have hV : hermForm V0h y I.n =
        hermForm (fun i j => ∑ c ∈ Finset.range I.k,
          factorEntry I.cx (I.F M Lb) I.k i c *
            conj (factorEntry I.cx (I.F M Lb) I.k j c)) y I.n +
        hermForm (fun a b => S0h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) +
        hermForm (posFrontE M Lb I) y I.n := by
      rw [← form_block S0h y I.k I.n hkn, ← form_add, ← form_add]
      refine form_congr fun i _ j _ => ?_
      simp only [posFrontE, hV0h, hS0h]
      ring
    have hE : -(∑ i ∈ Finset.range I.n, r i * Y i) ≤ hermForm (posFrontE M Lb I) y I.n := by
      have h := form_abs_le (posFrontE M Lb I) y y I.n (fun i j => ‖posFrontE M Lb I i j‖)
        (fun i _ j _ => posFrontE_symm M Lb I i j) (fun _ _ _ _ => le_refl _)
        (fun _ _ _ _ => norm_nonneg _)
      exact (abs_le.mp h).1
    have hgram := form_gram_nonneg (factorEntry I.cx (I.F M Lb) I.k) I.k y I.n

    have hS : hermForm (fun a b => S0h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) =
        hermForm (fun a b => S1h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) +
          ∑ a ∈ Finset.range (I.n - I.k), gap a * Y (I.k + a) := by
      have h1 : hermForm (fun a b => S0h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) =
          hermForm (fun a b => S1h (I.k + a) (I.k + b) + (if a = b then (gap a : ℂ) else 0))
            (fun a => y (I.k + a)) (I.n - I.k) :=
        form_congr fun a _ b _ => S0_split M Lb I a b
      rw [h1, form_add (fun a b => S1h (I.k + a) (I.k + b))
        (fun a b => if a = b then (gap a : ℂ) else 0), form_diag gap]

    have hS' : hermForm S' (fun a => x (I.k + a)) (I.n - I.k) ≤
        hermForm (fun a b => S1h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) +
          ∑ a ∈ Finset.range (I.n - I.k),
            (((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
      set d' : ℕ → ℝ := fun a => (2 : ℝ) ^ (I.e M Lb (I.k + a)) with hd'
      set L' : ℕ → ℕ → ℂ := fun a b =>
        S' a b - (d' a : ℂ) * S1h (I.k + a) (I.k + b) * (d' b : ℂ) with hL'
      have h1 : hermForm S' (fun a => x (I.k + a)) (I.n - I.k) =
          hermForm (fun a b => (d' a : ℂ) * S1h (I.k + a) (I.k + b) * (d' b : ℂ))
              (fun a => x (I.k + a)) (I.n - I.k) +
            hermForm L' (fun a => x (I.k + a)) (I.n - I.k) := by
        rw [← form_add]
        refine form_congr fun a _ b _ => ?_
        simp only [hL']; ring
      have h2 : hermForm (fun a b => (d' a : ℂ) * S1h (I.k + a) (I.k + b) * (d' b : ℂ))
            (fun a => x (I.k + a)) (I.n - I.k) =
          hermForm (fun a b => S1h (I.k + a) (I.k + b)) (fun a => y (I.k + a)) (I.n - I.k) :=
        form_scale d' (fun a b => S1h (I.k + a) (I.k + b)) (fun a => x (I.k + a)) (I.n - I.k)
      have hxn : ∀ i, ‖x i‖ = ddF M Lb I i * ‖y i‖ := by
        intro i
        have h := congrFun hxy i
        rw [← h, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
        unfold ddF; exact zpow_nonneg (by norm_num) _
      have h3 : |hermForm L' (fun a => x (I.k + a)) (I.n - I.k)| ≤
          ∑ a ∈ Finset.range (I.n - I.k),
            (((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
        have h := form_abs_le L' (fun a => x (I.k + a)) (fun a => y (I.k + a)) (I.n - I.k)
          (fun _ _ => (2 : ℝ) ^ (-672 : ℤ)) (fun _ _ _ _ => rfl)
          (fun a ha b hb => by
            have hc := result_close M Lb I hAcc a b ha hb
            change ‖L' a b‖ ≤ _ at hc
            have hy0 := norm_nonneg (y (I.k + a))
            have hy1 := norm_nonneg (y (I.k + b))
            have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-672 : ℤ) := zpow_nonneg (by norm_num) _
            split_ifs at hc with hE
            · have hdd : ddF M Lb I (I.k + a) * ddF M Lb I (I.k + b) ≤ (2 : ℝ) ^ (400 : ℤ) := by
                unfold ddF
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                exact zpow_le_zpow_right₀ (by norm_num) (by omega)
              have hdn : 0 ≤ ddF M Lb I (I.k + a) * ddF M Lb I (I.k + b) := by
                unfold ddF; exact mul_nonneg (zpow_nonneg (by norm_num) _)
                  (zpow_nonneg (by norm_num) _)
              have hbound : ‖L' a b‖ * (ddF M Lb I (I.k + a) * ddF M Lb I (I.k + b)) ≤
                  (2 : ℝ) ^ (-672 : ℤ) := by
                refine le_trans (mul_le_mul hc hdd hdn (zpow_nonneg (by norm_num) _)) ?_
                rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
              rw [hxn, hxn]
              have e : ∀ l p q s t : ℝ, l * (p * s) * (q * t) = (l * (p * q)) * s * t := by
                intros; ring
              rw [e]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hy0) hy1
            · have hz : ‖L' a b‖ = 0 := le_antisymm hc (norm_nonneg _)
              rw [hz, zero_mul, zero_mul]
              exact mul_nonneg (mul_nonneg h0 hy0) hy1)
          (fun _ _ _ _ => zpow_nonneg (by norm_num) _)
        simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
      rw [h1, h2]
      exact add_le_add (le_refl _) (le_trans (le_abs_self _) h3)

    have hsum : 2 * (I.n : ℝ) * u ^ 2 * (∑ i ∈ Finset.range I.k, Y i) ≤
        (∑ i ∈ Finset.range I.n, (shift i - r i - (I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i) +
          ∑ a ∈ Finset.range (I.n - I.k),
            (gap a - ((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
      have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range I.n, f i =
          (∑ i ∈ Finset.range I.k, f i) + ∑ a ∈ Finset.range (I.n - I.k), f (I.k + a) := by
        intro f
        conv_lhs => rw [show I.n = I.k + (I.n - I.k) by omega]
        exact Finset.sum_range_add f I.k (I.n - I.k)
      have hn172 : (I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ) ≤ (I.n : ℝ) * u ^ 2 :=
        mul_le_mul_of_nonneg_left h172 hn0
      have hn672 : ((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ) ≤ (I.n : ℝ) * u ^ 2 :=
        mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) h672 (zpow_nonneg (by norm_num) _) hn0
      have hnu : 0 ≤ (I.n : ℝ) * u ^ 2 := mul_nonneg hn0 hu2
      rw [hsplit, add_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine le_trans (le_of_eq (add_zero _).symm) (add_le_add ?_ ?_)
      · refine Finset.sum_le_sum fun i hi => ?_
        have hik := Finset.mem_range.mp hi
        have hin : i < I.n := lt_of_lt_of_le hik hkn
        refine mul_le_mul_of_nonneg_right ?_ (hY0 i)
        have h1 : shift i = I.delta.val + DD M Lb I i := by
          simp only [hshift]; rw [if_pos hik]
        have h2 := hDD i hik
        have h3 := hdelta i hik
        have h4 := hrle i hin
        linarith only [h1, h2, h3, h4, hn172, hnu]
      · refine Finset.sum_nonneg fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        have hin : I.k + a < I.n := by omega
        rw [← add_mul]
        refine mul_nonneg ?_ (hY0 _)
        have h1 : shift (I.k + a) = 0 := by
          simp only [hshift]; rw [if_neg (by omega)]
        have h3 := hgaprb a ha'
        have h4 := hrle _ hin
        linarith only [h1, h3, h4, hn172, hn672, hnu]
    have hY4 : ∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2 =
        ∑ i ∈ Finset.range I.k, Y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hY, hy]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg (by norm_num) _), mul_pow,
        show (4 : ℝ) = 2 * 2 by norm_num, mul_zpow, sq ((2 : ℝ) ^ (I.e M Lb i))]
    have hsplit3 : ∑ i ∈ Finset.range I.n, (shift i - r i - (I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i =
        (∑ i ∈ Finset.range I.n, shift i * Y i) - (∑ i ∈ Finset.range I.n, r i * Y i) -
          ∑ i ∈ Finset.range I.n, ((I.n : ℝ) * (2 : ℝ) ^ (-172 : ℤ)) * Y i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsplit2 : ∑ a ∈ Finset.range (I.n - I.k),
          (gap a - ((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) =
        (∑ a ∈ Finset.range (I.n - I.k), gap a * Y (I.k + a)) -
          ∑ a ∈ Finset.range (I.n - I.k),
            (((I.n - I.k : ℕ) : ℝ) * (2 : ℝ) ^ (-672 : ℤ)) * Y (I.k + a) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hY4, hA, hV, hS]
    have hLa1 := (abs_le.mp hLaf).1
    linarith only [hsum, hsplit3, hsplit2, hS', hE, hgram, hLa1]
  refine ⟨main, fun x hx0 hx1 => ?_⟩
  have h := main x
  have hR : hermForm S' (fun a => x (I.k + a)) (I.n - I.k) = 0 := by
    unfold hermForm
    rw [Finset.sum_eq_zero, Complex.zero_re]
    intro a _
    refine Finset.sum_eq_zero fun b _ => ?_
    dsimp only
    rw [hx0 (I.k + b) (Nat.le_add_right _ _), mul_zero]
  rw [hR, add_zero] at h
  obtain ⟨i0, hi0, hxi⟩ := hx1
  have hpos : 0 < ∑ i ∈ Finset.range I.k, (4 : ℝ) ^ (I.e M Lb i) * ‖x i‖ ^ 2 := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (zpow_nonneg (by norm_num) _) (sq_nonneg _))
      ⟨i0, Finset.mem_range.mpr hi0, mul_pos (zpow_pos (by norm_num) _) ?_⟩
    exact pow_pos (norm_pos_iff.mpr hxi) 2
  have hc : 0 < 2 * (I.n : ℝ) * u ^ 2 := by
    have h1 : (0 : ℝ) < (I.n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < u ^ 2 := by
      rw [hu2']; exact zpow_pos (by norm_num) _
    exact mul_pos (mul_pos (by norm_num) h1) h2
  exact lt_of_lt_of_le (mul_pos hc hpos) h

end NSOrbit
