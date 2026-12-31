import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd112Main
import NSOrbit.Proofs.Rnd113Main
import NSOrbit.Proofs.Rnd120Main
import NSOrbit.Proofs.Rnd141Aux

open scoped BigOperators Classical ComplexConjugate
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aB

namespace NSOrbit.LapRnd121Asm

lemma neg_isFin (x : Float64Val) : x.neg.IsFin ↔ x.IsFin := by
  cases x <;> simp [Float64Val.neg, Float64Val.IsFin]

lemma add_ru_fin (M : ArithModel) {a b : Float64Val} (h : (M.add_ru a b).IsFin) :
    a.IsFin ∧ b.IsFin := by
  rw [M.add_ru_eq] at h
  cases a <;> cases b <;> simp_all [ieeeAdd, Float64Val.IsFin]

lemma add_rd_fin {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb)
    {a b : Float64Val} (h : (Lb.add_rd a b).IsFin) : a.IsFin ∧ b.IsFin := by
  rw [hO.out1_card.2.1] at h
  unfold OutsideFactsV2.addRD at h
  rw [neg_isFin] at h
  have h' := add_ru_fin M h
  rwa [neg_isFin, neg_isFin] at h'

lemma sumExact_back (M : ArithModel) {a b : Float64Val} (h : (sumExact M a b).2.IsFin) :
    (sumExact M a b).1.IsFin ∧ a.IsFin ∧ b.IsFin := by
  have key := (rnd_04 M a b).1.1
  refine ⟨?_, ?_, ?_⟩ <;> by_contra hc
  · exact key (Or.inl hc) h
  · exact key (Or.inr (Or.inl hc)) h
  · exact key (Or.inr (Or.inr hc)) h

lemma diagAdd_spec {M : ArithModel} {Lb : ArithLibsV5} (hO : OutsideFactsV5 M Lb)
    (p : Float64Val × Float64Val) (v : Float64Val)
    (h1 : (diagAdd M Lb p v minusOne).1.IsFin) (h2 : (diagAdd M Lb p v minusOne).2.IsFin) :
    p.1.IsFin ∧ p.2.IsFin ∧ v.IsFin ∧
      (0 ≤ v.val →
        (diagAdd M Lb p v minusOne).1.val + (diagAdd M Lb p v minusOne).2.val ≤
          p.1.val + p.2.val - v.val) := by
  have back : p.1.IsFin ∧ p.2.IsFin ∧ v.IsFin := by
    have h2' := h2
    unfold diagAdd at h2'
    dsimp only at h2'
    obtain ⟨-, -, hl⟩ := sumExact_back M h2'
    have hrd := add_rd_fin hO hl
    obtain ⟨-, hp1, hx⟩ := sumExact_back M hrd.2
    exact ⟨hp1, hrd.1, (Rnd141Aux.isFin_mul_rn_args hx).2⟩
  exact ⟨back.1, back.2.1, back.2.2, fun h0 =>
    rnd_112 M Lb p v hO back.1 back.2.1 back.2.2 h0 h1 h2⟩

lemma scale_back (M : ArithModel) {E : ℤ} {x : Float64Val} (h : (scalePow2 M E x).IsFin) :
    x.IsFin := by
  unfold scalePow2 at h
  split_ifs at h with h1
  · exact h
  · exact (Rnd141Aux.isFin_mul_rn_args h).1

lemma scale_val (M : ArithModel) {high : Bool} {E : ℤ} {x : Float64Val} (hx : x.IsFin)
    (h : ScaleNoReport M false high E x) :
    |E| ≤ 900 ∧ (scalePow2 M E x).IsFin ∧
      |(scalePow2 M E x).val - x.val * (2 : ℝ) ^ E| ≤ (2 : ℝ) ^ (-1075 : ℤ) := by
  obtain ⟨hE, hy, hv⟩ := rnd_113 M false high E x hx h
  refine ⟨hE, hy, ?_⟩
  rcases hv with hv | hv
  · rw [hv, sub_self, abs_zero]; positivity
  · exact hv.2.2.2

lemma two_1075 : (2 : ℝ) ^ (-1075 : ℤ) + (2 : ℝ) ^ (-1075 : ℤ) = (2 : ℝ) ^ (-1074 : ℤ) := by
  rw [show (-1074 : ℤ) = 1 + (-1075) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

def FinW (A : PairMat) (i j c : ℕ) : Prop := (A.hi i j c).IsFin ∧ (A.lo i j c).IsFin

noncomputable def val2 (A : PairMat) (i j c : ℕ) : ℝ := (A.hi i j c).val + (A.lo i j c).val

lemma entryValue_entry (cx : Bool) (A : PairMat) (i j : ℕ) :
    entryValue cx (A.entry i j) = ⟨val2 A i j 0, if cx then val2 A i j 1 else 0⟩ := rfl

lemma scaleMat_spec (M : ArithModel) (cx : Bool) (stored : ℕ → ℕ → Prop) (E : ℕ → ℕ → ℤ)
    (A : PairMat) (hNR : ScaleMatNoReport M cx stored E A) (i j c : ℕ) (hs : stored i j)
    (hc : c < nParts cx) (hfin : FinW (scaleMat M stored E A) i j c) :
    FinW A i j c ∧ |E i j| ≤ 900 ∧
      |val2 (scaleMat M stored E A) i j c - val2 A i j c * (2 : ℝ) ^ (E i j)| ≤
        (2 : ℝ) ^ (-1074 : ℤ) := by
  have e1 : (scaleMat M stored E A).hi i j c = scalePow2 M (E i j) (A.hi i j c) := by
    simp only [scaleMat, if_pos hs]
  have e2 : (scaleMat M stored E A).lo i j c = scalePow2 M (E i j) (A.lo i j c) := by
    simp only [scaleMat, if_pos hs]
  unfold FinW at hfin ⊢
  unfold val2
  rw [e1, e2] at hfin ⊢
  have h1 := scale_back M hfin.1
  have h2 := scale_back M hfin.2
  have hn := hNR i j hs c hc
  have v1 := scale_val M h1 hn.1
  have v2 := scale_val M h2 hn.2
  refine ⟨⟨h1, h2⟩, v1.1, ?_⟩
  rw [← two_1075]
  have e : ∀ a b x y z : ℝ, a + b - (x + y) * z = (a - x * z) + (b - y * z) := by
    intros; ring
  rw [e]
  exact le_trans (abs_add_le _ _) (add_le_add v1.2.2 v2.2.2)

section
variable (M : ArithModel) (Lb : ArithLibsV5) (I : DenseInput)

lemma e2_nonneg (i : ℕ) : 0 ≤ I.e2 i := by
  unfold DenseInput.e2
  split_ifs
  · exact le_refl _
  · exact le_max_right _ _

lemma e2_P {i : ℕ} (h : i < I.k) : I.e2 i = 0 := by
  unfold DenseInput.e2
  rw [if_pos h]

noncomputable def dd (t : ℕ) : ℝ := (2 : ℝ) ^ (-(I.expo M Lb t))

lemma dd_pos (t : ℕ) : 0 < dd M Lb I t := by unfold dd; positivity

noncomputable def vv (i : ℕ) : ℝ :=
  if formsOf I.parts = [] then 0
  else (pendingSurplus M (formsOf I.parts) (I.pe M) i).val

noncomputable def D1 (i : ℕ) : ℝ :=
  if formsOf I.parts = [] then 0
  else val2 (assembled M I.cx I.parts (I.pe M)) i i 0 - vv M I i - val2 (I.start M Lb) i i 0

noncomputable def D2 (i : ℕ) : ℝ :=
  val2 (I.scaled1 M Lb) i i 0 - I.delta.val - val2 (I.shifted M Lb) i i 0

lemma start_spec (hO : OutsideFactsV5 M Lb)
    (hv0 : ∀ i < I.n, 0 ≤ vv M I i)
    (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n) (hfin : FinW (I.start M Lb) i j c) :
    val2 (I.start M Lb) i j c =
        val2 (assembled M I.cx I.parts (I.pe M)) i j c -
          (if i = j ∧ c = 0 then vv M I i + D1 M Lb I i else 0) ∧
      (i = j → c = 0 → 0 ≤ D1 M Lb I i) := by
  by_cases hf : formsOf I.parts = []
  · have hs : I.start M Lb = assembled M I.cx I.parts (I.pe M) := by
      unfold DenseInput.start assembledShifted
      rw [if_pos hf]
    have h1 : D1 M Lb I i = 0 := by unfold D1; rw [if_pos hf]
    have h2 : vv M I i = 0 := by unfold vv; rw [if_pos hf]
    rw [hs, h1, h2]
    refine ⟨?_, fun _ _ => le_refl _⟩
    split_ifs <;> ring
  · have hs : I.start M Lb = diagAddMat M Lb (fun i => i < I.n)
        (pendingSurplus M (formsOf I.parts) (I.pe M)) minusOne
        (assembled M I.cx I.parts (I.pe M)) := by
      unfold DenseInput.start assembledShifted
      rw [if_neg hf]
    by_cases hd : i = j ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := hd
      set A := assembled M I.cx I.parts (I.pe M) with hA
      set v := pendingSurplus M (formsOf I.parts) (I.pe M) i with hv
      have e1 : (I.start M Lb).hi i i 0 = (diagAdd M Lb (A.hi i i 0, A.lo i i 0) v minusOne).1 := by
        rw [hs]; simp only [diagAddMat, hv]; rw [if_pos ⟨trivial, trivial, hin⟩]
      have e2 : (I.start M Lb).lo i i 0 = (diagAdd M Lb (A.hi i i 0, A.lo i i 0) v minusOne).2 := by
        rw [hs]; simp only [diagAddMat, hv]; rw [if_pos ⟨trivial, trivial, hin⟩]
      unfold FinW at hfin
      rw [e1, e2] at hfin
      have hsp := diagAdd_spec hO (A.hi i i 0, A.lo i i 0) v hfin.1 hfin.2
      have hvv : vv M I i = v.val := by unfold vv; rw [if_neg hf]
      have hle := hsp.2.2.2 (by rw [← hvv]; exact hv0 i hin)
      have hD : D1 M Lb I i = val2 A i i 0 - vv M I i - val2 (I.start M Lb) i i 0 := by
        unfold D1; rw [if_neg hf]
      refine ⟨?_, fun _ _ => ?_⟩
      · rw [if_pos ⟨rfl, rfl⟩, hD]; ring
      · rw [hD, hvv]; unfold val2; rw [e1, e2]; linarith only [hle]
    · have e1 : (I.start M Lb).hi i j c = (assembled M I.cx I.parts (I.pe M)).hi i j c := by
        rw [hs]; simp only [diagAddMat]; rw [if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
      have e2 : (I.start M Lb).lo i j c = (assembled M I.cx I.parts (I.pe M)).lo i j c := by
        rw [hs]; simp only [diagAddMat]; rw [if_neg (fun h => hd ⟨h.1, h.2.1⟩)]
      refine ⟨?_, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩
      unfold val2
      rw [e1, e2, if_neg hd, sub_zero]

lemma shifted_spec (hO : OutsideFactsV5 M Lb) (hd0 : 0 ≤ I.delta.val)
    (i j c : ℕ) (hfin : FinW (I.shifted M Lb) i j c) :
    FinW (I.scaled1 M Lb) i j c ∧
      val2 (I.shifted M Lb) i j c =
        val2 (I.scaled1 M Lb) i j c -
          (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + D2 M Lb I i else 0) ∧
      (i = j → c = 0 → i < I.k → 0 ≤ D2 M Lb I i) := by
  by_cases hd : i = j ∧ c = 0 ∧ i < I.k
  · obtain ⟨rfl, rfl, hik⟩ := hd
    set A := I.scaled1 M Lb with hA
    have e1 : (I.shifted M Lb).hi i i 0 =
        (diagAdd M Lb (A.hi i i 0, A.lo i i 0) I.delta minusOne).1 := by
      simp only [DenseInput.shifted, diagAddMat, hA]; rw [if_pos ⟨trivial, trivial, hik⟩]
    have e2 : (I.shifted M Lb).lo i i 0 =
        (diagAdd M Lb (A.hi i i 0, A.lo i i 0) I.delta minusOne).2 := by
      simp only [DenseInput.shifted, diagAddMat, hA]; rw [if_pos ⟨trivial, trivial, hik⟩]
    unfold FinW at hfin
    rw [e1, e2] at hfin
    have hsp := diagAdd_spec hO (A.hi i i 0, A.lo i i 0) I.delta hfin.1 hfin.2
    have hle := hsp.2.2.2 hd0
    refine ⟨⟨hsp.1, hsp.2.1⟩, ?_, fun _ _ _ => ?_⟩
    · rw [if_pos ⟨rfl, rfl, hik⟩]; unfold D2; rw [← hA]; ring
    · unfold D2; rw [← hA]; unfold val2; rw [e1, e2]; linarith only [hle]
  · have e1 : (I.shifted M Lb).hi i j c = (I.scaled1 M Lb).hi i j c := by
      simp only [DenseInput.shifted, diagAddMat]; rw [if_neg hd]
    have e2 : (I.shifted M Lb).lo i j c = (I.scaled1 M Lb).lo i j c := by
      simp only [DenseInput.shifted, diagAddMat]; rw [if_neg hd]
    unfold FinW at hfin ⊢
    rw [e1, e2] at hfin
    refine ⟨hfin, ?_, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd⟩
    unfold val2
    rw [e1, e2, if_neg hd, sub_zero]

lemma v0_stage (hNR : I.NoReport M Lb) (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n)
    (hc : c < nParts I.cx) (hfin : FinW (I.V0 M Lb) i j c) :
    FinW (I.shifted M Lb) i j c ∧
      |val2 (I.V0 M Lb) i j c -
          val2 (I.shifted M Lb) i j c * (2 : ℝ) ^ (-I.e2 i + -I.e2 j)| ≤
        (2 : ℝ) ^ (-1074 : ℤ) ∧
      (I.k ≤ i → i = j → |I.e2 i| ≤ 450) := by
  by_cases hs : j ≤ i ∧ I.k ≤ i ∧ i < I.n
  · have h := scaleMat_spec M I.cx (fun i j => j ≤ i ∧ I.k ≤ i ∧ i < I.n)
      (fun i j => if j < I.k then -I.e2 i else -I.e2 i + -I.e2 j) (I.shifted M Lb) hNR.2.2.1
      i j c hs hc hfin
    have hE : (if j < I.k then -I.e2 i else -I.e2 i + -I.e2 j) = -I.e2 i + -I.e2 j := by
      split_ifs with hj
      · rw [e2_P I hj]; ring
      · rfl
    rw [hE] at h
    refine ⟨h.1, h.2.2, fun hk hij => ?_⟩
    have h2 := h.2.1
    subst hij
    have h3 := e2_nonneg I i
    rw [abs_le] at h2 ⊢
    omega
  · have hik : i < I.k := by
      by_contra h
      exact hs ⟨hji, not_lt.mp h, hin⟩
    have e1 : (I.V0 M Lb).hi i j c = (I.shifted M Lb).hi i j c := by
      simp only [DenseInput.V0, scaleMat]; rw [if_neg hs]
    have e2 : (I.V0 M Lb).lo i j c = (I.shifted M Lb).lo i j c := by
      simp only [DenseInput.V0, scaleMat]; rw [if_neg hs]
    unfold FinW at hfin ⊢
    rw [e1, e2] at hfin
    refine ⟨hfin, ?_, fun hk _ => absurd hik (not_lt.mpr hk)⟩
    have h0 : (2 : ℝ) ^ (-I.e2 i + -I.e2 j) = 1 := by
      rw [e2_P I hik, e2_P I (lt_of_le_of_lt hji hik)]; simp
    unfold val2
    rw [e1, e2, h0, mul_one, sub_self, abs_zero]
    positivity

lemma scaled1_stage (hNR : I.NoReport M Lb) (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n)
    (hc : c < nParts I.cx) (hfin : FinW (I.scaled1 M Lb) i j c) :
    FinW (I.start M Lb) i j c ∧
      |val2 (I.scaled1 M Lb) i j c -
          val2 (I.start M Lb) i j c * (2 : ℝ) ^ (-I.e1 M Lb i + -I.e1 M Lb j)| ≤
        (2 : ℝ) ^ (-1074 : ℤ) ∧
      (i = j → |I.e1 M Lb i| ≤ 450) := by
  have h := scaleMat_spec M I.cx (fun i j => j ≤ i ∧ i < I.n)
    (fun i j => -I.e1 M Lb i + -I.e1 M Lb j) (I.start M Lb) hNR.2.1 i j c ⟨hji, hin⟩ hc hfin
  refine ⟨h.1, h.2.2, fun hij => ?_⟩
  have h2 := h.2.1
  subst hij
  rw [abs_le] at h2 ⊢
  omega

lemma word_spec (hO : OutsideFactsV5 M Lb) (hNR : I.NoReport M Lb) (hd0 : 0 ≤ I.delta.val)
    (hv0 : ∀ i < I.n, 0 ≤ vv M I i)
    (i j c : ℕ) (hji : j ≤ i) (hin : i < I.n) (hc : c < nParts I.cx)
    (hfin : FinW (I.V0 M Lb) i j c) :
    |val2 (I.V0 M Lb) i j c -
        (val2 (assembled M I.cx I.parts (I.pe M)) i j c * (dd M Lb I i * dd M Lb I j) -
          (if i = j ∧ c = 0 then (vv M I i + D1 M Lb I i) * (dd M Lb I i * dd M Lb I i) else 0) -
          (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + D2 M Lb I i else 0))| ≤
        (2 : ℝ) ^ (-1073 : ℤ) ∧
      (i = j → c = 0 → 0 ≤ D1 M Lb I i) ∧
      (i = j → c = 0 → i < I.k → 0 ≤ D2 M Lb I i) := by
  obtain ⟨f2, b2, -⟩ := v0_stage M Lb I hNR i j c hji hin hc hfin
  obtain ⟨f1, e2v, D2nn⟩ := shifted_spec M Lb I hO hd0 i j c f2
  obtain ⟨f0, b1, -⟩ := scaled1_stage M Lb I hNR i j c hji hin hc f1
  obtain ⟨e0v, D1nn⟩ := start_spec M Lb I hO hv0 i j c hji hin f0
  refine ⟨?_, D1nn, D2nn⟩
  set E1 : ℤ := -I.e1 M Lb i + -I.e1 M Lb j with hE1
  set E2 : ℤ := -I.e2 i + -I.e2 j with hE2
  have hdd : dd M Lb I i * dd M Lb I j = (2 : ℝ) ^ E1 * (2 : ℝ) ^ E2 := by
    unfold dd DenseInput.expo
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [hE1, hE2]; ring
  have hE2le : (2 : ℝ) ^ E2 ≤ 1 := by
    have h1 := e2_nonneg I i
    have h2 := e2_nonneg I j
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show E2 ≤ 0 by omega)
    rwa [zpow_zero] at h
  have hE2pos : (0 : ℝ) < (2 : ℝ) ^ E2 := by positivity
  have hP : (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + D2 M Lb I i else 0) * (2 : ℝ) ^ E2 =
      (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + D2 M Lb I i else 0) := by
    split_ifs with h
    · have hE : E2 = 0 := by
        rw [hE2, ← h.1, e2_P I h.2.2]; simp
      rw [hE, zpow_zero, mul_one]
    · rw [zero_mul]
  have hQ : (if i = j ∧ c = 0 then vv M I i + D1 M Lb I i else 0) *
        (dd M Lb I i * dd M Lb I j) =
      (if i = j ∧ c = 0 then (vv M I i + D1 M Lb I i) * (dd M Lb I i * dd M Lb I i) else 0) := by
    split_ifs with h
    · rw [← h.1]
    · rw [zero_mul]
  have key : val2 (I.V0 M Lb) i j c -
        (val2 (assembled M I.cx I.parts (I.pe M)) i j c * (dd M Lb I i * dd M Lb I j) -
          (if i = j ∧ c = 0 then (vv M I i + D1 M Lb I i) * (dd M Lb I i * dd M Lb I i) else 0) -
          (if i = j ∧ c = 0 ∧ i < I.k then I.delta.val + D2 M Lb I i else 0)) =
      (val2 (I.V0 M Lb) i j c - val2 (I.shifted M Lb) i j c * (2 : ℝ) ^ E2) +
        (val2 (I.scaled1 M Lb) i j c - val2 (I.start M Lb) i j c * (2 : ℝ) ^ E1) *
          (2 : ℝ) ^ E2 := by
    rw [← hQ, ← hP, e2v, e0v, hdd]
    ring
  rw [key]
  have h2 : |(val2 (I.scaled1 M Lb) i j c - val2 (I.start M Lb) i j c * (2 : ℝ) ^ E1) *
      (2 : ℝ) ^ E2| ≤ (2 : ℝ) ^ (-1074 : ℤ) := by
    rw [abs_mul, abs_of_pos hE2pos]
    have h := mul_le_mul b1 hE2le hE2pos.le (by positivity)
    rwa [mul_one] at h
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add b2 h2) (le_of_eq ?_))
  rw [show (-1073 : ℤ) = 1 + (-1074) by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_one]
  ring

end

end NSOrbit.LapRnd121Asm
