import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.LapRnd121Float
import NSOrbit.Proofs.LapRnd118F
import NSOrbit.Proofs.LapRnd118A

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs NSOrbit.Rnd2aA NSOrbit.Rnd141Aux NSOrbit.OutsideFactsV2
open NSOrbit.LapRnd121Float (u_pos u_le add_lo)
open NSOrbit.LapRnd118F (Good)

namespace NSOrbit.LapRnd123Chain

lemma chain_lin (R : ℕ) (hR : R ≤ 2 ^ 24) (V h w z : ℕ → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hB1 : B ≤ 100)
    (hz : ∀ t < R, |z t| ≤ 1)
    (hS : ∀ a b, a ≤ b → b ≤ R → |∑ s ∈ Finset.Ico a b, z s| ≤ 1)
    (he : ∀ t < R, |V (t + 1) - (V t - z t)| ≤
      (6 / 5 : ℝ) * u ^ 2 * |h (t + 1)| + (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |z t| + w t))
    (hh : ∀ t < R, |h (t + 1)| ≤ (1 + 2 * u) * |V (t + 1)|)
    (hw : ∀ t < R, w t ≤ 2 * |V t| + B)
    (hend : |V 0| ≤ B ∨ |V R| ≤ B) :
    |V R - (V 0 - ∑ s ∈ Finset.range R, z s)| ≤ (R : ℝ) * (2 * u ^ 2 * (B + 5)) := by
  set δ : ℝ := 2 * u ^ 2 * (B + 5) with hδ
  have hu0 : (0 : ℝ) < u := u_pos
  have hu1 : u ≤ 1 / 1000000 := u_le
  have hu2 : u ^ 2 ≤ 1 / 1000000000000 := by nlinarith
  have hτ : (2 : ℝ) ^ (-151 : ℤ) = u ^ 2 * (1 / 2 ^ 45) := by unfold u; norm_num
  have hτ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-151 : ℤ) := by positivity
  have hδ0 : 0 ≤ δ := by
    rw [hδ]; exact mul_nonneg (by positivity) (by linarith)
  have hδR : (R : ℝ) * δ ≤ 1 := by
    have hRr : (R : ℝ) ≤ 16777216 := by
      have : R ≤ 16777216 := by simpa using hR
      exact_mod_cast this
    have hu3 : u ^ 2 ≤ 1 / 100000000000000000000 := by unfold u; norm_num
    have h1 : δ ≤ 2 * (1 / 100000000000000000000) * 105 := by
      rw [hδ]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    calc (R : ℝ) * δ ≤ 16777216 * (2 * (1 / 100000000000000000000) * 105) :=
          mul_le_mul hRr h1 hδ0 (by norm_num)
      _ ≤ 1 := by norm_num

  have step : ∀ t < R, (|V t| ≤ B + 3 ∨ |V (t + 1)| ≤ B + 3) →
      |V (t + 1) - (V t - z t)| ≤ δ := by
    intro t ht hor
    set e := V (t + 1) - (V t - z t) with hedef
    have h1 := he t ht
    rw [← hedef] at h1
    have h2 := hh t ht
    have h3 := hw t ht
    have h4 := hz t ht
    set c : ℝ := (6 / 5 : ℝ) * u ^ 2 * (1 + 2 * u) with hc
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    have hc1 : c ≤ (121 / 100 : ℝ) * u ^ 2 := by
      have h0 : 0 ≤ u ^ 2 := sq_nonneg _
      have : c = (6 / 5 : ℝ) * (1 + 2 * u) * u ^ 2 := by rw [hc]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) h0
    have h5 : |e| ≤ c * |V (t + 1)| +
        (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 + 2 * |V t| + B) := by
      refine le_trans h1 (add_le_add ?_ (mul_le_mul_of_nonneg_left (by linarith) hτ0))
      rw [hc, mul_assoc ((6 / 5 : ℝ) * u ^ 2)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h6 : |V (t + 1)| ≤ |V t| + 1 + |e| := by
      have e1 : V (t + 1) = V t + (-z t) + e := by rw [hedef]; ring
      rw [e1]
      refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) ?_) le_rfl)
      rw [abs_neg]; linarith
    have h7 : |V t| ≤ |V (t + 1)| + 1 + |e| := by
      have e1 : V t = V (t + 1) + z t + (-e) := by rw [hedef]; ring
      rw [e1]
      refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) ?_) (by rw [abs_neg]))
      linarith
    have he0 : 0 ≤ |e| := abs_nonneg _
    have hsmall : (2 : ℝ) ^ (-151 : ℤ) ≤ u ^ 2 / 1000000 := by rw [hτ]; linarith [sq_nonneg u]
    have hτ1 : (2 : ℝ) ^ (-151 : ℤ) ≤ 1 / 1000000 := by linarith
    have hB5 : 0 ≤ B + 5 := by linarith
    have hu2B : 0 ≤ u ^ 2 * (B + 5) := mul_nonneg (sq_nonneg _) hB5
    have hc2 : c ≤ 1 / 1000000 := by linarith

    have key : |e| * (1 - 2 / 1000000) ≤ (13 / 10 : ℝ) * (u ^ 2 * (B + 5)) := by
      rcases hor with hV | hV
      · have a1 : c * |V (t + 1)| ≤ c * (B + 4 + |e|) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
        have a2 : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 + 2 * |V t| + B) ≤
            (u ^ 2 / 1000000) * (3 * (B + 5)) :=
          mul_le_mul hsmall (by linarith) (by positivity) (by positivity)
        have a3 : c * (B + 4) ≤ (121 / 100 : ℝ) * u ^ 2 * (B + 5) :=
          mul_le_mul hc1 (by linarith) (by linarith) (by positivity)
        have a4 : c * |e| ≤ (1 / 1000000) * |e| := mul_le_mul_of_nonneg_right hc2 he0
        nlinarith
      · have a1 : c * |V (t + 1)| ≤ c * (B + 3) := mul_le_mul_of_nonneg_left hV hc0
        have a2 : (2 : ℝ) ^ (-151 : ℤ) * (201 / 100 + 2 * |V t| + B) ≤
            (2 : ℝ) ^ (-151 : ℤ) * (3 * (B + 5) + 2 * |e|) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ0
        have a3 : c * (B + 3) ≤ (121 / 100 : ℝ) * u ^ 2 * (B + 5) :=
          mul_le_mul hc1 (by linarith) (by linarith) (by positivity)
        have a4 : (2 : ℝ) ^ (-151 : ℤ) * (2 * |e|) ≤ (1 / 1000000) * (2 * |e|) :=
          mul_le_mul_of_nonneg_right hτ1 (by positivity)
        have a5 : (2 : ℝ) ^ (-151 : ℤ) * (3 * (B + 5)) ≤ (u ^ 2 / 1000000) * (3 * (B + 5)) :=
          mul_le_mul_of_nonneg_right hsmall (by linarith)
        nlinarith
    rw [hδ]
    nlinarith
  rcases hend with h0 | hRend
  · have ind : ∀ t ≤ R, |V t - (V 0 - ∑ s ∈ Finset.range t, z s)| ≤ (t : ℝ) * δ := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have iht := ih (by omega)
        have hsum : |∑ s ∈ Finset.range t, z s| ≤ 1 := by
          rw [Finset.range_eq_Ico]; exact hS 0 t (Nat.zero_le _) (by omega)
        have htR : (t : ℝ) * δ ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t ≤ R)) hδ0) hδR
        have hVt : |V t| ≤ B + 3 := by
          have e1 : V t = (V t - (V 0 - ∑ s ∈ Finset.range t, z s)) + V 0 +
              (-∑ s ∈ Finset.range t, z s) := by ring
          rw [e1]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_neg]
          have := abs_add_le (V t - (V 0 - ∑ s ∈ Finset.range t, z s)) (V 0)
          linarith
        have hs := step t (by omega) (Or.inl hVt)
        have e2 : V (t + 1) - (V 0 - ∑ s ∈ Finset.range (t + 1), z s) =
            (V (t + 1) - (V t - z t)) + (V t - (V 0 - ∑ s ∈ Finset.range t, z s)) := by
          rw [Finset.sum_range_succ]; ring
        rw [e2]
        refine le_trans (abs_add_le _ _) ?_
        push_cast
        linarith
    exact ind R le_rfl
  · have ind : ∀ k ≤ R, |V R - (V (R - k) - ∑ s ∈ Finset.Ico (R - k) R, z s)| ≤ (k : ℝ) * δ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have ihk := ih (by omega)
        set t := R - (k + 1) with ht
        have htk : R - k = t + 1 := by omega
        rw [htk] at ihk
        have hsum : |∑ s ∈ Finset.Ico (t + 1) R, z s| ≤ 1 := hS _ _ (by omega) le_rfl
        have hkR : (k : ℝ) * δ ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ R)) hδ0) hδR
        have hVt : |V (t + 1)| ≤ B + 3 := by
          have e1 : V (t + 1) = V R + (∑ s ∈ Finset.Ico (t + 1) R, z s) +
              (-(V R - (V (t + 1) - ∑ s ∈ Finset.Ico (t + 1) R, z s))) := by ring
          rw [e1]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_neg]
          have := abs_add_le (V R) (∑ s ∈ Finset.Ico (t + 1) R, z s)
          linarith
        have hs := step t (by omega) (Or.inr hVt)
        have e2 : V R - (V t - ∑ s ∈ Finset.Ico t R, z s) =
            (V R - (V (t + 1) - ∑ s ∈ Finset.Ico (t + 1) R, z s)) +
              (V (t + 1) - (V t - z t)) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t < R)]; ring
        rw [e2]
        refine le_trans (abs_add_le _ _) ?_
        push_cast
        linarith
    have h := ind R le_rfl
    rw [Nat.sub_self, ← Finset.range_eq_Ico] at h
    exact h

lemma rn_float (M : ArithModel) {x : ℝ} (hx : IsFloat64 x) : M.rn x = x := by
  have h := M.rn_nearest x x hx.1
  rw [sub_self, abs_zero] at h
  have := abs_nonpos_iff.mp h
  linarith

lemma val_isFloat {a : Float64Val} (h : a.IsFin) : IsFloat64 a.val := by
  cases a with
  | finite x hx => exact hx
  | posInf => exact h.elim
  | negInf => exact h.elim
  | nan => exact h.elim

lemma add_zero_val (M : ArithModel) {a b : Float64Val} (ha : a.IsFin) (hb : b.IsFin)
    (h0 : a.val = 0) : (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = b.val := by
  have hb' := val_isFloat hb
  have hbo := LapRnd118A.abs_val_le_omega hb
  have hlt : |a.val + b.val| < omegaMax + (LapRnd118A.tw 970) := by
    rw [h0, zero_add]
    have := LapRnd118A.tw_pos 970
    linarith
  obtain ⟨h1, h2⟩ := LapRnd118A.add_fin M ha hb hlt
  exact ⟨h1, by rw [h2, h0, zero_add, rn_float M hb']⟩

noncomputable def nz (l : List Float64Val) : ℕ := l.countP fun v => decide (v.val ≠ 0)

lemma nz_zero {l : List Float64Val} (h : nz l = 0) : (l.map Float64Val.val).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  unfold nz at h
  rw [List.countP_eq_zero] at h
  simpa using h v hv

lemma tree_lo (M : ArithModel) : ∀ T : SumTree, (∀ v ∈ T.leafVals, NonNegOrInf v) →
    (T.evalRN M).IsFin →
    (∀ v ∈ T.leafVals, v.IsFin ∧ 0 ≤ v.val) ∧ 0 ≤ (T.evalRN M).val ∧
      (1 - u) ^ (nz T.leafVals) * (T.leafVals.map Float64Val.val).sum ≤ (T.evalRN M).val ∧
      (nz T.leafVals = 0 → (T.evalRN M).val = 0)
  | .leaf a, hl, hf => by
    have ha : a.IsFin := hf
    have h0 : 0 ≤ a.val := (hl a (by simp [SumTree.leafVals])).2 ha
    have hu1 : 0 ≤ 1 - u := by have := u_le; linarith
    have hu2 : 1 - u ≤ 1 := by have := u_pos; linarith
    refine ⟨fun v hv => ?_, h0, ?_, fun h => ?_⟩
    · simp only [SumTree.leafVals, List.mem_singleton] at hv
      exact hv ▸ ⟨ha, h0⟩
    · simp only [SumTree.leafVals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        SumTree.evalRN]
      exact mul_le_of_le_one_left h0 (pow_le_one₀ hu1 hu2)
    · have := nz_zero h
      simpa [SumTree.leafVals, SumTree.evalRN] using this
  | .add t1 t2, hl, hf => by
    have hf' : (M.add_rn (t1.evalRN M) (t2.evalRN M)).IsFin := hf
    obtain ⟨f1, f2⟩ := isFin_add_rn_args hf'
    have hl1 : ∀ v ∈ t1.leafVals, NonNegOrInf v := fun v hv =>
      hl v (by simp only [SumTree.leafVals]; exact List.mem_append_left _ hv)
    have hl2 : ∀ v ∈ t2.leafVals, NonNegOrInf v := fun v hv =>
      hl v (by simp only [SumTree.leafVals]; exact List.mem_append_right _ hv)
    obtain ⟨a1, a2, a3, a4⟩ := tree_lo M t1 hl1 f1
    obtain ⟨b1, b2, b3, b4⟩ := tree_lo M t2 hl2 f2
    have hnz : nz (t1.leafVals ++ t2.leafVals) = nz t1.leafVals + nz t2.leafVals := by
      unfold nz; rw [List.countP_append]
    have hu1 : 0 ≤ 1 - u := by have := u_le; linarith
    have hu2 : 1 - u ≤ 1 := by have := u_pos; linarith
    have hfin : ∀ v ∈ (SumTree.add t1 t2).leafVals, v.IsFin ∧ 0 ≤ v.val := by
      intro v hv
      simp only [SumTree.leafVals, List.mem_append] at hv
      rcases hv with hv | hv
      · exact a1 v hv
      · exact b1 v hv
    refine ⟨hfin, ?_⟩
    simp only [SumTree.leafVals, SumTree.evalRN, List.map_append, List.sum_append, hnz]
    set e1 := t1.evalRN M with he1
    set e2 := t2.evalRN M with he2
    set S1 := (t1.leafVals.map Float64Val.val).sum with hS1
    set S2 := (t2.leafVals.map Float64Val.val).sum with hS2
    by_cases h1 : nz t1.leafVals = 0
    · have z1 := a4 h1
      have s1 : S1 = 0 := nz_zero h1
      have hz := add_zero_val M f1 f2 z1
      rw [hz.2, h1, s1, zero_add, zero_add]
      exact ⟨b2, b3, b4⟩
    by_cases h2 : nz t2.leafVals = 0
    · have z2 := b4 h2
      have s2 : S2 = 0 := nz_zero h2
      have hz : (M.add_rn e1 e2).val = e1.val := by
        have hlt : |e1.val + e2.val| < omegaMax + (LapRnd118A.tw 970) := by
          rw [z2, add_zero]
          have := LapRnd118A.tw_pos 970
          have := LapRnd118A.abs_val_le_omega f1
          linarith
        rw [(LapRnd118A.add_fin M f1 f2 hlt).2, z2, add_zero, rn_float M (val_isFloat f1)]
      rw [hz, h2, s2, add_zero, add_zero]
      exact ⟨a2, a3, a4⟩
    obtain ⟨c0, c1⟩ := Rnd141Aux.add_rn_lo M f1 f2 hf' a2 b2
    refine ⟨c0, ?_, fun h => absurd h (by omega)⟩
    refine le_trans ?_ c1
    have S1n : 0 ≤ S1 := List.sum_nonneg fun y hy => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy; exact (a1 v hv).2
    have S2n : 0 ≤ S2 := List.sum_nonneg fun y hy => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy; exact (b1 v hv).2
    have p1 : (1 - u) ^ (nz t1.leafVals + nz t2.leafVals) ≤
        (1 - u) * (1 - u) ^ (nz t1.leafVals) := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hu1 hu2 (by omega)
    have p2 : (1 - u) ^ (nz t1.leafVals + nz t2.leafVals) ≤
        (1 - u) * (1 - u) ^ (nz t2.leafVals) := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hu1 hu2 (by omega)
    calc (1 - u) ^ (nz t1.leafVals + nz t2.leafVals) * (S1 + S2)
        = (1 - u) ^ (nz t1.leafVals + nz t2.leafVals) * S1 +
          (1 - u) ^ (nz t1.leafVals + nz t2.leafVals) * S2 := by ring
      _ ≤ (1 - u) * (1 - u) ^ (nz t1.leafVals) * S1 + (1 - u) * (1 - u) ^ (nz t2.leafVals) * S2 :=
          add_le_add (mul_le_mul_of_nonneg_right p1 S1n) (mul_le_mul_of_nonneg_right p2 S2n)
      _ = (1 - u) * ((1 - u) ^ (nz t1.leafVals) * S1 + (1 - u) ^ (nz t2.leafVals) * S2) := by ring
      _ ≤ (1 - u) * (e1.val + e2.val) := mul_le_mul_of_nonneg_left (add_le_add a3 b3) hu1

lemma cardSum_nz (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb) (site n m : ℕ)
    (x : ℕ → Float64Val) (hx : ∀ j < n, NonNegOrInf (x j)) (h : (cardSum Lb site n x).IsFin)
    (s : Finset ℕ) (hs : ∀ j < n, j ∉ s → (x j).val = 0) (hm : s.card ≤ m) :
    (∀ j < n, (x j).IsFin ∧ 0 ≤ (x j).val) ∧
      (1 - u) ^ m * ∑ j ∈ Finset.range n, (x j).val ≤ (cardSum Lb site n x).val := by
  unfold Rnd2aDefs.cardSum at h ⊢
  by_cases hn : 0 < n
  swap
  · have h0 : n = 0 := by omega
    subst h0
    rw [dif_neg hn]
    refine ⟨fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩
    simp [float64Zero, Float64Val.val]
  rw [dif_pos hn] at h ⊢
  have ht := hO.out6_torch_numpy.2.2.2.1 site n hn (fun i : Fin n => x i)
  obtain ⟨T, hperm, hT⟩ := ht
  rw [hT] at h ⊢
  have hl : ∀ v ∈ T.leafVals, NonNegOrInf v := by
    intro v hv
    have hv' := hperm.mem_iff.mp hv
    rw [List.mem_ofFn] at hv'
    obtain ⟨j, rfl⟩ := hv'
    exact hx j j.2
  obtain ⟨hfin, -, hlb, -⟩ := tree_lo M T hl h
  have hmem : ∀ j < n, x j ∈ T.leafVals := by
    intro j hj
    apply hperm.mem_iff.mpr
    rw [List.mem_ofFn]
    exact ⟨⟨j, hj⟩, rfl⟩
  have hfin' : ∀ j < n, (x j).IsFin ∧ 0 ≤ (x j).val := fun j hj => hfin _ (hmem j hj)
  refine ⟨hfin', ?_⟩
  have hsum : (T.leafVals.map Float64Val.val).sum = ∑ j ∈ Finset.range n, (x j).val := by
    rw [(hperm.map Float64Val.val).sum_eq, List.map_ofFn, List.sum_ofFn,
      Finset.sum_range (fun j => (x j).val)]
    rfl
  have hcount : nz T.leafVals ≤ m := by
    have h1 : nz T.leafVals = nz (List.ofFn fun i : Fin n => x i) := by
      unfold nz; exact hperm.countP_eq _
    have h2 : nz (List.ofFn fun i : Fin n => x i) =
        ((Finset.range n).filter fun j => (x j).val ≠ 0).card := by
      have e : (List.ofFn fun i : Fin n => x i) = (List.range n).map x := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      unfold nz
      rw [e, List.countP_map, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1
      ext j
      simp [List.mem_filter]
    rw [h1, h2]
    refine le_trans (Finset.card_le_card ?_) hm
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    by_contra hc
    exact hj.2 (hs j hj.1 hc)
  rw [hsum] at hlb
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hlb
  · exact pow_le_pow_of_le_one (by linarith [u_le]) (by linarith [u_pos]) hcount
  · exact Finset.sum_nonneg fun j hj => (hfin' j (Finset.mem_range.mp hj)).2

def LGood (κ : ℕ → ℕ) (op : (ℕ → Float64Val) → (ℕ → Float64Val)) (g : ℕ → ℝ) (Q : ℕ → Prop) : Prop :=
  ∀ r x, (op r x).IsFin → ((r x).IsFin → 0 ≤ (r x).val) →
    (r x).IsFin ∧ (1 - u) ^ (κ x) * ((r x).val + g x) ≤ (op r x).val ∧ Q x

lemma one_sub_nn : (0 : ℝ) ≤ 1 - u := by have := u_le; linarith

lemma one_sub_le : 1 - u ≤ 1 := by have := u_pos; linarith

lemma of_good {op : (ℕ → Float64Val) → (ℕ → Float64Val)} {g : ℕ → ℝ} {Q : ℕ → Prop}
    (h : Good op g Q) : LGood (fun _ => 0) op g Q := by
  intro r x hf h0
  obtain ⟨a, b, c⟩ := h r x hf h0
  exact ⟨a, by rw [pow_zero, one_mul]; exact b, c⟩

lemma lg_comp {o1 o2 : (ℕ → Float64Val) → (ℕ → Float64Val)} {k1 k2 : ℕ → ℕ} {g1 g2 : ℕ → ℝ}
    {Q1 Q2 : ℕ → Prop} (h1 : LGood k1 o1 g1 Q1) (h2 : LGood k2 o2 g2 Q2) (hg : ∀ x, 0 ≤ g1 x)
    (hg' : ∀ x, 0 ≤ g2 x) :
    LGood (fun x => k1 x + k2 x) (fun r => o2 (o1 r)) (fun x => g1 x + g2 x)
      (fun x => Q1 x ∧ Q2 x) := by
  intro r x hfin h0
  have key : (o1 r x).IsFin → 0 ≤ (o1 r x).val := by
    intro hf
    obtain ⟨a, b, -⟩ := h1 r x hf h0
    exact le_trans (mul_nonneg (pow_nonneg one_sub_nn _) (add_nonneg (h0 a) (hg x))) b
  obtain ⟨a, b, c⟩ := h2 (o1 r) x hfin key
  obtain ⟨d, e, f⟩ := h1 r x a h0
  refine ⟨d, le_trans ?_ b, f, c⟩
  have p1 : (1 - u) ^ (k1 x) ≤ 1 := pow_le_one₀ one_sub_nn one_sub_le
  have p2 : 0 ≤ (1 - u) ^ (k2 x) := pow_nonneg one_sub_nn _
  have q : (1 - u) ^ (k1 x) * g2 x ≤ g2 x := mul_le_of_le_one_left (hg' x) p1
  calc (1 - u) ^ (k1 x + k2 x) * ((r x).val + (g1 x + g2 x))
      = (1 - u) ^ (k2 x) * ((1 - u) ^ (k1 x) * ((r x).val + g1 x) + (1 - u) ^ (k1 x) * g2 x) := by
        rw [pow_add]; ring
    _ ≤ (1 - u) ^ (k2 x) * ((o1 r x).val + g2 x) :=
        mul_le_mul_of_nonneg_left (add_le_add e q) p2

lemma lg_foldl {α : Type*} (op : α → (ℕ → Float64Val) → (ℕ → Float64Val)) (k : α → ℕ → ℕ)
    (g : α → ℕ → ℝ) (Q : α → ℕ → Prop) (l : List α) (h : ∀ a ∈ l, LGood (k a) (op a) (g a) (Q a))
    (hg : ∀ a ∈ l, ∀ x, 0 ≤ g a x) :
    LGood (fun x => (l.map fun a => k a x).sum) (fun r => l.foldl (fun r a => op a r) r)
      (fun x => (l.map fun a => g a x).sum) (fun x => ∀ a ∈ l, Q a x) := by
  induction l with
  | nil =>
    intro r x hf _
    exact ⟨hf, by simp, fun a ha => by simp at ha⟩
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    have hnn : ∀ x, 0 ≤ (l.map fun a => g a x).sum := fun x => List.sum_nonneg fun y hy => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact hg b (List.mem_cons_of_mem _ hb) x
    have hc := lg_comp (h a (by simp)) ih' (hg a (by simp)) hnn
    intro r x hf h0
    obtain ⟨p, q, s, t⟩ := hc r x hf h0
    refine ⟨p, ?_, fun b hb => ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.foldl_cons]; exact q
    rcases List.mem_cons.mp hb with rfl | hb
    · exact s
    · exact t b hb

lemma lg_mono {op : (ℕ → Float64Val) → (ℕ → Float64Val)} {k k' : ℕ → ℕ} {g g' : ℕ → ℝ}
    {Q Q' : ℕ → Prop} (h : LGood k op g Q) (hk : ∀ x, k x ≤ k' x) (hg : ∀ x, g' x ≤ g x)
    (hg0 : ∀ x, 0 ≤ g x) (hQ : ∀ x, Q x → Q' x) : LGood k' op g' Q' := by
  intro r x hf h0
  obtain ⟨a, b, c⟩ := h r x hf h0
  refine ⟨a, le_trans ?_ b, hQ x c⟩
  have p : (1 - u) ^ (k' x) ≤ (1 - u) ^ (k x) := pow_le_pow_of_le_one one_sub_nn one_sub_le (hk x)
  have s : (r x).val + g' x ≤ (r x).val + g x := by have := hg x; linarith
  calc (1 - u) ^ (k' x) * ((r x).val + g' x)
      ≤ (1 - u) ^ (k' x) * ((r x).val + g x) := mul_le_mul_of_nonneg_left s (pow_nonneg one_sub_nn _)
    _ ≤ (1 - u) ^ (k x) * ((r x).val + g x) :=
        mul_le_mul_of_nonneg_right p (add_nonneg (h0 a) (hg0 x))

end NSOrbit.LapRnd123Chain
