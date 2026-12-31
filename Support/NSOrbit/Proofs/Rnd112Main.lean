import NSOrbit.Statements.Rnd2aA
import NSOrbit.Proofs.Rnd04Main

namespace NSOrbit.Rnd112Main

private lemma mul_rn_neg_one (M : ArithModel) (v : Float64Val) (hv : v.IsFin) :
    M.mul_rn float64One.neg v = v.neg := by
  have hrn_id : ∀ {f : ℝ}, IsFloat64Unbounded f → M.rn f = f := by
    intro f hf
    have h := M.rn_nearest f f hf
    simp at h
    exact sub_eq_zero.mp h
  cases v with
  | posInf => exact absurd hv (by simp [Float64Val.IsFin])
  | negInf => exact absurd hv (by simp [Float64Val.IsFin])
  | nan => exact absurd hv (by simp [Float64Val.IsFin])
  | finite xv hxv =>
    rw [M.mul_rn_eq]
    have hneg_mem : IsFloat64Unbounded (-xv) := by
      rcases hxv.1 with ⟨m, e, hm, he, rfl⟩
      exact ⟨-m, e, by simpa [abs_neg] using hm, he, by push_cast; ring⟩
    have hneg_fin : |-xv| ≤ omegaMax := by simpa [abs_neg] using hxv.2
    simp only [float64One, Float64Val.neg, ieeeMul, roundRNVal]
    have h1 : (-1 : ℝ) * xv = -xv := by ring
    simp only [h1, hrn_id hneg_mem, hneg_fin]
    rfl

private lemma isFin_of_add_rn_left (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

private lemma isFin_of_add_rn_right (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : b.IsFin := by
  rw [M.add_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h ⊢

private lemma isFin_of_sub_rn_left (M : ArithModel) {a b : Float64Val}
    (h : (M.sub_rn a b).IsFin) : a.IsFin := by
  rw [M.sub_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at h ⊢

private lemma isFin_of_sub_rn_right (M : ArithModel) {a b : Float64Val}
    (h : (M.sub_rn a b).IsFin) : b.IsFin := by
  rw [M.sub_rn_eq] at h
  cases a <;> cases b <;> simp [ieeeAdd, Float64Val.neg, Float64Val.IsFin] at h ⊢

private lemma addRD_le (M : ArithModel) (a b : Float64Val)
    (ha : a.IsFin) (hb : b.IsFin) (hres : (OutsideFactsV2.addRD M a b).IsFin) :
    (OutsideFactsV2.addRD M a b).val ≤ a.val + b.val := by
  cases a with
  | posInf => exact absurd ha (by simp [Float64Val.IsFin])
  | negInf => exact absurd ha (by simp [Float64Val.IsFin])
  | nan => exact absurd ha (by simp [Float64Val.IsFin])
  | finite av hav =>
    cases b with
    | posInf => exact absurd hb (by simp [Float64Val.IsFin])
    | negInf => exact absurd hb (by simp [Float64Val.IsFin])
    | nan => exact absurd hb (by simp [Float64Val.IsFin])
    | finite bv hbv =>
      unfold OutsideFactsV2.addRD at hres ⊢
      rw [M.add_ru_eq] at hres ⊢
      simp only [Float64Val.neg, ieeeAdd, roundRUVal] at hres ⊢
      split_ifs at hres ⊢ with h
      · simp only [Float64Val.val]
        have hge := M.ru_ge (-av + -bv)
        linarith
      · exact absurd hres (by simp [Float64Val.IsFin])
      · simp only [Float64Val.val]
        have hge := M.ru_ge (-av + -bv)
        have hru_lt : M.ru (-av + -bv) < -omegaMax := by
          have : |M.ru (-av + -bv)| > omegaMax := lt_of_not_ge h
          rcases lt_or_ge (M.ru (-av + -bv)) 0 with hneg | hnn
          · rw [abs_of_neg hneg] at this; linarith
          · rw [abs_of_nonneg hnn] at this
            have hle_max := M.ru_least (-av + -bv) omegaMax
              ⟨2 ^ 53 - 1, 971, by norm_num, by omega, by
                unfold omegaMax
                push_cast
                rw [show (1024 : ℤ) = 53 + 971 by norm_num, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                norm_num; ring⟩
              (le_of_not_gt (by assumption))
            linarith
        linarith

private lemma sumExact_add_eq (M : ArithModel) (a b : Float64Val)
    (ha : a.IsFin) (hb : b.IsFin) (h1 : (sumExact M a b).1.IsFin) (h2 : (sumExact M a b).2.IsFin) :
    (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val := by
  cases hse1 : (sumExact M a b).1 with
  | posInf => rw [hse1] at h1; exact absurd h1 (by simp [Float64Val.IsFin])
  | negInf => rw [hse1] at h1; exact absurd h1 (by simp [Float64Val.IsFin])
  | nan => rw [hse1] at h1; exact absurd h1 (by simp [Float64Val.IsFin])
  | finite s hs =>
    cases hse2 : (sumExact M a b).2 with
    | posInf => rw [hse2] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
    | negInf => rw [hse2] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
    | nan => rw [hse2] at h2; exact absurd h2 (by simp [Float64Val.IsFin])
    | finite e he =>
      have hp : sumExact M a b = (Float64Val.finite s hs, Float64Val.finite e he) :=
        Prod.ext hse1 hse2
      rcases (rnd_04 M a b).1.2.1 s hs e he hp with ⟨av, hav, bv, hbv, ha', hb', _, hex, _⟩
      rw [ha', hb']
      simpa [Float64Val.val] using hex

end NSOrbit.Rnd112Main

namespace NSOrbit

theorem rnd_112 : RND_112 := by
  intro M Lb p v hO hp1 hp2 hv _hv_nn out hout1 hout2
  dsimp only [out, Rnd2aDefs.diagAdd] at hout1 hout2 ⊢
  rw [Rnd112Main.mul_rn_neg_one M v hv] at hout1 hout2 ⊢
  set se := sumExact M p.1 v.neg
  set l' := Lb.add_rd p.2 se.2
  have hl'_eq : l' = OutsideFactsV2.addRD M p.2 se.2 := hO.out1_card.2.1 p.2 se.2
  have hse1_fin : se.1.IsFin := Rnd112Main.isFin_of_add_rn_left M hout1
  have hl'_fin : l'.IsFin := Rnd112Main.isFin_of_add_rn_right M hout1
  have hse2_fin : se.2.IsFin := by
    rw [hl'_eq] at hl'_fin
    unfold OutsideFactsV2.addRD at hl'_fin
    rw [M.add_ru_eq] at hl'_fin
    cases hp2' : p.2 <;> cases hse2' : se.2 <;>
      simp [hp2', hse2', Float64Val.neg, ieeeAdd, Float64Val.IsFin] at hl'_fin ⊢
  have hvneg_fin : v.neg.IsFin := by
    cases v with
    | posInf => exact absurd hv (by simp [Float64Val.IsFin])
    | negInf => exact absurd hv (by simp [Float64Val.IsFin])
    | nan => exact absurd hv (by simp [Float64Val.IsFin])
    | finite xv hxv => simp [Float64Val.neg, Float64Val.IsFin]
  have hse_exact : se.1.val + se.2.val = p.1.val + v.neg.val :=
    Rnd112Main.sumExact_add_eq M p.1 v.neg hp1 hvneg_fin hse1_fin hse2_fin
  have hout_exact : (sumExact M se.1 l').1.val + (sumExact M se.1 l').2.val = se.1.val + l'.val :=
    Rnd112Main.sumExact_add_eq M se.1 l' hse1_fin hl'_fin hout1 hout2
  have hl'_le : l'.val ≤ p.2.val + se.2.val := by
    rw [hl'_eq] at hl'_fin ⊢
    exact Rnd112Main.addRD_le M p.2 se.2 hp2 hse2_fin hl'_fin
  have hvneg_val : v.neg.val = -v.val := by
    cases v with
    | posInf => exact absurd hv (by simp [Float64Val.IsFin])
    | negInf => exact absurd hv (by simp [Float64Val.IsFin])
    | nan => exact absurd hv (by simp [Float64Val.IsFin])
    | finite xv hxv => rfl
  linarith

end NSOrbit
