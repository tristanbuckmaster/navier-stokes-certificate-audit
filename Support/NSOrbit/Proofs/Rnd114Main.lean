import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main

open NSOrbit.Rnd2aDefs

namespace NSOrbit

namespace Rnd114Main

private lemma add_rn_isFin_inputs (M : ArithModel) {a b : Float64Val}
    (h : (M.add_rn a b).IsFin) : a.IsFin ∧ b.IsFin ∧ (M.add_rn a b).val = M.rn (a.val + b.val) := by
  rw [M.add_rn_eq] at h ⊢
  cases a with
  | finite av hav =>
    cases b with
    | finite bv hbv =>
      simp only [ieeeAdd] at h ⊢
      unfold roundRNVal at h ⊢
      by_cases hfin : |M.rn (av + bv)| ≤ omegaMax
      · simp [dif_pos hfin, Float64Val.val, Float64Val.IsFin]
      · simp only [dif_neg hfin] at h
        split_ifs at h <;> simp [Float64Val.IsFin] at h
    | posInf => simp [ieeeAdd, Float64Val.IsFin] at h
    | negInf => simp [ieeeAdd, Float64Val.IsFin] at h
    | nan => simp [ieeeAdd, Float64Val.IsFin] at h
  | posInf => cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h
  | negInf => cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h
  | nan => cases b <;> simp [ieeeAdd, Float64Val.IsFin] at h

private lemma add_rn_sub_abs_le (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b) - (a + b)| ≤ u * |a + b| := by
  have h := (rnd_01 M).2.2.2.2 a b ha hb
  rw [abs_sub_comm]
  exact h.2.2.1

private lemma abs_rn_add_le (M : ArithModel) {a b : ℝ}
    (ha : IsFloat64Unbounded a) (hb : IsFloat64Unbounded b) :
    |M.rn (a + b)| ≤ (1 + u) * |a + b| := by
  have h := add_rn_sub_abs_le M ha hb
  calc |M.rn (a + b)| = |(M.rn (a + b) - (a + b)) + (a + b)| := by ring_nf
    _ ≤ |M.rn (a + b) - (a + b)| + |a + b| := abs_add_le _ _
    _ ≤ u * |a + b| + |a + b| := by linarith
    _ = (1 + u) * |a + b| := by ring

private lemma sumExact_unpack (M : ArithModel) {a b : Float64Val}
    (h1 : (sumExact M a b).1.IsFin) (h2 : (sumExact M a b).2.IsFin) :
    ∃ (av : ℝ) (ha : IsFloat64 av) (bv : ℝ) (hb : IsFloat64 bv),
      a = .finite av ha ∧ b = .finite bv hb ∧
      (sumExact M a b).1.val = M.rn (av + bv) ∧
      (sumExact M a b).1.val + (sumExact M a b).2.val = av + bv ∧
      |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| ∧
      |(sumExact M a b).2.val| ≤ u * |av + bv| ∧
      |(sumExact M a b).1.val| ≤ (1 + u) * |av + bv| := by
  cases hs : (sumExact M a b).1 with
  | finite sv hsv =>
    cases he : (sumExact M a b).2 with
    | finite ev hev =>
      have hp : sumExact M a b = (.finite sv hsv, .finite ev hev) := Prod.ext hs he
      rcases (rnd_04 M a b).1.2.1 sv hsv ev hev hp with
        ⟨av, ha, bv, hb, ha_eq, hb_eq, hs_eq, hsum, hle_s⟩
      have he_eq : ev = -(M.rn (av + bv) - (av + bv)) := by linarith
      have hle_ab : |ev| ≤ u * |av + bv| := by
        rw [he_eq, abs_neg]
        exact add_rn_sub_abs_le M ha.1 hb.1
      have hs_le : |sv| ≤ (1 + u) * |av + bv| := by
        rw [hs_eq]
        exact abs_rn_add_le M ha.1 hb.1
      exact ⟨av, ha, bv, hb, ha_eq, hb_eq, hs_eq, hsum, hle_s, hle_ab, hs_le⟩
    | posInf | negInf | nan => simp [he, Float64Val.IsFin] at h2
  | posInf | negInf | nan => simp [hs, Float64Val.IsFin] at h1

end Rnd114Main

open Rnd114Main in
theorem rnd_114 : RND_114 := by
  intro M h l x y hh hl hx hy hhl hxy
  dsimp only
  intro hout1 hout2
  set se := sumExact M h x
  set tr := sumExact M l y
  set e1 := M.add_rn se.2 tr.1
  set se' := sumExact M se.1 e1
  set e3 := M.add_rn se'.2 tr.2

  have hout_in : se'.1.IsFin ∧ e3.IsFin := by
    by_contra hnot
    push Not at hnot
    have : ¬ (sumExact M se'.1 e3).2.IsFin :=
      (rnd_04 M se'.1 e3).1.1 (by
        by_cases h1 : se'.1.IsFin
        · exact Or.inr (Or.inr (hnot h1))
        · exact Or.inr (Or.inl h1))
    exact this hout2
  have he3_in := add_rn_isFin_inputs M hout_in.2
  have hse'_in : se.1.IsFin ∧ e1.IsFin := by
    by_contra hnot
    push Not at hnot
    have : ¬ se'.2.IsFin :=
      (rnd_04 M se.1 e1).1.1 (by
        by_cases h1 : se.1.IsFin
        · exact Or.inr (Or.inr (hnot h1))
        · exact Or.inr (Or.inl h1))
    exact this he3_in.1
  have he1_in := add_rn_isFin_inputs M hse'_in.2

  rcases sumExact_unpack M hse'_in.1 he1_in.1 with
    ⟨hv, hhv, xv, hxv, hh_eq, hx_eq, hs_eq, hse_sum, _, he_le, hs_le⟩
  rcases sumExact_unpack M he1_in.2.1 he3_in.2.1 with
    ⟨lv, hlv, yv, hyv, hl_eq, hy_eq, ht_eq, htr_sum, _, hr_le, ht_le⟩
  rcases sumExact_unpack M hout_in.1 he3_in.1 with
    ⟨sv, hsv, e1v, he1v, hse1_eq, he1_eq, _, hse'_sum, _, he2_le, _⟩
  rcases sumExact_unpack M hout1 hout2 with
    ⟨s2v, hs2v, e3v, he3v, hs2_eq, he3_eq, _, hout_sum, hout_bd, _, _⟩
  have he1_val : e1.val = M.rn (se.2.val + tr.1.val) := he1_in.2.2
  have he3_val : e3.val = M.rn (se'.2.val + tr.2.val) := he3_in.2.2
  have hhv_eq : h.val = hv := by rw [hh_eq]; rfl
  have hxv_eq : x.val = xv := by rw [hx_eq]; rfl
  have hlv_eq : l.val = lv := by rw [hl_eq]; rfl
  have hyv_eq : y.val = yv := by rw [hy_eq]; rfl
  have hsv_eq : sv = se.1.val := by rw [hse1_eq]; rfl
  have he1v_eq : e1v = e1.val := by rw [he1_eq]; rfl
  have hs2v_eq : s2v = se'.1.val := by rw [hs2_eq]; rfl
  have he3v_eq : e3v = e3.val := by
    have : e3 = .finite e3v he3v := he3_eq
    rw [this]; rfl
  rw [hsv_eq, he1v_eq] at hse'_sum he2_le
  rw [hs2v_eq, he3v_eq] at hout_sum
  rw [hhv_eq] at hhl
  rw [hlv_eq] at hhl
  rw [hxv_eq] at hxy
  rw [hyv_eq] at hxy
  rw [hhv_eq, hxv_eq, hlv_eq, hyv_eq]

  set T : ℝ := |hv| + |xv|
  have hT_nn : 0 ≤ T := by positivity
  have hu_pos : 0 < u := by norm_num [u]
  have hu_le : u ≤ 1 / 1000 := by norm_num [u]

  have hhx_le : |hv + xv| ≤ T := abs_add_le hv xv
  have hly_le : |lv + yv| ≤ u * T :=
    calc |lv + yv| ≤ |lv| + |yv| := abs_add_le lv yv
      _ ≤ u * |hv| + u * |xv| := by linarith [hhl, hxy]
      _ = u * T := by ring
  have he_bd : |se.2.val| ≤ u * T := he_le.trans (mul_le_mul_of_nonneg_left hhx_le hu_pos.le)
  have hs_bd : |se.1.val| ≤ (1 + u) * T := hs_le.trans (mul_le_mul_of_nonneg_left hhx_le (by linarith))
  have hr_bd : |tr.2.val| ≤ u ^ 2 * T :=
    calc |tr.2.val| ≤ u * |lv + yv| := hr_le
      _ ≤ u * (u * T) := mul_le_mul_of_nonneg_left hly_le hu_pos.le
      _ = u ^ 2 * T := by ring
  have ht_bd : |tr.1.val| ≤ (1 + u) * u * T :=
    calc |tr.1.val| ≤ (1 + u) * |lv + yv| := ht_le
      _ ≤ (1 + u) * (u * T) := mul_le_mul_of_nonneg_left hly_le (by linarith)
      _ = (1 + u) * u * T := by ring

  have hse2_mem : IsFloat64Unbounded se.2.val := by
    cases h' : se.2 with
    | finite v hv' => exact hv'.1
    | posInf | negInf | nan => have := he1_in.1; simp [h', Float64Val.IsFin] at this
  have htr1_mem : IsFloat64Unbounded tr.1.val := by
    cases h' : tr.1 with
    | finite v hv' => exact hv'.1
    | posInf | negInf | nan => have := he1_in.2.1; simp [h', Float64Val.IsFin] at this
  have hse'2_mem : IsFloat64Unbounded se'.2.val := by
    cases h' : se'.2 with
    | finite v hv' => exact hv'.1
    | posInf | negInf | nan => have := he3_in.1; simp [h', Float64Val.IsFin] at this
  have htr2_mem : IsFloat64Unbounded tr.2.val := by
    cases h' : tr.2 with
    | finite v hv' => exact hv'.1
    | posInf | negInf | nan => have := he3_in.2.1; simp [h', Float64Val.IsFin] at this
  have het_bd : |se.2.val + tr.1.val| ≤ (2 * u + u ^ 2) * T :=
    calc |se.2.val + tr.1.val| ≤ |se.2.val| + |tr.1.val| := abs_add_le _ _
      _ ≤ u * T + (1 + u) * u * T := by linarith [he_bd, ht_bd]
      _ = (2 * u + u ^ 2) * T := by ring
  have hd1_bd : |e1.val - (se.2.val + tr.1.val)| ≤ (2 * u ^ 2 + u ^ 3) * T := by
    rw [he1_val]
    calc |M.rn (se.2.val + tr.1.val) - (se.2.val + tr.1.val)|
        ≤ u * |se.2.val + tr.1.val| := add_rn_sub_abs_le M hse2_mem htr1_mem
      _ ≤ u * ((2 * u + u ^ 2) * T) := mul_le_mul_of_nonneg_left het_bd hu_pos.le
      _ = (2 * u ^ 2 + u ^ 3) * T := by ring
  have he1_bd : |e1.val| ≤ (2 * u + 4 * u ^ 2) * T := by
    have hcoef : (1 + u) * (2 * u + u ^ 2) ≤ 2 * u + 4 * u ^ 2 := by
      have : u ^ 3 ≤ u ^ 2 := by nlinarith only [hu_pos, hu_le]
      nlinarith only [this]
    rw [he1_val]
    calc |M.rn (se.2.val + tr.1.val)|
        ≤ (1 + u) * |se.2.val + tr.1.val| := abs_rn_add_le M hse2_mem htr1_mem
      _ ≤ (1 + u) * ((2 * u + u ^ 2) * T) := mul_le_mul_of_nonneg_left het_bd (by linarith)
      _ = (1 + u) * (2 * u + u ^ 2) * T := by ring
      _ ≤ (2 * u + 4 * u ^ 2) * T := mul_le_mul_of_nonneg_right hcoef hT_nn

  have hs_e1_bd : |se.1.val + e1.val| ≤ (1 + 3 * u + 4 * u ^ 2) * T :=
    calc |se.1.val + e1.val| ≤ |se.1.val| + |e1.val| := abs_add_le _ _
      _ ≤ (1 + u) * T + (2 * u + 4 * u ^ 2) * T := by linarith [hs_bd, he1_bd]
      _ = (1 + 3 * u + 4 * u ^ 2) * T := by ring
  have he2_bd : |se'.2.val| ≤ u * (1 + 3 * u + 4 * u ^ 2) * T :=
    calc |se'.2.val| ≤ u * |se.1.val + e1.val| := he2_le
      _ ≤ u * ((1 + 3 * u + 4 * u ^ 2) * T) := mul_le_mul_of_nonneg_left hs_e1_bd hu_pos.le
      _ = u * (1 + 3 * u + 4 * u ^ 2) * T := by ring

  have he2r_bd : |se'.2.val + tr.2.val| ≤ u * (1 + 4 * u + 4 * u ^ 2) * T :=
    calc |se'.2.val + tr.2.val| ≤ |se'.2.val| + |tr.2.val| := abs_add_le _ _
      _ ≤ u * (1 + 3 * u + 4 * u ^ 2) * T + u ^ 2 * T := by linarith [he2_bd, hr_bd]
      _ = u * (1 + 4 * u + 4 * u ^ 2) * T := by ring
  have hd2_bd : |e3.val - (se'.2.val + tr.2.val)| ≤ u ^ 2 * (1 + 4 * u + 4 * u ^ 2) * T := by
    rw [he3_val]
    calc |M.rn (se'.2.val + tr.2.val) - (se'.2.val + tr.2.val)|
        ≤ u * |se'.2.val + tr.2.val| := add_rn_sub_abs_le M hse'2_mem htr2_mem
      _ ≤ u * (u * (1 + 4 * u + 4 * u ^ 2) * T) := mul_le_mul_of_nonneg_left he2r_bd hu_pos.le
      _ = u ^ 2 * (1 + 4 * u + 4 * u ^ 2) * T := by ring

  have htot_eq :
      (sumExact M se'.1 e3).1.val + (sumExact M se'.1 e3).2.val - (hv + lv + xv + yv) =
        (e1.val - (se.2.val + tr.1.val)) + (e3.val - (se'.2.val + tr.2.val)) := by
    have hs1 : se.1.val + se.2.val = hv + xv := hse_sum
    have ht1 : tr.1.val + tr.2.val = lv + yv := htr_sum
    have hs2 : se'.1.val + se'.2.val = se.1.val + e1.val := hse'_sum
    have ho1 : (sumExact M se'.1 e3).1.val + (sumExact M se'.1 e3).2.val = se'.1.val + e3.val := hout_sum
    linarith [hs1, ht1, hs2, ho1]
  have hcoef_tot : (2 * u ^ 2 + u ^ 3) + u ^ 2 * (1 + 4 * u + 4 * u ^ 2) ≤ 3 * u ^ 2 * (1 + 2 * u) := by
    norm_num [u]
  constructor
  · change |(sumExact M se'.1 e3).1.val + (sumExact M se'.1 e3).2.val - (hv + lv + xv + yv)| ≤
      3 * u ^ 2 * (1 + 2 * u) * T
    rw [htot_eq]
    calc |(e1.val - (se.2.val + tr.1.val)) + (e3.val - (se'.2.val + tr.2.val))|
        ≤ |e1.val - (se.2.val + tr.1.val)| + |e3.val - (se'.2.val + tr.2.val)| := abs_add_le _ _
      _ ≤ (2 * u ^ 2 + u ^ 3) * T + u ^ 2 * (1 + 4 * u + 4 * u ^ 2) * T := by linarith [hd1_bd, hd2_bd]
      _ = ((2 * u ^ 2 + u ^ 3) + u ^ 2 * (1 + 4 * u + 4 * u ^ 2)) * T := by ring
      _ ≤ 3 * u ^ 2 * (1 + 2 * u) * T := mul_le_mul_of_nonneg_right hcoef_tot hT_nn
  · exact hout_bd

end NSOrbit
