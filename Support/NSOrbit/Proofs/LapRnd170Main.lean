import NSOrbit.Statements.Rnd2bC
import NSOrbit.Proofs.LapRnd147Aux1

open NSOrbit.Rnd2bDefs NSOrbit.Rnd2bC
open NSOrbit.LapRnd147Aux1

namespace NSOrbit

namespace LapRnd170Main

lemma grid_mem (g k : ℤ) (hg : -1074 ≤ g) (hk : |k| ≤ 2 ^ 53) :
    IsFloat64Unbounded ((k : ℝ) * (2 : ℝ) ^ g) := by
  rcases lt_or_eq_of_le hk with h | h
  · exact ⟨k, g, by omega, hg, rfl⟩
  · have h53 : (2 : ℤ) ^ 53 = 2 * 2 ^ 52 := by norm_num
    have hz : (2 : ℝ) ^ (g + 1) = (2 : ℝ) ^ g * 2 := zpow_add_one₀ (by norm_num) g
    rcases (abs_eq (by positivity)).mp h with h1 | h1
    · refine ⟨2 ^ 52, g + 1, ?_, by omega, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; norm_num
      · rw [h1, hz, h53]; push_cast; ring
    · refine ⟨-2 ^ 52, g + 1, ?_, by omega, ?_⟩
      · rw [abs_neg, abs_of_nonneg (by positivity)]; norm_num
      · rw [h1, hz, h53]; push_cast; ring

lemma rn_grid (M : ArithModel) (g : ℤ) (hg : -1074 ≤ g) (k : ℤ) :
    (∃ j : ℤ, M.rn ((k : ℝ) * (2 : ℝ) ^ g) = (j : ℝ) * (2 : ℝ) ^ g) ∧
      (M.rn ((k : ℝ) * (2 : ℝ) ^ g) - (k : ℝ) * (2 : ℝ) ^ g ≠ 0 →
        (2 : ℝ) ^ g < u * |(k : ℝ) * (2 : ℝ) ^ g|) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ g := zpow_pos (by norm_num) g
  by_cases hk : |k| ≤ 2 ^ 53
  · have hmem := grid_mem g k hg hk
    have h := M.rn_nearest ((k : ℝ) * (2 : ℝ) ^ g) _ hmem
    rw [sub_self, abs_zero] at h
    have h0 := abs_nonpos_iff.mp h
    exact ⟨⟨k, by linarith⟩, fun hne => absurd h0 hne⟩
  · push Not at hk
    have hkr : (2 : ℝ) ^ 53 < |(k : ℝ)| := by exact_mod_cast hk
    have hv : |(k : ℝ) * (2 : ℝ) ^ g| = |(k : ℝ)| * (2 : ℝ) ^ g := by
      rw [abs_mul, abs_of_pos hpos]
    have hbig : (2 : ℝ) ^ 53 * (2 : ℝ) ^ g < |(k : ℝ) * (2 : ℝ) ^ g| := by
      rw [hv]; exact mul_lt_mul_of_pos_right hkr hpos
    refine ⟨?_, fun _ => ?_⟩
    swap
    · have hu : u * ((2 : ℝ) ^ 53 * (2 : ℝ) ^ g) = (2 : ℝ) ^ g := by
        have : u * (2 : ℝ) ^ 53 = 1 := by norm_num [u]
        rw [← mul_assoc, this, one_mul]
      have hu0 : (0 : ℝ) < u := by unfold u; positivity
      have := mul_lt_mul_of_pos_left hbig hu0
      linarith
    obtain ⟨m, e, hm, _, heq⟩ := M.rn_mem ((k : ℝ) * (2 : ℝ) ^ g)
    by_cases hge : g ≤ e
    · refine ⟨m * 2 ^ (e - g).toNat, ?_⟩
      have he : (2 : ℝ) ^ e = (2 : ℝ) ^ (e - g).toNat * (2 : ℝ) ^ g := by
        rw [← zpow_natCast (2 : ℝ) (e - g).toNat, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega
      rw [heq, he]; push_cast; ring
    · exfalso
      have hsmall : |M.rn ((k : ℝ) * (2 : ℝ) ^ g)| < (2 : ℝ) ^ 53 * (2 : ℝ) ^ g := by
        rw [heq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
        have h1 : |(m : ℝ)| < (2 : ℝ) ^ 53 := by
          have : |m| < 2 ^ 53 := by omega
          exact_mod_cast this
        have h2 : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ g := zpow_le_zpow_right₀ (by norm_num) (by omega)
        exact mul_lt_mul h1 h2 (zpow_pos (by norm_num : (0 : ℝ) < 2) e) (by positivity)
      set v : ℝ := (k : ℝ) * (2 : ℝ) ^ g with hvdef
      set B : ℝ := (2 : ℝ) ^ 53 * (2 : ℝ) ^ g with hBdef
      have hB0 : 0 < B := by positivity
      have hBmem : ∀ s : ℤ, |s| ≤ 2 ^ 53 → IsFloat64Unbounded ((s : ℝ) * (2 : ℝ) ^ g) :=
        fun s hs => grid_mem g s hg hs
      have hsm := abs_lt.mp hsmall
      rcases le_total 0 v with hs | hs
      · rw [abs_of_nonneg hs] at hbig
        have hm1 := hBmem (2 ^ 53) (by rw [abs_of_nonneg (by positivity)])
        have h := M.rn_nearest v _ hm1
        have hc : ((2 ^ 53 : ℤ) : ℝ) * (2 : ℝ) ^ g = B := by rw [hBdef]; push_cast; ring
        rw [hc, abs_sub_comm B, abs_of_nonneg (by linarith : 0 ≤ v - B)] at h
        have := (abs_le.mp h).1
        linarith
      · rw [abs_of_nonpos hs] at hbig
        have hm1 := hBmem (-2 ^ 53) (by rw [abs_neg, abs_of_nonneg (by positivity)])
        have h := M.rn_nearest v _ hm1
        have hc : ((-2 ^ 53 : ℤ) : ℝ) * (2 : ℝ) ^ g = -B := by rw [hBdef]; push_cast; ring
        rw [hc, abs_of_nonneg (by linarith : 0 ≤ -B - v)] at h
        have := (abs_le.mp h).2
        linarith

lemma sum_facts (M : ArithModel) {a b : Float64Val} (h : SumExactNoOv M a b) :
    (sumExact M a b).1.val = M.rn (a.val + b.val) ∧
      (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val ∧
      |(sumExact M a b).2.val| ≤ u * |(sumExact M a b).1.val| ∧
      |(sumExact M a b).2.val| ≤ u * |a.val + b.val| ∧
      |(sumExact M a b).1.val| ≤ (1 + u) * |a.val + b.val| := by
  have h1 : (sumExact M a b).1.IsFin := h.1
  have h2 : (sumExact M a b).2.IsFin := h.2.2.2.2.2
  obtain ⟨ha, hb, hs, hsum, hle⟩ := sum_fin M a b h1 h2
  have herr := rn_add_err M (val_float64 ha) (val_float64 hb)
  have he : (sumExact M a b).2.val = -((sumExact M a b).1.val - (a.val + b.val)) := by linarith
  refine ⟨hs, hsum, hle, ?_, ?_⟩
  · rw [he, abs_neg, hs]; exact herr
  · have := abs_sub_abs_le_abs_sub (M.rn (a.val + b.val)) (a.val + b.val)
    rw [hs]; linarith

end LapRnd170Main

open LapRnd170Main in
theorem rnd_170 : RND_170 := by
  intro M g h l x y hH hN
  obtain ⟨hg, _, _, _, _, ⟨mh, ml, mx, my, hh, hl, hx, hy⟩, hlh, hyx⟩ := hH
  obtain ⟨n1, n2, he1f, n3, he3f, n4⟩ := hN
  have f1 := sum_facts M n1
  have f2 := sum_facts M n2
  have f3 := sum_facts M n3
  have f4 := sum_facts M n4
  have a1 := add_fin M _ _ he1f
  have a3 := add_fin M _ _ he3f
  change
    |(sumExact M (sumExact M (sumExact M h x).1 (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).1
            (M.add_rn (sumExact M (sumExact M h x).1
              (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).2 (sumExact M l y).2)).1.val +
        (sumExact M (sumExact M (sumExact M h x).1 (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).1
            (M.add_rn (sumExact M (sumExact M h x).1
              (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).2 (sumExact M l y).2)).2.val
        - (h.val + l.val + x.val + y.val)| ≤ 3 * u ^ 2 * (1 + 4 * u) * (|h.val| + |x.val|) ∧
    |(sumExact M (sumExact M (sumExact M h x).1 (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).1
            (M.add_rn (sumExact M (sumExact M h x).1
              (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).2 (sumExact M l y).2)).2.val|
      ≤ u * |(sumExact M (sumExact M (sumExact M h x).1
              (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).1
            (M.add_rn (sumExact M (sumExact M h x).1
              (M.add_rn (sumExact M h x).2 (sumExact M l y).1)).2 (sumExact M l y).2)).1.val|
  generalize sumExact M h x = se at *
  generalize sumExact M l y = tr at *
  generalize M.add_rn se.2 tr.1 = E1 at *
  generalize sumExact M se.1 E1 = se' at *
  generalize M.add_rn se'.2 tr.2 = E3 at *
  generalize sumExact M se'.1 E3 = out at *
  obtain ⟨hs, hse, _, hele, hsle⟩ := f1
  obtain ⟨ht, htr, _, hrle, htle⟩ := f2
  obtain ⟨hs2, hse', _, he2le, _⟩ := f3
  obtain ⟨_, hout, hlast, _, _⟩ := f4
  have he1v := a1.2.2
  have he3v := a3.2.2
  refine ⟨?_, hlast⟩
  have htot : out.1.val + out.2.val - (h.val + l.val + x.val + y.val) =
      (E1.val - (se.2.val + tr.1.val)) + (E3.val - (se'.2.val + tr.2.val)) := by linarith
  rw [htot]
  set eta : ℝ := (2 : ℝ) ^ g with heta

  have hhx : h.val + x.val = ((mh + mx : ℤ) : ℝ) * eta := by rw [hh, hx]; push_cast; ring
  have hly : l.val + y.val = ((ml + my : ℤ) : ℝ) * eta := by rw [hl, hy]; push_cast; ring
  obtain ⟨js, hjs⟩ := (rn_grid M g hg (mh + mx)).1
  obtain ⟨jt, hjt⟩ := (rn_grid M g hg (ml + my)).1
  rw [← heta, ← hhx, ← hs] at hjs
  rw [← heta, ← hly, ← ht] at hjt
  have hev : se.2.val = ((mh + mx - js : ℤ) : ℝ) * eta := by
    have : se.2.val = (h.val + x.val) - se.1.val := by linarith
    rw [this, hhx, hjs]; push_cast; ring
  have hrv : tr.2.val = ((ml + my - jt : ℤ) : ℝ) * eta := by
    have : tr.2.val = (l.val + y.val) - tr.1.val := by linarith
    rw [this, hly, hjt]; push_cast; ring
  have het : se.2.val + tr.1.val = ((mh + mx - js + jt : ℤ) : ℝ) * eta := by
    rw [hev, hjt]; push_cast; ring
  have G1 := rn_grid M g hg (mh + mx - js + jt)
  rw [← heta, ← het, ← he1v] at G1
  obtain ⟨⟨j1, hj1⟩, hd1⟩ := G1
  have hse1 : se.1.val + E1.val = ((js + j1 : ℤ) : ℝ) * eta := by
    rw [hjs, hj1]; push_cast; ring
  obtain ⟨j2, hj2⟩ := (rn_grid M g hg (js + j1)).1
  rw [← heta, ← hse1, ← hs2] at hj2
  have he2v : se'.2.val = ((js + j1 - j2 : ℤ) : ℝ) * eta := by
    have : se'.2.val = (se.1.val + E1.val) - se'.1.val := by linarith
    rw [this, hse1, hj2]; push_cast; ring
  have her : se'.2.val + tr.2.val = ((js + j1 - j2 + (ml + my - jt) : ℤ) : ℝ) * eta := by
    rw [he2v, hrv]; push_cast; ring
  have hd2 := (rn_grid M g hg (js + j1 - j2 + (ml + my - jt))).2
  rw [← heta, ← her, ← he3v] at hd2

  set T : ℝ := |h.val| + |x.val| with hT
  have hT0 : 0 ≤ T := by positivity
  have heta0 : 0 ≤ eta := (zpow_pos (by norm_num : (0 : ℝ) < 2) g).le
  have hu0 : (0 : ℝ) < u := by unfold u; positivity
  have h1u : (0 : ℝ) ≤ 1 + u := by linarith
  have hhxT : |h.val + x.val| ≤ T := abs_add_le _ _
  have hlyT : |l.val + y.val| ≤ u * T + eta := by
    have h1 := abs_add_le l.val y.val
    have h2 : u * |h.val| + u * |x.val| = u * T := by rw [hT]; ring
    linarith
  have heT : |se.2.val| ≤ u * T := hele.trans (mul_le_mul_of_nonneg_left hhxT hu0.le)
  have hsT : |se.1.val| ≤ (1 + u) * T := hsle.trans (mul_le_mul_of_nonneg_left hhxT h1u)
  have htT : |tr.1.val| ≤ (1 + u) * (u * T + eta) := htle.trans (mul_le_mul_of_nonneg_left hlyT h1u)
  have hrT : |tr.2.val| ≤ u * (u * T + eta) := hrle.trans (mul_le_mul_of_nonneg_left hlyT hu0.le)
  have hA : |se.2.val + tr.1.val| ≤ (2 * u + u ^ 2) * T + (1 + u) * eta := by
    have h1 := abs_add_le se.2.val tr.1.val
    have h2 : u * T + (1 + u) * (u * T + eta) = (2 * u + u ^ 2) * T + (1 + u) * eta := by ring
    linarith
  have hD1 : |E1.val - (se.2.val + tr.1.val)| ≤ (2 * u ^ 2 + 6 * u ^ 3) * T := by
    by_cases h0 : E1.val - (se.2.val + tr.1.val) = 0
    · rw [h0, abs_zero]; positivity
    have hlt := hd1 h0
    have herr : |E1.val - (se.2.val + tr.1.val)| ≤ u * |se.2.val + tr.1.val| := by
      rw [he1v]
      have ha : IsFloat64 se.2.val := val_float64 a1.1
      have hb : IsFloat64 tr.1.val := val_float64 a1.2.1
      exact rn_add_err M ha hb
    have hAb : |se.2.val + tr.1.val| ≤ (2 * u + 6 * u ^ 2) * T := by
      have h1 : (1 + u) * eta ≤ (1 + u) * (u * |se.2.val + tr.1.val|) :=
        mul_le_mul_of_nonneg_left hlt.le h1u
      have h2 : |se.2.val + tr.1.val| * (1 - u - u ^ 2) ≤ (2 * u + u ^ 2) * T := by nlinarith only [h1, hA]
      have hc : (2 * u + u ^ 2) ≤ (2 * u + 6 * u ^ 2) * (1 - u - u ^ 2) := by norm_num [u]
      have hpos : (0 : ℝ) < 1 - u - u ^ 2 := by norm_num [u]
      have h3 := mul_le_mul_of_nonneg_right hc hT0
      refine le_of_mul_le_mul_right ?_ hpos
      calc |se.2.val + tr.1.val| * (1 - u - u ^ 2) ≤ (2 * u + u ^ 2) * T := h2
        _ ≤ (2 * u + 6 * u ^ 2) * (1 - u - u ^ 2) * T := h3
        _ = (2 * u + 6 * u ^ 2) * T * (1 - u - u ^ 2) := by ring
    calc _ ≤ u * |se.2.val + tr.1.val| := herr
      _ ≤ u * ((2 * u + 6 * u ^ 2) * T) := mul_le_mul_of_nonneg_left hAb hu0.le
      _ = (2 * u ^ 2 + 6 * u ^ 3) * T := by ring
  have hE1T : |E1.val| ≤ (1 + u) * ((2 * u + u ^ 2) * T + (1 + u) * eta) := by
    have ha : IsFloat64 se.2.val := val_float64 a1.1
    have hb : IsFloat64 tr.1.val := val_float64 a1.2.1
    have herr := rn_add_err M ha hb
    have h1 := abs_sub_abs_le_abs_sub (M.rn (se.2.val + tr.1.val)) (se.2.val + tr.1.val)
    have h2 : |E1.val| ≤ (1 + u) * |se.2.val + tr.1.val| := by rw [he1v]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hA h1u)
  have he2T : |se'.2.val| ≤ u * ((1 + u) * T + (1 + u) * ((2 * u + u ^ 2) * T + (1 + u) * eta)) := by
    refine he2le.trans (mul_le_mul_of_nonneg_left ?_ hu0.le)
    exact (abs_add_le _ _).trans (add_le_add hsT hE1T)
  have hB : |se'.2.val + tr.2.val| ≤ u * (1 + 5 * u) * T + 3 * u * eta := by
    have h1 := abs_add_le se'.2.val tr.2.val
    have h2 : u * ((1 + u) * T + (1 + u) * ((2 * u + u ^ 2) * T + (1 + u) * eta)) + u * (u * T + eta)
        = u * (1 + 4 * u + 3 * u ^ 2 + u ^ 3) * T + u * (2 + 2 * u + u ^ 2) * eta := by ring
    have c1 : u * (1 + 4 * u + 3 * u ^ 2 + u ^ 3) ≤ u * (1 + 5 * u) := by norm_num [u]
    have c2 : u * (2 + 2 * u + u ^ 2) ≤ 3 * u := by norm_num [u]
    have h3 := mul_le_mul_of_nonneg_right c1 hT0
    have h4 := mul_le_mul_of_nonneg_right c2 heta0
    linarith
  have hD2 : |E3.val - (se'.2.val + tr.2.val)| ≤ u ^ 2 * (1 + 5 * u) * (1 + 4 * u ^ 2) * T := by
    by_cases h0 : E3.val - (se'.2.val + tr.2.val) = 0
    · rw [h0, abs_zero]; positivity
    have hlt := hd2 h0
    have herr : |E3.val - (se'.2.val + tr.2.val)| ≤ u * |se'.2.val + tr.2.val| := by
      rw [he3v]
      have ha : IsFloat64 se'.2.val := val_float64 a3.1
      have hb : IsFloat64 tr.2.val := val_float64 a3.2.1
      exact rn_add_err M ha hb
    have hBb : |se'.2.val + tr.2.val| ≤ u * (1 + 5 * u) * (1 + 4 * u ^ 2) * T := by
      have h1 : 3 * u * eta ≤ 3 * u * (u * |se'.2.val + tr.2.val|) :=
        mul_le_mul_of_nonneg_left hlt.le (by linarith)
      have h2 : |se'.2.val + tr.2.val| * (1 - 3 * u ^ 2) ≤ u * (1 + 5 * u) * T := by
        nlinarith only [h1, hB]
      have hc : u * (1 + 5 * u) ≤ u * (1 + 5 * u) * (1 + 4 * u ^ 2) * (1 - 3 * u ^ 2) := by
        norm_num [u]
      have hpos : (0 : ℝ) < 1 - 3 * u ^ 2 := by norm_num [u]
      have h3 := mul_le_mul_of_nonneg_right hc hT0
      refine le_of_mul_le_mul_right ?_ hpos
      calc |se'.2.val + tr.2.val| * (1 - 3 * u ^ 2) ≤ u * (1 + 5 * u) * T := h2
        _ ≤ u * (1 + 5 * u) * (1 + 4 * u ^ 2) * (1 - 3 * u ^ 2) * T := h3
        _ = u * (1 + 5 * u) * (1 + 4 * u ^ 2) * T * (1 - 3 * u ^ 2) := by ring
    calc _ ≤ u * |se'.2.val + tr.2.val| := herr
      _ ≤ u * (u * (1 + 5 * u) * (1 + 4 * u ^ 2) * T) := mul_le_mul_of_nonneg_left hBb hu0.le
      _ = u ^ 2 * (1 + 5 * u) * (1 + 4 * u ^ 2) * T := by ring
  have hc : (2 * u ^ 2 + 6 * u ^ 3) + u ^ 2 * (1 + 5 * u) * (1 + 4 * u ^ 2) ≤
      3 * u ^ 2 * (1 + 4 * u) := by norm_num [u]
  have h3 := mul_le_mul_of_nonneg_right hc hT0
  refine (abs_add_le _ _).trans ?_
  linarith

end NSOrbit
