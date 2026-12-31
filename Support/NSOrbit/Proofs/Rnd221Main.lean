import NSOrbit.Statements.Rnd3aB
import NSOrbit.Proofs.LapRnd219Main

open scoped BigOperators Classical
open NSOrbit.Rnd3a NSOrbit.LapRnd219Aux1 NSOrbit.LapRnd219Aux2 NSOrbit.LapRnd219Main

namespace NSOrbit.Rnd221Main

private lemma k9_mul_le_of_sq {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y)
    (h : 9 * s ^ 2 ≤ 8 * y ^ 2) : (3 / Real.sqrt 8) * s ≤ y := by
  have hk_nn : 0 ≤ 3 / Real.sqrt 8 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsq : ((3 / Real.sqrt 8) * s) ^ 2 ≤ y ^ 2 := by
    rw [mul_pow, div_pow, hsq8]
    linarith
  nlinarith [mul_nonneg hk_nn hs]

private lemma pySum_mul_UP_ge (M : ArithModel) (L : ArithLibsV5) (cs : Bool)
    (on : List ShiftNumbers) (term : ShiftNumbers → FloatExpr) (ex : ShiftNumbers → ℝ)
    (j : ℕ) (hj : j ≤ 100) (hlen : on.length ≤ 32)
    (hex : ∀ d ∈ on, 0 ≤ ex d)
    (hterm : ∀ d ∈ on, (term d).InRange M L → HasLower j (ex d) ((term d).num M L))
    (hinr : (pySum cs (on.map term) * UP).InRange M L) :
    (on.map ex).sum ≤ (pySum cs (on.map term) * UP).num M L := by
  have hsum_inr : (pySum cs (on.map term)).InRange M L := hinr.1
  have hel := pySum_inRange_elems hsum_inr
  have hT : ∀ d ∈ on, HasLower j (ex d) ((term d).num M L) :=
    fun d hd => hterm d hd (hel _ (List.mem_map_of_mem hd))
  have hnn : ∀ t ∈ on.map term, 0 ≤ t.num M L := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    exact hasLower_nonneg (hex d hd) (hT d hd)
  have hs := pySum_hasLower M L cs (on.map term) (by rw [List.length_map]; omega) hnn hsum_inr
  rw [List.length_map, List.map_map] at hs
  have hE : 0 ≤ (on.map ex).sum :=
    List.sum_nonneg fun r hr => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      exact hex d hd
  have hlow : HasLower j (on.map ex).sum (on.map ((fun t => t.num M L) ∘ term)).sum := by
    unfold HasLower
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun d hd => hT d hd
  have hcomb : HasLower (j + max on.length 3) (on.map ex).sum ((pySum cs (on.map term)).num M L) :=
    hasLower_trans hlow hs
  exact hasLower_mul_UP_ge M L hE (by omega) hcomb hinr

end NSOrbit.Rnd221Main

namespace NSOrbit

open NSOrbit.LapRnd219Main NSOrbit.Rnd221Main

theorem rnd_221 : RND_221 := by
  refine ⟨?_, ?_⟩
  ·
    intro M L cs on hO hlen hon y' hr1 hr2 hr3 k9
    have hk := kappa9_props M L hO
    have hk9_nn : 0 ≤ k9 := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hkl : HasLower 0 k9 (kappa9.num M L) := by
      unfold HasLower; rw [pow_zero, one_mul]; exact hk.2
    refine ⟨?_, ?_, ?_⟩
    · exact pySum_mul_UP_ge M L cs on (fun d => FloatExpr.held d.sS) (fun d => d.sS.val) 0
        (by norm_num) hlen (fun d hd => (hon d hd).2.1) (fun d _ _ => fe_held M L d.sS) hr1
    · rw [← List.sum_map_mul_left]
      exact pySum_mul_UP_ge M L cs on (fun d => kappa9 * FloatExpr.held d.sG * FloatExpr.held d.eta)
        (fun d => k9 * (d.sG.val * d.eta.val)) 2 (by norm_num) hlen
        (fun d hd => mul_nonneg hk9_nn (mul_nonneg (hon d hd).2.2.2.1 (hon d hd).2.2.2.2.2.le))
        (fun d hd hinr => by
          have hsG := (hon d hd).2.2.2.1
          have heta := (hon d hd).2.2.2.2.2.le
          have c1 := fe_mul M L hk9_nn hsG hkl (fe_held M L d.sG) hinr.1
          have c2 := fe_mul M L (mul_nonneg hk9_nn hsG) heta c1 (fe_held M L d.eta) hinr
          have : k9 * d.sG.val * d.eta.val = k9 * (d.sG.val * d.eta.val) := mul_assoc _ _ _
          simpa [this] using c2)
        hr2
    · rw [← List.sum_map_mul_left]
      exact pySum_mul_UP_ge M L cs on (fun d => kappa9 * FloatExpr.held d.sG / FloatExpr.held d.eta)
        (fun d => k9 * (d.sG.val / d.eta.val)) 2 (by norm_num) hlen
        (fun d hd => mul_nonneg hk9_nn (div_nonneg (hon d hd).2.2.2.1 (hon d hd).2.2.2.2.2.le))
        (fun d hd hinr => by
          have hsG := (hon d hd).2.2.2.1
          have heta := (hon d hd).2.2.2.2.2
          have c1 := fe_mul M L hk9_nn hsG hkl (fe_held M L d.sG) hinr.1
          have c2 := fe_div M L (mul_nonneg hk9_nn hsG) heta c1 hinr
          have : k9 * d.sG.val / d.eta.val = k9 * (d.sG.val / d.eta.val) := mul_div_assoc _ _ _
          simpa [this] using c2)
        hr3
  ·
    intro total near nearOn farOn hsplit hnn k9
    obtain ⟨_, _, hnb, hfb⟩ := hsplit
    obtain ⟨hnS, hnG_nn, hnG_sq, hnV_nn, hnV_sq⟩ := hnb
    obtain ⟨hfS, hfG_nn, hfG_sq, hfV_nn, hfV_sq⟩ := hfb
    have hns1 : 0 ≤ (nearOn.map fun d => d.sG.val * d.eta.val).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
        have h := hnn d (List.mem_append_left _ hd)
        exact mul_nonneg h.1 h.2
    have hns2 : 0 ≤ (nearOn.map fun d => d.sG.val / d.eta.val).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
        have h := hnn d (List.mem_append_left _ hd)
        exact div_nonneg h.1 h.2
    have hfs1 : 0 ≤ (farOn.map fun d => d.sG.val * d.eta.val).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
        have h := hnn d (List.mem_append_right _ hd)
        exact mul_nonneg h.1 h.2
    have hfs2 : 0 ≤ (farOn.map fun d => d.sG.val / d.eta.val).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
        have h := hnn d (List.mem_append_right _ hd)
        exact div_nonneg h.1 h.2
    exact ⟨hnS, k9_mul_le_of_sq hns1 hnG_nn hnG_sq, k9_mul_le_of_sq hns2 hnV_nn hnV_sq,
      hfS, k9_mul_le_of_sq hfs1 hfG_nn hfG_sq, k9_mul_le_of_sq hfs2 hfV_nn hfV_sq⟩

end NSOrbit
