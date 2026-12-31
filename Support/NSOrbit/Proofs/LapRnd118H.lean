import NSOrbit.Statements.Rnd2aB
import NSOrbit.Proofs.Rnd01Main
import NSOrbit.Proofs.Rnd04Main
import NSOrbit.Proofs.Rnd116Main
import NSOrbit.Proofs.LapRnd118A
import NSOrbit.Proofs.LapRnd121Float

open scoped BigOperators Classical
open NSOrbit.Rnd2aDefs
open NSOrbit.LapRnd118A (tw)

namespace NSOrbit.LapRnd118H

lemma sumExact_facts (M : ArithModel) (a b : Float64Val) (h : (sumExact M a b).2.IsFin) :
    (sumExact M a b).1.IsFin ∧ a.IsFin ∧ b.IsFin ∧
      (sumExact M a b).1.val = M.rn (a.val + b.val) ∧
      (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val ∧
      (sumExact M a b).1.val = M.rn ((sumExact M a b).1.val + (sumExact M a b).2.val) := by
  have h04 := (rnd_04 M a b).1
  have back : (sumExact M a b).1.IsFin ∧ a.IsFin ∧ b.IsFin := by
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc
    · exact h04.1 (Or.inl hc) h
    · exact h04.1 (Or.inr (Or.inl hc)) h
    · exact h04.1 (Or.inr (Or.inr hc)) h
  obtain ⟨s, hs, hseq⟩ := LapRnd118A.exists_finite_of_isFin back.1
  obtain ⟨e, he, heeq⟩ := LapRnd118A.exists_finite_of_isFin h
  obtain ⟨av, ha, bv, hb, haa, hbb, h1, h2, -⟩ := h04.2.1 s hs e he (Prod.ext hseq heeq)
  have e1 : (sumExact M a b).1.val = M.rn (a.val + b.val) := by rw [hseq, haa, hbb]; exact h1
  have e2 : (sumExact M a b).1.val + (sumExact M a b).2.val = a.val + b.val := by
    rw [hseq, heeq, haa, hbb]; exact h2
  exact ⟨back.1, back.2.1, back.2.2, e1, e2, by rw [e2]; exact e1⟩

lemma diag_normal (M : ArithModel) (Lb : ArithLibsV5) (p : Float64Val × Float64Val)
    (v sgn : Float64Val) (h : (diagAdd M Lb p v sgn).2.IsFin) :
    (diagAdd M Lb p v sgn).1.val =
      M.rn ((diagAdd M Lb p v sgn).1.val + (diagAdd M Lb p v sgn).2.val) := by
  unfold diagAdd at h ⊢
  exact (sumExact_facts M _ _ h).2.2.2.2.2

lemma raised_zero (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (h l : Float64Val) (hh : h.IsFin) (hl : l.IsFin) (hn : h.val = M.rn (h.val + l.val))
    (hsum : |h.val + l.val| < omegaMax + tw 970) :
    (diagAdd M Lb (h, l) float64Zero float64One).1.IsFin ∧
      (diagAdd M Lb (h, l) float64Zero float64One).2.IsFin ∧
      (diagAdd M Lb (h, l) float64Zero float64One).1.val = h.val ∧
      (diagAdd M Lb (h, l) float64Zero float64One).2.val = l.val := by
  obtain ⟨hmono, -, hfix, -⟩ := (rnd_01 M).1
  obtain ⟨hv, hhv, hheq⟩ := LapRnd118A.exists_finite_of_isFin hh
  obtain ⟨lv, hlv, hleq⟩ := LapRnd118A.exists_finite_of_isFin hl
  subst hheq hleq
  have hn' : hv = M.rn (hv + lv) := hn
  have hfix' : ∀ y : ℝ, IsFloat64 y → M.rn y = y := fun y hy => hfix y hy.1
  have h970 : (0 : ℝ) < tw 970 := LapRnd118A.tw_pos _
  have hsmall : ∀ y : ℝ, IsFloat64 y → |y| < omegaMax + tw 970 := fun y hy => by
    linarith only [hy.2, h970]
  have hz1 : (float64One : Float64Val).IsFin ∧ (float64One : Float64Val).val = 1 := ⟨trivial, rfl⟩
  have hz0 : (float64Zero : Float64Val).IsFin ∧ (float64Zero : Float64Val).val = 0 := ⟨trivial, rfl⟩
  have hF0 : IsFloat64 (0 : ℝ) := by
    have := LapRnd118A.exists_finite_of_isFin hz0.1
    obtain ⟨y, hy, he⟩ := this
    have hy0 : y = 0 := by
      have := congrArg Float64Val.val he
      rw [hz0.2] at this
      exact this.symm
    exact hy0 ▸ hy

  have hx : M.mul_rn float64One float64Zero = .finite 0 hF0 := by
    obtain ⟨o, ho, he1⟩ := LapRnd118A.exists_finite_of_isFin hz1.1
    obtain ⟨z, hz, he0⟩ := LapRnd118A.exists_finite_of_isFin hz0.1
    have ho1 : o = 1 := by
      have := congrArg Float64Val.val he1
      rw [hz1.2] at this; exact this.symm
    have hz00 : z = 0 := by
      have := congrArg Float64Val.val he0
      rw [hz0.2] at this; exact this.symm
    rw [he1, he0]
    have hprod : IsFloat64 (o * z) := by rw [hz00, mul_zero]; exact hF0
    rw [LapRnd121Float.mul_exact M ho hz hprod]
    congr 1
    rw [hz00, mul_zero]
  set x : Float64Val := .finite 0 hF0 with hxdef
  have hxf : x.IsFin := trivial
  have hxv : x.val = 0 := rfl

  have hhf : (Float64Val.finite hv hhv).IsFin := trivial
  have hlf : (Float64Val.finite lv hlv).IsFin := trivial
  have s1 := LapRnd118A.sumExact_big M hhf hxf
    (show |hv + 0| < omegaMax + tw 970 by rw [add_zero]; exact hsmall _ hhv)
    (Or.inl (show |(0 : ℝ)| ≤ tw 1000 by rw [abs_zero]; exact (LapRnd118A.tw_pos _).le))
  obtain ⟨s1f1, s1f2, s1v, s1s, -⟩ := s1
  have s1v' : (sumExact M (.finite hv hhv) x).1.val = hv := by
    rw [s1v]; show M.rn (hv + 0) = hv; rw [add_zero]; exact hfix' _ hhv
  have s1e : (sumExact M (.finite hv hhv) x).2.val = 0 := by
    have : (sumExact M (.finite hv hhv) x).1.val + (sumExact M (.finite hv hhv) x).2.val = hv + 0 := s1s
    rw [s1v'] at this; linarith only [this]

  have hrd : Lb.add_rd (.finite lv hlv) (sumExact M (.finite hv hhv) x).2 = .finite lv hlv := by
    obtain ⟨w, hw, hwe⟩ := LapRnd118A.exists_finite_of_isFin s1f2
    have hw0 : w = 0 := by
      have := congrArg Float64Val.val hwe
      rw [s1e] at this; exact this.symm
    subst hw0
    rw [hwe, hO.out1_card.2.1]
    unfold OutsideFactsV2.addRD
    rw [M.add_ru_eq]
    have hnl : IsFloat64 (-lv) := ⟨LapRnd118A.isFloat64Unbounded_neg hlv.1, by rw [abs_neg]; exact hlv.2⟩
    have hru : M.ru (-lv) = -lv :=
      le_antisymm (M.ru_least (-lv) (-lv) hnl.1 le_rfl) (M.ru_ge _)
    have : ieeeAdd (roundRUVal M.ru M.ru_mem) (Float64Val.finite lv hlv).neg
        (Float64Val.finite 0 hw).neg = .finite (-lv) hnl := by
      show roundRUVal M.ru M.ru_mem (-lv + -0) = _
      rw [neg_zero, add_zero]
      unfold roundRUVal
      rw [dif_pos (by rw [hru]; exact hnl.2)]
      congr 1
    rw [this]
    show Float64Val.finite (- -lv) _ = _
    congr 1
    exact neg_neg lv

  have hlsmall : |lv| ≤ tw 1000 := by
    have h4 := ((rnd_01 M).2.2.2.2 hv lv hhv.1 hlv.1).2.2.2.1
    have h3 : hv + lv - M.rn (hv + lv) = lv := by rw [← hn']; ring
    rw [h3, ← hn'] at h4
    have hOm : omegaMax ≤ tw 1024 := by
      have h := LapRnd118A.omega_split
      linarith only [h, h970]
    refine h4.trans ?_
    refine (mul_le_mul_of_nonneg_left (hhv.2.trans hOm) LapRnd121Float.u_pos.le).trans ?_
    rw [LapRnd118A.u_mul_tw]
    exact LapRnd118A.tw_le (by norm_num)
  have s2 := LapRnd118A.sumExact_big M (a := (sumExact M (.finite hv hhv) x).1) (b := .finite lv hlv)
    s1f1 hlf (by rw [s1v']; exact hsum) (Or.inl hlsmall)
  unfold diagAdd
  dsimp only
  rw [hx, hrd]
  obtain ⟨s2f1, s2f2, s2v, s2s, -⟩ := s2
  have s2v' : (sumExact M (sumExact M (.finite hv hhv) x).1 (.finite lv hlv)).1.val = hv := by
    rw [s2v, s1v']; exact hn'.symm
  refine ⟨s2f1, s2f2, s2v', ?_⟩
  rw [s2v', s1v'] at s2s
  show _ = lv
  have : hv + (sumExact M (sumExact M (.finite hv hhv) x).1 (.finite lv hlv)).2.val = hv + lv := s2s
  linarith only [this]

theorem chain_error (R : ℕ) (hR1 : 1 ≤ R) (hR : R ≤ 2 ^ 24) (H L : ℕ → ℕ → ℝ) (Z : ℕ → ℂ)
    (hz : ∀ r < R, ‖Z r‖ ≤ 1)
    (hHb : ∀ r ≤ R, ∀ c < 2, |H r c| ≤ omegaMax)
    (hLb : ∀ r ≤ R, ∀ c < 2, |L r c| ≤ omegaMax)
    (h0 : ∀ c < 2, |H 0 c| + |L 0 c| ≤ omegaMax)
    (hstep : ∀ r < R, ∀ c < 2, |H r c + L r c| ≤ omegaMax + tw 970 - tw 940 →
      (|L r c| ≤ tw 1000 ∨ |H r c| + |L r c| ≤ omegaMax + tw 970 - tw 940) →
      let z : ℝ := if c = 0 then (Z r).re else (Z r).im
      |(H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |z| + |H r c| + |L r c|) ∧
        |L (r + 1) c| ≤ u * |H (r + 1) c|) :
    (∀ r < R, ∀ c < 2, |L (r + 1) c| ≤ u * |H (r + 1) c|) ∧
    ‖(⟨H R 0 + L R 0, H R 1 + L R 1⟩ : ℂ) -
        ((⟨H 0 0 + L 0 0, H 0 1 + L 0 1⟩ : ℂ) - ∑ r ∈ Finset.range R, Z r)‖ ≤
      (5 / 4 : ℝ) * u ^ 2 * ((R : ℝ) * (|H 0 0| + |L 0 0| + |H 0 1| + |L 0 1|) +
        (R : ℝ) * ((R : ℝ) + 1) / 2) := by
  have hOm : omegaMax ≤ tw 1024 := by
    have h := LapRnd118A.omega_split
    have := LapRnd118A.tw_pos 970
    linarith only [h, this]
  have h968 : (2 : ℝ) ^ 24 * tw 944 = tw 968 := by
    rw [show (968 : ℤ) = 24 + 944 by norm_num, LapRnd118A.tw_add]
    congr 1
  have h970 : tw 970 = 2 * (2 * tw 968) := by
    rw [show (970 : ℤ) = 968 + 1 + 1 by norm_num, LapRnd118A.tw_double, LapRnd118A.tw_double]
  have h940 : tw 940 ≤ tw 968 := LapRnd118A.tw_le (by norm_num)
  have hroom : ∀ r : ℕ, r ≤ R → (r : ℝ) * tw 944 ≤ tw 970 - tw 940 := by
    intro r hr
    have h1 : (r : ℝ) ≤ (2 : ℝ) ^ 24 := by exact_mod_cast hr.trans hR
    have h2 := mul_le_mul_of_nonneg_right h1 (LapRnd118A.tw_pos 944).le
    rw [h968] at h2
    have h3 := LapRnd118A.tw_pos 968
    linarith only [h2, h3, h940, h970]
  have inv : ∀ r ≤ R, ∀ c < 2, |H r c + L r c| ≤ omegaMax + (r : ℝ) * tw 944 ∧
      (|L r c| ≤ tw 1000 ∨ |H r c| + |L r c| ≤ omegaMax + tw 970 - tw 940) := by
    intro r
    induction r with
    | zero =>
      intro _ c hc
      have h1 := h0 c hc
      have h2 := hroom 0 (Nat.zero_le _)
      rw [Nat.cast_zero, zero_mul] at h2
      refine ⟨?_, Or.inr (by linarith only [h1, h2])⟩
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact (abs_add_le _ _).trans h1
    | succ r ih =>
      intro hr c hc
      have hr' : r < R := by omega
      have hI := ih hr'.le c hc
      have hroom' := hroom r hr'.le
      have hs := hstep r hr' c hc (by linarith only [hI.1, hroom']) hI.2
      dsimp only at hs
      set z : ℝ := if c = 0 then (Z r).re else (Z r).im with hzdef
      have hz1 : |z| ≤ 1 := by
        have h := hz r hr'
        rw [hzdef]
        split_ifs
        · exact (Complex.abs_re_le_norm _).trans h
        · exact (Complex.abs_im_le_norm _).trans h
      have hH' : |H (r + 1) c| ≤ tw 1024 := (hHb _ hr c hc).trans hOm
      have hH : |H r c| ≤ tw 1024 := (hHb _ hr'.le c hc).trans hOm
      have hL : |L r c| ≤ tw 1024 := (hLb _ hr'.le c hc).trans hOm
      have hu0 := LapRnd121Float.u_pos
      have hL' : |L (r + 1) c| ≤ tw 1000 := by
        refine hs.2.trans ?_
        refine (mul_le_mul_of_nonneg_left hH' hu0.le).trans ?_
        rw [LapRnd118A.u_mul_tw]
        exact LapRnd118A.tw_le (by norm_num)
      have he1 : (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| ≤ 2 * tw 918 := by
        have h1 : u * (u * |H (r + 1) c|) ≤ tw 918 := by
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH' hu0.le) hu0.le
          rw [LapRnd118A.u_mul_tw, LapRnd118A.u_mul_tw] at h2
          exact h2.trans (le_of_eq (by norm_num))
        have h3 : 0 ≤ u * (u * |H (r + 1) c|) :=
          mul_nonneg hu0.le (mul_nonneg hu0.le (abs_nonneg _))
        have h4 : (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| = (6 / 5 : ℝ) * (u * (u * |H (r + 1) c|)) := by
          ring
        rw [h4]; linarith only [h1, h3]
      have he2 : (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |z| + |H r c| + |L r c|) ≤ tw 875 := by
        have h1 : (3 : ℝ) ≤ tw 1024 := by
          have h2 : (2 : ℝ) ^ (2 : ℤ) ≤ tw 1024 := LapRnd118A.tw_le (by norm_num)
          norm_num only at h2
          linarith only [h2]
        have h3 : (201 / 100 : ℝ) * |z| + |H r c| + |L r c| ≤ tw 1026 := by
          have h4 : tw 1026 = 2 * (2 * tw 1024) := by
            rw [show (1026 : ℤ) = 1024 + 1 + 1 by norm_num, LapRnd118A.tw_double,
              LapRnd118A.tw_double]
          have h5 := LapRnd118A.tw_pos 1024
          linarith only [hz1, hH, hL, h1, h4, h5]
        have h6 : (2 : ℝ) ^ (-151 : ℤ) * tw 1026 = tw 875 := by
          rw [show (875 : ℤ) = -151 + 1026 by norm_num, LapRnd118A.tw_add]
          rfl
        rw [← h6]
        exact mul_le_mul_of_nonneg_left h3 (zpow_nonneg (by norm_num) _)
      have h920 : 2 * tw 918 + tw 875 ≤ tw 920 := by
        have h1 : tw 875 ≤ tw 918 := LapRnd118A.tw_le (by norm_num)
        have h2 : tw 920 = 2 * (2 * tw 918) := by
          rw [show (920 : ℤ) = 918 + 1 + 1 by norm_num, LapRnd118A.tw_double, LapRnd118A.tw_double]
        have h3 := LapRnd118A.tw_pos 918
        linarith only [h1, h2, h3]
      have h944 : 1 + tw 920 ≤ tw 944 := by
        have h1 : (2 : ℝ) ^ (0 : ℤ) ≤ tw 920 := LapRnd118A.tw_le (by norm_num)
        rw [zpow_zero] at h1
        have h2 : tw 921 ≤ tw 944 := LapRnd118A.tw_le (by norm_num)
        have h3 : tw 921 = 2 * tw 920 := by
          rw [show (921 : ℤ) = 920 + 1 by norm_num, LapRnd118A.tw_double]
        linarith only [h1, h2, h3]
      refine ⟨?_, Or.inl hL'⟩
      have htri : |H (r + 1) c + L (r + 1) c| ≤
          |(H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z)| + |H r c + L r c| + |z| := by
        have h1 := abs_add_le ((H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z))
          ((H r c + L r c) - z)
        rw [sub_add_cancel] at h1
        have h2 := abs_sub (H r c + L r c) z
        linarith only [h1, h2]
      push_cast
      linarith only [htri, hs.1, he1, he2, h920, h944, hI.1, hz1]
  have hsteps : ∀ r < R, ∀ c < 2,
      let z : ℝ := if c = 0 then (Z r).re else (Z r).im
      |(H (r + 1) c + L (r + 1) c) - ((H r c + L r c) - z)| ≤
          (6 / 5 : ℝ) * u ^ 2 * |H (r + 1) c| +
            (2 : ℝ) ^ (-151 : ℤ) * ((201 / 100 : ℝ) * |z| + |H r c| + |L r c|) ∧
        |L (r + 1) c| ≤ u * |H (r + 1) c| := by
    intro r hr c hc
    have hI := inv r hr.le c hc
    have hroom' := hroom r hr.le
    exact hstep r hr c hc (by linarith only [hI.1, hroom']) hI.2
  refine ⟨fun r hr c hc => (hsteps r hr c hc).2, ?_⟩
  set V : ℕ → ℂ := fun r => ⟨H r 0 + L r 0, H r 1 + L r 1⟩ with hV
  have h116 := rnd_116 R (fun k c => H k.val c.val) (fun k c => L k.val c.val)
    (fun r => Z r.val) hR1 hR (fun r => hz r.val r.isLt)
    (fun r c => by
      have h := hsteps r.val r.isLt c.val c.isLt
      have hiff : (c = 0) ↔ (c.val = 0) := Fin.ext_iff
      simp only [Fin.val_succ, Fin.val_castSucc, hiff]
      exact h)
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_one] at h116
  rw [Fin.sum_univ_eq_sum_range (fun r => ‖V (r + 1) - (V r - Z r)‖) R] at h116
  refine le_trans ?_ h116
  have htel : V R - (V 0 - ∑ r ∈ Finset.range R, Z r) =
      ∑ r ∈ Finset.range R, (V (r + 1) - (V r - Z r)) := by
    have h : ∑ r ∈ Finset.range R, (V (r + 1) - (V r - Z r)) =
        ∑ r ∈ Finset.range R, (V (r + 1) - V r) + ∑ r ∈ Finset.range R, Z r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [h, Finset.sum_range_sub]
    ring
  show ‖V R - (V 0 - ∑ r ∈ Finset.range R, Z r)‖ ≤ _
  rw [htel]
  exact norm_sum_le _ _

end NSOrbit.LapRnd118H
