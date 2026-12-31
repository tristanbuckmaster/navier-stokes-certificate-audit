import Audit.cells.elimination
import Audit.arith.front
import NSOrbit.Proofs.LapRnd121Asm

/-! # A finite result of `gram_lower_bound` has a finite addend

`FrequencyForm.block` reads the bound `gram_lower_bound.contract` with the addend `E` on the right side.
`gram_lower_bound` reads only the lower triangle of `E`, so the bound means something only if that triangle is
finite. The theorem here shows that: if the lower triangle of the result is finite, then the lower triangle of `E`
is finite. A word of `E` that is not finite gives a low word of the result that is not finite. -/

open NSOrbit NSOrbit.KitFloat Common

namespace arith.front

private lemma pushTriple_first (M : ArithModel) (x h m r : Float64Val) :
    (JoinSec5B.pushTriple M x h m r).1 = M.add_rn h x := rfl

/-- The last word of `crt_finish` is finite only if both words of the addend are finite. -/
private lemma crt_addend_fin (M : ArithModel) (Lb : ArithLibsV5) (P : Rnd2aDefs.ModuliPlan) (S : ℕ → Float64Val)
    (bound sc1 sc2 cHi cLo : Float64Val)
    (h : (Rnd2aDefs.crtFinish M Lb P S bound sc1 sc2 cHi cLo).outLo.IsFin) : cHi.IsFin ∧ cLo.IsFin := by
  unfold Rnd2aDefs.crtFinish at h
  dsimp only at h
  obtain ⟨-, hlt, -⟩ := sumExact_isFin_of_snd M h
  have hht := (add_rn_isFin_args M (show (M.add_rn _ _).IsFin from hlt)).1
  obtain ⟨hw2, -, -⟩ := sumExact_isFin_of_snd M hht
  rw [pushTriple_first] at hw2
  obtain ⟨hw1, hlo⟩ := add_rn_isFin_args M hw2
  rw [pushTriple_first] at hw1
  exact ⟨(add_rn_isFin_args M hw1).2, hlo⟩

/-- A finite lower triangle of the result shows a finite lower triangle of the addend `E`. -/
theorem gram_lower_bound.finite_addend (M : ArithModel) (Lb : ArithLibsV5) (hO : OutsideFactsV5 M Lb)
    (clampNaN : Float64Val) (hclamp : clampNaN = .nan) (frexpExp : ℝ → ℤ)
    (hFrexp : ∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) (hL11 : ∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v)
    {k : Kind} {m n : ℕ} (A : PairMat k m n) (E : PairMat k n n) (bits n_add : ℕ) (res : GramOut k n)
    (hres : res ∈ gram_lower_bound M Lb clampNaN frexpExp A (some E) bits n_add)
    (hfin : res.mat.LowerFin) : E.LowerFin := by
  subst hclamp
  unfold gram_lower_bound at hres
  obtain ⟨plan, hp, u1, ht, sites, hs, u2, hr, hpure⟩ := hres
  rw [Prog.mem_pure] at hpure
  have emap : (some E).map pairWords = some (pairWords E) := rfl
  rw [pow2_exponent_eq frexpExp hFrexp hL11, gramSteps_eq, emap] at hpure
  have key : ∀ i j c : ℕ,
      ((Rnd2bDefs.gramLowerBound M Lb sites (isCx k) n bits n_add plan (colRow A) (some (pairWords E))).1.hi
        i j c).IsFin →
      ((Rnd2bDefs.gramLowerBound M Lb sites (isCx k) n bits n_add plan (colRow A) (some (pairWords E))).1.lo
        i j c).IsFin →
      ((pairWords E).hi i j c).IsFin ∧ ((pairWords E).lo i j c).IsFin := by
    intro i j c hhi hlo
    unfold Rnd2bDefs.gramLowerBound at hhi hlo
    dsimp only [Rnd2bDefs.diagAddMat] at hhi hlo
    by_cases h : i = j ∧ c = 0 ∧ i < n
    · rw [if_pos h] at hhi hlo
      have h1 := (NSOrbit.LapRnd121Asm.diagAdd_spec hO _ _ hhi hlo).2.1
      exact crt_addend_fin M Lb _ _ float64Zero _ _ _ _ h1
    · rw [if_neg h] at hlo
      exact crt_addend_fin M Lb _ _ float64Zero _ _ _ _ hlo
  intro i j hij
  have hm := hfin i j hij
  rw [hpure] at hm
  have hH := fin_num hm.1
  have hL := fin_num hm.2
  have word : ∀ c : ℕ, c = 0 ∨ (c = 1 ∧ isCx k = true) →
      (part (E i j).hi c).IsFin ∧ (part (E i j).lo c).IsFin := by
    intro c hc
    have both := key i j c
      (by rcases hc with rfl | ⟨rfl, h1⟩
          · exact hH.1
          · exact hH.2 h1)
      (by rcases hc with rfl | ⟨rfl, h1⟩
          · exact hL.1
          · exact hL.2 h1)
    have eh : (pairWords E).hi i j c = part (E i j).hi c := words_apply (fun a b => part (E a b).hi) i j c
    have el : (pairWords E).lo i j c = part (E i j).lo c := words_apply (fun a b => part (E a b).lo) i j c
    rwa [eh, el] at both
  cases k
  · have h0 := word 0 (Or.inl rfl)
    exact ⟨h0.1, h0.2⟩
  · have h0 := word 0 (Or.inl rfl)
    have h1 := word 1 (Or.inr ⟨rfl, rfl⟩)
    exact ⟨⟨h0.1, h1.1⟩, ⟨h0.2, h1.2⟩⟩

end arith.front
