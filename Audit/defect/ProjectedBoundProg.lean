import Audit.defect.ProjectedBoundSteps
import Audit.defect.projected

/-!
# `projected_bound`: the program

`defect/projected.py:817-891` over the steps of `ProjectedBoundSteps.lean`, and the exact numbers of a pair.
The contract is in `ProjectedBoundMain.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

/-- Lines 834-836, the matrix `jacobi` of the caller. -/
noncomputable def jacobiM (M : ArithModel) (q : ℕ) : Fin (q + 2) → Fin (q + 2) → Float64Val := fun i j =>
  if (j : ℕ) = i + 1 then jacobiOff M (i + 1) else if (i : ℕ) = j + 1 then jacobiOff M (j + 1) else float64Zero

end defect.projected.Bound

namespace defect.projected

open Bound

/-- `projected_bound`, lines 817-891. -/
noncomputable def projected_bound (M : ArithModel) (q : ℕ) {ι Λ B : Type} [Fintype B] (c : Cells ι Λ B)
    (p : Parts q B) (z : Proposals ι B q) : Prog Float64Val := do
  let mab ← Prog.each fun b : B => Prog.each fun e : Ent q => npAbs (mhat M p b e)
  let mx ← Prog.each fun b : B => npMax (mab b)
  let em : B → Float64Val := fun b => emFull M p b (mx b)
  let res ← Prog.each fun K : ι => Prog.any fun res => ¬ Skip c.cell em K →
    res ∈ gram_factors M (c.r0 K) (c.r1 K) q (jacobiM M q) (z.L K) (z.n2 K) (z.ndef K)
  let P ← Prog.each fun K : ι => derivGram M q (res K).1
  let kept ← Prog.each fun b : B => Prog.any fun k =>
    (Skip c.cell em (c.cell b) ∨ ¬ c.act b → k = float64Zero) ∧
    (¬ (Skip c.cell em (c.cell b) ∨ ¬ c.act b) → k ∈ pairKept M q (z.L (c.cell b))
      (chat M q (c.nm b) (res (c.cell b)).1 (c.r0 (c.cell b)) (c.r1 (c.cell b)) (c.z0 (c.cell b))
        (c.z1 (c.cell b)) (P (c.cell b)))
      (res (c.cell b)).2.1 (res (c.cell b)).2.2 (em b) (fun s => mhat M p b (emb q s)) (z.y b))
  let tot ← Prog.any fun t => IsSumTreeResult M
    (fun i => M.mul_rn (kept ((Fintype.equivFin B).symm i)) (weightB M c ((Fintype.equivFin B).symm i))) t
  let fitted := root M tot
  let residual := root M (seqsum M (List.ofFn p.fit))
  let other := root M (seqsum M (List.ofFn p.other))
  let unfitted := root M (seqsum M (List.ofFn p.unfit))
  let torus := root M (seqsum M (List.ofFn p.torus))
  let h ← libHypot (pyMin (M.add_rn (M.add_rn fitted residual) torus) (M.add_rn unfitted torus))
    (M.add_rn other torus)
  pure (M.mul_rn h (M.add_rn float64One (lit M (1 / 10 ^ 9))))

end defect.projected

namespace defect.projected.Bound

/-! ### The exact numbers of a pair -/

/-- 1 if `n <= n_max(K)`, else 0. -/
noncomputable def ind {ι Λ B : Type} (c : Cells ι Λ B) (b : B) : ℝ := open Classical in if c.act b then 1 else 0

/-- The exact constraint matrix `C^H` of a pair. -/
noncomputable def Cb {ι Λ B : Type} (q : ℕ) (c : Cells ι Λ B) (b : B) : Al q → Jc q → ℂ :=
  Cx q (c.nm b) (c.r0 (c.cell b)).val (c.r1 (c.cell b)).val (c.z0 (c.cell b)).val (c.z1 (c.cell b)).val

/-- The exact Gram matrix of a pair. -/
noncomputable def Gb {ι Λ B : Type} (q : ℕ) (c : Cells ι Λ B) (b : B) : (i : Fin 3) → Idx q i → Idx q i → ℝ :=
  Gk q (c.r0 (c.cell b)).val (c.r1 (c.cell b)).val

/-- The weight `tau * fac * mult` of a pair, without the factor `1 + 2^-22`. -/
noncomputable def cbv {ι Λ B : Type} (c : Cells ι Λ B) (b : B) : ℝ :=
  (c.T (c.lab b)).val * (c.f (c.cell b)).val * (c.mult b : ℝ) * ind c b

lemma ind_range {ι Λ B : Type} (c : Cells ι Λ B) (b : B) : 0 ≤ ind c b ∧ ind c b ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

lemma cbv_off {ι Λ B : Type} (c : Cells ι Λ B) (b : B) (h : ¬ c.act b) : cbv c b = 0 := by
  have z : ind c b = 0 := by unfold ind; rw [if_neg h]
  rw [cbv, z, mul_zero]

end defect.projected.Bound
