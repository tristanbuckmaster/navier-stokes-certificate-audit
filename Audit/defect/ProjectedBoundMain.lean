import Audit.defect.ProjectedBoundLemmas
import Audit.defect.ProjectedBoundPair
import Audit.defect.ProjectedGramLow

/-!
# `projected_bound`, `defect/projected.py:817-891`: the contract

Page: `projected.md`. Program: `ProjectedBoundProg.lean`.

Conclusion (`projected_bound.contract`): `T(F0) <= X + a0` with `a0 = 2 l + 1e-140 sqrt(max 1 tau)`, in the form that
`_merge` asks for (`projected_stage.lean`): `sqrt(sum_j T(lab j) c_j) <= X + a0` with `c_j >= 0`.

`T` is written as exact numbers. `B` are the pairs (cell, label of `rows`), `Bo` the other labels with their cells.
For `b` in `B` the term is `4 pi f mult [n <= n_max] projNorm(moments of F0)^2`, where `projNorm` is the least norm over
the admissible fields (`ProjectedBound.lean`) for the exact constraint `Cx` and the exact Gram matrix `Gk`.

Not in Lean: that `projNorm` is the norm of the orthogonal projection of the page; that the equation `Cx` says
"divergence 0" (page, step (b)); that `T` splits into these terms (step (a)).

Hypotheses and their suppliers:
* `card`: memory of the card (page, Assumes).
* `boxes`: test `:421-426` of `projected_defect` and `_cells`. The test `:423` sees the rounded sides, so it gives
  `5/4 <= rn(rho1 - rho0)` and not `5/4 <= rho1 - rho0`.
* `labels`: `mult` by `mode_multiplicity`. `nm <= 10^6` (`nm = n m`): no line tests an upper limit of `n_max`; this is
  from the data (`n_max <= 31`, and `m <= 20` by `defect/ranges.py`).
* `cellf`, `table`, `tauNormal`: `checks/data_conditions.py:1604-1628`, `count/count.py:143`.
* `n2_norm`, `ndef_norm`: NumPy gives norms.
* `moments`: conclusion 1 of `projected_defect` (`ProjectedDefectContract.lean`), asked only for the pairs with `n <= n_max`.
* `fitted_sum`, `unfitted_sum`, `other_sum`, `stored`: the sums of `projected_defect` together with step (a) of the
  page (the sums: `projected_defect.short`; step (a) by hand); `l` is the loss by products that are too small for a double.
Not a hypothesis: that the exact Gram matrices are at least `1/441` (page, *Loss* 3) is `gram_low`
(`ProjectedGramLow.lean`).
* `tau`: names the largest product.
The warnings of `LIMITS.md`, rows 28 (`Warning28`) and 34 (`MeshM`), are hypotheses of `projected_bound.contract_run` only.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

/-- The bound of one pair: skipped cells (page, step (i)), `gram_factors`, the constraint matrix and `pairKept`. -/
lemma pair_bound (M : ArithModel) {q nm : ℕ} (q2 : 2 ≤ q) (q10 : q ≤ 10) (nm6 : nm ≤ 10 ^ 6)
    {r0 r1 z0 z1 : Float64Val}
    (box : (r0.IsFin ∧ r1.IsFin ∧ z0.IsFin ∧ z1.IsFin) ∧ 0 ≤ r0.val ∧ 5 / 4 ≤ M.rn (r1.val - r0.val) ∧
      r1.val ≤ 60000 ∧ 5 / 4 ≤ M.rn (z1.val - z0.val) ∧ z1.val - z0.val ≤ 200000)
    {L : (i : Fin 3) → Fin (gOrd q i) → Fin (gOrd q i) → Float64Val} {n2v ndef : Float64Val}
    (n2_norm : n2v.IsFin → 0 ≤ n2v.val) (ndef_norm : NonNegOrInf ndef) (low : GramLow (Gk q r0.val r1.val))
    {μ : Al q → ℂ} {mhat : Al q → CF} {y : Jc q → CF} {em k : Float64Val}
    (data : em.IsFin → 0 ≤ em.val ∧ (∃ mm, 0 ≤ mm ∧ (∀ s, CFin (mhat s)) ∧ (∀ s, ‖cv (mhat s)‖ ≤ mm) ∧
      ∀ s, ‖μ s - cv (mhat s)‖ + 9 / 10 ^ 13 * mm ≤ (1 + 10 * u) * em.val + 1 / 10 ^ 190) ∧
      (em.val = 0 → ∀ s, ‖μ s‖ ≤ 1 / 10 ^ 180))
    {Sk : Prop} (skz : Sk → em.IsFin ∧ em.val = 0)
    {g : (Fin (q + 2) → Fin (q + 2) → Float64Val) × Float64Val × Float64Val}
    (gm : ¬ Sk → g ∈ gram_factors M r0 r1 q (jacobiM M q) L n2v ndef)
    {P : Fin (q + 1) → Fin (q + 1) → Float64Val} (hP : P ∈ derivGram M q g.1)
    (k0 : Sk → k = float64Zero)
    (km : ¬ Sk → k ∈ pairKept M q L (chat M q nm g.1 r0 r1 z0 z1 P) g.2.1 g.2.2 em mhat y) (kf : k.IsFin) :
    projNorm (Cx q nm r0.val r1.val z0.val z1.val) (Gk q r0.val r1.val) μ
        ≤ (1 + 30 * u) * Real.sqrt k.val + 1 / 10 ^ 148 ∧ 0 ≤ k.val := by
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  by_cases sk : Sk
  · obtain ⟨ef, ez⟩ := skz sk
    have tiny := (data ef).2.2 ez
    rw [k0 sk, val_float64Zero, Real.sqrt_zero, mul_zero, zero_add]
    refine ⟨?_, le_rfl⟩
    refine (projNorm_le_low (Cx q nm r0.val r1.val z0.val z1.val) low μ).trans ?_
    have B19 : (0 : ℝ) ≤ 19 := by norm_num
    have card19 : (Fintype.card (Al q) : ℝ) ≤ 19 ^ 2 := by
      exact_mod_cast le_trans (card_Al_le q10) (by norm_num : 341 ≤ 19 ^ 2)
    have nn := n2_le_card (by positivity) B19 card19 tiny
    refine (mul_le_mul_of_nonneg_left nn (by norm_num : (0 : ℝ) ≤ 21)).trans ?_
    norm_num
  obtain ⟨⟨r0f, r1f, z0f, z1f⟩, r00, hr', top, hz', ztop⟩ := box
  have hr5 := side_wide M hr'
  have hz := side_wide M hz'
  have r15 : 5 / 4 ≤ r1.val :=
    hr'.trans (rn_le_of_le M (isFloat64Unbounded_val r1f) (by linarith only [r00]))
  have h01 : r0.val ≤ r1.val := by linarith only [hr5]
  obtain ⟨hg, -, dfin, d1, hk3, hsize, s0, d0⟩ :=
    gram_factors.contract M r0f r1f r00 (by linarith only [hr5]) r15
      (top.trans (by norm_num)) (jacobiM_given M q10) n2_norm ndef_norm
      (show (g.1, g.2.1, g.2.2) ∈ gram_factors M r0 r1 q (jacobiM M q) L n2v ndef from gm sk)
  have shigh : g.2.1.val ≤ 900 := (le_abs_self _).trans hsize.le
  have slow : 1 / 1000 ≤ g.2.1.val := by
    have i0 : Fin (gramOrder q 0) := ⟨0, show 0 < q + 1 by omega⟩
    exact size_low i0 (fun a b => (L 0 a b).val) r00 h01 top s0 (hk3 0).1 d0 d1 (hk3 0).2.1
  have near : ∀ s j, CFin (chat M q nm g.1 r0 r1 z0 z1 P s j) →
      ‖cv (chat M q nm g.1 r0 r1 z0 z1 P s j) - Cx q nm r0.val r1.val z0.val z1.val s j‖
        ≤ 40 * u * ‖Cx q nm r0.val r1.val z0.val z1.val s j‖ + 1 / (10 ^ 140) ^ 2 := by
    intro s j f
    exact chat_near M q10 nm6 hP r0f r1f z0f z1f r00 hr5 top hz ztop hg s j f
  have one : 1 ≤ n2 (fun p : Al q × Jc q => Cx q nm r0.val r1.val z0.val z1.val p.1 p.2) := Cx_one q2 hr5
  have big : n2 (fun p : Al q × Jc q => Cx q nm r0.val r1.val z0.val z1.val p.1 p.2) ≤ 10 ^ 11 := by
    have cd : (Fintype.card (Al q × Jc q) : ℝ) ≤ 204 ^ 2 := by
      have h1 := card_Al_le (q := q) q10
      have h2 : Fintype.card (Jc q) ≤ 121 := by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact Nat.mul_le_mul (show q + 1 ≤ 11 by omega) (show q + 1 ≤ 11 by omega)
      rw [Fintype.card_prod]
      exact_mod_cast le_trans (Nat.mul_le_mul h1 h2) (by norm_num : 341 * 121 ≤ 204 ^ 2)
    refine (n2_le_card (c := 100000000) (B := 204) (by norm_num) (by norm_num) cd fun p => ?_).trans (by norm_num)
    exact Cx_norm q10 nm6 r00 hr5 top hz p.1 p.2
  have out := pairKept.contract M q10 (km sk) (C := Cx q nm r0.val r1.val z0.val z1.val) (r0 := r0.val) (r1 := r1.val)
    (μ := μ) slow shigh dfin d0 d1 (fun i => (hk3 i).1) (fun i => (hk3 i).2.1) (fun i => (hk3 i).2.2)
    near one big (fun ef => ⟨(data ef).1, (data ef).2.1⟩) kf
  exact ⟨out.2.2, out.2.1⟩

end defect.projected.Bound

namespace defect.projected

open Bound

/-! ### The contract -/

theorem projected_bound.contract (M : ArithModel) {q : ℕ} (q2 : 2 ≤ q) (q10 : q ≤ 10) {ι Λ B Bo : Type}
    [Fintype B] [Fintype Bo] (c : Cells ι Λ B) (p : Parts q B) (z : Proposals ι B q)
    (card : Fintype.card B + 600 ≤ 2 ^ 31)
    (boxes : ∀ K, ((c.r0 K).IsFin ∧ (c.r1 K).IsFin ∧ (c.z0 K).IsFin ∧ (c.z1 K).IsFin) ∧ 0 ≤ (c.r0 K).val ∧
      5 / 4 ≤ M.rn ((c.r1 K).val - (c.r0 K).val) ∧ (c.r1 K).val ≤ 60000 ∧
      5 / 4 ≤ M.rn ((c.z1 K).val - (c.z0 K).val) ∧
      (c.z1 K).val - (c.z0 K).val ≤ 200000)
    (labels : ∀ b, c.nm b ≤ 10 ^ 6 ∧ (c.mult b = 1 ∨ c.mult b = 2))
    (cellf : ∀ K, (c.f K).IsFin ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ (c.f K).val ∧ (c.f K).val ≤ 1)
    (table : ∀ l, (c.T l).IsFin ∧ 0 ≤ (c.T l).val)
    (tauNormal : ∀ b, (c.T (c.lab b)).val * (c.f (c.cell b)).val = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ (c.T (c.lab b)).val * (c.f (c.cell b)).val)
    (n2_norm : ∀ K, (z.n2 K).IsFin → 0 ≤ (z.n2 K).val) (ndef_norm : ∀ K, NonNegOrInf (z.ndef K))
    (μbar : Fin 8 → B → Ent q → ℂ) (μF : B → Ent q → ℂ)
    (moments : ∀ k b e, c.act b → (p.em k b).IsFin → 0 ≤ (p.em k b).val ∧ CFin (p.m k b e) ∧
      ‖μbar k b e - cv (p.m k b e)‖ + 1 / 10 ^ 13 * ‖cv (p.m k b e)‖
        ≤ (1 - 1 / 10 ^ 10) * (p.em k b).val + 1 / 10 ^ 198)
    (labo : Bo → Λ) (wo πo : Bo → ℝ) (wo0 : ∀ o, 0 ≤ wo o) (πo0 : ∀ o, 0 ≤ πo o)
    (stored : ∀ k, ((p.fit k).IsFin → 0 ≤ (p.fit k).val) ∧ ((p.other k).IsFin → 0 ≤ (p.other k).val) ∧
      ((p.unfit k).IsFin → 0 ≤ (p.unfit k).val) ∧ ((p.torus k).IsFin → 0 ≤ (p.torus k).val))
    {ℓ τ : ℝ} (ℓ0 : 0 ≤ ℓ) (tau : ∀ b, (c.T (c.lab b)).val * (c.f (c.cell b)).val ≤ τ)
    (fitted_sum : (∀ k, (p.fit k).IsFin) →
      Real.sqrt (4 * Real.pi * ∑ b, cbv c b * projNorm (Cb q c b) (Gb q c b)
          (fun s => μF b (emb q s) - ∑ k, μbar k b (emb q s)) ^ 2)
        ≤ Real.sqrt (4 * Real.pi * ∑ k, (p.fit k).val) + ℓ)
    (unfitted_sum : (∀ k, (p.unfit k).IsFin) →
      Real.sqrt (4 * Real.pi * ∑ b, cbv c b * projNorm (Cb q c b) (Gb q c b) (fun s => μF b (emb q s)) ^ 2)
        ≤ Real.sqrt (4 * Real.pi * ∑ k, (p.unfit k).val) + ℓ)
    (other_sum : (∀ k, (p.other k).IsFin) →
      Real.sqrt (4 * Real.pi * ∑ o, (c.T (labo o)).val * wo o * πo o ^ 2)
        ≤ Real.sqrt (4 * Real.pi * ∑ k, (p.other k).val) + ℓ)
    {X : Float64Val} (out : X ∈ projected_bound M q c p z) (fin : X.IsFin) :
    0 ≤ X.val ∧ ∃ cj : B ⊕ Bo → ℝ, (∀ j, 0 ≤ cj j) ∧
      (∀ b, cj (Sum.inl b) = 4 * Real.pi * (c.f (c.cell b)).val * (c.mult b : ℝ) * ind c b *
        projNorm (Cb q c b) (Gb q c b) (fun s => μF b (emb q s)) ^ 2) ∧
      (∀ o, cj (Sum.inr o) = 4 * Real.pi * wo o * πo o ^ 2) ∧
      Real.sqrt (∑ j, (c.T (Sum.elim c.lab labo j)).val * cj j)
        ≤ X.val + (2 * ℓ + 1 / 10 ^ 140 * Real.sqrt (max 1 τ)) := by
  classical
  have um := u_num
  have u0 := u_nonneg
  have small : (1 : ℝ) / 10 ^ 15 ≤ 1 / 100000 := by norm_num
  have us : u ≤ 1 / 100000 := um.trans small
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_le_four
  -- the Gram matrices are not small (page, *Loss* 3)
  have low : ∀ b : B, GramLow (Gk q (c.r0 (c.cell b)).val (c.r1 (c.cell b)).val) := fun b => by
    obtain ⟨-, r00, side, -⟩ := boxes (c.cell b)
    exact gram_low q10 r00 (side_wide M side)
  -- ### the results of the program
  unfold projected_bound at out
  simp only [Prog.mem_bind, Prog.mem_pure] at out
  obtain ⟨mab, hmab, mx, hmx, res, hres, P, hP, kept, hkept, tot, htot, h, hh, rfl⟩ := out
  set em : B → Float64Val := fun b => emFull M p b (mx b) with hem
  -- ### exact objects
  set μG : B → Al q → ℂ := fun b s => ∑ k, μbar k b (emb q s) with hμG
  set πF : B → ℝ := fun b => projNorm (Cb q c b) (Gb q c b) (fun s => μF b (emb q s)) with hπF
  set πG : B → ℝ := fun b => projNorm (Cb q c b) (Gb q c b) (μG b) with hπG
  set πD : B → ℝ := fun b => projNorm (Cb q c b) (Gb q c b) (fun s => μF b (emb q s) - μG b s) with hπD
  set cb : B → ℝ := fun b => cbv c b with hcb
  have ind0 := ind_range c
  have f0 : ∀ K, 0 < (c.f K).val := fun K => lt_of_lt_of_le (zpow_pos two_pos _) (cellf K).2.1
  have mult1 : ∀ b, (1 : ℝ) ≤ (c.mult b : ℝ) ∧ (c.mult b : ℝ) ≤ 2 := by
    intro b
    rcases (labels b).2 with h | h <;> rw [h] <;> norm_num
  have Tf0 : ∀ b, 0 ≤ (c.T (c.lab b)).val * (c.f (c.cell b)).val := fun b => mul_nonneg (table _).2 (f0 _).le
  have cb0 : ∀ b, 0 ≤ cb b := fun b =>
    mul_nonneg (mul_nonneg (Tf0 b) (Nat.cast_nonneg _)) (ind0 b).1
  have nonneg : ∀ (b : B) (μ : Al q → ℂ), 0 ≤ projNorm (Cb q c b) (Gb q c b) μ := fun b μ => projNorm_nonneg _ _ _
  have tri : ∀ b, πF b ≤ πG b + πD b := by
    intro b
    have t := projNorm_add_le (Cb q c b) (low b) (μG b) (fun s => μF b (emb q s) - μG b s)
    have e : (fun s => μG b s + (μF b (emb q s) - μG b s)) = fun s => μF b (emb q s) := by
      funext s; ring
    rw [e] at t
    exact t
  -- ### the sizes of the losses
  set W := Real.sqrt (max 1 τ) with hW
  have W1 : 1 ≤ W := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_max_left _ _)
  have W0 : 0 ≤ W := le_trans zero_le_one W1
  -- ### the last lines: `hypot`, `UP`
  set fitted := root M tot with hfitted
  set residual := root M (seqsum M (List.ofFn p.fit)) with hresidual
  set other := root M (seqsum M (List.ofFn p.other)) with hother
  set unfitted := root M (seqsum M (List.ofFn p.unfit)) with hunfitted
  set torus := root M (seqsum M (List.ofFn p.torus)) with htorus
  set pm := pyMin (M.add_rn (M.add_rn fitted residual) torus) (M.add_rn unfitted torus) with hpm
  set oth := M.add_rn other torus with hoth
  set up := M.add_rn float64One (lit M (1 / 10 ^ 9)) with hup
  obtain ⟨upf, uplo, uphi⟩ := up_facts M
  rw [← hup] at upf uplo uphi
  have Xargs := mul_rn_isFin_args M fin
  obtain ⟨⟨pmf, othf⟩, h0, herr⟩ := hh Xargs.1
  have oargs := add_rn_isFin_args M othf
  obtain ⟨-, oth0', Oo⟩ := root_sum M p.other (fun k => (stored k).2.1) oargs.1
  obtain ⟨-, tor0, -⟩ := root_sum M p.torus (fun k => (stored k).2.2.2) oargs.2
  rw [← hother] at oth0' Oo
  rw [← htorus] at tor0
  obtain ⟨othl, oth0⟩ := add_low M othf oth0' tor0
  rw [← hoth] at othl oth0
  have X0 : 0 ≤ (M.mul_rn h up).val := (mul_low M fin h0 (le_trans (by positivity) uplo)).2
  have finish : ∀ (e1 : ℝ) (A C : ℝ), 0 ≤ A → 0 ≤ C → 0 ≤ e1 → 0 ≤ pm.val → e1 ≤ ℓ + 1 / 10 ^ 141 * W →
      (1 - 3 * u) * (A - e1) ≤ pm.val → (1 - 3 * u) * (C - (ℓ + 1 / 10 ^ 148)) ≤ oth.val →
      Real.sqrt (A ^ 2 + C ^ 2) ≤ (M.mul_rn h up).val + (2 * ℓ + 1 / 10 ^ 140 * W) := by
    intro e1 A C A0 C0 e10 pm0 e1le hA hC
    have t : Real.sqrt (A ^ 2 + C ^ 2) ≤ (M.mul_rn h up).val + e1 + (ℓ + 1 / 10 ^ 148) + 4 / (10 ^ 150) ^ 2 :=
      end_bound M hh fin pm0 oth0 A0 C0 e10 (add_nonneg ℓ0 (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 148)) hA hC
    have tiny : (4 : ℝ) / (10 ^ 150) ^ 2 + 1 / 10 ^ 148 ≤ 1 / 10 ^ 141 := by norm_num
    have tw : (1 : ℝ) / 10 ^ 141 ≤ 1 / 10 ^ 141 * W := le_mul_of_one_le_right (by positivity) W1
    have two : (2 : ℝ) / 10 ^ 141 * W ≤ 1 / 10 ^ 140 * W := mul_le_mul_of_nonneg_right (by norm_num) W0
    have e3 : (2 : ℝ) / 10 ^ 141 * W = 1 / 10 ^ 141 * W + 1 / 10 ^ 141 * W := by ring
    linarith only [t, e1le, tiny, tw, two, e3]
  -- ### the other labels
  set AF := Real.sqrt (4 * Real.pi * ∑ b, cb b * πF b ^ 2) with hAF
  set AO := Real.sqrt (4 * Real.pi * ∑ o, (c.T (labo o)).val * wo o * πo o ^ 2) with hAO
  have CO : (1 - 3 * u) * (AO - (ℓ + 1 / 10 ^ 148)) ≤ oth.val := by
    have ofin : ∀ k, (p.other k).IsFin := (root_sum M p.other (fun k => (stored k).2.1) oargs.1).1
    have s := other_sum ofin
    have a : AO - (ℓ + 1 / 10 ^ 148) ≤ other.val := by
      have t : (1 : ℝ) / 10 ^ 149 ≤ 1 / 10 ^ 148 := by norm_num
      linarith only [s, Oo, t]
    have b : (1 - u) * other.val ≤ oth.val := by
      refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right tor0) (by linarith only [us])) othl
    refine (mul_le_mul_of_nonneg_left a (by linarith only [us])).trans (le_trans ?_ b)
    exact mul_le_mul_of_nonneg_right (by linarith only [u0]) oth0'
  -- ### the whole sum
  have total : ∀ cj : B ⊕ Bo → ℝ, (∀ b, cj (Sum.inl b) = 4 * Real.pi * (c.f (c.cell b)).val * (c.mult b : ℝ) *
        ind c b * πF b ^ 2) → (∀ o, cj (Sum.inr o) = 4 * Real.pi * wo o * πo o ^ 2) →
      ∑ j, (c.T (Sum.elim c.lab labo j)).val * cj j = AF ^ 2 + AO ^ 2 := by
    intro cj h1 h2
    rw [Fintype.sum_sum_type, hAF, hAO,
      Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => mul_nonneg (cb0 b) (sq_nonneg _))),
      Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun o _ =>
        mul_nonneg (mul_nonneg (table _).2 (wo0 o)) (sq_nonneg _))), Finset.mul_sum, Finset.mul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_congr rfl fun o _ => ?_)
    · simp only [Sum.elim_inl, h1, hcb, cbv]; ring
    · simp only [Sum.elim_inr, h2]; ring
  refine ⟨X0, Sum.elim (fun b => 4 * Real.pi * (c.f (c.cell b)).val * (c.mult b : ℝ) * ind c b * πF b ^ 2)
    (fun o => 4 * Real.pi * wo o * πo o ^ 2), ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · rintro (b | o)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (f0 _).le) (Nat.cast_nonneg _))
        (ind0 b).1) (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (by positivity) (wo0 o)) (sq_nonneg _)
  rw [total _ (fun _ => rfl) (fun _ => rfl)]
  have AF0 : 0 ≤ AF := Real.sqrt_nonneg _
  have AO0 : 0 ≤ AO := Real.sqrt_nonneg _
  have branch : pm = M.add_rn (M.add_rn fitted residual) torus ∨ pm = M.add_rn unfitted torus :=
    pyMin_mem _ _
  rcases branch with branch | branch
  swap
  -- ### the branch without the fit
  · have a := add_rn_isFin_args M (branch ▸ pmf)
    obtain ⟨ufin, un0, uu⟩ := root_sum M p.unfit (fun k => (stored k).2.2.1) a.1
    rw [← hunfitted] at un0 uu
    obtain ⟨pl, p0⟩ := add_low M (branch ▸ pmf) un0 tor0
    rw [← branch] at pl p0
    refine finish (ℓ + 1 / 10 ^ 148) AF AO AF0 AO0 (add_nonneg ℓ0 (by positivity)) p0 ?_ ?_ CO
    · have t : (1 : ℝ) / 10 ^ 148 ≤ 1 / 10 ^ 141 := by norm_num
      exact add_le_add le_rfl (t.trans (le_mul_of_one_le_right (by positivity) W1))
    · have s : AF ≤ _ + ℓ := unfitted_sum ufin
      have b : AF - (ℓ + 1 / 10 ^ 148) ≤ unfitted.val := by
        have t : (1 : ℝ) / 10 ^ 149 ≤ 1 / 10 ^ 148 := by norm_num
        linarith only [s, uu, t]
      have d : (1 - u) * unfitted.val ≤ pm.val :=
        le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right tor0) (by linarith only [us])) pl
      refine (mul_le_mul_of_nonneg_left b (by linarith only [us])).trans (le_trans ?_ d)
      exact mul_le_mul_of_nonneg_right (by linarith only [u0]) un0
  -- ### the branch with the fit
  have a := add_rn_isFin_args M (branch ▸ pmf)
  have a' := add_rn_isFin_args M a.1
  obtain ⟨ffin, res0, rr⟩ := root_sum M p.fit (fun k => (stored k).1) a'.2
  rw [← hresidual] at res0 rr
  have fitf := a'.1
  have totf : tot.IsFin := by
    have h' : (root M tot).IsFin := fitf
    unfold root at h'
    exact (mul_rn_isFin_args M (sqrt_rn_isFin_args M h').1).2
  have prodf := fun i => tree_fin M htot totf i
  have bf : ∀ b, (kept b).IsFin ∧ (weightB M c b).IsFin := by
    intro b
    have h := mul_rn_isFin_args M (prodf (Fintype.equivFin B b))
    simpa only [Equiv.symm_apply_apply] using h
  -- the data of one pair
  have data : ∀ b, c.act b → (em b).IsFin → 0 ≤ (em b).val ∧ (∃ mm, 0 ≤ mm ∧ (∀ s : Al q, CFin (mhat M p b (emb q s))) ∧
      (∀ s : Al q, ‖cv (mhat M p b (emb q s))‖ ≤ mm) ∧
      ∀ s : Al q, ‖μG b s - cv (mhat M p b (emb q s))‖ + 9 / 10 ^ 13 * mm
        ≤ (1 + 10 * u) * (em b).val + 1 / 10 ^ 190) ∧
      ((em b).val = 0 → ∀ s : Al q, ‖μG b s‖ ≤ 1 / 10 ^ 180) := fun b act ef =>
    pair_data M p μbar b (fun k e => moments k b e act) (mab b) (mx b) (hmab b) (hmx b) ef
  -- the bound of one pair
  have pair : ∀ b, c.act b → πG b ≤ (1 + 30 * u) * Real.sqrt (kept b).val + 1 / 10 ^ 148 ∧ 0 ≤ (kept b).val := by
    intro b act
    have hk : (Skip c.cell em (c.cell b) ∨ ¬ c.act b → kept b = float64Zero) ∧
        (¬ (Skip c.cell em (c.cell b) ∨ ¬ c.act b) → kept b ∈ pairKept M q (z.L (c.cell b))
          (chat M q (c.nm b) (res (c.cell b)).1 (c.r0 (c.cell b)) (c.r1 (c.cell b)) (c.z0 (c.cell b))
            (c.z1 (c.cell b)) (P (c.cell b)))
          (res (c.cell b)).2.1 (res (c.cell b)).2.2 (em b) (fun s => mhat M p b (emb q s)) (z.y b)) := hkept b
    exact pair_bound M q2 q10 (labels b).1 (boxes (c.cell b)) (n2_norm _) (ndef_norm _) (low b)
      (μ := μG b) (mhat := fun s => mhat M p b (emb q s)) (data b act) (Sk := Skip c.cell em (c.cell b)) (fun sk => sk b rfl)
      (g := res (c.cell b)) (hres (c.cell b)) (hP (c.cell b)) (fun sk => hk.1 (Or.inl sk))
      (fun sk => hk.2 (not_or.2 ⟨sk, not_not.2 act⟩)) (bf b).1
  -- the weights
  have weight : ∀ b, 0 ≤ (weightB M c b).val ∧
      (c.act b → (1 - u) ^ 4 * (1 + 2 ^ (-22 : ℤ)) * cb b ≤ (weightB M c b).val) := fun b =>
    weight_low M c b (labels b).2 (cellf _) (table _).2 (tauNormal b) (bf b).2
  -- the long sum
  have kept0 : ∀ b, 0 ≤ (kept b).val := by
    intro b
    by_cases act : c.act b
    · exact (pair b act).2
    · have z := (show (Skip c.cell em (c.cell b) ∨ ¬ c.act b → kept b = float64Zero) ∧ _ from hkept b).1
        (Or.inr act)
      rw [z, val_float64Zero]
  have wlow : ∀ b, cb b = 0 ∨ (1 - u) ^ 4 * (1 + 2 ^ (-22 : ℤ)) * cb b ≤ (weightB M c b).val := by
    intro b
    by_cases act : c.act b
    · exact Or.inr ((weight b).2 act)
    · exact Or.inl (cbv_off c b act)
  obtain ⟨tot0, low_tot⟩ := long_sum M card kept (weightB M c) cb cb0 kept0 (fun b => (weight b).1) wlow htot totf
  obtain ⟨fit0, fitl⟩ := root_low M tot0 fitf
  rw [← hfitted] at fit0 fitl
  obtain ⟨il, i0⟩ := add_low M a.1 fit0 res0
  obtain ⟨pl, p0⟩ := add_low M (branch ▸ pmf) i0 tor0
  rw [← branch] at pl p0
  -- the part of the fit
  set G := Real.sqrt (4 * Real.pi * ∑ b, cb b * πG b ^ 2) with hG
  set D := Real.sqrt (4 * Real.pi * ∑ b, cb b * πD b ^ 2) with hD
  have sq4 : ∀ x : B → ℝ, Real.sqrt (4 * Real.pi * ∑ b, cb b * x b ^ 2)
      = Real.sqrt (4 * Real.pi) * Real.sqrt (∑ b, cb b * x b ^ 2) := fun x => Real.sqrt_mul (by positivity) _
  have FGD : AF ≤ G + D := by
    have h := weighted_le (c := cb) (x := πF) (y := πG) (z := πD) cb0 (fun b => nonneg b _)
      (fun b => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg b _) (tri b) 2) (cb0 b))
    have m := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (4 * Real.pi))
    rw [mul_add, ← sq4, ← sq4, ← sq4] at m
    exact m
  have Dle : D ≤ residual.val + (ℓ + 1 / 10 ^ 148) := by
    have s : D ≤ _ + ℓ := fitted_sum ffin
    have t : (1 : ℝ) / 10 ^ 149 ≤ 1 / 10 ^ 148 := by norm_num
    linarith only [s, rr, t]
  have Gle : G ≤ fitted.val + 1 / 10 ^ 142 * W := by
    set y : B → ℝ := fun b => (1 + 30 * u) * Real.sqrt (kept b).val with hy
    have h := weighted_le (c := cb) (x := πG) (y := y) (z := fun _ => 1 / 10 ^ 148) cb0 (fun b => nonneg b _)
      (fun b => by
        by_cases act : c.act b
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg b _) (pair b act).1 2) (cb0 b)
        · have z : cb b = 0 := cbv_off c b act
          rw [z, zero_mul, zero_mul])
    have m := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (4 * Real.pi))
    rw [mul_add, ← sq4, ← sq4, ← sq4] at m
    have ky : ∑ b, cb b * y b ^ 2 = (1 + 30 * u) ^ 2 * ∑ b, cb b * (kept b).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases act : c.act b
      · simp only [hy]
        rw [mul_pow, Real.sq_sqrt (pair b act).2]; ring
      · have z : cb b = 0 := cbv_off c b act
        rw [z, zero_mul, zero_mul, mul_zero]
    set smk := ∑ b, cb b * (kept b).val with hsm
    have first : Real.sqrt (4 * Real.pi * ∑ b, cb b * y b ^ 2) ≤ fitted.val + 2 / 10 ^ 143 := by
      have c1 : (0 : ℝ) ≤ 1 + 30 * u := by linarith only [u0]
      have e : Real.sqrt (4 * Real.pi * ∑ b, cb b * y b ^ 2)
          = (1 + 30 * u) * Real.sqrt (4 * Real.pi * smk) := by
        rw [ky, show 4 * Real.pi * ((1 + 30 * u) ^ 2 * smk) = (1 + 30 * u) ^ 2 * (4 * Real.pi * smk) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c1]
      rw [e]
      have k : Real.sqrt (4 * Real.pi * smk) ≤ Real.sqrt (4 * Real.pi * tot.val) + 1 / 10 ^ 144 := by
        refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (by positivity), ?_⟩
        rw [add_sq, Real.sq_sqrt (mul_nonneg (by positivity) tot0)]
        have a := mul_le_mul_of_nonneg_left (show smk ≤ tot.val + 1 / (10 ^ 145) ^ 2 by linarith only [low_tot])
          (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
        have b : 4 * Real.pi * (1 / (10 ^ 145) ^ 2) ≤ (1 / 10 ^ 144) ^ 2 := by
          have : 4 * Real.pi ≤ 16 := by linarith only [pi4]
          refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
          norm_num
        have z : 0 ≤ 2 * Real.sqrt (4 * Real.pi * tot.val) * (1 / 10 ^ 144) :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by positivity)
        rw [mul_add] at a
        linarith only [a, b, z]
      have c30 : 1 + 30 * u ≤ 1 + 1 / 10 ^ 10 := by
        have : 30 * u ≤ 1 / 10 ^ 10 := by rw [u_eq]; norm_num
        linarith only [this]
      have m1 := mul_le_mul_of_nonneg_left k c1
      have m2 := mul_le_mul_of_nonneg_right c30 (Real.sqrt_nonneg (4 * Real.pi * tot.val))
      have t : (1 + 30 * u) * (1 / 10 ^ 144) ≤ 1 / 10 ^ 143 := by
        have : 1 + 30 * u ≤ 2 := by linarith only [us]
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
        norm_num
      have tt : (1 : ℝ) / 10 ^ 149 + 1 / 10 ^ 143 ≤ 2 / 10 ^ 143 := by norm_num
      rw [mul_add] at m1
      linarith only [m1, m2, t, fitl, tt]
    have second : Real.sqrt (4 * Real.pi * ∑ b, cb b * (1 / 10 ^ 148 : ℝ) ^ 2) ≤ 3 / 10 ^ 143 * W := by
      have each : ∀ b, cb b ≤ 2 * max 1 τ := by
        intro b
        have h1 : (c.T (c.lab b)).val * (c.f (c.cell b)).val ≤ max 1 τ := (tau b).trans (le_max_right _ _)
        have h2 := mul_le_mul h1 (mult1 b).2 (Nat.cast_nonneg _) (le_trans zero_le_one (le_max_left 1 τ))
        have h3 := mul_le_mul h2 (ind0 b).2 (ind0 b).1
          (mul_nonneg (le_trans zero_le_one (le_max_left 1 τ)) (by norm_num))
        rw [mul_one, mul_comm (max 1 τ)] at h3
        exact h3
      have sum : ∑ b, cb b ≤ 2 ^ 32 * max 1 τ := by
        refine (Finset.sum_le_sum fun b _ => each b).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card B : ℝ) ≤ 2 ^ 31 := by
          have : Fintype.card B + 600 ≤ 2 ^ 31 := card
          exact_mod_cast le_trans (Nat.le_add_right _ _) this
        refine (mul_le_mul_of_nonneg_right this
          (mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left 1 τ)))).trans (le_of_eq ?_)
        ring
      refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) W0, ?_⟩
      have W2 : W ^ 2 = max 1 τ := Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))
      rw [mul_pow, W2, ← Finset.sum_mul]
      have s0 : 0 ≤ ∑ b, cb b := Finset.sum_nonneg fun b _ => cb0 b
      have a : 4 * Real.pi * ((∑ b, cb b) * (1 / 10 ^ 148) ^ 2)
          ≤ 16 * (2 ^ 32 * max 1 τ * (1 / 10 ^ 148) ^ 2) :=
        mul_le_mul (by linarith only [pi4]) (mul_le_mul_of_nonneg_right sum (sq_nonneg _))
          (mul_nonneg s0 (sq_nonneg _)) (by norm_num)
      refine a.trans (le_trans (le_of_eq (show 16 * (2 ^ 32 * max 1 τ * (1 / 10 ^ 148 : ℝ) ^ 2)
        = (16 * 2 ^ 32 * (1 / 10 ^ 148) ^ 2) * max 1 τ by ring)) (mul_le_mul_of_nonneg_right (by norm_num)
        (le_trans zero_le_one (le_max_left _ _))))
    have tt : (2 : ℝ) / 10 ^ 143 * W + 3 / 10 ^ 143 * W ≤ 1 / 10 ^ 142 * W := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) W0
    have two : (2 : ℝ) / 10 ^ 143 ≤ 2 / 10 ^ 143 * W := le_mul_of_one_le_right (by positivity) W1
    linarith only [m, first, second, tt, two]
  -- together
  refine finish (ℓ + 1 / 10 ^ 148 + 1 / 10 ^ 142 * W) AF AO AF0 AO0
    (add_nonneg (add_nonneg ℓ0 (by positivity)) (mul_nonneg (by positivity) W0)) p0 ?_ ?_ CO
  · have t : (1 : ℝ) / 10 ^ 148 ≤ 1 / 10 ^ 142 * W :=
      le_trans (by norm_num) (le_mul_of_one_le_right (by positivity) W1)
    have tt : (1 : ℝ) / 10 ^ 142 * W + 1 / 10 ^ 142 * W ≤ 1 / 10 ^ 141 * W := by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) W0
    linarith only [t, tt]
  · have b : AF - (ℓ + 1 / 10 ^ 148 + 1 / 10 ^ 142 * W) ≤ fitted.val + residual.val := by
      linarith only [FGD, Gle, Dle]
    have d : (1 - u) * ((1 - u) * (fitted.val + residual.val)) ≤ pm.val := by
      have h := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right tor0) (show (0 : ℝ) ≤ 1 - u by
        linarith only [us])) pl
      exact (mul_le_mul_of_nonneg_left il (by linarith only [us])).trans h
    have k : 1 - 3 * u ≤ (1 - u) * (1 - u) := by
      have e : (1 - u) * (1 - u) = 1 - 2 * u + u * u := by ring
      have := mul_nonneg u0 u0
      linarith only [e, this, u0]
    refine (mul_le_mul_of_nonneg_left b (by linarith only [us])).trans (le_trans ?_ d)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right k (add_nonneg fit0 res0)

end defect.projected
