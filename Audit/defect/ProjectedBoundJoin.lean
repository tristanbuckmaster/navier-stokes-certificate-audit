import Audit.defect.ProjectedBoundExample
import Audit.Common.ProjectedLoss
import Audit.Common.ProjectedWeights

/-!
# `projected_bound`: the loss of small products and the Gram bound, joined to the contract

Page `projected.md`, `projected_bound`, *Loss*. `contract_run` asks for the three sums with a loss `ℓ`, for a bound
`wbar` of the weights of the nodes and for the size of `ℓ`. Here `ℓ` and `wbar` are no longer hypotheses: each of the
three sums is given term by term (`Short`), and `ProjectedLoss.values_short`, `square_sum` give the loss.
`node_weight` gives the bound `1e180` of a weight under (M). The bound of the exact Gram matrices is no hypothesis:
`gram_bound` proves the statement `GramBound` from `gram_low` (`ProjectedGramLow.lean`), and `projected_bound.contract`
uses `gram_low` for each box.
-/

open NSOrbit NSOrbit.KitFloat Common Real
open defect.projected.Bound

namespace defect.projected

/-- The exact Gram matrices of a box are at least `1/441` (page, *Loss*, 3, "This norm"). -/
def GramBound : Prop := ∀ (q : ℕ) (r0 r1 : ℝ), 2 ≤ q → q ≤ 10 → 0 ≤ r0 → 6 / 5 ≤ r1 - r0 → GramLow (Gk q r0 r1)

/-- `GramBound` holds. -/
theorem gram_bound : GramBound := fun _ _ _ _ q10 r00 w => gram_low q10 r00 w

/-- One of the three sums of `projected_defect` against the exact number `exact` of the theorem, term by term (page,
*Loss*, 1 and 2). A term is a value `x` under the square, a weight `W` of a node and a factor `F`. The value without
lost products is `v`; `C` is a lower bound of the computed term. The value itself is short by at most `3e-309`
(`fit_residual`, `centre_harmonics`). Each of the two products of a node may lose `η/2`, times factors below `1.01`; the
products with the weight of a label and with `UP` are fewer than `10^11` and lose `η/2` each, outside of the sum.
`W ≤ 1e180` is `node_weight`. `projected_defect.short` (`ProjectedDefectSums.lean`) proves this for the stored sums. -/
def Short (exact stored τ : ℝ) : Prop :=
  ∃ (n : ℕ) (x v W F C : Fin n → ℝ), (n : ℝ) ≤ 3.1e14 ∧
    (∀ i, 0 ≤ x i ∧ 0 ≤ W i ∧ W i ≤ 1e180 ∧ 0 ≤ F i ∧ F i ≤ 2.01 * τ ∧ 0 ≤ C i) ∧
    (∀ i, x i ≤ v i + 3 * (1e-103) ^ 3) ∧
    (∀ i, v i ^ 2 * (W i * F i) ≤ C i + 101 / 100 * (ProjectedLoss.h * (F i * W i + F i + 1))) ∧
    exact ≤ ∑ i, x i ^ 2 * (W i * F i) ∧ ∑ i, C i ≤ stored + 10 ^ 11 * ProjectedLoss.h

/-- The loss of one of the three sums. -/
noncomputable def loss (τ : ℝ) : ℝ := 4 / 10 ^ 154 * √(1e180 * max 1 τ)

lemma add_le_sqrt_add (a b : ℝ) (b0 : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rcases le_total 0 a with a0 | a0
  · exact ProjectedLoss.sqrt_add_le' a0 b0
  · rw [sqrt_eq_zero_of_nonpos a0, zero_add]
    exact sqrt_le_sqrt (by linarith)

lemma short_le {exact stored τ : ℝ} (τ0 : 0 ≤ τ) (h : Short exact stored τ) :
    √(4 * π * exact) ≤ √(4 * π * stored) + loss τ := by
  obtain ⟨n, x, v, W, F, C, hn, sign, val, short, ex, st⟩ := h
  have N : (Fintype.card (Fin n) : ℝ) ≤ 3.1e14 := by rwa [Fintype.card_fin]
  have w1 : (1 : ℝ) ≤ 1e180 := by norm_num
  have a := ProjectedLoss.values_short (τ := τ) N x v W F w1 (fun i => (sign i).2.1) (fun i => (sign i).2.2.1)
    (fun i => (sign i).2.2.2.1) (fun i => (sign i).2.2.2.2.1) (fun i => (sign i).1) val
  -- the loss of the nodes, with both sides divided by `1.01`
  have b := ProjectedLoss.square_sum N (fun i => 100 / 101 * (v i ^ 2 * (W i * F i))) (fun i => 100 / 101 * C i) W F w1 τ0
    (fun i => mul_nonneg (by norm_num) (sign i).2.2.2.2.2)
    (fun i => (sign i).2.1) (fun i => (sign i).2.2.1) (fun i => (sign i).2.2.2.1) (fun i => (sign i).2.2.2.2.1)
    (fun i => by linarith [short i])
  have p : 0 ≤ 4 * π := by positivity
  have h0 := ProjectedLoss.h_pos
  have scale : ∀ y : ℝ, √(4 * π * y) = √(101 / 100) * √(4 * π * (100 / 101 * y)) := by
    intro y
    rw [← sqrt_mul (by norm_num)]
    congr 1; ring
  rw [← Finset.mul_sum, ← Finset.mul_sum] at b
  have b' := mul_le_mul_of_nonneg_left b (sqrt_nonneg (101 / 100))
  rw [mul_add, ← scale, ← scale] at b'
  have r : √(101 / 100 : ℝ) ≤ 101 / 100 := by
    rw [sqrt_le_left (by norm_num)]; norm_num
  have s : 0 ≤ √(1e180 * max 1 τ) := sqrt_nonneg _
  have s1 : 1 ≤ √(1e180 * max 1 τ) :=
    one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le w1 (le_max_left _ _))
  have b2 : √(101 / 100 : ℝ) * (3e-154 * √(1e180 * max 1 τ)) ≤ 303 / 100 * 1e-154 * √(1e180 * max 1 τ) := by
    have := mul_le_mul_of_nonneg_right r (show (0 : ℝ) ≤ 3e-154 * √(1e180 * max 1 τ) by positivity)
    linarith
  have e1 : √(4 * π * exact) ≤ √(4 * π * ∑ i, x i ^ 2 * (W i * F i)) := sqrt_le_sqrt (mul_le_mul_of_nonneg_left ex p)
  -- the loss outside of the sum
  have e2 : √(4 * π * ∑ i, C i) ≤ √(4 * π * stored) + 1e-155 := by
    have t : √(4 * π * (10 ^ 11 * ProjectedLoss.h)) ≤ 1e-155 := by
      rw [sqrt_le_left (by norm_num)]
      have k := mul_le_mul_of_nonneg_left ProjectedLoss.h_le (show (0 : ℝ) ≤ 4 * π * 10 ^ 11 by positivity)
      have k2 := mul_le_mul_of_nonneg_right pi_lt_d2.le
        (show (0 : ℝ) ≤ 4 * 10 ^ 11 * (2.48 * (1e-162) ^ 2) by positivity)
      have k3 : (3.15 : ℝ) * (4 * 10 ^ 11 * (2.48 * (1e-162) ^ 2)) ≤ (1e-155) ^ 2 := by norm_num
      linarith
    refine le_trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left st p)) ?_
    rw [mul_add]
    refine (add_le_sqrt_add _ _ (by positivity)).trans (add_le_add le_rfl t)
  have c : 303 / 100 * 1e-154 * √(1e180 * max 1 τ) + (1e-150) ^ 2 * √(1e180 * max 1 τ) + 1e-155 ≤ loss τ := by
    unfold loss
    have k : (1e-155 : ℝ) ≤ 1e-155 * √(1e180 * max 1 τ) := le_mul_of_one_le_right (by norm_num) s1
    have k2 : (303 / 100 * 1e-154 + (1e-150) ^ 2 + 1e-155 : ℝ) * √(1e180 * max 1 τ) ≤
        4 / 10 ^ 154 * √(1e180 * max 1 τ) := mul_le_mul_of_nonneg_right (by norm_num) s
    linarith
  linarith only [e1, a, b', b2, e2, c]

/-- **The bound of a weight under (M)** (page, *Loss*, 5): the radial part of the last ring, which is the largest, the
angular part of a cell in `x` with `b < 1`, and the weight `w` of the node below their product. The other rings and
`b = 1` have smaller factors. -/
theorem node_weight {L0 t p om e x p' e' w om' q : ℝ} (L00 : 0 ≤ L0) (L2 : L0 ≤ 100) (t0 : 0 ≤ t)
    (t1 : t ≤ 1 - 1e-5 / 273 ^ 2) (om0 : 0 < om) (near : |p - om| ≤ e) (err : e ≤ 3e29 * om)
    (om0' : 0 < om') (near' : |p' - om'| ≤ e') (err' : e' ≤ q * om') (qs : 1 + 2 * q ≤ 4e104)
    (angular : x = (p' + e') / om')
    (le : w ≤ (orbit.tables.radialVol L0 t * ((p + e) / om)) * x * (1 + 1e-10)) : w ≤ 1e180 := by
  have r := ProjWeight.radial_weight_last L00 L2 t0 t1 om0 near err
  have e0 : 0 ≤ e' := (abs_nonneg _).trans near'
  have x0 : 0 ≤ x := by
    rw [angular]
    have := (abs_le.1 near').1
    exact div_nonneg (by linarith) om0'.le
  have xb : x ≤ 4e104 := by
    rw [angular]
    exact (ProjWeight.plus_error om0' near' err').trans qs
  exact ProjectedLoss.node_weight_M x0 r xb le

/-- A rounded side of at least `5/4` (the test of line 423) gives an exact side of at least `6/5`. -/
lemma side_low (M : ArithModel) {x : ℝ} (h : 5 / 4 ≤ M.rn x) : 6 / 5 ≤ x := by
  by_contra c
  rw [not_le] at c
  have m := NSOrbit.KitFloat.rn_mono M c.le
  have r := NSOrbit.KitFloat.rn_rel_err M (x := (6 / 5 : ℝ)) (Or.inr (by
    rw [abs_of_nonneg (by norm_num)]
    exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ 0)) (by norm_num)))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5)] at r
  have a := (abs_le.1 r).2
  have us : u ≤ 1 / 1000 := le_trans u_le (by norm_num)
  linarith

/-- `projected_bound` with the three sums given term by term: under (M) (in `Short`, through
`W ≤ 1e180`) and row 28 the loss is at most `1e-22`. -/
theorem projected_bound.contract_joined (M : ArithModel) {q : ℕ} (q2 : 2 ≤ q) (q10 : q ≤ 10)
    {ι Λ B Bo : Type} [Fintype B] [Fintype Bo] (c : Cells ι Λ B) (p : Parts q B) (z : Proposals ι B q)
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
    {τ : ℝ} (τ0 : 0 ≤ τ) (row28 : Warning28 τ) (tau : ∀ b, (c.T (c.lab b)).val * (c.f (c.cell b)).val ≤ τ)
    (fitted_terms : (∀ k, (p.fit k).IsFin) →
      Short (∑ b, cbv c b * projNorm (Cb q c b) (Gb q c b)
          (fun s => μF b (emb q s) - ∑ k, μbar k b (emb q s)) ^ 2) (∑ k, (p.fit k).val) τ)
    (unfitted_terms : (∀ k, (p.unfit k).IsFin) →
      Short (∑ b, cbv c b * projNorm (Cb q c b) (Gb q c b) (fun s => μF b (emb q s)) ^ 2)
        (∑ k, (p.unfit k).val) τ)
    (other_terms : (∀ k, (p.other k).IsFin) →
      Short (∑ o, (c.T (labo o)).val * wo o * πo o ^ 2) (∑ k, (p.other k).val) τ)
    {X : Float64Val} (out : X ∈ projected_bound M q c p z) (fin : X.IsFin) :
    0 ≤ X.val ∧ ∃ cj : B ⊕ Bo → ℝ, (∀ j, 0 ≤ cj j) ∧
      (∀ b, cj (Sum.inl b) = 4 * Real.pi * (c.f (c.cell b)).val * (c.mult b : ℝ) * ind c b *
        projNorm (Cb q c b) (Gb q c b) (fun s => μF b (emb q s)) ^ 2) ∧
      (∀ o, cj (Sum.inr o) = 4 * Real.pi * wo o * πo o ^ 2) ∧
      Real.sqrt (∑ j, (c.T (Sum.elim c.lab labo j)).val * cj j) ≤ X.val + 1 / 10 ^ 22 := by
  have l0 : 0 ≤ loss τ := by unfold loss; positivity
  exact projected_bound.contract_run M q2 q10 c p z card boxes labels cellf table tauNormal n2_norm ndef_norm μbar μF
    moments labo wo πo wo0 πo0 stored l0 tau
    (fun h => short_le τ0 (fitted_terms h)) (fun h => short_le τ0 (unfitted_terms h))
    (fun h => short_le τ0 (other_terms h)) out fin (1 / 2) 1e180 row28 (le_refl (1 / 2 : ℝ))
    (fun _ => ⟨by norm_num, by norm_num⟩) le_rfl

/-- The hypothesis `Short` can hold: no terms. -/
example : Short 0 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, by norm_num, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, by simp, by
      have := ProjectedLoss.h_pos
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity⟩

end defect.projected

#print axioms defect.projected.projected_bound.contract_joined
#print axioms defect.projected.node_weight
#print axioms defect.projected.gram_bound
