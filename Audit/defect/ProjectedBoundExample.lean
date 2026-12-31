import Audit.defect.ProjectedBoundMain

/-!
# `projected_bound`: the two warnings of `LIMITS.md`, and an example

`Warning28` is `LIMITS.md` row 28: no line gives an upper limit for the products `tau * fac` (the run has `400.0002`).
`MeshM` is row 34: no line tests that the last break before 1 in the state's mesh in `t` is `>= 1/2`.
Under both the loss `a0` is at most `1e-22` (`projected_bound.contract_run`). The size of the weights under (M)
(`page_weights`) and the loss of the squared sums (`page_loss`) are computed on the page by hand.

The example at the end satisfies every hypothesis of `projected_bound.contract`: one cell, one label, all numbers 0.
-/

open NSOrbit NSOrbit.KitFloat Common
open NSOrbit.OutsideFactsV2 (SumTree)
open NSOrbit.OutsideFactsV3 (IsSumTreeResult)
open scoped ComplexConjugate

namespace defect.projected.Bound

/-- `LIMITS.md`, row 28: the largest product `tau * fac` is at most `1e80`. -/
def Warning28 (τ : ℝ) : Prop := τ ≤ 10 ^ 80

/-- `LIMITS.md`, row 34: the last break before 1 in the state's mesh in `t` is at least `1/2`. -/
def MeshM (tlast : ℝ) : Prop := 1 / 2 ≤ tlast

lemma loss_small {ℓ τ wbar : ℝ} (ℓ0 : 0 ≤ ℓ) (row28 : Warning28 τ) (w1 : 1 ≤ wbar) (w180 : wbar ≤ 10 ^ 180)
    (page_loss : ℓ ≤ 4 / 10 ^ 154 * Real.sqrt (wbar * max 1 τ)) :
    2 * ℓ + 1 / 10 ^ 140 * Real.sqrt (max 1 τ) ≤ 1 / 10 ^ 22 := by
  have m80 : max 1 τ ≤ 10 ^ 80 := max_le (one_le_pow₀ (by norm_num)) row28
  have m0 : (0 : ℝ) ≤ max 1 τ := le_trans zero_le_one (le_max_left _ _)
  have a : Real.sqrt (max 1 τ) ≤ 10 ^ 40 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, m80.trans (le_of_eq ?_)⟩
    rw [← pow_mul]
  have b : Real.sqrt (wbar * max 1 τ) ≤ 10 ^ 130 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul w180 m80 m0 (by positivity)).trans (le_of_eq ?_)⟩
    rw [← pow_add, ← pow_mul]
  have c : ℓ ≤ 4 / 10 ^ 154 * 10 ^ 130 := page_loss.trans (mul_le_mul_of_nonneg_left b (by positivity))
  have d : 1 / 10 ^ 140 * Real.sqrt (max 1 τ) ≤ 1 / 10 ^ 140 * 10 ^ 40 :=
    mul_le_mul_of_nonneg_left a (by positivity)
  have e : (2 : ℝ) * (4 / 10 ^ 154 * 10 ^ 130) + 1 / 10 ^ 140 * 10 ^ 40 ≤ 1 / 10 ^ 22 := by norm_num
  linarith only [c, d, e]

end defect.projected.Bound

namespace defect.projected

open Bound

theorem projected_bound.contract_run (M : ArithModel) {q : ℕ} (q2 : 2 ≤ q) (q10 : q ≤ 10) {ι Λ B Bo : Type}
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
    {X : Float64Val} (out : X ∈ projected_bound M q c p z) (fin : X.IsFin)
    (tlast wbar : ℝ) (row28 : Warning28 τ) (row34 : MeshM tlast)
    (page_weights : MeshM tlast → 1 ≤ wbar ∧ wbar ≤ 10 ^ 180)
    (page_loss : ℓ ≤ 4 / 10 ^ 154 * Real.sqrt (wbar * max 1 τ)) :
    0 ≤ X.val ∧ ∃ cj : B ⊕ Bo → ℝ, (∀ j, 0 ≤ cj j) ∧
      (∀ b, cj (Sum.inl b) = 4 * Real.pi * (c.f (c.cell b)).val * (c.mult b : ℝ) * ind c b *
        projNorm (Cb q c b) (Gb q c b) (fun s => μF b (emb q s)) ^ 2) ∧
      (∀ o, cj (Sum.inr o) = 4 * Real.pi * wo o * πo o ^ 2) ∧
      Real.sqrt (∑ j, (c.T (Sum.elim c.lab labo j)).val * cj j) ≤ X.val + 1 / 10 ^ 22 := by
  obtain ⟨X0, cj, c0, h1, h2, h3⟩ := projected_bound.contract M q2 q10 c p z card boxes labels cellf table
    tauNormal n2_norm ndef_norm μbar μF moments labo wo πo wo0 πo0 stored ℓ0 tau fitted_sum unfitted_sum
    other_sum out fin
  obtain ⟨w1, w180⟩ := page_weights row34
  exact ⟨X0, cj, c0, h1, h2, h3.trans (add_le_add le_rfl (loss_small ℓ0 row28 w1 w180 page_loss))⟩

end defect.projected

namespace defect.projected.Bound

/-! ### The example -/

lemma zero_fin (M : ArithModel) : (lit M 0).IsFin ∧ (lit M 0).val = 0 := by
  have om : |(0 : ℝ)| ≤ omegaMax := by
    rw [abs_zero]; exact le_trans zero_le_two two_le_omegaMax
  obtain ⟨f, v⟩ := lit_val M om
  exact ⟨f, v.trans (rn_of_unbounded M ⟨0, 0, by norm_num, by norm_num, by simp⟩)⟩

lemma add_zz (M : ArithModel) {a b : Float64Val} (a0 : a.IsFin ∧ a.val = 0) (b0 : b.IsFin ∧ b.val = 0) :
    (M.add_rn a b).IsFin ∧ (M.add_rn a b).val = 0 := by
  rw [add_rn_finite M a0.1 b0.1, a0.2, b0.2, add_zero]
  exact zero_fin M

lemma mul_z (M : ArithModel) {a b : Float64Val} (a0 : a.IsFin ∧ a.val = 0) (bf : b.IsFin) :
    (M.mul_rn a b).IsFin ∧ (M.mul_rn a b).val = 0 := by
  rw [mul_rn_finite M a0.1 bf, a0.2, zero_mul]
  exact zero_fin M

lemma seq_zz (M : ArithModel) : (seqsum M (List.ofFn fun _ : Fin 8 => float64Zero)).IsFin ∧
    (seqsum M (List.ofFn fun _ : Fin 8 => float64Zero)).val = 0 := by
  have h : ∀ (l : List Float64Val) (a : Float64Val), (∀ x ∈ l, x.IsFin ∧ x.val = 0) → a.IsFin ∧ a.val = 0 →
      (l.foldl M.add_rn a).IsFin ∧ (l.foldl M.add_rn a).val = 0 := by
    intro l
    induction l with
    | nil => intro a _ ha; exact ha
    | cons x l ih =>
      intro a hl ha
      exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (add_zz M ha (hl x List.mem_cons_self))
  refine h _ _ (fun x hx => ?_) ⟨isFin_float64Zero, val_float64Zero⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  exact ⟨isFin_float64Zero, val_float64Zero⟩

lemma tree_zz (M : ArithModel) : ∀ T : SumTree, (∀ v ∈ T.leafVals, v.IsFin ∧ v.val = 0) →
    (T.evalRN M).IsFin ∧ (T.evalRN M).val = 0 := by
  intro T
  induction T with
  | leaf v => intro h; exact h v (by simp [SumTree.leafVals])
  | add a b iha ihb =>
    intro h
    exact add_zz M (iha fun v hv => h v (by simp [SumTree.leafVals, hv]))
      (ihb fun v hv => h v (by simp [SumTree.leafVals, hv]))

def exCells : Cells Unit Unit Unit :=
  ⟨fun _ => (), fun _ => (), fun _ => 0, fun _ => 1, fun _ => True, fun _ => float64Zero, fun _ => float64Two,
    fun _ => float64Zero, fun _ => float64Two, fun _ => float64One, fun _ => float64Zero⟩

def exParts : Parts 2 Unit :=
  ⟨fun _ _ _ => (float64Zero, float64Zero), fun _ _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero,
    fun _ => float64Zero, fun _ => float64Zero⟩

def exProposals : Proposals Unit Unit 2 :=
  ⟨fun _ _ _ _ => float64Zero, fun _ => float64Zero, fun _ => float64Zero, fun _ _ => (float64Zero, float64Zero)⟩

/-- There is a result, and it is finite. -/
lemma ex_out (M : ArithModel) : ∃ X ∈ projected_bound M 2 exCells exParts exProposals, X.IsFin := by
  have zf : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨isFin_float64Zero, val_float64Zero⟩
  have mh : ∀ e : Ent 2, CFin (mhat M exParts () e) ∧ cv (mhat M exParts () e) = 0 := by
    intro e
    have s := seq_zz M
    exact ⟨⟨s.1, s.1⟩, Complex.ext s.2 s.2⟩
  have emz : (emFull M exParts () float64Zero).IsFin ∧ (emFull M exParts () float64Zero).val = 0 := by
    have om : |(1 : ℝ) / 10 ^ 12| ≤ omegaMax := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by norm_num) (le_trans (by norm_num : (1 : ℝ) ≤ 2) two_le_omegaMax)
    have lf := (lit_val M om).1
    have m : (M.mul_rn (lit M (1 / 10 ^ 12)) float64Zero).IsFin ∧
        (M.mul_rn (lit M (1 / 10 ^ 12)) float64Zero).val = 0 := by
      rw [mul_rn_finite M lf zf.1, zf.2, mul_zero]
      exact zero_fin M
    exact add_zz M (seq_zz M) m
  -- the weight
  have wf : (weightB M exCells ()).IsFin := by
    obtain ⟨-, wk⟩ := (defect.projected_stage._cells.contract M (f := float64One) isFin_float64One
      (by rw [val_float64One]; norm_num)).2
    have wkf := (wk (by
      rw [val_float64One]
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ 0)) (le_of_eq (zpow_zero _)))
      (by rw [val_float64One])).1
    have a := mul_z M zf wkf
    have nl := Rel.natLit M (n := 1) (by norm_num)
    have b := mul_z M a nl.1
    unfold weightB
    exact (mul_z M b (by split_ifs <;> first | exact isFin_float64One | exact isFin_float64Zero)).1
  set x : Fin (Fintype.card Unit) → Float64Val := fun i =>
    M.mul_rn ((fun _ : Unit => float64Zero) ((Fintype.equivFin Unit).symm i))
      (weightB M exCells ((Fintype.equivFin Unit).symm i)) with hx
  obtain ⟨tot, htot⟩ := exists_sum M (Fintype.card_pos (α := Unit)) x
  have totz : tot.IsFin ∧ tot.val = 0 := by
    have h' := htot
    obtain ⟨T, hp, rfl⟩ := h'
    refine tree_zz M T fun v hv => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv)
    exact mul_z M zf wf
  have rootz : ∀ s : Float64Val, s.IsFin ∧ s.val = 0 → (root M s).IsFin ∧ (root M s).val = 0 := by
    intro s hs
    have m : (M.mul_rn (fourPi M) s).IsFin ∧ (M.mul_rn (fourPi M) s).val = 0 := by
      rw [mul_rn_finite M (fourPi_facts M).1 hs.1, hs.2, mul_zero]
      exact zero_fin M
    unfold root
    rw [sqrt_rn_finite M m.1 (le_of_eq m.2.symm), m.2, Real.sqrt_zero]
    exact zero_fin M
  have st := rootz _ (seq_zz M)
  have ft := rootz _ totz
  set a := M.add_rn (M.add_rn (root M tot) (root M (seqsum M (List.ofFn exParts.fit))))
    (root M (seqsum M (List.ofFn exParts.torus))) with ha
  set b := M.add_rn (root M (seqsum M (List.ofFn exParts.unfit)))
    (root M (seqsum M (List.ofFn exParts.torus))) with hb
  set d := M.add_rn (root M (seqsum M (List.ofFn exParts.other)))
    (root M (seqsum M (List.ofFn exParts.torus))) with hd
  have az : a.IsFin ∧ a.val = 0 := add_zz M (add_zz M ft st) st
  have bz : b.IsFin ∧ b.val = 0 := add_zz M st st
  have dz : d.IsFin ∧ d.val = 0 := add_zz M st st
  have pz : (pyMin a b).IsFin ∧ (pyMin a b).val = 0 := by
    rcases pyMin_mem a b with h | h <;> rw [h]
    exacts [az, bz]
  have upf := (up_facts M).1
  refine ⟨M.mul_rn float64Zero (M.add_rn float64One (lit M (1 / 10 ^ 9))), ?_, (mul_z M zf upf).1⟩
  unfold projected_bound
  simp only [Prog.mem_bind, Prog.mem_pure]
  refine ⟨fun _ _ => float64Zero, ?_, fun _ => float64Zero, ?_,
    fun _ => (fun _ _ => float64Zero, float64Zero, float64Zero), ?_, fun _ _ _ => .nan, ?_,
    fun _ => float64Zero, ?_, tot, htot, float64Zero, ?_, rfl⟩
  · intro b e
    intro _
    refine ⟨(mh e).1, le_of_eq zf.2.symm, ?_⟩
    change |float64Zero.val - ‖cv (mhat M exParts () e)‖| ≤ _
    rw [zf.2, (mh e).2, norm_zero, sub_zero, abs_zero, mul_zero, zero_add]
    positivity
  · intro b _
    exact ⟨le_of_eq zf.2.symm, fun _ => ⟨zf.1, le_rfl⟩⟩
  · intro K nsk
    refine absurd (fun b _ => ?_) nsk
    exact emz
  · intro K a0 a
    intro h
    exact h.elim
  · intro b
    refine ⟨fun _ => rfl, fun h => absurd (Or.inl fun b _ => emz) h⟩
  · intro _
    refine ⟨⟨pz.1, dz.1⟩, le_of_eq zf.2.symm, ?_⟩
    rw [zf.2, pz.2, dz.2]
    norm_num

/-- All hypotheses of `projected_bound.contract` together. -/
example (M : ArithModel) : ∃ X : Float64Val, X.IsFin ∧ 0 ≤ X.val := by
  obtain ⟨X, out, fin⟩ := ex_out M
  have zf : float64Zero.IsFin ∧ float64Zero.val = 0 := ⟨isFin_float64Zero, val_float64Zero⟩
  have zero : ∀ b : Unit, projNorm (Cb 2 exCells b) (Gb 2 exCells b) (fun _ => (0 : ℂ)) = 0 := by
    intro b
    have l : GramLow (Gb 2 exCells b) := by
      unfold Gb
      change GramLow (Gk 2 float64Zero.val float64Two.val)
      rw [val_float64Zero, val_float64Two]
      exact gram_low (by norm_num) le_rfl (by norm_num)
    refine le_antisymm ((projNorm_le_low _ l _).trans (le_of_eq ?_)) (projNorm_nonneg _ _ _)
    simp [n2]
  have r := projected_bound.contract M (q := 2) (ι := Unit) (Λ := Unit) (B := Unit) (Bo := Empty) le_rfl
    (by norm_num) exCells exParts exProposals (by simp)
    (fun _ => by
      refine ⟨⟨isFin_float64Zero, isFin_float64Two, isFin_float64Zero, isFin_float64Two⟩, ?_⟩
      change 0 ≤ float64Zero.val ∧ 5 / 4 ≤ M.rn (float64Two.val - float64Zero.val) ∧ float64Two.val ≤ 60000 ∧
        5 / 4 ≤ M.rn (float64Two.val - float64Zero.val) ∧ float64Two.val - float64Zero.val ≤ 200000
      have two : M.rn (float64Two.val - float64Zero.val) = 2 := by
        rw [val_float64Zero, sub_zero, rn_of_unbounded M (isFloat64Unbounded_val isFin_float64Two), val_float64Two]
      rw [two, val_float64Zero, val_float64Two]
      norm_num)
    (fun _ => ⟨by change 0 ≤ 10 ^ 6; norm_num, Or.inl rfl⟩)
    (fun _ => by
      refine ⟨isFin_float64One, ?_⟩
      change (2 : ℝ) ^ (-1022 : ℤ) ≤ float64One.val ∧ float64One.val ≤ 1
      rw [val_float64One]
      exact ⟨le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num : (-1022 : ℤ) ≤ 0)) (le_of_eq (zpow_zero _)),
        le_rfl⟩)
    (fun _ => ⟨zf.1, le_of_eq zf.2.symm⟩)
    (fun _ => Or.inl (by change float64Zero.val * float64One.val = 0; rw [zf.2, zero_mul]))
    (fun _ _ => le_of_eq zf.2.symm) (fun _ => nonNegOrInf_of_fin zf.1 (le_of_eq zf.2.symm))
    (fun _ _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ _ => by
      refine ⟨le_of_eq zf.2.symm, ⟨zf.1, zf.1⟩, ?_⟩
      have c : cv (float64Zero, float64Zero) = 0 := Complex.ext zf.2 zf.2
      change ‖(0 : ℂ) - cv (float64Zero, float64Zero)‖ + 1 / 10 ^ 13 * ‖cv (float64Zero, float64Zero)‖
        ≤ (1 - 1 / 10 ^ 10) * float64Zero.val + 1 / 10 ^ 198
      rw [c, zf.2, sub_zero, norm_zero]
      norm_num)
    Empty.elim Empty.elim Empty.elim (fun o => o.elim) (fun o => o.elim)
    (fun _ => ⟨fun _ => le_of_eq zf.2.symm, fun _ => le_of_eq zf.2.symm, fun _ => le_of_eq zf.2.symm,
      fun _ => le_of_eq zf.2.symm⟩)
    (ℓ := 0) (τ := 1) le_rfl
    (fun _ => by change float64Zero.val * float64One.val ≤ 1; rw [zf.2, zero_mul]; norm_num)
    (fun _ => by
      simp only [Finset.sum_const_zero, sub_zero, zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Real.sqrt_zero, add_zero]
      exact Real.sqrt_nonneg _)
    (fun _ => by
      simp only [zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Finset.sum_const_zero, Real.sqrt_zero, add_zero]
      exact Real.sqrt_nonneg _)
    (fun _ => by
      rw [Fintype.sum_empty, mul_zero, Real.sqrt_zero, add_zero]
      exact Real.sqrt_nonneg _)
    out fin
  exact ⟨X, fin, r.1⟩

#print axioms projected_bound.contract
#print axioms projected_bound.contract_run
#print axioms pairKept.contract

end defect.projected.Bound
