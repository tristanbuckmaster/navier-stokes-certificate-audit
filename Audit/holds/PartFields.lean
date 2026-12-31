import Audit.holds.EnclosuresErrorsRun
import Audit.holds.merge

/-!
# The properties of one part with several cells

`merge_parts` needs of one part, for all cells together: the bound of the norm of a combination (`Fields.Np_le`),
the lower bound of the held tail (`Fields.tl_ge`) and the three lines on the held Gram matrix (`PartGram`). A part
is a chain of cells in one `HoldErrors`: a cell either goes to `_quadrature`, which adds to `gram` and `tail`, or
lies inside R_3 and adds to `tail` only. Both accumulators start at 0.
-/

open NSOrbit NSOrbit.KitFloat Common Assume

namespace holds.enclosures

namespace HoldErrors._quadrature

open HoldErrors.cell_errors (Piece stored_tail)

/-- One cell that goes to `_quadrature`: the inputs of one call, with what `run.Contract` assumes of them. -/
structure QuadCell (M : ArithModel) (H nq : ℕ) where
  n : ℕ
  nm : ℕ
  K : ℕ
  mc : Fin nq → ℕ
  P : Fin n → Piece
  s : Fin K → Float64Val
  wts : Fin K → Float64Val
  Dh : Samples n nm H K mc
  rem : Fin n → Fin nm → Fin nq → Float64Val
  mu : Fin nm → Float64Val
  err2 : Float64Val
  bl : List (List (Fin n))
  x : Fin K → ℝ
  w : Fin K → ℝ
  m : Fin nm → ℕ
  D : Fin n → Fin nm → (κ : Fin nq) → ℝ → ℝ → EuclideanSpace ℂ (Fin (mc κ) × Fin H)
  cf : Fin n → Fin nm → (κ : Fin nq) → Fin 19 → Fin 19 → EuclideanSpace ℂ (Fin (mc κ) × Fin H)
  eps : Fin n → Fin nm → Fin nq → ℝ
  sig : Fin n → Fin nm → Fin nq → ℝ
  lin : Fin n → Float64Val × Float64Val × Float64Val
  assumed : Assumed P x w s wts m mu Dh rem D cf eps sig
  perm : bl.flatten.Perm (List.finRange n)
  lin_mem : lin ∈ HoldErrors.weights_of_pieces M (fun p => (P p).row)

/-- One cell inside R_3: `stored_sq` and `mode_weights`, and `I y`, the part of the cell in the squared norm of the
combination `y`. Suppliers: `stored` is 0 or at least `10^-121` (`stored_sq.floor_contract`); `mu >= 1`
(`__init__.contract`); `bound` is the page of `cell_errors`, "Inside R_3", with Cauchy's inequality over the
holds. -/
structure InnerCell (H nq : ℕ) where
  nm : ℕ
  stored : Fin nq → Fin nm → Float64Val
  mu : Fin nm → Float64Val
  I : (Fin H → ℝ) → ℝ
  nm_le : nm ≤ 180
  stored_nn : ∀ κ a, NonNegOrInf (stored κ a)
  mu_nn : ∀ a, NonNegOrInf (mu a)
  least : ∀ κ a, (stored κ a).IsFin → (stored κ a).val = 0 ∨ 1 / 10 ^ 121 ≤ (stored κ a).val
  one : ∀ a, (mu a).IsFin → 1 ≤ (mu a).val
  I_nn : ∀ y, 0 ≤ I y
  bound : (∀ κ a, (stored κ a).IsFin ∧ (mu a).IsFin) →
    ∀ y, I y ≤ (∑ h, y h ^ 2) * ∑ κ, ∑ a, (stored κ a).val * (mu a).val

variable {M : ArithModel} {H nq : ℕ}

private lemma nn_val {x : Float64Val} (h : NonNegOrInf x) : 0 ≤ x.val := by
  cases x with
  | finite v hv => exact h.2 trivial
  | _ => simp [Float64Val.val]

abbrev PartCell (M : ArithModel) (H nq : ℕ) := QuadCell M H nq ⊕ InnerCell H nq

/-- The accumulators of `HoldErrors`: `gram` and `tail`. -/
abbrev Acc (H nq : ℕ) := (Fin H → Fin H → Float64Val) × (Fin nq → Float64Val)

namespace QuadCell

variable (q : QuadCell M H nq)

noncomputable def J : Fin q.n → Fin (q.K * q.K) → Float64Val := weightAt M q.lin q.P q.s q.wts

/-- The part of the cell in the squared norm of the combination `y` (with the factor `4 pi` and `mult`). -/
noncomputable def I (y : Fin H → ℝ) : ℝ :=
  4 * Real.pi * ∑ p, ∑ a, ∑ κ, (q.m a : ℝ) *
    ∫ s' in (-1 : ℝ)..1, ∫ t in (-1 : ℝ)..1,
      quadratic (coef (q.lin p) (q.P p)) s' * ‖comb y (q.D p a κ s' t)‖ ^ 2

/-- The blocks of the cell: their number of columns, the held entries, the exact products. -/
noncomputable def blocks :
    List ((N : ℕ) × (Fin H → Fin N → Float64Val) × (Fin H → Fin N → ℝ)) :=
  q.bl.map fun b => ⟨(block M q.Dh q.J q.mu b).1, (block M q.Dh q.J q.mu b).2, fun i col =>
    let c := (Fintype.equivFin (Fin b.length × Rest q.nm q.K q.mc)).symm col
    exactY M q.Dh q.J q.mu (b.get c.1) i c.2⟩

/-- One call of `_quadrature` of the family `X`, without range events. -/
def Step (a a' : Acc H nq) : Prop :=
  ∃ out ∈ runAt M true q.P q.s q.wts q.Dh q.rem q.mu q.err2 a.2 a.1 q.bl q.lin,
    NoEvents M q.P q.s q.wts q.mu q.rem q.lin out.W ∧ out.gram = a'.1 ∧ out.tail = a'.2

end QuadCell

/-- One cell of the part. -/
def PartCell.Step : PartCell M H nq → Acc H nq → Acc H nq → Prop
  | .inl q, a, a' => q.Step a a'
  | .inr c, a, a' => a'.1 = a.1 ∧ ∀ κ, a'.2 κ ∈ stored_tail M (a.2 κ) (c.stored κ) c.mu

noncomputable def PartCell.I : PartCell M H nq → (Fin H → ℝ) → ℝ
  | .inl q => q.I
  | .inr c => c.I

noncomputable def PartCell.blocks : PartCell M H nq →
    List ((N : ℕ) × (Fin H → Fin N → Float64Val) × (Fin H → Fin N → ℝ))
  | .inl q => q.blocks
  | .inr _ => []

/-- The exact Gram matrix of the cell; 0 for a cell inside R_3. -/
noncomputable def PartCell.G (c : PartCell M H nq) (i j : Fin H) : ℝ :=
  (c.blocks.map fun b => ∑ col, b.2.2 i col * b.2.2 j col).sum

/-- The exact tail sum of the cell for one field. -/
noncomputable def PartCell.T : PartCell M H nq → Fin nq → ℝ
  | .inl q => tailExact q.J q.rem q.mu
  | .inr c => fun κ => ∑ a, (c.stored κ a).val * (c.mu a).val

/-- A number of additions that bounds the loss of the tail terms of the cell. -/
def PartCell.cost : PartCell M H nq → ℕ
  | .inl q => q.n * q.nm + 5 + q.K * q.K
  | .inr c => c.nm + 5

lemma PartCell.cost_le (c : PartCell M H nq) : c.cost ≤ 18 * 10 ^ 11 + 1605 := by
  rcases c with q | c
  · have h1 := Nat.mul_le_mul q.assumed.n_le q.assumed.nm_le
    have h2 := Nat.mul_le_mul q.assumed.K_le q.assumed.K_le
    simp only [PartCell.cost]; omega
  · have := c.nm_le
    simp only [PartCell.cost]; omega

lemma PartCell.blocks_sum_sq (c : PartCell M H nq) (y : Fin H → ℝ) :
    ∑ i, ∑ j, y i * y j * c.G i j
      = (c.blocks.map fun b => ∑ col, (∑ i, y i * b.2.2 i col) ^ 2).sum :=
  quad_list (fun b : (N : ℕ) × (Fin H → Fin N → Float64Val) × (Fin H → Fin N → ℝ) => Fin b.1) y
    (fun b => b.2.2) c.blocks

lemma PartCell.form_nn (c : PartCell M H nq) (y : Fin H → ℝ) : 0 ≤ ∑ i, ∑ j, y i * y j * c.G i j := by
  rw [c.blocks_sum_sq]
  refine List.sum_nonneg fun t ht => ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The exact products of a quadrature cell give the matrix `gramExact` of `run.Contract`. -/
lemma QuadCell.G_eq (q : QuadCell M H nq) :
    PartCell.G (.inl q) = gramExact M q.Dh q.J q.mu q.bl := by
  funext i j
  unfold PartCell.G gramExact
  simp only [PartCell.blocks, QuadCell.blocks, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  exact (Fintype.equivFin (Fin b.length × Rest q.nm q.K q.mc)).symm.sum_comp
    (fun c => exactY M q.Dh q.J q.mu (b.get c.1) i c.2 * exactY M q.Dh q.J q.mu (b.get c.1) j c.2)

/-- What one step of a quadrature cell does to the accumulators. -/
lemma QuadCell.step_acc (q : QuadCell M H nq) {a a' : Acc H nq} (h : q.Step a a') :
    a'.1 ∈ gram M a.1 (q.blocks.map fun b => ⟨b.1, b.2.1⟩) ∧
    ∃ W : Fin q.n → Float64Val, (∀ p, W p ∈ torch.sum M (q.J p)) ∧
      ∀ κ, a'.2 κ ∈ tail M (a.2 κ) (fun p b => q.rem p b κ) W q.mu := by
  obtain ⟨out, hout, -, e1, e2⟩ := h
  unfold runAt at hout
  dsimp only at hout
  rw [Prog.mem_bind] at hout
  obtain ⟨res, -, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨bnd, -, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨gs, -, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨W, hW, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨tl, htl, hout⟩ := hout
  rw [Prog.mem_bind] at hout
  obtain ⟨g, hg, hout⟩ := hout
  rw [Prog.mem_pure] at hout
  subst hout
  rw [Prog.mem_each] at hW htl
  rw [if_pos rfl] at hg
  have e : (q.blocks.map fun b => (⟨b.1, b.2.1⟩ : (N : ℕ) × (Fin H → Fin N → Float64Val)))
      = q.bl.map (block M q.Dh q.J q.mu) := by
    unfold QuadCell.blocks
    rw [List.map_map]
    exact List.map_congr_left fun b _ => rfl
  rw [e, ← e1, ← e2]
  exact ⟨hg, W, hW, htl⟩

/-- The held entries of a block are the rounded exact products. -/
lemma QuadCell.held_err (q : QuadCell M H nq) :
    ∀ b ∈ q.blocks, ∀ i col, (b.2.1 i col).IsFin →
      |(b.2.1 i col).val - b.2.2 i col| ≤ u * |b.2.2 i col| + etaMin / 2 := by
  intro b hb i col f
  obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
  set c := (Fintype.equivFin (Fin b'.length × Rest q.nm q.K q.mc)).symm col with hc
  have hv : ((block M q.Dh q.J q.mu b').2 i col).val
      = M.rn (exactY M q.Dh q.J q.mu (b'.get c.1) i c.2) := mul_rn_val M f
  change |((block M q.Dh q.J q.mu b').2 i col).val - exactY M q.Dh q.J q.mu (b'.get c.1) i c.2|
    ≤ u * |exactY M q.Dh q.J q.mu (b'.get c.1) i c.2| + etaMin / 2
  rw [hv]
  exact abs_rn_sub_le M _

/-- One step of the chain, from the accumulators `a` to `a'`: `gram` gets the blocks of the cell; `tail` stays in
`[0, ∞]`; a finite new value costs the old one one rounding, has the exact tail of the cell and keeps "0 or at least
`2^-1000`"; and the bound of the cell for the norm of a combination. -/
structure StepFacts (c : PartCell M H nq) (a a' : Acc H nq) : Prop where
  gram : a'.1 ∈ gram M a.1 (c.blocks.map fun b => ⟨b.1, b.2.1⟩)
  nn : ∀ κ, NonNegOrInf (a'.2 κ)
  T_nn : ∀ κ, 0 ≤ c.T κ
  tail : ∀ κ, (a'.2 κ).IsFin → (a.2 κ).IsFin ∧
    (1 - u) * (a.2 κ).val + (1 - u) ^ c.cost * c.T κ ≤ (a'.2 κ).val ∧ (ZeroOrBig (a.2 κ) → ZeroOrBig (a'.2 κ))
  comb : (∀ κ, (a'.2 κ).IsFin) → ∀ y : Fin H → ℝ, 0 ≤ c.I y ∧
    Real.sqrt (c.I y) ≤ Real.sqrt (∑ i, ∑ j, y i * y j * c.G i j)
      + Real.sqrt (∑ h, y h ^ 2) * Real.sqrt (∑ κ, c.T κ)

lemma QuadCell.facts (q : QuadCell M H nq) {a a' : Acc H nq} (h : q.Step a a') (nn : ∀ κ, NonNegOrInf (a.2 κ)) :
    StepFacts (.inl q) a a' := by
  obtain ⟨hg, W, hW, htl⟩ := q.step_acc h
  obtain ⟨out, hout, quiet, -, e2⟩ := h
  obtain ⟨dom, weights, -, -, htail, hcomb, -, -⟩ := HoldErrors._quadrature.contract M true q.n q.nm nq H q.K q.mc
    q.P q.s q.wts q.Dh q.rem q.mu q.err2 a.2 a.1 q.bl q.x q.w q.m q.D q.cf q.eps q.sig q.assumed nn q.perm q.lin
    q.lin_mem out hout quiet
  have J0 : ∀ p v, 0 ≤ (q.J p v).val := fun p v => by
    have x1 : ∀ i, -1 ≤ q.x i ∧ q.x i ≤ 1 := fun i => by
      have h := abs_le.1 (q.assumed.gauss.node i)
      constructor <;> linarith [h.1, h.2]
    have w0 : ∀ i, 0 ≤ q.w i := fun i => le_trans (by norm_num) (q.assumed.gauss.low i)
    refine le_trans ?_ (weights p v).2.1
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg
      (dom p _ (x1 _).1 (x1 _).2).1 (w0 _)) (w0 _))
  have Jnn : ∀ p v, NonNegOrInf (q.J p v) := fun p v => nonNegOrInf_of_fin (weights p v).1 (J0 p v)
  have mu0 : ∀ b, 0 ≤ (q.mu b).val := fun b => le_trans (by positivity) (q.assumed.mu_spec b).2.1
  have T0 : ∀ κ, 0 ≤ tailExact q.J q.rem q.mu κ := fun κ =>
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun v _ => J0 p v)) (mu0 b)
  refine ⟨hg, fun κ => ?_, T0, fun κ hf => ?_, fun _ y => ?_⟩
  · have h1 := htl κ
    unfold _quadrature.tail at h1
    rw [Prog.mem_bind] at h1
    obtain ⟨sm, hsm, h1⟩ := h1
    rw [Prog.mem_pure] at h1
    rw [h1]
    have rn : ∀ p b, NonNegOrInf (q.rem p b κ) := fun p b =>
      nonNegOrInf_of_fin (q.assumed.rem_spec p b κ).1 (q.assumed.rem_spec p b κ).2.1
    have Wn : ∀ p, NonNegOrInf (W p) := fun p => (torch.sum_lower M (hW p) (Jnn p)).1
    have mn : ∀ b, NonNegOrInf (q.mu b) := fun b => nonNegOrInf_of_fin (q.assumed.mu_spec b).1 (mu0 b)
    have sn := (torch.sum_lower M hsm (fun k => by
      unfold tail_term
      exact nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (nonNegOrInf_mul_rn M (rn _ _) (rn _ _)) (Wn _)) (mn _))).1
    exact nonNegOrInf_add_rn M (nn κ) sn
  · rw [← e2] at hf ⊢
    exact htail κ hf
  · have I0 : 0 ≤ q.I y := by
      unfold QuadCell.I
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun b _ =>
        Finset.sum_nonneg fun κ _ => mul_nonneg (Nat.cast_nonneg _) ?_)
      refine intervalIntegral.integral_nonneg (by norm_num) fun s' hs => ?_
      refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
      exact mul_nonneg (dom p s' hs.1 hs.2).1 (sq_nonneg _)
    refine ⟨I0, ?_⟩
    rw [QuadCell.G_eq]
    exact hcomb y

lemma InnerCell.facts (c : InnerCell H nq) {a a' : Acc H nq} (h : PartCell.Step (M := M) (.inr c) a a')
    (nn : ∀ κ, NonNegOrInf (a.2 κ)) : StepFacts (M := M) (.inr c) a a' := by
  obtain ⟨hg, htl⟩ := h
  have hu0 := one_sub_u_nonneg
  -- one step of `tail`, with all the facts that `stored_tail.contract` gives
  have one : ∀ κ, NonNegOrInf (a'.2 κ) ∧ ((a'.2 κ).IsFin → (a.2 κ).IsFin ∧
      (∀ b, (c.stored κ b).IsFin ∧ (c.mu b).IsFin) ∧
      (1 - u) * (a.2 κ).val + (1 - u) ^ (c.nm + 5) * ∑ b, (c.stored κ b).val * (c.mu b).val ≤ (a'.2 κ).val ∧
      (ZeroOrBig (a.2 κ) → ZeroOrBig (a'.2 κ))) := by
    intro κ
    have hmem := htl κ
    have whole := HoldErrors.cell_errors.stored_tail.contract M c.nm (a.2 κ) (c.stored κ) c.mu (nn κ)
      (c.stored_nn κ) c.mu_nn (c.least κ) c.one (a'.2 κ) hmem
    unfold stored_tail at hmem
    rw [Prog.mem_bind] at hmem
    obtain ⟨sm, hsm, e⟩ := hmem
    rw [Prog.mem_pure] at e
    have tn : ∀ b, NonNegOrInf (M.mul_rn (c.stored κ b) (c.mu b)) := fun b =>
      nonNegOrInf_mul_rn M (c.stored_nn κ b) (c.mu_nn b)
    have low := torch.sum_lower M hsm tn
    refine ⟨by rw [e]; exact nonNegOrInf_add_rn M (nn κ) low.1, fun hf => ?_⟩
    obtain ⟨of', -, zb⟩ := whole hf
    have args := add_rn_isFin_args M (e ▸ hf)
    have fins : ∀ b, (c.stored κ b).IsFin ∧ (c.mu b).IsFin := fun b =>
      mul_rn_isFin_args M ((low.2 args.2).1 b)
    refine ⟨of', fins, ?_, zb⟩
    have s0 : 0 ≤ sm.val := low.1.2 args.2
    have o0 : 0 ≤ (a.2 κ).val := (nn κ).2 of'
    -- the same sum added to 0: the loss of `sm` alone
    have zf : (M.add_rn float64Zero sm).IsFin := by
      have sr : M.rn sm.val = sm.val := rn_of_unbounded M (isFloat64Unbounded_val args.2)
      refine (add_rn_isFin_iff M).2 ⟨isFin_float64Zero, args.2, ?_⟩
      rw [val_float64Zero, zero_add, sr]
      exact abs_val_le_omegaMax args.2
    have zmem : M.add_rn float64Zero sm ∈ stored_tail M float64Zero (c.stored κ) c.mu := by
      unfold stored_tail
      rw [Prog.mem_bind]
      exact ⟨sm, hsm, by rw [Prog.mem_pure]⟩
    have h0 := (HoldErrors.cell_errors.stored_tail.contract M c.nm float64Zero (c.stored κ) c.mu nonNegOrInf_zero
      (c.stored_nn κ) c.mu_nn (c.least κ) c.one _ zmem zf).2.1
    rw [add_rn_val M zf, val_float64Zero, zero_add, zero_add,
      rn_of_unbounded M (isFloat64Unbounded_val args.2)] at h0
    have s1 : (1 - u) * ((a.2 κ).val + sm.val) ≤ (a'.2 κ).val := by
      rw [e, add_rn_val M (e ▸ hf)]
      exact rn_add_ge M (isFloat64Unbounded_val args.1) (isFloat64Unbounded_val args.2) (add_nonneg o0 s0)
    refine le_trans ?_ s1
    rw [mul_add, show c.nm + 5 = (c.nm + 4) + 1 by omega, pow_succ', mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h0 hu0)
  have T1 : ∀ κ, 0 ≤ PartCell.T (M := M) (.inr c) κ := fun κ =>
    Finset.sum_nonneg fun b _ => mul_nonneg (nn_val (c.stored_nn κ b))
      (nn_val (c.mu_nn b))
  refine ⟨?_, fun κ => (one κ).1, T1, fun κ hf => ?_, fun hf y => ⟨c.I_nn y, ?_⟩⟩
  · show a'.1 ∈ HoldErrors._quadrature.gram M a.1 []
    unfold HoldErrors._quadrature.gram
    rw [List.foldlM_nil, Prog.mem_pure]
    exact hg
  · obtain ⟨of', -, low, zb⟩ := (one κ).2 hf
    exact ⟨of', low, zb⟩
  · have fins : ∀ κ b, (c.stored κ b).IsFin ∧ (c.mu b).IsFin := fun κ b => ((one κ).2 (hf κ)).2.1 b
    have z : ∑ i, ∑ j, y i * y j * PartCell.G (M := M) (.inr c) i j = 0 := by
      simp [PartCell.G, PartCell.blocks]
    rw [z, Real.sqrt_zero, zero_add, ← Real.sqrt_mul (Finset.sum_nonneg fun h _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt (c.bound fins y)

lemma PartCell.facts (c : PartCell M H nq) {a a' : Acc H nq} (h : c.Step a a') (nn : ∀ κ, NonNegOrInf (a.2 κ)) :
    StepFacts c a a' := by
  rcases c with q | c
  · exact q.facts h nn
  · exact c.facts h nn

/-- **The part.** `cell k`, `k < N`, are the cells in the order of the run, `st k` the accumulators before cell `k`.
At the end: the bound of the norm of a combination over all cells (`Fields.Np_le`, with `Np` the norm over the
cells), the tail (`Fields.T_nonneg`, `Fields.tl_ge`) and the three lines on `gram` (`PartGram`). -/
theorem part_fields (M : ArithModel) (H nq N n1 n2 : ℕ) (cell : ℕ → PartCell M H nq) (st : ℕ → Acc H nq)
    (start : st 0 = (fun _ _ => float64Zero, fun _ => float64Zero))
    (step : ∀ k < N, (cell k).Step (st k) (st (k + 1)))
    (cells : N ≤ 8000) (hH : H ≤ 1000)
    (count : ((List.range N).flatMap fun k => (cell k).blocks).length ≤ n2)
    (cols : ∀ k < N, ∀ b ∈ (cell k).blocks, b.1 ≤ n1) (hu : ((n1 : ℝ) + n2) * u ≤ 1 / 10 ^ 9)
    (gfin : ∀ i j, ((st N).1 i j).IsFin) (tfin : ∀ κ, ((st N).2 κ).IsFin) :
    let G : Fin H → Fin H → ℝ := fun i j => ∑ k ∈ Finset.range N, (cell k).G i j
    let T : Fin nq → ℝ := fun κ => ∑ k ∈ Finset.range N, (cell k).T κ
    (∀ y : Fin H → ℝ, 0 ≤ Real.sqrt (∑ k ∈ Finset.range N, (cell k).I y) ∧
      Real.sqrt (∑ k ∈ Finset.range N, (cell k).I y)
        ≤ Real.sqrt (∑ i, ∑ j, y i * y j * G i j) + Real.sqrt (∑ h, y h ^ 2) * Real.sqrt (∑ κ, T κ)) ∧
    (∀ κ, 0 ≤ T κ ∧ (1 - 1 / 10 ^ 3) * T κ ≤ ((st N).2 κ).val ∧
      (((st N).2 κ).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ ((st N).2 κ).val)) ∧
    holds.merge.PartGram H (st N).1 G n1 n2 := by
  intro G T
  have hu0 := one_sub_u_nonneg
  -- all steps: the accumulators stay in `[0, ∞]`
  have nn : ∀ k ≤ N, ∀ κ, NonNegOrInf ((st k).2 κ) := by
    intro k
    induction k with
    | zero => intro _ κ; rw [start]; exact nonNegOrInf_zero
    | succ k ih => intro hk; exact ((cell k).facts (step k (by omega)) (ih (by omega))).nn
  have facts : ∀ k < N, StepFacts (cell k) (st k) (st (k + 1)) := fun k hk =>
    (cell k).facts (step k hk) (nn k hk.le)
  -- a finite value at the end shows that all values were finite
  have fin : ∀ d ≤ N, ∀ κ, ((st (N - d)).2 κ).IsFin := by
    intro d
    induction d with
    | zero => intro _ κ; exact tfin κ
    | succ d ih =>
      intro hd κ
      have f := facts (N - (d + 1)) (by omega)
      rw [show N - (d + 1) + 1 = N - d by omega] at f
      exact (f.tail κ (ih (by omega) κ)).1
  have finAt : ∀ k ≤ N, ∀ κ, ((st k).2 κ).IsFin := fun k hk κ => by
    have h := fin (N - k) (by omega) κ
    rwa [show N - (N - k) = k by omega] at h
  have zb : ∀ κ, ∀ k ≤ N, ZeroOrBig ((st k).2 κ) := by
    intro κ k
    induction k with
    | zero => intro _ _; rw [start]; exact Or.inl val_float64Zero
    | succ k ih =>
      intro hk
      exact ((facts k (by omega)).tail κ (finAt (k + 1) hk κ)).2.2 (ih (by omega))
  -- the tail
  have tail : ∀ κ, 0 ≤ T κ ∧ (1 - 1 / 10 ^ 3) * T κ ≤ ((st N).2 κ).val ∧
      (((st N).2 κ).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ ((st N).2 κ).val) := by
    intro κ
    refine ⟨Finset.sum_nonneg fun k hk => (facts k (Finset.mem_range.1 hk)).T_nn κ, ?_, zb κ N le_rfl (tfin κ)⟩
    set E : ℕ → ℝ := fun k => if k < N then (cell k).T κ else 0 with hE
    set C : ℕ → ℕ := fun k => (cell k).cost with hC
    have E0 : ∀ k, 0 ≤ E k := fun k => by
      simp only [hE]; split_ifs with h
      · exact (facts k h).T_nn κ
      · exact le_rfl
    have t00 : ((st 0).2 κ).val = 0 := by rw [start]; exact val_float64Zero
    have h := tail.chain_cells N (18 * 10 ^ 11 + 1605) (fun k => ((st k).2 κ).val) E C E0 (le_of_eq t00.symm)
      (fun k hk => by
        simp only [hE, hC, if_pos hk]
        exact ((facts k hk).tail κ (finAt (k + 1) hk κ)).2.1)
      (fun k _ => (cell k).cost_le) (by omega)
    have eT : ∑ k ∈ Finset.range N, E k = T κ :=
      Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)
    rwa [t00, zero_add, eT] at h
  -- `gram`: the blocks of all cells, one after the other
  have gramAll : ∀ k ≤ N, (st k).1 ∈ HoldErrors._quadrature.gram M (fun _ _ => float64Zero)
      (((List.range k).flatMap fun j => (cell j).blocks).map fun b => ⟨b.1, b.2.1⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [start]
      show _ ∈ HoldErrors._quadrature.gram M _ []
      unfold HoldErrors._quadrature.gram
      rw [List.foldlM_nil, Prog.mem_pure]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.flatMap_append, List.map_append, gram_append]
      refine ⟨_, ih (by omega), ?_⟩
      simpa using (facts k (by omega)).gram
  set all := (List.range N).flatMap fun k => (cell k).blocks with hall
  set f : (N : ℕ) × (Fin H → Fin N → Float64Val) × (Fin H → Fin N → ℝ) →
      (N : ℕ) × (Fin H → Fin N → Float64Val) := fun b => ⟨b.1, b.2.1⟩ with hf
  have gN : (st N).1 ∈ HoldErrors._quadrature.gram M (fun _ _ => float64Zero) (all.map f) := gramAll N le_rfl
  have fins : ∀ i, ∀ b ∈ all.map f, ∀ col, (b.2 i col).IsFin := fun i =>
    (gram_fin M i _ _ _ gN (gfin i i)).2
  have mem : ∀ a ∈ all, ∃ k < N, a ∈ (cell k).blocks := fun a ha => by
    obtain ⟨k, hk, hb⟩ := List.mem_flatMap.1 ha
    exact ⟨k, List.mem_range.1 hk, hb⟩
  have held : ∀ a ∈ all, ∀ i col, (a.2.1 i col).IsFin →
      |(a.2.1 i col).val - a.2.2 i col| ≤ u * |a.2.2 i col| + etaMin / 2 := by
    intro a ha i col hfin
    obtain ⟨k, -, hb⟩ := mem a ha
    rcases hc : cell k with q | c
    · rw [hc] at hb; exact q.held_err a hb i col hfin
    · rw [hc] at hb; exact (List.not_mem_nil hb).elim
  let yb : (a : (N : ℕ) × (Fin H → Fin N → Float64Val) × (Fin H → Fin N → ℝ)) → Fin H → Fin (f a).1 → ℝ :=
    fun a => a.2.2
  let Y := liftY f yb all
  have herr : ∀ (b : Fin (all.map f).length) i col,
      |(((all.map f).get b).2 i col).val - Y b i col| ≤ u * |Y b i col| + etaMin / 2 :=
    liftY_forall f yb (fun N held ex => ∀ i col, |(held i col).val - ex i col| ≤ u * |ex i col| + etaMin / 2) all
      (fun a ha i col => held a ha i col (fins i _ (List.mem_map_of_mem ha) col))
  have lines : GramLines n1 n2 (fun i j => ∑ b, ∑ col, Y b i col * Y b j col) (st N).1 :=
    gram.contract M H n1 n2 (all.map f) Y hH (by rw [List.length_map]; exact count)
      (fun b hb => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        obtain ⟨k, hk, hb'⟩ := mem a ha
        exact cols k hk a hb') hu herr _ gN gfin
  have eG : (fun i j => ∑ b, ∑ col, Y b i col * Y b j col) = G := by
    funext i j
    refine (liftY_sum f yb (fun N ex => ∑ col, ex i col * ex j col) all).trans ?_
    have flat : ∀ m, (((List.range m).flatMap fun k => (cell k).blocks).map fun a =>
        ∑ col, a.2.2 i col * a.2.2 j col).sum = ∑ k ∈ Finset.range m, (cell k).G i j := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp [PartCell.G]
    exact flat N
  rw [eG] at lines
  obtain ⟨psd, diag, -, -, diff, size⟩ := lines
  have G0 : ∀ i, 0 ≤ G i i := fun i => Finset.sum_nonneg fun k _ => by
    refine List.sum_nonneg fun t ht => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ht
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨fun y => ⟨Real.sqrt_nonneg _, ?_⟩, tail,
    ⟨gfin, G0, psd, fun i => nonNegOrInf_of_fin (gfin i i) (diag i), diff, size⟩⟩
  -- the norm of a combination over all cells
  have all_fin : ∀ k < N, ∀ κ, ((st (k + 1)).2 κ).IsFin := fun k hk => finAt (k + 1) hk
  have cellc := fun k (hk : k < N) => (facts k hk).comb (all_fin k hk) y
  have main := combination.contract N H (fun k => (cell k.val).I y)
    (fun k => ∑ i, ∑ j, y i * y j * (cell k.val).G i j) (fun k => ∑ κ, (cell k.val).T κ) (fun _ => 1) y
    (fun k => (cell k.val).form_nn y) (fun k => Finset.sum_nonneg fun κ _ => (facts k.val k.isLt).T_nn κ)
    (fun _ => zero_le_one) (fun k => by
      obtain ⟨I0, h⟩ := cellc k.val k.isLt
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt I0] at h2
      rw [mul_one]
      exact h2)
  simp only [one_pow, one_mul] at main
  rw [Fin.sum_univ_eq_sum_range (fun k => (cell k).I y),
    Fin.sum_univ_eq_sum_range (fun k => ∑ i, ∑ j, y i * y j * (cell k).G i j),
    Fin.sum_univ_eq_sum_range (fun k => ∑ κ, (cell k).T κ)] at main
  have eQ : ∑ k ∈ Finset.range N, ∑ i, ∑ j, y i * y j * (cell k).G i j = ∑ i, ∑ j, y i * y j * G i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have eT : ∑ k ∈ Finset.range N, ∑ κ, (cell k).T κ = ∑ κ, T κ := Finset.sum_comm
  rwa [eQ, eT] at main

/-- The family `X` has one field (`nq = 1`). Then the conclusions of `part_fields` are, word for word, the
properties `Np_le`, `T_nonneg`, `tl_ge` of `holds.merge.Fields` for this part, and `PartGram`. -/
theorem part_fields_one (M : ArithModel) (H N n1 n2 : ℕ) (cell : ℕ → PartCell M H 1) (st : ℕ → Acc H 1)
    (start : st 0 = (fun _ _ => float64Zero, fun _ => float64Zero))
    (step : ∀ k < N, (cell k).Step (st k) (st (k + 1)))
    (cells : N ≤ 8000) (hH : H ≤ 1000)
    (count : ((List.range N).flatMap fun k => (cell k).blocks).length ≤ n2)
    (cols : ∀ k < N, ∀ b ∈ (cell k).blocks, b.1 ≤ n1) (hu : ((n1 : ℝ) + n2) * u ≤ 1 / 10 ^ 9)
    (gfin : ∀ i j, ((st N).1 i j).IsFin) (tfin : ((st N).2 0).IsFin) :
    let G : Fin H → Fin H → ℝ := fun i j => ∑ k ∈ Finset.range N, (cell k).G i j
    let T : ℝ := ∑ k ∈ Finset.range N, (cell k).T 0
    let Np : (Fin H → ℝ) → ℝ := fun y => Real.sqrt (∑ k ∈ Finset.range N, (cell k).I y)
    (∀ y, 0 ≤ Np y ∧
      Np y ≤ Real.sqrt (∑ i, ∑ j, y i * y j * G i j) + Real.sqrt (∑ i, y i ^ 2) * Real.sqrt T) ∧
    0 ≤ T ∧
    (((st N).2 0).IsFin ∧ (1 - 1 / 10 ^ 3) * T ≤ ((st N).2 0).val ∧
      (((st N).2 0).val = 0 ∨ (2 : ℝ) ^ (-1000 : ℤ) ≤ ((st N).2 0).val)) ∧
    holds.merge.PartGram H (st N).1 G n1 n2 := by
  intro G T Np
  obtain ⟨norm, tail, gr⟩ := part_fields M H 1 N n1 n2 cell st start step cells hH count cols hu gfin
    (fun κ => by rw [Subsingleton.elim κ 0]; exact tfin)
  refine ⟨fun y => ?_, (tail 0).1, ⟨tfin, (tail 0).2⟩, gr⟩
  have h := norm y
  simp only [Fin.sum_univ_one] at h
  exact h

#print axioms part_fields
#print axioms part_fields_one

end HoldErrors._quadrature

end holds.enclosures
