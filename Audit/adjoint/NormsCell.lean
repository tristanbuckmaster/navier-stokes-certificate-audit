import Audit.adjoint.NormsCellGroupSum

/-!
# `adjoint/norms.py`, `l3_bound` (lines 125-179)

Page: `norms.md`, `l3_bound`. Helpers: `NormsCellMath.lean` (exact), `NormsCellGroup.lean` (library steps, one group).

The definition follows the program: the modes and their groups (lines 128-142), `E` and `coef`, the two matrix
products (lines 170-171, replaced by `product` of `arith/fma_products.py`), the error, the modulus, the sizes `h`,
the means of their second and fourth powers, the sums over the nodes, the root and the sum over the groups.

Outside Lean: the arrays as objects and the blocks of nodes. The loop over the blocks only brackets the sum over the
nodes, and `torch.sum` here is a sum in any order, so every value of `memory` is covered (the first addition, to 0, is
exact). The call of `twiddle` is the argument `tw`, and `member` is stored as the counts it holds.

**Assumed beyond the page**: nothing in the mathematics. The mean and the power of PyTorch are written out in
`NormsCellGroup.lean` (listed in `Assumptions.md`, section 5 and section 8, L5).

**The contract** is `l3_bound.contract`: conclusions 1 and 2 of the page. The number `v` of the page is `v_exact`,
with the integrals over the circle.
-/

open NSOrbit NSOrbit.KitFloat Common
open adjoint.adjoint_defect (torch_modulus root norm_root)
open adjoint.norms_stage (UP)
open arith.fma_products
open adjoint.norms.NC

namespace adjoint.norms

/-! ## The modes, lines 128-142 -/

section Modes

variable {K : ℕ} (keys : Fin K → ℤ × ℤ)

/-- A row of `modes`: the key `p.1`, or with `p.2` its negative. -/
def modeOf (p : Fin K × Bool) : ℤ × ℤ := if p.2 then -keys p.1 else keys p.1

/-- Line 134. -/
def labelOf (m : ℤ × ℤ) : ℤ := if m.2 = 0 then 0 else if m.1 = 0 then -1 else m.2

/-- Line 135: the `k` of the angle. -/
def angleOf (m : ℤ × ℤ) : ℤ := if labelOf m = -1 then m.2 else m.1

/-- Lines 130-137: the negatives of the keys that are not 0 are added, and `keep` is applied. -/
def kept : Finset (Fin K × Bool) := Finset.univ.filter fun p =>
  (p.2 = true → keys p.1 ≠ 0) ∧ (0 ≤ labelOf (modeOf keys p) ∨ (modeOf keys p).1 = 0)

/-- Line 138. -/
def labels : Finset ℤ := (kept keys).image fun p => labelOf (modeOf keys p)

/-- The label of group `g`; `np.unique` sorts. -/
def labelAt (g : Fin (labels keys).card) : ℤ := (labels keys).orderEmbOfFin rfl g

def members (g : Fin (labels keys).card) : Finset (Fin K × Bool) :=
  (kept keys).filter fun p => labelOf (modeOf keys p) = labelAt keys g

lemma members_nonempty (g : Fin (labels keys).card) : (members keys g).Nonempty := by
  have h : labelAt keys g ∈ labels keys := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 h
  exact ⟨p, Finset.mem_filter.2 ⟨hp, e⟩⟩

/-- Line 140. -/
def lowest (g : Fin (labels keys).card) : ℤ :=
  ((members keys g).image fun p => angleOf (modeOf keys p)).min' ((members_nonempty keys g).image _)

/-- Line 141. -/
def place (g : Fin (labels keys).card) (p : Fin K × Bool) : ℕ := (angleOf (modeOf keys p) - lowest keys g).toNat

/-- Line 142, `width`. -/
def gwidth : ℕ := (Finset.univ.sup fun g => (members keys g).sup (place keys g)) + 1

/-! ### Facts on the modes -/

lemma place_lt {g : Fin (labels keys).card} {p : Fin K × Bool} (hp : p ∈ members keys g) :
    place keys g p < gwidth keys :=
  Nat.lt_succ_of_le ((Finset.le_sup (f := place keys g) hp).trans
    (Finset.le_sup (f := fun g => (members keys g).sup (place keys g)) (Finset.mem_univ g)))

lemma angle_eq {g : Fin (labels keys).card} {p : Fin K × Bool} (hp : p ∈ members keys g) :
    angleOf (modeOf keys p) = lowest keys g + place keys g p := by
  have h : lowest keys g ≤ angleOf (modeOf keys p) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  unfold place
  omega

lemma place_inj (inj : Function.Injective keys) (noneg : ∀ i j, keys i = -keys j → keys i = 0)
    (g : Fin (labels keys).card) :
    Function.Injective fun p : members keys g => place keys g p.1 := by
  rintro ⟨⟨i, b⟩, hp⟩ ⟨⟨j, c⟩, hq⟩ e
  dsimp only at e
  have ang : angleOf (modeOf keys (i, b)) = angleOf (modeOf keys (j, c)) := by
    rw [angle_eq keys hp, angle_eq keys hq, e]
  obtain ⟨k1, l1⟩ := Finset.mem_filter.1 hp
  obtain ⟨k2, l2⟩ := Finset.mem_filter.1 hq
  obtain ⟨-, z1, o1⟩ := Finset.mem_filter.1 k1
  obtain ⟨-, z2, o2⟩ := Finset.mem_filter.1 k2
  have lab : labelOf (modeOf keys (i, b)) = labelOf (modeOf keys (j, c)) := l1.trans l2.symm
  have mode : modeOf keys (i, b) = modeOf keys (j, c) := by
    have general : ∀ m m' : ℤ × ℤ, angleOf m = angleOf m' → labelOf m = labelOf m' →
        (0 ≤ labelOf m ∨ m.1 = 0) → (0 ≤ labelOf m' ∨ m'.1 = 0) → m = m' := by
      intro m m' ang lab o1 o2
      refine Prod.ext_iff.2 ?_
      unfold angleOf at ang
      rw [lab] at ang o1
      by_cases h : labelOf m' = -1
      · rw [if_pos h, if_pos h] at ang
        rw [h] at o1 o2
        exact ⟨by omega, ang⟩
      · rw [if_neg h, if_neg h] at ang
        refine ⟨ang, ?_⟩
        unfold labelOf at h lab
        rw [ang] at lab
        split_ifs at h lab <;> omega
    exact general _ _ ang lab o1 o2
  have same : b = c → i = j := by
    rintro rfl
    refine inj ?_
    unfold modeOf at mode
    cases b
    · simpa using mode
    · simpa using mode
  by_cases bc : b = c
  · obtain rfl := same bc
    subst bc
    rfl
  exfalso
  unfold modeOf at mode
  cases b <;> cases c <;> simp only [Bool.false_eq_true, if_true, if_false] at mode bc
  · exact bc trivial
  · have a := noneg i j mode
    have d : keys j = 0 := by
      rw [a] at mode
      exact neg_eq_zero.1 mode.symm
    exact z2 rfl d
  · have a := noneg j i mode.symm
    have d : keys i = 0 := by
      rw [a] at mode
      exact neg_eq_zero.1 mode
    exact z1 rfl d
  · exact bc trivial

/-- Every key belongs to a mode that is kept. -/
lemma key_kept (k : Fin K) : ∃ b, (k, b) ∈ kept keys := by
  by_cases h : 0 ≤ labelOf (keys k) ∨ (keys k).1 = 0
  · exact ⟨false, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simpa [modeOf] using h⟩⟩
  have nz : keys k ≠ 0 := fun c => h (Or.inr (by rw [c]; rfl))
  refine ⟨true, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => nz, Or.inl ?_⟩⟩
  have e : modeOf keys (k, true) = (-(keys k).1, -(keys k).2) := rfl
  rw [e]
  unfold labelOf at h ⊢
  simp only [neg_eq_zero]
  split_ifs at h ⊢ <;> omega

lemma card_labels_pos (K0 : 0 < K) : 0 < (labels keys).card := by
  obtain ⟨b, hb⟩ := key_kept keys ⟨0, K0⟩
  exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ hb⟩

variable (near : ∀ k, |(keys k).1| ≤ 100 ∧ |(keys k).2| ≤ 100)
include near

lemma mode_near (p : Fin K × Bool) : |(modeOf keys p).1| ≤ 100 ∧ |(modeOf keys p).2| ≤ 100 := by
  obtain ⟨a, b⟩ := near p.1
  unfold modeOf
  split_ifs
  · exact ⟨by simpa using a, by simpa using b⟩
  · exact ⟨a, b⟩

lemma angle_near (p : Fin K × Bool) : |angleOf (modeOf keys p)| ≤ 100 := by
  unfold angleOf
  split_ifs
  exacts [(mode_near keys near p).2, (mode_near keys near p).1]

lemma card_labels_le : (labels keys).card ≤ 102 := by
  have s : labels keys ⊆ insert (-1) (Finset.Icc 0 100) := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨-, -, o⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, b⟩ := mode_near keys near p
    rw [abs_le] at b
    rw [Finset.mem_insert, Finset.mem_Icc]
    unfold labelOf at o ⊢
    split_ifs at o ⊢ <;> omega
  refine (Finset.card_le_card s).trans ((Finset.card_insert_le _ _).trans ?_)
  simp

lemma gwidth_le : gwidth keys ≤ 201 := by
  refine Nat.succ_le_succ (Finset.sup_le fun g _ => Finset.sup_le fun p _ => ?_)
  obtain ⟨q, hq, e⟩ := Finset.mem_image.1 (Finset.min'_mem _ ((members_nonempty keys g).image
    fun p => angleOf (modeOf keys p)))
  have a := abs_le.1 (angle_near keys near p)
  have b := abs_le.1 (angle_near keys near q)
  unfold place lowest
  rw [← e]
  omega

end Modes

/-! ## The program -/

section Program

variable {C n K : ℕ} (keys : Fin K → ℤ × ℤ)

/-- A mode's value: the key's number, conjugated for a negative (lines 165-166). -/
def stored (mid : Fin K → ComplexF) (p : Fin K × Bool) : ComplexF :=
  if p.2 then ((mid p.1).1, (mid p.1).2.neg) else mid p.1

/-- The column of component `c`, node `nd` and group `g`. -/
def column {G : ℕ} (c : Fin C) (nd : Fin n) (g : Fin G) : Fin (C * n * G) :=
  finProdFinEquiv (finProdFinEquiv (c, nd), g)

/-- The entry of `coef` in row `j`, for component `c`, node `nd` and group `g`: the mode whose place is `j`, or 0. -/
noncomputable def coefAt (mid : Fin C → Fin n → Fin K → ComplexF) (c : Fin C) (nd : Fin n)
    (g : Fin (labels keys).card) (j : ℕ) : ComplexF :=
  Function.extend (fun p : members keys g => place keys g p.1) (fun p => stored (mid c nd) p.1)
    (fun _ => (float64Zero, float64Zero)) j

/-- Lines 167-168: `coef`, viewed with `width` rows. -/
noncomputable def coefOf (mid : Fin C → Fin n → Fin K → ComplexF) :
    Arr .complex (gwidth keys) (C * n * (labels keys).card) := fun j col =>
  coefAt keys mid (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm col).1).2 (finProdFinEquiv.symm col).2 j.val

/-- Lines 158-159: `member`, the number of times a key is counted in a group. -/
noncomputable def memberOf (M : ArithModel) : Arr .real K (labels keys).card := fun k g =>
  lit M (((members keys g).filter fun p => p.1 = k).card : ℝ)

/-- `(4 * width + 20) * 1.1 * U`, line 171. -/
noncomputable def charge (M : ArithModel) (W : ℕ) : Float64Val :=
  M.mul_rn (M.mul_rn (lit M (4 * W + 20 : ℕ)) (lit M (11 / 10))) (lit M u)

/-- `l3_bound`. `tw s j` is the entry of `twiddle(N, ...)`, `N = 2 * width - 1`. -/
noncomputable def l3_bound (M : ArithModel) (lastError : List Bool → Prog ℤ) (tw : ℤ → ℤ → ComplexF)
    (mid : Fin C → Fin n → Fin K → ComplexF) (rad : Fin C → Fin n → Fin K → Float64Val)
    (cw : Fin C → Fin n → Float64Val) (w2 w4 : Fin n → Float64Val) : Prog Float64Val := do
  -- line 170
  let f ← product M lastError (k := .complex)
    (fun s j => tw (s : ℕ) (j : ℕ) : Arr .complex (2 * gwidth keys - 1) (gwidth keys)) (coefOf keys mid)
  -- line 171
  let absm ← Prog.each fun r : Fin C × Fin n × Fin K => torch_modulus (mid r.1 r.2.1 r.2.2)
  let lift ← product M lastError (k := .real)
    (fun cn k => M.add_rn (rad (finProdFinEquiv.symm cn).1 (finProdFinEquiv.symm cn).2 k)
      (M.mul_rn (charge M (gwidth keys))
        (absm ((finProdFinEquiv.symm cn).1, (finProdFinEquiv.symm cn).2, k))) : Arr .real (C * n) K)
    (memberOf keys M)
  -- line 172
  let slift ← Prog.each fun r : Fin n × Fin (labels keys).card =>
    Assume.torch.sum M fun c : Fin C => adjoint.adjoint_defect.rv (lift (finProdFinEquiv (c, r.1)) r.2)
  let cmax ← Prog.each fun nd : Fin n => Assume.torch.max fun c => cw c nd
  let err := fun (nd : Fin n) (g : Fin (labels keys).card) =>
    M.mul_rn (M.mul_rn (slift (nd, g)) (M.sqrt_rn (cmax nd))) (UP M)
  -- line 173
  let S ← Prog.each fun r : Fin (2 * gwidth keys - 1) × Fin n × Fin (labels keys).card =>
    Assume.torch.sum M fun c : Fin C =>
      let z := adjoint.adjoint_defect.cv (f r.1 (column c r.2.1 r.2.2))
      M.mul_rn (M.add_rn (M.mul_rn z.1 z.1) (M.mul_rn z.2 z.2)) (cw c r.2.1)
  -- line 174, `h` is the size that is squared
  let h := fun (s : Fin (2 * gwidth keys - 1)) (nd : Fin n) (g : Fin (labels keys).card) =>
    M.add_rn (M.mul_rn (M.sqrt_rn (S (s, nd, g))) (UP M)) (err nd g)
  -- lines 175-176
  let m2 ← Prog.each fun r : Fin n × Fin (labels keys).card =>
    torch_mean M fun s => M.mul_rn (h s r.1 r.2) (h s r.1 r.2)
  let m4 ← Prog.each fun r : Fin n × Fin (labels keys).card =>
    torch_mean M fun s => M.mul_rn (M.mul_rn (h s r.1 r.2) (h s r.1 r.2)) (M.mul_rn (h s r.1 r.2) (h s r.1 r.2))
  let I2 ← Prog.each fun g => Assume.torch.sum M fun nd => M.mul_rn (m2 (nd, g)) (w2 nd)
  let I4 ← Prog.each fun g => Assume.torch.sum M fun nd => M.mul_rn (m4 (nd, g)) (w4 nd)
  -- lines 178-179
  let r ← Prog.each fun g => torch_power (M.sqrt_rn (M.mul_rn (I2 g) (I4 g))) (lit M (1 / 3))
  let total ← Assume.torch.sum M fun g =>
    M.mul_rn (r g) (if 0 < labelAt keys g then lit M (2 : ℕ) else lit M (1 : ℕ))
  pure (M.mul_rn total (UP M))

/-! ## The exact numbers -/

/-- The exact value of a mode, from the values of the keys. -/
noncomputable def exactMode (z : Fin K → ℂ) (p : Fin K × Bool) : ℂ :=
  if p.2 then (starRingEnd ℂ) (z p.1) else z p.1

/-- `g_{λ,c}(n, a)` of the page. -/
noncomputable def gfun (z : Fin C → Fin n → Fin K → ℂ) (g : Fin (labels keys).card) (c : Fin C) (nd : Fin n)
    (a : ℝ) : ℂ :=
  ∑ p ∈ members keys g, exactMode (z c nd) p * Complex.exp ((((angleOf (modeOf keys p) : ℝ) * a : ℝ) : ℂ) * Complex.I)

/-- `(Σ_c c_c(n) |g_{λ,c}(n, a)|^2)^{1/2}`. -/
noncomputable def Gsize (z : Fin C → Fin n → Fin K → ℂ) (cc : Fin C → Fin n → ℝ) (g : Fin (labels keys).card)
    (nd : Fin n) (a : ℝ) : ℝ :=
  Real.sqrt (∑ c, cc c nd * ‖gfun keys z g c nd a‖ ^ 2)

/-- `I_p(λ)` of the page: the weighted sum over the nodes of the mean over the circle. -/
noncomputable def Ip (z : Fin C → Fin n → Fin K → ℂ) (cc : Fin C → Fin n → ℝ) (W : Fin n → ℝ) (p : ℕ)
    (g : Fin (labels keys).card) : ℝ :=
  ∑ nd, W nd * ((∫ a in (0 : ℝ)..(2 * Real.pi), Gsize keys z cc g nd a ^ p) / (2 * Real.pi))

/-- The number `v` of the page. -/
noncomputable def v_exact (z : Fin C → Fin n → Fin K → ℂ) (cc : Fin C → Fin n → ℝ) (W2 W4 : Fin n → ℝ) : ℝ :=
  ∑ g, (if 0 < labelAt keys g then 2 else 1) *
    (Ip keys z cc W2 2 g ^ (1 / 6 : ℝ) * Ip keys z cc W4 4 g ^ (1 / 6 : ℝ))

end Program

end adjoint.norms
