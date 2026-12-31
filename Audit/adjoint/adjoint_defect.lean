import Audit.Common.Tensor
import Audit.Common.Assumptions
import Audit.arith.fma_products
import Audit.Common.ZerosStay
import Audit.adjoint.AdjointModulus
import Audit.adjoint.AdjointBoundsSlots
import Audit.adjoint.AdjointBoundsNormsProof
import Audit.adjoint.AdjointBoundsRounding

/-!
# `adjoint/adjoint_defect.py`

Page: `adjoint_defect.md`. Here: `amplitudes` and `synthesis`.

Supporting theorems: RND-342 (`amplitudes`) asks for a modulus with relative error `4 u` and for no number below the normal
range. The page has `5 u` and no such condition. RND-343 (`synthesis`) asks that no number of its sums is below the
normal range and that all are finite (`Good`). RND-344 V2, also named for `synthesis`, is about `analysis`. So the
proofs of the pages are done here directly; `synthesis` uses the bound (P) of `arith/fma_products.lean`.

Not proved: that the samples of `synthesis` are finite. That the matrix product keeps exact zeros is
`ZerosStay.product_zero` (`ZerosStay.lean`).
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.fma_products
open arith.kernels.fma_product

namespace adjoint.adjoint_defect

/-! ## To be replaced by `Audit/Common` -/

/-- PyTorch's modulus of one entry of a complex array on the card (`Assumptions.md`, section 8, L1). A finite result
comes only from two finite parts, and the modulus of 0 is 0. From `2^-1022` on the relative error is at most `5 u`,
below it the absolute error is at most `3 eta`. L1 itself has `5 u + 4 u^2` for the relative error, so this model asks
a little more than L1 gives. `amplitudes` and `synthesis` below do not use it: they take `parts.torch_modulus`
(`AdjointModulus.lean`), which has the bound of L1. This form stays for `norms.lean`. To be replaced by `Audit/Common`;
`holds/covers.lean` and `defect/projected.lean` have their own forms. -/
def torch_modulus (z : ComplexF) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → z.IsFin ∧ (z.val = 0 → r.val = 0) ∧
    ((2 : ℝ) ^ (-1022 : ℤ) ≤ ‖z.val‖ → |r.val - ‖z.val‖| ≤ 5 * u * ‖z.val‖) ∧
    (‖z.val‖ < (2 : ℝ) ^ (-1022 : ℤ) → |r.val - ‖z.val‖| ≤ 3 * etaMin))

theorem torch_modulus.exists_result (z : ComplexF) : ∃ r, r ∈ torch_modulus z := by
  obtain ⟨M⟩ := arith_exists
  have notFin : (.posInf : Float64Val) ∈ torch_modulus z := ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
  by_cases hz : z.IsFin
  swap
  · exact ⟨_, notFin⟩
  by_cases hr : |M.rn ‖z.val‖| ≤ omegaMax
  swap
  · exact ⟨_, notFin⟩
  have fin : (lit M ‖z.val‖).IsFin := (roundRNVal_isFin_iff M).2 hr
  have v : (lit M ‖z.val‖).val = M.rn ‖z.val‖ := roundRNVal_val M fin
  refine ⟨lit M ‖z.val‖, nonNegOrInf_of_fin fin (v ▸ rn_nonneg M (norm_nonneg _)), fun _ => ⟨hz, ?_, ?_, ?_⟩⟩
  · intro h; rw [v, h, norm_zero, rn_zero]
  · intro h
    rw [v]
    have h1 := rn_rel_err_of_ge M (x := ‖z.val‖) (by rwa [abs_of_nonneg (norm_nonneg _)])
    rw [abs_of_nonneg (norm_nonneg z.val)] at h1
    have h2 : 0 ≤ u * ‖z.val‖ := mul_nonneg u_nonneg (norm_nonneg _)
    linarith
  · intro h
    rw [v]
    have h1 := abs_rn_sub_le M ‖z.val‖
    rw [abs_of_nonneg (norm_nonneg z.val)] at h1
    have h2 : u * ‖z.val‖ ≤ etaMin / 2 := by
      rw [etaMin_half_eq_u_mul]; exact mul_le_mul_of_nonneg_left h.le u_nonneg
    linarith [etaMin_nonneg]

/-! ## `amplitudes`, lines 206-226 -/

/-- `amplitudes`, lines 206-226. `ι` stands for the places (slot, field of `which`, node, key). `vals i` is the ball
that `slot_values` gives for the place `i` (a complex ball, the slots being complex numbers), or `none` where no piece
is written. The arrays start with zeros; `mid` gets the high words, `rad` the rounded sum of the rounded modulus of the
low word and the radius (lines 223-224). At the end every `rad` is multiplied by `1 + 8 u` (line 226). The choice of
fields and columns only moves numbers. -/
noncomputable def amplitudes {ι : Type} (M : ArithModel) (vals : ι → Option ComplexBall) :
    Prog ((ι → ComplexF) × (ι → Float64Val)) := do
  let raw ← Prog.each fun i => (match vals i with
    | none => pure ((float64Zero, float64Zero), float64Zero)
    | some b => do
        let m ← parts.torch_modulus (b.lo, b.ilo)
        pure ((b.hi, b.ihi), M.add_rn m b.rad) : Prog (ComplexF × Float64Val))
  pure (fun i => (raw i).1, fun i => M.mul_rn (raw i).2 float64OneAddPow2Neg50)

theorem amplitudes.exists_result {ι : Type} (M : ArithModel) (vals : ι → Option ComplexBall) :
    ∃ r, r ∈ amplitudes M vals := by
  unfold amplitudes
  refine Prog.exists_bind (Prog.exists_each fun i => ?_) fun _ _ => Prog.exists_pure _
  cases vals i with
  | none => exact Prog.exists_pure _
  | some b => exact Prog.exists_bind (parts.torch_modulus.exists_result _) fun _ _ => Prog.exists_pure _

/-- One place that is written: `b` the ball, `m` the computed modulus of its low word. -/
private lemma one_place (M : ArithModel) {b : ComplexBall} {z : ℂ} (enc : EnclosesC b z)
    (floor : b.rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ b.rad.val) {m : Float64Val}
    (hm : m ∈ parts.torch_modulus (b.lo, b.ilo)) :
    let r := M.mul_rn (M.add_rn m b.rad) float64OneAddPow2Neg50
    NonNegOrInf r ∧
    (r.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ r.val ∧ b.lo.IsFin ∧ b.ilo.IsFin ∧ b.rad.IsFin ∧
      (b.hi.IsFin → b.ihi.IsFin → ‖z - ⟨b.hi.val, b.ihi.val⟩‖ ≤ r.val)) := by
  intro r
  have c0 : NonNegOrInf float64OneAddPow2Neg50 :=
    nonNegOrInf_of_fin trivial (by
      change (0 : ℝ) ≤ 1 + 2 ^ (-50 : ℤ)
      positivity)
  have cv : float64OneAddPow2Neg50.val = 1 + 8 * u := by
    change (1 : ℝ) + 2 ^ (-50 : ℤ) = 1 + 8 * u
    rw [u_eq]; norm_num
  have s0 : NonNegOrInf (M.add_rn m b.rad) := nonNegOrInf_add_rn M hm.1 enc.1
  refine ⟨nonNegOrInf_mul_rn M s0 c0, fun fin => ?_⟩
  have sfin : (M.add_rn m b.rad).IsFin := (mul_rn_isFin_args M fin).1
  obtain ⟨mfin, ρfin⟩ := add_rn_isFin_args M sfin
  obtain ⟨zfin, -, big, small⟩ := hm.2 mfin
  set L : ℝ := ‖ComplexF.val (b.lo, b.ilo)‖ with hL
  have L0 : 0 ≤ L := norm_nonneg _
  have ρ1 := floor ρfin
  have m0 : 0 ≤ m.val := hm.1.2 mfin
  have u0 := u_nonneg
  -- the modulus
  have mlow : (1 - (5 * u + 4 * u ^ 2)) * L - 3 * etaMin ≤ m.val := by
    rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) L with h | h
    · have := (abs_le.1 (big h)).1
      linarith [etaMin_nonneg]
    · have := (abs_le.1 (small h)).1
      have : 0 ≤ (5 * u + 4 * u ^ 2) * L := mul_nonneg
        (add_nonneg (mul_nonneg (by norm_num) u0) (mul_nonneg (by norm_num) (sq_nonneg u))) L0
      linarith
  have eta : 3 * etaMin ≤ (5 * u + 4 * u ^ 2) * b.rad.val := by
    have h1 : 3 * etaMin ≤ (5 * u + 4 * u ^ 2) * (2 : ℝ) ^ (-1000 : ℤ) := by
      have e : (2 : ℝ) ^ (-1000 : ℤ) = etaMin * 2 ^ (74 : ℕ) := by
        rw [etaMin_eq, ← zpow_natCast (2 : ℝ) 74, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      have c : (3 : ℝ) ≤ (5 * u + 4 * u ^ 2) * 2 ^ (74 : ℕ) := by rw [u_eq]; norm_num
      rw [e]
      exact (mul_le_mul_of_nonneg_right c etaMin_nonneg).trans (le_of_eq (by ring))
    exact h1.trans (mul_le_mul_of_nonneg_left ρ1
      (add_nonneg (mul_nonneg (by norm_num) u0) (mul_nonneg (by norm_num) (sq_nonneg u))))
  have ρ0 : 0 ≤ b.rad.val := le_trans (zpow_nonneg zero_le_two _) ρ1
  -- the two roundings
  have sge : (1 - u) * (m.val + b.rad.val) ≤ (M.add_rn m b.rad).val :=
    one_sub_mul_le_add_rn M sfin (add_nonneg m0 ρ0)
  have u1 : (0 : ℝ) ≤ 1 - u := one_sub_u_nonneg
  have sge1 : (1 - u) * b.rad.val ≤ (M.add_rn m b.rad).val :=
    le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left m0) u1) sge
  have s1 : 0 ≤ (M.add_rn m b.rad).val := le_trans (mul_nonneg u1 ρ0) sge1
  have rv : r.val = M.rn ((M.add_rn m b.rad).val * (1 + 8 * u)) := by
    rw [mul_rn_val M fin, cv]
  have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (M.add_rn m b.rad).val * (1 + 8 * u) := by
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ (1 - u) * (2 : ℝ) ^ (-1000 : ℤ) := by
      have e : (2 : ℝ) ^ (-1000 : ℤ) = (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ (22 : ℕ) := by
        rw [← zpow_natCast (2 : ℝ) 22, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
      have c : (1 : ℝ) ≤ (1 - u) * 2 ^ (22 : ℕ) := by rw [u_eq]; norm_num
      rw [e]
      exact (le_mul_of_one_le_left (zpow_nonneg zero_le_two _) c).trans (le_of_eq (by ring))
    refine h1.trans ((mul_le_mul_of_nonneg_left ρ1 u1).trans (sge1.trans ?_))
    exact le_mul_of_one_le_right s1 (by linarith)
  have rge : (1 - u) * ((M.add_rn m b.rad).val * (1 + 8 * u)) ≤ r.val := by
    rw [rv]; exact rn_ge_of_normal M normal
  have rge2 : (1 - u) ^ 2 * (1 + 8 * u) * (m.val + b.rad.val) ≤ r.val := by
    refine le_trans ?_ rge
    have h := mul_le_mul_of_nonneg_left sge (show 0 ≤ (1 - u) * (1 + 8 * u) by
      exact mul_nonneg u1 (by linarith))
    calc (1 - u) ^ 2 * (1 + 8 * u) * (m.val + b.rad.val)
        = (1 - u) * (1 + 8 * u) * ((1 - u) * (m.val + b.rad.val)) := by ring
      _ ≤ (1 - u) * (1 + 8 * u) * (M.add_rn m b.rad).val := h
      _ = (1 - u) * ((M.add_rn m b.rad).val * (1 + 8 * u)) := by ring
  have K : 1 ≤ (1 - u) ^ 2 * (1 + 8 * u) * (1 - (5 * u + 4 * u ^ 2)) := by rw [u_eq]; norm_num
  have K0 : 0 ≤ (1 - u) ^ 2 * (1 + 8 * u) := mul_nonneg (sq_nonneg _) (by linarith)
  have low : (1 - (5 * u + 4 * u ^ 2)) * (L + b.rad.val) ≤ m.val + b.rad.val := by linarith
  have main : L + b.rad.val ≤ r.val := by
    calc L + b.rad.val ≤ (1 - u) ^ 2 * (1 + 8 * u) * (1 - (5 * u + 4 * u ^ 2)) * (L + b.rad.val) :=
          le_mul_of_one_le_left (add_nonneg L0 ρ0) K
      _ = (1 - u) ^ 2 * (1 + 8 * u) * ((1 - (5 * u + 4 * u ^ 2)) * (L + b.rad.val)) := by ring
      _ ≤ (1 - u) ^ 2 * (1 + 8 * u) * (m.val + b.rad.val) := mul_le_mul_of_nonneg_left low K0
      _ ≤ r.val := rge2
  refine ⟨by linarith, zfin.1, zfin.2, ρfin, fun hfin ifin => ?_⟩
  obtain ⟨-, -, -, -, dist⟩ := enc.finite ρfin hfin ifin
  have split : (z - ⟨b.hi.val, b.ihi.val⟩ : ℂ) =
      (z - ⟨b.hi.val + b.lo.val, b.ihi.val + b.ilo.val⟩) + ComplexF.val (b.lo, b.ilo) := by
    apply Complex.ext <;> simp [ComplexF.val] <;> ring
  rw [split]
  exact le_trans (norm_add_le _ _) (by rw [← hL]; linarith)

/-- `amplitudes`. Assumed: every ball of `slot_values` encloses the exact slot `z`; where no piece is written the
exact slot is 0; a radius of a written place is at least `2^-1000` if it is finite.
Then, for each place:
1. `rad` is never negative and never `-∞`;
2. if `mid` and `rad` are finite, then `|z - mid| ≤ rad`;
3. where no piece is written, `mid = rad = 0`;
4. where a piece is written, a finite `rad` is at least `2^-1000`;
5. where a piece is written and `mid` and `rad` are finite, all five words of the ball are finite. So a ball that is
   not finite shows in `mid` or `rad`. -/
theorem amplitudes.contract {ι : Type} (M : ArithModel) {vals : ι → Option ComplexBall} {z : ι → ℂ}
    -- `evaluate_batch`, conclusion 2 (`orbit/defect_program.md`), handed on by `slot_values` (`orbit/box.py:80-89`).
    (encloses : ∀ i b, vals i = some b → EnclosesC b (z i))
    -- `plan_slots`: a place that is not written belongs to a value that is exactly 0.
    (missing : ∀ i, vals i = none → z i = 0)
    -- The floor `2^-1000` of `band_apply` (`arith/balls.md`), kept by the steps of the slot formulas.
    (floor : ∀ i b, vals i = some b → b.rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ b.rad.val)
    {mid : ι → ComplexF} {rad : ι → Float64Val} (out : (mid, rad) ∈ amplitudes M vals) :
    (∀ i, NonNegOrInf (rad i)) ∧
    (∀ i, (mid i).IsFin → (rad i).IsFin → ‖z i - (mid i).val‖ ≤ (rad i).val) ∧
    (∀ i, vals i = none → mid i = (float64Zero, float64Zero) ∧ rad i = float64Zero) ∧
    (∀ i b, vals i = some b → (rad i).IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ (rad i).val) ∧
    (∀ i b, vals i = some b → (mid i).IsFin → (rad i).IsFin →
      b.hi.IsFin ∧ b.ihi.IsFin ∧ b.lo.IsFin ∧ b.ilo.IsFin ∧ b.rad.IsFin) := by
  unfold amplitudes at out
  obtain ⟨raw, hraw, out⟩ := Prog.mem_bind.1 out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prog.mem_pure.1 out)
  have cfin : float64OneAddPow2Neg50.IsFin := trivial
  have none' : ∀ i, vals i = none → (raw i).1 = (float64Zero, float64Zero) ∧
      M.mul_rn (raw i).2 float64OneAddPow2Neg50 = float64Zero := by
    intro i h
    have r := hraw i
    simp only [h] at r
    rw [Prog.mem_pure.1 r]
    exact ⟨rfl, mul_rn_zero_left M cfin⟩
  have some' : ∀ i b, vals i = some b → ∃ m, m ∈ parts.torch_modulus (b.lo, b.ilo) ∧ (raw i).1 = (b.hi, b.ihi) ∧
      (raw i).2 = M.add_rn m b.rad := by
    intro i b h
    have r := hraw i
    simp only [h] at r
    obtain ⟨m, hm, e⟩ := Prog.mem_bind.1 r
    rw [Prog.mem_pure.1 e]
    exact ⟨m, hm, rfl, rfl⟩
  have zero_nn : NonNegOrInf float64Zero := nonNegOrInf_zero
  refine ⟨fun i => ?_, fun i hmid hrad => ?_, fun i h => none' i h, fun i b h hrad => ?_,
    fun i b h hmid hrad => ?_⟩
  all_goals dsimp only at *
  · cases h : vals i with
    | none => rw [(none' i h).2]; exact zero_nn
    | some b =>
      obtain ⟨m, hm, -, e⟩ := some' i b h
      rw [e]; exact (one_place M (encloses i b h) (floor i b h) hm).1
  · cases h : vals i with
    | none =>
      rw [missing i h, (none' i h).1, (none' i h).2]
      have e : ComplexF.val (float64Zero, float64Zero) = 0 := by
        apply Complex.ext <;> simp [ComplexF.val, float64Zero, Float64Val.val]
      rw [e]; simp [float64Zero, Float64Val.val]
    | some b =>
      obtain ⟨m, hm, e1, e2⟩ := some' i b h
      rw [e1] at hmid ⊢
      rw [e2] at hrad ⊢
      exact ((one_place M (encloses i b h) (floor i b h) hm).2 hrad).2.2.2.2 hmid.1 hmid.2
  · obtain ⟨m, hm, -, e⟩ := some' i b h
    rw [e] at hrad ⊢
    exact ((one_place M (encloses i b h) (floor i b h) hm).2 hrad).1
  · obtain ⟨m, hm, e1, e2⟩ := some' i b h
    rw [e1] at hmid
    rw [e2] at hrad
    have := (one_place M (encloses i b h) (floor i b h) hm).2 hrad
    exact ⟨hmid.1, hmid.2, this.2.1, this.2.2.1, this.2.2.2.1⟩

/-- The assumptions of `amplitudes.contract` can hold: one written place with a ball of radius `+∞`, one place that is
not written. -/
example : ∃ (vals : Bool → Option ComplexBall) (z : Bool → ℂ),
    (∀ i b, vals i = some b → EnclosesC b (z i)) ∧ (∀ i, vals i = none → z i = 0) ∧
    (∀ i b, vals i = some b → b.rad.IsFin → (2 : ℝ) ^ (-1000 : ℤ) ≤ b.rad.val) := by
  let U : ComplexBall := ⟨float64Zero, float64Zero, float64Zero, float64Zero, .posInf⟩
  refine ⟨fun i => if i then some U else none, fun _ => 0, ?_, fun _ _ => rfl, ?_⟩
  · rintro (_ | _) b h
    · simp at h
    · obtain rfl : U = b := by simpa using h
      exact EnclosesC.of_not_isFin 0 ⟨by simp [U], fun h => h.elim⟩ (fun h => h.elim)
  · rintro (_ | _) b h f
    · simp at h
    · obtain rfl : U = b := by simpa using h
      exact f.elim

/-! ## `synthesis`, lines 236-257 -/

/-- An entry of a real array of PyTorch, as a stored number. -/
def rv (x : NumOf .real) : Float64Val := x

/-- An entry of a complex array of PyTorch, as a stored complex number. -/
def cv (x : NumOf .complex) : ComplexF := x

/-- Line 244: `mult = 2 - (keys == 0).all(1)`: 1 for the key 0, else 2; the subtraction is exact. -/
def multOf {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) : Float64Val :=
  if keys k = 0 then float64One else float64Two

/-- The least and the largest of the numbers, and the number of values from the least to the largest (lines 241-242). -/
def least {K : ℕ} (a : Fin K → ℤ) : ℤ :=
  if h : (Finset.univ.image a).Nonempty then (Finset.univ.image a).min' h else 0

def most {K : ℕ} (a : Fin K → ℤ) : ℤ :=
  if h : (Finset.univ.image a).Nonempty then (Finset.univ.image a).max' h else 0

def spanOf {K : ℕ} (a : Fin K → ℤ) : ℕ := (most a - least a + 1).toNat

/-- Lines 245-247, `grid2`: zeros, and at (`i1`, `i2`, `fn`) the number `mid * mult` of the key `(i1, i2)`, if there is
such a key. Here `i1`, `i2` are the key values themselves (the program counts from the least one). `fn` numbers the
pairs (field, node). -/
noncomputable def grid_of {nf nn K : ℕ} (M : ArithModel) (mid : Fin nf → Fin nn → Fin K → ComplexF)
    (keys : Fin K → ℤ × ℤ) (i : ℤ × ℤ) (fn : Fin (nf * nn)) : ComplexF :=
  Function.extend keys
    (fun k => (M.mul_rn (multOf keys k) (mid (finProdFinEquiv.symm fn).1 (finProdFinEquiv.symm fn).2 k).1,
      M.mul_rn (multOf keys k) (mid (finProdFinEquiv.symm fn).1 (finProdFinEquiv.symm fn).2 k).2))
    (fun _ => (float64Zero, float64Zero)) i

/-- Line 248, the left factor: `grid2.view(-1, span2)`, row `(i1, fn)`. -/
noncomputable def leftA {nf nn K s1 s2 : ℕ} (M : ArithModel) (mid : Fin nf → Fin nn → Fin K → ComplexF)
    (keys : Fin K → ℤ × ℤ) (low1 low2 : ℤ) : Arr .complex (s1 * (nf * nn)) s2 :=
  fun r q => grid_of M mid keys (low1 + ((finProdFinEquiv.symm r).1 : ℕ), low2 + (q : ℕ)) (finProdFinEquiv.symm r).2

/-- Line 251-252: `cat([E.real, -E.imag], 1)`. -/
noncomputable def leftR {N1 s1 : ℕ} (tw : ℕ → ℤ → ℤ → ComplexF) (low1 : ℤ) : Arr .real N1 (s1 + s1) :=
  fun n1 => Fin.append (fun i : Fin s1 => (tw N1 (n1 : ℕ) (low1 + (i : ℕ))).1)
    (fun i : Fin s1 => (tw N1 (n1 : ℕ) (low1 + (i : ℕ))).2.neg)

/-- Line 252: `cat([half.real, half.imag], 0)`, with `half` viewed as `(span1, fields * nodes * N2)`. -/
noncomputable def rightR {F N2 s1 : ℕ} (half : Arr .complex (s1 * F) N2) : Arr .real (s1 + s1) (F * N2) :=
  fun q c => Fin.append
    (fun i : Fin s1 => (cv (half (finProdFinEquiv (i, (finProdFinEquiv.symm c).1)) (finProdFinEquiv.symm c).2)).1)
    (fun i : Fin s1 => (cv (half (finProdFinEquiv (i, (finProdFinEquiv.symm c).1)) (finProdFinEquiv.symm c).2)).2) q

/-- The body of `synthesis` for at least one key, lines 241-257. `low1`, `s1` are `low[0]` and `span1`. -/
noncomputable def synthesis_keys {nf nn K N1 N2 : ℕ} (M : ArithModel) (lastError : List Bool → Prog ℤ)
    (tw : ℕ → ℤ → ℤ → ComplexF) (mid : Fin nf → Fin nn → Fin K → ComplexF)
    (rad : Fin nf → Fin nn → Fin K → Float64Val) (keys : Fin K → ℤ × ℤ) (low1 low2 : ℤ) (s1 s2 : ℕ) :
    Prog ((Fin nf → Fin N1 → Fin nn → Fin N2 → Float64Val) × (Fin nf → Fin nn → Float64Val) ×
      (Fin nf → Fin nn → Float64Val)) := do
  let half ← product M lastError (leftA (s1 := s1) (s2 := s2) M mid keys low1 low2)
    (fun q n2 => tw N2 (low2 + (q : ℕ)) (n2 : ℕ) : Arr .complex s2 N2)
  let out ← product M lastError (leftR (N1 := N1) (s1 := s1) tw low1) (rightR half)
  let m ← Prog.each fun p : Fin nf × Fin nn => Prog.each fun k => parts.torch_modulus (mid p.1 p.2 k)
  let S ← Prog.each fun p : Fin nf × Fin nn =>
    Assume.torch.sum M fun k => M.mul_rn (m p k) (multOf keys k)
  let Sr ← Prog.each fun p : Fin nf × Fin nn =>
    Assume.torch.sum M fun k => M.mul_rn (rad p.1 p.2 k) (multOf keys k)
  let UP := M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))
  let c := M.mul_rn (M.mul_rn (lit M ((4 * s2 + 4 * s1 + 40 : ℕ) : ℝ)) (lit M (11 / 10))) (lit M u)
  let A0 := fun p => M.mul_rn (S p) UP
  let e := fun p => M.mul_rn (M.add_rn (Sr p) (M.mul_rn c (A0 p))) UP
  pure (fun f n1 nd n2 => rv (out n1 (finProdFinEquiv (finProdFinEquiv (f, nd), n2))),
    fun f nd => M.add_rn (A0 (f, nd)) (e (f, nd)), fun f nd => e (f, nd))

/-- `synthesis`, lines 236-257: `samples` (field, `n1`, node, `n2`), the size bound `A0 + e`, and the error `e`.
`tw N a b` is the entry of `twiddle(N, ·, ·)` for the numbers `a` and `b`. The two `@` are `product` of
`arith/fma_products.py`, which replaces that of PyTorch in this stage. -/
noncomputable def synthesis {nf nn K N1 N2 : ℕ} (M : ArithModel) (lastError : List Bool → Prog ℤ)
    (tw : ℕ → ℤ → ℤ → ComplexF) (mid : Fin nf → Fin nn → Fin K → ComplexF)
    (rad : Fin nf → Fin nn → Fin K → Float64Val) (keys : Fin K → ℤ × ℤ) :
    Prog ((Fin nf → Fin N1 → Fin nn → Fin N2 → Float64Val) × (Fin nf → Fin nn → Float64Val) ×
      (Fin nf → Fin nn → Float64Val)) :=
  if K = 0 then pure (fun _ _ _ _ => float64Zero, fun _ _ => float64Zero, fun _ _ => float64Zero)
  else synthesis_keys M lastError tw mid rad keys (least fun k => (keys k).1) (least fun k => (keys k).2)
    (spanOf fun k => (keys k).1) (spanOf fun k => (keys k).2)

/-! ### The exact numbers -/

/-- `e^{2 π i a / N}`. -/
noncomputable def root (N : ℕ) (a : ℤ) : ℂ := Complex.exp (((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I)

lemma norm_root (N : ℕ) (a : ℤ) : ‖root N a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- `f(2 π n1 / N1, 2 π n2 / N2) = Re ∑_h mult(h) z_h e^{i h·a}`. -/
noncomputable def synth_exact {K : ℕ} (keys : Fin K → ℤ × ℤ) (z : Fin K → ℂ) (N1 N2 : ℕ) (n1 n2 : ℤ) : ℝ :=
  (∑ k, root N1 (n1 * (keys k).1) * root N2 ((keys k).2 * n2) * (((multOf keys k).val : ℂ) * z k)).re

/-! ### Small facts -/

private lemma multOf_fin {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) : (multOf keys k).IsFin := by
  unfold multOf; split_ifs <;> trivial

private lemma multOf_val {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) :
    (multOf keys k).val = 1 ∨ (multOf keys k).val = 2 := by
  unfold multOf; split_ifs
  exacts [Or.inl val_float64One, Or.inr val_float64Two]

private lemma multOf_bounds {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) :
    1 ≤ (multOf keys k).val ∧ (multOf keys k).val ≤ 2 := by
  rcases multOf_val keys k with h | h <;> rw [h] <;> norm_num

private lemma multOf_nn {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) : NonNegOrInf (multOf keys k) :=
  nonNegOrInf_of_fin (multOf_fin keys k) (le_trans zero_le_one (multOf_bounds keys k).1)

/-- A stored number times 1 or 2 is not rounded. -/
private lemma unbounded_times {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) {a : Float64Val} (ha : a.IsFin) :
    IsFloat64Unbounded (a.val * (multOf keys k).val) := by
  rcases multOf_val keys k with h | h <;> rw [h]
  · rw [mul_one]; exact isFloat64Unbounded_val ha
  · obtain ⟨m, e, hm, he, eq⟩ := isFloat64Unbounded_val ha
    refine ⟨m, e + 1, hm, by omega, ?_⟩
    rw [eq, zpow_add₀ (two_ne_zero' ℝ), zpow_one]; ring

private lemma exact_right (M : ArithModel) {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) {a : Float64Val}
    (f : (M.mul_rn a (multOf keys k)).IsFin) :
    (M.mul_rn a (multOf keys k)).val = (multOf keys k).val * a.val := by
  rw [mul_rn_val M f, rn_of_unbounded M (unbounded_times keys k (mul_rn_isFin_args M f).1), mul_comm]

private lemma exact_left (M : ArithModel) {K : ℕ} (keys : Fin K → ℤ × ℤ) (k : Fin K) {a : Float64Val}
    (f : (M.mul_rn (multOf keys k) a).IsFin) :
    (M.mul_rn (multOf keys k) a).val = (multOf keys k).val * a.val := by
  rw [mul_rn_val M f, mul_comm (multOf keys k).val,
    rn_of_unbounded M (unbounded_times keys k (mul_rn_isFin_args M f).2)]

private lemma sum_zero (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val}
    (h : r ∈ Assume.torch.sum M x) (hx : ∀ i, x i = float64Zero) : r = float64Zero := by
  rcases h with h | ⟨-, rfl⟩
  swap
  · rfl
  obtain ⟨T, hp, rfl⟩ := h
  have leaves : ∀ v ∈ T.leafVals, v = float64Zero := fun v hv => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (hp.mem_iff.1 hv); exact hx i
  clear hp
  induction T with
  | leaf v => exact leaves v (by simp [NSOrbit.OutsideFactsV2.SumTree.leafVals])
  | add t1 t2 ih1 ih2 =>
    have h1 := ih1 fun v hv => leaves v (by simp [NSOrbit.OutsideFactsV2.SumTree.leafVals, hv])
    have h2 := ih2 fun v hv => leaves v (by simp [NSOrbit.OutsideFactsV2.SumTree.leafVals, hv])
    change M.add_rn (t1.evalRN M) (t2.evalRN M) = float64Zero
    rw [h1, h2, add_rn_zero_zero]

private lemma span_spec {K : ℕ} (a : Fin K → ℤ) (hK : 0 < K) (near : ∀ k l, a k - a l ≤ 200) :
    spanOf a ≤ 201 ∧ ∀ k, ∃ i : Fin (spanOf a), a k = least a + (i : ℕ) := by
  have ne : (Finset.univ.image a).Nonempty := ⟨a ⟨0, hK⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have lo : least a = (Finset.univ.image a).min' ne := dif_pos ne
  have hi : most a = (Finset.univ.image a).max' ne := dif_pos ne
  obtain ⟨p, -, hp⟩ := Finset.mem_image.1 ((Finset.univ.image a).min'_mem ne)
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 ((Finset.univ.image a).max'_mem ne)
  have width : most a - least a ≤ 200 := by
    rw [hi, lo, ← hp, ← hq]; exact near q p
  refine ⟨?_, fun k => ?_⟩
  · unfold spanOf; omega
  have h1 : least a ≤ a k := by
    rw [lo]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h2 : a k ≤ most a := by
    rw [hi]; exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨⟨(a k - least a).toNat, ?_⟩, ?_⟩
  · unfold spanOf; omega
  · change a k = least a + (((a k - least a).toNat : ℕ) : ℤ)
    omega

/-- A sum over the whole box of key values, of something that vanishes where there is no key, is a sum over the keys. -/
private lemma grid_sum {K s1 s2 : ℕ} {β γ : Type} [Zero β] [AddCommMonoid γ] (a : Fin K → Fin s1) (b : Fin K → Fin s2)
    (inj : Function.Injective fun k => (a k, b k)) (v : Fin K → β) (G : Fin s1 → Fin s2 → β)
    (on : ∀ k, G (a k) (b k) = v k) (off : ∀ i q, (∀ k, (a k, b k) ≠ (i, q)) → G i q = 0)
    (φ : Fin s1 → Fin s2 → β → γ) (zero : ∀ i q, φ i q 0 = 0) :
    ∑ i, ∑ q, φ i q (G i q) = ∑ k, φ (a k) (b k) (v k) := by
  classical
  refine (Fintype.sum_prod_type' fun i q => φ i q (G i q)).symm.trans ?_
  have sub : ∑ p ∈ Finset.univ.image (fun k => (a k, b k)), φ p.1 p.2 (G p.1 p.2) =
      ∑ p : Fin s1 × Fin s2, φ p.1 p.2 (G p.1 p.2) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    rw [off p.1 p.2 fun k h => hp (Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩), zero]
  rw [← sub, Finset.sum_image fun x _ y _ h => inj h]
  exact Finset.sum_congr rfl fun k _ => by rw [on]

private lemma two_dot (a b : ℂ) : |a.re * b.re| + |a.im * b.im| ≤ ‖a‖ * ‖b‖ ∧
    |a.re * b.im| + |a.im * b.re| ≤ ‖a‖ * ‖b‖ := by
  have key : ∀ x1 x2 y1 y2 : ℝ, |x1 * y1| + |x2 * y2| ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
    intro x1 x2 y1 y2
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [abs_mul, abs_mul, ← sq_abs x1, ← sq_abs x2, ← sq_abs y1, ← sq_abs y2]
    nlinarith [sq_nonneg (|x1| * |y2| - |x2| * |y1|)]
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    exact key _ _ _ _
  · rw [Complex.norm_eq_sqrt_sq_add_sq a, Complex.norm_eq_sqrt_sq_add_sq b, add_comm (b.re ^ 2)]
    exact key _ _ _ _

private lemma norm_two {w : ℂ} {b : ℝ} (re : |w.re| ≤ b) (im : |w.im| ≤ b) : ‖w‖ ≤ 1415 / 1000 * b := by
  have b0 : 0 ≤ b := le_trans (abs_nonneg _) re
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h1 : w.re ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) re 2
  have h2 : w.im ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) im 2
  nlinarith [sq_nonneg b]

private lemma gamma_le {n : ℕ} (hn : n ≤ 402) : 0 ≤ gamma n ∧ gamma n ≤ 1001 / 1000 * n * u := by
  have u0 := u_nonneg
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have n4 : (n : ℝ) ≤ 402 := by exact_mod_cast hn
  have nu : (n : ℝ) * u ≤ 1 / 10000 := by rw [hu]; linarith
  have den : 0 < 1 - (n : ℝ) * u := by linarith
  refine ⟨div_nonneg (mul_nonneg n0 u0) den.le, ?_⟩
  unfold gamma
  rw [div_le_iff₀ den]
  have h := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1001 / 1000 * (1 - (n : ℝ) * u) by linarith)
    (mul_nonneg n0 u0)
  linarith

/-! ### The entries of the two factors of the second product -/

private lemma leftR_1 {N1 s1 : ℕ} (tw : ℕ → ℤ → ℤ → ComplexF) (low1 : ℤ) (n1 : Fin N1) (i : Fin s1) :
    rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.castAdd s1 i)) = (tw N1 (n1 : ℕ) (low1 + (i : ℕ))).1 := by
  unfold rv leftR Fin.append; exact Fin.addCases_left i

private lemma leftR_2 {N1 s1 : ℕ} (tw : ℕ → ℤ → ℤ → ComplexF) (low1 : ℤ) (n1 : Fin N1) (i : Fin s1) :
    rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.natAdd s1 i)) = (tw N1 (n1 : ℕ) (low1 + (i : ℕ))).2.neg := by
  unfold rv leftR Fin.append; exact Fin.addCases_right i

private lemma rightR_1 {F N2 s1 : ℕ} (half : Arr .complex (s1 * F) N2) (c : Fin (F * N2)) (i : Fin s1) :
    rv (rightR half (Fin.castAdd s1 i) c) =
      (cv (half (finProdFinEquiv (i, (finProdFinEquiv.symm c).1)) (finProdFinEquiv.symm c).2)).1 := by
  unfold rv rightR Fin.append; exact Fin.addCases_left i

private lemma rightR_2 {F N2 s1 : ℕ} (half : Arr .complex (s1 * F) N2) (c : Fin (F * N2)) (i : Fin s1) :
    rv (rightR half (Fin.natAdd s1 i) c) =
      (cv (half (finProdFinEquiv (i, (finProdFinEquiv.symm c).1)) (finProdFinEquiv.symm c).2)).2 := by
  unfold rv rightR Fin.append; exact Fin.addCases_right i

/-! ### The two matrix products in exact numbers -/

/-- The error of the two products with the bounds of `product`, for one field and node and one sample point. `G` are the
numbers of `grid2`, `T` and `E` the table entries, `ω` the exact roots, `h` the entries of `half`, `g` the sample. -/
private lemma two_stage {s1 s2 : ℕ} (hs1 : s1 ≤ 201) (hs2 : s2 ≤ 201) (G : Fin s1 → Fin s2 → ℂ) (T ω2 : Fin s2 → ℂ)
    (E ω1 h : Fin s1 → ℂ) (g : ℝ) (hT : ∀ q, ‖T q - ω2 q‖ ≤ 2 * u) (hω2 : ∀ q, ‖ω2 q‖ = 1)
    (hE : ∀ i, ‖E i - ω1 i‖ ≤ 2 * u) (hω1 : ∀ i, ‖ω1 i‖ = 1)
    (half_re : ∀ i, |(h i).re - (∑ q, G i q * T q).re| ≤
      gamma (2 * s2) * (∑ q, ‖G i q‖ * ‖T q‖) + 4 * s2 * etaMin)
    (half_im : ∀ i, |(h i).im - (∑ q, G i q * T q).im| ≤
      gamma (2 * s2) * (∑ q, ‖G i q‖ * ‖T q‖) + 4 * s2 * etaMin)
    (real_err : |g - (∑ i, E i * h i).re| ≤ gamma (s1 + s1) * (∑ i, ‖E i‖ * ‖h i‖) + 4 * s1 * etaMin) :
    |g - (∑ i, ∑ q, ω1 i * ω2 q * G i q).re| ≤
      (3 * s2 + 22 / 10 * s1 + 5) * u * (∑ i, ∑ q, ‖G i q‖) + 300000 * etaMin := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  have s1r : (s1 : ℝ) ≤ 201 := by exact_mod_cast hs1
  have s2r : (s2 : ℝ) ≤ 201 := by exact_mod_cast hs2
  have s10 : (0 : ℝ) ≤ s1 := Nat.cast_nonneg _
  have s20 : (0 : ℝ) ≤ s2 := Nat.cast_nonneg _
  obtain ⟨g20, g2⟩ := gamma_le (show 2 * s2 ≤ 402 by omega)
  obtain ⟨g10, g1⟩ := gamma_le (show s1 + s1 ≤ 402 by omega)
  push_cast at g1 g2
  set γ2 := gamma (2 * s2) with hγ2
  set γ1 := gamma (s1 + s1) with hγ1
  set L : Fin s1 → ℝ := fun i => ∑ q, ‖G i q‖ with hL
  have L0 : ∀ i, 0 ≤ L i := fun i => Finset.sum_nonneg fun q _ => norm_nonneg _
  set α1 : ℝ := 1415 / 1000 * γ2 * (1 + 2 * u) + 2 * u with hα
  set β1 : ℝ := 1415 / 1000 * (4 * s2 * etaMin) with hβ
  set H : Fin s1 → ℂ := fun i => ∑ q, ω2 q * G i q with hH
  have nT : ∀ q, ‖T q‖ ≤ 1 + 2 * u := fun q => by
    have t := norm_le_norm_add_norm_sub' (T q) (ω2 q)
    rw [hω2] at t; linarith [hT q]
  have nE : ∀ i, ‖E i‖ ≤ 1 + 2 * u := fun i => by
    have t := norm_le_norm_add_norm_sub' (E i) (ω1 i)
    rw [hω1] at t; linarith [hE i]
  have half : ∀ i, ‖h i - H i‖ ≤ α1 * L i + β1 := by
    intro i
    have sizes : ∑ q, ‖G i q‖ * ‖T q‖ ≤ (1 + 2 * u) * L i := by
      rw [hL, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [mul_comm (1 + 2 * u)]
      exact mul_le_mul_of_nonneg_left (nT q) (norm_nonneg _)
    have bound : γ2 * (∑ q, ‖G i q‖ * ‖T q‖) + 4 * s2 * etaMin ≤ γ2 * ((1 + 2 * u) * L i) + 4 * s2 * etaMin := by
      have := mul_le_mul_of_nonneg_left sizes g20
      linarith
    have first : ‖h i - ∑ q, G i q * T q‖ ≤ 1415 / 1000 * (γ2 * ((1 + 2 * u) * L i) + 4 * s2 * etaMin) := by
      refine norm_two ?_ ?_
      · rw [Complex.sub_re]; exact (half_re i).trans bound
      · rw [Complex.sub_im]; exact (half_im i).trans bound
    have second : ‖(∑ q, G i q * T q) - H i‖ ≤ 2 * u * L i := by
      rw [hH, hL]
      simp only
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      have e : G i q * T q - ω2 q * G i q = G i q * (T q - ω2 q) := by ring
      rw [e, norm_mul, mul_comm (2 * u)]
      exact mul_le_mul_of_nonneg_left (hT q) (norm_nonneg _)
    have t := norm_sub_le_norm_sub_add_norm_sub (h i) (∑ q, G i q * T q) (H i)
    have e : α1 * L i + β1 = 1415 / 1000 * (γ2 * ((1 + 2 * u) * L i) + 4 * s2 * etaMin) + 2 * u * L i := by
      rw [hα, hβ]; ring
    rw [e]; linarith
  have nH : ∀ i, ‖H i‖ ≤ L i := fun i => by
    change ‖∑ q, ω2 q * G i q‖ ≤ ∑ q, ‖G i q‖
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_))
    rw [norm_mul, hω2, one_mul]
  have nh : ∀ i, ‖h i‖ ≤ (1 + α1) * L i + β1 := fun i => by
    have t := norm_le_norm_add_norm_sub' (h i) (H i)
    have := nH i; have := half i
    linarith
  have goal_sum : ∑ i, ∑ q, ω1 i * ω2 q * G i q = ∑ i, ω1 i * H i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH]; simp only
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  set Sh := ∑ i, ‖h i‖ with hSh
  set Sd := ∑ i, ‖h i - H i‖ with hSd
  set SL := ∑ i, L i with hSL
  have Sh0 : 0 ≤ Sh := Finset.sum_nonneg fun i _ => norm_nonneg _
  have SL0 : 0 ≤ SL := Finset.sum_nonneg fun i _ => L0 i
  have sizes : ∑ i, ‖E i‖ * ‖h i‖ ≤ (1 + 2 * u) * Sh := by
    rw [hSh, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (nE i) (norm_nonneg _)
  have roots : |(∑ i, E i * h i).re - (∑ i, ω1 i * H i).re| ≤ 2 * u * Sh + Sd := by
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [hSh, hSd, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have e : E i * h i - ω1 i * H i = (E i - ω1 i) * h i + ω1 i * (h i - H i) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hE i) (norm_nonneg _)
    · rw [norm_mul, hω1, one_mul]
  have Sh_le : Sh ≤ (1 + α1) * SL + s1 * β1 := by
    have t : Sh ≤ ∑ i, ((1 + α1) * L i + β1) := Finset.sum_le_sum fun i _ => nh i
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at t
  have Sd_le : Sd ≤ α1 * SL + s1 * β1 := by
    have t : Sd ≤ ∑ i, (α1 * L i + β1) := Finset.sum_le_sum fun i _ => half i
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at t
  set γ' : ℝ := γ1 * (1 + 2 * u) + 2 * u with hγ'
  have γ'0 : 0 ≤ γ' := by positivity
  have total : |g - (∑ i, ω1 i * H i).re| ≤ γ' * Sh + Sd + 4 * s1 * etaMin := by
    have t := abs_sub_le g (∑ i, E i * h i).re (∑ i, ω1 i * H i).re
    have := mul_le_mul_of_nonneg_left sizes g10
    have e : γ' * Sh = γ1 * ((1 + 2 * u) * Sh) + 2 * u * Sh := by rw [hγ']; ring
    linarith
  have γ2u : γ2 ≤ 2003 / 1000 * s2 * u := by
    have := mul_nonneg s20 u0; linarith
  have γ1u : γ1 ≤ 2003 / 1000 * s1 * u := by
    have := mul_nonneg s10 u0; linarith
  have α0 : 0 ≤ α1 := by positivity
  have αu : α1 ≤ (29 / 10 * s2 + 2) * u := by
    have a : 1415 / 1000 * γ2 * (1 + 2 * u) ≤ 1415 / 1000 * (2003 / 1000 * s2 * u) * (1 + 2 * u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left γ2u (by norm_num)) (by positivity)
    have c : 1415 / 1000 * (2003 / 1000) * (1 + 2 * u) ≤ (29 / 10 : ℝ) := by rw [hu]; norm_num
    have b := mul_le_mul_of_nonneg_right c (mul_nonneg s20 u0)
    rw [hα]; linarith
  have γ'u : γ' ≤ (21 / 10 * s1 + 2) * u := by
    have a : γ1 * (1 + 2 * u) ≤ 2003 / 1000 * s1 * u * (1 + 2 * u) :=
      mul_le_mul_of_nonneg_right γ1u (by positivity)
    have c : 2003 / 1000 * (1 + 2 * u) ≤ (21 / 10 : ℝ) := by rw [hu]; norm_num
    have b := mul_le_mul_of_nonneg_right c (mul_nonneg s10 u0)
    rw [hγ']; linarith
  have αsmall : α1 ≤ 1 / 1000000 := by
    refine αu.trans ?_
    rw [hu]; linarith
  have γ'small : γ' ≤ 1 / 1000 := by
    refine γ'u.trans ?_
    rw [hu]; linarith
  have rel : γ' * (1 + α1) + α1 ≤ (3 * s2 + 22 / 10 * s1 + 5) * u := by
    have a : γ' * (1 + α1) ≤ (21 / 10 * s1 + 2) * u * (1 + 1 / 1000000) :=
      mul_le_mul γ'u (by linarith) (by linarith) (by positivity)
    have := mul_nonneg s10 u0; have := mul_nonneg s20 u0
    linarith
  have abs_part : (1 + γ') * (s1 * β1) + 4 * s1 * etaMin ≤ 300000 * etaMin := by
    have b0 : 0 ≤ β1 := by positivity
    have b1 : β1 ≤ 1138 * etaMin := by
      rw [hβ]
      have := mul_le_mul_of_nonneg_right s2r e0
      linarith
    have sb : (s1 : ℝ) * β1 ≤ 201 * (1138 * etaMin) := mul_le_mul s1r b1 b0 (by norm_num)
    have gg : (1 + γ') * (s1 * β1) ≤ (1001 / 1000) * (201 * (1138 * etaMin)) :=
      mul_le_mul (by linarith) sb (mul_nonneg s10 b0) (by norm_num)
    have := mul_le_mul_of_nonneg_right s1r e0
    linarith
  rw [goal_sum]
  have a := mul_le_mul_of_nonneg_left Sh_le γ'0
  have b := mul_le_mul_of_nonneg_right rel SL0
  linarith

/-! ### The two bounds `A0` and `e` -/

private structure Facts {K : ℕ} (M : ArithModel) (keys : Fin K → ℤ × ℤ) (mid : Fin K → ComplexF)
    (rad : Fin K → Float64Val) (A0 e : Float64Val) (κ : ℝ) : Prop where
  mid_fin : ∀ k, (mid k).IsFin
  rad_fin : ∀ k, (rad k).IsFin
  A0_fin : A0.IsFin
  nonzero : (∃ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ (rad k).val) →
    (1 + 100000 * u) * ((∑ k, (multOf keys k).val * (rad k).val) +
      κ * u * (∑ k, (multOf keys k).val * ‖(mid k).val‖) + 300000 * etaMin) ≤ e.val ∧
    (1 + 400000 * u) * (∑ k, (multOf keys k).val * ‖(mid k).val‖) - 20000 * etaMin ≤ A0.val ∧
    (2 : ℝ) ^ (-1001 : ℤ) ≤ e.val
  zero : (∀ k, mid k = (float64Zero, float64Zero) ∧ rad k = float64Zero) → A0.val = 0 ∧ e.val = 0

private lemma bounds {K s1 s2 : ℕ} (M : ArithModel) (keys : Fin K → ℤ × ℤ) {mid : Fin K → ComplexF}
    {rad : Fin K → Float64Val} (rad_nn : ∀ k, NonNegOrInf (rad k)) {m : Fin K → Float64Val}
    (hm : ∀ k, m k ∈ parts.torch_modulus (mid k)) {S Sr : Float64Val}
    (hS : S ∈ Assume.torch.sum M fun k => M.mul_rn (m k) (multOf keys k))
    (hSr : Sr ∈ Assume.torch.sum M fun k => M.mul_rn (rad k) (multOf keys k))
    (hK : K ≤ 2000) (hs1 : s1 ≤ 201) (hs2 : s2 ≤ 201) :
    let UP := M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))
    let c := M.mul_rn (M.mul_rn (lit M ((4 * s2 + 4 * s1 + 40 : ℕ) : ℝ)) (lit M (11 / 10))) (lit M u)
    let A0 := M.mul_rn S UP
    let e := M.mul_rn (M.add_rn Sr (M.mul_rn c A0)) UP
    NonNegOrInf e ∧ NonNegOrInf (M.add_rn A0 e) ∧
      (e.IsFin → Facts M keys mid rad A0 e (3 * s2 + 22 / 10 * s1 + 5)) := by
  intro UP c A0 e
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  have big : ∀ x : ℝ, 0 ≤ x → x ≤ 2000 → |x| ≤ omegaMax := fun x x0 x1 => by
    rw [abs_of_nonneg x0]
    exact x1.trans (le_trans (by norm_num) ((two_zpow_le_omegaMax (show (11 : ℤ) ≤ 1023 by norm_num))))
  -- the constants
  have one_lit := lit_val M (x := 1) (big _ zero_le_one (by norm_num))
  have g9 := lit_val M (x := 1 / 10 ^ 9) (big _ (by positivity) (by norm_num))
  have g9nn : 0 ≤ M.rn (1 / 10 ^ 9) := rn_nonneg M (by positivity)
  have g9low : (1 - u) * (1 / 10 ^ 9) ≤ M.rn (1 / 10 ^ 9) := by
    refine rn_ge_of_normal M ?_
    have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
    exact h1.trans (by norm_num)
  have UP_nn : NonNegOrInf UP := nonNegOrInf_add_rn M
    (nonNegOrInf_of_fin one_lit.1 (by rw [one_lit.2, rn_one]; norm_num))
    (nonNegOrInf_of_fin g9.1 (by rw [g9.2]; exact g9nn))
  have UP_low : UP.IsFin → 1 + 10 ^ 6 * u ≤ UP.val := by
    intro f
    change 1 + 10 ^ 6 * u ≤ (M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))).val
    rw [add_rn_val M f, one_lit.2, g9.2, rn_one]
    have h := rn_ge_of_normal M (x := 1 + M.rn (1 / 10 ^ 9))
      (le_trans (le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num))
        (le_add_of_nonneg_right g9nn))
    refine le_trans ?_ h
    have cc : 1 + 10 ^ 6 * u ≤ (1 - u) * (1 + (1 - u) * (1 / 10 ^ 9)) := by rw [u_eq]; norm_num
    exact cc.trans (mul_le_mul_of_nonneg_left (by linarith) one_sub_u_nonneg)
  set n : ℕ := 4 * s2 + 4 * s1 + 40 with hn
  have n40 : (40 : ℝ) ≤ n := by exact_mod_cast (show 40 ≤ n by omega)
  have n17 : (n : ℝ) ≤ 1648 := by exact_mod_cast (show n ≤ 1648 by omega)
  have nlit := lit_val M (x := (n : ℝ)) (big _ (Nat.cast_nonneg _) (n17.trans (by norm_num)))
  have nval : (lit M (n : ℝ)).val = n := by
    rw [nlit.2, rn_of_isFloat64 M (isFloat64_natCast (le_trans (show n ≤ 1648 by omega) (by norm_num)))]
  have llit := lit_val M (x := 11 / 10) (big _ (by positivity) (by norm_num))
  have l1 : (1 - u) * (11 / 10) ≤ M.rn (11 / 10) := by
    refine rn_ge_of_normal M ?_
    exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) (by norm_num)
  have l2 : M.rn (11 / 10) ≤ 2 := rn_le_of_le M (isFloat64_two.1) (by norm_num)
  have l0 : 0 ≤ M.rn (11 / 10) := rn_nonneg M (by positivity)
  have uf : IsFloat64 u := by
    rw [u_eq]; exact isFloat64_zpow (by norm_num) (by norm_num)
  have ulit := lit_val M (x := u) (big _ u0 (by rw [hu]; norm_num))
  have uval : (lit M u).val = u := by rw [ulit.2, rn_of_isFloat64 M uf]
  set nl := M.mul_rn (lit M (n : ℝ)) (lit M (11 / 10)) with hnl
  have nl_bound : (n : ℝ) * M.rn (11 / 10) ≤ 4096 := by
    have := mul_le_mul n17 l2 l0 (by norm_num)
    linarith
  have f12 : IsFloat64 ((2 : ℝ) ^ (12 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have nl0 : 0 ≤ (n : ℝ) * M.rn (11 / 10) := mul_nonneg (Nat.cast_nonneg _) l0
  have rn_nl : |M.rn ((n : ℝ) * M.rn (11 / 10))| ≤ 4096 := by
    rw [abs_of_nonneg (rn_nonneg M nl0)]
    exact rn_le_of_le M f12.1 (nl_bound.trans (by norm_num)) |>.trans (by norm_num)
  have nl_fin : nl.IsFin := by
    rw [hnl, mul_rn_isFin_iff]
    refine ⟨nlit.1, llit.1, ?_⟩
    rw [nval, llit.2]
    exact rn_nl.trans (le_trans (by norm_num) (two_zpow_le_omegaMax (show (12 : ℤ) ≤ 1023 by norm_num)))
  have nl_val : nl.val = M.rn ((n : ℝ) * M.rn (11 / 10)) := by
    have f : (M.mul_rn (lit M (n : ℝ)) (lit M (11 / 10))).IsFin := nl_fin
    change (M.mul_rn (lit M (n : ℝ)) (lit M (11 / 10))).val = _
    rw [mul_rn_val M f, nval, llit.2]
  have nl_low : (1 - u) * ((n : ℝ) * ((1 - u) * (11 / 10))) ≤ nl.val := by
    rw [nl_val]
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ (n : ℝ) * M.rn (11 / 10) := by
      refine le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ 0 by norm_num)) ?_
      rw [zpow_zero]
      have := mul_le_mul n40 l1 (mul_nonneg one_sub_u_nonneg (by norm_num)) (Nat.cast_nonneg _)
      refine le_trans ?_ this
      rw [hu]; norm_num
    refine le_trans ?_ (rn_ge_of_normal M normal)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1 (Nat.cast_nonneg _)) one_sub_u_nonneg
  have nl_hi : nl.val ≤ 4096 := by rw [nl_val]; exact le_trans (le_abs_self _) rn_nl
  have nl40 : 40 ≤ nl.val := by
    refine le_trans ?_ nl_low
    have := mul_le_mul_of_nonneg_right n40 (show 0 ≤ (1 - u) * (11 / 10) from mul_nonneg one_sub_u_nonneg (by norm_num))
    have := mul_le_mul_of_nonneg_left this one_sub_u_nonneg
    refine le_trans ?_ this
    rw [hu]; norm_num
  have nlu0 : 0 ≤ nl.val * u := mul_nonneg (le_trans (by norm_num) nl40) u0
  have f41 : IsFloat64 ((2 : ℝ) ^ (-41 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  have nlu : nl.val * u ≤ (2 : ℝ) ^ (-41 : ℤ) := by
    have := mul_le_mul_of_nonneg_right nl_hi u0
    refine this.trans (le_of_eq ?_)
    rw [u_eq]; norm_num
  have c_rn : |M.rn (nl.val * u)| ≤ (2 : ℝ) ^ (-41 : ℤ) := by
    rw [abs_of_nonneg (rn_nonneg M nlu0)]; exact rn_le_of_le M f41.1 nlu
  have c_fin : c.IsFin := by
    change (M.mul_rn nl (lit M u)).IsFin
    rw [mul_rn_isFin_iff]
    refine ⟨nl_fin, ulit.1, ?_⟩
    rw [uval]; exact c_rn.trans (two_zpow_le_omegaMax (by norm_num))
  have c_val : c.val = M.rn (nl.val * u) := by
    change (M.mul_rn nl (lit M u)).val = _
    rw [mul_rn_val M c_fin, uval]
  have c0 : 0 ≤ c.val := c_val ▸ rn_nonneg M nlu0
  have c_hi : c.val ≤ (2 : ℝ) ^ (-41 : ℤ) := c_val ▸ (le_abs_self _).trans c_rn
  have c_low : (43 / 10 * ((s1 : ℝ) + s2) + 43) * u ≤ c.val := by
    have normal : (2 : ℝ) ^ (-1022 : ℤ) ≤ nl.val * u := by
      have h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 40 * u := by
        have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ one_le_two (by norm_num)
        rw [u_eq]
        exact h2.trans (le_mul_of_one_le_left (zpow_nonneg zero_le_two _) (by norm_num))
      exact h1.trans (mul_le_mul_of_nonneg_right nl40 u0)
    rw [c_val]
    refine le_trans ?_ (rn_ge_of_normal M normal)
    have a := mul_le_mul_of_nonneg_right nl_low u0
    have b := mul_le_mul_of_nonneg_left a one_sub_u_nonneg
    refine le_trans ?_ b
    have k : (108 / 100 : ℝ) ≤ (1 - u) * ((1 - u) * ((1 - u) * (11 / 10))) := by rw [u_eq]; norm_num
    have nn : (n : ℝ) = 4 * s2 + 4 * s1 + 40 := by rw [hn]; push_cast; ring
    have s10 : (0 : ℝ) ≤ s1 := Nat.cast_nonneg _
    have s20 : (0 : ℝ) ≤ s2 := Nat.cast_nonneg _
    have h := mul_le_mul_of_nonneg_right k (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) u0)
    have left : (43 / 10 * ((s1 : ℝ) + s2) + 43) * u ≤ 108 / 100 * ((n : ℝ) * u) := by
      rw [nn]
      have := mul_nonneg s10 u0; have := mul_nonneg s20 u0
      linarith
    exact left.trans (h.trans (le_of_eq (by ring)))
  -- signs
  have m_nn : ∀ k, NonNegOrInf (m k) := fun k => (hm k).1
  have t_nn : ∀ k, NonNegOrInf (M.mul_rn (m k) (multOf keys k)) :=
    fun k => nonNegOrInf_mul_rn M (m_nn k) (multOf_nn keys k)
  have r_nn : ∀ k, NonNegOrInf (M.mul_rn (rad k) (multOf keys k)) :=
    fun k => nonNegOrInf_mul_rn M (rad_nn k) (multOf_nn keys k)
  have S_low := Assume.torch.sum_lower M hS t_nn
  have Sr_low := Assume.torch.sum_lower M hSr r_nn
  have c_nn : NonNegOrInf c := nonNegOrInf_of_fin c_fin c0
  have A0_nn : NonNegOrInf A0 := nonNegOrInf_mul_rn M S_low.1 UP_nn
  have s_nn : NonNegOrInf (M.add_rn Sr (M.mul_rn c A0)) :=
    nonNegOrInf_add_rn M Sr_low.1 (nonNegOrInf_mul_rn M c_nn A0_nn)
  have e_nn : NonNegOrInf e := nonNegOrInf_mul_rn M s_nn UP_nn
  refine ⟨e_nn, nonNegOrInf_add_rn M A0_nn e_nn, fun efin => ?_⟩
  obtain ⟨sfin, UPfin⟩ := mul_rn_isFin_args M efin
  obtain ⟨Srfin, cAfin⟩ := add_rn_isFin_args M sfin
  have A0fin : A0.IsFin := (mul_rn_isFin_args M cAfin).2
  have Sfin : S.IsFin := (mul_rn_isFin_args M A0fin).1
  obtain ⟨tfin, Sge⟩ := S_low.2 Sfin
  obtain ⟨rfin', Srge⟩ := Sr_low.2 Srfin
  have mfin : ∀ k, (m k).IsFin := fun k => (mul_rn_isFin_args M (tfin k)).1
  have midfin : ∀ k, (mid k).IsFin := fun k => ((hm k).2 (mfin k)).1
  have radfin : ∀ k, (rad k).IsFin := fun k => (mul_rn_isFin_args M (rfin' k)).1
  have up := UP_low UPfin
  have A0v : A0.val = M.rn (S.val * UP.val) := mul_rn_val M A0fin
  have S0 : 0 ≤ S.val := S_low.1.2 Sfin
  have Sr0 : 0 ≤ Sr.val := Sr_low.1.2 Srfin
  refine ⟨midfin, radfin, A0fin, fun ⟨k0, hk0⟩ => ?_, fun hz => ?_⟩
  swap
  · have tz : ∀ k, M.mul_rn (m k) (multOf keys k) = float64Zero := by
      intro k
      have mv : (m k).val = 0 := by
        refine ((hm k).2 (mfin k)).2.1 ?_
        rw [(hz k).1]
        apply Complex.ext <;> simp [ComplexF.val, float64Zero, Float64Val.val]
      have : m k = float64Zero := eq_of_isFin_val (mfin k) isFin_float64Zero (mv.trans val_float64Zero.symm)
      rw [this, mul_rn_zero_left M (multOf_fin keys k)]
    have rz : ∀ k, M.mul_rn (rad k) (multOf keys k) = float64Zero := fun k => by
      rw [(hz k).2, mul_rn_zero_left M (multOf_fin keys k)]
    have Sz := sum_zero M hS tz
    have Srz := sum_zero M hSr rz
    have A0z : A0.val = 0 := by rw [A0v, Sz, val_float64Zero, zero_mul, rn_zero]
    have cAz : (M.mul_rn c A0).val = 0 := by rw [mul_rn_val M cAfin, A0z, mul_zero, rn_zero]
    have sz : (M.add_rn Sr (M.mul_rn c A0)).val = 0 := by
      rw [add_rn_val M sfin, Srz, val_float64Zero, cAz, add_zero, rn_zero]
    exact ⟨A0z, by
      change (M.mul_rn (M.add_rn Sr (M.mul_rn c A0)) UP).val = 0
      rw [mul_rn_val M efin, sz, zero_mul, rn_zero]⟩
  set R := ∑ k, (multOf keys k).val * (rad k).val with hR
  set Mn := ∑ k, (multOf keys k).val * ‖(mid k).val‖ with hMn
  have r0 : ∀ k, 0 ≤ (rad k).val := fun k => (rad_nn k).2 (radfin k)
  have m1 : ∀ k, 0 ≤ (multOf keys k).val := fun k => le_trans zero_le_one (multOf_bounds keys k).1
  have R0 : 0 ≤ R := Finset.sum_nonneg fun k _ => mul_nonneg (m1 k) (r0 k)
  have Mn0 : 0 ≤ Mn := Finset.sum_nonneg fun k _ => mul_nonneg (m1 k) (norm_nonneg _)
  have Rk : (2 : ℝ) ^ (-1000 : ℤ) ≤ R := by
    refine hk0.trans (le_trans ?_ (Finset.single_le_sum (fun k _ => mul_nonneg (m1 k) (r0 k)) (Finset.mem_univ k0)))
    exact le_mul_of_one_le_left (r0 k0) (multOf_bounds keys k0).1
  have pow : 1 - 2000 * u ≤ (1 - u) ^ (K - 1) := by
    refine le_trans ?_ (bernoulli_one_sub_u (K - 1))
    have : ((K - 1 : ℕ) : ℝ) ≤ 2000 := by exact_mod_cast (show K - 1 ≤ 2000 by omega)
    have := mul_le_mul_of_nonneg_right this u0
    linarith
  have pow0 : 0 ≤ 1 - 2000 * u := by rw [hu]; norm_num
  -- the sum of the moduli
  have S_ge : (1 - 2005 * u) * Mn - 12000 * etaMin ≤ S.val := by
    have term : ∀ k, (1 - (5 * u + 4 * u ^ 2)) * ((multOf keys k).val * ‖(mid k).val‖) - 6 * etaMin ≤
        (M.mul_rn (m k) (multOf keys k)).val := by
      intro k
      rw [exact_right M keys k (tfin k)]
      obtain ⟨-, -, hi, lo⟩ := (hm k).2 (mfin k)
      have n0 : 0 ≤ ‖(mid k).val‖ := norm_nonneg _
      have mlow : (1 - (5 * u + 4 * u ^ 2)) * ‖(mid k).val‖ - 3 * etaMin ≤ (m k).val := by
        rcases le_or_gt ((2 : ℝ) ^ (-1022 : ℤ)) ‖(mid k).val‖ with h | h
        · have := (abs_le.1 (hi h)).1
          linarith
        · have := (abs_le.1 (lo h)).1
          have : 0 ≤ (5 * u + 4 * u ^ 2) * ‖(mid k).val‖ := mul_nonneg
            (add_nonneg (mul_nonneg (by norm_num) u0) (mul_nonneg (by norm_num) (sq_nonneg u))) n0
          linarith
      have a := mul_le_mul_of_nonneg_left mlow (m1 k)
      have b := mul_le_mul_of_nonneg_right (multOf_bounds keys k).2 e0
      linarith
    have sum : (1 - (5 * u + 4 * u ^ 2)) * Mn - 12000 * etaMin ≤ ∑ k, (M.mul_rn (m k) (multOf keys k)).val := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun k _ => term k
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      have K2 : (K : ℝ) ≤ 2000 := by exact_mod_cast hK
      have := mul_le_mul_of_nonneg_right K2 (show 0 ≤ 6 * etaMin from mul_nonneg (by norm_num) e0)
      rw [← hMn] at h
      linarith
    have sum0 : 0 ≤ ∑ k, (M.mul_rn (m k) (multOf keys k)).val :=
      Finset.sum_nonneg fun k _ => (t_nn k).2 (tfin k)
    have a := (mul_le_mul_of_nonneg_right pow sum0).trans Sge
    have b := mul_le_mul_of_nonneg_left sum pow0
    have k1 : 1 - 2005 * u ≤ (1 - 2000 * u) * (1 - (5 * u + 4 * u ^ 2)) := by rw [u_eq]; norm_num
    have c1 := mul_le_mul_of_nonneg_right k1 Mn0
    have c2 : (1 - 2000 * u) * (12000 * etaMin) ≤ 12000 * etaMin :=
      mul_le_of_le_one_left (mul_nonneg (by norm_num) e0) (by linarith)
    linarith
  -- the sum of the radii
  have Sr_ge : (1 - 2000 * u) * R ≤ Sr.val := by
    have eq : ∑ k, (M.mul_rn (rad k) (multOf keys k)).val = R :=
      Finset.sum_congr rfl fun k _ => exact_right M keys k (rfin' k)
    rw [eq] at Srge
    exact (mul_le_mul_of_nonneg_right pow R0).trans Srge
  have A0_ge : (1 + 800000 * u) * Mn - 13000 * etaMin ≤ A0.val := by
    have prod0 : 0 ≤ S.val * UP.val := mul_nonneg S0 (UP_nn.2 UPfin)
    have h1 : (1 - u) * (S.val * UP.val) - etaMin / 2 ≤ A0.val := A0v ▸ rn_ge M prod0
    have h2 : (1 + 900000 * u) * S.val ≤ (1 - u) * (S.val * UP.val) := by
      have k : 1 + 900000 * u ≤ (1 - u) * (1 + 10 ^ 6 * u) := by rw [u_eq]; norm_num
      have a := mul_le_mul_of_nonneg_left up (mul_nonneg one_sub_u_nonneg S0)
      have b := mul_le_mul_of_nonneg_right k S0
      linarith
    have h3 := mul_le_mul_of_nonneg_left S_ge (show 0 ≤ 1 + 900000 * u by positivity)
    have k1 : 1 + 800000 * u ≤ (1 + 900000 * u) * (1 - 2005 * u) := by rw [u_eq]; norm_num
    have c1 := mul_le_mul_of_nonneg_right k1 Mn0
    have k2 : (1 + 900000 * u) * 12000 ≤ 12001 := by rw [u_eq]; norm_num
    have c2 := mul_le_mul_of_nonneg_right k2 e0
    linarith
  have A00 : 0 ≤ A0.val := A0_nn.2 A0fin
  have P_ge : (1 - u) * (c.val * Mn) - etaMin ≤ (M.mul_rn c A0).val := by
    have prod0 : 0 ≤ c.val * A0.val := mul_nonneg c0 A00
    have h1 : (1 - u) * (c.val * A0.val) - etaMin / 2 ≤ (M.mul_rn c A0).val := by
      rw [mul_rn_val M cAfin]; exact rn_ge M prod0
    have h2 : c.val * Mn - etaMin / 2 ≤ c.val * A0.val := by
      have a : c.val * (Mn - 13000 * etaMin) ≤ c.val * A0.val := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ A0_ge) c0
        have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 800000 by norm_num) u0) Mn0
        linarith
      have b : c.val * (13000 * etaMin) ≤ etaMin / 2 := by
        have k : (2 : ℝ) ^ (-41 : ℤ) * 13000 ≤ 1 / 2 := by norm_num
        calc c.val * (13000 * etaMin) ≤ (2 : ℝ) ^ (-41 : ℤ) * (13000 * etaMin) :=
              mul_le_mul_of_nonneg_right c_hi (mul_nonneg (by norm_num) e0)
          _ = ((2 : ℝ) ^ (-41 : ℤ) * 13000) * etaMin := (mul_assoc _ _ _).symm
          _ ≤ (1 / 2) * etaMin := mul_le_mul_of_nonneg_right k e0
          _ = etaMin / 2 := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 one_sub_u_nonneg
    have h4 : (1 - u) * (etaMin / 2) ≤ etaMin / 2 :=
      mul_le_of_le_one_left (by linarith) one_sub_u_le_one
    linarith
  have P0 : 0 ≤ (M.mul_rn c A0).val := (nonNegOrInf_mul_rn M c_nn A0_nn).2 cAfin
  have s_ge : (1 - u) * (Sr.val + (M.mul_rn c A0).val) ≤ (M.add_rn Sr (M.mul_rn c A0)).val :=
    one_sub_mul_le_add_rn M sfin (add_nonneg Sr0 P0)
  have s0 : 0 ≤ (M.add_rn Sr (M.mul_rn c A0)).val := s_nn.2 sfin
  have e_ge : (1 + 700000 * u) * (R + c.val * Mn) - 3 * etaMin ≤ e.val := by
    have prod0 : 0 ≤ (M.add_rn Sr (M.mul_rn c A0)).val * UP.val := mul_nonneg s0 (UP_nn.2 UPfin)
    have h1 : (1 - u) * ((M.add_rn Sr (M.mul_rn c A0)).val * UP.val) - etaMin / 2 ≤ e.val := by
      change _ ≤ (M.mul_rn (M.add_rn Sr (M.mul_rn c A0)) UP).val
      rw [mul_rn_val M efin]; exact rn_ge M prod0
    have h2 : (1 + 900000 * u) * (M.add_rn Sr (M.mul_rn c A0)).val ≤
        (1 - u) * ((M.add_rn Sr (M.mul_rn c A0)).val * UP.val) := by
      have k : 1 + 900000 * u ≤ (1 - u) * (1 + 10 ^ 6 * u) := by rw [u_eq]; norm_num
      have a := mul_le_mul_of_nonneg_left up (mul_nonneg one_sub_u_nonneg s0)
      have b := mul_le_mul_of_nonneg_right k s0
      linarith
    have h3 := mul_le_mul_of_nonneg_left s_ge (show 0 ≤ 1 + 900000 * u by positivity)
    have h4 : (1 - 2000 * u) * R + ((1 - u) * (c.val * Mn) - etaMin) ≤ Sr.val + (M.mul_rn c A0).val :=
      add_le_add Sr_ge P_ge
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1 + 900000 * u) * (1 - u) from
      mul_nonneg (by positivity) one_sub_u_nonneg)
    have k1 : 1 + 700000 * u ≤ (1 + 900000 * u) * (1 - u) * (1 - 2000 * u) := by rw [u_eq]; norm_num
    have k2 : 1 + 700000 * u ≤ (1 + 900000 * u) * (1 - u) * (1 - u) := by rw [u_eq]; norm_num
    have k3 : (1 + 900000 * u) * (1 - u) ≤ 2 := by rw [u_eq]; norm_num
    have c1 := mul_le_mul_of_nonneg_right k1 R0
    have c2 := mul_le_mul_of_nonneg_right k2 (mul_nonneg c0 Mn0)
    have c3 := mul_le_mul_of_nonneg_right k3 e0
    linarith
  set κ : ℝ := 3 * s2 + 22 / 10 * s1 + 5 with hκ
  have κ0 : 0 ≤ κ := by positivity
  have κc : κ * u ≤ c.val := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ u0) c_low
    have s10 : (0 : ℝ) ≤ s1 := Nat.cast_nonneg _
    have s20 : (0 : ℝ) ≤ s2 := Nat.cast_nonneg _
    rw [hκ]; linarith
  have e_ge2 : (1 + 700000 * u) * (R + κ * u * Mn) - 3 * etaMin ≤ e.val := by
    refine le_trans ?_ e_ge
    have := mul_le_mul_of_nonneg_left (add_le_add (le_refl R) (mul_le_mul_of_nonneg_right κc Mn0))
      (show 0 ≤ 1 + 700000 * u by positivity)
    linarith
  have tiny : (2 : ℝ) ^ (-1000 : ℤ) = etaMin * 2 ^ (74 : ℕ) := by
    rw [etaMin_eq, ← zpow_natCast (2 : ℝ) 74, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
  have room : (1 + 100000 * u) * (300000 * etaMin) + 3 * etaMin ≤ 600000 * u * R := by
    have a : (1 + 100000 * u) * 300000 + 3 ≤ 600000 * u * 2 ^ (74 : ℕ) := by rw [u_eq]; norm_num
    have b := mul_le_mul_of_nonneg_right a e0
    have d := mul_le_mul_of_nonneg_left Rk (show 0 ≤ 600000 * u by positivity)
    rw [tiny] at d
    linarith
  have uR := mul_nonneg u0 R0
  have uκ : 0 ≤ u * (κ * u * Mn) := mul_nonneg u0 (mul_nonneg (mul_nonneg κ0 u0) Mn0)
  have first : (1 + 100000 * u) * (R + κ * u * Mn + 300000 * etaMin) ≤ e.val := by linarith
  have eR : R ≤ e.val := by
    refine le_trans ?_ first
    have h : R ≤ R + κ * u * Mn + 300000 * etaMin := by
      have := mul_nonneg (mul_nonneg κ0 u0) Mn0
      linarith
    refine h.trans (le_mul_of_one_le_left (le_trans R0 h) ?_)
    linarith
  refine ⟨first, ?_, ?_⟩
  · have := mul_nonneg u0 Mn0
    linarith
  · exact le_trans (zpow_le_zpow_right₀ one_le_two (by norm_num)) (Rk.trans eR)

/-! ### A result exists -/

theorem synthesis.exists_result {nf nn K N1 N2 : ℕ} (M : ArithModel) {lastError : List Bool → Prog ℤ}
    (one : (0 : ℤ) ∈ lastError [true]) (two : (0 : ℤ) ∈ lastError [true, true])
    (tw : ℕ → ℤ → ℤ → ComplexF) (mid : Fin nf → Fin nn → Fin K → ComplexF)
    (rad : Fin nf → Fin nn → Fin K → Float64Val) (keys : Fin K → ℤ × ℤ)
    (room : ∀ s ≤ 201, ceil_div (s * (nf * nn)) 64 * ceil_div N2 64 < 2 ^ 31)
    (room2 : ceil_div N1 64 * ceil_div (nf * nn * N2) 64 < 2 ^ 31)
    (near1 : ∀ k l, (keys k).1 - (keys l).1 ≤ 200) :
    ∃ r, r ∈ synthesis (N1 := N1) (N2 := N2) M lastError tw mid rad keys := by
  unfold synthesis
  split_ifs with hK
  · exact Prog.exists_pure _
  have s1le := (span_spec (fun k => (keys k).1) (Nat.pos_of_ne_zero hK) near1).1
  unfold synthesis_keys
  refine Prog.exists_bind (exists_product M one two _ _ (room _ s1le)) fun half _ => ?_
  refine Prog.exists_bind (exists_product M one two _ _ room2) fun out _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun p => Prog.exists_each fun k => parts.torch_modulus.exists_result _)
    fun m _ => ?_
  refine Prog.exists_bind (Prog.exists_each fun p => Assume.torch.exists_sum M _) fun S _ => ?_
  exact Prog.exists_bind (Prog.exists_each fun p => Assume.torch.exists_sum M _) fun Sr _ => Prog.exists_pure _

/-! ### The contract -/

/-- `synthesis`. Assumed: the keys are different, at most 2000, and `k1`, `k2` each run over at most 201 values; the
table entries are finite and within `2 u` of the roots; `mid`, `rad` enclose modes `z`; no radius is negative; for each
field and node with finite radii some radius is `≥ 2^-1000`, or all `mid` and `rad` are 0; the failed launches of the
kernels are reported.
Then, with `f` the exact sum at a sample point, `g` the sample, `A` the size bound and `e` the error:
without keys all three are 0; `e`, `A` are never negative and never `-∞`; if `e` and `g` are finite then `|g - f| ≤ e`
(a); if `A` is finite then `e` is finite, `|f| ≤ A`, and a finite `g` has `|g| ≤ A` (b).
That `g` is finite is NOT proved: the bound (P) speaks only of finite results. The caller must see to it.
For a field and node whose `mid`, `rad` are all 0: `f = 0`, a finite `e` is 0, and every sample is the number 0, so it is
finite. That the products keep these zeros is `ZerosStay.product_zero`. The model has only one number 0; that the card
gives +0 is not said here. -/
theorem synthesis.contract {nf nn K N1 N2 : ℕ} (M : ArithModel) {lastError : List Bool → Prog ℤ}
    {tw : ℕ → ℤ → ℤ → ComplexF} {mid : Fin nf → Fin nn → Fin K → ComplexF}
    {rad : Fin nf → Fin nn → Fin K → Float64Val} {keys : Fin K → ℤ × ℤ} {z : Fin nf → Fin nn → Fin K → ℂ}
    -- `plan_slots`, conclusion 1: each key in one batch (`adjoint/adjoint_defect.py:199`).
    (inj : Function.Injective keys)
    -- Data check `defect/ranges.py:244`: all keys of the grid, `|h_i| ≤ 100`.
    (few : K ≤ 2000) (near1 : ∀ k l, (keys k).1 - (keys l).1 ≤ 200) (near2 : ∀ k l, (keys k).2 - (keys l).2 ≤ 200)
    -- `twiddle`, "Concludes" (page `adjoint_defect.md`): `tw N a b` within `2 u` of `e^{2 π i a b / N}`.
    (tw1 : ∀ a b : ℤ, (tw N1 a b).IsFin ∧ ‖(tw N1 a b).val - root N1 (a * b)‖ ≤ 2 * u)
    (tw2 : ∀ a b : ℤ, (tw N2 a b).IsFin ∧ ‖(tw N2 a b).val - root N2 (a * b)‖ ≤ 2 * u)
    -- `amplitudes.contract`, conclusions 2 and 1.
    (encloses : ∀ f nd k, (mid f nd k).IsFin → (rad f nd k).IsFin → ‖z f nd k - (mid f nd k).val‖ ≤ (rad f nd k).val)
    (rad_nonneg : ∀ f nd k, NonNegOrInf (rad f nd k))
    -- `amplitudes.contract`, conclusions 3 and 4: the floor.
    (floor : ∀ f nd, (∀ k, (rad f nd k).IsFin) → (∃ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ (rad f nd k).val) ∨
      (∀ k, mid f nd k = (float64Zero, float64Zero) ∧ rad f nd k = float64Zero))
    -- `product` of `arith/fma_products.lean`: a failed launch is reported (page `fma_products.md`).
    (last_reported : ∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) (kept : ∀ s, s ∈ lastError [false, true] → s ≠ 0)
    {g : Fin nf → Fin N1 → Fin nn → Fin N2 → Float64Val} {A e : Fin nf → Fin nn → Float64Val}
    (out : (g, A, e) ∈ synthesis M lastError tw mid rad keys) :
    (K = 0 → g = (fun _ _ _ _ => float64Zero) ∧ A = (fun _ _ => float64Zero) ∧ e = fun _ _ => float64Zero) ∧
    ∀ f nd, NonNegOrInf (e f nd) ∧ NonNegOrInf (A f nd) ∧
      ((e f nd).IsFin → ∀ (n1 : Fin N1) (n2 : Fin N2), (g f n1 nd n2).IsFin →
        |(g f n1 nd n2).val - synth_exact keys (z f nd) N1 N2 (n1 : ℕ) (n2 : ℕ)| ≤ (e f nd).val) ∧
      ((A f nd).IsFin → (e f nd).IsFin ∧ ∀ (n1 : Fin N1) (n2 : Fin N2),
        |synth_exact keys (z f nd) N1 N2 (n1 : ℕ) (n2 : ℕ)| ≤ (A f nd).val ∧
        ((g f n1 nd n2).IsFin → |(g f n1 nd n2).val| ≤ (A f nd).val)) ∧
      ((∀ k, mid f nd k = (float64Zero, float64Zero) ∧ rad f nd k = float64Zero) →
        (∀ x y : ℤ, synth_exact keys (z f nd) N1 N2 x y = 0) ∧ ((e f nd).IsFin → (e f nd).val = 0) ∧
        ∀ (n1 : Fin N1) (n2 : Fin N2), g f n1 nd n2 = float64Zero) := by
  have u0 := u_nonneg
  have e0 := etaMin_nonneg
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  unfold synthesis at out
  split_ifs at out with hK
  · rw [Prog.mem_pure] at out
    obtain ⟨rfl, h2⟩ := Prod.mk.inj out
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    refine ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun f nd => ?_⟩
    subst hK
    have fz : ∀ a b, synth_exact keys (z f nd) N1 N2 a b = 0 := fun a b => by simp [synth_exact]
    refine ⟨nonNegOrInf_zero, nonNegOrInf_zero, fun _ n1 n2 _ => ?_, fun _ => ⟨trivial, fun n1 n2 => ?_⟩,
      fun _ => ⟨fz, fun _ => val_float64Zero, fun _ _ => rfl⟩⟩
    · rw [fz]; simp only [val_float64Zero, sub_self, abs_zero, le_refl]
    · rw [fz]; simp [val_float64Zero]
  refine ⟨fun h => absurd h hK, fun f nd => ?_⟩
  have Kpos : 0 < K := Nat.pos_of_ne_zero hK
  obtain ⟨s1le, pos1⟩ := span_spec (fun k => (keys k).1) Kpos near1
  obtain ⟨s2le, pos2⟩ := span_spec (fun k => (keys k).2) Kpos near2
  set low1 := least fun k => (keys k).1 with hlow1
  set low2 := least fun k => (keys k).2 with hlow2
  set s1 := spanOf fun k => (keys k).1 with hs1
  set s2 := spanOf fun k => (keys k).2 with hs2
  clear_value low1 low2 s1 s2
  choose a ha using pos1
  choose b hb using pos2
  unfold synthesis_keys at out
  obtain ⟨half, hhalf, out⟩ := Prog.mem_bind.1 out
  obtain ⟨res, hres, out⟩ := Prog.mem_bind.1 out
  obtain ⟨m, hm, out⟩ := Prog.mem_bind.1 out
  obtain ⟨S, hS, out⟩ := Prog.mem_bind.1 out
  obtain ⟨Sr, hSr, out⟩ := Prog.mem_bind.1 out
  replace out := Prog.mem_pure.1 out
  dsimp only at out
  obtain ⟨hg, h2⟩ := Prod.mk.inj out
  obtain ⟨hA, he⟩ := Prod.mk.inj h2
  subst hg hA he
  dsimp only
  have hm' : ∀ k, m (f, nd) k ∈ parts.torch_modulus (mid f nd k) := Prog.mem_each.1 (Prog.mem_each.1 hm (f, nd))
  have hS' := Prog.mem_each.1 hS (f, nd)
  have hSr' := Prog.mem_each.1 hSr (f, nd)
  have B := bounds (s1 := s1) (s2 := s2) M keys (rad_nonneg f nd) hm' hS' hSr' few s1le s2le
  dsimp only at B
  set A0 := M.mul_rn (S (f, nd)) (M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))) with hA0
  set ev := M.mul_rn (M.add_rn (Sr (f, nd)) (M.mul_rn (M.mul_rn (M.mul_rn
    (lit M ((4 * s2 + 4 * s1 + 40 : ℕ) : ℝ)) (lit M (11 / 10))) (lit M u)) A0))
    (M.add_rn (lit M 1) (lit M (1 / 10 ^ 9))) with hev
  obtain ⟨e_nn, A_nn, facts⟩ := B
  refine ⟨e_nn, A_nn, ?_⟩
  -- the two products
  have short1 : s2 < 2 ^ 50 := lt_of_le_of_lt s2le (by norm_num)
  have short2 : s1 + s1 < 2 ^ 50 := lt_of_le_of_lt (show s1 + s1 ≤ 402 by omega) (by norm_num)
  have P1 := product.contract M lastError hhalf short1 last_reported kept
  have P2 := product.contract M lastError hres short2 last_reported kept
  set fn : Fin (nf * nn) := finProdFinEquiv (f, nd) with hfn
  have fn_eq : finProdFinEquiv.symm fn = (f, nd) := finProdFinEquiv.symm_apply_apply _
  have key_at : ∀ k, (low1 + ((a k : ℕ) : ℤ), low2 + ((b k : ℕ) : ℤ)) = keys k := fun k =>
    Prod.ext (ha k).symm (hb k).symm
  have inj' : Function.Injective fun k => (a k, b k) := by
    intro x y h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    apply inj
    rw [← key_at x, ← key_at y, h1, h2]
  -- the entries of grid2
  set v : Fin K → ComplexF := fun k => (M.mul_rn (multOf keys k) (mid f nd k).1,
    M.mul_rn (multOf keys k) (mid f nd k).2) with hv
  set Gf : Fin s1 → Fin s2 → ComplexF := fun i q =>
    grid_of M mid keys (low1 + ((i : ℕ) : ℤ), low2 + ((q : ℕ) : ℤ)) fn with hGf
  have G_on : ∀ k, Gf (a k) (b k) = v k := by
    intro k
    simp only [hGf, grid_of, key_at k, inj.extend_apply, fn_eq, hv]
  have G_off : ∀ i q, (∀ k, (a k, b k) ≠ (i, q)) → Gf i q = (float64Zero, float64Zero) := by
    intro i q h
    simp only [hGf, grid_of]
    refine Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => h k ?_
    rw [← key_at k] at hk
    obtain ⟨h1, h2⟩ := Prod.mk.inj hk
    exact Prod.ext (Fin.ext (by exact_mod_cast add_left_cancel h1)) (Fin.ext (by exact_mod_cast add_left_cancel h2))
  have zval : ComplexF.val (float64Zero, float64Zero) = 0 := by
    apply Complex.ext <;> simp [ComplexF.val, float64Zero, Float64Val.val]
  have leftA_at : ∀ (i : Fin s1) (q : Fin s2),
      cv (leftA (s1 := s1) (s2 := s2) M mid keys low1 low2 (finProdFinEquiv (i, fn)) q) = Gf i q := by
    intro i q
    simp only [cv, leftA, Equiv.symm_apply_apply, hGf]
  -- the sample
  have sample : ∀ (n1 : Fin N1) (n2 : Fin N2),
      (rv (res n1 (finProdFinEquiv (fn, n2)))).IsFin →
      (∀ k, (mid f nd k).IsFin) →
      |(rv (res n1 (finProdFinEquiv (fn, n2)))).val -
        (∑ k, root N1 (((n1 : ℕ) : ℤ) * (keys k).1) * root N2 ((keys k).2 * ((n2 : ℕ) : ℤ)) *
          (((multOf keys k).val : ℂ) * (mid f nd k).val)).re| ≤
        (3 * s2 + 22 / 10 * s1 + 5) * u * (∑ k, (multOf keys k).val * ‖(mid f nd k).val‖) + 300000 * etaMin := by
    intro n1 n2 gfin midfin
    set col := finProdFinEquiv (fn, n2) with hcol
    have col_eq : finProdFinEquiv.symm col = (fn, n2) := finProdFinEquiv.symm_apply_apply _
    obtain ⟨hf, hhf⟩ : ∃ hf : Fin s1 → ComplexF, ∀ i, hf i = cv (half (finProdFinEquiv (i, fn)) n2) :=
      ⟨_, fun _ => rfl⟩
    have R : BoundP false 0 (fun q => as_complex (k := .real) (leftR (N1 := N1) (s1 := s1) tw low1 n1 q))
        (fun q => as_complex (k := .real) (rightR half q col)) (rv (res n1 col)) :=
      P2 n1 col 0 (by simp [width, is_complex_of])
    have inF := R.finite gfin
    have right1 : ∀ i : Fin s1, rv (rightR half (Fin.castAdd s1 i) col) = (hf i).1 := by
      intro i
      rw [rightR_1, col_eq, hhf]
    have right2 : ∀ i : Fin s1, rv (rightR half (Fin.natAdd s1 i) col) = (hf i).2 := by
      intro i
      rw [rightR_2, col_eq, hhf]
    have left1 : ∀ i : Fin s1, rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.castAdd s1 i)) =
        (tw N1 (n1 : ℕ) (low1 + (i : ℕ))).1 := by
      intro i
      exact leftR_1 tw low1 n1 i
    have left2 : ∀ i : Fin s1, rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.natAdd s1 i)) =
        (tw N1 (n1 : ℕ) (low1 + (i : ℕ))).2.neg := by
      intro i
      exact leftR_2 tw low1 n1 i
    have hfin : ∀ i, (hf i).IsFin := by
      intro i
      refine ⟨?_, ?_⟩
      · rw [← right1]; exact (inF (Fin.castAdd s1 i)).2.1
      · rw [← right2]; exact (inF (Fin.natAdd s1 i)).2.1
    -- the real product
    set E : Fin s1 → ℂ := fun i => (tw N1 (n1 : ℕ) (low1 + (i : ℕ))).val with hE
    have real_exact : exact_sum false 0
        (fun q => as_complex (k := .real) (leftR (N1 := N1) (s1 := s1) tw low1 n1 q))
        (fun q => as_complex (k := .real) (rightR half q col)) = (∑ i, E i * (hf i).val).re := by
      rw [exact_sum_real, Fin.sum_univ_add, Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.castAdd s1 i))).val *
          (rv (rightR half (Fin.castAdd s1 i) col)).val +
        (rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.natAdd s1 i))).val *
          (rv (rightR half (Fin.natAdd s1 i) col)).val = (E i * (hf i).val).re
      rw [left1, left2, right1, right2, val_neg]
      simp only [hE, ComplexF.val, Complex.mul_re]
      ring
    have real_size : size_sum false 0
        (fun q => as_complex (k := .real) (leftR (N1 := N1) (s1 := s1) tw low1 n1 q))
        (fun q => as_complex (k := .real) (rightR half q col)) ≤ ∑ i, ‖E i‖ * ‖(hf i).val‖ := by
      have eq : size_sum false 0
          (fun q => as_complex (k := .real) (leftR (N1 := N1) (s1 := s1) tw low1 n1 q))
          (fun q => as_complex (k := .real) (rightR half q col)) =
          ∑ q : Fin (s1 + s1), |(rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 q)).val *
            (rv (rightR half q col)).val| := by
        unfold size_sum
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [width, term, factors, as_complex, rv]
      rw [eq, Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [left1, left2, right1, right2, val_neg, neg_mul, abs_neg]
      exact (two_dot (E i) (hf i).val).1
    have real_err : |(rv (res n1 col)).val - (∑ i, E i * (hf i).val).re| ≤
        gamma (s1 + s1) * (∑ i, ‖E i‖ * ‖(hf i).val‖) + 4 * s1 * etaMin := by
      have h := R.error gfin
      rw [real_exact] at h
      have w1 : width false * (s1 + s1) = s1 + s1 := by simp [width]
      rw [w1] at h
      have g0 := (gamma_le (show s1 + s1 ≤ 402 by omega)).1
      have := mul_le_mul_of_nonneg_left real_size g0
      push_cast at h
      linarith
    -- the complex product, one row for each `i1`
    set T : Fin s2 → ℂ := fun q => (tw N2 (low2 + (q : ℕ)) (n2 : ℕ)).val with hT
    obtain ⟨ys, hys⟩ : ∃ ys : Fin s2 → ComplexF, ∀ q, ys q = tw N2 (low2 + (q : ℕ)) (n2 : ℕ) :=
      ⟨_, fun _ => rfl⟩
    have C : ∀ i, BoundP true 0 (fun q => Gf i q) ys (hf i).1 ∧ BoundP true 1 (fun q => Gf i q) ys (hf i).2 := by
      intro i
      have xs : (fun q => as_complex (k := .complex)
          (leftA (s1 := s1) (s2 := s2) M mid keys low1 low2 (finProdFinEquiv (i, fn)) q)) = fun q => Gf i q :=
        funext fun q => leftA_at i q
      have yseq : ys = fun q : Fin s2 => tw N2 (low2 + ((q : ℕ) : ℤ)) ((n2 : ℕ) : ℤ) := funext hys
      rw [← xs, yseq, hhf]
      exact ⟨P1 (finProdFinEquiv (i, fn)) n2 0 (by simp [width, is_complex_of]),
        P1 (finProdFinEquiv (i, fn)) n2 1 (by simp [width, is_complex_of])⟩
    have rows : ∀ i : Fin s1,
        |((hf i).val).re - (∑ q, (Gf i q).val * T q).re| ≤
          gamma (2 * s2) * (∑ q, ‖(Gf i q).val‖ * ‖T q‖) + 4 * s2 * etaMin ∧
        |((hf i).val).im - (∑ q, (Gf i q).val * T q).im| ≤
          gamma (2 * s2) * (∑ q, ‖(Gf i q).val‖ * ‖T q‖) + 4 * s2 * etaMin := by
      intro i
      obtain ⟨C0, C1⟩ := C i
      have re_eq : exact_sum true 0 (fun q => Gf i q) ys = (∑ q, (Gf i q).val * T q).re := by
        rw [exact_sum_re, Complex.re_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [hys, hT, ComplexF.val, Complex.mul_re]
      have im_eq : exact_sum true 1 (fun q => Gf i q) ys = (∑ q, (Gf i q).val * T q).im := by
        rw [exact_sum_im, Complex.im_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [hys, hT, ComplexF.val, Complex.mul_im]
      have size : ∀ p < 2, size_sum true p (fun q => Gf i q) ys ≤ ∑ q, ‖(Gf i q).val‖ * ‖T q‖ := by
        intro p hp
        unfold size_sum
        refine Finset.sum_le_sum fun q _ => ?_
        have d := two_dot (Gf i q).val (T q)
        have p01 : p = 0 ∨ p = 1 := by omega
        rcases p01 with rfl | rfl
        · have eq : ∑ s ∈ Finset.range (width true), |term true 0 s (Gf i q) (ys q)| =
              |(Gf i q).val.re * (T q).re| + |(Gf i q).val.im * (T q).im| := by
            simp [width, term, factors, Finset.sum_range_succ, val_neg, hys, hT, ComplexF.val, abs_mul]
          rw [eq]; exact d.1
        · have eq : ∑ s ∈ Finset.range (width true), |term true 1 s (Gf i q) (ys q)| =
              |(Gf i q).val.re * (T q).im| + |(Gf i q).val.im * (T q).re| := by
            simp [width, term, factors, Finset.sum_range_succ, hys, hT, ComplexF.val]
          rw [eq]; exact d.2
      have w2 : width true * s2 = 2 * s2 := by simp [width]
      have g0 := (gamma_le (show 2 * s2 ≤ 402 by omega)).1
      refine ⟨?_, ?_⟩
      · have h := C0.error (hfin i).1
        rw [re_eq, w2] at h
        have := mul_le_mul_of_nonneg_left (size 0 (by norm_num)) g0
        change |(hf i).1.val - _| ≤ _
        push_cast at h
        linarith
      · have h := C1.error (hfin i).2
        rw [im_eq, w2] at h
        have := mul_le_mul_of_nonneg_left (size 1 (by norm_num)) g0
        change |(hf i).2.val - _| ≤ _
        push_cast at h
        linarith
    -- the entries of grid2 are `mult * mid`, without rounding
    have vfin : ∀ k, (v k).IsFin := by
      intro k
      have h := ((C (a k)).1.finite (hfin (a k)).1 (b k)).1
      change (Gf (a k) (b k)).IsFin at h
      rwa [G_on] at h
    have vval : ∀ k, (v k).val = ((multOf keys k).val : ℂ) * (mid f nd k).val := by
      intro k
      have f1 : (M.mul_rn (multOf keys k) (mid f nd k).1).IsFin := by
        have h := (vfin k).1; simpa only [hv] using h
      have f2 : (M.mul_rn (multOf keys k) (mid f nd k).2).IsFin := by
        have h := (vfin k).2; simpa only [hv] using h
      have h1 := exact_left M keys k f1
      have h2 := exact_left M keys k f2
      apply Complex.ext
      · simp only [hv, ComplexF.val, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact h1
      · simp only [hv, ComplexF.val, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact h2
    set ω1 : Fin s1 → ℂ := fun i => root N1 (((n1 : ℕ) : ℤ) * (low1 + (i : ℕ))) with hω1
    set ω2 : Fin s2 → ℂ := fun q => root N2 ((low2 + (q : ℕ)) * ((n2 : ℕ) : ℤ)) with hω2
    have main := two_stage s1le s2le (fun i q => (Gf i q).val) T ω2 E ω1 (fun i => (hf i).val)
      (rv (res n1 col)).val (fun q => (tw2 _ _).2) (fun q => norm_root _ _)
      (fun i => (tw1 _ _).2) (fun i => norm_root _ _) (fun i => (rows i).1) (fun i => (rows i).2) real_err
    have on' : ∀ k, (Gf (a k) (b k)).val = ((multOf keys k).val : ℂ) * (mid f nd k).val := fun k => by
      rw [G_on, vval]
    have off' : ∀ i q, (∀ k, (a k, b k) ≠ (i, q)) → (Gf i q).val = 0 := fun i q h => by rw [G_off i q h, zval]
    have sum_exact : ∑ i, ∑ q, ω1 i * ω2 q * (Gf i q).val =
        ∑ k, root N1 (((n1 : ℕ) : ℤ) * (keys k).1) * root N2 ((keys k).2 * ((n2 : ℕ) : ℤ)) *
          (((multOf keys k).val : ℂ) * (mid f nd k).val) := by
      refine (grid_sum a b inj' (fun k => ((multOf keys k).val : ℂ) * (mid f nd k).val) (fun i q => (Gf i q).val) on' off'
        (fun i q x => ω1 i * ω2 q * x) (fun i q => mul_zero _)).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      have e1 : (keys k).1 = low1 + ((a k : ℕ) : ℤ) := ha k
      have e2 : (keys k).2 = low2 + ((b k : ℕ) : ℤ) := hb k
      simp only [hω1, hω2, e1, e2]
    have sum_size : ∑ i, ∑ q, ‖(Gf i q).val‖ = ∑ k, (multOf keys k).val * ‖(mid f nd k).val‖ := by
      refine (grid_sum a b inj' (fun k => ((multOf keys k).val : ℂ) * (mid f nd k).val) (fun i q => (Gf i q).val) on' off'
        (fun _ _ x => ‖x‖) (fun _ _ => norm_zero)).trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_one (multOf_bounds keys k).1)]
    rw [sum_exact, sum_size] at main
    exact main
  -- zero modes: the two products keep the exact zeros
  have zero_sample : (∀ k, mid f nd k = (float64Zero, float64Zero) ∧ rad f nd k = float64Zero) →
      ∀ (n1 : Fin N1) (n2 : Fin N2), rv (res n1 (finProdFinEquiv (fn, n2))) = float64Zero := by
    intro hz n1 n2
    have Gz : ∀ i q, Gf i q = (float64Zero, float64Zero) := by
      intro i q
      by_cases h : ∀ k, (a k, b k) ≠ (i, q)
      · exact G_off i q h
      · push Not at h
        obtain ⟨k, hk⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        rw [G_on]
        simp only [hv, (hz k).1, mul_rn_zero_right M (multOf_fin keys k)]
    have halfz : ∀ i : Fin s1, cv (half (finProdFinEquiv (i, fn)) n2) = (float64Zero, float64Zero) := by
      intro i
      refine ZerosStay.product_zero M lastError hhalf short1 last_reported kept (finProdFinEquiv (i, fn)) n2
        fun q => ?_
      have left : cv (leftA (s1 := s1) (s2 := s2) M mid keys low1 low2 (finProdFinEquiv (i, fn)) q) =
          (float64Zero, float64Zero) := (leftA_at i q).trans (Gz i q)
      refine ⟨?_, (tw2 _ _).1, Or.inl left⟩
      change (cv (leftA (s1 := s1) (s2 := s2) M mid keys low1 low2 (finProdFinEquiv (i, fn)) q)).IsFin
      rw [left]; exact ⟨isFin_float64Zero, isFin_float64Zero⟩
    have col_eq : finProdFinEquiv.symm (finProdFinEquiv (fn, n2)) = (fn, n2) := finProdFinEquiv.symm_apply_apply _
    have col_zero : ∀ q, rv (rightR half q (finProdFinEquiv (fn, n2))) = float64Zero := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · rw [rightR_1, col_eq]; exact congrArg (fun w : ComplexF => w.1) (halfz i)
      · rw [rightR_2, col_eq]; exact congrArg (fun w : ComplexF => w.2) (halfz i)
    have left_fin : ∀ q, (rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 q)).IsFin := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · have e := leftR_1 tw low1 n1 i
        change (rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.castAdd s1 i))).IsFin
        rw [e]; exact (tw1 _ _).1.1
      · have e := leftR_2 tw low1 n1 i
        change (rv (leftR (N1 := N1) (s1 := s1) tw low1 n1 (Fin.natAdd s1 i))).IsFin
        rw [e]; exact isFin_neg_iff.2 (tw1 _ _).1.2
    refine ZerosStay.product_zero M lastError hres short2 last_reported kept n1 (finProdFinEquiv (fn, n2))
      fun q => ⟨⟨left_fin q, isFin_float64Zero⟩, ?_, Or.inr (col_zero q)⟩
    change (rv (rightR half q (finProdFinEquiv (fn, n2)))).IsFin ∧ float64Zero.IsFin
    rw [col_zero q]; exact ⟨isFin_float64Zero, isFin_float64Zero⟩
  -- the exact sum with `z` in place of `mid`
  have input : (∀ k, (mid f nd k).IsFin) → (∀ k, (rad f nd k).IsFin) → ∀ x y : ℤ,
      |(∑ k, root N1 (x * (keys k).1) * root N2 ((keys k).2 * y) *
          (((multOf keys k).val : ℂ) * (mid f nd k).val)).re - synth_exact keys (z f nd) N1 N2 x y| ≤
        ∑ k, (multOf keys k).val * (rad f nd k).val ∧
      |synth_exact keys (z f nd) N1 N2 x y| ≤ (∑ k, (multOf keys k).val * ‖(mid f nd k).val‖) +
        ∑ k, (multOf keys k).val * (rad f nd k).val := by
    intro midfin radfin x y
    have m1 : ∀ k, 0 ≤ (multOf keys k).val := fun k => le_trans zero_le_one (multOf_bounds keys k).1
    have nr : ∀ k (w : ℂ), ‖root N1 (x * (keys k).1) * root N2 ((keys k).2 * y) *
        (((multOf keys k).val : ℂ) * w)‖ = (multOf keys k).val * ‖w‖ := by
      intro k w
      rw [norm_mul, norm_mul, norm_mul, norm_root, norm_root, one_mul, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (m1 k)]
    have enc : ∀ k, ‖z f nd k - (mid f nd k).val‖ ≤ (rad f nd k).val := fun k => encloses f nd k (midfin k) (radfin k)
    refine ⟨?_, ?_⟩
    · unfold synth_exact
      rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      rw [← mul_sub, ← mul_sub, nr, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (enc k) (m1 k)
    · unfold synth_exact
      rw [← Finset.sum_add_distrib]
      refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      rw [nr, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (m1 k)
      have t := norm_le_norm_add_norm_sub' (z f nd k) (mid f nd k).val
      exact t.trans (add_le_add le_rfl (enc k))
  have zero_exact : (∀ k, mid f nd k = (float64Zero, float64Zero) ∧ rad f nd k = float64Zero) →
      (∀ k, (mid f nd k).IsFin) → (∀ k, (rad f nd k).IsFin) → ∀ x y : ℤ,
      synth_exact keys (z f nd) N1 N2 x y = 0 := by
    intro hz midfin radfin x y
    have h := (input midfin radfin x y).2
    have a1 : ∑ k, (multOf keys k).val * ‖(mid f nd k).val‖ = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [(hz k).1, zval, norm_zero, mul_zero]
    have a2 : ∑ k, (multOf keys k).val * (rad f nd k).val = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [(hz k).2, val_float64Zero, mul_zero]
    rw [a1, a2, add_zero] at h
    exact abs_nonpos_iff.1 h
  have both : ev.IsFin → ∀ (n1 : Fin N1) (n2 : Fin N2),
      (rv (res n1 (finProdFinEquiv (fn, n2)))).IsFin →
      |(rv (res n1 (finProdFinEquiv (fn, n2)))).val -
          synth_exact keys (z f nd) N1 N2 (n1 : ℕ) (n2 : ℕ)| ≤ ev.val := by
    intro efin n1 n2 gfin
    have F := facts efin
    have s := sample n1 n2 gfin F.mid_fin
    have i := (input F.mid_fin F.rad_fin (n1 : ℕ) (n2 : ℕ)).1
    have t := abs_sub_le (rv (res n1 (finProdFinEquiv (fn, n2)))).val
      (∑ k, root N1 (((n1 : ℕ) : ℤ) * (keys k).1) * root N2 ((keys k).2 * ((n2 : ℕ) : ℤ)) *
          (((multOf keys k).val : ℂ) * (mid f nd k).val)).re
      (synth_exact keys (z f nd) N1 N2 (n1 : ℕ) (n2 : ℕ))
    have nonzero : (∃ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ (rad f nd k).val) →
        |(rv (res n1 (finProdFinEquiv (fn, n2)))).val -
          synth_exact keys (z f nd) N1 N2 (n1 : ℕ) (n2 : ℕ)| ≤ ev.val := by
      intro h
      obtain ⟨h1, -, -⟩ := F.nonzero h
      have m1 : ∀ k, 0 ≤ (multOf keys k).val := fun k => le_trans zero_le_one (multOf_bounds keys k).1
      have X0 : 0 ≤ (∑ k, (multOf keys k).val * (rad f nd k).val) +
          (3 * s2 + 22 / 10 * s1 + 5) * u * (∑ k, (multOf keys k).val * ‖(mid f nd k).val‖) + 300000 * etaMin := by
        have r : 0 ≤ ∑ k, (multOf keys k).val * (rad f nd k).val :=
          Finset.sum_nonneg fun k _ => mul_nonneg (m1 k) ((rad_nonneg f nd k).2 (F.rad_fin k))
        have mm : 0 ≤ ∑ k, (multOf keys k).val * ‖(mid f nd k).val‖ :=
          Finset.sum_nonneg fun k _ => mul_nonneg (m1 k) (norm_nonneg _)
        have k0 : (0 : ℝ) ≤ 3 * s2 + 22 / 10 * s1 + 5 := by positivity
        have := mul_nonneg (mul_nonneg k0 u0) mm
        linarith
      have grow := le_mul_of_one_le_left X0 (show (1 : ℝ) ≤ 1 + 100000 * u by linarith)
      linarith
    rcases floor f nd F.rad_fin with h | hz
    · exact nonzero h
    · rw [zero_sample hz n1 n2, zero_exact hz F.mid_fin F.rad_fin (n1 : ℕ) (n2 : ℕ), (F.zero hz).2]
      simp [val_float64Zero]
  have allzero : (∀ k, mid f nd k = (float64Zero, float64Zero) ∧ rad f nd k = float64Zero) →
      (∀ x y : ℤ, synth_exact keys (z f nd) N1 N2 x y = 0) ∧ (ev.IsFin → ev.val = 0) ∧
      ∀ (n1 : Fin N1) (n2 : Fin N2), rv (res n1 (finProdFinEquiv (fn, n2))) = float64Zero := by
    intro hz
    have midfin : ∀ k, (mid f nd k).IsFin := fun k => by rw [(hz k).1]; exact ⟨trivial, trivial⟩
    have radfin : ∀ k, (rad f nd k).IsFin := fun k => by rw [(hz k).2]; trivial
    exact ⟨zero_exact hz midfin radfin, fun efin => ((facts efin).zero hz).2, zero_sample hz⟩
  refine ⟨fun efin n1 n2 gfin => both efin n1 n2 gfin, fun Afin => ?_, allzero⟩
  obtain ⟨A0fin, efin⟩ := add_rn_isFin_args M Afin
  refine ⟨efin, fun n1 n2 => ?_⟩
  have F := facts efin
  have A00 : 0 ≤ A0.val := by
    have h := F.A0_fin
    have A0_nn : NonNegOrInf A0 := by
      refine nonNegOrInf_mul_rn M (Assume.torch.sum_lower M (hS (f, nd))
        (fun k => nonNegOrInf_mul_rn M (hm (f, nd) k).1 (multOf_nn keys k))).1 ?_
      have big : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x| ≤ omegaMax := fun x x0 x1 => by
        rw [abs_of_nonneg x0]; exact x1.trans one_le_omegaMax
      have one := lit_val M (x := 1) (big _ zero_le_one le_rfl)
      have g9 := lit_val M (x := 1 / 10 ^ 9) (big _ (by positivity) (by norm_num))
      exact nonNegOrInf_add_rn M (nonNegOrInf_of_fin one.1 (by rw [one.2, rn_one]; norm_num))
        (nonNegOrInf_of_fin g9.1 (by rw [g9.2]; exact rn_nonneg M (by positivity)))
    exact A0_nn.2 h
  have e00 : 0 ≤ ev.val := e_nn.2 efin
  have i := input F.mid_fin F.rad_fin (n1 : ℕ) (n2 : ℕ)
  have A_ge : (1 - u) * (A0.val + ev.val) ≤ (M.add_rn A0 ev).val := one_sub_mul_le_add_rn M Afin (add_nonneg A00 e00)
  have m1 : ∀ k, 0 ≤ (multOf keys k).val := fun k => le_trans zero_le_one (multOf_bounds keys k).1
  set R := ∑ k, (multOf keys k).val * (rad f nd k).val with hR
  set Mn := ∑ k, (multOf keys k).val * ‖(mid f nd k).val‖ with hMn
  have R0 : 0 ≤ R := Finset.sum_nonneg fun k _ => mul_nonneg (m1 k) ((rad_nonneg f nd k).2 (F.rad_fin k))
  have Mn0 : 0 ≤ Mn := Finset.sum_nonneg fun k _ => mul_nonneg (m1 k) (norm_nonneg _)
  -- a number that is at most `Mn + e / (1 + 100000 u)` is at most `A`
  have under : (∃ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ (rad f nd k).val) → ∀ w : ℝ,
      w ≤ Mn + R + (3 * s2 + 22 / 10 * s1 + 5) * u * Mn + 300000 * etaMin → w ≤ (M.add_rn A0 ev).val := by
    intro h w hw
    obtain ⟨h1, h2, h3⟩ := F.nonzero h
    rw [← hR, ← hMn] at h1
    rw [← hMn] at h2
    set X := R + (3 * s2 + 22 / 10 * s1 + 5) * u * Mn + 300000 * etaMin with hX
    have X0 : 0 ≤ X := by
      have k0 : (0 : ℝ) ≤ 3 * s2 + 22 / 10 * s1 + 5 := by positivity
      have := mul_nonneg (mul_nonneg k0 u0) Mn0
      rw [hX]; linarith
    have tiny : (2 : ℝ) ^ (-1001 : ℤ) = etaMin * 2 ^ (73 : ℕ) := by
      rw [etaMin_eq, ← zpow_natCast (2 : ℝ) 73, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
    have room : 20000 * etaMin ≤ 40000 * u * ev.val := by
      have a : (20000 : ℝ) ≤ 40000 * u * 2 ^ (73 : ℕ) := by rw [u_eq]; norm_num
      have b := mul_le_mul_of_nonneg_right a e0
      have d := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 40000 * u by positivity)
      rw [tiny] at d
      linarith
    have low : Mn + X ≤ (1 - u) * (A0.val + ev.val) := by
      have a := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl ev.val)) one_sub_u_nonneg
      refine le_trans ?_ a
      have k1 : 1 ≤ (1 - u) * (1 + 400000 * u) := by rw [u_eq]; norm_num
      have c1 := le_mul_of_one_le_left Mn0 k1
      have k2 : 1 + 50000 * u ≤ (1 - u - 40000 * u) * (1 + 100000 * u) := by rw [u_eq]; norm_num
      have c2 := mul_le_mul_of_nonneg_right k2 X0
      have k3 : 0 ≤ 1 - u - 40000 * u := by rw [u_eq]; norm_num
      have c3 := mul_le_mul_of_nonneg_left h1 k3
      have uX := mul_nonneg u0 X0
      have room' : (1 - u) * (20000 * etaMin) ≤ 40000 * u * ev.val :=
        le_trans (mul_le_of_le_one_left (mul_nonneg (by norm_num) e0) one_sub_u_le_one) room
      linarith
    linarith
  have kMn : 0 ≤ (3 * (s2 : ℝ) + 22 / 10 * s1 + 5) * u * Mn :=
    mul_nonneg (mul_nonneg (by positivity) u0) Mn0
  rcases floor f nd F.rad_fin with h | hz
  · refine ⟨under h _ ?_, fun gfin => under h _ ?_⟩
    · have := i.2
      linarith
    · have s := sample n1 n2 gfin F.mid_fin
      have t := abs_sub_abs_le_abs_sub (rv (res n1 (finProdFinEquiv (fn, n2)))).val
        (∑ k, root N1 (((n1 : ℕ) : ℤ) * (keys k).1) * root N2 ((keys k).2 * ((n2 : ℕ) : ℤ)) *
          (((multOf keys k).val : ℂ) * (mid f nd k).val)).re
      have sz : |(∑ k, root N1 (((n1 : ℕ) : ℤ) * (keys k).1) * root N2 ((keys k).2 * ((n2 : ℕ) : ℤ)) *
          (((multOf keys k).val : ℂ) * (mid f nd k).val)).re| ≤ Mn := by
        refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
        rw [norm_mul, norm_mul, norm_mul, norm_root, norm_root, one_mul, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (m1 k)]
      linarith
  · have fz := zero_exact hz F.mid_fin F.rad_fin (n1 : ℕ) (n2 : ℕ)
    refine ⟨?_, fun _ => ?_⟩
    · rw [fz, abs_zero]; exact A_nn.2 Afin
    · rw [zero_sample hz n1 n2, val_float64Zero, abs_zero]; exact A_nn.2 Afin

/-- The assumptions of `synthesis.contract` can hold: one key `(0, 0)`, a mode 0 with radius `2^-1000`, the table
entries the roots rounded to nearest. -/
example : ∃ (lastError : List Bool → Prog ℤ) (tw : ℕ → ℤ → ℤ → ComplexF) (mid : Fin 1 → Fin 1 → Fin 1 → ComplexF)
    (rad : Fin 1 → Fin 1 → Fin 1 → Float64Val) (keys : Fin 1 → ℤ × ℤ) (z : Fin 1 → Fin 1 → Fin 1 → ℂ),
    Function.Injective keys ∧ (∀ N a b, (tw N a b).IsFin ∧ ‖(tw N a b).val - root N (a * b)‖ ≤ 2 * u) ∧
    (∀ f nd k, (mid f nd k).IsFin → (rad f nd k).IsFin → ‖z f nd k - (mid f nd k).val‖ ≤ (rad f nd k).val) ∧
    (∀ f nd k, NonNegOrInf (rad f nd k)) ∧
    (∀ f nd, ∃ k, (2 : ℝ) ^ (-1000 : ℤ) ≤ (rad f nd k).val) ∧
    (0 : ℤ) ∈ lastError [true] ∧ (0 : ℤ) ∈ lastError [true, true] ∧
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) ∧ (∀ s, s ∈ lastError [false, true] → s ≠ 0) := by
  obtain ⟨M⟩ := arith_exists
  have hu : u = 1 / 9007199254740992 := by rw [u_eq]; norm_num
  have near : ∀ x : ℝ, |x| ≤ 1 → (lit M x).IsFin ∧ |(lit M x).val - x| ≤ 1001 / 1000 * u := by
    intro x hx
    have h := lit_val M (x := x) (hx.trans one_le_omegaMax)
    refine ⟨h.1, ?_⟩
    rw [h.2]
    refine (abs_rn_sub_le M x).trans ?_
    have a := mul_le_mul_of_nonneg_left hx u_nonneg
    have b : etaMin / 2 ≤ 1 / 1000 * u := by
      rw [etaMin_half_eq_u_mul, mul_comm (1 / 1000 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ u_nonneg
      exact le_trans (zpow_le_zpow_right₀ one_le_two (show (-1022 : ℤ) ≤ -10 by norm_num)) (by norm_num)
    linarith
  set tw : ℕ → ℤ → ℤ → ComplexF := fun N a b => (lit M (root N (a * b)).re, lit M (root N (a * b)).im) with htw
  have r2 : (2 : ℝ) ^ (-1000 : ℤ) ≤ omegaMax := two_zpow_le_omegaMax (by norm_num)
  have rf : IsFloat64 ((2 : ℝ) ^ (-1000 : ℤ)) := isFloat64_zpow (by norm_num) (by norm_num)
  refine ⟨fun l => Prog.any fun s => if l = [true] ∨ l = [true, true] then s = 0 else s = 1, tw,
    fun _ _ _ => (float64Zero, float64Zero), fun _ _ _ => .finite _ rf, fun _ => 0, fun _ _ _ => 0,
    Function.injective_of_subsingleton _, fun N a b => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ => ?_,
    fun _ _ => ⟨0, le_rfl⟩, by simp, by simp, fun l s h => ?_, fun s h => ?_⟩
  · have n1 : ‖root N (a * b)‖ = 1 := norm_root _ _
    have h1 := near (root N (a * b)).re (n1 ▸ Complex.abs_re_le_norm _)
    have h2 := near (root N (a * b)).im (n1 ▸ Complex.abs_im_le_norm _)
    refine ⟨⟨h1.1, h2.1⟩, ?_⟩
    have d := norm_two (w := (tw N a b).val - root N (a * b)) (b := 1001 / 1000 * u)
      (by simpa [htw, ComplexF.val] using h1.2) (by simpa [htw, ComplexF.val] using h2.2)
    refine d.trans ?_
    rw [hu]; norm_num
  · have e : ComplexF.val (float64Zero, float64Zero) = 0 := by
      apply Complex.ext <;> simp [ComplexF.val, float64Zero, Float64Val.val]
    rw [e, sub_self, norm_zero]
    exact zpow_nonneg zero_le_two _
  · exact nonNegOrInf_of_fin trivial (zpow_nonneg zero_le_two _)
  · have n1 : l ++ [false] ≠ [true] := fun e => by
      have := congrArg List.getLast? e; simp at this
    have n2 : l ++ [false] ≠ [true, true] := fun e => by
      have := congrArg List.getLast? e; simp at this
    have h' : s = 1 := by simpa [n1, n2] using h
    omega
  · have h' : s = 1 := by simpa using h
    omega

end adjoint.adjoint_defect

#print axioms adjoint.adjoint_defect.amplitudes.contract
#print axioms adjoint.adjoint_defect.synthesis.contract
#print axioms adjoint.adjoint_defect.synthesis.exists_result
