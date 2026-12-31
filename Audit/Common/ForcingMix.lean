import Audit.Common.MatrixCalls
import Audit.Common.BoxCentreSamples

/-!
# `forcing_mix` of `orbit/box.py` (lines 227-231)

`parts` are the amplitudes of the forces, one for each point `p`, force `l` and key `k`. The call moves the forces to
the front (`permute(1, 0, 2).reshape(n_act, -1)`, a copy), takes the product `lam * forcing` by the one-pass kernel
(`short_product` with `summation="direct"`, `arith/balls.py:1030-1046`) and gives the result its shape back. `lam` is a
matrix of real balls with one row for each sum that is asked for.
-/

open NSOrbit NSOrbit.KitFloat Common
open arith.kernels.balls arith.kernels.short_products arith.MatrixCalls
open scoped Matrix BigOperators
open private addresses_inArr apart_outArr avoids_outside from Audit.Common.MatrixCalls

namespace orbit.box

/-- The forces, one row each; the columns run through the pairs (point, key). -/
def forcing_rows {P L K : ℕ} (parts : Fin P → Fin L → Fin K → ComplexBall) : BallMat .complex L (P * K) :=
  fun l c => parts (finProdFinEquiv.symm c).1 l (finProdFinEquiv.symm c).2

/-- `forcing_mix(lam, parts, n_act, shape)`, with the tests of `_direct_product` (line 1034). -/
noncomputable def forcing_mix (M : ArithModel) {R L P K : ℕ} (lam : BallMat .real R L)
    (parts : Fin P → Fin L → Fin K → ComplexBall) : Prog (Fin R → Fin P → Fin K → ComplexBall) := do
  Prog.require (L < 2048 ∧ R < 262144)
  let before := twoBlocks false true (flat lam) (flat (forcing_rows parts)) (R * L) (L * (P * K))
  let after ← short_product_direct M (directCall M .real .complex R L (P * K) L 1 false) ((P * K + 127) / 128)
    ((R + 3) / 4) before
  pure fun r p k => load_as_complex true after
    (directCall M .real .complex R L (P * K) L 1 false).out.toRead ((r.1 * (P * K) + (finProdFinEquiv (p, k)).1 : ℕ) : ℤ)

/-- **`forcing_mix`**: each entry of the result encloses `Σ_l λ_rl b_l`. -/
theorem forcing_mix.contract (M : ArithModel) {R L P K : ℕ} {lam : BallMat .real R L}
    {parts : Fin P → Fin L → Fin K → ComplexBall} {out : Fin R → Fin P → Fin K → ComplexBall}
    (h : out ∈ forcing_mix M lam parts) (Λ : Matrix (Fin R) (Fin L) ℂ) (hΛ : EnclosesMat (k := .real) lam Λ)
    (B : Fin P → Fin L → Fin K → ℂ) (hB : ∀ p l k, EnclosesC (parts p l k) (B p l k)) (r : Fin R) (p : Fin P)
    (k : Fin K) : EnclosesC (out r p k) (∑ l, Λ r l * B p l k) := by
  unfold forcing_mix at h
  simp only [Prog.mem_bind, Prog.mem_require, Prog.mem_pure] at h
  obtain ⟨-, ⟨few, -⟩, after, run, rfl⟩ := h
  set F := forcing_rows parts with hF
  set Y : Matrix (Fin L) (Fin (P * K)) ℂ := Matrix.of fun l c =>
    B (finProdFinEquiv.symm c).1 l (finProdFinEquiv.symm c).2 with hY
  have eF : EnclosesMat (k := .complex) F Y := fun l c => hB _ l _
  set before := twoBlocks false true (flat lam) (flat F) (R * L) (L * (P * K)) with hbefore
  have left : HoldsBlock before false 0 (R * L) (flat lam) := twoBlocks_left _ _ _ _ _ _
  have right : HoldsBlock before true (5 * ((R * L : ℕ) : ℤ)) (L * (P * K)) (flat F) := twoBlocks_right _ _ _ _ _ _
  set S := directCall M .real .complex R L (P * K) L 1 false with hS
  have fits : S.ConstantFits := by
    have c := arith.balls._short_constant.contract M (show L ≤ 4095 by omega)
    exact ⟨show L ≤ 2047 by omega, c.2.2.1, fun _ => c.2.2.2⟩
  set X' : ℕ → ℕ → ℂ := fun i s => if h : i < R ∧ s < L then Λ ⟨i, h.1⟩ ⟨s, h.2⟩ else 0 with hX'
  set Y' : ℕ → ℕ → ℂ := fun s j => if h : s < L ∧ j < P * K then Y ⟨s, h.1⟩ ⟨j, h.2⟩ else 0 with hY'
  have eX : ∀ (i : Fin R) (s : Fin L), X' i s = Λ i s := fun i s => by
    simp only [hX', dif_pos (show (i.1 < R ∧ s.1 < L) from ⟨i.2, s.2⟩), Fin.eta]
  have eY : ∀ (s : Fin L) (j : Fin (P * K)), Y' s j = Y s j := fun s j => by
    simp only [hY', dif_pos (show (s.1 < L ∧ j.1 < P * K) from ⟨s.2, j.2⟩), Fin.eta]
  have eb : ∀ (s j : ℕ), (0 : ℤ) + (s : ℤ) * ((P * K : ℕ) : ℤ) + (j : ℤ) * 1 = ((s * (P * K) + j : ℕ) : ℤ) :=
    fun s j => by push_cast; ring
  have ea : ∀ (i s : ℕ), (0 : ℤ) + (i : ℤ) * (L : ℤ) + (s : ℤ) * 1 = ((i * L + s : ℕ) : ℤ) := fun i s => by
    push_cast; ring
  have holds : S.Holds before 0 0 X' Y' := by
    refine ⟨fun i (hi : i < R) s (hs : s < L) => ?_, fun s (hs : s < L) j (hj : j < P * K) => ?_⟩
    · have := stored_block left (place_lt hs hi) (flat_at lam ⟨i, hi⟩ ⟨s, hs⟩) (hΛ ⟨i, hi⟩ ⟨s, hs⟩)
      rw [← eX ⟨i, hi⟩ ⟨s, hs⟩, ← ea] at this
      exact this
    · have := stored_block right (place_lt hj hs) (flat_at (k := .complex) F ⟨s, hs⟩ ⟨j, hj⟩)
        (eF ⟨s, hs⟩ ⟨j, hj⟩)
      rw [← eY ⟨s, hs⟩ ⟨j, hj⟩, ← eb] at this
      exact this
  have apart : S.out.Apart (S.ca || S.cb) ((S.nrow * S.ncol : ℕ) : ℤ) := apart_outArr _ _ _
  have input : S.InputApart ((S.nrow * S.ncol : ℕ) : ℤ) 0 0 := by
    refine ⟨fun i (hi : i < R) s (hs : s < L) x hx => ?_, fun s (hs : s < L) j (hj : j < P * K) x hx => ?_⟩
    · have hx' : x ∈ (inArr 0 (R * L)).addresses false (0 + (i : ℤ) * (L : ℤ) + (s : ℤ) * 1) := hx
      rw [ea] at hx'
      have := addresses_inArr (base := 0) (n := R * L) (Int.natCast_nonneg _)
        (by exact_mod_cast place_lt hs hi) hx'
      exact avoids_outside (Or.inl (by omega))
    · have hx' : x ∈ (inArr (5 * ((R * L : ℕ) : ℤ)) (L * (P * K))).addresses true
          (0 + (s : ℤ) * ((P * K : ℕ) : ℤ) + (j : ℤ) * 1) := hx
      rw [eb] at hx'
      have := addresses_inArr (base := 5 * ((R * L : ℕ) : ℤ)) (n := L * (P * K)) (Int.natCast_nonneg _)
        (by exact_mod_cast place_lt hj hs) hx'
      exact avoids_outside (Or.inl (by omega))
  have grid : S.ncol ≤ 128 * ((P * K + 127) / 128) ∧ S.nrow ≤ 4 * ((R + 3) / 4) := by
    show P * K ≤ _ ∧ R ≤ _
    omega
  obtain ⟨c1, -, -⟩ := short_product_direct.contract M S run grid fits holds apart input
  set c := finProdFinEquiv (p, k) with hc
  have st : Stored true after S.out.toRead ((r.1 * (P * K) + c.1 : ℕ) : ℤ) (S.entry X' Y' r c) :=
    (c1 r r.2 c c.2).1
  have entry : S.entry X' Y' r c = ∑ l, Λ r l * B p l k := by
    change (∑ s ∈ Finset.range L, X' r s * Y' s c) = _
    rw [← Fin.sum_univ_eq_sum_range fun s => X' r s * Y' s c]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eX, eY, hY, Matrix.of_apply, hc, Equiv.symm_apply_apply]
  rw [entry] at st
  exact (load_as_complex.contract _ _ _ _).2 _ st

/-- **The supplier of `cell_centre.MixEncloses`** (`Common/BoxCentreSamples.lean`). As at `orbit/box.py:1047` there is
one call, with one row `λ`, for each force component `c` and block `b` of nodes; the points of a call are the nodes.
`torus_samples` puts the results of the components one after the other: row `finProdFinEquiv (c, ν)`. -/
theorem forcing_mix.mixEncloses (M : ArithModel) {Bk nl nF nk : ℕ} {sz : Fin Bk → ℕ} {Pt : Type}
    (node : cell_centre.Node sz → Pt) {lam : BallMat .real 1 nl} (Λ : Fin nl → ℝ)
    (hΛ : ∀ l, BallOf.Encloses (k := .real) (lam 0 l) ((Λ l : ℝ) : ℂ))
    {parts : (b : Fin Bk) → Fin nF → Fin (sz b) → Fin nl → Fin nk → ComplexBall}
    (B : Fin nl → Fin nF → Pt → Fin nk → ℂ)
    (hB : ∀ b c ν l k, EnclosesC (parts b c ν l k) (B l c (node ⟨b, ν⟩) k))
    (out : (b : Fin Bk) → Fin nF → Fin 1 → Fin (sz b) → Fin nk → ComplexBall)
    (h : ∀ b c, out b c ∈ forcing_mix M lam (parts b c)) :
    cell_centre.MixEncloses node Λ B
      (fun b p => out b (finProdFinEquiv.symm p).1 0 (finProdFinEquiv.symm p).2) := by
  intro b c ν k
  have := forcing_mix.contract M (h b c) (Matrix.of fun _ l => ((Λ l : ℝ) : ℂ))
    (fun i l => by rw [Subsingleton.elim i 0]; exact hΛ l) (fun ν l k => B l c (node ⟨b, ν⟩) k) (hB b c) 0 ν k
  simpa only [Matrix.of_apply, Equiv.symm_apply_apply] using this

/-- There is a result if the two tests of the call hold. -/
theorem forcing_mix.exists_result (M : ArithModel) {R L P K : ℕ} (lam : BallMat .real R L)
    (parts : Fin P → Fin L → Fin K → ComplexBall) (few : L < 2048) (rows : R < 262144) :
    ∃ out, out ∈ forcing_mix M lam parts := by
  obtain ⟨after, run⟩ := exists_short_product_direct M (directCall M .real .complex R L (P * K) L 1 false)
    ((P * K + 127) / 128) ((R + 3) / 4)
    (twoBlocks false true (flat lam) (flat (forcing_rows parts)) (R * L) (L * (P * K)))
  unfold forcing_mix
  exact ⟨_, Prog.mem_bind.2 ⟨(), ⟨few, rows⟩, Prog.mem_bind.2 ⟨after, run, rfl⟩⟩⟩

end orbit.box

#print axioms orbit.box.forcing_mix.contract
#print axioms orbit.box.forcing_mix.mixEncloses
