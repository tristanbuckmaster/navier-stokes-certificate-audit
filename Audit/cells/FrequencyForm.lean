import Audit.cells.FrequencyFormCalls
import Audit.cells.FrequencyFormKernelCalls
import Audit.cells.elimination
import Audit.arith.balls

/-!
# `FrequencyForm` of `cells/elimination.py`: `__init__`, `block`, `blocks`

The page is `Audit/cells/elimination.md`. Each function has a model of its rounded steps and a statement
`<function>.Contract : Prop` with the conclusions of the page. A statement is a theorem only where a theorem with the
name `<function>.contract` follows. The proofs are in `FrequencyFormProofs.lean` (`blocks`), `FrequencyFormInit.lean`
(`__init__`) and `FrequencyFormBlock.lean` (`block`). Further theorems: `FrequencyFormSum.lean` (the sum over the
modes), `FrequencyFormSecond.lean` (the second way of `blocks`), `FrequencyFormAfter.lean` (`block` after `__init__`).

The calls. `short_product_batch` is the model of `Common/MatrixCallsBatch.lean`; `evaluate`, `row_norms`,
`to_integers` with `quantise` and `add_to_diagonal` are in `FrequencyFormCalls.lean` and
`FrequencyFormKernelCalls.lean`; `product_nt`, `mm`, `hm` and `accumulate` are in `arith/backends.lean`. The contracts
of the long products assume `BackendFits` (the tables of moduli fit). That a run of `blocks` or `block` ends without a
report is not shown.

Glue, outside of this file: the loops over the size classes and the groups of frequencies, the copies of one piece for
several frequencies, the dictionary that `blocks` returns, the repetition of one frequency for all rows of a mode, and
the report fields (`n_fronts`, `eps`, `allowance`, `eps_y`).
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends arith.kernels.balls
open scoped Matrix ComplexOrder

namespace cells.elimination

/-! ### `short_product_batch` on a batch of square matrices -/

/-- `short_product_batch` as `inverse_factor` calls it. -/
noncomputable def batch_mul (M : ArithModel) {nb n : ℕ} : BatchProduct nb n := fun A B =>
  arith.MatrixCalls.batch_plain M A B

/-! ### `blocks` -/

/-- A stored pair as a ball with radius 0 (lines 541-543). -/
noncomputable def ballOfPair (p : PairOf .complex) : ComplexBall :=
  ⟨(p.hi : ComplexF).1, (p.lo : ComplexF).1, (p.hi : ComplexF).2, (p.lo : ComplexF).2, float64Zero⟩

/-- The second way, for one member (lines 531-544). The weights only scale, any values. `eliminate_front` runs only
with `n_raised = 0`, which is the test of line 539. -/
noncomputable def FrequencyForm.blocks.second (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val)
    (frexpExp : ℝ → ℤ) {kx r : ℕ} (S : BallMat .complex (kx + r) (kx + r)) : Prog (BallMat .complex r r) := do
  let weights ← Prog.any fun _ : Option (ℕ × (ℕ → Float64Val)) => True
  let P ← arith.front.form_below_ball M Lb clampNaN frexpExp (k := .complex) S 2 weights
  let weights2 ← Prog.any fun _ : Option (ℕ → Float64Val) => True
  let report ← arith.front.eliminate_front M Lb P.1 kx (lit M (1 / 10 ^ 21)) 3 1 weights2 90 0 512 (4 * 10 ^ 9)
  pure fun i j => ballOfPair (report.mat (Fin.natAdd kx i) (Fin.natAdd kx j))

open Classical in
/-- **`blocks`**, lines 503-552, for one batch: `nb` members of one size class, member `z` with the frequency `ω z`.
The unknowns of a member are `kx` unknowns `ξ` and after them `r` unknowns `(x, κ)`; `nu` is the number of rows.
The result: the batch `S`, for each member whether it took the first way, and the mark of the fault word. -/
noncomputable def FrequencyForm.blocks (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val)
    (frexpExp : ℝ → ℤ) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool) (smw : ℕ)
    {nb kx r nu : ℕ} (A : Fin nb → BallMat .complex (kx + r) (kx + r))
    (U Cx : Fin nb → BallMat .complex nu (kx + r)) (D0 Cu CuH C2 : Fin nb → BallMat .complex nu nu)
    (ω : Fin nb → ℚ) : Prog ((Fin nb → BallMat .complex r r) × (Fin nb → Bool) × Bool) := do
  -- 506-507: the frequencies
  let o ← Prog.each fun z => arith.balls.rational_to_ball M (ω z)
  -- 508-510
  let D ← Prog.each fun z => calls.evaluate_D M (o z) (C2 z) (D0 z) (Cu z) (CuH z)
  let (L, eps, f₁) ← inverse_factor M ar dispatch smw true (batch_mul M) D false
  let Bu ← Prog.each fun z => calls.evaluate_Bu M (o z) (U z) (Cx z)
  -- 517-519
  let Z ← arith.MatrixCalls.batch_plain M L Bu
  let G ← arith.MatrixCalls.batch_adj M Z.1 Z.1
  let S ← Prog.each fun z => calls.evaluate_S_first M (A z) (G.1 z) (BallOf.point (k := .real) (eps z))
  -- 521-526
  let (L₂, eps₂, f₂) ← inverse_factor M ar dispatch smw true (batch_mul M)
    (fun z => hermLower fun i j => S z (Fin.castAdd r i) (Fin.castAdd r j)) true
  let Z₂ ← arith.MatrixCalls.batch_plain M L₂ (fun z i j => S z (Fin.castAdd r i) (Fin.natAdd kx j))
  let G₂ ← arith.MatrixCalls.batch_adj M Z₂.1 Z₂.1
  let T ← Prog.each fun z => calls.evaluate_S_second M (fun i j => S z (Fin.natAdd kx i) (Fin.natAdd kx j))
    (G₂.1 z) (BallOf.point (k := .real) (M.mul_rn (lit M 2) (eps₂ z)))
  -- 528-544: the first way for `eps < 10^-17`, the second way for the other members
  let out ← Prog.each fun z =>
    if (eps₂ z).lt (lit M (1 / 10 ^ 17)) then (pure (T z, true) : Prog (BallMat .complex r r × Bool))
    else FrequencyForm.blocks.second M Lb clampNaN frexpExp (S z) >>= fun S' => pure (S', false)
  pure (fun z => (out z).1, fun z => (out z).2,
    f₁ || f₂ || Z.2 || G.2 || Z₂.2 || G₂.2)

/-- The conclusions of `blocks` for one member. `A0`, `B`, `D` are the exact blocks of the member form
`M((ζ), u) = ζ* A0 ζ + 2 Re u* B ζ - u* D u`, with `ζ = (ξ, x, κ)`. `first` says that the member took the first way.
1. `D` and the `ξξ` block after the elimination of `u` are positive definite.
2. The lower triangle of `S` encloses, in the weak sense, that of a Hermitian `T` below `inf_ξ sup_u M`.
3. In the first way all of `S` encloses `T`, and a column of the form that is 0 is 0 in `T`.
4. The diagonal of `S` with its imaginary words set to 0, as `hermitian_ball` and `batch_from_ball` set them, encloses
   that of `T` in the weak sense. With 2 this is what `CellLeaves.run.contract` asks of `S`. -/
def FrequencyForm.blocks.Claim {kx r nu : ℕ} (A0 : Matrix (Fin (kx + r)) (Fin (kx + r)) ℂ)
    (B : Matrix (Fin nu) (Fin (kx + r)) ℂ) (D : Matrix (Fin nu) (Fin nu) ℂ) (S : BallMat .complex r r)
    (first : Bool) : Prop :=
  D.PosDef ∧ ((A0 + Bᴴ * D⁻¹ * B).submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef ∧
  ∃ T : Matrix (Fin r) (Fin r) ℂ, T.IsHermitian ∧ (∀ i j, j ≤ i → EnclosesLow (S i j) (T i j)) ∧
    (first = true → EnclosesMat (k := .complex) S T ∧
      ∀ j, (∀ i, A0 i (Fin.natAdd kx j) = 0) → (∀ i, B i (Fin.natAdd kx j) = 0) → ∀ i, T i j = 0 ∧ T j i = 0) ∧
    (∀ i, EnclosesLow (zeroImag (S i i)) (T i i)) ∧
    ∀ (ξ : Fin kx → ℂ) (y : Fin r → ℂ), ∃ u : Fin nu → ℂ,
      Cells.qf T y ≤ Cells.qf A0 (Fin.append ξ y) + 2 * (star u ⬝ᵥ (B *ᵥ Fin.append ξ y)).re - Cells.qf D u

/-- **`blocks`** (`elimination.md`), for one batch. The exact matrices of member `z`: `A0 = A`, `U0 = F_uz`,
`C0 = C_z`, `F0 = F_uu`, `E0 = C_u`, `H0 = C_2`. They are what `__init__` concludes for the pieces. -/
def FrequencyForm.blocks.Contract : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb → ∀ (clampNaN : Float64Val), clampNaN = .nan →
  ∀ (frexpExp : ℝ → ℤ), (∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) → (∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) →
  ∀ (ar : arith.MatrixCallsLong.Backend), arith.MatrixCallsLong.BackendFits ar → ∀ (dispatch : Bool) (smw : ℕ),
  ∀ (nb kx r nu : ℕ), kx + r + 256 < 2 ^ 32 → kx ≤ 2 ^ 20 → nu ≤ 2 ^ 20 →
  ∀ (A : Fin nb → BallMat .complex (kx + r) (kx + r)) (U Cx : Fin nb → BallMat .complex nu (kx + r))
    (D0 Cu CuH C2 : Fin nb → BallMat .complex nu nu) (ω : Fin nb → ℚ)
    (A0 : Fin nb → Matrix (Fin (kx + r)) (Fin (kx + r)) ℂ) (U0 C0 : Fin nb → Matrix (Fin nu) (Fin (kx + r)) ℂ)
    (F0 E0 H0 : Fin nb → Matrix (Fin nu) (Fin nu) ℂ),
  (∀ z, (A0 z).IsHermitian) → (∀ z, (F0 z).IsHermitian) → (∀ z, (H0 z).IsHermitian) →
  (∀ z, EnclosesMat (A z) (A0 z)) → (∀ z, EnclosesMat (U z) (U0 z)) → (∀ z, EnclosesMat (Cx z) (C0 z)) →
  (∀ z, EnclosesMat (D0 z) (F0 z)) → (∀ z, EnclosesMat (Cu z) (E0 z)) → (∀ z, EnclosesMat (CuH z) (E0 z)ᴴ) →
  (∀ z, EnclosesMat (C2 z) (H0 z)) →
  ∀ (S : Fin nb → BallMat .complex r r) (first : Fin nb → Bool),
    (S, first, false) ∈ FrequencyForm.blocks M Lb clampNaN frexpExp ar dispatch smw A U Cx D0 Cu CuH C2 ω →
  ∀ z, FrequencyForm.blocks.Claim (A0 z) (U0 z + ((ω z : ℝ) : ℂ) • C0 z)
    (((ω z : ℝ) : ℂ) ^ 2 • H0 z - F0 z - ((ω z : ℝ) : ℂ) • (E0 z + (E0 z)ᴴ)) (S z) (first z)

/-! ### `block` -/

open Classical in
/-- **`block`**, lines 437-489, on balls. `ω i` is the frequency of the mode of row `i`. The weights `w` are powers of
two and only scale; the factor `L` is a proposal. -/
noncomputable def FrequencyForm.block (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val)
    (frexpExp : ℝ → ℤ) (B1 B2 : arith.MatrixCallsLong.Backend) {n nu : ℕ} (Bx : PairMat .complex n n) (Ut Cxt : BallMat .complex n nu)
    (D0 Cu CuH C2 : BallMat .complex nu nu) (ω : Fin nu → ℚ) : Prog (PairMat .complex n n × Bool) := do
  let o ← Prog.each fun i => arith.balls.rational_to_ball M (ω i)
  let w ← Prog.any fun w : Fin nu → Float64Val => ∀ i, IsPow2Float64 (w i)
  let D ← calls.evaluate_WDW M o w D0 Cu CuH C2
  let L ← Prog.any fun _ : Arr .complex nu nu => True
  -- 470: `Nn = L D L*`
  let LD ← BallBackend.product_nt M B1 (k₁ := .complex) (k₂ := .complex) (BallBackend.data L)
    (fun i j => BallOf.conj (D i j))
  let Nn ← BallBackend.product_nt M B1 (k₁ := .complex) (k₂ := .complex) LD.1
    (fun i j => BallOf.conj (BallBackend.data L i j))
  -- 473-476
  let norm ← _line_sums_bound M Nn.1
  let v := M.mul_rn norm (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))
  Prog.require v.IsFin
  let eps : ℝ := max (v.val - 1) 0
  Prog.require (eps < (lit M (1 / 10 ^ 6)).val ∧ nu < 8192)
  -- 478-485
  let Bt ← calls.evaluate_Bt M o w (1 - max (elimination.ratOf v - 1) 0 - 1 / 2 ^ 36) Ut Cxt
  let K ← BallBackend.product_nt M B2 (k₁ := .complex) (k₂ := .complex) Bt (BallBackend.data L)
  let e ← calls.row_norms M K.1
  let q ← calls.to_integers_quantise M fun i a => PairOf.ofBall (k := .complex) (K.1 i a)
  let e' : Fin n → Float64Val := fun i => M.mul_rn (M.add_rn (e i) (q.2.1 i)) (lit M (1 + (2 : ℝ) ^ (-50 : ℤ)))
  let G ← arith.front.gram_lower_bound M Lb clampNaN frexpExp (k := .complex) (fun a i => q.1 i a) (some Bx) 72 2
  Prog.require G.noFault
  -- 487-488: `loss = max (e² factor) 2^-600`; `clamp` hands on "not a number"
  let factor := M.mul_rn (M.mul_rn (lit M (201 / 100 * 2 ^ 36)) (lit M n)) (lit M (1 + (2 : ℝ) ^ (-40 : ℤ)))
  let loss : Fin n → Float64Val := fun i =>
    let x := M.mul_rn (M.mul_rn (e' i) (e' i)) factor
    if x.lt (lit M ((2 : ℝ) ^ (-600 : ℤ))) then lit M ((2 : ℝ) ^ (-600 : ℤ)) else x
  let P ← calls.add_to_diagonal M G.mat loss
  pure (P, LD.2 || Nn.2 || K.2 || q.2.2)

/-- **`block`** (`elimination.md`). `A0` is the block `A`, `U0 = F_uz`, `C0 = C_z` (the pieces hold their transposes),
`F0 = F_uu`, `E0 = C_u`, `H0 = C_2`. The hypothesis on `Bx` is what `__init__` concludes: if its words are finite, a
pair below `A0` with a real diagonal. `C_2` has no entry between rows of different frequencies. The size `n < 2^22` is a memory bound. `B1`, `B2` are the backend objects of 64 and 80 bits
(lines 464-467).

Conclusion: if the lower triangle of the result is finite, then for every `z` there is a `u` with
`z* P z ≤ z* A0 z + 2 Re u* B z - u* D u`. The last link of the page, up to `sup_u inf_y q_ω` after `__init__`, is
`FrequencyForm.block.after_init` in `FrequencyFormAfter.lean`. -/
def FrequencyForm.block.Contract : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb → ∀ (clampNaN : Float64Val), clampNaN = .nan →
  ∀ (frexpExp : ℝ → ℤ), (∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) → (∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) →
  ∀ (B1 B2 : arith.MatrixCallsLong.Backend), arith.MatrixCallsLong.BackendFits B1 →
    arith.MatrixCallsLong.BackendFits B2 →
  ∀ (n nu : ℕ), n < 2 ^ 22 →
  ∀ (Bx : PairMat .complex n n) (Ut Cxt : BallMat .complex n nu) (D0 Cu CuH C2 : BallMat .complex nu nu)
    (ω : Fin nu → ℚ) (A0 : Matrix (Fin n) (Fin n) ℂ) (U0 C0 : Matrix (Fin nu) (Fin n) ℂ)
    (F0 E0 H0 : Matrix (Fin nu) (Fin nu) ℂ),
  F0.IsHermitian → H0.IsHermitian → (∀ i j, H0 i j ≠ 0 → ω i = ω j) →
  (Bx.LowerFin → (∀ i, arith.front.part (k := .complex) (Bx i i).hi 1 = float64Zero ∧
      arith.front.part (k := .complex) (Bx i i).lo 1 = float64Zero) ∧
    ∀ x, Cells.qf Bx.herm x ≤ Cells.qf A0 x) → EnclosesMat Ut U0ᵀ → EnclosesMat Cxt C0ᵀ →
  EnclosesMat D0 F0 → EnclosesMat Cu E0 → EnclosesMat CuH E0ᴴ → EnclosesMat C2 H0 →
  ∀ P : PairMat .complex n n,
    (P, false) ∈ FrequencyForm.block M Lb clampNaN frexpExp B1 B2 Bx Ut Cxt D0 Cu CuH C2 ω → P.LowerFin →
  let Om : Matrix (Fin nu) (Fin nu) ℂ := Matrix.diagonal fun i => ((ω i : ℝ) : ℂ)
  let B := U0 + Om * C0
  let D := Om * H0 * Om - F0 - Om * E0 - E0ᴴ * Om
  ∀ z : Fin n → ℂ, ∃ u : Fin nu → ℂ,
    Cells.qf P.herm z ≤ Cells.qf A0 z + 2 * (star u ⬝ᵥ (B *ᵥ z)).re - Cells.qf D u

/-! ### `__init__` -/

/-- What the loop keeps: `F`, `C1`, `C2` and the mark of the fault word. -/
structure FrequencyForm.State (N nu : ℕ) where
  F : BallMat .complex N N
  C1 : BallMat .complex nu N
  C2 : BallMat .complex nu nu
  fault : Bool

/-- One own mode: `b` the order of `Hyy`, `ii` the touched and added columns, `t` its rows, `x` its unknowns `x`,
`H = Hyy`, `G = Fy`, `Y1 = Y[:, :b]`, `Y2 = Y[:, b:]`. -/
structure FrequencyForm.Mode (N nu : ℕ) where
  b : ℕ
  q : ℕ
  τ : ℕ
  κ : ℕ
  ii : Fin q → Fin N
  t : Fin τ → Fin nu
  x : Fin κ → Fin N
  H : BallMat .complex b b
  G : BallMat .complex b N
  Y1 : BallMat .complex τ b
  Y2 : BallMat .complex τ κ

/-- Lines 369-371: the panels of width 4096 of `F[ii[a:], ii[a:a+4096]] += f Z* Z`. -/
noncomputable def FrequencyForm.__init__.panels (M : ArithModel) (ar : arith.MatrixCallsLong.Backend)
    (dispatch : Bool) (smw : ℕ) (keepLow : Bool) {N b q : ℕ} (Z : BallMat .complex b q) (ii : Fin q → Fin N) (f : ℚ)
    (F : BallMat .complex N N) : Prog (BallMat .complex N N × Bool) :=
  (List.range ((q + 4095) / 4096)).foldlM (fun s k => do
    let col : Fin (q - k * 4096) → Fin q := fun a => ⟨k * 4096 + a.val, by have := a.isLt; omega⟩
    let first : Fin (min 4096 (q - k * 4096)) → Fin (q - k * 4096) := fun a => Fin.castLE (min_le_right _ _) a
    let P ← BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) (fun i a => Z i (col a))
      (fun i a => Z i (col (first a)))
    let F' ← BallBackend.accumulate M keepLow (k := .complex) s.1 (fun a => ii (col a))
      (fun a => ii (col (first a))) P.1 f
    pure (F'.1, s.2 || P.2 || F'.2)) (F, false)

/-- **The body of the loop over the own modes**, lines 356-378. `keepLow` is the switch of the backend object that
`accumulate` reads. `f = 1 / (1 - eps)` is an exact fraction, as in the program. -/
noncomputable def FrequencyForm.__init__.mode (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) (keepLow : Bool) {N nu : ℕ} (m : FrequencyForm.Mode N nu)
    (s : FrequencyForm.State N nu) : Prog (FrequencyForm.State N nu) := do
  let (L, eps, f₀) ← inverse_factor (nb := 1) M ar dispatch smw false
    (mm_each M ar dispatch smw) (fun _ => hermLower m.H) false
  let f : ℚ := 1 / (1 - ratOf (eps 0))
  let Z0 ← BallBackend.mm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) (L 0) (fun i a => m.G i (m.ii a))
  let Z1 ← BallBackend.mm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) (L 0)
    (BallBackend.adjoint (k := .complex) m.Y1)
  let F ← FrequencyForm.__init__.panels M ar dispatch smw keepLow Z0.1 m.ii (-f) s.F
  let P10 ← BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) Z1.1 Z0.1
  let C1a ← BallBackend.accumulate M keepLow (k := .complex) s.C1 m.t m.ii P10.1 (-f)
  let C1b ← BallBackend.accumulate M keepLow (k := .complex) C1a.1 m.t m.x m.Y2 1
  let P11 ← BallBackend.hm M ar dispatch smw (k₁ := .complex) (k₂ := .complex) Z1.1 Z1.1
  let C2 ← BallBackend.accumulate M keepLow (k := .complex) s.C2 m.t m.t P11.1 f
  pure ⟨F.1, C1b.1, C2.1,
    s.fault || f₀ || Z0.2 || Z1.2 || F.2 || P10.2 || C1a.2 || C1b.2 || P11.2 || C2.2⟩

/-- **`__init__`, lines 339-378**: the loop over the own modes, from zero `C1` and `C2`. -/
noncomputable def FrequencyForm.__init__ (M : ArithModel) (ar : arith.MatrixCallsLong.Backend) (dispatch : Bool)
    (smw : ℕ) (keepLow : Bool) {N nu nm : ℕ} (m : Fin nm → FrequencyForm.Mode N nu)
    (F : BallMat .complex N N) : Prog (FrequencyForm.State N nu) :=
  (List.finRange nm).foldlM (fun s p => FrequencyForm.__init__.mode M ar dispatch smw keepLow (m p) s)
    ⟨F, fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero),
      fun _ _ => BallOf.point (k := .complex) (float64Zero, float64Zero), false⟩

/-- The pieces of a coupled cell (lines 381-397), in the order of the program. -/
structure FrequencyForm.Coupled (n nu : ℕ) where
  Bx : PairMat .complex n n
  Ut : BallMat .complex n nu
  D0 : BallMat .complex nu nu
  Cxt : BallMat .complex n nu
  Cu : BallMat .complex nu nu
  CuH : BallMat .complex nu nu
  C2 : BallMat .complex nu nu

/-- Lines 381-397. The weights only scale, any values. -/
noncomputable def FrequencyForm.__init__.coupled (M : ArithModel) (Lb : ArithLibsV5) (clampNaN : Float64Val)
    (frexpExp : ℝ → ℤ) {n nu : ℕ} (s : FrequencyForm.State (n + nu) nu) : Prog (FrequencyForm.Coupled n nu) := do
  let weights ← Prog.any fun _ : Option (ℕ × (ℕ → Float64Val)) => True
  let P ← arith.front.form_below_ball M Lb clampNaN frexpExp (k := .complex)
    (fun i j => s.F (Fin.castAdd nu i) (Fin.castAdd nu j)) 0 weights
  let Cu : BallMat .complex nu nu := fun i j => s.C1 i (Fin.natAdd n j)
  pure ⟨P.1, fun i j => s.F (Fin.natAdd n j) (Fin.castAdd nu i),
    hermLower fun i j => s.F (Fin.natAdd n i) (Fin.natAdd n j),
    fun i j => s.C1 j (Fin.castAdd nu i), Cu, BallBackend.adjoint (k := .complex) Cu, s.C2⟩

/-- The seven pieces of one mode of an uncoupled cell (lines 399-422). -/
structure FrequencyForm.Member (a τ : ℕ) where
  A : BallMat .complex a a
  U : BallMat .complex τ a
  D0 : BallMat .complex τ τ
  Cx : BallMat .complex τ a
  Cu : BallMat .complex τ τ
  CuH : BallMat .complex τ τ
  C2 : BallMat .complex τ τ

/-- Lines 409-422 for one mode: `x` its unknowns `(x, κ)`, increasing, the last `n_cols` the added columns; `t` its
rows. `owner` says that the mode is `hold_owner`. -/
noncomputable def FrequencyForm.__init__.member {n nu a τ : ℕ} (s : FrequencyForm.State (n + nu) nu)
    (x : Fin a → Fin n) (t : Fin τ → Fin nu) (n_cols : ℕ) (owner : Bool) : FrequencyForm.Member a τ :=
  let X0 : BallMat .complex a a := fun i j =>
    if owner = false ∧ a - n_cols ≤ i.val ∧ a - n_cols ≤ j.val
    then BallOf.point (k := .complex) (float64Zero, float64Zero)
    else s.F (Fin.castAdd nu (x i)) (Fin.castAdd nu (x j))
  let Cu : BallMat .complex τ τ := fun i j => s.C1 (t i) (Fin.natAdd n (t j))
  ⟨hermLower X0, fun i j => s.F (Fin.natAdd n (t i)) (Fin.castAdd nu (x j)),
    hermLower fun i j => s.F (Fin.natAdd n (t i)) (Fin.natAdd n (t j)),
    fun i j => s.C1 (t i) (Fin.castAdd nu (x j)), Cu, BallBackend.adjoint (k := .complex) Cu,
    fun i j => s.C2 (t i) (t j)⟩

/-! #### The exact matrices of `__init__` -/

/-- `E u = u` placed at the rows `t`. -/
noncomputable def atRows {nu τ : ℕ} (t : Fin τ → Fin nu) : Matrix (Fin nu) (Fin τ) ℂ :=
  Matrix.of fun i a => if i = t a then 1 else 0

/-- `F - Σ f |L G|²`. -/
noncomputable def Fz {N nm : ℕ} {b : Fin nm → ℕ} (F0 : Matrix (Fin N) (Fin N) ℂ)
    (G : ∀ p, Matrix (Fin (b p)) (Fin N) ℂ) (L : ∀ p, Matrix (Fin (b p)) (Fin (b p)) ℂ) (f : Fin nm → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  F0 - ∑ p, (f p : ℂ) • ((L p * G p)ᴴ * (L p * G p))

/-- `C1 = Σ E (V'' x - f (L V'*)* (L G))`. -/
noncomputable def C1x {N nu nm : ℕ} (m : Fin nm → FrequencyForm.Mode N nu)
    (G : ∀ p, Matrix (Fin (m p).b) (Fin N) ℂ) (V1 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).b) ℂ)
    (V2 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).κ) ℂ) (L : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ)
    (f : Fin nm → ℝ) : Matrix (Fin nu) (Fin N) ℂ :=
  ∑ p, atRows (m p).t * (V2 p * (atRows (m p).x)ᵀ - (f p : ℂ) • ((L p * (V1 p)ᴴ)ᴴ * (L p * G p)))

/-- `C2 = Σ E (f |L V'*|²) Eᵀ`. -/
noncomputable def C2x {N nu nm : ℕ} (m : Fin nm → FrequencyForm.Mode N nu)
    (V1 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).b) ℂ) (L : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ)
    (f : Fin nm → ℝ) : Matrix (Fin nu) (Fin nu) ℂ :=
  ∑ p, atRows (m p).t * ((f p : ℂ) • ((L p * (V1 p)ᴴ)ᴴ * (L p * (V1 p)ᴴ))) * (atRows (m p).t)ᵀ

/-- **`__init__`** (`elimination.md`), lines 339-397. `n` unknowns `z`, `nu` rows `u`; `mo i` is the mode of row `i`.
`F0 = F°`, `H p`, `G p` the blocks of `y`, `V1 = V'`, `V2 = V''`.

Conclusions. Every `H p` is positive definite. There are exact factors `L p` and numbers `f p ≥ 1` such that with
`Fz`, `C1x`, `C2x` and `Om = diag (ω (mo i))`, `w = (z, u)`:
1. and 2. for all real `ω`, all `w` and `y`:
`q_ω(w, y) ≥ w* Fz w + 2 Re u* Om C1 w - u* Om C2 Om u`;
the loop's `F` (lower triangle), `C1`, `C2` enclose `Fz`, `C1x`, `C2x`, and `C2x` has no entry between two modes;
3. the pieces of a coupled cell enclose the blocks of these, and `Bx` is a pair below the block `zz`.
Conclusion 4 (uncoupled cells) is `__init__.MemberContract`. -/
def FrequencyForm.__init__.Contract : Prop :=
  ∀ (M : ArithModel) (Lb : ArithLibsV5), OutsideFactsV5 M Lb → ∀ (clampNaN : Float64Val), clampNaN = .nan →
  ∀ (frexpExp : ℝ → ℤ), (∀ v : ℝ, 0 < v → v < 2 ^ frexpExp v) → (∀ v : ℝ, 0 < v → (2 : ℝ) ^ (frexpExp v - 1) ≤ v) →
  ∀ (ar : arith.MatrixCallsLong.Backend), arith.MatrixCallsLong.BackendFits ar → ∀ (dispatch : Bool) (smw : ℕ) (keepLow : Bool),
  ∀ (n nu nm : ℕ), n + nu + 256 < 2 ^ 32 →
  ∀ (m : Fin nm → FrequencyForm.Mode (n + nu) nu) (mo : Fin nu → Fin nm)
    (F : BallMat .complex (n + nu) (n + nu)) (F0 : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ)
    (H : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ) (G : ∀ p, Matrix (Fin (m p).b) (Fin (n + nu)) ℂ)
    (V1 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).b) ℂ) (V2 : ∀ p, Matrix (Fin (m p).τ) (Fin (m p).κ) ℂ),
  (∀ p, (m p).b ≤ 2 ^ 20) → (∀ p, StrictMono (m p).ii) → (∀ p, Function.Injective (m p).t) →
  (∀ p, Function.Injective (m p).x) → (∀ p a, mo ((m p).t a) = p) →
  F0.IsHermitian → (∀ i j, j ≤ i → (F i j).Encloses (F0 i j)) →
  (∀ p, (H p).IsHermitian) → (∀ p i j, j ≤ i → ((m p).H i j).Encloses (H p i j)) →
  (∀ p, EnclosesMat (m p).G (G p)) → (∀ p i j, j ∉ Set.range (m p).ii → G p i j = 0) →
  (∀ p, EnclosesMat (m p).Y1 (V1 p)) → (∀ p, EnclosesMat (m p).Y2 (V2 p)) →
  ∀ s : FrequencyForm.State (n + nu) nu, s ∈ FrequencyForm.__init__ M ar dispatch smw keepLow m F → s.fault = false →
  (∀ p, (H p).PosDef) ∧
  ∃ (L : ∀ p, Matrix (Fin (m p).b) (Fin (m p).b) ℂ) (f : Fin nm → ℝ), (∀ p, 1 ≤ f p) ∧
    (∀ (ω : Fin nm → ℝ) (w : Fin (n + nu) → ℂ) (y : ∀ p, Fin (m p).b → ℂ),
      Cells.qf (Fz F0 G L f) w
        + 2 * (star (fun i => w (Fin.natAdd n i)) ⬝ᵥ
            (Matrix.diagonal (fun i => (ω (mo i) : ℂ)) *ᵥ (C1x m G V1 V2 L f *ᵥ w))).re
        - Cells.qf (C2x m V1 L f) (fun i => (ω (mo i) : ℂ) * w (Fin.natAdd n i))
      ≤ Cells.qf F0 w + ∑ p, (Cells.qf (H p) (y p) + 2 * (star (y p) ⬝ᵥ (G p *ᵥ w)).re
          + 2 * ω p * (star (fun a => w (Fin.natAdd n ((m p).t a))) ⬝ᵥ
              (V1 p *ᵥ y p + V2 p *ᵥ fun a => w ((m p).x a))).re)) ∧
    (∀ i j, j ≤ i → (s.F i j).Encloses (Fz F0 G L f i j)) ∧
    EnclosesMat s.C1 (C1x m G V1 V2 L f) ∧ EnclosesMat s.C2 (C2x m V1 L f) ∧
    (∀ i j, mo i ≠ mo j → C2x m V1 L f i j = 0) ∧
    ∀ P : FrequencyForm.Coupled n nu, P ∈ FrequencyForm.__init__.coupled M Lb clampNaN frexpExp s →
      (P.Bx.LowerFin → (∀ i, arith.front.part (k := .complex) (P.Bx i i).hi 1 = float64Zero ∧
          arith.front.part (k := .complex) (P.Bx i i).lo 1 = float64Zero) ∧
        ∀ x, Cells.qf P.Bx.herm x ≤ Cells.qf ((Fz F0 G L f).submatrix (Fin.castAdd nu) (Fin.castAdd nu)) x) ∧
      EnclosesMat P.Ut ((Fz F0 G L f).submatrix (Fin.natAdd n) (Fin.castAdd nu))ᵀ ∧
      EnclosesMat P.D0 ((Fz F0 G L f).submatrix (Fin.natAdd n) (Fin.natAdd n)) ∧
      EnclosesMat P.Cxt ((C1x m G V1 V2 L f).submatrix id (Fin.castAdd nu))ᵀ ∧
      EnclosesMat P.Cu ((C1x m G V1 V2 L f).submatrix id (Fin.natAdd n)) ∧
      EnclosesMat P.CuH ((C1x m G V1 V2 L f).submatrix id (Fin.natAdd n))ᴴ ∧
      EnclosesMat P.C2 (C2x m V1 L f)

/-- **`__init__`, conclusion 4**: what the pieces of one mode of an uncoupled cell enclose, given what the loop's
arrays enclose. The κκ block stands only in the owner. The identity "the sum of the member forms is the form" is
`FrequencyForm.sum_of_member_forms` in `FrequencyFormSum.lean`. -/
def FrequencyForm.__init__.MemberContract : Prop :=
  ∀ (n nu a τ n_cols : ℕ) (s : FrequencyForm.State (n + nu) nu) (x : Fin a → Fin n) (t : Fin τ → Fin nu)
    (owner : Bool) (Fz : Matrix (Fin (n + nu)) (Fin (n + nu)) ℂ) (C1 : Matrix (Fin nu) (Fin (n + nu)) ℂ)
    (C2 : Matrix (Fin nu) (Fin nu) ℂ),
  StrictMono x → StrictMono t → Fz.IsHermitian → (∀ i j, j ≤ i → (s.F i j).Encloses (Fz i j)) →
  EnclosesMat s.C1 C1 → EnclosesMat s.C2 C2 →
  let P := FrequencyForm.__init__.member s x t n_cols owner
  EnclosesMat P.A (Matrix.of fun i j => if owner = false ∧ a - n_cols ≤ i.val ∧ a - n_cols ≤ j.val then 0
    else Fz (Fin.castAdd nu (x i)) (Fin.castAdd nu (x j))) ∧
  EnclosesMat P.U (Fz.submatrix (Fin.natAdd n ∘ t) (Fin.castAdd nu ∘ x)) ∧
  EnclosesMat P.D0 (Fz.submatrix (Fin.natAdd n ∘ t) (Fin.natAdd n ∘ t)) ∧
  EnclosesMat P.Cx (C1.submatrix t (Fin.castAdd nu ∘ x)) ∧
  EnclosesMat P.Cu (C1.submatrix t (Fin.natAdd n ∘ t)) ∧
  EnclosesMat P.CuH (C1.submatrix t (Fin.natAdd n ∘ t))ᴴ ∧
  EnclosesMat P.C2 (C2.submatrix t t)

end cells.elimination
