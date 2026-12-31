import Audit.adjoint.AdjointCellChunks
import Audit.adjoint.AdjointCellQuadMath
import Audit.adjoint.field_algebra
import Audit.orbit.box
import Audit.Common.LostProducts

/-!
# `adjoint/adjoint_defect.py`: the columns VALUE and GRADIENT of `cell_bounds` (lines 475-482, 511-514)

Page: `adjoint_defect.md`, section `cell_bounds`, rows VALUE and GRADIENT of the table, Why (j), (m).

`cell_bounds.value_gradient.contract`: both columns are `>= 0` or `+inf`, and a finite column `S` satisfies
`E^(1/2) <= ((1+10^-9) S)^(1/2) + 10^-38`, the form that `dual_norm_bounds.Contract` assumes, where `E` is the sum over
the nodes of the weight times the mean over the torus of `(sum_i rho_i |W_i|^2) |zeta|^2`, for GRADIENT of
`(sum_i rho_i R^2 |grad W_i|^2) |zeta|^2`.

Assumed here: the balls of the samples (`synthesis.contract`), the node coordinates, held `rho_i` not below the exact
ones, the sizes `|W_i|, R |grad W_i|, |zeta| <= Y <= 10^80` (page, Why (m), last part), the weights.
NOT in Lean: that the mean over the sample points is the mean over the torus and the weighted sum the integral
(Why (a), (b)).

Model. A real tensor times a number is one product, `** 2` is one product, `.sum` is a sum in some order, `/ NS` is
`torch_div_number`. The loop over the tangents adds into `eV` and `eE`, which start at 0, so it is a fold in the order
of the tangents; a node gets the same numbers in whatever piece it lies. The loop over the pieces of nodes is covered
by `cell_bounds.sum_pieces`: here the column is formed on all nodes at once.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra orbit.box

/-! ## The program -/

/-- Line 479, at one sample: `square_norm` (column 0) or `gradient_square` (column 1) of a tangent, times `rho_i`. -/
noncomputable def cell_bounds.tangentSample (M : ArithModel) (c : Fin 2) (w : Fin 16 → Float64Val)
    (x q rho : Float64Val) : Float64Val :=
  M.mul_rn (![square_norm M w q, gradient_square M w x q] c) rho

/-- Line 480 at one node: `(4 * (err + (30 U) A).sum(0)) ** 2 * rho_i`. -/
noncomputable def cell_bounds.tangentError (M : ArithModel) (e A : Fin 16 → Float64Val) (rho : Float64Val) :
    Prog Float64Val := do
  let s ← Assume.torch.sum M fun k => M.add_rn (e k) (M.mul_rn (lit M (30 * u)) (A k))
  let f := M.mul_rn (lit M 4) s
  pure (M.mul_rn (M.mul_rn f f) rho)

/-- The number `1 + 1e-6`. -/
noncomputable def cell_bounds.oneMore (M : ArithModel) : Float64Val := M.add_rn (lit M 1) (lit M (1 / 10 ^ 6))

/-- Line 512, the second term, at one node: `1.1e6 * ((2 * (err + (10 U) A)[VALUES].sum(0)) ** 2)`. -/
noncomputable def cell_bounds.adjointError (M : ArithModel) (e A : Fin 16 → Float64Val) : Prog Float64Val := do
  let s ← Assume.torch.sum M fun v : Fin 3 => M.add_rn (e (cell_bounds.vals (by norm_num) v))
    (M.mul_rn (lit M (10 * u)) (A (cell_bounds.vals (by norm_num) v)))
  let f := M.mul_rn (lit M 2) s
  pure (M.mul_rn (lit M 1100000) (M.mul_rn f f))

/-- Lines 477-482: the entry of `eV` (or `eE`) after all tangents, from 0. -/
noncomputable def cell_bounds.overTangents (M : ArithModel) {T : ℕ} (y : Fin T → Float64Val) : Float64Val :=
  (List.ofFn y).foldl (fun s v => M.add_rn s v) float64Zero

/-- Lines 511-514 for one column and one adjoint: `smp`, `e`, `A` of the tangents, `zs`, `ez`, `Az` of the adjoint,
`wt` the held weights of this column. -/
noncomputable def cell_bounds.pairColumn (M : ArithModel) (c : Fin 2) {T N1 nn N2 : ℕ}
    (smp : Fin T → Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (e A : Fin T → Fin 16 → Fin nn → Float64Val)
    (rho : Fin T → Float64Val) (zs : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val)
    (ez Az : Fin 16 → Fin nn → Float64Val) (x q wt : Fin nn → Float64Val) : Prog Float64Val := do
  let terr ← Prog.each fun i => Prog.each fun nd =>
    cell_bounds.tangentError M (fun k => e i k nd) (fun k => A i k nd) (rho i)
  let aerr ← Prog.each fun nd => cell_bounds.adjointError M (fun k => ez k nd) (fun k => Az k nd)
  let t ← Prog.each fun nd => do
    let s ← Assume.torch.sum M fun p : Fin (N1 * N2) =>
      let n1 := (finProdFinEquiv.symm p).1
      let n2 := (finProdFinEquiv.symm p).2
      let y := M.add_rn (M.mul_rn (square_norm M (fun k => zs k n1 nd n2) (q nd)) (cell_bounds.oneMore M)) (aerr nd)
      let eV := cell_bounds.overTangents M fun i =>
        cell_bounds.tangentSample M c (fun k => smp i k n1 nd n2) (x nd) (q nd) (rho i)
      let eE := cell_bounds.overTangents M fun i => terr i nd
      M.mul_rn (M.add_rn (M.mul_rn eV (cell_bounds.oneMore M)) (M.mul_rn (lit M 1100000) eE)) y
    let d ← torch_div_number M s (lit M ((N1 * N2 : ℕ) : ℝ))
    pure (M.mul_rn d (wt nd))
  let r ← Assume.torch.sum M t
  pure (M.add_rn float64Zero r)

/-! ## The exact quantity and the statement -/

/-- `|W|^2`, or `R^2 |grad W|^2`, from the exact slots. -/
noncomputable def cell_bounds.exactOf (c : Fin 2) (w : Fin 16 → ℝ) (x q : ℝ) : ℝ :=
  ![square_norm_exact w q, gradient_square_exact w x q] c

def cell_bounds.value_gradient.Contract : Prop :=
  ∀ (M : ArithModel) (c : Fin 2) (T N1 nn N2 : ℕ)
    (smp : Fin T → Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (e A : Fin T → Fin 16 → Fin nn → Float64Val)
    (rho : Fin T → Float64Val) (zs : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val)
    (ez Az : Fin 16 → Fin nn → Float64Val) (x q wt : Fin nn → Float64Val)
    (w : Fin T → Fin 16 → Fin N1 → Fin nn → Fin N2 → ℝ) (z : Fin 16 → Fin N1 → Fin nn → Fin N2 → ℝ)
    (rhoe : Fin T → ℝ) (xe qe W : Fin nn → ℝ) (Y : ℝ),
    -- sizes, `defect/ranges.py:238, 244, 260`
    nn ≤ 10 ^ 4 → T ≤ 1000 → 1 ≤ N1 → N1 ≤ 403 → 1 ≤ N2 → N2 ≤ 403 →
    -- the node coordinates
    (∀ n, (x n).IsFin ∧ 0 ≤ xe n ∧ xe n ≤ 1 ∧ |(x n).val - xe n| ≤ 2 * u * xe n) →
    (∀ n, (q n).IsFin ∧ 0 < qe n ∧ qe n = 1 - xe n ^ 2 ∧ |(q n).val - qe n| ≤ 2 * u * qe n) →
    -- `rho_i`, line 476
    (∀ i, 0 ≤ rhoe i ∧ rhoe i ≤ 1 ∧ NonNegOrInf (rho i) ∧ ((rho i).IsFin → rhoe i ≤ (rho i).val)) →
    -- the samples, `synthesis.contract`
    (∀ i, cell_bounds.Sampled (smp i) (w i) (A i) (e i)) → cell_bounds.Sampled zs z Az ez →
    -- the sizes, Why (m)
    0 ≤ Y → Y ≤ 10 ^ 80 →
    (∀ i n1 n n2, cell_bounds.exactOf c (fun k => w i k n1 n n2) (xe n) (qe n) ≤ Y ^ 2) →
    (∀ n1 n n2, square_norm_exact (fun k => z k n1 n n2) (qe n) ≤ Y ^ 2) →
    -- the weights
    (∀ n, 0 ≤ W n ∧ W n ≤ 101 / 100 * 10 ^ 60 ∧ NonNegOrInf (wt n) ∧ ((wt n).IsFin → W n ≤ (wt n).val)) →
    ∀ S ∈ cell_bounds.pairColumn M c smp e A rho zs ez Az x q wt,
      NonNegOrInf S ∧ (S.IsFin →
        Real.sqrt (∑ n, W n * ((∑ n1, ∑ n2,
          (∑ i, rhoe i * cell_bounds.exactOf c (fun k => w i k n1 n n2) (xe n) (qe n)) *
            square_norm_exact (fun k => z k n1 n n2) (qe n)) / ((N1 * N2 : ℕ) : ℝ))) ≤
          Real.sqrt ((1 + 1 / 10 ^ 9) * S.val) + 1 / 10 ^ 38)

end adjoint.adjoint_defect
