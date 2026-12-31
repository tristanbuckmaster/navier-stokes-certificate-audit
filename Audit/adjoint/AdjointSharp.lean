import Audit.adjoint.AdjointCellRemainder
import Audit.adjoint.field_algebra

/-!
# `adjoint/adjoint_defect.py`: the columns SHARP and SHARP_ROUNDING of `cell_bounds` (lines 420-448)

Page: `adjoint_defect.md`, section `cell_bounds`: the row SHARP and SHARP_ROUNDING of the table, `analysis_diagonal`,
and Why (d), (k), (m).

`cell_bounds.sharp.contract`: for one adjoint and one cell, with the exact modes `gdiag` of the keys `(d, -d)` of the
three numbers `b_c = gradient_transpose(W_i, zeta_j)` at a node,
both columns are `>= 0` or `+inf`, and if they are finite
`(sum_i rho_i sum_nodes W H(gdiag))^(1/2) <= ((1+10^-9) SHARP)^(1/2) + ((1+10^-9) SHARP_ROUNDING)^(1/2) + 10^-100`.

The program loops over the tangents `i` and over pieces of the nodes. Here a BLOCK `t` is one pair (tangent, piece):
it has its own samples, nodes, bounds and held `rho_i`, and the columns are the rounded sequential sums over the
blocks, from 0. The split of the nodes into pieces and tangents is therefore arbitrary.

Assumed here, and supplied by other theorems of the page or not at all:
* the balls of the samples of `W_i` and `zeta_j` (`synthesis.contract`); the tables (`twiddle`); the node coordinates,
  now also `0 <= x`; the weights of the rule;
* the held weight is at least `(1 + 5 * 10^-10)` times the exact one. This is the factor `UP` of the program
  (page, Why (l), (m)); the theorem on `hardy` alone needs less;
* the sizes `A <= 10^80` of the finite bounds of `synthesis` (page, Why (m), from the data checks);
* `gA N1 N2 <= g <= 1` for the held `g = 2 g_A + 40 u`;
* at most `10^6` blocks (at most 1000 tangents, 625 pieces).
NOT proved anywhere in Lean:
* that `gdiag` are the modes of the part of `(grad W_i)^T zeta_j` with the keys `(d, -d)` (the meaning of the slots,
  Why (a)), and that the weighted sum over the nodes is the integral (Why (b));
* the sum over the cells.
The page allows the loss `10^-110` in these two columns; here it is `10^-100`.

Model. The first product is `product` of `arith/fma_products.py`. The product entry by entry of two complex arrays on
the card has a relative error `16 u` (L1) and loses at most `2^-1000`; a finite result comes from finite factors.
`sum(0)` of a complex array is a sum in some order in each part. The rest is as in `AdjointBoundsHardy.lean`.
-/

open NSOrbit NSOrbit.KitFloat Common

namespace adjoint.adjoint_defect

open adjoint.adjoint_defect.parts adjoint.field_algebra arith.fma_products arith.kernels.fma_product

/-! ### The program -/

/-- The product of two complex numbers on the card (`Y * diag1`, line 442). -/
def cell_bounds.diag_mul (a b : ComplexF) : Prog ComplexF := Prog.any fun w =>
  w.IsFin → a.IsFin ∧ b.IsFin ∧ ‖w.val - a.val * b.val‖ ≤ 16 * u * (‖a.val‖ * ‖b.val‖) + (2 : ℝ) ^ (-1000 : ℤ)

/-- Lines 439-442. `diag2 n d p` is part `p` of entry `(n, d)` of the real table, `diag1 n d` the complex table. -/
noncomputable def cell_bounds.analysis_diagonal (M : ArithModel) (lastError : List Bool → Prog ℤ) {N1 nn N2 J : ℕ}
    (y : Fin N1 → Fin nn → Fin N2 → Float64Val) (diag2 : Fin N2 → Fin (J + 1) → Fin 2 → Float64Val)
    (diag1 : Fin N1 → Fin (J + 1) → ComplexF) : Prog (Fin nn → Fin (J + 1) → ComplexF) := do
  let P ← product M lastError (k := .real) (rows := N1 * nn) (inner := N2) (cols := (J + 1) * 2)
    (fun r n2 => y (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 n2)
    (fun n2 c => diag2 n2 (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2)
  let V ← Prog.each fun n1 => Prog.each fun nd => Prog.each fun d => cell_bounds.diag_mul
    ((P (finProdFinEquiv (n1, nd)) (finProdFinEquiv (d, 0)) : Float64Val),
      (P (finProdFinEquiv (n1, nd)) (finProdFinEquiv (d, 1)) : Float64Val)) (diag1 n1 d)
  let re ← Prog.each fun nd => Prog.each fun d => Assume.torch.sum M fun n1 => (V n1 nd d).1
  let im ← Prog.each fun nd => Prog.each fun d => Assume.torch.sum M fun n1 => (V n1 nd d).2
  pure fun nd d => (re nd d, im nd d)

/-- The samples of the number `c` of `gradient_transpose(smp, fz, xa, qa)` (line 444). -/
noncomputable def cell_bounds.sharpSample (M : ArithModel) {N1 nn N2 : ℕ}
    (smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (fz : Fin 3 → Fin N1 → Fin nn → Fin N2 → Float64Val)
    (x q : Fin nn → Float64Val) (c : Fin 3) : Fin N1 → Fin nn → Fin N2 → Float64Val :=
  fun n1 nd n2 => gradient_transpose M (fun s => smp s n1 nd n2) (fun j => fz j n1 nd n2) (x nd) (q nd) c

/-- Lines 443-445 for one block: `hardy(G, 0, a, e, None, h0, wts['sharp'])`. -/
noncomputable def cell_bounds.sharp_term (M : ArithModel) (lastError : List Bool → Prog ℤ) {N1 nn N2 J : ℕ}
    (smp : Fin 16 → Fin N1 → Fin nn → Fin N2 → Float64Val) (fz : Fin 3 → Fin N1 → Fin nn → Fin N2 → Float64Val)
    (x q : Fin nn → Float64Val) (diag2 : Fin N2 → Fin (J + 1) → Fin 2 → Float64Val)
    (diag1 : Fin N1 → Fin (J + 1) → ComplexF) (h0 : Fin 3 → Fin (J + 1) → Float64Val)
    (wt : Fin nn → Float64Val) : Prog Float64Val := do
  let G ← Prog.each fun c => cell_bounds.analysis_diagonal M lastError (cell_bounds.sharpSample M smp fz x q c)
    diag2 diag1
  cell_bounds.hardy M x q (fun c nd d => G c nd d) (fun _ _ _ => float64Zero) (fun _ => false)
    (fun _ _ _ => (float64Zero, float64Zero)) (fun _ _ _ => float64Zero) h0 wt

/-- Lines 446-448 for one block, before the factor `rho_i`. `A`, `e` belong to `W_i` (16 slots), `Az`, `ez` to
`zeta_j` (3 numbers), `g` is the held `2 g_A + 40 u`. -/
noncomputable def cell_bounds.sharp_rounding_term (M : ArithModel) {N : ℕ} (A e : Fin 16 → Fin N → Float64Val)
    (Az ez : Fin 3 → Fin N → Float64Val) (g : Float64Val) (wt : Fin N → Float64Val) : Prog Float64Val := do
  let Aza ← Prog.each fun n => Assume.torch.sum M fun j => Az j n
  let eza ← Prog.each fun n => Assume.torch.sum M fun j => ez j n
  let Aa ← Prog.each fun n => Assume.torch.sum M fun s => A s n
  let er ← Prog.each fun n => Assume.torch.sum M fun s => e s n
  Assume.torch.sum M fun n =>
    let H := M.add_rn (M.add_rn (M.mul_rn (Aza n) (er n)) (M.mul_rn (eza n) (Aa n)))
      (M.mul_rn (M.mul_rn g (Aza n)) (Aa n))
    M.mul_rn (M.mul_rn (lit M 12) (M.mul_rn H H)) (wt n)

/-- `S += rho_i * s`, block after block, from 0. -/
noncomputable def cell_bounds.tangent_sum (M : ArithModel) {T : ℕ} (rho s : Fin T → Float64Val) : Float64Val :=
  (List.ofFn fun t => M.mul_rn (rho t) (s t)).foldl (fun S y => M.add_rn S y) float64Zero

/-- Lines 420-448 for one adjoint: the two columns. -/
noncomputable def cell_bounds.sharp (M : ArithModel) (lastError : List Bool → Prog ℤ) {N1 N2 J T : ℕ}
    {nn : Fin T → ℕ} (smp : (t : Fin T) → Fin 16 → Fin N1 → Fin (nn t) → Fin N2 → Float64Val)
    (fz : (t : Fin T) → Fin 3 → Fin N1 → Fin (nn t) → Fin N2 → Float64Val)
    (x q : (t : Fin T) → Fin (nn t) → Float64Val) (A e : (t : Fin T) → Fin 16 → Fin (nn t) → Float64Val)
    (Az ez : (t : Fin T) → Fin 3 → Fin (nn t) → Float64Val) (rho : Fin T → Float64Val)
    (diag2 : Fin N2 → Fin (J + 1) → Fin 2 → Float64Val) (diag1 : Fin N1 → Fin (J + 1) → ComplexF)
    (h0 : Fin 3 → Fin (J + 1) → Float64Val) (g : Float64Val) (wt : (t : Fin T) → Fin (nn t) → Float64Val) :
    Prog (Float64Val × Float64Val) := do
  let h ← Prog.each fun t => cell_bounds.sharp_term M lastError (smp t) (fz t) (x t) (q t) diag2 diag1 h0 (wt t)
  let s ← Prog.each fun t => cell_bounds.sharp_rounding_term M (A t) (e t) (Az t) (ez t) g (wt t)
  pure (cell_bounds.tangent_sum M rho h, cell_bounds.tangent_sum M rho s)

/-! ### The exact quantity and the statement -/

/-- The key `(d, -d)`. -/
def cell_bounds.diagKey {J : ℕ} (d : Fin (J + 1)) : ℤ × ℤ := (((d : ℕ) : ℤ), -((d : ℕ) : ℤ))

/-- The exact modes of the key `(d, -d)` of the number `c` of `gradient_transpose` of the exact fields at a node. -/
noncomputable def cell_bounds.gdiag {N1 nn N2 J : ℕ} (w : Fin 16 → Fin N1 → Fin nn → Fin N2 → ℝ)
    (z : Fin 3 → Fin N1 → Fin nn → Fin N2 → ℝ) (xe qe : Fin nn → ℝ) (c : Fin 3) (nd : Fin nn) (d : Fin (J + 1)) : ℂ :=
  TwoStep.coeff (fun n1 n2 => gradient_transpose_exact (fun s => w s n1 nd n2) (fun j => z j n1 nd n2) (xe nd) (qe nd) c)
    (cell_bounds.diagKey d).1 (cell_bounds.diagKey d).2

/-- `sum_blocks rho sum_nodes W sum_d H` of the exact modes. -/
noncomputable def cell_bounds.sharpExact (m : ℕ) {N1 N2 J T : ℕ} {nn : Fin T → ℕ} (ρe : Fin T → ℝ)
    (w : (t : Fin T) → Fin 16 → Fin N1 → Fin (nn t) → Fin N2 → ℝ)
    (z : (t : Fin T) → Fin 3 → Fin N1 → Fin (nn t) → Fin N2 → ℝ) (xe qe W : (t : Fin T) → Fin (nn t) → ℝ) : ℝ :=
  ∑ t, ρe t * ∑ n, W t n * ∑ d : Fin (J + 1), cell_bounds.form (qe t n) (cell_bounds.hExact m (cell_bounds.diagKey d))
    (cell_bounds.Cart (xe t n) (qe t n) (fun c => cell_bounds.gdiag (w t) (z t) (xe t) (qe t) c n d) 0)

/-- The weighted sum of the forms of the modes `v` of the keys `(d, -d)`, with the mode weights `hwt`. -/
noncomputable def cell_bounds.sharpForm {J T : ℕ} {nn : Fin T → ℕ} (ρe : Fin T → ℝ)
    (xe qe W : (t : Fin T) → Fin (nn t) → ℝ) (hwt : Fin (J + 1) → Fin 3 → ℝ)
    (v : (t : Fin T) → Fin 3 → Fin (nn t) → Fin (J + 1) → ℂ) : ℝ :=
  ∑ t, ρe t * ∑ n, W t n * ∑ d : Fin (J + 1),
    cell_bounds.form (qe t n) (hwt d) (cell_bounds.Cart (xe t n) (qe t n) (fun c => v t c n d) 0)

/-- **The columns SHARP and SHARP_ROUNDING.** -/
def cell_bounds.sharp.Contract : Prop :=
  ∀ (M : ArithModel) (lastError : List Bool → Prog ℤ) (N1 N2 J T m : ℕ) (nn : Fin T → ℕ)
    (smp : (t : Fin T) → Fin 16 → Fin N1 → Fin (nn t) → Fin N2 → Float64Val)
    (fz : (t : Fin T) → Fin 3 → Fin N1 → Fin (nn t) → Fin N2 → Float64Val)
    (x q : (t : Fin T) → Fin (nn t) → Float64Val) (A e : (t : Fin T) → Fin 16 → Fin (nn t) → Float64Val)
    (Az ez : (t : Fin T) → Fin 3 → Fin (nn t) → Float64Val) (rho : Fin T → Float64Val)
    (diag2 : Fin N2 → Fin (J + 1) → Fin 2 → Float64Val) (diag1 : Fin N1 → Fin (J + 1) → ComplexF)
    (h0 : Fin 3 → Fin (J + 1) → Float64Val) (g : Float64Val) (wt : (t : Fin T) → Fin (nn t) → Float64Val)
    (w : (t : Fin T) → Fin 16 → Fin N1 → Fin (nn t) → Fin N2 → ℝ)
    (z : (t : Fin T) → Fin 3 → Fin N1 → Fin (nn t) → Fin N2 → ℝ) (xe qe W : (t : Fin T) → Fin (nn t) → ℝ)
    (ρe : Fin T → ℝ),
    N1 ≤ 403 → N2 ≤ 403 → 2 * J + 1 ≤ N1 → 2 * J + 1 ≤ N2 → 3 ≤ m → T ≤ 10 ^ 6 → (∀ t, nn t ≤ 10 ^ 4) →
    -- the tables
    (∀ n d, (diag2 n d 0).IsFin ∧ (diag2 n d 1).IsFin ∧
      ‖(⟨(diag2 n d 0).val, (diag2 n d 1).val⟩ : ℂ) -
          TwoStep.rt N2 (((d : ℕ) : ℤ) * ((n : ℕ) : ℤ)) / (N2 : ℂ)‖ ≤ 40001 / 10000 * u / N2) →
    (∀ n d, (diag1 n d).IsFin ∧
      ‖(diag1 n d).val - TwoStep.rt N1 (-(((d : ℕ) : ℤ) * ((n : ℕ) : ℤ))) / (N1 : ℂ)‖ ≤ 40001 / 10000 * u / N1) →
    (∀ l s, s ∈ lastError (l ++ [false]) → s ≠ 0) → (∀ s, s ∈ lastError [false, true] → s ≠ 0) →
    -- the node coordinates
    (∀ t n, (x t n).IsFin ∧ 0 ≤ xe t n ∧ xe t n ≤ 1 ∧ |(x t n).val - xe t n| ≤ 2 * u * xe t n) →
    (∀ t n, (q t n).IsFin ∧ 0 ≤ qe t n ∧ qe t n = 1 - xe t n ^ 2 ∧ |(q t n).val - qe t n| ≤ 2 * u * qe t n) →
    -- the samples of `W_i` (16 slots) and of `zeta_j` (3 numbers), and the sizes of their bounds
    (∀ t, cell_bounds.Sampled (smp t) (w t) (A t) (e t)) → (∀ t, cell_bounds.Sampled (fz t) (z t) (Az t) (ez t)) →
    (∀ t s n, (A t s n).IsFin → (A t s n).val ≤ 10 ^ 80) →
    (∀ t j n, (Az t j n).IsFin → (Az t j n).val ≤ 10 ^ 80) →
    -- `rho_i`, the mode weights `h0`, the node weights, the held `2 g_A + 40 u`
    (∀ t, 0 ≤ ρe t ∧ NonNegOrInf (rho t) ∧ ((rho t).IsFin → ρe t ≤ (rho t).val ∧ (rho t).val ≤ 2)) →
    (∀ c d, NonNegOrInf (h0 c d) ∧ ((h0 c d).IsFin →
      (1 - u) * cell_bounds.hExact m (cell_bounds.diagKey d) c ≤ (h0 c d).val)) →
    (∀ t n, 0 ≤ W t n ∧ W t n ≤ 10 ^ 88 ∧ NonNegOrInf (wt t n) ∧
      ((wt t n).IsFin → (1 + 5 / 10 ^ 10) * W t n ≤ (wt t n).val)) →
    NonNegOrInf g → (g.IsFin → cell_bounds.gA N1 N2 ≤ g.val ∧ g.val ≤ 1) →
    ∀ r ∈ cell_bounds.sharp M lastError smp fz x q A e Az ez rho diag2 diag1 h0 g wt,
      NonNegOrInf r.1 ∧ NonNegOrInf r.2 ∧ (r.1.IsFin → r.2.IsFin →
      Real.sqrt (cell_bounds.sharpExact (J := J) m ρe w z xe qe W) ≤
        Real.sqrt ((1 + 1 / 10 ^ 9) * r.1.val) + Real.sqrt ((1 + 1 / 10 ^ 9) * r.2.val) + 1 / 10 ^ 100 ∧
      -- the two vectors: the held modes `v` and the errors; the second also with the larger weights
      ∃ v : (t : Fin T) → Fin 3 → Fin (nn t) → Fin (J + 1) → ℂ,
        let err := fun t c n d => cell_bounds.gdiag (w t) (z t) (xe t) (qe t) c n d - v t c n d
        let hsmall := fun d : Fin (J + 1) => cell_bounds.hExact m (cell_bounds.diagKey d)
        let hlarge := fun d : Fin (J + 1) => cell_bounds.hLarge m (cell_bounds.diagKey d)
        0 ≤ cell_bounds.sharpForm ρe xe qe W hsmall v ∧ 0 ≤ cell_bounds.sharpForm ρe xe qe W hsmall err ∧
        Real.sqrt (cell_bounds.sharpExact (J := J) m ρe w z xe qe W) ≤
          Real.sqrt (cell_bounds.sharpForm ρe xe qe W hsmall v) +
            Real.sqrt (cell_bounds.sharpForm ρe xe qe W hsmall err) ∧
        Real.sqrt (cell_bounds.sharpForm ρe xe qe W hsmall v) ≤
          Real.sqrt ((1 + 1 / 10 ^ 9) * r.1.val) + 1 / 10 ^ 100 ∧
        Real.sqrt (cell_bounds.sharpForm ρe xe qe W hsmall err) ≤
          Real.sqrt ((1 + 1 / 10 ^ 9) * r.2.val) + 1 / 10 ^ 100 ∧
        Real.sqrt (cell_bounds.sharpForm ρe xe qe W hlarge err) ≤
          Real.sqrt ((1 + 1 / 10 ^ 9) * r.2.val) + 1 / 10 ^ 100)

end adjoint.adjoint_defect
