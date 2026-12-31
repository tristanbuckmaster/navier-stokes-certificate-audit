# adjoint/field_algebra.py

Four formulas of vector analysis in the moving frame: the term (∇w)ᵀz − (w·∇)z, the squared length of a vector, the squared length of a gradient, and the product (∇w)ᵀz.
The file holds only sums, differences and products. The same lines are used in two ways: with formal symbols, to count degrees, and with arrays of samples on the card, to calculate.
The results go into the integrands of `adjoint/adjoint_defect.py` (degrees at :298-314, values at :454-531) and into the degrees of `adjoint/norms.py` (:99-100).

## Notation (used by all sections)

- u = 2⁻⁵³. RN is rounding to nearest. ":n" means line n of the file named last before it, or else of this file.
- R = |y|, x = cos θ, q = 1−x², s = √q = sin θ, D = R∂_R. A vector field is written F = (A, sB, sC) in the directions e_R, e_θ, e_φ.
- A field is handed on as a list of *slots*: 0-2 are A, DA, ∂ₓA. 3-5 are the same for B, 6-8 for C. 9-11 are ∂_φA, ∂_φB, ∂_φC. 12-14 are R·curl F, the second and third part divided by s. 15 is ∂_φA/q.
- For a list w with samples ŵ_i and numbers e_i, A_i with |ŵ_i − w_i| ≤ e_i, |w_i| ≤ A_i, |ŵ_i| ≤ A_i put: e_v, A_v = the sums over the slots 0, 3, 6, and e_a, A_a = the sums over all slots that the formula reads. For two lists the letter of the list is added: A_v(z), A_a(w).

**Assumptions common to all four functions.**
- (F1) The slots have the meaning above. *Caller: `adjoint/adjoint_defect.py:45-125` (`slots`), kind "W" for all lists used here; its section concludes it.* For z the slots 0-11 of kind "AL" have the same meaning.
- (F2) The samples and the numbers e, A are those of a real field at one point. *Caller: `synthesis` (`adjoint/adjoint_defect.py:236-257`), called at :430, 449, 511, 514; its section concludes it.*
- (F3) 0 ≤ x ≤ 1 and 0 < q ≤ 1; the held x̂, q̂ have a relative error of at most 2u and are ≤ 1. *Caller: `node_symbols` (`orbit/box.py:97-104`), from `node_ball` (`orbit/cell_grid.py:208-249`). Its conclusion 3 gives this if the radius of the ball is at most 2⁻⁶⁰ of the number: specification, `Audit/Common/Assumptions.md`, section 8, L4; a count in the source of FLINT 3.6.0 gives 2⁻²⁶².* The callers use only the high words of x and q and drop low word and radius (`adjoint/adjoint_defect.py:351`). Here an error of 20u would do, since the callers charge 40u, or 30u with a factor 4. *0 < q: the nodes lie inside the cells; data check `defect/ranges.py:242`.*
- (F4) +, − and × of arrays round each entry once, to nearest. *Specification: `Audit/Common/Assumptions.md`, sections 1 and 5.* The stage replaces only matrix products by its own (`arith/fma_products.py:164-175`: four kinds of matrix and inner products). The functions here use none of these.
- (F5) In the symbolic use +, − and × are those of polynomials, and a slot without a degree is the symbol 0. *Caller: `plan_cell` (`adjoint/adjoint_defect.py:281-291`) and `adjoint/norms.py:90-91`.*

**Infinite or missing numbers.** If a slot that a formula reads is infinite or not a number, then every returned number into which it enters is infinite or not a number: no comparison, maximum or division occurs, and x̂, q̂ are finite. Overflow gives the same. There is no other branch in this file.

**Very small lost numbers.** The last terms of the bounds below (2⁻¹⁰⁷¹, 2⁻⁵³⁶ and so on) are the loss λ of `Audit/Common/Words.md`, section 3. They belong to the λ of `cell_bounds` (`adjoint/adjoint_defect.py`), and are settled there in Why (m), for a run in which the stage `ranges` passed. In `gradient_transpose` the loss 2⁻¹⁰⁷²A_v(z) grows with z. It is paid in the same place: if a slot of w is present, then e_a(w) ≥ 2⁻¹⁰⁰⁰ (`synthesis`), so this loss is at most 2⁻⁷² of the charged term A_v(z)e_a(w). If no slot of w is present, all products with w are exactly 0 and nothing is lost.

**Symbolic use.** The returned polynomials are the formulas named under "Concludes", exactly. So the counted degree belongs to the same formula that is evaluated later. There is one source for both.

## `advection_pair` (lines 10-21)

**Assumes.**
- (F1) to (F5). It reads the slots 0-14 of w and 0-11 of z. No condition on the divergence of w or z is needed.
- The slots 12-14 of w are exactly R·curl w, not only close to it. *Caller: `slots`, as in (F1): the three are formed by formulas from the same coefficients.*

**Concludes.** One output, a list (a₁, a₂, a₃). No argument is changed.
1. Exactly calculated, (a₁, s·a₂, s·a₃) = R·[(∇w)ᵀz − (w·∇)z], where the component a of (∇w)ᵀz is Σ_b (∂_a w_b) z_b.
2. With samples: for each c the returned number differs from the exact a_c by at most
 A_v(z)e_a(w) + e_v(z)A_a(w) + A_v(w)e_a(z) + e_v(w)A_a(z) + 11u·[A_v(z)A_a(w) + A_v(w)A_a(z)] + 2⁻¹⁰⁷¹.

The caller charges the first four terms with the same letters, and 40u beside its own transform error in place of 11u (`adjoint/adjoint_defect.py:533-537`). The division by the held R there costs a few u more.

**Computes.** For a component f of g let ∂_f g = f₀·Dg − q·f₃·∂ₓg + f₆·∂_φg, which is R(f·∇) without the turning of the frame. Then
- a₁ = ∂_z A(w) − ∂_w A(z) + q(z₃w₁₄ − z₆w₁₃),
- a₂ = ∂_z B(w) − ∂_w B(z) + z₃w₀ − w₃z₀ + z₆w₁₂ − z₀w₁₄,
- a₃ = ∂_z C(w) − ∂_w C(z) + z₆w₀ − w₆z₀ + z₀w₁₃ − z₃w₁₂.

The argument x is not used.

**Why.** (∇w)ᵀz = (z·∇)w + z×curl w. In (z·∇)w − (w·∇)z the terms from the turning frame that are symmetric in z and w cancel; there remain z₃w₀ − w₃z₀ and z₆w₀ − w₆z₀. *Rounding:* each summand is a slot 0, 3 or 6 of one list times a slot of the other, with factor 1 or q; no pair occurs twice in one component. On its way it meets at most 10 factors 1±u, two of them for q̂. At most 16 products can underflow, each with loss 2⁻¹⁰⁷⁵. *Sample errors:* |ẑŵ − zw| ≤ |ẑ||ŵ−w| + |ẑ−z||w|. ∎

**In Lean.** `advection_pair.contract` (`field_algebra.lean`) has conclusions 1 and 2, for one sample of each slot. If a returned number is finite, every slot that it reads is finite. Assumed: the slots 12-14 of w are R·curl w, written as three equations (F1); |ŵ−w| ≤ e for a finite sample, |w| ≤ A, |ŵ| ≤ A, and the same for z (F2); 0 < q ≤ 1 and |q̂−q| ≤ 2u·q (F3). It also assumes e ≥ 0, which the errors of `synthesis` are. Not in Lean: the meaning of the other slots, the symbolic use (F5), and that arrays are handled entry by entry.

**Used by.** `adjoint/adjoint_defect.py:298, 299` (degrees), `:531` (samples; w = W₀, z = ζ_j).

**Open.** Nothing.

## `square_norm` (lines 24-26)

**Assumes.** (F1) to (F5). It reads the slots 0, 3, 6.

**Concludes.** One output, a number b. No argument is changed.
1. Exactly calculated, b = |F|² = A² + q(B² + C²).
2. With samples b ≥ 0 if it is finite, and |F| ≤ √b·(1+4u) + e_v + 2⁻⁵³⁶.

The callers charge more: for W_i the number 4Σ(e+30uA) over all slots, for ζ_j the number 2Σ(e+10uA) over the three values (`adjoint/adjoint_defect.py:461, 524-525`).

**Computes.** The formula, with six roundings for a summand at most: square, sum, held q (2), product, last sum.

**Why.** All summands are ≥ 0, so b ≥ (1−6u)|F̂|² − 2⁻¹⁰⁷³, where F̂ is the vector of the samples. By the triangle inequality |F| ≤ |F̂| + e₀ + e₃ + e₆, since q ≤ 1. ∎

**In Lean.** `square_norm.contract` (`field_algebra.lean`). The formula of conclusion 1 is the definition `square_norm_exact`; it is not a statement of its own. If the result is finite, the slots 0, 3, 6 are finite, b ≥ 0, and conclusion 2 holds. Assumed: 0 ≤ q ≤ 1, |q̂−q| ≤ 2u·q (F3), and |ŵ−w| ≤ e for a finite sample (F2). Not in Lean: the meaning of the slots and the symbolic use.

**Used by.** `adjoint/adjoint_defect.py:310, 311` (degrees), `:460` (W_i), `:524` (ζ_j).

**Open.** Nothing.

## `gradient_square` (lines 38-43)

**Assumes.** (F1) to (F5). It reads the slots 0-8, 10, 11, 15.

**Concludes.** One output, a number b. No argument is changed.
1. Exactly calculated, b = R²|∇F|², the sum of the squares of all nine entries of the gradient.
2. With samples b ≥ 0 if it is finite, and R|∇F| ≤ √b·(1+7u) + √2·Σ(e_i + 6uA_i) + 2⁻⁵³⁵, the sum over the twelve slots that are read.

The caller charges 4Σ(e+30uA) (`adjoint/adjoint_defect.py:461`).

**Computes.** (DA)² + q·[(DB)² + (DC)² + (∂ₓA+B)² + (w₁₅−C)²] + (xB+A−q∂ₓB)² + (xC−q∂ₓC)² + (∂_φB−xC)² + (∂_φC+A+xB)².

**Why.** The entries of R∇F in the frame, first index the direction of the derivative, are: (DA, sDB, sDC); (−s(∂ₓA+B), xB+A−q∂ₓB, xC−q∂ₓC); (s(w₁₅−C), ∂_φB−xC, ∂_φC+A+xB). *Rounding:* each linear form has an error ≤ 6uΣ|slots|, and the sum of squares loses at most 13u of itself. *Sample errors:* a slot enters the nine entries with a column of length ≤ √2 (for B and C it is √(1+x²)). At most ten products lose 2⁻¹⁰⁷⁵ each under the root, and the products in the linear forms lose much less. ∎

**In Lean.** `gradient_square.contract` (`field_algebra.lean`). Conclusion 1: the sum of the squares of the nine entries written under Why is the formula under Computes. Conclusion 2 as above; if the result is finite, the twelve slots are finite. Assumed: 0 ≤ x ≤ 1, q = 1−x², |x̂−x| ≤ 2u·x, |q̂−q| ≤ 2u·q (F3); |ŵ−w| ≤ e for a finite sample and |ŵ| ≤ A (F2). The slot 15 stands for ∂_φA/q. Not in Lean: that these nine entries are the gradient in the moving frame, and the symbolic use.

**Used by.** `adjoint/adjoint_defect.py:311` (degrees), `:460` (samples of W_i); `adjoint/norms.py:99, 100` (degrees only; the values there come from `gradient_frame`, which states the same nine entries).

**Open.** Nothing.

## `gradient_transpose` (lines 46-52)

**Assumes.** (F1) to (F5). It reads the slots 0-8, 10, 11, 15 of w. The argument z is a list of three numbers (z₀, z₁, z₂) for the vector (z₀, s·z₁, s·z₂). *Caller: `adjoint/adjoint_defect.py:314` hands on the slots 0, 3, 6 of ζ. `:454` hands on the samples of these three (`fz`), made at :430.*

**Concludes.** One output, a list (b₁, b₂, b₃). No argument is changed.
1. Exactly calculated, (b₁, s·b₂, s·b₃) = R(∇w)ᵀz, with (∇w)ᵀz as above.
2. With samples each returned number differs from the exact b_c by at most A_v(z)e_a(w) + e_v(z)A_a(w) + 9u·A_v(z)A_a(w) + 2⁻¹⁰⁷²(1 + A_v(z)).

The caller charges the first two terms with the same letters, and 40u beside its transform error in place of 9u (`adjoint/adjoint_defect.py:456-459`).

**Computes.**
- b₁ = DA·z₀ + q(DB·z₁ + DC·z₂),
- b₂ = (xB+A−q∂ₓB)z₁ + (xC−q∂ₓC)z₂ − (∂ₓA+B)z₀,
- b₃ = (w₁₅−C)z₀ + (∂_φB−xC)z₁ + (∂_φC+A+xB)z₂.

**Why.** This is the matrix of the section before, applied to z; two of the three rows are divided by s. *Rounding:* each summand is one slot of w times one number of z, with a factor of size ≤ 1; no pair occurs twice in one component. On its way it meets at most 9 factors 1±u. *Sample errors:* as in `advection_pair`. ∎

**In Lean.** `gradient_transpose.contract` (`field_algebra.lean`). Conclusion 1 is stated with the nine entries of the section before, applied to z. Conclusion 2 holds for each returned number that is finite; such a number comes only from finite numbers. Assumed: 0 ≤ x ≤ 1, 0 ≤ q ≤ 1, the bounds (F3) as above; |ŵ−w| ≤ e, |w| ≤ A, |ŵ| ≤ A and e ≥ 0, and the same for the three numbers z (F2). Not in Lean: that these nine entries are the gradient, and the symbolic use.

**Used by.** `adjoint/adjoint_defect.py:314` (degrees), `:454` (samples; w = W_i, z = ζ_j, only for j < `n_sharp`).

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `advection_pair.along` | 13-14 | part of `advection_pair`: the operator ∂_f g stated there |
| `_square` | 29-30 | part of `gradient_square`: v·v, rounded once |
| `_gradient_rows` | 33-35 | glue: picks the slots 0-8, 10, 11, 15 of a list, in this order; used by `gradient_square` (:40) and `gradient_transpose` (:48) |

No function of this file is a proposal, and none is never called.
