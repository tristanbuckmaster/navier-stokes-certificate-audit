# cells/suprema.py

On a cell r₁ ≤ r ≤ r₂, z₁ ≤ z ≤ z₂ the model fields are finite sums F(r,z,α,β) = Σ e^{i(nα+lβ)} f_(n,l)(r,z), with polynomials f_(n,l) in r and z. There are four fields: W (velocity) and O (vorticity) with values in ℝ³, S (strain) and G (gradient of the vorticity) with values in the 3×3 matrices.
This file computes upper bounds, valid at every point of the cell and for all angles, for |W|, |O|, the operator norms of S and G, and the largest eigenvalue of S.
Method: a bound for all sample points (Chebyshev zeros in r and z, equal angles in α and β), times a factor that passes from the samples to all points.
The results go through `cells/leaf_data.py:52-67` into the stage output `cell_constants` (`cells/suprema_stage.py:116-128`) and from there into the constants of the cells and the charges.

## Notation (used by all sections)

- u = 2⁻⁵³. RN is rounding to nearest. |·| is the Euclidean norm of a vector and the operator norm of a matrix. For complex h, |h|₁ = |Re h| + |Im h|.
- H is the list of labels (n,l). D is the number of coefficients in r. In both variables the basis is orthonormal on the cell: p_a(r) = √((2a+1)/h_r)·P_a(x) and q_b(z) = √((2b+1)/h_z)·P_b(y). Here P_a is the Legendre polynomial, h_r = r₂−r₁, h_z = z₂−z₁, and x, y ∈ [−1,1] are the scaled variables. A stored coefficient array C has the entries C[h, component, a, b], and f_h = Σ C[h,·,a,b] p_a q_b.
- A ball has a high word h, a low word l and a radius ρ. "Encloses" and "small" have the meaning of `Common/Words.md`, section 2. What is used here of "small" is |l| ≤ 2u|h|; one product needs more, see `CellSuprema.values_at_nodes`. If ρ or h is not finite, this page draws nothing from the ball.
- A failed test means that the call returns nothing. Nobody catches it here: each card has one process, and any failure ends the stage (`driver/ranks.py:98-101`).
- No range monitor runs in this stage (`driver/stages.py:42`). None is needed. Losses from underflow in the ball products are in their radii (a term 2⁻¹⁰⁰⁰ or larger, page `arith/kernels/short_products.md`). Those in `sampled_bound` and its kernel are below 10⁻¹⁴⁹, and its term 10⁻⁹⁰ pays them.

## `legendre_at_chebyshev_zeros` (lines 53-70)

A table of N rows and K columns (the program calls the second argument D). Entry (i,a) is a ball that encloses √(2a+1)·P_a(x_i), where x_i = cos((2i+1)π/(2N)) are the zeros of the Chebyshev polynomial T_N, 0 ≤ i < N, 0 ≤ a < K. It uses the recursion (a+1)P_(a+1) = (2a+1)x P_a − a P_(a−1) in Arb with 256 bits. Assumed: N ≥ 1 and K ≥ 1 (*caller* `CellSuprema.__init__` :202, with N = os·(d+2) ≥ 4 and K = d+3); Arb encloses (*specification*); the change into balls of two doubles encloses, and the result is finite (*contract of `BallBackend.table`, with the test* `arith/backends.py:208-211`; "not a number" and infinity fail). The caller uses only the enclosure. The table is kept for each pair (N,K) and never changed.

## `roots_of_unity` (lines 73-81)

**Assumes.**
- N ≥ 1. *Caller: `phases` (:87), called in `sampled_bound` (:123, :124) with N = N1 and N = N2. Both are ≥ 1 by :177 and :264, or are the constant 1 (:267).*
- Arb encloses cos(πt) and sin(πt). *Specification: `Common/Assumptions.md`, section 5.*
- The change into two doubles and a radius encloses, all words are finite, and |l| ≤ u|h| + η with η = 2⁻¹⁰⁷⁴. *Contract of `BallBackend.table`, conclusions 1 and 2; the test `arith/backends.py:208-211` compares l with the rounded number u|h|, which is at most u|h| + η.*
- All radii are ≤ 2⁻⁹⁹. *Test :79. "Not a number" fails; the radii are finite by the test before.*

**Concludes.** One output, an array on the card with N rows (c_m, s_m); it is also kept for later calls with the same N. For 0 ≤ m < N:
1. |(c_m + i s_m) − e^{2πim/N}| ≤ u(1+2⁻⁴⁰);
2. |c_m + i s_m| ≤ 1+2u, so all entries are finite.

**Computes.** cos and sin of 2πm/N with 256 bits, then the high words. Low words and radii are dropped.

**Why.** Each part of the root is h + l + e with |l| ≤ u|h| + η and |e| ≤ 2⁻⁹⁹. So the vector of the two errors has length at most u|(c,s)| + √2·(2⁻⁹⁹+η) ≤ u|(c,s)| + 2⁻⁹⁸. With |(c,s)| ≤ 1 + u|(c,s)| + 2⁻⁹⁸ we get |(c,s)| ≤ 1+2u, and then the error is ≤ u(1+2u) + 2⁻⁹⁸ ≤ u(1+2⁻⁴⁰). ∎

**In Lean.** `roots_of_unity.contract` (`cells/suprema.lean`): conclusions 1 and 2 for every array that the function returns. Assumption: the table encloses the exact cosines and sines, all its words are finite, and |l| ≤ u|h| + η (`TableEncloses`: what `BallBackend.table` concludes on its page; that Arb encloses them is part of it). `backendTable_encloses` (`cells/SupremaTables.lean`) gets it for calls of `BallBackend.table` on any Arb balls that contain the exact numbers, so `roots_of_unity.backend_contract` has no hypothesis on the table; `roots_of_unity.backend_example` shows a result for N = 1. That N ≥ 1 is not assumed: without rows there is no largest radius and so no result. The store of earlier results is not in Lean. `roots_of_unity.exists_result` shows a result for N ≥ 1 if the table can give radii ≤ 2⁻⁹⁹; that Arb gives them is not in Lean, but a run that returns has tested it.

**Used by.** `phases` (:87), a part of `sampled_bound`.

**Open.** Nothing.

## `sampled_bound` (lines 108-159)

**Assumes.**
- The balls `values` enclose exact numbers V(x,h,c): x a sample point in (r,z), h one of n labels, c a component. *Caller: `CellSuprema.sup` (:247) and `CellSuprema.sup_complex` (:266), both with the result of `values_at_nodes`. That enclosure needs that no fault was reported; both callers test this after the call (:249, :268) and before they return.*
- There are 9 components for a matrix and 3 for a vector; G ≤ 16 different values of l; the labels are sorted by l, all l ≥ 0; the number of labels fits. For a complex field all l are equal and N2 = 1. *Test :117-121.*
- n < 2²⁰. *Test :122.* n ≥ 1. *Caller: `sup` keeps only labels with a nonzero coefficient, and there is one, see its section; `sup_complex` returns before if there is none (:261).*
- For the shape "symmetric" the exact matrix g below is symmetric at each sample. *Caller: `sup`, test :236.*
- The roots of unity are as in `roots_of_unity`.
- The kernel `cells/kernels/sampled_bound.cu` gives (K1) and (K2) below. *Page of `cells/kernels/sampled_bound.cu`, section `sampled_extremes`, conclusions 1 to 3, which say exactly this.*
- The two powers 1/2 (:145, :152) are powers of Python floats, computed by the C function `pow` (CPython 3.13.5, `float_pow`). Assumed (Lean `pow_half_proved`): for a finite x ≥ 0 a finite result with a relative error of at most 2⁻³⁶, and a finite result only for a finite argument. *Proof from the published source: for every finite double x ≥ 0 the function returns √x with a relative error of at most 8.2·10⁻¹², which is below 2⁻³⁶; the tables of `pow` were read from the library file of the certified run's container (`Audit/Common/Sources.md`, "Proof for the power 1/2 of a double"). The proof is by hand and by a script, not in Lean. Assumed there: the machine code in this file is that source, and rounding is to nearest.* The measured error of `pow` (`Common/Assumptions.md`, section 5, 1 unit in the last place) is not needed at these two lines. For another C library the proof says nothing; there the bound rests on that measured figure, which is far inside 2⁻³⁶. At :145 the root enters err, which has the factor 2 where √2·(1+2⁻²⁸) is needed: a root that is too small by up to a quarter would do. The numbers of the certified run at :145 were not tried, since they are made on the card and not stored. At :152 the root is a candidate, and the second pass tests the numbers made from it, so its accuracy does not matter. Its sign does: for a norm the kernel compares with U₁², and it assumes U₁ ≥ 0 (`cells/kernels/sampled_bound.md`, section `sampled_extremes`). By the same bound the value of `pow` for a number ≥ 0 is not negative.
- All indices of the kernel fit into 32 bits. *Data checks and memory:* |n| ≤ 200 and |l| ≤ 100 (`defect/ranges.py:80`, `models/stage.py:209-221`), so N1 ≤ 400·os and N2 ≤ 200·os. The number of points is (os·(d+2))². Each point needs at least 3·40 bytes for `values` and 16 bytes for the output of the first pass. So 2³² points need 584 GB, more than any card has. For 2³¹ up to 2³² points CUDA refuses the grid, and test :138 stops. So os·(d+2) < 2¹⁶, os < 2¹⁵, and the largest index 16·N2 is below 2²⁷. One index is not covered by this: the place in the output of the first pass (`sampled_bound.cu:181`) is formed with 32 bits, and memory allows more than 2³² places (34 GB). If it wrapped around, a number would land at a wrong place inside the array. This is harmless: the first pass gives only proposals.
- If a kernel was started but failed, the next copy to the host raises an error. *Specification: `Common/Assumptions.md`, section 8, N3; documents of CUDA and source of PyTorch 2.9.1.* This matters: the second pass reports success by leaving a zero in place (:129, :156). If the start itself fails, test :138 stops (N2 there).
- If several samples fail, several threads write the same 1 to one place, and it stands there at the end. *Specification: section 8, L17 there; an argument from the PTX documents 12.6 to 13.0, chapter 8.*
- PyTorch's maximum over an array hands on "not a number" (:144). *Specification: section 8, L6 there; source of PyTorch 2.9.1.* The maximum at :147 needs nothing: it gives only proposals, and a proposal that is not a number makes each comparison of the second pass false.

**Concludes.** One output, a pair (U, L) of finite doubles; for a norm U ≥ 10⁻⁹⁰. (The roots of unity may be stored for later calls.) Let g(x,a,b) be the exact sum: Re Σ_h e^{2πi(n_h a/N1 + l_h b/N2)} V(x,h,·) for a real field, and Σ_h e^{2πi n_h a/N1} V(x,h,·) for a complex field. Then at every sample point x, 0 ≤ a < N1, 0 ≤ b < N2:
1. shape vector or matrix: |g(x,a,b)| ≤ U;
2. shape symmetric: L ≤ v·g(x,a,b)v ≤ U for each unit vector v.

For the first two shapes L has no meaning, and no caller uses it. All five combinations of shape and real or complex that the callers use are covered. Symmetric with complex makes the kernel return −1, and test :138 stops. If no attempt succeeds, test :159 stops.

**Computes.**
- p_c(x) = Σ_h RN[1.01·((4n+3G+16)·u·|h(x,h,c)|₁ + 2ρ(x,h,c))], where h and ρ are high word and radius; the sums have rounding;
- err = 2(1+2⁻³⁰)·√(max_x Σ_c p_c(x)²) + 10⁻³⁰⁰;
- first pass: candidates up and lo for the largest value (and for the smallest eigenvalue). **They are only proposals; nothing is assumed about them.** For a norm, the kernel returns the square, up is its root and lo = 0. Test :148: err is finite, and both numbers are < 10²⁹⁹;
- for k = 0, …, 4: w = 10^(k−6)·(|up|+|lo|) + 10⁻⁹⁰. The second pass tests at every sample that up+w (and lo−w) hold for the computed field g′. If yes: margin = w + err + 2·10⁻¹³·(|up|+|lo|+w+err), U = up + margin, L = lo − margin.

What is needed from the kernel, with g′ the field that it computes:
- **(K1)** If err is finite, then |g′_c − g_c| ≤ (1+2⁻²⁹)·Σ_h((4n+3G+16)u|h|₁ + 2ρ) + 10⁻³⁰⁰ for each component. This includes the dropped low words, the error of the roots and all rounding of the sums. Finite err means that no partial sum overflows: a finite p_c² gives Σ_h |h|₁ < 10¹⁷⁰, and the roots have size ≤ 1+2u.
- **(K2)** If the second pass with the numbers U₁, L₁ leaves a zero, then at each sample |g′| ≤ U₁(1+1000u) + 10⁻¹⁵⁰, or in the symmetric case L₁ − t ≤ v·g″v ≤ U₁ + t with t = 500u(|U₁|+|L₁|) + 10⁻¹⁵⁰. Here g″ is the symmetric matrix made from the upper triangle of g′. If a component of g′ that is tested is not finite somewhere, the pass must not leave a zero.

**Why.** From (K1): |g′−g| ≤ (Σ_c p_c²)^{1/2}(1+2⁻²⁸), and for the symmetric matrix from the upper triangle |g″−g| ≤ √2·(Σ_c p_c²)^{1/2}(1+2⁻²⁸). The factor 2 in err covers both, and the rounding of p_c, of the sum over < 2²⁰ labels and of the root. The rest, 2·10⁻¹³ = 1801u, covers (K2) and the rounding of U and L: for a norm U₁ is up+w, and 1000u < 1801u; in the symmetric case |U₁|+|L₁| ≤ |up|+|lo|+2w up to rounding, and 2·500u < 1801u. Underflow of the squares p_c² and the terms 10⁻³⁰⁰ and 10⁻¹⁵⁰ cost less than 10⁻¹⁴⁹ together, and 2·10⁻¹³·w ≥ 2·10⁻¹⁰³ covers this. ∎

**In Lean.** `sampled_bound.contract` (`cells/suprema.lean`), with the kernel contract `sampled_extremes.contract` (`cells/kernels/sampled_bound.lean`). It concludes what is said above: U and L are finite, U ≥ 10⁻⁹⁰ for a norm, and the bounds 1 and 2 at every sample. Assumptions: the roots of unity are enclosed (`TableEncloses`; `sampled_bound.backend_contract`, `cells/SupremaTables.lean`, supplies it with the table of `BallBackend.table`); the balls enclose (`values_at_nodes.contract` gives it); for the shape "symmetric" the exact matrix is symmetric; the power 1/2 as above (`pow_half_proved`). `sampled_bound.exists_example` shows that there is a result.

**Used by.** `CellSuprema.sup` (:247) and `CellSuprema.sup_complex` (:266).

**Open.** Nothing.

## `CellSuprema.__init__` (lines 165-210)

**Assumes.**
- `box` = (r₁, r₂, z₁, z₂) are the cell's corners, and `fields` maps each label (n,l) to the coefficient arrays of W, O, S, G. *Caller: `cells/leaf_data.py:57` (all labels of the cell) and `:65` (only the labels with |l| = d). The arrays are read from the model data; their shape (…, d+1, d+1), finite entries, labels and conjugate pairs are data checks at `count/models_check.py:99-102, 119-146`.*
- d ≤ 100. *Data check `models/cell_models.py:303`.*
- os ≥ 2 (0 or a missing value means 5). *Test :173.*
- f_(−n,−l) = conj f_(n,l) for all four fields. *Test :180-182. "Not a number" fails, since it is not equal to itself.*
- S is symmetric. *Test :184.*
- h_r = r₂−r₁ and h_z = z₂−z₁ hold exactly. *Test :199-201; infinite or missing numbers raise an error.*
- h_r, h_z > 0. *Test `arith/backends.py:208-211`: for h ≤ 0 the enclosure of 1/√h is not finite.*
- The power 1/2 of Python, in the two constants of lines 31-32, is the C function `pow`, with relative error ≤ 2u at the two fixed numbers 7/2 and 2. *Specification: `Common/Assumptions.md`, section 5 (1 unit in the last place, measured, not proved).* In Lean this is `pow_half`, which says nothing at other numbers and is used here only. The bound proved from the source, which serves `sampled_bound`, is too weak here: the factor 1+10⁻¹⁵ of these lines pays an error of a few u, not 8.2·10⁻¹².
- The cosine of the C library has relative error ≤ 2·10⁻¹³ on [0, 0.8]. The exact angles lie in [0, π/4]; a computed argument can lie a few u above π/4. *Specification: `Common/Assumptions.md`, section 8, L10 (≤ 3u); manual of the GNU C library.*

**Concludes.** No returned value. The object keeps:
1. `harmonics` H, and `fields`: exact copies of the coefficients, one row for each label in this order, complex. After the tests the fields are real, and S is symmetric.
2. d, `oversampling` = os, `n_nodes` = N = os(d+2), and `angles` = (N1, N2) with N1 = max(1, 2·os·n₁), N2 = max(1, 2·os·n₂), where n₁ = max|n| and n₂ = max|l| over H.
3. `sampling_factor` F₀, a finite double ≤ 16 with F₀ ≥ 1/(cos(π(d+2)/(2N))·cos(πd/(2N))·cos(πn₁/N1)·cos(πn₂/N2)). (If n₁ = 0, then N1 = 1 and the factor cos 0 is 1; the same for n₂.)
4. `legendre_r` and `legendre_z`: ball tables that enclose p_a(r_i) for a ≤ d+2 and q_b(z_j) for b ≤ d. The nodes are the points with scaled variables x_i, y_j, the zeros of T_N.
5. `kappa`: a positive double with kappa² ≥ 7/2 if the trace of G is 0 at every point, and kappa² ≥ 9/2 otherwise. That these two numbers bound the stretching form is used in `cells/budgets.py`. *Test in fractions: `checks/clauses.py:678, 683` with `:794-796`.*

**Computes.** F₀ = RN((1+10⁻¹²)/(c₁c₂c₃c₄)) with the four computed cosines, products and quotient rounded. The tables: `legendre_at_chebyshev_zeros`(N, d+3), times 1/√h_r and 1/√h_z, as balls. For kappa: with g₁, g₂, g₃ the diagonal entries of G (each real and imaginary part of each coefficient), s = RN(g₁+g₂) and e = the error term of Knuth's sum. The trace counts as 0 only if RN(s+g₃) = 0 and e = 0 for all coefficients.

**Why.** *Factor.* All four exact angles are in [0, π/4], since os ≥ 2, so each computed argument is in [0, 0.8]. The error of each argument is a few u and |tan| ≤ 1 there. So each computed cosine has relative error ≤ 2·10⁻¹³ + 5u, and with 3 products and 1 quotient the computed value is ≥ (1+10⁻¹²)(1−4·2·10⁻¹³−25u) ≥ 1 times the exact one. *Trace.* Without overflow e is the exact error of s, and a rounded sum is 0 only if the exact sum is 0. So the trace of each coefficient is exactly 0. An overflow or "not a number" gives a nonzero e or sum, and then the larger number is chosen. *Kappa.* Each of the two constants is a root from `pow` (for the second one then a quotient) times 1+10⁻¹⁵, about 9u. This factor covers the errors of the root, the quotient and the product, so the computed number is not below √3.5 or 3/√2; in particular it is positive. ∎

**In Lean.** `CellSuprema.__init__.contract` (`cells/suprema.lean`). It covers one step: the test of the trace (:187-193), the sampling factor (:195-197) and the two tables (:203-209). It concludes conclusions 3, 4 and 5. Not in Lean: conclusions 1 and 2 and the tests of the conjugate pairs and of the symmetry (:180-184). Assumptions: `legendre_at_chebyshev_zeros` encloses (`LegendreEncloses`; it has no Lean); `BALLS.table` encloses (`TableContains`: conclusion 1 on the page of `BallBackend.table`; `SupObject.of_init_backend`, `cells/SupremaTables.lean`, supplies it with the table of `BallBackend.table`); the power 1/2 at 7/2 and 2 (`pow_half`) and the cosine (`math_cos`) as above. `CellSuprema.__init__.exists_example` shows that there is a result.

**Used by.** `cells/leaf_data.py:57`, `:65`.

**Open.** Nothing.

## `CellSuprema.values_at_nodes` (lines 216-227)

**Assumes.**
- X holds exact finite coefficients of nh labels, with D ≤ d+3 coefficients in r and d+1 in z. *Caller: `sup` (:247), with weighted, padded coefficients, D = d+3, and `sup_complex` (:266), with D = d+1.* Another size in z, or D > d+3, makes the inner sizes of a product unequal, and `arith/balls.py:1082` or `:1034` stops.
- D ≤ 103, so `mm` always takes its short way. *Data check: d ≤ 100, see `__init__`.* For more than 2,000,000 columns this way uses a second kernel, which needs small low words, K < 2048 and fewer than 262144 rows. *All supplied:* the tables are values of `evaluate` (`arith/balls.py:455-492`, conclusion 2), and X has l = 0. The first product has |l| ≤ u|h| in each part with finite h, where its radius is finite (`BallBackend.mm`, conclusion 1); elsewhere "small" asks nothing (`Common/Words.md`, section 2); K ≤ 103; N < 2¹⁶ by the memory argument in `sampled_bound`.
- The tables `legendre_r` and `legendre_z` enclose, as `__init__` concludes.
- No fault is reported by the products. *Test: `raise_if_fault` in the callers (:249, :268), after the products and before they return. All work of this stage is on one stream, so no report is lost.*

**Concludes.** One output, an array of balls of shape (N², nh, nc). If no fault is reported, the ball at (jN+i, h, c) encloses V = Σ_(a,b) X[h,c,a,b]·p_a(r_i)·q_b(z_j), the value of the polynomial of label h and component c at the node (r_i, z_j). Infinite coefficients are excluded by the data check named in `__init__`. If one came in, or if a product overflowed, the balls there claim nothing.

**Computes.** Two ball products: first in r (the first D columns of the table in r, times the coefficients), then in z (the table in z, times the transposed first result).

**Why.** `mm` and `data` of `arith/backends.py` (:292-297, :215-218) enclose if no fault is reported. X is stored exactly with radius 0. The two views only change the order of the entries. ∎

**In Lean.** `CellSuprema.values_at_nodes.contract` (`cells/suprema.lean`): without a fault the balls enclose the values at the nodes, and if all radii are finite, the coefficients are finite (for at most 2,000,000 columns in each product). Assumption: the two tables enclose. The product is any call with the properties of `mm` (`NodeCalls`); `NodeCalls.backend` is the call of the program, under the assumption that the tables of moduli fit (`BackendFits`; that the program's tables do is by reading). That the arrays of the program hold the entries in the order written in Lean is by reading. `CellSuprema.values_at_nodes.exists_result` (`cells/SupremaSup.lean`) shows a run without a fault only for calls that always have one (`NodeCalls.Total`); this is not shown for the call of the program.

**Used by.** `sup` (:247), `sup_complex` (:266).

**Open.** Nothing.

## `CellSuprema.sup` (lines 229-254)

**Assumes.**
- C holds coefficients of a real field on this cell: C_(−n,−l) = conj C_(n,l). *Test :234.* "Not a number" fails.
- For kind 'max' the matrices are symmetric. *Test :236.*
- Degree ≤ d+2 in r and ≤ d in z. *Caller: `constants` (:283-288) and `cells/leaf_data.py:66` pass coefficients from `coefficients`, padded in r to d+3 entries.* A different size stops, see `values_at_nodes`.
- C belongs to this object, in the order of its labels. *Caller: the same lines. The masks of `constants` keep the order.*
- `sampling_factor`, `angles` and the tables are as `__init__` concludes. `sampled_bound` gives its conclusion for these numbers.
- *Size.* Each real and imaginary part of each coefficient is at most half of the largest double, or both products of `values_at_nodes` have at most 2,000,000 columns. In Lean the columns are counted with all K labels of the cell and 9 components, also where the call has fewer: 9K·N ≤ 2,000,000 with N the number of zeros in r, and 9K(d+1) ≤ 2,000,000 (`SmallProducts`). **No line of the program tests either, and no data check supplies them.** They are needed only to know that the call stops if the doubling of line 242 overflows, see "Computes".
- *Theorem on samples (M. Riesz).* A real polynomial of degree m < N whose values at the zeros of T_N are at most M in size is at most M/cos(πm/(2N)) on [−1,1]. A real trigonometric polynomial of degree n < N′/2 with values at most M at N′ equal angles is at most M/cos(πn/N′) everywhere. *Specification: `Common/Assumptions.md`, section 8, N10.* A short derivation stands under "Why".

**Concludes.** One output, a finite double s:
1. kind 'norm', field with values in ℝ³ or in the matrices: s ≥ |F(r,z,α,β)| at every point of the cell and for all angles; and s = 0 or s ≥ 10⁻⁹⁰ (`cells/leaf_data.py:52-67` uses this against underflow);
2. kind 'max': s ≥ v·F(r,z,α,β)v for all unit vectors v at all these points. s can be negative.

If all coefficients are 0, s = 0. The fault word is read and must be 0 (:249).

**Computes.** Let C₊ be the labels with l > 0, or l = 0 and n ≥ 0, that have a nonzero coefficient, sorted by l. Then F = Re Σ_(C₊) w_h e^{i(nα+lβ)} f_h, with w = 1 for (0,0) and w = 2 for all other labels. The doubling is exact unless it overflows. Under the first form of the assumption on the size it does not. Under the second, an overflow makes a radius of the result of `values_at_nodes` not finite (`mm`, conclusion 3, read backwards), then the number `error` of `sampled_bound` (:143-145), which contains all radii, is not finite, and the test :148 stops the call. With (U, L) = `sampled_bound` of the weighted values:
- 'norm': s = RN(RN(U·F₀)·(1+10⁻¹²));
- 'max': s = RN((U+L)/2 + F₀(U−L)/2·(1+10⁻¹²) + 10⁻¹³(|U|+|L|)), each operation rounded.

**Why.** *The theorem on samples.* Let t be a real trigonometric polynomial of degree m ≥ 1 with largest size 1, taken at θ₀; we may assume t(θ₀) = 1. The inequality of Bernstein and Szegő, t'² + m²t² ≤ m², says that arccos t changes at most at the rate m. So t(θ) ≥ cos(m|θ−θ₀|) for m|θ−θ₀| ≤ π. For N′ equal angles one of them is within π/N′ of θ₀, and there t ≥ cos(πm/N′), which is > 0 for m < N′/2. For p of degree m put t(θ) = p(cos θ): the zeros of T_N are θ = (2i+1)π/(2N), one of them is within π/(2N) of θ₀, and there |t| ≥ cos(πm/(2N)) > 0 for m < N. For m = 0 nothing is to be shown. The inequality of Bernstein and Szegő is proved in `Audit/Common/Assumptions.md`, section 8, below the table (N10). It is also in textbooks on polynomial inequalities; the statement for the zeros of T_N is due to Ehlich and Zeller (Math. Z. 86, 1964). Both are cited from memory.
*Norm.* Fix unit vectors v, w. Then φ = v·F (or v·Fw) is a real polynomial in r of degree ≤ d+2, in z of degree ≤ d, and a trigonometric polynomial of degree ≤ n₁ in α and ≤ n₂ in β. By the theorem, used once in each variable, |φ| ≤ U·F₀ everywhere. *Largest eigenvalue.* Apply this to v·Fv − (U+L)/2, which is at most (U−L)/2 in size at the samples. The factors 1+10⁻¹² (about 9000u) and the term 10⁻¹³(|U|+|L|) cover the few roundings. C₊ is not empty if C ≠ 0, since the mirror label of a nonzero coefficient is nonzero. ∎

**In Lean.** `CellSuprema.sup.contract` (statement in `cells/SupremaSup.lean`, proof in `cells/SupremaSupProofs.lean`). It concludes conclusions 1 and 2, s = 0 if all coefficients are 0, and that the coefficients are finite in every run that returns. Assumptions: the roots of unity are enclosed (`TableEncloses`, as in `sampled_bound`); the object is what a run of `__init__` leaves (`SupObject.of_init` gets it from such a run, with the assumptions of `__init__` above, a valid cell and different labels; it also says that the polynomials of the statement are the basis functions of this cell, so the field of the statement is the field with the stored coefficients on this cell); the size, as above, which no line of the program tests. The doubling of line 242 is written part by part, w·Re C and w·Im C. For finite coefficients the program's product gives the same. For an infinite one it can give "not a number" in the other part; such coefficients are excluded by the data check `count/models_check.py:119-146`. The tests of lines 234 and 236 are in the definition; they pass two equal infinities and fail on "not a number", as in the program. The only result shown to exist is 0 for the field of zeros (`CellSuprema.sup.exists_result_zero`); no run through the kernel is shown. The written example of the assumptions takes a table of roots that returns nothing, so it does not show that `TableEncloses` can hold for a table that returns something. `CellSuprema.sup.backend_contract` (`cells/SupremaTables.lean`) is the same without the hypothesis on the roots of unity: the tables are those of `BallBackend.table`.

**Used by.** `constants` (:283-288), `cells/leaf_data.py:66`.

**Open.** Nothing in the proof. **[warning]** No line of the program tests the assumption on the size of the coefficients; the certified run keeps it, by its data (`LIMITS.md`, section 3, row 42).

## `CellSuprema.sup_complex` (lines 256-269)

**Assumes.** The same as `sup`, with one change: the coefficients are the stored fields themselves, D = d+1, so of degree ≤ d in r. *Caller: `cells/leaf_data.py:60`, name S, G or W, l = d > 0, each value of l > 0 in the cell.* The factor with d+2 in place of d is larger, so it still covers.

**Concludes.** One output, a finite double s with s = 0 or s ≥ 10⁻⁹⁰, and s ≥ |Σ_n e^{inα} f_(n,l)(r,z)| at every point of the cell and for all α. By the conjugate pairs the same s holds for −l. If no label with this l has a nonzero coefficient, s = 0. The fault word must be 0 (:268).

**Computes.** `sampled_bound` for the complex field Σ_n e^{inα} f_(n,l), with N1 angles and N2 = 1; s = RN(RN(U·F₀)·(1+10⁻¹²)).

**Why.** For unit vectors v, w and a real φ, Re(e^{iφ}·v·(Σ_n e^{inα} f_(n,l))w) is a real polynomial in r and z and a real trigonometric polynomial of degree ≤ n₁ in α. The theorem on samples gives ≤ U/(c₁c₂c₃); F₀ contains one more factor 1/cos(πn₂/N2) ≥ 1. Take the largest value over v, w and φ. ∎

**In Lean.** `CellSuprema.sup_complex.contract` (`cells/SupremaSup.lean`, proof in `cells/SupremaSupProofs.lean`). It concludes: s is finite, s = 0 or s ≥ 10⁻⁹⁰, s = 0 if no coefficient for l is nonzero, and the bound for l and for −l. Assumptions: `TableEncloses` and the object of `__init__` as for `sup`; every label has its mirror label and the coefficients there are conjugate (*test :180-182*); the shape is not "symmetric". No assumption on the size is needed for the bound. A coefficient that is not finite counts as 0 in the field of the statement; the data check `count/models_check.py:119-146` excludes such coefficients. The only result shown to exist is 0 for the field of zeros (`CellSuprema.sup_complex.exists_result_zero`). `CellSuprema.sup_complex.backend_contract` (`cells/SupremaTables.lean`) is the same without `TableEncloses`.

**Used by.** `cells/leaf_data.py:60`.

**Open.** Nothing.

## `CellSuprema.constants` (lines 271-290)

**Assumes.** The conclusions of `sup` and `__init__`. The coefficients are finite. *Data check `count/models_check.py:119-146`; otherwise the test at :234, :148 or :159 stops.*

**Concludes.** One output, a table of seven doubles, all finite:
1. `lambda` ≥ v·S v for every unit v, at every point of the cell and for all angles. It can be negative; the caller takes the maximum with 0 (`cells/leaf_data.py:59`).
2. `lambda_prime` ≥ max(0, sup v·(S − S_(0,0))v), where S_(0,0) is the part with label (0,0).
3. `g0` ≥ |G_(0,0)| and `g_prime` ≥ |G − G_(0,0)|, operator norms, everywhere on the cell.
4. `W` ≥ |W| and `Omega` ≥ |O|, everywhere on the cell.
5. `kappa` as in `__init__`.

If the label (0,0) is absent, S_(0,0) and G_(0,0) are 0. The data checks require that it is present.

**Computes.** Six calls of `sup`: three with coefficients times 0 or 1 (the mask; `lambda_prime`, `g0`, `g_prime`) and three without a mask (`lambda`, `W`, `Omega`). `lambda` and `lambda_prime` use kind 'max', the others 'norm'. `lambda_prime` is the maximum of its value and 0; `kappa` is copied. For a finite number the product with 0 or 1 is exact.

**Why.** Masked coefficients are those of the part named in the conclusion, and they still come in conjugate pairs. ∎

**Used by.** `cells/leaf_data.py:58`. From there the values go into the constants of the cells (`cells/charges.py:240-258`, `cells/budgets.py:79-101, 131-151`). `lambda_prime` enters only one number (`cells/budgets.py:100`), which no other line reads. This is good to know: it bounds the model field, and `cells/charges.py:251-257` adds the error of the model only to `lambda`, `g0`, `g_prime`. `W` and `Omega` enter no bound.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `sampling_kernel` | 46-50 | glue: compiles `cells/kernels/sampled_bound.cu` once and keeps it |
| `phases` | 84-87 | part of `sampled_bound` (:123, :124): picks the roots of unity e^{2πi ks/N} by the exact index ks mod N |
| `device_tensor` | 90-91 | glue: a list of integers as an array on the card |
| `stacked_field` | 94-100 | glue: exact copy of the coefficients of all labels, in order, as complex numbers on the card |
| `stacked_field.as_complex` | 96-99 | part of `stacked_field` |
| `mirror` | 103-105 | glue: position of the label (−n,−l) for each label; a missing one raises an error, so the run stops |
| `sampled_bound.run_kernel` | 127-139 | part of `sampled_bound`: starts one pass of the kernel and tests that it was started |
| `CellSuprema.coefficients` | 212-214 | glue: the coefficients with two zero rows added in r, exactly |
| `CellSuprema.constants.restrict` | 278-279 | part of `constants`: multiplies the coefficients by a mask of zeros and ones |
