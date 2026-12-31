# holds/splines.py

One data file gives 2k vector fields as splines on a tree of dyadic squares in the quarter plane r ≥ 0, z ≥ 0: k forces (family b) and k generators (family X).
This file builds the fields, tests that they are twice continuously differentiable and fit together at z = 0, and computes for each cell K their values and gradients on K, as coefficients in orthonormal Legendre polynomials, with a bound for the rounding.
All steps are in exact fractions up to the five tables of `HoldSplines.pieces`. Then come two products of small matrices in doubles.
The results go to `holds/columns.py` (comparison with the stored columns, number `round_Xh`) and to `holds/enclosures.py` (distance between true generators and splines, number `round_Xi2`). Both numbers enter the last inequality (`holds/merge.py:106-124`, `final.py:480-493`).

**Notation.**
- u = 2⁻⁵³. RN is rounding to the nearest double. "Line 25" is a line of this file; `:25` belongs to the file named last before it. "Stops" means that a `require` or a Python error ends the stage without a result; nobody catches it here. The kinds of supplier are those of `Common/Words.md`. L7 and L10 are entries of `Common/Assumptions.md`, section 8. On this page λ is the level of a square, not the loss λ(X) of `Common/Words.md`.
- H is the side of the root square. The square (λ,I,J) of level λ is [Is,(I+1)s]×[Js,(J+1)s] with s = H/2^λ. K = [r₁,r₂]×[z₁,z₂] is a cell of side h.
- φ₀,…,φ_p are the p+1 polynomials on [−1,1] of `hermite_bubble_basis`. B is the data table of their coefficients, |B| its largest modulus.
- A *line function* of level λ is either a bubble (one φ_a, 3 ≤ a ≤ p−3, on one interval of length s) or one of three node functions at a node (φ_q on the interval right of the node, φ_(p−2+q) on the interval left of it, q = 0, 1, 2). A *spline function* g is a product N(r)·Q(z) of two line functions of one level; s_g is the side of that level.
- **The field.** For hold j, component i ∈ {r,φ,z} and mode (n,l) it is F_i = r·Σ_g c_g N_g(r)Q_g(z)/s_g times a phase factor with ∂_φ = i·n·m. The mode (−n,−l) has the conjugate. No other file reads the coefficients c_g. So the field X_j **is by definition** what the numbers held by `HoldSplines.__init__` say.
- P_a are the Legendre polynomials. A polynomial Σ c_ab P_a(ρ)P_b(ζ) in the scaled variables ρ, ζ ∈ [−1,1] of K has the orthonormal coefficients C_ab = c_ab·h/√((2a+1)(2b+1)), and ∫_K |·|² dr dz = Σ|C_ab|².

## `vertex_or_bubble` (lines 24-29)

Gives the name (node or interval, number) of the line function whose restriction to the interval with number I is φ_a: (I, a) for a < p−2, that is node function a at the left node for a ≤ 2 and bubble a for 3 ≤ a ≤ p−3; and (I+1, a−p+2) for a ≥ p−2, node function at the right node. A number below 3 means "node function". Assumed: 0 ≤ a ≤ p and p ≥ 5 (*callers*, lines 181-184 and 358-360; p ≥ 5 is conclusion 5 of `HoldSplines.check_structure`; the calls in the constructor come before that test, and nothing is claimed there until it has passed). For fixed I different a give different names. Whole numbers only. Used at lines 183, 184, 358, 359.

## `spans` (lines 32-36)

Gives the intervals on which a line function is not zero: the two at its node for a node function, one for a bubble. For a node function an interval with a negative number is left out, so a function at r = 0 or z = 0 has only the interval on the right, and for a negative node the list is empty. For a bubble the interval is given back without this test. Assumed: the pair is a name from `vertex_or_bubble` (*callers*, lines 187-188 and 315-316). Whole numbers only. `check_structure` tests afterwards that all these intervals lie in the tree (line 318).

## `product` (lines 39-45)

The coefficients of the product of two polynomials, given by their lists of coefficients (constant term first). Exact, since all entries are fractions. The result has len f + len g − 1 entries. Assumed: both lists are not empty (*callers*, lines 88, 89, 370, 373). Used by `hermite_bubble_basis` and `HoldSplines.pieces`.

## `derivative` (lines 48-49)

The coefficients of the derivative of a polynomial; the list (0) for a constant. Exact. No assumptions. Used at line 55 (`value`) and at lines 373 and 376 (`HoldSplines.pieces`).

## `hermite_bubble_basis` (lines 76-91)

**Assumes.** All numbers of the table B that are read are finite. *Test: line 89 turns them into fractions; Python stops for infinity and for "not a number".*

**Concludes.** One output, a list of 6 + ν polynomials in fractions, ν the number of rows of B. Nothing is changed.
- Places 0, 1, 2: the polynomial of degree ≤ 5 whose derivative of order q at −1 is 1, 4, 32 for q = 0, 1, 2, and whose other five end values (orders 0, 1, 2 at both ends) are 0. The last three places: the same with the ends exchanged.
- Place 3+n, 0 ≤ n < ν: (t²−1)³·Σ_{j≤n} B_nj t^j. All six end values are 0.

The callers do not rely on this construction for the end values: `check_structure` tests them for the result (lines 328-333). They need only that both calls give the same list. **No limit for the size of B is tested here or anywhere else**; see Open of `HoldSplines.columns`.

**Computes.** The inverse of the 6×6 matrix of end values of 1, t, …, t⁵ by elimination in fractions, and products of polynomials.

**Why.** Exact arithmetic. If a pivot were missing, line 65 would stop.

**Used by.** `check_structure` :328, `HoldSplines.columns` :392.

**Open.** Nothing.

## `legendre_polynomials` (lines 94-100)

The list P₀,…,P_n of Legendre polynomials as fractions, by the recursion (k+1)P_(k+1) = (2k+1)·t·P_k − k·P_(k−1). Exact. Assumed: n ≥ 1 (*caller*, line 393, with n = p+1). For n ≥ 1 the list has n+1 entries, and P_a has degree a. The only user is `HoldSplines.pieces`, through `in_legendre`.

## `in_legendre` (lines 103-111)

The coefficients c₀,…,c_D with f = Σ c_a P_a, exact, by division from the highest degree down. Assumed: the list f has at most D+1 entries (*caller* `HoldSplines.pieces`, D = p+1: the basis has lists of at most p+1 entries, tested at line 332; a substitution keeps the length; the factor r adds one). If f were longer, its highest terms would be dropped without a message. Assumed also: the list has P₀,…,P_D (*caller*, line 393). Used at lines 369, 370, 372, 375, 376.

## `SplineTree.__init__` (lines 133-159)

**Assumes.**
- Nothing about the boxes of the file. The tree is defined as the set of squares that this function finds, not by the boxes. Logarithm, rounding and the shift by 10⁻⁹ only choose level and place.
- np.hypot has a small relative error δ; 10⁻⁴ is enough. *Specification: L7; source of NumPy 2.5.5 and manual of the GNU C library (≤ 3u).*
- H > 0, used for conclusions 4 and 5. *Test: line 398, at the first call of `columns`: with a cell of side h > 0 the logarithm of H/h is infinite or not a number if H ≤ 0, and Python stops when it is rounded to a whole number.* It is not tested in this function.

**Concludes.** Outputs: the fields `p`, `root_step` (H), `finest_level`, `radius`, `bubbles`, `finest_step`, `squares`, `grid_size`, `level_grid`, `owner_grid`, `lowest_level`, and by `_number_functions` the fields `index`, `square_functions`, `count`, `on_axis`.
1. `squares` is a sorted list of different triples (λ,I,J) with 0 ≤ λ ≤ 20; it is not empty. *Test: lines 156-158.*
2. I, J ≥ 0 for each square.
3. The far corner of each square has a distance of at most `radius`·(1+2δ+4u) from the origin.
4. The last row and the last column of `owner_grid` are −1.
5. A finest square has the owner k if it lies in square k, and −1 if it lies in none. This holds only if the squares are disjoint. *Tested in `check_structure`, lines 303-310, not here.*
6. `index` gives numbers 0, 1, … to spline functions, `square_functions[k]` lists numbers for square k, `on_axis` marks functions. Nothing more is claimed. *What is needed is tested in `check_structure`, lines 308-327.*

If the finest level or the radius is too large, the grids do not fit into memory and the program stops.

**Computes.** For a box with sides r₂−r₁: λ = the whole number next to log₂(H/(r₂−r₁)), at most the finest level; s = H/2^λ, exact; I, J = the whole parts of r₁/s + 10⁻⁹ and z₁/s + 10⁻⁹. The square is kept if the held hypot((I+1)s,(J+1)s) ≤ `radius`; "not a number" is not kept. Numbering: for square k and each level up to its own, a spline function over the ancestor of k is taken if the lowest level among the finest squares in its support (−1 outside the tree) is exactly its own level.

**Why.** 1 and 6 are read from the lines. *2:* for a negative I the node function at the left end has no interval in `spans`, and the minimum of an empty list at lines 187-188 stops the program. (That line is reached: the own grid block of a square holds levels not below its own, or is empty, which stops at line 164.) *3:* one rounding for each product, δ for the hypot. *4:* by 3 the numbers (I+1)s are at most `radius`(1+2δ+4u), and the grid has 64 finest squares more. That is enough if the grid has fewer than 3·10⁵ rows; a larger grid of whole numbers with 8 bytes needs more than 0.7 terabytes for one array.

**Used by.** `HoldSplines.__init__` :225. `checks/data_conditions.py:361` uses a version without numbering and reads only the levels (conclusion 1). Conclusion 3 is needed where cells are left out because of their distance: `holds/enclosures.py:760-761`, `holds/merge.py:45-47`. A cell K in a tree square has its near corner closer to the origin than the far corner of the square by at least h. By the data check `checks/data_conditions.py:331-334`, h is at least 1/2413 of the distance of K (for p ≥ 5), and the radius is at most 2000: otherwise the cell at the point (x, 0), with x a little above 2000, would be among the tested ones and have r₂ > 2000. And h ≥ 5/4 (test `defect/projected.py:423`). So for δ ≤ 10⁻⁴ the held distance of the near corner is below `radius`, and K is not left out.

**Same tree in every unit.** Each unit builds the tree anew. If a library decided differently about a square at the radius, the square would bring its own functions (for p ≥ 6 at least one bubble times bubble), `count` would change, and line 279 would stop because the lengths differ. A square that brings no function does not change the field.

**Open.** Nothing.

## `SplineTree.square_at` (lines 199-203)

**Assumes.**
- The point is the centre of a dyadic square K of side h = H/2^L with corner (Ih, Jh), 0 ≤ I, J < 2⁵⁰, rounded with relative error at most 2u. *Caller `HoldSplines.columns`, line 403, after the test 399-401. Caller `holds/columns.py:64` before that test; but it hands the same cells to `columns` afterwards (:68-73), which stops if the test fails. I, J ≥ 0: data check `assembly/index_checks.py:239` with `assembly/skeleton.py:149-154`. I, J < 2¹⁵: each cell has a side of at least 5/4 (test `defect/projected.py:423`) and lies in the square of side 40960 (`checks/side_conditions.py:673`).*
- The grid is as in conclusions 4 and 5 of `SplineTree.__init__`, with disjoint squares. *Test `check_structure`, called before at `holds/stage.py:37` and `holds/enclosures.py:244`.*

**Concludes.** One output k. Nothing is changed.
1. If k ≥ 0 and the level L of K is not below the level of square k, then K lies in square k.
2. If k = −1, the finest square at the centre of K lies in no tree square.

If k ≥ 0 and K is larger than square k, nothing is claimed; `columns` stops then (line 407).

**Computes.** The whole parts of r/s₀ and z/s₀, s₀ the side of the finest squares, at most `grid_size` − 1; then the owner of that finest square.

**Why.** The centre is at least h/2 away from the boundary of K, and its error, with the rounding of the division, is below 2(2I+1)hu < h/2. If h ≤ s₀, K lies in one finest square, and the index is that one. If h > s₀, the finest square with this index lies in K. In both cases a tree square that contains this finest square and is not smaller than K contains K, since both are dyadic. An index beyond the grid is set to the last row or column, which is −1.

**Used by.** `HoldSplines.columns` :403, `rounding_of_columns` in `holds/columns.py:64`.

**Open.** Nothing.

## `HoldSplines.__init__` (lines 221-254)

**Assumes.**
- The file has all members. *Test: line 223 and Python's error for a missing name.*
- The product of two numbers with 24 binary digits is exact as a double. *Specification, IEEE 754: 48 digits, and the exponents fit.*

**Concludes.** Outputs: the fields `tree`, `m`, `holds` (k), `modes`, `coefficients`, `_basis` (empty).
1. For each family and each listed mode `coefficients` holds a list of holds and an array of complex 32-bit numbers with the places [hold in the list, component, spline function]. Except for the numbers of point 2, each is exactly mantissa · scale · 2^e, with the 32-bit mantissa and scale and the exact power 2^e. *Tests: lines 231-235 for the power, 248-251 for the products.*
2. For a function that does not vanish at z = 0, and a mode whose partner (−n, l−n) or (n, n−l) stands earlier in the list, the coefficient is the mirrored one of the partner, not the one of the file.
3. So every unit of the stage holds the same numbers, and X_j is one field. This is what the callers need.
4. Whole mantissas are converted to 32 bits without rounding. *Test: lines 240-243.* For a mantissa that is not whole this test sees only its whole part. That is harmless, since X_j is defined by the held number.
5. **Not claimed:** finite numbers (tested in `check_structure`, line 335) and the lengths of the arrays (a wrong number of functions stops at line 279, a wrong number of components at lines 430-438).

If a hold stood twice in a list, its last place would count; this is the same in all uses.

**Computes.** Products of 32-bit numbers, each compared with the same product in doubles. `products_exact` is true only if both agree in all places; "not a number" and an overflow in 32 bits give false.

**Why.** The double product is exact, so agreement means that the 32-bit product is exact. The change of sign and the conjugate in step 2 are exact. (The sign is applied as a product with ±1, lines 270, 282, 285; see `columns`, L7.)

**Used by.** `holds/stage.py:25`, for the unit "columns" (:36) and for each of the six parts (:49). The number m is compared with that of the true fields at `holds/enclosures.py:164`, k with the number of fields at :241.

**Open.** Nothing.

## `HoldSplines.check_traces` (lines 273-296)

**Assumes.** `on_axis` marks exactly the spline functions that do not vanish at z = 0. *Test `check_structure`, line 323 for the names and lines 328-333 for the values; both tests are always called together.*

**Concludes.** Outputs: True, or the program stops. Nothing is changed. If it returns, then for both families, with R = diag(1,−1,−1) acting on the components (r,φ,z), and c_(n,l) the coefficients of the functions that do not vanish at z = 0:
1. c_(n,l) = R·c_(−n,l−n) if (−n,l−n) is listed; otherwise c_(n,l) = R·conj(c_(n,n−l)) if (n,n−l) is listed; otherwise c_(n,l) = 0. Mode and partner have the same list of holds.
2. (0,0) is listed and all its coefficients are real. No other mode is listed together with its negative.

So the field, continued to z < 0 by F(r,−φ,−z) = (F_r, −F_φ, −F_z)(r,φ,z), is continuous at z = 0. If the partner is not listed, it is 0, and so is the trace.

**Computes.** Comparisons of 32-bit numbers. The signs, the conjugate and the product with 0 are exact. "Not a number" fails the comparison; −0 equals 0.

**Why.** All spline functions without the mark vanish at z = 0. If both (−n,l−n) and (n,n−l) were listed, they would be negatives of each other, which 2 forbids except for (0,0).

**Used by.** `holds/stage.py:37`, `holds/enclosures.py:244`.

**Open.** Nothing.

## `HoldSplines.check_structure` (lines 298-338)

**Assumes.** I, J ≥ 0 for all tree squares. *Caller: `SplineTree.__init__`, conclusion 2.* (A negative number would be read by Python as a place counted from the end of the grid.)

**Concludes.** Outputs: True, or the program stops. Nothing is changed. If it returns:
1. The tree squares are disjoint, lie in the grid, and `owner_grid` gives for each finest square its tree square or −1. *Lines 303-308.*
2. The spline functions have the numbers 0, …, `count`−1, each once. *Line 309.*
3. The support of each spline function is a union of tree squares, all of its level or finer. A tree square lists the function if and only if it lies in the support. *Lines 312-327.*
4. `on_axis` marks exactly the functions whose factor in z is node function 0 at the node 0. *Line 323.*
5. p = 5 + (number of rows of B), so p ≥ 5. Each φ_a has degree ≤ p. The six end values of the φ_a are those stated under `hermite_bubble_basis`. *Lines 328-333.*
6. All coefficients are pairs of finite 32-bit numbers, and |n·m| < 2¹⁰ for every listed mode. *Lines 334-337; infinity and "not a number" fail.*

So each X_j is twice continuously differentiable for r > 0, z > 0, and zero outside the tree. On a tree square of level λ it is one polynomial of degree ≤ p in r and in z, times r and the phase, formed by exactly the functions that the square lists.

**Computes.** Only whole numbers, sets and fractions. No rounding.

**Why.** *3:* line 318 says that the support is covered by tree squares, line 321 that each of these is fine enough and lists the function. Then the sum of the numbers of squares over all functions is at most the sum of the lengths of all lists; line 326 demands equality, so no list has another function. *5:* the first polynomial of the right end has the value 1 at +1. It stands at place 3 + (rows of B), and line 331 allows this value only at place p−2. *Smooth:* the two halves of a node function have the same end values 1, 4, 32 at the node on intervals of equal length, and value, first and second derivative 0 at the other ends.

**Used by.** `holds/stage.py:37`, `holds/enclosures.py:244`: before any call of `columns`.

**Open.** Nothing.

## `HoldSplines.pieces` (lines 346-378)

**Assumes.**
- K = [Ih,(I+1)h]×[Jh,(J+1)h], h = H/2^L, I, J ≥ 0; it lies in a tree square of level λ ≤ L; r₁ and h are exact fractions. *Caller `columns`: test 399-401, lines 402-407, and conclusion 1 of `square_at`.*
- The basis and P₀,…,P_(p+1) are stored in the object. *Caller `columns`, lines 391-395.*
- The conversion of a fraction to a double is to nearest, with an error if the number is too large. *Specification: `Common/Assumptions.md`, section 6, and L10; source of Python 3.13.*

**Concludes.** Outputs: a list of pieces, at most one for each level from the lowest up to λ; and entries of the store `_restricted`, which are exact. A level is left out only if none of its functions over K is in the tree. A piece of level λ′ with side s′ = H/2^λ′ has:
1. a table g of numbers, (p+1)×(p+1): g_ab is the number of the spline function N_a(r)Q_b(z) of level λ′ that is φ_a times φ_b over the ancestor of K, or −1 if it is not in the tree;
2. five tables of doubles, (p+2)×(p+1). Column a has the coefficients in P₀,…,P_(p+1), in the scaled variable of K, of
   - T¹: N_a/s′, T²: r·N_a/s′, T³: d/dr(r·N_a/s′), for the factor in r;
   - T⁴: Q_a, T⁵: dQ_a/dz, for the factor in z.

Each entry is finite and has the error at most u·|exact entry| + 2⁻¹⁰⁷⁵. **An exact entry of size below 2⁻¹⁰⁷⁵ becomes 0, without any message**; see Open of `columns`.

**Computes.** With d = L − λ′ and i the place of K among the 2^d parts of its ancestor: φ_a(2^(−d)·ρ + (2i+1)/2^d − 1), the factor r = r₁ + h/2 + (h/2)ρ, derivatives with the factor 2/h, change to Legendre polynomials; all exact. Then one rounding for each entry (`rounded`, lines 124-126).

**Why.** Exact algebra; the last sentence is the conversion of a fraction. An entry that is too large stops the program.

**Used by.** `HoldSplines.columns` :408.

**Open.** Nothing of its own. Handed on: the **[warning]** under `HoldSplines.columns`.

## `HoldSplines.columns` (lines 380-456)

**Assumes.**
- `check_structure` and `check_traces` have returned. *Callers: `holds/stage.py:37` and `holds/enclosures.py:244`, before the first call.* This gives p ≥ 5, at most 21 levels, finite 32-bit coefficients, |n·m| < 2¹⁰.
- K is a dyadic square: h = H/2^L = z₂−z₁, and r₁/h, z₁/h are whole. *Test: lines 399-401, in fractions; numbers that are not finite stop at line 396.* r₁, z₁ ≥ 0. *Data check: `assembly/index_checks.py:239` with `assembly/skeleton.py:149-154`.*
- p ≤ 11. *Data check: `checks/data_conditions.py:306`.*
- r₂ ≤ 2000 for a cell in the tree. *Data check: `checks/data_conditions.py:333`, for all cells whose near corner is within the radius.*
- h ≥ 2⁻¹⁰⁰⁰. *No line of this function tests it. This data has h ≥ 5/4 (test `defect/projected.py:423`).* It is needed for conclusion 3: below this size the weight w of **Computes** is held with an absolute error of up to 2⁻¹⁰⁷⁵, which multiplies a number of size Λ², and the bound of conclusion 3 is only linear in Λ. And h ≤ r₂, since r₂ = r₁+h with r₁ ≥ 0.
- There is at least one hold, so that no returned array is empty. *No line of this function tests it.*
- The returned arrays have at most 2⁴⁰ entries together. *Memory: 2⁴⁰ complex numbers of 16 bytes are 17.6 terabytes, and one process holds all of them at the same time.*
- A matrix product of NumPy is a sum of the products in some order. *Specification: `Common/Assumptions.md`, section 5.* A product of a complex number with a real or a purely imaginary number has one rounding for each part. *Specification: L7; source of NumPy 2.5.5.* It is exact if the exact result fits (lines 270, 282, 285, 430, 437, 439). The products at lines 245-248 do not need this, because they are tested.

No range monitor watches this function (`holds/enclosures.py:277`; the unit "columns" starts none). In the six parts NumPy's own stop at underflow stays switched on (`arith/range_monitor_torch.py:458, 472-479`), but it does not see the conversion at line 126, and we do not use it. So underflow is not excluded here. It is carried in the conclusion.

**Concludes.** Outputs: None or a dictionary, and the stores `_basis`, `_legendre`, `_restricted`, which hold exact values for later calls. With the option `generators` the names are Xi (values of family X) and Xc (gradients of family X); without it b (values of family b), Xb (gradients of family b) and Xc. Both options are covered.
1. *None:* the centre of K lies in no tree square. Then X_j = 0 on K for all j. The same holds for the cells for which the callers do not ask because r₁ or z₁ is at least the radius. This uses the test `holds/columns.py:66`; see Why.
2. *Dictionary:* K lies in one tree square. For each name and each listed mode there is no entry only if all coefficients that matter on K are 0; then this part of the field is 0 on K. Otherwise the entry is a complex array Ĉ with the places [hold, component, a, b], 0 ≤ a, b ≤ p+1. For values the components are r, φ, z. For gradients place 3i+v is the direction v ∈ (r,φ,z) of component i. The entry of the mode (−n,−l) is the exact conjugate.
3. *Error.* Let C be the exact orthonormal coefficients of the field, without the phase factor. If all Ĉ and `err2[name]` are finite, then, with the sum over all entries of all arrays of this name, both signs of the modes included,

   (4π r₂ Σ|Ĉ−C|²)^(1/2) ≤ 0.97·`err2[name]`^(1/2) + 10⁻²⁶⁶·Λ + 10⁻¹⁵⁰.

   Λ ≥ 1 is the largest modulus of an exact entry of the five tables of K (and at least 1).
4. `err2[name]` is ≥ 0, or +∞, or not a number.
5. *Not finite:* nothing is claimed. This can happen: the entries of the tables are finite, but a product or a sum can overflow if B is huge. The program gives no message here. Later tests stop the program: for Ĉ `holds/columns.py:76` with `checks/side_conditions.py:600` (names b, Xb, Xc) and `holds/merge.py:62` or `holds/enclosures.py:599` (name Xi); for `err2` the conversion into a fraction at `holds/merge.py:140-146`.

Since ∫_K |F|² r dr dz ≤ r₂Σ|C|², conclusion 3 bounds the error of the field on K in the norm that `holds/merge.py` uses.

**Computes.** The four products are the values r·g, and the three directions ∂_r(r·g), (1/r)∂_φ(r·g), ∂_z(r·g) with g = Σ c_g N_g Q_g/s_g:

| part | left table | middle x | right table |
|---|---|---|---|
| value | T² | c | T⁴ |
| ∂_r | T³ | c | T⁴ |
| (1/r)∂_φ | T¹ | i·n·m·c + (−c_φ, c_r, 0) | T⁴ |
| ∂_z | T² | c | T⁵ |

- Middle: i·n·m·c is exact (10 + 24 binary digits); then one rounding for the components r and φ. No underflow: all numbers are multiples of 2⁻¹⁴⁹.
- V = Σ over the pieces of RN(RN(T·x)·T′ᵀ), real and imaginary part apart. M = the same with |T|, |Re x|+|Im x|, |T′|.
- w_ab = RN(h/RN(√((2a+1)(2b+1)))). Ĉ = RN(V·w).
- `err2` = the sum, over the listed modes and all entries, of (γ·M·w)²·4π·r₂·μ·1.001, with γ = (2p+30)u, exact, and μ = 2 for a mode other than (0,0), μ = 1 for (0,0).

**Why.** Let M\* be the sum of moduli with exact tables. Relative errors: two tables 2u, middle u, two products of length p+1 together 2(p+1)u, at most 21 levels 20u, w and the last product 3u. Together (2p+28)u·M\*, and (2p+28)/(2p+30) ≤ 0.962 for p ≤ 11; second order, the roundings of `err2` and its sum (at most 2⁴⁰u) are paid by 1.001. Absolute errors: each table entry 2⁻¹⁰⁷⁵, times |x| ≤ 2¹³⁸, times Λ, for 2·144 terms, 2 parts, 21 levels, h ≤ 2000 and (4π·2000·2⁴⁰)^(1/2): together below 10⁻²⁶⁶Λ. Squares lost under the root give less than 10⁻¹⁵⁰. The weight w has no absolute error: since p ≤ 11 and h ≥ 2⁻¹⁰⁰⁰, it is at least 2⁻¹⁰⁰⁶, so it has only a relative one.
*Conclusion 1:* the cells are disjoint (`assembly/skeleton.py:149-164`). Each cell counted at `holds/columns.py:63-66` lies in one tree square, and their areas add up exactly to the area of the tree. So every other cell meets the tree at most in its boundary, and X_j = 0 outside the tree.
*Conclusion 2:* the test at lines 409-411 says that the pieces have exactly the functions that the tree square lists.

**Used by.**
- `exact_columns` (`holds/columns.py:19`). It rounds Ĉ to 32 bits and adds 10⁻³⁰ to `err2`^(1/2) for each cell (:27). The numbers for b and Xb are only recorded (`holds/merge.py:145-146`), nobody reads them later. The number for Xc is `round_Xh`.
- `HoldErrors.cell_errors` (`holds/enclosures.py:575`, through :277), with `generators`. It uses the values Xi and hands on `err2` (:588). The sum for Xi is `round_Xi2` (`holds/merge.py:106`). The sum for Xc is not read.

**In Lean.** `HoldSplines.columns.contract` (`splines.lean`; the definitions and the statement are in `SplinesDefs.lean`) has conclusions 3 and 4, for one name: lines 412-414, the two products of lines 428-440 from given tables, the coefficients and `turned`, and the sums up to line 453. A matrix product and a sum of NumPy are sums in some order. It assumes: 5 ≤ p ≤ 11, at most 21 levels, |n·m| ≤ 1023, at most 2⁴⁰ entries, no empty array, 2⁻¹⁰⁰⁰ ≤ h ≤ 2000, h ≤ r₂ ≤ 2000, and Λ ≥ 1 a bound of the exact table entries. Two assumptions have no Lean theorem that supplies them: each held table entry is finite and has the error at most u·|exact|+2⁻¹⁰⁷⁵ (conclusion of `HoldSplines.pieces`, proved on this page only), and each coefficient is a finite 32-bit number (conclusion 6 of `check_structure`). Not in Lean: conclusions 1, 2 and 5, the test that the box is a dyadic square, the choice of the pieces and of the tables, the returned dictionary and the conjugate entries. `HoldSplines.columns.exists_result` shows that the Lean function has a result.

**Open.**
- **[warning] Nothing limits Λ.** The callers need 10⁻²⁶⁶Λ to be far below the 10⁻³⁰ that `holds/columns.py:27` adds; 10⁻³³ is enough, also for `round_Xi2`: it has no such term of its own, but both charges that use it also contain `round_Xh` (`holds/merge.py:118-124`, `final.py:492-493`). We have Λ ≤ 1.44·10⁷·max(3, 6|B|)·max(1, h⁻²), and h ≥ 5/4 (test `defect/projected.py:423`). So |B| ≤ 10²⁰⁰ would be enough. No line compares B with anything, and the 0 at line 126 gives no message, no flag and no event.
  *That a limit is needed:* p = 7, H/2^λ = 80, first row of B: 2⁻¹⁰⁷⁴; second row: (3·10³⁰⁷, 0). One coefficient c = 2⁶⁵ of family X, component r, mode (0,0), on the function with the first bubble in r and the second in z on the square [0,80]². K is this square. All entries of T¹, T², T³ for the first bubble are at most 0.39·2⁻¹⁰⁷⁴, so they are held as 0. Therefore Ĉ = 0 and `err2` = 0 for this function. The exact field has at the centre of K the value 2⁶⁵·2⁻¹⁰⁷⁴·3·10³⁰⁷/2 ≈ 2734. All tests of this file pass, also the size test for coefficients at `holds/enclosures.py:266`. (Here one may leave the function out and has a field for which the bound is right. There are two more examples with p = 11, which were not calculated again. In one the lost part has the norm 7.2·10⁴, and 1.2·10⁻⁵ is charged. In the other, with a row of size 8·2⁻¹⁰⁷⁴, no field at all is near the held gradient.)
  *Relies on it:* `exact_columns`, `rounding_of_columns`, `HoldErrors.cell_errors`, `merge_parts`, `pin_charge` in `final.py`. *Certified run:* this data keeps the limit (`LIMITS.md`, section 0 and row 29): the table was read on the main computer, and its 6 entries that are not 0 have moduli between 0.94 and 37.9. No line of the program tests this. One line after line 226 that tests |B| ≤ 10²⁰⁰ would settle it for all data.

## Other functions

| function | lines | kind | what |
|---|---|---|---|
| `value` | 52-56 | part of `HoldSplines.check_structure` | exact value of a derivative of a polynomial at a point |
| `inverse` | 59-73 | part of `hermite_bubble_basis` | exact inverse of a matrix of fractions; stops if there is none |
| `on_subinterval` | 114-121 | part of `HoldSplines.pieces` | exact substitution of a dyadic part of [−1,1] into each polynomial |
| `rounded` | 124-126 | part of `HoldSplines.pieces` | table of fractions to doubles, one rounding for each entry, rows and columns exchanged; the place where a limit is missing, see `columns`, Open |
| `SplineTree.finest_under` | 161-164 | part of `SplineTree.__init__` | lowest level in the grid block of a square; −1 if a part lies outside the tree |
| `SplineTree._number_functions` | 166-197 | part of `SplineTree.__init__` | chooses and numbers the spline functions; its result is tested in `check_structure`, lines 308-327 |
| `products_exact` | 206-214 | part of `HoldSplines.__init__` | true only if a 32-bit product equals the double product in every place |
| `HoldSplines._impose_traces` | 256-271 | part of `HoldSplines.__init__` | overwrites coefficients at z = 0 by the mirrored ones of the partner; tested in `check_traces` |
| `HoldSplines.restrict` | 340-344 | part of `HoldSplines.pieces` | stores the results of `on_subinterval` for (depth, place) |
