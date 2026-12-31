# count/conformity_geometry.py

For each shape of a cell and each angular mode k the program has a *geometry*: ball matrices that turn the unknowns w of a cell into the coefficients of velocity, gradient and vorticity, into energies, and into the rows of the equation (page of `cells/cell_geometry.py`).
This file makes random polynomial fields with exact fractions, computes all these quantities a second time by another way, and compares.
**It is a test with a few vectors. It does not show that the matrices are right, and no bound of the program rests on it.** The enclosures have to come from the page of `cells/cell_geometry.py`.
The results go to `count/geometry_stage.py:74-76, 96-97`. An entry in a list of failures stops the run.
The proofs are by hand (29 December 2026). A second reader went through both and corrected the example of long rows under `ball_matvec`, Why; there is no Lean. The lower sums for the energies (comparison 8) and the part on very small products were derived later on the same day. Another second reader derived them again from the source, did the calculations again and corrected the text; the last corrections have no further reader. Not shown, and nothing rests on it: the radius of `ball_matvec` is shown to be large enough only for rows of at most 107 terms, and no line limits the radii in the comparisons.

## Notation (used by all sections)

- u = 2⁻⁵³, η = 2⁻¹⁰⁷⁴. All symbols for cells, unknowns w = (y, ξ, x) and matrices S, V, Ω, E, Γ, φ are those of the page of `cells/cell_geometry.py`.
- A ball matrix is a triple (h, l, ρ) of arrays, h and l complex. In this file "(h, l, ρ) holds M" means only: all numbers are finite and |M − h − l| ≤ ρ in every entry. This is less than "encloses" in `Audit/Common/Words.md`, section 2, which also asks that l is small. Where the size of l matters, |l| ≤ 2u|h| is written. In the same way a ball vector (w_h, w_l, w_ρ) holds x. m = h + l is the middle.
- |·| of a matrix or vector is taken entry by entry.

## `ball_matvec` (lines 536-556)

It is used by `check_geometry` and `_null_vectors`. It has a contract of its own because it rounds and because its radius is claimed to be an enclosure. It includes `pair_matvec` (511-533).

**Assumes.**
- A = (h, l, ρ) holds a matrix M, w = (w_h, w_l, w_ρ) a vector x; the sizes fit; |l| ≤ 2u|h| and |w_l| ≤ 2u|w_h|, each for the real part and for the imaginary part; ρ ≥ 0, w_ρ ≥ 0. *Caller: :615, :657, :659, :661, :668, :676, :681, :717. The matrices are results of the ball arithmetic, brought to the host by `count/geometry_stage.py:54`; where the radius and the high word are finite, "encloses" gives |l| ≤ 2u|h| (fact (B1) on the page of `arith/kernels/balls.cuh`); the vectors come from `ball_vector`, `_random_ball_vector`, `_null_vectors` or from this function (then the small low words are the last conclusion below).*
- The stored vectors with radius 0 are not always exact. `ball_vector` (211-215) rounds the middle of an Arb number to two doubles and drops the radius; no line tests it. For w, S, V, the rows, `top_S` and the kernel vectors each number is a product of an exact fraction with roots and fractions; all sums are done before, in fractions. So the radius is at most 2⁻¹⁹⁵·⁵ of the number, and an exact 0 is stored as 0. (Source of FLINT 3.6.0 and python-flint 0.9.0, counted by hand, by two readers independently. Needed for w is 2⁻¹¹²·⁸.) With the two roundings: |x − w_h − w_l| ≤ 1.0001u²|w_h|. A number that is not 0 and is smaller than 2⁻⁸⁷⁴ can cost up to 2⁻¹⁰⁷⁵ more, in the real and in the imaginary part each; no line tests this. The allowance 2⁻⁹⁶ = 1024u² below covers the relative part. So "holds" for the vector means here: |x − w_h − w_l| ≤ w_ρ + 1.01u²|w_h|. Five vectors are sums in Arb and can cancel: Omega, `rhat_S`, `rhat_V`, `rhat_Omega` and `shifted`. For them x is the stored pair itself, and nothing is assumed. Its distance from the exact sum (for `shifted`: the stored middle of φc times r, on an axis cell without r) is at most 1.01u² of the stored number plus 2⁻¹⁹⁴·⁹ times the sum of the moduli of the terms, and the same amount near 0.
- No overflow, also in the splitting of a double (factor 2²⁷+1), and no loss by underflow in the products. *Not supplied; no bound rests on this test.* What such a loss can do at most stands under "Very small products" below.
- For conclusion 1: a row has at most 107 real terms (a column with a real and an imaginary part of x counts twice). *Not supplied; no bound rests on this test:* the boundary part of w alone has 24q+42 ≥ 114 numbers for q ≥ 3, and the rows of S\* have 9(Q+1)² terms. For longer rows the conclusion can be false, see Why; conclusion 2 is what is true then.
- The matrix, or its transpose if `adjoint` is true, has at most 8·10⁶ columns. *Memory: E has as many rows as columns, and the other matrices have at most as many columns; 6.4·10¹³ entries of 40 bytes do not fit into any memory. The transposed ones have at most 9(Q+1)² columns. For more than 8·10⁶ this needs Q ≥ 942; then S alone has more than 9(Q+1)²·Q² > 7·10¹² entries.*

**Concludes.** One output, a triple (H, L, R): the product with M, or with M* if `adjoint` is true. The arguments are not changed. Let N be the number of real terms in a row, and T(N) = 6N + 16 + 5p + p(p+1)/2, where p is the least integer with 2^p ≥ N.
1. If N ≤ 107, then |Mx − H − L| ≤ R.
2. If N ≤ 10⁷, then |Mx − H − L| ≤ R + (√2·T(N) + 2)·u²·(|h||w_h|)(1+10⁻⁸). For N = 2000 this is about 1.7·10⁴·u².
3. |L| ≤ 2u|H| for the real and for the imaginary part. So the output is a possible input.
4. If w_h = w_l = 0, then H = L = 0, and R ≥ (ρ + |h|)w_ρ.

*Not a number, infinity* (not covered by the assumptions): such a value in h or ρ gives such a value in R, because R uses all columns, and 0·∞ is not a number. Such a value in l is seen in H or L only if the entry of the vector in this column is not 0. The callers test H, L and R (:644, :618, :723).

**Computes.** R = (ρ(|w_h| + w_ρ) + |h|(w_ρ + 2⁻⁹⁶|w_h|))·(1 + 10⁻⁹) in doubles, to nearest. The middle: columns with a real part of x and columns with an imaginary part are put side by side, so that real sums remain. For each term h·w the rounded product and its exact error (method of Dekker, with the splitting of Veltkamp); to it h·w_l + l·w_h; the errors are added by NumPy; the rounded products are added in pairs, half with half, and the exact error of each addition goes to the sum of errors. At the end one addition with its error gives (H, L).

**Why.** Three textbook facts are used, all without overflow or underflow. (J. R. Shewchuk, Discrete Comput. Geom. 18 (1997), 305-363, Theorems 6, 7, 17 and 18, with credit to Dekker and Knuth; [N25](../Common/Sources.md#n25).) (E1) The splitting with 2²⁷+1 and the four products give the exact error hw − RN(hw). (E2) For s = RN(a+b), t = RN(s−a) the number (a − (s−t)) + (b−t), as computed, is exactly a + b − s. (E3) If |a| ≥ |b|, then b − (s−a), as computed, is exactly a + b − s.

*One real row.* Let h_j, l_j, w_j, k_j be the high and low words of the N factors (|l_j| ≤ 2u|h_j|, |k_j| ≤ 2u|w_j|) and Σ = Σ_j|h_jw_j|. All bounds are for the first power of u; the factors (1+u)^(2N+20) that are left out are at most 1 + 3·10⁻¹⁴ for N ≤ 107.
- (a) The exact term is h_jw_j + h_jk_j + l_jw_j + l_jk_j. The last part is left out: 4u²|h_jw_j|.
- (b) h_jk_j and l_jw_j are rounded, 2u² each, and their sum, 4u². With the exact error of h_jw_j (E1), which is ≤ u|h_jw_j|, this makes E_j, |E_j| ≤ 5u|h_jw_j|. This last addition loses 5u². Together with (a): 17u²Σ.
- (c) The sum of the E_j, in any order, loses at most (N−1)u·5uΣ.
- (d) The halving loop. One pass turns M numbers into ⌈M/2⌉, so there are p passes. A pass with m additions gives m errors, exactly by (E2), and their moduli add up to at most uΣ. Adding them up, in any order, loses at most (m−1)u·uΣ. All passes have N−1 additions together, so this is (N−1−p)u²Σ.
- (e) After i passes the collected error e is at most (5+i)uΣ. Adding the errors of the pass i to it loses at most u times this. For i = 1, …, p: (5p + p(p+1)/2)u²Σ.
- (f) At the end there are two numbers P and e, and P + e is the exact sum up to (a)-(e). The output is s = RN(P+e) and L = RN(e − RN(s−P)). If |P| ≥ |e|, then s + L = P + e by (E3). If |P| < |e|, the only errors are that of s−P, at most u|e| ≤ (5+p)u²Σ, and none in the last subtraction (shown below).

The sum is 17 + 5(N−1) + (N−1−p) + 5p + p(p+1)/2 + 5 + p = T(N), so the row is wrong by at most T(N)u²Σ.

*Conclusion 3, and the last step of (f).* If |P| ≥ |e|, L is the error of the rounding of s, so |L| ≤ u|s|. Let |P| < |e|. If P and e have opposite signs and |P| ≥ |e|/2, then P + e is a double, so s − P = e and L = 0. Otherwise scale so that 1 ≤ e < 2. Doubles between 1 and 2 have the distance 2u, those between 1/2 and 1 the distance u.
- *P < 0, |P| < e/2, P + e ≥ 1.* Then |s − P − e| ≤ u, so z = RN(s−P) satisfies |e − z| ≤ 2u ≤ 2u|s|.
- *P < 0, |P| < e/2, P + e < 1.* Then |s − P − e| ≤ u/2 and s ≥ 1/2. If e > 1, z = e. If e = 1, |e − z| ≤ u ≤ 2u|s|.
- *P ≥ 0.* Then s ≥ 1. If s < 2, |s − P − e| ≤ u and again |e − z| ≤ 2u ≤ 2u|s|. If s ≥ 2, |s − P − e| ≤ 2u, so |e − z| ≤ 4u ≤ 2u|s|.

In each case z is a double within 4u of e, so e − z is a double and L = e − z.

*Complex numbers.* For the real part the terms of a column are Re h·Re w and −Im h·Im w, for the imaginary part Im h·Re w and Re h·Im w. Columns that are left out (:542-543) have both words 0, so they add nothing. For h = a+ib, w = c+id one has (|ac|+|bd|)² + (|bc|+|ad|)² = |h|²|w|² + 4|abcd| ≤ 2|h|²|w|². So the complex error is at most √2·T(N)·u²·|h||w_h|. With `adjoint` h, l are replaced by the conjugate transposes; this changes only places and signs.

*The radius.* Let m = h+l and w' = w_h+w_l. Then Mx − mw' = (M−m)x + m(x−w'), so it is at most ρ(|w'| + d) + |m|d with d = w_ρ + 1.01u²|w_h|. Here |m| ≤ (1+2u)|h| and |w'| ≤ (1+2u)|w_h|. So
 |Mx − H − L| ≤ (1+4u)·[ρ(|w_h|+w_ρ) + |h|(w_ρ + (√2·T(N)+1.02)u²|w_h|)].
R is formed from terms ≥ 0: two moduli with relative error ≤ 8u each (*`Assumptions.md`, section 8, L7*), sums over n ≤ 8·10⁶ columns in any order, and at most six more roundings. So before the last factor it is at least 1 − (n+30)u times the exact value, and (n+34)u < 0.9·10⁻⁹. The factor 1+10⁻⁹ pays this. For N = 107: p = 7, T = 721, and √2·721 + 1.02 < 1020.7 < 1024. For N = 108 the count gives 1029.2, which is not enough. This is 1. For 2 the factor (1+u)^(2N+20) is at most 1 + 3·10⁻⁹. *4:* no column is left, the sums are not formed, and H = L = 0 at :547; R as above. ∎

*Very small products* (without the assumption on underflow, but still without overflow). A real term then loses less than 25η more than counted above.
- The splitting loses nothing, since all its numbers are multiples of η. Each of the four partial products in (E1) is exact or wrong by at most η/2.
- Let |hw| ≥ 2⁻¹⁰²¹. Then p is the same as without underflow. Let t be a partial sum as it would be without underflow; rounded to a multiple of η it is a double, at most η/2 away. If the computed partial sum is wrong by d, the next one is wrong by at most 2(d + η/2) + η/2. From 0 this gives 1.5η, 4.5η, 10.5η, 22.5η.
- Let |hw| < 2⁻¹⁰²¹. Then all partial sums are multiples of η below 2⁵³η, so they are exact, and only the four products count: 2η.
- h_jk_j and l_jw_j add η/2 each. Later additions lose nothing by underflow. Together at most 23.5η; the rest up to 25η pays for the later roundings of these amounts.

For a complex row of the middle this is at most 36Nη. R itself can also come out too small. Let N' be the larger of N and the number of columns. (Columns with w_h = w_l = 0 count here: they are in R, but not in the middle.)
- The two products for each column and the last product lose at most N'η + η/2. The product 2⁻⁹⁶|w_h| loses at most η/2, times |h_j|.
- A modulus near 0 has no small relative error. We take an absolute error of at most 8η. *Specification: `Assumptions.md`, section 8, L7; source of NumPy 2.5.5 (at most 2η).* This costs at most 8η(ρ_j + w_ρ,j + 2⁻⁹⁶|h_j| + 2⁻⁹⁶|w_h,j|) for column j.

So in conclusions 1 and 2 at most

 λ = 40N'η + ηΣ_j(|h_j| + 8ρ_j + 8w_ρ,j + 2⁻⁹⁰|w_h,j|)

has to be added. (In about 60,000 random cases near 0 the largest loss of one real term was 2.2η.) *Why the columns that are left out must count:* one column with h = 0, w = 1 and 200 columns with h = 2⁻⁶⁰⁰, w_h = 0, w_ρ = 2⁻⁴⁷⁵, all other numbers 0. Then N = 1, and H = L = R = 0, since each product 2⁻¹⁰⁷⁵ is rounded to 0. The exact product can be 100η.

If the errors in (c) and (d) were added in pairs of blocks, 1024u² would be enough for much longer rows; but they are not, see the next paragraphs.

*A mistake in the program; no bound rests on this test.* For long rows R can be too small.

- *Why.* The errors of the products are added by `sum` along the rows (:521, and :529 for the later errors). NumPy adds in pairs of blocks only if the numbers of a row are neighbours in memory. Here they are not: choosing columns (:551-554) gives arrays that are stored column by column, if x has both real and imaginary parts. Then the terms of a row are added one after the other. The second reader measured this with NumPy 2.4.6 on own small arrays; the program was not run. No document promises an order (`Assumptions.md`, section 5, on `sum`).
- *Smallest example, by hand.* Two equal rows with N real terms each, all w = 1, radius 0. In each row: First entry h = 1, l = u. The other N−1 entries h = u, l = u². All products are exact. The errors to add are u, u², …, u². In this order each u² is exactly half of the last place of u and is lost (rounding to even). The result misses (N−1)u². R is 1024u²·(1 + (N−1)u), up to the factor 1 + 10⁻⁹. So for N ≥ 1026 the exact product is outside. The second reader ran the two functions of the file on these numbers (NumPy 2.4.6): the error divided by R is 0.999999999 for N = 1025, 1.00098 for N = 1026 and 1.95 for N = 2000. (One further column with entry 0 and an imaginary number in x gives the storage described. With a single row the numbers are neighbours in memory in any case; then NumPy adds in blocks and the error is below 0.02·R.)
- *Who relies on it.* `check_geometry` and `_null_vectors` use R as allowance (the vectors of `_null_vectors` are real, so there the rows are stored as rows). If R is too small, the comparison is stricter, and a right matrix could be reported as wrong; the run would stop. No bound rests on R. (For R itself every order is good enough.)
- *Can the run reach it?* Rows with more than 107 terms, where the proof stops: always. Rows with 1026 terms, added one after another: yes, if a cell with k ≠ 0 has Q ≥ 10. In the products with S\* (:661, for gram_S) a row has 9(Q+1)² terms, 1296 for Q = 11. The vector there has real entries (s₀₀, s₀₂, s₁₁, s₂₀, s₂₂) and imaginary ones (s₀₁, s₁₀, s₁₂, s₂₁). The fields have degree Q+3, so in general no coefficient is 0. The storage is as in the example also with `adjoint`; the second reader tried this on small arrays. The degrees of the run are 9 and 11 (`LIMITS.md`, section 0). At :668 the vector has both parts in each entry, so a row can have up to 18(Q+1)² real terms; how many are not 0 was not counted. That the losses add up as in the example is unlikely. A run that passed did not suffer from it.

*Overflow and underflow; no bound rests on this test.* No line excludes overflow or underflow in the products of `pair_matvec`. An overflow, also in the splitting, does no harm: ∞ − ∞ makes H and L "not a number", and then the callers stop or report a failure (:644, :618, :723). For underflow at most λ is lost ("Very small products" above). R has nothing in it that pays for this, so a row whose terms are all tiny can miss the exact product by more than R. Again only this test is touched; for the energies see "Conclusion 8" in the next section.

**Used by.** `_null_vectors` :615; `check_geometry` at the seven other lines above.

**Open.** Nothing.

## `check_geometry` (lines 628-729)

**Assumes.**
- `key` = (r₁, r₂, h_z, k, Q): doubles 0 ≤ r₁ < r₂, h_z > 0, k a whole number, k = 0 if r₁ = 0. *Caller: `count/geometry_stage.py:74` with the keys of `geometry_keys` (`count/conformity.py:87-107`), made from the boxes of the cells. For the boxes and k see section `geometry` on the page of `cells/cell_geometry.py`.*
- `g`, `g2`, `sizes` are the geometry for this key, as arrays of doubles: S, V, Ω, E, E_ω, the Gram matrices, `top`, Γ, φ and the rows y0, yV, yZ; the products yy; the numbers (n_y, n_ξ, n_x). *Caller: `geometry_of` (`count/geometry_stage.py:45-65`; conclusions 1 to 5 of its section on the page of that file), which also asks for the fault report (:61). The geometry is made with xq = 0 only. The leaves use larger xq when a leaf is tried again (`cells/block_leaves.py:453-460`); such a geometry splits the free unknowns in another way and is not tested here.*
  **The tested balls need not be those of the leaves**, also for xq = 0. A product with a small inner length (at most 160; 100 if both factors are complex, and for A\*B) goes the short way; for A\*B only if the result has at most 2·10⁷ entries. Any other product with an inner length below 2048 goes the short way only if its number of terms is at most a limit (`arith/backends.py:289-310`). This stage takes the default limit 4·10⁸ (`count/geometry_stage.py:52`, `arith/backends.py:172`), as block 0 does (`cells/block_zero.py:395`). The leaves with l ≠ 0 take 1.5·10⁸ (`cells/leaf_setup.py:263`, `cells/block_leaves.py:276`). So a product of this second kind with a number of terms between the two limits is formed in different ways. Both ways are covered on the page of `arith/backends.py`, so the leaves lose nothing; but h, l and ρ can differ from the tested ones.
- q ≥ 3 and Q ≥ q + 2. *Test: `cells/cell_geometry.py:299` for Q; `cells/gauge.py:105` for q ≥ 3, in the stages that number the unknowns.* For q < 3 the third field of comparison 8 would be 0, and a division by 0 at :727 or :728 stops the run. For q = 3 and k = 0 this field is v = (0, r·B, 2h·A) with constants A, B, a rigid motion. Its energies are 0, so for r₁ > 0 the division at :727 stops the run too. So by this count a run with q = 3 stops here; nothing false can come from it.
- Fractions and polynomials of FLINT are exact, Arb encloses (200 bits). *Specification.*
- `ball_matvec` as above. Its rows are longer than 107 terms here, so only its conclusion 2 is available: for right matrices the middles can differ by a little more than the two radii. The conclusions below do not need this. They speak of the numbers H, L, R that the function returns.

**Concludes.** The output is a tuple: the key, a list `failed` of names, the largest relative allowance, the smallest quotient for the energies, the largest relative deviation of the energies. If the sizes are wrong, it is a shorter tuple with the failure "sizes" (:654). `g` and `g2` are not changed. The random numbers of the caller are used up. The tables of the degree are stored for later calls.

*What is done with it.* A failure is demanded to be absent at `count/geometry_stage.py:97`; the keys are complete (`count/geometry_stage.py:94-95`; section `merge` on the page of that file); `checks/clauses.py:925-927` asks that all modes were tested; `checks/data_conditions.py:1510-1520` asks that the three numbers are finite. **No line compares the three numbers with a limit.**

An empty list means the following. The fields v are divergence-free polynomials of mode k with random coefficients and p is a random polynomial. w is the vector of unknowns of v and p, computed exactly and then stored as two doubles.
1. *Sizes* n_y, n_ξ, n_x are those of the second computation.
2. *Maps.* For one field of degree Q+3: S·w, V·w, Ω·w agree with the coefficients of ∇v, v and curl v. "Agree" means: the difference of the middles is at most the sum of the two radii plus 2⁻⁹⁶ times the sizes.
3. *Rows.* For the same field y0·w, yV·w, yZ·w agree with φ* times the coefficients of r(−Δv + ½(r∂_r+z∂_z)v + ½v + ∇p), of r·v and of ½r·∂_z v.
4. *Gram matrices and `top`.* gram_S·w agrees with S*c. Here c are the coefficients of r·s, s the part of ∇v of degrees ≤ Q, cut again at degree Q; for r₁ = 0 the weight r is in the basis already, and c are the coefficients of s. The same for V (degrees < Q) and Ω. `top`·w agrees with S*Dc', c' the coefficients of s. D is diagonal: 1/λ_Q for the derivatives in r with degree ≥ Q−1 in r, 1/μ_Q for the derivatives in z with degree < Q in r and ≥ Q−1 in z, otherwise 0. For one random vector y of whole numbers: yy·y agrees with Y*(Y·y). For one random vector c: Γ·c agrees with φ*(r·φc) (for r₁ = 0 without the factor r, for the same reason).
5. *Kernel, only k = 0.* The two pressure vectors of the page of `count/conformity_gauge.py`, and for r₁ > 0 the constant ψ, are mapped by all these matrices except Γ, φ to vectors that are 0 within their radii. These radii are at most 10⁻⁹·max(|h||v|) + 10⁻²⁰·max|h|·max|v|.
6. *Test fields.* Their number is the expected one, their high words have no part of degree > q, and the rank computed in floating point is full.
7. *Unused unknowns.* In the columns of all matrices except Γ, φ the entries h and l are 0, and ρ ≤ 10⁻¹⁸·max|h|.
8. *Energies.* The high words of E and E_ω are Hermitian up to the radii and 10⁻¹⁵. For three fields, of degrees Q+3, q+1 and q−3, let ĝ be the computed value of w*Ew (or w*E_ωw), a the allowance made from the radii, B̂ the computed lower sum and Ê the computed Gauss sum of the energy. Then |ĝ − B̂| ≤ 10⁻¹¹ĝ + a and ĝ ≤ (1+10⁻¹¹)Ê + a, and for degree q−3 and r₁ > 0 also ĝ ≥ (1−10⁻⁶)Ê − a. B̂ and Ê are floating-point numbers; no bound for their errors is proved. What the exact numbers B and E are, and what follows from the three inequalities, stands in "Conclusion 8" under Why. In short: B is **equal** to w\*𝐄w for the exact matrix 𝐄; so only the first inequality tests the matrix, and only along three vectors.

**What an empty list does not give.**
- *One vector does not determine a matrix.* Right row (1, 0), wrong row (2, −1), vector (1, 1): both give 1. So a pass is no proof that a ball matrix encloses the exact one.
- *Large radii.* The radii are limited only in 5 and 7. In 2, 3, 4 and 8 a matrix with large finite radii always passes. Smallest example, one row and one column: the exact number is 1, stored are h = 100, ρ = 1000. For w = 1 the difference is 99 and the allowance 1000.

This does no harm to the result of the run. A ball with a large radius still encloses, and later tests can only fail because of it. But the sentence "the geometries were tested" says less than it seems.

*Infinity and "not a number".* In 2, 3, 4 a radius or difference that is not finite stops the run (:644). In 5, 7 and in the Hermitian test "not a number" in h, l or in the image makes a comparison false, so the name goes to the list; for ρ in 7 it does not, but such a ρ also spoils the products at :657-661 or :717. In 8 an infinite radius passes, unless the vector is 0 at that place (0·∞ makes a "not a number", and the comparison fails). Often the last number is then +∞, and `checks/data_conditions.py:1510-1520` fails. **But not always:** if ĝ < 0 the quotient is −∞, and if ĝ = +∞ it is "not a number"; the maximum over the six quotients (:729) can hide both. See Why.

**Computes.** Exact polynomials in the scaled variables, of degree at most N − 2, N = max(14, Q) + 12 (exact test :186). For k ≠ 0: v = r·t with t = (A, (i/k)(2A + r∂_rA + r∂_zB), B), and A, B, p random. For k = 0: v = (−h·r·∂_zA, r·B, h(2A + r∂_rA)), ψ = h·r²·A, with h = r₂ − r₁. The divergence is tested to be exactly 0 (:174). Moments and coefficients are exact fractions times a root in Arb. Unknowns that the cell does not read get random numbers between 10⁵ and 10⁶, so that a matrix that reads them is likely to fail. For the energies: Gauss points in both directions, in doubles.

**Why.** Each name goes to the list exactly if the comparison named in the conclusion fails; the lines are :648 (`same`, called at :657-668 and :681), :618, :690-691, :700-701, :711 and :723-724, and :653 for the sizes. What needs a proof is that the numbers compared are the ones named. All of this is exact, up to Arb and the rounding to two doubles. Lines without a file belong to this file.

*Polynomials.* A polynomial is the matrix of its coefficients of X^iY^j, with r = (r₁+r₂)/2 + (h/2)X and z = h_z(1+Y)/2, measured from the lower side; h = r₂−r₁. The matrices for ∂_r, ∂_z, r and z are the exact ones (:38-39, :133, :194-201), cut at degree N−1. Nothing is cut off: A, B, p, ψ have degree ≤ Q+3 in each variable, and by the formulas under "Computes" no polynomial here has a degree above Q+6 in r or above Q+4 in z. For k ≠ 0, v₁ has degree Q+5 in r and s₁₀ degree Q+4, and the largest are r²·s₁₀, r·v₁ and r·z·s₁₂ with Q+6. N − 2 ≥ Q+10.

*The field.* Let N_kw = (ikw₀−w₁, ikw₁+w₀, ikw₂).
- *k ≠ 0:* v = r·t, so (N_kv)/r = N_kt, and this is the column s_{·1} (:159, :171). Divergence: ∂_r(rA) + ∂_z(rB) + A + ik·(i/k)(2A+r∂_rA+r∂_zB) = 0.
- *k = 0:* v = (r·t₀, r·t₁, h(2A+r∂_rA)) with t₀ = −h∂_zA, t₁ = B; s_{·1} = (−t₁, t₀, 0). ∂_rψ = h(2rA+r²∂_rA) = r·v₂, −∂_zψ = r·v₀, and ψ = 0 for r = 0. Divergence: 2t₀ + r∂_rt₀ + h(2∂_zA + r∂_r∂_zA) = 0.
- On an axis cell k = 0 and v₀ = v₁ = 0 for r = 0. For r₁ > 0, v is a mode in the sense of `CellGeometry._construct_theta`, conclusion 3 (page of `cells/cell_geometry.py`). On an axis cell it is in general **not**: ∂_rv₂ = 3h∂_rA for r = 0, this is not 0, and then the second derivatives are not square-integrable (example under "Conclusion 8"). The conclusion holds for v all the same. Its proof uses the second derivatives only to allow single partial integrations of v on K and along the sides, with end terms 0 at r = 0 because v is bounded. For polynomials with v₀ = v₁ = 0 at r = 0 all this is plain.
- *Strong form* (:177-185): r·Δv = r∂_r²v + ∂_rv + N_k²v/r + r∂_z²v, and N_k²v/r = N_k(s_{·1}). The other terms are r(r·s_{·0}+z·s_{·2})/2, r·v/2 and r∇p = (r∂_rp, ikp, r∂_zp). So `strong` is r·F with F = −Δv + ½(r∂_r+z∂_z)v + ½v + ∇p, the field in conclusion 3 above.

*Coefficients.* With the Legendre polynomials P_l the orthonormal bases are c_l = ((2l+1)/h_z)^(1/2)P_l(Y), W_j = ((2j+1)/h)^(1/2)P_j(X), b_j = W_j for r₁ > 0. On an axis cell r = h(1+X)/2, J_j = (P_j+P_{j+1})/(1+X), n_j = ∫J_j²(1+X)dX and b_j = (2/h)n_j^(−1/2)J_j(X), since ∫r·b_j²dr = 1. As dr = (h/2)dX and dz = (h_z/2)dY,
- ∫c_l·f dz = ((2l+1)h_z)^(1/2)/2·∫P_l·f dY, and the same for W_j with h: the factors :233-234;
- ∫r·b_j·f dr = n_j^(−1/2)∫J_j·(r·f)dX on an axis cell: the factor :235 and the r at :240.
All leading coefficients are positive, as on the page of `cells/cell_geometry.py`. So `coefficients` gives f_jl = ∫∫L·b_j·c_l·f, and without the weight (:387-390) ∫∫b_j·c_l·f.

*The vector w.* 
- *x.* The order at :257-271 is that of `skeleton_layout`: on L and R the moments of v₀, v₁, v₂, s₁₀, s₂₀ (q+1 each) and p (q); on B and T those of v₀, v₁, v₂ against W_j (q+2 each), of r·s₀₂, r·s₁₂ (q+1) and r·p (q); then the corners with index [z-end][r-end][v₀, v₁, v₂, ψ] (:275-278). These are the numbers listed there under "The boundary numbers x".
- *The numbers that are not read* are those of conclusion 6 there: on an axis cell the whole side L and its two corners; for k = 0 the first moment of v₀ on R (and L) and of v₂ on B and T; for k ≠ 0 the four values ψ. The list :262-282 is the same. Their columns in the exact matrices are 0, so the random numbers :286 change no exact product.
- *y and ξ.* The calls of `collect` (:298-318) were compared with those of `free` in `cells/cell_geometry.py:326-348` for xq = 0: the same quantities in the same order, the same number of rows and columns, the same places left out, and the same rule for the kind (ξ if j and l lie below the two limits, otherwise y). Both count row by row. On the z-sides of an axis cell the trace is ∫r·b_j·v_a dr (:310), which is what `cells/cell_geometry.py:396-401` completes. The list y, then ξ, then x (:382) is the order of the columns.

So w is, exactly, the vector of the unknowns of v (and p), up to the numbers that are not read. The stored vector is off by at most u²|w| (`ball_vector`).

*Conclusion 1* is :653. *Conclusion 2:* by conclusion 3 of `_construct_theta` the exact matrices give the coefficients of s (degrees ≤ Q), v (< Q) and ω (≤ Q); these are :353-356, with ω as in `curl_of`. *Conclusion 3:* by `_own_rows` (y0·w)_i = ∫∫r·φ̄_i·F. As φ_i = Σφ_jl·b_jc_l is a finite sum, this is Σφ̄_jl∫∫b_jc_l·(rF), so φ\* times the numbers :387. The same for yV and yZ with :388-390.

*Conclusion 4.* gram_S = S\*(R_ρ⊗I)S with R_ρ the corner of ∫r·b_ib_j (page of `cells/cell_geometry.py`, section `geometry`, part 4). For r₁ > 0, X·P_j = ((j+1)P_{j+1}+jP_{j−1})/(2j+1) gives R_ρ = (r₁+r₂)/2 on the diagonal and (h/2)(j+1)/((2j+1)(2j+3))^(1/2) beside it; on an axis cell R_ρ = I. This is `times_r` (:339-351), cut at the size of the block. `top` is Σ_a over the two groups of coefficients with 1/λ_Q and 1/μ_Q (section `_energies`), so `top`·w = S\*D(Sw) with D of :362-367. yy = Y\*Y with Y the first n_y columns; this is :668. Γ_ij = ∫∫r·φ̄_iφ_j, and r·φ_j has degree ≤ q+1 ≤ Q, so Γc = φ\*(R_ρ⊗I)(φc) without a cut. *The radius at :680:* the middle of φc is wrong by at most t = the largest radius in each entry, and R_ρ makes of this at most t·((r₁+r₂)/2 + (h/2)(0.578+0.517)) ≤ 1.1·r₂·t, on an axis cell t. The program takes 2r₂t and 2t.

*Conclusion 5.* The kernel vector for (s, t) = (1, 0) or (0, 1) has on the r-sides the pressure moments (s·h_z, 0, …) and (t·h_z, 0, …) and on both z-sides π_l = t·F_l(r₂) − s·F_l(r₁), F_l(e) = ∫₀^e r·P_l dr (notation of the page of `count/conformity_gauge.py`). With the factors h_z^(−1/2) and ((2l+1)/h)^(1/2) of c₀ and W_l these are the numbers :598-605. The places :598-604 are 5(q+1) on the r-sides and 3(q+2)+2(q+1) = 5q+8 on the z-sides, where the pressure starts in `skeleton_layout`. For r₁ = 0 the vector with s = 1 is 0, and its test is empty. The constant ψ sits at every fourth of the last 16 numbers. The comparison is :616-618; its right side is formed in doubles.

*Conclusions 6 and 7* are what :684-692 and :695-702 compare.

*Conclusion 8.* `hermitian` (:711) and :713-728. The numbers of w that are not read are replaced by 0 first (:715-716).

*(i) What the lower sum is.* Notation of the page of `cells/cell_geometry.py`: r_low, λ_j, μ_l, L, N_k. Let f be one of the nine s_ab and g = (N_ks)_ab, or f one of the three ω_a and g = (N_kω)_a. For test functions p_i and a weight ϖ let P(ϖ; p_i; F) be the square of the length of the projection of F on the span of the p_i for the weight ϖ, that is β\*A⁻¹β with β_i = ∫∫ϖ·p_i·F and A_ij = ∫∫ϖ·p_ip_j. `best` (:445-448) forms C⁻¹·(values × weights) with A = CCᵀ, so a sum of squares of its results is such a P. Line by line (i, m, l are degrees):

| line | term | weight ϖ | test functions | function F |
|---|---|---|---|---|
| :474 | r_low·Σ_{j,l≤Q}(λ_j+μ_l)·abs(f_jl)² | | | |
| :475 with :460, :462 | P | r | L·b_i·c_l, i < Q, l ≤ q | X·∂_rf |
| :475 with :463-464 | P | r | b_i·c_m, i ≤ q, m ≤ Q | Y·∂_zf |
| :477 with :466, axis | P | 1/r | r²·b_i·c_l, i, l ≤ Q | g |
| :478 with :468, r₁ > 0 | P | (r−r₁)(1−X²) | b_i·c_l, i ≤ Q−2, l ≤ Q | ∂_rf |
| :478 with :469-470, r₁ > 0 | P | (r−r₁)(1−Y²) | b_i·c_m, i, m < Q | ∂_zf |
| :479, first, r₁ > 0 | (1/r₂)·Σ_{j,l≤Q} abs(g_jl)² | | | |
| :479 with :471, r₁ > 0 | (1/r₂)·P | (r₂−r)/r | r·b_i·c_l, i < Q, l ≤ Q | g |

Let B be the sum of these terms over all f (:492-493). They are the parts (a) to (e) and the two parts of 𝐆 in the section `_scalar_forms` there, with the same weights, the same test functions and the same limits. The only difference: there β is written with f_jl and the moments of f on the sides, by partial integration; here β is formed from the values of ∂_rf, ∂_zf and g. For polynomials the partial integration is exact, with the end terms named there. The vector w holds the unknowns of v, so by conclusions 3 and 5 of `_construct_theta` the f_jl and side moments that 𝐄 forms from w are those of f. Hence

 **B = w\*𝐄w, exactly,** and the same for 𝐄_ω.

It is an equality, not an estimate, although B is a lower sum for the energy. No use of 𝐄 is made in forming B, so the comparison is a real one.

*(ii) The Gauss sums.* There are n_G = max(14,Q)+34 points in each direction, exact up to degree 2n_G−1. All integrands of B are polynomials: the weight 1/r is always multiplied by a test function with a factor r. In r, f and g have degree at most Q+5 and ∂_rf at most Q+4 (on an axis cell one less each); in z all have degree at most Q+3. By the table no integrand has a degree above 2Q+5 in r or 2Q+3 in z, and 2Q+5 ≤ 2n_G−1. So with exact points and weights the program's sums give B itself.

*(iii) The inequality.* Let E be the energy, ∫∫r(|∂_rf|²+|∂_zf|²)+|g|²/r added over all f, and E_G its Gauss sum (:494-497). Then in exact numbers **B ≤ E_G ≤ E**.
- The part with r is a polynomial of degree at most 2Q+11 ≤ 2n_G−1, so its Gauss sum is the integral, and Bessel's inequality gives the terms in f, as in `_scalar_forms`.
- The part |g|²/r is no polynomial. But β and A for g are also equal to their Gauss sums. The Gauss sum is itself an integral, with positive masses at the points, all with r > 0. Bessel's inequality for these masses gives the terms in g.
- For r₁ > 0, |g|² = |g(0,z)|² + r·(polynomial), so only |g(0,z)|²/r has a Gauss error. All even derivatives of 1/r are positive, so the Gauss sum is not above the integral.
- **Axis cell: E_G is not the energy.** Example: A = r, B = 0 gives v = (0, 0, 3hr). Then s₂₀ = 3h, (N₀s)₂₁ = s₂₀ and (N₀ω)₀ = −ω₁ = 3h, and ∫9h²/r dr = +∞. The random fields have ∂_rA ≠ 0 at r = 0 in general, so E = +∞. The Gauss sum is finite, and it grows without limit with the number of points (for ∫dr/r on [0,1]: 8.9 with 48 points, 10.3 with 96, 14.4 with 768). B ≤ E_G stays true. The third comparison is left out for r₁ = 0 (:720).

This is conclusion 1 of `CellGeometry._energies` without the sum Σ', for three fields. That conclusion is proved by hand on its page for every mode; it does not need this test.

*(iv) The third comparison* (degree q−3, r₁ > 0). f and g have degree ≤ q−1 in r and ≤ q−3 in z. So ∂_rf, ∂_zf, X∂_rf, Y∂_zf lie in the spans above, and in the first term nothing is cut off. The only loss is in the last line of the table, because g need not be 0 at r = 0. Write g(r,z) = Σ_l g_l(r)c_l(z), continued to r = 0 as a polynomial. Then

 E − B = (1/r₂)·δ·Σ_f Σ_l |g_l(0)|², δ = min ∫(r₂−r)/r·(1−r·p(r))² dr over all p of degree < Q.

Let X₀ = (r₂+r₁)/(r₂−r₁), so r = 0 is X = −X₀, and let T_Q be the Chebyshev polynomial. The choice 1−r·p = T_Q(X)/T_Q(−X₀) gives δ ≤ r₂·ln(r₂/r₁)/T_Q(X₀)². So the limit 10⁻⁶ is no general truth. If g(0,·) is not 0 and r₁/r₂ → 0, E grows like ln(r₂/r₁) and B stays bounded. Example: r₁ = 1/50, r₂ = 51/50, k = 6, q = 4, Q = 9, one random field: B/E = 0.992. There the *right* matrix fails. The cells of the run have r₁ = m(r₂−r₁) with a whole number m ≥ 0 (corners are whole multiples of the side, `cells/skeleton.md`). For m ≥ 1 the loss is bounded as follows.
- E is at least the sum of the ∫∫|g|²/r. So (E−B)/E ≤ κ = (δ/r₂)·max |g(0)|²/∫(|g|²/r)dr, over all polynomials g ≠ 0 in r of degree < q. κ grows with q.
- 1/r ≥ 1/r₂, and |g(0)|² ≤ Σ_{j<q}(2j+1)P_j(X₀)²/(r₂−r₁)·∫|g|²dr. With the bound for δ and X₀ = 2m+1:
 κ ≤ (m+1)·ln(1+1/m)·Σ_{j<q}(2j+1)P_j(X₀)²/T_Q(X₀)².
- The right side falls when m grows: (m+1)ln(1+1/m) falls, P_j is a sum of T_i, i ≤ j, with factors ≥ 0, and T_i/T_Q falls on X > 1 for i < Q.
- For Q = 9 and 11 it is below 4·10⁻⁸ for q = Q−3, m = 2, and below 5·10⁻⁷ for q = Q−2, m = 3. So κ < 10⁻⁶ for q ≤ Q−3 and all m ≥ 2, and for q = Q−2 and all m ≥ 3.
- The other cases were computed, by two programs with 60 and 80 digits: κ ≤ 1.4·10⁻⁷ for m = 1, q = Q−3; 1.2·10⁻⁷ for m = 2, q = Q−2; 4.6·10⁻⁶ for m = 1, q = Q−2.

So a false alarm from this is possible at most for q = Q−2 and r₁ = r₂−r₁. The run has one q for all cells (`cells/leaf_setup.py:172`) and cells of degree 9 (`LIMITS.md`, section 0), so q ≤ 7. Then only q = 7 and cells of degree 9 with r₁ = r₂−r₁ are left. (That the maximum κ is reached by a field is not claimed.) As B is a number of the field, this comparison says that the *form* loses little on low degrees; it adds nothing about the matrix.

*(v) Rounding.* For the matrix side there is a bound. Let M' be any **Hermitian** matrix that the tested ball holds, n its order, and a finite. (𝐄 is one. ĝ is a real part; for other M' take the real part of w\*M'w.) Then

 |ĝ − w\*M'w| ≤ 1.01a + Σ_i|w_i|τ_i + θ.
- a is |w_h|·(R + 10⁻¹⁷|H|), a sum of terms ≥ 0 in doubles. The part with 10⁻¹⁷ also pays for the error 1.01u²|w| of the stored vector in the left factor.
- τ_i = (√2·T(N)+2)u²(|h||w_h|)_i(1+10⁻⁸) + λ_i: what conclusion 2 of `ball_matvec` and "Very small products" allow beyond R. a does not contain it.
- θ ≤ (n+6)·u_L·Σ|w_i||(H+L)_i| + u|ĝ|: `quadratic_form` in long doubles, u_L = 2⁻⁶⁴. *Test: `arith/float_checks.py:110-117`, called before each unit in the same process (`driver/worker.py:257, 370`); it demands the format of 80 bits.* For n above about 180 the part 10⁻¹⁷|H| is no proof for θ.

For B̂ and Ê **there is no bound.** It would need the errors of NumPy's Gauss points and weights, of `cholesky` and of `solve`; no document gives them. (The conversion of FLINT fractions to doubles is to nearest: `Assumptions.md`, section 8, L3.) *Measured:* `_energies` of the file was run for 8 shapes with 3 fields each (NumPy 2.4.6; FLINT replaced by fractions; Q = 9 and 11, q = 4 and 6, k from 0 to 31, two axis cells), and B and E_G were computed with 60 digits by independent formulas. B̂ was wrong by at most 4.7·10⁻¹³·B, and Ê by at most 3.4·10⁻¹³·E for r₁ > 0. The terms with partial integration, formed in both ways, agreed to 54 digits or more; the formula for E−B agreed to 10 digits in three cases. The second reader ran this again with the same result; on two axis cells Ê was compared too, with the Gauss sum of 48 points: wrong by at most 3.1·10⁻¹³·E_G. The second reader also tested B = w\*𝐄w from end to end: 𝐄 from `cells/cell_geometry.py` in plain doubles (stand-ins for Arb and the card), w and B̂ from this file, 9 shapes with 3 fields each, k from −3 to 31, two axis cells. |w\*𝐄w − B̂| was at most 1.2·10⁻¹⁴·|w|\*|𝐄||w| in all 54 cases, which is the size of the rounding. All this is evidence that the formula is right and 10⁻¹¹ wide enough, not a proof.

So, if B̂ = B(1+ε), a passed first comparison gives for every Hermitian M' in the ball

 |w\*M'w − w\*𝐄w| ≤ 10⁻¹¹|ĝ| + 2.01a + Σ_i|w_i|τ_i + θ + |ε|B.

*(vi) Very small products* change ĝ by at most Σ_i|w_i|λ_i. (Here w_ρ = 0. What a, B̂ and Ê lose near 0 is not counted.) With N' ≤ 10⁷ and |h|, ρ, |w| ≤ 10⁷ this is below 10⁻³⁰⁰·Σ|w_i|. It is less than 10⁻¹¹ĝ as soon as ĝ ≥ 10⁻²⁸⁹·Σ|w_i|. No line tests this; for fields with coefficients between 0.3 and 1 it would need cells of absurd size to fail.

*(vii) Do the numbers show the inequality w\*𝐄w ≤ E?* **No, not as a proof.** The first two comparisons pass also if w\*M'w is above E by 10⁻¹¹ĝ + a and the unknown errors of Ê; they speak of three vectors; and on an axis cell E is infinite, so nothing is tested there. In exact numbers the second comparison follows from the first and (iii), up to a relative 10⁻¹¹ of its two allowances, so it tests nothing new about the matrix. The inequality rests on the proof on the page of `cells/cell_geometry.py`, not on this test.

**What "passed" of comparison 8 shows.** Along three vectors for each geometry the middle of the ball matrix gives the same energy as an independent computation, up to 10⁻¹¹ and the allowance a; the independent number is trustworthy by measurement, not by proof. With small radii this is good evidence against a wrong formula or a wrong sign in 𝐄 or 𝐄_ω: an error that changes the form at one of these vectors by more than about 10⁻¹¹ of its value is found. It is no proof of enclosure, since three vectors do not determine a matrix. With large radii it shows nothing: all three comparisons have a on the generous side, so for a large enough a every matrix passes. The number that is stored does not repair this. It is the largest of six quotients max(a, |ĝ−B̂|)/ĝ, and a quotient with ĝ < 0 is negative and is hidden by the others (examples below). No bound of the run rests on it. *Search in the whole program for the stage, for the two functions and for the names of the stored numbers, by reading the hits:* `check_geometry` is called only at `count/geometry_stage.py:74`; `_energies` of this file only at :396, and its four numbers are read only at :721-722. Of the stage's result `final.py:806-807` reads only that it passed (`final.py:98-149`, the lists of numbers that `final` takes, do not name the stage), `checks/clauses.py:925-927` the word "all", `checks/data_conditions.py:1448-1469, 1510-1520` whether the numbers are finite. The three recorded numbers go only into reports (`count/conformity.py:123-125`, `checks/data_conditions.py:1519-1520`). The matrices tested here are made anew and deleted (`count/geometry_stage.py:53, 62-63`).

*The counter-examples* under "What an empty list does not give" show that no more follows. ∎

*Large radii; no bound rests on this test.* No line limits the radii in the comparisons 2, 3, 4 and 8. The largest radius and the largest deviation are only recorded (`count/conformity.py:123-125`) and tested to be finite. With large radii these comparisons pass for every matrix. The certified run can reach this. For 2, 3 and 4 the recorded largest radius can show that the radii were small. For E and E_ω in 8 the recorded number cannot show it alone, because a quotient with ĝ < 0 is hidden:
- *Large radius.* One row and column, exact number 1, stored h = −100, ρ = 1000, w = 1: ĝ = −100, a = 1000. All comparisons pass, and the quotient is −10. If the other quotients are small and positive, the record looks perfect. If all six are negative, the merge records 0 (`count/conformity.py:125`).
- *Infinite radius.* Exact number 1, stored h = −1, ρ = ∞, w = 1: ĝ = −1, a = ∞. All comparisons pass, the quotient is −∞, and the maximum with the others is finite. So the test of finiteness in `checks/data_conditions.py:1510-1520` does not see it.
- For r₁ > 0 and the third field the recorded smallest quotient ĝ/Ê would be negative and show it; for the other fields and on axis cells nothing does. `ball_matvec`, `hermitian` and `quadratic_form` of the file were run on these numbers, and the comparisons were formed by hand.
- With ĝ > 0 for all six, a small recorded number does show that a and |ĝ−B̂| were small. A line that asks for ĝ > 0 would settle this.

No function relies on it, and no bound: a ball with a large or infinite radius still encloses.

*Not needed:* a document for the errors of B̂ and Ê in comparison 8 (NumPy's Gauss points, `cholesky`, `solve`). There is none ([what the pages of NumPy say](../Common/Sources.md#conformity-geometry)). The errors of B̂ and Ê are only measured, see "Conclusion 8", (v). At worst a wrong alarm, or a comparison that is weaker than 10⁻¹¹. No bound rests on it.

**Used by.** `run` of the stage "geometries", `count/geometry_stage.py:74`. The import in `count/conformity.py:24` is not used there.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_moment` | 26-29 | part of `check_geometry` | ∫ p(x)·x^a dx over [−1, 1], exact |
| `Tables.__init__` | 35-55 | part of `check_geometry` | derivative, multiplication, Legendre and axis moments as exact matrices; Gauss points as doubles |
| `Tables.mat` | 57-62 | glue | matrix of fractions from a rule for the entries |
| `tables_of` | 68-72 | glue | keeps the tables for each degree |
| `Poly2.__init__` | 78-80 | part of `check_geometry` | polynomial in two variables, real and imaginary part |
| `Poly2.__add__` | 82-83 | part of `check_geometry` | sum, exact |
| `Poly2.__sub__` | 85-86 | part of `check_geometry` | difference, exact |
| `Poly2.__mul__` | 88-89 | part of `check_geometry` | product with a real fraction, exact |
| `Poly2.times_i` | 91-93 | part of `check_geometry` | product with i·f, exact |
| `Poly2.left` | 95-97 | part of `check_geometry` | a matrix acts on the variable r |
| `Poly2.right` | 99-102 | part of `check_geometry` | a matrix acts on the variable z |
| `Poly2.legendre_values` | 104-110 | part of `check_geometry` | Legendre coefficients as doubles, for the energies |
| `below_top_degree` | 113-119 | part of `check_geometry` | exact test that the highest degree of the table is not reached |
| `_CellField.__init__` | 125-187 | part of `check_geometry` | the random field, its gradient and the strong form |
| `_CellField.__init__.draw` | 135-142 | part of `check_geometry` | a random polynomial |
| `_CellField.__init__.draw.coefficient` | 136-141 | part of `check_geometry` | a coefficient ±300/1000 to ±999/1000, or 0 above the degree |
| `_CellField.__init__.spin` | 156-158 | part of `check_geometry` | the angular derivative of a vector, N_k |
| `_CellField.r` | 189-190 | part of `check_geometry` | multiplication by r |
| `_CellField.dr` | 192-194 | part of `check_geometry` | derivative in r |
| `_CellField.dz` | 196-198 | part of `check_geometry` | derivative in z |
| `_CellField.z` | 200-201 | part of `check_geometry` | multiplication by z, measured from the lower side |
| `_pair_of_balls` | 204-208 | part of `check_geometry` | middle of an Arb ball as two doubles; the radius is dropped |
| `ball_vector` | 211-215 | part of `check_geometry` | complex vector of such pairs with radius 0, see `ball_matvec` |
| `cell_field_data` | 218-320 | part of `check_geometry` | the unknowns y, ξ, x of the field in the order of the program, and the list of unused ones |
| `cell_field_data.root` | 229-230 | glue | root in Arb |
| `cell_field_data.coefficients` | 239-242 | part of `check_geometry` | coefficients in the basis of the cell |
| `cell_field_data.r_side` | 244-246 | part of `check_geometry` | moments on a side r = constant |
| `cell_field_data.z_side` | 248-250 | part of `check_geometry` | moments on a side z = constant |
| `cell_field_data.collect` | 291-296 | part of `check_geometry` | sorts free numbers into y and ξ |
| `field_vectors` | 323-397 | part of `check_geometry` | all vectors for the comparisons |
| `field_vectors.flatten` | 332-333 | glue | rows of a table one after the other |
| `field_vectors.difference` | 335-336 | part of `check_geometry` | difference of two tables, for the vorticity |
| `field_vectors.times_r` | 342-351 | part of `check_geometry` | multiplication by r in the basis, cut at the degree |
| `field_vectors.top_weight` | 362-367 | part of `check_geometry` | the weight of `top` for a coefficient |
| `field_vectors.balls_of` | 369-370 | glue | joins lists and calls `ball_vector` |
| `field_vectors.top_terms` | 372-377 | part of `check_geometry` | weighted coefficients of the gradient |
| `_energies` | 400-498 | part of `check_geometry` | energies and their lower sums by numerical integration in doubles; derived in "Conclusion 8", no bound for the error |
| `_energies.at_nodes` | 409-410 | part of `check_geometry` | values at the Gauss points |
| `_energies.quad` | 414-415 | part of `check_geometry` | Gauss sum over the cell |
| `_energies.curl` | 423-424 | part of `check_geometry` | vorticity from the gradient |
| `_energies.best` | 445-448 | part of `check_geometry` | projection by a Cholesky factor of a Gram matrix, β\*A⁻¹β as a sum of squares |
| `_energies.sq_norm` | 456-457 | part of `check_geometry` | sum of squares of projected values |
| `_energies.bessel` | 473-479 | part of `check_geometry` | the lower sum for the energy; in exact numbers equal to the form of `_scalar_forms` of `cells/cell_geometry.py`, see "Conclusion 8", (i) |
| `_energies.spin_strain` | 483-485 | part of `check_geometry` | angular derivative of the gradient matrix, N_k |
| `_energies.spin_vort` | 487-488 | part of `check_geometry` | angular derivative of the vorticity |
| `pair_matvec` | 511-533 | part of `ball_matvec` | the middle of the product, with the errors of products and sums |
| `exact` | 559-562 | glue | the exact fraction of a double |
| `as_arb_pairs` | 565-567 | glue | a vector of two doubles as exact Arb numbers |
| `quadratic_form` | 570-574 | part of `check_geometry` | the real part of a scalar product in long doubles; error θ in "Conclusion 8", (v) |
| `hermitian` | 577-580 | part of `check_geometry` | Hermitian up to radii and 10⁻¹⁵ |
| `_null_vectors` | 583-619 | part of `check_geometry` | comparison 5 |
| `_null_vectors.legendre` | 591-593 | part of `check_geometry` | Legendre polynomial on [r₁, r₂], exact |
| `_random_ball_vector` | 622-625 | part of `check_geometry` | whole numbers from 1 to 99 in both parts, exact |
| `check_geometry.same` | 641-649 | part of `check_geometry` | the comparison with radii and 2⁻⁹⁶ |
