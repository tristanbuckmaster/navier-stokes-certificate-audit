# cells/band_closing.py

For one cell and one block l the program forms a Hermitian matrix, the *leaf* (`cells/cell_form.py`). This file helps to subtract two kinds of squares from it.
- *Band modes* are not unknowns of any leaf. They are eliminated in advance. What they cost is a sum of squares, and `band_terms` subtracts it.
- *Closings.* The multipliers q of the rows of one block are coupled with a vector z that depends linearly on the unknowns of another block. The coupling is split with a Hermitian matrix X > 0, the *closing matrix*: 2 Re q\*z ≥ −q\*Xq − z\*X⁻¹z. The leaf of the row gets −q\*Xq, the leaf of the source gets −z\*X⁻¹z. Both leaves must use the same X. This file computes X, a matrix L and a number eps with z\*X⁻¹z ≤ |Lz|²/(1−eps). For several blocks together, and for block 0, `close_sources` also subtracts the terms with z. For one block alone `cells/cell_form.py:1167-1180` does it.
- The results stand in the ball matrices F, Fy, Hyy of the leaf. `cells/elimination.py:560-609` takes them from there.

*State.* `_largest_line_sum` and `closing_factor` are proved in Lean (`band_closing.lean`). `closing_factor` uses there `BallBackend.mm` and `BallBackend.evaluate` of `arith/backends.lean`, and it assumes that the tables of moduli of `ar` fit. Each of the two theorems has an example in Lean that satisfies all its assumptions. `BandTerms.lean` has theorems for `closing_factor_lazy`, `band_terms`, `_band_port_terms`, `close_sources` and `ports_times` (with the column offset in `BandPortsSlice.lean`). The calls into `arith/` stand there for any results with the properties that the pages conclude (`BandCalls`); one instance is the definitions of `arith/backends.lean`, under the assumption on the tables of moduli. `subtract_square` and `leak` (`cells/cell_form.py`) are arguments with an assumed property (`SubtractsSquare`). No theorem derives this property from the contracts of the two functions in `cells/cell_form.lean`. Each of these five sections has a paragraph **In Lean**. A run without report is shown only for `closing_factor_lazy` and `ports_times`, with arbitrary results that have these properties, and for the instance one run of `closing_factor_lazy` at order 1. For `band_terms` and `close_sources` no run is shown. A second reader compared the five definitions and statements with the program. The definition and the statement of `close_sources` were changed after that (one product for each group of modes, and the fall of the form); the change was read by a second reader on 30 December 2026. The remaining functions have no Lean. The proofs on this page for all functions except `_largest_line_sum` and `closing_factor` are by hand, complete since 29 December 2026. A second reader went through them against the source on the same day. Some reasons and assumptions were corrected; no conclusion was changed. The two proved functions and the others were written by different people and joined on 29 December 2026; the joined page was read against the source once more on the same day. The second reader of the proofs compared the formulas of `band_terms` with the contracts of the functions that make its tables (page `cells/cell_form.md`), with the two constant tables in `cells/field_products.py:75-88`, and with step 9 of `Audit/Common/CellForm.md`. The proofs of those contracts were not read again here.

**Notation.** `Audit/Common/Words.md` explains u, η, RN, "not finite" and "encloses". A line number without a file belongs to the file named last before it in the same item, or else to this file. A ball is a high word h, a low word l and a radius rad. "Equal" and "opposite" for stored numbers do not look at the sign of a zero; "not a number" counts as equal and as opposite to itself.
- *Encloses.* A real ball encloses a complex number only if its imaginary part is 0. A ball matrix encloses a matrix if this holds for each entry. The proofs on this page use of the low word only |l| ≤ 2u|h|.
- *The leaf.* Its unknowns are, for each own mode j, first y_j, then (ξ_j, x_j); then a few extra columns; and the multipliers q_i of the rows (called u_i on the page of `cells/cell_form.py`). F couples everything except the y. Fy[j] couples y_j with everything in F. Hyy[j] is the block of y_j with itself. F°, Fy°, Hyy° are exact matrices that they enclose.
- *Closings.* X is the exact closing matrix (M_ig on that page), G the ball matrix that encloses it, M a stored array of numbers.

**Faults and failures.** Every ball operation here is started on the one main stream, and the fault word is read at `cells/block_leaves.py:377, 435` and `cells/block_zero.py:423` before a result is recorded (for some forms already at `cells/elimination.py:203, 249`). The argument stands in the section of `closing_factor`, "The fault report". A failed `require` below is caught at `cells/block_leaves.py:304` or `:339`; the matrices of the failed leaf are dropped. An error of Python or of a library is not caught there and ends the job. After a caught failure only the stores survive: finished ball products and finished parts of forms, and closing matrices, which are proposals. If a fault bit was set, or if block 0 failed, they are emptied too (:282-292, :306).

## `equality_key` (lines 14-16)

**Assumes.**
- M is a matrix of complex doubles on the card or on the host. *Test for the matrices K₀: `cells/cell_form.py:83`, dtype complex128. The closing matrices do not pass this test, because they are already digests there; for them the dtype comes from `_closing_matrix` (`cells/band_closing.py:348, 367-369`).*
- Two different matrices of one run do not get the same key. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27). No line tests it, and as a statement about all matrices it is false.*

**Concludes.** One output, a text of 16 hexadecimal digits. Nothing is changed.
1. Equal bits in M give equal keys. The converse is what the callers need, and it does not hold in general.
2. Two matrices that are equal as numbers can have different keys, if a zero has another sign. Then the comparison refuses, which is safe.

Shape and number type do not enter the key.

**Computes.** The first 64 bits of the SHA-256 value of the bytes of M, row by row. No rounding: M is copied to the host unchanged. A matrix with entries that are not finite also gets a key.

**Why.** Conclusion 1: the function is deterministic. The converse fails by counting: there are more than 2⁶⁴ matrices and only 2⁶⁴ keys. If SHA-256 behaves like a random function, two given different matrices agree with probability 2⁻⁶⁴.

*What is taken for granted.* The comparison of keys is used as proof that two leaves worked with the same matrix. Equal keys do not imply it. What the mathematics needs for a closing is X(leaf of the row) ≥ X(leaf of the source). Smallest example of the harm, 1×1: X = 1 in the leaf of the row, X = 4 in the leaf of the source, q = 1, z = −1. The coupling is −2, the two leaves pay only −1 − 1/4. No later test sees this. Every certified run makes the comparison. Whether two different matrices ever had the same key is not known; it is very unlikely. It cannot be seen after a run, since the matrices are not kept, only the keys. In a new run a comparison of all 256 bits would make the assumption weaker, and a comparison of the matrices would remove it. (`Audit/Common/Assumptions.md`, section 8, N27.)

**Used by.** :339 (closing matrix), `cells/cell_form.py:86` (matrices K₀; called from `cells/block_leaves.py:338` and `cells/block_zero.py:424`). The keys are compared at `assembly/index_checks.py:1143-1145` (closing matrices) and `:1099-1102` (K₀ of modes with extra columns).

**Open.** Nothing.

## `closing_key` (lines 19-28)

Exact function; it returns a tuple and changes nothing. For a row mode (n, l), a source block src and the eight coefficients of the closing it returns: n; src − l; the coefficients; the band weights of the modes (n − a₀, l − a₁) for all harmonics a, if the fourth coefficient is not 0; the six weights of the mode, if the fifth or sixth is not 0; the frequency, if the fifth, sixth or seventh is not 0. A left out part is replaced by 0. Assumption: `groups` has the entry `band_weight` whenever the fourth coefficient is not 0 (*`cells/leaf_data.py:264-265`, set for each block before a form is made*). Callers use it at two places. (1) Line 322: the closing matrix is looked up in the store of one cell. (2) `cells/block_leaves.py:125`: blocks with equal keys may share one form. What they need: equal keys, same recipe for the matrix; and a mode and its mirror image must get one key (`closing_inverse`, conclusion 5). By reading, all inputs of `_closing_matrix` that vary inside one cell are in the key; the box, the degrees and the field are fixed, because the store belongs to one cell (`cells/block_leaves.py:279`; for block 0 the store of products, `cells/cell_form.py:1337-1340`). **Nothing depends on this for a bound.** A stored matrix is returned together with its own digest (`cells/band_closing.py:330-334, 341`), and the digests are compared between the leaves. A missing input could only make the program refuse. Used by: `cells/band_closing.py:322` and `cells/block_leaves.py:125`. Open: nothing.

## `_largest_line_sum` (lines 31-37)

**Assumes.**
- The ball matrix E, of order n ≥ 1, encloses the exact matrix V, real or complex. *Caller: `closing_factor` (:50) and `closing_factor_lazy` (:65). Both make E with `mm` and `evaluate` of `arith/backends.py` (:292-297, :228-229), whose contracts must conclude it.*
- n ≤ 2²⁰. *Memory: the radii of E alone take 8n² bytes. For n = 2²⁰ this is 2⁴³ bytes, about 8.8 terabytes. No line tests n. For n = 0 the library's maximum stops with an error.*
- The library adds the entries of a line in some order, each addition rounded to nearest. *Specification: PyTorch `sum`, standing assumption.*
- The library's maximum is one of its arguments and not below any other, and it is not a number if one argument is not a number. *Specification: for `maximum` of two numbers the PyTorch documents, standing assumption. For `max` over a whole array: `Audit/Common/Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.*

**Concludes.** There is one output, the returned number r. Nothing is changed.
1. r is ≥ 0, or +∞, or not a number. It is never −∞.
2. If r is finite, then all high words and all radii of E are finite, and each row sum and each column sum of |V_ij| is at most (1+2⁻³²)·r.
3. If r < 2⁻¹⁰²², then these sums are at most r itself.

Both branches, real and complex, are covered. So r alone is not quite an upper bound. The callers pay the factor 1+2⁻³² with their own factor 1+2⁻³⁰.

**Computes.** The larger of the largest row sum and the largest column sum of |V|. Steps, with p = 1+2⁻⁵⁰, which is a double:
- s_ij = RN(|Re h_ij| + |Im h_ij|) in the complex case, s_ij = |h_ij| in the real case;
- t_ij = RN(s_ij·p), c_ij = RN(t_ij + rad_ij), b_ij = RN(c_ij·p);
- r = the maximum of all column sums and all row sums of b, as the library adds them.

The low words are not read. *Example with all assumptions:* n = 1, E = the ball (0, 0, 0), V = 0; then r = 0. (In Lean: `_largest_line_sum.exists_example`.)

**Why.** *Signs.* s_ij is ≥ 0, +∞ or not a number, and so is rad_ij. Products with p > 0, sums and maxima of such values are again of this kind. This is conclusion 1.

*Finite.* Let r be finite. A maximum that is finite has only finite arguments here, since +∞ and "not a number" are handed on. So all line sums are finite. A finite sum of numbers of this kind has finite summands, so all b_ij are finite. Going back through the steps, c_ij, t_ij, rad_ij, s_ij and both parts of h_ij are finite.

*One entry.* The indices are left out. Put m = |Re h| + |Im h|, or m = |h| in the real case.
- For a double x ≥ 0 we have x·p ≥ x. Rounding keeps order and leaves x fixed, so RN(x·p) ≥ x. Hence t ≥ s and b ≥ c.
- A rounded sum of two doubles ≥ 0 is at least (1−u) times the exact sum. This holds also for very small numbers, where such a sum is exact. So s ≥ (1−u)m and c ≥ (1−u)(t+rad).
- Together b ≥ (1−u)((1−u)m + rad) ≥ (1−u)²(m+rad).
- The low word adds at most 2u·m to the size of the centre. So |V| ≤ (1+2u)m + rad ≤ (1+2u)(m+rad).

So (1−u)²·|V| ≤ (1+2u)·b.

*One line.* Let σ be the computed sum of n numbers b₁, …, b_n ≥ 0, added in any order. Then σ ≥ (1−u)ⁿ⁻¹·Σb_k. Proof by induction: the last addition joins sums of k and n−k numbers. By induction and with one more factor 1−u, the result is at least (1−u) to the power 1+max(k−1, n−k−1) ≤ n−1 times the exact sum. Additions of 0 at the start are exact. Now σ ≤ r, so for each line

(1−u)ⁿ⁺¹·Σ|V| ≤ (1+2u)·(1−u)ⁿ⁻¹·Σb ≤ (1+2u)·r.

It remains to see that 1+2u ≤ (1+2⁻³²)(1−u)ⁿ⁺¹. By Bernoulli's inequality (1−u)ⁿ⁺¹ ≥ 1−(n+1)u ≥ 1−2⁻³³−2⁻⁵³. The product with 1+2⁻³² is at least 1+2⁻³²−2⁻³³−2⁻⁵²−2⁻⁶⁵ ≥ 1+2⁻³⁴, which is more than 1+2u. This is conclusion 2.

*Very small r.* Let r < 2⁻¹⁰²².
- If x, y ≥ 0 are doubles and RN(x+y) < 2⁻¹⁰²², then the sum is exact. For if x+y were ≥ 2⁻¹⁰²², its rounded value would be, too. So x+y < 2⁻¹⁰²² is a multiple of 2⁻¹⁰⁷⁴, and each such number is a double.
- No partial sum of a line exceeds the final sum, since the summands are ≥ 0 and rounding keeps order. So all partial sums and all b_ij are ≤ r < 2⁻¹⁰²², and each σ is the exact sum of its b_ij.
- s ≤ t ≤ c ≤ b < 2⁻¹⁰²². So s = m and c = t+rad are exact, and b ≥ c ≥ m+rad.
- Each part of h has size < 2⁻¹⁰²². So each part of the low word is smaller than 2⁻⁵²·2⁻¹⁰²² = 2⁻¹⁰⁷⁴, the smallest positive double. So it is 0, and |V| ≤ m+rad ≤ b.

Hence Σ|V| ≤ Σb = σ ≤ r in each line. This is conclusion 3. ∎

**Used by.** `closing_factor` (:50) and `closing_factor_lazy` (:65).

**Open.** Nothing.

## `closing_factor` (lines 40-52)

**Assumes.**
- The arithmetic `ar` is ball arithmetic. *Caller: `cells/cell_form.py:1170` hands on the arithmetic that it was given. The certified call is `cells/block_leaves.py:334`, with the `BallBackend` made at :276.* With the other arithmetic (`FloatBackend`) the function returns eps = 0 (`cells/band_closing.py:45-46`) and **nothing is claimed**. This was found only in the self-test (`checks/selftest_stage.py:1753`).
- The ball matrix G encloses X. *Caller: `cells/cell_form.py:1169`. G is the result of `closing_inverse`: stored numbers with low words 0 and radius 0 (`arith/backends.py:215-218`). X is the matrix of these numbers, in which **a real or imaginary part that is not finite is replaced by 0**. So X exists in every case, and G encloses it (contract of `data`, conclusion 2). No line tests before the call that the numbers are finite. Conclusion 3 says afterwards that they are. Then nothing was replaced, and X is the matrix of the stored numbers itself.*
- **If all high words of G are finite,** X is exactly Hermitian. Otherwise nothing is assumed here. *Caller: the same line. If all stored numbers are finite, those at (i,j) and (j,i) have equal real parts and opposite imaginary parts. Shown below, in "X is Hermitian". In Lean, `closing_factor.inputs_of_mirror` gets this assumption and the one before from this property.*
- In both products the left factor has as many columns as the right factor has rows. *Lines 42-44 and 47-48: G is square of order n, since `_closing_matrix` makes it as a sum of a matrix and its adjoint (:401), and L comes from a triangular solve with the unit matrix of order n. So G, L, L\* and G·L\* all have n rows and n columns. This has to be said here, because for large n `mm` tests it only after rounding up to a multiple of 128. In Lean the types force it.*
- The order n is at most 2²⁰. *Memory: as above; G alone takes 16n² bytes, that is 2⁴⁴ bytes for n = 2²⁰.*
- The two matrix products report no fault. *Test: `raise_if_fault` at `cells/block_leaves.py:377` (coupled cells) and `:435` (uncoupled cells). Each stands before the line that records the result (:390, :439). A pass means that the fault word is 0. That no report is lost is shown below, in "The fault report"; for the kernel that Triton starts this uses the specification L18 of `Audit/Common/Assumptions.md`, section 8 (source of Triton 3.5.1 and PyTorch 2.9.1). In Lean the assumption is "no bit was set during this call". The step from the passed test to it is the lemma `FaultWord.mark_of_pass`. No caller uses this lemma yet, because no caller is written in Lean yet.*
- The tables of moduli of `ar` fit its number of bits (Lean: `BackendFits`). Only the long way of `mm` reads them. *Caller: `cells/block_leaves.py:276` makes `ar` with 100 bits; `ModuliPlan.__init__` and `device_struct` make the tables. `arith.MatrixCallsLow.backendOf_fits` derives the property for a Lean description of these tables; that the program builds what it describes is by reading (`arith/residue_product.md`, `ModuliPlan.device_struct`, Open).*
- `ar.summation` is "two_pass"; Lean models the short way only for this value. *It is the default (`arith/backends.py:172`), and `cells/block_leaves.py:276` does not set it.*

**Concludes.** The outputs are the matrix L, the number eps, and bits that may have been set in the fault word. If the function returns and no fault is reported:
1. L is returned as a ball matrix with low words 0 and radii 0, and all its entries are finite. So L is one exact matrix.
2. eps is a finite double with 0 ≤ eps < 10⁻⁶.
3. All stored entries of G are finite.
4. X is positive definite.
5. z\*X⁻¹z ≤ |Lz|²/(1−eps) for each complex vector z.

If the test at line 51 fails, the call returns nothing. `cells/block_leaves.py:339-342` catches this and marks the blocks as failed, and `count/leaf_stage.py:86-90` then stops the stage. Of the failed call only the closing matrix can survive, in the store `closing_memo`. That is harmless: a closing matrix is a proposal and is tested again at each use. If the Cholesky factorisation itself fails, the library raises an error of its own. `cells/block_leaves.py` catches only two kinds of errors (:36), and this is not one of them. So the job ends.

**Computes.** A matrix L with L\*L close to X⁻¹, and a bound for how close.
- g = the high words of G. C = a Cholesky factor of g in floating point. L ≈ C⁻¹, from a triangular solve. **C and L are only proposals; nothing is assumed about them.**
- E = a ball matrix for W = L·(X·L\*) − I. First the product G·L\*, then L times the result, both in ball arithmetic; then the subtraction of the exact matrix I.
- r = `_largest_line_sum`(E).
- eps = RN(r·(1+2⁻³⁰)). The factor 1+2⁻³⁰ is a double, and r is moved to the host without change.
- The program stops unless eps < 10⁻⁶. (The number in the program is the double nearest to 10⁻⁶. It is slightly smaller than 10⁻⁶.)

*Example with all assumptions:* n = 1, G = the ball (1, 0, 0), X = 1. With the proposal L = 1 only the tiny radii of the products enter eps, and the test passes. In Lean: `closing_factor.exists_result`, for every backend object. It is a run of the model, which leaves the mark open where a factor fails the test of the low words.

**Why.** From the called functions only this is used:
- `data`, `adjoint`, `mm`, `evaluate` of `arith/backends.py`: if the inputs enclose their matrices and no fault is reported, the result encloses the exact result.
- `evaluate`, for a difference of balls that enclose matrices: if the radii of the result are finite, those of its first term are finite.
- `mm`, for factors that enclose matrices: if no fault is reported and all radii of the result are finite, then all high words and all radii of both factors are finite. Conclusion 1 needs this for the left factor, conclusion 3 for both. This is conclusion 3 of `mm` on the page of `arith/backends.py`, for n ≥ 1 (for n = 0 `_largest_line_sum` stops with an error). It is proved there by hand. In Lean it is part of `BallBackend.mm.contract`: for the left factor for all sizes; for the right factor on the long way for all sizes, and on the short way up to 2,000,000 columns. The reasons, for the two ways that `mm` has here:
  - *Two-pass sum:* every high word and every radius enters the radius of the result, also next to a factor 0, because 0 times infinity is not a number (`tile_product`, conclusion 4, page of `arith/kernels/short_products.cuh`).
  - *Integer product:* a row with a high word that is not finite is reported (`arith/kernels/residue_product.cu:245-247`), and the radii are covered as well (`product_nt`, page of `arith/backends.py`).
  - *The exception in that conclusion does not occur.* The one-pass sum skips terms and does not have the property for the right factor. Its switch is off by default (`arith/backends.py:172`, not set at `cells/block_leaves.py:276`), and it is otherwise taken only for more than 2,000,000 columns (`arith/balls.py:1083`). Here n ≤ 2²⁰ = 1,048,576.
- the contract of `_largest_line_sum`.

*Step 1, the enclosure.* It is not yet known that L is finite. Let L₀ be the matrix L in which each part that is not finite is replaced by 0. The balls made from L enclose L₀, by the contract of `data`, and so their adjoint encloses L₀\*. The matrix I is stored exactly. So both factors of each product and both terms of the difference enclose matrices, and E encloses W = L₀XL₀\* − I, and the contract of `_largest_line_sum` can be used with V = W.

*Step 2, all numbers are finite.* The function returned, so eps < 10⁻⁶ is true. This is false if eps is +∞ or not a number. By its contract r is ≥ 0, +∞ or not a number. So r is finite, and 0 ≤ eps < 10⁻⁶. By conclusion 2 of `_largest_line_sum` all radii of E are finite. So the radii of the product L·(G·L\*) are finite. By the property of `mm`, all entries of L are finite, and so are all high words and radii of G·L\*. By the same property for this product, all entries of G are finite. So nothing was replaced in L: L is an exact matrix, L₀ = L, and W = LXL\* − I.

*Step 3, each row sum of |W_ij| is at most eps.*
- If r ≥ 2⁻¹⁰²², then r·(1+2⁻³⁰) is in the normal range. So eps ≥ (1−u)(1+2⁻³⁰)·r ≥ (1+2⁻³²)·r, and this is at least each row sum.
- If r < 2⁻¹⁰²², then each row sum is at most r. Rounding keeps order and leaves r fixed, and r·(1+2⁻³⁰) ≥ r. So eps ≥ r.

*Step 4, W is small.* By step 2 all high words of G are finite. So X is Hermitian by assumption, and W is Hermitian. (Steps 1 to 3 did not use this.) Let λ be an eigenvalue of W with eigenvector w, and let |w_i| be the largest of the |w_j|. Then |λ||w_i| ≤ Σ_j |W_ij||w_j| ≤ eps·|w_i|. So |λ| ≤ eps, and

(1−eps)·I ≤ LXL\*.

*Step 5, X is positive definite.* If L\*v = 0, then 0 = v\*LXL\*v ≥ (1−eps)|v|², so v = 0. Hence L\* and L are invertible. For v ≠ 0 put w = (L\*)⁻¹v ≠ 0. Then v\*Xv = w\*LXL\*w ≥ (1−eps)|w|² > 0.

*Step 6, the bound.* All eigenvalues of LXL\* are at least 1−eps, so those of its inverse (L\*)⁻¹X⁻¹L⁻¹ are at most 1/(1−eps). Put y = Lz. Then z\*X⁻¹z = y\*(L\*)⁻¹X⁻¹L⁻¹y ≤ |y|²/(1−eps). ∎

**X is Hermitian.** `closing_inverse` (:301-342) has three ways to its result.
- *A new matrix* (:337, :342). `_closing_matrix` computes some complex matrix M in floating point. Its last lines (:399-401) keep only the strictly lower part T of M and the real parts d of the diagonal. They return T + T\* + diag(d). At each place at most one of the three summands is not 0, since `tril` writes the number 0 at all other places (specification: PyTorch, standing assumption). Let all numbers of the result be finite. Then nothing is rounded, also if PyTorch multiplies the second summand by 1 + 0i first: for finite c, d the product is (1·c − 0·d) + i(1·d + 0·c) = c + id. So the entries (i,j) and (j,i) have equal real parts and opposite imaginary parts, and the diagonal has imaginary part 0. This is called the *mirror property* here. It holds however inaccurate M was. **If a part is not finite, it can fail,** because 0·∞ is not a number; example in `_closing_matrix`. That does no harm here, since the property is assumed only for finite numbers.
- *A stored matrix* (:330-334). The store receives a matrix only at :341, and this is a matrix of the first kind. The ball matrix G uses the same memory as the store. All uses of closing matrices were looked at in `cells/cell_form.py` (:1128-1133, :1164, :1169-1175, :1203-1218). None of them writes into it.
- In both cases the matrix is replaced by its complex conjugate if the mode is a mirror image (:334, :342). This only changes signs of imaginary parts, so the mirror property stays, and finite numbers stay finite.
- *The branch :304-309*, a multiple of the matrix Γ from the geometry. No certified call reaches it. It needs block data without the entry `closing`. `cells/leaf_data.py:106-107` always sets this entry when there are block data, and the copies made in `cells/block_leaves.py:149, 181` keep it. Without block data all modes belong to the own block (`cells/cell_form.py:1314-1316`). Then line 1169 is not reached, since it needs a mode outside the own block (:1153-1156), and the list at :1123 is empty.

So if all stored numbers are finite, the matrix X of these numbers is exactly Hermitian. This step is proved in Lean (`closing_factor.inputs_of_mirror`). The mirror property itself is read off from the lines above. The contracts of `closing_inverse` and `_closing_matrix` need to conclude it only for finite matrices. They do: conclusion 1 of each, by hand, not in Lean.

The matrix from `_closing_matrix` is always complex (:348, :367-369). So here `_largest_line_sum` always takes its complex branch.

**The fault report.** The word on the card can lose a report only if two streams change it at the same time, if it is read too early, or if somebody clears it.
- *Which products report.* `mm` has two ways. For small n it takes the two-pass sum (`arith/backends.py:295-296`, `arith/balls.py:1090-1094`). Its kernel has no access to the fault word. Only the test of the low words before it can set a bit (`arith/balls.py:1010-1020`), and the enclosure already implies what is tested there. For larger n it takes the integer product, whose kernels set bits for a norm out of range, a wrong scaling or a failed check. There the enclosure rests on the fault word.
- *Streams.* All work of `closing_factor` is started on the current stream of PyTorch (`arith/balls.py:75-76`, `arith/residue_product.py:273-274`). In the leaves of the cells the current stream is the default stream. There is one more stream in this process, made at `cells/block_leaves.py:277`. It is current only inside `to_host` (:89-99). There it copies finished matrices to the host and never touches the fault word. The extra threads of the process (:737) only write files from host memory. Several processes can share a card, but each has its own word.
- So all changes of the word stand in one queue. The steps that read, change and write the word (`arith/balls.py:1020`, `:1146`) run between kernels, never beside one. The report at `arith/residue_product.py:390` goes to a second word, which no kernel writes to; `raise_if_fault` reads both words. Inside a kernel the bits are set by an atomic operation. **So no report of these products is lost.**
- *Reading.* `raise_if_fault` copies the word to the host on the same stream. So it waits for all products before it.
- *Clearing.* The word is set back to 0 by `raise_if_fault` itself, which then raises an error, and by `reset_after_fault` (`cells/block_leaves.py:282-292`), which is called only after a failure. If a bit was set, all blocks of the group that are not yet recorded fail, and the stores of closing matrices and products are emptied. A block recorded before had passed the test after all products of `closing_factor` for this group. So a cleared report never belongs to a recorded result.

This uses two specifications: kernels of one stream run one after the other (CUDA), and PyTorch and Triton start their work on the current stream (`Audit/Common/Assumptions.md`, section 8, L18).

**Used by.** `cells/cell_form.py:1170`, in `row_terms`, for a mode outside the own block. This way is taken only if the leaves of a cell are formed for one block alone, and this is not block 0 (`cells/block_leaves.py:278`, `cells/cell_form.py:1334-1336`). It also happens inside a run with several blocks: `task` forms the leaves again for the blocks that failed because a matrix was not positive definite (`cells/block_leaves.py:454-460`). If only one such block is left, `closing_factor` is used for it. For several blocks together, and for block 0 (`cells/block_leaves.py:301`), `closing_factor_lazy` is used. The caller uses:
- L as an exact matrix: it forms balls for L·z, for z = the coupling and for the extra columns (`cells/cell_form.py:1178-1179`). This is conclusion 1.
- 1/(1−eps) as an exact fraction (`cells/cell_form.py:1180`), so eps must be finite and less than 1. This is conclusion 2.
- The bound itself: `subtract_square` (`cells/cell_form.py:216-255`) subtracts |Lz|²/(1−eps) in place of z\*X⁻¹z. This is conclusion 5.
- X > 0, in the inequality at the top of this page. This is conclusion 4.
- The matrix G once more (`cells/cell_form.py:1175`), in the extra columns. This must be the same X, and it is: the same variable.

That the *other* block subtracts q\*Xq with the same X is not a matter of this function. It rests on `equality_key` and belongs to its section.

**Open.** Nothing.

## `closing_factor_lazy` (lines 55-65)

**Assumes.**
- The arithmetic `ar` is ball arithmetic. *Caller: `cells/cell_form.py:1204` hands on the arithmetic of the form, a `BallBackend` made at `cells/block_leaves.py:276` or `cells/block_zero.py:395`.* In the other mode (`cells/band_closing.py:61-62`) eps = 0 is returned and nothing is claimed.
- The ball matrix G encloses X. *Caller: `cells/cell_form.py:1203`, where G is the result of `closing_inverse`: stored numbers with low words 0 and radius 0. X is the matrix of these numbers, with 0 in place of each real or imaginary part that is not finite. So X exists in every case, and G encloses it (`data`, conclusion 2). No line tests before the call that the numbers are finite. If eps is finite, they are (conclusion 1 below); then nothing was replaced.*
- **If all stored numbers of G are finite,** X is exactly Hermitian. Otherwise nothing is assumed. *Caller: the same line; `closing_inverse`, conclusions 1 and 2.*
- In both products the left factor has as many columns as the right factor has rows. *Lines 57-60, 63-64: G is square of order n (:401), and L comes from a triangular solve with the unit matrix of order n. So G, L, L\* and G·L\* all have n rows and n columns.*
- The order n is between 1 and 2²⁰. *At least 1: `_largest_line_sum` stops for n = 0. At most 2²⁰, by memory: G alone takes 16n² bytes, 2⁴⁴ for n = 2²⁰.*
- The two matrix products report no fault. *Test: the fault word, read later at `cells/block_leaves.py:377, 435` and `cells/block_zero.py:423`; see "The fault report" in the section of `closing_factor`.*

**Concludes.** Outputs: the ball matrix L, the number eps (one double, still on the card), and bits of the fault word. **The function itself tests nothing.** If no fault is reported:
1. eps is ≥ 0, or +∞, or not a number. If eps is finite, all entries of L and of G are finite. L has low words 0 and radii 0, so it is one exact matrix.
2. If eps is finite and eps < 1, X is positive definite and z\*X⁻¹z ≤ |Lz|²/(1−eps) for each complex vector z.

The condition in 2 is tested by `close_sources` (:487, :493), which refuses eps ≥ 10⁻⁶ and "not a number". Each pair (L, eps) reaches this test: it is put into the list of pending entries (`cells/cell_form.py:1214`), the list goes to `close_sources` (:1240), and :1245 requires that nothing is left. Between the two places L is used only to form products (:1205, :1213); they enter the form after the test.

**Computes.** A matrix L with L\*L close to X⁻¹, and a bound for how close. g = the high words of G. C = Cholesky factor of g in floating point, by a library function that does not stop on failure; its failure mark is thrown away. L ≈ C⁻¹ by a triangular solve. C and L are only proposals. E = ball matrix for L·(G·L\*) − I. r = `_largest_line_sum`(E). eps = RN(r·(1+2⁻³⁰)).

**Why.** Of the called functions the same facts are used as under "Why" of `closing_factor`. C and L may be any arrays. Line 58 returns an array also if the factorisation fails, and then the triangular solve can give any numbers. (If a library function raises an error instead, the call returns nothing and the job ends.)

*The sign of eps.* By conclusion 1 of `_largest_line_sum` r is ≥ 0, +∞ or not a number. 1+2⁻³⁰ is a double > 0. So eps = RN(r·(1+2⁻³⁰)) is of the same kind.

*Conclusion 1.* Let L₀ be L with 0 in place of each part that is not finite. By `data` the ball matrix L encloses L₀, and its low words and radii are 0. The matrix I is stored exactly. So by `adjoint`, `mm`, `evaluate` the ball matrix E encloses V = L₀XL₀\* − I. Now let eps be finite.
- Then r is finite, because the product of +∞ or "not a number" with a positive number is not finite. By conclusion 2 of `_largest_line_sum` all radii of E are finite.
- E is the difference of L·(G·L\*) and I. So all radii of L·(G·L\*) are finite (`evaluate`, conclusion 2).
- By `mm`, conclusion 3, all high words of L and all high words and radii of G·L\* are finite. The same conclusion for G·L\* gives that all high words of G are finite. (Its exception is a product with more than 2,000,000 columns. Here n ≤ 2²⁰ = 1,048,576.)

So nothing was replaced: L₀ = L, X is the matrix of the stored numbers, and V = LXL\* − I.

*Conclusion 2.* Let eps be finite and eps < 1.
- *Each row sum of |V_ij| is at most eps.* If r ≥ 2⁻¹⁰²², the product with 1+2⁻³⁰ is in the normal range and does not overflow. So eps ≥ (1−u)(1+2⁻³⁰)r ≥ (1+2⁻³²)r, since 2⁻³⁰ − 2⁻⁵³ − 2⁻⁸³ > 2⁻³². By conclusion 2 of `_largest_line_sum` this is at least each row sum. If r < 2⁻¹⁰²², each row sum is at most r by conclusion 3 there, and eps ≥ r, because rounding keeps order and leaves r fixed.
- *(1−eps)·I ≤ LXL\*.* By conclusion 1 all stored numbers of G are finite. So X is Hermitian by assumption, and V is. Let Vw = λw, w ≠ 0, and let |w_i| be the largest |w_j|. Then |λ||w_i| ≤ Σ_j|V_ij||w_j| ≤ eps·|w_i|, so |λ| ≤ eps.
- *X > 0.* If L\*v = 0, then 0 = v\*LXL\*v ≥ (1−eps)|v|², so v = 0. So L\* is invertible, and L too. For v ≠ 0 put w = (L\*)⁻¹v ≠ 0. Then v\*Xv = w\*LXL\*w ≥ (1−eps)|w|² > 0.
- *The bound.* The eigenvalues of (LXL\*)⁻¹ = (L\*)⁻¹X⁻¹L⁻¹ are at most 1/(1−eps). With y = Lz: z\*X⁻¹z = y\*(L\*)⁻¹X⁻¹L⁻¹y ≤ |y|²/(1−eps).

Only eps < 1 was used, not eps < 10⁻⁶. ∎

**In Lean.** `closing_factor_lazy.contract` (`cells/BandTerms.lean`). Assumptions:
- G encloses X. *`closing_inverse`, `cells/cell_form.py:1203`.*
- If all high words of G are finite, X is Hermitian. *`closing_inverse`, conclusions 1 and 2.*
- n ≤ 2²⁰. *Memory, as above.*
- The two matrix products report no fault. *The fault word, as above.*
- The calls `mm` and `evaluate` are any results with the properties that their pages conclude. *For the definitions of `arith/backends.lean` this needs that the tables of moduli of `ar` fit (`BackendFits`). Supplier: the maker of `ar` and `ModuliPlan.__init__` / `device_struct`; that the program's tables are those of Lean is by reading.*

It concludes conclusions 1 and 2. Not in Lean: the other arithmetic (:61-62). The Cholesky factor and the triangular solve are any arrays. n ≥ 1 is not assumed. A run without fault of the backend definitions is shown only for order 1 and G = 0 (`closing_factor_lazy.exists_backend`); with arbitrary results of the calls, `closing_factor_lazy.exists_result`. Neither is shown to have eps < 1.

**Used by.** `cells/cell_form.py:1204`, in `_row_terms_part_B`: leaves of several blocks together, and block 0.

**Open.** Nothing.

## `BandTerms.band_terms` (lines 73-197)

Notation for this section. The band mode is s = (s₀, s₁), k = s₀·m. For a harmonic a of the model field, S_a and G_a are the 3×3 matrices of its tables `S` and `G`, W_a and O_a the vectors of its tables `W` and `O`; a bar is the complex conjugate. C is the constant 3×9 matrix with Cs = the three antisymmetric parts of s (`cells/field_products.py:88`). L_G is the 9×3 matrix with L_G c = [Gc]_× − ½[c]_×Gᵀ. An own source is an own mode j with s = j + a; it has strain S_j, velocity V_j, vorticity Ω_j, linear in (y_j, ξ_j, x_j) after the shift of y_j by K₀. A row i sees s if its mode is s + a; φ_i are its test functions. ϱ = r, or 1 on a cell at the axis; r_low is the smallest r of the cell, or 1 at the axis. All functions are given by coefficients in a polynomial basis that is orthonormal on the cell, with weight 1, or with weight r on a cell at the axis. So |·| is the L² norm with this weight. P_Q keeps the degrees ≤ Q in both variables.

**Assumes.**
- Ball arithmetic. *Caller: `cells/cell_form.py:1231`, called at :1243; arithmetic as in `closing_factor_lazy`.* The other mode is not claimed.
- F encloses a Hermitian matrix F°. *Caller: F starts as zero (`cells/cell_form.py:1328`) and is changed only by functions whose contracts say what is added.*
- Lam_s > 0, and Lam_v > 0 if it is given. *Caller: the band weights come from `cells/budgets.py:146, 151`, which return nothing unless they are positive (false for "not a number"); `cells/leaf_data.py:276` then stops. Lowering keeps them positive (:309), minima over blocks too (`cells/block_leaves.py:143, 168`).* Zero would stop the program with a division by zero.
- r_low > 0. *`cells/cell_form.py:1311`: r_low is 1 if r₁ = 0, and else r₁. No cell has r₁ < 0: each box is that of a cell of the quadtree, with r₁ a whole multiple ≥ 0 of a size > 0 (data check `cells/skeleton.py:29` with `cells/mesh.py:73-77`; H₀ = 40960 by `checks/side_conditions.py:672-674`).*
- Without Lam_v: k is not 0, 1, −1. *`cells/budgets.py:137-146` leaves Lam_v out only for |k| ≥ 2.* Otherwise the exact fractions at `cells/band_closing.py:103, 108` stop. In the certified run Lam_v is always left out: a band mode has |n| > J ≥ 0 (`cells/leaf_data.py:395-398`), and m = 19 (`checks/clauses.py:345-349`). The branch with Lam_v (:134-149) is described all the same.
- 0 < θ_B < 1. *Data check: `checks/mode_rule.py:61` for the run with block 0; `count/count.py:108` requires the same value in all runs.*
- The share α of this leaf in s is an exact fraction ≥ 0. *Caller: `cells/cell_form.py:1394-1398`; data check `assembly/index_checks.py:984-985` (each share is the quotient of positive numbers prescribed there), and the sum over the blocks is at most 1: `cells/cell_form.py:1321-1322`.* If α = 0, the leaf has no own source and no own row. *Test `cells/band_closing.py:170`.*
- The stored tables enclose the exact ones: products with S_a, L_{G_a}, r·L_{G_a} (`cells/cell_form.py:277-315`, `:263-275`, `:1105-1113`); S_j, V_j, Ω_j (:391-404); the rows W̄_a×φ_i, φ_i×Ō_a, and φ_i×Ō_a times r (:860-889, :920-965), with **no** degree cut off, by the sizes at :864-865. *Caller: the form makes them before the band modes (`cells/cell_form.py:1252-1260`); the contracts of these functions must conclude it.*
- All own rows that see s are already registered. *Caller: `cells/cell_form.py:1224-1243` runs a band mode after the last row that sees it; rows are registered at :1149 and :1188.*
- No extra "hold" column acts on a band mode. *Test :90-91 if the cell has no neighbour blocks; it is switched off otherwise (`cells/leaf_data.py:216`). Then the caller supplies it: `cells/leaf_data.py:406` hands on only holds on own modes (n, L) with n in the list of the form, hence |n| ≤ J, and `cells/leaf_data.py:395-398` takes all such modes out of the band. The data check `cells/columns.py:117` says the same of all holds of the cell.*
- No extra "port" column acts on a band mode: `port_band` = 0. *`cells/cell_form.py:1390` with `cells/columns.py:309`; the option is fixed to 0 at `cells/leaf_setup.py:76, 137-142` and tested again at `checks/mode_rule.py:65`.*
- A stored product belongs to its key. *Contract of `memoized` (`cells/cell_form.py:1422-1428`), test of the cell at :1338-1340. By reading, the keys fix the exact matrices: harmonic and data key for the sources, and k too at :124 (`cells/band_closing.py:124, 140, 144`; the matrices at :140-146 do not depend on k); (n_i, s₀, s₁−l_i) for the rows (:116); s₀, s₁ minus the own block, part, and the set of the n of the own rows for the tails (:196-197), listed always by rising n (`cells/block_leaves.py:177, 245`, `cells/block_zero.py:400`).*
- The index lists of the own variables lie inside F and have no repetition. *They are the places of (ξ_j, x_j) of own sources and of own rows (`cells/cell_form.py:1373-1375`), which are separate ranges below the order of F (:1366-1372). Harmonics are keys of a dictionary, so each source comes once. `guard_indices` (`arith/balls.py:1168-1169`) tests the lists too. For the lists made on the host this stops before anything is written. For the strips of a wide square (`cells/cell_form.py:233`), which are pieces of the tested list, it only sets the fault word, which is read after the write.*
- In each product the inner lengths agree. *By reading. With N_S = (Q+1)²: at :96 both are 3, since the matrix there is 9×3 and the other one is reshaped to 3 rows. At :125, 141 the table of L_{G_a} has 3Q² columns (`cells/cell_form.py:273`), and V_j has 3Q² rows. At `cells/band_closing.py:126, 142` both are 3N_S. At :127, 145 both are 9N_S (`cells/cell_form.py:274`). The square itself is a product of one matrix with itself. Its parts have equally many rows, 9N_S or 3N_S: the rows of degree ≤ Q are picked out at `cells/band_closing.py:119`. The products :165-168 need ports on band modes.*
- No fault is reported. *Read later, see the top of the page.*

**Concludes.** Changed: F; entries and counters of the store of products; the lists of row products `row_W`, `row_O`, `row_Or`, `pending_need`, which are scratch and are emptied before the next use; two caches, `test_phi` (test functions, by n) and the row numbers of `masked_rows`; bits of the fault word. **Not changed:** Fy, Hyy, `y_touch`, `info`. Nothing is returned.
1. In a form with part A (one block alone, or the part that several blocks share, made at `cells/cell_form.py:1479`) and α > 0: F encloses F° − Σ (f₁·|P_Q(Zp + Rq)|² + f₂·|(1−P_Q)Rq|²), the squares read as Hermitian matrices, with
 - f₁ = 1/(Λα) and f₂ = 1/(Λα(1−θ_B));
 - Λ > 0 and α > 0, so both factors are positive;
 - p = the (ξ, x) of the own sources, q = the multipliers of the own rows that see s;
 - one summand if Lam_v is absent, two otherwise; Z, R, Λ below.
 Both triangles of F are updated. The factors are exact fractions, so there is no rounding outside the balls.
2. If α = 0, or if there is no own source and no own row: F is unchanged.
3. In a form without part A the function only calls `_band_port_terms`, which changes nothing. The band terms then came in with the stored part A.
4. The branches with ports (:165-168 when not empty, :172-188) are not covered: `port_band` = 0.

What is **not** concluded: the tail (1−P_Q)Zp of the sources is not paid here. It is paid with the share θ_B in `cells/cell_form.py:692-853`. That the list of band modes is complete is a statement about all calls together: `assembly/index_checks.py:1056-1064`.

**Computes.** With J\*(c) = the 3×3 matrix whose second column is (N_k⁻¹)\*c and whose other columns are 0, where N_k has the rows (ik, −1, 0), (1, ik, 0), (0, 0, ik):
- *Lam_v absent:* Λ = r_low·Lam_s, Zp = ϱ Σ_j [½L_{G_a}V_j − CᵀS_aΩ_j + ½ r J\*(L_{G_a}ᵀS_j)], Rq = ϱ Σ_i [Cᵀ(W̄_a×φ_i) + r J\*(φ_i×Ō_a)]q_i.
- *Lam_v given, first summand:* Λ = r_low·Lam_s, the same without the terms with J\*.
- *Second summand:* Λ = r_low·Lam_v, Zp = ϱ Σ_j ½L_{G_a}ᵀS_j, Rq = ϱ Σ_i (φ_i×Ō_a)q_i.

With f = 1/(1−k²), (N_k⁻¹)\* has the rows (−ikf, −f, 0), (f, −ikf, 0), (0, 0, i/k). The columns of y_j are not used, and the y part of the form is not touched. **The coupling of y_j with a band mode is left out here and must be paid elsewhere.** `Audit/Common/CellForm.md`, step 4, pays it: y_j and the whole band mode belong to the rest of the field, and one pointwise bound covers all potentials between two parts of the rest. That page is a proof by hand, with several readers besides its writer; step 4 is also proved in Lean (`Common.CellForm.remainder`). It rests on its own hypotheses. Each summand is subtracted as f₁·C₁\*C₁ and f₂·C₂\*C₂ with ball products. If the tail has no rows, its product is exactly 0.

**Why.** Here a contract is meant by the name of its function; `subtract_square`, `leak`, `need`, `lg_tables`, `_field_tables`, `_prepare_modes`, `masked_rows`, `memoized` stand on the page `cells/cell_form.md`. "Encloses" is always the full definition: an entry that is not finite claims nothing, and each contract covers this.

*The lists (:81-88).* `port_band` = 0, so `sources` holds the pairs (a, j) with j own and s = j + a. Different harmonics a give different j, so each j comes once. `seers` holds the registered rows that see s. All own rows that see s are among them (Assumes); what is made for other rows is left out by `own` (:156-157) and never enters F.

*curl_t (:94-97).* X has 3n rows in the order (component, p), p = 0, …, n−1. The first change of shape puts the components into rows and (p, column) into columns. The product with the exact 9×3 matrix Cᵀ acts on the components only, and the second change of shape gives 9n rows in the order (matrix entry, p). So the result encloses CᵀX°, applied for each p.

*j_star (:99-108).* The upper left 2×2 block of N_k has the determinant (ik)² + 1 = 1−k² = 1/f. So N_k⁻¹ has the rows (ikf, f, 0), (−f, ikf, 0), (0, 0, 1/(ik)). Conjugated and transposed, with f real: (−ikf, −f, 0), (f, −ikf, 0), (0, 0, i/k). These are the exact numbers in :106-108. The three results stand in the blocks 1, 4, 7 (counted from 0) of nine. The entry (component c, direction d) of a 3×3 matrix has the number 3c+d, so these blocks are the column of the direction θ, d = 1. The other six blocks are exact zeros. k² ≠ 1 and k ≠ 0 by assumption. So the result encloses J\*, applied for each p.

*Z.* The basis is orthonormal for the weight r/r̂, with r̂ = ϱ. So the coefficient of a polynomial r̂g along the basis function φ_p is ∫∫ r·g·φ_p dr dz. By `_field_tables` and `lg_tables` the four tables therefore enclose the matrices that take coefficients to coefficients as follows: `LG_low`[a]: v ↦ P_Q(r̂L_{G_a}v); `S_mult`[a]: ω ↦ P_Q(r̂S_aω); `LG_r`[a]: s ↦ P_Q(r̂r·L_{G_a}ᵀs); `LG_v`[a]: s ↦ P_Q(r̂L_{G_a}ᵀs). There is no conjugate in them. The matrices V_j, Ω_j, S_j hold all coefficients of v, ω, s of T_j (`_prepare_modes`). P_Q acts on each component, so it commutes with Cᵀ and J\*. Hence
- :125-127 enclose the matrix of P_Q r̂[½L_{G_a}V_j − CᵀS_aΩ_j + ½r·J\*(L_{G_a}ᵀS_j)],
- :141-142 the same without the last term, :145 the matrix of P_Q r̂·½L_{G_a}ᵀS_j.

½ is exact, and the sums are ball sums. The rows have the order (entry or component, j(Q+1)+l), j, l ≤ Q; the columns are those of (y_j, ξ_j, x_j).

*R.* By `need`, `row_W`, `row_O`, `row_Or` at (i, s) enclose all coefficients of r̂(W̄_a×φ_i), r̂(φ_i×Ō_a) and r̂r(φ_i×Ō_a). A missing entry runs the call that was postponed at :113; it makes all entries for `seers`, and the third table if Lam_v is absent, which is the only case where :131 reads it. So :130-131 enclose the matrix of r̂[Cᵀ(W̄_a×φ_i) + r·J\*(φ_i×Ō_a)], :135 its first term, :138 that of r̂(φ_i×Ō_a), with no degree cut off. `split` (:118-120) picks the rows with both degrees ≤ Q, in the order of the rows of Z, and all the other rows (`masked_rows`). These are P_Q R and (1−P_Q)R.

*Stored matrices.* The exact matrices of the sources are determined by a and the key of j, and those at :125-127 also by k; those of the rows by n_i, s₀, s₁−l_i, since a = (n_i−s₀, l_i−s₁), φ_i depends on n_i only and k = s₀m. These are the keys. So by `memoized` a stored matrix encloses the same exact matrix.

*The branches.* `has_part_A` false: :153-154, conclusion 3 (`_band_port_terms`, Concludes). Otherwise, for each summand:
- `Z` in :165-168 is an empty list, because `port_band` = 0, and its products are not formed.
- α = 0: :170 demands that there is no own source and no own row; the loop goes on and F is unchanged. If there is no own source and no own row, :190 does the same. This is conclusion 2.
- Otherwise :191 calls `subtract_square` with `skip_y`. Its assumptions hold. All blocks have the same number of rows, 9N_S or 3N_S. Z_j has the columns of T_j; P_Q R_i has one column for each multiplier of i. The places are those of (ξ_j, x_j) of different own modes and of the multipliers of different own rows, so they are all different. The factor f₁ = 1/(Λα) is an exact fraction, > 0, since r_low, Lam_s, Lam_v and α are > 0. So F encloses F° − f₁C₁\*C₁ with C₁(p, q) = P_Q(Zp + Rq): the columns of y_j are cut off, and the stored source matrices are those of P_QZ, as shown above. Fy, Hyy and `y_touch` are not touched.
- If there are own rows, `leak` (:194-197) subtracts f₂C₂\*C₂ on the places of the multipliers, with C₂q = (1−P_Q)Rq and f₂ = 1/(Λα(1−θ_B)), an exact fraction > 0 because 0 < θ_B < 1. Its key fixes the rows: s₀, s₁−l, the summand, whether Lam_v is absent, and the set of the n_i. If no degree lies above Q, C₂ has no rows, and the product is exactly 0. If there are no own rows, Rq = 0.

As the coefficients are taken in an orthonormal basis, |C₁(p, q)|² and |C₂q|² are the two squares in conclusion 1. F° − f₁C₁\*C₁ − f₂C₂\*C₂ is again Hermitian, and both calls write the full square of places, so both triangles are updated. With Lam_v given, the same is done for the second summand. ∎

That these squares are enough for the band mode is mathematics and stands in `Audit/Common/CellForm.md`, step 9 (by hand and in Lean, `Common.CellForm.band_labels`): Λ|t|² + 2Re⟨t, g⟩ ≥ −|g|²/Λ, then the split of g over the blocks with shares α, with sum at most 1, and of the tail with shares θ_B, 1−θ_B.

**In Lean.** `BandTerms.band_terms.contract` (`cells/BandTerms.lean`). Assumptions for a form with part A:
- The stored tables enclose exact matrices. *Contracts of the table functions, page `cells/cell_form.md`.*
- F encloses a Hermitian F°. *As above.*
- `subtract_square` (with `skip_y`) and `leak` are any calls with this property (`SubtractsSquare`): if no fault is reported, the places are distinct and f > 0, they subtract f·C\*C at these places. *Their contracts, page `cells/cell_form.md`.*
- The calls `mm` and `scale` are any results with the properties that their pages conclude, and no call reports a fault.
- r_low, Lam_s and Lam_v (if given) are > 0; α ≥ 0; θ_B < 1; the places are distinct. *As above.*

It concludes conclusions 1 to 3, with the squares written in the exact table matrices, and that α = 0 leaves no own source and no own row. Not in Lean: `port_band` = 0 is built in. The choice of the own sources and own rows (:81-88). Which rows have degree ≤ Q and which form the tail (:118-120; any row maps in Lean). The basis, P_Q and the weight r̂. The test of :90-91. The stored products of `memoized` (that they belong to their keys). That Fy, Hyy and `y_touch` are not touched. That k is not 0, 1, −1 is not assumed: a run that would divide by zero does not exist in the model. No run without fault is shown.

**Used by.** `cells/cell_form.py:1231`, called at :1243, once for each band mode.

**Open.** Nothing.

## `BandTerms._band_port_terms` (lines 199-272)

**Assumes.** `port_band` is 0. *Caller: :153, the only one. `cells/cell_form.py:1390` sets it to 0 if there are no ports, and else to the option handed on at `cells/columns.py:309`. This option is fixed to 0 at `cells/leaf_setup.py:58, 76`; `:137-142` refuses any other text, and `checks/mode_rule.py:65` tests the value in every run.*

**Concludes.** The function returns nothing and changes nothing. It reads the share of the leaf and leaves at :209-211. Both possible values 0 of `port_band` (the number of ports 0, or the option 0) give this.

The rest, lines 212-272, is **not covered**: columns η that act on band modes, with coefficient α−1 for the own block and α for another. No certified call reaches it. With another option it would need its own contract, also for the index lists and the memory of `accumulate` at :268 and :270.

**Computes.** Nothing in the certified run.

**Why.** Lines 201-207 only read fields and define a function. The condition at :209 is "not (`port_band` and …)". `port_band` is a zero, so Python does not look at the rest, the condition is true, and :211 returns. The function `pieces` that was handed over is not called. ∎

*Equal inner lengths in the lines that are not reached.* Let g be a group and N_j = n_y+n_ξ+n_x.
- *:242.* The left factor has the first Σ(n_ξ+n_x) columns of the joined matrix, the sum over the sources j of g (:237). They are the columns of the source matrices without their y-part (:227), in the same order. The right factor has the blocks of the same j in the same order: w_j without its first n_y rows, where w_j is filled up to N_j rows (`cells/cell_form.py:96-100, 1382-1383`), or zeros with n_ξ+n_x rows. Equal.
- *:251.* The left factor has the other columns, one for each test function of the rows i of g. The right factor has ρ_i, or zeros with that many rows. **This is equal only if ρ_i has as many rows as i has test functions.** No page concludes it for this line, and a long product would not notice it.
- *:268.* A matrix times itself.
- *:272.* Both factors have the number of rows of the summand `ip`, 9N_S or 3N_S: the left one is a part of it, and the right one was made at :259 with the number of rows of a product at :242 or :251, whose left factors have these rows.

**In Lean.** `BandTerms._band_port_terms.contract` (`cells/BandTerms.lean`): with `port_band` = 0 the function returns F unchanged and no fault. The assumption `port_band` = 0 has the supplier named above. Lines 212-272 are not modelled (any call stands for them). The reading of the share at :204 is left out.

**Used by.** :153, in forms without part A.

**Open.** Nothing.

## `Closings.closing_inverse` (lines 301-342)

Short contract: other functions name this one as supplier of the symmetry of the closing matrix and of the digests.

**Assumes.**
- `groups` has the entry `closing`. *`cells/leaf_data.py:106-107` sets it whenever there are block data; the copies at `cells/block_leaves.py:149, 181` keep it. Without block data there is one block only (`cells/cell_form.py:1314-1316`), and none of the three callers is reached.* So the branch `cells/band_closing.py:304-309` is never taken.
- The coefficient of the detuning is 0. *Test :336; always 0 by `cells/leaf_data.py:244`.*
- `info` is given. *Callers: `cells/block_leaves.py:337`, `cells/block_zero.py:404`. Only the separate part A is made without it (`cells/cell_form.py:1479`). It forms no closing matrix: :1128 needs part B, and rows outside the own block, which :1169 needs, are left out at :1134-1136.*
- Nobody writes into a stored matrix. *Callers: the returned balls use the memory of the store. By reading, no caller writes into them (`cells/cell_form.py:1133, 1164, 1169-1180, 1203-1218`).*
- There is a store of closing matrices, and no entry is taken out of it while a leaf is formed. *Callers: `cells/block_leaves.py:331` hands on the store made at :279, one for all forms of the call. `cells/block_zero.py:403` hands on the store of products of the cell, in which `cells/band_closing.py:324` keeps the closing matrices, one for all forms of block 0. The store is emptied only at `cells/block_leaves.py:282-292`, after a failure, and then the leaf is given up. The lines that remove products (`cells/cell_form.py:1474-1489`) remove only entries whose key is a tuple; this entry has a text as key.*
- The numbers of the modes (n, l) and (−n, −l) that enter here are equal, and the reference frequency has the opposite sign. *`CellBlock.mode`, "Mirror image" (page `cells/leaf_data.md`).*
- The digest identifies the matrix. Positivity and equality of X in the leaf of the row rest only on the equal digest in the leaf of the source, where the matrix is tested; `assembly/index_checks.py:1127-1140` requires every needed label in both leaves. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27), see `equality_key`.*

**Concludes.** Outputs: the returned ball matrix G; the entry (n, l, src) of `info['closing_values']`; the stored pair (matrix, digest); tables in `closing_data`.
1. G has low words 0 and radii 0. Its high words have the mirror property of `_closing_matrix`, conclusion 1, also for parts that are not finite, in the form given there. This holds for a new matrix, a stored one, and its complex conjugate.
2. So G always encloses an exactly Hermitian matrix X. On and below the diagonal X has the stored numbers, with 0 in place of each part that is not finite; above the diagonal it has their mirrored numbers. If all stored numbers are finite, X is the matrix of the stored numbers itself.
3. After the call the entry is the digest of the matrix M₀ that this call used. An earlier entry with the same label is replaced without a comparison. If (src, l) < (0, 0), the function works with the mirrored label (−n, −l, −src), records the digest under that label and returns the complex conjugate of M₀; otherwise it returns M₀. This is the rule that `assembly/index_checks.py:1137-1139` expects.
4. A matrix from the store comes with its own digest, also if it was made for another block.
5. If two calls in one leaf have the same label, they use the same matrix M₀, bit for bit. So the one entry that is kept speaks for both.
6. G is square, and its order is the number of test functions of the mode i.

**Not concluded: that X is positive definite, or that G is finite.** In the leaf of the source this is tested (:51 in `closing_factor`; :493 for `closing_factor_lazy`). In the leaf of the row, −G is added to the form (`cells/cell_form.py:1132-1133`) and used for the extra columns (:1164, :1218) without any test.

For blocks that share one form, `cells/block_leaves.py:353` moves the labels by the difference of the blocks. For a mirrored label this would be wrong. The section of `CellLeaves.run.summary` on that page says why no mirrored label occurs in a class with several blocks, if the frequency a is not 0.

**Computes.** The closing matrix for the row mode (n, l) and the source block src: looked up by `closing_key`, or made by `_closing_matrix` and stored. No rounding of its own; the conjugate only changes signs.

**Why.** The branch :304-309 is not taken, since `groups` has the entry `closing`.
- *1.* The store receives a matrix only at :341, and it comes from `_closing_matrix` (:337). So M₀ has the mirror property of that section, conclusion 1. The conjugate changes the sign of the imaginary parts at (i,j) and at (j,i); equal real parts stay equal, opposite imaginary parts stay opposite, and "not a number" stays "not a number". `data` adds zero low words and radii.
- *2.* Take X as described there. It is Hermitian, since its diagonal is real. On and below the diagonal, and for each finite part, G encloses the stored number itself. For a part that is not finite, a ball with radius 0 claims x ≥ 0 (for +∞), x ≤ 0 (for −∞) or nothing; X has 0 there. On the diagonal the imaginary part is 0 or not a number, and X has 0. Above the diagonal let y be the entry of X. If both parts below are finite, conclusion 1 gives exactly y. Otherwise a stored part above is not a number, and claims nothing; or it is the mirrored one. If that is finite, y has it; if it is infinite, y has 0.
- *3.* :312-319 replaces (n, l, src) by (−n, −l, −src) if (src, l) < (0, 0) in the order of pairs. :329 makes the label from the numbers after this step, and both ways write the digest under it (:332, :339). :334 and :342 return the conjugate exactly in the mirrored case.
- *4.* :341 stores the matrix together with the digest that :339 has just written for it, since `info` is given. :332 hands on this digest.
- *5.* Two calls with one label have the same n, l, src after :312-319. The modes from which they start are equal, or one is the mirror image of the other. The key is gone through here (:19-28).
  - The coefficients come from `closing_terms`(l, src), which does not read the mode (`cells/leaf_data.py:221-244`). The band weights depend on n, l and the harmonics (:22). Both functions belong to the one data object of the leaf, and equal arguments give equal numbers.
  - The six weights are taken from `closing_base`, or from the mode. By the assumption on the mirror image they are equal, and one mode has `closing_base` if and only if the other has it.
  - The reference frequency is always there (`cells/leaf_data.py:380`). For the mirror image it has the opposite sign, and :316-317 changes it back.
  - No part of the key is "not a number", so equal numbers are found as equal: the weights are fractions and doubles that `tail_budgets` never leaves as "not a number" (page `cells/budgets.md`), the band weights are "none" or > 0, and the coefficients are made by sums, roots and quotients of finite numbers with divisors > 0 (`cells/closing.md`; `cells/leaf_data.py:226-240`).

  So the two keys are equal. After the first call the store has an entry under this key (:330 or :341), and it stays. So the second call takes the same matrix at :333.

  *Where this is needed.* One leaf does use a label twice: in block l ≥ 1 if 2l is a shift (the rows (n, l) with source −l and (−n, −l) with source l), and in block 0 for each shift d > 0 (the rows (n, 0) with source d and (−n, 0) with source −d; the rows (n, d) and (−n, −d) with source 0). Only the later digest is kept. By conclusion 5 both uses have one matrix, so this does no harm.
- *6.* `_closing_matrix`, Concludes. ∎

**Used by.** `cells/cell_form.py:1128` (leaf of the row), `:1169` and `:1203` (leaf of the source).

**Open.** Nothing.

## `Closings._closing_matrix` (lines 344-401)

Short contract: `closing_inverse`, and through it `closing_factor` and `closing_factor_lazy`, need the symmetry of the stored numbers.

**Assumes.** Nothing about the inputs or about the accuracy of the library. For the last three lines:
- `tril`, `diag` and the adjoint copy numbers, change signs of imaginary parts, and write 0 at all other places, also next to parts that are not finite. *Specification: PyTorch, `Audit/Common/Assumptions.md`, section 5.*
- The sum x + y of two complex arrays is formed part by part, or as x + (1+0i)·y with the usual formula for the product. For finite entries, one of them 0, both give the exact sum. *Specification: PyTorch, `Audit/Common/Assumptions.md`, section 8, N12; source of version 2.9.1, which has the second way.* Conclusion 1 holds for both ways. Entries that are not finite matter only for its second and third case, and through them for conclusion 2 of `closing_inverse` for matrices that are not finite. No bound rests on them.
- If a real array is added to a complex one, d becomes d + 0i. *Specification: `Audit/Common/Assumptions.md`, section 8, N12 (b); source of PyTorch 2.9.1.* All closing matrices need this on the diagonal.

**Concludes.** Outputs: the matrix M; proposals kept for later calls in `data`, in the geometry (`closing_basis`) and in the store of field products. M is a square array of complex doubles without gaps in memory. Its order is the number of test functions of the mode i.
1. *Mirror property.* Take a place (i,j) below the diagonal.
   - If both parts at (i,j) are finite, the entries (i,j) and (j,i) have equal real parts and opposite imaginary parts, exactly.
   - If a part at (i,j) is not finite, each part at (j,i) is either the mirrored one (equal real part, opposite imaginary part) or "not a number".
   - On the diagonal the imaginary part is 0. If the real part is not finite, it can also be "not a number".

   So M is exactly Hermitian if it is finite. If sums are formed part by part, the second case is always "the mirrored one": then the entries (i,j) and (j,i) have equal real parts and opposite imaginary parts everywhere, also where a part is infinite or not a number. **With the source of PyTorch 2.9.1 this stronger form is false.** Example: let the entry below the diagonal be 1 + i∞. The mirrored number is y = 1 − i∞. The real part of (1+0i)·y is 1·1 − 0·(−∞), which is not a number. So M has the real part 1 at (i,j) and "not a number" at (j,i).
2. Nothing is claimed about the values. They are a **proposal**; entries may be infinite or not a number. The tests are :51 (`closing_factor`) and :493 (`close_sources`), which accept only a finite, positive definite matrix. The comparison of digests carries this to the leaf of the row, with what `closing_inverse` takes for granted.

All branches (coefficients 0 or not, tables stored or not) end in the lines :399-401, so all are covered. If the Cholesky factorisation at :361 fails, the library raises an error of its own, which is not caught, and the job ends; :411 stops with a failed test. In both cases no matrix is returned and none is stored.

**Computes.** In floating point, roughly the Gram matrix Γ of the test functions with the factor a + b·e²/(e²+k₀⁴) in the eigenbasis of a smoothness form with eigenvalues e, plus c_band times a Gram matrix of the rows on the band modes, plus c_y, c_f times Gram matrices from an approximate elimination of y. Then only the strictly lower part T and the real diagonal d are kept, and M = T + T\* + diag(d).

**Why.** *The order.* Γ at :355 has one row and one column for each test function. Their number depends on q, on whether k = 0, and on whether the cell is at the axis (`CellGeometry._tests`, conclusion 3, page `cells/cell_geometry.md`). So it is the same for n and −n, and for the geometry of the form. :369 forms A·B with n rows in A and n columns in B, and what is added at :391, :397 has this shape. M is complex, because all its factors were turned into complex doubles (:348, :355, :363-367).

*The three summands.* Let d be the real parts of the diagonal (:399), and T the strictly lower part of M (:400). :401 forms (T + T\*) + diag(d). At each place at most one summand is not 0, since `tril`, the adjoint and `diag` write 0 at all other places. Write y = c + ie for a summand. The product (1+0i)·y has the parts 1·c − 0·e and 1·e + 0·c.
- *Below the diagonal,* place (i,j): the stored number x = T_ij, then twice "+0". Part by part x + 0 = x, also for infinite parts and "not a number". In the other way the added number is (1+0i)·0 = 0, so the result is the same x. (Here and below the sign of a zero is not looked at.)
- *Above the diagonal,* place (j,i): 0 + y with y = conj(x), then + 0. Part by part this is y. In the other way it is (1+0i)·y. If c and e are finite, 0·e = 0·c = 0 and the result is y. If e is not finite, 0·e is not a number, so the real part is not a number, and the imaginary part is 1·e + 0·c, which is e or not a number. If c is not finite, the same with the parts exchanged. So each part is that of y or not a number.
- *On the diagonal:* 0 + 0 + (d + 0i). Part by part this is d + 0i. In the other way the real part is d − 0·0 = d and the imaginary part is 0 + 0·d, which is 0 for finite d and not a number otherwise.

The last two steps of :401 copy. This is conclusion 1, for every matrix M that the lines before have made; so nothing is needed about them. If a library call or the test :411 stops, line 401 is not reached, and :341 is not reached either. ∎

**Used by.** :337.

**Open.** Nothing.

## `Closings.close_sources` (lines 433-530)

One entry e of the list is (srcs, B, terms, eps_e). srcs are own modes; B is a ball matrix with the columns of (y_j, ξ_j, x_j) for j in srcs, one after the other; terms is a list of (positions, matrix P, factor −1) for port columns, with the unknowns η. The entry stands for the vector z_e = B·(y, ξ, x)_srcs − Σ P·η.

**Assumes.**
- Ball arithmetic. *As above.* In the other mode eps = 0 and the test of eps says nothing; not claimed.
- The list is not empty, and each entry has at least one source and one row. *Caller: `cells/cell_form.py:1235-1240`; entries are made at :1214 from groups that are not empty (:174, :1194).*
- Fy[j], Hyy[j] enclose Fy°[j], Hyy°[j], and F encloses F° in the lower triangle. *Caller: `cells/cell_form.py`, `assemble`, conclusion 1. More is not true: the function can be called several times for one form (`cells/cell_form.py:1235-1240`), and after the first call the upper triangle is old.*
- B and P enclose their exact matrices. *Caller: `cells/cell_form.py:1205-1214`, contracts of `mm` and `ports_times`.*
- Each source is an own mode. *Caller: `cells/cell_form.py:1193`.* Each source stands once in its entry. *Test `cells/band_closing.py:472`.*
- eps_e ≥ 0, +∞ or not a number, and it has the meaning of `closing_factor_lazy`. *Caller: `cells/cell_form.py:1204`.*
- The largest of several numbers is "not a number" if one of them is. *Specification: PyTorch `max`, `Audit/Common/Assumptions.md`, section 8, L6; source of PyTorch 2.9.1.*
- The own (ξ, x) variables stand before the extra columns, and the ports are the last of these. *`cells/cell_form.py:1366-1380`.* Port positions are inside their range and none is repeated within one term. *`cells/columns.py:316-325` with `cells/cell_form.py:1414-1420`.*
- The index lists lie inside the target and repeat nothing. *At :503 the list is made at :498-499: the places 0, 1, … of all own (ξ, x), then the port columns that occur, sorted and each once (:448-449), moved behind the hold columns. All are below n_x, which is at most the order of F (`cells/cell_form.py:1368-1372`). The strips are parts of this list. At `cells/band_closing.py:519` the columns are the same list. At :478 the places are found in the sorted list, so different positions give different places. `guard_indices` (`arith/balls.py:1168-1169`) tests this too: at :478 and :519 before anything is written, since these lists are made on the host. At :503 the lists are pieces, and there it only sets the fault word, which is read after the write. So for :503 the reason above is the real supplier.*
- In each product the inner lengths agree. *Shown under Why, "Equal inner lengths".*
- No fault is reported. *Read later.*

**Concludes.** Outputs: F, Fy[j], Hyy[j] and `y_touch`[j] of the own modes; the list `entries`, which is emptied; bits of the fault word. Nothing is returned. Let C be the exact matrix with z = C·v + Σ_j Y_j·y_j for all rows of all entries together, where v = all own (ξ, x) and the port columns that occur. If the function returns and no fault is reported:
1. 0 ≤ eps_e ≤ eps < 10⁻⁶ for each entry, with eps the largest of them. f = 1/(1−eps) is an exact fraction.
2. **Only in the lower triangle** F encloses F° − f·C\*C. Some places above the diagonal, inside strips of 4096 or 2048 columns, are changed in the same way; there this holds only if the old ball was right. The other places above the diagonal keep their old balls. So F is no longer a Hermitian ball matrix, and every later reader must take the lower triangle. By reading they do: `cells/elimination.py:46, 77, 197-198, 210, 223, 388-394, 420-422`, with `arith/front.py:474`.
3. Fy[j] encloses Fy°[j] − f·Y_j\*C. In columns of a mode that shares no entry with j the subtracted number is an enclosure of 0. The elimination does not read these columns (`cells/elimination.py:133-134, 355-356`).
4. Hyy[j] encloses Hyy°[j] − f·Y_j\*W_jY_j, with W_j = diag(w_rj), 1 ≤ w_rj ≤ 2⁴⁰ doubles for the rows r that have j as a source, and Σ_j 1/w_rj < 1 for each row r, the sum over the sources j of r. In the other rows Y_j is exactly 0.
5. Hence for all vectors the form falls by at least Σ_e |z_e|²/(1−eps_e): the value (page `cells/cell_form.md`, introduction) of the exact matrices of 2 to 4 is at most the value of F°, Fy°, Hyy° less this sum. Here F stands for the Hermitian matrix with its lower triangle. F° and Hyy° stay Hermitian.
6. `y_touch`[j] contains ('x', j′) for each j′ that shares an entry with j. Port columns need no mark: the elimination always adds the last columns (`cells/elimination.py:131-134`).
7. *Memory.* In the calls of `accumulate` at :477, :503 and :519 the target has its three arrays, these do not overlap, and the matrix that is added shares no memory with them. `accumulate_kernel` needs this (`Audit/arith/kernels/balls.md`, items 5 and 7); no line tests it.

If the test :493-496 or :472 fails, nothing of F, Fy, Hyy was changed yet (`y_touch` may have got entries); the leaf is given up.

**Computes.** The subtraction of f·|Cv + Σ_jY_jy_j|², with the products between different y_j replaced by a bound, so that each Hyy[j] stays a separate block. The weights: ν_j = the norm of the high words of B in the columns of y_j, in floating point; w_rj = 1/(ν_j/Σν·(1−2⁻²⁰)+2⁻⁴⁰), a proposal, where the sum Σν is raised to at least 10⁻³⁰⁰ (:484). Test: eps as above, fewer than 1024 own modes, all w finite, and the rounded sum of RN(1/w_rj) over j at most 1−2⁻³⁰ in each row. The ball products are made in strips of columns, and for Fy in groups of 12 or 6 modes; this only cuts the products.

**Why.** "Encloses" is the full definition; copies keep it, also for entries that are not finite. For the names see Concludes and Computes.

*C and Y (:451-478).* Both start as exact zeros. The entries get disjoint ranges of rows, in the order of the list (:461-462). Inside one entry the columns of B are cut by `cu` into the blocks of j in srcs, each into its first n_y columns and the other n_ξ+n_x (:463-469). The first ones are copied to the places of y_j in Y (:470, :475). The others are copied to the places `ix_x[j]` in C (:471, :474), which are the places of ξ_j, then of x_j (`_offsets`, page `cells/cell_form.md`), all below `n_skel`. High words, low words and radii are copied alike. Each j comes once (:472), so no place is written twice. Then −P is added at the port columns, behind the place `n_skel` (:476-478); `slice` gives a part of C itself, not a copy, so C is changed. So C and Y enclose exact matrices C° and Y° with C°v + Σ_jY°_jy_j = z_e in the rows of e. In a row whose entry has not j as a source, Y°_j is 0 and so are the columns of (ξ_j, x_j) in C°.

*The test (:487, :493-496).* A pass means eps ≥ 0 and eps < 10⁻⁶. The double in the program is slightly below 10⁻⁶. eps is the largest eps_e, and none is "not a number", since this would be handed on (L6). f = 1/(1−eps) is formed with fractions, and f ≥ 1/(1−eps_e) > 0. This is conclusion 1.

*The weights (:480-484).* Let S be the rounded sum of all ν_i, but at least 10⁻³⁰⁰, and s = RN(RN(RN(ν_j/S)(1−2⁻²⁰)) + 2⁻⁴⁰), w = RN(1/s). The ν_i are ≥ 0, +∞ or not a number, and 0 for a mode that is not in srcs.
- If some ν_i is not a number, i is in srcs, and w_ri is not a number. If ν_j = +∞, then S = +∞ and the quotient is not a number. In both cases :495 stops, whatever `clamp` does with such a value.
- So after a pass all ν_i are finite. A rounded sum of numbers ≥ 0 is at least each of them, so 0 ≤ ν_j/S ≤ 1 (also for S = +∞, where it is 0). Hence 2⁻⁴⁰ ≤ s ≤ 1−2⁻²⁰+2⁻⁴⁰, which is a double below 1. So 1 ≤ w ≤ 2⁴⁰. (Two roundings in the quotient instead of one would add less than 2⁻⁴⁰ and change nothing in 1 ≤ w.)
- So t = RN(1/w) is in the normal range and ≥ (1−u)/w. The places where W = 0 count as 0 in :494. The rounded sum of at most 1023 numbers ≥ 0 has at most 1022 additions, so it is at least (1−u)¹⁰²² times the exact sum. The test says that it is at most 1−2⁻³⁰. Therefore Σ_j 1/w_rj ≤ (1−2⁻³⁰)/(1−u)¹⁰²³ < 1, because (1−u)¹⁰²³ ≥ 1−1023u > 1−2⁻⁴³.

*Before the test nothing of F, Fy, Hyy is written:* they are written only at :503, :519 and :529.

*F (:498-505).* The list `columns` is 0, …, n_skel−1, then the port places, in rising order, since n_skel ≤ n_x − (number of ports). Let its places be numbered 0, …, N−1. The strip that starts at a treats the pairs (p, q) with p ≥ a and a ≤ q < a + strip. `hm` encloses Σ_r conj(C°_rp)C°_rq, and `accumulate` adds it times −f, an exact fraction. Each pair with p ≥ q lies in exactly one strip, the one of q, so it is treated once. The list rises, so p ≥ q means "on or below the diagonal of F". Pairs with p < q are treated only inside one strip. All other places of F keep their balls. This is conclusion 2.

*Fy (:510-520).* For a group of own modes `YC` encloses the matrix Y°\*C°, with the rows of the y of the group. The rows of j are cut out and added to Fy[j] with the factor −f. This is conclusion 3. In a column of (ξ_i, x_i) the exact entry is Σ_r conj(Y°_j)C°. If no entry of the list has both j and i, one factor is 0 in each row, so the sum is 0.

*Hyy (:522-530).* `row_starts` gives the same ranges of rows as the first loop. `rows` are those of the entries with j. w is multiplied into the rows of Y_j as exact doubles, and `hm` encloses the sum of conj(Y°_j)w_rjY°_j over these rows. In the other rows Y°_j = 0. The factor −f is exact. This is conclusion 4. Hyy[j] was set before, in the potentials (`assemble`, page `cells/cell_form.md`).

*Equal inner lengths.* :504-505: both factors are parts of C with all n_r rows (:451). :516: a part of Y with all its n_r rows (:452), and C. :529-530: the rows `rows` of Y_j, and the same rows after the multiplication by weights. In each product A\*B the numbers of rows of A and B are the inner lengths.

*Conclusion 5.* Put a_j = Y°_jy_j. The value of the form (page `cells/cell_form.md`, introduction) changes by −f·D with D = |C°v|² + 2Re Σ_ja_j\*C°v + Σ_jΣ_r w_rj|(a_j)_r|². In each row r Cauchy–Schwarz gives |Σ_j(a_j)_r|² ≤ (Σ_j1/w_rj)·Σ_jw_rj|(a_j)_r|² ≤ Σ_jw_rj|(a_j)_r|², with j over the sources of r. So D ≥ |C°v + Σ_ja_j|² = Σ_e|z_e|². With f ≥ 1/(1−eps_e) the value falls by at least Σ_e|z_e|²/(1−eps_e).

*Conclusion 6* is :485-486.

*Conclusion 7, by reading.* At :477 the target is a block of rows of C, that is one part of each of three new arrays of zeros (:451). The matrices P were made before C (`cells/cell_form.py:1205-1214`), so they lie elsewhere. At :503 the target is F, three new arrays of zeros (`cells/cell_form.py:1328, 1484`), and at :519 it is Fy[j], three separate arrays or pieces of memory made by `zero_strips` (page `cells/elimination.md`). What is added there is a new product of `hm`, or some rows of one (:504-505, :516, :520). ∎

**In Lean.** `Closings.close_sources.contract` (`cells/BandTerms.lean`; helpers in `cells/BandTermsGroups.lean`). The definition takes the groups of modes as an argument. For each group it forms one product `hm` of the columns of Y of the modes of the group, side by side, with C. Then it adds to each Fy[j] of the group the rows of j, cut out of this product (:511-520). So the balls of Fy and the fault bits of the theorem come from the products of the groups. Assumptions:
- The width of a strip is > 0. *:441.*
- The groups, one after the other, are the list of the own modes. *:506, :511-516.* The groups of the program are pieces of ⌊strip/340⌋ modes, that is 12 or 6, the last one maybe shorter. That they satisfy this assumption, and the widths 4096 and 2048 the one before, is `Closings.close_sources.program_groups`.
- The blocks of B and the port matrices enclose exact matrices, and no port position occurs twice in one term. *`mm` and `ports_times` at `cells/cell_form.py:1205-1213`; `cells/columns.py:316-325`.*
- Each eps_e is ≥ 0, +∞ or not a number. *`closing_factor_lazy`, conclusion 1.*
- The places in F of the columns of C rise. *:498-499 with `cells/cell_form.py:1366-1369`.*
- The places of the (ξ, x) of different own modes differ. *`cells/cell_form.py:1366-1374`.*
- F encloses F° in the lower triangle, and Fy and Hyy enclose Fy° and Hyy°. *`assemble`, as above.*
- The calls `hm`, `accumulate` and `scale` are any results with the properties that their pages conclude, and no call reports a fault.

It concludes conclusions 1 to 4, that C and Y hold the blocks of B at their places, and conclusion 5 in two forms: the inequality between the sums over the rows, and the fall of the value (`Cells.Form.value`, `Common/Cells.lean`). The second says that for all v (all columns of F) and y the value of the exact matrices of conclusions 2 to 4 is at most the value of F°, Fy°, Hyy° less Σ_r |z_r|²/(1−eps of the entry of r), over all rows r of all entries. It also says that F° and Hyy[j]° stay Hermitian if they were. Here F° is any matrix that F encloses in the lower triangle.

Not in Lean: the cutting of B into the y and (ξ, x) blocks of each source (:463-469; B comes already cut); the norms ν of :481 (any numbers that are ≥ 0, +∞ or not a number); conclusions 6 and 7; the emptying of the list; the other arithmetic. The slice of Y at :516 is written as the blocks Y_j of the group side by side. The calls for Hyy (:522-530) stand after all the products for Fy, not between them; none of them takes a result of the others, so the possible results are the same. No run without fault is shown.

**Used by.** `cells/cell_form.py:1240`, in `_drive`, only in forms without part A.

**Open.** Nothing.

## `Closings.ports_times` (lines 532-546)

**Assumes.**
- Ball arithmetic. *As above.*
- A encloses its matrix A°. Its columns are those of (y_j, ξ_j, x_j) for j in srcs, in this order. *Callers: `cells/cell_form.py:1201` (A made at :1195-1197) and `:1209` (A = L times that, :1205).*
- For each j in srcs the matrix OmV[j] exists; only its width is used. *Callers: at `cells/cell_form.py:1190-1191` j has port data, at :1193 j is an own mode; :379-382 leaves it out only for modes with neither.*
- srcs is not empty and n_cols ≥ 1. *Callers: groups at `cells/cell_form.py:1194` are not empty, and at :1190, :1207 some j has port data; the port columns of a block are the columns that occur in it (`cells/columns.py:314-323`).*
- All j in srcs lie in one block l, so their port data have the same n_cols columns. *Callers: `split_by_group` at `cells/cell_form.py:1194` with the test :1518-1520; the columns depend on the block only (`cells/columns.py:323-325`).*
- The port data W_j have at most as many rows as OmV[j] has columns, and stand at the bottom; the top is filled with zeros. *Test `cells/cell_form.py:98`, filled at :99-100.* The data are exact doubles or 32-bit numbers, stored with radius 0.
- No fault is reported. *Read later.*

**Concludes.** One output, a ball matrix that encloses A°·W, where W is the stack of the W_j in the order of srcs, with 0 for a mode without port data. Nothing else is changed. For an empty srcs it would return no matrix; this does not happen.

**Computes.** A°·W = Σ A°_part·W_part over batches of max(1, ⌊about 74074/n_cols⌋) modes: one ball product for each batch, then ball sums. No rounding outside the balls.

**Why.** *The batches.* n_cols ≥ 1, so `step` is a whole number ≥ 1. How it is rounded only changes the cutting. The ranges at :538 cut the list srcs into consecutive parts without gap or overlap.

*Equal inner lengths at :541.* For j the width of OmV[j] is N_j = n_y+n_ξ+n_x (`_prepare_modes`, page `cells/cell_form.md`). The left factor has k = Σ N_j columns, j over the part: the columns `offset` to `offset`+k of A, where `offset` is the sum of the N_j of all earlier parts. So they are the columns of the T_j of this part. The right factor puts below each other, in the same order, the port data of j, filled up to N_j rows (`cells/cell_form.py:96-100, 1382-1383`), or a block of zeros with N_j rows (:542). So it has k rows, and row number m belongs to the same unknown as column number m of the left factor. All blocks have n_cols columns, so they can be joined.

*The sum.* By `slice`, `cat`, `zeros` and `mm` the ball x encloses A°_part·W_part. A°W = Σ A°_part·W_part, because each unknown lies in exactly one part. The first product is taken as it is, and each later one is added by `evaluate`, which encloses the exact sum. As srcs is not empty, there is a first product. ∎

**In Lean.** `Closings.ports_times.contract` (`cells/BandTerms.lean`). Assumptions:
- A encloses A°. It is given as one block of columns for each mode of srcs, with the width of OmV[j]. *Callers, `cells/cell_form.py:1201` and `:1209`, as above.*
- The port data, filled up to that many rows, enclose W_j; a mode without port data counts as 0. *`cells/cell_form.py:96-100`.*
- The step is > 0. *:537.*
- `mm` is any result with the properties that its page concludes, and no product reports a fault.

It concludes that the result encloses the sum of the A°_j·W_j, that there is a result if srcs is not empty, and none if it is empty.

The slicing of A by `offset` (:540-545) is in `Closings.ports_times.contract_sliced` (`cells/BandPortsSlice.lean`): A is one matrix that encloses A°, each batch takes the columns from the running offset on, and the result encloses A°·W, W the stack of the filled port data, under the other assumptions above. Not in Lean: the filling of the port data (`cells/cell_form.py:96-100`). A run without fault is shown only for arbitrary results of `mm` (`Closings.ports_times.exists_result`, `Closings.ports_times_sliced.exists_result`).

**Used by.** `cells/cell_form.py:1201` (row leaf: extra columns of the coupling) and `:1209` (source leaf).

**Open.** Nothing.

## Other functions

| function | class | what it does, or which test decides |
|---|---|---|
| `Closings._closing_store` (294-299) | glue | hands out the dictionary with tables for closing matrices: the one in the store of products, or a new one |
| `Closings._band_caps` (403-431) | proposal | tables for `_closing_matrix` from an approximate elimination of y; enters only the values of M; decided by the tests :51 and :493. If H is not positive definite, :411 stops |
| `_band_caps.solve` (426-427) | part of `_band_caps` | triangular solve in floating point |
| `band_terms.curl_t` (94-97) | part of `band_terms` | product with Cᵀ |
| `band_terms.j_star` (99-108) | part of `band_terms` | c ↦ J\*(c), nine blocks |
| `band_terms.pieces` (110-149) | part of `band_terms` | the matrices Z, P_QR, (1−P_Q)R and the number Λ of each summand; also handed to `_band_port_terms`, which does not call it in certified runs |
| `band_terms.pieces.shift_of` (115-116) | part of `pieces` | key (n_i, s₀, s₁−l_i) |
| `band_terms.pieces.split` (118-120) | part of `pieces` | rows of degree ≤ Q, and the others |
| `band_terms.own` (156-157) | part of `band_terms` | keeps the entries that belong to own modes |
| `_band_port_terms.shift_of` (206-207) | part of `_band_port_terms` | never called in certified runs |
| `close_sources.parts` (454-455) | part of `close_sources` | the three arrays of a ball matrix, not copied |
| `CLOSING_WEIGHTS` (276), `CROSS_PAIRS` (278) | constants | names of six weights; index pairs of the cross product |
