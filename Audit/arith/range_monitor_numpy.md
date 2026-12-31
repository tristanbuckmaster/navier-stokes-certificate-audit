# arith/range_monitor_numpy.py

This file watches the arithmetic of other files for numbers that are too small. Put T = 2⁻¹⁰⁰⁰, u = 2⁻⁵³. A result below 2⁻¹⁰²² may have lost digits, and T leaves a distance of 22 binary places to that.
The operators `*`, `/`, `**`, `@` in the text of a watched module are replaced by functions that form the same result and then look at it. If a product, quotient or power is below T in modulus although no factor is 0 (for a quotient: numerator not 0, denominator finite), an **event** is counted. NumPy's own reports of overflow, division by 0, invalid operation and underflow are counted as events too.
**What callers may use stands under `report`: what "0 events" says.** The count is tested in `weights/stage.py:40`, `exterior/stage.py:37`, `checks/clauses.py:563`, `final.py:241-243`.
**The nine files** that run watched and hold arithmetic behind these tests: `weights/stage.py`, `tail.py`, `functions.py`, `class_certificates.py`; `bounds/bernstein.py`; `cells/mode_weights.py`; `exterior/stage.py`, `labels.py`; `plane/admissible_charge.py`. They contain 403 `*`, 110 `/`, 84 `**` and one `@` (counted by script).
**State.** Every contract has its proof. The facts about NumPy stand in `Assumptions.md`, section 8, L7 and L19 (the error of its powers with AVX512 is a fact of the certified run, by two trials: `Sources.md`, L7): the ways of `@` and `einsum` by the sources of NumPy 2.5.5 and of the OpenBLAS that the certified run loads, the errors of the other powers and of `hypot` by the source of NumPy and by documents of the libraries that it calls. `_in_place` has a mistake that no run reaches (a remark in its section).

## `_children_usage` (lines 47-49)

Exact. It returns six counters that Linux keeps for child processes that have ended and were waited for: two times, two kinds of page faults, two kinds of process switches. *Assumes* that the counters never go down, and that a process that ran has caused at least one page fault. The manual of Linux explains the counters; we know no document that promises the second. Nothing on the pages relies on it, because the nine files start no process (see `_Loader.exec_module`). *Concludes*, under these two assumptions: if a child process ended and was waited for between two calls, the two results differ. Used in `install` (289) and `report` (306).

## `_live_children` (lines 52-62)

Exact. It returns the number of child processes that are alive, read from the files `children` of all threads of this process under `/proc`. *Assumes* (specification, Linux): the system offers these files. If it does not, lines 60-61 pass over the error, the result is 0, and a living child is not noticed. The conclusions under `report` do not need this for the nine files, because these start no process (read by script, see `_Loader.exec_module`). Used in `install` (289) and `report` (306).

## `_event` (lines 74-76)

Exact. Output: the table of events, where the entry of (kind, file, line) grows by the whole number `count`. *Assumes* count ≥ 1. *Caller:* 1 at lines 97, 135, 138, 147, 185, 288, 305, 307; at line 93 the count n, tested to be not 0 at line 92; at lines 172 and 180 the size of a set that was tested to be not empty (171, 179). *Concludes:* each call raises the total number of events by at least 1. Nothing lowers it: the table is changed only in line 76. The place that is written down is a help for the reader; it can be "?" with line 0, and no test uses it.

## `_examine` (lines 79-98)

**Assumes.**
- `result` is what the operation `op` gave for `a` and `b`. *Caller: lines 102, 106, 110, 116, and 159, where a stands as a column and b as a row.*
- `a` and `b` still have the values that they had before the operation. *Caller: at 102, 106, 110, 159 the operation changes neither. At 116 `a` is a copy; for `b` see `_in_place`.*
- For `**`: 0 to a power is 0, 1, infinite or not a number. *Specification: IEEE 754, `pow`, and Python and NumPy on the processor.*

**Concludes.** Outputs: `result` itself, unchanged; a counter of numbers looked at, which no test uses; the count of events.
If no event is counted in this call, then for each entry x′ of the result, with a, b the entries that belong to it, one of these holds:
- `*`: |x′| ≥ T, or x′ = 0 and one of a, b is 0;
- `/`: |x′| ≥ T, or x′ = 0 and a = 0, or x′ = 0 and b is infinite;
- `**`: |x′| ≥ T, or x′ = 0 and a = 0;
- x′ is not a number.

Infinity counts as |x′| ≥ T. Three limits:
- *Complex results:* |x′| is the modulus. Nothing is said about the real or the imaginary part alone.
- *32-bit arrays:* the test compares with T converted to 32 bits, which is 0, so it never counts. In the nine files the only 32-bit arrays by the text of the program are the bounds of single harmonics (`bounds/second_model_suprema.py:766`), and `weights/tail.py:137` converts them to 64 bits before any product. The format of the stored tables of the weights is not tested (`data/read.py:881-897`, see that page); the only operation of the nine files that could keep it in 32 bits is a product with 2 in `cells/mode_weights.py:41`.
- *Not looked at:* whole numbers, fractions, Arb numbers, lists, and objects of class `MidRad`. The products inside `MidRad` are watched one by one, because its methods stand in a watched file.

**Computes.** The number of entries with |x′| < T, a ≠ 0, and for `*` also b ≠ 0, for `/` also b finite. These comparisons have no rounding for real numbers.

**Why.** If |x′| < T and nothing is counted, one of the other conditions fails. `*`: a = 0 or b = 0, and then x′ is 0 or not a number. `/`: a = 0, and then x′ is 0 or not a number; or b is infinite (x′ = 0) or not a number (x′ too). `**`: a = 0, and 0 to a power is 0, 1, infinite or not a number. If |x′| < T is false, then |x′| ≥ T or x′ is not a number.

**Used by.** `mul` 102, `div` 106, `power` 110, `_in_place` 116, `_Numpy.__getattr__` 159 (outer products).

**Open.** Nothing.

## `mul` (lines 101-102)

**Assumes.**
- a and b are numbers or arrays of numbers. "Factor" below means the double (or long double) that enters the product, after a whole number has been converted. *Caller: every `*` in the nine files; the call is put there by `_Rewrite.visit_BinOp`, lines 201-204.*
- One real product has one rounding to nearest. *Specification: IEEE 754, NumPy and Python on the processor.*

**Concludes.** Outputs: a·b as Python or NumPy forms it; the count of events. If no event is counted in this call, then for each real, finite entry x′ with factors a, b and x = ab:
- x = 0 and x′ = 0, or |x| ≥ T(1−u);
- |x′ − x| ≤ u|x|. For a long double u may be replaced by 2⁻⁶⁴ (format tested at `arith/float_checks.py:114`).

*Infinite results.* If a NumPy number or array takes part, an overflow is an event through `install`. The product of two plain Python floats can become infinite without an event. A caller that needs a finite number shows it by its own test.
*Complex results.* Only the modulus is looked at. The only complex product by an operator stands in `bounds/bernstein.py:235`; its second factor is 0, because all coefficients are real (`weights/functions.py:127, 151`, `weights/tail.py:121`).

**Computes.** x = ab, held as x′ = RN(ab); then `_examine`.

**Why.** Let x′ be finite. If x = 0, a factor is 0 and x′ = 0. If x ≠ 0, no factor is 0, so |x′| ≥ T by `_examine`. The number T(1−u) is the double just below T. If |x| < T(1−u), rounding would give |x′| ≤ T(1−u), a contradiction. So |x| ≥ T(1−u) > 2⁻¹⁰²², and there one rounding with a finite result has relative error at most u.

**Used by.** All 403 `*` in the nine files (some multiply whole numbers, fractions or balls, which are not looked at), for example `weights/tail.py:49`, `exterior/labels.py:44`, `bounds/bernstein.py:73`.

**Open.** Nothing.

## `div` (lines 105-106)

**Assumes.**
- a and b are numbers or arrays of numbers, after the conversion of whole numbers to doubles. *Caller: every `/` in the nine files; the call is put there by lines 201-204.*
- One real quotient has one rounding to nearest, also for two whole numbers. *Specification: IEEE 754; Python's documentation.*

**Concludes.** Outputs: a/b as Python or NumPy forms it; the count of events. If no event is counted in this call, then for each real, finite entry x′:
- a = 0 and x′ = 0, or b is infinite and x′ = 0, or |a/b| ≥ T(1−u);
- if b is finite, |x′ − a/b| ≤ u|a/b|.

*Divisor 0:* Python raises an exception and the program stops; NumPy's report is an event through `install`. *Infinite results:* as for `mul`. *Complex:* the only complex quotient by an operator stands in `bounds/bernstein.py:235`, and its numerator is 0.

**Computes.** x = a/b, held as RN(a/b); then `_examine`.

**Why.** As for `mul`, with "a = 0" in place of "a factor is 0".

**Used by.** All 110 `/` in the nine files, for example `weights/tail.py:127`, `exterior/labels.py:119`, `bounds/bernstein.py:161`. At `weights/stage.py:27` fractions are divided; that is exact and is not looked at.

**Open.** Nothing.

## `power` (lines 109-110)

**Assumes.**
- Every `**` in the nine files is this call. *Caller: lines 201-204.*
- 0 to a power is 0, 1, infinite or not a number. *Specification: IEEE 754, `pow`, and Python and NumPy on the processor, as under `_examine`.*
- NumPy forms `x ** 2` of an array as RN(x·x). Every other power has a relative error of at most 8u if the exact value is at least 2⁻¹⁰²², and is held below T if the exact value is below 2⁻¹⁰²². (The pages of the callers need 8u or a weaker bound.) *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (≤ 3u); on processors with AVX512, as in the certified run, two trials (≤ 1.19u), otherwise the manual of the GNU C library.* (L7 says it also below 2⁻¹⁰²²: the held value is at most 2⁻¹⁰²¹, far below T.)

**Concludes.** Outputs: a to the power b as Python or NumPy forms it; the count of events. If no event is counted in this call, then for each real, finite entry x′: x′ = 0 and a = 0, or |x′| ≥ T. With the second assumption: the exact value x is 0, or |x| > T/2, and then |x′ − x| ≤ u|x| for the square of an array and |x′ − x| ≤ 8u|x| otherwise. Infinite results: as for `mul`; a power of plain Python floats that overflows raises an exception.
The exponents in the nine files are 2 (71 places), 3 (`weights/tail.py:57`), 1/2 (four constants: `weights/tail.py:21`, `exterior/labels.py:18, 90, 254`), powers of 2 and of 10 with fixed exponents, and `bounds/bernstein.py:88`, a power of a `MidRad`, which is formed by products.

**Computes.** x = aᵇ with the power function of Python or NumPy; then `_examine`.

**Why.** The first sentence is `_examine`. The second: if |x| < 2⁻¹⁰²², then x′ would be below T, so x′ = 0 = a. Otherwise the error bound holds, and |x| ≥ T/(1+8u) > T/2.

**Used by.** All 84 `**` in the nine files, for example `weights/tail.py:49, 57, 128`, `exterior/labels.py:119`, `plane/admissible_charge.py:95`.

**Open.** Nothing.

## `_in_place` (lines 113-117)

**Assumes.** `b` shares no memory with `a`, and no two entries of `a` stand at the same place. *Caller: there is none.* The nine files contain no `*=`, `/=`, `**=`; their in-place operations are `+=` and `|=`, which stay as they are (read by script). Line 120 uses `_in_place` once for each of the three operators when the monitor is loaded; the functions `run` made there are never called in the stages that demand 0 events.

**Concludes.** Output of `_in_place`: a function `run`. Outputs of `run`: `a` is overwritten by the result if it is an array; the result is returned; the count of events. If `b` shares no memory with `a`, the conclusions of `mul`, `div`, `power` hold for the values before the call. If it shares memory, they can fail.

**Computes.** A copy of `a`, the operation in place, then `_examine` with the copy and with `b` as it is afterwards.

**Why.** With separate memory `b` is unchanged, and the result is the one of the plain operation. So the arguments under `mul`, `div`, `power` apply.

*A mistake in the program that no watched file reaches.* The test looks at `b` after the operation. Smallest example: x = (0, 2⁻⁵⁰⁵, 2⁻⁵⁰⁵), and the last two entries are multiplied in place by the first two. The result is (0, 0, 2⁻¹⁰¹⁰). The last entry is below T with factors that are not 0. But its factor `b` is now overwritten by 0, so nothing is counted; NumPy reports nothing either, because 2⁻¹⁰¹⁰ is exact (tried with a few lines of our own). Nobody relies on it, and the certified run cannot reach it, because the nine files have no such operation.

**Used by.** Line 120 only.

**Open.** Nothing.

## `_smallest_nonzero` (lines 123-126)

**Assumes.** No entry of x is "not a number"; such entries would be passed over. *Caller: line 136; for an operand with an entry that is not finite an event is counted at lines 134-135.*

**Concludes.** One output, a double m. If all entries are 0 or there is none, m = +∞. Otherwise m is the double nearest to the smallest modulus of the entries that are not 0; for entries in 64 bits it is this modulus itself. Complex entries: the modulus as NumPy forms it.

**Computes.** min |x_i| over all i with x_i ≠ 0. The only rounding is the conversion of a long double.

**Why.** Modulus of a real number, comparison and minimum have no rounding.

**Used by.** `_sum_of_products` 136.

**Open.** Nothing.

## `_sum_of_products` (lines 129-139)

**Assumes.**
- `result` is formed from the operands, each entry as a sum of products with one entry from each operand. *Caller: line 143 (`@`), line 184 (`einsum`).*
- Every operand that is not made of whole numbers is a NumPy array of floats; others are passed over at line 130. *Caller: `weights/tail.py:143`, `bounds/bernstein.py:226, 227`: two arrays each, in 64 bits.*
- For the error: NumPy forms these sums of products in some order, each product rounded alone or fused with one addition, and a complex product from the four real ones. *Specification: `Audit/Common/Assumptions.md`, section 5, matrix products, and section 8, L19: sources of NumPy 2.5.5 (`@`, `einsum`) and of the OpenBLAS that the certified run loads (`@`) ([places](../Common/Sources.md#l19)).* The bound of the error needs the first, the sentence on complex arrays with imaginary parts 0 also the second. What would change with three real products is said on the page `bounds/bernstein.md`, `bernstein_hull`, Assumes.

**Concludes.** Outputs: `result` unchanged; a counter that no test uses; the count of events. If no event is counted in this call, with k operands that are arrays of 64-bit floats:
- every entry of every operand is finite;
- take one entry from each operand, none of them 0. Then the product of all of them, and of any part of them, has modulus at least T(1−u)ᵏ;
- for k = 2: if an entry X′ of the result is finite, all numbers are real, and X is the exact sum of its N products, then |X′ − X| ≤ ((1+u)ᴺ − 1) · (sum of the moduli of the N products). If one or both operands are complex arrays whose imaginary parts are 0, the same holds for the real part, and the imaginary part of the result is 0. So it is at `bounds/bernstein.py:226, 227` when the coefficients go through: at each of the two lines one operand is real and one complex. (For k ≥ 3 the bound can fail, because one product then has k−1 roundings: with k = 3, N = 1 the error can be above 1.8u, tried with fractions. No watched line has more than two operands.)

*Not claimed:* that the result is finite, or that it is 0 or at least T. A sum can become small because its terms cancel. Whether NumPy reports an overflow inside `@` and `einsum` is not known, and nothing is assumed about it (`Assumptions.md`, section 8, L9). So "0 events" does not show that these results are finite; the pages of `bernstein_hull` and `graded_sum` take this from the later tests `weights/tail.py:224, 234`.

**Computes.** p = RN of the product of min(1, s_i), one factor after the other, where s_i is `_smallest_nonzero` of operand i. An event is counted if p < T, and one for each operand with an entry that is not finite.

**Why.** *First conclusion.* An operand with an entry that is not finite is an event (134-135).

*Second.* Put m_i = min(1, s_i); an operand of zeros has s_i = +∞ and m_i = 1. Let p_j be p after j factors: p₁ = m₁ without rounding, p_j = RN(p_{j−1}·m_j). As m_j ≤ 1, p never grows. No event gives p_k ≥ T, so all p_j ≥ T. If p_{j−1}·m_j were below 2⁻¹⁰²², p_j would be at most 2⁻¹⁰²² < T. So each step had a relative error of at most u, and p_{j−1}·m_j ≥ p_j/(1+u) ≥ p_j(1−u). Together m₁⋯m_k ≥ T(1−u)ᵏ. An entry x_i ≠ 0 of operand i has |x_i| ≥ s_i ≥ m_i. So the product over any part of the operands is at least the product of its m_i, and this is at least m₁⋯m_k, because the factors left out are at most 1.

*Third.* Every product of two entries is 0 because a factor is 0, or has modulus at least T(1−u)² > 2⁻¹⁰²². So the following lemma gives the bound.

**Lemma (sums of products).** Let X be the sum of N products of two finite doubles. Each product is 0 because a factor is 0, or has modulus at least 2⁻¹⁰²². X′ is formed in any order, each product being used once; each product is rounded alone or fused with one addition; the sum may start with an extra 0. If X′ is finite, then |X′ − X| ≤ ((1+u)ᴺ − 1)·B, where B is the sum of the moduli of the products. There is no absolute loss.

*Proof.*
1. All numbers on the way are finite: ±∞ or "not a number" stays not finite in every later addition, alone or fused, and X′ is finite. So a step with the exact value z gives a number z′ with |z′ − z| ≤ max(u|z|, 2⁻¹⁰⁷⁵).
2. Take a partial result Z′ on the way. Z is the exact sum of its products and B_Z the sum of their moduli. If B_Z = 0, then Z′ = Z = 0. An addition of such a 0 to a double changes nothing. It is not counted as a step.
3. Let d be the largest number of steps between a product in Z and Z′. Claim: |Z′ − Z| ≤ ((1+u)ᵈ − 1)·B_Z. For a product before any rounding d = 0 and the claim is true. Let the last step round z, which is a product, a sum of two partial results, or a product plus a partial result. Let e = d − 1. Each part of z satisfies the claim with at most e steps. Adding up: |z − Z| ≤ ((1+u)ᵉ − 1)·B_Z, so |z| ≤ (1+u)ᵉ·B_Z. The rounding adds at most max(u|z|, 2⁻¹⁰⁷⁵). Now B_Z ≥ 2⁻¹⁰²², so 2⁻¹⁰⁷⁵ ≤ u·B_Z, and the rounding adds at most u(1+u)ᵉ·B_Z. The sum of both is ((1+u)ᵉ⁺¹ − 1)·B_Z.
4. A product meets at most one rounding of its own and N − 1 additions that join two groups of products. If its rounding is fused with an addition, there is one step less. So d ≤ N for X′. ∎

The bound also holds if a common factor v is taken out: S′ is the rounded sum of the N numbers x_j, and then z = v·S′ is rounded. The sum of two doubles has a relative error of at most u, also below 2⁻¹⁰²². So |S′ − S| ≤ ((1+u)ᴺ⁻¹ − 1)·Σ|x_j|, and for z the last lines of point 3 apply with e = N − 1 and B_Z = |v|·Σ|x_j|. So z satisfies the claim of point 3 with d = N. It can then be one group of a longer sum: if the sum is cut into groups and v is taken out of each, points 3 and 4 go on as before.

*Complex arrays with imaginary parts 0.* The modulus of x + 0i is |x| exactly (`Assumptions.md`, section 8, L7), so the first two conclusions hold for the real parts. A product is (ac − bd) + (ad + bc)i with b = d = 0. The products bd, ad, bc are 0. So the real part is a sum of the N products ac and of zeros, and the imaginary part is 0. The same holds for a real operand beside a complex one: whether NumPy first writes it as c + 0i or leaves out the two products with d, what is left out is 0.

**Used by.** `matmul` 143; `_Numpy.__getattr__` 184 for `bounds/bernstein.py:226, 227`.

**Open.** Nothing.

## `matmul` (lines 142-143)

**Assumes.** a and b are two arrays of 64-bit floats. *Caller: the only `@` of the nine files, `weights/tail.py:143`; the left factor is a single row of numbers, made in 64 bits at 146, 179, 196; the right one is made at 137.*

**Concludes.** Outputs: the matrix product as NumPy forms it; the count of events. If no event is counted in this call, all entries of a and b are finite; each product a_j·b_jk is 0 because a factor is 0, or has modulus at least T(1−u)²; and a finite entry k of the result has an error of at most ((1+u)ᴺ − 1) Σ_j |a_j b_jk|, where N is the length of a (the number of harmonics). Nothing is said about overflow.

**Computes.** The sums Σ_j a_j b_jk, then `_sum_of_products`.

**Why.** This is `_sum_of_products` with two operands.

**Used by.** `weights/tail.py:143`; the call is put there by lines 201-204.

**Open.** Nothing.

## `unseen` (lines 146-148)

**Assumes.** Nothing.

**Concludes.** Outputs: at least one event, always (a second one if the attribute is asked of NumPy itself, line 185); the attribute that was asked for. So in a stretch with 0 events nobody has used an attribute with one of the eleven names of line 42 (`dot`, `inner`, `cross`, `tensordot`, `cumprod`, `Pool` and others) in a watched file.

**Computes.** No arithmetic.

**Why.** Line 147 has no condition; `_event` raises the total.

**Used by.** Calls put in by `_Rewrite.visit_Attribute`, lines 218-222. The nine files use none of the eleven names.

**Open.** Nothing.

## `_Numpy.__getattr__` (lines 154-186)

In a watched module the name of NumPy stands for an object of this class. The function returns, for a name, the function of NumPy, sometimes wrapped.

**Assumes.**
- The names of line 38-41 that the nine files use lose nothing below 2⁻¹⁰²², in the way they are used there. *Caller, read by script:* they copy, choose, compare, sort or count; or they are sums (`cumsum`, `diff`), and a sum of two doubles below 2⁻¹⁰²² is exact; or roots, and the root of a positive double is at least 2⁻⁵³⁷. `arange` gets whole numbers only (`weights/tail.py:303`, `bounds/bernstein.py:221, 222`, `exterior/labels.py:112, 177`, `plane/admissible_charge.py:77`), and `r_` only joins arrays (`weights/tail.py:289, 304`). `errstate`, which could switch NumPy's reports off, is not used in the nine files.
- `outer` gives the products a_i·b_j, one for each entry, each rounded once. *Specification: NumPy's document of `outer` says that entry (i, j) is a[i]·b[j] and that arguments with more dimensions are flattened (read in version 2.4.6); the rounding as for `mul`.*
- `hypot` of two finite numbers has a relative error of at most 8u if the exact value is at least 2⁻¹⁰²² and the result is finite, and is held below T if the exact value is smaller. If one number is 0, the result is the modulus of the other; the C standard asks this of its own `hypot`, and NumPy calls that function. *Specification: `Audit/Common/Assumptions.md`, section 8, L7 (≤ 3u); source of NumPy 2.5.5, C11, F.10.4.3, and manual of the GNU C library.*

**Concludes.** Outputs: the returned function; the counts. For each name that the nine files use, if no event is counted in the call:
- `outer`: each entry is a product a_i·b_j with the conclusions of `mul`;
- `hypot`: x′ = 0 and both arguments are 0, or |x′| ≥ T, or x′ is not a number. With the assumption on `hypot`, for finite arguments and finite x′, the exact value is 0 or above T/2, and then the relative error is at most 8u;
- `einsum`: the conclusions of `_sum_of_products`;
- a name of lines 38-41: NumPy's function itself. No size is looked at.

A name that stands in no list adds one event as soon as it is asked for. So with 0 events the nine files have used only the names above.
*Not covered, because the nine files do not use them:* `prod`, `log1p`, `ldexp` (lines 160-174), `exp`, `exp2` (175-182). A warning for `prod` along one axis: a 0 anywhere in the array hides, at line 167, a result 0 that another row got by underflow; then only NumPy's own report counts it.
*Modulus of a complex number:* `abs`, as a name of NumPy or of Python, is not looked at, and NumPy reports neither underflow nor overflow for it (tried in NumPy 2.4.6). In the nine files the imaginary parts are 0 (see `mul`).

**Computes.** For `hypot`: the number of entries with |x′| < T where one argument is not 0.

**Why.** The object has no attributes of its own with these names, so Python calls this function each time `np.name` is read. In the order of the code (f is NumPy's function of this name; a name that NumPy does not have stops the program at 155):
- *Lines 156-157:* a name of the list gives f itself.
- *`outer`, 158-159:* the result has the entries RN(a_i·b_j). `_examine` gets it unchanged, with a as a column and b as a row, both in the order in which `outer` reads them. So entry (i, j) is compared with the factors a_i and b_j, and the proof under `mul` holds for each entry.
- *`hypot`, 160-174:* r = f(a, b) is returned unchanged. An event is counted exactly if for some entry |r| < T and (a ≠ 0 or b ≠ 0). With no event, each entry has |r| ≥ T, or r is not a number, or a = b = 0; then r = 0 by the assumption on `hypot`. Now let a, b, r be finite and not both arguments 0. The exact value X is above 0, and |r| ≥ T. X < 2⁻¹⁰²² is impossible, because then r would be below T. So |r − X| ≤ 8uX, and X ≥ T/(1+8u) > T/2.
- *`einsum`, 183-184:* the result is handed to `_sum_of_products` with all operands and returned unchanged. The conclusions are those of that section.
- *Every other name, 185:* one event, without a condition; then f is returned. The names of 160 and 175 other than `hypot` are the ones listed as not covered. By script the nine files read 38 names of NumPy: `outer`, `hypot`, `einsum`, and 35 names of lines 38-41.

**Used by.** Every use of the name `np` in the nine files. `outer`: `weights/tail.py:292-295`, `exterior/labels.py:137, 138, 155, 156`. `hypot`: `bounds/bernstein.py:236`, `weights/functions.py:165`, `exterior/labels.py:171`. `einsum`: `bounds/bernstein.py:226, 227`.

**Open.** Nothing.

## `_Loader.exec_module` (lines 257-263)

It reads the text of a module, changes it by the rules of class `_Rewrite` (lines 197-244), and runs the changed text.

**Assumes.**
- The text forms its products, quotients and powers of doubles only in the ways listed under "Concludes". *Caller: the text of the nine files, read by script for this page. They contain no method `prod`, `mean`, `std`, `var` of an array, no `pow`, `getattr`, `exec` or `eval`, and no other form of a NumPy import than the plain one. The one `//` and the one `%` with numbers work on whole numbers (`exterior/labels.py:276, 277`). What they import from outside does no arithmetic with doubles: `require`, `working_precision`, this monitor, fractions, `combinations`, `hashlib`, and the exact or ball numbers of FLINT. None of these imports starts a process or a thread. No line binds the name `_range_monitor`, and no line binds `np` other than the import.*
- A text that is read into a tree, changed and compiled does what the changed text says. `ast.NodeTransformer` visits every part of the tree for which no rule stands, and all its inner parts. *Specification: Python's documents of `ast` (read in version 3.13): a rule is called for every node found, and a rule for a node with inner parts must go through them itself.*

**Concludes.** Outputs: the names of the module; its path in the list that `rewritten` reads; the events of what runs during the import. After an import without exception:
- each `x*y`, `x/y`, `x**y`, `x@y` of the text calls `mul`, `div`, `power`, `matmul` with the same two operands, formed in the same order; each `*=`, `/=`, `**=` calls the functions of line 120 (the nine files have none). So the nine modules compute the same numbers as without the change;
- a name bound by an import of `numpy` stands for the object of class `_Numpy`;
- an attribute with a name of line 42 goes through `unseen` when it is read;
- the text contains none of these, which stop the import with an exception: a call of `exec` or `eval` by name, `@=`, an in-place `*=`, `/=`, `**=` whose target contains a call or one of the replaced operators, any import from NumPy by `from`, an import of one of the seven modules of line 43 (`math`, `threading`, `subprocess` and others; from `math` only `comb` and `factorial` are allowed).

*Not seen by the change, so that no page may name this file as supplier for it:*
- the methods and built-in functions named under "Assumes"; the operators `//` and `%`; modules that can start a process or a thread and are not in line 43, such as `os`; the import of a part of NumPy such as `numpy.linalg`, which binds the name `numpy` to the real library;
- arithmetic inside functions of modules that are not watched, for example `checks/clauses.py:427`;
- the conversion of a fraction, an Arb number or a FLINT number to a double, which can turn a tiny number into 0 without any sign: `weights/stage.py:27, 28, 30`, `bounds/bernstein.py:102, 103, 105, 106`, and parameters from the data files that may be fractions, `exterior/labels.py:89`, `plane/admissible_charge.py:26, 60`; and of a long double to 64 bits: `bounds/bernstein.py:163, 167`, `weights/functions.py:127, 151`. The pages of these functions have to treat it. (`bounds/bernstein.py:152` converts whole numbers only; one that is not 0 stays at least 1, and the quotient is watched.)

**Computes.** No arithmetic; a change of the text by the rules of lines 198-244.

**Why.**
1. *Every part of the text is reached.* The rules for operators, attributes and calls first go through the inner parts of their node (202, 207, 219, 225) and then change the node itself. The two rules for imports (230-244) do not, but an import has no inner expression. For all other nodes the general rule applies. So nested products, and those in default values, loops, small functions and formatted strings, are all reached.
2. *Operators, 201-204.* A node with `*`, `/`, `**` or `@` becomes the call of `mul`, `div`, `power` or `matmul` with the left and the right part, already changed. Python evaluates the arguments of a call from left to right, as it does for an operator. The name `_range_monitor` stands for this file, because line 261 puts it into the module before the text runs. The four functions form a·b, a/b, a to the power b, a@b with the same operator and return this result unchanged (`_examine`, `_sum_of_products`). All other operators stay.
3. *In place, 206-216.* `x *= v` becomes `x = imul(x, v)`, in the same way for `/=` and `**=`. `@=` raises an error (208-209). So does a target that contains a call (214-215); a product inside the target is already a call by point 1. The other in-place operators stay.
4. *Attributes, 218-222.* Reading `a.name` with a name of line 42 becomes `unseen(a, name)`. This returns the same attribute, after an event.
5. *`exec` and `eval`, 224-228:* a call by one of these names raises an error.
6. *Imports, 230-244.* An error is raised if the first part of an imported name is in line 43. For `from` it is raised if the first part is `numpy`, or in line 43, except for `math` with only `comb` and `factorial`. After `import numpy`, with or without `as`, a line follows that binds the same name to the object `_NUMPY`. By `_Numpy.__getattr__` its functions return the results of NumPy unchanged.
7. *Running, 258-263.* The whole change is made at line 259. If a rule raises an error there, nothing of the module runs and the import fails. Otherwise the path is written down (262) and the changed text runs (263).

By 2, 4 and 6 each value is the one of the unchanged text; only events are added. For the nine files point 3 is not used.

**Used by.** Python's import system, for each module that `_Finder.find_spec` hands over.

**Open.** Nothing.

## `_Finder.find_spec` (lines 269-276)

Exact. For the name of a module below one of the prefixes it returns Python's own record of the module, with the loader replaced by `_Loader` if the file ends in `.py`. For other names it returns nothing, and Python goes on as usual. *Assumes* (specification, Python's import system) that the finder that stands first is asked first; `install` puts it there (line 286). *Concludes:* each source file below a prefix that is imported after `install` runs through `_Loader.exec_module`. A compiled file would run unwatched; `driver/worker.py:148-159` stops the program if there is one of Python's kind, and the test `rewritten` would fail for a module that was loaded in another way.

## `install` (lines 279-289)

**Assumes.**
- No module below a prefix has been imported before. *Test: lines 283-284; otherwise the program stops with an exception.*
- It is called once in a process, before the stage's functions are loaded. *Caller: `driver/worker.py:342`, the only call; the prefixes stand in `driver/stages.py:45, 56, 87`.*
- NumPy calls the given function for each of the four kinds of floating-point report, in operations entry by entry, in sums, and with single NumPy numbers. *Specification: `Audit/Common/Assumptions.md`, section 4, with its exceptions.*
- Nobody changes this setting between `install` and `report`. *Caller: in the stages `weights`, `exterior` and in the unit `first_radial_row` of `clauses` it is changed only at `driver/worker.py:255` and inside that block at `arith/float_checks.py:155`. The block ends before the stage's function starts, and the old setting comes back.*

**Concludes.** Outputs: the list of prefixes; the finder at the first place; NumPy's error setting; the record of the process, its children's counters and its living children. From then on:
- each source file below a prefix is changed as described under `_Loader.exec_module`;
- each operation of NumPy on real numbers in the main thread, entry by entry or a sum, that overflows, divides by 0, is invalid, or gives a result below 2⁻¹⁰²² that is not exact, counts an event. So with 0 events such a result is finite if its arguments are finite.

*Not reported:* operations between plain Python floats; arrays of whole numbers that become too large; the modulus of complex numbers; `@` and `einsum` (see `_sum_of_products`); anything in another thread. Losses in a conversion between formats are reported only since NumPy 1.24.

**Computes.** No arithmetic.

**Why.** *The changed text.* After lines 282-284 no module below a prefix is loaded. Python asks the finders of its list in order when a module that is not loaded is imported. Line 286 puts `_Finder` first, and nobody in these stages puts another one before it: the only other place is `arith/range_monitor_torch.py:367`, reached only from `bounds/stage.py:37`, `models/stage.py:47` and `holds/stage.py:44`, in processes of other stages. So each later first import of a source file below a prefix goes through `_Finder.find_spec` to `_Loader.exec_module`. The prefixes are stored at 285, before the finder can be asked.

*The reports.* Line 287 sets all four kinds (overflow, underflow, division by 0, invalid) to "call a function", and line 288 names the function. It calls `_event`, which raises the total by 1, and returns; so the computation goes on with NumPy's result. By the third and fourth assumption this holds for every report in the main thread until `report`. By IEEE 754 an operation with finite arguments gives ±∞ only with an overflow or a division by 0, and "not a number" only as an invalid operation. A result that is below 2⁻¹⁰²² and not exact is an underflow. For functions such as `hypot` it is the third assumption that says this. So with 0 events the result is finite if the arguments are.

*The record.* Line 289 stores the number of this process, the counters of its children and the number of living children. `active` and `report` read the first record.

**Used by.** `driver/worker.py:342`, for the units and the merges of the stages `weights`, `exterior`, `clauses`.

**Open.** Nothing.

## `active` (lines 292-294)

Exact. It is true exactly if `install` has run and the number of the present process is the one that was recorded at line 289. In a child process that began as a copy it is false. Used by `report` 304 and by the tests `weights/stage.py:17`, `exterior/stage.py:24`, `checks/clauses.py:418, 503`.

## `rewritten` (lines 297-299)

Exact. It is true exactly if the file of the given module is one that `_Loader.exec_module` has read in this process. The path is written down (line 262) before the text runs, but a module whose run fails is not handed over by Python. So for a module at hand, "true" means: its whole text ran in the changed form. *Assumes* (specification, Python's import system) that a module carries the path from its record. Used by the tests `weights/stage.py:17` (five modules), `exterior/stage.py:24` (two more), `checks/clauses.py:418, 503` (six modules).

## `report` (lines 302-309)

**Assumes.**
- It is called after the last operation for which its result is used. *Caller: `weights/stage.py:38` after `tail_state`; `exterior/stage.py:35` after the labels and the charges; `checks/clauses.py:553` after both runs of the weights and the labels.*
- The monitor was installed, and the modules in question ran in the changed form. *Test: `weights/stage.py:17-18`, `exterior/stage.py:24-25`, `checks/clauses.py:418-420, 503`; line 304 tests again that the process is the right one. The files `weights/stage.py` and `exterior/stage.py` themselves are not in these tests; they form no product, quotient or power of doubles.*
- Each event raises the total and nothing lowers it. *The section of `_event`; its callers are all in this file.*

**Concludes.** Outputs: a record with the number of events, their places, and two counters; and possibly one new event. If the number of events in the record is 0, then:
- no event has been counted since `install`. So for every operation that the nine files (as far as they are loaded in this stage) did in the main thread before this call, the conclusions "if no event is counted" of `mul`, `div`, `power`, `matmul`, of `outer`, `hypot`, `einsum` under `_Numpy.__getattr__`, and of `install` hold;
- this is the process in which `install` ran, no other thread that Python's module `threading` knows is alive, no child process has ended and been waited for since `install`, and no more children are alive than then (the last two under the assumptions of `_children_usage` and `_live_children`).

*What 0 events does not give:* a lower limit for a difference or for one part of a complex number; finite results of `@`, `einsum` and plain Python floats; anything about the conversions named under `_Loader.exec_module`.
*A consequence:* a product of two plain Python floats can become +∞ without an event, and a later quotient by it is 0 and no event either, because `_examine` leaves out infinite divisors. So a term can vanish unseen. In `weights/tail.py:183-217` seven divisors are such products: 2t₀, …, 2t₄, 2η, 4θ₂. For the first six the page `weights/tail.md` shows that the lost terms are paid (`tail_enclosures`, step 1a). For 4θ₂, at `:204`, no line excludes it; on this data θ₂ = 0.04, so it does not occur (Open there).
*A thread that has already ended* is not noticed. The nine files start none: line 43 refuses the usual imports, and the files import nothing else that could (read by script). The threads in `driver/store.py:268, 344` form check sums of files.
*Units without a report:* the units `certificate` and `exterior_charges` of the stage `clauses` also run with the monitor installed, but nobody reads the count there. No page may name the monitor as supplier for them, nor for the merges.

**Computes.** The sum of the entries of the table of events, whole numbers.

**Why.** The table of events is empty when this file is loaded (31). Only `_event` changes it (76). The first event of a kind and place makes an entry ≥ 1, and each later one makes it larger. No line removes an entry. The number in the record is the sum of all entries, formed at 309, after the two tests.

Let it be 0. An entry would be at least 1, so the table is empty, and `_event` was never called in this process before line 309.
- So no call of `mul`, `div`, `power`, `matmul`, `outer`, `hypot`, `einsum` before `report`, and no report of NumPy since `install`, counted an event. Each conclusion named above has the form "if no event is counted in this call", so each holds. This does not depend on the number of calls.
- Line 305 was not reached. So the test at 304 found exactly one living thread in the list of the module `threading`, and `active` was true: this is the process that ran `install`.
- Then the test at 306 was made, and line 307 was not reached. So the counters of the ended children are those of line 289, and not more children are alive than then. By the section `_children_usage` no child has ended and been waited for in between.

A child process has its own copy of the table, so its events would not be seen here. This is why the last point is tested.

**Used by.** `weights/stage.py:38`, `exterior/stage.py:35`, `checks/clauses.py:553`. The number must be 0 at `weights/stage.py:40, 43`; `exterior/stage.py:37, 39, 42`; `checks/clauses.py:563, 569-571, 971`; and once more at `final.py:241-243`, where the count under "plane_patches" is the one of the stage `exterior` (`final.py:135-136`).

**Open.** Nothing.

## Other functions

| function | lines | what |
|---|---|---|
| `_site` | 65-71 | glue: finds file and line in a watched module for the record of an event |
| `_in_place.run` | 114-116 | part of `_in_place`; never called in the stages that demand 0 events |
| `_Numpy.__getattr__.elementary` | 161-173 | part of `_Numpy.__getattr__`; used for `hypot` only |
| `_Numpy.__getattr__.power_of_e_or_2` | 176-181 | part of `_Numpy.__getattr__`; never called, the nine files use neither `exp` nor `exp2` |
| `_call` | 193-194 | part of `_Loader.exec_module`: the text of one call |
| `_Rewrite.visit_BinOp` | 201-204 | part of `_Loader.exec_module`: `*`, `/`, `**`, `@` |
| `_Rewrite.visit_AugAssign` | 206-216 | part of `_Loader.exec_module`: the in-place operators |
| `_Rewrite.visit_Attribute` | 218-222 | part of `_Loader.exec_module`: the names of line 42 |
| `_Rewrite.visit_Call` | 224-228 | part of `_Loader.exec_module`: refuses `exec` and `eval` |
| `_Rewrite.visit_Import` | 230-237 | part of `_Loader.exec_module`: refuses the modules of line 43, binds the name of NumPy |
| `_Rewrite.visit_ImportFrom` | 239-244 | part of `_Loader.exec_module`: the same for `from` |
| `_Loader.__init__` | 251-252 | glue: keeps the path |
| `_Loader.create_module` | 254-255 | glue: Python makes the module as usual |
