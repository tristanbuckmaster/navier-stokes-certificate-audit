# The CUDA functions and how the audit treats them

Much of the program runs on graphics cards. CUDA is the programming environment for these cards. This note is for a mathematician who does not know it. It separates what is guaranteed from what is not.

**The issue.** A rigorous bound needs a proved error bound for every operation that enters it. For addition, multiplication, division and square root there is one: the IEEE 754 standard. For two other parts of the software there is none:

- the exponential, the logarithm, the sine and similar functions. The manufacturer publishes the largest errors that it found in tests, and states that they are not guaranteed;
- the library for matrix products (cuBLAS). Its source is closed, and no error bound is published.

**What was done.** The audit does not prove a general statement about these two parts. It states exactly which error bound the proofs need. Then the numbers of one complete computation are tested against this bound: the stages concerned are computed again, and each number that the library returns is compared with a second value whose error is proved.

**What is recorded.** For each program line that calls the library: how many numbers were tested, the largest error found in relation to the error allowed, and every number that failed or could not be decided. In addition it is recorded whether the arrays stored by the repeated computation agree bit for bit with those of the original one.

**What follows.** The conclusion concerns this computation only. Another computation has to be tested again. The results are in sections (b) and (d).

Notation: u = 2⁻⁵³. A "double" is an IEEE 754 binary number with 53 significant bits.

The card code has three parts:

1. **the program's own kernels**, small routines written in CUDA C++ and compiled for the card;
2. **mathematical library functions** of CUDA (exponential, logarithm, trigonometric functions and so on), called directly or through the Python library PyTorch;
3. **cuBLAS**, NVIDIA's closed-source library for matrix products, called through PyTorch.

The three have very different guarantees. Sections (a), (b) and (c) treat them in this order. Section (d) describes the test of the matrix products, and section (e) lists what remains an assumption.

## (a) Basic operations: guaranteed

According to NVIDIA's CUDA C++ Programming Guide, the card performs addition, subtraction, multiplication, fused multiply-add, division and square root of doubles as IEEE 754 requires: the exact result, rounded once. For the operations used here the rounding can be chosen: to nearest, upward, or downward. The audit assumes this.

The kernels name the rounding in the operation itself (for example `__dmul_ru`, multiplication rounded upward). They are compiled with the option `-fmad=false`, which forbids the compiler to merge a product and a following sum into one operation. The program refuses to run if an environment variable beginning with `NVCC_` could add compiler options; a few other ways for an option to enter are covered only by a record of the computation (see [ASSUMPTIONS.md](ASSUMPTIONS.md)).

The routines that PyTorch and NumPy bring already compiled may merge operations inside one call. The error counts of the audit hold with and without such merging.

## (b) Mathematical functions: no guarantee from the manufacturer, tested value by value

NVIDIA publishes a table of maximal errors, in units in the last place (ulp), for functions such as `exp`, `log`, `sin`, `cos`, `acos`, `atan2`, `pow` and `hypot`. NVIDIA states that these figures come from testing and are not guaranteed. No argument turns a test table into a theorem, and the audit does not claim one.

Instead, each page that uses such a function says how large an error it can tolerate, and the values that the card returns are tested against that figure. A script recomputes nine stages of the program. Among them are all eight stages in which a value of such a function, returned by the card through PyTorch, enters a bound. It uses the same inputs as the computation described in section (d). It records every call. For every value it forms a reference with a proved error, which does not rely on the accuracy of the library function, and tests that the error is within what the page allows. It also compares the arrays that the stages store, bit by bit, with those of the computation. Deliberately wrong values are inserted to confirm that the test rejects them.

### How a single value is tested

Let x be an argument and y the double that the library returned. The test does not evaluate the library function a second time. It is built from the operations of section (a) alone (`+`, `-`, `*`, `/`, square root and fused multiply-add, each rounded once), in pairs of doubles, that is, with about 106 bits. Only for `pow` does the script start from a guess for log x given by the library. The guess is corrected with the reference, so its accuracy is not assumed.

**Two reference functions.** Everything is reduced to two references.

- *Exponential.* Subtract a multiple k of ln 2, so that x = k ln 2 + r with |r| ≤ 0.35, and sum the Taylor polynomial of e^r − 1 of degree 20. The result, plus 1, differs from e^x · 2^−k by at most 2^−96.
- *Sine and cosine.* Subtract a multiple of π/2, so that the rest is at most 0.79 in absolute value, and sum the Taylor polynomials. The relative error is at most 2^−68. Arguments beyond 2^20 are not accepted.

Both bounds count the reduction, the omitted terms of the series and every rounding. Both are proved in Lean (`theoremE` and `theoremSC` in `Audit/Common/FunctionCheck`), together with the bound for each function of the table below; see *What is proved in Lean*.

**From the references to the other functions.** A value y of an inverse function is tested through the function that it inverts, so that no second logarithm or arc cosine is needed.

| function | what is computed |
|---|---|
| `exp`, `sin`, `cos`, `cosh` | the difference between y and the reference |
| `log` | δ = e^y / x − 1. Then y − log x = log(1 + δ), and its absolute value is at most \|δ\|(1 + 2\|δ\|) |
| `log1p` | the same with 1 + x in place of x, where 1 + x is kept exactly as a pair |
| `pow`(x, p) | log x with a relative error of at most 2^−84 by the row for `log`, then the exponential of p log x |
| `hypot`(a, b), moduli | y² − (a² + b²), divided by 2(a² + b²) |
| `tan` | (y cos x − sin x) / sin x |
| `atan2`, `acos`, `asin`, angles | the sine of the difference between y and the true angle, from sin y, cos y and the given point |

Complex products, quotients, square roots, exponentials, sines and cosines are tested in the same way, by the formulas that express them through the real functions above. The binary logarithm `log2` is used on the card only by the program's monitor for very small numbers. There an absolute error of 1 + 2⁻²⁰ is allowed. The test compares the value with two whole numbers, lowered and raised by 2⁻²⁰, and this comparison is exact.

**Example.** For `log` an error of at most 3.1u is allowed. The script forms δ from y and x, divides |δ| by |y|, and accepts y only if the quotient is below 3.1u by a margin of one part in 1024. The margin covers the error of the reference itself. An accepted value therefore satisfies |y − log x| ≤ 3.1u |log x|, and this conclusion rests on the operations of section (a) and not on NVIDIA's table.

**Results near 0.** Very close to 0 a small fixed loss is allowed where the page allows it: 3·2⁻¹⁰⁷⁴ for a modulus below 2⁻¹⁰²² (16·2⁻¹⁰⁷⁴ at one line, none in `holds/covers.py`), 2⁻¹⁰⁷⁴ in each part of a complex product, and half of that in each part of a complex quotient by a real number.

**Results that are not finite.** Such a value is accepted if an argument is not finite or lies outside the domain of the function (for example the logarithm of a negative number), at a pole, or if the reference shows that the true value is too large for a double. One line has a further rule. For the complex sine and cosine at line 211 of `holds/covers.py`, a value that is not finite is also accepted, without a comparison, if the imaginary part of the argument exceeds 700 in absolute value. These values are counted separately. The reason is given below, under *Values without a claim*. Every other value that is not finite is refused.

**What is recorded.** The test runs on the card, next to the program, and looks at every entry of every array that such a call returns. For each line of the program it keeps the number of values and the largest error. At every line whose value enters a bound, a refused value or an argument outside the range of a reference counts as a failure, except under the rule for line 211 just stated. So does any function that the script does not know. Lines that only produce proposals are reported, but nothing is required of them. In each work unit, at every place whose value enters a bound, the entry with the largest error and up to 200 others are computed again on the processor in ball arithmetic with Arb. This last comparison guards against a mistake in the script; the proof does not use it.

**What a passed test shows.** In the repeated computation the errors of the functions are then not assumed but tested, value by value. If the arrays that it stores have the same bits as those of the original computation, the bounds hold for the original arrays as well. For other data, another card or another version of the library the test has to be repeated.

### What is proved in Lean

For every function that the script tests, Lean proves the error bound of an accepted value: `exp`, `cosh`, `log`, `log1p`, `log2`, `pow`, `sin`, `cos`, `tan`, `acos`, `asin`, `atan2` and the angle of a complex number, `hypot` and the modulus, and the complex exponential, sine, cosine, square root, product, quotient and reciprocal. The theorems are in `Audit/Common/FunctionCheck`, 18 in number, and are collected in `All.lean`. They are stated for the present rules of the test. A value that passed under the former rules (see *Results of the test*) also passes under these.

- A value accepted with the limit for k u, where k ≥ 1, has a relative error of at most k u.
- For the complex sine and cosine the error is measured against cosh b, where b is the imaginary part of the argument, or against 9u cosh b + 20u |value| in the second form of the test.
- For `log2` the absolute error is at most 1 + 2⁻²⁰.
- At line 211 of `holds/covers.py`, every accepted value that is finite, at a finite argument, has the error bound 9u cosh b + 20u |value|. Of an accepted value that is not finite, no error bound is claimed. The proof for this line in the program assumes no more than this.
- Near 0, a modulus, a product or a quotient by a real number may be accepted with the small fixed loss described above. The theorems state this case separately.

Four things are not proved in Lean.

- The theorems speak of a model in Lean of the script's kernel. That the model agrees with the text of the kernel was established by reading, line by line.
- They assume what section (a) says of the card: each basic operation is rounded once, and the compiled kernel performs the operations of its text.
- One exceptional case of `pow` is treated by hand: a guess for log x that is not finite, or so large (beyond about 10^9) that it does not fit a 32-bit integer. The script then does not accept the value.
- That the values accepted without a comparison at line 211 do no harm is shown on the page. One step of this is in Lean: for a piece that is not in polar coordinates, and whose boundary curves do not use an angle, the discs for its coordinates do not depend on the sine and cosine (`param_map.cos_sin_unused`). That the callers use the two values only for polar pieces was read in the program.

The script, a description of the method and a trial on made-up data are in [checks/functions](checks/functions/README.md).

### Results of the test

**Test at random and edge arguments.** Before its use on the computation, the script tested the functions on an H200 card at 94,372,713 arguments. All were within the errors that the pages allow. This is a trial of the script and of the functions; it says nothing certain about other arguments. Examples, in multiples of u:

| function | largest error found | limit in this trial |
|---|---|---|
| `log` | 1.01 | 3.1 |
| `exp` | 1.23 | 3.1 |
| `log1p` | 2.55 | 3.1 |
| `sin` | 1.93 | 5.1 |
| `tan` | 2.34 | 5.1 |
| `asin` | 3.07 | 5.1 |
| `pow` | 1.99 | 5.1 |
| `hypot` | 2.05 | 5.1 |

**Test at the arguments of the computation.** This is the test on which the proof rests. It covers nine stages: the eight in which a value of such a function, returned by the card through PyTorch, enters a bound, and the stage `ranges`. They consist of 222 work units. (A work unit is a part of a stage that the program computes and stores separately.) The test includes the complex products and quotients that these stages form entry by entry. The matrix products are treated in sections (c) and (d).

Result: all 222 work units passed. At the lines whose values enter a bound, 23,130,175,184,996 values were returned; a complex value counts as one. Every finite value is within the error that its line allows. In every work unit the recomputed arrays and summaries agree bit for bit with those of the computation.

| stage | work units passed | calls | values at lines that enter a bound | outside the allowed error | not finite, accepted without a comparison |
|---|---|---|---|---|---|
| `bounds_second_model` | 11 of 11 | 2,754,985 | 2,505,462,596,058 | 0 | 0 |
| `holds` | 6 of 6 | 19,646,702 | 2,730,357,359,538 | 0 | 0 |
| `cell_models` | 91 of 91 | 13,638,551 | 1,387,108,818,553 | 0 | 1,479,624 |
| `defect_projected` | 8 of 8 | 432,529 | 148,212,343,518 | 0 | 0 |
| `norms` | 16 of 16 | 2,677,032 | 1,793,297,648,838 | 0 | 0 |
| `defect` | 72 of 72 | 278,863 | 634,074,662,320 | 0 | 0 |
| `ranges` | 1 of 1 | 0 | 0 | 0 | 0 |
| `adjoint` | 16 of 16 | 23,879,949 | 13,916,692,704,267 | 0 | 0 |
| `second_model` | 1 of 1 | 64,326 | 14,969,051,904 | 0 | 0 |
| all | 222 of 222 | 63,372,937 | 23,130,175,184,996 | 0 | 1,479,624 |

Two rows need a remark.

- In `ranges`, and in 24 of the 72 units of `defect`, no such function is called on the card. There the test consists of the comparison of the stored results.
- In `second_model` all values are moduli of complex numbers at one line (`orbit/suprema.py`, line 107). The largest error is 2.2u; about 900,000u is allowed. The stage stores eight numbers and no arrays. All eight agree.

The next table gives the largest errors over all nine stages, in multiples of u and rounded upward. "Smallest allowed" is the strictest limit among the lines that call the function; many lines allow more.

| function | values | largest error found | smallest allowed |
|---|---|---|---|
| `exp` | 275,033,339,324 | 1.27 | 3.1 |
| `log` | 1,676,535,456 | 1.05 | 3.1 |
| `log1p` | 262,706,511 | 2.17 | 4 |
| `cosh` | 865,656,136 | 1.99 | 4 |
| `sin` | 190,411,559 | 1.96 | 5.1 |
| `cos` | 449,065,675,353 | 1.97 | 5.1 |
| `tan` | 90,776 | 2.28 | 8 |
| `asin` | 656,508,232 | 2.99 | 5.1 |
| `acos` | 224,437,631,897 | 2.39 | 5.1 |
| `pow` | 1,083,551,175 | 2.00 | 5.1 |
| `hypot` | 90,776 | 1.43 | 8 |
| modulus of a complex number | 10,175,583,054,843 | 2.23 | 5.1 |
| angle of a complex number | 1,074,804,040 | 2.59 | 16 |
| complex exponential | 19,731,784,403 | 1.51 | 16 |
| complex sine (error divided by cosh b, b the imaginary part) | 865,656,136 | 3.28 | 9 + 20 \|value\|/cosh b at one line, 16 at the other (5.1 if b = 0) |
| complex cosine (the same) | 865,656,136 | 3.24 | the same |
| complex square root | 1,969,524,696 | 3.31 | 16 |
| complex product | 11,943,817,658,700 | 2.00 | 3 (1.01 if one factor is real) |
| complex quotient | 27,770,139,909 | 2.00 | 2.1 |
| complex reciprocal | 5,223,001,336 | 1.98 | 16 (8 for a real argument) |

The remaining 1,707,602 values are binary logarithms, for which only the absolute error matters. For complex products the largest error is recorded over all factors together. Products with a real factor were tested against their smaller limit, but their largest error is not recorded separately.

**Two rules were changed after a first run.** In 10 of the 91 units of `cell_models` the first run refused values, for two reasons.

- The rule for `log2` allowed an absolute error of 1 and left no room for the rounding of a result at a power of two. It refused 7 values, such as −51.00000000000001 for log₂ 2⁻⁵¹. The present rule allows 1 + 2⁻²⁰, and the page that uses `log2` is proved with this bound.
- The complex sine and cosine at line 211 of `holds/covers.py` returned values that are not finite, for arguments with a very large imaginary part. The present rule for this line is stated above, under *Results that are not finite*.

The 10 units were computed again and passed. The other units of the first run had passed under the former rules, which are stricter.

**Values without a claim.** Under the second rule 739,812 values of the complex cosine and as many of the complex sine were accepted without a comparison. The first run shows what they are. For 40,100 of each the true value is too large for a double. For 699,616 of each the argument is outside the range of the reference. For 96 of each the true value is within the range of a double, so that the result should have been finite.

These values do no harm, for two reasons ([holds/covers](Audit/holds/covers.md), `Disc.cos_sin`).

- They are not used. The program forms the sine and cosine of this line for every piece of a cell, but it uses them only for pieces in polar coordinates. There the imaginary part of the argument is below 5.5 in absolute value, and the rule accepts nothing without a comparison below 700.
- If such a value were used, it would become the center of a disc whose radius is not finite either. Such a disc asserts nothing.

Another 6,867,119 values that are not finite were accepted by the general rule: an argument was not finite, the argument was a pole, or the true value is too large for a double. Of these, 6,854,878 belong to `cell_models`, 12,011 to `holds` and 230 to `defect_projected`.

**Second reference.** 1,043,436 entries were computed again on the processor in ball arithmetic. The errors found on the card and there differ by at most 2.1·10⁻¹² u.

**Complex products outside the nine stages.** In two further stages, `cell_suprema` and `leaves`, PyTorch forms complex products entry by entry that enter a bound (`cells/suprema.py`, lines 242 and 279; `cells/columns.py`, line 344; `cells/cell_form.py`, line 1078). One factor is always 0, 1/2, 1, 2 or i. For the finite numbers that occur there, such a product is exact by the usual formula, which is the one in the source of PyTorch. These products were not tested. Otherwise, outside the nine stages, the functions of this section give on the card at most proposals, scales and tests on which no bound rests.

**Inside the program's own kernels** no error bound for a library function is needed. Three functions called there are not correctly rounded (`acos` and `cos` in `sampled_bound.cu`, `rsqrt` in `front_kernels.cuh`). All three only produce proposals, which the program tests afterwards.

**On the processor** the same question arises for NumPy and the C library. There the logarithms, `cosh`, the trigonometric functions and their inverses, the powers and `numpy.hypot` were recomputed at 135 places of the program, at the arguments of the computation or, at a few places, for a whole range of parameters, and compared with ball arithmetic. All values were within what the pages allow. At one place (`holds/merge.py`) the stored numbers were reproduced only with the matrix library in the same mode as in the computation; the check was repeated in that mode and passed, with all 6,567 stored entries equal.

Another 31 lines form powers that this script could not reach. At 15 of them no accuracy is needed, 15 were checked at the numbers of the computation (largest error 0.5 ulp), and for one the bound is proved from the published source of the function.

Four functions on the processor also enter bounds and were not tested. Their error bounds rest on documentation and published source:

- the modulus of complex arrays in NumPy (at most 3.25u);
- the length of a vector in NumPy (`numpy.linalg.norm`);
- `math.hypot` of Python (less than one unit in the last place);
- the modulus of a complex number in PyTorch (at most 5.1u). It is used at one line of the stage `ranges`, where a relative error of 9·10⁻¹⁰ is allowed, and at `holds/enclosures.py`, line 265, which tests that the true coefficients are below 10²⁰.

**In the stage `cell_suprema`** one bound uses a square root formed with the power function of the C library (`cells/suprema.py`, line 145). The stage was recomputed on a card: 41,961 calls in 2,548 cells. All passed, and the three stored results agreed bit for bit.

## (c) Matrix products by cuBLAS: no published error bound

cuBLAS has no public source, and its documentation states no error bound for a matrix product. It does not say which algorithm computes an entry. This matters. A fast method such as Strassen's forms an entry from combinations of other rows and columns. Its error cannot be bounded by the size of the factors of that entry, which is what the proofs need.

**What the proofs need.** Let C be a computed real number that is one entry (or the real or imaginary part of an entry) of a product. Let it be the sum of J real products x_k y_k, and let S be the sum of their moduli. For complex factors J is twice the inner dimension. The requirement is

    | C − Σ x_k y_k |  ≤  (J + 1/20) u S.

Where the analysis permits a loss from numbers below the normal range, a term of about J·2⁻¹⁰⁷⁵ is added. In addition C = 0 if S = 0, and there are conditions on signs and on results that are not finite. A sum of J rounded products, in any order, satisfies this. A method that mixes rows and columns need not satisfy it. The same holds for a complex product formed from three real products instead of four: for factors 1 and 1 + 2⁻⁶⁰i the imaginary part then comes out as 0.

At one line of the stage `holds` (`holds/enclosures.py`, line 741), where a matrix is multiplied by its adjoint, the proof also needs that no computed diagonal entry is negative. This follows from the inequality: on the diagonal every x_k y_k is a square, so the exact sum is S itself, and C ≥ (1 − (J + 1/20)u) S ≥ 0. Only if S is so small that the loss below the normal range matters, about J·2⁻¹⁰⁷⁵, does the inequality leave the sign open. The repetition in section (d) therefore tests the sign directly.

The Lean theorems for these lines take a slightly weaker form of this statement as a hypothesis (`Checked` in `Audit/Common/CheckedProduct.lean`).

**Where it is needed.** Only in three stages of the program:

| stage | program lines |
|---|---|
| `bounds_second_model` | 6 |
| `cell_models` | 10, one of which only produces a proposal |
| `holds` | 9 |

Besides these three stages, products of libraries enter bounds in two ways: Triton's product of 8-bit integers, which is exact, and, on the processor, a few matrix products of NumPy (`@` and `einsum`). For the latter the audit assumes that each entry is a sum of rounded products in some order, which the source of NumPy shows ([ASSUMPTIONS.md](ASSUMPTIONS.md)). Everywhere else, matrix products and linear solvers of the libraries only produce **proposals**. The program later encloses them or tests them with its own arithmetic, so no assumption about their accuracy is made. Five further stages do not use cuBLAS for these products at all: they replace them with the program's own kernel.

## (d) How the requirement was settled

Nothing is proved about cuBLAS in general. The requirement is checked for the numbers of one complete computation. This computation is also the one to which section (b) refers. The pages of the audit call it *the certified run*.

The computation used the full data of the certificate and the published program, whose checksum is in the [README](README.md#the-program-that-was-audited). It carried out all stages of the program and ended with PASS, the message that the program prints only if every stage has passed. Hardware: NVIDIA H200 cards. Libraries: CUDA 13.0.1, PyTorch 2.9.1, Python 3.13.5, NumPy 2.5.5, python-flint 0.9.0 with FLINT 3.6.0, Triton 3.5.1.

Other runs of the program, on other machines or with other versions of the libraries, are not covered by the checks on this page.

The products of the computation were not stored. Both checks below therefore compute the three stages again from the same inputs, and compare every array that the stages store, bit by bit, with the stored results of the computation.

### Repetition on the graphics card

A script runs the three stages again and records every product that is handed to cuBLAS. For every number of every result it forms a reference value of the same sum without cuBLAS, with a proved error: exact products and sums for short sums, and the program's own fused multiply-add kernel on pieces for long ones. It then tests the inequality above. Before the stages, and again within them, deliberately wrong numbers are inserted to confirm that the test rejects them.

Result: all 108 work units passed (11 of `bounds_second_model`, 6 of `holds`, 91 of `cell_models`), every listed program line occurred in its stage, and the recomputed arrays agreed bit for bit with those of the computation. For the units that reach line 741 of `holds/enclosures.py`, the script also tested that no diagonal entry is negative. The other units ran with an earlier version of the script that did not contain this test. The script, the proof of its error bound and the result are in [checks/cublas](checks/cublas/README.md).

This repetition is independent of cuBLAS. It is not independent of the card, and for long sums not of the program's own kernel.

### Comparison in ball arithmetic on the processor

The second check does not use the card for the reference. Every entry of every such product, regenerated from the same inputs, is compared with a rigorous enclosure of the exact sum in ball arithmetic (Arb, part of FLINT, through the Julia package Arblib), on ordinary processors. A ball is a midpoint with a radius such that the exact value is guaranteed to lie inside. There is no sampling. Each number C is tested in these steps:

1. The factors are doubles and enter Arb exactly. A ball T that contains C − Σ x_k y_k is formed, with 128 bits. For speed, large products are formed from factors cut to whole numbers; what is cut off is bounded and added to the radius.
2. If T is so small against C that the inequality follows already, the number passes. This uses S ≥ |C| − |T|.
3. Otherwise S is enclosed as well, and the number passes if the inequality is certainly true for all points of the balls.
4. What is still undecided is computed again with 4400 bits. At this precision no operation on these numbers rounds, so the verdict is that of exact arithmetic.

A finite number whose factors are all finite can fail only in step 4. A finite number with a factor that is not finite in its row or column fails at once. The order of the steps saves time and cannot change a verdict. The checker was itself tested with deliberately wrong numbers, which it must reject. The checker and the export scripts are in [checks/cublas_arb](checks/cublas_arb/README.md).

Result: the comparison passed for all 108 work units. Every number of every product satisfies the inequality of (c). No number failed, none was left undecided, and none was accepted because it was not finite. The recomputed arrays again agreed bit for bit with the stored ones.

| stage | work units passed | products | numbers checked | failed | undecided |
|---|---|---|---|---|---|
| `bounds_second_model` | 11 of 11 | 442,225 | 8,507,446,086,618 | 0 | 0 |
| `holds` | 6 of 6 | 790,561 | 2,471,333,260,560 | 0 | 0 |
| `cell_models` | 91 of 91 | 403,341 | 1,201,180,009,512 | 0 | 0 |
| all | 108 of 108 | 1,636,127 | 12,179,959,356,690 | 0 | 0 |

The numbers are real numbers; a complex entry counts as two. The comparison ran on 30 and 31 December 2026 and took about 1,080 processor-hours for the ball arithmetic. The versions were Arblib 1.7.0 and Julia 1.12.6.

### What the comparison shows, and what it does not

It shows that the numbers cuBLAS returned in the recomputation satisfy the stated inequality with respect to the factors it was given.

It does not show:

- **anything about cuBLAS in general**, or about other data, versions, cards or matrix sizes;
- **directly, anything about the products of the original computation.** They were not kept. The link is that the recomputation reproduces all stored arrays bit for bit. Equal final arrays do not prove that every intermediate product was equal;
- **that the factors were exported completely.** The factors and results are written out on the card side. Places where all products vanish are left out, and the checker on the processor cannot detect a place left out wrongly;
- **the sign of the diagonal at line 741, if S is about J·2⁻¹⁰⁷⁵ or smaller** (see (c)). For such entries it is tested by the repetition on the graphics card only;
- **a bound for every number.** The one line that only proposes a value (`models/cell_models.py`, line 362) is reported, not required. Results that are not finite are accepted where the rule of (c) allows it;
- **independence of the two checks in everything.** Both use the same script to run the stages again;
- **correctness of Arb and FLINT**, which is assumed. This includes any matrix routine in double precision that FLINT may call internally for whole numbers small enough to be added exactly.

## (e) What remains an assumption

- IEEE 754 behavior of the basic operations on the card and the processor, including gradual underflow.
- The compiler carries out the written operations in the written order.
- For the mathematical functions, and for the complex products, quotients and roots formed entry by entry: the errors that the pages allow. **For the computation checked** they are tested on the card in all stages named in the table of section (b), with the results stated there. Not tested are the complex products with a factor 0, 1/2, 1, 2 or i in the stages `cell_suprema` and `leaves`. That these are exact rests on the source of PyTorch. For a new computation the test must be repeated, or the tabulated errors must be assumed.
- For the processor: the errors of the four functions listed at the end of section (b), which were not tested.
- The card returns what was written to its memory (error correction is on, and the program demands that no uncorrected error was counted).
- For cuBLAS: the inequality of (c), and the sign at line 741. **For the computation checked** both are tested, with the results stated in (d), and nothing beyond these checks is assumed. For a new computation the checks must be repeated, or the two statements must be assumed.
- The correctness of the tools of the checks: the checking scripts, Arb and FLINT, and the machines they ran on.

The full list is in [ASSUMPTIONS.md](ASSUMPTIONS.md).
