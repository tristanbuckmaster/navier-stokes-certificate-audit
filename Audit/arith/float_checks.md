# arith/float_checks.py

This file tries on a few numbers whether the processor, the card and the libraries round as the audit assumes.
**This is evidence, not proof.** The facts are standing assumptions (`Audit/Common/Assumptions.md`), and a page may not name a test of this file as their supplier. This page says what a pass means, because many pages mention these tests, and `Audit/cells/block_leaves.md` states a conclusion through `host`.
η = 2⁻¹⁰⁷⁴ is the smallest double > 0.
Written and read a second time on 29 December 2026; by hand, not in Lean.

**The five results.** `_results` forms them, and `_compare` demands the expected bits, so NaN or a zero with the wrong sign fails.

| | computed | expected | what a wrong result would show |
|---|---|---|---|
| 1 | 1 + 2⁻⁵³ | 1 | rounding upwards, or a tie not to the even number |
| 2 | 1 + 3·2⁻⁵³ | 1 + 2⁻⁵¹ | rounding downwards or towards 0 |
| 3 | 2⁻¹⁰²² · 2⁻¹⁰ | 2⁻¹⁰³² | very small results are replaced by 0 |
| 4 | (1 + 2⁻³⁰)² − (1 + 2⁻²⁹) | 0 | the product is not rounded before the difference; the exact value is 2⁻⁶⁰ |
| 5 | 2⁻¹⁰³² · 2¹⁰ | 2⁻¹⁰²² | very small factors are read as 0 |

The nine stored operands and the five expected numbers were compared with these values in exact fractions; they agree.

## `host` (lines 146-164)

**Assumes.** Nothing that is not tested. A stored bit pattern is the double that it names. *Specification: Python `struct`.*

**Concludes.** Output: a record "passed" with the number of tests, 3039. No other output; the precision of the Arb balls is set back (`arith/precision.py:8-15`). If the call returns, the following was true in this process, for the calling thread, at this moment:
1. The five results are right for doubles of Python, for NumPy arrays with one entry, and for PyTorch arrays with one entry on the processor.
2. In Python 2⁻¹⁰²²/2 = 2⁻¹⁰²³, 2⁻¹⁰²³·2 = 2⁻¹⁰²², η + η = 2η and η·1 = η, without loss (`gradual_underflow`).
3. `frexp` of PyTorch on the processor gives the exponent 0 for +∞.
4. For 3000 fractions q, always the same ones, the midpoint of the Arb ball for q with 300 bits becomes the double nearest to q. By an own computation of these fractions, |q| lies between 2⁻³⁰³ and 2³⁰¹. So nothing is tried near 0 or near the largest double.
5. The long double of NumPy has 64 binary digits and the largest exponent of the 80-bit format (as NumPy reports them), and (1 + 2⁻⁶³) − 1 = 2⁻⁶³ in it.
6. For Arb matrices with 100 bits, real and complex: `inv`, `solve`, and `solve` with the option "precond" enclose the exact result for the matrix with rows (2, 1), (1, 1). All three raise an error for three matrices: the singular one with rows (1, 2), (2, 4); the same with the ball 4 ± 10⁻³ in place of 4; and one with an entry "not a number". (`_singular_solves`.)

If a test fails, `require` raises an error and nothing is returned.

*Not concluded:*
- Nothing about quotients other than the one in 2, about roots, upward rounding, fused operations, overflow or other functions.
- In 1 the product and the difference are two separate calls. So result 4 says there only that each call returns a rounded double. It does not say that NumPy or PyTorch merge nothing *inside* one call, such as a matrix product.
- In 6 nothing is said about the width of the balls: a ball with infinite radius contains every number and would pass.
- Long arrays may be treated by other instructions of the processor than arrays with one entry. They are not tried.

**Computes.** The table above and the numbers in the list.

**Why.** Each test is an equality of bits, an equality of numbers, a question to an Arb ball, or the demand that an error is raised. NaN makes the first two false. The count: 5 + 1 + 5 + 5 + 1 + 3000 + 2 + 20. No page may use more than the six points above.

**Used by.** `driver/worker.py:256`, before each unit and each merge (`:370, 388`), demanded at `:260-261`; `driver/arithmetic.py:20`; `cells/block_leaves.py:726`, in each process that makes leaves. As evidence beside a standing assumption: `Audit/Common/Assumptions.md`, sections 1, 2, 5 and 8 (L3, L11). Test 6 belongs in the same way to L16, on which `cells/cell_geometry.py` and `plane/check_bernstein.py:103` rely; the second one uses the option "precond".

**Open.** Nothing.

## `card` (lines 167-178)

**Assumes.** The kernel of the test is translated from its text with `-fmad=false`. *Contract of `compile_source`, `Audit/arith/build.md`.* The translation is for the kind of the current card, which is card 0 also when another card is tested. If the cards were of different kinds, the driver would translate the intermediate text for the others, or the start would fail (`Audit/arith/build.md`, `compile_source`, Why).

**Concludes.** Output: a record "passed" with the number of tests, 11. If the call returns, the following was true on the card with this number:
1. The five results are right in a kernel of the program itself. There the operations are written with plain signs, and the product and the difference of result 4 stand in one expression. So in this kernel they were not merged.
2. The five results are right for PyTorch arrays with one entry on this card.
3. `frexp` of PyTorch on this card gives the exponent 0 for +∞.

If the kernel cannot be started, its status is not 0 and the call stops (:173).

*Not concluded:* nothing about other kernels, not even about their translation: each is a library of its own. Nothing about fused operations, rounding upwards or downwards, quotients, roots and matrix products. For point 2 the same remark on result 4 holds as under `host`.

**Computes.** The table above, once in a kernel with one thread and once with PyTorch.

**Why.** The operands reach the kernel through memory, so the compiler cannot work out the results beforehand. The array for the results begins with zeros, and the first expected result is 1, so an array that was never filled fails.

**Used by.** `driver/worker.py:231`, for each card of a unit, in a process of its own before the unit (`:257, 370`), demanded at `:260-261`, not before a merge (`:388`); `driver/arithmetic.py:21`.

**Open.** Nothing.

## Other functions

| function | lines | kind | one line |
|---|---|---|---|
| `_bits`, `_double` | 21-22, 25-26 | parts of `host` and `card` | a double as 64 bits, and back; exact |
| `rounding_probe`, `run_rounding_probe` | 43-50, 51-63 | parts of `card` | the kernel for the five results, and its start with two copies |
| `_results`, `_compare` | 67-70, 73-80 | parts of `host` and `card` | the five results; the demand on their bits |
| `gradual_underflow` | 83-86 | part of `host` | point 2; the function of the same name in `checks/underflow.py` makes the same four tests |
| `_frexp_of_infinity` | 89-93 | part of `host` and `card` | point 3 |
| `_arb_midpoint_nearest`, `_long_double` | 96-107, 110-117 | parts of `host` | points 4 and 5 |
| `_raises`, `_singular_solves` | 120-125, 128-143 | parts of `host` | point 6; the errors that count are division by zero and a wrong value |
