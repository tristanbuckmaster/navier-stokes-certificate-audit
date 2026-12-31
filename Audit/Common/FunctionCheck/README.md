# The check of the library functions: its error bounds in Lean

The script `functions_checked.py` tests values that a graphics card returned for `exp`, `log`, `sin`, `hypot` and other functions. It forms references itself, from `+`, `-`, `*`, `/`, `sqrt` and `fma`, each rounded once, and computes a number `v` for each value. If `v` is at most a limit, the value passes. This folder proves that a passed value has the error that the script says.

**State: all 18 rows are proved** (a row is one function, or a pair of functions with one test). `All.lean` joins them. What still rests on reading or on assumptions is listed below.

## Summary

For every function that the script `functions_checked.py` tests, the error bound of a passed value is proved in Lean: `exp`, `cosh`, `log`, `log1p`, `log2`, `pow`, `sin`, `cos`, `tan`, `acos`, `asin`, `atan2` and the angle of a complex number, `hypot` and the modulus, and the complex exponential, sine, cosine, square root, product, quotient and reciprocal. The theorems say that a value which passes with the limit for `k u` (`u = 2^-53`, `k ≥ 1`) has a relative error of at most `k u`. For the complex sine and cosine the error is measured against `cosh b`, where `b` is the imaginary part of the argument, or against `9 u cosh b + 20 u |value|` in the second form of the test. For `log2` the absolute error is at most `1 + 2^-20`. At one line of the program (`holds/covers.py:211`) a complex sine or cosine that is not finite is accepted without a comparison if the imaginary part of the argument is above 700 in size; nothing is claimed of such a value. Near 0 a modulus, a product or a quotient by a real number may instead pass by a fixed small loss, and the theorems state this case separately. No bound of this list rests on a proof by hand alone. One exceptional case is excluded by an argument by hand: a starting value for the logarithm in `pow` that is not finite, or so large (beyond about `10^9`) that its conversion to a 32-bit integer is out of range. The script then does not let the entry pass. The theorems speak of Lean definitions of the script's kernel. That these definitions agree with the text of the kernel was established by reading, not by a proof. The theorems also assume that each basic operation of the graphics card is rounded once, as the IEEE 754 standard prescribes, and that the compiled kernel performs the operations of its text.

## What is proved

Write `u = 2^-53`, `η = 2^-1074`.

**Pairs of doubles** (`Pairs.lean`). A pair `(h, l)` stands for `h + l`.

| operation | error at most |
|---|---|
| sum | `4 u² (\|a\| + \|b\|)`, also if the terms cancel, and near 0 |
| product | `8 u² \|ab\| + 2 η` |
| root | `10 u² √a`, for `2^-900 ≤ a.h ≤ 2^1000` |
| polynomial (Horner) | `K u² \|g_0\|`, with conditions on the coefficients, the argument and `K` |

**Theorem E** (`Exp.lean`, `theoremE`). Let `x` be a pair with `|x.h| ≤ 746`, and let the kernel return `k` and `m`. Then `|1 + m - e^x 2^-k| ≤ 2^-96`. If `k = 0`, then `|m - (e^x - 1)| ≤ 2^-95 |e^x - 1| + 2 η`. The three stored parts of `ln 2` add up to it within `2^-138`.

**Theorem SC** (`SinCos.lean`, `theoremSC`). Let `x` be a double with `|x| ≤ 2^20` for which the kernel returns pairs `S` and `C`. Then `S` differs from `sin x` by at most `2^-100 |sin x| + 2^-130`, and also by at most `2^-68 |sin x|`. The same holds for `C` and `cos x`. The four stored parts of `π/2` add up to it within `2^-152`.

**Claim (V)** (the files `Rows...lean`, joined in `All.lean`). If the entry passes with the limit `lim ≤ 2^-45`, then `v ≤ lim`, and the relative error of the value is at most `v (1 + 2^-30) + 2^-64`. The script's limit for a need of `k u` is `min(k u (1 - 2^-10), 2^-45)`, formed in doubles. `limitOf_spec` and `need_of_limit` show that for every double `k ≥ 1` a passed value then has a relative error of at most `k u`.

| function | theorem in `All.lean` | error `≤ k u` |
|---|---|---|
| `exp` | `rowExp` | `exp_need` |
| `cosh` | `rowCosh` | `cosh_need` |
| `log` | `rowLog` | `log_need` |
| `log2` | `rowLog2` (absolute error at most `1 + 2^-20`; there is no `k`) | |
| `sin` | `rowSin` | `sin_need` |
| `cos` | `rowCos` | `cos_need` |
| `tan` | `rowTan` | `tan_need` |
| `abs` of a complex number, `hypot` | `rowModulus` | `modulus_need` |
| `log1p` | `rowLog1p` | `log1p_need` |
| `pow` (for every guess of the logarithm) | `rowPow` | `pow_need` |
| `atan2`, `angle` | `rowAngle` | `angle_need` |
| `acos` | `rowAcos` | `acos_need` |
| `asin` | `rowAsin` | `asin_need` |
| complex `exp` | `rowCexp` | `cexp_need` |
| complex `sin`, `cos` | `rowCsin` (against `cosh b`) | `csin_need`; `csin_need_alt` for the test `9u cosh b + 20u \|value\|`; `csin_line211` for what `holds/covers.py:211` gets |
| complex `sqrt` | `rowCsqrt` | `csqrt_need` |
| complex product | `rowCmul` | `cmul_need`; `cmul_need_loss` for a pass by the loss |
| complex quotient, `1/c` | `rowCdiv` | `cdiv_need`; `cdiv_need_loss` for a pass by the loss |

The rows also say when a value that is not finite is accepted: the argument is not finite or outside the domain, or the true value is at least `2^1024 (1 - 2^-40)`, or it is a pole. `rowModulus` also covers a pass by the fixed loss near 0: then `|y - ρ| ≤ loss · η`, for a loss of 0 or from 1 to 16 units. For the complex product and quotient the loss is 0, 1/2 or 1 unit in each part, up to a factor `1 + 2^-100`, besides an error of at most `k u` relative.

For a value that is not finite, the rows claim less in three points. With the test of `holds/covers.py:211`, `rowCsin` says of an accepted value only that it is not finite and that the true part is as large as above *or* `|b| > 700`. `csin_line211` states what is left: an entry that passes or is accepted has the bound *if the argument and the value are finite*. This is the assumption that `Audit/holds/covers.lean` makes for this line (`torch.ccos`, `torch.csin`). In complex `exp`, `sin`, `cos`, product and quotient, "at least `2^1024 (1 - 2^-40)`" is said of a part after `2^-64` times the size in the denominator of `v` is added to it. If an argument is not finite, the rows say little or nothing: the kernel then accepts by the rules of the design, and these are not theorems.

These theorems hold for every rounded arithmetic `M` of the audit. They have no other hypothesis than the limits above. The model has an instance (`arith_exists`), so they are not empty for want of an `M`. `All.lean` prints their axioms: only the three usual ones of Lean (`propext`, `Classical.choice`, `Quot.sound`).

**No row is empty.** The hypotheses are only that the limits lie in `[0, 2^-45]`, that the loss is one of the script's, and that the sign bits fit the numbers; `All.lean` has an instance of each. That entries really pass was computed, not proved: the kernel text, compiled for the processor, gave the code `pass` at an ordinary argument for every function (for instance `exp 1.5`, `(1+2i)/(3-i)`), the code for the loss for modulus, product and quotient, and the code for a value that is not finite for each function.

## What is not proved in Lean

- The case of `pow` with a guess `y0` beyond about `10^9`, or one that is not finite: there the conversion `(int)kd` of the card differs from the Lean definition. By hand: on the card `k` is then an end of the range of `int` (or, for a guess that is not a number, some number), so `x 2^-k` is not in `[1/2, 2]`, or the logarithm is not a number. In both cases the entry stays unsettled. The script's own guess is a library value of `log`, of size at most 746.
- What follows under "What rests on reading" and "Not in the model".

## What rests on reading

- **The Lean definitions in `Kernel.lean` say the same as the C text of the kernel.** They were translated by reading. A second reader compared them with the text, formula by formula, and found no difference. After all rows were proved, another reader went through all cases of `fc_eval` and all functions they call once more, with the same result. The two rules changed on 31 December 2026 (`o_log2`, and the first line of `o_csin` with the flag `alt`) were put into Lean after these readings; a second reader compared them with the C text and found no difference. Nothing in Lean compares the two.
- The 103 stored constants (parts of `ln 2` and `π/2`, coefficients) stand in Lean as a whole number times a power of two. They were compared twice with the numbers that the script's own code computes: all 103 are equal, as exact fractions.
- The rounded arithmetic of the card is the model of this audit (`ArithModel`; `Audit/Common/Assumptions.md`, sections 1 and 2). `rint` gives the nearest whole number, a tie to the even one. The exponent taken from the bits of `v` is the `e` with `2^e ≤ |v| < 2^(e+1)`.
- `limitOf` is the script's `limit(k)`, which the processor computes. It is taken to round as the card does.

Not in the model: loading and counting of the entries, the comparison of equal bits for real operations, the recorder and the other Python code. `Statements.md` has the full list.

## Where the statements differ from the design

- The root of a pair has an upper limit, `a.h ≤ 2^1000`. Without one, the square of the rounded root can overflow. The kernel takes such roots only of `(1-x)(1+x) ≤ 1`.
- The product of pairs has an absolute error `2 η`. For `tan` this is not small beside `|x| < 2^-1000`, and the design does not mention it. The claim still holds, because the kernel then returns exactly `x` and `1` for sine and cosine. The row is proved with this.
- The limit is rounded, so it can lie above `k u (1 - 2^-10)` by a factor `1 + u`. This is harmless and proved.
- Complex product and quotient, value not finite: the design says that the true part is at least `2^1024` "up to a few u". It gives no argument for the case that the two products in this part cancel. The statements therefore add `2^-64 |a||b|` to the part (`2^-64 |a/b|` for the quotient).
- For the complex root the design scales in one step; the kernel, and so the Lean definition, scales the argument in two. The row is proved with the small loss that this can cause.
- For `asin` the kernel has no test of the signs. The limits on `|y|` and the tests on sine and cosine exclude a difference of `2π`.
- Some constants inside the proofs of Theorems E and SC differ from the design. The claimed bounds are the same.

## Files

| file | content |
|---|---|
| `Pairs.lean` | pairs of doubles and their error bounds |
| `Kernel.lean` | constants and kernel as Lean definitions; all statements |
| `Exp.lean`, `SinCos.lean` | Theorems E and SC |
| `Rows.lean` | the rows `exp`, `cosh`, `log`, `log2`, `sin`, `cos`, `tan`, modulus, with Theorems E and SC as hypotheses; helper lemmas |
| `RowsReal.lean` | `log1p`, `pow` |
| `RowsAngle.lean` | `atan2` and `angle`, `acos`, `asin` |
| `RowsComplexFun.lean` | complex `exp`, `sin` and `cos`, `sqrt` |
| `RowsComplexAlg.lean` | complex product; quotient and `1/c` |
| `All.lean` | the parts joined: the same rows without these hypotheses, and the limit |
| `Statements.md` | the plan for the parts, and what is not in the model |
