# The library functions of the card, checked value by value

The exponential, logarithm, sine and similar functions of CUDA have no guaranteed error bound, and the complex products, quotients and roots are formed by routines of PyTorch. `functions_checked.py` computes stages of a finished run again and tests every value that such a call returns against the need of the program line that makes it, using only operations that IEEE 754 rounds correctly. It compares what the stages store with the files of the run, bit by bit. The public explanation is `CUDA.md` at the top of this repository (section (b)); the proofs are in [DESIGN.md](DESIGN.md), and the error bounds of all 18 rows are theorems in Lean ([Audit/Common/FunctionCheck](../../Audit/Common/FunctionCheck/README.md)).

## Files

| file | what it is | SHA-256 |
|---|---|---|
| `functions_checked.py` | the script: the version that computed the stage `second_model`, with one checksum changed (below); the other stages ran with two earlier versions (last section) | `7eb3d4f93429615d1a05cf89e6c3290e6b42858d89c267662f33a109fa440475` |
| `cublas_checked.py` | its library (stored files, context, recorder): the file that ran beside it, with one comment changed (below) | `eed0135c927e2ec43de735b1ecce4a4ba61fb671117c7d7d70bf41e22bba39b7` |
| `DESIGN.md` | sections 1, 2 and 4 of the design note: the proofs | |
| `design_test.py`, `test_functions_checked.py` | tests without a card, unchanged | |
| `test_change.py` | test without a card of the two rules changed on 31 December 2026 (`DESIGN.md`, 2.2) | |
| `test_second_model.py` | test without a card of the stage `second_model`, and that nothing changed for the other stages | |
| `function_check_madeup.ipynb`, `make_notebook.py` | an earlier version of the script (see below) on made-up data, for one ordinary card, and the script that writes the notebook | |
| `made_up_run_T4.txt` | the final table of one run of that notebook, so also of the earlier version | |

**Two files here differ from those that ran.** `cublas_checked.py` differs in the words of one comment only (in `check_product`, "For comparison: …"). `functions_checked.py` demands that file by its checksum, so it differs in this checksum only. The files that ran have the SHA-256 `64a4f7b5090258072216bbaf694d7e2b71f31801805df145e4d31de0ff97a553` (`cublas_checked.py`) and `a56ef07d97f760439d5a20863adeca5d4cc0a514869c7c1485ac3dafcc2b309e` (`functions_checked.py`); the files here have those in the table. The notebook carries the same two changes.

`cublas_checked.py` here is an earlier version than [the one of the matrix products](../cublas/cublas_checked.py): for one thing, it has no test of the diagonal at line 741. The script demands this exact file by its checksum. The run of the function check does not ask for the test of the products (`--products no`, the default), so nothing on cuBLAS rests on this copy.

`make_notebook.py` differs from the file that wrote the notebook of `made_up_run_T4.txt` in two default folders and one sentence of the introductory text. The code cells of the notebook differ from those of then only in the comment and the checksum named above, and in the checksum that the notebook itself asks of its version of `functions_checked.py`.

**The notebook has an earlier version of `functions_checked.py`**, and `made_up_run_T4.txt` is a run of that version, made before the two changes named above; it prints the checksums of that time (`f94be44f…`, `64a4f7b5…`). In the notebook the version now has the SHA-256 `6b1d0ecd…`. It has the old rules for `log2` and for `holds/covers.py:211`, it does not have the stage `second_model`, and it does not know the operations `&`, `|`, `^`, `~` by all their names. `make_notebook.py` asks for that version by its checksum, so with the files of this folder it stops. The notebook has not been made or run with the present version.

Comments and messages of the scripts refer to two working notes that are not part of this repository: `CALLS_TORCH.md`, the library calls of the program line by line, and `CALLS_KERNELS_AND_PROCESSOR.md`, the calls inside the program's kernels and on the processor. Nothing here rests on them: the needs that the script applies stand in its section 4 (`TABLE`, `DEFAULT`), and what the check leaves out is listed under "What it does not show" below.

## What a pass rests on

1. **Claim (V)** of `DESIGN.md`: if the number v that the kernel forms is at most 2⁻⁴⁵, the relative error of the card's value is at most v(1 + 2⁻³⁰) + 2⁻⁶⁴. With it, the two reference functions (Theorems E and SC) and the table of section 2. All of this is [proved in Lean](../../Audit/Common/FunctionCheck/README.md) for Lean definitions of the kernel; that they say the same as the C text of the kernel rests on reading. By hand also: `pow` with a start value of the logarithm that is not finite, or beyond about 10⁹ (such an entry stays unsettled).
2. Addition, subtraction, multiplication, fused multiply-add, division and square root on the card round once, the compiler keeps the written order, and it merges nothing in the check's kernel (`-fmad=false`). The two exact steps are those of the program (`exact_arith.cuh`; contracts in `Audit/arith/kernels/exact_arith.lean`).
3. The need written in the script for each program line is what the page of that line needs. The script writes 3.1u and 5.1u where some pages say 3u and 5u, so the largest error printed for a line should also be compared with the figure of its page.
4. The recorder (a PyTorch dispatch mode) sees every call. An operation that it does not know counts as a problem.
5. The stored arrays of the recomputation have the same bits as those of the run. Only through this does the result reach the run.
6. The script and the machine are right.
7. Values of the complex sine and cosine at `holds/covers.py:211` that are not finite, with an imaginary part of the argument above 700 in size, are accepted without a comparison. This rests on the program not using them: it takes these values only for polar pieces, where the imaginary part is at most 5.5 ([covers.md](../../Audit/holds/covers.md), `Disc.cos_sin`; the design, 2.2).

Arb (through python-flint) recomputes, in each unit, the entry with the largest error and up to 200 others at each line. This tests the script; the proof does not use it.

## How to run it

    python3 -B functions_checked.py --selftest [--program PROGRAM]
    python3 -B functions_checked.py DATA WORK PROGRAM --stage NAME [--units FIRST:END] [--products yes|no] [--free yes|no]

The first needs one card, PyTorch, nvcc and Python 3.13. The second also needs the program (the folder `nsorbit`), its data and the stored results of a run (`WORK`), none of which is in this repository, and the library versions of that run. It reads these three and writes nothing there. `NAME` is one of `bounds_second_model`, `holds`, `cell_models`, `defect_projected`, `norms`, `defect`, `ranges`, `adjoint`, `second_model`.

Without a card:

    python3 -B design_test.py
    python3 -B test_functions_checked.py [folder of the program's kernels]
    python3 -B test_change.py [folder `nsorbit` of the program]
    python3 -B test_second_model.py FOLDER          (the folder that holds `nsorbit`)

All need mpmath, the first two also Python 3.13 (for `math.fma`), the last three also NumPy and clang++ or g++. Without the folder of the program `test_change.py` leaves out its part on `covers.py` and says so in its last line. All four passed on the files of this folder on 31 December 2026 with Python 3.11, NumPy 1.26.4 and `math.fma` replaced by a function that computes with fractions and rounds once, each with the folder of the program where it takes one. The verdict of the first is `ALL AS CLAIMED`, that of the others `ALL TESTS PASSED`. They do not test a card, nvcc, or what PyTorch hands to the recorder.

With made-up data, on any NVIDIA card: open `function_check_madeup.ipynb` in a notebook service with a graphics card and run all cells. It installs `python-flint`. It writes both scripts to disk, checks their sums, runs them on a small made-up program, and inserts wrong values, a changed stored number, an exception and a lack of memory. A wrapper, shown in the notebook, lets other versions through; a real job does not. `made_up_run_T4.txt` records a run on a Tesla T4 with all 18 items as wanted.

## How to read the output

For each program line and function there is one block:

- `file:line function [status]`, the number of calls and of values, the **largest error found** in units of u = 2⁻⁵³, and the **need**. Status `B`: the value enters a bound; `G` or `T`: see the table in the script; `U`: a function at a line that is not in the table (always a problem; a complex product or quotient at such a line is a problem in `second_model`, and in the other stages it has status `B` and must meet row L1 of `Audit/Common/Assumptions.md`); `S`: self-test. Only `B`, `U` and `S` decide.
- For `holds/covers.py:211` a line `DISCS WITHOUT A CLAIM` gives the number of values accepted by point 7 above. They are also counted in `not finite and accepted`.
- `REFUSED` lines list refused entries, the finite ones first, for complex sine and cosine with the reference value. At most 2000 finite and 200 other entries are kept; if some are left out, a line says how many are listed.
- `passed`, `not finite and accepted`, `by the loss of the page` (the fixed loss that a page allows near 0), `failed`, `not settled`, and `planted, refused`: a wrong value put into a copy must be refused.

The job ends with `FUNCTIONS CHECKED AND PASSED for stage ...` or `FUNCTIONS NOT SETTLED`, with the problems above it. `THIS IS NOT THE WHOLE STAGE` means that only some units were asked. A note `no call was seen at` names a listed line that was not reached. The part on plain operations, bit for bit, is apart from the verdict. Exit 0: passed; 1: not settled; 2: the check does not work on this machine.

## What it does not show

- Nothing on these functions for other data, another card or other versions.
- Nothing on the functions of NumPy, `math` and SciPy on the processor, or inside the program's own `.cu` kernels, or in any stage other than the nine named above. In `cell_suprema` (`cells/suprema.py`, lines 242 and 279) and `leaves` (`cells/columns.py`, line 344; `cells/cell_form.py`, line 1078) products of complex numbers with a factor 0, 1/2, 1, 2 or i enter bounds; they are exact by the usual formula. Otherwise the library functions of the card give only proposals, scales and tests in `leaves`, `tree_parts`, `trees` and `assembly`.
- The values of the original run were not kept. Equal stored arrays do not prove that every intermediate value was equal.
- Nothing on matrix products (see [../cublas](../cublas/README.md) and [../cublas_arb](../cublas_arb/README.md)).

## Result for the certified run

The nine stages `bounds_second_model`, `holds`, `cell_models`, `defect_projected`, `norms`, `defect`, `ranges`, `adjoint` and `second_model` were recomputed, 222 work units in all. (A work unit is a part of a stage that the program computes and stores separately.) The test covers the mathematical functions and also the complex products and quotients that are formed entry by entry.

Result: all 222 work units passed. At the lines whose values enter a bound, 23,130,175,184,996 values were returned. Every finite value is within the error that its line allows. The recomputed arrays and summaries agree bit for bit with those of the computation in every work unit.

| stage | work units passed | calls | values at lines that enter a bound | outside the allowed error | not finite, accepted only by the rule for line 211 (see below) |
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

A complex value counts as one. In 24 of the 72 units of `defect`, and in `ranges`, no such function is called on the card; there the test consists of the comparison of the stored results.

The largest errors, in multiples of u and rounded upward. "Smallest allowed" is the strictest limit among the lines that call the function; many lines allow more.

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

The remaining 1,707,602 values are binary logarithms, for which only an absolute error of about 1 matters. For complex products the largest error is recorded over all factors together; products with a real factor were tested against their smaller limit, but their largest error is not recorded separately.

**Two rules were changed after a first run.** In 10 of the 91 units of `cell_models` the first run refused values, for two reasons. The rule for `log2` left no room for the rounding of a result at a power of two (7 values, such as −51.00000000000001 for log₂ 2⁻⁵¹). And the complex sine and cosine at line 211 of `holds/covers.py` returned values that are not finite for arguments with a very large imaginary part. The rule for `log2` now leaves a room of 2⁻²⁰. At that one line a value that is not finite is now accepted if the imaginary part of the argument exceeds 700 in absolute value. The 10 units were computed again and passed. The other 81 units of `cell_models` and the units of the seven other stages had passed under the stricter rules.

**Values without a claim.** Under the second rule 739,812 values of the complex cosine and 739,812 of the complex sine were accepted without a comparison. In the first run the reference showed for 40,100 of each that the true value is too large for a double. For 699,616 of each the argument was outside the range of the reference. For 96 of each the reference showed that the true value is within the range of a double, so the result should have been finite. This does no harm. Such a value becomes the centre of a disc whose radius is then not finite either, and such a disc asserts nothing ([holds/covers](../../Audit/holds/covers.md), `Disc.cos_sin`). Moreover, the program uses the sine and cosine of this line only for pieces in polar coordinates and discards the others. That a disc with a radius that is not finite asserts nothing is shown on the page, not in Lean.

Another 6,867,119 values that are not finite were accepted by the general rule: an argument was not finite, the argument was a pole, or the true value is too large for a double. Of these, 6,854,878 belong to `cell_models`, 12,011 to `holds` and 230 to `defect_projected`.

**Second reference.** 1,043,436 entries were computed again on the processor in ball arithmetic. The error found on the card and the one found there differ by at most 2.1·10⁻¹² u.

**The stage `second_model`.** It has one work unit. All its values that enter a bound are moduli of complex numbers at line 107 of `orbit/suprema.py`: 14,969,051,904 values in 64,326 calls. The largest error found is 2.192u; the line allows a relative error of 10⁻¹⁰, about 9.0·10⁵u. The stage stores eight numbers and no arrays; all eight are equal to those of the run.

**Which version of the script made these results.** The versions differ as follows; the tests of the values are otherwise the same.

| version (SHA-256) | work units that count | difference |
|---|---|---|
| `c269ed126faf4ede3d6a11338ebfc9953a0697d641bf78191e60d2263b9472f3` | 211: all units of the first eight stages but ten of `cell_models` | the stricter rules for `log2` and `holds/covers.py:211` |
| `84d743846af3ebef93bab8935905d998988c8154503c61451c89bd6c0e1fc2d9` | ten of `cell_models` | the present two rules |
| `a56ef07d97f760439d5a20863adeca5d4cc0a514869c7c1485ac3dafcc2b309e` (the file here, but for the checksum named above) | `second_model` | the stage `second_model` added; for the other eight stages nothing is changed |
