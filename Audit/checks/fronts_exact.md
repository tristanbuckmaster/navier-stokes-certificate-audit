# checks/fronts_exact.py

The program eliminates a large Hermitian matrix in many steps. The matrix of one step is called a *front*. This file takes stored copies of a few small fronts and tests in whole numbers, without rounding, the inequality that `elimination/factor.py` claims for every front.
**This is evidence on a sample. No estimate rests on it, and it may not be named as a supplier.** Fronts are stored only if they have pivots, have order at most 2600 and take the route for small fronts (`elimination/numeric.py:319`, `:337-338`). From each unit of the elimination there are at most two with a negative pivot, and at most two without one, whose number is divisible by 11 (`elimination/block.py:26-27`, `:164-169`).
The results go to `checks/fronts_stage.py`, which stops the run if a tested front fails.

## `dyadic` (lines 31-41)

Exact. For an array of doubles x it returns two arrays of 64-bit whole numbers m, e with x = m·2^e and |m| < 2⁵³, entry by entry. For x = 0 it returns m = 0 and the placeholder e = 2²⁰. *Assumptions.* The entries are 64-bit doubles and finite: test at lines 33-34, which fails for "not a number", for ±∞ and for every other format. The functions of NumPy that split a double into fraction and exponent, and put it together again, are exact, also below 2⁻¹⁰²² (*specification: for the splitting `Audit/Common/Assumptions.md`, section 8, N6; for putting together (`ldexp`) the C standard and NumPy, not in that list*); lines 37-38 test the result against x, entry by entry. An empty array is allowed. The only caller, `DyadicSum.add` (line 58), uses the equality. Open: nothing.

## `check_front` (lines 89-195)

Notation. The file holds pairs of matrices (high and low part); a pair stands for the exact sum of its two parts. A is the front before the step, of order n; e are whole exponents, one for each row; F is the n × k factor; "neg" is a set of columns; S is what is left, of order n − k. T is the diagonal matrix with entries 2^(−e_i), and Σ the diagonal matrix with −1 in the columns of "neg" and 1 in the others.

**Assumes.**
- The members are there, 0 < k ≤ n, all orders fit together, the block width is positive, the exponents are whole numbers, the columns in "neg" are distinct and lie among the pivots, all parts are real or all are complex. *Tests: lines 91, 94-95, 103-114.*
- All entries that are read are finite doubles. *Test: line 33.* Read are the lower triangles of A and S with the diagonal, and of column j of F the rows from the first row of its block downwards (lines 121-124). What stands elsewhere has no influence.
- e_i + e_j does not leave the range of 64-bit whole numbers. *Caller: the exponents are stored with 32 bits (`arith/front.py:100-102`, `elimination/factor.py:1196-1200`, `:1237-1244`; written at `elimination/block.py:175`).*
- Sums, products and shifts of whole numbers of any length are exact. *Specification: `Audit/Common/Assumptions.md`, section 6 for Python; section 8, N6 for the four matrix products of FLINT.* The product is also compared with a direct computation on one random vector (lines 153-164). A wrong product passes this with probability at most 2⁻⁶⁴.

It is *not* assumed that F, S and e come from a correct elimination. That they are the arrays of the run is the matter of `elimination/numeric.py:319`, `:338` and `elimination/block.py:170-177`.

**Concludes.** One output, a table; no argument is changed. Read A and S as Hermitian matrices given by their lower triangles, with the real parts of their diagonals, and F with 0 above the first row of each block.

If the entry `dominant` is true, then exactly, for all vectors y with parts y_P (first k entries) and y_R (the rest):

y\*(TAT)y = y\*FΣF\*y + y_R\*S y_R + y\*Dy, with y\*Dy ≥ 0, and y\*Dy > 0 if y_P ≠ 0.

So A has at most as many negative directions as S has, plus the number of columns in "neg". If the entry is false, nothing is claimed.

The other entries: n, k, the number of columns in "neg", real or complex, the stored shift δ and the number of binary digits G are copies or exact. The shift is recorded only; the test does not use it. Four numbers (smallest margin and largest sum of a row, for pivot rows and for the others) are rounded and serve only the record. A margin above 0 can be recorded as 0.

All branches are covered: real and complex, k = n (then S is empty and two of the four numbers are missing), and an empty set "neg".

If a test fails or any error occurs, also a number too large for a double in the record, there is no table. `check_file` then counts the front as failed, and `checks/fronts_stage.py:58` stops the run.

**Computes.** D = TAT − FΣF\* − (0 ⊕ S), and for each row i the margin D_ii − Σ_(j≠i) (|Re D_ij| + |Im D_ij|). `dominant` means: the margin is > 0 for i < k and ≥ 0 for i ≥ k. Steps, all in whole numbers:
- all entries of F are written as whole multiples of 2^(−g), those of TAT and S as whole multiples of 2^(−G), with G ≥ 2g; g and G are taken from the smallest exponent that `dyadic` gives, so they serve all entries at once;
- real part of FΣF\*: F_r Σ F_rᵀ + F_i Σ F_iᵀ; imaginary part: F_i Σ F_rᵀ − F_r Σ F_iᵀ;
- the lower triangle of D, times 2^G; the imaginary part of its diagonal must be 0 (lines 173-174);
- the sum of a row of D is the sum over the row and the column of its lower triangle.

**Why.** D is Hermitian. For j ≠ i, 2|D_ij y_i y_j| ≤ |D_ij| (|y_i|² + |y_j|²), and |D_ij| ≤ |Re D_ij| + |Im D_ij|. Hence y\*Dy ≥ Σ_i margin_i |y_i|², which gives the two statements on D. On the space of all y with (F\*y)_j = 0 for j in "neg" and with y_R in a space where S ≥ 0, the whole form is ≥ 0. This space has codimension at most |neg| plus the number of negative directions of S.

**Used by.** `check_file` (line 202), called at `checks/fronts_stage.py:40`. The self-test calls it at `checks/selftest_stage.py:3542` with a front of its own.

**Open.** Nothing.

## `merge` (lines 209-230)

Exact. From the list of tables it forms one table. `dominant` is true exactly if every table in the list says so. *Assumption:* the list is not empty (test at line 212). The rest is for the record: numbers of fronts, of failed fronts and of fronts with negative columns, the largest order and the smallest margin, in total or for each block. The only caller, `checks/fronts_stage.py:56`, demands `dominant` (`:58`); `final.py:157-159` demands it again. What the function cannot see: whether a front is missing from the list. `checks/fronts_stage.py:30` takes the files that it finds; if stored arrays were deleted by hand before this stage, fewer fronts are tested and nothing fails. Since no claim uses the sample, this is not an open point. Open: nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_shift_left` | 44-45 | part of `DyadicSum.scaled` | m·2^s for whole s ≥ 0, exact; a negative s stops the program |
| `DyadicSum.__init__` | 54-55 | part of `check_front` | the empty sum |
| `DyadicSum.add` | 57-60 | part of `check_front` | adds an array times 2^s, with a whole s for each entry, as pairs (m, e + s) |
| `DyadicSum.finest` | 62-64 | part of `check_front` | a number G ≥ 0 such that 2^G times each term is whole, taken from the smallest exponent; zeros do not count |
| `DyadicSum.scaled` | 66-73 | part of `check_front` | 2^G times the sum, in whole numbers; G is at least the result of `finest` (lines 138-141) |
| `to_float` | 76-80 | glue | y/2^G as a double, for the record; for G ≥ 900 first cut down to a multiple of 2⁻⁹⁰⁰ |
| `_on_grid` | 83-86 | part of `check_front` | the entries of a whole matrix times a power of 2 |
| `check_front.component` | 116-119 | part of `check_front` | the real or the imaginary part; zeros as imaginary part of a real matrix |
| `check_file` | 198-206 | part of `check_front` | reads one file and calls `check_front`; every error, also a failed test, gives "not dominant" with the text of the error, so nothing of a failed call is used |
