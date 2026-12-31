# defect/reader_check.py

A field (the state, a tangent, a force, …) is stored in a folder of `orbit/fields` as coefficients of products of spline functions in t ∈ [0, 1] and x ∈ [−1, 1]. The computations use only the half 0 ≤ x ≤ 1; the values for −x follow from a symmetry. `half_domain` (`data/read.py:343-355`) makes the coefficients for this half.
This file makes them a second time with its own program and compares. It returns only numbers of coefficients. The stage `reader_check` (`driver/stages.py:73`) runs it for each field, and `final.py:155-162` demands that it passed.
**What it can find:** slips in one of the two programs. **What it cannot find:** an error in the rule itself, because both programs use the same rule and the same table of signs.
Nothing is rounded, except for the point under `_mirror`. A failed test ends the unit (`driver/worker.py:401-409`), and nothing of it is used.

## Notation (used by all sections)

- *Scalar:* one row of the list of a field: a key (j₁, j₂), a name (such as u_r), exponents, the spaces in t and x, and a piece of the arrays (row i, column j, complex value v).
- *Space in x:* breaks x₀ < … < x_N, symmetric about 0; numbers ν = `nl` and p. The functions are numbered with step s = p − 1. The number c·s + a with 0 ≤ a < ν is the function "derivative of order a at the break x_c"; with ν ≤ a < s it is the inner function a − ν of the interval c.
- *Mirror rule.* x → −x takes the function "derivative a at x_c" to (−1)^a times the one at x_(N−c), and the inner function k of the interval c to (−1)^k times the inner function k of the interval N−1−c. A stored scalar with the key (j₁, j₂) stands also for the scalar with the key (j₂, j₁). Its coefficients are ε·(−1)^(k_x)·conj v at the mirrored functions, with ε = 1 for u_r and the pressure, ε = −1 for the others. *That the files mean this field is on the page of `data/read.py`, section `_half_families`, conclusions 2 and 3; the rule for the functions is on the page of `orbit/bases.py`, `hermite_exact`.*

## `_mirror` (lines 35-42)

**Assumes.**
- p ≥ 2 and the columns are numbers of functions of the space. *Test: `data/read.py:147-149, 400-402`, run for the same field at :86. It runs after this function; if it fails, the unit fails.*
- NumPy's power (−1)^a of a double with whole numbers a is exactly 1 or −1. *Specification: `Audit/Common/Assumptions.md`, section 8, L8; source of NumPy 2.5.5 with Intel's SVML, and of the GNU C library; a trial on the processor model and with the versions of the certified run agrees (`Audit/Common/Sources.md`, L8).* The same operation stands at `data/read.py:360` (section `_alternating` on that page). So a small error there would give the same numbers in both programs and would not be found here.

**Concludes.** Two arrays: for each column c·s + a the number of the mirrored function, (N−c)·s + a if a < ν, else (N−1−c)·s + a; and the sign (−1)^a, or (−1)^(a−ν). No argument is changed.

**Computes.** Quotient and remainder of whole numbers, then these formulas.

**Why.** By reading.

**Used by.** `read_right_halves` (:67).

**Open.** Nothing.

## `read_right_halves` (lines 45-69)

**Assumes.**
- The folder has the list of scalars and three arrays of the same length; each scalar has eleven members in the order (j₁, j₂, name, e₀, e₁, k_x, k_q, space in t, space in x, start, count). *Test: `data/read.py:188-199, 219-223, 231`, in `half_domain`, for the same files.*
- The mesh in x is symmetric, so that the break in the middle is 0. *Test: `data/read.py:167-172`, the same.*
- Each number is written as a hexadecimal text. *Test: `data/exact.py:14-17`, the same.* Then reading it is exact.

These tests run in `compare_field` after this function. If one fails, the unit fails.

**Concludes.** One output: a dictionary. Its keys are (name, exponents, powers, space in t, right half of the space in x). For each it has a list of pieces (j₁, j₂, rows, columns, values):
- the stored coefficients whose function in x belongs to the half x ≥ 0, that is, columns from the function "derivative 0 at x = 0" on, counted from there;
- if j₁ ≠ j₂ and j₁ + j₂ ≠ 0, also the mirrored ones: key (j₂, j₁), from the columns that belong to the half x ≤ 0, by the mirror rule. The functions at x = 0 occur in both.
- If the space in x consists of constants, the stored coefficients as they are.

The scales of the breaks do not enter the key if ν ≤ 1. They enter a function only as a power whose exponent is the order of the derivative (`orbit/bases.py:198-204`), and only the order 0 occurs then.
**Not looked at:** for j₁ = j₂ or j₁ + j₂ = 0 the stored coefficients on the half x < 0. Neither program compares them with those on the right.

**Computes.** Copies, and products of complex numbers with ±1. These are exact for finite values, up to the sign of a zero.

**Why.** By reading.

**Used by.** `compare_field` (:84).

**Open.** Nothing.

## `_sorted` (lines 72-78)

Exact. It joins a list of pieces (j₁, j₂, i, j, v), drops the entries with v = 0, adds +0 to the values, so that a part −0 becomes +0, and sorts by (j₁, j₂, i, j). "Not a number" is kept. *Assumption:* the list has at least one piece. *Callers:* :83 and :91, where each group was made with at least one piece. They use only this direction: if the sorted arrays of two lists are the same, the lists have the same nonzero entries, each equally often. This always holds. The converse needs that no (j₁, j₂, i, j) occurs twice. `half_domain` tests that inside one of its families (`data/read.py:277, 309`), but a group here can join two families that differ only in scales with ν ≤ 1. Then equal data could be sorted differently and the test could fail. It cannot pass wrongly.

## `compare_field` (lines 81-99)

**Assumes.** `root` is the folder of the data, `name` a field in it. *Caller: `run` (:111) with `units`.*

**Concludes.** One output, the number of nonzero coefficients on the right half. If the call returns, then:
1. *`half_domain` has run for this field without a failed test.* So all its tests hold for the field: the breaks in t increase from 0 to 1, those in x are symmetric, increase and end at 1, all scales are > 0, and so on (`data/read.py:143-173, 181-204, 219-223, 231, 239, 276-341, 376-439`). Other pages use this (`holds/enclosures.py`, `data/format.py`).
2. Both programs find the same groups of scalars that have a nonzero coefficient. In each group the keys, rows and columns are the same, and the real and imaginary parts are the same bits, after −0 was turned into +0.

The additional decay is 0 here (:86). It enters only the tests of the exponents at t = 1 (`data/read.py:429-433`), so for the fields that are read with 1 or 2 elsewhere, the stricter test runs there.

**Computes.** Comparison of integers, and of doubles as 64-bit patterns.

**Why.** By reading.

**Used by.** `run` (:111).

**Open.** Nothing.

## `units` (lines 104-107)

Exact. The names of the fields: "state", "surrogate", and tangent, force, generator, adjoint with the numbers 01, …, k in two digits; together 4k + 2. *Assumption:* k is the number of fields of each sort. *Data check: `checks/clauses.py:344-349`: k = 48.* *Callers:* `merge` (:115) and the plan of the stage (`driver/stages.py:73`). The callers use that every field on which an estimate rests is in the list.

## `merge` (lines 114-116)

Exact. It reads the stored number of each unit and returns their count, their sum, and "passed". A unit without a stored result stops with an error. A unit stores its result only if `compare_field` returned. So "passed" means conclusions 1 and 2 of `compare_field` for all 4k + 2 fields. *Assumption:* the stored files are those of this run. *Test: `driver/worker.py:390-391`.* *Used by* `final.py:155-162`; the numbers are not used.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_space` | 19-27 | part | breaks, ν, p and scales of a space, from hexadecimal text; for x only the right half; nothing for constants; in `read_right_halves` |
| `_label` | 30-32 | part | the space as a key, without the scales if ν = 1; in `read_right_halves` |
| `run` | 110-111 | glue | calls `compare_field` for one field and stores the number |
