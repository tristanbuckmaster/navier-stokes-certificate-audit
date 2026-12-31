# count/models_check.py

On each cell the velocity W, the vorticity Ω, the strain S and the gradient G = ∇Ω are replaced by polynomials, one set for each harmonic (n,l) (the *model* of the cell). This file tests, for the files that the matrices of the cells are made from: the fields are real, S is symmetric, the trace of G is exactly 0, all numbers are finite, the lists of harmonics fit together, and boxes and error bounds are the same in all files.
These tests are exact comparisons. Only the test of the trace uses rounded sums. A second part compares curl, gradient and frequency by a rough quadrature. That part is evidence and no statement rests on it.
The result is a mark "passed". The matrices of the cells are made only after it (`driver/stages.py:48-50`), and `final.py:805-807` demands it. The pages of `cells/` name these tests as suppliers.

**Notation.** d is the degree of the polynomials of a cell. The *budgets* are the error bounds that the cells pay for (`data/read.py:856-869`). A *folded* harmonic is one that the model of a cell leaves out and that is counted as error. a and m are as on the page `count/count.md`. u = 2⁻⁵³. RN is rounding to the nearest double. "Stops" means: `require` or Python raises an error; then the stage has no result, and the stages that need it do not start.

**What "verified" means here.** The stage `cell_models` writes a second table of budgets, called *verified*. It is a copy of the budgets, in which only e_W, e_Ω, e_S, e_G (of the cell and of its long part) are replaced by bounds that were computed (`models/stage.py:265-275`). So a test "verified ≤ used" says something for these four numbers only, and the same test was already made at `models/stage.py:243-246`. For e_b, e_X, x_D, e_a, the box, the folded harmonics, the list of harmonics and l_b it compares a number with its own copy. The real tests of e_b, e_X, x_D are at `models/stage.py:166-168, 176-177`.

## `bounded_by` (lines 41-52)

**Assumes.** Nothing about sizes. The arguments are nested tables of numbers, texts, truth values and "none". *Caller: `check_cell` (:126) gives the verified and the used budget of one cell; the other calls are its own (:44, :49).*

**Concludes.** One output, "true" or "false". Nothing is changed. If "true":
1. Both tables have the same names at every depth, and lists have equal length.
2. Each double x of the first table and the number y at the same place of the second satisfy 0 ≤ x ≤ y < 10¹⁰⁰.
3. All other entries (whole numbers, texts, truth values, "none") are equal. A whole number gets no test of its sign.
4. Under the names `ups`, `L`, `cls` nothing is compared, at any depth, except that both tables have the name or both lack it.

"Not a number" on either side gives "false", because every comparison with it is false. ∞ gives "false". An entry that is absent, or a comparison of a number with a text, raises an error. The empty table gives "true" with the empty table.

The caller makes up for item 4 at the top of the table: `ups` and `L` must be equal and `cls` absent or empty (:127-128). Deeper, in the *long part* of a cell (its harmonics with n ≠ 0 taken together), a number with such a name would not be compared. That is harmless: nobody reads one there (`cells/charges.py:138-145, 255, 282`).

**Computes.** Comparisons of doubles and whole numbers, which Python makes exactly. The limit is the double next to 10¹⁰⁰. It is larger than 10¹⁰⁰ by about 1.6·10⁸³, but the next smaller double is below 10¹⁰⁰, so item 2 holds as written for doubles y.

**Why.** Each case of the function is one of the items; by induction on the depth.

**Used by.** `check_cell` (:126).

**Open.** Nothing.

## `trace_free_exactly` (lines 66-71)

**Assumes.**
- G is an array 3 × 3 × … of complex doubles, and all entries are finite. *Test: `model_has_shape`, demanded at :138-139 in the same step. If it fails, the word "shape" is in the list of failures, and the answer of this function does not matter. With another type of number the call gives an answer of no meaning or stops.*
- NumPy forms each sum and difference with one rounding to the nearest double, in the order written. *Specification: IEEE 754, NumPy.*

No assumption about overflow or underflow is needed.

**Concludes.** One output, "true" or "false". Nothing is changed. For finite entries the answer is "true" exactly if G₁₁ + G₂₂ + G₃₃ = 0 as exact numbers, for the real part and for the imaginary part of every coefficient. The callers use only one direction: "true" implies trace 0. For an array without coefficients the answer is "true".

**Computes.** For real numbers g₁, g₂, g₃ (the parts of the three diagonal entries):
s = RN(g₁+g₂), t = RN(s−g₁), e = RN( RN(g₁ − RN(s−t)) + RN(g₂−t) ).
The answer is "true" if e = 0 and s = −g₃ everywhere.

**Why.** Let the answer be "true". Then s = −g₃ is finite. If t or a later number were infinite, e would be infinite or not a number, and the answer "false". So all are finite, and then e = g₁+g₂−s exactly (the known two-sum of Knuth; underflow does no harm to sums of doubles). Hence g₁+g₂ = s = −g₃.
Conversely, let g₁+g₂ = −g₃. Then s = −g₃ and t = g₂ without rounding, so s−t = g₁ and e = 0.

**Used by.** `check_cell` (:142). The suprema of the cells do not rest on it: `cells/suprema.py:187-193` makes its own test and takes the larger constant if it fails.

**Open.** Nothing.

## `check_cell` (lines 105-150)

**Assumes.**
- `cell` has the data of one cell: box, shifts and the mark "coupled" from the list of cells; the used and the verified budgets; the folded harmonics; and a function that reads the model. *Caller: `run`, below (:352-356), through `check_shared_cell` (:270), the only call.*
- The model that is read is the one that the leaves use. *Caller: `model_loader` (:337-341) uses the reader `data.model`, as do `cells/leaf_setup.py:410`, `cells/suprema_stage.py:52` and `models/stage.py:123`.* That reader demands that each harmonic has all four fields (`data/read.py:954-955`; `Audit/data/read.md`, `Data.model`). That the file is the same at both times: `Audit/Common/Assumptions.md`, section 8, N9.
- `W_all` is the list of all harmonics of the budgets, a and m are those of the list of cells. *Caller: `run` (:357).* Only the evidence uses a and m.

**Concludes.** Four outputs: the name of the cell; a list of words, one for each kind of failed test; rows of evidence (see `check_models`); the largest |l| of the model. Nothing given to the function is changed.

If the list of words is empty, then:
1. *Box.* The box in the list of cells, in the budgets and in the verified budgets is the same.
2. *Real fields.* The set of harmonics of the model is exactly {h, −h : h in a list of N members}, the list contains (0,0), and the set has 2N−1 members (*test* :119). So they are symmetric under (n,l) → (−n,−l) and contain (0,0). For (n,l) ≠ (0,0) the arrays of (−n,−l) are the complex conjugates of those of (n,l), bit by bit. All arrays of (0,0) have imaginary part 0.
3. *Folded harmonics.* The harmonics of the model and the folded ones have none in common, and together they are all harmonics of the budgets.
4. *Bounds.* The conclusions of `bounded_by` for verified and used budgets; the numbers `ups`, `L` are equal in both; no cell has error classes.
5. *Shifts.* The set of shifts in the list of cells is the set of all l ≠ 0 of the model. A cell that is marked "not coupled" has only harmonics with n = 0. If the list of cells does not give one of the two entries, that entry is not tested here. Then later calls stop: without the shifts `assembly/index_checks.py:285`, without the mark `cells/leaf_data.py:77`.
6. *Axis.* A cell with r₁ ≤ 0 has only harmonics with n = 0.
7. *Shape.* With one degree d for the whole cell, W and Ω have the shape 3×(d+1)×(d+1), S and G the shape 3×3×(d+1)×(d+1). All entries are complex doubles and finite (*test* :102, demanded at :138-139).
8. *Symmetry.* S_ij = S_ji exactly, for every coefficient.
9. *Trace.* G₁₁+G₂₂+G₃₃ = 0 exactly, for every coefficient.

Items 7 to 9 are tested for one of (n,l), (−n,−l); by item 2 they hold for both. (Item 2 compares bits, not the type of number. A mirrored array stored as pairs of real numbers would pass. Its last axis would be twice as long, and the leaves would stop when they put the arrays of a cell together, `cells/suprema.py:94-100`.)

*If a test fails.* The function goes on and returns the word; `check_models` then stops the stage. With the failed word "shape" it returns without evidence. Some defects raise an error instead, for example an empty list of harmonics or a model without (0,0). "Not a number" and ∞ fail item 7.

*What the callers need and this function does not give.* That the polynomials are near the true fields: that is the stage `cell_models` (page `models/cell_models.md`). That G is the gradient of Ω, and Ω the curl of W, as polynomials: not true in general and not needed; the differences are in the error bounds.

**Computes.** Comparisons of numbers and sets. The box is rounded to doubles for item 6; a number r₁ > 0 of size at most 2⁻¹⁰⁷⁵ would count as 0, which is only stricter. The trace: see above.

**Why.** Each item is one of the tests at :117-145. For item 2: the list has 2N−1 members for N chosen harmonics, so exactly one of them is its own mirror, and this is (0,0).

**Used by.** `check_shared_cell` (:270), and so `check_models`. As supplier: items 2 and 7 for `models/cell_models.py` (`cell_deviation`, `enclose`); item 2 for `cells/cell_form.py`, `cells/leaf_data.py`, `cells/suprema.py`; item 4 (no classes) for `cells/charges.py`; item 7 (finite) for all files that read a model; items 8 and 9 for the strain and the gradient in the forms.

**Open.** Nothing.

## `check_models` (lines 273-308)

**Assumes.**
- The arguments are the cells, the harmonics, a and m of the list of cells, and the two tables of budgets. *Caller: `run` (:357), the only call.*
- The other processes see the table of cells that is set at :283 just before they start. *Specification: on Linux with the start method "fork". With another start method the table would be empty in them; the first look-up raises an error and the stage stops. So this assumption is not needed for the truth of the result.*

**Concludes.** One output, a table for the record. It also sets the global table `shared_cells` in its own process, which nobody reads later. If the call returns:
1. The cells of the list, of the budgets and of the verified budgets are the same.
2. a and m are equal in the three tables, and neither is a fraction. *Reason:* the store writes a fraction as a text p/q (`driver/store.py:40-41`), and `decode` leaves this text as it is. So the entry of the verified table is a text, the entry of the budgets a fraction, and the two are never equal. This holds also for a fraction with a whole value. *Example:* m = 39/2 gives the comparison of the fraction 39/2 with the text "39/2", which is false, and the stage stops. A double passes this test. `omega1_interval` (`count/count.py:121-133`) relies on this for m.
3. The list W of the budgets is symmetric under (n,l) → (−n,−l) and contains (0,0).
4. The conclusions 1 to 9 of `check_cell` hold for **every** cell.
5. The entries `exact_ok` and `conventions_ok` are "true". The entries `globals`, `failed`, `first`, `kinds`, `evidence`, `max_l` are for the reader; no line of the program computes with them.

The tests of e_a and l_b (:281) and of W against the verified list (:279) compare a number with its copy (see the top of the page) and add nothing. The real test of W, against the polynomials of the cells and the field, is at `models/stage.py:207-221`.

*A process that dies* is the only error that is caught (:287). Then the result is "none", and the next line stops the stage. Every other error in a process is passed on and stops the stage too. So nothing of a failed call is used.

*The list of files.* The models are read in the processes of the pool (:284, :339). The names of these files do not come back to the parent, so the record of this unit does not list them (`Audit/data/read.md`, `_opened`). So the test that no data file was read with two contents (`final.py:322-323`) does not see these reads. That the leaves read the same models is taken for granted: a change that is taken back by N9, a change that stays by N27 (`Audit/Common/Assumptions.md`, section 8). See `check_cell`.

*The evidence (`conventions_ok`).* For at most four strong harmonics of each cell the function `convention_residuals` compares, at 9 × 9 points with ordinary rounding: Ω with the curl of W, S with the symmetric part of ∇W, G with ∇Ω, and the equation of the profile for the frequency 2l−n against three wrong frequencies. The limits are 0.02 for the 90-percent point of the first three, and 95 percent of the harmonics, at least 20, for the last. **No bound is claimed for any of these numbers.** They can only stop a run. A value that is not a number in the second or third quotient could pass the limit; since nothing rests on it, this does no harm. The conventions for curl and gradient are covered in another way: if they were wrong, the bounds e_W, …, e_G of the stage `cell_models` would be larger than the budgets, and that stage would stop.

**Computes.** Comparisons; for the evidence sums of doubles without error bounds.

**Why.** `pool.map` gives one result for each cell of the list, or raises an error. `failed` has every cell with a non-empty list of words, and `exact_ok` demands that there is none.

**Used by.** `run` (:357).

**Open.** Nothing.

## `decode` (lines 322-330)

Exact. It supplies the verified budgets. It gives back the same nested table, in which each text that begins with 0x or −0x is replaced by the double that it names, and each name of the form "a,b,c" or "(a, b, c)" with whole numbers a, b, c ≥ 0 by the triple (a,b,c) (`decode_key`, 311-319). Everything else stays as it is. The store writes doubles in this hexadecimal form (`driver/store.py:32-49`), so no digit is lost. ±∞ and "not a number" are stored as words, and fractions as texts p/q; both stay texts here. In `bounded_by` a text differs from every number, so such an entry of the budgets makes the test fail; for a and m see `check_models`, conclusion 2. A text that begins with 0x and is no number stops the call. *Assumption:* no text of the budgets begins with 0x and is meant as a text; *data check: the reader of the budgets has turned these texts into doubles before (`data/read.py:698-700`), so the used table would then have a double at this place too.* Open: nothing.

## `run` (lines 348-359)

Exact; it hands over the arguments of `check_models` and stores the result. The sections above name it as supplier: the list of cells is `count/cells.json` and the used budgets are those of `data.errors`, by the same readers as in the leaves (`cells/leaf_setup.py:382, 409`); the verified budgets are the table that the stage `cell_models` stored (:351); there is one entry for every cell of the list, with its box, shifts, mark "coupled", folded harmonics and budgets looked up under the name of that cell (:352-356). A cell without budgets stops the call. The result is stored under the name `input_checks`; it is reached only if `check_models` returned. Open: nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `representatives` | 55-63 | part of `check_cell` | keeps one of (n,l), (−n,−l), the first in the file |
| `Cell.__init__` | 77-89 | glue | keeps the data of a cell |
| `conjugate_bits_agree` | 92-96 | part of `check_cell` | equality of all bits of an array and the conjugate of another |
| `model_has_shape` | 99-102 | part of `check_cell` | shape, type and finite entries of one array |
| `convention_residuals` | 153-226 | part of `check_models` | the numbers of the evidence, no bound |
| `convention_residuals.at_nodes` | 164-165 | part of `check_models` | values of a polynomial or a derivative at the 9 × 9 points |
| `convention_residuals.norm` | 170-171 | part of `check_models` | root of the sum of squares |
| `convention_residuals.strength` | 177-178 | part of `check_models` | the order in which harmonics are chosen |
| `convention_residuals.strongest` | 180-181 | part of `check_models` | the two strongest harmonics of a kind |
| `convention_residuals.relative` | 183-184 | part of `check_models` | quotient of two norms |
| `convention_residuals.curl` | 186-187 | part of `check_models` | curl from a gradient |
| `convention_residuals.angular` | 195-197 | part of `check_models` | derivative in the angle |
| `convention_residuals.grad` | 199-200 | part of `check_models` | gradient in cylinder coordinates |
| `convention_residuals.partner` | 213-214 | part of `check_models` | the harmonic (n,l) minus another |
| `quantiles` | 229-233 | part of `check_models` | three quantiles, rounded to two digits |
| `summarise` | 236-263 | part of `check_models` | the summary of the evidence |
| `summarise.right_sign_wins` | 242-245 | part of `check_models` | the frequency 2l−n fits five times better than the wrong ones |
| `summarise.tested` | 247-248 | part of `check_models` | harmonics with 2l ≠ n |
| `check_shared_cell` | 269-270 | part of `check_models` | `check_cell` for one name, in another process |
| `decode_key` | 311-319 | glue, described with `decode` | the name of a cell as a triple |
| `harmonic_set` | 333-334 | glue | a list of pairs as a set of pairs of whole numbers |
| `model_loader` | 337-341 | glue | reading the model later, in the other process |
| `model_loader.load` | 338-340 | glue | the reading: list of harmonics and arrays |
| `units` | 344-345 | glue | one unit, "all" |
| `merge` | 362-366 | glue | demands both marks again and adds "passed" |
