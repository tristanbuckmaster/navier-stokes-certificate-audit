# models/stage.py

The stage `cell_models`. The leaves of the count do not use the second model Wˢ itself. On each cell they use polynomials in its place, the *cell model*, and pay for the difference with four numbers e_W, e_O, e_S, e_G. This stage bounds the difference by computation and tests that the four numbers are large enough.
The units compute the bounds, at most 28 cells each (`run`). `merge` joins them and compares with the numbers of the data file. It also tests the numbers for the holds (`_hold_checks`), and the exact facts of `models/exact_checks.py`.
The summary is read by `final.py:115-116, 145`; the table `errors_verified` by `count/models_check.py:351`.

**Notation.** u = 2⁻⁵³, RN is rounding to the nearest double. A line number without a file belongs to this file. The four quantities are always in the order W (velocity), O (vorticity), S (strain), G (gradient of the vorticity). *The budgets* are the table of numbers for each cell in the data file `errors.json`; the leaves use them. J_K is the largest |n| that the count treats on the cell K. A failed test, or an error in Python, means that the stage has no summary; nothing in `models/` catches it (`driver/worker.py:393-409`).

## `_state` (lines 56-79)

Glue, with a short contract because `run`, `merge` and `check_geometry` rely on it.

**Assumes.**
- The stage `bounds_second_model` has stored its units under the names formed at :59. *Caller: the same names are formed at `bounds/stage.py:47`; the stage runs before this one (`driver/stages.py:47`).*
- Doubles come back from the store unchanged, and the files are the ones that were written. *Contracts of `encode`, `Store.put` and `Store.get`, page `driver/store.md`.*
- All units of rows have the same mesh, the same list of harmonics and the same constants, because all this is read from the first unit only (:61). *Data checks: `bounds/second_model_suprema.py:829` for the harmonics, `checks/data_conditions.py:762-765, 794, 810` for the mesh, L₀ and r_c.* The numbers m, β_c, a and the list w are not compared; each unit forms them by the same lines from the same data file (`bounds/cell_polynomials.py:269-273`).

**Concludes.** Four outputs:
1. the constants L₀, r_c, m, a, β_c and the two meshes of Wˢ, as stored. Here a = RN(β_c/(2m)), not the exact quotient;
2. the list of harmonics (n,l) of Wˢ, one of each pair ±; a harmonic (j₁,j₂) of Wˢ has n = j₁+j₂ and l = j₂, and its mirror image (j₂,j₁) is in the list as well, up to the common sign ±;
3. the whole numbers w_h = n−2l, one for each harmonic, in the same order;
4. a function `row`. `row`(i) gives, for each column j that is stored for the radial cell i, the six arrays of the entry (i,j) unchanged: numbers of the harmonics, exponents, coefficients, the two error bounds, degrees. A column that is missing means: all amplitudes are 0 on this cell (contract of `cell_polynomial_unit`, `bounds/cell_polynomials.py:396-409`).

**Computes.** No arithmetic. Test :69: the row i lies in exactly one unit.

**Why.** Reading. ∎

**Used by.** `run` (:110), `merge` (:187; without `row`). `StatePolynomials` calls `row` (`models/cell_models.py:109-116`).

**Open.** Nothing.

## `_hold_modes` (lines 92-105)

Glue, with a short contract because `_hold_checks` relies on it. Only whole numbers are compared; nothing is rounded.

**Assumes.** Nothing about the data. `key` is a cell of the count and J is its J_K. *Caller :134.* The reader gives "nothing" exactly if no file has the name of the cell, and otherwise the arrays of the file, unchanged. *Contract of `Data.hold`, page `data/read.md`.*

**Concludes.** One output. If the cell has no file of hold columns: only the word that it has none. Otherwise, over all arrays of the three families b, Xb, Xc in the file: the largest |n|, the smallest and the largest l, the list of all different lengths of the first index, and whether |n| ≤ J for all of them. For a file without any array it gives 0, 0, 0, an empty list and "true"; `_hold_checks` refuses the empty list (:174).

**Computes.** Maximum, minimum, a set. **Why.** Read off. ∎ **Used by.** `run` (:134). **Open.** Nothing.

## `run` (lines 108-137)

**Assumes.**
- `unit` is one of the names of `units`. *Caller: the driver takes the names from there (`driver/stages.py:47`, `driver/worker.py:376`).*
- The contract of `cell_deviation` (`models/cell_models.py:748-758`): if `tot`[k,2,q] is finite, it is ≥ Σ c_h|difference of the harmonic h| at every point of the box, over all harmonics (k = 0), over n = 0 (k = 1), over n ≠ 0 (k = 2).
- What the event counts say is the contract of `report` (page `arith/range_monitor_torch.md`). A count of 0 says: no operation that was watched, with finite operands, had an exact result that is not 0 and a modulus too small for the usual error bounds. It says **nothing** about ∞ and "not a number", about differences, about the size of the modulus of a real number (it is exact, but not looked at), and about one part of a complex result, which can have lost all its digits. The pages of `models/cell_models.py` and `holds/covers.py` say where this matters. *The three modules are loaded with the monitor: test :45, :51.*

**Concludes.** Nothing is returned. The call stores, for the cells with the numbers `first` to `first`+27 in the order of `_cells_in_order`:
1. the list of cells, and for each the array `tot` [3,3,4] **of the same cell**: the box and the model at :123-124 are looked up with one key;
2. the sum of the counted operations, the sum of the event counts that `monitor.report` gives for these cells, and the places of the events. The sum of the event counts is 0 exactly if no event was counted; otherwise it can be smaller than the true number (page `arith/range_monitor_torch.md`, `report`). `merge` uses only whether it is 0. For each cell at least one operation was counted (test :131). This alone does not show that the monitor was on, because calls of `disc` count too; it was on because of :119 and because `report` tests it (`arith/range_monitor_torch.py:593`);
3. the output of `_hold_modes`, one for each cell in the same order.

The array `tot` may contain ∞ or "not a number" (NaN). Nobody tests this here; `merge` does (:230).

*Where the monitor is off:* while the arrays of Wˢ are set up (:110-111, before the start), while a cell model is read (:122-123), while a row of Wˢ is read (`models/cell_models.py:114-115`), and in the parts of `models/cell_models.py` that its page names. In the first stretch the constants and the meshes are formed (`models/cell_models.py:72-107`); `check_geometry` shows that these numbers are not small. The second and the third only read.

**Computes.** No arithmetic of its own, only sums of counts. A failed test ends the unit before anything is stored (:135 comes after the loop).

**Why.** Each report of the monitor sets its counters back, and the last report comes after the last operation of the last cell. So no event that was counted between :119 and :133 is lost. ∎

**Used by.** The driver (`driver/worker.py:376`); the stored numbers in `merge` (:194-200).

**Open.** Nothing.

## `_hold_checks` (lines 152-178)

The tests for the hold parts. The leaves replace the hold fields on each cell by stored polynomials, the hold columns, and pay for the difference with the three numbers eb, eX, xD of the budgets. The stage `holds` has enclosed the true errors.

**Assumes.**
- `holds` is the summary of the stage `holds`, and its numbers are true bounds. *Contracts of `holds/merge.py:80-157` and `holds/enclosures.py`, with the **[warning]**s there. The stage runs before this one (`driver/stages.py:47`).* `merge_parts` returns its numbers also if there were range events or if a number is above its budget. *Such a summary is not stored: test `holds/stage.py:74`. Both are tested here once more (:155, :166).*
- `hold_extent` has an entry for **every** cell of the count. This is not tested here. *Caller `merge`: one entry for each cell of each unit (:200), and the units together have all cells (test :204).*
- The entries of `hold_extent` are the outputs of `_hold_modes` with J = J_K. *Caller `run` :134.*
- The numbers in the budgets are doubles or their exact texts. *Test in the count: `cells/charges.py:53-55, 129-130`.*

**Concludes.** The two returned constants are fixed words: "true" for the format of the holds, and the weight 39/50. They are written in the source and say nothing about data. `final.py:252` reads them. If the call returns:
1. The stage `holds` had no range event.
2. The largest l of a hold mode, `hold_lmax`, is ≤ l_b, the last block with holds in the count.
3. With the stored fractions: eps_chi − round_Xh > 0 and (eps_chi − round_Xh)² ≥ (39/50)·eps_Xi². So eps_chi ≥ √(39/50)·|eps_Xi| + round_Xh. That these numbers bound norms is the claim of `holds/merge.py`, not of this test.
4. The stage `holds` has enclosed errors only on cells of the count. On each such cell the numbers eb, eX, xD of the budgets are ≥ the enclosed ones, and these are ≥ 0. A number that is missing in the budgets counts as 0 here.
5. For each cell with a file of hold columns: errors are enclosed; every array has as many columns as there are forces; every mode has |n| ≤ J_K and 0 ≤ l ≤ `hold_lmax`; and the budgets contain all three numbers. So no stored mode is cut off by the count.

*What it does not give.* Nothing about a cell without enclosed errors and without a file. The leaves take the error 0 there. That the hold fields are 0 on such a cell is not true for all data: it is the **[warning]** of `family_part` (`holds/enclosures.py:760-761`) and `_stack` (`holds/merge.py:45-47`), described on their pages (row 3 of `LIMITS.md`: it does not occur on this data). No test of this function notices such a cell.

**Computes.** Test 3 in exact fractions; the stored numbers are the exact fractions of the short decimal texts of doubles (`holds/merge.py:37-39`), written as quotients of whole numbers (`holds/stage.py:69-70`), and all three are read in the same way. Tests 4 are comparisons of doubles, which are exact. The others compare whole numbers and sets. The test :158 compares the lengths of three lists that one function has written; it says nothing about data.

**Why.** Read off the tests. "Not a number" stops the call at :160, because no such fraction exists, and it fails at :166, because the comparison is false. In 3 take the root: both sides are ≥ 0. ∎

**Used by.** `merge` (:251). On the conclusions rely: `cells/charges.py` and `count/count.py:163-171` (eb, eX, xD), `cells/columns.py:113-117` (the modes), `final.py:113, 249-252` (eps_chi, `hold_lmax`, the weight).

**Open.** Nothing of its own. Handed on from the stage `holds`: the **[warning]**s under `merge_parts` (page `holds/merge.md`): a cell at the edge of the support (see "What it does not give") and the limit of the spline table.

## `merge` (lines 181-277)

**Assumes.**
- The units have stored what `run` promises, and the rows of Wˢ that they read were not made anew since then. *Test `driver/store.py:229-237`, called at `driver/worker.py:390-391` for every unit before this function starts.*
- The contract of `cell_deviation`, through `run`. It speaks of the *kept* harmonics of the cell model, one of each pair ±.
- The kept harmonics and their negatives are all harmonics of the cell model, and the arrays of (−n,−l) are the conjugates of those of (n,l). *Later test: `count/models_check.py:119-122` (`check_cell`, conclusion 2, page `count/models_check.md`), in the stage `input_checks`, which `final.py` and the leaves need (`driver/stages.py:50, 77`). It looks only at the file of the model, so there is no circle.* Without it conclusion 1 would hold only for the part of the model that belongs to the kept harmonics.
- The files of data are the same in this stage and in the stages that use the budgets. *Test `final.py:332-344`: all files read are in one list with one checksum each.* The lists do not name these files, which are opened in child processes: the models read by the leaves, by `count/models_check.py` and by `assembly/skeleton_data.py` (with more than one worker), and the hold files read in the unit "columns" of `holds/stage.py` (`_opened`, page `data/read.md`; `Audit/Common/Assumptions.md`, section 8, N27). Each of them is listed once in the stage `data_checks` (`data/checks_stage.py:31-36`), but a change during the run that is taken back would not be seen. For this: *specification, `Audit/Common/Assumptions.md`, section 8, N9.*
- The numbers e_q in the budgets are doubles. A fraction would be rounded to nearest before the comparison (:244). *Test in the count: `cells/charges.py:53-55, 129, 143`; without the leaves there is no finished result.*
- The contracts of `_state`, `_hold_checks`, `check_disc_tables`, `check_geometry`.

**Concludes.** If the call returns, let K be any cell of the count, with its closed box, and let e_q be the numbers of the budgets for K. "Difference" means: field of Wˢ minus field of the cell model, and |·| is the root of the sum of the squares of all components (3 for W and O, 9 for S and G).
1. *Ordinary cell.* At all points over the box and for all angles, |difference| ≤ e_q for q = W, O, S, G.
2. *Far cell*, that is, a cell with a split part `hi` in the budgets. There is exactly one split part. It has N = 0 and contains exactly the harmonics with n ≠ 0. The part of the difference with n = 0 is ≤ the numbers of the cell. The part with n ≠ 0 is ≤ the numbers of the split part.
3. All these numbers are ≥ 10⁻¹⁰⁰, so in particular > 0.
4. The cells of the count, of the budgets and of this stage are the same, and there is at least one.
5. The harmonics of Wˢ, of the cell polynomials and of the budgets are the same set. It contains (0,0), and with each harmonic its negative. The list of `_state` has exactly one of each pair, so nothing is counted twice and nothing is left out.
6. The nearest double to the a of the list of cells is the a of Wˢ, and the whole part of its m is the m of Wˢ (:222). If a or m were stored as a fraction, the test would not see the rest. For m this cannot be: it is a whole number (page `count/count.md`, `omega1_interval`).
7. No range event was counted in any unit, and each unit counted operations. What this means, and what not, stands under `run`.
8. The conclusions of `_hold_checks`, `check_disc_tables` and `check_geometry` hold.

*Outputs.* The returned summary: m, the number of cells, the number of events, the constant word `within_budgets`, the two words of `_hold_checks`, the bounds of each cell, and numbers that are only reported (largest ratio, smallest bound, margin of the discs, ranges of the mesh and boxes). The stored table `errors_verified`: a copy of the budgets in which e_W, e_O, e_S, e_G are replaced by the bounds B below, also in the split part. It is ≤ the budgets, entry by entry. The leaves do not read it; `count/models_check.py:126` compares it with the budgets once more.

*What it does not give.* Nothing is concluded for z < 0: no box contains such points, and no line here uses the mirror symmetry of the two fields. Who needs a bound there must show it. a is a rounded number, not β_c/(2m) itself. That a harmonic missing in a cell model is listed as such in the budgets is tested at `count/models_check.py:123-125`, and that the budgets were made for the same box at `count/models_check.py:117`.

**Computes.**
1. Test: every unit saw operations, no events (:201). `final.py:241-243` tests the events again.
2. Tests of cells, harmonics and constants (:203-223). The harmonics of Wˢ are formed from its stored pairs (j₁,j₂): ±(j₁+j₂, j₂) and ±(j₁+j₂, j₁).
3. For each cell: `tot` has the shape [3,3,4], all numbers are finite and ≥ 0, and the totals are > 0 (:230).
4. B = RN(`tot`[k,2,q]·RN(1+10⁻⁹)), with k = 0 for an ordinary cell, k = 1 and k = 2 for a far cell.
5. Test: B finite, B > 0, B ≤ e_q for each q (:245); the smallest B is ≥ 10⁻¹⁰⁰ (:249). An infinite e_q would pass here; the count refuses it (`cells/charges.py:53-55`).

**Why.**
1. `tot` is a double T ≥ 0 and the factor is ≥ 1. Rounding does not go below a double that is ≤ the exact product. So B ≥ T, and T ≤ B ≤ e_q. The comparison of doubles is exact, and it is false for NaN. The factor 1+10⁻⁹ is a reserve; nothing here needs it.
2. The field q of Wˢ is the real part of Σ_h c_h A_h·(a number of modulus 1), over one harmonic of each pair ±, with c_h = 1 for (0,0) and 2 otherwise. The cell model is the same sum with its own amplitudes over the kept harmonics (third assumption). So |difference| ≤ Σ c_h|difference of h| ≤ T, by the contract of `cell_deviation`. By 5 above the sum runs over all harmonics of Wˢ.
3. The set of harmonics is symmetric and has 2H−1 elements, where H is the length of the list. The list and its negatives have at most 2H elements. A repetition in the list, or a pair h, −h, costs two of them; (0,0) costs one. So 2H−1 is reached only if (0,0) is there once and nothing else is lost. ∎

**Used by.** The driver (`driver/worker.py:393`). On conclusions 1 to 3 rely `cells/charges.py` and the forms of the leaves; on the summary `final.py:115-116, 145, 242, 252`; on the stored table `count/models_check.py:351`.

**Open.** Nothing of its own. Handed on: the **[warning]**s named under `_hold_checks`.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_as_float` | 33-35 | glue: a hexadecimal text or a number as a double; exact for doubles. A fraction would be rounded to nearest; the count refuses budgets that are not doubles (`cells/charges.py:53-55`) |
| `_models` | 38-53 | glue: loads the module `cell_models`, with the range monitor if asked; tests that it was not loaded before (:45) and that all three modules are watched (:51) |
| `_state.row` | 67-77 | part of `_state`: the entries of one radial cell |
| `_cells_in_order` | 82-84 | glue: all cells, sorted by the distance of the inner corner. The order has no effect on a bound |
| `units` | 87-89 | glue: names of the units, 28 cells each; together they have every cell once, tested at :204 |
| `_cell_key` | 140-144 | glue: a cell as three whole numbers, from a text or a triple |
| `_budget_entry` | 147-149 | glue: the entry of a cell in the budgets, for both ways to write the key; the leaves look it up with the triple |
