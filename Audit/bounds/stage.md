# bounds/stage.py

The stage `bounds_second_model`. It bounds the second model Wˢ, a velocity field in ℝ³, on every piece of a grid in t = r/(r+L₀) and x = cos θ.
The radial cells are cut into eleven *units*. A unit computes the cell polynomials of its rows and from them the suprema on its pieces, under the range monitor (`run`). `merge` joins the units, tests the counts and forms the bounds of |curl Wˢ| and of the strain.
This file has no formula of its own except one rounded quotient. It decides which number is given to which function, and that the monitor watches the right lines. The mathematics stands on the pages `bounds/cell_polynomials.md`, `bounds/second_model_suprema.md` and `bounds/second_model_summary.md`.
The joined arrays go to `weights/stage.py:20` (called also from `exterior/stage.py:27`), `checks/clauses.py:422, 526, 629, 857`, `checks/side_conditions.py:553` and `checks/data_conditions.py:1863`; the summary to `final.py:112, 146`, `weights/stage.py:21-23`, `checks/clauses.py:423-425` and `checks/side_conditions.py:283-285`.

**Notation.** u = 2⁻⁵³, RN is rounding to the nearest double. A line number without a file belongs to this file. A failed test, or another error of Python, means: this unit, or the joined stage, has no result. Nothing in `bounds/` catches an error; the `finally` at :73 does not stop one. Each unit, and the merge, runs in a process of its own (`driver/run.py:81-85, 138, 254`, `driver/worker.py:369-393`).
**State.** Written on 29 December 2026, with proofs by hand. A second reader (29 December 2026) did each proof again from the source and corrected some reasons and one list of assumptions; the conclusions stayed. No Lean. No fault and no hole of its own was found.

## `_suprema` (lines 30-42)

It loads the module `bounds/second_model_suprema.py`, watched or plain. It calculates nothing. It has a contract because the page of the range monitor rests on it.

**Assumes.**
- The module is not loaded before the first watched request. *Test :35-36, and once more `arith/range_monitor_torch.py:363`.*
- `install` makes each later first import of a named module go through the rewriting of its text, and `loaded_modules` names the modules that ran from the rewritten text. *Contracts of `install`, `_Loader.exec_module` and `loaded_modules`, page `arith/range_monitor_torch.md`.*

**Concludes.** One output, the module. Changed: the table at :17, the modules loaded in this process, and in the watched case the list and the policy of the monitor.
1. *Argument true.* If the call returns, the text of the module was rewritten for the monitor before it ran, with the policy :15. This policy means: all NumPy names are permitted except a short list (matrix products, Fourier transform, linear algebra, polynomials); no number test for single NumPy doubles; and the examples of `check_numpy_raises` are carried out at `start`. Only this one module is rewritten.
2. *Argument false.* The module is loaded in the usual way. Nothing is claimed about the monitor.

**Computes.** Nothing.

**Why.**
- *1.* The first watched request finds no entry in the table (:33). By :35 the module is not loaded. After `install` (:37) the import :38 is its first import, so it goes through the rewriting. The last test (:41) asks for this directly: the name must stand in the list of modules that ran from the rewritten text. A second watched request returns the same module from the table and makes the test :41 again.
- *Mixed requests in one process* do not occur: `run` asks only for the watched module, `merge` only for the plain one, and they run in different processes. A watched request after a plain one would fail at :35. ∎

**Used by.** `run` (:52), `merge` (:87).

**Open.** Nothing.

## `units` (lines 45-47)

Exact. It returns the names "rows-a-b", one for each pair (a, b) of `row_ranges`, in the same order. a and b are whole numbers ≥ 0, so the name gives the pair back, and different pairs have different names. By `row_ranges` (page `bounds/cell_polynomials.md`) the ranges a, …, b−1 are not empty, are disjoint, and together are all radial cells. *Assumption:* the contract of `row_ranges`, whose tests stop the call if the data have another number of radial cells. **Used by.** The driver (`driver/stages.py:43`, `driver/worker.py:350`), `merge` (:88). The same names are formed again at `models/stage.py:59` and `checks/side_conditions.py:163`. **Open.** Nothing.

## `run` (lines 50-82)

**Assumes.**
- `unit` is one of the names of `units`. *Caller: the driver takes the names from there (`driver/stages.py:43`, `driver/worker.py:376`).*
- The contract of `cell_polynomial_unit` (`bounds/cell_polynomials.py:396-409`) for the mesh, the constants, the list of harmonics and the entries of the cells.
- The lists ZT and ZX of the weights are arrays of doubles. *Contract of `Data.weight_functions`, page `data/read.md` (test `data/read.py:1117`; it looks at an entry only if it is a list).* The bounds of this stage do not need this: they hold for every grid that contains the mesh. That the grid contains the break points is tested again at `weights/tail.py:81`, and the two lists themselves at `weights/tail.py:101`.
- The contracts of `potential_grid` and `suprema_of_rows`, page `bounds/second_model_suprema.md`; of `start` and `report`, page `arith/range_monitor_torch.md`; of `_suprema`; of `Store.put`, page `driver/store.md`.

**Concludes.** Nothing is returned. Stored are the files of `cell_polynomial_unit` and, under the name `potentials`, the arrays and the summary described here. Changed in the process: NumPy goes on raising an error at an underflow; the monitor is off at the end. If the call returns, then with first, end the two numbers of the name:
1. *Break points.* The two arrays of break points (:60-61) have 64 bits and hold exactly the numbers of ZT and ZX, also those < 0. Together with the mesh, which has 64 bits too (`bounds/cell_polynomials.py:271`), they give the grids of `potential_grid`.
2. *Cells.* `suprema_of_rows` gets the pairs (i, table) for i = first, …, end−1, each once and in this order. The table of row i has one item for each column j that has an entry in this row, and no other. In the item the names mean:

   | name | what it is on the page `bounds/cell_polynomials.md`, `cell_entry` |
   |---|---|
   | idx | `mode`: the places of the harmonics in the list `modes` |
   | ex | `exponents` |
   | C | `coefficients` |
   | e | `err_sum` = ε, the bound for the sum of all errors of the coefficients (with the one exception named at `cell_entry`, which a run with PASS does not have) |
   | de | `err_coef` = δ, the bound for one coefficient |
   | deg | `degrees` |

   A harmonic that is not in the list idx of an item is 0 on this cell. A column without an item, and a row without items, mean: all harmonics are 0 there (conclusion 1 of `cell_polynomial_unit`). The numbers are those that are stored for the stage `cell_models`.
3. *Constants.* L₀, r_c, m, β_c and the two meshes that go to `suprema_of_rows` are those with which the entries were made.
4. *Monitor.* It is on during the whole call of `suprema_of_rows`, except in the stretches that this module switches off itself (named under Notation on its page). The stored numbers `range_ops` and `range_events` come from one report, made after the last operation of this call and while the monitor was still on. `range_events` = 0 exactly if no event was counted in this process up to the report.
5. *The stored summary:* the three counts of `suprema_of_rows`; the output of the report; L₀, r_c, m; and `a_frame` = RN(β_c/(2m)). This is the same double as the speed a with which `suprema_of_rows` formed V₊ and V₋.

*What it does not give.* Nothing is tested about the counts here: a unit with events, or with 32-bit numbers that are too small, is stored. `merge` tests them. The monitor says nothing about the lines before :70 and after :75. The cell polynomials (:54) and the grid (:62) are made before the start; they do not need it, see their pages.

**Computes.** One rounded quotient, a_frame. 2m is exact, and β_c is a double.

**Why.**
- *1.* An element of ZT or ZX is a double (first part of the third assumption). `_as_float` gives the same double; the branch for texts (:22) is not taken, since the reader refuses texts in a list. The array is made with 64 bits.
- *2.* `cell_polynomial_unit` returns a table with one item for each radial cell of its rows (`bounds/cell_polynomials.py:305-306`). The list at :64-67 goes through i = first, …, end−1 and does not go through that table. So the list has every row, which is what the test of consecutive rows (`bounds/second_model_suprema.py:756`) needs. A row that was missing in the table would get an empty item here, and so would count as "all harmonics are 0", without a message. This cannot happen: `rows_on_grid` writes an item for every row from `first` to the smaller of `end` and the number of radial cells (`bounds/cell_polynomials.py:262, 289-306`). If the mesh had fewer rows than `end`, the call would stop with an index error at `bounds/second_model_suprema.py:758`. The six names are compared with the record that `cell_entry` returns (`bounds/cell_polynomials.py:386-387`) and with the places where they are read: idx, C, ex and e at `bounds/second_model_suprema.py:283-290, 785`. de and deg are not read there; ε, and not δ, is the number that `_sub_cell_suprema` assumes for e. The entries are handed over after they were stored, and without a copy.
- *3.* All six come from the one table `mesh` that is returned with the entries (:55-56). L₀, r_c and β_c are doubles already, so `float` changes nothing.
- *4.* `start` (:70) is the last step before the call, and nothing else is between. The report (:74) comes directly after the call, and `stop` (:75) after the report. If the call ends with an error, the report is made as well, but then the error goes on and :78 is not reached. If `start` or `report` fails, nothing is stored either. Events that were counted before the start would enter the report too; this can only make the count larger. (There are none: between the import and :70 only `potential_grid` runs from the rewritten text, and its only quotients are quotients of arrays, which the number test does not look at.) That the text of the module was rewritten is conclusion 1 of `_suprema`.
- *5.* The expression at :82 and the one at `bounds/second_model_suprema.py:753` are the same quotient of the same doubles, and both are rounded once to nearest. ∎

*Later test of a.* `checks/side_conditions.py:284-289` compares the stored a_frame with the exact quotient of the numbers in the data file, up to one unit in the last place. This is not needed for the conclusions above.

**Used by.** The driver (`driver/worker.py:376`). The stored results: `merge` (:89, :113); the files of the cell polynomials also in `models/stage.py:61-77`, `checks/data_conditions.py:761-791, 1568-1583` and `checks/side_conditions.py:164-169`.

**Open.** Nothing.

## `merge` (lines 85-123)

**Assumes.**
- Each unit of `units` has ended, and its files are the ones that were written. *Test `driver/worker.py:390-391` for the units of the plan, and `Store.get` (checksums, page `driver/store.md`) for each unit that is read. A unit that is missing stops the call.*
- The units have stored what `run` concludes.
- Doubles and whole numbers come back from the store unchanged, doubles as hexadecimal texts. *Contracts of `encode`, `Store.put` and `Store.get`, page `driver/store.md`.*
- The contracts of `merge_rows` and `check_suprema` (page `bounds/second_model_suprema.md`), of `join_range_summaries` and `require_ranges` (page `bounds/cell_polynomials.md`), and of `second_model_suprema` (page `bounds/second_model_summary.md`).
- For conclusions 4 and 5: all units had the same constants. (The bounds of a unit are scaled with its own L₀, and conclusion 5 takes the factor back with the L₀ of the first unit.) *For L₀ and r_c a later test: `checks/data_conditions.py:762-765, 794, 810` compares them over all units, on the summaries `cell_polynomials`, which hold the same numbers. For m and β_c: every unit takes them by the same lines (`bounds/cell_polynomials.py:269-271`) from the same data file, test `final.py:323`. Both tests look only at constants and checksums, so there is no circle.*

**Concludes.** Outputs: the returned summary, and the joined arrays, stored under the unit name "all". If the call returns:
1. *All units.* Every pair of `row_ranges` was read exactly once. The joined arrays are the result of `merge_rows` for all of them, so they cover t ∈ [0,1] and x ∈ [0,1].
2. *Counts.* In each unit no range event was counted, at least one operation was watched, and no 32-bit number is below its 64-bit bound (except where a bound is "not a number"; see `check_suprema`). On each piece the larger of `sampled_lam_max` and `sampled_lam_min` is ≥ 10⁻¹⁰⁰. So the returned `range_events` and `float32_below` are 0; `final.py:241-243` asks for the first once more.
3. *Order of the tests.* The joined arrays are stored only after `merge_rows` and `check_suprema` have passed.
4. *Constants.* The returned L₀, r_c, m and a_frame are those of the first unit, unchanged. In a run that ended with PASS they are those of all units.
5. *Suprema.* `sup_curl` and `sup_S` are the conclusions of `second_model_suprema` for |curl Wˢ| and for the operator norm of the symmetric part of ∇Wˢ, if all units had this L₀ (last assumption). `sup_S_norm` is the fixed word "operator", tested at `final.py:261`.
6. *Cell polynomials.* The records of all units together pass `require_ranges`. This is no new test: each unit passed it.

The other returned numbers are only reported: the sum `float32_entries`, the least positive bound of a harmonic, the least number of operations, the least strain sample, the number of units, the statistics of the cell polynomials and their ranges. Of these only `cell_modes` is compared again, from the units, at `checks/side_conditions.py:157-170`. The word `passed` is a constant; `final.py:158` asks for it. It is there exactly because all tests before it have passed.

**Computes.** Sums and minima of whole numbers and doubles; no rounding. The rounding inside `second_model_suprema` is on its page.

**Why.**
- *1.* `units` gives all pairs of `row_ranges`, each once, and :89 reads each of them. Nothing is taken from the list of files, so a missing unit cannot go unseen. `merge_rows` sorts the parts, tests that they fit together from 0 to 1, and joins them.
- *2.* The three numbers that `check_suprema` tests are: the sum of the `float32_below`, the sum of the `range_events`, and the minimum of the `range_ops` (:92-98). The terms of the sums are whole numbers ≥ 0, so a sum is 0 exactly if each term is 0. The minimum is > 0 exactly if each number is > 0. So the test for all units together is the test for each unit. The arguments stand in the order that `check_suprema` expects: arrays, counts, events, operations. The rest is its conclusion.
- *3.* :100 and :101 come before :103-105. The later steps (:116, :119-121) can still fail when the joined file is already there. This does no harm: then there is no summary of the stage, the run ends with FAIL, and no later stage begins (`driver/run.py:272-279`). A new start of the merge replaces the file (`Store.close_unit`).
- *4.* Read off at :107-109. `_as_float` turns the hexadecimal text of a double back into this double. Besides, `checks/side_conditions.py:284-289` compares the four numbers with the data file.
- *5.* The six arguments at :119-121 are, in the order of the function: the grid in t, the grid in x, L₀, `finite`, the bound for the curl, the bound for the strain. The array `omega_sup` is the scaled bound of the vorticity and `strain_opnorm` the scaled bound of the operator norm of the strain (conclusion (I) of `_sub_cell_suprema`). So they stand at the right places. If they were exchanged, no test here would notice it. This is why it was compared by reading. The names of the later entries of the summary do not overwrite the earlier ones.
- *6.* `join_range_summaries` passes exactly if each part passes (its section). `_decoded` turns every text into a double. All texts in the two records are texts of doubles, since their other entries are whole numbers. ∎

The module of the suprema is loaded without the monitor here (:87). Nothing is lost: `merge_rows` and `check_suprema` form no product or quotient.

**Used by.** The driver (`driver/worker.py:393`). The readers of the arrays and of the summary stand at the head of this page.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_as_float` | 20-22 | glue: a hexadecimal text or a number as a double; exact for doubles and their texts |
| `_decoded` | 25-27 | part of `merge`: a copy of a record in which every text is read as the hexadecimal text of a double; "inf" is read too |
