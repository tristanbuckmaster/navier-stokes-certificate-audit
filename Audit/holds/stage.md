# holds/stage.py

The stage `holds`. It bounds the distance between the forces and generators of the orbit data and the splines that the count uses in their place.
It has seven units (`run`). The unit "columns" compares the stored columns with recomputed ones (`holds/columns.py`). The units b_0, b_1, b_2, X_0, X_1, X_2 bound the errors, three parts for the forces (family b) and three for the generators (family X) (`holds/enclosures.py`). `merge` joins them (`holds/merge.py`).
The summary is read by `models/stage.py:186`, `final.py:113-114, 141` and `checks/clauses.py:937`; the stored parts also by `checks/clauses.py:930` and `checks/side_conditions.py:208, 641`.
This file rounds nothing that enters a bound. It is written like a page of contracts, because the pages of `holds/` name its lines as suppliers.
Read a second time on 29 December 2026: every section against the source, the arguments done again, the suppliers and the readers of the results at their lines. No error was found. Not checked: the proofs on the pages of `holds/splines.py`, `holds/columns.py`, `holds/enclosures.py` and `holds/merge.py`, whose contracts are used here, and the data. No program was run.

**Notation.** `:25` is a line of the file named last before it in the same item, or else of this file. J(K) is the largest |n| that the count treats on the cell K, J′(K) the limit for |n| that belongs to the error number xD (page `holds/merge.md`). The range monitor is `arith/range_monitor_torch.py`. A failed test, or an error of Python, means that the unit or the merge has no result; nothing in `holds/` catches it (`driver/worker.py:368-409`).

## `run` (lines 32-53)

*With its two helpers `_splines` (:23-25) and `_boxes` (:28-29).*

**Assumes.**
- `unit` is one of the seven names of `units` (:19-20), and one process runs one unit. *Caller: `driver/worker.py:376`; each unit is started as its own process, `driver/run.py:138`.*
- The table of cells has each cell once, with its box and J(K). *Contract of `Data.cells`, page `data/read.md`.*
- The four numbers of each box are finite doubles. *Later test: `data/read.py:841-843` and `defect/projected_stage.py:34`, called at `defect/projected_stage.py:70` in the stage `defect_projected`, which `final.py` needs (`driver/stages.py:77-78`). It reads the same entries of the same file (one checksum for both readings: `final.py:322-323`) and compares each exactly with its double. It uses nothing of this stage, so there is no circle.* So conclusions 2 and 4 are true in a run that ended with PASS. That the boxes are the right squares is a data check, named on the pages of the users (`assembly/index_checks.py:239-241`).
- J(K) ≥ 0. *Later test: `defect/projected_stage.py:37`, in the same call.* That J(K) is whole is tested at `data/read.py:841`; it is not needed here, see conclusion 4.
- `ctx.data.hold` gives for a cell the arrays of its stored file, unchanged, or "nothing" if there is no such file. *Contract of `Data.hold`, page `data/read.md`.*
- The contracts of `HoldSplines.__init__`, `check_traces`, `check_structure` (page `holds/splines.md`), `rounding_of_columns` (`holds/columns.md`), `HoldErrors.__init__` and `family_part` (`holds/enclosures.md`), with the **[warning]**s there.
- `install` and `_Loader.exec_module` work as described on the page `arith/range_monitor_torch.md`: a module in the list of `loaded_modules` runs from the rewritten text.

**Concludes.** Nothing is returned. If the call returns, the store has the result of this unit.

*In every unit:*
1. The splines are made anew from the one spline file. By conclusion 3 of `HoldSplines.__init__` all seven units hold the same numbers.
2. The boxes that are handed on are those of the data, without loss.

*Unit "columns":*
3. `check_traces` and `check_structure` have passed before the first call of `HoldSplines.columns`.
4. `rounding_of_columns` gets all cells of the count, each with its box and with J⁻(K), the whole part of J(K). J⁻(K) ≤ J(K). So its test "no mode with |n| > J⁻(K)" implies the same for J(K), whether J(K) is whole or not.
5. The three numbers that it returns are stored as hexadecimal texts, without loss. This holds also for infinity and "not a number".
6. No range monitor runs in this unit.

*Unit f_i, with f = b or X and i = 0, 1, 2:*
7. `holds/fields.py`, `holds/covers.py` and `holds/enclosures.py` run from the text that the monitor has rewritten, and their name `math` is the replacement of the monitor. The other modules, among them `holds/splines.py`, are not rewritten.
8. `HoldErrors` is new: no cell was treated, and its sums and counts are 0. Its settings are N = 18, radius of support 135, cache 8; tolerance 1.5·10⁻⁷ and chunk 800 for b, 5·10⁻⁸ and 1200 for X.
9. The place l = 0, …, k−1 of a hold belongs to the field `force_`(l+1) for b and `generator_`(l+1) for X, with two digits. `HoldErrors.__init__` tests that these are all fields of this kind (`holds/enclosures.py:241-243`), and it repeats the two tests of the splines (:244 there).
10. `family_part` is called once, for the part i of 3, with all cells of the count, their boxes, and the reader of the stored columns.
11. Its whole table is stored, bit for bit.

*Also changed:* the monitor's list of modules and Python's list of places to search for modules; after `family_part` NumPy's stop at underflow stays switched on. The process ends with the unit.

**Computes.** Nothing with rounding. A box number becomes a double, J(K) its whole part.

**Why.** *1.* :36 and :49 call the constructor anew. *2.* A number that equals a double becomes this double. Python's conversion is exact there. *3.* The two tests stand at :37, the call at :39. *4.* Python cuts towards 0, and J(K) ≥ 0. *5.* The hexadecimal text of a double is exact (`encode`, page `driver/store.md`, standing assumptions). *7.* `install` (:44) stops if one of the three modules was imported before (`arith/range_monitor_torch.py:363`). So the import at :45 is the first one and goes through the loader. The test :46-48 asks for both halves of the claim: the three names are in the list of the loaded modules, and `math` in each of them is the replacement. *8.* The object is made at :51 and used only at :52; `HoldErrors.__init__` concludes the zeros. *9.* The list of names is formed at :50 in the order of l. *10, 11.* The unit name is cut at its underscore. `Store.put` keeps type, shape and bits of each array. Single numbers were made arrays before (:53); a double and a whole number keep their value there. ∎

That the unit "columns" does not list the hold files that it reads is taken for granted; see `rounding_of_columns` (page `holds/columns.md`).

**Used by.** The driver (`driver/worker.py:376`; `driver/stages.py:46`). The stored results are read by `merge`, `checks/clauses.py:930` and `checks/side_conditions.py:208, 641`. On the conclusions rely:
- 3, 4, 2: `HoldSplines.columns`, `exact_columns`, `rounding_of_columns`;
- 7, 8, 10: `HoldErrors.__init__`, `cell_errors`, `family_part`, and the clause (M) on the page `holds/enclosures.md`.

**Open.** Nothing of its own. Handed on: the **[warning]**s under `family_part` (page `holds/enclosures.md`: the radius without margin) and `HoldSplines.columns` (page `holds/splines.md`: the missing limit for the spline tables).

## `merge` (lines 56-75)

**Assumes.**
- All seven units are done. *Caller: test `driver/run.py:251-252` before the merge starts, and `driver/worker.py:390-391` reads each unit of the plan.*
- What `Store.get` returns is what the unit has stored. *Contract of `Store.get`, page `driver/store.md`: arrays bit for bit, file sums compared.*
- The boxes and J(K) as in `run`.
- J′(K) is a whole number ≥ 0 and is given for exactly the cells of the count. *Contract of `Data.hold_error_modes`, page `data/read.md`.*
- `ctx.data.errors` gives the table of budgets, decoded and otherwise unchanged. *Contract of `Data.errors`, page `data/read.md`.* A cell of the list without an entry stops `merge_parts` (`holds/merge.py:127`).
- The contract of `merge_parts` (page `holds/merge.md`), with the **[warning]**s there.
- `ctx.params` has w₀ as an exact fraction. *Contract of `Data._parameters`, page `data/read.md`.*

**Concludes.** One output, the summary; the driver stores it as the result of the stage (`driver/worker.py:393, 400`). No stored part is changed. If the call returns:
1. `merge_parts` got for each family the three tables of the parts 0, 1, 2, each once, from this run; the boxes of the data without loss; J′; w₀; the budgets of the data; and the three numbers of the unit "columns", equal to the doubles that this unit has computed.
2. J′(K) ≤ J(K) for every cell K of the count.
3. The entry `passed` is true. So no error number is above its budget, and the monitor counted **0 events in all six parts**. Then the clause (M) on the page `holds/enclosures.md` holds, and with it the conclusions of `merge_parts` that ask for 0 events. If there was an event, the stage has no result, and no later stage can read one. Nothing is said about the unit "columns", which has no monitor.
4. The entries say exactly the numbers that `merge_parts` has returned:

| entry | form | exact value |
|---|---|---|
| `cells` | hexadecimal texts under the name "level,i,j" | the doubles eb, eX, xD of each cell of the list |
| `eps_b`, `eps_l`, `eps_Xi_frobenius`, `eps_Xi`, `round_Xh`, `eps_chi`, `ET_root`, `ET`, `round_Xi2`, `round_b`, `round_Xb` | text p/q | the fraction of `merge_parts` |
| `pin_gram` | the k×k matrix GH as hexadecimal texts, with copies of `ET`, `round_Xi2`, `round_Xh` | the doubles of GH, so it stays exactly symmetric; the same three fractions |
| `b`, `generators` | names | the k fields in the order of the rows of GH, as in conclusion 9 of `run` |
| `above_budget` | list | empty, because `passed` is true |
| `largest_ratio` | hexadecimal text | only for the reader |
| all others | unchanged | see `merge_parts`, conclusion 4 |

The fractions are the short decimal texts of doubles, not the doubles themselves (`_exact`, page `holds/merge.md`). That loss is paid there, not here.

**Computes.** Nothing with rounding: a comparison of whole numbers, and numbers written as texts.

**Why.** *1.* :59 goes once through i = 0, 1, 2 for each family; a missing table stops the call. A hexadecimal text is read back as the same double. "Infinity" and "not a number" come back too; `merge_parts` then stops at `holds/merge.py:140, 145, 146`. *2.* The test :62 goes through all cells and compares J′(K) with the whole part of J(K), which is ≤ J(K). *3.* The test :74. `passed` is formed at `holds/merge.py:155` from the list of **all** numbers above their budget and from the sum of the six counts of events. The counts are ≥ 0, so the sum is 0 only if each is 0. That each part has watched at least one operation is tested at `holds/merge.py:61`. *4.* A fraction p/q is written with its two whole numbers, a double as its hexadecimal text; both are exact. A cell is a triple of whole numbers, so different cells get different names. The driver writes the summary only after this function has returned. ∎

**Used by.** The driver (`driver/worker.py:393`). On the conclusions rely:
- 1, 2: `_stack` and `merge_parts` (`holds/merge.py:42-65, 80-157`); 2 also the charges of the hold errors (page `cells/charges.md`);
- 3: the clause (M) for `holds/enclosures.py`, `holds/fields.py` and `holds/covers.py`; `models/stage.py:155` and `final.py:241-243` test the number of events again;
- 4: `models/stage.py:152-178`, `final.py:177-179, 472-493`, `checks/clauses.py:937-939`.

**Open.** Nothing of its own. Handed on: the **[warning]**s under `merge_parts` (page `holds/merge.md`).

## Other functions

| function | lines | what it is |
|---|---|---|
| `units` | 19-20 | glue: the seven names; used by the driver |
| `_splines` | 23-25 | part of `run`: a new `HoldSplines` from the data file |
| `_boxes` | 28-29 | part of `run` and `merge`: the box of each cell as four doubles; without loss, see `run`, conclusion 2 |

No function of this file is a proposal, and each one is called.
