# exterior/stage.py

The stage `exterior`. It runs the pointwise tests for the modes above the resolved blocks once more with the charges of the field v0 (`exterior_labels`), and computes the admissible charges near the plane (`admissible_charges`).
It forms no number itself. It supplies: the right objects go to both functions, the range monitor was on, the digests of the charges, and the verdict.
Results: `labels`, `plane_credit_rows`. They are read by `count/assembly.py:137-139`, `count/count.py:335-336`, `final.py:132-137`, `checks/clauses.py:511`.
Read a second time on 29 December 2026: every section against the source, the suppliers at their lines. The contracts of the three functions that the stage calls were read, not proved again. No program was run and no data file was opened.

## `arrays_digest` (lines 13-16)

Exact. The SHA-256 of the bytes of the arrays in the order of their names; names, shapes and types are not in it. For the same arrays it is the same value as that of `count/global_stage.py:11-16`, since both write the numbers row by row. **Used by.** Line 36. **Open.** Nothing.

## `run` (lines 23-42)

**Assumes.**
- `tail_enclosures`, `certificate_cells` and `tail_tests` (called by `tail_state`, `weights/stage.py:26-30`), `exterior_labels` and `admissible_charges` keep their contracts (`Audit/weights/tail.md`, `Audit/exterior/labels.md`, `Audit/plane/admissible_charge.md`).
- What "0 events" says about the modules that the range monitor rewrote. *Contract of `report`, `Audit/arith/range_monitor_numpy.md`. It is installed at `driver/worker.py:340-342`, before the modules of the stage are loaded; the prefixes stand at `driver/stages.py:55-56`. It is not switched off in this stage.*
- The parameters (:26, 31, 33-34) are those of the data. *Caller: `data/read.py:1171-1182`. Line 26 joins the parameters of the stages to those of the theorem; no name can stand in both (test `data/read.py:1180-1181`).*

**Concludes.** No return value. If the call ends:
1. *Monitor.* It was active, and the modules `exterior/labels.py` and `plane/admissible_charge.py` were rewritten by it (:24). The five modules of the weights are tested in `tail_state` (`weights/stage.py:17`). The report is read **after** both functions (:35), so it covers all their numbers; after it only digests are formed. It has no event (:37, 39, 42).
2. *Same objects.* All enclosures and cells come from one call of `tail_state` in this process. `exterior_labels` gets `enc`, the cells and the table of the weights; `admissible_charges` gets `enc` and `cc`, which `tail_state` made from the same cells and table. The tests of the far weights were run in the same call, and their verdict must be true (`plane/admissible_charge.py:53`). `exterior_labels` gets the stored suprema of the deactivated terms and the stored charges of the stage `global_leaf`, with `lb` as whole number.
3. *Verdict.* `labels`["passed"] is true only if `exterior_labels` said so and no event was seen. Both must be true (:42). The "passed" of the credit rows says only that no event was seen; `admissible_charges` has no other verdict, since it stops if a test fails.
4. *Digests.* `glob_D` is the digest of the charges that were used, without `lb`. `deactivated_D` is the digest of the suprema that were used. *`count/count.py:335-340` forms both again from the stored arrays, and `check_exterior` demands that they agree (`count/count.py:194-198`).* The two functions do not change these arrays (their pages), so the digest formed after the calls is that of the numbers used.

The two results are stored before the verdict is demanded (:40-42). If it fails, the unit is not closed (`driver/worker.py:377-386`), so no later stage reads them (`Audit/driver/store.md`, `Store.checked`).

**Computes.** Nothing.

**Why.** Read off from the lines.

**Used by.** `count/assembly.py:137-139`; `count/count.py:335-336`; `final.py:132-137, 231-245, 528-530`; `checks/clauses.py:511`, which compares the entries with a second computation; `Audit/exterior/labels.md` and `Audit/plane/admissible_charge.md`, as caller.

**Open.** Nothing of its own. Handed on: the **[warning]**s under `exterior_labels` (page `exterior/labels.md`) and `admissible_charges` (page `plane/admissible_charge.md`).

## Other functions

| function | lines | what it is |
|---|---|---|
| `units` | 19-20 | glue: one unit |
| `merge` | 45-48 | glue: joins the two stored results; "passed" is true only if both are. `final.py:155-162` demands it |
