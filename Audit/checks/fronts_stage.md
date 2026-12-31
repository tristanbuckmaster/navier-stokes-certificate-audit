# checks/fronts_stage.py

The elimination of the large matrices keeps copies of a few small elimination steps (*fronts*). This file collects the stored copies of each block and lets `checks/fronts_exact.py` test them in whole numbers.
**This is evidence on a sample. No estimate rests on it**, and it may not be named as a supplier. Which fronts are stored is said in the first lines of `Audit/checks/fronts_exact.md`.
The file itself computes nothing. The stage is `front_check` (`driver/stages.py:66`); `final.py:155-162` demands that it passed.

## `units` (lines 14-15)

Exact. The names of the blocks 0, 1, …, l_*: the letter l and the number with at least two digits. *Assumption:* l_* is the last block. *Caller: the parameter `l_star`; its agreement with the matrices is a clause (`checks/clauses.py:806-808`).* *Callers:* `merge` (:53) and the plan of the stage (`driver/stages.py:66`).

## `front_files` (lines 18-33)

**Assumes.** The stages `trees` and `tree_parts` are finished and their arrays are still there. *Caller: `driver/stages.py:66` makes this stage depend on both; the arrays of a stage are removed only after all stages that read it are complete (`driver/run.py:260-267`).* A removal by hand (`__main__.py:64`) is possible; then fronts are missing, see below.

**Concludes.** One output: a list of pairs (name, path) for one block, in a fixed order. No file is changed. For each pair:
1. The file lies in the folder `fronts` of the unit "l…" of the stage `trees`, or of a part of this block in the stage `tree_parts`.
2. It has the checksum that was written down when the unit was closed; else an error stops the unit (*contract of `Store.checked`, `Audit/driver/store.md`*).

For a part it is also demanded that the part is complete (:26).
**What it does not say:** that all stored fronts are in the list.
- A front of the unit in `trees` that is missing is not noticed. The same holds for parts after a removal by hand, because then only the text files are compared (*contract of `Store.unit_done`, `Audit/driver/store.md`*).
- The parts of blocks l ≥ 100 are left out, because the pattern at :11 has exactly two digits, and the name of such a part has three (`count/tree_stage.py:208-209`). On this data the last block is 78 (`LIMITS.md`, section 0), so none is left out.

Both only make the sample smaller. No conclusion of another page speaks about the number of tested fronts, so this is no hole.

**Computes.** Names and lists.

**Why.** By reading.

**Used by.** `run` (:39).

**Open.** Nothing.

## `run` (lines 36-43)

Exact. For one block it calls `check_file` for each file of `front_files` and stores the list of the results, with block and name. A front that fails gives a record with "dominant" false; it does not stop the unit. *Assumption:* `check_file` returns a record for every file (`Audit/checks/fronts_exact.md`, table "Other functions", row `check_file`: every error gives "not dominant"). A block without stored fronts gives an empty list. *Caller:* `driver/worker.py:376`.

## `merge` (lines 51-59)

Exact. It joins the records of all blocks. "Passed" is true, and the function returns, exactly if there is at least one front in the whole run (`checks/fronts_exact.py:212`) and each front in the lists passed `check_front`. A block may have none. Numbers that were stored as hexadecimal text are turned back into doubles; they are only for the record. *Assumption:* the unit of each block has stored its list; else reading it stops with an error. *Caller:* `driver/worker.py:393`. *Used by* `final.py:155-162`.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_decoded` | 46-48 | part | the texts of a record, except "front" and "error", as doubles; in `merge` |
