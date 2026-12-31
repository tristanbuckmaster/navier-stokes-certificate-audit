# data/checks_stage.py

The stage `data_checks`. It reads the small data files behind the readers at :23-29, and every model, hold and port file, so that the tests of `data/read.py` run on them. (The files of the fields are read by the stage `format`.) For the port files it adds one test of its own: all entries are finite.
It computes nothing. The stage runs early (`driver/stages.py:41`), and `final.py` demands that it passed (`driver/stages.py:77-80`, `final.py:155-162`).
A line number without a file belongs to this file.
Read a second time on 29 December 2026: every section against the source, the called readers and the later uses at their lines. No error was found. Not checked: the proofs on the page `data/read.md`, the NumPy documents, and the data. No program was run.

## `units` (lines 8-10)

Exact. Three fixed names, and one name for each folder of port files. *Contract of `Data.port_folders`, page `data/read.md`: all folders 000, 001, …* **Used by.** The driver, `merge`. **Open.** Nothing.

## `_check` (lines 18-51)

**Assumes.**
- `Data.port_cells` lists all files of a folder, and `Data.port` returns all matrices of a file. *Contracts, page `data/read.md`. All folders together have 75799 files (test `data/read.py:1029`).*
- NumPy's `isfinite` is false for infinity and for "not a number", and for a complex number if one part is of this kind. *Specification: `Audit/Common/Assumptions.md`, section 8, N33.*

**Concludes.** One output, the number of files; it is only for the record. If the call returns for a unit "ports/f":
1. Each file of the folder f belongs to a cell of the mesh, and was read by `Data.port`, with its tests.
2. **Every matrix of the kinds w and u in these files consists of real or complex floating-point numbers, and all its entries are finite** (*test* :47-48).
3. If the folder has a file, it has at least one matrix (*test* :50).

For the unit "models" the model of every cell of the mesh was read, for "holds" the hold file of every cell that has one, and for "small" the files behind the readers in :23-29. For these three the conclusion is only: the readers returned, so their own tests passed (page `data/read.md`).

**Not concluded.**
- *The number format.* Any floating-point format passes, also 32 bits. *Who uses the entries must say what it does with them; page `cells/columns.md` calls the change from 32 to 64 bits exact.* Whole numbers are refused.
- The lists of positions and the names of the ports are not looked at here. A hold may have entries that are not finite; *tested at `checks/side_conditions.py:187-199` with `:599-600`.*
- That a file is the same when a later stage reads it. *Test of the checksums in `final.py:332-344`, for files that the later unit notes (`Audit/Common/Assumptions.md`, section 8, N27); N9 in `Audit/Common/Assumptions.md`, section 8.*

**Computes.** Nothing.

**Why.** The loops :42-49 go over all cells of the list, both kinds and all modes. The test :47 stops at the first matrix that fails. A matrix without entries passes. ∎

**Used by.** `run` (:15). Conclusion 2: pages `cells/columns.md` and `data/read.md` (`Data.port`). The list of the files that were opened: `driver/worker.py:381`, page `driver/worker.md`.

**Open.** Nothing.

## `merge` (lines 54-56)

Exact. It adds the numbers of files and sets "passed" to true. This is right: a unit whose test failed has no stored result, and reading it stops the call (page `driver/store.md`, `Store.get`). **Used by.** `driver/worker.py:393`; `final.py:155-162`. **Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `run` | 13-15 | glue: calls `_check` and stores the number |
