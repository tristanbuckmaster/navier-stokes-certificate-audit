# driver/store.py

The memory between the stages. Each stage writes its results as files in a folder, later stages read them. Nearly every page relies on two properties: **a number that is read is the number that was written**, and **a file that is read is the file that was written**.
The file computes no number of the problem.
Read a second time on 29 December 2026: every section against the source, all callers looked up by search. The second reader tried `typed`, `untyped`, `encode` and `Store.put` on a few hand-made objects, not on results of a run. The release of arrays (`release` and its parts) was read, but it has no contract here.
A *unit* is one independent piece of a stage. While it runs, its files stand in a folder "….tmp". When it ends, the folder gets its final name and a list `DONE` with the SHA-256 of each file. A finished stage has such a list too, `COMPLETE`.

**Standing assumptions.** Python writes the hexadecimal text of a double exactly and reads it back exactly; JSON keeps whole numbers and texts; NumPy keeps the bytes of an array in an `.npz` file; the disk gives back what was written, or the digest differs. *Specification; see `Audit/Common/Assumptions.md`, section 6.* Two different files with the same SHA-256 are not considered.

## `encode` (lines 32-49)

**Assumes.** Doubles have type `float` or a NumPy type of at most 64 bits. A longer type would be rounded to a double at :39. *Searched: long doubles are made only in `bounds/bernstein.py:162`, `weights/functions.py:122, 149` and `count/conformity_geometry.py:572-573` (and in a test, `arith/float_checks.py:110-117`). The first is called only from `weights/functions.py:131, 134, 149, 150`. All results become doubles at `weights/functions.py:127-128, 151` and `count/conformity_geometry.py:574`, long before anything is stored.*

**Concludes.** Output: an object that JSON can write. The argument is not changed.

| given | written |
|---|---|
| truth value of Python, nothing, text | unchanged |
| whole number, also of NumPy | whole number |
| double, also of NumPy with 16, 32 or 64 bits | hexadecimal text, exact; also "inf", "-inf", "nan" |
| fraction | text "p/q", or "p" if it is whole |
| table | table with keys turned into text |
| list, tuple | list |
| ball of Arb | midpoint and radius as fractions, exact |
| anything else, also a truth value of NumPy and an array | error. `Store.put` has opened the file before (:152-153), so an empty file can stay in the folder "….tmp". The unit is not closed, so nobody reads it |

What is lost: the difference between tuple and list, the type of keys, and whether a text was a fraction. Two keys with the same text would become one. The reader must know what a text means: `_decoded` (`count/assembly.py:104-113`) turns only hexadecimal texts and "inf", "-inf", "nan" back. **A fraction must not be read with `float.fromhex`**: the text "10" would give 16, and "3/2" an error. *Some readers call it on every text they get. For these the writer was looked up, and the texts are doubles: `adjoint/norms_stage.py:115-119`, `adjoint/adjoint_stage.py:167-168`, `defect/projected_stage.py:85-87`, `weights/stage.py:22-23`, `checks/side_conditions.py:284`, `checks/clauses.py:424-425`, `bounds/stage.py:27`, `models/stage.py:35`, `holds/stage.py:60`, `cells/leaf_setup.py:373`, `checks/fronts_stage.py:48`.*

**An infinite number or "nan" is not refused here.** It is refused by `typed`.

**Computes.** The two ends of a ball: man·2^exp as fraction, exact.

**Why.** Read off from the lines.

**Used by.** `Store.put` :153 and `Store.close_stage` :314, so by all summaries; `count/count.py:314`.

**Open.** Nothing.

## `as_double` (lines 63-65)

Exact. Reads the hexadecimal text of a double, also "inf" and "nan". *Assumes* a text of this kind; both callers test it (`count/assembly.py:111`, `count/geometry_stage.py:83`). **Used by.** `count/assembly.py:112`, `count/geometry_stage.py:84`. **Open.** Nothing.

## `file_checksum` (lines 75-80)

Exact. The SHA-256 of the whole file, read now. **Used by.** This file; `final.py`, `driver/worker.py`, `driver/code.py`, `driver/data_hash.py`. **Open.** Nothing.

## `package_checksum` (lines 83-99)

Exact. One SHA-256 for all files of the program: every file below the folder of the package except `.pyc` files and the folders `__pycache__`, and the `README.md` beside it. It is formed from the sorted list of names and digests, so it depends on names and contents only. Compiled code in `__pycache__` is not in it. **Used by.** `driver/worker.py:347-348`, `final.py:831`, `checks/side_conditions.py:742`, `checks/selftest_stage.py:109, 154`. **Open.** Nothing.

## `Store.put` (lines 144-153)

**Assumes.** The store belongs to the running unit. *Caller: `driver/worker.py`.*

**Concludes.** Writes at most two files into the folder of the unit: arrays as `.npz`, **bit for bit** with type and shape, and the summary through `encode`. Accepted are arrays of doubles, complex numbers, whole numbers, truth values and texts; any other entry raises an error before the array file is written. An array with the name `file` also stops the call, since NumPy uses this word itself. A second call with the same name replaces the first. An array may contain infinite values or "nan"; this is not tested.

**Computes.** Nothing.

**Used by.** Every stage.

**Open.** Nothing.

## `Store.digest` (lines 156-176)

**Assumes.** A file with the same size, the same time of last change (in nanoseconds) and the same number on the disk as before has the same content. *Specification of the file system, for files that nobody changes on purpose.* That files are read back without change is a standing assumption (`Audit/Common/Assumptions.md`, section 6).

**Concludes.** Output: the SHA-256 of the file. It is computed, or taken from a table if the three marks agree with those noted at the last computation. So a change on the disk that leaves the three marks as they are (a fault of the disk) is **not** seen here, when the digest was computed before. It is seen by `file_checksum`, which `Store._fresh` uses before arrays are deleted.

**Computes.** Nothing else.

**Used by.** `Store.checked`, `Store.unit_done`, `Store.close_unit`.

**Open.** Nothing.

## `Store.checked` (lines 178-192)

**Assumes.** `Store.digest`. And no file is changed between this call and the reading by the caller, or later in the same process: the test is made once for each file and process (:182). *Specification: only the running unit writes, and only into its own folder.*

**Concludes.** Output: the path of the file. If the call returns, the file stands in the list `DONE` of its unit (or `COMPLETE` of its stage), and its digest is the listed one. So the unit was finished, and **the file is the one that was there when the unit was closed**. A missing list, a file that is not listed, or another digest stops the call.

**Computes.** Nothing.

**Used by.** `Store.get`, `Store.summary`; directly `count/assembly.py:55-57, 128-129`, `count/tree_stage.py:80, 98, 301`, `checks/fronts_stage.py:32`, `checks/data_conditions.py:770`, `checks/side_conditions.py:167, 482, 485, 553`; also the self-test, `checks/selftest_stage.py:1942-1943, 2780-2781, 2960, 2984-2985, 3120, 3180`.

**Open.** Nothing.

## `Store.get` (lines 194-210)

**Assumes.** As `Store.checked`.

**Concludes.** Output: the pair (arrays, summary) of one name, each checked first. The arrays are equal to the written ones, bit for bit. The summary is the encoded one: doubles are still texts. If one of the two files does not exist, its place is empty, **without a message**; if both are missing, the call stops. So after the arrays of a unit were released (deleted), a reader gets "no arrays" and must fail itself. *An empty value has no entries, so a reader that takes an array from it stops with an error. The second reader looked at the calls that use arrays: they take entries by name, or hand the table to a function that does. One replaces the empty value by an empty table (`defect/defect.py:323`); an array that is named in the summary is then missing there too.*

**Computes.** Nothing.

**Used by.** Nearly every stage.

**Open.** Nothing.

## `Store.summary` (lines 239-241)

Exact. The merged summary of a finished stage, checked against `COMPLETE`; doubles are texts. **Used by.** For example `count/assembly.py:52, 138`, `count/count.py:306`, `weights/stage.py:21`. **Open.** Nothing.

## `Store.path` (lines 212-219)

**Concludes.** It returns the path of a file. At the first use of a unit or a stage it notes the digest of its list `DONE` or `COMPLETE`, or that there is none. What the notes are good for stands under `Store.require_current`.

**Open.** Nothing.

## `Store.units_read` (lines 225-227)

**Concludes.** It returns all notes of `Store.path`, sorted. **Used by.** See `Store.require_current`. **Open.** Nothing.

## `Store.require_current` (lines 229-237)

**Concludes.** It gets notes of `Store.path` and stops if one of them is no longer true, or if there was no list. So: **if it passes, every unit that was read was finished when it was read, and its list is still the same.** So it has not been made again with other files.

A caller that opens a file without `path` is not noted. *All readers above go through it.* A child process has a store and notes of its own, which are not joined to those of the unit. *The only place where a child makes one is `count/leaf_stage.py:44`; there the parent reads the same result itself (`:65`), and each child tests that its notes stand in the parent's (`cells/block_leaves.py:728-730`).*

**Used by.** `driver/worker.py:381-391`: the notes are stored with each unit, and tested before a merge; `final.py:758-794`, called at `:845`, tests those of all stages before `final` once more.

**Open.** Nothing.

## `Store.unit_done` (lines 244-258)

**Concludes.** Output: true only if the unit has a list `DONE` that can be read, and every listed file exists with the listed digest. After a release only the `.json` files are compared, since the others were deleted. The digests come from `Store.digest`, so its assumption is needed here too. Additional files in the folder are not noticed; `Store.checked` refuses them.

**Used by.** `driver/run.py:173, 189, 211, 213, 220-221, 240, 248, 251` (which units still have to run, and whether the needed ones are done); `driver/data_hash.py:163, 173`; `driver/arithmetic.py:35`; `count/tree_stage.py:76, 97, 261, 289`; `checks/fronts_stage.py:26`.

**Open.** Nothing.

## `Store.close_unit` (lines 260-272)

**Assumes.** Only one process closes a unit. *Specification of the driver.*

**Concludes.** `close_unit` gives the folder its final name and then writes `DONE` with the digest (`Store.digest`) of **every** file in it, subfolders included. So files that a unit writes by itself, without `Store.put`, are in the list too, for example the leaves (`cells/block_leaves.py:824`) and their index (`count/leaf_stage.py:92`). The list appears last and in one step, so a unit that was interrupted has no list and counts as not done.

**Used by.** `driver/worker.py:386`, only after the unit and its tests have ended without error; `bounds/stage.py:105`, for the joined result of that stage.

**Open.** Nothing.

## `Store.clear_unit` (lines 274-278)

**Concludes.** It deletes both folders of a unit. With `driver/run.py:137, 173`, which clears a unit before each new start, no file of an earlier attempt stays.

**Used by.** `driver/run.py:137, 173`.

**Open.** Nothing.

## `Store.close_stage` (lines 310-320)

**Concludes.** Writes the merged summary through `encode`, then `COMPLETE` with fresh digests of all files that stand directly in the folder of the stage (not of the units, which have their own lists). `COMPLETE` appears last and in one step.

**Used by.** `driver/worker.py:400`, after the merge has ended without error.

**Open.** Nothing.

## `Store.bind_stage` (lines 112-127)

Exact. At the first start of a stage it notes the digest of its code. A later start with other code stops. So all units of a stage are made by the same code. What counts as its code is decided in `driver/code.py`. **Used by.** `driver/worker.py:346`, `driver/run.py:163, 241`. **Open.** Nothing.

## `typed` (lines 420-440)

*This section also has the contract of the inverse function `untyped`.*

**Assumes.** The object consists of tables, lists, tuples, whole numbers, truth values, texts, "nothing", doubles, fractions and arrays of such numbers. No table has exactly one entry whose key is one of the four marks of :425-439, as text. *By a search of the program no other place writes such a key; `checks/data_conditions.py:681` only reads one.*

**Concludes.** `untyped`(`typed`(x)), also with writing and reading as JSON between, is **equal to x**:
- tables with their keys (also tuples and numbers as keys) and their order, tuples as tuples, lists as lists;
- whole numbers, texts and fractions exactly, doubles bit for bit, also −0;
- an array comes back as nested lists with the same numbers (an array without axes as one number), a NumPy number as a Python number.

**An infinite double or "nan" stops `typed`** (:437), so none is ever in an index of the leaves or trees. A set or a complex number stops the writing; a long double stops `typed` itself. **An Arb ball does not always stop:** `typed` leaves it as it is, and `Store.put` (`count/tree_stage.py:323`) would write it as a table of two fractions, which does not come back as a ball. So balls are excluded by the assumption, not by a test. *`count/leaf_stage.py:92` writes the index of the leaves without `encode`, and there a ball stops the writing. The index of the tree is made from these.*

When written with sorted keys (`Store.put`, :153), a table with text keys comes back in the order of its keys, not in the old order. *The tables with other keys are stored as lists of pairs and keep their order.*

**Computes.** Nothing.

**Why.** Each kind of object gets its own mark, or stays as it is; `untyped` undoes the four marks. By induction on the depth.

**Used by.** `count/leaf_stage.py:92` with `count/tree_stage.py:81, 99`; `count/tree_stage.py:323` with `count/assembly.py:43` and `count/count.py:324`. That is the way of the book of each leaf, see `Audit/assembly/index_layout.md`.

**Open.** Nothing.

## `untyped` (lines 443-459)

The inverse of `typed`. Assumptions, conclusion, proof and callers stand there. **Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_ball_ends`, `_dyadic` | 52-60 | parts of `encode` |
| `as_rational` | 68-72 | exact: whole number, hexadecimal double or "p/q" as fraction. no caller found |
| `Store.__init__`, `stage_dir`, `unit_dir`, `open_dir`, `_listing` | 105-109, 130-141, 221-223 | glue: names of folders |
| `Store.planned_units`, `put_plan`, `plan` | 280-305 | glue: the list of units of a stage. A plan is never replaced by one with other units; for some stages it may grow |
| `Store.stage_complete` | 307-308 | glue: asks only whether `COMPLETE` exists |
| `Store.release`, `_fresh`, `_release_folder`, `_mark_released` | 322-389 | glue: deletes arrays that are no longer needed, after all listed files were read again and compared (or after a stored audit that covers all files). Lists and `.json` files stay |
| `released_mark` | 392-408 | glue: whether such a release was noted properly |
| `_remove` | 411-417 | glue: deletes a folder |
