# count/assembly.py

The stage `assembly`. It reads the eliminated blocks 0, …, l_\*, builds the index, lets `assembly/index_checks.py` test it, and runs the last elimination (`assembly/final_system.py`). Then it compares the counts and stores the result.
It forms no matrix itself. It supplies four things to others: the order of the steps, the digests of the files, the shift δ, and the statement that the stored result belongs to this run.
Its result `assembly` is read by `count/count.py:306-307` and `checks/clauses.py:810, 816`.
Read a second time on 29 December 2026: every section against the source, the suppliers at their lines. The contracts of the functions that are called (`sweep_phase`, `check_index`, `index_of_run`, `block_numbering`) were read, not proved again. No program was run and no data file was opened.

**Constants (lines 23-26).** `SHIFT` is the double nearest to 10⁻¹⁹, `SHIFT_MAX` the one nearest to 10⁻¹⁵, `RETRY_FACTOR` is 10⁴. `GROUP_BOUNDS` is [0, 1]: block 0 is real, the blocks 1, …, l_\* are complex. `count/count.py` has its own copies of the middle two (:18-19).

## `_blocks` (lines 46-65)

**Assumes.** The stage `trees` is complete. *Specification of the driver: a stage starts after the stages it names (`driver/stages.py:57-58`, `driver/run.py:234-237`). Tested again here: `Store.summary` and `Store.checked` stop if a list of finished files is missing (`driver/store.py:184-190`).* Each unit stored `block.json`, `tree.json`, `root.npz`, `root.json` (`count/tree_stage.py:322-337`). `map` returns the lists in the order of `paths`, so the record and the root that :62-63 joins belong to the same unit. *Specification: `Audit/Common/Assumptions.md`, section 8, P5.*

**Concludes.** Output: a table with one entry for each block number l that stands in some record: the record, the tree, the index, and the two paths of the root. All four parts of an entry come from one unit. Each file has the digest that was noted when its unit was closed (`Store.checked`, `Audit/driver/store.md`). Tree and index are equal to those that `count/tree_stage.py:323` stored (`typed` and `untyped`, same page); arrays come back as lists. The record is the text form: whole numbers are whole numbers, doubles are still hexadecimal texts. Only its whole numbers `l` and `n_neg` are used in this file. If two units had the same l, the later one would replace the first without a message. *This does not happen: the units are made one for each l (`count/tree_stage.py:269-271`).*

**Computes.** Nothing.

**Used by.** `run`, line 124; the self-test, `checks/selftest_stage.py:1935, 3174`.

**Open.** Nothing.

## `_common` (lines 86-96)

Exact. The constants for the index: l_\*, q, m, H₀, the largest level of a cell, the two bounds for τ, the table Q, the table of the mode rule, and for each cell its box, J, shifts, coupling and `tau_factor`. **`tau_factor` is the number `taufac` of the list of cells** (:90), unchanged. For the error budget it gives l_b and, for each cell, whether the three hold numbers are present; an absent cell counts as "not present". *Assumes* the reader of the data (`data/read.py`). **Used by.** Line 143; read as `index["cells"]`, `index["budgets"]` and so on in `assembly/index_checks.py`. Also the self-test, `checks/selftest_stage.py:1983, 3190`. **Open.** Nothing.

## `_inputs` (lines 99-101)

Exact. For block l: "budgets" is always true; "holds" is true if the block has folders of hold columns; `port_families` is the number of port folders of the run of options that contains l in the data. Leaves of a range read the number that belongs to the **first** block of the range (`count/leaf_stage.py:79`); see `run` on the page `count/leaf_stage.md`. So the branch of `assembly/index_checks.py` for blocks without budgets is not reached in this stage. **Used by.** Line 143; the self-test, `checks/selftest_stage.py:1983, 3191`. **Open.** Nothing.

## `_decoded` (lines 104-113)

Exact. It undoes `encode` for doubles: a text that begins with "0x" or "-0x", or is "inf", "-inf", "nan", becomes that double. Everything else stays: whole numbers, texts, and **fractions, which remain texts**. Lists that were tuples stay lists. *Assumes* that no other text looks like this. **Used by.** Lines 136-140; `count/count.py:156, 306, 317`; `checks/clauses.py:810, 816`; the self-test, `checks/selftest_stage.py:1966-1973, 3182-3187`. **Open.** Nothing.

## `run` (lines 116-162)

**Assumes.**
- The files of the stages `trees`, `global_leaf`, `exterior`, `plane_patches`, `weights` are complete. *Specification of the driver (`driver/stages.py:57-58`, `driver/run.py:234-237`).* That they are unchanged is tested when they are read (`Audit/driver/store.md`).
- `sweep_phase` keeps its contract for the three phases (`Audit/assembly/final_system.md`), `check_index` its own (`Audit/assembly/index_checks.md`), `index_of_run` its own (`Audit/assembly/index_layout.md`).
- `run_ranks` returns the results in the order of the processes, and raises if a process fails before it has handed over its result. *Its lines `driver/ranks.py:71-102`. A failure after that is not noticed. It does no harm: `sweep_phase` had then ended, with its files written.*
- The three phases find the files that the earlier ones wrote. *All use the folder of this unit (:126), which is empty at the start (`driver/run.py:137`).*

**Concludes.** No return value. The input files are not changed. If the call ends, then:
1. *Blocks.* There is a root for each block 0, …, l_\*, and no other (:125). Block 0 is given as real root, the others as complex roots, each under its number.
2. *Order.* First the phase "table", then the tests of the index, then "complex", then "real". So **nothing is eliminated in the last system before the index has passed** (:144).
3. *Index.* It was made in this run from the stored indexes of all blocks, from skeletons built anew (:133), from the two reports of the pointwise tests, from the credit rows and the patches. Its outcome is "PASS".
4. *Shared key.* The key of the shared data is the same for all blocks (:145-147). **It covers less than it seems.** It is a key of 64 bits (`cells/leaf_data.py:31-33`), so equal keys do not strictly imply equal data. If several units made one block, it is the key of the first unit only (`cells/block_leaves.py:604-614`). And it is formed from the boxes, the table Q and the 21 options in `cells/block_leaves.py:467-469`. Not in it are `eta_cap`, `port_reach`, `port_reach_low`, `l_ports_low`, `band_ports`, `c_raise`, `l_raise`, `closing_far`, `closing_far_root`, `row_weights`, `common_part`, `volume_retries`, `split_large`. *Raise, row weights and port rules, as they are stored with the leaves, are tested at `assembly/index_checks.py:708-764`. All options in the data are compared at `count/count.py:98-118`: they agree with those of block 0 except for the nine names in `PER_BLOCK_OPTIONS`.*
5. *Counts.* For each l ≥ 1 the last system carries the number of negative directions that the tree of block l found, and the same for block 0 (:152-154).
6. *Shift.* The double δ is `SHIFT`, it is ≤ `SHIFT_MAX`, eps is 0, and the largest residual of the **real** stage is below 10⁴·δ (:155-157). A residual that is not a number fails, and so does +∞; a negative one would pass here. The residual of the **complex** stage is not tested here; *`count/count.py:52-56` tests both, and also ≥ 0.*
7. *Partner modes.* The comparison of the partner modes was made, for at least one variable (:156), and the outcome of the last system is "PASS" (:158).
8. *Stored.* `assembly` holds the index result and the result of the real stage **of this run**, with the same numbers; the keys of the index, if there are any, stand in an array beside it. Doubles are written exactly. Arrays and tuples become lists, fractions and the keys of tables become texts (`_storable` and `encode`, `Audit/driver/store.md`).

If any test fails, nothing is stored under `assembly`, and the unit is not closed. Files of the phases can remain in the unfinished folder; it is removed before a new start.

**Computes.** Nothing in doubles, except the comparison 10⁴·δ. The product is rounded once; the bound is a choice of the program, so this does not matter.

**Why.** Read off from the lines. For 8: `index` and `final` are the objects of :143 and :151, and `_storable` (:68-76) only turns arrays into lists.

That the options outside the shared key need no more than the tests in 4 belongs to `assembly/index_checks.md` and `count/count.md`.

**Used by.** `count/count.py:306-307` and all that follows from it; `checks/clauses.py:810, 816`; `Audit/assembly/final_system.md`, `sweep_phase` (order, digests, shift, index check).

**Open.** Nothing of its own. Handed on: the **[warning]**s named under `sweep_phase` (page `assembly/final_system.md`).

## Other functions

| function | lines | what it is |
|---|---|---|
| `units` | 29-30 | glue: one unit |
| `_block_files` | 33-43 | part of `_blocks`: reads one record, tree and index |
| `_storable` | 68-76 | part of `run`: arrays become lists, for the store |
| `_mode_rule` | 79-83 | part of `_common`: the table of columns of the cells and the last block of each depth |
| `_phase` | 165-167 | glue: calls `sweep_phase` in one process |
| `merge` | 170-172 | glue: hands on the stored summary with "passed" true. The unit is closed only if `run` has ended, so this is right |
