# count/leaf_stage.py

The stage `leaves`. The file `leaf_ranges.json` lists ranges of blocks, each with a list of cells or with "all cells". Each range is one unit. The unit makes the matrices of all its cells and blocks (`cells/block_leaves.py`, `leaves_of_blocks`) and stores for each block a list of what was made, the *index of the unit*.
This file forms no number. It supplies two properties to the trees: every active cell is there exactly once, and the units of a block are found again.
Results are read by `count/tree_stage.py:64-102`.
Read a second time on 29 December 2026: every section against the source, the argument for `check_cover` done again, the suppliers at their lines. The contract of `leaves_of_blocks` was read, not proved again. No program was run and no data file was opened; what is said about the data is taken from `LIMITS.md`, section 0, and from N27 in `Audit/Common/Assumptions.md`.

## `run` (lines 68-93)

**Assumes.**
- `leaves_of_blocks` keeps its contract (`Audit/cells/block_leaves.md`).
- The options in `block_options.json` are the same for all blocks of the range. The setup is made with the options of the **first** block of the range (:79-80, `cells/leaf_setup.py:380-381`) and serves all its blocks. No line tests this, except for the port folders. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27 (d)).* On this data it is so: the options have two groups, blocks 0 to 35 and 36 to 78, and none of the 47 ranges crosses from one to the other (N27). For other data compare `count/leaf_ranges.json` with `count/block_options.json`.

**Concludes.** No return value. If the call ends:
1. The unit has formed exactly the blocks from `first` to `last` of the range whose name it bears. The number of the range is read from two characters of the name (:71), but then the whole name is compared (:73). With 100 ranges or more the stage stops; it never takes a wrong range.
2. For no block and no cell a failure was reported (:87). So each chosen cell has its matrix in each block where it is active.
3. For each block the index of the unit is stored so that reading gives the same numbers, names and order; arrays come back as lists (`typed`, `Audit/driver/store.md`). An infinite number, or one that is not a number, stops the call.

**Computes.** Nothing.

**Why.** Read off from the lines.

*A range over two groups of options.* Its later blocks would be formed with the options of the first one. Only the options in `PER_BLOCK_OPTIONS` (`count/count.py:23`) and the numbers of hold and port folders can differ (test `count/count.py:98-118`).
- *Port folders:* no harm. All blocks with ports lie in the run of block 0, and the units that made their leaves read all port folders (`assembly/index_checks.md`, `check_summaries_mode_keys`).
- *Hold folders:* their number decides only whether the setup has columns at all (`cells/leaf_setup.py:402-408`). That the number read is the one of the block is not tested. But the hold columns of each leaf are compared with the hold data of its cell (`assembly/index_checks.py:638-639, 816, 831-834`), so a leaf without its hold columns is noticed.
- *The raise of c, the row weights, the reach of the ports for far blocks, and the other names of that list:* the tests at `assembly/index_checks.py:708-764, 1074` do not close this. They take the raise, the row weights and the reach that are stored with the leaves (`cells/block_leaves.py:569, 583, 600`, `assembly/index_layout.py:113-125`), so the options that were **used**, not those that the data give for the block.
- *What it can touch.* The count works with the raise and the weights τ that were used (`assembly/index_checks.py:719-731, 1070-1082`), so it stays consistent. The test of the error budgets (`checks/side_conditions.py:387-431`) is not touched: the budgets take the nominal row weight (`cells/leaf_setup.py:238-239`, `cells/leaf_data.py:322`) and options that are equal in all runs (`count/count.py:108-109`).

A cell that the list names twice is computed twice; see `check_cover`.

**Used by.** `count/tree_stage.py:80-81, 98-99`. Conclusion 2 is used by `assembly/index_checks.md`, `check_summaries_complete`.

**Open.** Nothing.

## `check_cover` (lines 96-110)

**Assumes.** `last`(K) is the last block that is resolved on the cell K. *Contract of `BlockRules.last_block`, `Audit/cells/leaf_setup.md`. The setup here is that of block 0; the number depends only on l_\* and the weight table, so it is the same in the setup of every range.*

**Concludes.** No output, nothing changed. If the call ends, then for each block l = 0, …, l_\*:
- some range contains l;
- if one of the ranges with l says "all cells", it is the only range with l;
- otherwise the lists of cells of two different ranges with l have no cell in common, and together they contain every cell K with `last`(K) ≥ l.

So **every active cell of block l lies in exactly one range with l**.

Not concluded:
- *A cell named twice inside one list.* The lists are turned into sets (:107), so this is not seen; neither is it at `data/read.py:910-919` or `cells/block_leaves.py:895`, which keeps a repeated cell. On the data at hand it does not occur; that no list names a cell twice is taken for granted (`Audit/Common/Assumptions.md`, section 8, N27).
- *Cells that are not active in l, or are no cells.* They are allowed here. `leaves_of_blocks` leaves them out: `cells/block_leaves.py:895` keeps the cells that are active in the first block of the range, and `:510` there forms a block only on its active cells.

**Computes.** Counting.

**Why.** The lengths of the sets add up to the length of the union exactly if they are disjoint.

**Used by.** `merge`, line 120. When the trees run together with the leaves (`driver/run.py:192-228`), this test comes after the trees. It still comes before anything is counted, since the later stages need the complete stage `leaves` *(specification of the driver)*. A block with a missing cell is also found by `check_summaries_complete` (`assembly/index_checks.py:892-903`), and a cell in two units by `cells/block_leaves.py:610`, but only if the **first** unit of the block is one of the two. That line compares each later unit with the first one, not two later ones with each other. For these the present test is the supplier (page `assembly/index_layout.md`, `index_of_run`, Why).

**Open.** Nothing.

## `units_of_block` (lines 113-115)

Exact. The names of all ranges that contain block l, in the order of the file. `entries` in `count/tree_stage.py:64-67` uses the same rule and the same order. So part j of a block and the j-th unit in this list are the same. *Assumes* that the file is not changed between two calls. *Test: the digests of the data files, `final.py:283-323`.* With `check_cover`: the units in this list contain together every active cell of the block once. **Used by.** `count/tree_stage.py:75`. **Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_ranges` | 22-23 | part: the ranges in the order of the file |
| `_name` | 26-27 | part: the name of a unit: number, first and last block. Two ranges never have the same name, because the number is in it |
| `units` | 33-34 | glue: all names |
| `_setup_of` | 37-44 | glue: the setup in a worker process |
| `_workers_per_card` | 47-53 | glue: number of processes; it decides about speed only |
| `read_inputs` | 56-65 | glue: opens the inputs once, so that their digests are noted |
| `merge` | 118-126 | glue: calls `check_cover` and adds up numbers that nobody reads. Their name is `cells_of_block`, but they are not numbers of cells: the index of a unit lists all leaves of the block, also those of other units (`cells/block_leaves.py:573-601`), so a block in two units is counted twice |
