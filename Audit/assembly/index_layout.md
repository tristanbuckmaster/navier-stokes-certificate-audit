# assembly/index_layout.py

The stages of the count store lists: which unknowns a leaf has, which numbers it used, how each block was eliminated. This file gives these lists the names under which `assembly/index_checks.py` reads them, and puts them into one table, the *index*.
It computes nothing. What matters is that a list arrives unchanged, and under the right cell K and block l. For if two lists were exchanged here, the tests would test the wrong thing.
The only caller in the certified run is `count/assembly.py:143`; the self-test uses it too (`checks/selftest_stage.py:1982, 3190`).
Read a second time on 29 December 2026: every section against the source, the lists of names again by script, the suppliers and the readers at their lines. Not checked: the files that write the reports of the labels and of the credit, beyond the lines cited here, and the pages of the other files that this page names.

**The book.** For each cell K and block l the leaf stage stores the free numbers that it used, the *book*. It is made in `cells/leaf_data.py:417-468` and `cells/block_leaves.py:345-355`, for block 0 in `cells/block_zero.py:425-426`.

## `renamed_book` (lines 101-105)

**Assumes.** b is a book, or absent. *Caller: line 157.*

**Concludes.** Output: a new table; b is not changed.
1. For each of the 35 names in the list :41-77 that b has, the output has one entry with the new name and **the same value** (the same object). No value is looked at, converted or rounded.
2. No two old names get the same new name, so no entry overwrites another. *(Counted by script: 35 old names, 35 different new ones.)*
3. Entries with other names are left out without a message. The writers use four such names: `lc`, `used`, `common`, `cls`. No test needs them. All other names that the writers use are in the list. *(Compared by script with `cells/leaf_data.py:442-468` and `cells/block_leaves.py:350-352`.)*
4. An entry that b does not have is missing in the output too. No default is put in. For an absent book the output is absent.

Of the 35 names the book of block 0 lacks one, `xq` (new name `split_xy`), and the books of cells without shifts lack the entries of `share_summary` (for l ≥ 1 except `bpc`, which `cells/block_leaves.py:350` always writes). The readers treat this: `assembly/index_checks.py:966, 1012, 1092`.

**Computes.** Nothing.

**Why.** Read off from the lines and the list.

**Used by.** `block_layout`, line 157.

**Open.** Nothing.

## `block_layout` (lines 108-183)

**Assumes.**
- `leaf_index` is the index of one block, as `BlockRange.index` made it (`cells/block_leaves.py:565-601`), perhaps joined by `merge_indexes` (`cells/block_leaves.py:604-614`), stored and read back. *Caller: line 315, from `count/assembly.py:64`; stored at `count/tree_stage.py:323`; writing and reading give the same (`Audit/driver/store.md`, `typed` and `untyped`).*
- The three tables Q, tag and record in it have the same cells. *Caller: `cells/block_leaves.py:571-572, 612-613`.* A cell missing in one of the first two stops the call.
- `inputs` has the three entries "budgets", "holds", "port_families". *Caller: `count/assembly.py:99-101`.*

**Concludes.** Output: a new table for this block. `leaf_index` is not changed.
1. *Records.* `block_summaries`[K] = (Q, tag, K₀ digests, digests of the closing matrices, renamed book), all five from the record **of the same cell K**. There is one entry for each cell with a record, and no other. The values are the same objects.
2. *Leaves.* The list of leaves in the same order: cell, key, and the numbers of the unknowns as 64-bit whole numbers. Folder name and place in the file are left out.
3. *Kept unknowns, plane data, number of unknowns, degree q, boxes, block number*: as in the index. The block number is the one written in the index. *That it is l is tested later for l ≥ 1: `assembly/index_checks.py:1390`. For block 0 no line reads this number. There `:366-372` compares the number of unknowns, q, l_\*, the plane data and the boxes, and `:911` compares the number in each book with l, for every l.*
4. *Options.* The 11 options in the list :79-91, as the leaves had them. All 11 exist in `LeafOptions` (`cells/leaf_setup.py:35-69`), so none is missing. **One is changed:** the table of row weights becomes a text with six significant digits (:123), and the empty text if there is no table (:125). So equal texts do not show equal weights. *The weights τ themselves stand in the books, exactly, and those of one cell are compared at `assembly/index_checks.py:1077-1078`.* If several units made the block, these are the options of the first one. Three entries are added from `inputs`: `budgets`, `holds`, `port_families` (:126-128).
5. *Columns* for l ≥ 1: kind, name, sign, in the same order. The name of a port becomes the text of its tuple; equal texts mean equal ports.
6. *Block 0 only* (the index is not complex): positions, cuts, pieces, signs and number of unknowns of each leaf; the groups of columns; the ports, all and the real ones; the counts of free unknowns and of multipliers; for each column the number of leaves that use it, with a sign (`balance`); `stage`; and the given number of negative directions inside the leaves. Values unchanged, names from the list :31-39, which has all seven names that `cells/block_zero.py:361-362` writes.

**Computes.** The text of the row weights. Everything else is copied.

**Why.** Read off from the lines. For 1: Q, tag and record are all looked up with the same K (:152-159). That the lists in the index are right belongs to `BlockRange.index`.

**Used by.** `index_of_run`, line 315.

**Open.** Nothing.

## `label_summary` (lines 186-210)

**Assumes.** r is a report of `weights/tail.py` (`tail_tests`) or `exterior/labels.py` (`exterior_labels`), read back from the store. *Caller: `count/assembly.py:136-137`.* Its regions are named "exterior" or by the three whole numbers of a cell, separated by commas. *Caller: `weights/tail.py:455-457`, `exterior/labels.py:228, 280`.* The second name "ext" for the outer region is understood too, but neither file writes it; so no two names of one report mean the same region.

**Concludes.** Output: a new table. For each region of the report the unchanged list of rectangles, under the name (level, i, j) or "ext"; none is lost. The constants c_μ, Ω₁ below and above, c, w₀ are the texts or numbers of the report. "passed" is true only if the report says exactly true and carries no mark "dummy" or "failed". The digest `glob_D` is handed on if the report has one. A missing constant stops the call.

**Computes.** Nothing.

**Used by.** Line 336. Read by `assembly/index_checks.py:1583-1613`.

**Open.** Nothing.

## `plane_credit` (lines 213-256)

**Assumes.** `rows_summary` is the stored table of `admissible_charges` (`plane/admissible_charge.py:41-173`). *Caller: `count/assembly.py:139`; `exterior/stage.py:38-41` joins the rows to it, sets "passed" anew (true if the range monitor saw no event) and stores it.* It has the rows (cell, −n, l, b) and the rows of the layers (cell, −n, l, z_a, z_b, b). The function does not use the order or the sizes of these numbers. `spec` and `segments` are the patches and their segments in the same order. *Caller: `count/assembly.py:138-140`; order: `plane/patches_stage.py:101-116`.*

**Concludes.** Output: a new table.
1. `rows`: all rows of the layers, unchanged, and of the other rows exactly those whose (cell, −n, l) has no layer. So for one (cell, −n, l) there are never both kinds, and none is left without its rows.
2. `spec`: for each patch n, l, box and charges b, unchanged and in the same order. `segments` is the given list.
3. `l_star` and those of the six constants that the table has. "passed" is true only if the table says exactly true and is not marked "dummy".

**Computes.** Nothing.

**Used by.** Line 341. Read by `assembly/index_checks.py:1443-1543`.

**Open.** Nothing.

## `gather_summaries` (lines 259-276)

**Assumes.** `block_indices` gives for each block number l the output of `block_layout` for block l. *Caller: line 343, with the table made at :314-321.*

**Concludes.** Two outputs; nothing is changed.
1. `summaries`: one entry for each pair (K, l) such that block l has a record of the cell K, and no other. **The entry (K, l) holds Q, data key, closing digests and book of exactly this record.** No entry overwrites another, since the pairs are different.
2. For l ≥ 1 the entry also has the K₀ digests. For l = 0 this place is empty, and the digests of block 0 stand in the second output, `attempts`, one line (0, K, 0, digests) for each cell. So they are not lost: `assembly/index_checks.py:1096-1097` reads both. `index_of_run` stores the second output as `attempts` (:345).

**Computes.** Nothing.

**Why.** Read off from the loop.

**Used by.** Line 343.

**Open.** Nothing.

## `tree_counts` (lines 279-286)

Exact. From the record of a block it takes the list of passes, the number of negative directions of the tree, and the two numbers "inside the leaves". *Assumes* the record that `count/tree_stage.py:324-337` stored. Whole numbers stay as they are. The last two are constants 0, see `tree_leaf_reader` on the page `count/tree_stage.md`. **Used by.** Line 327. **Open.** Nothing.

## `index_of_run` (lines 289-346)

**Assumes.**
- `blocks` has for each l = 0, …, l_\* the record, the tree and the index that the stage `trees` stored for block l. *Caller: `_blocks` (`count/assembly.py:46-65`); test of the numbers `count/assembly.py:125`.*
- `common`, `inputs`, `tables` are the constants of the count, the three entries for each block, and the tables of the skeletons, of the last system, of the labels and of the credit. *Caller: `count/assembly.py:133-143`.*

**Concludes.** Output: one new table, the index. The arguments are not changed.
1. `block0` and `blocks`[l] are the outputs of `block_layout` for the index stored for block 0 and for block l ≥ 1.
2. `trees`[l] has the tree of block l and its counts.
3. **`summaries`[(K, l)] is the record that the leaf stage stored for the cell K in block l; its book is the stored book with new names.** This is what the item (B) of `check_summaries_complete` on the page `assembly/index_checks.md` needs from this file.
4. `exterior_labels`: the two reports, in the given order, through `label_summary`. `plane_credit`: through `plane_credit`, or absent if it was not given.
5. `final`: the table of the last system with three names changed (`K`, `tie`, `pt`). If it has no ties or no plane rows, an empty table is put in; the test `assembly/index_checks.py:1426, 1539` then fails unless none are needed.
6. The other entries (`skeletons`, `surrogate`, and all of `common`) are the given objects.

It does not say that a record was written under the right cell, nor that it belongs to the matrix. The first is `cells/block_leaves.py:924-927, 932-934`, the second the page `cells/block_leaves.md`, `CellLeaves.run.summary`.

**Computes.** Nothing.

**Why.** For 3: the record of (K, l) is written into the index of block l (`cells/block_leaves.py:571-572`); units are joined (`cells/block_leaves.py:610-613`), and no two of them have a common cell. *Two suppliers: the test at `cells/block_leaves.py:610` compares each later unit only with the first one; `count/leaf_stage.py:107-110` tests that all lists of cells of one block are disjoint.* Then the index is stored and read back unchanged (`count/leaf_stage.py:92`, `count/tree_stage.py:81, 323`, `count/assembly.py:43`); then `block_layout` 1 and `gather_summaries` 1.

**Used by.** `count/assembly.py:143`, whose result goes to `check_index`.

**Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `block_layout.column_name` | 130-134 | part of `block_layout`: the name of a column as text |
| `label_summary.region` | 192-195 | part of `label_summary`: the name of a region |
| `plane_credit.charge_rows` | 230-235 | part of `plane_credit`: rows of layers in place of rows of whole cells |
| `index_of_run.final_table` | 303-311 | part of `index_of_run`: names of the last table |
