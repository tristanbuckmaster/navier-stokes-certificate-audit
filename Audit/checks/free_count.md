# checks/free_count.py

The main count of the program compares the number of negative directions of a quadratic form with the dimension b of a space of free unknowns. This file finds b a second time, from the files of the data and not from the finished matrices.
The free unknowns are k real numbers ζ₁,…,ζ_k and the amplitudes of given fields, the *ports*. A port is real or complex. Its name begins with "R" if it is *global* (real, allowed in every block); otherwise the name begins with a block l and a kind u or w.
A cell K couples block l to block l + d for d in a finite set D_K, its *shifts*. K uses its ports only if D_K is not empty.
Everything here is a whole number or a set of names. Nothing is rounded.
**No estimate rests on the number b of this file.** It is used once, in a test for equality with the b of the main count (`final.py:256`). A wrong number could stop the run, but could not take the place of another test. The page of `cells/columns.py` also names the tests at lines 56-58 and 60-62 as suppliers; for both, `assembly/index_checks.py:283-286` and `:649-653` test the same again.

## `count_free` (lines 42-90)

**Assumes.**
- For each cell with a port file the input has all port names of the cell and, for each kind and each mode (n,l), the names that have a column there. *Caller: `checks/free_count_stage.py:16`, the only call; it hands over the result of `index_from_data`, whose section below concludes this.*
- The shifts and the largest mode J of each cell are those of the matrices. *Caller: `checks/free_count_stage.py:14`, from the same table of the data as `cells/leaf_setup.py:382`.*
- The reach of the ports is given by three whole numbers p, p', L₀, the same in all blocks with ports. *Caller: `checks/free_count_stage.py:15-18`, from the options of block 0, with the same default values as the leaves. Tests: p is equal in all runs of blocks (`count/count.py:108-109`), p' and L₀ in all runs with ports (`checks/mode_rule.py:70-71`).*
- k > 0; each cell with ports lies in the mesh; the names of a cell are distinct. *Tests: lines 48, 49, 55.*
- D_K = −D_K and 0 is not in D_K, for each cell with ports. *Test: lines 57-58.*
- Each field has kind u or w, 0 ≤ l ≤ l\* and |n| ≤ J, and each of its names is global or belongs to the same kind and block. *Tests: lines 61-62 and 65-66.*

If one of these tests fails, the call has no result, and nobody catches this in the stage. So a result also says that the last three items are true for each cell with a port file.

**Concludes.** One output, a table of eight entries. No argument is changed. Let
- N be the set of all port names of all cells with a port file,
- U the set of names that have a column in some field of a cell with D_K ≠ ∅,
- r, b₀, c the numbers of names in U that are global, that belong to block 0, and all others,
- X the set of names, not global, of block l > 0, for which there are a cell K with this name in a field and a block 1 ≤ L ≤ l\* with −(L+l) in D_K and with −l and L *near*. Two blocks a, b are near if |a−b| ≤ p, or if |a−b| ≤ p' and max(|a|,|b|) ≤ L₀.

Then the entry `b` is k + r + b₀ + 2c + 2|X|. The entry `passed` is true exactly if U = N. The others are k, r, b₀, c, |X| and the number of names in N but not in U.

An empty input is covered: then b = k and `passed` is true.

**Computes.** The sets above, one cell after the other, and their sizes. No rounding.

**Why.** The formula follows the definition of the sets. In a run that passes it gives the b of the main count for the following reason. This is an explanation; what is used is only the test for equality. Let a complex port belong to block l > 0. The matrix of a cell K and a block L ≥ 1 has a column for it with sign + if l − L is 0 or a shift in reach, and with sign − if −l − L is a shift in reach (`cells/columns.py:201-215`, `:228-239`). Sign + occurs in L = l. Sign − occurs for some L exactly for the names in X, if K has matrices for all blocks up to l\*, and if each block reads the folders of its ports. The function does not test these two conditions. The first is demanded at `checks/clauses.py:802-808`: the last block of each cell is l\*. For the second, `assembly/index_checks.py:812-822` demands that the columns of each block are those that the rule gives for all ports. If one failed, X could be too large and the two numbers b would differ. A port with both signs is counted twice (`assembly/index_checks.py:1272-1276`, `:1574-1576`), with two real numbers each time. Global ports and ports of block 0 have only the sign +, and one real number. The main count adds the number of free inner unknowns of block 0 (`assembly/index_checks.py:601-603`, `:1575`); the program sets it to 0 (`cells/block_leaves.py:582-583`), and `:601` tests this. In a certified run no port has both signs: `checks/clauses.py:813` demands that the main count has 0 copies.

**Used by.** `checks/free_count_stage.py:16`. The entry `passed` is demanded at `checks/free_count_stage.py:20` and at `final.py:157-159`. The entry `b` is read at `final.py:142` and compared at `final.py:206` and `final.py:256`. The other entries are only recorded.

**Open.** Nothing.

## `index_from_data` (lines 93-123)

Exact. For each cell with at least one port file it collects two things from all folders of ports: the list of its port names, each once, and for each kind and mode (n,l) the set of names that have a column in this field. *Assumptions.* All port files are listed: `data/read.py:1009-1021` demands the folders 000, 001, … up to the number given by the options, and `data/read.py:1029-1037` demands the total number of files and that each belongs to a cell of the mesh. A file stores the columns of a field as positions in its own list of names; the leaves read the same positions in the same way (`cells/columns.py:75-79`). A position beyond the list stops the program. A negative position counts from the end, here as in the leaves. *Tests.* Names are distinct within one file (lines 104-105). Only a global name may occur in two files of one cell (lines 110-112; the leaves demand the same at `cells/columns.py:69-70`). For each cell with ports, the file of the pinned columns ("holds") is missing, or all its arrays have the same number of columns, and this number is k or 0 (lines 120-122, `data/read.py:991-1007`). Cells without a port file are not looked at here. The only caller, `checks/free_count_stage.py:16`, uses that nothing is left out and nothing is invented. No argument is changed, except that the reader of the data notes which files it opened. Open: nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `within_reach` | 24-27 | part of `count_free` | whether two blocks are near; the same rule as `cells/leaf_setup.py:252-256` and `assembly/index_checks.py:131-135` |
| `_is_real_global` | 30-31 | part of `count_free` | whether the first part of a name is "R" |
| `_ports_by_kind_and_block` | 34-39 | part of `count_free` | the union over n of the names of the fields (n,l) of one kind; it builds new sets and leaves the input as it is |
