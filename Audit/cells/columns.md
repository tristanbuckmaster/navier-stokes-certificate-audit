# cells/columns.py

On a cell K the trial functions are enlarged by extra functions with free amplitudes. *Holds* have k real amplitudes κ_i and k real amplitudes ζ_i. *Ports* have amplitudes η_p, some real, some complex. This file finds out which of them enter the matrix of K in block L, gives each one a column, and puts the stored matrices in this order. The only arithmetic is conjugation and multiplication by i, both exact. The results go to the matrix of the cell (`cells/leaf_data.py`, `cells/block_leaves.py`, `cells/block_zero.py`, then `cells/cell_form.py`) and to the list of unknowns of each block (`cells/block_leaves.py:590`).

**Notation.** A mode is s = (n,l), l is its block. Only l ≥ 0 is stored; the data of −s are the complex conjugate of those of s. A *field* is the data of one kind for one mode s: kind w (a port adds w_s·η to the unknowns of the mode s) or kind u (a port adds u_s·η in the rows of s). DL is the list of *shifts* of K: the numbers l ≠ 0 of the harmonics of the given flow on K. J is the largest |n| on K, and the last block of K is the largest l. A port is *global* if its name begins with 'R'; it has one real amplitude and may sit in several blocks. "Line 25" is a line of this file; `:25` belongs to the file named last. "Stops" means that a test or a Python error ends the call without a result.

**What must be right here, and what need not.** The lower bound for the cells holds for *every* choice of the matrices w and u (this belongs to the page of `cells/cell_form.py`). They only make the bound better. So a wrong number in a stored matrix does no harm. What must hold is this: if two blocks g and h of one cell are near, then the matrix of g and the matrix of h use the *same* w_g and w_h, with the same amplitudes and the right conjugate. Example: two blocks with one unknown each and the coupling T₁T₂. With ports the matrix of block 1 gets T₁w₂η − ½w₁w₂η², and that of block 2 gets T₂w₁η − ½w₁w₂η². The sum is T₁T₂ − (T₁−w₁η)(T₂−w₂η). If block 2 used another w₁, a term c·T₂η would be left over, and it has no bound. The field w_g·η is written in unknowns that `cell_form` has shifted by a matrix K₀. So both blocks must also use the same K₀ for g. This is not a matter of this file; see `K0_for` and `equality_keys_of_matrices` on the page of `cells/cell_form.py`.

## `joined_columns` (lines 53-120)

**Assumes.**
- The setup gives every folder of ports *of the run* that has a file for K, always in the same order, and every array of the holds. *Caller: `cells/leaf_setup.py:295-316` and `:335-357`, whose sections conclude it.* A run reads only as many folders as its options say (`cells/leaf_setup.py:395-399`). If block g reads a folder and the near block h does not, h misses the terms of these ports. The function cannot see this. *Test `assembly/index_checks.py:1216-1222`: block 0 read all folders, and each other block read all folders with ports that reach it; again by names, `:821` and `:832`.* All jobs read the same files. *Test: `final.py:818-823` asks that each data file has one content in all stages. That nobody changes a file during the run and changes it back: `Common/Assumptions.md`, section 8, N9.*
- The list DL of the cell is right: symmetric, without 0, equal to the shifts of the model. *Data check: `checks/free_count.py:56-58` (cells with ports), `assembly/index_checks.py:283-286` (all cells).* If DL is empty, the ports of K are not read (line 66). Then K has no term that couples blocks, and its matrix has no port columns. `checks/free_count.py:69-71` with `:82` fails if a port occurs only in such cells.
- The positions in a file point into the list of names of the same file. A position that is too large stops. A negative one would count from the end. *Not tested. It does no harm, because it only changes which stored column belongs to which name, and the second table reads it in the same way (`assembly/skeleton_data.py:223-227`).* That each entry of a list of positions gives one whole number: *test in the stage `free_count`, on every port file, `checks/free_count.py:116-119`.* It lets a list of truth values pass. Line 79 would read such a list as a mask, and `assembly/skeleton_data.py:225` as the numbers 0 and 1; if the ports of a stored matrix then differ, the run stops at `assembly/index_checks.py:832-834` (block 0: `:654-662`).
- The error bounds of the cell, the last block and l_b are those of the run. *Caller: `cells/leaf_setup.py:409-410`.*

**Concludes.** Five outputs. Nothing else is changed, except that an entry read in advance is taken out of the store of the reader. If the setup has no stored columns (line 61), the holds are "nothing" and the four others are empty. If the call returns:
1. *Holds*: nothing, or the number k and the arrays of the three parts under their modes, as read. All modes have |n| ≤ J, 0 ≤ l ≤ last block, l ≤ l_b (lines 115-117). The cell has the three error bounds that belong to holds (line 114).
2. *Names*: the list `ids` of all ports of K, each once, in the order of folders and files. A name in two files is global (line 69).
3. *Global, real*: two lists of truth values, parallel to `ids`. "Real" means: the port is global, or it has a field in block 0. A port that is real but not global has fields only in block 0 (line 104).
4. *Fields*: for each kind and mode s with l ≥ 0 a list of pairs (matrix, places). The places are positions in `ids`; column j of the matrix belongs to place number j. No place occurs twice for one kind and mode, also not in two files (line 103). The matrix has as many columns as there are places (line 81).
5. *Block 0 is real*: for each stored mode (n,0) with n ≥ 0, each file and each kind, (−n,0) is stored with the same places and the conjugate matrix (lines 84-93). The same holds for each part of the holds (lines 108-112). For n = 0 this says that the entries are real. An entry that is "not a number" fails the test. For holds stored as real numbers at the mode (0,0) line 38 gets the same array twice. Then too `torch.equal` looks at the entries, by its document and, for arrays on the processor as here, by the source of PyTorch 2.9.1; on the card it would not ([places](../Common/Sources.md#s5-maximum)). Nothing rests on it: all holds are tested to be finite at `checks/side_conditions.py:187-199` with `:599-600`, and all port matrices at `data/checks_stage.py:45-48`.

*With the option `ids_only`* the matrices are left out. Then 2, 3 and the places in 4 are the same as without the option, since both ways go through the same files with the same steps. Conclusion 5 and the test of the lengths are not made. The data of the leaves are always read without the option (`cells/leaf_data.py:96`), so each cell with a matrix has passed them.

*Not claimed:* |n| ≤ J and l ≤ last block for ports. This is tested at `assembly/index_checks.py:649-653` and `checks/free_count.py:60-62`. A field outside would be passed over in silence (`cells/cell_form.py:1382-1384`). Not claimed either: a mode (n,0) with n < 0 whose partner is missing. This is tested for ports at `data/read.py:1070-1077` and `assembly/index_checks.py:349-354`, for holds at `checks/clauses.py:749-759` with `:895`.

**Computes.** Lists and comparisons only. A holds file without any array stops with a Python error (maximum of an empty list).

**Why.** Conclusions 1, 3, 4, 5 are the tests. For 2: a name gets the next free place when it is met for the first time, and two files with a common name that is not global stop. For the option: the places depend only on the names and the positions, and `data/read.py:1040-1052` and `:1054-1078` read these from the same members. ∎

**If it fails.** For blocks L ≥ 1 the call comes from `cells/block_leaves.py:240`, which stands before the `try` of line 241, so the failure is not caught there. For block 0 it comes through `cells/block_zero.py:391` and is caught at `cells/block_leaves.py:304`. Then block 0 of the cell is recorded as failed, and nothing of the call is used.

**Used by.** Lines 134, 138, 153, that is `ColumnIndex`, which keeps the result: for one cell in full, for all cells without matrices. A failed call stores nothing. Its result is read by `column_data` (line 223) only.

**Open.** Nothing.

## `_reach` (lines 201-215)

Exact. For a cell it returns a rule that says for two blocks y and x whether the ports of y enter the matrix of x. With d = y−x the answer is yes if d = 0, or if d is a shift with |d| ≤ p, or if d is a shift and `ports_near`(y,x) holds (`cells/leaf_setup.py:252-256`: |d| ≤ p, or |d| ≤ p′ and max(|x|,|y|) ≤ L′). If L′ < 0 the last case is not asked for; `ports_near` would add nothing then. So the rule is: d is 0 or a shift, and the two blocks are near. *Assumptions:* p ≥ 0, *test* `checks/mode_rule.py:68`; the ports on band modes are off, *test* `cells/leaf_setup.py:73-79` with `:137-142` and `checks/mode_rule.py:65`, so the branch at lines 205-207 is not taken; the shifts are symmetric, *data check* as under `joined_columns`; p, p′, L′ are the same in all blocks that carry ports, or p′ and L′ have no effect in the block because both values of L′ lie below it, *test* `assembly/index_checks.py:756-760` and `:992-995`, with `:137-140`.

The callers use: the rule is symmetric in y and x and unchanged under (y,x) → (−y,−x), and it is the rule by which the matrix itself decides, for all modes that are coupled at all. The matrix asks only "near" (`cells/cell_form.py:1400-1404`); it asks this only for modes that a harmonic of the flow connects, so there d is 0 or a shift. The bounds of the near part use the same rule (`cells/leaf_data.py:149-150`). A second copy stands at `assembly/index_checks.py:116-135`. *Used by* line 226 only. Open: nothing.

## `column_data` (lines 218-251)

**Assumes.**
- The table of the cell is that of `joined_columns`, with the reality of block 0 in the full mode. *`ColumnIndex.of`, line 223, by the conclusions above.*
- The rule of reach is symmetric. *`_reach`.*
- L ≥ 1, or L is empty, which stands for block 0 in real form. *Callers: `cells/leaf_data.py:96` (L ≥ 1, or empty if the form is real), `cells/block_zero.py:282` (empty), `cells/block_leaves.py:215` and line 279 (L ≥ 1).* At `cells/block_leaves.py:215` L can be 0; there only the number of ports is used, for an estimate of memory.

**Concludes.** Two outputs: the holds of the cell as they are, and the *ports* of block L, or nothing if no port reaches L. Nothing is changed.

*For L ≥ 1.* Let a stored field (kind, s) with s = (n,l), l ≥ 0, and a sign g = ±1 (only g = +1 for l = 0) be called *active* if block g·l reaches L.
1. The table w holds under the mode g·s = (gn, gl) the matrices of the active field, with places and with g. All active fields are there and no others. Different pairs (s,g) have different modes g·s, so an entry never mixes two fields. The same for u.
2. The columns are the pairs (port, sign) that occur in an active field: sign g for a port that is not global, always +1 for a global one. The column stands for η if the sign is +1 and for the conjugate of η if it is −1. Each pair occurs once.
3. The columns are ordered by the place of the port in `ids`; for one port −1 comes before +1. A real port has only the sign +1: it is global, or its fields lie in block 0, where g = +1. The four lists `ids`, `sg`, `re`, `gl` give name, sign, real, global for each column in this order. The places in the tables w and u are places in this order.
4. A matrix with g = −1 is handed on as stored. It has still to be conjugated. `port_matrices` does it.

*For L empty.* The same with g = +1 only, for the stored fields for which l or −l reaches 0. All signs are +1.

*With the option `ids_only`* the four lists and the places are the same, the matrices are missing.

The holds are those of all blocks. The callers pick the own block (`cells/leaf_data.py:97-99` and `:400-409`, line 258).

**Computes.** A column gets the code 2·place + 1 for sign +1 and 2·place for sign −1. The codes that occur are sorted, each once. The position of a code in this list is the column.

**Why.** Different columns have different codes, and the order of the codes is the order in 3. The codes of a field are kept under the bytes of its list of places and g; equal bytes mean equal lists, so nothing is mixed up. If s has l > 0, then the sign of the block of g·s gives g and s back. ∎

**Used by.** `cells/leaf_data.py:96` for the matrices; line 279 and `cells/block_zero.py:282` for the list of unknowns; `cells/block_leaves.py:215`; self tests `checks/selftest_stage.py:868`, `:988`, `:1040`, `:1132`. That the matrices and the list have the same columns in the same order rests on the conclusion about `ids_only`. The list is compared with a second computation of the ports of each block: `assembly/index_checks.py:142-159`, used at `:798-833` for the blocks l ≥ 1 and at `:624-662` for block 0. That test sees a missing or misplaced column. It does not see which matrix was put into it, or whether it was conjugated.

**Open.** Nothing.

## `column_keys` (lines 254-264)

Exact. It gives the names of the columns of one leaf in the order of the columns of its matrix: κ_0, …, κ_(k−1), ζ_0, …, ζ_(k−1), if the holds have a mode (n,L) with n in the list of the leaf; then the ports in the order of `column_data`. A real port has the kind `eta_real`, a complex one `eta`; name and sign follow. The matrix has the same order: the hold columns begin 2k+(number of ports) before the end of the part (ξ, x, data), the first k belong to the part Xl and b, the next k to Xh, and the ports stand last (`cells/cell_form.py:1059`, `:1076-1079`, `:1102-1103`, `:1368-1369`, `:1380`). For a coupled cell the matrix has hold columns under the same condition (`cells/leaf_data.py:406-408`). For an uncoupled cell one form is made for all n together; there the hold columns are taken out of the matrix of each n without holds, by the same condition (`cells/block_leaves.py:326`, `:411-420`). *Assumption:* holds and ports are those of `column_data` for the same L, *caller* `add_columns` (lines 279-287). The names do not contain the cell; that is what identifies the amplitudes of different cells. *Used by* lines 282 and 287, and `checks/selftest_stage.py:989`. Open: nothing.

## `add_columns` (lines 272-298)

**Assumes.**
- `leaves` has one entry (cell, key, numbers, …) for each leaf of the block, all numbers are below n, and the key is 'C' (all n with |n| ≤ J) or one n. *Caller: `cells/block_leaves.py:590`, the only one, with `block_numbering`, conclusions 3 and 4 (`cells/skeleton.md`), and n = the number of skeleton numbers.*
- `cells` are the active cells of block L, L ≥ 1. *Same caller; block 0 is treated at `cells/block_leaves.py:573-585`.*

**Concludes.** Three outputs; the given list is not changed.
1. *Columns*: the names of all data columns of the block, each once, sorted: κ, ζ, real ports, complex ports. Among the ports sign +1 comes before −1, then the ports that are not global, then by name. The unknown with the number n+m is the amplitude with name number m.
2. *Leaves*: in the same order as given. The numbers of a leaf are the old ones, then n+m for each of its columns in the order of the columns of its matrix (`column_keys`). A leaf without data columns is unchanged.
3. *Positions*: the numbers m for each leaf. The caller does not use them.

So two leaves that contain the same amplitude, in the same cell or in different ones, refer to one unknown. The amplitude κ_i is one number for all cells, and so is ζ_i, η_p and the conjugate of η_p.

**Computes.** Sets, sorting, numbering. Names that cannot be compared with each other stop.

**Why.** The number m is a function of the name alone, and different names have different numbers. The order in a leaf is that of `column_keys`. ∎

**Used by.** `cells/block_leaves.py:590`. Conclusion 1 (the unknown n+m is column m) is also used by `FinalSystem.__init__`, conclusion 2 (`assembly/final_system.md`). The caller takes the columns by kind (`:592-595`), keeps them all as unknowns of the last system (`:596-597`), and names a column with sign −1 by the mirror name of the port. The result is tested once more: `assembly/index_checks.py:798-822` (the list of columns, each name once, all ports that some cell needs and no others, κ before ζ) and `:826-834` (the numbers of each leaf, in order).

**Open.** Nothing.

## `port_matrices` (lines 301-349)

**Assumes.**
- `ports` is an output of `column_data` with matrices, for the same cell. *Callers: `cells/block_leaves.py:336` and `cells/block_zero.py:394`, both with the field `ports` of `CellBlock` (`cells/leaf_data.py:96`).* Blocks with equal data can share one matrix, but a block with data columns never does: its key contains its own number (`cells/block_leaves.py:127`).
- If `real` is 1, all signs g are +1. *Caller: `cells/block_zero.py:391`, `:394`, where L is empty.*
- The entries are finite. *Data check: `data/checks_stage.py:45-48`, for all matrices of all port files; the last stage needs it (`driver/stages.py:77-80`).* Without this a product with i could be "not a number" where the entry is only infinite. This function and `cells/cell_form.py:96-100` would not notice it: they test types and sizes, not the entries. The ball made there would have a high word that is not finite, so it would claim nothing (`Common/Words.md`, section 2; page `cells/cell_form.md`, `PaddedPortData.__getitem__`).
- PyTorch forms (a+bi)·(0+1i) by the usual formula, a·0 − b·1 and a·1 + b·0. Then the product is exact. *Specification: `Common/Assumptions.md`, section 8, L1; source of PyTorch 2.9.1.* It matters: with another formula block 0 would use a slightly different field than its near blocks.

**Concludes.** One output, a table; nothing else is changed. Let c be the vector of the amplitudes of the columns: η, or its conjugate where the sign is −1.

*`real` = 0 (blocks L ≥ 1).* N = number of columns of `column_data`.
1. For each active mode s of kind w or u there is one matrix Y_s, and `columns`[kind, l] is a list of places. With c restricted to these places, Y_s·c is the field of the mode s: Σ (X or its conjugate)·(η or its conjugate). So for the mode −s this is the conjugate of the field of s. All matrices of one kind and block share one list of places.
2. The places are different whole numbers from 0 to N−1.

*`real` = 1 (block 0).* N = number of ports + number of complex ports. The vector c is now real: first η_p for the real ports and Re η_p for the complex ones, in the order of the columns, then Im η_p for the complex ones in the same order.
3. For s with l = 0, Y_s·c is the field, and only real ports occur. For s with l > 0, Y_s = [X, iX′], X′ the columns of the complex ports, and Y_s·c = X·η. In addition Y_(−s) is the conjugate of Y_s, with the same places. The places are different numbers from 0 to N−1.

*Both.*

4. *Number of columns.* Each matrix Y_s has exactly as many columns as the list `columns`[kind, l] of its kind and its block l has places. `_own_and_cross_potentials` and `_cross_port_columns` (`cells/cell_form.md`) need this. Surplus columns could be cut off at `cells/cell_form.py:661` without a report.

`n_ports` = N. If matrices of one field come from files with different numbers of rows, the shorter one gets zero rows on top; `cells/cell_form.py:96-100` fills up in the same way, so the last rows are those of the last unknowns of the mode. The numbers p, p′, L′ and the switch for band modes are those of the options; the rule "near" of the matrix reads them from here. All steps are exact: copies, a change from 32 to 64 bits, changes of sign (`Common/Assumptions.md`, section 5, `conj`), and a product with i of finite numbers (only the sign of a zero can change).

*Tests.* A port that is not global occurs in one kind and one block only (line 318). The bound does not need this. A field that comes from one matrix must be stored as complex numbers (line 330); if several matrices are joined, they are converted.

**Computes.** For one kind and one block: the union of the places of all its fields; for each field a matrix of zeros with these columns, into which the stored columns are copied, conjugated if g = −1. If there is one matrix that already has all these columns, it is taken as it is.

**Why.** Two matrices of one field have no place in common (line 103), so no copy overwrites another. For 3: (Re η + i·Im η)X = X·Re η + iX·Im η, and the conjugate of X·η is conj(X)·Re η + conj(iX)·Im η. The block 0 fields are real in the sense of `joined_columns`, conclusion 5, so (n,0) and (−n,0) are already conjugate.

For 4: let m be the number of places in the union for this kind and block. If a stored matrix is taken as it is (line 327), its places are the whole union, so there are m of them; line 81 tests that a stored matrix has one column for each of its places, and `column_data` only renames the places (lines 243, 250). Otherwise line 336 makes a matrix with m columns. In block 0 with l > 0, line 322 adds one place and line 344 one column for each complex port, and Y_(−s) has the same size and the same list (lines 325, 346). ∎

**If it fails.** Both calls stand in a region where a failed test is caught (`cells/block_leaves.py:339`, `:304`). The table goes only to `cell_form`, so nothing of a failed call is used. If block 0 had only port fields without any column, line 308 would stop with a Python error, which is not caught.

**Used by.** `cells/block_leaves.py:336`, `cells/block_zero.py:394`. Inside the matrix: `cells/cell_form.py:1377-1412`.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `is_global` | 25-27 | part of `joined_columns` and `add_columns` | does the name begin with 'R'? Also at `cells/block_zero.py:285`, for an order. The second copy is `assembly/skeleton_data.py:25-27` |
| `_conjugate` | 30-33 | part of `joined_columns` | exact conjugate, used only in the tests of block 0 |
| `_identical` | 36-39 | part of `joined_columns` | equal shape and equal entries; "not a number" is not equal to itself, with the doubt named at conclusion 5 |
| `_real_on_block_zero` | 42-50 | part of `joined_columns` | asks its test for each stored mode (n,0) with n ≥ 0; says nothing about a mode with n < 0 alone |
| `joined_columns.mirrored` | 87-91 | part of `joined_columns` | same places and conjugate matrix at (−n,0) |
| `ColumnIndex.__init__` | 126-129 | glue | two empty stores |
| `ColumnIndex.of` | 131-139 | glue | returns `joined_columns` for the cell, from the store or new; the full table is kept for one cell only |
| `ColumnIndex.prefetch` | 141-153 | glue | reads the positions of many cells with several processes; the result is the same as that of `port_ids`, which uses the same reader; called at `cells/block_leaves.py:550` |
| `_open_reader` | 159-163 | glue | opens the data in a helper process |
| `_read_chunk` | 166-172 | glue | reads the positions for some pairs (folder, cell) and reports the files it opened |
| `_read_positions` | 175-198 | glue | shares the pairs among processes, stores each answer under its own pair, passes on the list of opened files; a failure in a helper ends the run |
| `_reach.reaches` | 212-214 | part of `_reach` | the rule itself |
| `_key_order` | 267-269 | part of `add_columns` | the order of the names |
