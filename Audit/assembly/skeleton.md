# assembly/skeleton.py

The unknowns of one block that sit on the sides and corners of the mesh are kept in tables: for each unknown its place, mode, slot and kind, and for each cell and mode the list of its unknowns. `assembly/skeleton_data.py` makes these tables from the numbering that the matrices use.
This file tests the tables again, with its own copy of the rules. It handles whole numbers and fractions. Nothing is rounded, and no "not a number" can occur. The words for suppliers are those of `Audit/Common/Words.md`, section 4.
The tests are called at `assembly/index_checks.py:1743-1766`, once for each set of tables. `count/assembly.py:143-144` demands that every test has passed. So what a test concludes holds in every run that goes on after that line.
Three functions are also used outside: `run_check`, `flip_sign`, `SkeletonBooking.unit_box`.
A line number without a file belongs to the file named last before it in the same item, else to this file.

## Notation (used by all sections)

- *Unit:* the finest mesh width H₀/2^Λ, Λ = `L_max`. All places are whole numbers in this unit. The root square is [0, 2^Λ]².
- *Cell* (λ, i, j): the square [i·s, (i+1)·s] × [j·s, (j+1)·s] in (r, z), s = 2^(Λ−λ).
- *Place:* (0, r, z₀, z₁) is a vertical piece, (1, z, r₀, r₁) a horizontal piece, (2, r, z, 0) a corner.
- *Datum* d = 0, 1, …: one unknown. It has a place, a mode n, a slot and a kind (velocity or derivative, pressure, stream function ψ). The slots are explained on the page of `cells/skeleton_maps.py`. q is the degree, w = q + 2.
- *Block* (K, n): the list of data of the cell K in the mode n, deleted ones included. A cell *uses* the data in its blocks.
- *Resolved:* n is resolved on K if the matrices contain the mode n on K; that is |n| ≤ J_K on the active cells, and nothing on the others. A *row cell* is a cell on which n = 0 is resolved.
- One set of tables belongs to one set of active cells. In a run that passes all cells are active in all blocks (`checks/clauses.py:806-808`), so there is one set.

**All tests together** give: the cells tile the root square and neighbours differ by at most one level; different data differ in (place, mode, slot); at each place and mode that occurs, exactly the slots of the table in `SkeletonBooking.check_data_slots` exist; each cell has one block for each resolved mode and nothing else; each datum lies on the boundary of each cell that uses it, and each cell uses the data of its resolved modes on all its sides and corners off the axis.
**Not tested here:** that the data in the block (K, n) have the mode n (only that their mode is resolved on K), and that a matrix column belongs to its datum. *Both are conclusions of `skeleton_maps`, 1 to 4, on the page of `cells/skeleton_maps.py`. The stage `conformity` tests them again: `count/conformity_maps.py:123-140` for the numbering without deletions, `count/conformity_gauge.py:330-334` for the one with deletions and n ≥ 1. For n = 0 with deletions, `:336-342` there compares place, slot and matrix, but not the mode. For n < 0 with deletions no test compares the lists. So that the data in the block (K, n), n ≤ 0, have the mode n rests on `skeleton_maps`, 1 and 3, alone.*

**Common assumptions of all methods.** The tables are integer arrays and lists as `skeleton` returns them. *Caller: `assembly/skeleton_data.py:151-191`, section `skeleton`; they come through `assembly/index_checks.py:96` without change.* The methods run in the order of `assembly/index_checks.py:1678-1697`. If one fails, the later ones still run, but the run stops at `count/assembly.py:144`. So each section may use what the other tests conclude.

## `run_check` (lines 32-42)

**Assumes.** The argument is a function without arguments. *Caller: `assembly/index_checks.py:1762-1766`.* If the test finds a fault, it raises an error; if data are missing, it returns an `InputMissing`. *Caller: the methods in this file and in `IndexState`; each `return` with a value in the methods named in the two lists (`assembly/index_checks.py:1678-1740`) gives an `InputMissing`, or `None` through `each_level`.*

**Concludes.** One output, a pair. ("passed", nothing) if the test came to its end without an error and did not return an `InputMissing`. ("failed", reason) after any error that Python calls an `Exception`, also a program error such as a missing table. ("not run", what) if data are missing. A test that returned "false" would count as passed; no test does this.
Nothing of a failed test is used: `check_index` then writes "FAIL" or "INCOMPLETE" (:1773-1778), and `count/assembly.py:144` stops the run.

**Computes.** No numbers.

**Why.** By reading.

**Used by.** `assembly/index_checks.py:1766`. In the self-test `checks/selftest_stage.py:1992, 1996, 2560, 3228`.

**Open.** Nothing.

## `flip_sign` (lines 45-55)

Exact. It returns the sign s = ±1 that a datum on the plane z = 0 gets under the flip (φ, z) → (−φ, −z). For a side: slots 0 to w−1 (v_r) give 1, w to 3w−1 (v_φ, v_z) give −1, 3w to 3w+q (∂_z v_r) give −1, higher slots (∂_z v_φ, pressure) give 1. For a corner: slots 0, 1, 2 give 1, −1, −1. This is the table of `plane_sign` on the page of `assembly/final_map.py`, where the meaning is explained; it is written a second time here so that the two can be compared.
*Assumptions.* The slot is ≥ 0, at most 6q+7 on a side, at most 2 at a corner. *Data check: :433-441 (the plane list has exactly the data with n ≠ 0 at z = 0, with their slots) and :264, 266, 273, 276 (which slots exist for n ≠ 0).* The function does not test it: a larger slot on a side gives 1, slot 3 at a corner stops with an error. The third argument is true for a side. *Caller: `assembly/index_checks.py:268`, which passes b ≥ 0; b is −1 exactly for corners (:439).*
*Callers:* only `assembly/index_checks.py:268`. The signs are kept as `flip`, with 0 for data off the plane. They are used at :428 (which real parts vanish in block 0), :541 (identities of block 0), :1306 (identities between blocks), and as `on_plane` at :857.

## `tiles_integers` (lines 101-112)

Exact. Input: a list of pairs (a, b), where a may be "none" (−∞) and b "none" (+∞). It returns nothing. If no error is raised, each whole number lies in exactly one interval a ≤ n ≤ b: exactly one interval has no lower end, the others are sorted by their lower end, each begins one after the end of the one before, none is empty, and the last has no upper end. The empty list fails. *Assumption:* the ends are whole numbers. *Caller: :450 with the intervals written at `assembly/skeleton_data.py:159-161`.* That is the only caller.

## `SkeletonBooking.unit_box` (lines 143-147)

Exact. For the cell (λ, i, j) it returns the ends (i·s, (i+1)·s, j·s, (j+1)·s) with s = 2^(Λ−λ), in whole units. *Assumption:* λ ≤ Λ. *Test :152.* (For λ > Λ the width would be a fraction in floating point.) *Callers:* all geometric tests in this file (:292, 323, 329, 456, 588, 606, 608, 628, 650); `assembly/index_checks.py:240`, which compares it, times H₀/2^Λ, exactly with the four doubles of the box that the matrices use; `assembly/index_checks.py:1481` for the rectangles of the plane credit. They use that it is the closed square of the cell.

## `SkeletonBooking.check_triples` (lines 149-154)

Exact. A pass says: the listed cells are different, and for each one 0 ≤ λ ≤ Λ, 0 ≤ i < 2^λ, 0 ≤ j < 2^λ. So each is a dyadic square inside the root square. It also says that the text for H₀ is a fraction. That H₀ = 40960 is a clause of its own (`checks/side_conditions.py:672-674`); here not even H₀ > 0 is tested. No assumption except whole numbers (:139). *Callers:* the list of tests, `assembly/index_checks.py:1679`. That the list here is the list of cells of the data: :223-231 there.

## `SkeletonBooking.check_cover` (lines 156-164)

**Assumes.** The cells are different dyadic squares inside the root square. *Test: `check_triples`, demanded in the same run.*

**Concludes.** No output. A pass says: the closed cells cover the root square [0, 2^Λ]², and two different cells meet at most in a set of area 0.

**Computes.** For each cell all larger dyadic squares that contain it: none may be a listed cell. Then the sum of the areas 4^(Λ−λ) must be 4^Λ. Whole numbers of any length.

**Why.** Two dyadic squares are nested or have disjoint interiors. Nested ones are excluded. So the area of the union is the sum of the areas, that is the whole area. The rest of the root square is relatively open and has area 0, so it is empty. ∎

**Used by.** `assembly/index_checks.py:1680`. Other pages name it as supplier: the exterior of the mesh is the exterior of the root square (`assembly/label_cover.py`, `count/count.py`, `holds/columns.py`). A function with the same name in `count/leaf_stage.py` is a different one.

**Open.** Nothing.

## `SkeletonBooking.check_balance` (lines 166-175)

Exact. A pass says: if two cells share a piece of a side of positive length, their levels differ by at most 1. It looks, for each cell and each of the four directions, at the square of the same size next to it. If this square lies in a listed cell, that cell may be at most one level coarser. If the square is divided into finer cells, the same question is asked from the finer cell. Cells that touch only in a corner are not compared; nothing here needs it. *Assumption:* the cells tile the root square. *Test `check_cover`.* *Caller:* `assembly/index_checks.py:1681, 1750`. A pass is also the signal to call `read_mode_sets`.

## `SkeletonBooking.read_mode_sets` (lines 177-199)

It fills four fields; it is the supplier of "resolved" for all later tests, so it gets a short contract.

**Assumes.** There is one entry for each cell, in the order of the cells. *Caller: `assembly/skeleton_data.py:99-136`.* The entry says what is resolved. *Data check: `assembly/index_checks.py:232-237`: for an active cell J is the J of the cell list, the degree is the common q, the flag for rows is 1; for the others the list of resolved modes is empty.*

**Concludes.** Changed fields: `R`, one dictionary for each cell, resolved mode → (q, Q, 1 if rows exist); `B` and `W`, which nobody reads; `booked`, read only by `check_staircase`.
- Entry with a list "R" (cells that are not active): the modes of this list, here none. A mode listed twice stops the call.
- Entry with J: the modes −J, …, J. J < 0 stops the call, and so does a negative width for `B` or `W` (both are 0 in the tables of `skeleton`).
If there were fewer entries than cells, the lists would be shorter and a later test would stop with an index error, which counts as failed.

**Computes.** No arithmetic.

**Why.** By reading.

**Used by.** `assembly/index_checks.py:1750-1751`, only after `check_balance` has passed. Otherwise the fields are missing and the later tests fail. In the self-test `checks/selftest_stage.py:3225`.

**Open.** Nothing.

## `SkeletonBooking.check_axis_modes` (lines 201-205)

Exact. A pass says: a cell that touches the axis r = 0 (i = 0) resolves no mode n ≠ 0. *Assumption:* the field `R` (`read_mode_sets`). *Caller:* `assembly/index_checks.py:1682`. The same is tested on the cell list at `cells/skeleton.py:31`.

## `SkeletonBooking.check_degrees` (lines 207-213)

Exact. A pass says for each cell and resolved mode: q ≥ −1, Q ≥ max(q, 0) + 2, the flag for rows is 0 or 1, and q ≥ 2 if it is 1. Here Q is the degree used inside the cell. In the run the flag is 1 on every active cell, so q ≥ 2 and Q ≥ q + 2. *Assumption:* the field `R`. *Caller:* `assembly/index_checks.py:1683`. That Q is the degree with which the leaves were made is tested there at :929-933. The stronger 3 ≤ q ≤ 6 is a clause (`checks/side_conditions.py:458-464, 655`).

## `SkeletonBooking.datum_groups` (lines 226-236)

Exact. It sorts the data by (place, mode) and returns three arrays: the different pairs (place, mode); for each pair the number of the first datum that has it; and the set of its slots, as a whole number with bit s set for the slot s. The result is kept, a second call returns the same. *Assumptions:* there is at least one datum (else NumPy stops with an error); the slots are 0 to 62: *test :232*, so that the bits fit into 64-bit integers with sign. For this the largest slot 6q + 7 must be ≤ 62, that is q ≤ 9; larger q fails. **A slot that occurs twice is not seen here**; `check_unique_data` excludes it. *Callers:* `check_data_slots` (:249), `check_sides_data` (:318).

## `SkeletonBooking.check_data_slots` (lines 238-277)

**Assumes.**
- Different data differ in (place, mode, slot). *Test: `check_unique_data`.* Without it a slot that occurs twice would look like one.
- The field `R`. *`read_mode_sets`.*
- The first number of a place is 0, 1 or 2. *Caller: `skeleton`, conclusion 1.* Any other number would be treated like 2, a corner.

**Concludes.** Output: nothing, or `InputMissing` if there are no numbered data, which stops the run. Changed: the field `q`, and what `_has_blocks` and `datum_groups` keep. A pass says:
1. Some cell resolves a mode, and all cells that resolve one use one degree q. The two slot numbers in the table of the deletions are 5(q+1) and 6q+7: the lowest pressure moment of a vertical piece and the highest of a horizontal one.
2. *Kinds.* Kind "pressure" stands exactly at the slots ≥ 5(q+1) of vertical and ≥ 5q+8 of horizontal pieces, kind ψ exactly at slot 3 of corners.
3. *Slots.* For each place and mode n that occurs, exactly these slots exist:

| place | n ≠ 0 | n = 0 |
|---|---|---|
| vertical piece, r > 0 | 0, …, 6q+4 | the same without 0 |
| horizontal piece, z > 0 | 0, …, 6q+7 | the same without 2w |
| horizontal piece, z = 0 | 0, …, 6q+7 | the same without w, …, 3w+q |
| corner, r > 0, z > 0 | 0, 1, 2 | 0, 1, 2, 3 |
| corner, r > 0, z = 0 | 0, 1, 2 | 0 |

4. No datum lies on the axis r = 0, except on horizontal pieces that begin there. A number that `skeleton` never filled has the place (0, 0, 0, 0) and fails here.

Deleted unknowns are part of the tables; so 3 holds for the numbering before deletion.
**What it does not say:** that a place occurs at all. This is `check_sides_data`.

**Computes.** Sets of slots as whole numbers, compared bit by bit.

**Why.** All numbers are whole numbers.
- *1.* The set of the degrees q in `R`, over all cells and resolved modes, must have exactly one element (:242-243). Line 247 is the statement on the two slot numbers. (A missing second number would pass; `skeleton` always writes it.) That they are the lowest and the highest pressure moment follows from 2 and 3: these slots run from 5(q+1) to 6q+4 on a vertical and from 5q+8 to 6q+7 on a horizontal piece. There is at least one, since q ≥ 2 (`check_degrees`, with the flag 1 of `read_mode_sets`).
- *2.* Line 256 compares two pairs of lists, entry by entry over all data: "the kind is pressure" with "the place is a vertical piece and the slot is ≥ 5(q+1), or it is a horizontal one and the slot is ≥ 5q+8"; and "the kind is ψ" with "the place is a corner and the slot is 3". Equal lists mean "exactly if".
- *3.* By `datum_groups` each datum belongs to one group (place, mode), and the word of a group has the bit s exactly if one of its data has the slot s. All slots are ≤ 62, so different slots are different bits of a number below 2⁶³, and the change to a Python number (:261) loses nothing. The loop :259 visits every group, so every place and mode that occurs. `_bits(lo, hi)` is (2^hi − 1) xor (2^lo − 1), for 0 ≤ lo ≤ hi the word with the bits lo, …, hi−1. So the demanded word has these bits. *Vertical:* 0, …, 6q+4; for n = 0 the bit 0 is changed from 1 to 0 (:264). *Horizontal:* 0, …, 6q+7; for n = 0 without 2w (:268); for n = 0 and z = 0 also without w, …, 3w+q, which contain 2w (:270). *Corner:* 15 is 0, 1, 2, 3 and 7 is 0, 1, 2; for n = 0 and z = 0 the word is 1, the slot 0 alone (:273-275). Line 276 demands equality. This is the table. By the first assumption each slot of a group belongs to one datum only.
- *4.* Lines 263 and 272 demand r > 0 for each vertical piece and each corner. The place (0, 0, 0, 0) is a vertical piece with r = 0, so it fails. ∎

**Used by.** `assembly/index_checks.py:1684`. As a data check it is named on the pages of `assembly/final_map.py` (slots of plane data). The rule itself is made at `cells/mesh.py:141-161, 170-178` with the options of `cells/skeleton_maps.py:73, 84`; the table above is a second writing of it.

**Open.** Nothing.

## `SkeletonBooking.incidence` (lines 279-298)

Exact. It fills three fields. `cells_of`: for each datum that occurs in a block, the sorted list of the cells that use it, a cell twice if it uses it twice. `sides`: for each line r = const and z = const, the sides of cells on it, with ends and cell. `corners`: for each point the cells that have it as a corner. A second call does nothing. *Assumptions:* the offsets of the blocks are 0 = o₀ ≤ o₁ ≤ … ≤ the length of the list. *Test: `check_blocks_once` (:349-350).* At least one block with data. *Else NumPy or a later comparison stops.* *Callers:* `check_sides_data` (:317), `check_incidence` (:394), `check_gauge` (:566, 648).

## `SkeletonBooking.boundary_cells` (lines 300-311)

Exact. For a place it returns two sorted lists of cells. For a piece of a side both are the cells that have a side containing the whole piece. For a corner point the first list has the cells with this corner; the second has all cells whose boundary contains the point, also in the middle of a side. *Assumptions:* `incidence` has run. *Callers:* `check_incidence` (:403), `check_gauge` (:605, 651, 662).

## `SkeletonBooking.check_sides_data` (lines 313-334)

**Assumes.**
- What `check_triples`, `check_blocks_once`, `check_incidence` (both calls) and `check_data_slots` conclude; the field `R`. *Same run.*
- *Dyadic pieces.* If K uses a datum on a piece, this piece is a whole side of K, or the lower or upper half of one. *Caller: `skeleton`, conclusions 1 to 3: the block (K, n) has the numbers of the maps of K and removed data on pieces that K sees. The maps ask only for sides that `Quadtree.sides` gives for K (`cells/skeleton_maps.py:104, 119-126, 229-235`; page `cells/mesh.md`), and `skeleton` takes its pieces from the same function (`assembly/skeleton_data.py:108-112`).*

**Concludes.** Output: nothing or `InputMissing`. Changed: what `incidence` and `datum_groups` keep. A pass says, for each cell K and each mode n that is resolved on K:
1. On each of the four sides of K off the axis, K uses data of the mode n either on the whole side, or on both halves and not on the whole. On the axis it uses none.
2. K uses data of the mode n at its four corners, or at the two with r > 0 if it touches the axis.
3. At each of these places K uses all data of the mode n that exist there.

**What the test alone does not say.** It adds lengths. A side [0, 4] with the pieces [0, 2] and [1, 3] would pass; the second assumption excludes this. It looks only at one datum for each pair (place, mode); 3 needs `check_incidence` with the option `shared`.

**Computes.** Sums of whole numbers.

**Why.** Fix K and a mode n resolved on K. For each pair (place P, n) that occurs, `datum_groups` gives one datum d on it. The loop :322 looks at the cells that use d, each once (`check_incidence`).
- *What is added.* Let P be a piece on the line r = a or z = a, and let K use d. By `check_incidence` P lies on the boundary of K, so on the side of K on this line. The length of P is added to the sum for (K, n, this line) (:325). Different pairs (P, n) with the same line are different pieces. So the sum for a side of K is the total length of the different pieces P on it whose datum d is used by K. If P is a corner point of K, 1 is added to the count for (K, n) (:326-327). So this count is the number of different corners of K whose datum d is used by K.
- *3.* Let K use d, and let d′ be another datum of the mode n on the same P. If P is a piece, a side of K contains it; if P is a corner of K, K has this corner. n is resolved on K. So K uses d′, by `check_incidence` with `shared`. Hence "K uses d" and "K uses some datum of the mode n on P" are the same.
- *1.* Off the axis the sum must be the length ℓ of the side (:331-332). By the second assumption only three pieces are possible: the whole side with length ℓ and the two halves with ℓ/2. One half alone gives ℓ/2, and the whole side with a half gives more than ℓ. So it is the whole side alone or both halves. On the axis `check_data_slots`, 4 says that there is no datum on a vertical piece; the test asks for the sum 0 there (:331).
- *2.* If r₀ > 0, the count must be 4 (:333), and K has four corners. If r₀ = 0, no datum sits at the two corners with r = 0 (`check_data_slots`, 4), and the count must be 2: the two others. ∎

**Used by.** `assembly/index_checks.py:1685`.

**Open.** Nothing.

## `SkeletonBooking.check_blocks_once` (lines 344-357)

Exact. A pass says: the offsets cut the list of data into consecutive blocks, from 0 to its end; no pair (cell, mode) has two blocks; each block belongs to a listed cell; no datum stands twice in one block; all numbers of data are between 0 and the number of data minus 1. *Assumption:* the common one. With no block at all the search for the smallest cell number stops with an error, so the test fails. *Caller:* `assembly/index_checks.py:1686`. What rests on it: `incidence` here, and the cutting into maps at `assembly/index_checks.py:247-254`.

## `SkeletonBooking.check_block_modes` (lines 359-377)

Exact. A pass says: the blocks of each cell K are named by exactly the modes that are resolved on K; in particular a cell that is not active has no block. *Assumption:* the field `R`. *Branch:* a block with the name 2³⁰ would stand for a joint block of all modes. It would be accepted without a look at the modes. `skeleton` never writes this name (`assembly/skeleton_data.py:139-141` writes −J, …, J). If J were ever 2³⁰ or more, the cell would have other blocks beside this one, and the test would fail. *Caller:* `assembly/index_checks.py:1687`. **Not said:** that the data in the block (K, n) have the mode n, see Notation.

## `SkeletonBooking.check_unique_data` (lines 379-386)

Exact. A pass says: the number of data minus the number of different triples (place, mode, slot) is the number of declared copies. `skeleton` declares none (`assembly/skeleton_data.py:169`), and `check_gauge` refuses tables with copies (:555-556). So different data have different triples. *Caller:* `assembly/index_checks.py:1688`. What rests on it: `check_data_slots`, and the look-up table (mode, slot, a, b) → datum at `assembly/index_checks.py:265`, which would lose an entry if two were equal.

## `SkeletonBooking.check_incidence` (lines 388-413)

**Assumes.** What `check_triples` (the cells are squares in whole units) and `check_blocks_once` conclude; the field `R`. No copies are declared (*see `check_unique_data`*). For a piece the first end is smaller than the second. *Caller: `skeleton`, conclusion 1; the pieces come from `Quadtree.sides`, whole sides or halves of sides of cells.*

**Concludes.** Output: nothing or `InputMissing`. Changed: what `incidence` keeps. It is called twice.
- *Without the option.* Each datum d is used by some cell, and by no cell twice. If a cell uses d, its closed boundary contains the place of d, and the mode of d is resolved on this cell.
- *With the option `shared`.* Let d have the mode n. If its place is a piece, each cell on which n is resolved and that has a side containing the whole piece uses d. If its place is a corner point, each cell on which n is resolved and that has this corner uses d. A cell that has the point in the middle of a side need not use d.

So two cells that have a common whole side and both resolve n use the same data of the mode n on pieces in this side and at its two ends. Let a side of a cell K be the union of two finer sides, and let K resolve n. Then K uses all data of the mode n on pieces in each half, in particular those that a finer cell uses. This does not include the data at the point between the halves. If neither finer cell resolves n, this says nothing about that side.

**Computes.** Look-ups in the lists of `incidence`.

**Why.**
- *The list of users.* By `check_blocks_once` each position of the list of data lies in exactly one block, and each number is one of 0, …, N−1, N the number of data. `incidence` files under d the cell of the block for each position where d stands. So the cell t stands in the list of d as often as d stands in blocks of t.
- *The two lists of a place* (`boundary_cells`). A piece [b, c] on a line: the cells with a side on this line from lo to hi, lo ≤ b and c ≤ hi. As b < c, these are exactly the cells with a side that contains the piece, and exactly those whose closed boundary contains it. A point: the first list has the cells with this corner. The second also has those with a side on its line r = const or z = const that contains it; the closed boundary is the union of the four closed sides, so these are the cells whose closed boundary contains the point.
- *Without the option.* Line 397: the number of data that occur in a block is N, so each datum occurs. For each datum: no cell stands twice in its list (:406), each cell is in the second list of its place (:408), and its mode is resolved there (:409).
- *With the option.* There are no declared copies, so each datum is looked at (:410). For each cell t of the first list of its place, n is not resolved on t, or t uses d (:411-412). For a piece this list has the cells with a side containing it, for a point the cells with this corner.
- *A common whole side S.* A datum of the mode n on a piece in S or at an end of S: both cells have S as a side, so both contain the piece, or have this corner. If both resolve n, both use it.
- *A side of K made of two finer sides.* A datum on a piece in one half: the side of K contains the half, so it contains the piece. K resolves n, so K uses the datum. ∎

**Used by.** `assembly/index_checks.py:1689-1690`, with the option set at :1749 for the second entry.

**Open.** Nothing.

## `SkeletonBooking.check_kinds` (lines 415-422)

Exact. A pass says: each datum has one of the three kinds, and ψ occurs only for n = 0. `check_data_slots` gives the second part too, and which slots have the kinds pressure and ψ; only this test excludes other numbers as kinds. *Caller:* `assembly/index_checks.py:1691`.

## `SkeletonBooking.check_plane_list` (lines 424-441)

**Assumes.** The common assumption.

**Concludes.** Output: nothing, or `InputMissing` if there is no list. A pass says: the *plane list* contains each datum with n ≠ 0 on z = 0 exactly once and nothing else. These are the data on horizontal pieces with z = 0 and at corners with z = 0. For each entry the mode and the slot are those of the datum; a, b are the ends r₀, r₁ of the piece, or a = r and b = −1 at a corner; the flag "keep" is 0 or 1. An empty list passes if there are no such data.

**Computes.** Comparisons of integer arrays.

**Why.** By reading: the sorted list is compared with the list of all such data.

**Used by.** `assembly/index_checks.py:1693`. The list is then used at `assembly/index_checks.py:262-271`, where the lists of the block matrices are compared with it (:368-371 for block 0, :1387-1396 for the others). `assembly/final_map.py` identifies unknowns of different blocks with these entries.

**Open.** Nothing.

## `SkeletonBooking.check_exterior_cover` (lines 443-450)

Exact. A pass says: the intervals of n in the short list for the exterior cover each whole number once, and each has one of the two names "pointwise" or "exterior". *Assumption:* the common one. *Caller:* `assembly/index_checks.py:1694`.
**In the run this test says nothing about the data.** The list is written by `skeleton` itself: n ≤ −1, n = 0, n ≥ 1 (`assembly/skeleton_data.py:159-161`), always the same. The conditions that were really tested outside the root square come from `exterior/labels.py` and `weights/tail.py`; their cover is tested by `uncovered` (`assembly/label_cover.py`). The same holds for the next three sections.

## `SkeletonBooking._is_down_set` (lines 452-470)

Exact. For a list of cells it stops unless their union is {0 ≤ r ≤ R, 0 ≤ z ≤ h(r)} with a step function h > 0 that does not increase. With the second argument true it also demands h = R everywhere, so the union is a square at the origin. It goes through the strips between neighbouring r-values, sorts the cells that cross the strip by height, and demands that they lie on each other without gap or overlap from z = 0 on. *Assumption:* listed cells (`check_triples`). An empty list stops. *Caller:* `check_staircase` (:489).

## `SkeletonBooking.check_staircase` (lines 472-490)

Exact. A pass says: for each interval of n with the name "exterior" outside the root square, the cells that do not carry the same name form a union as in `_is_down_set`, a square for the interval [0, 0] with constant 2; and no cell carries the name for an interval that is not in the list. In the run no cell carries the name (`assembly/skeleton_data.py:102, 135` writes only "pointwise"). So the test looks at the set of all cells, and passes if `check_cover` does. *Assumption:* the field `booked`. *Caller:* `assembly/index_checks.py:1695`.

## `SkeletonBooking.check_exterior_constant` (lines 492-511)

Exact, in fractions. For each interval of n with the name "exterior" and constant H, let k = 0 if the interval contains 0, else k = m·min|n|. A pass says: if k = 0, then H ≤ 1/4, or the interval is [0, 0] and H = 2; if k ≠ 0, then 0 < H ≤ 1/4 + (k−1)². *Assumption:* m ≥ 1 (*test :137*). In the run H is 1/4 + (m−1)², 2 and 1/4 + (m−1)² for the three intervals, written by `skeleton` (`assembly/skeleton_data.py:149, 159-161`), so the test cannot fail and says nothing about the data. The one constant that is used, H = 2 for n = 0, is demanded of the real entries at `assembly/label_cover.py:48-49, 156-161`. *Caller:* `assembly/index_checks.py:1696`.

## `SkeletonBooking.pressure_classes` (lines 513-541)

**Assumes.**
- The cells tile the root square and are balanced. *Tests `check_cover`, `check_balance`.*
- The argument is the mode 0. *Caller: :563, the only one.*
- The field `R`, with the flag 1 for rows where n = 0 is resolved. *`read_mode_sets`; data check `assembly/index_checks.py:236-237`.* The code takes as row cells those with this flag.

**Concludes.** Three outputs: a dictionary, the set of row cells, the set of all cells. The *nodes* are (K, left) and (K, right) for the row cells K, without (K, left) if K touches the axis. The dictionary gives each node a representative. Two nodes have the same one exactly if they are joined by a chain of these rules:
- (J1) a vertical side that is a whole side of two row cells joins the two nodes at it;
- (J2) a horizontal side that is a whole side of two row cells joins left with left and right with right;
- (J3) a side of a row cell K that consists of whole sides of two finer row cells K₁ (lower or left) and K₂: a vertical one joins (K, that side) with the facing nodes of K₁ and K₂; a horizontal one joins (K, left) with (K₁, left), (K₁, right) with (K₂, left), (K, right) with (K₂, right).

If only one of the two finer cells is a row cell, nothing is joined. A rule that names a missing node on the axis joins nothing. All row cells have the same q, else the call stops.

**Computes.** A partition by union and search.

**Why.** For a neighbour of the same size or two finer ones, `_cells_across` gives exactly these cells, and the rules are applied from K. For a coarser neighbour it gives nothing; the rule is applied from the coarser cell. A square across that is outside gives nothing.

**Used by.** `check_gauge` (:563). The same rules stand in `cells/gauge.py:57-94`, `cells/skeleton.py:72-108`, where the deletions are chosen, and a further time in `count/conformity_gauge.py` (section `check_gauge` there, rules J1 to J3).

**Open.** Nothing.

## `SkeletonBooking.check_gauge` (lines 543-668)

For n = 0 some pressure moments, and if needed some values of ψ, are superfluous. The program sets them to 0 ("deletes" them). This is the second test that the choice is allowed. The first is `check_gauge` in `count/conformity_gauge.py`; its page explains why a deletion changes nothing. It also explains the vectors used here: for one number p_c for each class c of nodes there is a vector g(p) of pressure moments that no cell form notices.

**Assumes.**
- The tests of the mesh, `check_blocks_once`, `check_incidence` and `check_data_slots` pass. *Same run.* The last one gives that the two slots in the table are the lowest pressure moment of a vertical piece and the highest (degree q−1) of a horizontal one; this function only compares with the table. *(Tests :247-248, 253-257.)*
- The fields `R` (`read_mode_sets`) and what `pressure_classes` concludes. On a cell where n = 0 is resolved the flag for rows is 1, so the row cells of `pressure_classes` are those of the Notation. *Data check: `assembly/index_checks.py:236-237`.*
- The list of deletions is the list of the unknowns that are missing in the matrices. *Data check: `assembly/index_checks.py:242-260`: each unknown that is in a block here but in no matrix column is in the list, and no unknown of the list is a matrix column. That test uses nothing of this section (page `assembly/index_checks.md`, `IndexState.check_skeleton_cells`), so there is no circle.*
- What g(p) is on a side of a row cell K with numbers s (left), t (right), as on the page of `count/conformity_gauge.py`: on a whole vertical side the lowest moment is p·√len (up to the unit) and the others are 0; on a horizontal side [a, b] the moment of degree l is t·F_l(b) − s·F_l(a) up to a positive factor, F_l(e) = ∫₀^e r·P_l dr.

**Concludes.** Output: nothing, or `InputMissing` if a table is missing or copies are declared. Changed: `n_deleted`, which nobody reads. A pass says:
1. The deleted unknowns are different. Those in the lists "p" and "pz" are pressure moments with n = 0, those in "psi" are values of ψ at corners.
2. *Pressure.* The linear map from the numbers (p_c) to the deleted entries of g(p) is one to one and onto. So for each vector x there is exactly one p such that x − g(p) is 0 at all deleted pressure moments. Both branches give this:
 - *Some deletion lies on a horizontal side* (:568-618). Then q ≥ 3. Each deletion on a horizontal side is the highest moment (degree q−1) on a whole side of a row cell K off the axis. It is an edge between the classes of (K, left) and (K, right), and these edges form no cycle. Each other deletion is the lowest moment on a whole vertical side of a row cell. Each tree of the forest of classes has exactly one of these. The number of deletions is the number of classes.
 - *All deletions lie on vertical sides, or there is none* (:622-642). Each is the lowest moment on the side of a row cell K, or on one half of it, and each class has exactly one. It does not lie on a half whose finer cell is a row cell while the other finer cell is not.
3. *ψ.* Join two row cells if a corner of one lies on the boundary of the other. A deleted ψ lies on the boundary of exactly one connected set of row cells. Two deleted values lie on different sets. No such set contains a cell that touches r = 0 or z = 0.

In a run that passes no ψ is deleted (`checks/clauses.py:828-833`), so 3 is empty.

**Computes.** Partitions of classes and of cells, comparisons of whole numbers. No linear algebra.

**Why.** *First branch.* ∫_a^b r·P_{q−1} dr = 0 for q−1 ≥ 2, so F(b) = F(a) for F = F_{q−1}, and the deleted moment is F(a)·(p_right − p_left) up to a positive factor. F(a) ≠ 0 for a > 0, since P_{q−1} has no zero on [0, a). So each edge fixes a difference and each root one value; a forest has exactly one solution. *Second branch.* A whole side gives p_c times a positive number, and so does a half if both finer cells are row cells, by (J3). If only the finer cell y at the other half is a row cell, the half formula gives a positive multiple of 2p_c − p_y. (If neither is one, the side is not divided: `assembly/skeleton_data.py:106-108`.) So each class has one row 1 or (2, −1): the matrix is strictly diagonally dominant. ∎

**Used by.** `assembly/index_checks.py:1692`. No output is read. The argument for the deletions rests on the test in the stage `conformity`, not on this function. Its page is `Audit/count/conformity.md`: for which sets of active cells (`activation_levels`, `merge`; in a run that passes block 0 stands for all), with which numbering (`numbering_of`; the same function makes the numbering for the tables here, `count/assembly.py:133`), and where a pass is demanded (`check_level`, `merge`).

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `InputMissing.__init__` | 28-29 | glue | keeps the text that says what is missing |
| `_bits` | 58-60 | part | the whole number with the bits lo to hi−1 set; in `SkeletonBooking.check_data_slots` |
| `_corners` | 63-65 | part | the four corners of a box; in `SkeletonBooking.incidence` and `SkeletonBooking.check_gauge` |
| `_leaf_containing` | 68-74 | part | the listed cell that is equal to or contains a given square, or nothing; in `SkeletonBooking.check_balance` |
| `_cells_across` | 77-98 | part | the cell of the same size behind a side, or the two of half size (lower or left first) if both are listed; else nothing: outside, or coarser neighbour; in `SkeletonBooking.pressure_classes` and `SkeletonBooking.check_gauge` (:634) |
| `SkeletonBooking.__init__` | 132-141 | glue | keeps the tables, reads the cells as whole numbers, demands m ≥ 1; made at `assembly/index_checks.py:96` |
| `SkeletonBooking._has_blocks` | 215-224 | glue | are there numbered data; if yes, gives their arrays short names. `skeleton` always writes them |
| `SkeletonBooking._find_root` | 337-342 | part | the representative of a set in a partition; it shortens paths and changes no set |
| `SkeletonBooking.pressure_classes.join` | 524-526 | part | unites two classes if both nodes exist; in `SkeletonBooking.pressure_classes` |
| `SkeletonBooking.check_gauge.top` | 576-579 | part | the root of a tree of classes; in `SkeletonBooking.check_gauge` |
