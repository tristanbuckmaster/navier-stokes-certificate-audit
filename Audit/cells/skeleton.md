# cells/skeleton.py

Neighbouring cells of the mesh share data on their common sides and corners: moments of the velocity, of its normal derivatives and of the pressure on each side, and four numbers at each corner. These shared data are the *skeleton unknowns*. For one block l the file gives each of them a number, removes a few pressure moments that are not needed (see `block_numbering`), and lists for each cell the numbers of its data. No arithmetic with rounding enters a result. The results go to the matrices of the cells (`cells/block_leaves.py:548`, `cells/block_zero.py:261`), to the tests of the numbering (`count/conformity.py:140`) and to the tests of the lists (`count/assembly.py:133`).

**Notation.** A cell is (level, i, j), the square [ih,(i+1)h] × [jh,(j+1)h] with h = H₀/2^level. A *unit* is H₀/2^Lmax, the side of the smallest square allowed. A side is ('R', r, z₁, z₂) or ('Z', z, r₁, r₂), a corner (r, z), all in units. The *slot* of a datum is its place in the list of the data of one side (6q+5 or 6q+8 of them) or one corner (4). J is the largest |n| on a cell. A cell is *active* in block l if l is at most its last block. A cell is *coupled* if the given flow couples its modes n with each other. "Line 28" is a line of this file; `:28` belongs to the file named last. "Stops" means that a test ends the call without a result.

## `quadtree_of` (lines 19-32)

**Assumes.** Nothing about the data beyond their type: a table of cells with box and J, the size H₀, Lmax, q. *Caller: line 163, the only one; `cells/leaf_setup.py:409` hands on what the reader gives.*

**Concludes.** One output, a mesh object. If the call returns:
1. The set of its smallest squares is exactly the set of cells of the data. *Test: line 28.*
2. So the cells fill the square [0,H₀]² without overlap, and two cells with a common piece of a side differ by at most one level. The object is made by cutting squares into four and then by further cuts until this holds (`cells/mesh.py:41-71`), whatever the rule for cutting says. *Contract of `Quadtree` (page `cells/mesh.md`), conclusions 1 and 2. Tested once more, on the stored lists: `assembly/skeleton.py:149-175`.*
3. Each stored box equals, as four doubles, the box of the cell formed from H₀ (`cells/mesh.py:73-77`). *Test: line 29; "not a number" fails it.* For H₀ = 40960 (*test* `checks/side_conditions.py:672-674`) this box is exact: whole numbers times 40960/2^level. *Tested once more in fractions: `assembly/index_checks.py:239-241`.*
4. A cell that touches the axis (i = 0) carries only n = 0. *Test: line 31.*

**Computes.** The set of all squares that contain a cell properly. Then the mesh by cutting each square that belongs to this set. The rule for cutting finds the square from its corner and its side with a logarithm and two quotients in doubles, rounded to whole numbers. An error there could only give another mesh, and test 1 would stop.

**Why.** 1, 3, 4 are the tests. 2 holds for every mesh that `cells/mesh.py` makes, and by 1 it is the mesh of the cells. ∎

**Used by.** Line 163. Conclusions 3 and 4 are used by the geometry of the cells (`cells/cell_geometry.py:299` and what follows), since `block_numbering` is called before any matrix is made.

**Open.** Nothing.

## `plane_list` (lines 149-157)

Exact. From a numbering it makes the list of the unknowns that lie on the plane z = 0 and belong to a mode n ≠ 0. One row for each: (number, n, slot, a, b). For a side a and b are its two ends in r, for a corner a is its r and b = −1. Unknowns that the numbering has marked as absent are left out. The callers use that **no such unknown is missing**: they are the ones that are kept for the last system, where the two halves z > 0 and z < 0 are joined (`cells/block_leaves.py:596`, `assembly/final_map.py:72-96`). They also use that the rows name the right datum. *Assumption:* the two tables of the numbering contain every datum that some cell uses. *Caller: line 176, after `skeleton_maps`, which enters each datum when a cell asks for it (`cells/skeleton_maps.py:229-245`).* The data with n = 0 on z = 0 are not listed, since those that vanish by symmetry are left out by the numbering (`cells/skeleton_maps.py:73`, `:84`).

*Tested later against a second list* made at `assembly/skeleton_data.py:49-73`, which in turn must contain exactly the data at z = 0 with n ≠ 0 (`assembly/skeleton.py:424-441`): `assembly/index_checks.py:368-371` for block 0 and `:1387-1396` for the others. The order of the rows is not compared there with the order in other blocks; it is the same because all blocks with the same active cells are numbered in the same way. *Used by* line 176 only. Open: nothing.

## `block_numbering` (lines 160-196)

**Assumes.**
- `skeleton_maps` gives a numbering D, for each active cell and each n with |n| ≤ J the numbers of its data, and the matrices T that make the traces of the cell from these data. All numbers are ≥ 0 and below D.count. The same datum has the same number in all cells, and different data have different numbers. The lists for n and −n name the same data in the same order. *Contract of `cells/skeleton_maps.py:192-246`. Later tests of the result: numbers ≥ 0, line 237 there, for every numbering. For the numbering **without** removal: the maps, the lists and the order for ±n, `count/conformity_maps.py:105-141`, called by `count/conformity.py:63-68` with the numbering of `:54`. For the numbering **with** removal only the maps and lists for n ≥ 0 are compared with those without (`DELETIONS_ONLY`, page `count/conformity_gauge.md`, `_trace_maps`). Its lists for n < 0 are tested only in part, in the stage `assembly`: which data exist, that a cell uses only data on its boundary, and the length of each list (`assembly/skeleton.py:238-277, 388-413`, `assembly/index_checks.py:250-254`). That they name the same data as the lists for −n, in the same order, no test compares; this rests on conclusion 3 of `skeleton_maps`.*
- With all cells active, `segments` (`cells/gauge.py:102-132`) returns a table side → slot such that (a) each side in it is a whole side of a cell with i > 0, or the right side of a cell with i = 0, as `Quadtree.sides` gives it; (b) the slot is a pressure moment of this side, the last one (6q+7) on a horizontal side, the first one (5q+5) on a vertical side; (c) there are as many entries as classes of vertical sides. *Contract of `segments`, page `cells/gauge.md`, conclusions 1 to 3. That the slot is an unknown is tested at `cells/skeleton_maps.py:78`. That the mode is n = 0: `cells/skeleton_maps.py:76`.*
- Lengths, last blocks and the numbers J are those of the run. *Caller: every call hands on a setup from `cells/leaf_setup.py:376-412`.*
- The choice of the removed data is good. There are vectors of pressure data that no cell feels, one for each class of vertical sides. Good means: (a) to every vector of data one can add such a vector so that all removed data become 0; (b) nothing else changes in the maps and lists. So the removal loses nothing. The function does not know this. *Later test, in the stage `conformity`: `count/conformity.py:72`, `:83` and `:165` with `count/conformity_gauge.py:265-309`. It compares this function with itself, once with removal and once without (`count/conformity.py:52-54`). What a pass says: `check_level`, conclusion 2, and `merge` on the page `count/conformity.md`. The last stage needs a pass (`driver/stages.py:77-80`).*

**Concludes.** Six outputs. Nothing is changed. If the call returns:
1. *D, the two kinds of maps, the numbers*: as `skeleton_maps` gives them, for the removal described below.
2. *The result depends on l only through the set of active cells* (and l stands in the names, which the callers replace, `cells/block_leaves.py:598`). In a certified run every cell is active in all blocks 0, …, l\*. *Tests: `checks/clauses.py:806-808`, and `plane/admissible_charge.py:55-57`.* So all blocks have the same numbering, and the test of conformity, which runs for the smallest block of each set of active cells (`count/conformity.py:31-34`), covers them all (page `count/conformity.md`, `activation_levels` and `merge`, "For all blocks").
3. *Leaves*, in the sorted order of the active cells. A coupled cell has one leaf (cell, 'C', numbers, name, 0); the numbers are those for n = −J, then −J+1, …, then J. An uncoupled cell has one leaf (cell, n, numbers, name, n+J) for each n from −J to J. No active cell is missing, no other occurs.
4. The numbers that occur in no leaf are exactly those of the removed data. All numbers of the leaves are ≥ 0 and below D.count.
5. *Plane list*: the rows of `plane_list` whose number occurs in a leaf.

*Option.* `gauges` = true in all calls that lead to a matrix or a list. False only in `count/conformity.py:54`; then nothing is removed.

**Computes.** Removed data, with the option on and all cells active: those of `segments` (`cells/gauge.py:102-132`). For each class of vertical sides one pressure moment with n = 0 is removed; no corner value is removed (*tested again: `checks/clauses.py:828-832`*). If some cell is not active, `row_cell_gauges` chooses instead. This does not happen in a certified run, by 2. Cells that are not active get J = −1, so they have no data.

**Why.** For 4: when the numbering meets a removed datum, the datum has got a number, and its place gets the mark −1 (`cells/skeleton_maps.py:72-89`). So this number is in no leaf. The test at line 193 compares only two counts: unused numbers and removed data. It gives 4 if each removed datum is really met; a removed datum that is never met could otherwise hide another unused number. Each is met: `segments` takes sides of cells as `Quadtree.sides` gives them (second assumption). With all cells active the maps for n = 0 use the same sides (`cells/skeleton_maps.py:104`, `:209-210`: no side is joined). On each such side the cell sees other data besides the removed one, so the side is entered (`:229-235`). Hence at least as many numbers are unused as data are removed, and by the test no more. The rest is plain from the construction. ∎

*Remark.* For the numbering with removal no test found compares the lists for n < 0 with those for −n (first assumption). The supplier is conclusion 3 of `skeleton_maps`.

**Used by.** `cells/block_leaves.py:548`, `cells/block_zero.py:261`, `count/conformity.py:140`, `count/assembly.py:133`; in self tests `checks/selftest_stage.py:1693`, `:1950`, `:3176`. The numbers in the leaves are compared at `assembly/index_checks.py:826-845` with those of the call at `count/assembly.py:133`. This is the same function, so the test finds a damaged or mixed-up list, not an error in the numbering. An error in the numbering is found by the test of conformity. For block 0 and the other blocks of the same job, `cells/block_leaves.py:553-555` asks that the maps (without their error bounds) are equal.

**If it fails.** No caller catches a failure here; the job ends.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `row_cell_gauges` | 72-146 | proposal; not reached in a certified run | Chooses the data to remove if some cells are not active (line 172): for each class of vertical sides one pressure moment with n = 0, the highest one on a horizontal side (slot 6q+7) or the lowest one on a vertical side (slot 5q+5); and one corner value of the stream function in each connected part that touches neither the axis nor the plane. The test that decides is that of conformity, as for `block_numbering`. Not reached: all cells are active, see conclusion 2 there. Unlike `cells/gauge.py:105` it does not test q ≥ 3; `checks/side_conditions.py:458-464` does |
| `quadtree_of.refine` | 24-25 | part of `quadtree_of` | the rule for cutting; a wrong answer is found by the test at line 28 |
| `node_order` | 35-40 | part of `row_cell_gauges` | an order that prefers sides far from the axis with large weight; any order would do |
| `node_order.key` | 37-39 | part of `row_cell_gauges` | the value by which it sorts, in doubles |
| `side_end_points` | 43-49 | part of `row_cell_gauges` | the two corners at the ends of a side |
| `_Partition.__init__` | 55-56 | part of `row_cell_gauges` | classes of a set, at first one for each element |
| `_Partition.add` | 58-59 | part of `row_cell_gauges` | adds an element |
| `_Partition.find` | 61-66 | part of `row_cell_gauges` | the element that stands for a class |
| `_Partition.join` | 68-69 | part of `row_cell_gauges` | joins two classes |
