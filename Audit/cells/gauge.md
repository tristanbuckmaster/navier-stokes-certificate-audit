# cells/gauge.py

The pressure is fixed only up to some vectors that no cell feels. The file chooses pressure data with n = 0 that are removed from the numbering, one for each class of vertical sides. The only caller is `block_numbering` (`cells/skeleton.py:170`), and only if all cells are active.
All decisions are made in whole numbers. Doubles are used only to choose between equally good sides (`_node_weight`).
A cell is (level, i, j); i counts from the axis, so i = 0 means that the cell touches r = 0. L, R are the vertical sides (left, right), B, T the horizontal ones. A side is *whole* if `Quadtree.sides` (page `cells/mesh.md`) names it by one key.
The *slots* of a side for n = 0 are those of `cells/mesh.md`. A horizontal side has 6q+8, the last q of them pressure moments. A vertical side has 6q+5, the last q of them pressure moments.
Read a second time on 29 December 2026: every section against the source, the proofs done again, the suppliers at their lines. The second reader also ran the two functions on 400 small random meshes (at most 5 levels): the classes agreed with a separate program for the three rules below, and conclusions 1 to 3 of `segments` held. (In each of these meshes only one tree was left at the end.) That is evidence, not proof. Not checked: the proofs of the two later tests that decide whether the choice is allowed (they stand on the pages `count/conformity_gauge.md` and `assembly/skeleton.md`).

## `node_classes` (lines 57-94)

**Assumes.** The mesh is a quadtree with the 2:1 rule. *Test: `cells/skeleton.py:28`; contract of `Quadtree`. Line 75 tests again that finer neighbours are leaves.*

**Concludes.** Output: a table whose values are lists. The elements are the pairs (cell, R) for every leaf and (cell, L) for every leaf with i > 0. Each element stands in exactly one list, and no list is empty. The mesh is not changed. Two elements are in one class if they are joined by a chain of these steps:
- two leaves touch along a vertical side: R of the left one and L of the right one;
- two leaves of one size touch along a horizontal side: the two L (if i > 0), and the two R;
- one leaf touches two smaller ones along a horizontal side: its L (if i > 0) and the L of the inner small one, its R and the R of the outer small one, and the two small sides between these.

**Computes.** Whole numbers and a partition by representatives (`_Partition`).

**Why.** Read off from lines 61-93. A contact with a coarser neighbour is met when the loop is at that neighbour. The left side of a cell with i = 0 is never asked for: on a vertical side the cell to the right of another one has i > 0, and line 86 asks for i > 0.

**Used by.** `segments` (:106).

**Open.** Nothing.

## `segments` (lines 102-132)

**Assumes.**
- q is a whole number ≥ 3. *Test: line 105 for "≥ 3". Later test `checks/side_conditions.py:458-464` for "whole number" (and q ≤ 6).*
- The mesh as in `node_classes`, and all cells are active. *Caller: `cells/skeleton.py:170` takes this branch only then.* The function itself does not look at the active cells.
- `row_factor` gives a number for a cell (0 if the cell is missing there). Nothing is assumed of their values, because they decide only which side is taken.

**Concludes.** Output: a table side → slot. Nothing else is changed. If the function returns:
1. Each side in the table is a whole side of a leaf, as `Quadtree.sides` gives it with `single` empty. It is a horizontal side of a cell with i > 0, or a vertical side that is not the left side of a cell with i = 0. So r > 0 on every vertical side in the table, and no horizontal side in it touches the axis.
2. The slot is a pressure moment of this side: 6q+7, the highest one, on a horizontal side; 5q+5, the lowest one, on a vertical side.
3. The table has as many entries as `node_classes` has classes. *Test: line 131.*

*Not concluded here:*
- That the slot is an unknown of the side. *Later test: `cells/skeleton_maps.py:78`.*
- That nothing is lost by the removal. *Later test, in the stage `conformity`: `count/conformity_gauge.py:265-309` with `count/conformity.py:72, 83, 165`.* A wrong choice of sides here, with the right number of them, is not seen in this file. A second later test, in the stage `assembly`, looks at the forest, at the one vertical side for each tree and at the number of classes: `assembly/skeleton.py:543-642`, called through `assembly/index_checks.py:1692`, a pass demanded at `count/assembly.py:144`.

**Computes.**
- A forest whose points are the classes. The cells with i > 0 are taken in the order of falling i (i counts in the level of the cell, so this is not the order of the radius; the order does not matter for the conclusions). If the classes of L and R of a cell are not yet in one tree and its side T or B is whole, the two trees are joined, and this side (T first) gets the slot 6q+7. *Test* line 123: no side is taken twice.
- For each tree that is left: one whole vertical side of an element of the tree gets the slot 5q+5. The one with the largest `_node_weight` is taken.

**Why.** *1* and *2* follow from lines 116-130 and the elements of `node_classes`; the pressure slots are 5q+8, …, 6q+7 and 5q+5, …, 6q+4. *3* is the test. It would hold without it: the test at line 123 and the letter in the name of a side show that no two entries of the table fall together, each join lowers the number of trees by one and gives one horizontal side, and each tree that is left gives one vertical side. Two trees cannot give the same one, since the two elements at a common whole side are in one class. *A tree always has a whole vertical side:* if the side of an element is divided, the small neighbour across it names its half as a whole side, and its element is in the same class. If there were none, line 129 would stop with an error of Python.

**Used by.** `cells/skeleton.py:170` in `block_numbering`, which uses conclusions 1 to 3.

**If it fails.** No caller catches it; the job ends.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_highest_pressure_moment` | 15-16 | part of `segments` | 6q+7, the last slot of a horizontal side |
| `_lowest_pressure_moment` | 19-20 | part of `segments` | 5q+5, the first pressure slot of a vertical side |
| `_Partition.__init__`, `add`, `root`, `join` | 26-40 | part of `node_classes` | sets with a representative; exact |
| `_finer_neighbours` | 48-54 | part of `node_classes` | the two quarters of a divided neighbour that touch the cell, the one with the smaller coordinate first; line 75 tests that both are leaves |
| `_node_weight` | 97-99 | proposal | radius of the side times the factor of its cell, in doubles, then the name of the element; only the order counts, and any order would do |
| `tree` in `segments` | 110-113 | part of `segments` | the root of a class in the forest |
