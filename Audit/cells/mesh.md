# cells/mesh.py

The mesh: a square [0, H₀] × [0, H₀] in (r, z), divided again and again into four equal squares, the *cells*. A cell is a triple (level, i, j). Its side is H₀/2^level.
The file also gives numbers to the data on the sides and corners of the cells, the *slots*. All is done in whole numbers, except `Quadtree.box`, the unit U, and the corners that are handed to the rule `refine`.
Users: `cells/skeleton.py`, `cells/gauge.py`, `cells/skeleton_maps.py`, `assembly/skeleton_data.py`, `count/conformity*.py`.
Read a second time on 29 December 2026: every section against the source, the proofs done again, the suppliers at their lines. The second reader also ran the file on 400 small random meshes (at most 5 levels) and compared the table of the slots for q = 3, 4, 6 and all three options; no difference was found. That is evidence, not proof. Not checked: what the slots mean (page `cells/skeleton_maps.md`).

**Units.** U = H₀/2^Lmax is the side of the finest cell. A *side key* is ('R', r, z₋, z₊) for a vertical side or ('Z', z, r₋, r₊) for a horizontal one, in units U. A *corner key* is (r, z) in units U.

## `Quadtree` (lines 20-71)

**Assumes.**
- Lmax is a whole number ≥ 0. *Later tests, in the stage `assembly`: `assembly/index_checks.py:222-224` (Lmax equals its whole part) and `assembly/skeleton.py:152` (no level is above it); a pass is demanded at `count/assembly.py:144`. The test at `cells/skeleton.py:28` compares only the cells, not Lmax.*
- H₀ = 40960, only for conclusion 4. *Later test: `checks/side_conditions.py:672-674`.*
- Nothing is assumed about the rule `refine`; it decides only which mesh is made.

**Concludes.** The object has:
1. `leaves`, a set of cells. **They cover the square, and two of them have no inner point in common.** Each level is ≤ Lmax.
2. **The 2:1 rule.** If two leaves have a piece of a side in common, their levels differ by at most 1.
3. `inner`, exactly the cells that were divided, that is, all proper ancestors of leaves.
4. `unit` = U = H₀/2^Lmax as a double, without error. `root_size`, `max_level` and `q` are the given numbers.

Then `cells/skeleton.py:28-30` tests that the leaves are exactly the cells of the data, and that all boxes agree. So 1 and 2 hold for the mesh of the count.

**Computes.** Division, first by the rule `refine`, then where a leaf is too coarse beside a finer one, until a whole pass changes nothing.

**Why.**
- *1.* It holds for the square alone. To divide a cell into its four quarters keeps it. In `_balance` only a leaf of level < Lmax is divided, since a leaf of a level higher by at least 2 exists.
- *The loop ends:* each change adds three leaves, and there are at most 4^Lmax.
- *2.* In the last pass nothing changed, so every leaf A was looked at with its four neighbour places of the same level. If a neighbour B is coarser and touches A along a piece of a side, then B contains that place, so the search :64-65 finds B, and its level is at least that of A minus 1. For two leaves take the finer one as A.
- *3.* The loop :36-39 collects the ancestors.
- *4.* U = 5·2^(13−Lmax). This is a double for every Lmax ≤ 1087. In a run that ends with PASS Lmax ≤ 62, since the place r = 2^Lmax of the outer sides must fit into a 64-bit whole number (`assembly/skeleton_data.py:41, 57`; a larger number stops NumPy with an error). ∎

**Used by.** `cells/skeleton.py:27`, the only place that makes the object; all users above read it. `unit` is read at `cells/skeleton_maps.py:103` and `count/conformity.py:56`. Tested again on the stored lists: `assembly/skeleton.py:149-175`.

**Open.** Nothing.

## `Quadtree.box` (lines 73-77)

Exact for H₀ = 40960 (*test `checks/side_conditions.py:672-674`*). It returns r₁, r₂, z₁, z₂ as doubles: whole multiples k·H₀/2^level with 0 ≤ k ≤ 2^level. Since 40960 = 5·2¹³, such a number is 5k·2^(13−level), and it is exact if level ≤ 50. No line tests the level against 50. *Instead a later test compares the results themselves: `assembly/index_checks.py:239-241` asks in fractions that the boxes of the data, which are equal to these by `cells/skeleton.py:29`, are the exact ones.* For another H₀ the quotient is still exact, and each product would be rounded once. **Used by.** `cells/skeleton.py:29`, an equality test against the data. **Open.** Nothing.

## `Quadtree.box_units` (lines 79-83)

Exact. The same box in units U, as whole numbers. **Used by.** Line 89; `cells/skeleton_maps.py:105`; `assembly/skeleton_data.py:109`; `count/conformity_gauge.py:156, 164, 225, 289, 350`; `count/conformity_maps.py:117`. **Open.** Nothing.

## `Quadtree.sides` (lines 85-102)

**Assumes.** The cell is a leaf of a mesh with the 2:1 rule. *Caller: see `Quadtree`.*

**Concludes.** Output: for each of the four letters L, R, B, T a list of side keys. It is the whole side, or its two halves in increasing order if the cell on the other side of this letter is divided and the letter is not in `single`. So with `single` empty:
- the pieces of a side fill it without overlap;
- **two leaves that share a piece of a side name it by the same key**;
- each key belongs to one leaf (on the boundary of the square) or to two.

For every choice of `single`, the two ends of each key are whole numbers with 0 ≤ lower end < upper end. *So the upper end is > 0. `IndexState.pairs` (`assembly/index_checks.md`) and the mirror sign in `assembly/final_map.py` tell a side from a corner in this way: a corner has the mark b = −1 there.*

A letter in `single` is not divided, whatever its neighbour. *Used at `cells/skeleton_maps.py:104`, for the sides whose finer neighbours do not resolve the mode (:209-210 there). Also at `cells/skeleton.py:82` and `assembly/skeleton_data.py:108`, for sides without active neighbours; with all cells active the first is not reached and the second hands over an empty list.*

**Computes.** Whole numbers. The halves are exact: a divided neighbour has level < Lmax, so the side is even.

**Why.** By the 2:1 rule the neighbour of the same level is a leaf, or divided once at this side, or part of a leaf that is one level coarser. In the first case both name the whole side. In the second the two small neighbours name their whole sides, which are the halves. The third is the second seen from the other cell. *The ends:* a leaf has 0 ≤ i, j < 2^level, so by `box_units` a side goes from k·w to (k+1)·w with k ≥ 0 and w = 2^(Lmax−level) ≥ 1. If it is halved, w is even, and the middle lies strictly between the ends. ∎

**Used by.** `cells/skeleton_maps.py:104`; `assembly/skeleton_data.py:108`; `cells/skeleton.py:82`; `cells/gauge.py:119, 128, 130`.

**Open.** Nothing.

## `SkeletonNumbering.side_ids` (lines 135-163)

What the slots mean stands on the page `cells/skeleton_maps.md`, under Notation. Here only their numbers are given.

**Assumes.** The key is a side key of this mesh; the option `z0_condition` is 0, 1 or 2. *Caller: `GaugedNumbering` (`cells/skeleton_maps.py:72-73, 83-84`) sets 1 for n = 0 and 0 for the other modes before each call. Option 2 is not chosen by any caller. The object made at `cells/skeleton.py:75` has the default, option 1, but only its `finer_neighbours` is used.* The degree q is a whole number. *Later test: `checks/side_conditions.py:458-464`.* The second argument (called j in the program) is the mode number n.

**Concludes.** Output: an array of whole numbers, one for each slot, 6q+5 for a vertical side, 6q+8 for a horizontal one. −1 means "no unknown". The others are new consecutive numbers, given to no other side, corner or mode. **A second call with the same key and mode returns the same array**, so two cells with a common side get the same unknowns. *(It is the same object; `GaugedNumbering` uses this to take out one more slot, only at the first call.)* The slots with −1 are:

| side | slots without unknown |
|---|---|
| vertical, r = 0 | all |
| n = 0, vertical | 0 |
| n = 0, horizontal | 2(q+2) |
| on z = 0, option 1 | q+2 to 3(q+2)+q |
| on z = 0, option 2 | 2(q+2) to 3(q+2)+2q+1 |
| on z = 0, option 0 | none |

For each unknown a mark is kept: 1 for slots from 5(q+1) (vertical) or 5q+8 (horizontal) on, the pressure slots; 0 for the others. These marks are the list `kind`, read at `assembly/skeleton_data.py:44`.

**Computes.** Counting.

**Why.** Read off from the lines. The counter only grows (:130).

**Used by.** `cells/skeleton_maps.py:75`, and through it `:126, 234`. The lists that come out are tested again: `assembly/skeleton.py:238-277`.

**Open.** Nothing.

## `SkeletonNumbering.vertex_ids` (lines 165-180)

Exact, with the same assumptions as `side_ids`. It gives four slots for a corner: three for the velocity, and slot 3 for the stream function ψ. Without unknown (−1) are: slot 3 if n ≠ 0; all slots if r = 0; on z = 0 the slots from c on, if the option c is 1 or 2, and none for option 0. The others get new numbers, all with the mark 0, also ψ; `assembly/skeleton_data.py:71` gives ψ its own mark 2. A second call returns the same array. **Used by.** `cells/skeleton_maps.py:86`, and through it `:114, 176-182, 234`. **Open.** Nothing.

## `SkeletonNumbering.finer_neighbours` (lines 182-198)

Exact. For each letter whose neighbour of the same level is divided it returns the two quarters of this neighbour that touch the cell, in increasing order of the coordinate along the side. By the 2:1 rule both are leaves. The order is that of the two halves in `Quadtree.sides`. The other letters are absent. *Assumes* that the cell is a leaf. **Used by.** `cells/skeleton.py:80, 88`; `cells/skeleton_maps.py:209`; `assembly/skeleton_data.py:106`. **Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `Quadtree.__init__` | 27-39 | part of `Quadtree` |
| `Quadtree._subdivide` | 41-48 | part of `Quadtree`: divides by the rule `refine` |
| `Quadtree._balance` | 50-71 | part of `Quadtree`: makes the 2:1 rule true |
| `SkeletonNumbering.__init__` | 115-126 | part: numbers of slots, empty tables |
| `SkeletonNumbering._allocate` | 128-133 | part: the next k numbers |
