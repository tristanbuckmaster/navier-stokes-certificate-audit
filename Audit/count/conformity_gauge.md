# count/conformity_gauge.py

The unknowns on the boundaries of the cells are moments of velocity, gradient and pressure on sides, and values at corners. For the angular mode n = 0 some of them are superfluous: the cell forms do not change if a certain pressure vector is added, or a constant to the stream function ψ. So the program removes ("deletes") a few pressure moments and, if needed, a few values of ψ, before it counts negative directions.
This file tests for one block, with exact fractions, that this removal loses nothing. The result goes to `count/conformity.py:72-84`, which demands that all seven tests are true.
The only rounded numbers here are the entries of the maps T (section `_trace_maps`).

## Notation (used by all sections)

- *Active cell.* K = [a, b] × [z₀, z₁] in (r, z), in whole multiples of a unit length U. The cells are squares. A cell is active if the block is resolved on it.
- *Sides.* L: r = a. R: r = b. B: z = z₀. T: z = z₁. A *segment* is a whole side of a cell or one half of it. Its name is (kind, coordinate, start, end).
- *Pressure moments* for n = 0, degrees 0 ≤ l < q. On L, R: ∫ p·P_l dz. On B, T: ∫ r·p·P_l dr. P_l is the Legendre polynomial of degree l moved to the segment. The stored unknown is this number times a positive factor (section `_trace_maps`).
- *Nodes and classes.* A node is (K, left) or (K, right). There is no node (K, left) if a = 0. Classes of nodes come from the rules (J1)-(J3) in section `check_gauge`.
- F_l(e) = ∫₀^e r·P_l(r) dr, with P_l the polynomial of [a, b], continued to all r.
- *Kernel vector* κ_K(s, t) of a cell, for numbers s (left) and t (right): on L the moments (s(z₁−z₀), 0, …, 0), on R the moments (t(z₁−z₀), 0, …, 0), on B and on T the moments π_l = t·F_l(b) − s·F_l(a). If a = 0, there is no left node; then s = 0 is taken (F_l(a) = 0, so s has no effect on B and T).
- *Halves.* e_h[l][k], h = 0, 1: the coefficients in P_l = Σ_{k≤l} e_h[l][k]·P_k^h, where P_k^h belongs to the lower (h = 0) or upper (h = 1) half. So a moment on a side is Σ_h Σ_k e_h[l][k]·(moment k on the half h).
- *full* and *reduced*: the numbering of the unknowns without and with deletions. T_{K,n} is the matrix that takes the unknowns of the block to the boundary data of K in mode n.

**What the kernel vectors are for.** Let u = (u_r, u_z) be polynomials with ∂_r(r·u_r) + r·∂_z u_z = 0 and degree < q of u_z in r on the z-sides. Then the boundary term of the pressure, taken with the moments κ_K(s, t), is 0. This is mathematics, valid for all q and all cells. The test fields of the program are of this kind (page of `cells/cell_geometry.py`, sections `CellGeometry._tests` and `CellGeometry._own_rows`). So adding κ_K(s, t) does not change the exact form of the cell. This file tests only its part on the z-sides (section `kernel_identity`).

## `legendre` (lines 41-43)

The Legendre polynomial of degree l, moved from [−1, 1] to [a, b], as a polynomial with rational coefficients: P_l((2X−a−b)/(b−a)). No rounding. *Assumptions:* l ≥ 0 and a < b are whole numbers. *Caller:* :49 and :89 with the ends of a cell (`Audit/cells/mesh.md`, `Quadtree.box_units`: whole numbers; the width is a power of 2, at least 1), :60 with (0, 2), :63 with (h, h+1). For a = b the division stops with an error. FLINT's polynomials with rational coefficients are exact (*specification: `Audit/Common/Assumptions.md`, section 8, N6*). The callers use only that it is this polynomial.

## `pi_on_z_side` (lines 74-77)

The moments of the kernel vector on a z-side [a, b] for the end values s, t: the list π_l = t·F_l(b) − s·F_l(a), 0 ≤ l < q, as exact fractions. The numbers F_l(a), F_l(b) come from `radial_moments` (46-52), which integrates X·P_l exactly and keeps the result under the name (a, b, q). *Assumptions:* 0 ≤ a < b whole numbers, q ≥ 1, s and t whole numbers. *Callers:* :85 with (s, t) = (1, 0), (0, 1); :228 with the values of the two node classes, or 0 where there is no node. The callers use this formula, and that it is linear in (s, t).

## `kernel_identity` (lines 80-93)

**Assumes.**
- `ranges` is a list of pairs of whole numbers a < b. *Caller: the only call, :155-156, takes the pairs (a, b) of all active cells.*
- q ≥ 1. *Caller: the q of the numbering.*
- Fractions and polynomials of FLINT are exact. *Specification: `Audit/Common/Assumptions.md`, section 8, N6.*

**Concludes.** One output, true or false; only the store of `radial_moments` is filled. True means: for each pair (a, b), all numbers s, t and each polynomial u(r) = Σ_{l<q} u_l·P_l(r),

Σ_l u_l·π_l = t·∫₀^b r·u dr − s·∫₀^a r·u dr, with π from `pi_on_z_side`.

An empty list gives true. This does not occur, see section `check_gauge`.

**Computes.** For (s, t) = (1, 0), (0, 1) and u = r^j, 0 ≤ j < q: the coefficients c_l = (2l+1)/(b−a)·∫_a^b r^j·P_l dr, then whether t·b^(j+2) − s·a^(j+2) − (j+2)·Σ_l c_l·π_l is exactly 0.

**Why.** The powers r^j, j < q, span the polynomials of degree < q, and both sides are linear in u and in (s, t). The identity holds in fact for all a < b and q ≥ 1: r^j = Σ_{l<q} c_l·P_l as polynomials; multiply by r and integrate from 0 to a and to b. So the test cannot fail if FLINT is right, and nothing needs it.

**Used by.** `check_gauge`, :155.

**Open.** Nothing.

## `check_gauge` (lines 145-309)

This is the only function that says why a deleted unknown may be set to 0. So it is written as a contract, although it is exact.

**Assumes.**
- The two numberings are *full* and *reduced* for the same cells and the same block. Each gives for an active cell and a mode the list of its unknowns, the map T, and for each unknown its name (segment or corner, place, mode). *Caller: the only call, `count/conformity.py:72`, with the results of `numbering_of` (`count/conformity.py:137-147`) for "without" and "with" deletions. A number that is no unknown has no name; then the look-up stops with an error.*
- `active` is the list of all cells on which the block is resolved, and it is not empty. *Caller: `count/conformity.py:57`. For an empty list the maximum at `count/conformity.py:78` stops with an error, so no result is recorded.*
- The box of a cell is a square with whole numbers 0 ≤ a < b, 0 ≤ z₀ < z₁. *Caller: `cells/mesh.py:79-83`; `Audit/cells/mesh.md`, `Quadtree.box_units`.*
- For n = 0 the segments that a cell sees on a side are the whole side, or its two halves; on r = 0 none. *Caller: `Quadtree.sides` (`cells/mesh.py:85-102`; its contract is on `Audit/cells/mesh.md`) makes the segments, and `cells/skeleton_maps.py:104, 119-144` makes a column for each pressure moment on them. Without deletions these moments are unknowns on each segment that does not lie on r = 0 (`cells/mesh.py:145-163`).* The tests :174-179 are weaker: they give that every segment lies on one side of the cell and that there are one or two on a side. They do not compare lengths.
- The first pressure moment has the place 5q+5 on an r-segment and 5q+8 on a z-segment, and there are q of them. *Caller: the same layout in `cells/mesh.py:135-163`; `Audit/cells/mesh.md`, `SkeletonNumbering.side_ids`: 6q+5 and 6q+8 slots, the pressure from 5q+5 and 5q+8 on.* q ≥ 1.
- 2⁶¹−1 is a prime number. *Known theorem (1883).* FLINT computes the rank modulo a prime below 2⁶⁴ exactly. *Specification: `Audit/Common/Assumptions.md`, section 8, N6.*
- What section `_trace_maps` assumes.

**Concludes.** Outputs: a dictionary `tests` with seven truth values, and four counts. The stores of `radial_moments` and `half_coefficients` are filled. Nothing else is changed.

Let all seven values be true. *This is demanded at `count/conformity.py:83, 165`, for all blocks tested at `count/conformity.py:176`, and for the whole run at `final.py:155-162`; see `check_level` and `merge` on the page `count/conformity.md`.* Then:
1. *Sides* (:174-179, :191, :245, :247; a failure stops the call). A segment that is a whole side is one of at most two active cells. If a side is seen as two halves, at least one half is a whole side of an active cell. A half that is no whole side is seen by one cell only.
2. *`KERNEL`.* The conclusion of `kernel_identity` for each active cell.
3. *Kernel vectors fit together.* For each choice p of one number per class there is one vector g(p), a number for each pressure moment on each segment of the active cells. For each active cell K, with s, t the numbers of its two nodes, g(p) gives κ_K(s, t): directly on a whole side, by the half formula on a side of two halves. g(p) is linear in p with rational coefficients. The test `ONE_VECTOR` finds this for one p, with whole numbers from 1 to 2⁶⁰ (fixed start 11 of the random numbers). For all p it follows from 1 and the rules (J1)-(J3), see Why.
4. *`NOTHING_ADDED` and the kinds.* The reduced numbering has no new unknowns with n = 0. The deleted ones are pressure moments on whole sides of active cells, or values of ψ, and nothing else.
5. *`ONTO`.* For arbitrary numbers x_d, one for each deleted pressure moment d, there is a p with g(p)_d = x_d for all d. If all x_d are real, p can be real.
6. *`PSI_ALONE`.* Join all points of one active cell at which ψ is used (corners and middle points of divided sides). Each connected set contains at most one point with a deleted ψ. A set with a deleted ψ has no point with r = 0 or z = 0.
7. *`KERNEL_MAPS`, `DELETIONS_ONLY`.* As in section `_trace_maps`.

**What follows for the run.** Let x be any vector of unknowns of the full numbering. Then there is x' with x' = 0 on all deleted unknowns, equal to x in all data except pressure moments with n = 0 and ψ. The exact forms of the active cells have the same values for x' and x. Besides 1-6 this uses two facts that this file does not show:
- the exact map T_{K,0} acts on pressure moments by the half formula, and ψ enters T_{K,0} and the cell forms only through differences inside one cell. *Page of `cells/skeleton_maps.py`: the relation in section `GaugedNumbering._cell_map` with the half formula of `_half_side_table`, and section `GaugedNumbering._flux` for ψ. For the cell forms: conclusion 6 of `CellGeometry._construct_theta` on the page of `cells/cell_geometry.py`;*
- κ_K(s, t) is in the kernel of the exact cell form, see "What the kernel vectors are for".

**For which blocks.** The function is called for block 0 and for each block at which the set of active cells becomes smaller (`count/conformity.py:31-34, 150-154`). The leaves take their numbering from the same function with the same default "with deletions" (`cells/block_leaves.py:548`, `cells/block_zero.py:261`, `count/assembly.py:133`). The deletions depend on the block only through the set of active cells (`Audit/cells/skeleton.md`, `block_numbering`, conclusion 2). In a run that passes, all cells have the same last block (`checks/clauses.py:806-808`), so only block 0 is tested.

*Counts.* `psi` is the number of deleted values of ψ among the unknowns of the active cells. It is read at `checks/clauses.py:828-833`, which demands 0. So in a run that passes no ψ is deleted, and 6 is empty. `classes`, `deleted`, `solved_halves` are only recorded.

*Branches.* If a deleted unknown is of a wrong kind, `ONTO` is false. If nothing is deleted, `ONTO` is true, and rightly so. If a denominator is divisible by 2⁶¹−1, the inverse at :282 does not exist and Python stops with an error.

**Computes.** Whole numbers and fractions only.
- The classes: (J1) a whole r-side of two cells joins the two nodes at it. (J2) A whole z-side of two cells joins left with left and right with right. (J3) A side of K with two halves, both whole sides of cells K₁ (lower or left) and K₂: an r-side joins the three nodes at it; a z-side joins (K, left) with (K₁, left), (K₁, right) with (K₂, left), (K, right) with (K₂, right). A node that does not exist is left out; this is only (K, left) with a = 0.
- g(p) on whole sides from `pi_local` (223-228). On a half h that only K sees: for l = 0, 1, …, q−1 the equation κ_l − Σ_k e_{1−h}[l][k]·g_k^{1−h} = Σ_{k≤l} e_h[l][k]·g_k^h is solved for g_l^h. Then all equations for halves are compared exactly.
- The matrix P with a row for each deleted pressure moment d and a column for each class c. The entry is g(p)_d for p = 1 on c and 0 on the other classes. Its rank modulo 2⁶¹−1 must be the number of rows.
- Names of columns are compared as sets. The points of ψ are joined for each cell.

**Why.** For 3: joined nodes have equal numbers, so two cells give the same vector on a common whole side. On a z-side with halves [a, m], [m, b] and numbers p₁, p₂, p₃ the half formula gives (p₂F_l(m) − p₁F_l(a)) + (p₃F_l(b) − p₂F_l(m)) = κ_l, since P_l = Σ_k e_h[l][k]P_k^h holds for all r. On an r-side the pressure is constant, and the sum is p·∫P_l dz. A free half is a triangular system with diagonal e_h[l][l] = 2^(−l). For 5: a minor of P that is not 0 modulo a prime is not 0. For x': take p with P·p = −x on the deleted moments and x' = x + g(p); then subtract the deleted value of ψ on its connected set. ∎

An error in this function ends the test stage, and no summary is stored (`count/conformity.py:161-165`).

**Used by.** `check_level`, `count/conformity.py:72`.

**Open.** Nothing.

## `_trace_maps` (lines 312-371)

A part of `check_gauge`. It has its own section because it reads the stored maps and gives two of the seven answers, one exact and one that is only evidence.

**Assumes.**
- The two numberings, `active`, the list `columns` of names (segment or corner, place) of the unknowns with n = 0, the set `deleted` and the vector g(p) for one p. *Caller: `check_gauge`, :301-303, the only call.*
- A map is given as an array of 0 and 1 (then l = 0 and ρ = 0), or as three arrays of doubles h, l, ρ. *Caller: `cells/skeleton_maps.py:152-164`.*
- All h, l, ρ of the full numbering are finite. *Test: `selection_holds` (`count/conformity_maps.py:74`) and `ball_map_holds` (`count/conformity_maps.py:82-85`) for the same maps; `count/conformity.py:83` demands their success together with this one.* The page of `cells/skeleton_maps.py` concludes it as well. Without it a ball with "not a number" would pass (b) below, because Arb counts such a ball as containing 0.
- Arb encloses. The precision is 300 bits. *Specification: `Audit/Common/Assumptions.md`, section 5; caller :300.* Nothing is assumed about the width of the balls.
- U > 0 is the unit length. *Caller: `count/conformity.py:56`, the exact value of a double.*

**Concludes.** Outputs: two truth values, `KERNEL_MAPS` and `DELETIONS_ONLY`. Nothing is changed.

`DELETIONS_ONLY` is true exactly if for each active cell K:
- for 1 ≤ n ≤ J_K: the unknowns of full and reduced have the same names in the same order, and h, l, ρ of the two maps T_{K,n} are equal;
- for n = 0: the columns of the reduced map are those of the full map whose names are not deleted, with equal h, l, ρ. Here a name is segment or corner and place. That the unknowns of the reduced list have the mode 0 is not compared (:266 and :337 drop the mode). *It is conclusions 1 and 3 of section `skeleton_maps` on the page of `cells/skeleton_maps.py`.*

So a leaf made with the reduced map is the leaf made with the full map and the deleted unknowns set to 0. This is exact. **For n < 0 nothing is compared.** There the names are those of −n in the same order, and the map is the same. *Page of `cells/skeleton_maps.py`, section `skeleton_maps`, conclusion 3.* So the statement holds for n < 0 too, but not by this test.

`KERNEL_MAPS` true implies for each active cell K:
- (a) *exact:* a row of T_{K,0} for a pressure moment has h = l = ρ = 0 in every column that is no pressure moment, and every other row has h = l = ρ = 0 in the pressure columns;
- (b) *evidence:* for the one vector g(p), each pressure row of the ball matrix T_{K,0} times g(p), minus κ_K, gives a ball that contains 0;
- (c) *evidence, only if ψ is deleted in the connected set of K:* with ψ = 1 everywhere the row sums contain 1 for ψ at the four corners and 0 for the other rows, and the high words for the corners add up to exactly 1. The four rows for the lowest normal moments of the velocity are excused. The cell form computes these moments from ψ and does not read the rows (`cells/cell_geometry.py:381-394`).

**(b) and (c) do not show that T maps every g(p) to κ_K.** They test one vector, and "contains 0" is only necessary. Example: right row (1, 0), wrong row (2, −1), vector (1, 1). Both give 1. The exact statement is the relation on the page of `cells/skeleton_maps.py`, section `GaugedNumbering._cell_map`. No line of the program uses more than the truth value. (c) does not run in a run that passes, because `checks/clauses.py:828-833` demands that no ψ is deleted.

**Computes.** The stored unknown for a moment v of degree l on a segment of s units is v·U·√((2l+1)/(sU)) on an r-segment and v·U²·√((2l+1)/(sU)) on a z-segment, as an Arb ball. A row times a vector is the sum of ((h + l) + [−ρ, ρ])·x_j over the columns with an entry that is not (0, 0, 0). The comparisons for `DELETIONS_ONLY` and (a) are comparisons of doubles; "not a number" makes them fail.

**Why.** `DELETIONS_ONLY` for n = 0: the numbers of columns agree, and each column that is kept is looked up by its name. A missing name stops the program. The names in one map are different: the numbers of its columns are different (page of `cells/skeleton_maps.py`, conclusion 1 of `GaugedNumbering._cell_map`), and each name has one number (`count/conformity.py:141-145`). ∎

**Used by.** `check_gauge`, :301.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `radial_moments` | 46-52 | part of `pi_on_z_side` | F_l(a) and F_l(b) for l < q, exact, kept for each (a, b, q) |
| `half_coefficients` | 55-67 | part of `check_gauge` | e_h[l][k] = (2k+1)·∫ P_l·P_k^h over the half h of [0, 2], exact; 0 for k > l |
| `is_side` | 70-71 | glue | a name with four entries is a segment, one with two is a corner |
| `Forest.__init__` | 99-100 | part of `check_gauge` | empty partition |
| `Forest.add` | 102-104 | part of `check_gauge` | adds an element as a set of its own |
| `Forest.__contains__` | 106-107 | part of `check_gauge` | is the element known |
| `Forest.__iter__` | 109-110 | part of `check_gauge` | runs over all elements |
| `Forest.root` | 112-117 | part of `check_gauge` | the representative of the set of an element; it shortens the paths and changes no set |
| `Forest.join` | 119-121 | part of `check_gauge` | unites two sets; does nothing if one element is unknown |
| `as_ball` | 124-128 | glue | a map of 0 and 1 as (h, 0, 0) |
| `ball_row` | 131-138 | part of `_trace_maps` | row of a ball matrix times a vector, in Arb |
| `mode_map` | 141-142 | glue | the map of a cell and a mode n ≥ 0 as (h, l, ρ) |
| `check_gauge.first_pressure` | 151-152 | part of `check_gauge` | the place of the first pressure moment, 5q+5 or 5q+8 |
| `check_gauge.value` | 220-221 | part of `check_gauge` | the number of the class of a node, 0 if there is no node |
| `check_gauge.pi_local` | 223-228 | part of `check_gauge` | κ_K on one side |
| `_trace_maps.normalised` | 317-320 | part of `_trace_maps` | the factor between a moment and the stored unknown |
