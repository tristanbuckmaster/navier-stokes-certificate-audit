# count/conformity_maps.py

For each cell K and each angular mode n there is a real matrix T_{K,n}. It takes the unknowns on the sides and corners of the mesh to the boundary data of K. The file `cells/skeleton_maps.py` makes it.
This file tests these matrices, before unknowns are deleted. A matrix that only picks unknowns is tested completely. A matrix that combines the data of half sides is tested with one polynomial field.
The answers go to `count/conformity.py:73, 83`: a cell with a failed test stops the run at `count/conformity.py:165`. The matrices with deletions are compared with these in `count/conformity_gauge.py:330-342`.

## Notation (used by all sections)

- *Name of a datum:* (segment, slot) or (corner, slot). A segment is ("R", r, z₋, z₊) or ("Z", z, r₋, r₊), a corner is (r, z), all in whole multiples of the unit length. The slots are those of the page of `cells/skeleton_maps.py`: on an R-side 3(q+1) moments of velocity, 2(q+1) of derivatives, q of pressure; on a Z-side 3(q+2), 2(q+1) and q; at a corner v_r, v_θ, v_z, ψ.
- t = 0 for n = 0 and t = 1 for n ≠ 0. The matrices depend on n only through t and through the sides that are divided.
- *Rows* of T_{K,n}: the names on the sides r = r₀, r = r₁, z = z₀, z = z₁ of K, then the corners (r₀,z₀), (r₁,z₀), (r₀,z₁), (r₁,z₁). *Columns:* unknowns, each with a name and a mode.
- *Without balls* T is an array of numbers. *With balls* there is an array B with three layers h, l, ρ. An entry means the interval h + l ± ρ. This is a disc without a condition on l; "encloses" in the sense of `Audit/Common/Words.md` is not used here.

## `side_sizes` (lines 23-25)

The number of data on an R-side and on a Z-side: 6q+5 = 5(q+1)+q and 6q+8 = 3(q+2)+2(q+1)+q. No assumption except that q ≥ 0 is a whole number. *Callers:* `local_slots` (:31), which numbers the rows with it, and `count/conformity_gauge.py:149`. They use that these are the sizes in the mesh and in the cell. That is so: `SkeletonNumbering.side_ids` (`cells/mesh.py:135-163`, sizes at :119-120 there) and `skeleton_layout` (`cells/cell_geometry.py:129-140`) give the same two numbers.

## `unused` (lines 40-49)

True exactly for the data of K that the cell form does not read:
- all data on a segment with r = 0 and at a corner with r = 0;
- for n = 0 the lowest moment of the normal velocity on a side: slot 0 on an R-side, slot 2(q+2) on a Z-side;
- for n ≠ 0 the value ψ (slot 3 of a corner).

*Assumptions:* the name is a name as above, t is 0 or 1. *Caller: :71 and :90, with the names from `local_slots` and t from :122.* That these data are not read is not shown here. *It is conclusion 6 of section `CellGeometry._construct_theta` on the page of `cells/cell_geometry.py`: the columns of these data are 0 in the exact matrices, and for n = 0 the lowest normal moments are computed from ψ.* The list there is the same as this one, item by item. The callers use only this: a wrong row of T for such a datum does no harm, so it is not tested.

## `zero_on_plane` (lines 52-58)

It has a section because `selection_holds` accepts a zero row on its word. True exactly for n = 0 and
- on a Z-side with z = 0 the slots from q+2 to 3(q+2)+q: the moments of v_θ, of v_z and of the first derivative ∂_z v_r;
- at a corner with z = 0 the slots 1, 2, 3: v_θ, v_z, ψ.

*Why these data are 0:* the fields are symmetric under z → −z, with v_r even and v_θ, v_z odd in the part n = 0. So v_θ, v_z and ∂_z v_r vanish for z = 0. ψ is constant there, because ∂_rψ = r·v_z = 0, and ψ = 0 on the axis. *That the fields have this symmetry is a property of the problem, not of this function. The mesh drops the same data (page of `cells/mesh.py`, `SkeletonNumbering.side_ids` and `vertex_ids`; `cells/mesh.py:155-157, 175-176`), with the option for z = 0 equal to 1 for n = 0 (`cells/skeleton_maps.py:73, 84`).* *Assumptions:* as for `unused`. *Caller:* :71.

## `selection_holds` (lines 61-74)

**Assumes.**
- T is a matrix of doubles with at least one column. *Caller: :134 with a map without balls (`cells/skeleton_maps.py:152-164`). Without a column the search for the largest entry stops with an error.*
- `slots` are the names of the rows, `columns` the names of the columns. *Caller: :117 and :123.*
- T has one row for each name in `slots`. *Caller: page of `cells/skeleton_maps.py`, conclusion 2 of `GaugedNumbering._cell_map` (24q+42 rows; `local_slots` gives the same number and order).* The function does not test it: rows that are missing would not be noticed. More rows than names stop with an error.
- t belongs to the mode, q ≥ 0. *Caller: :122, :134.*

**Concludes.** One output, true or false. Nothing is changed. True means:
1. every entry of T is 0 or 1;
2. a row that is not 0 has exactly one 1, and it stands in a column with the same name as the row;
3. a row that is 0 belongs to a datum that is `unused` or `zero_on_plane`.

So T·x has in each row the unknown with the name of this row, or a 0 that is allowed. "Not a number" and infinity give false: such a row counts as not 0, and its sum is not 1.

**Computes.** The column of the largest entry of each row, its name, and the sum of the row; then the set of all values. The values are doubles and only compared. The sum matters only if all entries are 0 or 1, and then it is exact.

**Why.** If the last test gives that all entries are 0 or 1, a sum equal to 1 means one entry 1, and the largest entry is this one. ∎

**Used by.** `check_cells`, :134.

**Open.** Nothing.

## `ball_map_holds` (lines 77-102)

One part of this function is exact, the other is evidence from one field. So it is written like a contract.

**Assumes.**
- B is an array of doubles with three layers and T one matrix, of the same size. `slots`, `columns`, t, q as in `selection_holds`. *Caller: :137, with the maps of `cells/skeleton_maps.py:152-164`.*
- `fields.data` gives Arb balls that contain the boundary data of one fixed field for each name, for t = 0 and for t = 1. *Caller: `count/conformity.py:59` makes the object `TraceFields` (`count/conformity_fields.py:42-97`). The fields are polynomials with rational coefficients, fixed by the start 5 of the random numbers. The integrals are exact fractions; only then they are made balls and multiplied by the ball of a root. Proof: page of `count/conformity_fields.py`, section `TraceFields.data`, conclusions 1 to 4.* For t = 0 the field comes from a polynomial ψ that is odd in z, so it satisfies the rules for z = 0 and the relation between ψ and the lowest normal moments. For t = 1 all components are independent polynomials.
- Every Arb ball contains the exact result. *Specification: `Audit/Common/Assumptions.md`, section 5.* The precision is 400 bits (:115); it only decides how small the radii are.

**Concludes.** Outputs: (true or false, a number w). Nothing is changed except the store of `TraceFields`. True means:
1. *Exact.* T is the layer h. Each h and l is 0 or has 2⁻⁴⁰⁰ ≤ |·| < 2⁶⁰. Each ρ satisfies |ρ| < 2⁶⁰, and ρ ≤ 10⁻³¹⁹ or ρ ≥ 2⁻⁴⁰⁰. All entries are finite. ("Not a number" makes each of these comparisons false.)
2. *Evidence.* For each row that is not `unused`: let y be the datum of the fixed field for this row and x_a its data for the columns. Then the ball Σ_a (h_a + l_a ± ρ_a)·x_a − y contains 0.

**What 2 does not give.** It does not show that the row is right. Smallest example: the right row is (1, 0), the field has the data (1, 1), the wrong row (2, −1) with ρ = 0 passes. Also a row with a large ρ passes; ρ is limited only by 2⁶⁰. **No function may name this test as supplier for the coefficients.** None does: the relation is on the page of `cells/skeleton_maps.py`, section `GaugedNumbering._cell_map`, and it rests on an exact computation.

A negative ρ would pass test 1. It does not occur, since `cells/skeleton_maps.py:161` adds a positive number to the double of an upper bound.

w is the largest quotient (radius of the difference)/(Σ_a |h_a|·|x_a|), rounded. It is only recorded (`count/conformity.py:78`), and nothing is tested with it.

**Computes.** The comparisons of 1 on whole arrays, exact on doubles. For 2 the sum over the columns in which one of the three layers is not 0, in Arb balls from the exact values of the doubles.

**Why.** 1: comparisons with doubles are exact, and the maximum of an array with "not a number" is "not a number". 2: the definition. ∎

**Used by.** `check_cells`, :137. The finiteness in 1 is used in section `_trace_maps` on the page of `count/conformity_gauge.py`.

**Open.** Nothing.

## `check_cells` (lines 105-141)

**Assumes.**
- `cells` is a list of active cells. For each cell K there are the lists of maps for n = 0, …, J_K and the lists of numbers of the unknowns for −J_K ≤ n ≤ J_K. *Caller: `count/conformity.py:40` with the numbering **without** deletions (`count/conformity.py:54, 61`); the lists come from `skeleton_maps`. The pieces of 16 cells cover all active cells (`count/conformity.py:57, 60`).*
- Each number has one name and one mode. *Caller: `count/conformity.py:141-145`. A number without a name stops with an error.*
- The maps are not changed during the call, so that two maps at the same address are the same map. *Caller: the numbering keeps them; nothing in this file writes to them.*

**Concludes.** Four outputs: the number of different maps without and with balls, the largest w, and the list `failed`. Nothing is changed. If `failed` is empty, then for each cell K of the list and 0 ≤ n ≤ J_K:
1. all unknowns of K for the mode n have the mode n, and the list for −n has the same names in the same order with the mode −n;
2. a map without balls satisfies the conclusions of `selection_holds`;
3. a map with balls satisfies the conclusions of `ball_map_holds`.

*How this is used.* `count/conformity.py:83` demands an empty list, for each block that is tested. If a process ends without a result, `count/conformity.py:70` stops the stage. The numbers in the summary are only recorded.

*What is not covered:* the maps with deletions. For n ≥ 0 they are compared with these ones by `DELETIONS_ONLY` (page of `count/conformity_gauge.py`, section `_trace_maps`).

**Computes.** Only lists and comparisons. A map is tested once for each cell and each combination (t, names of the columns, map); equal combinations have equal answers, because `selection_holds` and `ball_map_holds` depend on nothing else for a fixed cell.

**Why.** A failure of 1 adds an entry for (K, n), a failure of 2 or 3 adds one for the first n with this map. ∎

**Used by.** `_test_chunk`, `count/conformity.py:40`.

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `local_slots` | 28-37 | part of `check_cells` | the list of the 24q+42 names of the rows of a cell, in the order of the notation |
