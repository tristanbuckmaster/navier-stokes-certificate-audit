# cells/skeleton_maps.py

The mesh divides the square 0 ≤ r, z ≤ H₀ into square cells. For each mode number j the *skeleton data* are numbers that belong to the sides and corners of the mesh, not to one cell.
Each cell needs its own list y of boundary data. This file numbers the skeleton data and makes for every cell a real matrix T with y = T·x, where x are the skeleton data.
If a side has the same length for both neighbours, T only picks entries. If the neighbours are finer, the data of the whole side are combined from the data of its two halves, with coefficients from integrals of Legendre polynomials.
The only caller is `cells/skeleton.py:175`. The matrices are used at `cells/block_leaves.py:252-254, 404-431` and `cells/block_zero.py:386-420`.

## Notation (used by all sections)

- **Keys.** All coordinates are integers in the unit δ = H₀/2^Lmax. ("R", r, z₋, z₊) is a side at constant r, ("Z", z, r₋, r₊) a side at constant z, (r, z) a corner. The cover of the square by the cells, the 2:1 rule, and that two cells name a common side by the same key stand on `Audit/cells/mesh.md` (δ is called U there). That page also has the table of the slots without unknown. The *meaning* of the slots stands here.
- **Moments.** On a side of length λ the moment k of a function f is ∫ f·p_k along the side, without the weight r. Here p_k = √((2k+1)/λ)·P_k in the scaled variable from −1 to 1, and P_k is the Legendre polynomial.
- **Data of a side for the mode j.** On an R-side: moments 0…q of the three velocity components, moments 0…q of two derivatives, moments 0…q−1 of the pressure; together 6q+5. On a Z-side: moments 0…q+1 of the velocity, then the same as before; together 6q+8. The place in this list is called the *slot*.
- **Data of a corner:** the three velocity components and ψ (slot 3). ψ is used for j = 0 only. It is the stream function of the mean flow: ∂_zψ = −r·v_r, ∂_rψ = r·v_z.
- **Flux moment:** the lowest moment of the normal velocity: slot 0 (v_r) on an R-side, slot 2(q+2) (v_z) on a Z-side.
- A datum has a number ≥ 0, or it is marked −1. **The mark −1** means one of these: it is 0 (axis; symmetry on z = 0 for j = 0; a removed pressure moment; a fixed ψ), it is given by ψ (the flux moment for j = 0), or it does not exist (ψ for j ≠ 0).
- An Arb *ball* is a midpoint with a radius. *Specification: Arb encloses all results.* The precision of 256 bits (`:18`) only decides how small the radii are.

## `_half_side_table` (lines 27-50)

It computes the numbers C_h[l][k] for one half h of a side (h = 0 the lower, h = 1 the upper) and 0 ≤ l, k ≤ n:

C_h[l][k] = √((2l+1)(2k+1)/2) · ∫ P_l(x)·P_k(2x ± 1) dx, over [−1,0] with "+" for h = 0, over [0,1] with "−" for h = 1.

The integral is computed exactly, with polynomials that have rational coefficients. There is no quadrature formula. The entry is `None` exactly if the integral is 0. Otherwise it is an Arb ball that contains C_h[l][k]; the fraction as a binary number, the root and the product are not exact, and their errors are in the radius. For k > l the entry is always `None`, because P_k is orthogonal to all polynomials of lower degree.
*Meaning, used by the caller:* for every function f on a whole side, (moment l of f) = Σ_h Σ_(k≤l) C_h[l][k]·(moment k of f on the half h). *Check by hand:* l = 1, k = 0, h = 0 gives −√6/4.
*Assumptions:* h is 0 or 1, n ≥ 0 is an integer; *caller* `half_side_moments` (:56), called at :135 with the index of the half and n = q+1. The working precision is set by the caller (:55). The table is kept for each (h,n) and is only read.

## `GaugedNumbering.side_ids` (lines 72-81)

It returns the list of numbers (or −1) for the slots of one side and one mode j. A second call with the same side and the same j returns the same list. At the first call new numbers are given, one after the other, so different triples (side, j, slot) never share a number, also not with corners (`cells/mesh.py:128-163`).
Marked −1 are (1 to 3: `SkeletonNumbering.side_ids` on `Audit/cells/mesh.md`, with option 1 for j = 0 and option 0 for j ≠ 0; 4 is added here):
1. all slots of a side on the axis r = 0;
2. for j = 0: the flux moment;
3. for j = 0 on the plane z = 0: v_φ, v_z and the first derivative, all moments;
4. for j = 0: the slot that the table `gauge` names for this side. Its number is first given and then kept in `removed`. So the total count contains it, and no list does.

For j ≠ 0 nothing is dropped on z = 0; those relations are treated elsewhere (`cells/skeleton.py:149-157`).
*Assumptions.* The slot in `gauge` belongs to an unknown: *test* line 78 (a slot that is already −1 stops the run). That it is a pressure moment, and that one may set it to 0: *caller* `cells/skeleton.py:119, 128, 170-172` and `cells/gauge.py`; it belongs to their pages. The key is a side of the mesh in units δ: *caller* lines 126 and 234.
*What the callers use:* the numbers, the mark −1, and the order of the slots. The list is changed at line 80 in the stored table itself, so later calls see the mark. The call also sets the switch for z = 0 (`z0_condition`) of the object; each call sets it anew before it is read.
*Callers:* line 126 (`GaugedNumbering._cell_map`), line 234 (`skeleton_maps`).

## `GaugedNumbering.vertex_ids` (lines 83-89)

The same for the four data of a corner: v_r, v_φ, v_z, ψ. Marked −1 are: all four on the axis; ψ for j ≠ 0; for j = 0 on z = 0 all but v_r; for j = 0 the ψ of the corners in `psi_fixed`. All but the last come from `SkeletonNumbering.vertex_ids` (`Audit/cells/mesh.md`). A corner in the middle of a side of a larger cell is a corner like any other; this function does not express it by its neighbours.
*Assumptions.* The key is a corner in units δ: *caller* lines 114, 176-177, 181-182, 234. That ψ may be set to 0 at the corners of `psi_fixed`: *caller* `cells/skeleton.py:132-146`. In a passing run this set is empty: *data check* `checks/clauses.py:828-833`.
*What the callers use:* as for sides. The mark for a corner in `psi_fixed` is set after the number was given (line 86, then 88). So this number is counted and stands in no list; it is the number of v_z at that corner plus 1. `assembly/skeleton_data.py:76-80` relies on this, and `cells/skeleton.py:193` tests the count.

## `GaugedNumbering._cell_map` (lines 95-164)

**Assumes.**
- `cell` is a leaf of the mesh, and neighbours differ by at most one level. *Caller: line 210 runs over the leaves; the 2:1 rule is conclusion 2 of `Quadtree` on `Audit/cells/mesh.md`.*
- j is 0 or 1. The value 1 stands for all j ≠ 0. *Caller: line 215.*
- `whole` names the sides whose finer neighbours have no unknowns for this mode. These sides are not divided. *Caller: lines 209-210.*
- δ > 0 is exact. *Contract of `Quadtree` (`Audit/cells/mesh.md`), conclusion 4; it uses H₀ = 40960, later test `checks/side_conditions.py:672-674`. Then an exact conversion (:21-24).*
- `_half_side_table`, `_flux`, `side_ids`, `vertex_ids` as in their sections.
- A double made from an Arb midpoint is the nearest one, `mid` is exact, and `upper` gives a number U ≥ the exact bound. *Specification: `Audit/Common/Assumptions.md`, section 8, L3; for "nearest" source of python-flint 0.9.0.* The bound with ρ needs much less: h and l may be any finite doubles, because ρ is made from the h and l that are stored; only the double of U must be ≥ (1−4u)U or ≥ U − 2⁻¹⁰⁷⁴. "Nearest" is used for |l| ≤ 2u|h| alone, and this is tested again before each use (`arith/balls.py:1010-1020`).

**Concludes.** Outputs: a list of numbers g₁, g₂, …; a real matrix T; and either `None` or a real ball matrix B. New numbers may be entered in the tables of the object.
1. *Columns.* Column a belongs to the datum with number g_a. The numbers are ≥ 0 and different.
2. *Rows.* There are 24q+42 rows in this order: the sides L (r = r₀), R (r = r₁), B (z = z₀), T (z = z₁); on each side the slots as in the notation; then the corners (r₀,z₀), (r₁,z₀), (r₀,z₁), (r₁,z₁), each with v_r, v_φ, v_z, ψ. This is the order of `skeleton_layout` (`cells/cell_geometry.py:129-140`).
3. *Relation.* There is an exact real matrix T° with y = T°x. Here x are the skeleton data with the numbers g_a, and y the data of the cell on its four whole sides and corners. This holds for every field for which the data marked −1 have the meaning of the notation. **One exception:** for j = 0 the row of the flux moment of an undivided side is 0, although the flux need not be 0. The cell does not read this row; for k = 0 it forms the flux from ψ (`cells/cell_geometry.py:381-394`).
4. *Without balls* (`None`): T = T°. All entries are 0 or 1, each column has one 1, each row at most one. *Test: line 163.*
5. *With balls:* B has three layers h, l, ρ. They are finite, ρ ≥ 0, |l| ≤ 2u|h| and |T° − (h+l)| ≤ ρ in every entry. T is the layer h alone (the same memory). So T alone is **not** exact; a reader must take B. The page claims |l| ≤ 2u|h| and not "encloses" (`Audit/Common/Words.md`, section 2). This is enough, since all products with B are two-pass products (`cells/block_leaves.py:431`, `cells/block_zero.py:228, 238`). `short_product` leaves this way only above 2,000,000 columns (`arith/balls.py:1082-1084`); in `cells/block_zero.py` the right factor is a part of a dense square matrix, and one with 2,000,000 columns would need more than 3·10¹³ bytes.

Options: `whole` is covered by the relation in 3. If a side is not divided although the neighbours are finer, its own data are used as unknowns, and nobody else uses them.

**Computes.** The exact object is T°. For each corner and each undivided side: entry 1 at (row of the datum, its number). For a divided side with halves h = 0, 1, for each kind of data and k ≤ l: entry C_h[l][k] at (row l, number of moment k on the half h). If this moment is marked −1, there is no entry. If it is the flux moment (j = 0, k = 0), the entries of `GaugedNumbering._flux` are taken, multiplied by C_h[l][0]. Entries at the same place are added in Arb.
If no ball occurs at all, T is this matrix of whole numbers and B is `None`. Otherwise a whole number m gives (h, l, ρ) = (m, 0, 0), and for each place with a ball v: h = double of mid(v), l = double of mid(v−h), ρ = RN(RN(e·(1+2⁻⁵⁰)) + 10⁻³²⁰), where e is the double of an upper bound of |v−h−l|.

**Why.** *Relation.* The formula of `_half_side_table` for each kind of data; the term k = 0 of the normal velocity is replaced by `_flux`. Entries k > l are 0. *Radius.* The factor 1+8u covers the losses of e and of two roundings, and 10⁻³²⁰ (about 2024·2⁻¹⁰⁷⁴) covers underflow. *Finite.* All lengths and the factors 1/r are finite, since r > 0 is tested at line 172. ∎

**In Lean.** `GaugedNumbering._cell_map.contract` (`cells/skeleton_maps.lean`). It covers one step, lines 135-163: the entries of a row for one half of a divided side are the stated map of the data (135-144); summing the entries of a column keeps the value; the three layers of one place are finite, ρ ≥ 0, |l| ≤ 2u|h| and the exact sum lies within ρ (146-161); a whole number m gives (m, 0, 0); and a matrix that passes the test of line 163 is a selection. Not in Lean: the numbering (which datum has which number, which are marked −1), the order of the rows, the exact entries 1 of corners and undivided sides; the balls of `_flux` and the table C are taken as given. Assumptions: the library facts above; the sum at one place, before it is split into three layers, is a whole number of size at most 2⁵² or a ball with midpoint and radius at most 10³⁰⁰ (`Entry.Moderate`; *no line tests this; a place gets few terms and the lengths are finite, by reading*). An example in the file shows that the three layers have a result for one ball.

**Used by.** `GaugedNumbering.cell_map` (:93), and through it `skeleton_maps` (:215). Later tests of the results: |l| ≤ 2u|h| again at `arith/balls.py:1010-1020`, in each product with B; the selections again at `cells/block_leaves.py:423-425` and `cells/block_zero.py:213`. The stage `conformity` compares each map with the data of random fields, in balls (`count/conformity_maps.py:61-141`, demanded at `count/conformity.py:165, 176`). That is good evidence for the coefficients, but it does not replace this section.

**Open.** Nothing.

## `GaugedNumbering._flux` (lines 166-189)

For j = 0 the flux moment m₀ of a half side is not an unknown. This function writes it through ψ at the two ends and, on a Z-side, the next moment m₁. With λ = length of the half and ψ₋, ψ₊ at its lower and upper end:
- R-side at r: m₀ = −(ψ₊ − ψ₋)/(r√λ);
- Z-side with middle r_c: m₀ = (ψ₊ − ψ₋ − λ√(λ/12)·m₁)/(r_c√λ).

*Reason:* ∫ v_r dz = √λ·m₀ on an R-side. On a Z-side r = r_c + (λ/2)s with s from −1 to 1, so ∫ r v_z dr = r_c√λ·m₀ + λ√(λ/12)·m₁. *Check by hand:* v_z = r on [3,7]: m₀ = 10.
The output is a list of entries (row, number, ball): the coefficients above times c, which contain the exact numbers. A ψ marked −1 gives no entry; its value is 0 (axis, plane z = 0, fixed corner). New numbers may be given to the corners. Nothing is rounded to doubles here.
*Assumptions.* r > 0 or z > 0: *test* line 172. It never fails, because a divided side has cells on both of its sides. m₁ is an unknown: *test* line 184. j = 0, and c is C_h[l][0]: *caller* line 144, the only one. Arb encloses: *specification*.

## `skeleton_maps` (lines 192-194)

The work is done by `_skeleton_maps` (lines 197-246), with 256 bits. It is written like a contract, because the matrices of all cells rest on it.

**Assumes.**
- `mesh` is the balanced mesh with exactly the cells of the data. *Test: `cells/skeleton.py:28-30`.*
- J[c] ≥ −1 is given for every leaf c. J[c] = −1 means "not resolved in this block". On the axis J ≤ 0. *Caller: `cells/skeleton.py:174`; test `cells/skeleton.py:31`.*
- `gauge` and `psi_fixed` as in `side_ids` and `vertex_ids`. *Caller: `cells/skeleton.py:167-172`.*

**Concludes.** Four outputs.
1. `numbering`: the object with the numbers of all data (side or corner, j, slot). The same datum has the same number for all cells, different data have different numbers, and all numbers lie in 0, …, `count`−1. The number filed under (c,j) belongs to a datum of mode j.
2. `float_maps[c]` and `ball_maps[c]`: lists for j = 0, …, J[c] with the matrix T and the ball matrix or `None`, with the conclusions of `GaugedNumbering._cell_map`. They are real. The two lists are made together: entry j of both is the two parts of one result of `_cell_map` (242-244). So if two entries of `float_maps` are the same object, the entries of `ball_maps` at these places are the same too. The two lists of a cell are also made new in each call (243-244). So the same list `float_maps[c]` always comes with the same list `ball_maps[c]`. `cells/block_leaves.py:404` relies on this: it groups blocks by the identity of the first list only.
3. `numbers[c][j]` for −J[c] ≤ j ≤ J[c]: the numbers of the data that belong to the columns of the map |j|, in this order. All are ≥ 0 (*test* line 237) and different. For j and −j the same places of the same sides and corners stand in the same order.
4. So for every such field: (data of the cell c for the mode j) = T°_|j|·(skeleton data with the numbers `numbers[c][j]`), except the unused flux rows.

For J[c] = −1 all lists of c are empty.
A side is divided for the mode j only if at least one finer neighbour has j ≤ J. If no finer neighbour resolves j, the whole side has its own data.

**Computes.** Maps are made only for the classes j = 0 and j = 1, once for each set of undivided sides, with two auxiliary numberings (:203, :207-215). Each column is then translated: number in the auxiliary numbering → (side or corner, slot) → number for the mode j (:217-238). This is correct for all j ≠ 0, because for them the marks −1 and the coefficients do not depend on j. No rounding.

**Why.**
- *1.* The numbers come from one counter that only grows, and the tables are addressed by (side or corner, mode); see `SkeletonNumbering.side_ids` and `vertex_ids` on `Audit/cells/mesh.md`. So different data get different numbers, all below `count`, and a number filed under (key, j) has the mode j. The same key and mode give the same list again. Two cells with a common piece of a side name it by the same key (`Quadtree.sides`, same page), if the side is divided where a finer neighbour resolves j. If it is left whole, no finer neighbour resolves j, so no other cell uses this side or its halves for j.
- *2.* The contract of `_cell_map`, called with j = 0 or 1. There j enters only by the test j = 0 and by the marks −1. For all j ≠ 0 the marks are the same: the option for z = 0 is 0, `gauge` and `psi_fixed` act for j = 0 only, and ψ has no number. So the map for j = 1 with the same undivided sides is the map for every j ≠ 0.
- *3.* An auxiliary numbering t is called with the mode t only (215). There each number ≥ 0 belongs to one (key, slot), and the columns of a map have different numbers. So the columns have different pairs (key, slot), and these have different numbers in `numbering`. All are ≥ 0, since the marks agree; line 237 tests it. For j and −j the same list of pairs is read, in the same order (232).
- *4.* Conclusion 3 of `_cell_map`, with x renamed by 3. ∎

**Used by.** `cells/skeleton.py:175` in `block_numbering`. There line 193 tests that the data which occur in no cell are exactly the removed ones. `assembly/skeleton_data.py:139-143, 354-355` and `count/assembly.py:131-133` use the numbers and their modes; the order for j and −j is used by `cells/block_zero.py:408-409`. For n < 0 in the numbering with removal conclusion 3 is the only support: no test compares these lists with those for −n in full. Line 237 tests only that the numbers are ≥ 0, and the stage `assembly` sees a part only (`cells/skeleton.md`, `block_numbering`, first assumption).

**Open.** Nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `exact` | 21-24 | part | a double as an exact Arb number; in `GaugedNumbering._cell_map` |
| `half_side_moments` | 54-56 | part | sets 256 bits and keeps the tables of `_half_side_table` |
| `GaugedNumbering.__init__` | 66-70 | glue | keeps `gauge` and `psi_fixed`; the list `removed` starts empty |
| `GaugedNumbering.cell_map` | 91-93 | part | sets 256 bits and calls `GaugedNumbering._cell_map` |
| `_skeleton_maps` | 197-246 | part | does the work of `skeleton_maps`, see there |
| `_skeleton_maps.global_numbers` | 229-238 | part | the translation of the columns; in `skeleton_maps` |
