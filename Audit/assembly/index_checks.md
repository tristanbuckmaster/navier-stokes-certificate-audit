# assembly/index_checks.py

The program bounds a quadratic form from below. The form is a sum of *leaves*: symmetric matrices, one for each cell K of a quadtree, each block l and each group of azimuthal modes n. This file tests that the lists behind these matrices fit together: each unknown has one number everywhere, no leaf is missing or counted twice, and modes, weights and columns are the defined ones. It also counts b, the number of negative directions that the final count must find.
*Modes.* A mode is a pair (n, l). The fields are real, so the coefficient at (−n, −l) is the conjugate of the one at (n, l), and blocks l ≥ 0 suffice. In block 0 the unknowns are real and imaginary parts (part p = 0, 1). J is the largest |n| on K, l_max(K) the last block of K, l* the last block of all, H_K the set of modes of the given flow on K, and S_K the set of its nonzero l.
*Data and columns.* A *datum* is one number that describes the unknown field on a side or corner of a cell; neighbours share it. *Plane data* are the data on z = 0 with n ≠ 0. A *column* is an extra unknown that several leaves share: hold columns (kappa, zeta) and *ports*. The mirror z → −z sends (n, l) to (−n, l−n).
*How it runs.* `check_index` (1758-1788) builds an `IndexState` (1760), then runs the tests of `assembly/skeleton.py` (1678-1697) and those of this file (1699-1740) in this order. Later tests read fields that earlier ones set. `run_check` (assembly/skeleton.py:32-42) turns a failed `require` and every other exception into "failed".
*After a failure.* The other tests still run, but the outcome is PASS only if every test passed (1773-1778), and count/assembly.py:144 stops the stage otherwise. So nothing of a failed test is used, and in an accepted run the conclusions of all tests hold together.
*Where it goes.* b goes to the final count (count/assembly.py:148, assembly/final_system.py:610-617), `info` to count/count.py:227 and checks/clauses.py:816. All functions of this part work with whole numbers, sets and fractions, without rounding.
*"Planted fault".* The stage `selftest` changes one entry of the lists and demands that the named test fails; it also accepts "not applicable". This is a remark, not a supplier: no conclusion here rests on it (page `checks/selftest_stage.md`).

## `representative` (lines 28-32)

For integers n, l it returns (n, l, 1) if l > 0 or (l = 0 and n ≥ 0), and otherwise (−n, −l, −1). So exactly one of (n, l) and (−n, −l) is chosen, and the third entry says which. It assumes only that n and l are integers; *caller*: they are keys of the leaf reports at all three call sites (1100, 1185, 1242). These callers use the first two entries, to file a number of the modes (n, l) and (−n, −l) under one name. The same rule is written separately in assembly/final_map.py:25-29 and cells/block_zero.py:42-46, and as arrays in `partner` (182-188).

## `IndexState.__init__` (lines 78-103)

It stores the index, l*, the cells, q, m, and for each cell l_max(K) = min(l*, the table value of the nearest listed ancestor of K) (function `resolved_l_max`, 35-49; the leaves use the same rule, cells/leaf_setup.py:186-194). It stops if some l_max(K) is negative (85). The set of active cells {K : l_max(K) ≥ l} changes only at the blocks l_max(K) + 1, so a new numbering of the data (a *skeleton*) is needed only at 0 and at these blocks. The test at 89 demands that all of them are present and that none lies above l*. Hence for 0 ≤ |l| ≤ l* the method `at` (105-107) returns the last level a ≤ |l|, and its list `active` is exactly {K : l_max(K) ≥ |l|}. Assumed: the cells, the mode table and the skeletons are those of the run; *caller*: 1760, with the index made by assembly/index_layout.py:289-346 from count/assembly.py:94-96 and 133-143, where the skeletons come from the numbering function that the leaves use (cells/block_leaves.py:548, cells/block_zero.py:261). The mode table is always given (count/assembly.py:95), so the branches at 37-41 are not taken. In a run that passes, l_max(K) = l* for every cell (checks/clauses.py:806-808), so there is only the level 0, with all cells active. A failure here is not caught by `run_check`; it ends the stage. Every method of the class uses these fields. The other caller is the self-test (checks/selftest_stage.py:1990, 3198).

## `IndexState.near` (lines 116-129)

**Assumes.**
- The list `shifts[K]` is S_K, and the keys of `patterns[K]` are the blocks with ports on K, all ≥ 0. *caller* of this file: `check_harmonics` 284, 325, with the *test* 350 for l ≥ 0; it runs before every call. (Whether S_K = −S_K does not matter here.)
- The options of block 0 also describe block L. *test* 756-760, which runs over all blocks: for a block with ports the first reach is that of block 0, and the second reach rule gives the same pairs (see `far_rule_ok`). "With ports" is decided there by this function with the options of block 0. If only the own options of L gave ports, its leaves would have columns that 832-834 does not expect, and that test would fail.
- The option `band_ports` is 0. *test* cells/leaf_setup.py:137-142 with the fixed value at cells/leaf_setup.py:76: the option text is refused otherwise. If the text does not name it, it is 0 (cells/leaf_setup.py:58). It is copied into the index by assembly/index_layout.py:114-118, so the default 1 inside this function is not used. A second *test* is checks/mode_rule.py:65.

**Concludes.** The only output is a list. For a block L ≥ 1 it consists of all (l, g) such that l is a block with ports on K, g = 1 or −1 (only 1 if l = 0), g·l − L ∈ {0} ∪ S_K, and g·l is within reach of L (`within_reach`). Each pair occurs once. For L = None, which means block 0, it consists of all (l, 1) such that l or −l satisfies the same condition with L = 0. One sign is enough there, because in block 0 a port and its conjugate are the same two real columns.
Branch `band_ports` ≠ 0 (sums of two shifts, no reach rule): no certified call takes it, by the last assumption.
The function states the rule by which a block sees a port. That this rule lists every port with a nonzero coupling is not a conclusion here. The matrix itself leaves out the couplings that are not within reach, by the same rule (cells/cell_form.py:1400-1404, cells/leaf_data.py:147-156); see `_reach` on the page of `cells/columns.py`.

**Computes.** The set just described, by going through the blocks with ports on K. The leaves use a second writing of the same rule, cells/columns.py:201-215 and 229-235. The two agree if the first reach r is ≥ 0 (*test* checks/mode_rule.py:68 for the options of block 0; a block with ports has the same r, 756).

**Why.** Let D = {0} ∪ S_K (118). As `band_ports` = 0, D is not enlarged (120-121), and a pair of blocks (y, x) is accepted exactly if y − x ∈ D and y is within reach of x (123-124).
- *L ≥ 1* (128-129). l runs over the keys of `patterns[K]`, and g over 1 and −1, or only 1 if l = 0. Kept is (l, g) if (g·l, L) is accepted. This is the stated condition.
- *L = None* (126-127). Kept is (l, 1) if (l, 0) or (−l, 0) is accepted.
- The keys of a table are different, and so are the values of g. So no pair occurs twice.

*The second writing gives the same.* The leaf has the same shifts S_K (*tests* 285, 914) and accepts a difference d = y − x in three cases (cells/columns.py:209-214): d = 0; d ∈ S_K and |d| ≤ r; d ∈ S_K, λ ≥ 0, and (y, x) satisfies the rule of `within_reach`. Let r ≥ 0.
- d = 0: both accept, here because 0 ≤ r.
- d ∈ S_K with |d| ≤ r: both accept.
- d ∈ S_K with |d| > r: this function accepts exactly if |d| ≤ r₂ and max(|y|, |x|) ≤ λ. Then λ ≥ 0, so the leaf accepts too. Conversely, the third case of the leaf contains this condition.
- Any other d: both refuse.

**Used by.** `carried_ports` 144; `families_needed` 163.

**Open.** Nothing.

## `IndexState.within_reach` (lines 131-135)

For two blocks a, b (with sign) it returns True exactly if |a − b| ≤ r, or if |a − b| ≤ r₂ and max(|a|, |b|) ≤ λ. Here r, r₂, λ are the options `port_reach`, `port_reach_low`, `l_ports_low` of block 0. If λ < 0 the second case never occurs. Assumed: the three options are present; *caller*: assembly/index_layout.py:114-118 copies them from the options of the leaves, so the defaults 99, 0, −1 are not used. The leaves apply the same formula with their own options (cells/leaf_setup.py:252-256), and 756-760 compares the options of the blocks. Used by `near` 124 and by `check_summaries_K0` 1104 (which neighbour blocks need entries for the ports).

## `IndexState.far_rule_ok` (lines 137-140)

Let y = (r₂, λ) be the second reach rule of block 0 and x = (r₂′, λ′) the one of another block or of a leaf report. The function returns True exactly if x = y, or if λ′ < l and in addition (λ < l or block l has no ports). Meaning: if λ < l, the second case of `within_reach` cannot occur for a pair that contains block l, because the larger of the two blocks is at least l. So if True is returned, either x and y give the same pairs for block l (the first reach r is compared separately, 756 and 993-994), or block l has no ports and the rule is not used. Assumed: `par` is the option list of block 0 and `has_ports[l]` says for l ≥ 1 whether some active cell carries a port in block l; for l = 0 it is always True. *caller*: both are set in 751-755, before the first call at 758; the second call, 995, is in a later test. If 751-755 was not reached, the call raises an exception and that test fails too. Used by 758 (options of each block) and 995 (each leaf report).

## `IndexState.carried_ports` (lines 142-159)

**Assumes.**
- `near(K, L)` returns the blocks with ports on K that L sees, with sign. *Contract* of `near`.
- `patterns[K][l]` lists the column sets used by the modes of block l on K; each set is a table of positions in the port table of K, and the port table gives the positions in the list of all port names. *caller*: made by assembly/skeleton_data.py:256-307, read at 306-325.
- The port table of K has no repeated entry. *test* 649-653 (`check_block0_columns`).
- `is_global` marks the global ports, whose names begin with "R". *caller* of this file: formed at 334 with the function that was also used for the tables (assembly/skeleton_data.py:25-27). The leaves use cells/columns.py:25-27.

**Concludes.** Outputs: the returned array, and an entry in the store `_carried`.
- The array holds the codes 2·i + s, where i is a port (its place in the list of all port names) and s ∈ {0, 1}. The ports are exactly those in the column sets of the blocks in `near(K, L)`. s = 1 if the port is used with sign +, or if it is a global port; s = 0 if it is not global and is used with sign −. A port that is not global and is used with both signs gives two codes.
- Each code occurs once. The order is that of the port table of K, with sign − before sign +. If nothing is in reach the array is empty.
- The store does not change results: its key consists of the port table and the column sets with their signs, and the array depends on nothing else. It is emptied when it holds 4000 entries (147). The caller at 627 compares arrays by identity only to skip repetitions; a repetition would do no harm.

**Computes.** The union of the column sets, coded in the numbering of K, sorted without repetition, then translated to the numbering of all ports.

**Why.** Let p be the port table of K and t_u the column set u, a list of positions in p.
1. S (144) is the set of the pairs (u, g) with (l, g) ∈ `near(K, L)` and u ∈ `patterns[K][l]`, sorted. If S is empty, the empty array is stored (158).
2. Otherwise each (u, g) ∈ S gives the codes 2j + s for the positions j in t_u, with s = 1 if g > 0 or the port p[j] is global, else s = 0 (151-154). These are whole numbers of 64 bits, far from their limit.
3. `unique` (155) returns the union of these codes, sorted, each once. The order of 2j + s is the order of j, and for equal j first s = 0, then s = 1.
4. From a code v = 2j + s the shift gives j and the last bit gives s. So 156 forms 2·p[j] + s. By assumption p has no repeated entry. So different pairs (j, s) give different results, and the order is kept.
5. *The store.* The key is (number of p, S). The array is formed from p, from the sets t_u with (u, g) ∈ S, and from `is_global`. The lists of tables and `is_global` are written only in `check_harmonics`, which afterwards starts with an empty store (345). So equal keys give equal arrays. No caller writes into the array: 626-630, 657, 753, 812, 832 and 1092 only read it. Emptying the store (147-148) only means that an array is formed again.

If K has no port table, it has no port modes (assembly/skeleton_data.py:291-304), and S is empty.

**Used by.** 626, 657 (columns of block 0 and of its leaves), 753 (which blocks have ports), 812, 832 (columns of the blocks l ≥ 1 and of their leaves), 1092. The comparisons at 657-662 and 832-834 show that the columns of each leaf, made by cells/columns.py:218-251, are exactly these ports in this order. A port that both writings of the rule leave out would not be noticed; see the remark in `near`.

**Open.** Nothing.

## `IndexState.band` (lines 165-180)

**Assumes.**
- H_K is the set of modes of the flow that the leaves use. *test* 911-919: the list in each leaf report equals it.
- The mode table is given. *caller*: count/assembly.py:79-83 makes it and count/assembly.py:95 always passes it.

**Concludes.** Outputs: the returned set, and an entry in the store `_band`. The set is

B = { (n − a, l − d) : |n| ≤ J, (a, d) ∈ H_K, |n − a| > J, |l − d| ≤ l_max(K) }.

These are the modes that one step with a mode of the flow reaches from block l and that are cut off in n. Modes with |l − d| > l_max(K) do not belong to the set. It is empty if all a are 0. The stored value depends only on J, H_K, l and l_max(K), and these are the key. Callers do not change the returned set.
Branch without a mode table (176-178, where also |l − d| > l* is admitted): not taken, by the second assumption.

**Computes.** The set as written. The leaves form it from n + a and n − a (cells/leaf_data.py:391-398); for H_K = −H_K, which 283 tests, this is the same set.

**Why.** Line 174 is the definition of B, term by term; `lm` is l_max(K). If all a are 0, then |n − a| = |n| ≤ J, so no pair is taken.
*The store.* The set is a function of J, H_K, l and l_max(K), and these four form the key (168). Which branch is taken depends only on the index, not on the call. The store is emptied when `harm` is written (346). The callers 977, 1062-1063, 1201 and 1238 compare or join the set and do not change it.
*The set of the leaves.* For H_K = −H_K, (a, d) runs through the same set as (−a, −d). So the modes (n + a, l + d) are the modes (n − a, l − d). Of these the leaf keeps those with |l′| ≤ l_max(K) that are not among the (n′, l′) with |n′| ≤ J and |l′ − l| ≤ 2·(largest shift) (cells/leaf_data.py:394-398). Here |l′ − l| = |d| is at most the largest shift, because S_K = −S_K. So exactly those with |n′| > J remain. (A leaf that has only some of the n gets the images of these n only.)

**Used by.** 977 (sources that have shares), 1062-1063 (band modes of each leaf report), 1201 (port parts), 1238 (keys of the coefficients).

**Open.** Nothing.

## `IndexState.pairs` (lines 190-200)

**Assumes.** l is an integer with 0 ≤ l ≤ l*. *caller*: 538 and 574 pass 0; 1307 runs over 0, ..., l*. For the level of l and for the levels of the partner blocks:
- `plane` lists each plane datum once, as (datum, mode n, slot, a, b), where a, b give the segment, or a the vertex and b = −1. *test* assembly/skeleton.py:433-441 (`check_plane_list`): exactly the data with n ≠ 0 on z = 0, each once.
- No two plane data have the same (n, slot, a, b). *test* assembly/skeleton.py:383-386 (`check_unique_data`), with the list of copies empty (assembly/skeleton_data.py:169).
- For a segment 0 ≤ a < b, and a vertex has only its r beside the mark z = 0. So a segment never has b = −1, and different places on z = 0 have different (a, b). *caller*: assembly/skeleton_data.py:57, 68, concluded there in `skeleton`, 1 and 6; the ends are ≥ 0 because the segment lies on the side of a cell (*test* assembly/skeleton.py:408).
- `lookup` is the inverse table (n, slot, a, b) → datum. *caller*: formed at 265 from the same list; see `check_skeleton_cells`.

**Concludes.** Six arrays of one length, one entry for each plane datum g of block l; for l = 0 only those with n > 0, since the others are conjugates.
- g, and its mode n ≠ 0.
- (n₂, l₂, c₂) = `representative`(−n, l − n): the mirror image of (n, l), written with l₂ ≥ 0; c₂ = −1 if this needs a conjugation, else 1.
- g₂: the number, in the numbering of block l₂, of the datum with mode n₂ and with the same slot and the same segment or vertex. g₂ = −1 if l₂ > l* or if there is no such datum.
So the mirror symmetry says: the value at (block l, g) is a sign times the value at (block l₂, g₂), conjugated if c₂ = −1. The sign is the field `flip` of `check_skeleton_cells`; it is not returned here.

**Computes.** The formulas above on arrays (`partner`, 182-188), then one search in `lookup` for each entry.

**Why.** Let a be the level of l.
1. *Which data* (192-193). The rows of `plane` of the level a are the plane data, each once. For l > 0 all rows stay. For l = 0 those with mode n > 0 stay; n = 0 does not occur.
2. *Mode of the image* (184-188). n is the mode of g; the plane list has the same one (assembly/skeleton.py:436). Put (x, y) = (−n, l − n). Both signs are changed exactly if y < 0, or y = 0 and x < 0. `representative` keeps (x, y) exactly if y > 0, or y = 0 and x ≥ 0. This is the opposite condition. So (n₂, l₂) and c₂ are the three entries of `representative`(−n, l − n), and l₂ ≥ 0.
3. *Number of the image* (195-199). For l₂ ≤ l* the table searched is `lookup` of the level of l₂, that is of the numbering of block l₂. For l₂ > l* it is empty, and the result is −1. The place searched is (n₂, slot, a, b) with slot, a, b of g. The table has one entry for each plane datum of the block l₂, and by assumption no two of them have the same place, so none was overwritten. Hence the result is the one datum with this mode, slot and segment or vertex, or −1 if there is none. A segment is not taken for a vertex, because its upper end is b > 0 and a vertex has b = −1 (third assumption).

All six arrays have one entry for each row kept, in the same order.

**Used by.** 538 (`check_block0_ties`), 574 (`check_block0_kept`), 1307 (`check_keys`).

**Open.** Nothing.

## `IndexState.check_skeleton_cells` (lines 215-216)

The work is done by `_skeleton_cells` (218-271), once for each level a; `each_level` (109-111) runs through all levels.

**Assumes.**
- The skeleton lists have one entry for each cell, in the order of the cell list. *caller*: assembly/skeleton_data.py:99-136 (one entry in each turn of the loop). The loop at 232 stops at the shorter of the two lists, but a list that is too short is noticed before: assembly/skeleton.py:366-377 needs the entry of every cell.
- The offsets cut the list of numbers into the blocks, the cell numbers and the data numbers are in their ranges, and no level is above the depth. *test* assembly/skeleton.py:349-357 (`check_blocks_once`) and 152 (`check_triples`).
- Each pair (cell, mode k) is filed once, and an active cell has exactly the modes −J, ..., J. *test* assembly/skeleton.py:351-352 and 366-377. (That test lets a joint block with the name 2³⁰ pass. Here such a block stops the test at 252, because no cell has so many map sizes.)
- A datum that is filed under (K, k) has the mode k. This is not used in the proof below; it is handed on with `maps` to `check_block0_skeleton_ids`. *caller*: cells/skeleton_maps.py:229-245 and assembly/skeleton_data.py:49-71, 139-143, which read one table; concluded on the page of `cells/skeleton_maps.py`, section `skeleton_maps`, 1 and 3. No test of the index compares the two. A *test* stands in another stage: count/conformity_maps.py:123-127 for the numbering without removed data, count/conformity_gauge.py:330-334 for the one with them and n ≥ 1. For n = 0 with removed data, 336-342 there compares only side or corner and slot, not the mode; for n < 0 with removed data there is no test.
- The list filed under (K, k) begins with the numbers for the columns of the map, in their order, and has at least as many entries as the size stored with it. *caller*: assembly/skeleton_data.py:139-143, concluded there in `skeleton`, 2. For k ≠ 0 the length is tested here (251), for k = 0 not.
- The list of plane data is right. *test* `check_plane_list` in assembly/skeleton.py (list of tests, 1693). *Removed data* means here only: the numbers in the lists "p", "pz" and "psi" of the skeleton. That these lists are a right choice is the matter of `check_gauge`, which uses the conclusions of this section; so it is not assumed here. The numbers of removed data are ≥ 0. *caller*: cells/skeleton_maps.py:78-79 for the pressure, assembly/skeleton_data.py:78-83 for ψ (a number ≥ −1, plus 1).

**Concludes.** If it passes, then for each level a:
- The cells of the skeleton are those of the cells file, with the same depth, the same m, and the same side length H₀ as an exact number (223-231). An H₀ that is infinite or not a number raises an exception, so the test fails.
- An active cell has the same J as in the cells file, the common degree q, and `row` = 1. A cell that is not active has no modes (233-237).
- The box of each cell K = (λ, i, j) in the cells file is exactly the square of the quadtree, compared in fractions (239-241): with h = H₀/2^λ it is r₁ = i·h, r₂ = (i+1)·h, z₁ = j·h, z₂ = (j+1)·h. So r₂ − r₁ = z₂ − z₁, and r₂ = z₂ for the cell at the origin.
- The numbers filed under (K, k) are first the unknowns of the map, as many as the map of |k| has columns, and then only removed data; removed data occur only for k = 0 (245-253). No removed datum is an unknown of a map (259).

Fields written, for each level: `maps` (K, k) → numbers of the unknowns, in the order of the columns of the map; `n`, how many data there are; `deleted`, the marks of the removed data; `plane` and `lookup` as described in `pairs`; `flip`, the mirror sign (1 or −1) on plane data and 0 elsewhere; `on_plane`, the marks of the plane data.

**Computes.** Comparisons of integers and fractions. The boxes are read as exact values of doubles. The mirror sign comes from `flip_sign` (assembly/skeleton.py:45-55): −1 for the components that change sign, by slot; the same table stands in cells/block_zero.py:31-39 and assembly/final_map.py:32-39.

**Why.** `each_level` calls the test for every level a (110), and a failed `require` ends all. So after a pass each line below holds for each a.
1. *Cells* (223-231). The keys of the cells file, sorted, are the cell list of level 0, and 230 says that the list of level a is the same. The depth and m are compared as whole numbers. H₀ is compared as a fraction with the exact value of the double. A value that is infinite or not a number has no fraction: an exception.
2. *Entries* (232-241). By assumption entry number i belongs to cell number i. The tests on R, J, q and `row` are the second statement. The box in the skeleton is, in units H₀/2^Λ with the depth Λ, (i·w, (i+1)·w, j·w, (j+1)·w) with w = 2^(Λ−λ) (assembly/skeleton.py, `unit_box`). As H₀/2^Λ·w = H₀/2^λ = h, equality in fractions is the third statement. For the cell at the origin i = j = 0, so r₂ = h = z₂.
3. *Numbers* (245-255). For a block (K, k) let `ids` be its list and s its size. 250-252 demands: s is the number of columns of the map of |k|; all entries after the first s are removed data; and if k ≠ 0, there are none of these. By assumption the list has at least s entries, so `maps` gets exactly s numbers, in the order of the columns. A cell that is not active has no list of map sizes, so a block on it would raise an exception. Each (K, k) is filed once, so no entry of `maps` is overwritten.
4. *Removed data* (257-261). The numbers of the removed data are between 0 and n − 1, by assumption and since a larger one raises an exception. So the mark is True exactly at them, and 259 says that no number in `maps` is marked.
5. *Plane data* (262-271). `plane` has the columns datum, mode, slot, a, b of the plane list, `lookup` the inverse. `flip` is 0 at first; then each plane datum gets the value of `flip_sign`, which is 1 or −1 or an exception. The data in the plane list are different, so no value is overwritten. Hence `flip` ≠ 0 exactly on the plane data, and this is `on_plane`. The third argument b ≥ 0 tells a segment from a vertex, see `pairs`.

**Used by.** `check_index` 1764. Fields: `maps` 426, 839, 842; `n` 366, 375, 793, 854, 1293; `deleted` 1577; `plane` 192, 369, 1389; `lookup` 195; `flip` 428, 541, 1306; `on_plane` 857.

**Open.** Nothing.

## `IndexState.check_harmonics` (lines 273-358)

**Assumes.**
- The table of the flow (its modes, hold modes and ports for each cell) was read from the files that the leaves read. *caller*: count/assembly.py:133-135, assembly/skeleton_data.py:315-330 and 360-373. For the modes there is also a *test*: 911-919 compares them with each leaf report.
- A row (a, b, u, t, x) of the port table means: at the mode (a, b) the ports in column set u are used, the last family that has them is t ≥ 0, and x = 1 if they carry trial data. *caller*: assembly/skeleton_data.py:256-264, 298-304; t is a place in the list of families (211, 228).

If the table is missing the test returns "not run" (275-276), so the outcome is not PASS.

**Concludes.** If it passes:
- H_K is given for exactly the cells of the mesh, H_K = −H_K, and (0, 0) ∈ H_K (279, 283, 327).
- S_K, the sorted list of the nonzero d with (a, d) ∈ H_K, equals the list in the cells file (284-286).
- A cell that is not marked as coupled has a = 0 for all (a, d) ∈ H_K (287-288).
- Port names are distinct (303), and each cell lists a port mode at most once (317). The list of port families exists and every family number that occurs is in it (328-331). This is the list of all port folders on the disk (assembly/skeleton_data.py:360), and the numbers count all of them, also those without a file for K (211-213 there). `check_summaries_mode_keys` needs this.
- Ports sit only at blocks l ≥ 0. At l = 0 the modes n and −n have the same column set. A port that is not global is not used at l = 0 on one cell and at l ≥ 1 on another or the same (335-354).

The message of the last test says that ports of block 0 are real. The test shows only that the lists are symmetric. That the values at −n are the conjugates is tested where the files are read, cells/columns.py:83-93.

Fields written:
- `harm`, `shifts`: H_K and S_K. `max_shift`: the largest shift, 0 if there is none.
- `holds`, `hold_blocks_of`: the hold modes of K as a set, and for each block the set of its n. Their range is tested later, 647-648.
- `port_names`, `tables`, `port_at`, `port_table`, `n_ports`, `families`: the port table and its inverse. `port_pattern[K]`: port mode → its column set; `port_modes[K]`: the set of the port modes.
- `patterns[K][l]`: the column sets that occur in block l. `last_family[K][l]`: the largest family number there. `w_modes[K][l]`: the n that carry trial data.
- `is_global`; `global_ports`: the global ports in use; `real_ports`: these and all ports used at l = 0.
- `info`: `max_shift`, and `axis_band_cells`, the number of cells on the axis whose flow has some a ≠ 0.
- the empty stores `_carried` and `_band`.
- `hold_blocks` and `is_real` are written and never read; `port_pattern` and `global_ports` are read only inside this function.

**Computes.** The sets and comparisons as listed.

**Why.** The statements are the tested relations; what is not only reading:
1. *Flow* (278-291). H_K is a set of pairs, and 283 compares it with the set of the (−a, −d). 284 forms S_K from H_K, sorted and without 0, and 285 compares it with the list of the cells file entry by entry. Line 327 tests (0, 0) ∈ H_K.
2. *Names* (303). The table name → place has as many entries as the list has names exactly if no name occurs twice. In the same way 317 excludes a port mode that is listed twice on K. So `port_pattern[K]` has lost no row.
3. *Families* (320, 328-331). `last_family[K][l]` is the maximum of 0 and the numbers t of the rows with block l. As t ≥ 0, it is the largest t. It is below the number of families, so every t is.
4. *Marks* (334-340). `used` has every triple (port table of K, column set u, "l = 0") for every l and u ∈ `patterns[K][l]`. The ports of u on K are p[j] with p the port table of K and j in the set u. So `in0` marks exactly the ports that some cell uses at l = 0, and `outside0` those that some cell uses at a block l ≠ 0.
5. *Last test* (349-353). Its second part says that all blocks with ports are ≥ 0; so l ≠ 0 means l ≥ 1. Its first part says that a port with both marks is global. Its third part says: if (n, 0) has the column set u, then (−n, 0) is a port mode with the same u.
6. *Fields.* `real_ports` is first the set of the ports marked in `in0` (343); 356 adds the global ports in use. `max_shift` is the maximum of 0 and the largest entry of each S_K that is not empty. The others are copies or inverse tables of what was read.

If a cell had port modes but no port table, 340 would raise an exception.

**Used by.** `check_index` 1764. Fields: `harm` 168-170, 912-913, 981, 1129, 1160, 1197, 1601; `shifts` 118, 650, 914, 917, 960-970, 1010-1021; `holds` 638-648, 658, 764-777; `hold_blocks_of` 801, 831; `port_names` 631, 636, 808; `is_global` 154; `tables` and `port_table` 145-153, 652; `patterns` 127-128, 144; `port_at` 637, 809-819; `port_modes` 649, 1101, 1206; `n_ports` 642, 650-652; `last_family` 162; `w_modes` 1106; `families` 1217; `real_ports` 623, 632, 818, 1277, 1347, 1365, 1574; `max_shift` 779. The test 349-354 also supplies `RealBlockZero.build` (`cells/block_zero.md`): a port that is not global and has a field in block 0 has none in another block, on any cell. So a port is marked real on all cells where it has a field, or on none. Without this the count at cells/block_zero.py:369 would not show that every data column occurs in a leaf. `axis_band_cells` must be 0 at checks/clauses.py:824-826.

**Open.** Nothing.

## `IndexState.check_block0_head` (lines 360-381)

It compares the head of block 0, which the leaf stage wrote, with the skeleton at level 0. If it passes: the number of data, q and l* agree; the list of plane data has the same rows as the list of the skeleton, none of them twice; each cell has the same box, compared as written in the files. For the plane list the test compares each column after sorting, hence the number of rows, and the sets of rows. The rows of the skeleton are distinct because their datum numbers are (*test* assembly/skeleton.py:433), so equal numbers of rows and equal sets exclude repetitions. Assumed: the fields `n` and `plane` of level 0 are written; *caller*: `check_skeleton_cells`, which runs before; if it stopped earlier, this test raises an exception and fails. Written is the table `b0`: `leaves`, the list (K, key, numbers of the unknowns); `n_x` = 2·(number of data), since the unknowns of block 0 are the real and imaginary parts 2g and 2g + 1 of datum g; `col_ids`, the numbers of all columns; `n_vars` = 1 + the largest number that occurs in a leaf; `count`, in how many places of the leaves each number occurs. A leaf without unknowns raises an exception. If the index of block 0 is missing the test returns "not run". Called at 1764. The table is used by all later tests of block 0 (for example 390, 422, 444-460, 577, 588, 595-597, 667-670) and by `check_columns` 1262 and `check_keys` 1298.

## `IndexState.check_block0_leaves` (lines 383-413)

**Assumes.**
- `b0["leaves"]` is the list of leaves of block 0. *caller*: `check_block0_head` 374.
- The tested layout is the one with which the matrices were formed. See `check_block0_interior`.
- The active cells of level 0 are all cells. *caller*: `IndexState.__init__`, where every l_max(K) is ≥ 0 (85).

**Concludes.** Nothing is returned or written. If it passes:
- Each leaf (K, key) occurs once in the list, and the layouts belong to exactly these leaves. Every cell has at least one leaf.
- On each cell the modes (j, part p) that occur in its leaves are exactly those with 0 ≤ j ≤ J and p ∈ {0, 1}, without (0, imaginary part). Each lies in exactly one leaf of K, and l = 0 for all of them. So each real unknown of the cell is in one leaf, once.
- Real and imaginary part of a mode lie in the same leaf. The key of this leaf is "C", (0,), or begins with (0, j). A leaf "C" is the only leaf of its cell.
- On a coupled cell all modes lie in one leaf.

Not excluded by this test: a further leaf that has columns but no mode. The program does not make one: cells/block_zero.py:332-347 takes the keys from the modes themselves, (0,) for a coupled cell and (0, j) for j = 0, ..., J otherwise.

**Computes.** Comparison of the set of modes that occur with the set that is needed.

**Why.** In the order of the code:
1. *The list* (390-391). No key (K, key) occurs twice, and the keys are those of the table of layouts. By 395 the cells that occur are the active ones of level 0, that is all.
2. *The modes* (398-407). For each cell K the loop goes through all leaves of K and all their modes (j, l, part p) of the kind "unknown". A mode that was seen before on K stops the test (404). At the end `where` maps each mode seen to its only leaf. Line 406 says that the modes seen are exactly the set needed: l = 0, 0 ≤ j ≤ J, p ∈ {0, 1}, without (j, p) = (0, 1).
3. *The keys* (408-411). Line 408: if a leaf "C" exists, it is the only one. For each mode seen, 410-411 demands that (j, real part) lies in the same leaf; this mode is in the set needed for every j. It also demands that the key is "C", or that its first entry is l = 0 and it has no second entry or the second one is j.
4. *Coupled cells* (412-413). Each mode lies in "C" or in a leaf whose key has one entry, by 3 the key (0,). If one lies in "C", this is the only leaf by 408. If none does, all lie in (0,).

A mode with another name for its kind is passed over here; 454 (`check_block0_interior`) refuses it.

**Used by.** `check_index` 1764. That each leaf enters the sum once is what the elimination of block 0 needs (count/tree_stage.py:193-195).

**Open.** Nothing.

## `IndexState.check_block0_skeleton_ids` (lines 415-432)

**Assumes.**
- `maps[(K, j)]` of level 0 are the numbers of the data that the columns of the map of mode j stand for, in this order. *caller*: `check_skeleton_cells`.
- `flip` is the mirror sign of a plane datum and 0 elsewhere. *caller*: `check_skeleton_cells`.
- The data filed under (K, 0) have the mode 0. *caller*: the table is made by assembly/skeleton_data.py:49-71, 139-143 from the numbering of cells/skeleton_maps.py; concluded there in `skeleton_maps`, 1. No test of the index sees it, see `check_skeleton_cells`.
- The positions in the layout that are not negative lie inside the leaf. *test* 449-451 (`check_block0_interior`). A negative position (the program writes −1) means "no unknown".

**Concludes.** Nothing is returned or written. If it passes, then for each leaf (K, key) and each mode (j, p) in it:
- the layout gives as many positions as the map of (K, j) has columns;
- a position is negative exactly where the unknown must vanish by the mirror symmetry. That needs j = 2l, in block 0 j = 0, and a plane datum. The data of mode 0 are not plane data and have `flip` = 0, so no position is negative (this uses that data filed under mode 0 have mode 0, see `check_skeleton_cells`);
- the number of the unknown at the position of column i is 2g + p, where g is the i-th datum of `maps[(K, j)]`.

Hence two leaves share an unknown exactly if they share the datum and the part, and no two unknowns of block 0 are mixed up.

**Computes.** Comparison of integer arrays.

**Why.** Take a leaf (K, key) with the list `ids` of its unknowns, a mode (j, p) in it, its positions a, and g = `maps[(K, j)]`. By `check_block0_leaves` l = 0, 0 ≤ j ≤ J and p ∈ {0, 1}, so g exists.
1. Line 427 compares the lengths of a and g.
2. Line 428 marks the column i as "vanishing" if j = 2l and `flip` of its datum is 1 (for p = 1) or −1 (for p = 0). For l = 0 this needs j = 0. The data filed under (K, 0) have mode 0, so they are not plane data, and `flip` is 0. So no column is marked, and 429 says that no position is negative.
3. Then 431 compares ids[aᵢ] with 2gᵢ + p for all columns i. A position beyond the end of `ids` would raise an exception.

*Shared unknowns.* For p, p′ ∈ {0, 1} the equation 2g + p = 2g′ + p′ gives p = p′ (even or odd) and then g = g′. So equal numbers mean the same datum and the same part, and conversely.
*Why the marks are the right rule.* The mirror sends (n, l) to (−n, l − n). This is the conjugate mode (−n, −l) exactly if n = 2l. Then a plane datum x satisfies x = `flip`·(conjugate of x): the imaginary part vanishes for `flip` = 1, the real part for `flip` = −1.

**Used by.** `check_index` 1764. The conclusion is what makes the sum of the leaves the form of block 0 in the unknowns 2g + p; it is also used for the kept unknowns, 577.

**Open.** Nothing.

## `IndexState.check_block0_interior` (lines 434-461)

**Assumes.**
- The tested layout is the one with which the matrices were formed. *caller*: one object is used for both. cells/block_leaves.py:893-909 makes it and hands it to the processes (cells/block_leaves.py:731-735), these form the matrix of each leaf with its positions (cells/block_zero.py:428-462), and the same object is written to the index (cells/block_leaves.py:573-585, count/leaf_stage.py:90-92). The elimination reads this index and stores it again unchanged (count/tree_stage.py:282, 323), and count/assembly.py:41-43, 64 hands it to this test. The matrix with number k of a cell belongs to the k-th leaf of this cell in both places (cells/block_zero.py:469-475, count/tree_stage.py:126-154).
- If several units of the leaf stage hold parts of block 0, their lists of leaves and their layouts are equal. `merge_indexes` (cells/block_leaves.py:604-614) keeps those of the first unit and compares only the block, the number of data and the kept list. *caller*: `index_of_block`, conclusion 4 (count/tree_stage.md), for the lists. The same reason covers the layouts: a unit that holds block 0 begins at block 0, since a range has only blocks ≥ 0 (cells/block_leaves.py:540). So all these units use the options of block 0 (count/leaf_stage.py:79) and run one function on the same files. *Specification: `Assumptions.md`, section 8, N8.*
- `b0` is filled. *caller*: `check_block0_head`.

**Concludes.** If it passes, then for each leaf, with s the size in its layout:
- the leaf has s numbers of unknowns and one more for each multiplier;
- the positions of its modes and columns, without negative entries, are 0, ..., s − 1, each exactly once;
- its columns stand exactly at the positions that the layout lists for columns, in increasing order;
- it has no other kind of unknown than data and columns, that is, no unknowns of cross waves.

For the whole block: a number < `n_x` that occurs in a leaf is a datum part, a number ≥ `n_x` that occurs is a column or a multiplier; no number has two kinds; the numbers that occur in leaves are exactly those that have a kind, so every column occurs in some leaf.

Written: `b0["kind"]`, for each number 0 (occurs in no leaf), 1 (part of a datum), 4 (multiplier) or 5 (column). The values 2 and 3, which later functions ask for, are never given here.

**Computes.** Sorting and comparison of integer arrays, and one pass over the leaves that sets the kinds.

**Why.** Take a leaf with the list of numbers `ids`, the size s and t multipliers. *Mode places* are the entries ≥ 0 of the position lists of its modes, *column places* those of the list "c". A leaf without layout raises an error, and so does a place outside `ids`; the test then fails.
1. *Positions.* :451 sorts all entries ≥ 0 of all position lists and compares them with 0, ..., s − 1. So each of these places occurs once. By :450 `ids` has s + t entries; the last t belong to the multipliers.
2. *Columns.* At :442 the kind 5 is given to exactly the column numbers. (They are ≥ `n_x`, by the *test* :1262 in `check_columns`, so no negative number counts from the end of the array; the numbers in leaves are ≥ 0, since `bincount` at :379 stops for others.) :452 lists, in increasing order, all places of `ids` that hold a column number, and demands that this is the list "c". So no mode place and none of the last t places holds a column number.
3. :454 stops at every mode that is not of the kind "x".
4. *How the kinds change.* By 2, :455 writes 1 only at numbers that are not columns. By :457, :458 writes 4 only at numbers that have kind 0 or 4 and are ≥ `n_x`. So a column number keeps the kind 5. A number that once got the kind 1 is never set to 4, since :457 then fails; it ends with 1. A number that got the kind 4 ends with 4 or, if it stands later at a mode place, with 1. The last case is refused at :460, because the number is ≥ `n_x`.
5. *End.* So after a pass every number at a mode place has the kind 1, every number at a column place 5, and every number of a multiplier 4, in all leaves. One number cannot have two of them. By :460 the kinds 4 and 5 occur only at numbers ≥ `n_x` and the kind 1 only below. By :459 the numbers with a kind are exactly those that occur in a leaf. ∎

**Used by.** `check_index` 1764. `kind`: 565 (`check_block0_ties`), 587-604 (`check_block0_free`), 679 (`check_block0_tree`).

**Open.** Nothing.

## `IndexState.check_block0_cuts` (lines 463-488)

**Assumes.** `b0["leaves"]` is the list of leaves of block 0. *caller*: `check_block0_head` 374.

**Concludes.** Nothing is returned or written. If it passes, then for each leaf of block 0 the *cuts* of the layout are non-empty intervals that follow each other and fill 0, ..., s − 1. If the leaf has columns, exactly one cut is marked as column cut; it begins at the first column, ends at s, and has as many places as there are columns. All positions ≥ 0 of one mode and part lie in one cut, and this cut has the block of the mode and admits its kind.
No other function reads the cuts, except `check_block0_pieces` 501. The matrix of a leaf is formed from the size and the positions alone (cells/block_zero.py:442-462). So the bound does not rest on this test.

**Computes.** Comparison of the ends of neighbouring intervals; for each mode a search for the cut that contains its first position, and a test that its last position lies before the end of the cut.

**Why.** A cut is (begin, end, block, kinds).
1. :473-474: the first cut begins at 0, each later one begins where the one before it ends, the last ends at s, and every end is larger than its begin. So the cuts are non-empty and fill 0, ..., s − 1 in this order. A leaf without cuts raises an error at :472.
2. :479: the list of the column cuts is empty if the leaf has no list "c". Otherwise it is one cut, from the first entry of "c" to s. By :480 its length is the number of columns. (An empty list "c" raises an error.)
3. For a mode let α and β be its smallest and largest position ≥ 0. If it has none, nothing is claimed. The begins increase and the first is 0 ≤ α, so t at :485 is the last cut with begin ≤ α. By :487 β lies before its end. So all positions lie between begin and end of cut t. The same line compares the block and the kind. ∎

**Used by.** `check_index` 1764.

**Open.** Nothing.

## `IndexState.check_block0_pieces` (lines 490-529)

**Assumes.** The cuts are tested. *test* `check_block0_cuts`, for each leaf.

**Concludes.** Nothing is returned or written. In the certified run a pass says nothing. The loop looks only at leaves with the key "C" (497-498), and block 0 has none: its keys are (0,) and (0, j) (cells/block_zero.py:332).
Nobody needs a conclusion. A *piece* is a rectangle of a leaf matrix that is stored for itself. The matrices of block 0 are stored as whole lower triangles (cells/block_leaves.py:814-819) and read as such (count/tree_stage.py:153-157), so the list of pieces is read by no other function.
For a leaf with key "C" a pass would say: no rectangle is listed twice; for every two cuts of the same block (also a cut with itself), and for the columns with each cut and with themselves, the rectangle is listed with the right owner; every listed rectangle with an owner ≥ 0 belongs to a pair of cuts, and every other one consists of the rows of the multipliers and the columns of one cut; the cuts without columns are in the order of their blocks; each multiplier with an entry has rectangles at both of its places. A missing rectangle between cuts of different blocks would not be reported; in block 0 all cuts have the block 0.

**Computes.** Comparison of sets of rectangles.

**Why.** *The certified run.* A leaf whose key is not "C" is passed over (:497-498). The keys of block 0 are (0,) and (0, j) (cells/block_zero.py:332), and the index hands them on (`check_block0_interior`, first assumption). So the loop does nothing.
*A leaf with key "C".* A piece is (first row, end row, first column, end column, owner); an owner < 0 marks the pieces of multipliers.
1. :503: as many different rectangles as pieces, so none is listed twice.
2. The table `owner` keeps for each pair of blocks the owner of one listed rectangle; a begin that is no begin of a cut raises an error or is passed over. By :509 the owner of a pair (a, a) is a. The list `need` (:510-518) has the rectangle of each two cuts of one block a with the owner a, or without an owner if none was found, the columns with each cut and the owner of this cut, and the columns with themselves and the owner 0. :519 demands that all of them are listed with these owners. A needed rectangle without an owner is not in the list, since listed owners are numbers; so it fails.
3. :520: each rectangle with owner ≥ 0 is one of the pairs of cuts; :525: each other one has the rows s, ..., s + t − 1 and the columns of a cut. :521 is the order of the blocks. :528 finds for both places of each multiplier with an entry a rectangle of the second kind that contains it. ∎

**Used by.** `check_index` 1764.

**Open.** Nothing.

## `IndexState.check_block0_ties` (lines 531-567)

**Assumes.**
- `pairs(0)` lists the plane data of block 0 with n > 0 and their partners. *caller* of this file: section `pairs`.
- `b0["kind"]` is 4 exactly at the numbers of multipliers. *caller*: `check_block0_interior` 456-460.

**Concludes.** If it passes, no leaf of block 0 has a multiplier, and no unknown of block 0 has the kind 4. Written: `b0["n_chi"]` = 0.
The function is built for more: a *multiplier* is an extra unknown that forces two partner data inside block 0 to be equal up to a sign, and the test would demand exactly one for each such pair. But the partner of (n, 0) with n > 0 is (n, n), which lies in block n ≥ 1. So the set of pairs inside block 0 is empty for every input, and all that is left is the statement above. The ties between different blocks are the subject of `check_keys` and `check_final_keys`.

**Computes.** The table of the wanted ties (empty), and its comparison with the multipliers of the leaves.

**Why.** For l = 0 and n > 0, (−n, −n) has a negative block, so `representative` gives (n, n) and l₂ = n ≠ 0. Hence the table of wanted ties is empty. A multiplier with an entry fails at 566 at the latest, because it is counted in `tied`. A multiplier without an entry has a number of kind 4 but no owner, and 565 fails.

**Used by.** `check_index` 1764. `n_chi`: 602-606 (`check_block0_free`). It agrees with the leaves, which write no multipliers (cells/block_zero.py:361) and the numbers 0 (cells/block_leaves.py:582-583).

**Open.** Nothing.

## `IndexState.check_block0_kept` (lines 569-579)

An unknown of block 0 is *kept* if the elimination of block 0 leaves it for the last joint matrix. A plane datum of block 0 with number g and mode n > 0 has as partner the mode n of block n, never a mode of block 0. So it must be kept, with its real part 2g and its imaginary part 2g+1. This is also so if block n lies beyond the last block. If the test passes, then the kept list of block 0 has no repetition, and as a set it is {2g, 2g+1 : g a plane datum of block 0 with n > 0} together with the numbers of all columns. The order is not tested here. It is tested for the stored root at `assembly/final_system.py:379-381`. The test assumes that `pairs` (190-200) gives the partners and that `check_block0_head` (:377) has collected all column numbers; both are concluded in their sections. It changes nothing. A missing index of block 0 gives "not run", hence no PASS. Later tests use that all columns are kept (:669) and which data are kept (:1297-1299). **Used by.** `check_index`, by name (:1709, :1764); PASS is demanded at `count/assembly.py:144`. Also run with a planted fault, `checks/selftest_stage.py:2471`. **Open.** Nothing.

## `IndexState.check_block0_free` (lines 581-607)

**Assumes.**
- Each unknown of block 0 has its kind: 1 for an unknown of the skeleton, 4 for a multiplier, 5 for a column, 0 if it occurs in no leaf. *Test: `check_block0_interior` (:441-461).* The function also asks for the kinds 2 and 3. No line assigns them, so these terms are 0.
- Block 0 has no multiplier. *Test: `check_block0_ties` (:565-567): there is no pair of partners inside block 0, so a multiplier would make that test fail.* The same function sets the number of multipliers of the block, which is therefore 0 (:567).
- The number of leaves that contain each unknown is known. *`check_block0_head` (:379).*

**Concludes.** Outputs: the fields `free` and `slaved` of the state of block 0, and the entry `group0` of the report, which nobody reads. If the test passes, then:
1. The stored free number of each leaf is 0. (The test compares it with the number of multipliers of the leaf.)
2. The stage table has an entry for each unknown (more entries are not refused); for the unknowns the values are 0, 1 or 2. An unknown that occurs in a leaf and is not a column has stage 1. A column has stage 1 or 2.
3. `free` = 0, and the stored totals of free unknowns and of multipliers are 0.
4. `slaved` is the number of unknowns of the skeleton that occur in a leaf.

The elimination counts a pivot as free if its stage is not 1 (`elimination/block.py:144-149`). By 2 no pivot is free: a column can have stage 2, but by `check_block0_kept` columns are kept and are never pivots. The leaves write no multipliers, the number 0 and only stages 1 (`cells/block_zero.py:361, 379`, `cells/block_leaves.py:582-583`).

**Computes.** Counts of whole numbers. No rounding.

**Why.** The tested equalities, read with the kinds 2, 3 and 4 empty. Stage 0 goes with kind 3 and, outside the columns, stage 2 with kind 4. So stage 1 is left.

**Used by.** `check_index` (:1710, :1764). `free` is read at :680, :1563 and :1575, `slaved` at :1578. Planted fault: `checks/selftest_stage.py:2488`.

**Open.** Nothing.

## `IndexState.check_block0_columns` (lines 609-671)

A *column* is an unknown that belongs to no side of the mesh. There are the hold columns κ₁..κ_k, ζ₁..ζ_k, and the ports η. In block 0 the unknowns are real numbers. A real port has one column, a complex port has two, for the real and the imaginary part.

**Assumes.**
- `carried_ports(K)` is the exact list of ports that act on the cell K in block 0, in the order of the table of K. *Callee, `carried_ports` (142-159), see its conclusions.* The leaves are made with a separate text of the same rule, `cells/columns.py:201-251`.
- The hold modes, port modes, port tables and the set of real ports are those of the data. *Test: `check_harmonics` (293-356).*
- The names, kinds and numbers of the column groups are right and do not overlap. *Test: `check_columns` (1255-1265), which runs later in the same list.*

**Concludes.** Outputs: the fields `port_list` and `port_pos` of the state of block 0, which nobody reads. If the test passes, then:
1. The port names are different from each other. They are exactly the ports that some active cell carries in block 0. There is one real-part column for each port and one imaginary-part column for each complex port. The stored list of real ports is right.
2. Hold columns exist if and only if some cell has a hold mode in block 0. The options "holds" and "port families" are on if and only if the data have hold modes, or ports.
3. Each hold mode (n, l) of a cell has |n| ≤ J and 0 ≤ l ≤ the last block resolved on the cell. For l = 0 the mode (−n, 0) is there too. The same bounds hold for the port modes. Only a cell with shifts has ports, and its port table has no repetition.
4. The columns of each leaf are, in this order: all hold columns if one of the modes of the leaf is a hold mode; the real parts of the ports that the cell carries; the imaginary parts of those that are complex.
5. If signs are stored for a leaf, they are +1 on κ and −1 on all other columns.
6. If the places of its members are stored with a column group, they are right: the j-th column of the real parts belongs to the j-th port of the port list, the j-th column of the imaginary parts to the j-th complex port, and κ, ζ are numbered 0, 1, 2, ... in order (:640-641). They are always stored (`cells/block_zero.py:370-373`). `assembly/final_map.py:149-152` takes the name of each column from these places.
7. If a balance is stored, the kept list ends with the columns in increasing order, and the balance of a column is its sign times the number of leaves that contain it.

Signs and balance have no effect in the certified run. Nobody uses the signs, and the balance is accepted at `assembly/final_system.py:499-508` only with the factor 0.

**Computes.** Comparisons of sets and lists of whole numbers. No rounding.

**Why.** The items are the tested equalities. That the rule in `cells/columns.py:201-251` and `carried_ports` agree is tested by item 4, because the stored leaves come from the first and the wanted lists from the second. An error made in both would not be seen.

**Used by.** `check_index` (:1711, :1764). Item 4 is what the count of the columns and the joint matrix need: each leaf acts on the right columns. Item 6 is what `Identification._real_rows` needs to give the columns of block 0 the same names as those of the other blocks (`assembly/final_map.py:149-152`).

**Open.** Nothing.

## `IndexState.check_block0_tree` (lines 673-681)

The function calls `tree_pass` with the leaves, the elimination tree, the kept list and the stage table of block 0. As free unknowns it marks those of kind 3 or 4, and there are none. If the test passes, then the conclusion of `tree_pass` holds for block 0, and the number of free pivots is the number `free` of `check_block0_free`, which is 0. It assumes the fields `kind`, `leaves` and `free`, supplied by `check_block0_interior` (:461), `check_block0_head` (:374) and `check_block0_free` (:603). If one of these tests has failed, the outcome is not PASS anyway. A missing tree gives "not run", hence no PASS. **Used by.** `check_index` (:1712, :1764). **Open.** Nothing.

## `IndexState.tree_pass` (lines 683-694)

**Assumes.**
- `leaves` is the list of the leaves of one block, each with its list of unknowns; `kept` is the kept list; `tree` is the stored tree; `free` marks the free unknowns or is absent. *Caller: `check_block0_tree` (:680) and `check_block_trees` (:881), from the stored index of the block.*
- The numbers in `leaves` and `kept` are ≥ 0. (A negative number would be read as counted from the end, and `check_elimination_order` would not notice.) *Block 0: the leaf lists are compared with the wanted numbers in `check_block0_skeleton_ids` (:431) and `check_block0_columns` (:662), the columns are ≥ the number of data parts by `check_columns` (:1262), the kept list by `check_block0_kept`. Blocks l ≥ 1: `check_block_leaves`, item 4, and `check_last_front_inputs` (:1393-1395).*
- Nothing is assumed about `symbolic_fronts` (`elimination/symbolic.py:35-122`). Its result is a proposal, and `check_elimination_order` (:691) tests it.

**Concludes.** Outputs: the returned number, and the entry "tree" + name of the report with the number of fronts, the largest order of a front and the number of free pivots. If the function returns, then `check_elimination_order` has passed for the recomputed fronts:
1. No leaf names an unknown twice. Each unknown that occurs in a leaf is either kept or eliminated exactly once, and each kept unknown occurs in a leaf.
2. An unknown is eliminated only in a front that has already received all leaves that contain it.
3. Each leaf is used once, each front but the last is used once, and the last front leaves exactly the kept unknowns, in the order of the list `kept`. So row j of the stored root belongs to the j-th kept unknown.
4. The returned number is the number of eliminated unknowns that are marked free. It is 0 if `free` is absent.

The option `small` is never stored (`assembly/index_layout.py:326-329`), so the default of `symbolic_fronts` is used, as in the run.

*Not concluded:* that the elimination on the card used these fronts. It calls the same function without random choices, with the leaves, tree, kept list and stage table that are then stored (`count/tree_stage.py:185, 193-197, 323`, `elimination/block.py:206`). This belongs to the sections of these functions. If a block is made in several parts, each part uses the list of leaves of its own unit; these lists are equal, see `check_block_leaves`. In addition `check_elimination_counts` (1561-1562) compares the number of fronts and the largest order with those of the run.

**Computes.** Whole numbers only.

**Why.** Items 1 to 4 are the conclusion of `check_elimination_order` (1616-1675).

**Used by.** `check_block0_tree` (:680) and `check_block_trees` (:881). The report is read at :1560-1562 and at `checks/clauses.py:817-821`.

**Open.** Nothing.

## `IndexState.check_blocks_complete` (lines 698-706)

If the test passes, then there is an index for each block l = 1, ..., l* and for no other l > 0. It compares the set of the stored block numbers with {1, ..., l*}. A number outside this set is a failure. A missing number gives "not run", hence no PASS. It assumes nothing and changes nothing. The same set is demanded before, together with block 0, at `count/assembly.py:125`. **Used by.** `check_index` (:1713, :1764); `check_keys` (:1288) and `check_elimination_counts` (:1555), which stop with "not run" if a block is missing. Planted fault: `checks/selftest_stage.py:2492`. **Open.** Nothing.

## `IndexState.check_block_options` (lines 708-781)

Each block l has its own list of options. The constant c may be raised by δ_l in the blocks up to a last block λ_l. The number δ_l is an exact fraction.

**Assumes.**
- The stored options are those with which the leaves of the block were formed. *Caller: `BlockRange.index` (`cells/block_leaves.py:569, 583, 600`) stores the options of the setup, `block_layout` (`assembly/index_layout.py:108-128`) copies them. All blocks of a unit are formed with the options of its first block (`count/leaf_stage.py:79`), and these are the ones that are stored. If several units make one block, the options of the first unit are kept (`cells/block_leaves.py:604-614`).* The leaves of the other units are compared with them only through their books: the raise, exactly (:1074); the row weights, only as a text with six digits (:1074); reach and band option where the block has ports, and the far rule (:992-995).
- The nominal τ, its upper limit and the number l_b with the hold terms are those of the data. *Caller: `_common` (`count/assembly.py:86-96`).*
- `carried_ports` as in `check_block0_columns`. *Callee (142-159).*

**Concludes.** Outputs: the fields `dc_ok`, `row_weights_ok`, `tau_top`, `par`, `has_ports`, `l_b` and `reach`, and entries of the report. If the test passes, then:
1. For every block l: 0 ≤ δ_l < c, where c is the constant of block 0, and 0 ≤ λ_l < l*; if δ_l = 0 the pair counts as (0, 0). The report contains the largest δ_l, the values δ_l of the blocks with δ_l ≠ 0 and l ≤ λ_l, and the largest such l. `dc_ok(l, x)` says whether x is the pair of block l.
2. The row weights of each block are ≥ 0 and are sorted by their first number. `row_weights_ok(l, x)` says whether x is the text of block l. The text has six significant digits (`assembly/index_layout.py:123`), so equal texts do not show equal weights. The weights τ that the leaves used stand in the books as exact doubles, and `check_summaries_tau` compares these (:1077-1078).
3. `tau_top` is the largest of the nominal τ and all row weights in these texts, and it is ≤ the limit τ of the theorem. A weight can be a little larger than its text. This does no harm: the τ in the books are compared with `tau_top` exactly (:1078).
4. `has_ports[l]` is true for l = 0, and for l ≥ 1 if and only if some active cell carries a port in block l. All blocks with ports have the port reach and the band option of block 0. The rule for far blocks is that of block 0, or it has no effect in block l. It is used only if the band option is off.
5. `l_b` is the whole part of the number l_b of the budgets, and it is ≥ every l of a hold mode. Each cell with hold modes has its three hold terms. `reach` is `l_b` plus twice the largest shift. The report contains `l_b` and the largest of all l and |l − n| over the hold modes (n, l).
6. The option "budgets" is the same in all blocks. It is always on (`count/assembly.py:99-101`), so the branch at 773-774 is never taken.

*Not concluded:* that c, w₀, η_floor or τ of the other blocks are those of block 0. What supplies this:
- c, w₀ and θ: each unit stops unless they are those of the mode rule (`cells/leaf_setup.py:175-178`).
- c, w₀, θ, η_floor and most other options of the form: a key of 64 bits of the options listed at `cells/block_leaves.py:467-469` (made at `cells/block_leaves.py:570`; the raise, the row weights, the port rules, the cap of the lengths and the rule for far closings are not in it), compared at `count/assembly.py:145-147`. If several units make one block, only the key of the first unit is compared. No test of this file uses η_floor in the run (see `check_summaries_closed`).
- τ: the values in the books are compared in `check_summaries_tau` (:1076-1078).
- `count/count.py:98-118` compares the option file, block by block. It does not read the options stored with the leaves.

**Computes.** Fractions and whole numbers. No rounding. A number that is not finite cannot become a fraction; this stops the test, which then counts as failed.

**Why.** The items are the tested relations.

**Used by.** `check_index` (:1714, :1764). The fields are read at :138-140, :992-995, :1019, :1032, :1071-1078, :1205, :1216-1231. The report is read at `count/count.py:75, 252-254, 266-267` and then in `final.py:223-230, 247-250`. Planted fault: `checks/selftest_stage.py:2493`.

**Open.** Nothing.

## `IndexState.check_block_leaves` (lines 783-845)

Block l ≥ 1 has n data, numbered 0 to n−1, and columns numbered from n on. An *active* cell K is one on which block l is resolved. A coupled cell has one leaf, with name "C", for all its modes −J..J. Any other cell has one leaf for each mode.

**Assumes.**
- For each active cell K and mode j the list of its data is right. *Test: `check_skeleton_cells` (246-255).*
- `carried_ports(K, l)` gives the ports, with signs, that act on K in block l. *Callee (142-159).*
- The hold modes, the port names and the set of real ports are those of the data. *Test: `check_harmonics` (293-356).*

**Concludes.** Output: the field `hold_sizes`, the set of the numbers k of hold columns that occur. If the test passes, then for every block l ≥ 1:
1. The number of data, the degree q and the boxes of the cells are those of the skeleton and of the cell list.
2. The columns are different from each other. The hold columns are κ₁..κ_k, ζ₁..ζ_k in this order, and k > 0 if and only if an active cell has a hold mode in block l. All other columns are pairs (port, sign ±1), marked real if and only if the port is real. These pairs are exactly those that some active cell carries.
3. The leaves are exactly the following, each once: (K, "C") for each active coupled cell, and (K, j), |j| ≤ J, for each other active cell.
4. The unknowns of a leaf are, in this order: the data of its modes, for a coupled cell j = −J, ..., J; all hold columns if the leaf has a hold mode in block l; the pairs that K carries.

If there is no block l ≥ 1 because l* = 0, nothing is tested and nothing is needed. If l* ≥ 1 and no block is given, the outcome is "not run". A single missing block is found by `check_blocks_complete`.

*Not concluded:* that the rows of the stored matrix of a leaf stand in the order of 4. This belongs to the functions that make the leaf (`cells/block_leaves.py:586-601`, `cells/columns.py:272-298`). If several units made the leaves of one block, the index has the list of the first unit (`cells/block_leaves.py:604-614`). *Caller: `index_of_block`, conclusion 4 (`count/tree_stage.md`): in an accepted run all units of the block have the same list.* One step of its argument uses the test :1216-1217 of this file. That is no circle: this test reads only numbers of folders, not the lists of leaves.

**Computes.** Comparisons of lists of whole numbers and names.

**Why.** For 3: the names are all different and all allowed, and their number is the number of allowed names (:843). For 4: let m be the number of entries < n of a leaf. The entries after the first m are compared with the wanted columns, and these are all ≥ n, because by 2 each carried pair has a column. So the first m entries are exactly the entries < n, and they are compared with the data of the modes.

**Used by.** `check_index` (:1715, :1764). `hold_sizes` is read at :1267. Item 3 is needed where the sum over the leaves is read as the sum over all cells and modes. Planted fault: `checks/selftest_stage.py:2468`.

**Open.** Nothing.

## `IndexState.check_block_kept` (lines 847-860)

If the test passes, then for each block l ≥ 1 the kept list has no repetition, its entries below n are plane data, and its other entries are exactly all columns. Here n is the number of data of the block. It assumes that the mark "on the plane" is right, supplied by `check_skeleton_cells` (267-271). It does not say that *all* plane data are kept, and a negative number would be read by Python as counted from the end. Both gaps are closed by `check_last_front_inputs` (1393-1395), which demands that the kept list is the complete list of plane data followed by all columns, in order. The same is demanded for the stored roots at `assembly/final_system.py:386-390`. The function changes nothing. **Used by.** `check_index` (:1716, :1764). Planted fault: `checks/selftest_stage.py:2494`. **Open.** Nothing.

## `IndexState.check_block_trees` (lines 862-884)

If the test passes, then the conclusion of `tree_pass` holds for every block l ≥ 1, with no unknown marked free, and the report has the entry of `tree_pass` for each block. To save time, blocks with the same key are tested once. The key consists of the text of the tree, the kept list, the names of the leaves and their lists of unknowns (and the level of the skeleton). `tree_pass` depends on nothing else, so equal keys give equal results. The lists of unknowns are joined as bytes, 8 for each number, with one mark after each leaf. Two different families of lists with the same names can give the same bytes only if some number in them is at least 124·2⁵⁶. Reason: read both families from the left. Where they first differ, a mark (byte 124) of one family, A, stands where a number of the other, B, begins. From there A is one mark ahead. Both have the same number of marks, so at some point the lead goes back from one to zero. There a mark of B falls on the last, highest byte of a number of A. No such unknown exists, since by `check_block_leaves` every number is below the number of data plus the number of columns of the block, and both are lists in memory. The function assumes that the stored trees and leaves are those of the run, as in `tree_pass`. A missing block or tree gives "not run", hence no PASS. **Used by.** `check_index` (:1717, :1764); the report is read at :1560-1562. **Open.** Nothing.

## `IndexState.check_summaries_complete` (lines 892-903)

The job that makes the matrix of a cell K in block l also stores a *book*: a list of the modes, shares, bounds and constants that it used. The next tests read the books, not the matrices. As before, l_max(K) is the last block that is resolved on K.

**Assumes.**
- **(B)** The book of (K, l) states what was used for the stored matrix of (K, l). *Callers, from the leaf to this file:*
  - *Written.* `free_data_table` and `share_summary` (`cells/leaf_data.md`): the numbers in the book are those in the matrix. `CellLeaves.run.summary` (`cells/block_leaves.md`): the same for the whole record, with the exceptions named below. Block 0: the same `free_data_table`, called after the matrices are made (`cells/block_zero.py:425-426`), and for the whole record `RealBlockZero.complex_leaves`, conclusion 6 (`cells/block_zero.md`): (a) the book, (b) the digests of the closing matrices and of K_0, (c) the degree and the data key belong to the matrices that are returned. If two rows share the label of a closing matrix, one digest is kept, and it speaks for both (`closing_inverse`, conclusion 5, `cells/band_closing.md`).
  - *Carried.* `_run_cells`, `leaves_of_blocks`, `BlockRange.index` 3 and `merge_indexes` (`cells/block_leaves.md`), `typed` and `untyped` (`driver/store.md`), `index_of_block` and `run` 4 (`count/tree_stage.md`), `_blocks` (`count/assembly.md`), `index_of_run` 3 (`assembly/index_layout.md`): the entry (K, l) here is the unchanged record of the cell K in block l, with new names.
  - *One computation.* If a leaf is computed twice, record and matrix can come from two computations. This does not occur on the data at hand; see assumption 2 of `check_summaries_K0`.

  No test compares a book with a matrix, so (B) rests on these contracts alone. What the source shows:
  - For l ≥ 1 one object gives the modes, the band modes, the shares and the book (`cells/block_leaves.py:240-248`). One matrix can serve a class of blocks. It is formed with the numbers of the first block of the class. For the modes of the other blocks and the band modes six kinds of numbers are lowered to the least of the class, and so are the shares (`cells/block_leaves.py:131-150, 321-337`). Each block of the class gets its own book (`cells/block_leaves.py:345-355`), so a booked share can be larger than the one in the matrix, never smaller. Blocks are in one class only if the numbers of their own modes agree, except the frequency and three others, and the closing keys, the options and the neighbour blocks (`class_key`, `cells/block_leaves.py:105-128`). That this is enough follows from the list "What the form reads" in the contract of `cell_form` (`cells/cell_form.md`). Two readers compared it with the key; no test would see a gap. So the matrix lies below the one that the book describes, and this is all that the sum of the leaves needs.
  - For block 0 one object (`cells/block_zero.py:391`) gives the modes, the band modes, the shares and the book (`cells/block_zero.py:398-404, 426`). No matrix is shared with another block, so nothing is lowered to the least of a class. The digests are made from the matrices that these forms used (`cells/block_zero.py:404, 424-425`).
  - The book is stored exactly and read back (`count/leaf_stage.py:92`, `count/tree_stage.py:81, 323`, `count/assembly.py:43`, `driver/store.py:420-459`). Then its entries are renamed (`assembly/index_layout.py:41-77, 101-105, 151-159, 259-276`).
  - A cell that failed has no matrix and no book; `count/leaf_stage.py:87` demands that none failed.

**Concludes.** The function changes nothing. If the test passes, then there is exactly one entry, with a book, for each cell K and each l = 0, ..., l_max(K), and no other entry. The number of negative directions inside the leaves of block 0 is reported as 0.

**Computes.** Counting.

**Why.** All entries (K, l) are allowed ones, and their number is the number of allowed ones. Two entries for the same (K, l) from two units are refused before: `count/leaf_stage.py:107-110` tests that the lists of cells of one block are disjoint. (`cells/block_leaves.py:610` alone is not enough; it compares each later unit only with the first one.) Inside one unit a second entry would replace the first (`cells/block_leaves.py:927`). When this could happen is treated with `check_summaries_K0`.

**Used by.** `check_index` (:1718, :1764). The following tests of this file and `check_summaries_tau` and the later ones read the entries. Planted fault: `checks/selftest_stage.py:2495`.

**Open.** Nothing.

## `IndexState.check_summaries_harmonics` (lines 905-921)

H_K is the set of the harmonics (a, d) of the flow on the cell K, and S_K the set of its shifts, that is, of the d ≠ 0 that occur in H_K. If the test passes, then the book of each (K, l) names the block l, exactly the harmonics H_K without repetition, the shifts S_K, the right J, the right last block l_max(K), and as neighbour blocks exactly the l + d with d = 0 or d in S_K and |l + d| ≤ l_max(K). The flag for joint blocks is 0. So no harmonic and no neighbour block was left out. It assumes (B) of `check_summaries_complete`, and H_K, S_K, J, l_max(K), supplied by `check_harmonics` (278-286) and `IndexState.__init__` (:84). The last block is always in the book (`cells/leaf_data.py:454`), so the default value is never used. It changes nothing. Missing books give "not run". **Used by.** `check_index` (:1719, :1764); the tests of the shares and of the closed shifts use the neighbour blocks (:977, :1008). Planted fault: `checks/selftest_stage.py:2496`. **Open.** Nothing.

## `IndexState.check_summaries_Q` (lines 923-934)

Q is the polynomial degree used on a cell. If the test passes, then each cell has one Q: that of the table of the setup (`count/assembly.py:96`), of the skeleton, and of the entry and the book of every block. It assumes (B), and that the skeleton lists its cells in the order of `mesh_cells` with one entry for each cell, supplied by `assembly/skeleton_data.py:99-136` and tested in part by `check_skeleton_cells` (230-241). It changes nothing. Missing entries or a missing table give "not run". **Used by.** `check_index` (:1720, :1764). Planted fault: `checks/selftest_stage.py:2498`. **Open.** Nothing.

## `IndexState.check_summaries_data_key` (lines 936-946)

**Assumes.**
- (B): the book states what was used for the matrix. *Callers: see `check_summaries_complete`.*
- The *data key* of (K, l) is made from the text of: the field constants, the suprema for each shift, the numbers of the classes, the last block, the shares, the length ℓ, the row factor, J, Q, and the numbers of the error bounds without those of the hold columns. *Caller: `CellBlock.tag` (`cells/leaf_data.py:411-415`; its contract is in `cells/leaf_data.md`).* **It does not contain everything that must agree between the blocks.** Missing are the box, θ_B, the factors β and υ₀ of the mode rule, the lengths η, m, q, the weights, and the numbers of the hold columns. *Other suppliers, named in `tag`:* θ_B is an option that all runs share (`count/count.py:108`); η is compared at :1044-1047, the numbers of the hold columns at :1226-1229 up to the reach of the holds; the others come from the same data files. The weights are also compared at :1170-1186. The key is the first 16 hexadecimal digits, that is 64 bits, of the BLAKE2b hash of this text (`cells/leaf_data.py:31-33`). The text of a double determines the double.
- For the last sentence of the conclusion: equal data in all blocks. *Not* from equal keys, but from the way they are made. *Caller: `CellBlock.tag` (`cells/leaf_data.md`): all blocks compute them with the same function from the same files and from options that all runs share (`count/count.py:108`).* That a function gives the same doubles in two processes: for roots and `math.hypot` *specification*, `Assumptions.md`, section 8, L10. The constants also contain powers with a real exponent; for them: *Fact of the certified run: one container image, so one C library, and all machines have the same model of processor, with FMA and AVX2; for another run look at it again* (`Assumptions.md`, section 8, L10; [Sources.md](../Common/Sources.md#l10)). No line tests it.

**Concludes.** The function changes nothing. If the test passes, then for each cell K the key is the same in all blocks 0 ≤ l ≤ l_max(K), and so is ℓ, and ℓ > 0. A length that is not a number fails the comparison ℓ > 0; an infinite one cannot be stored (`driver/store.py:436-438`). With the third assumption: all blocks of K were formed with the same constants of the key. For this the test of the keys is an extra check. About the constants that are not in the key this test says nothing; see their suppliers above.

**Computes.** Comparisons.

**Why.** All blocks are compared with the first one. If two units gave different bits, the keys would differ and the run would stop, except if the two texts have the same 64 bits; for a random function the chance is 2⁻⁶⁴ for each pair. So a wrong pass needs both accidents.

**Used by.** `check_index` (:1721, :1764). The form of a cell is a sum over its blocks with one set of constants. The shares are also compared directly (:964), and so are the lengths η and the closing terms (:1046-1053), which are not in the key. Planted fault: `checks/selftest_stage.py:2499`.

**Open.** Nothing.

## `IndexState.check_summaries_shares` (lines 948-997)

A *source* is a mode (n, g): mode n in block g. The field couples it to the blocks g + d. The price of a source must be split between these blocks, with positive shares whose sum is at most 1. Each block is computed in its own job, so the shares must agree between the jobs.

Notation: H = H_K, S = S_K, m = l_max(K). The cell has an own share p₀ and a share p_d for each d in S. A source (n, g) is *seen* from the shifts V(n, g) = {d : there is a with (a, d) in H and |n + a| ≤ J, and |g + d| ≤ m}. The defined share of block g + d is σ_d(n, g) = p_d / Σ_{e in V(n,g)} p_e for d in V(n, g).

**Assumes.**
- (B): the book states what was used for the matrix. *Callers: see `check_summaries_complete`.*
- H = −H, (0, 0) is in H, and S is the set of the shifts of H. *Test: `check_harmonics` (:283-285, :327).*
- `band(K, l)` is the set of the band modes. *Callee (165-180).*
- The neighbour blocks in the book are right. *Test: `check_summaries_harmonics` (:916-917).*

**Concludes.** The function changes nothing. If the test passes, then for each cell K with shifts:
1. p₀ > 0, p_d = p_(−d) > 0, p₀ + Σ p_d ≤ 1, and these numbers are the same in all blocks. This item holds for all cells.
2. The sources with shares in the book of (K, l) are exactly the band modes of (K, l) and the modes (n, g) with |n| ≤ J and g a neighbour block of l, l included.
3. The booked shares of each such source are exactly σ_d(n, g), d in V(n, g).
4. So the shares of a source are positive, are the same in all jobs, and their sum over all blocks that see it is exactly 1.
5. The band port coefficient of a source and a block g is the share of block l, minus 1 if g = l. Coefficients are given exactly for the booked port parts. In the certified run there are none, because the band option is off in all blocks (`checks/mode_rule.py:65`).
6. In a block with ports, the port reach and the band option in the book are those of block 0. The far rule is that of block 0 or has no effect.

A cell without shifts couples no two blocks. It has no list of shares, and its leaves use the share 1 (`cells/leaf_data.py:95`, `cells/cell_form.py:1396-1397`). If the lists are missing for a cell with shifts, the outcome is "not run"; this does not occur (`cells/leaf_data.py:442`). There are no books for blocks l < 0. Block −l is the mirror image of block l, and H = −H gives σ_(−d)(−n, −g) = σ_d(n, g).

If one matrix serves several blocks, it is formed with the least share of the class, which is at most the booked one (`cells/block_leaves.py:146-149`). Then the sum of the used shares is ≤ 1, which is what the form needs. A part that is common to several matrices takes the least positive share (`cells/block_leaves.py:169-173`). That this is allowed belongs to the section of `common_part`.

**Computes.** Exact fractions. The books contain the shares as texts of fractions. No rounding.

**Why.** Items 1, 2, 3, 5 and 6 are the tested relations. For 4: V(n, g) is not empty. If |n| ≤ J and |g| ≤ m, it contains 0, since (0, 0) is in H. A band mode of (K, l) is (n₀ − a, l − d) with |n₀| ≤ J and (a, d) in H, so its set V contains d. All p are positive, so the σ_d are defined, positive, and have the sum 1. They depend only on K, n and g, not on the job.

**Used by.** `check_index` (:1722, :1764). The inequality for the terms that a source shares between blocks needs item 4; the shares enter the matrix at `cells/cell_form.py:1394-1398`. Planted fault: `checks/selftest_stage.py:2459`.

**Open.** Nothing.

## `IndexState.check_summaries_closed` (lines 999-1054)

The potential part of the coupling between two blocks l and l + d is bounded by terms y₀|ω|² + y₁|s|² + y₂|v|² that each block pays alone. Here ω, s and v are the vorticity, the gradient and the velocity of a mode. This test says that the y are large enough and that both blocks use the same lengths.

Notation: D_l = {d in S_K : |l + d| ≤ l_max(K)}. From the book of (K, l): numbers A_d and G_d for |d|, lengths η_d, weights β_d, and y₀, y₁, y₂.

**Assumes.**
- (B): the book states what was used for the matrix. *Callers: see `check_summaries_complete`.*
- A_d and G_d are upper bounds on the cell of the operator norms of the two matrix fields formed by all harmonics (a, d), and also by all harmonics (a, −d). *Callee: `CellSuprema.sup_complex` (`cells/suprema.py:256-269`), called at `cells/leaf_data.py:60`; its conclusion says it for d and −d.*
- l_max(K) and S_K are right. *Test: `check_harmonics` (:284-285); `IndexState.__init__` (:84).*

**Concludes.** The function changes nothing. If the test passes, then for each cell K with shifts and each l = 0, ..., l_max(K):
1. The book lists the closed shifts of l and of each neighbour block g, and they are D_l and D_g.
2. β_d > 0 and η_d > 0 for d in D_l. In the certified run all β_d are 1 (`cells/leaf_data.py:443`).
3. y₀, y₁, y₂ ≥ 0, and with sums over d in D_l:
   y₀ ≥ Σ β_d A_d, y₁ ≥ (3/√8) Σ β_d G_d η_d, y₂ ≥ (3/√8) Σ β_d G_d/η_d.
4. The length of the pair (l, l + d) is the same in the job of l and in the job of l + d, and the same for the pair (−l, −l − d). The weight of the pair (l + d, l) is 1/β_d.
5. The book has closing coefficients for exactly the pairs (l, l + d) and (l + d, l), d in D_l, where a pair and its negative count as one. Two jobs that name the same pair have the same coefficients.

The lengths are always in the book (`cells/leaf_data.py:462`), so the branch at 1029-1030 with one fixed length is never taken. For a cell without shifts there is nothing to test. Missing entries give "not run".

*What the y in the matrix are.* A leaf uses only the y of its own block (`cells/cell_form.py:551-553, 584-593`), and l ≥ 0. If the ports do not split the shifts into near and far ones, these are the booked y. If they do, the leaf uses the larger sums of `yg_split` and tests them itself in exact fractions (`cells/leaf_data.py:147-178`, demanded at `cells/leaf_data.py:155`).

**Computes.** Exact fractions of the stored doubles. The root is avoided: 8y₁² ≥ 9(Σ β_d G_d η_d)² is tested, and the same for y₂. A number that is not finite stops the test, which then counts as failed.

**Why.** Items 1, 2, 4 and 5 are the tested relations. For 3: from 8y² ≥ 9T² and y ≥ 0 follows y ≥ (3/√8)|T| ≥ (3/√8)T.

**Used by.** `check_index` (:1723, :1764). Items 3 and 4 are the assumptions of the inequality for the coupling between blocks: each of the two blocks pays its side of the price of the pair (l, l + d), with the same η on both sides. Item 5 says that both jobs start from the same coefficients for a closing matrix; that the matrices are equal is tested in `check_summaries_closings`. Planted faults: `checks/selftest_stage.py:2457, 2509`.

**Open.** Nothing.

## `IndexState.check_summaries_band` (lines 1056-1064)

A *band mode* of (K, l) is a mode outside |n| ≤ J that the field couples to a mode of the leaf. If the test passes, then the band modes in the book of (K, l) have no repetition, and they are exactly {(n − a, l − d) : |n| ≤ J, (a, d) in H_K, |n − a| > J, |l − d| ≤ l_max(K)}. So no band mode in a resolved block was forgotten, and none lies beyond the last resolved block. It assumes (B) of `check_summaries_complete` (suppliers there): the booked list is the one that is handed to the cell form (`cells/block_leaves.py:244-248`, `cells/block_zero.py:398-404, 425-426`). It assumes that `band` (165-180) gives this set. The other branch of `band` is not taken, since a mode rule is always given (`count/assembly.py:95`). The function changes nothing. Missing books give "not run". **Used by.** `check_index` (:1724, :1764). The tests of the shares (:977) and of the port parts (1201-1207) use the same set. Planted fault: `checks/selftest_stage.py:2461`. **Open.** Nothing.

## `IndexState.check_summaries_tau` (lines 1066-1084)

Words used here and in the next six sections. A *leaf* is a pair (K, l): a cell K and a block 0 <= l <= L(K), where L(K) is the last resolved block of K. Its *book* is a table that the leaf writes about itself: which modes, weights and constants it used. The *neighbour blocks* of (K, l) are the numbers g = l + d with |g| <= L(K), where d is 0 or a shift of K. H(K) is the set of harmonics (a, d) of K, J = J(K). The *representative* of a mode (n, g) is the one of (n, g), (-n, -g) with g > 0, or g = 0 and n >= 0.

**Assumes.**
1. (B) of `check_summaries_complete`: the book of (K, l) states what was used for the stored matrix of (K, l). *callers*: named there. No line of this file compares a book with a matrix.
2. There is a book for every leaf and for nothing else. *test*: `check_summaries_complete` (:892-903). The neighbour blocks, J and H(K) in the book are those of the list of cells. *test*: `check_summaries_harmonics` (:905-921). If one of these fails, the outcome of `check_index` is not PASS.
3. The functions `dc_ok` and `row_weights_ok` compare with the options of the block, and `tau_top` is the largest row weight allowed. *test*: `check_block_options` (:725, :744, :742). If that test failed before it made them, the fields are missing, this test raises an error and counts as failed. If it failed later, the fields exist, but the outcome of `check_index` is FAIL all the same.
4. The factor t(K) (`tau_factor`) is the number of the list of cells. *caller*: count/assembly.py:143. t(K) = 0 raises an error here. 0 < t(K) <= 1 is tested later, count/count.py:143.

**Concludes.** Outputs: the return value (None, or "input missing" if a book is missing); the field `tau_table`; `info["tau_max"]` (the number `tau_top`, for the record only); `info["tau_envelope"]`, a list of l_star + 1 fractions written as text p/q. If the call returns None:
- The leaf used the raise of c that the stored options of block l give, exactly. The text of its table of row weights is the one of these options. This text has only 6 digits (assembly/index_layout.py:123, cells/leaf_data.py:468), so equal texts do not show equal weights. If several units made the block, the stored options are those of the first unit, and this comparison is the only one for the others.
- For each neighbour block g the book gives a number tau(K, l, g) with 0 < tau <= `tau_top`, and this number depends only on K and |g|: call it tau(K, |g|). This compares the doubles that the leaves used, exactly. So all leaves of a cell use the same weight for the same |g|, also if their options differ in a digit that the text does not show.
- For h = 0, ..., l_star the entry h of the envelope is E(h) = max over K of tau(K, h) / t(K), exactly. Hence tau(K, h) <= E(h) t(K) for each cell K that has h as a neighbour block.

NaN and infinity: both make the conversion to a fraction raise an error, and the test counts as failed. They cannot occur in a stored book either (driver/store.py:436-438). If no leaf has the neighbour block h, the list cannot be formed and the test fails.

**Computes.** Fractions of doubles and their quotients, compared exactly. No rounding.

**Why.** The first leaf that names (K, |g|) stores its number, every later one is compared with it. So all are equal. E(h) is a maximum over all stored numbers.

**Used by.** `check_index` (:1764, through the list :1725). The envelope is read by `tau_rows_in_envelope` (count/count.py:136-143, called at :234), which needs exactly the last inequality: it tests 0 < E(h) <= tau_rows[h], so tau(K, h) <= tau_rows[h] t(K). `tau_table` is read by nobody.

**Open.** Nothing.

## `IndexState.check_summaries_K0` (lines 1086-1110)

K_0(n, g) is the matrix by which a leaf changes the low part of the unknowns of the mode (n, g). A *port* is an unknown column shared by several leaves. If a port acts on a mode, all leaves of K that see it must have made the change with the same K_0. Otherwise the forms of the leaves are written in different unknowns, and their sum has no meaning.

**Assumes.**
1. (B) of `check_summaries_complete`, for the book and for the table of digests beside it. *callers*: named there. The digest is made from the matrix used (cells/cell_form.py:384-389, 78-86; cells/block_leaves.py:338; cells/block_zero.py:424). *caller*: `equality_keys_of_matrices` and `CellLeaves.run.summary`; their sections say so.
2. The record of a leaf and its stored matrix come from the same computation. *caller*: `CellLeaves.run`, conclusion (g), and `_run_cells` (cells/block_leaves.md), if no leaf is computed twice. No line tests that. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).* A leaf can be computed twice in two ways. The option `lsp` cuts the blocks of a large cell into tasks, and nothing tests that the cuts do not decrease (cells/leaf_setup.py:122-124, cells/block_leaves.py:514-527); with cuts "10,5" the blocks 5 to 9 are computed twice. Or a list in `leaf_ranges.json` names a cell twice: data/read.py:910-919 does not test it, `check_cover` (count/leaf_stage.py:107-109) compares sets, and cells/block_leaves.py:895 keeps the repetition. Then the record that stays (cells/block_leaves.py:927) can belong to one computation and the file that stays (:880) to the other, and the digest compared here is not that of the matrix in the file. This matters only if the two computations differ in a bit. Writes that overlap in time stop the run, since the second renaming at :880 finds no file (`task_list`, `cells/block_leaves.md`). So a wrong pair needs a second write that begins after the first renaming, and records that arrive in the other order. *On this data no leaf is computed twice:* no list names a cell twice, and the cuts 3, 9, 18 increase (read in the data files; N27).
3. Equal digests mean equal matrices. The digest is the first 16 hexadecimal digits, 64 bits, of SHA-256 of the entries (`equality_key`, cells/band_closing.py:14-16). Two different matrices with equal digest would pass, and no other test compares them. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).*
4. The tables of the modes with ports, `port_modes[K]` (representatives) and `w_modes[K]`, are those of the port data. *test*: `check_harmonics` (:273-358). The reach of the ports is one rule for all blocks. *test*: `check_block_options` (:756-760).

**Concludes.** Output: the return value. If it is None:
- A leaf that splits the unknowns inside a cell differently (option `split_xy`) has l >= 1 and carries no port.
- Let (n, g) be a mode whose representative is in `port_modes[K]`. All digests that leaves of K record for (n, g) or (-n, -g) are equal. The digest for a mode that is not a representative is made from the complex conjugate (cells/cell_form.py:386-388), so equality means K_0(-n, -g) = conj K_0(n, g).
- For each leaf (K, l), each neighbour block g within the reach of the ports from l, and each mode (n, g) that the port data mark as changed by K_0 (`w_modes`), the leaf recorded a digest. So no comparison is left out.

If a digest is missing, the result is "input missing" and the outcome is not PASS. An entry without a table would be passed over (:1097). This occurs only for block 0, and its tables come in through a second list (assembly/index_layout.py:269-275, here :1096).

**Computes.** Comparison of texts of 16 digits. No rounding. It is not assumed that two computations of the same matrix give the same bits: if they do not, the test fails and the run stops.

**Why.** First stored, then compared, as for tau.

**Used by.** `check_index` (:1764, list :1726). The equality of the matrices is used wherever the forms of the leaves with ports are added: elimination/block.py (sum of the leaves of a block) and assembly/final_system.py:577-579 (sum of the blocks).

**Open.** Nothing.

## `IndexState.check_summaries_closings` (lines 1112-1148)

A leaf (K, l) contains square terms with a *closing matrix* M(n; p, r): n is a mode number, p the block of the row, r the block of the source, p different from r. The coupling 2 Re u* v between a row u of block p and a term v from block r is bounded below by -u* M u - v* M^-1 v, with M positive definite. The leaf (K, p) contains the first term, the leaf (K, r) the second. The bound holds for every such M, but both leaves must have used the same one.

**Assumes.**
1. (B) of `check_summaries_complete` (*callers*: named there); and the record and the stored matrix come from the same computation (assumption 2 of `IndexState.check_summaries_K0`, taken for granted there).
2. Each digest in the record is a text made from the matrix used. *caller*: `equality_keys_of_matrices` (page `cells/cell_form.md`) and `closing_inverse`, conclusions 3 and 4 (`cells/band_closing.md`). A record keeps one digest for each name, the one written last. So it speaks for all uses of the name only if they use one matrix; that they do is shown under Why. This test would accept two entries without digest as equal. `closing_inverse` could keep such an entry only if it was called without a record (cells/band_closing.py:340-341). The one form made without a record is the common part (cells/cell_form.py:1479-1480), and it forms no closing matrix (cells/cell_form.py:1128, 1134-1136, 1142-1154).
3. Equal digests mean equal matrices. Only 64 bits are compared (cells/band_closing.py:14-16); two different matrices with equal digest would pass, and no other test compares them. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).*
4. H(K), the shifts, J and L(K) are those of the cell. *test*: `check_summaries_harmonics` (:905-921).

**Concludes.** Output: the return value. If it is None:
- All leaves use one rule for the names of the closing matrices. In the run this is rule 2 (cells/leaf_data.py:454): M is named by (n, p, r) with (r, p) > (0, 0) in the order of pairs. A leaf that needs (n, p, r) with (r, p) < (0, 0) uses the complex conjugate of M(-n; -p, -r) (cells/band_closing.py:312-319, 342).
- For each leaf (K, l), each n with |n| <= J and each harmonic (a, d) with d not 0 and |n - a| <= J: the record contains (n, l, l - d) if |l - d| <= L(K), and (n, l + d, l) if |l + d| <= L(K), under its name.
- If two leaves of K record the same name, they record the same digest.

The rules other than 2 (branches :1140-1141 and :1146-1147) do not occur in the run, because cells/leaf_data.py:454 writes the constant 2.

**Computes.** The set of names in whole numbers, and comparison of texts. No rounding.

**Why.** The three conclusions are what the lines test. :1142 compares the rule of each leaf with that of the first; in the run it is 2. :1128-1134 form the list of the second conclusion, :1138 writes it with the names of rule 2, and :1140 demands that the record has all of them. (A name (0, 0) for (r, p) does not occur, since p and r differ. For (r, p) < (0, 0) the three opposite numbers have (−r, −p) > (0, 0). So exactly one of (n; p, r), (−n; −p, −r) is a name, and :1139 lets no other label pass.) :1144 stores the first digest of a name and compares every later one with it.
What the user needs is more: *every closing matrix that stands in a leaf of K was the same matrix wherever it was used.* This takes three steps.

*Step 1. The closing matrices in the leaf (K, L) are exactly those of the list for l = L.* All modes (n, g) of the leaf have |n| ≤ J and |g| ≤ L(K) (cells/leaf_data.py:93; cells/block_leaves.py:240-248, cells/block_zero.py:400-401; there are no extra modes, `CellBlock.__init__`, `cells/leaf_data.md`). In block 0 an uncoupled cell has one form for each n. There a = 0 for all harmonics (*test* 287-288), so each row finds its modes in its own form, and "the leaf" means all these forms together. A row (n, p) looks at the modes (n − a, p − d) of the leaf, (a, d) in H(K) (cells/cell_form.py:1121-1122).
- A row of the own block, p = L, takes the matrix (n; L, r) for each other block r in which it finds a mode (:1123, :1128 there). So r = L − d, d not 0, |n − a| ≤ J, |r| ≤ L(K): the first kind of the list.
- A row of another block p takes the matrix (n; p, L) if it finds a mode of block L (:1134, :1169, :1193, :1203 there). So L = p − d, p = L + d, |n − a| ≤ J, |p| ≤ L(K): the second kind.
- Conversely all modes (n, g) with |n| ≤ J and g = L + d resolved, d a shift or 0, are in the leaf. So each entry of the list is used.
- If one form serves several blocks, it is the form of the first block L0 of the class. The blocks of a class have the same neighbours relative to themselves (`class_key`, cells/block_leaves.py:128), and the labels are moved by L − L0; `CellLeaves.run.summary` (`cells/block_leaves.md`) says that this gives the labels of block L.

*Step 2. Each closing matrix has its name in the records of both leaves that need it.* Let a row (n, p) see a source (n − a, r), r = p − d, d not 0, |n|, |n − a| ≤ J, |p|, |r| ≤ L(K). The leaves are those of the blocks |p| and |r|; both exist (`check_summaries_complete`).
- *Leaf |p|.* If p ≥ 0, the first kind with l = p and (a, d) is (n, p, r). If p < 0, take l = −p, the mode number −n and the harmonic (−a, −d), which is in H(K) (*test* :283). The first kind is then (−n, −p, −p + d) = (−n, −p, −r), and this has the same name.
- *Leaf |r|.* If r ≥ 0, the second kind with l = r and (a, d) is (n, r + d, r) = (n, p, r). If r < 0, the same with l = −r and the opposite signs gives (−n, −p, −r).

So the two digests stand under one name, and :1144 has compared them. By assumptions 2 and 3 the two matrices last used under this name are equal. If one block of the pair (n; p, r) is used through its mirror image, the leaf has worked with the conjugate of the named matrix, and it recorded the digest of the named one (`closing_inverse`, conclusion 3).

*Step 3. Inside one leaf a name stands for one matrix.* This is needed because the record keeps only the last digest.

Two different uses with one name are (n; p, r) and (−n; −p, −r). By step 1 each of them has L as its first or its second block. If both have it at the same place, then −L = L, so L = 0. Otherwise p = L and −r = L, so r = −L, and 2L is a shift. So this happens only in block 0 and in blocks l ≥ 1 for which 2l is a shift. The test here cannot compare the two uses. But they take one matrix, bit for bit. *caller*: `closing_inverse`, conclusion 5 (`cells/band_closing.md`). In short: the use without the signs of the name is first turned into its mirror image. After this every part of the key `closing_key` depends on the name alone: the coefficients on the two blocks, the band weights on n, the block of the row and the harmonics, and the six weights and the reference frequency are mirrored exactly (`CellBlock.mode`, "Mirror image", `cells/leaf_data.md`). No part is "not a number". So the second use finds the matrix that the first one stored, and records its digest.
This holds also if several blocks share one form. `merged` changes the shares and six numbers in the lists of modes and band modes (cells/block_leaves.py:34, 137-149). The key does not read them: the weights and the frequency are other numbers, and the band weights are asked from the data object of the first block of the class, for both uses.

With step 2: all uses of one name in all leaves of K have the same matrix, up to the conjugate that belongs to the mirror image, if equal digests mean equal matrices. ∎

**Used by.** `check_index` (:1764, list :1727). The equality is used where the leaves of one cell in two blocks are added (assembly/final_system.py:577-579); a coupling between block p and the mirror image of a block r' (r = −r' < 0) stands in the leaves p and r', and the rule for names joins them. If r' = p, or if p or r is 0, two uses of one name stand in one leaf; see Why.

**Open.** Nothing.

## `IndexState.check_summaries_w_alpha` (lines 1150-1168)

A leaf splits a sum over the harmonics alpha = (a, d) of K by weights w(alpha) > 0. There are two kinds: one for the strain terms, one for the velocity terms.

**Assumes.**
1. (B) of `check_summaries_complete` (*callers*: named there) for the entry `w_alpha`: a list of tables, in turn of the first and the second kind, with the weights as exact fractions. *caller*: cells/cell_form.py:759-763 appends the two tables of each form in this order; cells/cell_form.py:1494-1495 takes over the lists of the common part; block 0 appends for each of its forms (cells/block_zero.py:402-404). The sections `_xk_diagonal` and `_load_snapshot` (`cells/cell_form.md`) conclude the order: first w_s, then w_v. No other line in `cells/` adds to this list.
2. H(K) is symmetric. *test*: :283.

**Concludes.** Output: the return value. If it is None, then for each cell K:
- Each leaf has an even number >= 2 of tables; each table has exactly the harmonics of K, and all weights are > 0.
- For each of the two kinds, sum over alpha in H(K) of W(alpha) <= 19/20, exactly. Here W(alpha) is the largest of w(alpha) and w(-alpha) over all tables of this kind in all blocks of K.

A missing entry gives "input missing". An entry that is there but empty makes the test fail.

**Computes.** Maxima and sums of fractions. No rounding.

**Why.** The maximum is taken over both signs and all leaves, and the sum of the maxima is compared.

**Used by.** `check_index` (:1764, list :1728). Each leaf tests its own sums (cells/cell_form.py:764-765). The statement here is stronger: one bound for all blocks of a cell and both signs, as needed when rows of different blocks are bounded together.

**Open.** Nothing.

## `IndexState.check_summaries_weights` (lines 1170-1186)

**Assumes.**
1. (B) of `check_summaries_complete` (*callers*: named there) for the entry `weights`: the text for the mode (n, g) is the list of the weights of this mode as exact fractions. *caller*: cells/leaf_data.py:453 with `weights` (cells/leaf_setup.py:211-236). `free_data_table` calls the function again instead of reading the numbers off the form. Its section concludes that they are equal: same function, same arguments.
2. The set of band modes is the right one. *test*: `check_summaries_band` (:1056-1064).

**Concludes.** Output: the return value. If it is None: each leaf (K, l) names weights for exactly the modes (n, g), |n| <= J, g a neighbour block, and its band modes. All leaves of K give the same text for (n, g) and for (-n, -g). Equal text means equal fractions, because the text is a list of exact fractions. No digest is used.

**Computes.** Comparison of texts. No rounding.

**Why.** First stored, then compared, as for tau.

**Used by.** `check_index` (:1764, list :1729). The equality is used where the leaves of a cell are added over the blocks: the weights of one mode then stand as common factors.

**Open.** Nothing.

## `IndexState.check_summaries_port_parts` (lines 1188-1208)

This function is exact. Let B(K, l) be the set of band modes (`IndexState.band`) and P(K) the modes on which ports act, with their negatives. The book lists the band modes for which the leaf has columns of ports. If the function returns None, this list has no repetition and is contained in B(K, l). If the ports act on the band (option `band_ports`), it is exactly the set of the x in B(K, l) for which x + (a, d) is in P(K) for some harmonic (a, d) of K. If the option is 0, the list is empty.

Assumptions: (B) of `check_summaries_complete` (*callers*: named there) for the entry `port_parts` (made at cells/leaf_data.py:466, cells/block_leaves.py:351); the tables of ports (*test*: `check_harmonics`, :273-358); the option is the same in all blocks with ports (*test*: :756-757). In the run the option is 0: it is one of the fixed options (cells/leaf_setup.py:76, default :58), and checks/mode_rule.py:65 tests it again. So the statement that is used is: no leaf has a port column for a band mode. Called by `check_index` (:1764, list :1730). **Open.** Nothing.

## `IndexState.check_summaries_mode_keys` (lines 1210-1244)

**Assumes.**
1. (B) of `check_summaries_complete` (*callers*: named there) for `mode_keys`, `band_keys`, `hold_key`: digests of all numbers with which the leaf formed the terms of a mode, and of the numbers of the remainder of forces and side conditions. *caller*: cells/leaf_data.py:455-457 with `summary_tag` (cells/leaf_data.py:36-38) and `numbers_used` (cells/charges.py:378-390). Left out of the digest of a mode are its names n and l, the raise of c (cells/leaf_data.py:455; compared at :1074), the frequency and the entries `k0_base` and `y_port` (cells/leaf_data.py:28). The section of `free_data_table` says why the last two may be left out: the numbers for K_0 depend only on the cell and |n|, and `y_port` is used only by the leaf of the own block. K_0 itself is compared by `check_summaries_K0`.
2. *Not* assumed: that equal digests mean equal numbers. The digest is the first 16 hexadecimal digits, 64 bits, of BLAKE2b of a text (cells/leaf_data.py:31-33). That the numbers are equal is shown under Why without it.
3. For |l| > l_b no number of the remainder of forces and side conditions enters a leaf of block l. *caller*: `RemainderCharges._row_numbers`, `mode_charges`, `band_charges` (cells/charges.py:294-318, 365-377); the section of `_row_numbers` says so (conclusion 4). l_b is the last such block, `reach` = l_b + 2 max |shift| (:779).
4. `families` is the list of all port folders on disk (assembly/skeleton_data.py:360), so its length is the sum of the numbers of folders over all runs of options, each >= 0. *caller*: `Data.port_folders` (`data/read.md`). `families_needed` (:161-163) is 1 + the largest number of a family with a field in the reach of block l; it is >= 1 if block l has ports.
5. The number of folders that is tested for block l is the one in the option file for block l. *caller*: `_inputs` (count/assembly.py:99-101). A leaf read the number that belongs to the first block of its unit (count/leaf_stage.py:79, cells/leaf_setup.py:380, 395-399). Why this makes no difference stands under Why.
6. A power with a real exponent gives the same double in two units. *Fact of the certified run: one container image, so one C library, and all machines have the same model of processor, with FMA and AVX2; for another run look at it again* (`Assumptions.md`, section 8, L10; [Sources.md](../Common/Sources.md#l10)). No line tests it.

**Concludes.** Outputs: the return value; `info["port_families_read"]`, `info["reach"]` and the field `hold_keys` (all three for the record; nobody reads them). If it returns None:
- *Ports.* Every leaf of block 0, and every leaf of a block l >= 1 that has ports in its reach, was formed after reading **all** port folders. So no leaf misses a field of a near block. All blocks with ports lie in the run of options of block 0.
- If the options have the budgets for forces: all leaves (K, l) with l <= `reach` name the same digest of the remainder numbers.
- Each leaf names digests for exactly the modes (n, g), |n| <= J, g a neighbour block, and exactly its band modes. The digests for (n, g) and (-n, -g) are the same in all leaves of K.
- All leaves of K used the same budgets of each mode, the same band weights and the same numbers of the error bounds. This holds by the way they are made; the digests are an extra check. One exception: a matrix that serves several blocks can have smaller numbers λ, β, Λ than the ones in the digest, see (B) in `check_summaries_complete`. They only make the leaf smaller.

**Computes.** Comparison of whole numbers and texts. No rounding.

**Why.** *Digests:* first stored, then compared, as for tau.
*Ports:* the number for block 0 equals the sum over all runs of options (:1217 and assumption 4). So every other run has the number 0. A block with ports needs at least 1 (:1221-1222), so it lies in the run of block 0. The unit that made its leaves begins at a block between 0 and l, which lies in the same run. So the unit read the number of block 0, that is all folders. A unit that holds block 0 begins at block 0.
*Equal numbers:* the sections `mode` and `band` (`cells/leaf_data.md`) conclude it for the budgets and the band weights: one function of the cell, the mode, the files and options that all runs share. For the error bounds all leaves read one file, and the free numbers beside them are the same by `free_numbers`, conclusion 3 (`cells/charges.md`). `free_data_table`, Why (`cells/leaf_data.md`), goes through the digest of a mode number by number. β_s, β_v, λ_s, λ_v and the band weight are used by several leaves; they are the ones treated above. The numbers a_ω, a_s, a_v, x_ω, x_s, x_v, υ and the sums y over the shifts enter only the leaf of the own block, so no two leaves need them equal. The numbers e, e_ω, a_vK, A_ω, A_s, A_v enter other leaves only through the closing matrices, which `check_summaries_closings` compares. The digest is made without the raise and without the cap of the lengths (cells/leaf_data.py:354-355, 455). The row weight is compared exactly in `check_summaries_tau`.
*Two units:* if a power gave different bits, the digests would differ and the run would stop, except if the two texts have the same 64 bits. So a wrong pass needs both accidents.

**Used by.** `check_index` (:1764, list :1731). The equality of the numbers is used where the leaves of a cell are added over the blocks.

**Open.** Nothing.

## `IndexState.check_columns` (lines 1248-1278)

This function is exact. It reads the groups of global columns of block 0: kappa and zeta (two unknowns for each side condition), eta_re and eta_im (real and imaginary part of the ports). If it returns None: each name occurs once; all column numbers are different and are at least the number of unknowns without columns; kappa is marked "slaved", zeta, eta_re, eta_im are marked "free"; kappa and zeta occur together; and the number k of side conditions is the same in the groups kappa and zeta of block 0 and in every block that has such columns.

Outputs: the fields `k`, `all_ports` (ports of block 0 together with the ports of the columns of the blocks l >= 1, without repetition) and `copies` (ports that occur in blocks l >= 1 with sign +1 and with sign -1), and the numbers `k`, `ports`, `real_ports`, `copies` in `info`. If block 0 has no kappa column, the result is "input missing", so a run without side conditions cannot pass.

Assumptions: the groups are those of the stored leaves (*test*: `check_block0_columns`, :609-671, compares the column list of each leaf; *caller*: cells/block_zero.py:289-295, 370-373 writes only the four names); the set of counts of the blocks l >= 1 (*test*: `check_block_leaves`, :815-824); the ports that are real (*test*: `check_harmonics`, :273-358). A group with an unknown name and no mark would pass, but the maker writes no other name.

Callers use: `k` in `check_keys` and `check_count`, and in count/count.py:160, where it must be the k of the global leaf, which is the k of the theorem by count/count.py:158-159; `all_ports`, `real_ports` and `copies` in `check_keys` (:1346-1350) and `check_count` (:1574-1579). Called by `check_index` (:1764, list :1732). Open: nothing.

## `IndexState.check_keys` (lines 1280-1378)

The unknowns that are left after the elimination of the blocks are joined in one last matrix. An unknown on the plane z = 0 with mode n not 0 occurs twice: the symmetry z -> -z joins the mode (n, l) with (-n, l - n). This function makes, from the definitions, the table that says which real variable of the last matrix each left unknown is, and with which sign.

**Assumes.**
1. The list `plane` of block l contains each unknown on z = 0 with n not 0 once, with its mode n, its slot and its place. *test*: `check_plane_list` (assembly/skeleton.py:424-441); that no two unknowns have the same place, mode and slot: `check_unique_data` (assembly/skeleton.py:379-386).
2. `flip` is the sign with which the unknown goes over under z -> -z. *caller*: `_skeleton_cells` (:267-270) with `flip_sign` (assembly/skeleton.py:45-55); its section says so.
3. `pairs(l)` gives for each such unknown the block l2, the mode n2 and the number g2 of its partner, g2 = -1 if the partner is not stored, and c2 = -1 if the partner is stored by its conjugate. *caller*: `IndexState.pairs` (:190-200).
4. `kept` of block 0 are the plane unknowns with partner in another block, both parts, and the columns. *test*: `check_block0_kept` (:569-579). `kept` of a block l >= 1 are plane unknowns and all columns. *test*: `check_block_kept` (:847-860) and `check_last_front_inputs` (:1387-1396).
5. `k`, the ports and the copies. *test*: `check_columns`; without its field `k` the result is "input missing" (:1289). The other fields used come from tests that stand earlier in the list; if one is missing, this test raises an error and counts as failed.

**Concludes.** Outputs: the return value; the fields `keys`, `ties`, `n_identified`, `n_dead`; `info["last_front"]`, `info["identified"]`, `info["dead_parts"]`. If it returns None:

(a) Each kept number of a block that is not a column is in the plane list. If the partner of a plane unknown is stored, then both are kept or neither.

(b) `keys` has one row (block, number, part, variable, sign) for each left real unknown; for block 0 the block is written -1 and the number already contains the part. The relation is: x(n, l) = f x(-n, l - n) with f = `flip`, and x(-n', -l') = conj x(n', l'). So, with X the stored partner, Re x = f Re X and Im x = f c2 Im X. If the partner is not stored, or if (l, n) comes first in the order of pairs, the row has its own new variable and sign 1. Otherwise it has the variable of the partner with sign f (real part) or f c2 (imaginary part).

(c) If the unknown is its own partner (n = 2l), then x = f conj x. The part that must vanish, Im for f = 1 and Re for f = -1, has variable -1 (removed).

(d) The columns kappa_i and zeta_i have one real variable each, the same in all blocks. Their second real part in a block l >= 1 is removed. A real port has one variable, another port two (Re, Im). In a block with sign -1 the imaginary part has sign -1. If a port is in `copies`, its columns with sign -1 have two variables of their own, and `ties` contains (Re, Re of the copy, -1) and (Im, Im of the copy, 1). A real port is never in `copies`: a global port always has sign +1, and the other real ports belong to block 0, and a block l >= 1 that reaches them carries them with sign +1.

(e) No plane variable has more than two rows. `n_identified` is the number of plane variables with two rows, `n_dead` the number of removed plane parts. The variables are numbered 0, ..., `last_front` - 1 without gap.

**Computes.** Whole numbers only.

**Why.** N_l is the number of data of block l (`sizes`), O_l = N_0 + ... + N_(l−1) (`offset`), f = `flip` = ±1 on plane data. All whole numbers here are at most about 2·ΣN_l, far below 2⁶³ (*memory*: an array of N_l whole numbers of 8 bytes and an index for each block lie in memory, so N_l < 2⁴⁰ and there are fewer than 2²⁰ blocks).
1. *What is kept.* For l ≥ 1 the marks at :1301-1302 are the kept numbers < N_l. For block 0 the unknowns are 2g and 2g + 1 with 2g + 1 < `n_x` = 2N_0, and :1297-1299 marks g if one of them is kept; the columns have numbers ≥ `n_x` (*test* :1262) and are left out. By assumption 4 both parts are kept or none.
2. *(a), first part.* The numbers g from `pairs` are distinct, so the left count at :1309 is the number of kept data among them. It equals the number of all kept data only if each kept datum is among them.
3. *The partner of the partner.* `representative`(−n, l − n) gives (n2, l2) = (−n, l − n) with c2 = 1, or (n, n − l) with c2 = −1. In the first case the partner of (n2, l2) is formed from (n, l − n + n) = (n, l), and in the second from (−n, n − l − n) = (−n, −l). Here (n, l) is a representative, since l > 0 or n > 0. So in both cases the result is (n, l), with the same c2. The slot and the place do not change. The names (mode, slot, place) are unique in each block (assumption 1). So if the datum G = (l2, g2) is stored, its partner is stored and is g = (l, g). For l2 = 0 one has n2 > 0, because a representative in block 0 has n2 ≥ 0 and n2 = ±n is not 0; so `pairs(0)` lists G.
4. *(a), second part.* :1312-1317 compare for each stored partner the mark of G with the mark of g.
5. *The relation in (b).* Assumption 2 is x(n, l) = f·x(−n, l − n). If c2 = 1, the right side is f·X, so Re x = f Re X and Im x = f Im X. If c2 = −1, x(−n, l − n) = conj x(n, n − l) = conj X, so Re x = f Re X and Im x = −f Im X. Together: Re x = f Re X, Im x = f c2 Im X. These are the signs at :1326.
6. *The variable in (b).* The number 2(O_l + g) + p, 0 ≤ g < N_l, belongs to one triple (l, g, p) only. A row is *first* if its partner is not stored or if (l, n) ≤ (l2, n2) in the order of pairs (:1320). A first row gets its own number and the sign 1. Any other row gets the number of its partner G (:1322); there l2 ≤ l* because G is stored. Then (l2, n2) < (l, n), so by 3 the row of G is first. It exists, since G is kept by 4 and is listed by 3. So it has the number 2(O_l2 + g2) + p with the sign 1: this is the variable X.
7. *(c).* (n2, l2) = (n, l) is possible only in the case c2 = −1, since n is not 0; then n = 2l, and x = f·conj x. For f = 1 this says Im x = 0, for f = −1 Re x = 0. :1325 removes exactly this part. Such a row is first, and by 3 no other row has it as partner, so no row refers to the removed part.
8. *(e).* A number occurs in the row of its own datum and, by 3, in the row of at most one other datum. So it has at most two rows; :1338 tests this too. `np.unique` lists the numbers that occur, in increasing order. If −1 occurs it is the first, and `off` = 1. So :1336 gives the new numbers 0, 1, ... without gap, equal for equal old ones, and leaves −1. The sum at :1339 counts the variables with two rows, and :1340 the rows with −1. Without any row :1335 raises an error.
9. *(d).* New numbers are given in blocks one after the other: k for kappa, k for zeta (:1343), then for each port and each copy one number if it is in the list of the real ports, otherwise two (:1346-1349). A copy has the name (y,), which is no port name (port names are texts, assembly/skeleton_data.py:25-27), so it has two. Each number is used in a row: kappa and zeta by block 0, whose groups have k members (*test*: `check_columns`); a port by block 0 or by the column that brought it into the list (:1271); a copy by the column with sign −1. So there is no gap up to `last_front`.
   - *Block 0* (:1360-1367). The groups kappa and zeta name `hold`. The group eta_re has one column for each port, eta_im one for each port that is not real, in the order of the port list (*test*: `check_block0_columns`, :629-642). They get Re and Im, all with sign 1.
   - *Block l ≥ 1* (:1368-1371). Column t has the number N_l + t. By `final` (:1352-1357) kappa_i and zeta_i get the variable of `hold` for p = 0 and −1 for p = 1. A real port gets its one variable and then −1. Another port with sign c gets (Re, 1) and (Im, c): the column with c = −1 is the conjugate. If the port is in `copies`, the column with c = −1 gets the two variables of the copy, with sign 1.
   - *Ties.* A copy stands for the conjugate, so Re − Re′ = 0 and Im + Im′ = 0. The table has the triples (Re, Re′, −1) and (Im, Im′, 1): the third entry is the factor of the copy in this equation.
   - *No real port in `copies`.* A port is there only if blocks l ≥ 1 carry it with both signs. `carried_ports` gives a global port only the sign +, and `check_block_leaves` (:807-821) demands that the columns are exactly those ports with those signs. The other real ports are used at l = 0 on some cell. By :349 no cell uses them at l ≥ 1. So a block L ≥ 1 that carries one reaches it through the pair (0, 1) of `near`, with the sign +.
10. *All left unknowns.* By assumption 4 the kept unknowns are the plane data marked in 1 and all columns. The first have the rows of :1327, for p = 0, 1; the others the rows of :1366 and :1369. For block 0 the number 2g + p already contains the part, and :1374 sets the third entry to 0. ∎

**Used by.** `check_index` (:1764, list :1733); `keys` and `ties` in `check_final_keys` (:1404-1428); the numbers in `check_count` (:1578-1579); `keys` is stored by count/assembly.py:159-161.

**Open.** Nothing.

## `IndexState.check_last_front_inputs` (lines 1380-1396)

This function is exact. If it returns None, then for each block l = 1, ..., l_star that is present: the block carries its own number; its plane list has the same rows and the same length as the list of the skeleton for block l; and its list `kept` is, in this order, the numbers of the plane list, then the numbers N, N + 1, ... of all its columns, where N is the number of unknowns without columns. In particular every plane unknown is kept, not only some. The order of the plane list itself is free.

Assumptions: the skeleton list has no repetition (*test*: assembly/skeleton.py:433); `gid_count` is N (*test*: :794); all blocks are there (*test*: `check_blocks_complete`, :698-706); the lists are those of the stored matrix of the block. *caller*: `run`, conclusions 4 and 5 (`count/tree_stage.md`). The matrix is stored together with the record `extra` of the index, in which the plane list and the columns stand, and with the list `kept` (count/tree_stage.py:286, 306, elimination/block.py:404), and the same index is stored for this test (count/tree_stage.py:323). The test at count/tree_stage.py:315-316 compares only `kept`, and with itself. The last stage demands the same order again for its own input (assembly/final_system.py:383-390). Block 0 is not treated here; for it see `check_block0_kept` and assembly/final_system.py:369-381. A block without number or plane list gives "input missing".

Called by `check_index` (:1764, list :1734). `check_keys` and `check_final_keys` use the result: rows of the two tables with equal (block, number, part) mean the same unknown. Open: nothing.

## `IndexState.check_final_keys` (lines 1398-1428)

**Assumes.**
1. `keys` and `ties` are the table made from the definitions. *caller*: `check_keys`; if it did not finish, the result is "input missing".
2. The table f that is compared is the one that the last stage uses. *test*: assembly/final_system.py:670-671: the stage makes its table again, reads the file written at assembly/final_system.py:658, and stops if any array or number type differs. *caller*: `last_front_table` (assembly/final_map.py:328-349), conclusion 1: the table describes the rows that the stage loads.

**Concludes.** Output: the return value. If it is None, let A be the table of the definitions and B the table of the last stage.
- A and B have the same rows (block, number, part), each equally often, and the same rows are removed.
- The signs in B are 1 or -1. There is a bijection between the variables of B and those of A, and for each variable a sign s, such that each row of B is the row of A with the variable renamed and the sign multiplied by s.
- B has as many ties as A, and after renaming, with the product of all signs, the set of ties is the same.

So the last matrix is the matrix of the definitions after a renaming of the variables and a change of sign of some of them. Rank and number of negative directions are the same.

**Computes.** Whole numbers only.

**Why.** The number of different pairs (variable of A, variable of B) equals the number of variables on each side. So each variable has exactly one partner. Both signs of A are 1 or -1 by `check_keys`, and rows cannot repeat in A, because each unknown is kept once. The number of different pairs (variable of A, relative sign) is the same number, so the relative sign is constant on each variable.

**Used by.** `check_index` (:1764, list :1735). count/assembly.py:148-149 hands the outcome to the last stage, and count/count.py:66 demands it.

**Open.** Nothing.

## `IndexState.check_final_scale` (lines 1430-1441)

This function is exact. If it returns None, the table of the last stage names as summands block 0 with factor 1 and each block l = 1, ..., l_star with factor 2, each once, and it says that the global leaf is there. Then the function calls `check_partner_credit`, so its failure is a failure of this test.

What this shows is little: the list of the blocks. The factors in the table are constants written at assembly/final_map.py:345-346, and no other line reads them. The factors that the last stage uses stand in assembly/final_system.py:577 (1, block 0) and :579 (2, the other blocks), and the global leaf is added once at assembly/final_system.py:509-510. If the stage used another factor, this test would still pass. So this function does not supply the factors. The page of assembly/final_system.py does (`real_stage`, conclusion 1). That the global leaf was given is tested again at count/count.py:66.

Assumption: the table is the one of the last stage (*test*: assembly/final_system.py:670-671). Called by `check_index` (:1764, list :1736). Open: nothing.

## `IndexState.check_partner_credit` (lines 1443-1543)

On some rectangles at the plane z = 0 a positive matrix (the *credit*) is added to the last matrix. It is paid by a charge that the cells touching the rectangle keep back. This function compares the two sides. The list has it as a part of `check_final_scale`; it has its own data and its own result, so it has its own section.

A patch t has a mode (n, l), an interval [r1, r2], a height d, and for each cell on the plane a charge b, or a list of layers (z1, z2, b). The table T has rows (cell K, n, l, charge y), or (K, n, l, z1, z2, y) if the height of the cell is divided.

**Assumes.**
1. A row (K, n, l, y) of T means that the cell K, or its layer, has the amount y free for the mode (n, l). *caller*: `admissible_charges` (plane/admissible_charge.py:41-173), stored by the stage `exterior`; its section says so (conclusions 2 and 2a).
2. The credit matrix of patch t was tested for the charges of the list of patches. *test*: plane/patches_stage.py:93-96, for the same list (plane/patches_stage.py:103-116, count/assembly.py:138-140).
3. The rows `plane_rows` of f are the unknowns to which the last stage adds the credits. *caller*: assembly/final_system.py:413-416; the table is compared at :670-671 there.
4. The charges hold for the constants written in T, and for the frequencies of the count. The charges are written as exact doubles, the constants as short decimal text (plane/admissible_charge.py:169-171). For c, w_0, c_mu: *caller*: `admissible_charges`, conclusion 4. The interval of the frequency in the text can be wider than the tested one by a relative 4u (u = 2^-53). This does no harm: count/count.py:201 demands that the frequencies of the count also lie in the joined interval of `IndexState.check_exterior_labels`, and that one lies in the tested interval (see there, assumption 2).
5. Boxes, J, L(K) and the plane unknowns are those of the skeleton. *test*: `check_skeleton_cells` (:239-241). The cells do not overlap. *test*: assembly/skeleton.py:149-164.

**Concludes.** Output: `info["partner_credit"]`: None without credits, else the number of patches and the constants of T. If no error is raised:
- Without a table T the last stage has no credit rows. With T: T has passed its own test and has the same l_star.
- In T the layers of each cell and mode divide the height of the cell without gap or overlap.
- For each patch: n < 0, 1 <= l <= l_star < l - n, 0 < d <= H0, r1 > 0. The cells with lower side on z = 0 inside [r1, r2] cover this interval without gap. There is one list of charges for each of them, its layers divide [0, d], and all charges are > 0. The mode (n, l) is resolved on each of them. The cells of the mesh cover the rectangle [r1, r2] x [0, d].
- Since l - n > l_star, the partner of each unknown (n, l) on the plane is not stored, so the unknown occurs in one block only.
- The credit rows of the last stage are exactly: for each patch, in the order of l and then of the list, the unknowns of the mode (n, l) in the slots 2(q+2), ..., 3(q+2) - 1 on each of its plane cells (q is the degree of the edge functions). The stored segments are these cells.
- For each cell K, mode (n, l) and layer j of K in T: the sum over the patches with this mode that touch K, of the largest charge b in a layer that touches layer j, is at most y. If T has no row, y counts as 0, and the test fails.

To touch means here: to overlap in a set of positive area. Contact along a line gives no term.

**Computes.** Fractions of doubles: sums, products, comparisons. No rounding. `exact` (:1457-1458) reads a text as a hexadecimal number. A decimal text would be misread, but the charges arrive as doubles (count/assembly.py:105-113).

**Why.** Every number is turned into a fraction before it is used; for ±∞ and "not a number" this raises an error, and the test fails. All comparisons are exact.
1. *Without T* :1452 demands that the last stage has no credit row. *With T* :1454 tests its marks and l_star.
2. *Layers of T.* :1461-1476 collect the layers (z1, z2, y) of each cell and mode and sort them. The first begins at the lower side of the cell, the last ends at the upper side, each begins where the one before ends, and none is empty. So they divide the height. A row without heights is one layer, the whole cell. A second row for the same cell and mode would overlap and fail.
3. *Patch.* :1495-1498 are the relations for n, l, d. C is the list of the cells with lower side on z = 0 inside [r1, r2], ordered by r. :1499-1502: the first begins at r1 > 0, the last ends at r2, and each begins where the one before ends. So they cover [r1, r2] without gap. :1503-1507: one list of charges for each, whose layers begin at 0, end at d, follow each other, are not empty and have charges > 0. A charge without layers is one layer [0, d] (:1490). :1508 is |n| ≤ J and l ≤ L(K).
4. *The cells cover the rectangle R = [r1, r2] × [0, d].* All cells have z ≥ 0 (*test*: `check_triples`, assembly/skeleton.py:152, with assumption 5). So each term at :1510 is the area of the part of the cell in R. The cells do not overlap, so the sum is the area of the covered part. If it is the area of R, the uncovered part of R has area 0. It is open in R, since the cells are closed and finitely many, so it is empty.
5. *Partner not stored.* The partner of (n, l) is (−n, l − n), with l − n > l_star.
6. *Rows.* The patches are sorted by l and then by their place in the list (:1484). For each, :1520-1522 list the slots 2(q+2), ..., 3(q+2) − 1 on the lower side of each cell of C, in the order of C. :1523 finds each of them among the plane data of mode n in the skeleton of block l, and :1524-1525 compares the stored segments with the sides of these cells. :1539 demands that the rows of the last stage are this list, in this order.
7. *Charges.* For a patch and a cell K the list w (:1531-1532) has the charges of those cells a of C for which K and the column [r1(a), r2(a)] × [0, d] overlap in an area > 0; lower sides are ≥ 0, so c[2] < d is enough for the height. For a layer j of K, `met` (:1536) has the charges of the layers that overlap layer j in a height > 0. :1537 adds the largest of them, or 0, to the sum for (K, n, l, j). So this sum runs over all patches of the mode that touch K. :1541-1542 demand sum ≤ y. If T has no row for (K, n, l), then y = 0 on the whole cell. The layers of the patch fill [0, d] and K begins below d, so some charge > 0 is met, and the test fails.
8. *What the sum means.* Let v be the field of the partner mode (−n, l − n), and let patch t of the mode (n, l) have the rectangle R_t and the charge b_t(r, z), a step function on R_t. The credit of t is at most ∫ over R_t of b_t|v|² r dr dz (`check_patch`, plane/check_dual.md and plane/check_bernstein.md; assumption 2). By 4 the cells cover R_t, and by 2 the layers divide each cell. Take a point p of R_t inside a layer j of a cell K and inside a layer of the patch; the other points lie on finitely many lines and do not count. Then the layer of the patch that contains p overlaps layer j in an area > 0, so b_t(p) is among the charges `met`, and b_t(p) ≤ M_t(K, j), the number added for t in 7. Add over all patches of the mode:
   Σ_t credit_t ≤ Σ_(K, j) (Σ_t M_t(K, j)) · ∫ over layer j of K of |v|² r dr dz ≤ Σ_(K, j) y(K, j) · ∫ over layer j of K of |v|² r dr dz.
   All integrals are ≥ 0, so replacing R_t ∩ K by the whole layer is allowed. The right side is what the cells have free, by assumption 1. No part of it is spent twice: different modes (n, l) have different partners, and patches with the same mode are added before the comparison. ∎

**Used by.** `check_final_scale` (:1440), and through it `check_index`. `check_plane_patches` (count/count.py:208-220) reads the number of patches and the constants: it needs that each patch was added once and that the constants are at least as strong as those of the theorem.

**Open.** Nothing.

## `IndexState.check_elimination_counts` (lines 1547-1567)

This function is exact. For block 0 and each block l >= 1 it reads the record of the elimination. If it returns None: every recorded pass has the number of fronts and the largest order of the tree that `tree_pass` tested; and the number of free unknowns counted inside the leaves is the number of the skeleton for block 0, and 0 for the others. Outputs: the field `negatives` (negative directions found in the tree and in the leaves of each block) and `info["negatives_below_last_front"]`, the sum with factor 1 for block 0 and 2 for the others.

What this does not show: that the fronts eliminated are the fronts tested. It compares two numbers. The equality of the trees rests on this: `symbolic_fronts` is a function without chance, and the elimination calls it with the recorded leaves, tree, kept list and stages (elimination/block.py:206), as `tree_pass` does (:690). That the recorded tree and lists are the ones used is conclusion 4 of the section `run` on the page of count/tree_stage.py. There is one exception, the two-digit reading in `part_run` (count/tree_stage.py:245; [glue], see that page): the parts of a block l >= 100 are read under a two-digit number, so a part of block 100 is computed from the leaves of block 10. If both blocks have the same structure, this function does not notice it. On the data at hand the last block is 78, so this does not occur (`LIMITS.md`, section 0; `Audit/Common/Assumptions.md`, section 8, N27). The sums over the fronts are tested at count/tree_stage.py:312-319, which also demands that no free unknown and no negative direction is left inside a leaf.

Assumptions: the records belong to the blocks (*caller*: count/tree_stage.py:324-335, assembly/index_layout.py:279-286); the numbers of the tested trees (*test*: `check_block0_tree`, `check_block_trees`, :673-694, 862-884). The two outputs go only to `check_count` (:1580-1581), for the record. The number of the theorem is formed again by the last stage. Called by `check_index` (:1764, list :1737). Open: nothing.

## `IndexState.check_count` (lines 1569-1581)

This function is exact. It only forms two numbers; it tests nothing except that `check_keys` ran. Let F0 and S0 be the numbers of free and of slaved real unknowns of block 0 (from `check_block0_free`, :603-604), k the number of side conditions, P the number of ports, P_r the number of real ports, C the number of copied ports, D the number of unknowns of the blocks l = 1, ..., l_star that are not removed by the gauge, I and E the numbers `n_identified` and `n_dead` of `check_keys`. Then

b = F0 + k + 2P - P_r + 2C,
a = S0 + 2D - I - E + k + 2C.

b is the number of free real unknowns: the free unknowns of block 0, the k unknowns zeta, one unknown for a real port and two for another, and two for each copy. a is the number of the other real unknowns: a pair of partners counts once, a part that vanishes does not count, the k unknowns kappa and the 2C multipliers of the ties are added. Outputs: the fields `a`, `b` and, if the record of the elimination was read, `info["allowed_in_last_front"]` (for the record only).

Assumptions: the numbers named above, each from its test (*test*: `check_block0_free`, `check_columns`, `check_keys`, `_skeleton_cells` for the removed unknowns). A slaved unknown is counted for all blocks l >= 1, so these blocks may have no free unknown; count/tree_stage.py:312 tests this for the leaves. The same line demands it for block 0. So in an accepted run F0 = 0, by the comparison in `check_elimination_counts`.

Callers use b: `check_index` returns it; count/assembly.py:148 hands it to the last stage, which counts b a second time from its own list and gives PASS only if both agree (assembly/final_system.py:607-617); count/count.py:64-65 demands n_- = b = b of this function. a goes only into the report (count/count.py:245). In the certified run C = 0: checks/clauses.py:810-813 tests it for the last stage, and `check_final_keys` compares the number of ties. Called by `check_index` (:1764, list :1738). Open: nothing.

## `IndexState.check_exterior_labels` (lines 1583-1613)

Outside the resolved modes no matrix is formed. There the inequality rests on pointwise tests and on a lemma for the exterior. Two stages, `weights` and `exterior`, write lists of labels: for a region (a cell or the exterior), which rectangles of modes (n, l) they have settled, and how. This function tests that the lists together settle everything.

**Assumes.**
1. Each label is true: for its region and modes the bound holds, for the constants written beside it. *caller*: count/assembly.py:136-137 reads the two reports; `tail_tests` (weights/tail.py:341-458) and `exterior_labels` (exterior/labels.py:59-286); their sections say so. Each report says `passed`, and this is demanded here.
2. The labels hold for the constants written. *caller*, for the decimal texts of c, w_0, c_mu: `tail_tests`, conclusion 5, and `exterior_labels`, conclusion 4. For the frequency: the report of `exterior` gives the ends of the interval of the theorem as exact fractions (exterior/labels.py:285), and the doubles with which both stages tested enclose this interval (*test*: checks/clauses.py:850-851). The report of `weights` gives rounded texts, which can lie outside the tested interval by a relative 4u (u = 2^-53). The joined interval is the intersection, so it lies in the tested interval. This needs the report of `exterior` among the reports; count/count.py:194-196 demands it.
3. `uncovered` returns the empty list only if for every region every mode (n, l) with l >= 0 is settled (for l = 0: (n, 0) or (−n, 0)), and the region left to the lemma is admissible with its constant. *caller*: `uncovered`, conclusions 1 to 3 (`assembly/label_cover.md`). The modes with l < 0 are the conjugates of these.
4. H(K), L(K), J and the boxes. *test*: `check_harmonics`, `check_skeleton_cells`. H(K) is tested again for symmetry here (:1602).

**Concludes.** Outputs: the return value; `info["m3"]`. If it returns None: there is at least one report; all have passed, none is marked as a dummy or as failed, and all name the same c_mu, as exact fractions. The joined list of labels leaves nothing uncovered. `info["m3"]` contains, as texts: c_mu as the first report writes it; as fractions p/q `Omega1_low` = the largest lower end and `Omega1_high` = the smallest upper end; `c` and `w0` = the smallest of the reports; and the list `glob_D` of the digests that the reports carry. So each label holds for every frequency in [`Omega1_low`, `Omega1_high`], and each report was made for constants c, w_0 at least as large as the ones given.

A missing report or constant: "input missing", or the test fails. NaN and infinity cannot be turned into fractions, so the test fails.

**Computes.** Maxima and minima of fractions, and whole numbers. No rounding.

**Why.**
1. *Reports.* An empty list gives "input missing" (:1588). :1593-1597 demand for each report: passed, not a dummy, nothing failed, all five constants present, and the same c_mu as the first report. A text or a double becomes its exact fraction; ∞ and "not a number" raise an error. (c_mu is read through its text, :1597. Both reports write it as a decimal text, weights/tail.py:446, exterior/labels.py:284, so nothing is changed.)
2. *Labels.* :1599-1600 join the lists of each region. No entry is changed or lost. By assumption 1 each entry is true with the constants of its own report.
3. *Harmonics.* W(K) is H(K) with (0, 0). By `check_harmonics` this is H(K) itself; :1602 tests the symmetry again.
4. *Cover.* `uncovered` gets the boxes, J, W, L(K) and the joined list. If the list of gaps is empty (:1605), its conclusions 1 to 3 hold: on every cell each mode (n, l), l ≥ 0, is resolved, or in the band, or in an entry of this cell (for l = 0: (n, 0) or (−n, 0)); outside the cells each is in an entry, and where the entry is the lemma, the cells fill a square and its constant is 2. The band modes are those that the leaves treat (*test*: `check_summaries_band`). The modes with l < 0 are the conjugates.
5. *Constants.* Let [A_i, B_i], c_i, w_i be the frequency interval and the constants of report i. The function returns A = max A_i, B = min B_i, c = min c_i, w = min w_i, computed in fractions and written as p/q without loss. So A_i ≤ A and B ≤ B_i: a frequency in [A, B] lies in every [A_i, B_i], and there each entry is true by assumptions 1 and 2. And c_i ≥ c, w_i ≥ w. (If A > B, no frequency is in the interval and nothing is said; count/count.py:201 then fails, because it demands A ≤ `omega1_low` and `omega1_high` ≤ B for the ends of the interval of the theorem.) ∎

**Used by.** `check_index` (:1764, list :1739). `check_exterior` (count/count.py:187-205) reads `info["m3"]` and demands: this test is among the passed ones; the interval contains the frequencies of the theorem; c >= c_form; w0 >= w_0; c_mu equal to that of the theorem; `glob_D` equal to the digest of the global leaf. `check_plane_patches` (count/count.py:218) compares its c_mu with this one.

**Open.** Nothing of its own. Handed on: the **[warning]**s under Open of `exterior_labels`, among them the number format of the file weights.npz (64 bits on this data, not tested).

## `check_elimination_order` (lines 1616-1675)

A symmetric matrix is a sum of small matrices, the *leaves*. Each leaf i has a list V_i of unknowns. A *front* f is a small matrix: the sum of some leaves and of what is left of earlier fronts; it has a sorted list I_f of unknowns, and the first k_f of them, the *pivots*, are eliminated in it. The elimination is right only if a pivot is eliminated after everything that contains it has been added. This function tests this from the lists alone.

**Assumes.**
1. The entries of the V_i and of `kept` are whole numbers in 0, ..., m - 1, where m is the length of `rank`. *caller*, three calls: assembly/final_system.py:455 (positions in a numbering, made at :429-441 there), assembly/final_system.py:548 (made at :525-528 there), and `tree_pass` (:691), where the lists are compared with the skeleton by `check_block0_leaves` and `check_block0_skeleton_ids` (:383-432) or `check_block_leaves` (:826-844). A number >= m raises an error here. A negative number would count from the end and is not found here.
2. The entries of I_f are whole numbers in 0, ..., N - 1, N the number of unknowns that occur. *caller*: `symbolic_fronts` (elimination/symbolic.py:122) gives values of `rank`. The remark on negative numbers holds here too.
3. The fronts tested are the fronts eliminated. *caller*: in assembly/final_system.py the same objects are handed on (:453-471 and :546-581 there). For the trees of the blocks: elimination/block.py:206 calls `symbolic_fronts` with the lists that are recorded, except for blocks l >= 100 that are computed in parts; see `IndexState.check_elimination_counts`.
4. `free` marks the free unknowns, or is absent. *caller*: assembly/final_system.py:454, 547; `check_block0_tree` (:679).

**Concludes.** Output: the number of pivots that are marked free (0 without `free`). Nothing else is changed. If the call returns:
- No leaf names an unknown twice. `rank` is a bijection of the unknowns that occur onto 0, ..., N - 1, and it is negative on the others. `kept` has no repetition and contains only unknowns that occur.
- Each leaf is a part of exactly one front. Each front except the last is a part of exactly one later front; the last is a part of none. So the fronts form a tree with the last one as root.
- For each front, I_f is strictly increasing and is exactly the union of the V_i of its leaves and of the unknowns left by its earlier fronts.
- If u is a pivot of f, then every leaf that contains u lies in the tree below f. So everything that contains u was added before u is eliminated.
- Each unknown that occurs is a pivot of exactly one front, or it is in `kept`, and not both. The root leaves exactly `kept`, in the given order.
- Hence the number returned is the number of free unknowns that occur and are not kept.

An empty list of fronts raises an error.

**Computes.** Counts in whole numbers. For each front it adds, for every unknown, the numbers of leaves that contain it.

**Why.** Let m_f(u) be the number collected for u in I_f. By induction, m_f(u) is the number of leaves below f that contain u, as long as u was not a pivot below f; it is > 0 exactly for u in a part of f. At a pivot it must equal the number of all leaves that contain u. So all these leaves are below f, and no leaf outside the tree below f contains u. The last tests give "once" for leaves, fronts and pivots. The part about the tree (there is a front; an earlier front that is named has a smaller number; each front but the last is named once, the last never; each leaf is in exactly one front) is `ForestOfFronts.fronts_forest` (`Audit/Common/ForestOfFronts.lean`), from the tests as stated. It gives `some_front`, `earlier` and `once` of `eliminate_fronts.contract`.

**Used by.** `IndexState.tree_pass` (:691), called for block 0 (:680) and for one block of each group of equal trees (:881); `FinalSystem.complex_stage` (assembly/final_system.py:455), which compares the number at :456-457; `FinalSystem.real_stage` (assembly/final_system.py:548), which compares it at :549-550. The caller needs all items above: the inertia of the whole matrix is the sum over the fronts, and the order of what is left is that of `kept`.

**Open.** Nothing.

## `check_index` (lines 1758-1788)

**Assumes.**
1. The index describes the matrices of this run. *caller*: count/assembly.py:143, with `index_of_run` (assembly/index_layout.py:289-346) and the stored records of the stages. `index_of_run`, conclusions 1 to 3 (`assembly/index_layout.md`), and `run`, conclusion 4 (`count/tree_stage.md`), say that the lists arrive unchanged. Most tests here compare two lists; whether a list belongs to its matrix is decided on the pages of the stages, and for the books by the suppliers of (B) in `check_summaries_complete`. The second kind of caller is the self test (checks/selftest_stage.py:1990-1998), which runs the same tests on changed data and is not part of the certificate.
2. Each test says "failed" by raising an error, never by its return value. `run_check` (assembly/skeleton.py:32-42) counts every other return value as passed, also False. All methods in the two lists of this file and in `SkeletonBooking` were read: each returns nothing or "input missing". So this is supplied by the text of these methods.
3. The tests stand in an order in which each finds the fields made by earlier ones. *test*: a missing field raises an error, which counts as failed.

**Concludes.** Output: a table with `outcome`, `a`, `b`, `passed`, `failed`, `not_run`, `info`, `keys`. The outcome is "PASS" exactly if all 58 tests ran and passed: 18 of the skeletons (:1678-1697), each on the skeleton of every range of active cells, and 40 of the index (:1699-1740). It is "FAIL" if one failed, and "INCOMPLETE" if none failed and one was not run. After PASS all conclusions of the tests hold together, `b` is the number of `check_count`, and `keys` the table of `check_keys`. After another outcome the fields may be missing (None) and nothing may be used.

If the first step (`IndexState.__init__`, :1760) fails, there is no table and the stage stops. A test that failed can leave some of its fields; later tests may read them, but the outcome is then FAIL.

**Computes.** No numbers.

**Why.** A test is put into exactly one of the three lists, and the outcome is PASS only if the list of the passed ones is as long as the list of all tests.

**Used by.** `run` (count/assembly.py:143). It demands PASS (:144 there), hands `b` to the last stage (:148-149), and stores the rest (:159-161). count/count.py:62 demands PASS again. From `info` are read: `tau_envelope` (count/count.py:138), `k` (:160 there), `dc` (:75), `m3` and `partner_credit` (:187-220), the numbers for the report (:252-254), and in checks/clauses.py:816-826 the largest order of each tree and the number of cells on the axis with a band. A demand for one test by name is made only for the labels (count/count.py:199).

**Open.** Nothing of its own. Handed on: the **[warning]**s under `IndexState.check_exterior_labels`.

## Other functions

This table is for the whole file.

| function | lines | kind | one line |
|---|---|---|---|
| `resolved_l_max` | 35-49 | part of `IndexState.__init__` | last resolved block of each cell, from the rule for the modes, at most l_star |
| `negated` | 52-53 | glue | changes the sign of each entry of a tuple |
| `modes_of` | 56-58 | glue | the places of the modes in a leaf, without the columns |
| `column_groups` | 61-68 | glue | the groups of columns that are not empty |
| `IndexState.at` | 105-107 | glue | the skeleton that belongs to block l |
| `IndexState.each_level` | 109-111 | glue | runs a test on every skeleton |
| `IndexState.options` | 113-114 | glue | the options of block 0 |
| `IndexState.near.ok` | 123-124 | part of `IndexState.near` | rule for two blocks that see each other |
| `IndexState.families_needed` | 161-163 | part of `IndexState.check_summaries_mode_keys` | largest number of a port family in the reach of a block |
| `IndexState.partner` | 182-188 | part of `IndexState.pairs` | mode (-n, l - n), as representative, with sign |
| `IndexState.real_id` | 202-204 | glue | number of the real or imaginary part of an unknown |
| `IndexState.block0`, `IndexState.blocks`, `IndexState.summaries` | 206-213 | glue | read one table of the index |
| `IndexState._skeleton_cells` | 218-271 | part of `IndexState.check_skeleton_cells` | the test for one skeleton; makes `maps`, `plane`, `lookup`, `flip`, `deleted` |
| `raise_of` | 715-717 | part of `IndexState.check_block_options` | raise of c as a fraction with its last block |
| the two tests stored at 725 and 744 | 725, 744 | part of `IndexState.check_block_options` | comparison of a book with the options of its block, used at :1074 |
| `IndexState.books_complete` | 888-890 | glue | is there a book in every entry |
| `canonical` | 1015-1016 | part of `IndexState.check_summaries_closed` | name of a pair of blocks up to the common sign |
| `canon` | 1121-1122 | part of `IndexState.check_summaries_closings` | name of a closing matrix under rule 1; not used in the run |
| `neg`, `sees` | 1193-1197 | part of `IndexState.check_summaries_port_parts` | negatives of a set; one harmonic step |
| `final` | 1352-1357 | part of `IndexState.check_keys` | variable and sign of a column |
| `exact` | 1457-1458 | part of `IndexState.check_partner_credit` | a double as a fraction |
| `_skeleton_test`, `test` | 1743-1755 | part of `check_index` | one test of the skeleton on every range of active cells |

No function of this file proposes a number that a later test decides, and every function is called. The lists of the tests stand at 1678-1697 and 1699-1740.
