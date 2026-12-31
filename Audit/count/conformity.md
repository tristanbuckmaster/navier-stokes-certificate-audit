# count/conformity.py

The stage `conformity`. Before the count, a few unknowns with n = 0 are removed ("deleted") from the numbering of the skeleton. This file calls the tests that say that nothing is lost by this (`count/conformity_gauge.py`) and that the maps to the unknowns of a cell are right (`count/conformity_maps.py`), and demands that they pass.
It forms no number that a bound uses. It supplies one property to other pages: **for which blocks, with which numberings and where the tests are demanded.** That is what the sections below conclude.
The file also makes the list of geometries for another stage (`count/geometry_stage.py`).
What the tests themselves say stands on the pages `count/conformity_gauge.md` and `count/conformity_maps.md`.
Read a second time on 29 December 2026: every section against the source, the proof in `activation_levels` done again, the suppliers at their lines. The contracts of `check_cells`, `check_gauge` and `block_numbering` were read, not proved again. No program was run and no data file was opened.
A *level* is a number of a block. l\* is the last block, `last`(K) the last block that is resolved on the cell K. K is active in block l if `last`(K) ≥ l.

## `activation_levels` (lines 31-34)

Exact. It returns 0 and, sorted, each number `last`(K) + 1 for the cells K with `last`(K) < l\*. So the list has block 0 and each block that comes directly after the last block of some cell. It is never empty, and all its numbers are ≤ l\*. *Assumption:* 0 ≤ `last`(K) ≤ l\*. *Upper limit: `cells/leaf_setup.py:192-194`. Lower limit: test on the same numbers, `assembly/index_checks.py:84-85`.*

*What the callers use.* For a block l ≤ l\* let L be the largest number of the list with L ≤ l. Then **the blocks l and L have the same active cells.** *Why:* a cell that is active in L and not in l has L ≤ `last`(K) < l ≤ l\*. Then `last`(K) + 1 is in the list, and L < `last`(K) + 1 ≤ l. This contradicts the choice of L.

**Used by.** `units`, line 153. The same list is formed at `assembly/skeleton_data.py:310-312` and `assembly/index_checks.py:87`. **Open.** Nothing.

## `numbering_of` (lines 137-147)

Exact. It calls `block_numbering` (`cells/skeleton.py:160-196`) for one level, with or without deletions, and returns the mesh, the maps, the lists of unknowns and a table of names: number of an unknown → (segment or corner, place, mode).

**Assumes.** `block_numbering` gives different numbers to different data. *Its contract, page `cells/skeleton.md`.*

**Concludes.**
1. With deletions, the lists and maps are those of the function that the leaves use, with the same option (`cells/block_leaves.py:548`, `cells/block_zero.py:261`; also `count/assembly.py:133`). The setup here is the one of block 0. The result depends on the block only through the set of active cells (page `cells/skeleton.md`, `block_numbering`, conclusion 2).
2. Each number ≥ 0 in the tables of sides and corners has exactly one name. A deleted place has the mark −1 and gets no name. A number without a name is not in the table; the tests then stop with an error.

**Used by.** `run`, line 162; through it lines 52 and 54. **Open.** Nothing.

## `check_level` (lines 45-84)

**Assumes.**
- `numbering` is `numbering_of` for the setup of block 0. *Caller: `run`, line 162, the only call.*
- `cells` is the table of all cells, `last_block` the function `last`. *Caller: line 161.*
- The contracts of `check_cells` (page `count/conformity_maps.md`) and `check_gauge` (page `count/conformity_gauge.md`).
- With several processes: each sees the tables that were set at line 61. *The processes are made after that line, as copies of this one (specification of Python for the start by "fork"). With another way to start, a process finds no tables, and the call stops with an error.*

**Concludes.** Outputs: a summary and one truth value `ok`. The global table `_map_test_inputs` is overwritten. If `ok` is true, then for the given level, with all its active cells (:57):
1. `check_cells` found no failure in the numbering **without** deletions. The pieces of 16 cells cover all active cells (:60).
2. All seven answers of `check_gauge` are true. This function compares the numbering **with** deletions and the one without. So the maps with deletions are not given to `check_cells`; they are tested by the answer `DELETIONS_ONLY`, for n ≥ 0. For n < 0 the lists with deletions are not compared here; they rest on conclusion 3 of `skeleton_maps` (page `cells/skeleton.md`, first assumption of `block_numbering`).

A process that ends without a result stops the call (:70). An error inside a test is raised again here. If no cell is active, the maximum at :78 stops the call.

The numbers in the summary are for the record. Only `psi` is used later (`checks/clauses.py:828-833`), and that all numbers are finite (`checks/data_conditions.py:1504-1516`). At most four failures are listed under `bad`, but `ok` looks at all of them.

**Computes.** Calls. The unit length at :56 is the exact fraction of a double.

**Why.** Read off from the lines.

**Used by.** `run`, line 161.

**Open.** Nothing.

## `run` (lines 157-165)

Exact. The level is the whole number after the first "_" of the name (:160); all digits are read, so a level from 100 on is right. *Assumes* that the name is one of `units`. *Caller: the plan of the driver, made from `units` (`driver/stages.py:32-34, 64`).* **Concludes.** If the call returns, `check_level` gave "true" for this level, and the summary is stored with the level and this answer. If the answer is "false", the summary is written but line 165 stops the call; then the unit is not closed (`driver/worker.py:376, 386`). **Used by.** The driver; `merge`. **Open.** Nothing.

## `merge` (lines 168-178)

This is the property that other pages name.

**Assumes.**
- The units are closed and their files unchanged. *Test: the digest, `Store.get` (`Audit/driver/store.md`).*
- `units` gives the same list as before `run`. *It is formed anew from the same data (:170). A level that was not computed has no file, and the call stops.*

**Concludes.** One output, the summary of the stage; nothing is changed. If the call returns, then **for block 0 and for each block directly after the last block of some cell, conclusions 1 and 2 of `check_level` hold.** There is at least one such level (:171), and the answer of each is asked again (:176).

*For all blocks.* By `activation_levels` each block l = 0, …, l\* has the same active cells as a tested level. By conclusion 1 of `numbering_of` it has the same numbering, with and without deletions. So the statements hold for the numbering of every block.
In a run that passes, every cell has the same last block l\* (*later test `checks/clauses.py:806-808`*). Then only block 0 is tested, and it stands for all.

*Where it is demanded.* `final.py:155-162` asks that the stage passed, and the last stage reads this one (`driver/stages.py:77`). The test does not come before the leaves: these do not read this stage (`driver/stages.py:50`). So a leaf may be formed before the test, but there is no final result without it.

**Computes.** Nothing.

**Why.** Read off from the lines, with the argument in `activation_levels`.

**Used by.** `final.py:155-162`; `checks/clauses.py:828`. Named as supplier on the pages `cells/skeleton.md`, `cells/skeleton_maps.md`, `assembly/skeleton.md`, `count/conformity_gauge.md`, `count/conformity_maps.md`.

**Open.** Nothing.

## `geometry_keys` (lines 87-107)

Exact, except one difference of doubles. It has a section because `check_geometry` (`count/conformity_geometry.py`) names it as supplier of its keys. The *geometry* of a cell is (r₁, r₂, z₂−z₁, Q) with its box and its degree Q. Let J be the largest J of all cells with this geometry, and m the order of symmetry.

**Assumes.** The box has doubles with r₁ < r₂, z₁ < z₂, and J is a whole number. *Test for the box: `quadtree_of`, `cells/skeleton.py:28-29` (page `cells/skeleton.md`), in the stage `conformity`; for both: `data/read.py:841-843`, called in the stage `defect_projected` (`defect/projected_stage.py:28`). The final result needs both stages.* A negative J would count as 0 (:98). The difference z₂−z₁ is without error, since the sides are 40960/2^level and the corners are whole multiples of them *(same page, conclusion 3)*.

**Concludes.** Three outputs: the sorted list of keys (r₁, r₂, z₂−z₁, k, Q) without repetition, the number of geometries, and the sum of J+1 over them. With `every_mode` true the keys are, for each geometry, k = j·m for all j = 0, …, J, and for J > 0 one negative k = −j·m with j between 1 and J. That j comes from random numbers with the fixed start 1, so each call gives the same list. For r₁ = 0 only k = 0 occurs, since such a cell has J = 0 (*`quadtree_of`, conclusion 4, test `cells/skeleton.py:31`*). With `every_mode` false only j = 0, 1, J are taken; `checks/clauses.py:925-927` demands the full list.
*Not covered:* the other negative k.

**Used by.** `count/geometry_stage.py:37`. **Open.** Nothing.

## Other functions

| function | lines | what it is |
|---|---|---|
| `_test_chunk` | 37-42 | glue: calls `check_cells` for a piece of the active cells, with the numbering without deletions |
| `summarize_geometries` | 110-128 | glue: "ok" is true exactly if no result has a failure; the number of failures is counted before the list is cut to six. Demanded at `count/geometry_stage.py:97`. The largest and smallest numbers are for the record |
| `setup` | 131-134 | glue: the setup of block 0 |
| `units` | 150-154 | glue: one name for each number of `activation_levels`; different numbers have different names |
