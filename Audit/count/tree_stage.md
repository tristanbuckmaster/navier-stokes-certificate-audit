# count/tree_stage.py

For each block l = 0, …, l_* the leaf stage has stored one Hermitian matrix for each *leaf*, that is for a mesh cell, or for a cell and one harmonic. This file adds the leaves of one block and eliminates every unknown of the block that no other block and no later step needs. The unknowns that stay are called *kept*. It follows a binary tree of cells; one step of the elimination is a *front*.
It stores for each block: the number of negative directions that were found, a lower bound S_l of what is left on the kept unknowns (the *root*), and the record of all fronts. `count/assembly.py:46-65` hands this to `assembly/final_system.py`, where the blocks are joined.
A large block can be cut into *parts*, lists of cells. Each part is a separate job (`part_run`); the job of the block (`run`) then does the fronts that join the parts.
The arithmetic is in `elimination/block.py` and the files that it calls. Here are the files, the order of the matrices, the shift and the last tests.
A line number without a file belongs to the file named last before it in the same item, else to this file. A test that fails stops the job; nobody in this file catches it. A *unit* is one job of a stage with its folder. F[x] is the value of the form with matrix F at the vector x.

## `index_of_block` (lines 70-84)

Exact, but written like a contract: with several units the callers need that all units use one list of leaves, and no line compares the lists.

**Assumes.**
- The units that `units_of_block` (`count/leaf_stage.py:113-115`) names are all units that made leaves of block l. *Caller: the same list and the same rule `first ≤ l ≤ last` name the units (:33-34). `units_of_block` gives them in the same order as `entries` here (:64-67). That every active cell of block l lies in exactly one of them is the conclusion of `check_cover` (`Audit/count/leaf_stage.md`). In streaming mode (`driver/run.py:195-228`) that test comes after the trees, but before any stage that reads them.*
- Their files are complete and unchanged. *Test :76. It compares the digest of every file with the list written at the end of that job (`driver/store.py:244-258`). A digest is computed once and kept as long as size, time and number of the file stay the same (:156-176). If the arrays of a unit were released, only its texts are compared; then `tree_leaf_reader.listed` refuses to read arrays.*
- All units read the same data files with the same program. *Tests at the end of the run: `final.py:322-323` (one digest for each data file, over all units) and `final.py:717, 738` (one code for each stage).*
- *Used only for conclusion 4:* `block_numbering` depends on l only through the set of active cells (*its contract, `cells/skeleton.md`*); the contract of `add_columns` (`cells/columns.md`); one l_* in all options (*test `count/count.py:105`*); block 0 has read every port folder (*test `assembly/index_checks.py:1216-1217`*).

**Concludes.** Output: one table, the *index* of block l. No file is changed.
1. It has the list of all leaves of the block, each with cell, harmonic key and the numbers of its unknowns; the list of the kept unknowns; whether the matrices are complex; for block 0 also the array `stage`; and the record of the block (`extra`).
2. With one unit it is what this unit wrote, with the same whole numbers and the same doubles; arrays come back as lists (`driver/store.py:420-459`). With several units it is the output of `merge_indexes` (`cells/block_leaves.py:604-614`). The list of leaves, the word "complex", `stage` and the options are then those of the **first** unit. Only the job of the block (`run`) eliminates with this list; it also stores it in `tree` for the later tests. If the block is cut into parts, that job makes the plan of all fronts from this list, but it reads the leaves of those fronts only that belong to no single part. The job of a part makes its plan and reads its leaves with the list of its own unit, see `index_of_part`. So the lists must be equal, and by conclusion 4 they are. That function tests that block, number of unknowns and kept list agree and that no later unit has a cell in common with the first. (Two later units: `count/leaf_stage.py:109`.) The constants of all options are equal outside a short list of options for single blocks (*test `count/count.py:100-109`*).
3. One entry more is added: the folders with the leaf files of block l, one for each unit, in the order of the units.
4. In an accepted run all units of block l have **the same list of leaves**: same cells, same keys, same unknowns in the same order. So the list of the first unit is right for the matrices of all.
5. **The index holds no ball of Arb.** It consists only of tables, lists, tuples, whole numbers, truth values, texts, "nothing", doubles and fractions.

No unit at all: `merge_indexes` fails on the empty list, no result.

**Computes.** Reading and joining of tables. No arithmetic.

**Why.** 1 to 3 are read off from the lines.
For 5: each index is read from a text file with the JSON reader (:80-81). It gives only tables, lists, texts, numbers, truth values and "nothing". `untyped` adds only tuples, fractions and doubles (`driver/store.py:443-459`). `merge_indexes` puts such tables together, and :83 adds a list of texts. A ball cannot have been lost on the way either: the leaf stage writes the file with `typed` and the plain JSON writer (`count/leaf_stage.py:92`). `typed` leaves a ball as it is, and the writer stops at it.
For 4: a unit works with the options of its **first** block (`count/leaf_stage.py:79-81`, `cells/leaf_setup.py:380`), so two units can have different options. For l = 0 both begin at block 0 and have the same. Let l ≥ 1. The skeleton unknowns are the same. The list can differ only by the columns added at `cells/columns.py:272-298`.
Port columns: the port folders of all runs of options add up to the total (`data/read.py:1009-1018`), and block 0 has all of them. So two units with different options do not both have port columns; say the second has none. Hold columns: a unit has either none (if its options name no port and no hold folder, `cells/leaf_setup.py:407`) or the full set H of block l, which depends on the data only.
The kept lists have equal length (`cells/block_leaves.py:608-609`), so h₁ + p₁ = h₂ with h₁, h₂ in {0, |H|}. If h₁ = |H|, then p₁ = 0 and h₂ = |H|. If h₁ = 0 because the first unit has no columns, then p₁ = 0 and h₂ = 0. If h₁ = 0 for another reason, H is empty, so h₂ = 0 and p₁ = 0. In each case both units have the same columns, hence the same lists.

The equality in 4 rests on tests that run later and on the argument above. A direct comparison of the lists at `cells/block_leaves.py:608` would replace both.

**Used by.** `run` at :282. `count/global_stage.py:32` uses it for block 0 and reads only the numbers of the columns κ and ζ.

**Open.** Nothing.

## `index_of_part` (lines 87-101)

Exact. **Assumes.** The block l has an entry number j in the list of ranges. *If not, the function stops at :95.* The files of that unit are complete and unchanged (*test :97, as in `index_of_block`*). **Concludes.** It returns the index that the unit of entry j wrote for block l, unchanged, and adds one folder: the leaf files of this unit. The list of leaves in it is the list of the **whole** block, not only of the part. The matrices of the other parts are not in the folder; if one were asked for, `tree_leaf_reader.path` would stop. So a part uses the list of leaves with which its own matrices were formed. **Used by** `part_run` at :247. That this list equals the one of `index_of_block` is conclusion 4 there. **Open.** Nothing.

## `tree_leaf_reader` (lines 115-167)

It supplies the matrices for the whole elimination, so it is written like a contract.

**Assumes.**
- The folders and the index belong to the same block, and the files are those that the leaf stage wrote. *Caller: only `block_call` at :186, with an index from `index_of_block` or `index_of_part`.*
- The matrices of one cell stand in its file in the order in which the leaves of this cell stand in the list. *Caller: `_write_leaf` (`cells/block_leaves.py:801-827`), whose page concludes it for the list of its own unit. For l ≥ 1 the order is n = −J, …, J, or one leaf "C" for a coupled cell (`cells/skeleton.py:183-188`, kept by `cells/columns.py:293-298`). For block 0 both come from one list (`cells/block_zero.py:469-475`, `cells/block_leaves.py:576-579`).* For a list that comes from another unit: conclusion 4 of `index_of_block`.
- A leaf hides no negative direction: what was eliminated inside the cell was positive definite. *Caller: conclusion of `CellLeaves.run` (`cells/block_leaves.py:256-442`, page item (d)); for block 0 test `cells/block_zero.py:417`.* This function does not look at it; it only writes zeros.

**Concludes.** Output: a function `read_leaf` with two marks, the block number and the rule `as_form`. Nothing else is changed. For leaf number i of the list let k be the number of earlier leaves with the same cell. `read_leaf(i)` returns:
1. The k-th pair of the file of this cell: two lists of doubles, bit for bit as stored, and the order n. They are the lower triangles, row by row, of H_i and L_i. *Tested here:* the first list has exactly n(n+1)/2 entries (:155-156, in whole numbers). *Tested later:* the second list has the same length (`elimination/block.py:52`); n is the number of unknowns of leaf i, and the type is real or complex as the block needs (`elimination/numeric.py:183-185`). For a leaf that is packed first only n is tested (`elimination/stored_forms.py:642-644`); its type rests on the leaf stage, which stores real pairs for l = 0 and complex ones for l ≥ 1. An entry that is infinite or "not a number" sets the fault word when it is added (`elimination/kernels/factor.cu:358-360, 369`) or packed (:130-131, 139). Both run on the main stream. So `run` can conclude that all leaves were finite, see conclusion 6 there.
2. The numbers 0 and 0: negative directions and free unknowns inside the leaf. These are **constants**. They are not measured, so later tests that they are 0 show nothing.

So leaf i stands for the Hermitian matrix F_i whose lower triangle is that of H_i + L_i (`elimination/block.py:42-73`).

*What stops the function:* a unit whose arrays were released (:136-138); a file that lies in no folder or in two (:145); a file that is not in the list of its unit (:147); a missing entry of the file. The digest itself is not compared here but shortly before, at :76 or :97.

*Branches.* The second branch (:158) reads full matrices. It is not taken: `cells/block_leaves.py:814-819` stores every square pair as triangles, and all pairs are square.

*The rule `as_form(i)`* is true if the leaf has at least 1500 unknowns and is the only leaf of its cell (block 0) or has the key "C" (l ≥ 1). Then `elimination/block.py:340-348` packs the leaf into the integer format before it is added. It chooses a route only. Both routes must be covered by the contract of `eliminate_block`.

*Threads.* Six threads of `elimination/block.py:319, 331` call `read_leaf` at the same time. They share only the table of file lists. Two threads may both fill the same entry, with the same value. For large leaves each thread unfolds the triangles on a stream of its own (`elimination/block.py:281-287`); that work calls no kernel that writes the fault word.

**Computes.** Reading and counting. No rounding.

**Why.** n = (⌊√(8N+1)⌋ − 1)/2, rounded down, with the integer square root. If N = n(n+1)/2 then 8N+1 = (2n+1)², so n is found exactly. For any other N the test fails. N = 0 gives n = 0.

The file has no name of the leaf at its matrices, and the reader compares none; only the order n is compared later. So the place k rests on the two suppliers under *Assumes*.

**Used by.** `block_call` at :186 and :197. The function `read_leaf` is called at `elimination/block.py:278`, `as_form` at :340.

**Open.** Nothing.

## `block_call` (lines 170-198)

It supplies every argument of the elimination, so it has a contract.

**Assumes.**
- `index` is the index of block l with its folders. *Callers: `run` at :285 and :305 with `index_of_block`; `part_run` at :249 with `index_of_part` — there for the block number that it has read, see `part_run`, Why.*
- The options `parts`, `part`, `part_results`, `handed_dir`, `block_data` fit together. *The same callers.*
- The tree has each cell with leaves exactly once. *`symbolic_fronts` tests it on the same tree and the same leaves before anything is computed (`elimination/symbolic.py:90, 118`). The whole order is tested again from the stored tree and index by `check_elimination_order` (`assembly/index_checks.py:1616-1675`; block 0 at :673-681, the others at :862-884).* So the tree from the data file is a proposal.
- **Contract of `eliminate_block`** (`elimination/block.py:182-409`), in this form (E). Let F_i be the matrix of leaf i, x a vector with one entry for each unknown that occurs in some leaf of the block (real for l = 0, complex for l ≥ 1), S the root. Let τ_f be the shift and λ_f the largest loss of front f in the returned record, n the returned number of negative pivots, a_p whole numbers. Then
 Σ_i F_i[x] + Σ_(j ≤ n) |c_j(x)|² ≥ Σ_(p not kept) g_p·|x_p|² + S[x kept]
 with linear functionals c_j and numbers g_p > 0. For a pivot p of front f: g_p ≥ (τ_f − λ_f)·4^(a_p) if the front was done as a dense matrix; in the packed way τ_f is replaced by the double just below it, and g_p is larger than this (`elimination/numeric.md`, conclusion 2). A front without pivots gives no term. S is the stored form **minus** its stored losses. Row j of S belongs to the j-th kept unknown.
- The numbers of the unknowns in the leaves are ≥ 0 (`symbolic_fronts` needs this and does not test it). *For l ≥ 1: `block_numbering`, conclusion 4 (`Audit/cells/skeleton.md`), and `add_columns`, conclusion 1 (`Audit/cells/columns.md`). For all blocks a later test: the numbers are compared with a new computation, `assembly/index_checks.py:422-432, 828-842`.*
- **The diagonal of each leaf is real,** in H and in L. *Caller: the leaf stage, `CellLeaves.run`, conclusion (f) (`Audit/cells/block_leaves.md`). `eliminate_block` needs this for a leaf that is packed first (`as_form` true), since no line tests it there.*
- What `eliminate_block` asks: 0 < shift ≤ 10⁻⁹ (*test `elimination/numeric.py:108`; here the constant of line 26*); at most 65,536 rows in one pass over the rows below the pivots (*contract of `tile_sizes`, `Audit/elimination/numeric.md`; test after the run `checks/clauses.py:906-913`, on the stored record of every block: for each front n − k ≤ 65,536 or k ≥ 5,723*); a limit for the number of parts of one front (*not tested; on this data it holds, see Open*); no lost failure report in large fronts (*by reading: `Audit/Common/Assumptions.md`, section 8, N27 (e)*); exactly one card (*test `driver/worker.py:277-288`, with `driver/stages.py:51-53`*).

**Concludes.** Outputs: the restricted tree; the set of cells; the result of `eliminate_block`; the largest number of bytes in host memory. Changed: the recursion limit of Python, which is only raised; the folder `fronts`, in which the elimination may put a few fronts as samples for `checks/fronts_stage.py`; for a part also the files `complement_g` in the folder of the unit; the global list `COLUMN_RULE` (set in `elimination/block.py:208-211`); both fault words; the memory of the card, which is taken for the whole process, with the emptying of its cache switched off (`elimination/numeric.py:41-54`). The result satisfies (E) for the leaves in `index` with these arguments:
- shift δ = the double next to 10⁻¹⁹, which is slightly smaller than 10⁻¹⁹. A front can be repeated with 100δ and once more with 10⁴δ (`elimination/numeric.py:346-352`). So τ_f ≥ δ, not τ_f = δ. A larger shift is safe in (E).
- kept unknowns and real/complex as in the index; `stage` only for l = 0, where it orders the pivots.
- each leaf as (cell, key, numbers of its unknowns), in the order of the index, so number i means the same leaf in the list and in `read_leaf`.

*Options.* Only memory: the sizes `device` and `card` and the host bytes. They choose between routes of the elimination and its pass sizes. They cannot change (E), if the contract of `eliminate_block` covers all routes. The number of columns (`columns_of`) changes only the choice of scales. With parts, (E) holds after `run` has joined them.

**Computes.** No arithmetic on matrices here.

**Why.** (E) is the contract of `eliminate_block`. So it is enough to go through what that function assumes (`Audit/elimination/block.md`).
- *Leaves and kept unknowns.* :193 hands on cell, key and numbers of each leaf, in the order of the index, and :194 the kept list. That the numbers in a leaf are different, and that each kept unknown occurs once and in some leaf, is tested inside (`elimination/symbolic.py:48, 50`).
- *Tree.* Each end of the restricted tree is a cell with leaves, by `restrict`. That each such cell stands there exactly once is tested inside (`elimination/symbolic.py:90, 118`). Without any leaf the maximum at `:45` there stops the call.
- *Matrices.* `read_leaf` is made at :186 from the same index and its folders. So number i means the same leaf in both lists, and by `tree_leaf_reader`, conclusion 1, `read_leaf(i)` gives F_i. The mark `complex` is false for block 0 and true for the others (`cells/block_leaves.py:584, 601`), and the leaf stage stores real pairs for block 0 and complex ones for the others (conclusion (f) named above). So type and mark agree. The diagonal is real by assumption. `as_form` may give any answer.
- *Shift.* The double next to 10⁻¹⁹ is δ = 10⁻¹⁹·(1 − 2.5·10⁻¹⁷), computed in fractions. So 0 < δ ≤ 10⁻⁹. By `eliminate_fronts`, conclusion 3, τ_f is δ, RN(100δ) or RN(100·RN(100δ)). Rounding keeps order, so τ_f ≥ δ.
- *Arena and card.* The arena is new (:192): nothing of it is used and it has no journal (`elimination/stored_forms.py:147, 153, 162`; tested again at `elimination/block.py:216`). One card: the test named above.
- *Parts.* What is asked if the block is cut into parts is an assumption here, and `part_run` and `run` supply it.

The sizes `device`, `card` and the host bytes enter only the arena and three numbers of memory (`elimination/block.py:223-230`): the largest order of a dense front, a reserve, and how much is read ahead. (E) holds for each choice, since the contract of `eliminate_fronts` covers the dense and the packed way. The number of columns enters only `COLUMN_RULE` (`:208-211` there), so only the choice of exponents. The other outputs are read off: :181 takes a maximum, so the recursion limit is only raised, and :198 returns the tree and the cells that were used. ∎

**Used by.** `part_run` at :249, `run` at :285 and :305.

**Open.**
- **[warning]** *Number of parts of one front.* The elimination pays for the sum of the losses of the parts with a factor that is enough for about 2²⁰ parts. No line counts them. It is row 24 of `LIMITS.md`. Relies on it: `run`, `part_run`. *A limit by hand:* the parts of one front stand for disjoint sets of leaves, and none is empty (`Audit/elimination/symbolic.md`, `symbolic_fronts`, conclusions 3 and 4). So a front has at most as many parts as the block has leaves. In a block l ≥ 1 a coupled cell K has one leaf, and an uncoupled one has 2J_K+1 (`Audit/cells/skeleton.md`, `block_numbering`, conclusion 3). In block 0 it has at most J_K+1 (`cells/block_zero.py:332`). The data have 2,548 cells (`LIMITS.md`, section 0). No line was found that limits J_K. *Certified run:* cannot reach it on this data. The sum of 2J_K+1 over all cells is 44,716 (`LIMITS.md`, section 0), so no block has more leaves than that, and 2²⁰ = 1,048,576. What is left is a missing test for other data.

## `decoded` (lines 216-228)

Exact. It undoes the writing of numbers as text: if a value was stored by `encode` (`driver/store.py:32-49`) and read again, `decoded` gives it back. Doubles come back bit for bit (hexadecimal text), also ±0 and ±∞; "not a number" comes back as "not a number"; whole numbers, truth values and "none" are unchanged; lists and tables are done entry by entry. Tuples come back as lists and the names in tables as text; `elimination/block.py:124-141, 380-389` allows for both. **Assumes.** No text in the value looks like a number, that is begins with 0x or −0x or is one of the three words inf, −inf, nan. *Caller: only `run`, line 294 here, with what `part_run` stored; the only texts there are names of arrays (`elimination/block.py:112-117`), such as "expo" and "sur".* Callers use: loss, shift and counts of each front of a part are exactly those that the part computed. **Open.** Nothing.

## `part_run` (lines 243-254)

**Assumes.**
- `unit` is a name made by `part_name`: "l", the block number with at least two digits, "_p", the number j of the part. *Caller: `driver/worker.py:376` with the plan made from `part_units` (`driver/stages.py:51`); in streaming mode `driver/run.py:217-220` makes the same names and tests that they are in the plan.*
- The contracts of `index_of_part` and `block_call`.
- The block number l is at most 99, so that the number read from the name is l. `run` needs this; the statement under *Concludes* about the number l' that is read does not. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27). No line tests it, see Why.*
- The lists of cells of the entries of the block are disjoint. *Test `elimination/block.py:86`.* A leaf whose cell is in no list stops the job (:94). An entry without a list of cells, next to other entries, stops it at line 106 here.

**Concludes.** Output: files in the folder of the unit. `part` has the numbers and arrays of the complements that this part hands on, the record of its fronts and leaves, the counts and the peak of host memory. The panels of each complement g are in a file `complement_g`. The folder `fronts` has samples. Nothing is returned.
What is true of them: let l' be the number that is read from the **second and third character** of the name (:245). The files are the result of the fronts of part j of block l', computed with the leaves of block l' that the unit of entry j holds. That is: let i run over the leaves of these fronts, p over their pivots, and g over those of these fronts whose complement goes to a front outside the part. With the stored count n of negative pivots
 Σ_i F_i[x] + Σ_(j ≤ n) |c_j(x)|² ≥ Σ_p g_p·|x_p|² + Σ_g S_g[x on the unknowns of g], all g_p > 0.
 S_g is the stored complement minus its losses. If l ≤ 99 then l' = l, and this is what `run` needs. **If l ≥ 100 it is not**, see Why.
No loss and no count is tested here. `run` tests them after joining.

**Computes.** The fronts all of whose leaves lie in part j, without the last front (`elimination/block.py:76-101`), as in `block_call`.

**Why.** *The number of the block.* The name is "l", then l with at least two digits, then "_p", then j. "_p" occurs once, so :246 gives j for every j. The second and third character are the first two digits of l. For l ≤ 99 these are all digits (perhaps with a 0 in front), so l' = l. For l ≥ 100 at least one digit is missing, so l' < l.
*The call.* Line 247 gives the index of block l' from the unit of entry j, with the folder of this unit (`index_of_part`). Line 249 calls `block_call` with block l', this index, the lists of cells of all entries of block l' in their order (`parts`), and the whole number j. So the options fit together: `eliminate_block` does part j (`elimination/block.py:239`) and writes the panels of the complements into the folder of this unit. The inequality is its conclusion for one part.
*The leaves.* By `part_of_fronts` every leaf of these fronts belongs to a cell of entry j. If the file of such a cell is not in the folder of this unit, `tree_leaf_reader.path` stops.
*No front.* If no front belongs to the part, the lists of fronts and of complements are empty and the inequality says 0 ≥ 0. The leaves of its cells then lie in fronts of the last job, and `run` reads them itself.
*Storing.* Line 253 adds one number under a name that `eliminate_block` does not use (`:377-378` there). Line 254 stores arrays without change and doubles as hexadecimal text; `decoded` gives them back. ∎

*A part of block 100 is computed from block 10.* The name of part 0 of block 100 is "l100_p0"; line 245 reads the two digits "10". The leaves, the kept unknowns and the tree of block 10 are used, and the result is stored under the name of block 100. `run` for block 100 takes it (:288-294).
*Smallest example.* Unknowns x₁, x₂, u. Part 0 has x₁, u; part 1 has x₂, u. In block 10 both parts have the matrix [[1, ½], [½, 1]]. In block 100 part 0 has [[−1, ½], [½, 1]] and part 1 has [[1, ½], [½, 1]]. True count for block 100: the pivots x₁, x₂ are −1 and 1, and then u has (1 + ¼) + (1 − ¼) = 2 > 0. That is one negative direction. The program uses the parts of block 10: pivots 1 and 1, then 2·(1 − ¼) = 3/2, and counts none.
*The size matters.* As written, each part has only two unknowns. A set of fewer than 1500 unknowns waits (`elimination/symbolic.py:35, 72`), so such a part does no front of its own, and the job of the block would read the right leaves of block 100. Add to each part 1498 more unknowns of its own, with the identity matrix, in both blocks. Then each part has 1500 unknowns and eliminates x₁ or x₂ itself; u is left for the last front, and the counts are as above.
*Not noticed* if both blocks have the same cells, orders and columns: the tests compare only names, numbers of unknowns and counts (`elimination/numeric.py:280-284`, `elimination/block.py:391-397`, lines 315-319 here, `assembly/index_checks.py:1561-1562`). The final test can then pass although a negative direction is missing. Equal cells are forced: `checks/clauses.py:806-807` demands that every cell is active in every block. The job stops if block 10 has fewer parts than block 100 (line 95 or 106 here), or if the arrays of its leaves are already deleted (line 136), as streaming mode with release does.
*Other blocks:* the number that is read is that of the first two digits, so block 257 is taken for block 25.
*Relies on it:* `run`, then `sweep_phase` (`assembly/final_system.py`) and the final count.
*Certified run:* only if l_* ≥ 100 and a block from 100 on lies in two or more ranges of `leaf_ranges.json`. That some blocks are computed in parts is said in the program's `README.md` (lines 14, 26: tree parts of about 10 TB). l_* is a number in the data (`data/read.py:1143`), and no line was found that limits it. **On this data this does not occur:** the blocks are 0 to 78 (read in the data, `LIMITS.md`, section 0; `Audit/Common/Assumptions.md`, section 8, N27). For other data l_* ≤ 99 in `count/final_parameters.json` excludes it. To repair it, all digits before "_p" must be read, as line 281 here does for whole blocks. `checks/fronts_stage.py:11` has the same two digits; there it only leaves out samples.

**Used by.** `driver/worker.py:376`. The files are read by `run` (lines 289-302 here), `part_merge` (line 262 here) and `checks/fronts_stage.py:23-32`.

**Open.** Nothing of its own. Handed on: the **[warning]** under `block_call`.

## `run` (lines 274-337)

**Assumes.**
- `unit` is "l" and the number of the block. All digits are read (:281), so a block from 100 on is right here. *Caller: `driver/worker.py:376` with the plan made from `units` (`driver/stages.py:53`).*
- The contracts of `index_of_block` and `block_call`. So (E) is assumed as the contract of `eliminate_block`.
- With several parts: the files of part j are the result of the fronts of part j of **this** block. *Caller: `part_run`. Its page concludes this only for l ≤ 99.* For l ≥ 100 with parts it is false (see `part_run`, Why). No test of `run` compares the block number of a part with its own; `sweep_phase` and the final count rely on it. On this data the last block is 78. So it is *taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27)*. That all parts are complete and unchanged: *test :289-290 and the digests at :293 and :301.* That each part uses the same list of leaves as the block: *conclusion 4 of `index_of_block`.*

**Concludes.** Outputs: the files `root` (numbers and arrays), `tree`, `block` in the folder of the unit; the folder `fronts`; with parts the folder `handed`, with links to the complements of the parts. Nothing is returned. If a line fails, the unit is not marked as finished, and no reader takes its files. If the function returns:
1. **Bound.** Let M_l be the sum of all leaves of block l, each extended by 0, on the unknowns that occur in at least one leaf. (A number that occurs in no leaf, such as a removed datum, is no unknown here.) Let t_l be the stored number `n_neg`. There are t_l linear functionals c_j and numbers g_p > 0 with
 **M_l[x] + Σ_(j ≤ t_l) |c_j(x)|² ≥ Σ_(p not kept) g_p·|x_p|² + S_l[x kept]** for every x (real for l = 0, complex for l ≥ 1).
 S_l is the stored root minus its losses. Row j of the root belongs to entry j of `kept`.
 Hence, if S_l is positive definite, M_l has at most t_l negative directions, counted over the real numbers for l = 0 and over the complex numbers for l ≥ 1.
2. **Losses.** Every front with pivots has a loss λ_f < δ ≤ τ_f, with δ from line 26. So the test here implies g_p > 0 for every pivot: in the dense way g_p ≥ (δ − λ_f)·4^(a_p); in the packed way g_p > (δ⁻ − λ_f)·4^(a_p) ≥ 0, where δ⁻ is the double just below δ. A loss of the root is below δ plus the rounding of the storage, at most n·2⁻⁹⁰ in all for n kept unknowns, real or complex, in the scale of its row (`elimination/stored_forms.py:489-490`, `elimination/factor.py:1157`; a new scale at :482-486 of the first file is never smaller, so it does not make a loss larger).
3. **Counts.** t_l is a whole number ≥ 0, the sum of the negative pivots of all fronts, and the same in `root` and `block`. The two counts "inside the leaves" are 0.
4. **Record.** `block` lists every front once, in order, with number, order, number of pivots, negative pivots, loss, shift and margin. `tree` has the restricted tree and the index that were used, and no ball of Arb is in them. The later tests of the order and of the unknowns are made on this stored tree and index.
5. `kept` in the root is the kept list of the index, together with the record `extra` of the index. If an unknown is kept, **the root is a real stored form for l = 0 and a complex one for l ≥ 1**. *Conclusion 2 of `eliminate_block` (`Audit/elimination/block.md`) with the mark `complex` of the index, which is false for block 0 and true for the others (`cells/block_leaves.py:584, 601`) and is handed over at :194.* `FinalSystem` needs this.
6. **Every stored leaf of the block was finite,** in H and in L, on the whole lower triangle. This holds for coupled and uncoupled leaves; with parts it is about the leaves that were read.

If no unknown is kept, the root is an empty form (`elimination/block.py:394, 399`) and the last term of the bound is 0.

*What rests on later tests.* Conclusions 1 and 2 are meant for a run that ended with PASS. The limit for the rows of a pass is tested only at `checks/clauses.py:906-913`, on the record that this function stores. With several ranges the equality of the lists of leaves (`index_of_block`, conclusion 4) also rests on later tests. There is no circle: these tests read only whole numbers of the plan, options and lists, and no bound.

*Branches.* One range for the block (:284-286): everything in one call. Several (:288-308): the parts are read, their complements linked, and only the fronts that belong to no single part are done now. The record is then joined: losses by the maximum, counts by sums, lists put together (`elimination/block.py:380-389`), and it is tested that every front and every leaf is there exactly once (:391-393). (E) for the whole block follows by adding the inequalities of the parts, since each complement is used once.

**Computes.** The elimination is in `block_call`. The tests here:
- :312 the two leaf counts are 0. They are sums of the constants of `read_leaf`, so this shows nothing. That a leaf hides no negative direction is a conclusion of the leaf stage.
- :314 the largest loss of all fronts is below δ. An infinite loss fails. "Not a number" would be lost in the maximum (`elimination/numeric.py:363`), but see the next test.
- :317 for each front with pivots the loss is below its own shift. "Not a number" fails. Together with :314 each such loss is a true number below δ, which is more than "below its own shift", since the shift may have been raised.
- For a front without pivots :317 asks nothing. Its loss (`elimination/numeric.py:332-336`) is finite by the contract of `eliminate_fronts`, and line 314 asks that it is below δ. The losses of its complement are tested again when a stored form is used as a leaf or as a root (`elimination/stored_forms.py:603-609`, `assembly/final_system.py:311-314`).
- :318 the negative pivots of the fronts add up to the count, in whole numbers.
- :315 the kept list is compared with itself (`elimination/block.py:404` writes back its argument), which shows nothing. The number of leaf records equals the number of leaves.
- :303 the parts agree on one memory size for the last job. No bound depends on it.

**Why.** Let no line fail. Then every test was passed.

*The inequality, one range.* Line 281 reads all digits, so l is the number of the block. `block_call` with the index of the whole block gives (E) for all its leaves.

*The inequality, several ranges.* `eliminate_block` asks that the calls for the parts and this call fit together. For blocks where `part_run` has read the right number:
- *Same plan.* The lists of leaves are equal (`index_of_block`, conclusion 4). So the sets of cells are equal, and `restrict` makes the same tree from the same stored tree. The kept lists are equal (*test `cells/block_leaves.py:609`*). The array `stage` has only ones (`cells/block_zero.py:379`). The lists of cells of the parts come from the same function, the shift is the same constant. Hence `symbolic_fronts` makes the same fronts in every call (its conclusion 7).
- *Same matrices.* Every file of a leaf unit and of a part has its listed digest (:76, :97, :293, :301).
- *Results in order.* :288 and :292 go through j = 0, 1, … . `decoded` gives back every double.
- *Complements.* :298-302 link each file `complement_g` of each part. A name that occurs twice stops the link. A file that is missing stops the reader.

Then conclusion 1 of `eliminate_block` for the top is (E), with i over all leaves of the block and n the sum of the counts of all calls.

*1.* n is the number `n_neg` that line 322 stores, and Σ_i F_i[x] = M_l[x]. The root is stored word for word, its row j belonging to entry j of `kept` (conclusion 2 there). Now let S_l be positive definite, and let V be a space of vectors with M_l[x] ≤ 0. If x in V has c_j(x) = 0 for all j, the left side is ≤ 0. The right side is > 0 for x ≠ 0. So x = 0, and t_l linear conditions leave only 0 in V. Hence V has dimension at most t_l.

*2, the pivots.* The largest loss is `sur`. It is formed by maxima from the losses of all fronts of all calls (`elimination/numeric.py:363`, `elimination/block.py:383`). These losses are finite (`eliminate_fronts`, conclusion 5), so by :314 each is below δ. Entries 2, 4 and 5 of a row of the record are k, λ_f and τ_f; for k > 0 test :317 fails for "not a number" and asks λ_f < τ_f. λ_f is at least the loss at each pivot, and τ_f ≥ δ (`block_call`). In the packed way τ_f is replaced by the double just below it, which is at least δ⁻; and λ_f < δ means λ_f ≤ δ⁻. This gives the two bounds of g_p.

*2, the root.* It is the complement of the last front, so its loss λ before storing is below δ, or 0 in the dense way with pivots, where the losses are already taken off. Let n be the number of kept unknowns, and cx = 0 or 1. Storing adds n(cx+1)·2⁻⁹² ≤ n·2⁻⁹¹ and multiplies by σ = 1+2⁻³⁰, once, or twice if the scale is changed; then 2⁻⁹⁰⁰ is added too. As δ < 2⁻⁶³, the stored loss exceeds δ by at most 2·2⁻³⁰·δ + n·2⁻⁹¹, up to a factor 1+2⁻²⁸ and 2⁻⁸⁹⁹. This is below (2⁻⁹² + n·2⁻⁹¹)(1+2⁻²⁷) < n·2⁻⁹⁰.

*3.* :318 demands that the counts of the fronts add up to the count in the record and to the one in `root`; `block` stores the former. Each count is a number of pivots, so it is ≥ 0. :312 is the statement on the leaves.

*4.* `elimination/block.py:391` demands that the numbers of the fronts are 0, 1, …, N−1 in this order. The seven entries of a row are those of conclusion 5 of `eliminate_fronts`. Line 323 stores the tree that `block_call` returned and the index that it received; only the entry with the folders is taken out (:321). Between :282 and :323 nothing is added to the index and nothing in it is changed: `eliminate_block` copies the record `extra` into a new table (`elimination/block.py:404`). `untyped` gives tree and index back (`Audit/driver/store.md`). That page asks that no ball of Arb is in the object, and no line here tests it: `Store.put` would write a ball as a table of two texts, without a stop, and it would not come back as a ball. For the index the supplier is conclusion 5 of `index_of_block`. The tree is made by `restrict` of lists and of cells, which are tuples of whole numbers (:46-51). `typed` leaves only tables with text keys, lists, texts, whole numbers, truth values and "nothing", and `encode` in `Store.put` does not change these.

*5.* `elimination/block.py:404` writes the kept list that it received, and all entries of `extra`, into the numbers of the root. The type is conclusion 2 of `eliminate_block`.

*6.* Every leaf is a part of exactly one front (`Audit/elimination/symbolic.md`, `symbolic_fronts`, conclusion 4), and each was loaded exactly once (*test* `elimination/block.py:391-393`). There are three ways into the front, and each tests every entry of the lower triangle.
- *Packed at loading* (`as_form` true): bit 4 is set at `elimination/kernels/factor.cu:130, 139` and read at once, in `pack_form` (`elimination/stored_forms.py:523`) and at `elimination/block.py:345`.
- *Added in the dense way:* `add_lower` sets bit 4 (`elimination/kernels/factor.cu:358-360, 369`; a comparison with "not a number" is false). It is read at `elimination/factor.py:1291` for a front with pivots, and in `pack_form` for a front without.
- *In the packed way* a leaf that is not packed is first added to an empty matrix, which is then packed (`elimination/numeric.py:290-296`). `pack_form` reads the bit.

All this is on the main stream, so nothing here rests on the argument for several streams (`block_call`). A front that is tried again adds the same leaves again (`elimination/numeric.py:346-354`), so the bit is set again, and after the last try the job ends without a result. ∎

**Used by.** `driver/worker.py:376`. The files are read by:
- `count/assembly.py:52-64`, then :126-130 (roots into the final system), :143 (index and tree into the tests of the lists), :152-154 (counts equal to those of the final system);
- `assembly/index_checks.py:1547-1567` (counts and number of fronts) and `assembly/index_layout.py:279-286, 313-329`;
- `checks/clauses.py:906-914` (order and pivots of each front);
- `count/count.py:323-325` (index of block 0, list of blocks);
- `checks/fronts_stage.py:18-33` (samples), and `merge`, line 344 here.

**Open.** Nothing of its own. Handed on: the **[warning]** under `block_call`.

## Other functions

| lines | function | kind | what it does |
|---|---|---|---|
| 39-52 | `restrict` | proposal | cuts the tree down to the cells that have leaves; a node with one empty side becomes its other side. Decided by `elimination/symbolic.py:90, 118` and `assembly/index_checks.py:1616-1675`: every leaf once, no pivot before all its leaves are in |
| 55-61 | `columns_of` | glue | number of columns at the end of the order. It only steers scales (`elimination/stored_forms.py:71-79`). For block 0 it can be too large, since the unknowns of the ports are already in the groups (`cells/block_zero.py:286-296, 370-373`); no bound depends on it |
| 64-67 | `entries` | glue | the ranges of `leaf_ranges.json` that contain block l, with their numbers, in the order of the file; the same rule as `count/leaf_stage.py:113-115` |
| 104-106 | `parts` | glue | the lists of cells of these ranges, in the same order; part j is entry j. Tested: disjoint and complete, `elimination/block.py:86, 94` |
| 109-112 | `host_bytes_of_part` | glue | host memory for a part; no bound depends on it |
| 134-141 | `tree_leaf_reader.listed` | part of `tree_leaf_reader` | the file list of a unit; refuses a unit whose arrays were released |
| 143-148 | `tree_leaf_reader.path` | part of `tree_leaf_reader` | the one file of a cell; refuses none, two, or one that is not in the list |
| 150-158 | `tree_leaf_reader.read_leaf` | part of `tree_leaf_reader` | the matrix of leaf i and two zeros |
| 160-163 | `tree_leaf_reader.as_form` | part of `eliminate_block` (`elimination/block.py`) | whether a leaf is packed before it is added |
| 201-205 | `plain_file_name` | glue | refuses a name with a path in it |
| 208-209 | `part_name` | glue | name of part j of block l; different pairs have different names. The reading back is wrong from block 100 on, see `part_run` |
| 212-213 | `block_name` | glue | name of block l; different blocks have different names |
| 233-240 | `part_units` | glue | the names of all parts of the blocks that lie in more than one range |
| 257-264 | `part_merge` | glue | requires that all parts are complete and copies their numbers; nobody reads the copy |
| 269-271 | `units` | glue | the names of the blocks 0, …, l_* |
| 340-346 | `merge` | glue | one line for each block: number, negatives, largest loss, cells, kept. Used by `count/assembly.py:52`, `checks/clauses.py:907`, `count/count.py:325` |

No function of this file is without a caller.
