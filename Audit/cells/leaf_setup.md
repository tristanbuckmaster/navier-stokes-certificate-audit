# cells/leaf_setup.py

This file fixes, before any matrix of a cell is formed, the numbers and rules that all of them share. It reads the options of a run of blocks. It gives for each cell K and each mode (n,l) the lower bounds of five weights, for each block l the weight τ of its rows, and for each cell the last block on which it is active. It says which blocks are near enough to exchange columns. It hands on the stored columns of each cell.
It has two rounding functions, `binary32` and `shade_down`. All other numbers here are read, compared or chosen, not computed.
The results go to the matrices of the cells (`cells/leaf_data.py`, `cells/block_leaves.py`, `cells/block_zero.py`, `cells/columns.py`), to the numbering (`cells/skeleton.py`) and to the checks (`checks/`, `count/`, `assembly/`).

**Notation.** u = 2⁻⁵³. RN is rounding to the nearest double. K is a cell. A mode is a pair (n,l) of integers, l is its block. l\* is the last block of the options. A *run* is a stretch of blocks that share one set of weights. J is the largest |n| that a cell resolves. The constant UP of line 21, with which other files round upwards, is the double 1+4504·2⁻⁵² > 1+10⁻¹². "Line 25" is a line of this file. A number in the form `:25` belongs to the file named last before it. "Stops" means that a `require` or a Python error ends the call without a result.

## `binary32` (lines 24-26)

**Assumes.**
- The library rounds a double to the nearest number with 24 binary digits. *Specification: IEEE 754; `Audit/Common/Assumptions.md`, section 8, N13; source of NumPy 2.5.5.* The callers need less: only that equal inputs give equal results.

**Concludes.** One output, the returned double r. Nothing is changed.
1. r is a number with 24 binary digits in the range of the 32-bit format, or ±∞, or not a number. As a double it is exact.
2. The same input gives the same r.
3. Nothing is claimed about the distance from r to the input, and **nothing about its sign or finiteness**: r = 0 for |v| ≤ 2⁻¹⁵⁰, r = ±∞ for |v| ≥ (2−2⁻²⁴)·2¹²⁷.

This is enough. Each result is a *free number*: a length ℓ or η, a share β, a weight τ. The inequalities in which it stands hold for every positive value, and all later formulas use r itself, not the input. So the callers need, beside 2, that r is positive and finite. Not this function but later tests supply it, on r itself:

| number | formed at | tested at |
|---|---|---|
| ℓ | `cells/leaf_data.py:255`, `cells/suprema_stage.py:69` | > 0: `cells/charges.py:224` with `:315`, `assembly/index_checks.py:944`; finite: `driver/store.py:436-438` |
| β of a shift | `cells/leaf_data.py:88` | `assembly/index_checks.py:960-962` |
| η | `cells/leaf_data.py:128` | `assembly/index_checks.py:1031` |
| τ | `cells/leaf_data.py:381`, `:440`, `:464` | `assembly/index_checks.py:1078` |

For β, η and τ the tests at `assembly/index_checks.py` turn the number into a fraction first. That stops for ±∞ and for "not a number"; for β line 88 of `cells/leaf_data.py` does so already. For ℓ it is different: the two tests compare doubles, so "not a number" fails, but +∞ passes. An infinite ℓ stops when the record of the cell is stored (`count/leaf_stage.py:92`, `driver/store.py:436-438`). The test at `cells/charges.py:224` is on the ℓ that this file makes itself; line 315 there demands that the ℓ of the cell is equal to it. `cells/suprema_stage.py:69` uses the same formula as `cells/charges.py:188`, so it has the same number. That these tests have passed is demanded at `count/assembly.py:144` and `count/count.py:62`. In addition `checks/underflow.py:178` tests for ℓ, η and τ that r = 0 only if the input is 0, and that otherwise |r| > 10⁻³⁰; +∞ passes this test.

**Computes.** r = v rounded to 24 binary digits, to nearest, ties to even.

**Why.** Conclusions 1 and 2 are the specification.

**Used by.** `cells/suprema_stage.py:69`; `cells/leaf_data.py:88`, `:128`, `:183`, `:255`, `:322`, `:381`, `:440`, `:464`; `checks/side_conditions.py:420`; `checks/selftest_stage.py:1247`. The call at `cells/leaf_data.py:183` makes a number that is read only when no closing matrix is given (`cells/band_closing.py:304-309`); line 107 of `cells/leaf_data.py` always gives one. At `cells/leaf_data.py:322` and `checks/side_conditions.py:420` the result is the nominal τ of a mode, from which only free numbers are made.

**Open.** Nothing.

## `shade_down` (lines 29-31)

**Assumes.**
- x is a double, or a fraction that is 0 or has size at least 10⁻²⁰⁰. *Caller: the five weights of `BlockRules.weights` are exact doubles (its conclusion 1); they come in at `cells/leaf_data.py:270` and, through `mode_charges`, at `cells/charges.py:327-336`. The only other inputs are the five default weights θ−c, 1−θ, 0, 1/4−c·w₀, 0 (`cells/leaf_data.py:262-263`), at `:294` and `:332`. By the test at lines 175-178 the numbers c, w₀, θ are fractions with denominators at most 1000. So a default weight is 0 or has size at least 1/(4·10⁶).*

An input that is too large for a double, infinite or not a number cannot occur: a fraction has none of these values, and its conversion stops if it is too large.

**Concludes.** One output, the returned double r. Nothing is changed.
1. r ≤ x.
2. If x > 0 then r > 0. If x = 0 then r = 0.
3. r is finite if x ≥ −1.797·10³⁰⁸. Below that r can be −∞ (example: the most negative double). Then 1 is still true.

How close r is to x is not claimed; no caller uses it. It costs only sharpness. The callers need 1 for all five weights, since they stand on the side of the lower bound, and 2 for the two weights of the energies. `mode_charges` also asks for 3. No line tests a lower limit for the weights a_s and a_v by itself, but the rerun of the same numbers demands that every product and quotient stays below 10³⁰⁰ (`checks/underflow.py:206`, `checks/underflow_stage.py:42`), and r = −∞ would give an infinite one.

**Computes.** With y = RN(x) and the double γ = RN(10⁻¹⁵), which lies between 9u and 9.01u: r = RN(y − RN(γ|y|)).

**Why.** Put t = RN(γ|y|) ≥ 0. *If x is a double*, then y = x and x−t ≤ x; rounding keeps order, so r ≤ x. *If x is not a double*, then |x| ≥ 10⁻²⁰⁰, so each step has relative error at most u, and t ≥ 9u|y|, since γ(1−u) > 9u. For x > 0: r ≤ x(1+u)²(1−9u) < x. For x < 0: r ≤ −|x|(1−u)²(1+9u) < x. *Sign:* for y > 0 we have t ≤ γy(1+u) + 2⁻¹⁰⁷⁵ < y, since y ≥ 2⁻¹⁰⁷⁴. The difference of two different doubles does not round to 0. *Finite:* for −1.797·10³⁰⁸ ≤ x < 0 we have |y|+t < 1.7971·10³⁰⁸, below the largest double. ∎

**Used by.** `cells/leaf_data.py:270`, `:294`, `:321` (handed on to `mode_charges`, which applies it at `cells/charges.py:327`, `:328`, `:329`, `:336`), `:332`; `checks/side_conditions.py:429` (handed on in the same way). `checks/underflow.py:100-101` has its own copy.

**Open.** Nothing.

## `leaf_options` (lines 135-153)

**Assumes.**
- The argument is a dictionary from option names to values. *Caller: lines 381 and 416 and `count/count.py:86`, `:314` pass what `data/read.py:925-930` reads from the file of block options; that function demands that exactly one run of blocks covers the block.* That the values are texts is not tested, and it is not needed: see conclusion 1.

**Concludes.** One output, the record of options. Nothing is changed.
1. c, w₀, θ and the raise of c are the exact fractions of their texts. Integers are exact. `common_part` is the truth value of an integer. All other numbers are the doubles nearest to their texts. If the file has a number in place of a text, then a fraction is the exact value of that number, and an integer option loses the digits after the point. The callers use the record made here. Where `count/count.py:72-84` and `:105` read c, w₀ and l\* again, they convert them in the same way.
2. An option that is absent has the default of the class (lines 36-69). c and w₀ have no default: without them the call stops. The structured options (lines 127-132) count as absent if their text is empty (or the number 0); any other value that is not a text stops the call.
3. An option of the list at lines 73-79 is absent or has its fixed value; so the program takes none of the branches that belong to other values. In particular the band has no ports.
4. An unknown name stops the call. Three names, `tau`, `fp` and `joint`, are accepted and **not used** here.
5. **No sign, no size and no finiteness** of an option is claimed. A decimal text that is too large for a double gives +∞. Tests elsewhere supply what is needed: `checks/mode_rule.py:54-71` for the options of block 0, and `count/count.py:108-109` with `:95`, which demands that the options of all other runs are the same, except for nine names (`count/count.py:23`). Of these nine, the raise of c is tested at line 182 and `assembly/index_checks.py:724`, `:1074`, the table of row weights and the far closings at `checks/mode_rule.py:66-67` for every run, and the reach of the ports at `checks/mode_rule.py:70-71`. For the lengths, shares and weights that are made from options, the tests on the final numbers decide (table under `binary32`).
6. In the option `lsp` (a size J₀ and cuts c₁,…,c_m) **the order of the cuts is not claimed**. `task_list` needs that they do not decrease. See Why.

**Computes.** Texts to numbers, as in 1. Python converts a decimal text to the nearest double.

**Why.** Reading of the lines. No arithmetic is done.

*The order of the cuts, taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27).* Nobody tests the order of the cuts of `lsp`. `task_list` (`cells/block_leaves.py:511-527`) splits the blocks of a large cell into the intervals [−1,c₁), [c₁,c₂), …, [c_m,10⁶). If the cuts do not decrease, each block lies in exactly one of them. If they decrease, each block still lies in at least one, but it can lie in two. Smallest example: cuts 10, 5 give [−1,10), [10,5), [5,10⁶), so blocks 5 to 9 of the cell are computed twice, perhaps in two processes. Both write under the same name (`:796-798`, `:863`).
  *What can happen.* If the second computation opens the file before the first has renamed it (`:823`, `:880`), one of the two renamings finds no file, and the run stops. If it opens the file later, it replaces the whole file. The later record to arrive replaces the earlier one (`:926-927`). In general file and record then come from the same computation. The records can arrive in the other order only if the first process is held up between its renaming and its return, while the second writes its file and returns. No line excludes this. Then the stored matrix and the stored record come from two computations. This matters only if the two differ in some bit.
  *Relies on it:* `task_list` and `leaves_of_blocks` in `cells/block_leaves.py`, and the comparisons of the records in `assembly/index_checks.py`. *Certified run:* it does not happen on this data: the cuts are 3, 9, 18 (`Audit/Common/Assumptions.md`, section 8, N27). For other data one line that tests the order would close it.

**Used by.** `leaf_setup_of` (line 381), `leaf_options_for_block` (line 416), `count/count.py:86` and `:314`.

**Open.** Nothing.

## `remainder_charges` (lines 156-163)

This function makes the object that later computes the charges for the remainder terms (`RemainderCharges`, `cells/charges.py`). It hands over the error bounds, the cells, the default list of charge options, the degree Q, the last block l\*, and the two rules `last_block` and `run_of`. The only number that it forms is the largest nominal row weight over the blocks 0 to l\*. This is the maximum of constants from `cells/closing.py:9-10`, exact, and equal to 200, since block 0 is among them. The callers do not need that this number is at least every τ in use. It enters only the choice of free numbers, whose signs are tested afterwards at `cells/charges.py:224-236`. What is used: the object depends on the options only through Q and l\*, and otherwise only on the data and the two rules. Callers: `LeafSetup.__init__` (line 267) and `remainder_charges_of` (line 425). Open: nothing.

## `BlockRules.__init__` (lines 169-184)

It stores the options, the cells with their constants, the table of weights, and the list of cuts of the runs with l\*+1 added at the end. It makes an empty store for the weights. It is a supplier through its three tests:
- *Lines 175-178.* The numbers c, w₀, θ of the weight table, rounded to fractions with denominators at most 1000, equal those of the options. So the options are such fractions; `shade_down` uses this. That the numbers of the table are also *close* to them is not shown here but at `checks/mode_rule.py:57-58`.
- *Lines 179-181.* A table of row weights starts at block 0, and its entries are ≥ 0. An entry that is not a number fails this test. +∞ passes; it is refused at `assembly/index_checks.py:740` and `:1078`, where the entries become fractions.
- *Line 182.* The raise of c is ≥ 0 and below c. Both are exact fractions.

If a test fails, no object is made. Callers: `LeafSetup.__init__` (line 264) and `remainder_charges_of` (line 424). Open: nothing.

## `BlockRules.ancestor` (lines 186-190)

It returns K if the weight table has a column for K, and otherwise the first ancestor of K in the tree of squares that has one. The reader of the data gives a column to each cell of the mesh (`data/read.py:896`), and `checks/mode_rule.py:56` tests this again. So the function returns K itself for each cell of the mesh, and the callers use only this. For a cell without any ancestor in the table the loop would not end; that would be a run without a result, not a wrong one. Callers: `last_block` (line 194) and `weights` (line 218). Open: nothing.

## `BlockRules.last_block` (lines 192-194)

It returns the smaller of l\* and the last block of the column of K in the weight table: exact integers. The callers use one thing: each stage gets the *same* number, so that everywhere K is active exactly for the blocks |l| ≤ `last_block(K)`. This holds, because the value depends only on l\* and the weight table, and l\* is the same for all runs (`count/count.py:105`). The blocks above it are not lost; the tests of the tail account for them (`weights/tail.py`). In a run that passes, the value is l\* for every cell (`checks/clauses.py:802-808`). `count/assembly.py:83` reads the last block of the column without the minimum; it is the same number, since no column goes beyond l\* (`checks/mode_rule.py:54-55`).

Callers: `weights` (line 216); `cells/skeleton.py:164`; `cells/block_zero.py:263`; `cells/leaf_data.py:87`; `cells/block_leaves.py:544`; `cells/charges.py:266`; `cells/columns.py:116`; `checks/underflow.py:123`; `checks/side_conditions.py:413`; `count/conformity.py:153`, `:161`; `count/leaf_stage.py:100`; `count/assembly.py:133`; `checks/selftest_stage.py:1084`, `:1362`, `:1692`, `:1954`, `:3176`. Open: nothing.

## `BlockRules.run_of` (lines 196-209)

Let c₁,…,c_m be the cuts of the options and c_{m+1} = l\*+1. For a = |l| the run of a is the set of blocks from the largest cut ≤ a up to one below the smallest cut > a. If a is below the first cut in the list, or a > l\*, the run is {a}. The function returns the two ends: (r₀,r₁) for l > 0, (−r₁,r₁) for l = 0, and (−r₀,−r₁) for l < 0. In the last case the first number is the larger one.

What the callers use: l lies in its run; the runs divide the blocks 0,1,2,… into disjoint stretches; and the run of −l is the mirror image. This holds for any integer cuts, also if they are not in order. For let a be a block that is not single, with the run from r₀ to r₁, and let b be another block of this run. Then r₀ is at least the first cut in the list and r₁ ≤ l\*, so b is not single either. No cut lies in r₀+1,…,r₁, so b has the same r₀ and r₁. `cells/charges.py:316` takes the maximum of |2x−n| over the two ends. That is at least |2l'−n| for each l' of the run, since the function is convex.

Callers: `weights` (line 215); `cells/leaf_data.py:375`; `cells/charges.py:316` (as `block_run`); `checks/side_conditions.py:423`; `checks/underflow.py:159`, `:167`. Open: nothing.

## `BlockRules.weights` (lines 211-236)

The five weights of a mode (n,l) on a cell K are e, e_ω (the energies), a_ω, a_s, a_v (the potentials). The function `on_cell` of the weight table gives five doubles T(K,n,l) for each cell and mode.

**Assumes.**
- `on_run` of the weight table returns for each of the five weights the minimum of T(K,n,l') over the blocks l' that it is given, and hands on "not a number". *Its contract: `cells/mode_weights.py:45-50`.*
- T(K,n,l) depends only on |l| and |l−n|. *The same contract. So T(K,−n,−l) = T(K,n,l).*
- For the modes in use, the entry e_ω is ≥ 0. *Test: `checks/mode_rule.py:46-52`, demanded at `checks/mode_rule_stage.py:34`. A pass means that the smallest value is ≥ 0 and finite over all |l| ≤ l\* and |l−n| ≤ l\* + max J + (largest |n| of a harmonic). An entry that is infinite or not a number fails the test. This covers |n| ≤ J + (largest |n| of a harmonic), which is all that the callers ask for.*
- |l| ≤ `last_block(K)`. *Test: line 217. If it fails, the call stops.*

That T lies below the true weights is not used here. It belongs to the pages of `weights/tail.py` and `cells/mode_weights.py`.

**Concludes.** Outputs: five fractions, and one changed field, the store of weights already found.
1. Each of the five is the exact value of a finite double, or 0.
2. Let R be the run of l, cut off at `last_block(K)`. Each of the five is ≤ the entry of T(K,n,l') for **every** l' in R, in particular for l' = l. For l = 0 this holds for T(K,n,l') and T(K,−n,l') with 0 ≤ l' ≤ the end of the run, so by symmetry for the whole run from −r₁ to r₁. For e_ω it uses the third assumption.
3. e_ω ≥ 0.
4. The weights of (−n,−l) are those of (n,l). The weights of (−n,0) are those of (n,0).
5. The result does not depend on what the store held before.

All branches are covered: l < 0, l = 0, l > 0, and the emptying of the store at 10⁵ entries, which occurs only for l ≠ 0. For l = 0 the store has at most one entry for each cell and |n|.

*If the test at line 217 fails* inside the forming of a cell, the failure is caught at `cells/block_leaves.py:249`, and for block 0 at `cells/block_leaves.py:304`. Nothing of the call is used: the test stands before the first change of the store, and this function does no work on the card. Whether earlier work for the same cell can leave a fault report on the card belongs to the page of `cells/block_leaves.py`. The cell is recorded as failed, and `count/leaf_stage.py:87` stops.

**Computes.** For l < 0 it replaces (n,l) by (−n,−l). For l > 0: the minimum of T(K,n,l') over l' in R, for each of the five; then e_ω is replaced by max(e_ω,0). For l = 0: the same with the minimum over both signs of n. No rounding occurs: minima of doubles, turned into fractions.

**Why.** 1 and 3: by the steps. A value that is not a number or infinite stops at the conversion. 2: a minimum is ≤ each member; by the third assumption the maximum with 0 changes nothing. 4: the replacement for l < 0, and for l = 0 the minimum over both signs. 5: the store is addressed by (K,n,r₀) for l > 0, where r₀ is the first block of the run. Runs are disjoint, so r₀ fixes the run, and K fixes the cut-off. For l = 0 it is addressed by (K,|n|), and by 4 this is enough. Addresses of the two kinds have different lengths. ∎

**Used by.** `cells/leaf_data.py:270`, `:321`, `:350`, `:453`; `checks/side_conditions.py:422`; `checks/underflow.py:156`; `checks/selftest_stage.py:1162`. The callers use the five numbers as lower bounds in a form that grows with each of them, and they use 4 where a matrix for (−n,−l) is taken as the mirror image of that for (n,l).

**Open.** Nothing.

## `BlockRules.row_weight` (lines 241-250)

It returns the weight τ of the rows of block l. Without a table in the options this is the nominal value of `cells/closing.py:9-10`: 40, 60, 100 or 200 for |l| ≥ 10, 7, 5, 0. With a table of pairs (a,t) it is the t of the last pair in the list with a ≤ |l|, and an entry 0 stands for the nominal value. There is always such a pair, since the first has a = 0 (test at lines 179-181). By the same test t ≥ 0. So the result is > 0, possibly +∞. It depends only on |l|. No arithmetic is done. The callers need τ > 0 and finite, bounded by one number for the whole run, and equal in all blocks that use it. This is tested on the number itself, after `binary32`: `assembly/index_checks.py:1074-1078`. That the pairs are in increasing order is tested at `checks/mode_rule.py:28` with `:66`, and at `assembly/index_checks.py:741`.

Callers: `cells/leaf_data.py:183`, `:232`, `:233`, `:381`, `:440`, `:464`; `checks/underflow.py:157`; `checks/selftest_stage.py:1247`. Open: nothing.

## `BlockRules.ports_near` (lines 252-256)

It says whether the blocks a and b are near enough for the columns of one to enter the matrix of the other: |a−b| ≤ p, or |a−b| ≤ p' and max(|a|,|b|) ≤ L, with three integers p, p', L of the options. The callers use that the rule is symmetric in a and b, does not change under (a,b) → (−a,−b), and is the same in all blocks that have such columns. The first two are plain from the formula. For the third: p is the same in all runs (`count/count.py:108-109`); p' and L are the same in all runs that have ports (`checks/mode_rule.py:70-71`); and `assembly/index_checks.py:756-760` and `:995` test it again on the finished books. Callers: `cells/leaf_data.py:149`, `:150`; `cells/columns.py:214`. Open: nothing.

## `DataColumns.cells_of` (lines 289-293)

It returns the set of the cells for which a port folder has a file, and keeps it for the next call. The list comes from `data/read.py:1023-1038`, which tests that the total number of port files is the expected one and that each belongs to a cell of the mesh. The callers use that the set is **complete**: a missing cell would silently lose its columns. It is complete, because the list is that of all visible files of the folder. Callers: `port_folders` (line 338), `port_ids` (line 349), `cells/columns.py:149`. Open: nothing.

## `DataColumns.holds` (lines 295-303)

It returns nothing if the cell has no file of held columns. Otherwise it returns their number k and all stored arrays of the three kinds, each under its mode. Kind b keeps its name, Xb is called Xl, Xc is called Xh. The arrays share memory with what was read, so they are the same numbers bit for bit. The callers use that nothing is left out and that the numbers are those of the file; the reader `data/read.py:980-989` refuses a member of any other kind and a mode that occurs twice. Caller: `cells/columns.py:64`. Open: nothing.

## `DataColumns.hold_keys` (lines 305-316)

It returns the same as `holds`, but with an empty place for each array: the number k and the modes of each kind. The callers use that these are exactly the modes that `holds` gives, because the numbering of the columns is made from the one and the matrices from the other. This holds: `data/read.py:968-978` and `:980-989` go through the same file, split the names of its members in the same way and refuse the same things. The other branch, `_hold_members`, is never taken in this program. Caller: `cells/columns.py:64`. Open: nothing.

## `DataColumns.port_folders` (lines 335-344)

It goes through the port folders of the run, in their order, and gives for each folder that has a file for K: the numbers of the columns, and for each mode of the two kinds w and u the stored matrix with the positions of its columns. The matrices are those of the file, bit for bit. The callers use that no folder with a file for K is left out, and the order. The first rests on `cells_of` and on the list of folders made in `leaf_setup_of`. Caller: `cells/columns.py:67`. Open: nothing.

## `DataColumns.port_ids` (lines 346-357)

It gives the same as `port_folders`, in the same order, with an empty place for each matrix. The callers use that the numbers and positions are the same as there. An entry that was read in advance (`cells/columns.py:190`) is taken from the store and removed; otherwise the file is read. Both ways use the same reader, `port_index` in `data/read.py`. The positions are compared once more, independently, by `assembly/index_checks.py:801-822`. Caller: `cells/columns.py:67`. Open: nothing.

## `option_sets` (lines 360-369)

It goes through the blocks 0 to l\* and returns each block whose options differ from those of the block before, and block 0. "Options" are here the dictionary of options and the numbers of folders with held columns and with ports. The callers use: for each block l ≤ l\* the list has a block l₀ ≤ l with the same options. This holds for the last listed block at or below l. So a test that is made for each listed block is made for each set of options in use. Callers: `checks/underflow_stage.py:20`, `:36`; `checks/selftest_stage.py:286`. Open: nothing.

## `leaf_setup_of` (lines 376-412)

Its output is one new object, the setup; the reader and the store of results keep a note of what was read. It collects everything that the cells of one run need: the options of the run that contains the given block, the cells, the degree Q of each cell, the weight table, the error bounds, the constants of each cell from an earlier stage, and the stored columns. No arithmetic is done.

- *One run only.* The options and the numbers of hold and port folders are those of **one** block, the argument `first_block` (380-381, 395, 402). A caller that uses the setup for several blocks assumes that they lie in one run of options. What can differ between runs is little: nine options (`count/count.py:23`) and the two numbers of folders; all else is tested to be equal (`count/count.py:98-118`). `count/leaf_stage.py:44` and `:79` use one setup for a whole range of blocks, and no test was found that a range lies in one run; that it does is taken for granted ([glue]; see `run`, Assumes, in `Audit/count/leaf_stage.md`). On this data it is so (`Audit/Common/Assumptions.md`, section 8, N27). `checks/side_conditions.py:390-394` makes one setup for each run, `checks/underflow_stage.py:20-27` one for each set of options. The callers with block 0 (`count/leaf_stage.py:99`, `count/assembly.py:123`, `count/count.py:312`, `count/conformity.py:134`, `count/geometry_stage.py:23`, `checks/clauses.py:852`) use only what is the same in all runs.
- *Constants of the cells.* They are read from the result of `cells/suprema_stage.py`. That stage writes doubles as hexadecimal texts, and these are read back exactly. Lines 385-389 test that they were made with the same oversampling, with ball arithmetic, and with the two parts that must be 0. The cells and their constants are two lists that are read side by side; the stage makes both from one list of cells (`cells/suprema_stage.py:117-123`). A cell that is missing there stops the run at `cells/leaf_data.py:83`.
- *Port folders.* The run takes the first p folders, where p is the number in its options. Lines 397-401 test that there are so many and that they are numbered from 000 without a gap. The callers need that **no folder is left out**. This is supplied by `assembly/index_checks.py:1216-1217`: block 0 has read every folder. `data/read.py:1009-1021` tests that the number of folders is the sum of the numbers p over all runs. So all runs but the first have p = 0, and a later block that needs a folder stops at `assembly/index_checks.py:1219-1222`.
- *Held columns.* If the run has some, their folder must exist (lines 402-406). If the options of the run say that it has neither ports nor held columns, or if the caller asks for none, the setup has no columns. The callers need that a run with such a setup really has none in the data. This function does not test it. For the held columns `assembly/index_checks.py:638-639` (block 0) and `:801`, `:816` (all other blocks) compare with the data; for the ports the tests of the item before do.
- *List of results read.* The field `units_read` names the results of earlier stages that the setup read. `cells/block_leaves.py:728-730` uses it to test that each process on a card read the same results as the parent.

If a test fails, no setup is made, so nothing of the call can be used.

Callers: `count/leaf_stage.py:44`, `:79`, `:99`; `count/assembly.py:123`; `count/count.py:312`; `count/conformity.py:134`; `count/geometry_stage.py:23`; `checks/clauses.py:852`; `checks/side_conditions.py:393`; `checks/underflow_stage.py:27`; `checks/selftest_stage.py:1078`, `:1356`, `:1688`, `:1734`, `:1933`, `:3172`.

Open: nothing.

## `remainder_charges_of` (lines 419-425)

It makes the same object as `remainder_charges`, from the data and the options alone, without a setup. The callers use that its charges and free numbers are **equal** to those that every cell of every run uses. This holds: the object depends only on the data, on Q, on l\*, on the cuts of the runs and on the weight table, and `count/count.py:105` and `:108-109` test that Q, l\* and the cuts are the same in all runs. Callers: `cells/global_leaf.py:54`; `cells/suprema_stage.py:112`. Open: nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `_floats` | 101-102 | part of `leaf_options` | text to a tuple of doubles |
| `_level_pair` | 105-107 | part of `leaf_options` | text to a double and a block |
| `_row_table` | 110-115 | part of `leaf_options` | text to the table of row weights, in the order of the text |
| `_ints` | 118-119 | part of `leaf_options` | text to the cuts of the runs |
| `_splitting` | 122-124 | part of `leaf_options` | text to the size J₀ and the cuts of `lsp`; no test of their order, see Why there |
| `_double` | 372-373 | part of `leaf_setup_of` | hexadecimal text to the same double |
| `BlockRules.row_weight_nominal` | 238-239 | glue | the nominal τ of `cells/closing.py:27-28`; called at line 250, `cells/leaf_data.py:322`, `checks/side_conditions.py:420`, `:423`, `checks/underflow.py:159`, `:166` |
| `LeafSetup.__init__` | 262-274 | glue | puts the parts of the setup into one object |
| `DataColumns.__init__` | 280-287 | glue | stores the reader and the list of folders |
| `leaf_options_for_block` | 415-416 | glue | `leaf_options` for the options of one block |
| `DataColumns._hold_members` | 318-333 | never called | the reader of this program has `hold_index` (`data/read.py:968`), so the other branch is taken |
