# cells/mode_weights.py

A *mode* is a pair (n,l) of integers. For each cell K and each mode the proof needs five lower bounds T(K,n,l) = (e, e_ω, a_ω, a_s, a_v) for the coefficients of a quadratic form.
A file of the data gives them as a table. This file only reads the table and adds a few entries. It does not show that the numbers are lower bounds.
The results go to the cells (`cells/leaf_setup.py:223, 233`) and to the tests that compare them with the true weights (`weights/tail.py:419`, `checks/clauses.py:465`).

## Notation

- *Levels* L₁ < … < L_p: integers, the last blocks on which cells are resolved. The *level index* of v is the number of levels below |v|, from 0 to p.
- *Depths* D₀ < D₁ < …: meant as integers with D₀ = 0. The program tests this only for their whole parts, see `ModeWeights.all_cells`.
- *Tables:* base[i,a,b,K] with 5×(p+1)×(p+1) entries for each cell; two graded tables grade[t,s,a,K], s = 0,…,3, one row t for each depth; one for |l| and one for the shift |l−n|.

The order of the levels, and order and first value of the whole parts of the depths, are tested: `checks/mode_rule.py:53-56`, demanded at `checks/mode_rule_stage.py:34`. The shapes are tested at `data/read.py:891-895`.

## `ModeWeights.level` (lines 26-27)

The number of levels that are smaller than |v|, an integer from 0 to p. It is exact. *Assumed:* v is an integer. *Caller:* `ModeWeights.all_cells` (:35) hands on its two arguments, which are integers at all call sites. The caller uses the value as index of the tables. For v ≥ 0 it is the same number as in the weight functions (`weights/tail.py:64-65`), because both have the same levels (*test* `weights/tail.py:274`).

## `ModeWeights.all_cells` (lines 33-43)

**Assumes.**
- u, w are integers. *Callers: `ModeWeights.on_cell` (:46) with |l| and |l−n|; `weights/tail.py:419` and `checks/clauses.py:465` with classes 0, …, L+1; `checks/mode_rule.py:49` with integers ≥ 0.*
- The levels are integers that increase strictly. *Made integers at line 15; data check: `checks/mode_rule.py:54-55`, demanded at `checks/mode_rule_stage.py:34`.*
- The depths increase strictly, and the first is 0. *Data check: `checks/mode_rule.py:53-54`. It looks at the integer parts of the depths, so a pass gives strict increase and −1 < D₀ < 1, not D₀ = 0.* It is used only for "the row exists" under "Computes". With D₀ = 0.5 and |u| = L_{a+1} the row index would be −1, and the last row would be taken without an error. This would do no harm: the tests and `exterior/labels.py:101` choose the same row, so the number that is used is still the number that is tested.
- The tables have the shapes of the notation. *Data check: `data/read.py:891-895`.*
- The entries are doubles (64 bits). Needed only by `exterior/labels.py`. The program does not test it; on this data it is so, see below.

**Concludes.** One output, a new array with 5 rows and one column for each cell of the table. The stored tables are not changed.
1. The values are those under "Computes", in the number format of the file. The same (|u|,|w|) always gives the same bits.
2. They depend on |u| and |w| only. All |u| > L_p give the same numbers, and all |w| > L_p too.
3. e = T₀ and a_ω = T₂ stand in the base table without change.
4. An infinite or missing number in a table is handed on. For the classes that occur it is refused later: `checks/mode_rule.py:46-52`, `weights/tail.py:351, 420`, `checks/clauses.py:466`.

That T lies below the true weights is **not** concluded here. The program tests it on the returned numbers: `weights/tail.py:419-425` and again `checks/clauses.py:465-466`, for all classes 0, …, L+1 of |l| and |l−n| and all cells that are resolved there. By conclusions 1 and 2 the cells use the same numbers.

**Computes.** Let a and b be the level indices of u and w.
- T = base[·,a,b,·].
- If a < p: take the row t with the largest D_t ≤ L_{a+1} − |u| of the table for |l|, and its entries g₀, …, g₃ at a. Then T₁ ← RN(T₁+g₀), T₃ ← RN(T₃ + RN(g₂+2g₁)), T₄ ← RN(T₄+g₃).
- If b < p: the same with b, |w| and the table for the shift.

RN is rounding to nearest in the format of the file. The row exists, since L_{a+1} − |u| ≥ 0 = D₀ (see "Assumes" for D₀ ≠ 0).

**Why.**
- *The row.* The levels increase strictly, so those below |u| are the first a ones. If a < p, then L_{a+1} is not below |u|, and the argument v = L_{a+1} − |u| is a whole number ≥ 0. `searchsorted` with "right" gives the number j of depths ≤ v (*specification: `Audit/Common/Assumptions.md`, section 8, N15; the depths are sorted by the data check above*). With D₀ = 0 we have j ≥ 1, and row j−1 is the one with the largest D_t ≤ v. The same with b and |w|.
- *The sums.* The new array starts as a copy of base[·,a,b,·]; the lines 40 to 42 write only into its rows 1, 3, 4. The doubling 2g₁ is exact, or infinite if it is too large. So each of the two passes makes one rounding in rows 1 and 4, and two in row 3, in the order given under "Computes". This is conclusion 3, and the stored tables stay as they are.
- *Conclusions 1 and 2.* The arguments enter only through a, b, |u| and |w|. So equal (|u|, |w|) lead to the same operations on the same numbers. This does not need that the three tables have the same format. If |u| > L_p, then a = p; the first pass is left out, and |u| does not enter any more. The same for w.
- *Conclusion 4.* A sum with a term that is infinite or not a number is infinite or not a number. So an entry of the base table, or a graded entry that is added, stays visible in the result. ∎

**Used by.** `ModeWeights.on_cell` (:46), `weights/tail.py:419`, `checks/clauses.py:465`, `checks/mode_rule.py:49`. In the stages `weights`, `exterior` and `clauses` this file runs in a rewritten copy that watches for underflow (`driver/stages.py:45, 56, 87`). It returns the same numbers: `Audit/arith/range_monitor_numpy.md`.

**Open.**
- **[warning]** No line tests that the three tables are stored with 64 bits. `data/read.py:881-897` tests only shapes. (For the second table of the weights the format is tested, `data/read.py:903`.) This does no harm in the cells and in the tests above, because they use the same rounded sums. It matters in `exterior/labels.py`. There the tables are first converted to 64 bits (:77-79) and then added by other lines (:95-105). So the row used there is not the row that was tested.
  *Example with 32 bits:* T₃ has base value 1, the first graded sum is −33/2³⁰, the second is 0, and the true minimum is 1 − 50/2³⁰. In 32 bits the sum is rounded to 1 − 64/2³⁰, and the test passes. The labels use 1 − 33/2³⁰, which lies above the true minimum.
  The error is a few 10⁻⁷ of the size of the entries. The labels keep a reserve of only about 10⁻¹¹ (`exterior/labels.py:17, 27-29`). *Can the run reach it:* **no, on this data.** The header of the file says 64 bits for all three tables (`LIMITS.md`, section 0 and row 20). The program itself does not test it, so for other data the point stays. `exterior/labels.md` and `data/read.md` (`Data.weights`) have the same point.

## `ModeWeights.on_run` (lines 48-50)

For a cell K, a number n and blocks l_first ≤ l_last it returns five doubles: the minimum over all l with l_first ≤ l ≤ l_last of T(K,n,l), separately in each of the five entries. Here T(K,n,l) is the column of K in `ModeWeights.all_cells`(|l|, |l−n|). The conversion to doubles and the minimum are exact. "Not a number" is handed on (*specification*, NumPy `min`); by the data checks above it does not occur.
*Assumptions.* K is a cell of the table (otherwise the look-up stops with an error; *caller* `cells/leaf_setup.py:218`, which goes up to the cell of the table). The run is not empty: *test* `cells/leaf_setup.py:217`; an empty run would stop with an error.
*What the callers use.* `cells/leaf_setup.py:223` and `:233` need that each result is ≤ T(K,n,l) for every l of the run. They also use T(K,−n,−l) = T(K,n,l), which holds because only |l| and |l−n| enter. They turn the doubles into exact fractions.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `ModeWeights.__init__` | 14-24 | glue | keeps the entries of the table under other names; levels become integers; the constants c, w₀, θ, β, υ may be missing |
| `ModeWeights.last_block` | 29-31 | glue | the last resolved block of the cell's column, an integer look-up; that it is a level is tested at `checks/mode_rule.py:55` |
| `ModeWeights.on_cell` | 45-46 | part | the column of one cell as five doubles; in `ModeWeights.on_run` |
