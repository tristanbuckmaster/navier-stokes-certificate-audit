# checks/side_conditions.py

This is the last stage of the run. It makes no new bound. It reads the data and what the other stages stored, and tests facts that the proofs need and that no earlier line tests, or tests only with rounded numbers.
The result is a table of 92 *clauses*. A clause is a name with a truth value: 39 come from `checks/clauses.py:763-948`, 24 are formed here, 29 come from `checks/data_conditions.py:1908-1909`. The stage is complete only if all 92 hold (sections `side_conditions` and `merge`). `final.py` does not read this stage; it runs before it. The program prints PASS only when this stage is complete too (`driver/run.py:270-283`). So "passing run" on all pages must include this stage.
The stage reads the data files once more, after `final`. That they are still the files of the earlier stages is not tested; it is taken for granted (`Audit/Common/Assumptions.md`, section 8, N27; see `side_conditions`, Assumes).
A stored double is a hexadecimal text and is read back exactly; a stored fraction is a text a/b (`driver/store.py:32-49`). Comparisons are made between fractions or whole numbers, so nothing is rounded unless the page says so. The sides that a clause shows are rounded for the reader; its truth value is not taken from them (`checks/clauses.py:70-79`).
"No result" means: a test or a Python error stops the call, nobody in the stage catches it, and the stage is not complete. The stage uses no card and no range monitor (`driver/stages.py:88-93`), so there are no fault words here. A line number without a file belongs to this file.

## `not_finite` (lines 80-97)

Exact. The input is a nested structure of dictionaries, lists, tuples, numbers and texts. The output is the list of the places where a number is infinite or "not a number". Such a number is a double (also a NumPy double) that is not finite, or a text "nan", "inf", "infinity" in any case, with or without a sign. A hexadecimal text can never be reported: if its value is too large, Python stops with an error, so there is no result. **The callers use:** if the list is empty, every double and every such text in the structure is finite.

It passes over everything else without a word: the keys of a dictionary, truth values, "nothing", arrays, 32-bit NumPy numbers, and all other texts. So a decimal text such as 1e999, which `float` reads as infinity, is not reported, nor is a number inside a longer text. Its callers do not hand over arrays or 32-bit numbers: the values come from JSON files (:240, :246, :253, and the summaries at :116, :125) or are doubles written as hexadecimal texts (:595, `defect/defect.py:291-292, 311-312`). Used at :84, :86, :116, :125, :235, :595.

## `as_number` (lines 100-103)

Exact. It gives the exact fraction of a stored number: a whole number, a double, a hexadecimal text, a fraction a/b or a decimal text (`final.py:31-33`, `data/exact.py:31-42`). Infinity, "not a number", a truth value and "nothing" give no result. So the callers never get a wrong number. Used at :128, :131, :134, :574, :575, :673.

## `ranges_clauses` (lines 113-138)

**Assumes.**
- The argument is the summary of the stage `ranges`. *Caller: :584, the only one.*
- Nothing is assumed about its content. Both lanes ("adjoint" and "norms") and all fifteen numbers of a lane must be there. *Tests: :121 and :123.*

**Concludes.** One output: two clauses. The argument is not changed.
1. `rangesFinite` holds: no number of the summary is infinite or "not a number", in the sense of `not_finite`.
2. `rangesSizes` holds: for each lane the stored numbers satisfy the following.

| number | limit | number | limit |
|---|---|---|---|
| least radial weight | > 0 | largest coefficient | ≤ 10⁴ |
| least angular weight | > 0 | largest r at a node | ≤ 10¹⁴ |
| product of these two | ≥ 10⁻³⁰ | largest 1/r at a node | ≤ 10⁴ |
| largest weight | ≤ 10⁶⁰ | largest 1/q at a node | ≤ 10⁸ |
| nodes in a cell | ≤ 10⁴ | keys | ≤ 2000 |
| cells | ≤ 10⁵ | largest entry of a key | ≤ 100 |
| all nodes | ≤ 10⁹ | fields | ≤ 1000 |
| largest table entry | ≤ 4·10¹⁹ | | |

This is a statement about the *stored* numbers. That each of them bounds the true size (with the factor 1+10⁻⁹) is the contract of `factor_sizes` (`defect/ranges.py:202-230`), not of this function. The limits are the same as those of the program's own test with doubles (`defect/ranges.py:233-245`).

*What it does not give.* The two least weights are limited only by their product. A radial weight 2¹⁰²³ and an angular weight 2⁻¹⁰⁷⁴ would pass: the product is 2⁻⁵¹. A proof that needs each weight away from 0 must not cite this clause for it.

**Computes.** Fractions are compared. A lane with a number that is not finite is counted as a fault (:125-127). Each comparison is written so that only "true" passes.

**Why.** The clause holds only if the list of faults is empty, and every violated line of the table adds a fault.

**Used by.** :584. The limits are used by the pages `adjoint/adjoint_defect.md`, `adjoint/norms.md` (keys, nodes, weights, r, 1/r, 1/q).

**Open.** Nothing.

## `disc_tables` (lines 143-152)

Exact. The program covers the boundary of an ellipse with half-axes a ≥ b by n discs, one for each arc of half length h = π/(2n) in the angle. For each table of this kind the function returns its kind, n, and the truth of h³/25 > 3·10⁻¹³, where π is replaced by the smaller fraction 3.14159265358979. The tables are those of `holds/covers.py:283-286`: six ellipses with n = 28 and one with n = 24. *Caller of the same constant: `holds/covers.py:328, 335`.* The values are about 7·10⁻⁶ and 11·10⁻⁶, so the clause holds for the program as it is; it depends on no data.

**What it is for.** A point of the arc has distance at most 2a·sin(h/2) < a(h − h³/25) from the exact middle of the arc. The stored middle is wrong by at most a·10⁻¹³, and the stored radius is at least a·h(1 − 10⁻¹³) (*both tested in fractions at `models/exact_checks.py:159-163`*). So the discs cover the arc if a·h³/25 is larger than these errors, and it is larger than three times a·10⁻¹³. The test at `models/exact_checks.py:155` has h² instead of h³ and is weaker; the clause here gives what the cover needs. Used at :586, clause `discTables`, which also asks that there is at least one table.

## `cell_modes` (lines 157-170)

Exact. It returns two whole numbers for the polynomials of the second model: the number of modes found in the stored files, added over all radial rows and all cells of a row, and the number counted when they were formed (`bounds/cell_polynomials.py:379`), added over the units. *All rows are read: `row_ranges` tests that the units cover all radial cells (`bounds/cell_polynomials.py:416-422`). The files are those that were written: checksum at :167.* The clause `cellModes` (:592) asks that both numbers are equal. So no cell and no mode was lost between forming and storing. Both numbers could be 0; that every cell is present is a different clause (`checks/data_conditions.py:807-812`). Used at :591.

## `hold_columns` (lines 187-199)

Exact. It reads the file of hold columns of every cell and returns the list of the arrays with an entry that is infinite or "not a number", and the number of arrays. An empty list means: **every number in every hold file of a cell of the mesh is finite.** *The cells are all cells of the data (:190). The number of hold files is fixed (`data/read.py:964`); a cell without a file has no hold columns.* The number of arrays is not tested here. Used at :599, clause `holdColumns`. The columns are used in the leaves (`cells/leaf_setup.py:296`), in the cell models (`models/stage.py:94`) and in the stage `holds` (`holds/stage.py:39, 52`).

## `hold_parts` (lines 202-211)

Exact. The stage `holds` stores its error table e² in 3 parts for each of the two families b and X (`holds/stage.py:10-11`). The function returns the parts in which the number of rows of e² differs from the number of listed cells. An empty list means: **in every part, e² has exactly one row for each listed cell.** That row j is the error of cell j is not tested here; it is the contract of `family_part` (`holds/enclosures.py:766-771, 781-782`: one row is added for each key, in the order of the keys). Used at :602, clause `holdParts`.

This is a real supplier. `holds/merge.py:90-96` joins the lists and the tables of the parts and walks through both at once. Python stops such a walk at the shorter one without an error. With unequal lengths a cell would get the row of another cell or none, and no line of `holds/merge.py` notices it: the tests `holds/merge.py:48-50` and `holds/merge.py:60-64` concern the cells, the modes, and that e² is finite and ≥ 0, but not the lengths.

## `data_finiteness` (lines 223-273)

Exact. Four outputs: the list of numbers that are not finite, the list of missing files, and two counts. It reads
- 13 JSON files of the folder `count` (:216-218), three of the folder `orbit` (:243), and the file `index.json` of each field, with `not_finite`;
- 5 archives of the folder `count` (:219) and all archives of the cell models: every array of real or complex floating numbers.

If the first two lists are empty, **all these numbers are finite, and the named files exist.** The clause `dataFinite` (:680) asks this. *The lists :216-220 are complete: They were compared with all file names in `data/read.py:691-1183`. That Python reads a hexadecimal text as the exact double: specification.*

What it does not cover, and who does:

| not covered | supplier |
|---|---|
| values of the fields | `data/read.py:294`, `:500`; `bounds/second_model_state.py:115` |
| hold files | `hold_columns` |
| port files | `data/checks_stage.py:42-49` |
| a field folder without `index.json` (:252 passes over it) | the reader stops: `data/read.py:181` |
| `stage_parameters.json`, if missing (:241) | the stage itself needs it: `checks/clauses.py:792` |
| numbers inside longer texts: the options of the leaves (`cells/leaf_setup.py:101-124`), the list of credit rectangles (`data/read.py:1097`) | not this function; a page must not cite the clause for them |
| the format of an array (32 or 64 bits), the completeness of a list | not this function |

Used at :679.

## `second_model_frame` (lines 278-291)

Exact. It compares the constants of the state W₀, of its surrogate, and of the stored bounds of the second model. The clause `secondModelFrame` holds only if
- state and surrogate have the same m, β_c, L₀ and r_c, as doubles;
- the summary of the second model has the same L₀, r_c and m;
- the stored speed a satisfies |a − β_c/(2m)| ≤ one unit in the last place of a, in fractions.

*m ≥ 3, so no division by zero: `data/read.py:183`.* If β_c is infinite or "not a number" there is no result. The speed a is one rounded quotient of doubles (`bounds/stage.py:82`), so the last item has a factor 2 to spare. **Used:** the equal constants, wherever a bound of the surrogate is used together with the state, and for the page `bounds/second_model_suprema.md`. No bound was found that uses the closeness of a: `weights/tail.py:112-116, 148` takes the stored double and compares it with the interval of speeds. Used at :614.

## `m2_exact` (lines 349-375)

Written like a contract, because pages about the leaves cite it.

**Assumes.**
- The first argument is the list of the arguments of one call of `tail_budgets`, by position: box, k = n·m, Q, e, e_ω, then five others, then the shares and the two extras (`cells/budgets.py:59-60`). *Caller: `condition_m2` at :433, with a call made at `cells/charges.py:336-341`, which gives all twelve by position; a call with names is refused at :430.*
- The second argument is the table that this call returned. *Same caller.*
- k = 0 if r₁ = 0. The formula with 1/r₂ is right only then. It is not tested here. *Caller: `condition_m2` takes only |n| ≤ J_K (:421). Data check: J_K = 0 for each cell on the axis, `cells/skeleton.py:31`.*
- That the held numbers A_s, A_ω, A_v bound what they should bound is **not** assumed and not tested. It is the contract of `tail_budgets`.

**Concludes.** Two outputs: a list of faults and the relative room (for the report only). Let the box be [r₁,r₂]×[z₁,z₂], and read all doubles as fractions. Put r̲ = r₁, or 1 if r₁ = 0, and s = 1 if r₁ = 0, else 0. Put
- λ_r(j) = 4j(j+1+s)/(r₂−r₁)², λ_z(j) = 4j(j+1)/(z₂−z₁)²,
- Λ = r̲·min(λ_r(Q+1), λ_z(Q+1)) + max(|k|−2, 0)²/r₂, Λ_ω the same with |k|−1, Λ_v = min(λ_r(Q), λ_z(Q)).

If the list is empty, then **exactly, without rounding,**
1. e·Λ ≥ A_s + 2·max(0, A_ω − e_ω·Λ_ω) + β_s + λ_s + γ_s + a_vK/Λ_v;
2. a_vK ≥ max(0, A_v + β_v + λ_v + γ_v);
3. β_s, β_v, λ_s, λ_v > 0, γ_s ≥ 0, γ_v = 0, and both extras are 0.

Every number of the table is then finite. *Branches:* r₁ = 0 and r₁ > 0 are both covered. If r₁ = r₂, z₁ = z₂, r₂ = 0 or Q = 0, a division by zero gives no result; an infinite number or "not a number" gives no result.

**Computes.** Only fractions. The program's doubles for Λ, Λ_ω, Λ_v are not used; they are formed again exactly at :356-361.

**Why.** Lines :365-374 are items 3, 1 and 2, each written so that only "true" passes.

**In Lean.** `checks.side_conditions.m2_exact.contract` (`checks/side_conditions.lean`): if the list of faults is empty, then all numbers read are finite, no division was by 0 (so r₁ ≠ r₂, z₁ ≠ z₂, r₂ ≠ 0 and Q ≠ 0), and 1 to 3 hold exactly. It assumes nothing. An example there meets the hypothesis. Not in Lean: the second output; the shares, which are not used; that the arguments and the table are those of one call of `tail_budgets` (Assumes); and that A_s, A_ω, A_v bound what they should bound.

**Used by.** `condition_m2` at :433.

**Open.** Nothing.

## `condition_m2` (lines 378-439)

**Assumes.**
- The files are those that the leaves read. *Caller of the leaves and this function use the same `leaf_setup_of` (`cells/leaf_setup.py:380-412`; `count/leaf_stage.py:44, 79`); the store tests checksums (`driver/store.py:178-190`), and `final.py:818, 832` asks for one content of each data file and one program package in all stages before `final`; `merge` (:742) asks for the same package here.* That the data files did not change after `final` is taken for granted (`Audit/Common/Assumptions.md`, section 8, N27); see `side_conditions`, Assumes.
- The options that enter here are equal in all runs of blocks. A leaf of block L also handles modes of a neighbour block l with the options of L, while this function uses the options of the run of l. *Test: `count/count.py:108-109`, called at `count/count.py:232`: all options are equal except nine (`count/count.py:23`). In `cells/charges.py`, `cells/budgets.py`, `cells/mode_weights.py` and the functions of `cells/leaf_setup.py:186-239`, as read, none of the nine enters.* So it does no harm here if a range of leaves crosses two runs of options and takes the options of its first block (`count/leaf_stage.py:79-80`). The row weight in the budgets is the nominal one, a fixed table of the program (`cells/leaf_setup.py:238-239`, `cells/closing.py:27-28`; in the leaf `cells/leaf_data.py:322`). The table of row weights among the options enters only `row_weight` (`cells/leaf_setup.py:241-250`), and no budget uses that.
- `mode_charges` calls `tail_budgets` through its module, exactly once. *Test here: :430. Otherwise the recorder sees nothing, and this is a fault.*
- The budgets depend on n and l only through what is compared at :423: n, the five weights, the run of l, the nominal row weight, the two answers "is l low". *Read in `cells/charges.py:294-341`; the only other place where l enters is the loop over classes (:354-359 there), which is empty by `checks/clauses.py:919-923`. The weights are compared after rounding to doubles; `mode_charges` rounds them in the same way first (`cells/leaf_setup.py:29-31`).*

Nothing is assumed about the C library: the numbers are tested as this process holds them.

**Concludes.** Three outputs: the number N of different calls that were tested, the list of faults, the least relative room (report only). The function `tail_budgets` of the module is replaced during the call by one that also keeps a record; it is put back in every case, also after an error (:437-438). The function starts no thread, so nobody else uses it meanwhile.

If N > 0 and the list is empty, then for **every** cell K, every block 0 ≤ l ≤ last block of K, and every |n| ≤ J_K:
1. `mode_charges` finds budgets for the mode (n, l) (the second result, the charges x, is not looked at);
2. these budgets satisfy items 1 to 3 of `m2_exact` (the tested table is the same object that `mode_charges` returns, so its change of γ_s at `cells/charges.py:360-361` would be seen; it does not occur, because γ_T > 0 makes an extra positive, and that is a fault), with the box and degree Q_K of the cell and the lowered weights e, e_ω of the mode.

**This speaks about the budgets that this function forms, not about the stored leaves.** A leaf may have run on another machine, where powers and `hypot` can differ in the last bits (`Audit/Common/Assumptions.md`, section 8, L10). The leaves do not need this clause for their own numbers:
- *The budget inequality in the leaf* is the contract of `tail_budgets` (`Audit/cells/budgets.md`, conclusions 1, 2 and 4). It holds for the doubles that the leaf has, on any machine. Of the C library it needs only a bound for the error of x², a standing assumption (`Audit/Common/Assumptions.md`, section 5). It also needs that no product is too small or too large. The supplier is the rerun `checks/underflow.py`, which is another process too. Its limits here, 10⁻¹⁰⁰ and 10¹⁰⁰ (:616-622), are so far from the ends of the range that no way is seen for a last bit to matter; this is by reading, not proved. It has the exact maximum M(c_ω) in place of A_ω, so it is weaker than item 1 of `m2_exact`; (H7) in `Audit/Common/CellForm.md` asks only for this. A leaf without budgets stops (`cells/leaf_data.py:352`).
- *β_s, λ_s, β_v, λ_v > 0 in the leaf:* conclusion 3 there, since the four shares are > 0. *Tests: `checks/mode_rule.py:24` for β_s, λ_s; `checks/clauses.py:835-838` for β_v, λ_v, with the options of block 0; all blocks have the same shares, `count/count.py:108-109`.*

How the calls here correspond to those of the leaves:
- The leaves form the budgets with the same arguments (`cells/leaf_data.py:318-322`): the same box, m, Q_K, weights, lengths, shares and row weight. A leaf that is tried again changes only the volume part, not Q_K (`cells/block_leaves.py:453-462`).
- For l < 0: the weights of (n, l) are those of (−n, −l) (`cells/leaf_setup.py:213-214`), and all other uses of n and l are the same for both.
- Every mode of a leaf is in the list: hold modes and port modes have |n| ≤ J_K and 0 ≤ l ≤ last block (`assembly/index_checks.py:647-650`); extra port modes are taken only from resolved blocks (`cells/leaf_data.py:104-105`).
- A leaf may later replace β and λ by smaller positive numbers. The inequalities stay true. This is on the page `cells/leaf_data.md`.
- Not covered: the budgets of band modes (`band_weights`) and those at `cells/leaf_data.py:328-336`, which are only proposals.

**Computes.** The program's own functions with doubles for each mode, then `m2_exact` in fractions. A mode with the same key as an earlier one of the same cell is skipped.

**Why.** Let the list of faults be empty. Then line 431 was never reached, and `m2_exact` never found a fault (434). An error anywhere gives no result.

*Which modes are visited.* The loops run over every cell K (:408), every 0 ≤ l ≤ last block of K (:413) and every |n| ≤ J_K (:421). The last block is taken from the options of block 0. It depends on the options only through l\* (`cells/leaf_setup.py:192-194`), and l\* is equal in all runs (Assumes). Each l lies in a run of options; otherwise :391 stops with an error.

*A mode that is not skipped.* The records of earlier calls are deleted at :428. Then `mode_charges` runs, and by :430 the following is true: budgets exist (this is 1); exactly one call of `tail_budgets` was recorded; it returned a table; and it had no argument with a name. So the twelve arguments stand in the order in which `tail_budgets` lists them, as `m2_exact` assumes. The recorded table is the object that `tail_budgets` returned. `mode_charges` hands on the same object and could change only its γ_s (`cells/charges.py:360-361`), before `m2_exact` reads it. The call gave the box of K, k = n·m, Q_K, and the lowered e and e_ω (`cells/charges.py:336-341`). As `m2_exact` found no fault, its conclusions 1 to 3 hold. This is 2.

*A mode (n, l) that is skipped.* Then an earlier mode (n, l') of the same cell has the same key (:423-425): the same n, the same weights as doubles, the same run of options, the same run of l, the same nominal row weight, and the same two answers to "l ≤ l_b" and "l has low shares". We show that both calls do the same operations on the same doubles.
- The setup, C, ell, the box, m and Q_K are the same, because the run of options is. So are the shares (the last answer) and τ (the nominal row weight times the factor of K).
- `mode_charges` turns each weight into a double before it uses it (`cells/leaf_setup.py:29-31`), and these doubles are equal.
- Besides this, l enters `mode_charges` only through the run of l (`cells/charges.py:316`) and through |l| ≤ l_b (`cells/charges.py:297, 318`). The loop over classes is empty (Assumes).
- The stored tables of free numbers and weights only keep results of the same computation.

So the call for (n, l) would give the same budgets as the one for (n, l'), and that one, or the first with this key, was tested. Hence 1 and 2 hold for (n, l) too.

*N.* N counts the modes that were not skipped (:427). If N = 0, there was no mode at all, and the statement would be empty; the caller excludes this.

*The function is put back* at :438, which Python carries out also after an error (`finally`).

*A leaf at l < 0.* The weights of (n, l) are those of (−n, −l). The rest of `mode_charges` gives the same for both: conclusion 3 of its section in `Audit/cells/charges.md`. So the case l ≥ 0 is enough. ∎

**Used by.** :648, clause `m2Exact` (:649), which asks N > 0 and no fault. No leaf needs it for its numbers. The sections `CellBlock.charges` and `CellBlock.lower` of `cells/leaf_data.md` take the inequality and the signs from `tail_budgets` (`cells/budgets.md`, conclusions 1 to 4); `CellBlock.charges` names the clause only as a stronger form that is not used. `cells/charges.md` names it as a second test. For the signs β > 0 and λ > 0 the pages `cells/block_leaves.md` (`merged`), `cells/cell_form.md` and `Common/CellForm.md` (H7) name the test :367 only as an extra. Their supplier is conclusion 3 of `tail_budgets` with the tests of the shares, as said above.

**Open.** Nothing.

## `flip_knots` (lines 444-455)

Exact. The weights contain two families of splines, θ_ab and ϖ_ab, one for each pair of levels a, b. The clause `flipKnots` holds only if in each family there is at least one pair a ≠ b, and for each such pair θ_ba exists and has the same degree and the same knots in t and in x as θ_ab, as doubles; the same for ϖ. A knot that is "not a number" is a fault. *The other half of the symmetry is tested elsewhere: the coefficients of θ_ba are those of θ_ab in reversed order in x (`weights/functions.py:101-106`), and the knots in x are symmetric about 0 (`weights/functions.py:57`).* Together this gives **θ_ba(t, x) = θ_ab(t, −x) and ϖ_ba(t, x) = ϖ_ab(t, −x)**. The proofs for the weights need this, because the program tests only the half x ≥ 0 (`weights/tail.py:81-83`). Used at :654.

## `skeleton_degree` (lines 458-464)

Exact. The clause `skeletonDegree` holds only if the degree q of the mesh skeleton is a Python integer with 3 ≤ q ≤ 6. A missing q, a double such as 5.0 or a truth value fails. *Input: the file of the cells (`data/read.py:834`), the same q that the leaves take (`cells/leaf_setup.py:172`).* **Used:** as a limit for the number of rows of the maps of a cell, and for the layouts of plane data. Used at :655.

## `complex_fronts` (lines 476-494)

Written like a contract: the pages of the elimination name it as the test of the orders of the complex stage. The parts `fronts_of` (497-523), `fronts_of.ids` and the comparison `complex_front_le` (469-473) belong to it.

**Assumes.**
- The two files are those of the elimination that counted. *The reader tests their checksums (:482, :485; `driver/store.py:178-190`). The second phase of the elimination stops unless the names in the first file and the table in the second are its own (`assembly/final_system.py:670, 683-687`).*
- The credits are numbered 0, 1, …, and each lies in one block. *Tests :488 and :492.* The number u of a credit in the table is its place in the list of the elimination, ordered by block (`assembly/final_system.py:413-416`); the lists here are filled in the order of u and read in the order of the blocks (:490-493, :511). So the order is the same.
- `symbolic_fronts` (`elimination/symbolic.py:35-122`) gives fronts whose orders do not depend on how the unknowns are numbered. *Contract of `symbolic_fronts`, conclusion 7, `Audit/elimination/symbolic.md`. Here the numbers are given in another order than at `assembly/final_system.py:429`.*

**Concludes.** Two outputs: the list of the orders of all fronts of the complex stage, and the number of unknowns. **The list is the list of orders that `FinalSystem.complex_stage` really used** (`assembly/final_system.py:453, 471`): the leaves, the credits, the tree, the kept unknowns and the last two arguments (1 and 2.0) are formed by the same rules (compare :507-522 with `assembly/final_system.py:430-453`).

The clause `complexFront_le` (:656) then says that every order is ≤ 152642, so also ≤ 2²¹. This is known only after the run. By the page `assembly/final_system.md` the contract of `eliminate_fronts` needs no limit for the order. If the run had no complex stage, there would be no file and no result. If there are no credits, the lists of credits are empty and all statements stay true. An empty list of blocks gives no result (:508).

**Computes.** Sets of whole numbers and of names. Nothing is rounded.

**Why.** The two constructions are equal line by line, up to the names of the unknowns.

**Used by.** :656. The largest orders of the other eliminations are tested by `checks/clauses.py:821-823`.

**Open.** Nothing.

## `force_format_faults` (lines 528-537)

Exact. It returns the list of faults in the format of the k forces and the k generators, and the number 2k of these fields. The clause `forceFormat` (:659) asks that the list is empty and k > 0. Then for each of these fields and each key (j₁, j₂) that has a scalar other than the pressure, and leaving the pressure out:
- if j₁+j₂ ≠ 0: there are exactly two scalars, u_r and u_θ, with the same powers of t and 1−t, the power of t at least 2, the factor q² and no factor x;
- if j₁+j₂ = 0: there are exactly two scalars, ψ and the swirl, with the same power of 1−t, the power t¹, no factor x or q, and no stored coefficient in the first row in t;
- there is no scalar ω, and no scalar with the factor x¹, also not in the pressure.

*The rules are those of `field_format_faults` (`checks/clauses.py:691-736`). The one difference is :534-536: the special term αx·g(t) of ψ, which that function allows, is refused here. The number k is the k of the theorem: `data/read.py:1180-1181` forbids a second k in the file of stage parameters, and `checks/clauses.py:344-349` fixes k = 48. The list of names is `data/format.py:37-43`.* Used at :658. State, surrogate, tangents and adjoints have their own clause (`checks/clauses.py:887-892`).

## `potentials_repeated` (lines 540-547)

Exact. For each field whose name begins with "potentials_" it lists the pairs (key, name) that occur in more than one stored scalar, and it returns the number of these fields. *The folder holds exactly the expected fields (`data/read.py:787-798`).* The clause `potentialsOnce` (:663) asks at least one field and no repetition. **Why it is needed:** the reader refuses a repeated key only within one family of equal spaces and powers (`data/read.py:277`). Two scalars of the same name with different spaces or powers would pass there and count as two terms. The clause excludes this case, so the pages on the potentials (`adjoint/adjoint_defect.md`) need not treat it. Used at :662.

## `grid_points` (lines 550-568)

Exact. The bounds of the second model are stored on a grid of cells in t and x ≥ 0. The function returns four lists of points that are missing on this grid, and the sizes of the four sets that were compared: the mesh points of the surrogate in t; those in x with x ≥ 0; the break points of the weights in t; those in x with x ≥ 0. The comparison is equality of doubles. The clause `potentialGrid` (:668) asks that nothing is missing and no set is empty. Then **on each cell of the grid the surrogate and all weights are given by one polynomial formula each.** *Points with x < 0 are not needed: the meshes in x are symmetric about 0 (surrogate `data/read.py:169-172`; weights `weights/functions.py:57, 83`).* The grid is formed with the mesh of the surrogate and with the two step meshes ZT and ZX of the weights (`bounds/stage.py:59-62`, `bounds/second_model_suprema.py:733-737`), but not with the knots of the splines θ, ϖ, ε, μ. So for these knots the test is a real one; `weights/tail.py:81` makes it too, in the stage `weights`. A part, `grid_points.breaks` (558-560), collects the mesh points of the spaces that are used. Used at :666.

## `eb_faults` (lines 571-575)

Exact. Each cell has error numbers; `eX` and `eb` are two of them, for the hold columns and for the forces. The function counts the cells with `eX` = 0 or missing and `eb` ≠ 0, and all cells with `eX` = 0 or missing. The clause `ebZero` (:676) asks that the first number is 0. *Input: the file of the errors (`data/read.py:856-869`).* A number that is not finite gives no result. No line and no page was found that relies on this clause: the charges take `eb` into account in every cell, whatever `eX` is (`cells/charges.py:419`, `count/count.py:167`). Used at :675.

## `side_conditions` (lines 580-692)

This function joins everything. It is exact, but many pages cite its lines, so it is written like a contract.

**Assumes.**
- The summaries and arrays are those of this run. *The store tests the checksum of every file it reads (`driver/store.py:178-190, 239-241`); `merge` asks for one program package.*
- The data files are those that the earlier stages read. *Taken for granted ([glue]: `Audit/Common/Assumptions.md`, section 8, N27), see Why.*
- The contracts of the functions of this file, of `checks/clauses.py` and of `checks/data_conditions.py`.
- The names of the clauses do not collide. *Test :684 for the 29 last ones. If a clause of this file had the name of one of `checks/clauses.py`, it would replace it at :687, and the count of 92 in `merge` would fail.*

**Concludes.** One output: the table of clauses, with numbers for the report. `passed` is true only if every clause holds (:690-691). The 24 clauses formed here say:

| clause | lines | holds only if | who needs it |
|---|---|---|---|
| `rangesFinite`, `rangesSizes` | 584 | see `ranges_clauses` | rounding bounds of `adjoint/` |
| `discTables` | 586-589 | see `disc_tables` | the covers of `holds/covers.py` |
| `cellModes` | 591-592 | see `cell_modes` | completeness of the second model |
| `weightErrors` | 594-597 | there is at least one stored relative error E of the quadrature weights in the parts of the stage `defect`, and all are finite | `defect/defect.py:189, 232, 252`. No upper limit for E is tested here. The estimate that needs one for the passes C, T, Q, L derives it by hand (`Common/Lengths.md`, section 2) |
| `holdColumns` | 599-601 | see `hold_columns` | the leaves, `holds/enclosures.py:767` |
| `holdParts` | 602-604 | see `hold_parts` | `holds/merge.py:89-97` |
| `radius_pos` | 606-608 | there is a radius, and all r_j > 0 | `final.py:646-648` divides by abs(s_j)·r_j |
| `rowsRadius_le` | 610-612 | the outer radius of the rows, of the count and of the projected defect, is ≤ R_Π | `defect/defect.py:482-483` marks the rings r < R_Π. Only the sums at `defect/defect.py:168-172` use the marks, and no later line reads them |
| `secondModelFrame` | 614 | see `second_model_frame` | all uses of the second model |
| `leafScalars_range` | 616-624 | for each set of options, the least and the largest number recorded by the stage `underflow` lie between 10⁻¹⁰⁰ and 10¹⁰⁰ | `checks/underflow.md`: "very good" record; then `cells/budgets.py`, `cells/charges.py` |
| `radii_stated` | 626-630 | there are 48 radii, equal to the 48 decimals in :297-304 as fractions | the theorem as printed. The program itself uses the radii of the data |
| `cutoffKnots` | 632-638 | the first inner knot of the cut-off χ is a point of the common mesh in t, and the last inner knot is ≤ the last inner point of this mesh | see below |
| `gramCounts_le` | 640-646 | n₁ ≤ 432000 and n₂ ≤ 36041, where n₁ is the longest sum and n₂ the number of additions in the Gram matrix | see below |
| `m2Exact` | 648-651 | see `condition_m2` | a second test of the budgets; no leaf rests on it, since the contract of `tail_budgets` (`cells/budgets.md`, conclusions 1 to 4) is enough |
| `flipKnots` | 653-654 | see `flip_knots` | the weights |
| `skeletonDegree` | 655 | see `skeleton_degree` | `cells/`, `assembly/` |
| `complexFront_le` | 656 | see `complex_fronts` | `assembly/final_system.py:471` |
| `forceFormat` | 658-660 | see `force_format_faults` | the forces and generators as smooth fields |
| `potentialsOnce` | 662-664 | see `potentials_repeated` | `adjoint/adjoint_defect.py` |
| `potentialGrid` | 666-670 | see `grid_points` | `bounds/`, `weights/` |
| `cellsH0_eq` | 672-674 | the side H₀ of the root square is 40960 | see below |
| `ebZero` | 675-677 | see `eb_faults` | nobody found |
| `dataFinite` | 679-681 | see `data_finiteness` | all readers of the data |

- *`cutoffKnots`.* The mesh begins at 0, ends at 1 and increases (`data/read.py:1168-1170`); the knots of χ also run from 0 to 1 (`orbit/cell_grid.py:110-117`). So all inner knots of χ lie between its first and last inner point, b₁ and b_(N−1). With b₁ ≥ 10⁻³ and 1−b_(N−1) ≥ 10⁻⁵ (`defect/ranges.py:170`) this limits how many points `refine_breaks` adds (`orbit/polynomials.py:184-197`), also when it is given the knots of χ (`orbit/cell_grid.py:88-91`). A cut-off without inner knots gives no result (:635). The page `Common/Lengths.md` (section 2, row k) uses this clause too.
- *`gramCounts_le`.* The program itself tests only (n₁+n₂)u < 10⁻⁹ (`holds/merge.py:102-104`). This clause gives (n₁+n₂)u < 5.2·10⁻¹¹, to be paid by the allowance 10⁻⁹·trace in `final.py:485-486`. Both read the same stored counts. The shown sides contain only n₁.
- *`cellsH0_eq`.* 40960 = 5·2¹³. The boxes are those of a quadtree of this square (`cells/skeleton.py:27-30`). So all corners are whole multiples of 5·2^(13−level), at most 40960. Corners and side lengths are exact doubles for every level ≤ 50.
- *Not a clause:* `paper_scalars` (:688). It has no truth value here and does not enter `passed`. Its comparison is judged by the clause `paperScalars_within` (`checks/data_conditions.py:1677-1680`).
- *Empty input.* No cells, no weight errors, no radii, no sets of options: the clause fails or there is no result (:587, :596, :608, :620-624, :649).
- *"Not a number".* It fails where fractions are formed (no result) or is listed by `not_finite`.

**Computes.** Exact comparisons. Rounded numbers occur only in the recomputed budgets inside `condition_m2`, in the sides that are shown, and inside the clauses of the two other files.

**Why.** Each clause is the conjunction that its row names. The section of the function named in the row gives the rest.

*The data files after `final`.* *Nobody tests that the data files are unchanged after `final`.* `final.py:818-824` compares the checksums of all data files that the stages before `final` read, and of those that `final` opens. The stages `clauses` and `side_conditions` come later and read the files again. Their checksums are written down (`driver/worker.py:381, 396`), but no line compares them; `merge` (:742) looks only at the program package and the starts. *Example:* the index file of a potential holds one scalar twice, with two different powers, while the stage `adjoint` runs (`data/read.py:277` does not refuse this). After `final` it is replaced by a file without the second one. Then `potentialsOnce` holds, and says nothing about the file that was used. All clauses that read a data file rest on this point, for example `dataFinite`, `holdColumns`, `m2Exact`, `flipKnots`, `cellsH0_eq`, `forceFormat`, `potentialsOnce`, and the clauses on data in the two other files. The README orders a check of all checksums by hand before and after the run, and says that after the run only this check tests the data. The assumption N9 (`Audit/Common/Assumptions.md`, section 8) covers only a file that is changed and changed back; a file that stays changed would be seen by the check by hand. It matters for the certified run only if a file was changed at that moment. The records of the two stages can be compared with those of the stages before: this decides it.

**Used by.** `run` at :701.

**Open.** Nothing.

## `merge` (lines 732-744)

Exact, and the supplier of "this clause is demanded" for all pages that cite a line of this file. It reads the stored table of `side_conditions` and stops unless
- `passed` is true (:736) and every entry with a truth value is true (:737-738);
- there are exactly 92 = 63 + 29 clauses (:729, :739). So no clause was lost or replaced;
- the stages `final`, `clauses` and `side_conditions` ran with this program package, and their recorded starts are their own (:742; `final.py:451-459`).

It returns the table. **It concludes:** if the stage is complete, then all 92 clauses hold for the data of this run. The count uses the stored table, not the names; the 29 names of the third group are fixed at :707-711 and compared at :716. A clause with the count 0 of tested objects is false (:722-723). These three stages may be started again after a failed test (`driver/worker.py:43`, `final.py:428`); this is harmless, because they make no number that a proof uses, and only the last stored table counts. Called by the driver through `driver/stages.py:88-93`.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `weight_errors` | 173-184 | glue | collects the numbers E from all planned units of the stage `defect`; judged at :594-596. Each E is made finite and ≥ 0 at `orbit/cell_grid.py:298-300` |
| `data_finiteness.walk` | 232-235 | part of `data_finiteness` | adds the faults of one file, at most three |
| `paper_scalars` | 316-333 | glue | forms the 18 numbers of the paper again with balls of 200 bits (`final.py:496-673`) and compares each upper end with the printed decimal. Called at :688 and `checks/data_conditions.py:1673`. No bound needs it: c ≥ 1/20 in the weights follows from c = 3/50 (`checks/clauses.py:341-349`) and `final.py:231-233` |
| `eigenvalue_radial` | 338-341 | part of `m2_exact` | λ_r(j), exact |
| `eigenvalue_vertical` | 344-346 | part of `m2_exact` | λ_z(j), exact |
| `condition_m2.setup_of` | 390-394 | part of `condition_m2` | the setup of the run that contains l, kept for later calls |
| `condition_m2.recorded` | 399-402 | part of `condition_m2` | calls the original function and keeps arguments and result |
| `complex_front_le` | 469-473 | part of `complex_fronts` | largest order ≤ 152642; an empty list gives no result |
| `fronts_of` | 497-523 | part of `complex_fronts` | makes leaves and tree, calls `symbolic_fronts` |
| `fronts_of.ids` | 504-505 | part of `complex_fronts` | numbers the names |
| `grid_points.breaks` | 558-560 | part of `grid_points` | mesh points in one direction |
| `units` | 695-696 | glue | one unit |
| `run` | 699-704 | glue | stores the table, then stops unless `passed` is true. A failed run leaves its table on disk, but the unit is not complete |
| `condition_clauses` | 714-726 | glue | runs the 29 tests of `checks/data_conditions.py`; asks for the fixed names in the fixed order (:716), a truth value (:721) and a count > 0 of tested objects (:722-723) |
