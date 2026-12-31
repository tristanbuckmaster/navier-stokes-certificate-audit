# count/count.py

This file closes the count. Earlier stages have found a number n_neg of negative directions of one large quadratic form, and a number b of free unknowns. The stage `count` demands n_neg = b. It also tests that all parts were made with the same constants, that the one part of the form that belongs to no cell (the *global leaf*) is small enough, and that the tests outside the mesh cover the constants used inside.
It works with whole numbers and fractions. The only rounded operation is a product 10⁴·δ, on which nothing rests.
The result is one table of constants and marks. `final.py:122-127, 143-144` reads it for the last inequalities; `checks/clauses.py` and `checks/side_conditions.py` read some entries.

**Notation.** l = 0, …, l\* are the blocks, K a cell of the mesh with box [r₁,r₂]×[z₁,z₂]. c_form is the constant c with which the forms of the cells were made; in block l it was raised by δ_l ≥ 0. m is the order of symmetry, a the angular speed in the list of cells, Ω₁ = m·a the frequency. The *budgets* are the error bounds that the cells pay for (`data/read.py:856-869`): e_a for Ω₁, and e_b, e_X, x_D and others for each cell. π₋ = 3.14159265358979 < π. "Stops" means: `require` or Python raises an error. Nothing in this stage catches it, so there is no result.

## `_admitted` (lines 27-42)

Exact; no rounding is of use to a caller. It says whether an option is harmless. The answer is "true" in these cases only: the option is absent; its name is in the list of fixed options (`cells/leaf_setup.py:73-79`) and it has the fixed value there (as text; for the four names at `cells/leaf_setup.py:80` as a double, so "1.0" counts as 1); its name is not in the list and its value is the empty text or 0, but not the truth value "false". Text that is no number gives "false". A number that is too large for a double stops the call. A decimal text extremely near to 1 counts as 1. This does no harm, because the leaves themselves accept only the same values and compute nothing with them (`cells/leaf_setup.py:137-142`: the names have no field in the record of options). Used by `check_constants` (:88) and `check_block_runs` (:110). Nothing is changed. Open: nothing.

## `check_final_system` (lines 50-67)

**Assumes.**
- `final` is the summary of the last stage of this run, and `index_summary` that of the index tests of this run. *Caller: `run` (:306-307) reads both from the stage `assembly`; that stage writes them at `count/assembly.py:160-161`, unchanged and from this run (page `count/assembly.md`, `run`, conclusions 3 and 8). The store compares the digest of the file (`driver/store.py:178-192`), and `final.py:845` tests that nothing read here was made anew later.*
- What n_neg and b mean. *Contracts of `sweep_phase` and `FinalSystem.count` (page `assembly/final_system.md`) and of `IndexState.check_count` (page `assembly/index_checks.md`).* This function sees only the numbers.

**Concludes.** No output, no change. If it does not stop:
1. n_neg = b, and b is equal to the number b of the index tests. These are whole numbers, compared exactly. This is the conclusion that the theorem needs.
2. The outcome of the last stage is PASS and so is that of the index tests; so every single index test passed (`assembly/index_checks.py:1773-1778`).
3. The global leaf was present, the last stage worked on the blocks that the index tests saw, and the identification of partner modes was tested for at least one row.
4. No charge eps was taken off the free unknowns: eps = 0.
5. The shift δ satisfies 0 < δ ≤ 10⁻¹⁵ (the double next to it). The largest loss of the real part and of the complex part of the last stage lies in [0, RN(10⁴·δ)). All four numbers are finite; ∞, "not a number" and the truth values are refused by `finite`.

*What is not concluded.* Item 5 does not say that each loss is below the shift with which its front was made. That is the stronger test at `assembly/final_system.py:602` and, for the blocks, at `count/tree_stage.py:317`. The mark tested at :61 ("every tree was tested") is a constant that the last stage writes (`assembly/final_system.py:713`), so this line supplies nothing. The two trees of the last stage itself are tested at `assembly/final_system.py:455, 548`; if one test fails, there is no summary. That the trees of the blocks were tested follows from item 2, since these tests are in the list of the index tests (`assembly/index_checks.py:1712, 1717`).

**Computes.** Comparisons. One rounded product, 10⁴·δ.

**Why.** Each item is one of the tested relations. A number that is not finite fails the first test.

**Used by.** `count_summary` (:229). `count/assembly.py:155-158` and `final.py:256` make the main tests too. The loss of the complex part is tested only here (page `count/assembly.md`, `run`, conclusion 6).

**Open.** Nothing of its own. Handed on: the **[warning]**s under `FinalSystem.complex_stage` and `FinalSystem.real_stage` (page `assembly/final_system.md`), on which the meaning of n_neg rests.

## `check_constants` (lines 70-90)

Exact. It compares the options of block 0 with the parameters of the theorem. Each text or number is turned into the fraction that it names; ∞ and "not a number" stop the call.

*Assumptions.* The options are those of block 0, with which its leaves were made: *caller `run` (:311-313), the same reader as the leaves (`data/read.py:925-930`)*. `info["dc"]` is the largest raise max δ_l over all blocks: *caller `IndexState.check_block_options` (`assembly/index_checks.py:719-731`), which passed by `check_final_system`*. The parameters are finite fractions: *data check `data/read.py:1136-1145` with `data/exact.py:31-42`*.

*Conclusion.* It returns six fractions c, c_low, c_form, dc, w₀, τ and changes nothing. If it does not stop: dc = max δ_l = δ_0 ≥ 0; c_low = c_form − dc; 0 < c ≤ c_low ≤ c_form; c_form, c_low, w₀ and l\* are those of the theorem; 0 < τ_nominal ≤ τ; and the options of block 0 are accepted by `leaf_options`, so every fixed option has its fixed value. That w₀ > 0 is not tested here but at `final.py:517`.

*A parameter that is 0.* If c, c_low or τ of the theorem were 0, the lines 74, 77 and 79 would take c_low, c_form or τ_nominal in its place, and the returned number would not be the parameter. The run would then stop at `final.py:211, 214, 217, 225`, which compare c, c_low and τ with the parameters themselves.

*Remark.* The option named `tau` is compared with the nominal τ (:82), but the leaves ignore this option (`cells/leaf_setup.py:81`). So the test says nothing about the weights that the leaves used. That is supplied by `tau_rows_in_envelope`, which goes back to the records of the leaves. Line 88 repeats tests that `leaf_options` has just made.

Used by `count_summary` (:231); `final.py:211-231` compares the numbers again. Open: nothing.

## `check_block_runs` (lines 98-118)

Exact. A *run* is a stretch of neighbouring blocks with the same options. The function compares the options of all runs.

*Assumptions.* The runs cover all blocks 0, …, l\* and carry the options that the leaves read: *caller `block_runs`, below*. The arguments c_form, w₀, τ_nominal, l\* are those of the theorem: *caller `count_summary` (:228, 231-232), by the conclusion of `check_constants`*.

*Conclusion.* Nothing is returned or changed. If it does not stop, then for every run:
1. c, w₀ (as fractions) and l\* are those of the theorem. The option `tau` is in (0, τ_nominal]; as above, the leaves do not use it.
2. All options outside the nine names at line 23 (raise of c and its last block, table of row weights, and six rules for the low blocks) are the same as in block 0: the same names with equal values. So the degree Q, the shares, θ, the three numbers from which the lengths η are formed (`ely`, `elf`, `els`), the cuts of the runs of weights and the base of the closings are the same in all blocks. The cap of the lengths η (`elc`) is one of the nine and may differ. This is what most callers of these numbers use. With item 1: **all blocks have the same l\* and the same options outside the nine names.**
3. The four names of line 24 are absent or have a harmless value (`_admitted`).
4. A run with no folder of hold columns and no folder of ports has none of the nine options except `lsp` (how large leaves are divided).
5. All runs that have any of the nine options have the same text for `p3r`, the rule for the size of far closings, or all have none.

An option that is missing where it is needed stops the call. The values of item 2 are compared as they are stored; so "1" and "1.0" count as different. This is stricter than needed.

Used by `count_summary` (:232). Item 2 is named as supplier on the pages `cells/band_closing.md`, `cells/block_leaves.md`, `cells/budgets.md`, `cells/cell_form.md`, `cells/charges.md`, `cells/leaf_data.md`, `cells/leaf_setup.md`, `cells/suprema_stage.md`, `checks/clauses.md`, `checks/free_count.md`, `checks/mode_rule.md`, `checks/side_conditions.md`, `count/assembly.md`, `count/leaf_stage.md`, `assembly/index_checks.md`; the equal l\* of item 1 on `count/tree_stage.md` and `cells/leaf_setup.md`. Open: nothing.

## `omega1_interval` (lines 121-133)

**Assumes.**
- The two arguments are the list of cells and the budgets that the leaves read. *Caller: `run` (:332), with the same readers as `cells/leaf_setup.py:382, 409`.*
- m is a whole number. For a double m Python would round the product and both differences. *Two suppliers. A double is excluded by the leaves: they form the fraction 1/(n·m) (`cells/cell_geometry.py:725`, reached for every mode n ≠ 0 through `:756` and `:220`). Python refuses this for a double, and the leaves do not catch that kind of error (`cells/block_leaves.py:36`). A fraction, which the reader would accept as a text such as 39/2 (`data/read.py:701-702`), is excluded by the test `count/models_check.py:278` (page `count/models_check.md`, `check_models`, conclusion 2). The leaves are made only after that test (`driver/stages.py:50`), and all read the same file.*
- e_a is a finite double ≥ 0. *Test: `cells/charges.py:123`, made in `run` by the setup of block 0; the sign again here (:129).*

**Concludes.** Three fractions are returned: m·a − e_a, m·a + e_a and e_a, exactly. Nothing is changed. If it does not stop:
1. e_a ≥ 0 and finite.
2. a, m and the box of every cell are the same in the budgets and in the list of cells.
3. In no cell do the budgets have an error "beyond the polynomial models" (the five parts for velocity, vorticity, strain, gradient, pins): each is absent or 0. "Not a number" counts as present and stops. `cells/charges.py` relies on this.

*What the interval means.* e_a is not an error bound that someone must prove. The leaves pay for every frequency with |Ω₁ − m·a| ≤ e_a (page `cells/charges.md`), and `final.py:528-530` tests that the frequencies of the theorem lie in this interval. The test "verified e_a ≤ used e_a" at `count/models_check.py:281` adds nothing: it compares the number with its own copy (see page `count/models_check.md`).

**Computes.** m·a ∓ e_a in fractions.

**Why.** Sums and products of fractions are exact, and the fraction of a double is its exact value.

**Used by.** `count_summary` (:233).

**Open.** Nothing.

## `tau_rows_in_envelope` (lines 136-143)

Exact. The theorem has one weight τ_l for each block. The leaf of cell K gave the rows of block l a weight τ(K,l). The defect of the profile is measured with the weights t_K·τ_l, where t_K is the factor `taufac` of the cell. So τ(K,l) ≤ t_K·τ_l is needed.

*Assumptions.* `info["tau_envelope"]` has for each block h the number E(h) with 0 < τ(K,h) ≤ E(h)·t_K for all cells K that use it, as an exact fraction: *caller `IndexState.check_summaries_tau` (`assembly/index_checks.py:1066-1084`), passed by `check_final_system`*. The t_K are the same numbers there and here: *caller `_common` (`count/assembly.py:90`; page `count/assembly.md`: `tau_factor` is `taufac`, unchanged) and `run` (:332), both from the list of cells*. The numbers τ_l and τ are parameters of the theorem: *data check `data/read.py:1138, 1144`; `final.py:212-214` compares them again*.

*Conclusion.* It returns "true" or "false" and changes nothing. If "true": there are l\*+1 numbers in both tables; 0 < E(l) ≤ τ_l for every l; max τ_l ≤ τ·(1+2⁻¹⁹); and 0 < t_K ≤ 1 for every cell. Hence

0 < τ(K,l) ≤ t_K·τ_l ≤ τ·(1+2⁻¹⁹)

for every cell K and block l that a leaf uses. The caller stops on "false" (:235). Numbers that are not finite stop the call. The bound t_K ≤ 1 is named as supplier on other pages (`checks/underflow.md`).

*Books.* The numbers τ(K,l) are read from the records that the leaves write about themselves (their *books*). That a book states what was used for the stored matrix is assumption (B) of `IndexState.check_summaries_complete` (page `assembly/index_checks.md`). Its suppliers are named there: the contracts of the functions that write the books and carry them on. No test compares a book with a matrix, so this conclusion rests on those contracts.

Used by `count_summary` (:234). The answer goes to `final.py:215`, and the factor 1+2⁻¹⁹ is covered by the factor 1+2⁻¹⁸ at `final.py:538`. Open: nothing.

## `cell_radii` (lines 146-149)

Exact. It returns two numbers and changes nothing. The first is the side H₀ of the mesh, as an exact fraction. The second is the whole number R = ⌊√N⌋ + 1 with N = ⌈max_K (r₂²+z₂²)⌉. Since ⌊√N⌋ + 1 > √N, every point (r,z) of the mesh has √(r²+z²) < R.

*Assumptions.* The farthest point of a cell is the corner (r₂,z₂), that is 0 ≤ r₁ < r₂ and 0 ≤ z₁ < z₂. *Test: `assembly/index_checks.py:239-241` compares each box exactly with a square of a grid in [0,H₀]² (`assembly/skeleton.py:144-153`).* Without cells the call stops. For the meaning of H₀ the callers need that the cells fill [0,H₀]². *Test: `assembly/skeleton.py:156-164` (no cell lies in another, and the areas add up); again `exterior/labels.py:131`.* Both index tests passed by `check_final_system`. They use the double next to H₀ (`assembly/skeleton_data.py:155`), while this function returns H₀ as it is stored. *The two are equal: `checks/side_conditions.py:672-673` tests that H₀ is exactly 40960.* So the mesh contains every point (r,z) with r, z ≥ 0 and √(r²+z²) ≤ H₀.

Callers use: H₀ is a radius inside the mesh. `final.py:251` and `checks/clauses.py:933-934` test that the forces vanish beyond it. R is an upper bound for the radius of all rows; `checks/side_conditions.py:611-612` tests that it is at most the radius R_Π of the parameters. Used by `count_summary` (:236). Open: nothing.

## `check_global_leaf` (lines 152-184)

The hold columns bring 2k unknowns κ, ζ ∈ ℝᵏ that belong to no cell. In the exact form they have the part

−(c·μ²/(4π) + B + Z/4)·|κ|² − |ζ|²/(4πt), with B = Σ_K υ_b(K)·e_b(K) and Z = Σ_K (e_X(K)/γ_o(K) + x_D(K)/γ_D(K)).

B and Z are the halves of the errors of the hold columns that the cells and the outer region do not pay (page `cells/charges.md`, `RemainderCharges.global_coefficients`). υ_b, γ_o, γ_D are free positive numbers. The last stage uses the matrix H + L instead. It must not be larger than the exact part. This function tests that, independently of the function that made H and L (`cells/global_leaf.py:45-101`).

**Assumes.**
- H and L are the arrays that the last stage uses. *Caller: `run` (:316-319) reads the same file of the store as `count/assembly.py:128`. The file holds H and L bit for bit (page `count/global_stage.md`, `run`, conclusions 1 and 2).* The names of the 2k rows are read here from the summary, while the last stage reads them from two other arrays (`assembly/final_system.py:620-623`). *Caller: `count/global_stage.py:35-38` writes both from one list (page there, `run`, conclusion 3).* The last stage finds the rows by these names; it does not read the ids.
- `error_cells` has an entry for every cell of the mesh, and its numbers e_b, e_X, x_D are doubles ≥ 0. *Test: `cells/charges.py:120, 129-130`. `run` makes the setup of block 0 (:312), and so these tests run on the same data in this very stage.*
- `free_numbers(K)` gives the numbers υ_b, γ_o, γ_D that the cells and the outer region used for K, and each is > 0 where its error is not 0. *Caller: `run` (:327-329) calls `RemainderCharges.free_numbers`. By its contract (page `cells/charges.md`, conclusions 1 and 3) the numbers are positive and depend only on the data and on options that all blocks share (`check_block_runs`). A zero would stop the division, an infinite number the change to a fraction.*
- c_form is the constant of the forms. *Caller: `count_summary` (:238), from `check_constants`.* c ≤ c_form by the same function.
- `block0_ids` are the numbers of the columns κ and ζ in block 0. *Caller: `run` (:323-324) reads them from the record of the tree of block 0, which the index tests examined (`assembly/index_checks.py:1255-1275`).*

**Concludes.** No output, no change. If it does not stop:
1. k, t, μ > 0 are those of the theorem, and k is the number of columns κ that the index tests found. The options with which the global leaf was made are those of block 0.
2. H and L are 2k × 2k arrays of doubles. All entries off the diagonal are 0. For the first k rows H_ii + L_ii ≤ −(c_form·μ²/(4π₋) + B + Z/4), for the last k rows H_ii + L_ii ≤ −1/(4π₋t), as exact numbers.
3. Hence for all κ, ζ ∈ ℝᵏ the form of H + L is at most −(c_form·μ²/(4π)+B+Z/4)·|κ|² − |ζ|²/(4πt), and so at most the exact part above.
4. The rows are named κ₀, …, κ_(k−1), ζ₀, …, ζ_(k−1) in this order, and their ids are the columns κ, ζ of block 0 in the same order. (The last stage goes by the names, so the ids are a second assurance only.)
5. No cell has an error of the pins "beyond their polynomials".

An entry that is "not a number" or infinite: off the diagonal it counts as different from 0 and stops; on the diagonal it cannot become a fraction and stops.

**Computes.** B, Z and the two coefficients in fractions. A term with error 0 is left out, so its weight 0 is never a divisor. The sum H_ii + L_ii is formed in fractions of the stored doubles.

**Why.** π₋ < π, so 1/(4π₋) > 1/(4π), and c_form ≥ c > 0. So each required number is at least the exact coefficient. H + L is diagonal, so its form is Σ (H_ii+L_ii)·y_i², and the inequality holds term by term.

**Used by.** `count_summary` (:237).

**Open.** Nothing.

## `check_exterior` (lines 187-205)

Exact. Outside the resolved modes no matrix is formed; there *labels* say which modes are settled by a pointwise test. The function compares the constants of the labels with those of the count.

*Assumptions.* If the test named at line 22 passed, then the labels settle every pair of a region and a mode, for each frequency in [Ω_low, Ω_high] of the joined record `m3` and for its constants c, w₀, c_μ: *caller `IndexState.check_exterior_labels` (`assembly/index_checks.py:1583-1613`; its assumption 2 says why the decimal texts of the constants do no harm)*. `omega1` is the interval of `omega1_interval`: *caller `count_summary` (:239)*. A label that holds for constants c, w₀ also holds for smaller ones: *contracts of `weights/tail.py` and `exterior/labels.py`*.

*Conclusion.* No output, no change. If it does not stop:
1. The test for the cover is among the passed ones, and all needed constants are given.
2. [m·a−e_a, m·a+e_a] lies in [Ω_low, Ω_high]; the c of the labels is ≥ c_form and their w₀ is ≥ the w₀ of the leaves; c_μ is the same number as in the theorem, and 0 < c_μ < 1.
3. The labels of the exterior carry the digest (SHA-256) of the charges of the global leaf and of the charges of the deactivated modes that this stage reads, and no label report carries another digest of the first kind. *Supplier for what the digests are: page `exterior/stage.md`, `run`, conclusion 4, and `arrays_digest` there and on `count/global_stage.md` (the same function of the bytes).*

Item 3 is a second assurance. That the exterior stage used the very arrays of this run follows already from the store: both stages read the same units (`exterior/stage.py:28-29`; here :339-340), and `final.py:845` tests that no unit was made anew after it was read. The digest does not include the block l_b, which stands in the summary of the same unit. A digest that is missing is not equal to a text and stops. All comparisons are of fractions; ∞ and "not a number" stop.

Used by `count_summary` (:239). `final.py:232-236, 528-530` compares again. Open: nothing of its own. Handed on: the **[warning]**s under `exterior_labels` (page `exterior/labels.md`) and `tail_enclosures` (page `weights/tail.md`), on which the truth of the labels rests.

## `check_plane_patches` (lines 208-220)

Exact. On some rectangles at the plane z = 0 a positive matrix (a *patch*) is added to the last matrix. It is paid by a charge that the cells keep back. This function compares the constants for which the charges were tested with those of the count.

*Assumptions.* `plane` is the record of the index tests: the number of patches and the constants of the table of charges, or "none": *caller `run` (:309, 337) and `IndexState.check_partner_credit` (`assembly/index_checks.py:1443-1543`)*. That the patches added are those that were tested, each on its own unknowns, is a conclusion of that function; here only their number is compared.

*Conclusion.* No output, no change. Without a record: the last stage added no patch. With a record: the last stage added as many patches as the record has; the constants satisfy c ≥ c_form and w₀ ≥ w₀ of the leaves; c_μ is that of the labels, which by `check_exterior` is that of the theorem; the interval of the frequency contains [m·a−e_a, m·a+e_a]. A missing constant stops the call, and so does a number that is not finite.

*The texts of the interval.* They can describe an interval that is wider than the tested one by a relative 4u, u = 2⁻⁵³ (page `plane/admissible_charge.md`). This test alone would allow the count to use the excess. `check_exterior` (:201) excludes it: there [m·a−e_a, m·a+e_a] must lie in the joined interval of the labels, and that one lies in the interval for which weights and patches were tested (`IndexState.check_exterior_labels`, assumption 2, with `checks/clauses.py:850-851`).

Used by `count_summary` (:241); `final.py:232-240` compares again. Open: nothing.

## `count_summary` (lines 223-280)

**Assumes.**
- The arguments are the data and the results of this run. *Caller: `run`, below. It is the only call.*
- The assumptions of the nine functions above. *Caller: the lines 229-241 call each of them once, without a condition.*

**Concludes.** One output, a table; no argument is changed. If the call returns, all conclusions of the functions above hold, and every block 0, …, l\* has a tree, once. The entries:

| entry | what is true of it | read by |
|---|---|---|
| `n_neg`, `dim_free` | n_neg = b, whole numbers | `final.py:256` |
| `c`, `c_low`, `c_form`, `dc_max`, `w0`, `tau` | the fractions of `check_constants` | `final.py:214-232, 512`; `checks/clauses.py:341` |
| `t`, `mu_kappa`, `k`, `tau_rows` | the parameters of the theorem, unchanged | `final.py:213, 217-219`; `checks/clauses.py:342-344` |
| `omega1_low`, `omega1_high` | m·a − e_a and m·a + e_a | `final.py:238-239, 528-530` |
| `m` | the m of the list of cells. It is a whole number (see `omega1_interval`), so taking the whole part at :246 changes nothing | `final.py:219`; `checks/clauses.py:345` |
| `c_mu`, `exterior` | the constants of the labels, as in `check_exterior` | `final.py:217, 232-236, 528-530` |
| `rows_within_envelope` | always "true", since the call stops otherwise (:235) | `final.py:215` |
| `r_inner` | H₀ | `final.py:251`; `checks/clauses.py:933` |
| `R_rows` | R of `cell_radii` | `checks/side_conditions.py:611` |
| `dc_per_block` | the raises δ_l ≠ 0 of the index tests, unchanged | `final.py:224-230` |
| `l_b` | a block number of the index tests: beyond it no block has hold terms (`assembly/index_checks.py:764-770`) | `final.py:247-249`; `checks/clauses.py:839` |
| `a`, `dc_last_block`, `row_weight_tables`, `b_largest_j`, `residuals`, `delta`, `plane`, `glob_terms` | copied for the record; no line of the program computes with them | nobody |

*Options.* Four arguments have a default. The only caller gives all of them, so the defaults are never taken.

**Computes.** Nothing of its own.

**Why.** The table is formed after all tests. A failed test ends the call, and nothing catches it.

**Used by.** `run` (:331).

**Open.** Nothing of its own. Handed on: the **[warning]**s named under `check_final_system` and `check_exterior`.

## `block_runs` (lines 287-298)

Exact. It supplies the runs for `check_block_runs`. For l = 0, …, l\* it reads the options of block l and the numbers of its folders of hold columns and ports with the function that the leaves use too (`data/read.py:925-930`; there: exactly one entry of the file covers the block). Neighbouring blocks with equal options and equal numbers are joined. *Conclusion:* the returned list is not empty; its stretches [first, last] cover 0, …, l\* without gap or overlap, in this order; and each block has the options and the two numbers of its stretch. Nothing else is changed. The options in the list are copies. *Assumption:* l\* ≥ 0 is the last block of the theorem; *caller `run` (:310)*. *Not concluded:* that each leaf used the options of its block. A leaf uses the options of the **first** block of its range (`count/leaf_stage.py:79-80`, `cells/leaf_setup.py:380-381`). That a range lies in one run of options is not tested; it is taken for granted, see `run`, Assumes, on the page `count/leaf_stage.md`. The options outside the nine names are equal in all runs, so for them it makes no difference. Open: nothing.

## `run` (lines 301-342)

Exact; it hands over the arguments of `count_summary` and stores the result. The sections above name it as supplier for the following.
1. `final` and `index_summary`: the summary of the stage `assembly` of this run, with hexadecimal texts read back as the same doubles (`_decoded`, `count/assembly.py:104-113`). It stops if the index tests give no answer about the patches (:309).
2. The options: those of block 0 (:313), and as `leaf_form` the full record that `leaf_options` makes of them (:314).
3. The global leaf: arrays and summary of its unit (:316-319). The numbers of the columns κ, ζ: from the record of the tree of block 0 (:323-324).
4. The blocks that were made: the number l in the record of each tree (:325).
5. The free numbers υ_b, γ_o, γ_D: from the setup of block 0 (:312, 327-329). It is made by the function that the leaves use (`cells/leaf_setup.py:376-412`), from the same data.
6. The list of cells and the budgets: the data files (:332), by the same readers as in the leaves.
7. The digests: of the arrays that the exterior stage read (:335-340).

Every read of the store compares the digest of the file with the list that was written with it. Output: the summary `count`; fractions are written as p/q, doubles in hexadecimal form, so nothing is rounded (`driver/store.py:32-49`). It also raises Python's limit for nested calls and prints two numbers. *Assumption:* the stages before are complete and belong to one run; *`driver/stages.py:59-60` lists what is read, `final.py:845` tests it*. Open: nothing.

## Other functions

| function | lines | class | remark |
|---|---|---|---|
| `finite` | 45-47 | part of `check_final_system` | true only for a whole number or a double that is finite; false for truth values, texts, "not a number", ±∞ and a missing entry |
| `shared_options` | 93-95 | part of `check_block_runs` | the options without the nine names of line 23 |
| `units` | 283-284 | glue | one unit, "all" |
| `run.free_numbers` | 327-329 | glue, described with `run` | picks three of the free numbers of a cell |
| `merge` | 345-347 | glue | adds the mark "passed"; reached only if `run` stored a summary, so only if no test stopped |
