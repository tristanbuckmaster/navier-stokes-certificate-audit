# The 153 source files

One row for each file of the program `nsorbit`. The numbers were counted by a script from `functions.json` on 29 December 2026, after the pages were written. The short descriptions and the decisions are written by hand.

**Columns**

- *Contracts*: number of functions that need a **contract**: a definition that follows the steps of the function with rounding, and one theorem with its assumptions and its conclusion.
- *Exact*: number of functions that compute without rounding (whole numbers, fractions, formulas on balls), or that only copy, test and call, and that have a section because other pages rely on them. They get a short paragraph on the page; those with high doubt or without a visible supplier get assumptions and conclusion like a contract. A few also form one rounded number, for example `run` in `bounds/stage.py` and `run` in `adjoint/second_model_stage.py`; the page says which. `LEAN_SCOPE.md` says which functions get Lean.
- The two numbers count the functions by their class in `functions.json`. Short contracts are not in them. A part of another function can have a section on its page too; it is not counted here either. Example: the page of `bounds/bernstein.py` has three such parts, `_from_balls`, `cell_ball` and `cell_ranges`. A part that rounds and has a fault or a hole of its own is counted as a contract; this is only `ball_matvec` in `count/conformity_geometry.py`.
- *Page and Lean*: which functions of a file get Lean stands in `LEAN_SCOPE.md`; glue gets none. "page and Lean" means the two files `Audit/<folder>/<stem>.md` and `Audit/<folder>/<stem>.lean`. The column says what was planned; the state of each function is in `FUNCTIONS.md`. "Page; ..." means a page, with Lean only as stated. "Glue" means that the file has no page: it gets this row and nothing else.
- *Stage*: the number of the stage of work in which the file was to be completed. For the 31 files that got a page later (see below) it is the stage of their folder.

**Totals by script**

- 153 files: 130 have a page, 23 are glue without a page. Of the 130 pages, 81 have contracts and 49 have none.
- 549 contracts, 826 exact functions, 8 short contracts (the count of 29 December 2026; `RESULTS.md` has the count for this version).
- Before the pages were written the lists had 98 files with a page, 545 contracts, 498 exact functions and 3 short contracts. The writers of the pages found that many functions called glue supply something that a contract needs. Each of these got a section. On 29 December 281 of them were moved from glue to exact. `Quadtree` in `cells/mesh.py`, a class that was in no list, was added as exact. Later on the same day 45 more were moved from glue to exact, most of them in the 12 files that got a page then, and also one part, `TraceFields.data` in `count/conformity_fields.py`.
- Three functions moved from glue to contract, because they round: `cell_rows` in `bounds/cell_polynomials.py` (one quotient), `Data.orbit_parameters` and `Data.certificate_cells` in `data/read.py` (each entry of a table is the nearest double).
- A **short contract** is for one property of a proposal or of a glue function that a contract relies on. There are eight: `closing_inverse` and `_closing_matrix` in `cells/band_closing.py`, `tile_sizes` in `elimination/numeric.py`, and, new, the proposals `cholesky_block_kernel` in `arith/kernels/front_kernels.cuh`, `closing_coefficients` in `cells/closing.py`, `CellBlock.k0_numbers` in `cells/leaf_data.py`, `refine_breaks` in `orbit/polynomials.py`, `_rectangles` in `plane/admissible_charge.py`.
- Eight bare rounded operations of the card (`add_rn`, `sub_rn`, `mul_rn`, `fma_rn`, `add_ru`, `mul_ru`, `fma_ru`, `add_rd`) are standing assumptions and need no proof. They are not counted.
- `FUNCTIONS.md` has a row for each of these functions that is not glue and is not marked in `functions.json` as planned without Lean, and for each part that has a section of its own and is not so marked. `functions.json` has 753 parts in all; they are described with the function that contains them. 36 entries are never called; they are named once on the page of their file.
- In `arith/balls.py` the four functions `fused`, `FusedKernel.__init__`, `FusedKernel.run` and `_kernel_text` make, start and are the same generated kernel. The joint contract stands at `FusedKernel.run`; the other three have a section and are counted.
- The doubt was judged when the first lists were made, for the 545 contracts and 498 exact functions of that time. Contracts: 68 of high doubt, 189 of medium doubt, 288 of low doubt. For 132 no test for at least one assumption was seen when the list was made. Exact functions: 64 had high doubt or an assumption without a visible supplier; the 22 of high doubt are named at the end of this file. The functions added later have no such judgement.

**The class is a decision by reading, not by machine.** The script `check` shows in `FUNCTIONS.md` when a function has a section and its class says that it needs none.

| file | what it computes | contracts | exact | page and Lean | stage |
|---|---|---|---|---|---|
| `__main__.py` | reads the command line and starts the run | - | - | glue: starts the program | - |
| `adjoint/adjoint_defect.py` | bounds the errors of the adjoint fields on each cell | 7 | 7 | page and Lean | 6 |
| `adjoint/adjoint_stage.py` | joins the adjoint bounds into upper decimals for the end | 3 | 7 | page and Lean | 6 |
| `adjoint/field_algebra.py` | bilinear term, squares and gradients of fields at a point | 4 | - | page and Lean | 6 |
| `adjoint/norms.py` | upper bounds of the norms of the fields, by cells | 7 | 1 | page and Lean | 6 |
| `adjoint/norms_stage.py` | joins the norm bounds of all cells | 2 | 2 | page and Lean | 6 |
| `adjoint/second_model.py` | distance between the profile and its simplified model | 3 | 2 | page and Lean | 6 |
| `adjoint/second_model_stage.py` | runs the second model and stores two numbers | - | 2 | page; calls and stores; it rounds one number, which enters no bound that is used later; no Lean | 6 |
| `arith/__init__.py` | package file | - | - | glue: one line | - |
| `arith/backends.py` | matrix operations on balls: product, adjoint, scale, join | 11 | 7 | page and Lean | 4 |
| `arith/balls.py` | ball arrays, generated kernels for expressions, ball products | 21 | 35 | page and Lean | 4 |
| `arith/build.py` | compiles the CUDA texts | - | 1 | page; says why the library that runs belongs to the text of the kernel; no Lean | 4 |
| `arith/checks.py` | the function that stops the program at a failed test | - | - | glue: one test and stop; its meaning stands among the standing assumptions | - |
| `arith/float_checks.py` | tests on the machine that rounding is as specified | - | 2 | page; says what a pass of these tests means. They are evidence, never a supplier; no Lean | 4 |
| `arith/fma_products.py` | matrix products in doubles with a known error constant | 4 | 2 | page and Lean | 4 |
| `arith/front.py` | elimination of one dense matrix, with a bound of loss | 13 | 2 | page and Lean | 4 |
| `arith/kernels/balls.cuh` | sum, product, inverse and matrix products of balls | 25 | 16 | page and Lean | 1 |
| `arith/kernels/exact_arith.cuh` | sums and products with their exact rounding error | 5 | 2 | page and Lean | 1 |
| `arith/kernels/fma_product.cu` | matrix product on the card by chains of fma | 3 | - | page and Lean | 4 |
| `arith/kernels/front_kernels.cuh` | line sums, scaling and updates for the elimination | 5 | - | page and Lean | 4 |
| `arith/kernels/residue_product.cu` | integer matrix products by remainders, and their reassembly | 12 | 3 | page and Lean | 4 |
| `arith/kernels/short_products.cuh` | ball matrix products in two passes, by tiles | 3 | - | page and Lean | 4 |
| `arith/precision.py` | sets the working precision of the Arb library | - | - | glue: one setting; decided against the list, which calls it exact | - |
| `arith/range_monitor_numpy.py` | reports numpy results too small for the error bounds | 10 | 9 | page and Lean | 4 |
| `arith/range_monitor_torch.py` | the same for torch operations | 12 | 11 | page and Lean | 4 |
| `arith/residue_product.py` | plans remainder products, row norms, fault word, error bound | 9 | 15 | page and Lean | 4 |
| `assembly/final_map.py` | identifies the unknowns of all blocks with final real variables | - | 11 | page; exact; Lean for `Identification` and `check_identification` | 7 |
| `assembly/final_system.py` | builds and eliminates the last matrix from all blocks | 6 | 6 | page and Lean | 7 |
| `assembly/index_checks.py` | tests that all index lists fit together | - | 51 | page; exact; Lean for the elimination order and the shares | 7 |
| `assembly/index_layout.py` | collects and renames the index lists | - | 7 | page; renames and gathers lists, no rounding; no Lean | 7 |
| `assembly/label_cover.py` | tests that every mode is covered by some test | - | 4 | page; whole numbers and fractions; Lean only where a contract needs it | 7 |
| `assembly/skeleton.py` | checks numbering and gauges of the common unknowns | - | 27 | page; whole numbers and fractions; Lean only where a contract needs it | 7 |
| `assembly/skeleton_data.py` | builds the numbering of the common unknowns | - | 7 | page; whole numbers and lists; Lean only where a contract needs it | 7 |
| `bounds/arb_tables.py` | turns Arb balls into balls of the card, and tables | 3 | 1 | page and Lean | 5 |
| `bounds/bernstein.py` | polynomial bounds in Bernstein form, with their round-off | 10 | 3 | page and Lean | 5 |
| `bounds/cell_polynomials.py` | polynomial of the simplified fields on each cell | 9 | 12 | page and Lean | 5 |
| `bounds/cylinder_jets.py` | formulas for derivatives in cylinder coordinates | - | 12 | page; formulas without own rounding; Lean, because a wrong sign would go unseen | 5 |
| `bounds/second_model_state.py` | reads the simplified field and makes it symmetric | - | 6 | page; copies, signs and conjugates; it fixes which field the second model is | 5 |
| `bounds/second_model_summary.py` | upper decimals for the largest curl and strain | 1 | - | page and Lean | 5 |
| `bounds/second_model_suprema.py` | suprema of the simplified fields on discs and cells | 14 | 1 | page and Lean | 5 |
| `bounds/stage.py` | runs and joins the suprema, under the range monitor | - | 4 | page; which number goes to which function, under the range monitor; one rounded quotient; no Lean | 5 |
| `bounds/traced_modes.py` | coefficients of the simplified modes on each cell | 1 | 16 | page and Lean | 5 |
| `cells/band_closing.py` | closing matrix, its float factor, and the band terms | 7 | 2 | page and Lean | 1 (2 functions), 3 |
| `cells/block_leaves.py` | builds the matrices of all cells of one block | 1 | 16 | page and Lean | 3 |
| `cells/block_zero.py` | turns the complex form of block 0 into real | 10 | 5 | page and Lean | 3 |
| `cells/budgets.py` | splits the available weight of each mode into budgets | 4 | 2 | page and Lean | 3 |
| `cells/cell_form.py` | assembles the quadratic form of one cell in balls | 30 | 11 | page and Lean | 3 |
| `cells/cell_geometry.py` | matrices of strain, vorticity and velocity on a cell | 11 | 5 | page and Lean | 3 |
| `cells/charges.py` | charges for the modes beyond the resolved ones | 11 | 4 | page and Lean | 3 |
| `cells/closing.py` | proposes weights and coefficients of the closing matrix | - | 1 | page; free positive numbers; no Lean, the results are tested later | 3 |
| `cells/columns.py` | puts the stored columns of a cell in their places, with signs | - | 6 | page; copies and conjugates, no rounding; Lean, because a wrong place or sign would go unseen | 3 |
| `cells/elimination.py` | eliminates the inner unknowns of a cell, with loss | 9 | 7 | page and Lean | 3 |
| `cells/field_products.py` | matrix elements of a field between basis functions | 2 | 3 | page and Lean | 3 |
| `cells/gauge.py` | chooses which common unknowns are removed | - | 2 | page; whole numbers; the one double only orders choices; tested later in count/conformity.py | 3 |
| `cells/global_leaf.py` | the diagonal matrix of the global unknowns | 2 | - | page and Lean | 3 |
| `cells/kernels/sampled_bound.cu` | largest strain and vorticity over samples, on the card | 2 | - | page and Lean | 3 |
| `cells/leaf_data.py` | suprema, lengths, shares and charges of one block | 9 | 11 | page and Lean | 3 |
| `cells/leaf_setup.py` | options and rounded weights of a set of blocks | 2 | 17 | page and Lean | 3 |
| `cells/mesh.py` | the tree of square cells | - | 7 | page; whole numbers; side lengths are exact doubles; Lean only where a contract needs it | 3 |
| `cells/mode_weights.py` | table of the weights of each mode | 1 | 2 | page and Lean | 3 |
| `cells/skeleton.py` | numbering of cell sides and corners | - | 3 | page; whole numbers, no rounding; Lean only where a contract needs it | 3 |
| `cells/skeleton_maps.py` | maps from common unknowns to the unknowns of a cell | - | 6 | page; exact by Arb; Lean for `_cell_map`, which has high doubt | 3 |
| `cells/suprema.py` | suprema of the fields on a cell from samples | 7 | 1 | page and Lean | 3 |
| `cells/suprema_stage.py` | table of the charges of each cell | 1 | 1 | page and Lean | 3 |
| `checks/__init__.py` | empty package file | - | - | glue: empty | - |
| `checks/clauses.py` | recomputes tables and compares the conditions of the end | 10 | 14 | page and Lean | 7 |
| `checks/data_conditions.py` | tests that the stored data satisfy the conditions | 7 | 36 | page and Lean | 7 |
| `checks/free_count.py` | counts the free unknowns a second time | - | 2 | page; a second count for comparison; no Lean | 7 |
| `checks/free_count_stage.py` | runs the second count | - | - | glue: calls and joins | - |
| `checks/fronts_exact.py` | tests a few eliminated matrices in exact arithmetic | - | 3 | page; evidence on a sample, no Lean; page says so | 7 |
| `checks/fronts_stage.py` | runs these tests on the saved matrices | - | 4 | page; collects files for a test on a sample; no Lean | 7 |
| `checks/mode_rule.py` | tests the tables of the modes | - | 1 | page; one test in fractions; Lean for what it implies | 7 |
| `checks/mode_rule_stage.py` | runs the test of the modes | - | - | glue: calls and joins | - |
| `checks/selftest_stage.py` | tests of the program on 14 cells of the data, on the lists and the last system of the run, and on made-up matrices | - | - | page with a table of the tests; evidence with chosen tolerances, no number goes further | - |
| `checks/side_conditions.py` | tests the side conditions of the bounds | 1 | 19 | page and Lean | 7 |
| `checks/underflow.py` | follows the size of host numbers through the formulas | 10 | - | page and Lean | 7 |
| `checks/underflow_stage.py` | runs this for every set of options | - | - | glue: calls and joins | - |
| `count/__init__.py` | empty package file | - | - | glue: empty | - |
| `count/assembly.py` | calls the last elimination and records its counts | - | 5 | page; order of the steps and tests of the digests; no Lean | 7 |
| `count/conformity.py` | runs the tests of gauge and maps | - | 6 | page; says for which blocks the tests of gauge and maps are demanded; no Lean | 7 |
| `count/conformity_fields.py` | random test fields for one of the tests | - | 1 | page; exact fractions, then Arb; evidence only; no Lean | 7 |
| `count/conformity_gauge.py` | tests that the removed unknowns are redundant | - | 4 | page; exact; Lean for what `check_gauge` implies | 7 |
| `count/conformity_geometry.py` | compares the matrices of each cell geometry with a second computation, on random polynomial fields | 2 | - | page and Lean | 7 |
| `count/conformity_maps.py` | tests the maps to the unknowns of a cell | - | 5 | page; exact tests; Lean exists for the selection of slots | 7 |
| `count/count.py` | compares the final constants and counts | 1 | 12 | page and Lean | 7 |
| `count/geometry_stage.py` | makes the cell geometries and runs the test of `count/conformity_geometry.py` on them | - | 2 | page; the whole list was tested, with the right arrays; evidence only; no Lean | 7 |
| `count/global_stage.py` | makes and stores the global matrix | - | 3 | page; calls and stores; no Lean | 7 |
| `count/leaf_stage.py` | runs the cells of all blocks and requires success | - | 3 | page; every active cell is there exactly once; no Lean | 7 |
| `count/models_check.py` | compares the stored cell models with the fields | 4 | 2 | page and Lean | 7 |
| `count/tree_stage.py` | eliminates one block and stores its result | 1 | 6 | page and Lean | 7 |
| `data/__init__.py` | passes on the stop function and the list of opened files | - | - | glue: names only | - |
| `data/checks_stage.py` | runs the tests of the stored data | - | 3 | page; all entries of the port files are finite; no Lean | 7 |
| `data/exact.py` | reads text as an exact number | - | 4 | page; exact, except for a hexadecimal text with more than 53 binary digits; no Lean | 7 |
| `data/field_guards.py` | tests the shape of the stored fields | - | - | glue: tests of the shape. Line 58 rounds a quotient and a product; what follows from this stands on the page `data/format.md`, `check_field` | - |
| `data/format.py` | tests double format and the shape of stored files | 1 | 4 | page and Lean | 7 |
| `data/read.py` | reads the stored fields, tables and options | 2 | 46 | page; it says which exact fields the stored numbers mean; Lean at most for the two functions that round | 2 |
| `data/read_hyperdissipative.py` | reads the same data for a variant | - | - | glue: reads files, no rounding | - |
| `defect/defect.py` | bounds of the equation error of the profile | 6 | 11 | page and Lean | 6 |
| `defect/projected.py` | bounds the projected equation error by quadrature | 18 | 3 | page and Lean | 6 |
| `defect/projected_stage.py` | runs and joins the projected bound | 2 | 3 | page and Lean | 6 |
| `defect/ranges.py` | tests the sizes that the error formulas need | 7 | 8 | page and Lean | 6 |
| `defect/reader_check.py` | compares two ways of reading the profile | - | 6 | page; test of equality, no rounding; no Lean | 6 |
| `driver/__init__.py` | empty package file | - | - | glue: empty | - |
| `driver/arithmetic.py` | starts the tests of the machine's rounding | - | - | glue: calls arith/float_checks.py | - |
| `driver/code.py` | checksums of the program | - | - | glue: checksums | - |
| `driver/data_hash.py` | checksums of the data | - | - | glue: checksums | - |
| `driver/environment.py` | settings of the process | - | - | glue: settings | - |
| `driver/ranks.py` | starts and joins several processes | - | 1 | page; no result is missing, and which settings a child process gets; no Lean | 7 |
| `driver/run.py` | order and restart of the stages | - | - | glue: schedule | - |
| `driver/stages.py` | list of the stages | - | - | glue: a list | - |
| `driver/store.py` | writes and reads results | - | 19 | page; what is read is what was written; no Lean | 7 |
| `driver/worker.py` | runs one unit of work | - | 9 | page; the settings, the tests of the machine, and that a failed test closes nothing; no Lean | 7 |
| `elimination/block.py` | eliminates one block and adds up its loss | 1 | 3 | page and Lean | 3 |
| `elimination/factor.py` | eliminates large matrices by tiles, with bounded loss | 21 | 10 | page and Lean | 3 |
| `elimination/kernels/factor.cu` | the steps of this elimination on the card | 9 | 8 | page and Lean | 3 |
| `elimination/numeric.py` | runs the tree of eliminations of one block | 2 | - | page and Lean | 3 |
| `elimination/stored_forms.py` | packs matrices into integers and adds them up | 15 | 3 | page and Lean | 3 |
| `elimination/symbolic.py` | plans which unknown is eliminated where | - | 1 | page; whole numbers; the plan is tested in assembly/index_checks.py | 3 |
| `elimination/transport.py` | moves matrices between card and host | - | 1 | page; the memory on the processor side and all copies that touch it; no Lean | 3 |
| `exterior/__init__.py` | empty package file | - | - | glue: empty | - |
| `exterior/labels.py` | from which mode on the exterior inequality holds | 3 | 2 | page and Lean | 6 |
| `exterior/stage.py` | runs the exterior tests under the range monitor | - | 2 | page; calls under the range monitor, digests; no Lean | 6 |
| `final.py` | the final inequalities with all constants | 2 | 15 | page and Lean | 7 |
| `holds/__init__.py` | package file | - | - | glue: one line | - |
| `holds/columns.py` | recomputes the stored correction columns and their rounding | 3 | - | page and Lean | 5 |
| `holds/covers.py` | covers a cell by discs and pieces of boundary | 17 | 2 | page and Lean | 5 |
| `holds/enclosures.py` | error of the correction fields on each cell | 12 | 2 | page and Lean | 5 |
| `holds/fields.py` | tables of Legendre and Hermite values | 2 | 1 | page and Lean | 5 |
| `holds/merge.py` | joins the errors of the correction fields | 3 | 1 | page and Lean | 5 |
| `holds/splines.py` | spline fields that carry the prescribed boundary values | 3 | 10 | page and Lean | 5 |
| `holds/stage.py` | runs and stores the correction fields | - | 2 | page; what goes to `holds/enclosures.py` and `holds/merge.py`, under the range monitor; no Lean | 5 |
| `models/cell_models.py` | polynomial model of the profile on each cell, with error | 18 | - | page and Lean | 5 |
| `models/exact_checks.py` | tests in fractions that discs cover the regions | - | 9 | page; exact; Lean exists for the covers | 5 |
| `models/stage.py` | runs the cell models and compares deviations | 1 | 4 | page and Lean | 5 |
| `orbit/bases.py` | piecewise polynomial basis functions and their values | - | 10 | page; exact by Arb; Lean for `hermite_values` | 5 |
| `orbit/box.py` | integrals of the equation's terms over a cell | 18 | 22 | page and Lean | 5 |
| `orbit/cell_grid.py` | nodes, weights and tables of a cell | 4 | 8 | page and Lean | 5 |
| `orbit/defect_program.py` | formulas for the terms of the equation | 2 | 9 | page and Lean | 5 |
| `orbit/families.py` | sorts coefficients into families | - | 6 | page; sorts and copies, no rounding; Lean only where a contract needs it | 5 |
| `orbit/polynomials.py` | exact operations on polynomials with rational coefficients | 1 | 8 | page and Lean | 5 |
| `orbit/suprema.py` | suprema and cubic integrals of fields on cells | 3 | 4 | page and Lean | 5 |
| `orbit/tables.py` | Arb tables for nodes and weights, turned into balls | 3 | 5 | page and Lean | 5 |
| `orbit/torus.py` | values on the torus of angles and bounds of rests | 5 | 6 | page and Lean | 5 |
| `plane/__init__.py` | empty package file | - | - | glue: empty | - |
| `plane/admissible_charge.py` | charges on the plane that keep the inequality true | 1 | 1 | page and Lean | 6 |
| `plane/check_bernstein.py` | exact test of the patch matrices, first form | - | 1 | page; exact; Lean theorem exists | 6 |
| `plane/check_dual.py` | exact test of the patch matrices, dual form | - | 1 | page; exact; Lean for what the test implies | 6 |
| `plane/credit_matrices.py` | proposes the patch matrices | - | 1 | page; proposals, no Lean; both exact tests check them | 6 |
| `plane/patches_stage.py` | runs both tests on each patch | - | 6 | page; puts the two exact tests before the right matrices; no Lean | 6 |
| `weights/class_certificates.py` | tests inequalities for whole classes of modes | - | 4 | page; exact; Lean theorem exists for the test | 6 |
| `weights/functions.py` | encloses the weight functions on their cells | 6 | 4 | page and Lean | 6 |
| `weights/stage.py` | runs the tests of the weights under the monitor | - | - | glue: calls and stores | - |
| `weights/tail.py` | tests of the weights for all modes beyond the table | 10 | 3 | page and Lean | 6 |

## By folder

| folder | files | with a page | contracts | exact |
|---|---|---|---|---|
| adjoint/ | 7 | 7 | 26 | 21 |
| arith/ | 18 | 15 | 133 | 105 |
| assembly/ | 7 | 7 | 6 | 113 |
| bounds/ | 9 | 9 | 38 | 55 |
| cells/ | 22 | 22 | 109 | 112 |
| checks/ | 13 | 9 | 28 | 79 |
| count/ | 13 | 12 | 8 | 49 |
| data/ | 7 | 4 | 3 | 57 |
| defect/ | 5 | 5 | 33 | 31 |
| driver/ | 10 | 3 | 0 | 29 |
| elimination/ | 7 | 7 | 48 | 26 |
| exterior/ | 3 | 2 | 3 | 4 |
| holds/ | 8 | 7 | 40 | 18 |
| models/ | 3 | 3 | 19 | 13 |
| orbit/ | 9 | 9 | 36 | 78 |
| plane/ | 6 | 5 | 1 | 10 |
| top level | 2 | 1 | 2 | 15 |
| weights/ | 4 | 3 | 16 | 11 |
| total | 153 | 130 | 549 | 826 |

## Where the first inventory and the count disagree

The inventory gave every file a verdict before the functions were sorted. In 15 files the two did not agree. Decided at that time:

1. **Called numerics, but no contract (5).** `bounds/cylinder_jets.py`, `cells/closing.py`, `checks/mode_rule.py`, `count/conformity_maps.py`, `plane/credit_matrices.py`. Each gets a page. The first holds formulas, the second and the fifth make proposals that are tested later, the third and the fourth are exact tests.
2. **Called exact, but with contracts (6).** `adjoint/adjoint_stage.py` (3), `cells/cell_geometry.py` (11), `cells/field_products.py` (2), `count/count.py` (1), `data/format.py` (1), `orbit/tables.py` (3). They compute with the interval library Arb or with fractions and then pass to doubles or balls. That step needs a contract. Page and Lean.
3. **Called exact, but nothing to show (2).** `arith/precision.py` sets one precision. It is glue. `count/conformity_fields.py` makes random fields for a test on which nothing rests. It was called glue at first; it has a page now, because the page of `count/conformity_maps.py` names it as supplier.
4. **Called glue, but gets a page (2).** `cells/columns.py` puts stored columns into the matrix of a cell; a wrong place or sign there would go unseen. `data/read.py` does not round. But every later page speaks of "the exact field", and this file fixes which field that is: which half is stored, with which signs, reflections and conjugates. (Later two of its functions became contracts, see above.)

While the pages were written, 19 more files that had been called glue got a page, because other pages name them as suppliers: `assembly/index_layout.py`, `assembly/label_cover.py`, `assembly/skeleton.py`, `assembly/skeleton_data.py`, `bounds/second_model_state.py`, `cells/gauge.py`, `cells/mesh.py`, `cells/skeleton.py`, `checks/fronts_stage.py`, `count/assembly.py`, `count/conformity.py`, `count/global_stage.py`, `count/leaf_stage.py`, `defect/reader_check.py`, `driver/store.py`, `elimination/symbolic.py`, `exterior/stage.py`, `orbit/families.py`, `plane/patches_stage.py`.

At the end 12 more got one, for the same reason: `adjoint/second_model_stage.py`, `arith/build.py`, `arith/float_checks.py`, `bounds/stage.py`, `count/conformity_fields.py`, `count/geometry_stage.py`, `data/checks_stage.py`, `data/exact.py`, `driver/ranks.py`, `driver/worker.py`, `elimination/transport.py`, `holds/stage.py`. `checks/selftest_stage.py` also got a page, to show that no bound rests on it. The 23 files that are left are the 8 package files `__init__.py` and 15 others, which the table calls glue.

## Exact functions of high doubt

They have no rounding of their own, but a mistake in them would go unseen. Five get Lean, because they carry an identity or an inequality of the bound: `last_inequalities`, `pin_charge`, `AdjointFormulas.slots`, and one step each of `certificate` and `GaugedNumbering._cell_map`. The other 17 are glue and have their page only. 18 are called high in the lists:

- `bounds/cell_polynomials.py`: `active_cells`
- `orbit/defect_program.py`: `slot_degrees`; `orbit/torus.py`: `plan_centre_cell`
- `cells/band_closing.py`: `equality_key`; `cells/block_leaves.py`: `class_key`; `cells/block_zero.py`: `RealBlockZero.build`
- `cells/cell_form.py`: `equality_keys_of_matrices`, `CellForm.memoized`, `CellForm._part_A_signature`
- `cells/skeleton_maps.py`: `GaugedNumbering._cell_map`
- `checks/clauses.py`: `certificate`; `checks/side_conditions.py`: `condition_m2`
- `final.py`: `last_inequalities`, `pin_charge`
- `adjoint/adjoint_defect.py`: `AdjointFormulas.slots`, `plan_cell`; `adjoint/norms.py`: `plan_cell`
- `holds/enclosures.py`: `read_true_fields`

Four come from an earlier ranking by doubt, all in `cells/columns.py`: `joined_columns`, `column_data`, `add_columns`, `port_matrices`.

## Glue with doubt that is not about rounding

In eight files that the lists call glue the earlier ranking by doubt names functions of high doubt:

- `assembly/skeleton.py` (`pressure_classes`, `check_gauge`), `assembly/skeleton_data.py` (`skeleton`), `assembly/label_cover.py` (`_exterior_shape`, `uncovered`)
- `bounds/second_model_state.py` (`read_second_model`)
- `cells/skeleton.py` (`row_cell_gauges`, `block_numbering`)
- `checks/fronts_stage.py` (`front_files`), `defect/reader_check.py` (`read_right_halves`), `driver/worker.py` (`main`)

They work with whole numbers and fractions, define a field, compare, or start other files. The doubt is whether the lists are complete and the signs right, not how large an error is. All eight files now have a page that says what these functions conclude. No machine has checked these pages.
